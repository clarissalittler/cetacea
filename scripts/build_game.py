#!/usr/bin/env python3
"""Build the games from their level files.

    python3 scripts/build_game.py                  # rewrite the game data
    python3 scripts/build_game.py --check          # fail if it is stale (CI)
    python3 scripts/build_game.py --solutions FILE # check a private solutions file

There are three games, described in GAMES below. The level files are the
only thing to edit. From them this writes the worlds and levels the
browser plays, after making sure that the checker accepts every
statement. The grader
(`scripts/grade_game.py`) reads the level files directly.

Solutions are not kept in this repository, because it is public and the
game is meant to be assigned. A solutions file has one `@level` line per
level, followed by its tactics; `--solutions` checks that each one passes
with only the tactics and theorems its level has unlocked. The file has
to cover every game that it mentions. The format of the level files is
described in `docs/NUMBER_WORLDS.md`.

A level with a `disproof:` is a question: the claim in `theorem:` may be
true or false, and the player proves one side or the other. A proof of
the other side is a theorem called `<level>_is_false`, in solutions and
submissions alike.
"""

from __future__ import annotations

import argparse
import atexit
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import threading
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKER = ROOT / "target" / "debug" / "cetacea2"

# `header` starts every file of the game that is checked, and `options`
# are the rules for all of its levels. `library` lists the files whose
# theorems a level may unlock.
GAMES = {
    "sets": {
        "title": "Logic and Set Worlds",
        "worlds": ROOT / "game" / "sets",
        "data": ROOT / "web2" / "sets-data.js",
        "file": "set-worlds.ctea",
        "header": "logic hol\nmode classical\nsort Obj\n",
        "library": [],
        "options": {"symbols": True},
    },
    "numbers": {
        "title": "Number Worlds",
        "worlds": ROOT / "game" / "worlds",
        "data": ROOT / "web2" / "game-data.js",
        "file": "number-worlds.ctea",
        "header": "logic fol_nat\nimport std/numbers.ctea\n",
        "library": ["numbers"],
        "options": {"tier": "fol_nat", "policy": {"arithmetic_by_hand": True}},
    },
    "proofs": {
        "title": "Proof Worlds",
        "worlds": ROOT / "game" / "proofs",
        "data": ROOT / "web2" / "proofs-data.js",
        "file": "proof-worlds.ctea",
        "header": (
            "logic hol\nmode classical\n"
            "import std/gcd.ctea\nimport std/function.ctea\nimport std/relation.ctea\n"
            "\ndefrec pow (a n : Nat) : Nat on n\n| 0 => 1\n| k + 1 => pow(a, k) * a\n"
            "\ndefrec sumTo (n : Nat) : Nat on n\n| 0 => 0\n| k + 1 => sumTo(k) + (k + 1)\n"
            "\ndefrec sumOdd (n : Nat) : Nat on n\n| 0 => 0\n| k + 1 => sumOdd(k) + (2 * k + 1)\n"
            "\ndefrec sumPow (n : Nat) : Nat on n\n| 0 => 0\n| k + 1 => sumPow(k) + 2 ^ k\n"
            "\ndefrec jump (n : Nat) : Nat on n\n"
            "| 0 => 1\n| 1 => 2\n| k + 2 => jump(k + 1) + 2 * jump(k)\n"
            "\ndefrec fib (n : Nat) : Nat on n\n"
            "| 0 => 0\n| 1 => 1\n| k + 2 => fib(k) + fib(k + 1)\n"
        ),
        "library": ["integers", "divisibility", "gcd", "function", "relation"],
        "options": {"symbols": True},
    },
}
LEVEL_FIELDS = ("theorem", "disproof", "tactics", "theorems", "locks")


# Seconds for one file.
TIME_LIMIT = 60


class Problem(Exception):
    pass


def names(text: str) -> list[str]:
    return [item.strip() for item in text.split(",") if item.strip()]


def fields(lines: list[str], allowed: tuple[str, ...], where: str) -> tuple[dict, list[str]]:
    """The `key: value` lines at the top of a section, and what follows."""
    found: dict[str, str] = {}
    while lines:
        match = re.match(r"([a-z]+):\s*(.*)$", lines[0])
        if not match:
            break
        key, value = match.groups()
        if key not in allowed or key in found:
            raise Problem(f"{where}: unexpected field `{key}`")
        found[key] = value.strip()
        lines = lines[1:]
    return found, lines


def split_heading(text: str, where: str) -> tuple[str, str]:
    ident, colon, title = text.partition(":")
    if not colon or not re.fullmatch(r"[a-z][a-z0-9_]*", ident.strip()):
        raise Problem(f"{where}: expected `id: Title`, found `{text}`")
    return ident.strip(), title.strip()


def sections(text: str, marker: str) -> list[list[str]]:
    """Splits at heading lines; the first part is what precedes them."""
    parts: list[list[str]] = [[]]
    for line in text.splitlines():
        if line.startswith(marker + " "):
            parts.append([line[len(marker) + 1 :].strip()])
        else:
            parts[-1].append(line)
    return parts


def paper_sentences(lines: list[str], where: str) -> list[str]:
    """The proof on paper that a player puts together after a level: one
    sentence on each line, in order. `{{right|wrong|wrong}}` is a blank
    with its choices."""
    sentences = [line.strip() for line in lines if line.strip()]
    if len(sentences) < 3 or len(set(sentences)) < len(sentences):
        raise Problem(f"{where}: `### paper` needs three or more different sentences")
    for blank in re.findall(r"\{\{(.*?)\}\}", " ".join(sentences)):
        choices = [choice.strip() for choice in blank.split("|")]
        if len(choices) < 2 or len(set(choices)) < len(choices) or not all(choices):
            raise Problem(f"{where}: `{blank}` needs two or more different choices")
    return sentences


def parse_world(path: Path) -> dict:
    parts = sections(path.read_text(encoding="utf-8"), "##")
    head = parts[0]
    if not head or not head[0].startswith("# "):
        raise Problem(f"{path.name}: the first line must be `# id: Title`")
    ident, title = split_heading(head[0][2:], path.name)
    info, rest = fields(head[1:], ("needs",), path.name)
    world = {
        "id": ident,
        "title": title,
        "needs": names(info.get("needs", "")),
        "intro": "\n".join(rest).strip(),
        "levels": [],
    }
    for part in parts[1:]:
        level, title = split_heading(part[0], path.name)
        where = f"{path.name}: {level}"
        info, rest = fields(part[1:], LEVEL_FIELDS, where)
        statement = info.get("theorem", "")
        if not re.match(rf"{level}\s*[:(]", statement):
            raise Problem(f"{where}: `theorem:` must state a theorem called `{level}`")
        pieces = sections("\n".join(rest), "###")
        hints, done, paper = [], "", []
        for piece in pieces[1:]:
            body = "\n".join(piece[1:]).strip()
            if piece[0] == "hint":
                hints.append(body)
            elif piece[0] == "done":
                done = body
            elif piece[0] == "paper":
                paper = paper_sentences(piece[1:], where)
            else:
                raise Problem(f"{where}: unknown section `### {piece[0]}`")
        disproof = info.get("disproof")
        world["levels"].append(
            {
                "id": level,
                "title": title,
                "statement": statement,
                **({"disproof": f"{level}_is_false : {disproof}"} if disproof else {}),
                "tactics": names(info.get("tactics", "")),
                "theorems": names(info.get("theorems", "")),
                "locks": names(info.get("locks", "")),
                "intro": "\n".join(pieces[0]).strip(),
                "hints": hints,
                "done": done,
                **({"paper": paper} if paper else {}),
            }
        )
    return world


def library_statements(files: list[str]) -> dict[str, str]:
    found: dict[str, str] = {}
    for name in files:
        source = (ROOT / "lib" / f"{name}.ctea").read_text(encoding="utf-8")
        for theorem, rest in re.findall(r"^theorem ([\w.]+)\s*(.*?) := by$", source, re.M | re.S):
            found[theorem] = re.sub(r"\s+", " ", rest)
    return found


def load() -> list[dict]:
    """Every game: its entry in GAMES, with `id` and the worlds read in."""
    games = []
    seen: set[str] = set()
    for ident, entry in GAMES.items():
        worlds = [parse_world(path) for path in sorted(entry["worlds"].glob("*.md"))]
        library = library_statements(entry["library"])
        # Submissions are read by level id, so no two games may share one.
        check_names(worlds, library, seen)
        for world in worlds:
            for level in world["levels"]:
                level["available"] = available(worlds, world, level)
        games.append({**entry, "id": ident, "worlds": worlds, "library": library})
    return games


def check_names(worlds: list[dict], library: dict[str, str], seen: set[str]) -> None:
    earlier: list[str] = []
    for world in worlds:
        for need in world["needs"]:
            if need not in earlier:
                raise Problem(f"{world['id']}: needs `{need}`, which is not an earlier world")
        for level in world["levels"]:
            for name in sides(level):
                if name in seen or name in library:
                    raise Problem(f"{name}: this name is already used")
                seen.add(name)
            for theorem in level["theorems"]:
                if theorem not in library:
                    raise Problem(f"{level['id']}: `{theorem}` is not in the game's library")
        earlier.append(world["id"])


def levels_of(game: dict) -> list[dict]:
    return [level for world in game["worlds"] for level in world["levels"]]


def sides(level: dict) -> dict[str, str]:
    """The statements that finish a level, by theorem name."""
    found = {level["id"]: level["statement"]}
    if "disproof" in level:
        found[f"{level['id']}_is_false"] = level["disproof"]
    return found


def available(worlds: list[dict], world: dict, level: dict) -> dict:
    """What the player may use: everything unlocked in the worlds this one
    needs, directly or not, and in this world up to this level. A level
    that asks whether a claim is true gives nothing to cite."""
    needed: set[str] = set()

    def visit(ident: str) -> None:
        if ident not in needed:
            needed.add(ident)
            for need in next(w for w in worlds if w["id"] == ident)["needs"]:
                visit(need)

    for need in world["needs"]:
        visit(need)
    tactics: list[str] = []
    theorems: list[str] = []
    levels: list[str] = []

    def unlock(entry: dict) -> None:
        tactics.extend(t for t in entry["tactics"] if t not in tactics)
        theorems.extend(t for t in entry["theorems"] if t not in theorems)

    for other in worlds:
        if other["id"] == world["id"]:
            break
        if other["id"] in needed:
            for entry in other["levels"]:
                unlock(entry)
                if "disproof" not in entry:
                    levels.append(entry["id"])
    for entry in world["levels"]:
        unlock(entry)
        if entry is level:
            break
        if "disproof" not in entry:
            levels.append(entry["id"])
    locks = level["locks"]
    for lock in locks:
        if lock not in theorems and lock not in levels:
            raise Problem(f"{level['id']}: locks `{lock}`, which is not available there")
    return {
        "tactics": tactics,
        "theorems": [t for t in theorems if t not in locks],
        "levels": [name for name in levels if name not in locks],
    }


def build_checker() -> None:
    subprocess.run(["cargo", "build", "-q", "-p", "hol_cli"], cwd=ROOT, check=True)


class Checker:
    """One running checker, which keeps the library it has loaded."""

    def __init__(self) -> None:
        self.process: subprocess.Popen | None = None

    def stop(self) -> None:
        if self.process:
            self.process.kill()
            self.process.communicate()
            self.process = None

    def ask(self, request: dict) -> dict:
        if not self.process:
            self.process = subprocess.Popen(
                [str(CHECKER), "--batch"],
                cwd=ROOT,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                encoding="utf-8",
            )
        process = self.process
        timer = threading.Timer(TIME_LIMIT, process.kill)
        timer.start()
        try:
            process.stdin.write(json.dumps(request) + "\n")
            process.stdin.flush()
            reply = process.stdout.readline()
        except BrokenPipeError:
            reply = ""
        finally:
            timer.cancel()
        if not reply:
            self.stop()
            raise Problem("the checker stopped, or took too long")
        report = json.loads(reply)
        if "error" in report:
            raise Problem(report["error"])
        return report


_local = threading.local()
_checkers: list[Checker] = []


@atexit.register
def _stop_checkers() -> None:
    for checker in _checkers:
        checker.stop()


def run_checker(source: str, **options) -> dict:
    """The checker's report on a file. Each thread has its own checker."""
    if not hasattr(_local, "checker"):
        _local.checker = Checker()
        _checkers.append(_local.checker)
    return _local.checker.ask({"source": source, **options})


def check_statements(game: dict) -> None:
    """Every statement must be accepted, with its proof left open."""
    source = game["header"]
    statements = {name: text for level in levels_of(game) for name, text in sides(level).items()}
    for statement in statements.values():
        source += f"\ntheorem {statement} := by\n  sorry\n"
    report = run_checker(source, **game["options"])
    for diagnostic in report["diagnostics"]:
        raise Problem(f"a statement was not accepted: {diagnostic['message']}")
    stated = [d["name"] for d in report["declarations"] if not d["is_imported"]]
    if stated[-len(statements) :] != list(statements):
        raise Problem("the checker did not find every level")


def proof_report(game: dict, level: dict, name: str, proof: list[str]) -> dict:
    """The checker's report on a proof of one side of a level, with every theorem the
    level may cite stated and left open, under the level's own rules."""
    statements = {entry["id"]: entry["statement"] for entry in levels_of(game)}
    source = game["header"]
    for earlier in level["available"]["levels"]:
        source += f"\ntheorem {statements[earlier]} := by\n  sorry\n"
    source += f"\ntheorem {sides(level)[name]} := by\n"
    source += "".join(f"  {line}\n" for line in proof)
    policy = {
        **game["options"].get("policy", {}),
        "deny_axioms": True,
        "allow_tactics": level["available"]["tactics"],
        "allow_theorems": level["available"]["theorems"],
    }
    return run_checker(source, **{**game["options"], "policy": policy})


def render_data(game: dict) -> str:
    used = {theorem for level in levels_of(game) for theorem in level["theorems"]}
    data = {
        "id": game["id"],
        "title": game["title"],
        "file": game["file"],
        "header": game["header"],
        "options": game["options"],
        "library": {name: text for name, text in game["library"].items() if name in used},
        "worlds": game["worlds"],
    }
    source = GAMES[game["id"]]["worlds"].relative_to(ROOT)
    return (
        f"// The worlds and levels of {game['title']}.\n"
        f"// GENERATED by scripts/build_game.py from {source}; do not edit by hand.\n\n"
        f"export const GAME = {json.dumps(data, indent=1, ensure_ascii=False)};\n"
    )


def read_solutions(path: Path) -> dict[str, list[str]]:
    solutions: dict[str, list[str]] = {}
    current: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("@"):
            current = solutions.setdefault(line[1:].strip(), [])
        elif line.strip():
            current.append(line)
    return solutions


def check_level(game: dict, level: dict, name: str, proof: list[str]) -> str | None:
    """Why the proof of this side does not pass the level, or None when it does."""
    report = proof_report(game, level, name, proof)
    errors = [d for d in report["diagnostics"] if d["severity"] == "error"]
    if errors:
        message = errors[0]["message"].removeprefix(f"theorem `{name}` failed: ")
        return message + "".join(f"\n    {note}" for note in errors[0]["notes"])
    stated = [d for d in report["declarations"] if not d["is_imported"]]
    expected = [*level["available"]["levels"], name]
    if [d["name"] for d in stated][-len(expected) :] != expected or report["violations"]:
        return "the proof contains something other than tactics"
    # Theorems from other levels are left open here, so the status says
    # nothing; what matters is that this proof has no hole of its own.
    if "sorry" in stated[-1]["tactics"]:
        return "the proof is not finished"
    return None


def check_solutions(games: list[dict], path: Path) -> int:
    solutions = read_solutions(path)
    mentioned = [
        game for game in games
        if solutions.keys() & {name for level in levels_of(game) for name in sides(level)}
    ]
    jobs = [(game, level) for game in mentioned for level in levels_of(game)]
    problems = []
    for name in solutions.keys() - {name for _, level in jobs for name in sides(level)}:
        problems.append(f"{name}: there is no such level")

    def one(job: tuple[dict, dict]) -> str | None:
        game, level = job
        solved = solutions.keys() & sides(level).keys()
        if len(solved) != 1:
            return f"{level['id']}: {'two solutions' if solved else 'no solution'}"
        [name] = solved
        problem = check_level(game, level, name, solutions[name])
        return f"{name}: {problem}" if problem else None

    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        problems += [problem for problem in pool.map(one, jobs) if problem]
    for problem in problems:
        print("error:", problem, file=sys.stderr)
    if not problems:
        print(f"verified a solution for each of the {len(jobs)} levels")
    return 1 if problems else 0


def write_or_check(game: dict, check: bool) -> bool:
    """Whether the game's data file is now current."""
    path, text = game["data"], render_data(game)
    shown = path.relative_to(ROOT)
    if not check:
        path.write_text(text, encoding="utf-8")
        print(f"wrote {shown}")
    elif not path.exists() or path.read_text(encoding="utf-8") != text:
        print(f"error: {shown} is out of date; run `python3 scripts/build_game.py`", file=sys.stderr)
        return False
    else:
        print(f"verified {shown}")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="fail if the game data is stale")
    parser.add_argument("--solutions", type=Path, help="check a solutions file against the levels")
    options = parser.parse_args()
    build_checker()
    try:
        games = load()
        if options.solutions:
            return check_solutions(games, options.solutions)
        for game in games:
            check_statements(game)
        current = [write_or_check(game, options.check) for game in games]
    except Problem as problem:
        print("error:", problem, file=sys.stderr)
        return 1
    return 0 if all(current) else 1


if __name__ == "__main__":
    raise SystemExit(main())
