#!/usr/bin/env python3
"""Build the games from their level files.

    python3 scripts/build_game.py                  # rewrite the game data
    python3 scripts/build_game.py --check          # fail if it is stale (CI)
    python3 scripts/build_game.py --solutions FILE # check a private solutions file

There are two games, described in GAMES below. The level files are the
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
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKER = ROOT / "target" / "debug" / "cetacea2"

# `header` starts every file of the game that is checked. `options` is how
# the browser asks for the same rules as `flags` does here.
GAMES = {
    "sets": {
        "title": "Logic and Set Worlds",
        "worlds": ROOT / "game" / "sets",
        "data": ROOT / "web2" / "sets-data.js",
        "file": "set-worlds.ctea",
        "header": "logic hol\nmode classical\nsort Obj\n",
        "library": None,
        "flags": ["--symbols"],
        "options": {"symbols": True},
    },
    "numbers": {
        "title": "Number Worlds",
        "worlds": ROOT / "game" / "worlds",
        "data": ROOT / "web2" / "game-data.js",
        "file": "number-worlds.ctea",
        "header": "logic fol_nat\nimport std/numbers.ctea\n",
        "library": ROOT / "lib" / "numbers.ctea",
        "flags": ["--arithmetic-by-hand"],
        "options": {"tier": "fol_nat", "policy": {"arithmetic_by_hand": True}},
    },
}
LEVEL_FIELDS = ("theorem", "tactics", "theorems", "locks")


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
        hints, done = [], ""
        for piece in pieces[1:]:
            body = "\n".join(piece[1:]).strip()
            if piece[0] == "hint":
                hints.append(body)
            elif piece[0] == "done":
                done = body
            else:
                raise Problem(f"{where}: unknown section `### {piece[0]}`")
        world["levels"].append(
            {
                "id": level,
                "title": title,
                "statement": statement,
                "tactics": names(info.get("tactics", "")),
                "theorems": names(info.get("theorems", "")),
                "locks": names(info.get("locks", "")),
                "intro": "\n".join(pieces[0]).strip(),
                "hints": hints,
                "done": done,
            }
        )
    return world


def library_statements(path: Path | None) -> dict[str, str]:
    source = path.read_text(encoding="utf-8") if path else ""
    found = re.findall(r"^theorem (\w+)\s*(.*?) := by$", source, re.M | re.S)
    return {name: re.sub(r"\s+", " ", rest) for name, rest in found}


def load() -> list[dict]:
    """Every game: its entry in GAMES, with `id` and the worlds read in."""
    games = []
    seen: set[str] = set()
    for ident, entry in GAMES.items():
        worlds = [parse_world(path) for path in sorted(entry["worlds"].glob("*.md"))]
        library = library_statements(entry["library"])
        # Submissions are read by level id, so no two games may share one.
        seen |= set(library)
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
            if level["id"] in seen:
                raise Problem(f"{level['id']}: this name is already used")
            seen.add(level["id"])
            for theorem in level["theorems"]:
                if theorem not in library:
                    raise Problem(f"{level['id']}: `{theorem}` is not in the game's library")
        earlier.append(world["id"])


def levels_of(game: dict) -> list[dict]:
    return [level for world in game["worlds"] for level in world["levels"]]


def available(worlds: list[dict], world: dict, level: dict) -> dict:
    """What the player may use: everything unlocked in the worlds this one
    needs, directly or not, and in this world up to this level."""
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
                levels.append(entry["id"])
    for entry in world["levels"]:
        unlock(entry)
        if entry is level:
            break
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


def run_checker(source: str, *arguments: str) -> dict:
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "level.ctea"
        path.write_text(source, encoding="utf-8")
        done = subprocess.run(
            [str(CHECKER), *arguments, str(path)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )
    if not done.stdout.strip():
        raise Problem(done.stderr.strip() or "the checker printed nothing")
    return json.loads(done.stdout)


def check_statements(game: dict) -> None:
    """Every statement must be accepted, with its proof left open."""
    source = game["header"]
    for level in levels_of(game):
        source += f"\ntheorem {level['statement']} := by\n  sorry\n"
    report = run_checker(source, "--json", *game["flags"])
    for diagnostic in report["diagnostics"]:
        raise Problem(f"a statement was not accepted: {diagnostic['message']}")
    stated = [d["name"] for d in report["declarations"] if not d["is_imported"]]
    if stated != [level["id"] for level in levels_of(game)]:
        raise Problem("the checker did not find every level")


def proof_report(game: dict, level: dict, proof: list[str]) -> dict:
    """The checker's report on one level's proof, with every theorem the
    level may cite stated and left open, under the level's own rules."""
    statements = {entry["id"]: entry["statement"] for entry in levels_of(game)}
    source = game["header"]
    for name in level["available"]["levels"]:
        source += f"\ntheorem {statements[name]} := by\n  sorry\n"
    source += f"\ntheorem {level['statement']} := by\n"
    source += "".join(f"  {line}\n" for line in proof)
    return run_checker(
        source,
        "--json",
        *game["flags"],
        "--deny-axioms",
        "--allow-tactics",
        ",".join(level["available"]["tactics"]),
        "--allow-theorems",
        ",".join(level["available"]["theorems"]) or "none",
    )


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


def check_level(game: dict, level: dict, proof: list[str]) -> str | None:
    """Why the proof does not pass the level, or None when it does."""
    report = proof_report(game, level, proof)
    errors = [d for d in report["diagnostics"] if d["severity"] == "error"]
    if errors:
        message = errors[0]["message"].removeprefix(f"theorem `{level['id']}` failed: ")
        return message + "".join(f"\n    {note}" for note in errors[0]["notes"])
    stated = [d for d in report["declarations"] if not d["is_imported"]]
    if [d["name"] for d in stated] != [*level["available"]["levels"], level["id"]]:
        return "the proof contains something other than tactics"
    # Theorems from other levels are left open here, so the status says
    # nothing; what matters is that this proof has no hole of its own.
    if "sorry" in stated[-1]["tactics"]:
        return "the proof is not finished"
    return None


def check_solutions(games: list[dict], path: Path) -> int:
    solutions = read_solutions(path)
    mentioned = [game for game in games if solutions.keys() & {l["id"] for l in levels_of(game)}]
    jobs = [(game, level) for game in mentioned for level in levels_of(game)]
    problems = []
    for name in solutions.keys() - {level["id"] for _, level in jobs}:
        problems.append(f"{name}: there is no such level")

    def one(job: tuple[dict, dict]) -> str | None:
        game, level = job
        if level["id"] not in solutions:
            return f"{level['id']}: no solution"
        problem = check_level(game, level, solutions[level["id"]])
        return f"{level['id']}: {problem}" if problem else None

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
