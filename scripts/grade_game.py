#!/usr/bin/env python3
"""Grade files saved from Number Worlds, Logic and Set Worlds or Proof Worlds.

    python3 scripts/grade_game.py SUBMISSIONS [--worlds tutorial,addition]
                                  [--csv grades.csv] [--details]

SUBMISSIONS is a file, a folder (searched recursively, so an unpacked
download from a course site works as it is) or a .zip of one.

Nothing in a file is trusted except its proofs. Each one is checked again
against the statement in `game/`, with the tactics and theorems of
its own level, so editing a statement, adding an axiom, leaving a `sorry`
or using a tactic too early earns nothing. A level counts by itself: a
proof that cites an earlier level is accepted whether or not that level
was finished, as it is in the game. Without --worlds, the table covers
every world of the games that the files have proofs from.
"""

from __future__ import annotations

import argparse
import csv
import os
import re
import sys
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath

import build_game

SUFFIXES = {".ctea", ".txt"}
# Larger than a file with every level finished many times over.
SIZE_LIMIT = 1_000_000


def read_proofs(text: str) -> dict[str, list[str]]:
    """Proofs by theorem name. This matches readProofs in web2/game-core.js."""
    proofs: dict[str, list[str]] = {}
    name, lines = None, []

    def finish() -> None:
        kept = [l for l in lines if l.strip() and not l.strip().startswith("--")]
        if name and kept:
            margin = min(len(l) - len(l.lstrip()) for l in kept)
            proofs[name] = [l[margin:].rstrip() for l in kept]

    for line in text.expandtabs(2).splitlines():
        if line.strip() and not line[0].isspace():
            finish()
            start = re.match(r"theorem\s+(\w+).*:=\s*by\s*$", line)
            name, lines = (start[1] if start else None), []
        elif name:
            lines.append(line)
    finish()
    return proofs


def submissions(path: Path) -> list[tuple[str, str]]:
    """Every submitted file, as (where it was, its text)."""
    if path.suffix.lower() == ".zip":
        with zipfile.ZipFile(path) as archive:
            entries = [
                (i.filename, archive.read(i))
                for i in archive.infolist()
                if PurePosixPath(i.filename).suffix.lower() in SUFFIXES and i.file_size <= SIZE_LIMIT
            ]
    elif path.is_dir():
        files = [f for f in path.rglob("*") if f.is_file() and f.suffix.lower() in SUFFIXES]
        entries = [
            (str(f.relative_to(path)), f.read_bytes())
            for f in files
            if f.stat().st_size <= SIZE_LIMIT
        ]
    else:
        entries = [(path.name, path.read_bytes())]
    return sorted((name, data.decode("utf-8-sig", "replace")) for name, data in entries)


def verdict(game: dict, level: dict, name: str, proof: list[str]) -> str | None:
    """Why a proof earns nothing, or None when it is right."""
    if proof == ["sorry"] or proof[0].startswith("sorry "):
        return "not finished"
    try:
        return build_game.check_level(game, level, name, proof)
    except build_game.Problem as problem:
        return f"could not be checked: {problem}"


def spreadsheet_safe(text: str) -> str:
    """A name typed by a student must not run as a spreadsheet formula."""
    return "'" + text if text[:1] in "=+-@\t\r" else text


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("submissions", type=Path)
    parser.add_argument("--worlds", metavar="IDS", help="grade only these worlds, by id")
    parser.add_argument("--csv", type=Path, metavar="FILE", help="also write the table as CSV")
    parser.add_argument("--details", action="store_true", help="say why each rejected proof failed")
    options = parser.parse_args()

    try:
        games = build_game.load()
    except build_game.Problem as problem:
        parser.error(str(problem))
    if not options.submissions.exists():
        parser.error(f"{options.submissions} does not exist")
    files = submissions(options.submissions)
    if not files:
        parser.error(f"no .ctea or .txt files in {options.submissions}")
    proofs = {name: read_proofs(text) for name, text in files}

    if options.worlds:
        wanted = [name.strip() for name in options.worlds.split(",")]
        known = [world["id"] for game in games for world in game["worlds"]]
        unknown = set(wanted) - set(known)
        if unknown:
            parser.error(
                f"no world called {', '.join(sorted(unknown))}; there are {', '.join(known)}"
            )
    else:
        named = {name for found in proofs.values() for name in found}
        played = [
            game for game in games
            if any(named & build_game.sides(level).keys() for level in build_game.levels_of(game))
        ]
        wanted = [world["id"] for game in played or games for world in game["worlds"]]
    graded = [world for game in games for world in game["worlds"] if world["id"] in wanted]
    total = sum(len(world["levels"]) for world in graded)
    # By theorem name, since a true or false level has one for each side.
    levels = {
        name: (game, level)
        for game in games
        for world in game["worlds"]
        if world in graded
        for level in world["levels"]
        for name in build_game.sides(level)
    }

    # Many students find the same proof, so each distinct one runs once.
    jobs = list({
        (name, tuple(proof))
        for found in proofs.values()
        for name, proof in found.items()
        if name in levels
    })
    build_game.build_checker()
    with ThreadPoolExecutor(max_workers=os.cpu_count() or 2) as pool:
        verdicts = pool.map(lambda job: verdict(*levels[job[0]], job[0], list(job[1])), jobs)
        results = dict(zip(jobs, verdicts))

    header = ["file", "name", *(world["id"] for world in graded), "total", "out of"]
    rows = []
    for file, text in files:
        found = proofs[file]
        right = {
            levels[name][1]["id"] for name, proof in found.items()
            if name in levels and results[name, tuple(proof)] is None
        }
        claimed = re.search(r"^--\s*Name:[ \t]*(.*)$", text, re.MULTILINE)
        counts = [sum(level["id"] in right for level in world["levels"]) for world in graded]
        rows.append([file, claimed[1].strip() if claimed else "", *counts, sum(counts), total])
        print(f"{file}: {sum(counts)} of {total}"
              + (f" ({rows[-1][1]})" if rows[-1][1] else ""))
        for name, proof in found.items():
            if name in levels and levels[name][1]["id"] not in right:
                reason = results[name, tuple(proof)]
                if options.details:
                    print(f"  {name}: {reason}")
                elif reason != "not finished":
                    print(f"  {name}: rejected")
    if options.csv:
        with options.csv.open("w", newline="", encoding="utf-8") as out:
            writer = csv.writer(out)
            writer.writerow(header)
            writer.writerows([[spreadsheet_safe(c) if isinstance(c, str) else c for c in row] for row in rows])
        print(f"wrote {options.csv}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
