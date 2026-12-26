#!/usr/bin/env python3
"""Grade a whole class's files for an assignment done in the editor.

    python3 scripts/grade_assignment.py ASSIGNMENT SUBMISSIONS
                                        [--course FILE --section ID]
                                        [--csv grades.csv] [--details]

ASSIGNMENT is the file that was handed out, with `sorry` where the proofs
go, or a manifest made from it with `cetacea2 --make-assignment`. With a
handed-out file, --course and --section grade under a section's rules.
SUBMISSIONS is a file, a folder (searched recursively, so an unpacked
download from a course site works as it is) or a .zip of one.

A theorem counts when its statement is the one handed out and its proof is
complete and follows the rules. A file that adds an axiom, changes a definition or imports
something that the assignment does not gets no credit, since its theorems
may no longer mean what they say; the output says so.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import build_game
from grade_game import spreadsheet_safe, submissions


def read_manifest(path: Path, course: Path | None, section: str | None) -> dict:
    if path.suffix == ".json":
        return json.loads(path.read_text(encoding="utf-8"))
    command = [str(build_game.CHECKER), "--make-assignment", path.stem]
    if course:
        command += ["--course", str(course.resolve()), "--section", section or ""]
    done = subprocess.run(
        [*command, str(path.resolve())], cwd=build_game.ROOT, capture_output=True, text=True
    )
    if done.returncode:
        raise build_game.Problem(done.stderr.strip() or f"{path} does not check; see `cetacea2 {path}`")
    return json.loads(done.stdout)


def grade(manifest: dict, source: str) -> tuple[dict[str, str], list[str]]:
    """What became of each theorem, and what is wrong with the whole file."""
    names = [theorem["name"] for theorem in manifest["theorems"]]
    try:
        report = build_game.run_checker(source, assignment=manifest)
    except build_game.Problem as problem:
        return {name: "not checked" for name in names}, [str(problem)]
    about_theorems = ("the theorem `", "the statement of `")
    problems = [v for v in report["assignment"]["violations"] if not v.startswith(about_theorems)]
    problems += [v for v in report["violations"] if v.startswith("axiom ")]
    statuses = {theorem["name"]: theorem["status"] for theorem in report["assignment"]["theorems"]}
    for name, status in statuses.items():
        broken = [v for v in report["violations"] if v.startswith(f"theorem `{name}` ")]
        if status == "accepted" and broken:
            statuses[name] = f"against the rules: {broken[0]}"
    return statuses, problems


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("assignment", type=Path)
    parser.add_argument("submissions", type=Path)
    parser.add_argument("--course", type=Path, help="a course file such as courses/proofs-checked.json")
    parser.add_argument("--section", help="the section of the course whose rules apply")
    parser.add_argument("--csv", type=Path, metavar="FILE", help="also write the table as CSV")
    parser.add_argument("--details", action="store_true", help="say what became of each theorem")
    options = parser.parse_args()
    if bool(options.course) != bool(options.section):
        parser.error("--course and --section go together")
    if options.course and options.assignment.suffix == ".json":
        parser.error("a manifest already has its rules; --course is for a handed-out file")
    for path in (options.assignment, options.submissions):
        if not path.exists():
            parser.error(f"{path} does not exist")

    build_game.build_checker()
    try:
        manifest = read_manifest(options.assignment, options.course, options.section)
    except (build_game.Problem, json.JSONDecodeError) as problem:
        parser.error(str(problem))
    names = [theorem["name"] for theorem in manifest["theorems"]]
    if not names:
        parser.error(f"{options.assignment} has no theorems to grade")
    files = submissions(options.submissions)
    if not files:
        parser.error(f"no .ctea or .txt files in {options.submissions}")

    with ThreadPoolExecutor(max_workers=os.cpu_count() or 2) as pool:
        results = list(pool.map(lambda entry: grade(manifest, entry[1]), files))

    rows = []
    for (file, _), (statuses, problems) in zip(files, results):
        right = [not problems and statuses[name] == "accepted" for name in names]
        rows.append([file, *(int(mark) for mark in right), sum(right), len(names), "; ".join(problems)])
        print(f"{file}: {sum(right)} of {len(names)}")
        for problem in problems:
            print(f"  no credit: {problem}")
        if options.details:
            for name in names:
                print(f"  {name}: {statuses[name]}")
    if options.csv:
        with options.csv.open("w", newline="", encoding="utf-8") as out:
            writer = csv.writer(out)
            writer.writerow(["file", *names, "total", "out of", "problems"])
            writer.writerows(
                [[spreadsheet_safe(c) if isinstance(c, str) else c for c in row] for row in rows]
            )
        print(f"wrote {options.csv}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
