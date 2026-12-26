#!/usr/bin/env python3
"""Tests of scripts/grade_assignment.py on honest and dishonest files."""

import csv
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

GRADER = Path(__file__).resolve().parent / "grade_assignment.py"
COURSE = GRADER.parent.parent / "courses" / "proofs-checked.json"
HANDED_OUT = """\
logic fol

def Both (P Q : Prop) : Prop := P /\\ Q

theorem first (P Q : Prop) : Both(P, Q) -> P := by
  sorry

theorem second (P : Prop) : P -> P := by
  sorry
"""
FIRST = HANDED_OUT.replace("sorry", "intro h\n  exact h.left", 1)
DONE = FIRST.replace("sorry", "intro h\n  exact h")


def grade(files: dict[str, str], *arguments: str) -> tuple[dict[str, dict], str]:
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "in").mkdir()
        (root / "hw.ctea").write_text(HANDED_OUT, encoding="utf-8")
        for name, text in files.items():
            (root / "in" / name).write_text(text, encoding="utf-8")
        table = root / "out.csv"
        done = subprocess.run(
            [sys.executable, str(GRADER), str(root / "hw.ctea"), str(root / "in"), "--csv", str(table), *arguments],
            capture_output=True, text=True, check=True,
        )
        with table.open(encoding="utf-8", newline="") as rows:
            return {row["file"]: row for row in csv.DictReader(rows)}, done.stdout


class Grading(unittest.TestCase):
    def test_each_theorem_counts(self):
        rows, out = grade({"ada.ctea": DONE, "bob.ctea": FIRST, "cy.ctea": "", "dee.ctea": HANDED_OUT}, "--details")
        self.assertEqual([rows[f"{name}.ctea"]["total"] for name in ("ada", "bob", "cy", "dee")], ["2", "1", "0", "0"])
        self.assertEqual((rows["bob.ctea"]["first"], rows["bob.ctea"]["second"]), ("1", "0"))
        self.assertIn("second: incomplete", out)
        self.assertIn("first: missing", out)

    def test_changes_to_the_assignment_earn_nothing(self):
        rows, _ = grade({
            "axiom.ctea": DONE.replace("theorem first", "axiom cheat : False\n\ntheorem first"),
            "definition.ctea": DONE.replace(":= P /\\ Q", ":= P /\\ (P /\\ Q)"),
            "import.ctea": DONE.replace("logic fol\n", "logic fol\nimport std/prop.ctea\n"),
            "statement.ctea": DONE.replace("theorem second (P : Prop) : P -> P", "theorem second (P : Prop) : P -> P -> P"),
        })
        self.assertEqual(
            {name: row["total"] for name, row in rows.items()},
            {"axiom.ctea": "0", "definition.ctea": "0", "import.ctea": "0", "statement.ctea": "1"},
        )
        self.assertIn("definition", rows["definition.ctea"]["problems"])

    def test_a_section_brings_its_rules(self):
        banned = DONE.replace("exact h.left", "obtain p q := h\n  exact p")
        rows, _ = grade({"a.ctea": banned}, "--course", str(COURSE), "--section", "ch01")
        self.assertEqual((rows["a.ctea"]["first"], rows["a.ctea"]["second"]), ("0", "1"))


if __name__ == "__main__":
    unittest.main()
