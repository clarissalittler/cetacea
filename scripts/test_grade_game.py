#!/usr/bin/env python3
"""Tests of scripts/grade_game.py on honest and dishonest submissions."""

import csv
import subprocess
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path

GRADER = Path(__file__).resolve().parent / "grade_game.py"
HEADER = "-- Number Worlds\n-- Name: {}\nlogic fol_nat\nimport std/numbers.ctea\n\n"
HONEST = """\
theorem refl_first (x q : Nat) : 37 * x + q = 37 * x + q := by
  refl

theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero =>
      rewrite add_zero
      refl
  | succ k ih =>
      rewrite add_succ
      rewrite ih
      refl
"""


def grade(files: dict[str, str], *arguments: str, zipped: bool = False) -> tuple[list[dict], str]:
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder) / "in"
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        target = root
        if zipped:
            target = Path(folder) / "in.zip"
            with zipfile.ZipFile(target, "w") as archive:
                for name in files:
                    archive.write(root / name, name)
        table = Path(folder) / "out.csv"
        done = subprocess.run(
            [sys.executable, str(GRADER), str(target), "--csv", str(table), "--details", *arguments],
            capture_output=True, text=True, check=True,
        )
        with table.open(encoding="utf-8", newline="") as rows:
            return list(csv.DictReader(rows)), done.stdout


class Grading(unittest.TestCase):
    def test_counts_by_world_in_folders_and_zips(self):
        files = {"1-2 - Ada - Jan 5/number-worlds.ctea": HEADER.format("Ada") + HONEST, "notes.pdf": ""}
        for zipped in (False, True):
            [row], _ = grade(files, "--worlds", "tutorial,addition", zipped=zipped)
            self.assertEqual(
                (row["name"], row["tutorial"], row["addition"], row["total"], row["out of"]),
                ("Ada", "1", "1", "2", "13"),
            )

    def test_only_proofs_of_the_real_statements_count(self):
        cheats = [
            # A different statement under the right name.
            "theorem zero_add : True := by\n  refl\n",
            "theorem zero_add (n : Nat) : 0 + n = n := by\n  sorry\n",
            "axiom cheat (n : Nat) : 0 + n = n\ntheorem zero_add (n : Nat) : 0 + n = n := by\n  rewrite cheat\n  refl\n",
            # Not available on this level, or circular.
            "theorem zero_add (n : Nat) : 0 + n = n := by\n  simp\n",
            "theorem zero_add (n : Nat) : 0 + n = n := by\n  rewrite zero_add\n  refl\n",
            "theorem zero_add (n : Nat) : 0 + n = n := by\n  rewrite add_comm\n  rewrite add_zero\n  refl\n",
            # The computing mode would accept this.
            "theorem zero_add (n : Nat) : 0 + n = n := by\n  refl\n",
        ]
        rows, _ = grade({f"{i}.ctea": HEADER.format(i) + cheat for i, cheat in enumerate(cheats)})
        self.assertEqual([row["total"] for row in rows], ["0"] * len(cheats))

    def test_both_games_are_graded(self):
        sets = "theorem sub_refl (A : Set Obj) : A ⊆ A := by\n  intro x hx\n  exact hx\n"
        early = "theorem compl_twice (A : Set Obj) : Aᶜᶜ = A := by\n  simp\n"
        [row], _ = grade({"set-worlds.ctea": HEADER.format("Ada") + sets + early})
        self.assertEqual((row["subsets"], row["complement"], row["out of"]), ("1", "0", "97"))
        self.assertNotIn("addition", row)
        rows, _ = grade(
            {"a.ctea": sets, "b.ctea": HEADER.format("Bo") + HONEST}, "--worlds", "subsets,addition")
        self.assertEqual([row["total"] for row in rows], ["1", "1"])

    def test_odd_files_do_not_stop_the_run(self):
        rows, _ = grade({
            "a.ctea": "",
            "b.txt": "\ufeff" + (HEADER.format("=1+1") + HONEST).replace("\n", "\r\n"),
            "c.ctea": "theorem refl_first := by\n  | | (((\n",
        })
        self.assertEqual([row["total"] for row in rows], ["0", "2", "0"])
        self.assertEqual(rows[1]["name"], "'=1+1")

    def test_a_claim_counts_once_and_only_from_the_right_side(self):
        header = "-- Name: Ada\nlogic hol\n"
        right = (
            "theorem tf_even_sum_is_false : exists a b : Int, Even(a + b) /\\ not Even(a) := by\n"
            "  exists 1\n  exists 1\n  split\n  decide\n  decide\n"
        )
        wrong = "theorem tf_even_sum : forall a b : Int, Even(a + b) -> Even(a) := by\n  intro a b h\n  decide\n"
        rows, _ = grade(
            {"a.ctea": header + right + wrong, "b.ctea": header + wrong}, "--worlds", "true_or_false"
        )
        self.assertEqual([(row["total"], row["out of"]) for row in rows], [("1", "9"), ("0", "9")])


if __name__ == "__main__":
    unittest.main()
