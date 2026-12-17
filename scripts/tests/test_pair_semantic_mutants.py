"""Regression cases for pre-sampling pairing across source revisions."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pair_semantic_mutants import pair_module

SOURCE = """def cutoff (a b : Nat) : Bool :=
  if a < b then
    if a < b then true else false
  else false
"""


class PairTests(unittest.TestCase):
    def test_move_and_repeat(self):
        result = pair_module("Trial.lean", SOURCE, "-- moved\n" + SOURCE)
        edits = [p for p in result["pairs"] if p["original"] == "<" and p["replacement"] == "≤"]
        self.assertEqual([p["ordinal"] for p in edits], [1, 2])
        for pair in edits:
            self.assertEqual(pair["before"]["line"] + 1, pair["after"]["line"])
            self.assertNotEqual(pair["before"]["fingerprint"], pair["after"]["fingerprint"])

    def test_same_size_different_declaration(self):
        with self.assertRaisesRegex(ValueError, "inventory changed"):
            pair_module("Trial.lean", SOURCE, SOURCE.replace("cutoff", "other"))

    def test_same_operation_changed_operands(self):
        line = "def cutoff (a b : Nat) : Prop := a < b\n"
        with self.assertRaisesRegex(ValueError, "changed line"):
            pair_module("Trial.lean", line, line.replace("a < b", "b < a"))

    def test_missing_repeated_edit(self):
        with self.assertRaisesRegex(ValueError, "inventory changed"):
            pair_module("Trial.lean", SOURCE, SOURCE.replace("if a < b then true else false", "true"))


class CommandTests(unittest.TestCase):
    def run_pair(self, root, module):
        script = Path(__file__).resolve().parents[1] / "pair_semantic_mutants.py"
        return subprocess.run(
            [sys.executable, str(script), root / "old", root / "new", module],
            cwd=root, env={**os.environ, "PYTHONIOENCODING": "ascii"},
            capture_output=True, check=False,
        )

    def test_rooted_paths_cannot_bypass_missing_trees(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "Trial.lean"
            source.write_text(SOURCE, encoding="utf-8")
            for path in (str(source), str(source)[len(source.drive):], r"\Trial.lean",
                         "C:Trial.lean", "../Trial.lean", r"..\Trial.lean"):
                with self.subTest(path=path):
                    result = self.run_pair(root, path)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn(b"relative Lean source path", result.stderr)
                    self.assertFalse(result.stdout)

    def test_unicode_round_trip_on_ascii_pipe(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("old", "new"):
                (root / name).mkdir()
                (root / name / "Trial.lean").write_text(SOURCE, encoding="utf-8")
            result = self.run_pair(root, "Trial.lean")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("≤", [p["replacement"] for p in json.loads(result.stdout)[0]["pairs"]])
