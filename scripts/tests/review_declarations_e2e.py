"""Explicit Lean integration tests. Run python scripts/tests/review_declarations_e2e.py."""

import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import review_declarations  # noqa: E402
import review_impact  # noqa: E402
import verify  # noqa: E402


class CompiledDeclarations(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name).resolve()
        extractor = root / review_declarations.EXTRACTOR
        extractor.parent.mkdir()
        shutil.copy(ROOT / "lean-toolchain", root)
        shutil.copy(ROOT / review_declarations.EXTRACTOR, extractor)
        (root / "lakefile.toml").write_text(
            'name = "CnLaw"\n[[lean_lib]]\nname = "CnLaw"\n', encoding="utf-8")
        self.module = root / "CnLaw.lean"
        for module in (verify, review_declarations):
            patcher = patch.object(module, "ROOT", root)
            patcher.start()
            self.addCleanup(patcher.stop)

    def collect(self, source, *roots):
        self.module.write_text(source, encoding="utf-8", newline="\n")
        return review_declarations.collect(list(roots))

    def test_art97_compiles_with_changed_premise_or_window(self):
        source = (ROOT / "CnLaw/Findings/NationalAudit/Social.lean").read_text(encoding="utf-8")
        ns = "CnLaw.Findings.NationalAudit.Social."
        name = "laborContract_art97_month_boundary"
        root = ns + name
        window = ns + "inArt82DoubleWageWindow"
        baseline = self.collect(source, root)
        self.assertIn(window, baseline[root]["deps"])
        premise = source.replace(name + " (hireMonth : Nat) :", name +
                                 " (hireMonth : Nat) (_h : hireMonth < 2007 * 12 + 1) :")
        changed = self.collect(premise, root)
        self.assertNotEqual(baseline[root]["type"], changed[root]["type"])
        self.assertEqual(review_impact.declaration_changes(baseline, changed)[1][root], [root])
        changed = self.collect(source.replace("hireMonth + 1 ≤ m", "hireMonth + 1 < m"), root)
        self.assertEqual(baseline[root], changed[root])
        self.assertNotEqual(baseline[window]["value"], changed[window]["value"])
        self.assertEqual(review_impact.declaration_changes(baseline, changed)[1][root], [root, window])

    def test_transitive_deps_and_negative_controls(self):
        src = """structure Bounds where
  low : Nat
def lower : Nat := 1
def nonTheorem : Nat := 0
def allowed (n : Nat) := lower ≤ n
theorem ok (x : Bounds) : allowed x.low → allowed x.low := by intro h; exact h
private theorem hidden : True := True.intro
theorem unrelated : True := True.intro
"""
        base = self.collect(src, "ok", "hidden", "nonTheorem", "Nat.add_comm", "missing\n#eval 0")
        self.assertNotIn("hidden", base)
        self.assertNotIn("nonTheorem", base)
        self.assertNotIn("Nat.add_comm", base)
        self.assertNotIn("unrelated", base)
        self.assertIn("Bounds.mk", base["Bounds"]["deps"])
        self.assertIn("allowed", base["ok"]["deps"])
        self.assertEqual(base["allowed"]["deps"], ["lower"])
        self.assertIsNone(base["ok"]["value"])
        cosmetic = src.replace("intro h; exact h", "exact id").replace(
            "x : Bounds", "b : Bounds").replace("x.low", "b.low")
        self.assertEqual(base, self.collect("-- comment\n" + cosmetic, "ok"))
        changed = self.collect(src.replace(":= 1", ":= 2"), "ok")
        self.assertEqual({name for name in base if base[name] != changed[name]}, {"lower"})
        with self.assertRaisesRegex(RuntimeError, "non-theorem dependency"):
            self.collect(src, "ok", "lower")
        with self.assertRaises(RuntimeError):
            self.collect(src + "\ntheorem broken : False := True.intro", "ok")


if __name__ == "__main__":
    unittest.main()
