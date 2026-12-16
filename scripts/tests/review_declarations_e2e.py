"""Explicit Lean tests, including cold and changed modules outside CnLaw.lean.

Run python scripts/tests/review_declarations_e2e.py. No caller prebuild is needed.
"""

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

    def test_model_module_outside_umbrella_is_built_and_refreshed(self):
        root = self.module.parent
        path = root / "CnLaw/Semantics/Extra.lean"
        path.parent.mkdir(parents=True)
        source = "def extra : Nat := 7\ntheorem extra_ok : extra = extra := rfl\n"
        path.write_text(source, encoding="utf-8")
        self.module.write_text("", encoding="utf-8")
        name = "CnLaw.Semantics.Extra"
        self.assertEqual(review_declarations.collect(["extra_ok"]), {})
        self.assertFalse((root / ".lake/build/lib/lean/CnLaw/Semantics/Extra.olean").exists())
        graph = review_declarations.collect(["extra_ok"], modules=[name])
        self.assertEqual(graph["extra_ok"]["deps"], ["extra"])
        self.assertEqual(review_declarations.collect([], modules=[name], anchors=["extra"]),
                         {"extra": graph["extra"]})
        with self.assertRaises(RuntimeError):
            review_declarations.collect(["extra"], modules=[name], anchors=["extra"])
        with self.assertRaises(RuntimeError):
            review_declarations.collect(["extra_ok"], modules=["CnLaw.Semantics.Unknown"])
        # Snapshot is another direct caller. Rebuild the edited module rather
        # than reading the .olean produced by the preceding collect call.
        path.write_text(source.replace(":= 7", ":= 8"), encoding="utf-8")
        data = {"edition": "fixture", "groups": [[dict(
            id="outside", edition="fixture", aliases=[], other=[], title="Synthetic module",
            theorems=["extra_ok"], evidence=dict(files=[], sources=[["fixture", "outside"]],
                                                theorems=["extra_ok"]))]]}
        current = review_impact.snapshot(data, "after", lean=True, modules=[name], anchors=["extra"])
        changed = current["declarations"]
        self.assertEqual(graph["extra_ok"], changed["extra_ok"])
        self.assertNotEqual(graph["extra"]["value"], changed["extra"]["value"])
        self.assertEqual(review_impact.declaration_changes(graph, changed)[1]["extra_ok"],
                         ["extra_ok", "extra"])
        self.assertEqual(review_declarations.collect(["extra_ok"], modules=[name]), changed)
        # A broken edit must fail even though a usable old .olean still exists.
        path.write_text(source.replace(":= 7", ':= "not a Nat"'), encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "Lean declaration extraction failed") as failure:
            review_declarations.collect(["extra_ok"], modules=[name])
        self.assertIn("Extra.lean", str(failure.exception))

    def test_art97_compiles_with_changed_premise_or_window(self):
        source = (ROOT / "CnLaw/Findings/NationalAudit/Social.lean").read_text(encoding="utf-8")
        ns = "CnLaw.Findings.NationalAudit.Social."
        name = "laborContract_art97_month_boundary"
        root = ns + name
        window = ns + "inArt82DoubleWageWindow"
        baseline = self.collect(source, root)
        self.assertIn(window, baseline[root]["deps"])
        old_sig = name + " (hireMonth : Nat) :"
        self.assertEqual(source.count(old_sig), 1, f"Expected exactly 1 occurrence of {old_sig!r} in Social.lean")
        premise = source.replace(old_sig, name +
                                 " (hireMonth : Nat) (_h : hireMonth < 2007 * 12 + 1) :")
        changed = self.collect(premise, root)
        self.assertNotEqual(baseline[root]["type"], changed[root]["type"])
        self.assertEqual(review_impact.declaration_changes(baseline, changed)[1][root], [root])
        old_window = "hireMonth + 1 ≤ m"
        self.assertEqual(source.count(old_window), 1, f"Expected exactly 1 occurrence of {old_window!r} in Social.lean")
        changed = self.collect(source.replace(old_window, "hireMonth + 1 < m"), root)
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
