"""Use real Git trees to test the scripts/ Lean source boundary."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_semantics_conformance import scripts_lean_violations


class ScriptsLeanBoundaryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q")
        self.git("config", "user.email", "test@example.invalid")
        self.git("config", "user.name", "test")
        self.write("scripts/old.lean", "def old := 1\n\ndef retained := 2\n")
        self.git("add", "scripts/old.lean")
        self.git("commit", "-qm", "legacy")
        self.base = self.git("rev-parse", "HEAD").strip()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def stage_check(self, *paths):
        self.git("add", *paths)
        self.git("commit", "-qm", "change")
        return scripts_lean_violations(self.base, self.root)

    def test_new_top_level_and_nested_lean_are_blocked(self):
        self.write("scripts/example.lean", "def hidden := 1\n")
        self.write("scripts/nested/example.lean", "def hidden := 2\n")
        self.assertEqual(self.stage_check("scripts/example.lean", "scripts/nested/example.lean"),
                         ["scripts/example.lean", "scripts/nested/example.lean"])

    def test_rewriting_legacy_lean_is_blocked(self):
        self.write("scripts/old.lean", "def retained := 3\n")
        self.assertEqual(self.stage_check("scripts/old.lean"), ["scripts/old.lean"])

    def test_migration_can_remove_legacy_code_and_add_review_module(self):
        self.write("scripts/old.lean", "def retained := 2\n")
        self.write("CnLawNormVerify/Review/Example.lean", "def old := 1\n")
        self.assertEqual(self.stage_check("scripts/old.lean", "CnLawNormVerify/Review/Example.lean"), [])

    def test_python_tools_can_change(self):
        self.write("scripts/driver.py", "print('tool')\n")
        self.assertEqual(self.stage_check("scripts/driver.py"), [])


if __name__ == "__main__":
    unittest.main()
