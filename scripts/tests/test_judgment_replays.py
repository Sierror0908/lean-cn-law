import contextlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify


class JudgmentReplayTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.directory = self.root / "scripts" / "judgments"
        patch_root = patch.object(verify, "ROOT", self.root)
        patch_root.start()
        self.addCleanup(patch_root.stop)

    def test_discovers_only_direct_files_in_filename_order(self):
        self.assertEqual(verify.judgment_replays(), [])
        self.directory.mkdir(parents=True)
        self.assertEqual(verify.judgment_replays(), [])
        (self.directory / "subdir.lean").mkdir()
        (self.directory / "subdir.lean" / "nested.lean").touch()
        for name in ("third.lean", "second's case.lean", "first.lean", "source.md"):
            (self.directory / name).touch()
        self.assertEqual([p.name for p in verify.judgment_replays()],
                         ["first.lean", "second's case.lean", "third.lean"])

    def test_property_replay_is_run_but_synthetic_proof_sources_are_not(self):
        replay = self.root / "Tests/Judgments/PropertyOvercharge.lean"
        fixture = self.root / "tests/fixtures/review-proof/CnLaw/Fixture.lean"
        # A checkout may create tests/ for fixtures before Tests/Judgments/.
        for path in (fixture, replay):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        self.assertEqual([p.as_posix() for p in verify.judgment_replays()], [replay.as_posix()])

    def test_property_replay_alias_uses_the_stored_directory_spelling(self):
        # Simulate both lookups succeeding on case-sensitive CI, too.
        for rel in verify.PROPERTY_REPLAY_PATHS:
            with self.subTest(rel=rel), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                for candidate in verify.PROPERTY_REPLAY_PATHS:
                    (root / candidate).parent.parent.mkdir(exist_ok=True)
                replay = root / rel
                replay.parent.mkdir()
                replay.touch()
                with patch.object(verify, "ROOT", root), patch.object(Path, "is_file", return_value=True), \
                        patch.object(Path, "samefile", return_value=True):
                    paths = verify.judgment_replays()
                self.assertEqual([p.relative_to(root).as_posix() for p in paths], [rel])

    def test_distinct_property_replay_files_are_rejected(self):
        # Use different names so even a case-insensitive volume can hold both.
        paths = ("tests/current/PropertyOvercharge.lean", "Tests/legacy/PropertyOvercharge.lean")
        for rel in paths:
            replay = self.root / rel
            replay.parent.mkdir(parents=True)
            replay.touch()
        with patch.object(verify, "PROPERTY_REPLAY_PATHS", paths):
            with self.assertRaisesRegex(RuntimeError, "Duplicate PropertyOvercharge"):
                verify.judgment_replays()

    def test_migrated_property_replay_is_executed_exactly_once(self):
        rel = "tests/judgments/PropertyOvercharge.lean"
        replay = self.root / rel
        replay.parent.mkdir(parents=True)
        replay.touch()
        (replay.parent / "Unregistered.lean").touch()
        with patch.object(verify, "run_cmd") as run:
            verify.run_judgment_replays(verify.judgment_replays())
        run.assert_called_once_with(verify.lean_cmd(f"lake env lean --run {rel}"), cwd=self.root)

    def test_replays_are_scanned_for_forbidden_proofs(self):
        (self.root / "CnLaw.lean").touch()
        (self.root / "Main.lean").touch()
        self.directory.mkdir(parents=True)
        case = self.directory / "case.lean"
        for forbidden in ("sorry", "admit", "native_decide", "axiom unverified : True"):
            with self.subTest(forbidden=forbidden):
                case.write_text(forbidden, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, "case.lean"):
                    verify.check_no_sorry_or_custom_axiom([case])

    def test_block_comments_separate_replay_tokens(self):
        (self.root / "CnLaw.lean").touch()
        (self.root / "Main.lean").touch()
        self.directory.mkdir(parents=True)
        case = self.directory / "comment.lean"
        for declaration in (
            "example : False := by/- pending -/sorry",
            "example : False := by/- a /- nested -/ comment -/admit",
            "example : 1 = 1 := by/- a -//- b -/native_decide",
            "axiom/- premise -/unverified : True",
        ):
            with self.subTest(declaration=declaration):
                case.write_text(declaration + "\ndef main : IO UInt32 := pure 0\n", encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, "comment.lean"):
                    verify.check_no_sorry_or_custom_axiom([case])

    def test_block_comments_do_not_fabricate_forbidden_tokens(self):
        source = (
            "def so (n : Nat) := n\n"
            "def replay (rry : Nat) := so/- nested /- admit -/ comment -/rry\n"
            'def note := "/- sorry -/"\n'
            "example : True := by/- native_decide\naxiom a : True -/exact True.intro\n"
        )
        cleaned = verify.strip_lean_comments_and_strings(source)
        self.assertIn(":= so rry", cleaned)
        self.assertEqual(cleaned.count("\n"), source.count("\n"))
        self.assertNotRegex(cleaned, r"\b(sorry|admit|native_decide|axiom)\b")

    def prepare_lean_fixture(self):
        self.directory.mkdir(parents=True)
        (self.root / "lean-toolchain").write_bytes(
            (Path(__file__).resolve().parents[2] / "lean-toolchain").read_bytes()
        )
        (self.root / "lakefile.toml").write_text('name = "ReplayFixture"\n', encoding="utf-8")

    @unittest.skipUnless(shutil.which("lake") or (Path.home() / ".elan/bin/lake").exists(),
                         "Lean toolchain required")
    def test_native_parser_rejects_a_public_replay_theorem(self):
        self.directory.mkdir(parents=True)
        path = self.directory / "public.lean"
        literal = json.dumps(verify.lean_file_path(path), ensure_ascii=False)
        query = (
            "run_cmd do\n"
            f"  liftIO <| CnLawAudit.checkReplayDeclarations (← getEnv) #[{literal}]\n"
            '  liftIO <| IO.println "true"'
        )
        path.write_text("private theorem helper : True := True.intro\n"
                        "example : True := helper\n", encoding="utf-8")
        output = io.StringIO()
        project = Path(__file__).resolve().parents[2]
        with patch.object(verify, "ROOT", project), contextlib.redirect_stdout(output):
            self.assertIs(verify.run_native_inventory_query(query), True)
            path.write_text("@[simp] theorem\n witness : True := True.intro\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                verify.run_native_inventory_query(query)
        self.assertIn("public theorem in judgment replay", output.getvalue())

    @unittest.skipUnless(shutil.which("lake") or (Path.home() / ".elan/bin/lake").exists(),
                         "Lean toolchain required")
    def test_stops_after_first_real_lean_failure(self):
        self.prepare_lean_fixture()
        examples = (("01-pass.lean", 0), ("02-disagree's case.lean", 1), ("03-later.lean", 0))
        for name, result in examples:
            (self.directory / name).write_text(
                f"def main : IO UInt32 := do\n  IO.println \"ran: {name}\"\n  return {result}\n",
                encoding="utf-8",
            )
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            with self.assertRaisesRegex(RuntimeError, "Judgment replay failed: .*02-disagree"):
                verify.run_judgment_replays(verify.judgment_replays())
        self.assertIn("ran: 01-pass.lean", output.getvalue())
        self.assertIn("ran: 02-disagree", output.getvalue())
        self.assertNotIn("03-later", output.getvalue())


if __name__ == "__main__":
    unittest.main()
