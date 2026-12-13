"""Unit tests for the bounded pre-#1864 Semantics conformance transition window."""
from datetime import date
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_semantics_conformance as conformance


class SemanticsConformanceTransitionTests(unittest.TestCase):
    def _write_manifest(self, root: Path, payload: dict) -> Path:
        path = root / "transition.json"
        path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return path

    def test_committed_manifest_is_valid_and_excludes_negative_control(self) -> None:
        config = conformance.load_transition_config()
        self.assertIsNotNone(config)
        assert config is not None
        self.assertIn(1856, config["excluded_negative_controls"])
        self.assertNotIn(1856, config["grandfathered_prs"])
        self.assertIn(1806, config["grandfathered_prs"])
        self.assertIn(1868, config["grandfathered_prs"])
        self.assertTrue(all(pr < 1920 for pr in config["grandfathered_prs"]))
        self.assertGreaterEqual(date.fromisoformat(config["expires_on"]), date(2026, 12, 14))

    def test_is_grandfathered_pr_bounds_and_auto_expiry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            manifest = self._write_manifest(
                Path(tmp),
                {
                    "expires_on": "2026-12-20",
                    "excluded_negative_controls": [1856],
                    "grandfathered_prs": [1806, 1868],
                },
            )
            self.assertEqual(
                conformance.is_grandfathered_pr(1868, today=date(2026, 12, 14), manifest_path=manifest),
                (True, "2026-12-20"),
            )
            self.assertEqual(
                conformance.is_grandfathered_pr(1868, today=date(2026, 12, 20), manifest_path=manifest),
                (True, "2026-12-20"),
            )
            # Auto-restores strict enforcement the day after expires_on.
            self.assertEqual(
                conformance.is_grandfathered_pr(1868, today=date(2026, 12, 21), manifest_path=manifest),
                (False, None),
            )
            # Post-#1864 PRs, negative controls, and local runs stay strict.
            self.assertEqual(
                conformance.is_grandfathered_pr(1927, today=date(2026, 12, 14), manifest_path=manifest),
                (False, None),
            )
            self.assertEqual(
                conformance.is_grandfathered_pr(1856, today=date(2026, 12, 14), manifest_path=manifest),
                (False, None),
            )
            self.assertEqual(
                conformance.is_grandfathered_pr(None, today=date(2026, 12, 14), manifest_path=manifest),
                (False, None),
            )
            # Removing the manifest immediately restores full strictness.
            manifest.unlink()
            self.assertEqual(
                conformance.is_grandfathered_pr(1868, today=date(2026, 12, 14), manifest_path=manifest),
                (False, None),
            )

    def test_overlap_between_grandfathered_and_excluded_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            manifest = self._write_manifest(
                Path(tmp),
                {
                    "expires_on": "2026-12-20",
                    "excluded_negative_controls": [1856],
                    "grandfathered_prs": [1856, 1868],
                },
            )
            with self.assertRaises(ValueError):
                conformance.load_transition_config(manifest)

    def test_detect_pr_number_from_cli_and_github_event(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            event_file = Path(tmp) / "event.json"
            event_file.write_text(json.dumps({"pull_request": {"number": 1806}}), encoding="utf-8")
            self.assertEqual(
                conformance.detect_pr_number(
                    None,
                    {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_EVENT_PATH": str(event_file)},
                ),
                1806,
            )
            # Explicit CLI flag overrides environment.
            self.assertEqual(
                conformance.detect_pr_number(
                    1868,
                    {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_EVENT_PATH": str(event_file)},
                ),
                1868,
            )
            # Non-PR events fail closed to strict mode (None).
            self.assertIsNone(
                conformance.detect_pr_number(
                    None,
                    {"GITHUB_EVENT_NAME": "push", "GITHUB_EVENT_PATH": str(event_file)},
                )
            )
            self.assertIsNone(
                conformance.detect_pr_number(
                    None,
                    {"GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_EVENT_PATH": str(event_file)},
                )
            )
            # Malformed event JSON fails closed.
            bad_file = Path(tmp) / "bad.json"
            bad_file.write_text("{not-json", encoding="utf-8")
            self.assertIsNone(
                conformance.detect_pr_number(
                    None,
                    {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_EVENT_PATH": str(bad_file)},
                )
            )
            # Boolean PR number fails closed.
            bool_file = Path(tmp) / "bool.json"
            bool_file.write_text(json.dumps({"pull_request": {"number": True}}), encoding="utf-8")
            self.assertIsNone(
                conformance.detect_pr_number(
                    None,
                    {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_EVENT_PATH": str(bool_file)},
                )
            )

    def test_main_enforces_scripts_lean_strictly_even_for_grandfathered_pr(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            manifest = self._write_manifest(
                Path(tmp),
                {
                    "expires_on": "2026-12-20",
                    "excluded_negative_controls": [1856],
                    "grandfathered_prs": [1868],
                },
            )
            with (
                patch.object(conformance, "scripts_lean_violations", return_value=["scripts/bad.lean"]),
                self.assertRaises(SystemExit) as ctx,
            ):
                conformance.main([
                    "--base", "HEAD~1",
                    "--pr-number", "1868",
                    "--transition-manifest", str(manifest),
                ])
            self.assertIn("scripts/bad.lean", str(ctx.exception))

    def test_main_uses_advisory_mode_only_for_grandfathered_pr_and_strict_otherwise(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = self._write_manifest(
                root,
                {
                    "expires_on": "2099-12-31",
                    "excluded_negative_controls": [1856],
                    "grandfathered_prs": [1868],
                },
            )
            summary_file = root / "summary.md"
            captured_drivers: list[str] = []

            def fake_run(cmd, **kwargs):
                if cmd[:3] == ["lake", "env", "lean"]:
                    captured_drivers.append(Path(cmd[3]).read_text(encoding="utf-8"))
                    if kwargs.get("stdout") == subprocess.PIPE:
                        return subprocess.CompletedProcess(
                            cmd,
                            0,
                            stdout=(
                                "ARCHITECTURE REVIEW CnLaw.Semantics.Demo: 2 issue(s)\n"
                                "ERROR Demo.a: unclassified authored declaration\n"
                                "ERROR Demo.b: theorem statement has no bound legal model\n"
                                "Semantics architecture: 1 module(s), 2 structural issue(s) (not a legal verdict)\n"
                            ),
                        )
                return subprocess.CompletedProcess(cmd, 0)

            buf = io.StringIO()
            with (
                patch.object(conformance, "scripts_lean_violations", return_value=[]),
                patch.object(conformance, "changed_modules", return_value=["CnLaw.Semantics.Demo"]),
                patch.object(conformance.subprocess, "run", side_effect=fake_run),
                patch.dict("os.environ", {"GITHUB_STEP_SUMMARY": str(summary_file)}, clear=False),
                patch.object(sys, "stdout", buf),
            ):
                rc_grandfathered = conformance.main([
                    "--base", "HEAD~1",
                    "--pr-number", "1868",
                    "--transition-manifest", str(manifest),
                ])
                rc_strict = conformance.main([
                    "--base", "HEAD~1",
                    "--pr-number", "1927",
                    "--transition-manifest", str(manifest),
                ])

            self.assertEqual(rc_grandfathered, 0)
            self.assertEqual(rc_strict, 0)
            self.assertEqual(len(captured_drivers), 2)
            self.assertIn('#eval auditSemantics ["CnLaw.Semantics.Demo"] "." true', captured_drivers[0])
            self.assertNotIn('"." true', captured_drivers[1])
            self.assertIn("::warning::Pre-#1864 grandfathered PR #1868: 2 Semantics conformance", buf.getvalue())
            self.assertIn("PR #1868", summary_file.read_text(encoding="utf-8"))

    def test_main_still_fails_when_lean_compile_fails_for_grandfathered_pr(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            manifest = self._write_manifest(
                Path(tmp),
                {
                    "expires_on": "2099-12-31",
                    "excluded_negative_controls": [1856],
                    "grandfathered_prs": [1868],
                },
            )

            def fake_run(cmd, **kwargs):
                if cmd[:3] == ["lake", "env", "lean"]:
                    return subprocess.CompletedProcess(cmd, 1, stdout="fatal type error\n")
                return subprocess.CompletedProcess(cmd, 0)

            buf = io.StringIO()
            with (
                patch.object(conformance, "scripts_lean_violations", return_value=[]),
                patch.object(conformance, "changed_modules", return_value=["CnLaw.Semantics.Demo"]),
                patch.object(conformance.subprocess, "run", side_effect=fake_run),
                patch.object(sys, "stdout", buf),
                self.assertRaises(subprocess.CalledProcessError),
            ):
                conformance.main([
                    "--base", "HEAD~1",
                    "--pr-number", "1868",
                    "--transition-manifest", str(manifest),
                ])
            self.assertIn("fatal type error", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
