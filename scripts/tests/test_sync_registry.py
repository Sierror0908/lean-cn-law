"""Unit tests for scripts/sync_registry.py."""

from __future__ import annotations

import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import sync_registry  # noqa: E402


class SyncRegistryTests(unittest.TestCase):
    def test_bad_snapshot_markers_fail_closed(self) -> None:
        start, end = sync_registry.PORTAL_PROGRESS_START, sync_registry.PORTAL_PROGRESS_END
        for text in (start, end, end + start, start + start + end, start + end + end):
            with self.subTest(text=text), self.assertRaises(ValueError):
                sync_registry.replace_marker_block(text, start, end, "new", "index.html")

    def test_topic_and_snapshot_lifecycle(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for rel in ("corpus/manifest.json", "reports/skeleton_audit.json", "results/summary.json"):
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("{}", encoding="utf-8")
            lean = root / "CnLaw"
            lean.mkdir()
            audit = lean / "AxiomAudit.lean"
            audit.touch()
            registry = root / "CnLaw.lean"
            registry.write_text(sync_registry.render_cnlaw_root(root), encoding="utf-8")
            files = ("README.md", "README_EN.md", "docs/STATUS.md", "docs/en/STATUS.md",
                     "site/index.html", "site/en/index.html")
            original = {}
            for rel in files:
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((ROOT / rel).read_bytes())
                original[rel] = path.read_bytes()

            # Two independent contributions before the next snapshot refresh.
            for name in ("First", "Second"):
                (lean / f"{name}.lean").touch()
                audit.write_text(audit.read_text() + f"#print axioms {name}\n", encoding="utf-8")
                self.assertEqual(sync_registry.check_topic(root), 1)
                registry.write_text(sync_registry.render_cnlaw_root(root), encoding="utf-8")
                self.assertEqual(sync_registry.check_topic(root), 0)
                self.assertEqual({rel: (root / rel).read_bytes() for rel in files}, original)

            def base_file(args, cwd):
                return original[args[-1].split(":", 1)[1]]

            with patch.object(sync_registry.subprocess, "check_output", side_effect=base_file):
                portal = root / "site/index.html"
                portal.write_bytes(b"intro\n" + original["site/index.html"])
                self.assertEqual(sync_registry.check_topic(root, base="base"), 0)
                marker = sync_registry.PORTAL_PROGRESS_START.encode()
                portal.write_bytes(portal.read_bytes().replace(marker, marker + b"bad"))
                with self.assertRaisesRegex(ValueError, "Restore"):
                    sync_registry.check_topic(root, base="base")
                self.assertEqual(sync_registry.run_sync(sync_imports=False, sync_status=True,
                                                        check=False, root=root), 0)
                self.assertTrue(portal.read_bytes().startswith(b"intro\n"))
                self.assertEqual(sync_registry.check_topic(root, base="base"), 0)
                self.assertEqual(sync_registry.run_sync(sync_imports=True, sync_status=True,
                                                        check=True, root=root), 0)
                self.assertIn("5 / 2**", (root / "docs/en/STATUS.md").read_text(encoding="utf-8"))
                portal.unlink()
                with self.assertRaises(FileNotFoundError):
                    sync_registry.check_topic(root)

    def test_discover_cnlaw_modules_excludes_axiom_audit_and_part_shards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            for rel in (
                "CnLaw/Kernel/Basic.lean",
                "CnLaw/Kernel/Norm.lean",
                "CnLaw/Generated/CompanyLaw.lean",
                "CnLaw/Generated/CompanyLaw/Part001.lean",
                "CnLaw/CivilCode.lean",
                "CnLaw/Semantics/Bankruptcy.lean",
                "CnLaw/AxiomAudit.lean",
            ):
                p = base / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("-- stub\n", encoding="utf-8")

            mods = sync_registry.discover_cnlaw_modules(base)
            self.assertEqual(
                mods,
                [
                    "CnLaw.Kernel.Basic",
                    "CnLaw.Kernel.Norm",
                    "CnLaw.Generated.CompanyLaw",
                    "CnLaw.CivilCode",
                    "CnLaw.Semantics.Bankruptcy",
                ],
            )

    def test_replace_marker_block_is_idempotent(self) -> None:
        doc = "Intro\n<!-- status:start -->\nold\n<!-- status:end -->\nOutro\n"
        out1 = sync_registry.replace_marker_block(
            doc, sync_registry.STATUS_START, sync_registry.STATUS_END, "new table", "test.md"
        )
        out2 = sync_registry.replace_marker_block(
            out1, sync_registry.STATUS_START, sync_registry.STATUS_END, "new table", "test.md"
        )
        self.assertEqual(out1, out2)
        self.assertIn("new table", out1)
        self.assertNotIn("old", out1)

    def test_live_repository_metrics_parse_cleanly(self) -> None:
        metrics = sync_registry.collect_live_metrics(ROOT)
        self.assertGreaterEqual(metrics["corpora_count"], 70)
        self.assertGreaterEqual(metrics["distinct_national_laws"], 15)
        self.assertGreaterEqual(metrics["numbered_articles"], 3500)
        self.assertGreaterEqual(metrics["audited_theorems"], 1700)
        self.assertEqual(sync_registry.render_progress_bar(1.0), "██████████")
        self.assertEqual(sync_registry.render_progress_bar(0.0), "░░░░░░░░░░")
        self.assertEqual(sync_registry.render_progress_bar(0.03), "█░░░░░░░░░")
        zh_block = sync_registry.render_readme_summary_zh(metrics)
        en_block = sync_registry.render_readme_summary_en(metrics)
        zh_portal = sync_registry.render_portal_progress_html(metrics, lang="zh")
        en_portal = sync_registry.render_portal_progress_html(metrics, lang="en")
        self.assertIsNotNone(metrics["national_skeleton"])
        self.assertIsNotNone(metrics["national_norms"])
        self.assertGreaterEqual(metrics["national_audited_theorems"], 2000)
        self.assertGreater(metrics["national_norm_audited_theorems"], 0)
        self.assertLess(metrics["national_norm_audited_theorems"], metrics["national_audited_theorems"])
        self.assertIn("全国法律体系全网体检", zh_block)
        self.assertIn("全量法条规范结构化编译", zh_block)
        self.assertIn("漏洞发现与法学复核", zh_block)
        self.assertIn("National Statute System Audit", en_block)
        self.assertIn("National Structured Norm Compilation", en_block)
        self.assertIn("Findings & Legal Review", en_block)
        norms_str = f"{metrics['national_norms']['totals']['norms_compiled']:,}"
        self.assertIn(norms_str, zh_portal)
        self.assertIn(norms_str, en_portal)

    def test_optional_national_json_fallbacks(self) -> None:
        base = sync_registry.collect_live_metrics(ROOT)
        norm_thms_str = f"{base['national_norm_audited_theorems']:,}"
        total_thms_str = f"{base['national_audited_theorems']:,}"

        no_skel = dict(base, national_skeleton=None)
        en_no_skel = sync_registry.render_readme_summary_en(no_skel)
        portal_no_skel = sync_registry.render_portal_progress_html(no_skel, lang="en")
        status_no_skel = sync_registry.render_status_table_zh(no_skel)
        self.assertIn("deterministic static audit and dual-model semantic sweep", en_no_skel)
        self.assertIn("static diagnostics and dual-model semantic sweep", portal_no_skel)
        self.assertIn(f"{norm_thms_str} path/count theorems", en_no_skel)
        self.assertIn(f"{norm_thms_str} 条定理", status_no_skel)
        self.assertNotIn(f"{total_thms_str} path/count theorems", en_no_skel)

        no_sem = dict(base, semantic_300=None)
        en_no_sem = sync_registry.render_readme_summary_en(no_sem)
        self.assertIn("zero-LLM static audit and Lean 4 structural skeleton compilation", en_no_sem)
        self.assertNotIn(", and Lean 4 structural skeleton", en_no_sem)

        no_norms = dict(base, national_norms=None)
        self.assertNotIn("National Structured Norm Compilation", sync_registry.render_readme_summary_en(no_norms))
        self.assertNotIn("全量法条规范结构化编译", sync_registry.render_portal_progress_html(no_norms, lang="zh"))


if __name__ == "__main__":
    unittest.main()
