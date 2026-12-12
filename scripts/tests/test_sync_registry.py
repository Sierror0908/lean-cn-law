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
            (lean / "Semantics" / "CivilCommercial").mkdir(parents=True)
            (lean / "Semantics" / "Social").mkdir(parents=True)
            registry = root / "CnLaw.lean"
            audit = lean / "AxiomAudit.lean"
            registry.write_text(sync_registry.render_cnlaw_root(root), encoding="utf-8", newline="\n")
            audit.write_text(sync_registry.render_axiom_audit(root), encoding="utf-8", newline="\n")
            files = ("README.md", "README_EN.md", "docs/STATUS.md", "docs/en/STATUS.md",
                     "site/index.html", "site/en/index.html")
            original = {
                "CnLaw.lean": registry.read_bytes(),
                "CnLaw/AxiomAudit.lean": audit.read_bytes(),
            }
            for rel in files:
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((ROOT / rel).read_bytes())
                original[rel] = path.read_bytes()
            for rel in ("docs/legal-mapping.md", "docs/en/legal-mapping.md"):
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(
                    "# Mapping\n\n<!-- phase:v0.3 -->\n\n<!-- mapping-shards:start -->\n<!-- mapping-shards:end -->\n",
                    encoding="utf-8",
                    newline="\n",
                )
                original[rel] = path.read_bytes()

            def base_file(args, cwd):
                return original[args[-1].split(":", 1)[1]]

            # Two independent topic contributions before the next post-merge sync.
            # Neither touches CnLaw.lean, AxiomAudit.lean, legal-mapping.md, or the 6 dashboard snapshots.
            topic_specs = (
                ("CivilCommercial", "First", "civil-commercial", "first"),
                ("Social", "Second", "social", "second"),
            )
            with patch.object(sync_registry.subprocess, "check_output", side_effect=base_file):
                for dept, mod, slug, topic in topic_specs:
                    (lean / "Semantics" / dept / f"{mod}.lean").write_text(
                        f"namespace CnLaw.Semantics.{mod}\ntheorem {topic}_ok : True := True.intro\nend CnLaw.Semantics.{mod}\n",
                        encoding="utf-8",
                        newline="\n",
                    )
                    for lang_dir in ("docs/mapping", "docs/en/mapping"):
                        shard = root / lang_dir / slug / f"{topic}.md"
                        shard.parent.mkdir(parents=True, exist_ok=True)
                        shard.write_text(
                            f"# Shard\n\n## Topic {mod}\n\nSee [source](../../../CnLaw/Semantics/{dept}/{mod}.lean).\n",
                            encoding="utf-8",
                            newline="\n",
                        )
                    self.assertEqual(sync_registry.check_topic(root), 0)
                    self.assertEqual(sync_registry.check_topic(root, base="base"), 0)
                    self.assertEqual({rel: (root / rel).read_bytes() for rel in files}, {r: original[r] for r in files})

                # Corrupting CnLaw.lean, AxiomAudit.lean, mapping-shards, or dashboard blocks fails closed against base.
                registry.write_text("-- bad manual edit\n", encoding="utf-8", newline="\n")
                with self.assertRaisesRegex(ValueError, "Restore base CnLaw.lean"):
                    sync_registry.check_topic(root, base="base")
                registry.write_bytes(original["CnLaw.lean"])

                audit.write_text("-- bad manual audit\n", encoding="utf-8", newline="\n")
                with self.assertRaisesRegex(ValueError, "Restore base CnLaw/AxiomAudit.lean"):
                    sync_registry.check_topic(root, base="base")
                audit.write_bytes(original["CnLaw/AxiomAudit.lean"])

                zh_map = root / "docs/legal-mapping.md"
                zh_map.write_text(
                    zh_map.read_text(encoding="utf-8").replace(
                        sync_registry.MAPPING_SHARDS_START,
                        sync_registry.MAPPING_SHARDS_START + "\nbad shard edit",
                    ),
                    encoding="utf-8",
                    newline="\n",
                )
                with self.assertRaisesRegex(ValueError, "Restore base mapping-shards"):
                    sync_registry.check_topic(root, base="base")
                zh_map.write_bytes(original["docs/legal-mapping.md"])

                portal = root / "site/index.html"
                portal.write_bytes(b"intro\n" + original["site/index.html"])
                self.assertEqual(sync_registry.check_topic(root, base="base"), 0)
                marker = sync_registry.PORTAL_PROGRESS_START.encode()
                portal.write_bytes(portal.read_bytes().replace(marker, marker + b"bad"))
                with self.assertRaisesRegex(ValueError, "Restore"):
                    sync_registry.check_topic(root, base="base")

                # Full post-merge sync updates every global file cleanly in one pass.
                self.assertEqual(
                    sync_registry.run_sync(
                        sync_imports=True,
                        sync_audit=True,
                        sync_mapping=True,
                        sync_status=True,
                        check=False,
                        root=root,
                    ),
                    0,
                )
                self.assertTrue(portal.read_bytes().startswith(b"intro\n"))
                self.assertEqual(sync_registry.check_topic(root, base="base"), 0)
                self.assertEqual(
                    sync_registry.run_sync(
                        sync_imports=True,
                        sync_audit=True,
                        sync_mapping=True,
                        sync_status=True,
                        check=True,
                        root=root,
                    ),
                    0,
                )
                self.assertIn("import CnLaw.Semantics.CivilCommercial.First", registry.read_text(encoding="utf-8"))
                self.assertIn("import CnLaw.Semantics.Social.Second", registry.read_text(encoding="utf-8"))
                audit_text = audit.read_text(encoding="utf-8")
                self.assertIn("#print axioms CnLaw.Semantics.First.first_ok", audit_text)
                self.assertIn("#print axioms CnLaw.Semantics.Second.second_ok", audit_text)
                zh_map_text = zh_map.read_text(encoding="utf-8")
                self.assertIn("## Topic First", zh_map_text)
                self.assertIn("## Topic Second", zh_map_text)
                self.assertIn("[source](../CnLaw/Semantics/CivilCommercial/First.lean)", zh_map_text)
                self.assertIn("5 / 2**", (root / "docs/en/STATUS.md").read_text(encoding="utf-8"))
                portal.unlink()
                with self.assertRaises(FileNotFoundError):
                    sync_registry.check_topic(root)

    def test_discover_cnlaw_modules_post_1248_layout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            for rel in (
                "CnLaw/Kernel/Basic.lean",
                "CnLaw/Kernel/Norm.lean",
                "CnLaw/Generated/CivilCommercial/CompanyLaw.lean",
                "CnLaw/Generated/CivilCommercial/CompanyLaw/Part001.lean",
                "CnLaw/Semantics/CivilCommercial/Bankruptcy/Basic.lean",
                "CnLaw/Semantics/Social/LaborContract/Basic.lean",
                "CnLaw/Examples/ExceptionCases.lean",
                "CnLaw/Findings/NationalSweepDiscoveries.lean",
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
                    "CnLaw.Generated.CivilCommercial.CompanyLaw",
                    "CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic",
                    "CnLaw.Semantics.Social.LaborContract.Basic",
                    "CnLaw.Examples.ExceptionCases",
                    "CnLaw.Findings.NationalSweepDiscoveries",
                ],
            )

    def test_scan_public_theorems_handles_lean_scopes_and_escapes(self) -> None:
        source = """namespace Outer.Inner
section LocalSec
-- theorem commented_out : True := True.intro
/- nested /- theorem block_comment : True := True.intro -/ -/
def s := "theorem in_string : True := True.intro"
mutual
  def a : Nat := 0
end
theorem
  multiline : True := True.intro
@[simp] theorem α : True := True.intro
theorem «中文定理» : True := True.intro
theorem «a.b» : True := True.intro
theorem a.b : True := True.intro
theorem «a b'» : True := True.intro
theorem «plain» : True := True.intro
theorem _root_.TopRoot : True := True.intro
open Outer in theorem inline_open : True := True.intro
private theorem hidden : True := True.intro
end LocalSec
end Inner
theorem outer_only : True := True.intro
end Outer
"""
        self.assertEqual(
            sync_registry.scan_public_theorems_in_source(source),
            [
                "Outer.Inner.multiline",
                "Outer.Inner.α",
                "Outer.Inner.«中文定理»",
                "Outer.Inner.«a.b»",
                "Outer.Inner.a.b",
                "Outer.Inner.«a b'»",
                "Outer.Inner.plain",
                "TopRoot",
                "Outer.Inner.inline_open",
                "Outer.outer_only",
            ],
        )

    def test_live_repository_passes_isolated_topic_check(self) -> None:
        self.assertEqual(sync_registry.check_topic(ROOT), 0)

    def test_render_legal_mapping_auto_appends_markers_when_absent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            mapping = root / "docs" / "legal-mapping.md"
            mapping.parent.mkdir(parents=True, exist_ok=True)
            mapping.write_text("# Mapping\n\nExisting section.\n", encoding="utf-8", newline="\n")

            rendered_empty = sync_registry.render_legal_mapping(root, lang="zh")
            self.assertIn(sync_registry.MAPPING_SHARDS_START, rendered_empty)
            self.assertIn(sync_registry.MAPPING_SHARDS_END, rendered_empty)
            mapping.write_text(rendered_empty, encoding="utf-8", newline="\n")
            self.assertEqual(sync_registry.render_legal_mapping(root, lang="zh"), rendered_empty)

            # Now test auto-append directly when markers are absent AND a shard has content.
            mapping.write_text("# Mapping\n\nExisting section.\n", encoding="utf-8", newline="\n")
            shard = root / "docs" / "mapping" / "social" / "demo.md"
            shard.parent.mkdir(parents=True, exist_ok=True)
            shard.write_text(
                "# Social\n\n## Demo Topic\n\nSee [source](../../../CnLaw/Semantics/Social/Demo.lean).\n",
                encoding="utf-8",
                newline="\n",
            )
            rendered = sync_registry.render_legal_mapping(root, lang="zh")
            self.assertIn(sync_registry.MAPPING_SHARDS_START, rendered)
            self.assertIn("## Demo Topic", rendered)
            self.assertIn("[source](../CnLaw/Semantics/Social/Demo.lean)", rendered)
            self.assertIn(sync_registry.MAPPING_SHARDS_END, rendered)
            mapping.write_text(rendered, encoding="utf-8", newline="\n")
            self.assertEqual(sync_registry.render_legal_mapping(root, lang="zh"), rendered)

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
        self.assertGreaterEqual(metrics["distinct_total_statutes"], 90)
        self.assertEqual(metrics["deep_departments_count"], 8)
        self.assertGreaterEqual(metrics["numbered_articles"], 3500)
        self.assertGreaterEqual(metrics["audited_theorems"], 5000)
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

        # Public README and portal ledgers use plain language for general readers (zero internal jargon).
        self.assertIn("全国 300 部法律基础形式化", zh_block)
        self.assertIn("重点法规逐条精读验证", zh_block)
        self.assertIn("法律漏洞发现与专业核验", zh_block)
        self.assertIn("8 大法律部门", zh_block)
        self.assertIn("300 National Laws: Baseline Formalization", en_block)
        self.assertIn("In-Depth Statute-by-Statute Verification", en_block)
        self.assertIn("Legal Issues Found & Expert Verification", en_block)
        self.assertIn("8 major legal branches", en_block)

        for zh_pub in (zh_block, zh_portal):
            for jargon in ("语料", "模块", "核心定理", "公开定理", "结构定理", "路径定理", "sorry", "Layer-1", "Layer-2"):
                self.assertNotIn(jargon, zh_pub)
        for en_pub in (en_block, en_portal):
            for jargon in ("corpus entries", "Hohfeldian", "zero-`sorry`", "path/count theorems", "structural theorems", "Layer-1", "Layer-2"):
                self.assertNotIn(jargon, en_pub)

        norms_str = f"{metrics['national_norms']['totals']['norms_compiled']:,}"
        checks_str = f"{metrics['audited_theorems']:,}"
        self.assertIn(norms_str, zh_portal)
        self.assertIn(norms_str, en_portal)
        self.assertIn(checks_str, zh_portal)
        self.assertIn(checks_str, en_portal)

    def test_optional_national_json_fallbacks(self) -> None:
        base = sync_registry.collect_live_metrics(ROOT)
        norm_thms_str = f"{base['national_norm_audited_theorems']:,}"

        no_skel = dict(base, national_skeleton=None)
        status_no_skel = sync_registry.render_status_table_zh(no_skel)
        self.assertIn(f"{norm_thms_str} 条定理", status_no_skel)

        no_sem = dict(base, semantic_300=None)
        zh_no_sem = sync_registry.render_readme_summary_zh(no_sem)
        en_no_sem = sync_registry.render_readme_summary_en(no_sem)
        self.assertNotIn("盲审后仍有", zh_no_sem)
        self.assertNotIn("blind-screened candidates", en_no_sem)

        no_norms = dict(base, national_norms=None)
        zh_no_norms = sync_registry.render_readme_summary_zh(no_norms)
        en_no_norms = sync_registry.render_readme_summary_en(no_norms)
        self.assertIn("**100%**", zh_no_norms)
        self.assertIn("structural baseline and health checks", en_no_norms)
        self.assertNotIn("规范编译", sync_registry.render_portal_progress_html(no_norms, lang="zh"))


if __name__ == "__main__":
    unittest.main()
