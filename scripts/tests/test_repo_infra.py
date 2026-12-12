#!/usr/bin/env python3
"""Unit tests for repository scalability & governance infrastructure."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import build_site  # noqa: E402


class RepoInfraTests(unittest.TestCase):
    def test_compute_repo_metrics_consistent(self) -> None:
        m = build_site.compute_repo_metrics()
        self.assertGreaterEqual(m["total_corpora"], 39)
        self.assertGreaterEqual(m["total_theorems"], 246)
        self.assertEqual(m["v02_theorems"], m["total_theorems"] - build_site.PHASE1_THEOREMS)
        self.assertEqual(m["v02_corpora"], m["total_corpora"] - build_site.PHASE1_CORPORA)
        self.assertEqual(m["v02_articles"], m["total_articles"] - build_site.PHASE1_ARTICLES)
        self.assertEqual(m["v02_refs"], m["live_refs"] - build_site.PHASE1_REFS)
        self.assertEqual(m["bankruptcy_total"], m["bankruptcy_semantic"] + m["bankruptcy_structure"])
        self.assertEqual(m["bankruptcy_structure"], 6)
        self.assertGreaterEqual(m["lean_files"], 53)

    def test_skeleton_proofs_chunked_without_max_rec_depth(self) -> None:
        skel = (ROOT / "CnLaw" / "Generated" / "SkeletonProofs.lean").read_text(encoding="utf-8")
        self.assertNotIn("maxRecDepth", skel)
        self.assertIn("resolvedRefs_chunk_0", skel)
        self.assertIn("allRefsOk_append", skel)
        self.assertIn("sections_chunk_0", skel)
        self.assertIn("articlesContiguousFrom_append", skel)
        self.assertIn("articlesContiguousFrom_go_append", skel)

    def test_company_law_cross_statute_ref_extracted(self) -> None:
        skel = (ROOT / "CnLaw" / "Generated" / "SkeletonProofs.lean").read_text(encoding="utf-8")
        self.assertTrue(
            any(
                "sec := CnLaw.Generated.EcologicalTortInterp.sec_14," in line
                and "sec := CnLaw.Generated.CompanyLaw.sec_21," in line
                for line in skel.splitlines()
            ),
            "Missing EcologicalTortInterp.sec_14 -> CompanyLaw.sec_21 edge in SkeletonProofs.lean",
        )

    def test_phase3_report_routes_only_stage3_text(self) -> None:
        from tempfile import TemporaryDirectory
        from unittest.mock import patch

        with TemporaryDirectory() as tmp:
            sandbox = Path(tmp)
            for lang, base in (("zh", sandbox / "docs"), ("en", sandbox / "docs" / "en")):
                base.mkdir(parents=True, exist_ok=True)
                for name in ("findings-for-public.md", "amendment-proposals.md", "legal-mapping.md"):
                    (base / name).write_text(
                        "## Earlier material\n\n<!-- phase:v0.2 -->\n\nOld material\n"
                        f"\n<!-- phase:v0.3 -->\n\n## Stage III {name} ({lang})\n", encoding="utf-8",
                    )
            with patch.object(build_site, "ROOT", sandbox):
                for lang in ("zh", "en"):
                    rendered = build_site.render_phase3_research(lang)
                    self.assertNotIn("Earlier material", rendered)
                    self.assertNotIn("Old material", rendered)
                    for name in ("findings-for-public.md", "amendment-proposals.md", "legal-mapping.md"):
                        self.assertIn(f"Stage III {name} ({lang})", rendered)

                # Sharded docs/{,en/}mapping/<dept>/<topic>.md entries render automatically in phase-3.html
                for lang, mdir in (("zh", sandbox / "docs/mapping/civil-commercial"), ("en", sandbox / "docs/en/mapping/civil-commercial")):
                    mdir.mkdir(parents=True, exist_ok=True)
                    (mdir / "demo.md").write_text(
                        f"# Shard Header\n\n## Sharded Civil Entry ({lang})\n\nBody text.\n",
                        encoding="utf-8",
                    )
                for lang in ("zh", "en"):
                    rendered = build_site.render_phase3_research(lang)
                    self.assertIn(f"Sharded Civil Entry ({lang})", rendered)
                    self.assertNotIn("Shard Header", rendered)

    def test_bilingual_governance_and_dev_docs_generated(self) -> None:
        for rel in (
            "docs/developer-guide.md",
            "docs/en/developer-guide.md",
            "site/docs/developer-guide.html",
            "site/en/docs/developer-guide.html",
            "docs/maintainer-playbook.md",
            "docs/en/maintainer-playbook.md",
            "site/docs/maintainer-playbook.html",
            "site/en/docs/maintainer-playbook.html",
        ):
            p = ROOT / rel
            self.assertTrue(p.exists(), f"Missing {rel}")
            self.assertNotIn(b"\r\n", p.read_bytes(), f"Unexpected CRLF in {rel}")

    def test_agents_md_remains_timeless_constitution(self) -> None:
        agents = (ROOT / "AGENTS.md").read_text(encoding="utf-8")
        # AGENTS.md should not embed volatile corpus milestone counts or local untracked paths
        self.assertNotIn("1,269", agents)
        self.assertNotIn("xhs_promo", agents)
        self.assertIn("docs/developer-guide.md", agents)
        self.assertIn("docs/maintainer-playbook.md", agents)

    def test_standard_apache_2_0_license_and_notice(self) -> None:
        license_raw = (ROOT / "LICENSE").read_bytes()
        self.assertNotIn(b"\r\n", license_raw)
        self.assertFalse(license_raw.startswith(b"\xef\xbb\xbf"))
        license_text = license_raw.decode("utf-8")
        self.assertEqual(len(license_text.splitlines()), 201)
        self.assertIn("Version 2.0, January 2004", license_text)
        self.assertIn("END OF TERMS AND CONDITIONS", license_text)
        self.assertIn("APPENDIX: How to apply the Apache License to your work.", license_text)
        self.assertIn("limitations under the License.", license_text)

        notice_text = (ROOT / "NOTICE").read_text(encoding="utf-8")
        self.assertIn("Apache License", notice_text)
        self.assertIn("《中华人民共和国著作权法》第五条第（一）项", notice_text)


if __name__ == "__main__":
    unittest.main()
