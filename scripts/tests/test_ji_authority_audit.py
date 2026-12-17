#!/usr/bin/env python3
"""Unit tests for Stage 3 SPC/SPP judicial interpretation formal authorization audit (`scripts/ji_authority_audit.py`).

Covers:
  - Multiline/blank-line wrapped preamble extraction (`人民法院在线诉讼规则` layout)
  - Appendix (`附录`) and body-prose effective-date isolation (no cross-contamination from appended SPP docs
    or cited statutory effective dates)
  - Joint SPC+SPP issuance handling, non-standard carrier classification, and positive anomaly rules
    (issuer mismatch, effective-before-passed, effective-before-promulgated)
  - Chunked Lean certificate generation (`list_all_append`) & fail-closed tamper checks
    (orphan chunks, tampered theorem bindings, weakened predicates)
  - Offline verification of committed deliverables (`verify_committed_artifacts`) and `sync_registry` parity
"""

from __future__ import annotations

import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from china_law_mirror import encode_json_bytes  # noqa: E402
import ji_authority_audit as jaa  # noqa: E402
import judicial_links as jl  # noqa: E402
import sync_registry as sr  # noqa: E402


def _make_ji_dir(root: Path, rel_path: str, files: dict[str, str]) -> Path:
    d = root / rel_path
    d.mkdir(parents=True, exist_ok=True)
    for fn, content in files.items():
        (d / fn).write_text(content, encoding="utf-8", newline="\n")
    return d


class JiAuthorityUnitTests(unittest.TestCase):
    def test_multiline_preamble_extraction_and_fail_closed_pending(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            rel = "司法解释/最高人民法院/人民法院在线诉讼规则"
            _make_ji_dir(
                mirror,
                rel,
                {
                    "序言.md": (
                        "人民法院在线诉讼规则\n\n"
                        "（2021年5月18日最高人民法院审判委员会第1838次\n\n"
                        "会议通过，自2021年8月1日起施行）\n\n"
                        "根据《中华人民共和国民事诉讼法》《中华人民共和国行政诉讼法》等法律规定，制定本规则。\n"
                    )
                },
            )
            snap = {"status": "mirror_active", "event_date": "2021-08-01", "label_date": "2021-08-01", "provenance": ""}
            rec = jaa.extract_formal_elements(mirror, rel, "最高人民法院", snap, aliases)
            self.assertEqual(rec["issuer_tier"], "supremeCourt")
            self.assertEqual(rec["carrier_form"], "规则")
            self.assertTrue(rec["formal_carrier_recognized"])
            self.assertTrue(rec["passed_committee"])
            self.assertEqual(rec["committee_session"], "1838")
            self.assertEqual(rec["passed_date"], "2021-05-18")
            self.assertEqual(rec["effective_date"], "2021-08-01")
            self.assertEqual(rec["document_number"], "")
            self.assertEqual(rec["doc_series"], "missing")
            self.assertEqual(rec["kernel_finding"], "pendingVerification")
            self.assertIn("document_number", rec["unverified"])
            self.assertIn("filing_evidence", rec["unverified"])
            self.assertEqual(
                {p["national_law_id"] for p in rec["explicit_parent_laws"]},
                {"cn_09_003", "cn_09_002"},
            )

    def test_appendix_and_body_statute_effective_date_do_not_contaminate_header(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            # Case 1: Appended SPP interpretation after `附录` must NOT pollute SPC doc_number
            rel1 = "司法解释/最高人民法院/示范批复一"
            _make_ji_dir(
                mirror,
                rel1,
                {
                    "全文.md": (
                        "# 示范批复一\n\n"
                        "你院请示收悉。定罪处罚。此复。\n\n"
                        "附录\n\n"
                        "最高人民检察院关于某问题的批复\n\n"
                        "高检发释字〔2003〕1号\n"
                    )
                },
            )
            snap = {"status": "mirror_active", "event_date": "2000-01-01", "label_date": "2000-01-01"}
            rec1 = jaa.extract_formal_elements(mirror, rel1, "最高人民法院", snap, aliases)
            self.assertEqual(rec1["document_number"], "")
            self.assertEqual(rec1["doc_series"], "missing")

            # Case 2: Body sentence mentioning 《国家赔偿法》1995年1月1日起施行 must NOT override reply effective_date
            rel2 = "司法解释/最高人民法院/示范批复二"
            _make_ji_dir(
                mirror,
                rel2,
                {
                    "全文.md": (
                        "# 示范批复二\n\n"
                        "1995年1月29日      法复〔1995〕1号\n\n"
                        "一、根据《国家赔偿法》规定，《国家赔偿法》1995年1月1日起施行。\n"
                    )
                },
            )
            rec2 = jaa.extract_formal_elements(mirror, rel2, "最高人民法院", snap, aliases)
            self.assertEqual(rec2["document_number"], "法复〔1995〕1号")
            self.assertEqual(rec2["doc_series"], "fa_fu")
            self.assertEqual(rec2["promulgated_date"], "1995-01-29")
            self.assertEqual(rec2["effective_date"], "")

    def test_doc_number_stops_at_catalog_and_repeal_notices(self) -> None:
        aliases, _ = jl.laws()
        snap = {"status": "mirror_active", "event_date": "2000-01-01", "label_date": "2000-01-01"}
        table = "序号\n\n分类\n\n司法解释名称\n\n发文日期、文号\n\n废止理由\n\n1\n\n示范批复\n\n1982年8月19日〔79〕民他字第40号\n"
        for filename, body, expected in (
            ("全文.md", table, ""),
            ("全文.md", "1995年1月29日 法复〔1995〕1号\n" + table, "法复〔1995〕1号"),
            ("README.md", "已废止：关于废止部分司法解释的决定（法释〔2020〕16号）", ""),
            ("README.md", "Repealed by 关于废止部分司法解释的决定（法释〔2020〕16号）", ""),
        ):
            with self.subTest(body=body), tempfile.TemporaryDirectory() as tmp:
                rel = "司法解释/最高人民法院/示范目录"
                _make_ji_dir(Path(tmp), rel, {filename: "# 示范目录\n\n" + body})
                rec = jaa.extract_formal_elements(Path(tmp), rel, "最高人民法院", snap, aliases)
                self.assertEqual(rec["document_number"], expected)
                self.assertEqual("document_number" in rec["unverified"], not expected)
                self.assertEqual(rec["doc_provenance_url"], jaa._github_url(f"{rel}/{filename}", 3 if expected else None))

    def test_joint_issuance_carrier_and_positive_anomalies(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            # Joint SPC+SPP notice carrying 高检会 docno -> non-standard carrier, NOT issuer mismatch
            rel_joint = "司法解释/最高人民法院/最高人民法院、最高人民检察院关于测试联发的通知"
            _make_ji_dir(
                mirror,
                rel_joint,
                {"全文.md": "# 最高人民法院、最高人民检察院关于测试联发的通知\n\n1989年9月7日      〔89〕高检会（研）字第12号\n"},
            )
            snap = {"status": "mirror_active", "event_date": "1989-09-07", "label_date": "1989-09-07"}
            rec_joint = jaa.extract_formal_elements(mirror, rel_joint, "最高人民法院", snap, aliases)
            self.assertTrue(rec_joint["is_joint_issuance"])
            self.assertEqual(rec_joint["carrier_form"], "通知")
            self.assertFalse(rec_joint["formal_carrier_recognized"])

            # Non-joint SPC interpretation carrying SPP docno + effective < passed
            rel_bad = "司法解释/最高人民法院/最高人民法院关于合成错配样本的规定"
            _make_ji_dir(
                mirror,
                rel_bad,
                {
                    "序言.md": (
                        "最高人民法院关于合成错配样本的规定\n"
                        "高检发释字〔2022〕1号\n"
                        "（2022年5月10日最高人民法院审判委员会第1800次会议通过，自2022年5月1日起施行）\n"
                    )
                },
            )
            rec_bad = jaa.extract_formal_elements(mirror, rel_bad, "最高人民法院", snap, aliases)
            self.assertFalse(rec_bad["is_joint_issuance"])
            self.assertEqual(rec_bad["doc_number_issuer"], "supremeProcuratorate")
            self.assertEqual(rec_bad["passed_date"], "2022-05-10")
            self.assertEqual(rec_bad["effective_date"], "2022-05-01")
            self.assertLess(rec_bad["effective_date"], rec_bad["passed_date"])

    def test_chunked_lean_certificate_and_fail_closed_tamper_checks(self) -> None:
        anomalies = [
            {"id": f"a000{i}", "kind": "doc_number_issuer_mismatch", "severity": 2, "path": f"p/{i}", "detail": "d"}
            for i in range(5)
        ]
        summary = {
            "pinned_mirror_commit": jaa.PINNED_COMMIT,
            "mirror_directories_total": 727,
            "historical_trees_excluded": 180,
            "court_counts_total": {"最高人民法院": 681, "最高人民检察院": 46},
            "reconciled_status_counts": {
                "live_active": 576,
                "repealed": 137,
                "amended_or_superseded": 7,
                "undetermined": 7,
            },
            "live_carrier_counts": {k: (576 if k == "解释" else 0) for k in jaa.ALL_CARRIER_BUCKETS},
            "live_doc_series_counts": {k: (576 if k == "missing" else 0) for k in jaa.DOC_SERIES_ORDER},
            "live_committee_counts": {"with_committee_passage": 20, "without_committee_passage": 556},
            "live_formal_anomalies": anomalies,
        }
        live_records = [
            {
                "record_id": f"b000{i}",
                "path": f"p/{i}",
                "issuer_tier": "supremeCourt",
                "is_joint_issuance": False,
                "formal_carrier_recognized": True,
                "document_number": "",
                "doc_number_issuer": "",
                "passed_committee": False,
                "promulgated_date": "",
                "effective_date": "",
                "reconciled_status": "live_active",
            }
            for i in range(5)
        ]
        lean_chunked = jaa.generate_lean_certificate(live_records, summary, chunk_size=2)
        self.assertIn("formalAnomalyWitnesses_chunk_0", lean_chunked)
        self.assertIn("formalAnomalyWitnesses_chunk_2", lean_chunked)
        self.assertIn("liveMirrorEvidenceInputs_chunk_0", lean_chunked)
        self.assertIn("liveMirrorEvidenceInputs_chunk_2", lean_chunked)
        self.assertIn("list_all_append h0 (list_all_append h1 (h2))", lean_chunked)
        jaa.verify_witnesses_against_lean(anomalies, live_records, lean_chunked)

        # Public theorem inventory must match EXPECTED_THEOREMS (ignoring `private theorem list_all_append`)
        scanned = sr.scan_public_theorems_in_source(lean_chunked)
        self.assertEqual(sorted(scanned), sorted(f"{jaa.LEAN_MODULE}.{t}" for t in jaa.EXPECTED_THEOREMS))

        # Tamper 1: orphan chunk (drop chunk_1 and chunk_2 from formalAnomalyWitnesses while keeping definitions)
        orphan = lean_chunked.replace(
            "def formalAnomalyWitnesses : List FormalAnomalyWitness := formalAnomalyWitnesses_chunk_0 ++ (formalAnomalyWitnesses_chunk_1 ++ (formalAnomalyWitnesses_chunk_2))",
            "def formalAnomalyWitnesses : List FormalAnomalyWitness := formalAnomalyWitnesses_chunk_0",
        )
        self.assertNotEqual(orphan, lean_chunked)
        with self.assertRaisesRegex(ValueError, "witness set mismatch"):
            jaa.verify_witnesses_against_lean(anomalies, live_records, orphan)

        # Tamper 2: orphan chunk on liveMirrorEvidenceInputs
        orphan_mirror = lean_chunked.replace(
            "def liveMirrorEvidenceInputs : List MirrorEvidenceInput := liveMirrorEvidenceInputs_chunk_0 ++ (liveMirrorEvidenceInputs_chunk_1 ++ (liveMirrorEvidenceInputs_chunk_2))",
            "def liveMirrorEvidenceInputs : List MirrorEvidenceInput := liveMirrorEvidenceInputs_chunk_0",
        )
        self.assertNotEqual(orphan_mirror, lean_chunked)
        with self.assertRaisesRegex(ValueError, "Live mirror record ID set mismatch"):
            jaa.verify_witnesses_against_lean(anomalies, live_records, orphan_mirror)

        # Tamper 3: weaken theorem predicate
        weak = lean_chunked.replace("fun w => w.severityCode >= 1", "fun _ => true")
        self.assertNotEqual(weak, lean_chunked)
        with self.assertRaisesRegex(ValueError, "must verify predicate"):
            jaa.verify_witnesses_against_lean(anomalies, live_records, weak)

        weak_mirror = lean_chunked.replace(
            "!bindingForConclusion competence m.toAuthorization asOfDay",
            "true",
        )
        self.assertNotEqual(weak_mirror, lean_chunked)
        with self.assertRaisesRegex(ValueError, "must verify predicate"):
            jaa.verify_witnesses_against_lean(anomalies, live_records, weak_mirror)

    def test_last_article_and_announcement_dates_and_enacting_isolation(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            # Case A: SPP Rule with effective date in final article 第112条.md + enacting basis in 第001条.md
            rel_spp = "司法解释/最高人民检察院/人民检察院示范办案规则"
            _make_ji_dir(
                mirror,
                rel_spp,
                {
                    "第001条.md": "# 第一条\n\n为了规范办案，根据《中华人民共和国刑事诉讼法》的规定，制定本规则。\n",
                    "第002条.md": "# 第二条\n\n具体程序规定。\n",
                    "第112条.md": "# 第一百一十二条\n\n本规则自2021年7月1日起施行。\n",
                },
            )
            snap = {"status": "mirror_active", "event_date": "2021-07-01", "label_date": "2021-07-01"}
            rec_spp = jaa.extract_formal_elements(mirror, rel_spp, "最高人民检察院", snap, aliases)
            self.assertEqual(rec_spp["effective_date"], "2021-07-01")
            self.assertEqual(rec_spp["effective_date_source"], "last_article")
            self.assertEqual(rec_spp["effective_date_provenance"]["file"], f"{rel_spp}/第112条.md")
            self.assertEqual(rec_spp["effective_date_provenance"]["line"], 3)
            self.assertIn("promulgated_date", rec_spp["unverified"])
            self.assertNotIn("effective_date", rec_spp["unverified"])
            self.assertEqual(len(rec_spp["explicit_parent_laws"]), 1)
            self.assertEqual(rec_spp["explicit_parent_laws"][0]["national_law_id"], "cn_09_001")
            self.assertEqual(rec_spp["explicit_parent_laws"][0]["source_file"], f"{rel_spp}/第001条.md")

            # Case B: SPC announcement + body item 二 ordinary citation must NOT pollute explicit_parent_laws
            rel_spc = "司法解释/最高人民法院/最高人民法院关于人身安全保护令案件相关程序问题的批复"
            _make_ji_dir(
                mirror,
                rel_spc,
                {
                    "全文.md": (
                        "中华人民共和国最高人民法院公告\n\n"
                        "《最高人民法院关于人身安全保护令案件相关程序问题的批复》已于2016年6月6日由最高人民法院审判委员会第1686次会议通过，现予公布，自2016年7月13日起施行。\n\n"
                        "最高人民法院\n\n"
                        "2016年7月11日\n\n"
                        "北京市高级人民法院：\n\n"
                        "你院请示收悉。经研究，批复如下：\n\n"
                        "一、关于诉讼费的问题。不收取诉讼费用。\n\n"
                        "二、关于担保问题。根据《中华人民共和国反家庭暴力法》请求作出人身安全保护令的，不需要提供担保。\n\n"
                        "此复。\n"
                    )
                },
            )
            rec_spc = jaa.extract_formal_elements(mirror, rel_spc, "最高人民法院", snap, aliases)
            self.assertEqual(rec_spc["passed_date"], "2016-06-06")
            self.assertEqual(rec_spc["promulgated_date"], "2016-07-11")
            self.assertEqual(rec_spc["effective_date"], "2016-07-13")
            self.assertEqual(rec_spc["effective_date_source"], "announcement_clause")
            self.assertEqual(rec_spc["explicit_parent_laws"], [])
            self.assertNotIn("promulgated_date", rec_spc["unverified"])
            self.assertNotIn("effective_date", rec_spc["unverified"])

    def test_repealed_old_doc_promulgation_rejected_while_imprint_preserved(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            # Case 1: 人民陪审员法解释 第019条.md cites repealed 2010-01-12 provision -> must NOT pollute promulgated_date
            rel1 = "司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国人民陪审员法》若干问题的解释"
            _make_ji_dir(
                mirror,
                rel1,
                {
                    "序言.md": "根据《中华人民共和国人民陪审员法》等法律的规定，结合审判实际，制定本解释。\n",
                    "第019条.md": (
                        "# 第十九条\n\n"
                        "本解释自2019年5月1日起施行。\n\n"
                        "本解释公布施行后，最高人民法院于2010年1月12日发布的《最高人民法院关于人民陪审员参加审判活动若干问题的规定》同时废止。\n"
                    ),
                },
            )
            snap1 = {"status": "mirror_active", "event_date": "2019-05-01", "label_date": "2019-05-01"}
            r1 = jaa.extract_formal_elements(mirror, rel1, "最高人民法院", snap1, aliases)
            self.assertEqual(r1["effective_date"], "2019-05-01")
            self.assertEqual(r1["promulgated_date"], "")
            self.assertIsNone(r1["promulgated_date_provenance"])
            self.assertIn("promulgated_date", r1["unverified"])

            # Case 2: 民事诉讼法解释 第550条.md cites repealed 1992-07-14 opinion -> must NOT pollute promulgated_date
            rel2 = "司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国民事诉讼法》的解释"
            _make_ji_dir(
                mirror,
                rel2,
                {
                    "第550条.md": (
                        "# 第五百五十条\n\n"
                        "本解释公布施行后，最高人民法院于1992年7月14日发布的《关于适用〈中华人民共和国民事诉讼法〉若干问题的意见》同时废止。\n"
                    ),
                },
            )
            r2 = jaa.extract_formal_elements(mirror, rel2, "最高人民法院", snap1, aliases)
            self.assertEqual(r2["promulgated_date"], "")
            self.assertIsNone(r2["promulgated_date_provenance"])
            self.assertIn("promulgated_date", r2["unverified"])

            # Case 3: Genuine SPP General Office closing imprint line MUST be extracted cleanly
            rel3 = "司法解释/最高人民检察院/人民检察院刑事诉讼规则"
            _make_ji_dir(
                mirror,
                rel3,
                {
                    "第684条.md": (
                        "# 第六百八十四条\n\n"
                        "本规则自2019年12月30日起施行。\n\n"
                        "最高人民检察院办公厅                    2019年12月30日印发\n"
                    ),
                },
            )
            snap3 = {"status": "mirror_active", "event_date": "2019-12-30", "label_date": "2019-12-30"}
            r3 = jaa.extract_formal_elements(mirror, rel3, "最高人民检察院", snap3, aliases)
            self.assertEqual(r3["promulgated_date"], "2019-12-30")
            self.assertEqual(r3["promulgated_date_provenance"]["file"], f"{rel3}/第684条.md")
            self.assertEqual(r3["effective_date"], "2019-12-30")

    def test_parent_citation_relation_separates_enacting_from_body_citations(self) -> None:
        rel_online = "司法解释/最高人民法院/人民法院在线诉讼规则"
        ep_online = [
            {"title_zh": "中华人民共和国民事诉讼法", "national_law_id": "cn_09_003", "source_file": f"{rel_online}/序言.md", "line": 7, "quote": "..."},
            {"title_zh": "中华人民共和国行政诉讼法", "national_law_id": "cn_09_002", "source_file": f"{rel_online}/序言.md", "line": 7, "quote": "..."},
        ]
        # Citations strictly on the same 序言.md:7 line -> explicit_parent_enacting_only
        cites_enacting_only = [
            {"file": "序言.md", "line": 7, "target": "cn_09_001"},
            {"file": "序言.md", "line": 7, "target": "cn_09_003"},
            {"file": "序言.md", "line": 7, "target": "cn_09_002"},
        ]
        self.assertEqual(
            jaa.compute_parent_citation_relation(rel_online, ep_online, cites_enacting_only),
            ("explicit_parent_enacting_only", 3, 0, 3),
        )
        # Independent body citation matching parent law -> explicit_parent_and_body_cited
        cites_with_same_body = [
            {"file": "序言.md", "line": 7, "target": "cn_09_003"},
            {"file": "第005条.md", "line": 3, "target": "cn_09_003"},
        ]
        self.assertEqual(
            jaa.compute_parent_citation_relation(rel_online, ep_online, cites_with_same_body),
            ("explicit_parent_and_body_cited", 2, 1, 1),
        )
        # Independent body citation citing only a different national law -> explicit_parent_other_body_cited
        cites_with_other_body = [
            {"file": "序言.md", "line": 7, "target": "cn_09_003"},
            {"file": "第005条.md", "line": 3, "target": "cn_09_001"},
        ]
        self.assertEqual(
            jaa.compute_parent_citation_relation(rel_online, ep_online, cites_with_other_body),
            ("explicit_parent_other_body_cited", 2, 1, 1),
        )

    def test_enacting_verb_variants_and_amendment_target_exclusion(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            cases = [
                ("司法解释/最高人民法院/自赔程序规定测试", "根据《中华人民共和国国家赔偿法》，对程序作如下规定：\n", ["cn_02_025"]),
                ("司法解释/最高人民法院/经济犯罪规定测试", "根据《中华人民共和国民法典》等有关规定，作以下规定：\n", ["cn_03_001"]),
                ("司法解释/最高人民法院/劳动争议解释三测试", "根据《中华人民共和国劳动法》等相关法律规定，特作如下解释。\n", [aliases["中华人民共和国劳动法"]]),
                (
                    "司法解释/最高人民法院/铁路运输解释测试",
                    "根据《中华人民共和国民法典》《中华人民共和国铁路法》等法律的规定，就有关适用法律问题作如下解释：\n",
                    [aliases["中华人民共和国民法典"], aliases["中华人民共和国铁路法"]],
                ),
                (
                    "司法解释/最高人民法院/拍卖股规定测试",
                    "根据《中华人民共和国证券法》、《中华人民共和国公司法》、《中华人民共和国民事诉讼法》，参照《中华人民共和国拍卖法》等法律的有关规定，作如下规定：\n",
                    [
                        aliases["中华人民共和国证券法"],
                        aliases["中华人民共和国公司法"],
                        aliases["中华人民共和国民事诉讼法"],
                        aliases["中华人民共和国拍卖法"],
                    ],
                ),
                (
                    "司法解释/最高人民法院/修改决定负例测试",
                    "根据司法实践情况，现决定对《中华人民共和国刑法》相关解释作如下修改：\n",
                    [],
                ),
                (
                    "司法解释/最高人民法院/票据法同句简称测试",
                    "为了正确适用《中华人民共和国票据法》（以下简称票据法），根据票据法及其他有关法律的规定，结合审判实践，现对人民法院审理票据纠纷案件的若干问题规定如下：\n",
                    [aliases["中华人民共和国票据法"]],
                ),
                (
                    "司法解释/最高人民法院/跨句简称不推断负例测试",
                    "第一句先提及《中华人民共和国票据法》（以下简称票据法）。第二句仅根据票据法的规定，作如下解释。\n",
                    [],
                ),
            ]
            snap = {"status": "mirror_active", "event_date": "2020-01-01", "label_date": "2020-01-01"}
            for rel, body, exp_ids in cases:
                _make_ji_dir(mirror, rel, {"序言.md": body})
                rec = jaa.extract_formal_elements(mirror, rel, "最高人民法院", snap, aliases)
                self.assertEqual([p["national_law_id"] for p in rec["explicit_parent_laws"]], exp_ids, rel)

    def test_joint_dual_committee_passage_dates_and_anomaly_detection(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            rel = "司法解释/最高人民法院/最高人民法院、最高人民检察院关于联合双日期测试的解释"
            _make_ji_dir(
                mirror,
                rel,
                {
                    "全文.md": (
                        "《联合双日期测试解释》已于2020年1月1日由最高人民法院审判委员会第1700次会议、"
                        "2020年1月15日由最高人民检察院第十三届检察委员会第10次会议通过，现予公布，自2020年1月10日起施行。\n"
                    )
                },
            )
            snap = {"status": "mirror_active", "event_date": "2020-01-10", "label_date": "2020-01-10"}
            rec = jaa.extract_formal_elements(mirror, rel, "最高人民法院", snap, aliases)
            rec["reconciled_status"] = "live_active"
            self.assertTrue(rec["passed_committee"])
            self.assertEqual(len(rec["committee_passages"]), 2)
            self.assertEqual(rec["committee_passages"][0]["organ"], "supremeCourt")
            self.assertEqual(rec["committee_passages"][0]["passed_date"], "2020-01-01")
            self.assertEqual(rec["committee_passages"][1]["organ"], "supremeProcuratorate")
            self.assertEqual(rec["committee_passages"][1]["passed_date"], "2020-01-15")
            self.assertEqual(rec["committee_name"], "最高人民检察院第十三届检察委员会")
            self.assertEqual(rec["committee_session"], "10")
            self.assertEqual(rec["passed_date"], "2020-01-15")
            self.assertEqual(rec["effective_date"], "2020-01-10")
            anomalies = jaa.compute_formal_anomalies(rec)
            self.assertEqual(len(anomalies), 1)
            self.assertEqual(anomalies[0]["kind"], "effective_before_passed")
            self.assertIn("检察委员会", anomalies[0]["detail"])

    def test_solo_issuer_citing_joint_title_not_marked_joint(self) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            # Case 1: Solo SPP reply citing a joint SPC+SPP interpretation inside 《...》 / 〈...〉 -> NOT joint
            rel_solo = (
                "司法解释/最高人民检察院/"
                "最高人民检察院关于贪污养老、医疗等社会保险基金能否适用《最高人民法院最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》第一条第二款第一项规定的批复"
            )
            _make_ji_dir(
                mirror,
                rel_solo,
                {
                    "全文.md": (
                        "# 最高人民检察院关于贪污养老、医疗等社会保险基金能否适用《最高人民法院最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》第一条第二款第一项规定的批复\n\n"
                        "高检发释字〔2017〕1号\n\n"
                        "各省、自治区、直辖市人民检察院：\n\n"
                        "近来，一些地方人民检察院就《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》请示我院。\n"
                    )
                },
            )
            snap = {"status": "mirror_active", "event_date": "2017-08-01", "label_date": "2017-08-01"}
            r_solo = jaa.extract_formal_elements(mirror, rel_solo, "最高人民检察院", snap, aliases)
            self.assertFalse(r_solo["is_joint_issuance"])
            self.assertEqual(r_solo["joint_issuers"], [])
            self.assertEqual(r_solo["document_number"], "高检发释字〔2017〕1号")
            self.assertEqual(r_solo["doc_number_issuer"], "supremeProcuratorate")

            # Case 2: Genuine joint SPC+SPP issuance -> IS joint
            rel_joint = "司法解释/最高人民法院/最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释"
            _make_ji_dir(
                mirror,
                rel_joint,
                {"序言.md": "# 最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释\n\n法释〔2016〕9号\n"},
            )
            r_joint = jaa.extract_formal_elements(mirror, rel_joint, "最高人民法院", snap, aliases)
            self.assertTrue(r_joint["is_joint_issuance"])
            self.assertEqual(r_joint["joint_issuers"], ["最高人民法院", "最高人民检察院"])


class CommittedStage3ArtifactsTests(unittest.TestCase):
    def test_committed_stage3_outputs_crosswalk_and_lean_parity(self) -> None:
        summary = jaa.verify_committed_artifacts()
        self.assertEqual(summary["mirror_directories_total"], 727)
        self.assertRegex(summary["records_sha256"], r"^[0-9a-f]{64}$")
        self.assertEqual(summary["reconciled_status_counts"]["live_active"], 576)
        self.assertEqual(summary["live_date_coverage"]["with_passed_date"], 20)
        self.assertEqual(summary["live_date_coverage"]["joint_with_dual_committee_dates"], 4)
        self.assertEqual(summary["live_date_coverage"]["with_promulgated_date"], 68)
        self.assertEqual(summary["live_date_coverage"]["with_effective_date"], 208)
        self.assertEqual(summary["live_date_coverage"]["comparable_passed_and_effective"], 17)
        self.assertEqual(summary["live_date_coverage"]["comparable_promulgated_and_effective"], 18)
        self.assertEqual(summary["live_date_coverage"]["comparable_docno_and_issuer"], 72)
        self.assertEqual(summary["live_doc_series_counts"]["missing"], 499)
        self.assertEqual(
            summary["live_parent_citation_counts"],
            {
                "explicit_parent_and_body_cited": 209,
                "explicit_parent_other_body_cited": 10,
                "explicit_parent_enacting_only": 68,
                "body_cited_no_explicit_parent": 196,
                "no_national_law_citation": 93,
            },
        )
        self.assertEqual(sum(summary["live_parent_citation_counts"].values()), 576)
        self.assertEqual(summary["crosswalk_curated_total"], 36)
        self.assertEqual(summary["crosswalk_mirror_matched_total"], 36)
        self.assertEqual(summary["live_formal_anomalies_count"], 0)
        self.assertEqual(summary["all_mirror_kernel_finding"], "pendingVerification")
        self.assertEqual(len(jaa.EXPECTED_THEOREMS), 17)

        by_title = {
            r["title"]: r
            for r in (json.loads(ln) for ln in jaa.OUT_RECORDS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip())
        }
        self.assertEqual(by_title["人民法院在线诉讼规则"]["parent_citation_relation"], "explicit_parent_enacting_only")
        self.assertEqual(by_title["人民法院在线诉讼规则"]["mirror_citation_count"], 3)
        self.assertEqual(by_title["人民法院在线诉讼规则"]["body_citation_count"], 0)
        self.assertEqual(by_title["人民法院在线诉讼规则"]["enacting_citation_count"], 3)

        rail_title = "最高人民法院关于审理铁路运输人身损害赔偿纠纷案件适用法律若干问题的解释"
        self.assertEqual(by_title[rail_title]["parent_citation_relation"], "explicit_parent_enacting_only")
        self.assertEqual(by_title[rail_title]["body_citation_count"], 0)
        self.assertEqual(by_title[rail_title]["enacting_citation_count"], 3)
        for missed_title in (
            "最高人民法院关于人民法院办理自赔案件程序的规定",
            "最高人民法院关于冻结、拍卖上市公司国有股和社会法人股若干问题的规定",
            "最高人民法院关于在审理经济纠纷案件中涉及经济犯罪嫌疑若干问题的规定",
            "最高人民法院关于审理军队、武警部队、政法机关移交、撤销企业和与党政机关脱钩企业相关纠纷案件若干问题的规定",
            "最高人民法院关于审理劳动争议案件适用法律若干问题的解释（三）",
            "最高人民法院关于审理劳动争议案件适用法律若干问题的解释（四）",
            "最高人民法院关于审理商标案件有关管辖和法律适用范围问题的解释",
            "最高人民法院关于审理涉及计算机网络域名民事纠纷案件适用法律若干问题的解释",
            "最高人民法院关于审理行政许可案件若干问题的规定",
            rail_title,
        ):
            self.assertTrue(by_title[missed_title]["explicit_parent_laws"], missed_title)

        for joint_title in (
            "最高人民法院、最高人民检察院关于人民检察院提起刑事附带民事公益诉讼应否履行诉前公告程序问题的批复",
            "最高人民法院、最高人民检察院关于办理扰乱无线电通讯管理秩序等刑事案件适用法律若干问题的解释",
            "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
            "最高人民法院、最高人民检察院关于适用《中华人民共和国刑法》第三百四十四条有关问题的批复",
        ):
            self.assertEqual(len(by_title[joint_title]["committee_passages"]), 2, joint_title)
            self.assertEqual(
                {p["organ"] for p in by_title[joint_title]["committee_passages"]},
                {"supremeCourt", "supremeProcuratorate"},
            )

        for r in by_title.values():
            if r["committee_passages"]:
                self.assertTrue(
                    any(
                        p["committee_name"] == r["committee_name"]
                        and p["committee_session"] == r["committee_session"]
                        and p["passed_date"] == r["passed_date"]
                        for p in r["committee_passages"]
                    ),
                    r["title"],
                )

        l142_title = "最高人民法院、最高人民检察院关于适用《中华人民共和国刑法》第三百四十四条有关问题的批复"
        self.assertEqual(by_title[l142_title]["committee_name"], "最高人民检察院第十三届检察委员会")
        self.assertEqual(by_title[l142_title]["committee_session"], "三十二")
        self.assertEqual(by_title[l142_title]["passed_date"], "2020-01-13")

        bill_title = "最高人民法院关于审理票据纠纷案件若干问题的规定"
        self.assertEqual(by_title[bill_title]["parent_citation_relation"], "explicit_parent_and_body_cited")
        self.assertEqual(by_title[bill_title]["enacting_citation_count"], 1)
        self.assertEqual(by_title[bill_title]["body_citation_count"], 57)

        r44_title = "最高人民检察院关于贪污养老、医疗等社会保险基金能否适用《最高人民法院最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》第一条第二款第一项规定的批复"
        self.assertFalse(by_title[r44_title]["is_joint_issuance"])
        self.assertEqual(by_title[r44_title]["joint_issuers"], [])
        self.assertEqual(by_title[r44_title]["doc_number_issuer"], "supremeProcuratorate")

        for fp_title in (
            "最高人民法院关于适用《中华人民共和国人民陪审员法》若干问题的解释",
            "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
        ):
            self.assertEqual(by_title[fp_title]["promulgated_date"], "")
            self.assertIsNone(by_title[fp_title]["promulgated_date_provenance"])

        report_text = jaa.OUT_REPORT_PATH.read_text(encoding="utf-8")
        self.assertNotIn("现行有效正式体裁分布", report_text)
        for token in ("镜像筛选待核", "eda1324300e6", "a1f065e3ab64", "法释〔2025〕5号"):
            self.assertIn(token, report_text)
        lean_text = jaa.OUT_LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn("现行有效 576 件", lean_text)

    def _assert_tamper_rejected(self, target_title: str, mutate_fn) -> None:
        aliases, _ = jl.laws()
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            rec_p = t / "records.jsonl"
            sum_p = t / "summary.json"
            cw_p = t / "authority_crosswalk.json"
            rep_p = t / "ji_authority_audit.md"
            lean_p = t / "JudicialInterpAuthority.lean"
            for dst, src in (
                (rec_p, jaa.OUT_RECORDS_PATH),
                (sum_p, jaa.OUT_SUMMARY_PATH),
                (cw_p, jaa.OUT_CROSSWALK_PATH),
                (rep_p, jaa.OUT_REPORT_PATH),
                (lean_p, jaa.OUT_LEAN_PATH),
            ):
                dst.write_bytes(src.read_bytes())

            recs = [json.loads(ln) for ln in rec_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
            idx = next(i for i, r in enumerate(recs) if r["title"] == target_title)
            tampered = dict(recs[idx])
            mutate_fn(tampered)
            with self.assertRaises(ValueError):
                jaa.validate_record_evidence_consistency(tampered, aliases)
            recs[idx] = tampered
            rec_p.write_text(
                "\n".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) for r in recs) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            with self.assertRaises(ValueError):
                jaa.verify_committed_artifacts(
                    records_path=rec_p,
                    summary_path=sum_p,
                    crosswalk_path=cw_p,
                    report_path=rep_p,
                    lean_path=lean_p,
                )

    def test_joint_issuance_requires_consistent_evidence(self) -> None:
        aliases, _ = jl.laws()
        by_title = {r["title"]: r for r in map(json.loads, jaa.OUT_RECORDS_PATH.read_bytes().splitlines())}
        joint = by_title["最高人民法院、最高人民检察院关于适用刑事司法解释时间效力问题的规定"]
        dual = by_title["最高人民法院、最高人民检察院关于办理扰乱无线电通讯管理秩序等刑事案件适用法律若干问题的解释"]
        solo = by_title["人民法院在线诉讼规则"]
        for rec, issuers in (
            (joint, []),
            (joint, [""]),
            (joint, ["最高人民法院"]),
            (joint, ["最高人民法院", "最高人民法院"]),
            (dict(dual, title="示范解释"), []),  # Both committees, no issuer in the title
            (dict(joint, title="示范通知", document_number="高检会〔1994〕37号", doc_number_issuer="joint"), []),
            (solo, ["最高人民法院", "最高人民检察院"]),
        ):
            with self.subTest(title=rec["title"], issuers=issuers):
                edited = dict(rec, is_joint_issuance=bool(issuers), joint_issuers=issuers)
                edited["formal_anomalies"] = jaa.compute_formal_anomalies(edited)
                with self.assertRaisesRegex(ValueError, "joint_issuers"):
                    jaa.validate_record_evidence_consistency(edited, aliases)

    def test_header_only_joint_issuance_replays_its_witness(self) -> None:
        aliases, _ = jl.laws()
        rows = map(json.loads, jaa.OUT_RECORDS_PATH.read_bytes().splitlines())
        rec = next(r for r in rows if r["title"] == "人民法院在线诉讼规则")
        with tempfile.TemporaryDirectory() as tmp:
            rel = "司法解释/最高人民法院/示范规定"
            _make_ji_dir(Path(tmp), rel, {"序言.md": "# 示范规定\n最高人民法院 最高人民检察院 公告\n"})
            snap = {"status": "mirror_active", "event_date": "2000-01-01", "label_date": "2000-01-01"}
            rec.update(jaa.extract_formal_elements(Path(tmp), rel, "最高人民法院", snap, aliases))
        self.assertTrue(rec["is_joint_issuance"])
        self.assertEqual(rec["joint_issuer_provenance"]["line"], 2)
        jaa.validate_record_evidence_consistency(rec, aliases)
        for quote in ("最高人民法院公告", "已废止：最高人民法院、最高人民检察院关于废止旧文件的决定",
                      "Repealed by 最高人民法院、最高人民检察院关于废止旧文件的决定"):
            with self.subTest(quote=quote), self.assertRaisesRegex(ValueError, "joint_issuer_provenance"):
                rec["joint_issuer_provenance"]["quote"] = quote
                jaa.validate_record_evidence_consistency(rec, aliases)

    def test_verify_committed_artifacts_rejects_title_swap_provenance_dup_keys_and_wrong_types(self) -> None:
        def _copy_all(dst_dir: Path) -> tuple[Path, Path, Path, Path, Path]:
            files = (
                dst_dir / "records.jsonl",
                dst_dir / "summary.json",
                dst_dir / "authority_crosswalk.json",
                dst_dir / "ji_authority_audit.md",
                dst_dir / "JudicialInterpAuthority.lean",
            )
            srcs = (
                jaa.OUT_RECORDS_PATH,
                jaa.OUT_SUMMARY_PATH,
                jaa.OUT_CROSSWALK_PATH,
                jaa.OUT_REPORT_PATH,
                jaa.OUT_LEAN_PATH,
            )
            for dst, src in zip(files, srcs):
                dst.write_bytes(src.read_bytes())
            return files

        # 1. Swapping titles between records even with rebuilt summary/crosswalk MUST fail offline check
        with tempfile.TemporaryDirectory() as tmp:
            rec_p, sum_p, cw_p, rep_p, lean_p = _copy_all(Path(tmp))
            recs = [json.loads(ln) for ln in rec_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
            i1 = next(i for i, r in enumerate(recs) if "合同编通则" in r["title"])
            i2 = next(i for i, r in enumerate(recs) if "总则编" in r["title"])
            recs[i1]["title"], recs[i2]["title"] = recs[i2]["title"], recs[i1]["title"]
            rec_p.write_bytes(jaa._serialize_records_bytes(recs))
            _, sources_rows, citations_rows = jaa.verify_judicial_links_pins()
            cites = jaa._collect_tip_citations(sources_rows, citations_rows)
            hist = sum(1 for r in sources_rows if not r["tip"])
            new_sum, new_cw = jaa._aggregate_summary_and_crosswalk(recs, cites, historical_trees_excluded=hist)
            sum_p.write_bytes(jaa.encode_json_bytes(new_sum))
            cw_p.write_bytes(jaa.encode_json_bytes(new_cw))
            with self.assertRaisesRegex(ValueError, "title mismatch"):
                jaa.verify_committed_artifacts(
                    records_path=rec_p, summary_path=sum_p, crosswalk_path=cw_p, report_path=rep_p, lean_path=lean_p
                )

        # 2. Tampered mirror_provenance_url MUST fail in verify_committed_artifacts
        with tempfile.TemporaryDirectory() as tmp:
            rec_p, sum_p, cw_p, rep_p, lean_p = _copy_all(Path(tmp))
            recs = [json.loads(ln) for ln in rec_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
            idx = next(i for i, r in enumerate(recs) if r["title"] == "人民法院在线诉讼规则")
            recs[idx]["mirror_provenance_url"] = "https://example.invalid"
            rec_p.write_bytes(jaa._serialize_records_bytes(recs))
            with self.assertRaisesRegex(ValueError, "mirror_provenance_url mismatch"):
                jaa.verify_committed_artifacts(
                    records_path=rec_p, summary_path=sum_p, crosswalk_path=cw_p, report_path=rep_p, lean_path=lean_p
                )

        # 3. Duplicate JSON keys in authority_crosswalk.json and records.jsonl MUST fail
        with tempfile.TemporaryDirectory() as tmp:
            rec_p, sum_p, cw_p, rep_p, lean_p = _copy_all(Path(tmp))
            cw_txt = cw_p.read_text(encoding="utf-8").replace('"mirror_matched": true', '"mirror_matched": false, "mirror_matched": true', 1)
            self.assertIn('"mirror_matched": false, "mirror_matched": true', cw_txt)
            cw_p.write_text(cw_txt, encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
                jaa.verify_committed_artifacts(
                    records_path=rec_p, summary_path=sum_p, crosswalk_path=cw_p, report_path=rep_p, lean_path=lean_p
                )

        with tempfile.TemporaryDirectory() as tmp:
            rec_p, sum_p, cw_p, rep_p, lean_p = _copy_all(Path(tmp))
            raw_lines = rec_p.read_text(encoding="utf-8").splitlines()
            raw_lines[0] = raw_lines[0].replace('"is_joint_issuance":false', '"is_joint_issuance":true,"is_joint_issuance":false', 1)
            rec_p.write_text("\n".join(raw_lines) + "\n", encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
                jaa.verify_committed_artifacts(
                    records_path=rec_p, summary_path=sum_p, crosswalk_path=cw_p, report_path=rep_p, lean_path=lean_p
                )

        # 4. Wrong JSON type (1 replacing true) MUST fail in both crosswalk and records
        with tempfile.TemporaryDirectory() as tmp:
            rec_p, sum_p, cw_p, rep_p, lean_p = _copy_all(Path(tmp))
            cw_txt = cw_p.read_text(encoding="utf-8").replace('"mirror_matched": true', '"mirror_matched": 1', 1)
            cw_p.write_text(cw_txt, encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "out of sync"):
                jaa.verify_committed_artifacts(
                    records_path=rec_p, summary_path=sum_p, crosswalk_path=cw_p, report_path=rep_p, lean_path=lean_p
                )

        with tempfile.TemporaryDirectory() as tmp:
            rec_p, sum_p, cw_p, rep_p, lean_p = _copy_all(Path(tmp))
            raw_lines = rec_p.read_text(encoding="utf-8").splitlines()
            raw_lines[0] = raw_lines[0].replace('"formal_carrier_recognized":true', '"formal_carrier_recognized":1', 1)
            rec_p.write_text("\n".join(raw_lines) + "\n", encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "must be bool"):
                jaa.verify_committed_artifacts(
                    records_path=rec_p, summary_path=sum_p, crosswalk_path=cw_p, report_path=rep_p, lean_path=lean_p
                )

        # 5. Upstream judicial_links summary missing sources.jsonl/citations.jsonl pin entry MUST fail
        with tempfile.TemporaryDirectory() as tmp:
            bad_pin = Path(tmp) / "summary.json"
            orig = json.loads((jaa.jl.OUT / "summary.json").read_text(encoding="utf-8"))
            orig["sha256"].pop("citations.jsonl", None)
            bad_pin.write_text(json.dumps(orig, ensure_ascii=False, indent=2), encoding="utf-8", newline="\n")
            with self.assertRaisesRegex(ValueError, "missing required SHA-256 entries"):
                jaa.verify_judicial_links_pins(summary_path=bad_pin)

    def test_verify_committed_artifacts_rejects_date_and_provenance_tampering(self) -> None:
        # 1. Clear or corrupt effective_date_provenance, or replace effective_date with non-inverting value
        self._assert_tamper_rejected("人民法院在线诉讼规则", lambda r: r.__setitem__("effective_date_provenance", None))
        self._assert_tamper_rejected("人民法院在线诉讼规则", lambda r: r.__setitem__("effective_date_provenance", {}))
        self._assert_tamper_rejected("人民法院在线诉讼规则", lambda r: r.__setitem__("effective_date", "2021-08-02"))

        # 2. Replace passed_date with non-inverting date (2021-05-18 -> 2001-05-18) or delete provenance
        self._assert_tamper_rejected("人民法院在线诉讼规则", lambda r: r.__setitem__("passed_date", "2001-05-18"))
        self._assert_tamper_rejected("人民法院在线诉讼规则", lambda r: r.__setitem__("passed_date_provenance", None))

        # 3. Replace promulgated_date with non-inverting date or delete provenance
        self._assert_tamper_rejected("人民检察院刑事诉讼规则", lambda r: r.__setitem__("promulgated_date", "2019-12-29"))
        self._assert_tamper_rejected("人民检察院刑事诉讼规则", lambda r: r.__setitem__("promulgated_date_provenance", None))

        # 4. Mutate one organ's date inside committee_passages of a joint JI
        self._assert_tamper_rejected(
            "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
            lambda r: r["committee_passages"][1].__setitem__("passed_date", "2016-03-01"),
        )

        # 5. Mismatch top-level committee triplet vs latest committee_passage entry (SPC session + SPP date)
        self._assert_tamper_rejected(
            "最高人民法院、最高人民检察院关于适用《中华人民共和国刑法》第三百四十四条有关问题的批复",
            lambda r: r.update({"committee_name": "最高人民法院审判委员会", "committee_session": "1783"}),
        )

    def test_verify_committed_artifacts_rejects_record_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            rec_p = t / "records.jsonl"
            sum_p = t / "summary.json"
            cw_p = t / "authority_crosswalk.json"
            rep_p = t / "ji_authority_audit.md"
            lean_p = t / "JudicialInterpAuthority.lean"
            for dst, src in (
                (rec_p, jaa.OUT_RECORDS_PATH),
                (sum_p, jaa.OUT_SUMMARY_PATH),
                (cw_p, jaa.OUT_CROSSWALK_PATH),
                (rep_p, jaa.OUT_REPORT_PATH),
                (lean_p, jaa.OUT_LEAN_PATH),
            ):
                dst.write_bytes(src.read_bytes())

            lines = rec_p.read_text(encoding="utf-8").splitlines()
            first = json.loads(lines[0])
            tampered = dict(first)
            tampered["effective_date"] = "2099-01-01"
            tampered["unverified"] = []
            tampered["mirror_citation_count"] = 9999
            lines[0] = json.dumps(tampered, ensure_ascii=False, separators=(",", ":"))
            rec_p.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

            with self.assertRaises(ValueError):
                jaa.verify_committed_artifacts(
                    records_path=rec_p,
                    summary_path=sum_p,
                    crosswalk_path=cw_p,
                    report_path=rep_p,
                    lean_path=lean_p,
                )

    def test_committee_clause_effective_provenance_cross_checks_passed_date(self) -> None:
        aliases, _ = jl.laws()

        def _assert_rejected_with_synced_hash(target_title: str, mutate_fn) -> None:
            with tempfile.TemporaryDirectory() as tmp:
                t = Path(tmp)
                rec_p = t / "records.jsonl"
                sum_p = t / "summary.json"
                cw_p = t / "authority_crosswalk.json"
                rep_p = t / "ji_authority_audit.md"
                lean_p = t / "JudicialInterpAuthority.lean"
                for dst, src in (
                    (rec_p, jaa.OUT_RECORDS_PATH),
                    (sum_p, jaa.OUT_SUMMARY_PATH),
                    (cw_p, jaa.OUT_CROSSWALK_PATH),
                    (rep_p, jaa.OUT_REPORT_PATH),
                    (lean_p, jaa.OUT_LEAN_PATH),
                ):
                    dst.write_bytes(src.read_bytes())

                recs = [json.loads(ln) for ln in rec_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
                idx = next(i for i, r in enumerate(recs) if r["title"] == target_title)
                tampered = dict(recs[idx])
                tampered["effective_date_provenance"] = dict(tampered["effective_date_provenance"])
                mutate_fn(tampered)
                with self.assertRaisesRegex(ValueError, "effective_date_provenance"):
                    jaa.validate_record_evidence_consistency(tampered, aliases)
                recs[idx] = tampered
                rec_bytes = jaa._serialize_records_bytes(recs)
                rec_p.write_bytes(rec_bytes)
                sum_obj = json.loads(sum_p.read_text(encoding="utf-8"))
                sum_obj["records_sha256"] = hashlib.sha256(rec_bytes).hexdigest()
                sum_p.write_bytes(encode_json_bytes(sum_obj))
                with self.assertRaisesRegex(ValueError, "effective_date_provenance"):
                    jaa.verify_committed_artifacts(
                        records_path=rec_p,
                        summary_path=sum_p,
                        crosswalk_path=cw_p,
                        report_path=rep_p,
                        lean_path=lean_p,
                    )

        # Case 1: committee_clause (`人民法院在线调解规则`, L48) — mutating passed year even with synced hash must fail
        _assert_rejected_with_synced_hash(
            "人民法院在线调解规则",
            lambda r: r["effective_date_provenance"].__setitem__(
                "quote",
                r["effective_date_provenance"]["quote"].replace("2021年12月27日", "2023年12月27日"),
            ),
        )

        # Case 2: announcement_clause sharing `(file, line)` — unmodified passes, mutated passage date fails
        joint_radio_title = "最高人民法院、最高人民检察院关于办理扰乱无线电通讯管理秩序等刑事案件适用法律若干问题的解释"
        joint_rec = next(
            json.loads(ln)
            for ln in jaa.OUT_RECORDS_PATH.read_text(encoding="utf-8").splitlines()
            if ln.strip() and json.loads(ln)["title"] == joint_radio_title
        )
        self.assertNotEqual(
            joint_rec["effective_date_provenance"]["quote"],
            joint_rec["passed_date_provenance"]["quote"],
        )
        jaa.validate_record_evidence_consistency(joint_rec, aliases)

        _assert_rejected_with_synced_hash(
            joint_radio_title,
            lambda r: r["effective_date_provenance"].__setitem__(
                "quote",
                r["effective_date_provenance"]["quote"].replace("2017年4月17日", "2019年4月17日"),
            ),
        )


if __name__ == "__main__":
    unittest.main()
