"""Unit tests for M3.4 Deterministic Z3 National Numeric & Boundary Sweep Engine."""

from __future__ import annotations

import importlib.util
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import national_z3_sweep as z3s  # noqa: E402

HAS_Z3 = importlib.util.find_spec("z3") is not None


class PureParserAndArtifactTests(unittest.TestCase):
    """Tests that run unconditionally (with or without z3-solver installed)."""

    def test_chinese_numeral_and_yuan_parsing(self) -> None:
        self.assertEqual(z3s.parse_cn_number("五"), Fraction(5))
        self.assertEqual(z3s.parse_cn_number("十五"), Fraction(15))
        self.assertEqual(z3s.parse_cn_number("两千"), Fraction(2000))
        self.assertEqual(z3s.parse_cn_number("二千"), Fraction(2000))
        self.assertEqual(z3s.parse_cn_number("六十五"), Fraction(65))
        self.assertEqual(z3s.parse_cn_number("一点五"), Fraction(3, 2))
        self.assertEqual(z3s.parse_yuan_fen("五", "万元"), 5_000_000)
        self.assertEqual(z3s.parse_yuan_fen("五千", "元"), 500_000)
        self.assertEqual(z3s.parse_yuan_fen("一", "亿元"), 10_000_000_000)
        self.assertIsNone(z3s.parse_cn_number("非数字"))

    def test_rate_and_fraction_parsing(self) -> None:
        self.assertEqual(z3s.parse_rate_token("五倍"), Fraction(5))
        self.assertEqual(z3s.parse_rate_token("百分之十"), Fraction(1, 10))
        self.assertEqual(z3s.parse_rate_token("百分之一"), Fraction(1, 100))
        self.assertEqual(z3s.parse_rate_token("千分之五"), Fraction(5, 1000))
        self.assertEqual(z3s.parse_fraction_groups("十", "一", None), Fraction(1, 10))
        self.assertEqual(z3s.parse_fraction_groups("五", "一", None), Fraction(1, 5))
        self.assertEqual(z3s.parse_fraction_groups(None, None, "一"), Fraction(1))

    def test_canonical_id_is_deterministic_12_hex(self) -> None:
        a = z3s.canonical_finding_id("seed-1")
        b = z3s.canonical_finding_id("seed-1")
        c = z3s.canonical_finding_id("seed-2")
        self.assertEqual(a, b)
        self.assertNotEqual(a, c)
        self.assertEqual(len(a), 12)

    def test_committed_z3_outputs_valid_and_synced(self) -> None:
        errors = z3s.check_committed_outputs()
        self.assertEqual(errors, [], f"Committed M3.4 Z3 artifacts failed checks: {errors}")

        payload = json.loads(z3s.OUT_JSON.read_text(encoding="utf-8"))
        summary = payload["summary"]
        findings = payload["findings"]
        self.assertEqual(summary["live_statutes_scanned"], 300)
        self.assertEqual(summary["benchmark_recall"]["reproduced"], 5)
        self.assertEqual(summary["benchmark_recall"]["expected"], 5)
        self.assertGreaterEqual(summary["z3_only_missed_by_dual_llm"], 5)
        self.assertGreaterEqual(len(findings), 30)

        # Every Lean-proved finding must reference an existing declaration in the repo.
        for f in findings:
            if f["basis"] == "proved":
                self.assertTrue(f["lean_decl"], f"Missing lean_decl on proved finding {f['id']}")
                self.assertTrue(f["lean_file"], f"Missing lean_file on proved finding {f['id']}")
                lean_path = ROOT / f["lean_file"]
                self.assertTrue(lean_path.is_file(), f"Missing Lean file {f['lean_file']}")
                short_name = f["lean_decl"].split(".")[-1]
                self.assertIn(
                    f"theorem {short_name}",
                    lean_path.read_text(encoding="utf-8"),
                    f"Missing theorem {short_name} in {f['lean_file']}",
                )


@unittest.skipUnless(HAS_Z3, "install scripts/search-requirements.txt")
class Z3SolverEngineTests(unittest.TestCase):
    """Exact Z3 solver tests covering all 4 defect classes and anti-false-positive gates."""

    def test_class_a_threshold_ceiling_inversion_and_monotone_filter(self) -> None:
        # Commercial Bank Law Art. 73(2): <5w -> [5w, 50w], >=5w -> 1-5x => inversion at 50,000 RMB
        sent_bad = (
            "违法所得五万元以上的，并处违法所得一倍以上五倍以下罚款；"
            "没有违法所得或者违法所得不足五万元的，处五万元以上五十万元以下罚款。"
        )
        invs, mono, clamped = z3s.scan_class_a_sentence(sent_bad)
        self.assertEqual(len(invs), 1)
        self.assertEqual(mono, 0)
        self.assertEqual(clamped, 0)
        self.assertTrue(invs[0]["z3"]["ceiling_inversion"])
        self.assertFalse(invs[0]["z3"]["floor_inversion"])
        self.assertEqual(invs[0]["z3"]["witness_x_fen"], 5_000_000)
        self.assertTrue(invs[0]["z3"]["patch_monotone_verified"])

        # Securities Law Art. 181(2): <2000w -> [200w, 2000w], >=2000w -> 10%-1x => monotone!
        sent_good = (
            "并处以违法所得百分之十以上一倍以下的罚款；"
            "没有违法所得或者违法所得不足二千万元的，处以二百万元以上二千万元以下的罚款。"
        )
        invs_ok, mono_ok, clamped_ok = z3s.scan_class_a_sentence(sent_good)
        self.assertEqual(invs_ok, [])
        self.assertEqual(mono_ok, 1)
        self.assertEqual(clamped_ok, 0)

        # Drug Admin Law Art. 117 floor-clamped clause -> zero false positives!
        sent_clamped = (
            "并处违法生产、销售的药品货值金额十倍以上二十倍以下的罚款；"
            "违法生产、批发的药品货值金额不足十万元的，按十万元计算。"
        )
        invs_c, _, clamped_c = z3s.scan_class_a_sentence(sent_clamped)
        self.assertEqual(invs_c, [])
        self.assertEqual(clamped_c, 1)

        # Advertising Law Art. 58 safety valve ("明显偏低") -> zero false positives!
        sent_ad = (
            "处广告费用一倍以上三倍以下的罚款，广告费用无法计算或者明显偏低的，处十万元以上二十万元以下的罚款；"
            "情节严重的，处广告费用三倍以上五倍以下的罚款，广告费用无法计算或者明显偏低的，处二十万元以上一百万元以下的罚款。"
        )
        invs_ad, mono_ad, _ = z3s.scan_class_a_sentence(sent_ad)
        self.assertEqual(invs_ad, [])
        self.assertEqual(mono_ad, 1)

    def test_class_a_severity_complete_interval_inversion(self) -> None:
        # Company Law Art. 252: general [5w, 20w] vs severe [5%, 15%]
        sent = (
            "可以处以五万元以上二十万元以下的罚款；"
            "情节严重的，处以虚假出资或者未出资金额百分之五以上百分之十五以下的罚款；"
            "对直接负责的主管人员和其他直接责任人员处以一万元以上十万元以下的罚款。"
        )
        invs, _, _ = z3s.scan_class_a_sentence(sent)
        self.assertEqual(len(invs), 1)
        zr = invs[0]["z3"]
        self.assertTrue(zr["ceiling_inversion"])
        self.assertTrue(zr["floor_inversion"])
        self.assertTrue(zr["complete_interval_inversion"])
        self.assertEqual(zr["ceiling_band_upper_fen"], Fraction(400_000_000, 3))
        self.assertEqual(zr["complete_band_upper_fen"], Fraction(100_000_000, 3))

    def test_class_a_antimonopoly_art58_zero_sales_allowed(self) -> None:
        sent = (
            "经营者违反本法规定实施集中，且具有或者可能具有排除、限制竞争效果的，"
            "处上一年度销售额百分之十以下的罚款；不具有排除、限制竞争效果的，处五百万元以下的罚款。"
        )
        invs, _, _ = z3s.scan_class_a_sentence(sent)
        self.assertEqual(len(invs), 1)
        self.assertEqual(invs[0]["mode"], "severity_zero_allowed")
        self.assertEqual(invs[0]["z3"]["witness_x_fen"], 0)
        self.assertEqual(invs[0]["z3"]["ceiling_band_upper_fen"], Fraction(5_000_000_000))

    def test_class_b_integer_ratio_unsat(self) -> None:
        # Local Organic Law Art. 27(1) x Art. 29(3): 1/10 .. 1/5 => UNSAT for n = 1, 2, 3, 4
        res_org = z3s.z3_solve_ratio_unsat(Fraction(1, 10), Fraction(1, 5), max_n=12)
        self.assertEqual(res_org["unsat_ns"], [1, 2, 3, 4])
        self.assertEqual(res_org["first_sat_n"], 5)
        self.assertEqual(res_org["first_sat_d"], 1)
        self.assertTrue(res_org["patch_all_sat"])

        # Election Law Art. 31(2) & PLA Election Measures Art. 19(2): 1/5 .. 1/2 => UNSAT for n = 1
        res_el = z3s.z3_solve_ratio_unsat(Fraction(1, 5), Fraction(1, 2), max_n=10)
        self.assertEqual(res_el["unsat_ns"], [1])
        self.assertEqual(res_el["first_sat_n"], 2)
        self.assertTrue(res_el["patch_all_sat"])

        # Direct election 1/3 .. 1: always solvable for all n >= 1!
        res_dir = z3s.z3_solve_ratio_unsat(Fraction(1, 3), Fraction(1, 1), max_n=10)
        self.assertEqual(res_dir["unsat_ns"], [])

    def test_class_c_boundary_gap_and_overlap_filtering(self) -> None:
        # Company Law Art. 265(2): >50% and <50% leaves exact 1/2 uncovered
        gap = z3s.z3_solve_boundary_gap(Fraction(1, 2))
        self.assertTrue(gap["gap_sat"])
        self.assertEqual(gap["witness"], "1/2")
        self.assertTrue(gap["patch_verified"])

        # Public Culture Law Art. 62(1): >=5000 mandatory vs <=5000 discretionary => substantive conflict
        ovl_bad = z3s.z3_solve_boundary_overlap(
            Fraction(5000),
            lo_val_at_thr=Fraction(10000),
            hi_val_at_thr=Fraction(25000),
            lo_modality="discretionary",
            hi_modality="mandatory",
        )
        self.assertTrue(ovl_bad["overlap_sat"])
        self.assertTrue(ovl_bad["substantive_conflict"])
        self.assertTrue(ovl_bad["patch_verified"])

        # IIT Law Art. 6(4): <=4000 (deduct 800 -> 3200) vs >=4000 (deduct 20% -> 3200) => continuous!
        ovl_ok = z3s.z3_solve_boundary_overlap(
            Fraction(4000),
            lo_val_at_thr=Fraction(3200),
            hi_val_at_thr=Fraction(3200),
            lo_modality="mandatory",
            hi_modality="mandatory",
        )
        self.assertTrue(ovl_ok["overlap_sat"])
        self.assertTrue(ovl_ok["continuous_harmless"])
        self.assertFalse(ovl_ok["substantive_conflict"])

    def test_class_d_age_leadtime_and_reconsideration_solvers(self) -> None:
        # Notary Law Art. 18(2) x Art. 24(2): age 65 overlap
        age_res = z3s.z3_solve_age_overlap(25, 65, 65)
        self.assertTrue(age_res["overlap_sat"])
        self.assertEqual(age_res["witness_age"], 65)
        self.assertTrue(age_res["patch_verified"])

        # Legislation Law Art. 13: cap 60m, lead 6m => T in {1..5} UNSAT
        lead_res = z3s.z3_solve_leadtime_unsat(60, 6)
        self.assertEqual(lead_res["unsat_months"], [1, 2, 3, 4, 5])

        # Admin Reconsideration Law Art. 20 (60d) vs 15d special law => 45-day conflict window [16, 60]
        rec_clash = z3s.z3_solve_reconsideration_clash(15, 60)
        self.assertTrue(rec_clash["clash_sat"])
        self.assertEqual(rec_clash["min_conflict_day"], 16)
        self.assertEqual(rec_clash["max_conflict_day"], 60)
        self.assertEqual(rec_clash["conflict_window_days"], 45)
        # 90d special law satisfies "> 60d" exception => no clash!
        self.assertFalse(z3s.z3_solve_reconsideration_clash(90, 60)["clash_sat"])

        # Extradition Law Art. 25: 7d submit < 10d objection => day 8 witness
        ord_res = z3s.z3_solve_deadline_order_clash(7, 10)
        self.assertTrue(ord_res["clash_sat"])
        self.assertEqual(ord_res["first_post_submit_objection_day"], 8)


if __name__ == "__main__":
    unittest.main()
