import unittest

from norm_sources import CorpusIndex, Position, Rejection


class BeijingSocialInsuranceBasesTest(unittest.TestCase):
    def test_section_two_includes_both_examples_from_july(self):
        index = CorpusIndex()
        corpus = "beijing_social_insurance_bases_2026"
        digest = index.meta[corpus]["sha256"]
        self.assertEqual(list(index.parsed[corpus]), [0])
        self.assertEqual([p.text[:2] for p in index.parsed[corpus][0].paragraphs],
                         ["一、", "二、", "三、", "四、"])
        second = Position(corpus, digest, 0, 0, (2,))
        for quote in ("可在7270元和36348元之间选择月缴费基数。",
                      "月缴纳职工基本养老保险费7269.6元", "月缴纳职工基本养老保险费1454元"):
            index.check_quote(second, quote, 20260701)
        with self.assertRaisesRegex(Rejection, "not_yet_effective"):
            index.evidence(second, 20260630, "source")
        with self.assertRaisesRegex(Rejection, "quote_mismatch"):
            index.check_quote(second, "月缴纳职工基本医疗保险费593.68元", 20260701)
