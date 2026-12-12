import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from norm_sources import CorpusIndex, Position, Rejection


class BeijingPensionAdjustmentTest(unittest.TestCase):
    def test_top_up_is_part_of_item_three(self):
        index = CorpusIndex()
        corpus = "beijing_pension_adjustment_2025"
        digest = index.meta[corpus]["sha256"]
        third = Position(corpus, digest, 0, 0, (2, 3))
        for quote in ("7118元及以下的，每人每月增加18元", "7118元以上的，每人每月增加3元",
                      "不含按本条第（一）款、第（二）款增加的调整金额", "补足到7136元"):
            index.check_quote(third, quote, 20250101)
        with self.assertRaisesRegex(Rejection, "not_yet_effective"):
            index.evidence(third, 20241231, "source")
        fourth = Position(corpus, digest, 0, 0, (2, 4))
        with self.assertRaisesRegex(Rejection, "quote_mismatch"):
            index.check_quote(fourth, "补足到7136元", 20250101)
        self.assertEqual(index.parsed[corpus][0].paragraphs[-1].items[-1],
                         "（二）民政部门管理的地方退休、退职人员按此通知执行。")
