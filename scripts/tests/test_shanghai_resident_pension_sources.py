"""Regression checks for the notices' printed structure, quotes and expiry."""
from pathlib import Path
import tempfile
import unittest

from norm_sources import CorpusIndex, Position, Rejection
from parsers import child_paths, parse_single_markdown, parse_unnumbered_notice, parse_unnumbered_reply


class ShanghaiResidentPensionSourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = CorpusIndex()

    def position(self, name, path):
        corpus = "shanghai_resident_pension_" + name
        return Position(corpus, self.index.meta[corpus]["sha256"], 0, 0, path)

    def test_measures_captions_and_window(self):
        corpus = "shanghai_resident_pension_measures"
        articles = self.index.parsed[corpus]
        self.assertEqual(list(articles), list(range(1, 29)))
        self.assertEqual(articles[18].header_raw, "第十八条 （制度内转移接续）")
        self.assertEqual(len(articles[18].paragraphs), 2)
        for number, quote in (
            (1, "可以在迁入地申请转移养老保险关系，一次性转移个人账户全部储存额"),
            (2, "已经按照规定领取城乡居民养老保险待遇的，无论户籍是否迁移，其养老保险关系不转移。"),
        ):
            pos = Position(corpus, self.index.meta[corpus]["sha256"], 18, 0, (number,))
            for day in (20240501, 20290430):
                self.index.check_quote(pos, quote, day)
            for day, error in ((20240430, "not_yet_effective"), (20290501, "no_longer_effective")):
                with self.assertRaisesRegex(Rejection, error):
                    self.index.evidence(pos, day, "source")

        with tempfile.TemporaryDirectory() as directory:
            p = Path(directory) / "missing.md"
            p.write_text("<!-- INFO END -->\n\n第一条 正文。\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing article caption"):
                parse_single_markdown(corpus, p, p.name)

    def test_sections_and_items_are_not_numbered_articles(self):
        for name, count in (("implementation", 13), ("subsidy", 3)):
            pos = self.position(name, ())
            self.assertEqual(list(self.index.parsed[pos.corpus]), [0])
            self.assertEqual(
                [p.para_no for p in self.index.parsed[pos.corpus][0].paragraphs],
                list(range(1, count + 1)),
            )

        for path, wording in (
            ((4, 4), "（四）补缴标准由参保人员在办理补缴费手续时的年度缴费标准中自主选择。"),
            ((4, 5), "（五）补缴费不享受政府补贴，继续按年缴费期间享受政府补贴。"),
        ):
            self.index.check_quote(self.position("implementation", path), wording, 20261211)
        with self.assertRaisesRegex(Rejection, "missing_path"):
            self.index.locate(self.position("implementation", (4, 6)), "source")

    def test_interest_and_rounding_share_the_same_item(self):
        pos = self.position("implementation", (6, 3))
        self.index.check_quote(
            pos,
            "（三）个人账户储存额按国家规定计息，具体记账利率每年由市人力资源社会保障局会同市财政局制定。"
            "\n\n个人账户储存额按照自然年度计息；参保人员当年缴纳的养老保险费从记入个人账户的次月起开始计息；"
            "个人账户储存额存满全年的，根据个人账户记账利率计算年利息；未存满全年的，"
            "根据实际存续的月份数乘以个人账户记账利率的十二分之一计算利息。个人账户储存额计算利息后见分进角。",
            20261212,
        )

    def test_two_notices_use_the_same_inclusive_last_day(self):
        for name, path in (("implementation", (4, 5)), ("implementation", (6, 3)), ("subsidy", (1,))):
            pos = self.position(name, path)
            for day in (20240501, 20290430):
                self.assertEqual(self.index.evidence(pos, day, "source"), "edition")
            for day, expected in (
                (20240430, "not_yet_effective"),
                (20290501, "no_longer_effective"),
            ):
                with self.assertRaisesRegex(Rejection, expected):
                    self.index.evidence(pos, day, "source")

        self.index.check_quote(
            self.position("subsidy", (1,)),
            "800元、1300元、1700元、2300元、3300元、5300元、7300元共7个档次，"
            "各档次对应的缴费补贴标准分别为每年270元、400元、450元、525元、575元、675元、730元。",
            20261211,
        )

    def test_missing_item_number_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            p = Path(directory) / "notice.md"
            p.write_text("<!-- INFO END -->\n\n一、缴费\n\n（一）测试。\n\n（三）测试。\n",
                         encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Nonconsecutive notice item"):
                parse_unnumbered_notice("test", p, p.name)

    def test_notice_continuations_keep_scope_without_relaxing_reply_parser(self):
        with tempfile.TemporaryDirectory() as directory:
            p = Path(directory) / "notice.md"
            p.write_text(
                "<!-- INFO END -->\n\n一、缴费\n\n本节正文。\n\n"
                "（一）首项正文。\n\n同项续行。\n\n二、施行\n\n本节结束。\n",
                encoding="utf-8",
            )
            (body,) = parse_unnumbered_notice("test", p, p.name)
            self.assertEqual(child_paths(body), [[1, 1]])
            self.assertEqual(body.paragraphs[0].text, "一、缴费\n本节正文。")
            self.assertEqual(body.paragraphs[0].items, ["（一）首项正文。\n同项续行。"])
            self.assertEqual(body.paragraphs[1].text, "二、施行\n本节结束。")
            with self.assertRaisesRegex(ValueError, "Unscoped text after reply sections"):
                parse_unnumbered_reply("test", p, p.name)
