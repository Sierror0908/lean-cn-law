"""Regression fixtures for selecting one official edition from a combined publication."""
from __future__ import annotations

import hashlib
import json
import shutil
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from civil_sources import civil_self_scopes, verify_civil_corpus
from court_sources import OfficialSource, extract_official_text, official_paragraphs
from fetch_corpus import SPECS


HTML = """<div>第一条 域外广告</div><div class="txt_txt">
<p>第一条公告之外的内容</p><p>旧文结尾。</p>
<section><p>根据有关法律，制定本解释。</p><p>一、一般规定</p>
<p>第一条第一个<span>完整</span>条文。<br />继续款，包括标点；</p>
<p>（一）测试项目。</p><p>第二条 本解释自2026年6月30日起施行。</p>
<p>本解释施行后尚未终审的案件，适用本解释。</p></section>
<p>相关链接：不属于规范正文</p></div><footer>末尾索引</footer>"""
SOURCE = OfficialSource(
    url="https://www.court.gov.cn/zixun/xiangqing/1.html",
    start_marker="根据有关法律，制定本解释。",
    end_marker="本解释施行后尚未终审的案件",
)
BODY = (
    "根据有关法律，制定本解释。\n\n"
    "## 一、一般规定\n\n"
    "第一条 第一个完整条文。\n\n继续款，包括标点；\n\n"
    "（一）测试项目。\n\n第二条 本解释自2026年6月30日起施行。\n\n"
    "本解释施行后尚未终审的案件，适用本解释。\n"
)
PLAINTEXT_URL = "http://www.npc.gov.cn/c2/c30834/202011/t20201119_308800.html"


class CourtSourcesTest(unittest.TestCase):
    def test_annuity_notice_excludes_unrelated_tax_provisions(self):
        from norm_sources import CorpusIndex, Position, Rejection

        index = CorpusIndex()
        corpus = "iit_transition_notice"
        digest = index.meta[corpus]["sha256"]
        self.assertEqual([p.para_no for p in index.parsed[corpus][0].paragraphs], [4])
        fourth = Position(corpus, digest, 0, 0, (4,))
        index.check_quote(fourth, "按季领取的，平均分摊计入各月", 20261212)
        self.assertEqual(index.evidence(fourth, 20261212, "source"), "edition")
        with self.assertRaisesRegex(Rejection, "not_yet_effective"):
            index.evidence(fourth, 20181231, "source")
        for path, quote in (((1, 1), "全年一次性奖金"), ((7, 2), "外籍个人")):
            absent = Position(corpus, digest, 0, 0, path)
            with self.assertRaisesRegex(Rejection, "missing_path"):
                index.check_quote(absent, quote, 20261212)
            with self.assertRaisesRegex(Rejection, "missing_path"):
                index.evidence(absent, 20261212, "source")

    def test_registered_official_hosts(self):
        from court_sources import OFFICIAL_HOSTS
        from urllib.parse import urlsplit

        for spec in SPECS:
            if spec.official_source:
                with self.subTest(corpus=spec.id):
                    self.assertIn(urlsplit(spec.official_source.url).hostname, OFFICIAL_HOSTS)

    def test_pension_transfer_opinions_keep_twelve_points_and_continuations(self):
        from parsers import parse_unnumbered_reply

        spec = next(s for s in SPECS if s.id == "pension_transfer_opinions")
        path = Path(__file__).resolve().parents[2] / "corpus" / spec.local_file
        article, = parse_unnumbered_reply(spec.id, path, spec.local_file, multiline=True)
        self.assertEqual(article.article_no, 0)
        self.assertEqual([p.para_no for p in article.paragraphs], list(range(1, 13)))
        for point, heading, lines in [(4, "四、关于临时基本养老保险缴费账户", 4),
                                      (5, "五、关于户籍所在地", 3),
                                      (7, "七、关于待遇领取地", 2)]:
            with self.subTest(point=point):
                text = article.paragraphs[point - 1].text.splitlines()
                self.assertEqual((text[0], len(text)), (heading, lines))

    def test_pension_transfer_measures_keep_all_articles_and_numbered_items(self):
        from parsers import parse_single_markdown

        spec = next(s for s in SPECS if s.id == "pension_transfer_measures")
        path = Path(__file__).resolve().parents[2] / "corpus" / spec.local_file
        articles = parse_single_markdown(spec.id, path, spec.local_file)
        self.assertEqual([a.article_no for a in articles], list(range(1, 14)))
        for article_no, markers in [(5, "(一) (二) (三)"), (6, "(一) (二) (三) (四)")]:
            with self.subTest(article_no=article_no):
                paragraph, = articles[article_no - 1].paragraphs
                self.assertEqual([item[:3] for item in paragraph.items], markers.split())
    def test_older_unemployed_pension_notice_window(self):
        from dated_references import day_key
        from norm_sources import CorpusIndex, Position, Rejection

        index = CorpusIndex()
        corpus = "older_unemployed_pension_notice"
        entry = index.meta[corpus]
        self.assertEqual(entry["document_number"], "人社部发〔2024〕76号")
        sections = list(index.parsed[corpus].values())
        self.assertEqual([s.header_raw for s in sections], [f"{n}、" for n in "一二三四五六"])
        self.assertTrue(sections[4].paragraphs[0].text.startswith("五、关于停缴情形。"))
        closing = Position(corpus, entry["sha256"], 6, 0, (3,))
        for day in ("2025-01-01", "2039-12-31"):
            index.check_quote(closing, "本通知自2025年1月1日起开始施行，执行至2039年12月31日。", day_key(day))
            self.assertEqual(index.evidence(closing, day_key(day), "source"), "edition")
        with self.assertRaisesRegex(Rejection, "not_yet_effective"):
            index.evidence(closing, day_key("2024-12-31"), "source")
        with self.assertRaisesRegex(Rejection, "no_longer_effective"):
            index.evidence(closing, day_key("2040-01-01"), "source")

    def test_personal_pension_notice_source_item_and_effective_date(self):
        from dated_references import day_key
        from norm_sources import CorpusIndex, Position, Rejection
        from parsers import child_paths

        corpus_id = "personal_pension_withdrawal_notice"
        index = CorpusIndex()
        entry = index.meta[corpus_id]
        self.assertEqual(entry["document_number"], "人社部发〔2025〕39号")
        self.assertEqual(entry["norm_level"], "normativeDocument")
        provisions = list(index.parsed[corpus_id].values())
        self.assertEqual([p.header_raw for p in provisions], [f"{n}、" for n in "一二三四五六七"])
        self.assertEqual(child_paths(provisions[0]), [[1, n] for n in range(1, 7)])
        self.assertTrue(provisions[0].paragraphs[1].text.startswith("参加人死亡的"))

        item = Position(corpus_id, entry["sha256"], 1, 0, (1, 4))
        quote = ("（四）申请领取个人养老金之日前12个月内，本人或配偶、未成年子女发生的与基本医保相关的医药费用支出，"
                 "扣除医保报销后个人负担（指医保目录范围内的自付部分）累计超过本省（自治区、直辖市）"
                 "上一年度居民人均可支配收入的；")
        day = day_key("2025-09-01")
        index.check_quote(item, quote, day)
        with self.assertRaisesRegex(Rejection, "quote_mismatch"):
            index.check_quote(item, quote.replace("超过", "达到"), day)
        self.assertEqual(index.evidence(item, day, "source"), "edition")
        with self.assertRaisesRegex(Rejection, "not_yet_effective"):
            index.evidence(item, day_key("2025-08-31"), "source")
    def test_social_insurance_implementation_locks_article_six_paragraphs(self):
        from parsers import parse_single_markdown

        root = Path(__file__).resolve().parents[2]
        spec = next(s for s in SPECS if s.id == "social_insurance_law_implementation")
        path = root / "corpus" / spec.local_file
        articles = parse_single_markdown(spec.id, path, spec.local_file)
        self.assertEqual([a.article_no for a in articles], list(range(1, 31)))
        self.assertEqual(len(articles[5].paragraphs), 2)
        source = replace(spec.official_source, expected_text_sha256=None)
        html = (
            '<div>为了实施《中华人民共和国社会保险法》，正文外。</div>'
            '<div class="gsj_htmlcon_bot"><p>公布令与署名</p>'
            '<p>为了实施《中华人民共和国社会保险法》，制定本规定。</p>'
            '<p>第一章&nbsp; 关于基本养老保险</p>'
            '<p>第六条&nbsp; 第一款。</p><p>第二款。</p>'
            '<p>第三十条&nbsp; 施行条款。</p><p>附件：</p></div>'
        )
        self.assertEqual(
            extract_official_text(source, html),
            '为了实施《中华人民共和国社会保险法》，制定本规定。\n\n'
            '## 第一章 关于基本养老保险\n\n第六条 第一款。\n\n第二款。\n\n第三十条 施行条款。\n',
        )

    def test_pension_transition_includes_only_the_eleven_measure_articles(self):
        from parsers import child_paths, parse_single_markdown

        root = Path(__file__).resolve().parents[2]
        spec = next(s for s in SPECS if s.id == "pension_system_transition")
        path = root / "corpus" / spec.local_file
        articles = parse_single_markdown(spec.id, path, spec.local_file)
        self.assertEqual([a.article_no for a in articles], list(range(1, 12)))
        self.assertEqual([len(a.paragraphs) for a in articles[4:7]], [1, 1, 1])
        self.assertEqual(child_paths(articles[8]), [[1, 1], [1, 2], [1, 3], [1, 4]])
        body = path.read_text(encoding="utf-8").split("<!-- INFO END -->\n\n", 1)[1]
        self.assertEqual(hashlib.sha256(body.encode()).hexdigest(),
                         spec.official_source.expected_text_sha256)

    def test_foreign_worker_registration_paragraphs(self):
        from parsers import parse_single_markdown

        spec = next(s for s in SPECS if s.id == "foreign_worker_insurance")
        path = Path(__file__).resolve().parents[2] / "corpus" / spec.local_file
        articles = parse_single_markdown(spec.id, path, spec.local_file)
        self.assertEqual([a.article_no for a in articles], list(range(1, 13)))
        self.assertEqual([len(a.paragraphs) for a in articles[2:4]], [2, 3])
        self.assertEqual(len(articles[-1].paragraphs), 1)

    def test_fund_advance_measures_are_complete_and_keep_article_6_items(self):
        from parsers import child_paths, parse_single_markdown

        spec = next(s for s in SPECS if s.id == "social_insurance_fund_advance_measures")
        path = Path(__file__).resolve().parents[2] / "corpus" / spec.local_file
        body = path.read_text(encoding="utf-8").split("<!-- INFO END -->\n\n", 1)[1]
        self.assertEqual(hashlib.sha256(body.encode()).hexdigest(),
                         spec.official_source.expected_text_sha256)
        articles = parse_single_markdown(spec.id, path, spec.local_file)
        self.assertEqual([a.article_no for a in articles], list(range(1, 19)))
        self.assertEqual([len(a.paragraphs) for a in articles[5:8]], [2, 1, 1])
        self.assertEqual(child_paths(articles[5]), [[2, 1], [2, 2], [2, 3], [2, 4]])

    def test_insurance_article_56_excerpt_is_complete_and_pinned(self):
        from parsers import parse_single_markdown

        spec = next(s for s in SPECS if s.id == "insurance_law_2015_article_56")
        path = Path(__file__).resolve().parents[2] / "corpus" / spec.local_file
        body = path.read_text(encoding="utf-8").split("<!-- INFO END -->\n\n", 1)[1]
        self.assertEqual(hashlib.sha256(body.encode()).hexdigest(),
                         spec.official_source.expected_text_sha256)
        articles = parse_single_markdown(spec.id, path, spec.local_file)
        self.assertEqual([(a.article_no, len(a.paragraphs)) for a in articles], [(56, 4)])

    def test_slice_preserves_text_and_transition_paragraph(self):
        self.assertEqual(extract_official_text(SOURCE, HTML), BODY)

    def test_official_article_heading_preserves_suffix(self):
        html = HTML.replace(
            "第一条第一个<span>完整</span>条文。",
            "第十七条之一已有正文。</p><p>第三十七条之一　还有正文。",
        )
        self.assertIn("第十七条之一 已有正文。\n\n第三十七条之一 还有正文。",
                      extract_official_text(SOURCE, html))

    def test_criminal_general_body_matches_pinned_official_edition(self):
        root = Path(__file__).resolve().parents[2]
        spec = next(s for s in SPECS if s.id == "criminal_law_general")
        entries = json.loads((root / "corpus/manifest.json").read_text(encoding="utf-8"))["corpora"]
        entry = next(e for e in entries if e["id"] == spec.id)
        self.assertEqual(entry["source_url"], spec.official_source.url)
        self.assertEqual(entry["amended_date"], spec.amended_date)
        self.assertEqual(entry["effective_date"], spec.effective_date)
        raw = (root / entry["local_file"]).read_text(encoding="utf-8")
        _header, body = raw.split("<!-- INFO END -->\n\n", 1)
        self.assertEqual(hashlib.sha256(body.encode()).hexdigest(),
                         spec.official_source.expected_text_sha256)

    def test_beneficial_ownership_measures_pinned_and_self_refs_extracted(self):
        from parsers import extract_refs_for_corpus, parse_single_markdown

        root = Path(__file__).resolve().parents[2]
        spec = next(s for s in SPECS if s.id == "beneficial_ownership_measures")
        entries = json.loads((root / "corpus/manifest.json").read_text(encoding="utf-8"))["corpora"]
        entry = next(e for e in entries if e["id"] == spec.id)
        self.assertEqual(entry["norm_level"], "departmentalRule")
        self.assertEqual(entry["effective_date"], "2024-11-01")
        raw = (root / entry["local_file"]).read_text(encoding="utf-8")
        _header, body = raw.split("<!-- INFO END -->\n\n", 1)
        self.assertEqual(hashlib.sha256(body.encode()).hexdigest(),
                         spec.official_source.expected_text_sha256)
        articles = parse_single_markdown(spec.id, root / entry["local_file"], entry["local_file"])
        self.assertEqual([a.article_no for a in articles], list(range(1, 18)))
        refs = extract_refs_for_corpus({spec.id: {a.article_no: a for a in articles}})
        edges = {(r.source_article, r.source_para, r.target_article, r.target_para) for r in refs}
        self.assertEqual(len(refs), 4)
        self.assertTrue(all(r.resolved and not r.is_external for r in refs))
        self.assertEqual(edges, {(6, 2, 6, 1), (8, 1, 6, None), (10, 1, 3, None), (11, 2, 6, 1)})

    def test_road_traffic_official_editions_and_citations(self):
        from parsers import child_paths, extract_refs_for_corpus, parse_single_markdown

        root = Path(__file__).resolve().parents[2]
        manifest = json.loads((root / "corpus/manifest.json").read_text(encoding="utf-8"))
        entries = {entry["id"]: entry for entry in manifest["corpora"]}
        specs = {spec.id: spec for spec in SPECS}
        law, regulation = "road_traffic_safety_law", "road_traffic_safety_law_impl"
        statutes = {}
        for corpus_id, end, effective in (
            (law, 124, "2021-04-29"),
            (regulation, 115, "2017-10-07"),
            ("traffic_accident_interp1", 26, "2021-01-01"),
        ):
            with self.subTest(corpus=corpus_id):
                entry = entries[corpus_id]
                spec = specs[corpus_id]
                self.assertEqual(entry["source_url"], spec.official_source.url)
                self.assertEqual(entry["effective_date"], effective)
                path = root / entry["local_file"]
                body = path.read_text(encoding="utf-8").split("<!-- INFO END -->\n\n", 1)[1]
                self.assertEqual(hashlib.sha256(body.encode()).hexdigest(),
                                 spec.official_source.expected_text_sha256)
                articles = parse_single_markdown(corpus_id, path, entry["local_file"])
                self.assertEqual([a.article_no for a in articles], list(range(1, end + 1)))
                statutes[corpus_id] = {a.article_no: a for a in articles}

        self.assertEqual(entries[regulation]["parent_law_id"], law)
        self.assertIn([1, 2], child_paths(statutes[regulation][51]))
        self.assertIn([1, 3], child_paths(statutes[regulation][68]))
        self.assertEqual(len(statutes[regulation][52].paragraphs), 1)
        self.assertEqual(len(statutes[regulation][70].paragraphs), 2)
        refs = {
            (r.source_law_id, r.source_article, r.source_para,
             r.target_law_id, r.target_article): r
            for r in extract_refs_for_corpus(statutes)
        }
        for key in (
            (regulation, 24, 2, regulation, 23),
            (regulation, 52, 1, regulation, 51),
            (regulation, 69, 1, regulation, 68),
            *((regulation, 107, 1, law, target) for target in (92, 95, 96, 98)),
            ("traffic_accident_interp1", 11, 1, law, 76),
            ("traffic_accident_interp1", 11, 2, law, 76),
        ):
            with self.subTest(citation=key):
                self.assertTrue(refs[key].resolved)
                self.assertFalse(refs[key].is_external)
        self.assertIn("第(二)项、第(三)项", refs[regulation, 52, 1, regulation, 51].words)
        self.assertIn("第(一)项、第(二)项和第(三)项", refs[regulation, 69, 1, regulation, 68].words)

    def test_gazette_body_excludes_surrounding_material(self):
        spec = next(s for s in SPECS if s.id == "beneficial_ownership_measures")
        source = replace(spec.official_source, expected_text_sha256=None)
        html = (
            '<p>第一条 为提高市场透明度（正文外）</p>'
            '<div class="trs_editor_view TRS_UEDITOR"><p>令及署名</p>'
            '<p>第一条　为提高市场透明度……</p>'
            '<p>第十七条　<span>本办法自2024年11月1日起施行。</span></p>'
            '<p>页尾</p></div>'
        )
        self.assertEqual(extract_official_text(source, html),
                         "第一条 为提高市场透明度……\n\n第十七条 本办法自2024年11月1日起施行。\n")

    def test_pin_rejects_same_structure_with_changed_wording(self):
        pinned = replace(SOURCE, expected_text_sha256=hashlib.sha256(BODY.encode()).hexdigest())
        self.assertEqual(extract_official_text(pinned, HTML), BODY)
        with self.assertRaisesRegex(ValueError, "text drift"):
            extract_official_text(pinned, HTML.replace("适用本解释。", "不适用本解释。"))

    def test_plaintext_sources_match_only_the_exact_registered_url(self):
        from unittest.mock import patch
        from urllib.parse import urlsplit
        import court_sources

        default_port = PLAINTEXT_URL.replace("http://www.npc.gov.cn/", "http://www.npc.gov.cn:80/")
        self.assertIsNone(urlsplit(PLAINTEXT_URL).port)
        self.assertEqual(urlsplit(default_port).port, 80)
        with patch.object(court_sources, "PLAINTEXT_OFFICIAL_SOURCES",
                          frozenset({PLAINTEXT_URL, default_port})):
            # 精确登记的白名单 URL 通过；未写端口的与显式默认端口 :80 各自按完整字符串登记。
            court_sources._validate_url(PLAINTEXT_URL)
            court_sources._validate_url(default_port)
            rejected = (
                "http://www.npc.gov.cn/c2/c30834/202604/t20260430_454303.html",  # 同 host 其它路径
                PLAINTEXT_URL + "?x=1",
                PLAINTEXT_URL + "/",
                PLAINTEXT_URL + "#section",
                PLAINTEXT_URL.replace("www.npc.gov.cn", "www.sz.gov.cn"),
                PLAINTEXT_URL.replace("www.npc.gov.cn", "www.gov.cn"),
                PLAINTEXT_URL.replace("www.npc.gov.cn", "npc.gov.cn"),
                PLAINTEXT_URL.replace("www.npc.gov.cn", "www.court.gov.cn"),
                PLAINTEXT_URL.replace("www.npc.gov.cn", "evil.example"),
                PLAINTEXT_URL.replace("http://", "https://"),  # www.npc.gov.cn 不是 https 官方主机
            )
            for url in rejected:
                with self.subTest(url=url):
                    with self.assertRaisesRegex(ValueError, "Unsupported official source URL"):
                        court_sources._validate_url(url)

    def test_plaintext_registry_rejects_credentials_and_nondefault_ports(self):
        from unittest.mock import patch
        import court_sources

        path = "/c2/c30834/202011/t20201119_308800.html"
        registered = (
            PLAINTEXT_URL,
            "http://user@www.npc.gov.cn" + path,
            "http://user:password@www.npc.gov.cn" + path,
            "http://www.npc.gov.cn:8080" + path,
            "http://www.npc.gov.cn:443" + path,
            "http://www.npc.gov.cn:8443" + path,
        )
        # 即使这些 URL 被误登记，凭据与非默认端口也必须拒绝。
        with patch.object(court_sources, "PLAINTEXT_OFFICIAL_SOURCES", frozenset(registered)):
            court_sources._validate_url(PLAINTEXT_URL)
            for url in registered[1:]:
                with self.subTest(url=url):
                    with self.assertRaisesRegex(ValueError, "Unsupported official source URL"):
                        court_sources._validate_url(url)

    def test_unregistered_plaintext_is_rejected_even_on_an_official_host(self):
        import court_sources

        # www.court.gov.cn 是 OFFICIAL_HOSTS 的 HTTPS 主机，但明文 HTTP 不在白名单。
        self.assertIn("www.court.gov.cn", court_sources.OFFICIAL_HOSTS)
        for url in ("http://www.court.gov.cn/test",
                    "http://www.court.gov.cn:80/test",
                    "http://www.gov.cn/zhengce/index.htm"):
            with self.subTest(url=url):
                with self.assertRaisesRegex(ValueError, "Unsupported official source URL"):
                    court_sources._validate_url(url)

    def test_https_official_policy_is_unchanged(self):
        import court_sources

        for url in ("https://www.court.gov.cn/zixun/xiangqing/1.html",
                    "https://www.gov.cn/zhengce/zhengceku/202407/content_1.htm",
                    "https://www.court.gov.cn:443/test"):
            with self.subTest(url=url):
                court_sources._validate_url(url)
        for url in ("https://example.com/notice.html",
                    "https://www.court.gov.cn.evil.example/test",
                    "https://www.court.gov.cn:8443/test",
                    "https://user@www.court.gov.cn/test",
                    "ftp://www.court.gov.cn/test",
                    "file:///etc/hosts"):
            with self.subTest(url=url):
                with self.assertRaisesRegex(ValueError, "Unsupported official source URL"):
                    court_sources._validate_url(url)

    def test_redirect_targets_are_revalidated_against_the_plaintext_allowlist(self):
        from unittest.mock import patch
        import urllib.request
        import court_sources

        handler = court_sources._OfficialRedirectHandler()
        origin = "https://www.court.gov.cn/zixun/xiangqing/1.html"
        other_path = "http://www.npc.gov.cn/c2/c30834/202604/t20260430_454303.html"
        with patch.object(court_sources, "PLAINTEXT_OFFICIAL_SOURCES", frozenset({PLAINTEXT_URL})):
            for target in (
                other_path,                                              # 同 host 不同路径的 http
                "http://www.court.gov.cn/test",                          # 官方 host 但未登记的 http
                "http://www.npc.gov.cn:8080/c2/c30834/202011/t20201119_308800.html",
                "http://evil.example/official.html",
                "https://evil.example/official.html",
                "https://www.court.gov.cn:8443/test",
            ):
                with self.subTest(rejected=target):
                    with self.assertRaisesRegex(ValueError, "Unsupported official source URL"):
                        handler.redirect_request(
                            urllib.request.Request(origin), None, 302, "Found", {}, target)
            for target in (
                PLAINTEXT_URL,                                           # 同一条已登记 http URL
                "https://www.gov.cn/zhengce/zhengceku/202407/content_1.htm",  # https + OFFICIAL_HOSTS
                origin,
            ):
                with self.subTest(allowed=target):
                    redirected = handler.redirect_request(
                        urllib.request.Request(origin), None, 302, "Found", {}, target)
                    self.assertEqual(redirected.full_url, target)

    def test_plaintext_sources_require_a_body_pin(self):
        from court_sources import _check_pin

        plaintext = replace(SOURCE, url=PLAINTEXT_URL)
        pin = hashlib.sha256(BODY.encode("utf-8")).hexdigest()
        pinned = replace(plaintext, expected_text_sha256=pin)
        self.assertEqual(_check_pin(pinned, BODY), BODY)
        for missing in (None, ""):
            with self.subTest(pin=missing):
                with self.assertRaisesRegex(ValueError, "Plaintext official source requires a body pin"):
                    _check_pin(replace(plaintext, expected_text_sha256=missing), BODY)
        # scheme 大小写不影响强制 pin；这样的 URL 本身也无法通过 _validate_url。
        upper_scheme = replace(plaintext, url=PLAINTEXT_URL.replace("http://", "HTTP://"))
        with self.assertRaisesRegex(ValueError, "Plaintext official source requires a body pin"):
            _check_pin(upper_scheme, BODY)
        with self.assertRaisesRegex(ValueError, "text drift"):
            _check_pin(replace(plaintext, expected_text_sha256="0" * 64), BODY)
        # HTTPS 未带 pin 时行为不变：照旧放行。
        self.assertEqual(_check_pin(SOURCE, BODY), BODY)

    def test_extract_official_text_requires_a_pin_for_plaintext_sources(self):
        plaintext = replace(SOURCE, url=PLAINTEXT_URL)
        with self.assertRaisesRegex(ValueError, "Plaintext official source requires a body pin"):
            extract_official_text(plaintext, HTML)
        pinned = replace(plaintext, expected_text_sha256=hashlib.sha256(BODY.encode()).hexdigest())
        self.assertEqual(extract_official_text(pinned, HTML), BODY)
        with self.assertRaisesRegex(ValueError, "text drift"):
            extract_official_text(replace(pinned, expected_text_sha256="f" * 64), HTML)

    def test_ambiguous_and_missing_markers_fail_closed(self):
        with self.assertRaisesRegex(ValueError, "matches 2"):
            extract_official_text(replace(SOURCE, start_marker="第一条"), HTML)
        with self.assertRaisesRegex(ValueError, "matches 0"):
            extract_official_text(replace(SOURCE, end_marker="不存在的结束段"), HTML)
        scoped = replace(SOURCE, start_marker="第一条", start_occurrence=2)
        self.assertTrue(extract_official_text(scoped, HTML).startswith("第一条 第一个完整条文"))

    def test_no_fallback_to_layout_text_when_body_is_missing(self):
        with self.assertRaisesRegex(ValueError, "No official content body"):
            extract_official_text(SOURCE, HTML.replace("txt_txt", "unrelated"))

    def test_ignored_subtrees_cannot_supply_or_duplicate_the_official_body(self):
        for tag in ("noscript", "template", "script", "style"):
            hidden = f'<{tag} id="zoom"><div class="txt_txt">备用文本</div></{tag}>'
            with self.subTest(tag=tag):
                with self.assertRaisesRegex(ValueError, "No official content body"):
                    official_paragraphs(hidden)
                self.assertEqual(official_paragraphs(hidden + '<div id="zoom">正文</div>'), ["正文"])
                self.assertEqual(extract_official_text(SOURCE, hidden + HTML + hidden), BODY)

    def test_nested_templates_do_not_split_paragraphs_or_change_the_body_pin(self):
        hidden = (
            '<template><p>模板</p><template><br/></template>'
            '<noscript><div class="txt_txt">备用</div></noscript>尾注</template>'
        )
        html = HTML.replace('class="txt_txt"', 'class="layout txt_txt other"')
        html = html.replace("第一个<span>", f"第一个{hidden}<span>")
        pinned = replace(SOURCE, expected_text_sha256=hashlib.sha256(BODY.encode()).hexdigest())
        self.assertEqual(extract_official_text(pinned, html), BODY)
        with self.assertRaisesRegex(ValueError, "text drift"):
            extract_official_text(pinned, html.replace("完整", "变更"))

    def test_nested_body_matches_are_ambiguous_but_id_is_not_a_class_list(self):
        for selector, attr in (("id:zoom", 'id="zoom"'), ("class:txt_txt", 'class="txt_txt other"')):
            with self.subTest(selector=selector):
                with self.assertRaisesRegex(ValueError, "Non-unique official body selector"):
                    official_paragraphs(f'<div {attr}>甲<section {attr}>乙</section></div>', selector)
        self.assertEqual(official_paragraphs(
            '<div id="zoom other">旁注</div><div id="zoom">甲<template>模板</template>乙</div>',
            "id:zoom",
        ), ["甲乙"])

    def test_civil_self_scopes_allows_multi_keyword_ecological_punitive(self):
        scopes = civil_self_scopes()
        self.assertEqual(scopes["ecological_punitive_interp"], ["本规定", "本解释"])

    def test_verify_civil_corpus_fail_closed_guards(self):
        root = Path(__file__).resolve().parents[2]
        manifest = json.loads((root / "corpus/manifest.json").read_text(encoding="utf-8"))
        entries = manifest["corpora"]

        with self.assertRaisesRegex(ValueError, "missing from manifest"):
            verify_civil_corpus(root, [e for e in entries if e["id"] != "sale_contract_interp"])

        with self.assertRaisesRegex(ValueError, "Duplicate corpus IDs"):
            verify_civil_corpus(root, entries + [entries[-1]])

        with self.assertRaisesRegex(ValueError, "Succession"):
            verify_civil_corpus(root, [e for e in entries if e["id"] != "civil_code_succession_interp1"])

        with self.assertRaisesRegex(ValueError, "Succession"):
            verify_civil_corpus(root, entries + [{**entries[-1], "id": "civil_code_succession_interp2"}])

        mutated = [dict(e) for e in entries]
        next(e for e in mutated if e["id"] == "sale_contract_interp")["effective_date"] = "1999-01-01"
        with self.assertRaisesRegex(ValueError, "does not match pinned effective_date"):
            verify_civil_corpus(root, mutated)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            shutil.copytree(root / "corpus", tmp_root / "corpus")
            target_path = tmp_root / "corpus" / "civil_code_time_effect.md"
            target_path.write_text("<!-- INFO END -->\n\n第一条 已被修改。\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "pinned official text does not match"):
                verify_civil_corpus(tmp_root, entries)


if __name__ == "__main__":
    unittest.main()
