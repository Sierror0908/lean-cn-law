"""Offline checks of source scoping and legal version regression boundaries."""
import hashlib
import json
import pathlib
import tempfile
import unittest
from dataclasses import asdict

from build_skeleton import historical_ref_details
from court_sources import (
    OfficialSource, _OfficialRedirectHandler, _validate_url, extract_official_pdf_text, extract_official_text,
)
from fetch_corpus import SPECS, fetch_markdown
from norm_sources import CorpusIndex
from parsers import (
    Article, Paragraph, UNNUMBERED_PARSERS, child_paths,
    extract_refs_for_corpus, parse_single_markdown, parse_unnumbered_reply,
)

ROOT = pathlib.Path(__file__).resolve().parents[1]


class CourtSourceTests(unittest.TestCase):
    def test_pdf_body_crosses_pages_without_rewriting_items(self):
        body = "第一条 例：\n\n（一）保留［原字］。\n\n第二条 终。\n"
        source = OfficialSource(
            "https://www.mohrss.gov.cn/sample.pdf", "第一条", "第二条",
            expected_text_sha256=hashlib.sha256(body.encode()).hexdigest(),
            pdf_running_lines=("样本规章", "样本发布"),
        )
        raw = "样本规章\n 标题\n第一条\n例：\n（一） 保留［\n- 1 -\n样本发布\f样本规章\n原字］。\n第二条 终。"
        self.assertEqual(extract_official_pdf_text(source, raw), body)
        with self.assertRaisesRegex(ValueError, "text drift"):
            extract_official_pdf_text(source, raw.replace("原字", "改字"))
        with self.assertRaisesRegex(ValueError, "matches 0"):
            extract_official_pdf_text(source, raw.replace("第二条", "第三条"))

    def test_pdf_paragraphs_survive_line_wraps(self):
        body = "第一条 例。\n\n前款所称示例。\n\n第二条 终。\n"
        source = OfficialSource(
            "https://www.mohrss.gov.cn/sample.pdf", "第一条", "第二条",
            expected_text_sha256=hashlib.sha256(body.encode()).hexdigest(),
            pdf_running_lines=("样本规章",), pdf_paragraph_starts=("前款所称",),
        )
        raw = "第一条 例。\n前款所称示\n例。\n第二条 终。"
        self.assertEqual(extract_official_pdf_text(source, raw), body)
        with self.assertRaisesRegex(ValueError, "text drift"):
            extract_official_pdf_text(source, raw.replace("。\n前款", "。前款"))

    def test_scoped_content(self):
        raw = (
            '<p>第一条 本页为新闻稿。</p><div class="txt_txt">'
            '<p>为准确审理案件。</p><p><b>第一条</b>依法&nbsp;审理。</p>'
            '<p>第二条 不改变［括号］。</p><p>下一案</p><p>第一条 下一案正文。</p>'
            '</div>'
        )
        source = OfficialSource("https://www.court.gov.cn/test", "为准确",
                                "第二条不改变")
        self.assertEqual(
            extract_official_text(source, raw),
            "为准确审理案件。\n\n第一条 依法 审理。\n\n第二条 不改变［括号］。\n",
        )
        ambiguous = OfficialSource("https://www.court.gov.cn/test", "第一条", "第二条")
        with self.assertRaisesRegex(ValueError, "matches 2"):
            extract_official_text(ambiguous, raw)
        drift = OfficialSource("https://www.court.gov.cn/test", "为准确", "第二条",
                               expected_text_sha256="0" * 64)
        with self.assertRaisesRegex(ValueError, "text drift"):
            extract_official_text(drift, raw)

    def test_url_redirect_and_html_edge_cases(self):
        for bad_url in (
            "http://www.court.gov.cn/test",
            "https://example.com/test",
            "https://www.court.gov.cn:8443/test",
            "https://user@www.court.gov.cn/test",
        ):
            with self.assertRaisesRegex(ValueError, "Unsupported official source URL"):
                _validate_url(bad_url)
        handler = _OfficialRedirectHandler()
        with self.assertRaisesRegex(ValueError, "Unsupported official source URL"):
            handler.redirect_request(None, None, 302, "Found", {}, "https://evil.example/x")

        with self.assertRaisesRegex(ValueError, "Unclosed body selector"):
            extract_official_text(
                OfficialSource("https://www.court.gov.cn/test", "第一条", "第一条"),
                '<div class="txt_txt"><p>第一条 文本。</p>',
            )
        with self.assertRaisesRegex(ValueError, "Non-unique official body selector"):
            extract_official_text(
                OfficialSource("https://www.court.gov.cn/test", "第一条", "第一条"),
                '<div class="txt_txt"><p>第一条 文本。</p></div><div class="txt_txt"><p>二</p></div>',
            )

        rich_html = (
            '<div class="txt_txt">'
            '<script>var x = 1;</script><style>.a{}</style><noscript>skip</noscript>'
            '<p>一、总则<br/>第一条 甲。</p><p>二、分则</p><p>第二条 乙。</p>'
            '</div>'
        )
        source = OfficialSource(
            "https://www.court.gov.cn/test",
            "一、总则",
            "第二条",
            start_occurrence=1,
            end_occurrence=1,
        )
        self.assertEqual(
            extract_official_text(source, rich_html),
            "## 一、总则\n\n第一条 甲。\n\n## 二、分则\n\n第二条 乙。\n",
        )


class LaborSnapshotTests(unittest.TestCase):
    counts = {
        "labor_law": 107,
        "work_time_wage_conversion_2025": 0,
        "shenzhen_wage_payment": 60,
        "medical_leave_regulation": 9,
        "wage_payment": 20,
        "collective_contract_rules": 57,
        "labor_dispatch_interim_rules": 29,
        "labor_dispute_interp1": 54,
        "labor_dispute_interp2": 21,
        "public_institution_service_reply": 0,
        "trade_union_law_interp": 8,
        "work_injury_admin_interp": 10,
        "occupational_annuity_measures": 17,
        "pension_fund_investment": 72,
        "public_institution_personnel_interp": 3,
        "enterprise_annuity_measures": 32,
        "women_workers_protection": 16,
        "construction_wage_guarantee": 29,
        "child_labor_prohibition": 14,
    }

    def test_occupational_annuity_paragraph_boundaries_and_dates(self):
        id_ = "occupational_annuity_measures"
        relpath = f"corpus/{id_}.md"
        articles = {a.article_no: a for a in parse_single_markdown(id_, ROOT / relpath, relpath)}
        for number in (4, 6, 7):
            with self.subTest(article=number):
                self.assertEqual([p.para_no for p in articles[number].paragraphs], [1, 2])
        self.assertIn("2014年10月1日起实施", articles[16].paragraphs[0].text)
        manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
        record = next(c for c in manifest["corpora"] if c["id"] == id_)
        self.assertEqual(record["enacted_date"], "2015-03-27")
        self.assertEqual(record["effective_date"], "2014-10-01")
        self.assertEqual(record["document_number"], "国办发〔2015〕18号")

    def test_pinned_official_bodies_and_numbering(self):
        manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
        specs = {s.id: s for s in SPECS}
        ids = set()
        for record in manifest["corpora"]:
            id_ = record["id"]
            if id_ not in self.counts:
                continue
            ids.add(id_)
            spec = specs[id_]
            local = ROOT / record["local_file"]
            _, body = local.read_text(encoding="utf-8").split("<!-- INFO END -->\n\n", 1)
            self.assertEqual(record["source_url"], spec.official_source.url)
            self.assertEqual(hashlib.sha256(body.encode()).hexdigest(),
                             spec.official_source.expected_text_sha256)
            if self.counts[id_]:
                parsed = parse_single_markdown(id_, local, record["local_file"])
                self.assertEqual([a.article_no for a in parsed], list(range(1, self.counts[id_]+1)))
            else:
                (body_section,) = UNNUMBERED_PARSERS[record["format"]](id_, local, record["local_file"])
                self.assertEqual(body_section.article_no, 0)
                expected_parts = ["一", "二", "三"] if record["format"] in {"unnumbered_notice", "unnumbered_signed_notice"} else ["一", "二"]
                self.assertEqual([p.text.partition("、")[0] for p in body_section.paragraphs],
                                 expected_parts)
        self.assertEqual(ids, set(self.counts))

    def test_overtime_items_and_notice_parts(self):
        index = CorpusIndex()
        law = "labor_law"
        notice = "work_time_wage_conversion_2025"
        law_key = (law, 44, 0)
        notice_key = (notice, 0, 0)
        law_spans = index.excerpts(law_key)
        notice_spans = index.excerpts(notice_key)
        law_text = index.raw[index.articles[law_key].source_file]
        notice_text = index.raw[index.articles[notice_key].source_file]
        for item, rate in enumerate(("百分之一百五十", "百分之二百", "百分之三百"), 1):
            self.assertTrue(any(rate in law_text[start:stop] for start, stop in law_spans[1, item]))
        for part, marker in ((1, "20.67天/月"), (2, "21.75天"), (3, "同时废止")):
            excerpt = "".join(notice_text[start:stop] for start, stop in notice_spans[part,])
            self.assertIn(marker, excerpt)
            self.assertNotIn("2025年1月1日", excerpt)
        resolved = extract_refs_for_corpus({key: index.parsed[key] for key in (notice, law)})
        self.assertIn((0, 2, law, 51),
                      [(r.source_article, r.source_para, r.target_law_id, r.target_article)
                       for r in resolved if r.source_law_id == notice and r.resolved])

    def test_notice_parser_rejects_bad_parts_and_missing_signature(self):
        parse = UNNUMBERED_PARSERS["unnumbered_signed_notice"]
        footer = "\n人力资源社会保障部\n2025年1月1日\n"
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "notice.md"
            for body, error in (
                ("一、制度工时\n正文。\n三、工资折算\n正文。" + footer, "Nonconsecutive"),
                ("一、制度工时\n二、工资折算\n正文。" + footer, "Missing notice part or body"),
                ("一、制度工时\n正文。", "Missing issuer and date"),
            ):
                with self.subTest(body=body):
                    path.write_text("<!-- INFO END -->\n\n" + body, encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, error):
                        parse("test_notice", path, "notice.md")

    def test_collective_contract_vote_paragraph(self):
        law = "collective_contract_rules"
        relative = f"corpus/{law}.md"
        articles = {a.article_no: a for a in parse_single_markdown(law, ROOT / relative, relative)}
        submission, vote = articles[36].paragraphs
        self.assertIn("应当提交职工代表大会或者全体职工讨论", submission.text)
        self.assertEqual(vote.para_no, 2)
        self.assertIn("三分之二以上职工代表或者职工出席", vote.text)
        self.assertIn("全体职工代表半数以上或者全体职工半数以上同意", vote.text)

    def test_dispatch_quota_paragraphs_and_references(self):
        statute_ids = ("labor_dispatch_interim_rules", "labor_contract_law")
        articles = {
            statute_id: {
                article.article_no: article
                for article in parse_single_markdown(
                    statute_id, ROOT / "corpus" / f"{statute_id}.md", f"corpus/{statute_id}.md",
                )
            }
            for statute_id in statute_ids
        }
        dispatch, labor = statute_ids
        self.assertEqual(
            [len(articles[dispatch][n].paragraphs) for n in (4, 25, 27, 28, 29)], [3, 1, 1, 3, 1],
        )
        self.assertEqual(len(articles[labor][66].paragraphs), 3)
        resolved = {(r.source_article, r.source_para, r.target_law_id, r.target_article, r.target_para)
                    for r in extract_refs_for_corpus(articles)
                    if r.source_law_id == dispatch and r.resolved and not r.is_external}
        self.assertIn((4, 2, dispatch, 4, 1), resolved)
        self.assertIn((13, 1, dispatch, 12, 1), resolved)
        self.assertIn((24, 1, labor, 92, 2), resolved)

    def test_wage_payment_pdf_paragraphs_and_cap(self):
        law = "wage_payment"
        spec = next(s for s in SPECS if s.id == law)
        relative = f"corpus/{law}.md"
        text = (ROOT / relative).read_text(encoding="utf-8")
        raw = text.split("<!-- INFO END -->", 1)[1].replace("20％", "20％\n")
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            (directory / f"{law}.txt").write_text(raw, encoding="utf-8")
            self.assertEqual(fetch_markdown(spec, None, directory)[0], text)
        articles = {a.article_no: a for a in parse_single_markdown(law, ROOT / relative, relative)}
        self.assertEqual([len(articles[n].paragraphs) for n in (2, 6, 13, 16, 18)], [2, 3, 4, 1, 2])
        self.assertEqual(child_paths(articles[13]), [[1, n] for n in range(1, 4)])
        self.assertIn("20％。若扣除后的剩余工资部分低于当地月最低工资标准", articles[16].paragraphs[0].text)

    def test_medical_leave_clause_paths(self):
        law = "medical_leave_regulation"
        relative = f"corpus/{law}.md"
        articles = {a.article_no: a for a in parse_single_markdown(law, ROOT / relative, relative)}
        self.assertEqual(child_paths(articles[3]), [[1, 1], [1, 2]])
        self.assertEqual(len(articles[4].paragraphs), 1)
        self.assertEqual(child_paths(articles[4]), [])

    def test_enterprise_annuity_positions_and_termination_reference(self):
        law = "enterprise_annuity_measures"
        relative = f"corpus/{law}.md"
        articles = {a.article_no: a for a in parse_single_markdown(law, ROOT / relative, relative)}
        self.assertEqual([len(articles[n].paragraphs) for n in range(19, 23)], [2, 1, 2, 2])
        self.assertEqual(child_paths(articles[20]), [[1, n] for n in range(1, 6)])
        self.assertEqual(len(articles[32].paragraphs), 2)
        self.assertIn((20, 1, 12, None), [
            (r.source_article, r.source_para, r.target_article, r.target_para)
            for r in extract_refs_for_corpus({law: articles})
            if r.resolved and r.target_law_id == law
        ])

    def test_construction_wage_guarantee_use_and_transition(self):
        law = "construction_wage_guarantee"
        relative = f"corpus/{law}.md"
        articles = {a.article_no: a for a in parse_single_markdown(law, ROOT / relative, relative)}
        cash, bank = articles[20].paragraphs
        self.assertIn("自使用之日起10个工作日内将工资保证金补足", cash.text)
        self.assertIn("在10个工作日内提供与原保函相同担保范围和担保金额的新保函", bank.text)
        self.assertTrue(bank.text.endswith("开立新保函后，原保函即行失效。"))
        self.assertIn("按照原有规定执行", articles[29].paragraphs[1].text)

    def test_women_workers_protection_article_nine_and_appendix_boundary(self):
        law = "women_workers_protection"
        relative = f"corpus/{law}.md"
        articles = {a.article_no: a for a in parse_single_markdown(law, ROOT / relative, relative)}
        self.assertEqual([p.para_no for p in articles[9].paragraphs], [1, 2])
        self.assertEqual([p.para_no for p in articles[16].paragraphs], [1])
        self.assertIn("延长劳动时间或者安排夜班劳动", articles[9].paragraphs[0].text)
        self.assertIn("每多哺乳1个婴儿每天增加1小时", articles[9].paragraphs[1].text)
        resolved = {(r.source_article, r.source_para, r.target_article, r.target_para)
                    for r in extract_refs_for_corpus({law: articles})
                    if r.resolved and r.target_law_id == law}
        self.assertIn((13, 1, 9, 1), resolved)

    def test_partial_repeal_is_structural_and_historical(self):
        snapshot = json.loads((ROOT / "reports/skeleton_audit.json").read_text(encoding="utf-8"))
        law = "labor_dispute_interp1"
        authority = "labor_dispute_interp2"
        spec = next(s for s in SPECS if s.id == law)
        (repeal,) = [row for row in snapshot["repealed_paragraphs"] if row["law_id"] == law]
        self.assertEqual(repeal, {"law_id": law, **asdict(spec.repealed_paragraphs[0])})
        self.assertEqual((repeal["article"], repeal["paragraph"]), (32, 1))
        (ref,) = [row for row in snapshot["historical_ref_details"]
                  if row["source"] == f"{authority}#art21p1" and row["target"] == f"{law}#art32p1"]
        evidence = ref["repeal_authority"]
        self.assertEqual(evidence["source_file"], f"corpus/{authority}.md")
        self.assertEqual(evidence["line"], 111)
        self.assertEqual(evidence["sentence"], repeal["authority_evidence"]["sentence"])
        source_bytes = (ROOT / evidence["source_file"]).read_bytes()
        self.assertEqual(hashlib.sha256(source_bytes).hexdigest(),
                         repeal["authority_evidence"]["source_sha256"])
        self.assertIn(evidence["sentence"], source_bytes.decode("utf-8").splitlines()[evidence["line"] - 1])
        self.assertEqual(evidence["effective_date"], "2025-09-01")
        self.assertGreaterEqual(snapshot["totals"]["in_scope_resolved_refs"], 171)


class RepealAuthorityTests(unittest.TestCase):
    target = "labor_dispute_interp1"
    authority = "labor_dispute_interp2"
    citation = ("《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》"
                "（法释〔2020〕26号）第三十二条第一款")
    repeal_sentence = f"{citation}同时废止。"
    ordinary_sentence = f"适用{citation}。"

    @staticmethod
    def source_bytes(paragraphs, article=21):
        return ("\n" * 10 + f"第{article}条 " + "\n\n".join(paragraphs) + "\n").encode("utf-8")

    def report(self, paragraphs, *, article=21, sentence=None, reviewed_source=None,
               authority_paragraph=1, **overrides):
        source_file = pathlib.Path("synthetic.md")
        supplied = self.source_bytes(paragraphs, article)
        reviewed = supplied if reviewed_source is None else reviewed_source
        (source,) = parse_single_markdown(
            self.authority, source_file, source_file.name, source_bytes=supplied,
        )
        target = Article(self.target, 32, "",
                         [Paragraph(1, "目标。", items=["（一）子项。"]), Paragraph(2, "同条第二款。")],
                         [], "target.md", 1)
        statutes = {self.authority: {article: source}, self.target: {32: target}}
        row = {
            "law_id": self.target, "article": 32, "paragraph": 1,
            "authority_id": self.authority, "authority_article": 21,
            "effective_date": "2025-09-01",
            "authority_evidence": {
                "paragraph": authority_paragraph,
                "sentence": sentence or self.repeal_sentence,
                "source_sha256": hashlib.sha256(reviewed).hexdigest(),
            },
            **overrides,
        }
        refs = [r for r in extract_refs_for_corpus(statutes) if r.resolved and not r.is_external]
        digests = {self.authority: hashlib.sha256(supplied).hexdigest()}
        return historical_ref_details(refs, [row], statutes, digests)

    def test_exact_paragraph_and_target(self):
        preceding = "此前公告使用“有关规定”一词。"
        first, second = self.report([preceding + self.repeal_sentence, self.ordinary_sentence])
        self.assertEqual(first["repeal_authority"]["line"], 11)
        self.assertEqual(first["repeal_authority"]["sentence"], self.repeal_sentence)
        self.assertNotIn("repeal_authority", second)
        self.assertEqual(second["words"], self.citation)

    def test_missing_or_unproven_evidence_preserves_reference(self):
        for paragraphs, options in (
            ([self.ordinary_sentence], {"article": 20}),
            ([self.repeal_sentence], {"article": 20}),
            ([self.ordinary_sentence], {}),
            ([self.ordinary_sentence], {"sentence": self.ordinary_sentence}),
            ([self.repeal_sentence], {"authority_evidence": None}),
            ([self.repeal_sentence], {"sentence": f"{self.citation}废止。"}),
            ([self.repeal_sentence], {"authority_paragraph": 2}),
            ([self.repeal_sentence], {"end_reason": "superseded"}),
            ([self.repeal_sentence], {"end_reason": "expired"}),
            ([self.repeal_sentence], {"path": [1, 1]}),
            ([f"{self.citation}第一项同时废止。"], {
                "sentence": f"{self.citation}第一项同时废止。",
            }),
        ):
            with self.subTest(paragraphs=paragraphs, options=options):
                (ref,) = self.report(paragraphs, **options)
                self.assertEqual(ref["target"], f"{self.target}#art32p1")
                self.assertIn("words", ref)
                self.assertNotIn("repeal_authority", ref)

    def test_context_drift_preserves_unannotated_reference(self):
        reviewed = self.source_bytes([self.repeal_sentence])
        contexts = (
            f"引述：{self.repeal_sentence}",
            f"此前公告载明：“此处引录其他材料。{self.repeal_sentence}”",
            f"附注（此处引录其他材料。{self.repeal_sentence}）",
            f"附注〔此处引录其他材料。{self.repeal_sentence}〕",
            f"附注【此处引录其他材料。{self.repeal_sentence}】",
            f"附注〝此处引录其他材料。{self.repeal_sentence}〞",
            f"附注（【此处引录其他材料。{self.repeal_sentence}】）",
        )
        for context in contexts:
            with self.subTest(context=context):
                (ref,) = self.report([context], reviewed_source=reviewed)
                self.assertEqual(ref["words"], self.citation)
                self.assertNotIn("repeal_authority", ref)

    def test_identical_source_paragraph_with_changed_earlier_context(self):
        unchanged_paragraph = self.repeal_sentence
        approved = ["本解释自2025年9月1日起施行。", unchanged_paragraph]
        reviewed = self.source_bytes(approved)
        (ref,) = self.report(approved, reviewed_source=reviewed, authority_paragraph=2)
        self.assertEqual(ref["repeal_authority"]["line"], 13)

        (ref,) = self.report(["此前公告载明：“", unchanged_paragraph],
                             reviewed_source=reviewed, authority_paragraph=2)
        self.assertEqual(ref["source"], f"{self.authority}#art21p2")
        self.assertEqual(ref["words"], self.citation)
        self.assertNotIn("repeal_authority", ref)

    def test_coalesced_repetitions_preserve_first_citation_without_annotation(self):
        other_wording = self.citation.replace("《", "").replace("》", "")
        for text, first_words in (
            (f"适用{other_wording}。{self.repeal_sentence}", other_wording),
            (f"{self.repeal_sentence}适用{other_wording}。", self.citation),
            (self.repeal_sentence * 2, self.citation),
        ):
            with self.subTest(text=text):
                (ref,) = self.report([text])
                self.assertEqual(ref["words"], first_words)
                self.assertNotIn("repeal_authority", ref)

    def test_coordinated_targets_are_not_single_paragraph_evidence(self):
        sentence = f"{self.citation}、第二款同时废止。"
        refs = self.report([sentence], sentence=sentence)
        self.assertEqual(len(refs), 2)
        self.assertTrue(all("repeal_authority" not in ref for ref in refs))


if __name__ == "__main__":
    unittest.main()
