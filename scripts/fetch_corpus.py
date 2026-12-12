#!/usr/bin/env python3
"""Fetch verbatim authoritative PRC statutory texts into corpus/ and write corpus/manifest.json.

Sources:
- Direct public notices of the Supreme People’s Court and official government reprints.
- LawRefBook/Laws (verbatim mirror of 国家法律法规数据库 flk.npc.gov.cn)
- Pinned lexifina/china-law Git directories checked against independent official article pins.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import urllib.parse
import urllib.request
from dataclasses import asdict, dataclass
from typing import List

from corpus_checksums import read_verified_corpus
from corpus_publish import publish_batch
from pinned_mirror import (
    COMMIT, PinnedSource, catalog_matches, pinned_specs, prepare_pinned_entry, verify_article_bodies,
    validate_candidate, verify_mirror_files,
)
from tax_schedules import SCHEDULE_SOURCE, with_official_schedules
import pension_payment_schedule
import retirement_appendices
from civil_sources import civil_specs
from court_sources import (
    OfficialSource, extract_official_pdf_text, extract_official_text, fetch_official_html, fetch_official_text,
)


ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS_DIR = ROOT / "corpus"

RAW_BASE = "https://raw.githubusercontent.com/LawRefBook/Laws/master/"


@dataclass(frozen=True)
class RepealAuthorityEvidence:
    paragraph: int
    sentence: str
    source_sha256: str


@dataclass(frozen=True)
class ParagraphRepeal:
    article: int
    paragraph: int
    effective_date: str
    authority_id: str
    authority_article: int
    authority_evidence: RepealAuthorityEvidence | None = None


@dataclass(frozen=True)
class CorpusSpec:
    id: str
    local_file: str
    lawrefbook_path: str
    china_law_path: str
    title_zh: str
    title_en: str
    norm_level: str
    enacted_date: str
    amended_date: str
    effective_date: str
    expected_start_article: int
    parent_law_id: str | None = None
    official_source: OfficialSource | None = None
    document_number: str | None = None
    corpus_format: str = "single_md"
    repealed_paragraphs: tuple[ParagraphRepeal, ...] = ()
    historical_edition_of: str | None = None
    pinned_source: PinnedSource | None = None
    department: str | None = None


SPECS: List[CorpusSpec] = [
    CorpusSpec(
        id="work_injury_regulation_article_25",
        local_file="work_injury_regulation_article_25.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第二十五条节录）",
        title_en="Work Injury Insurance Regulations (Article 25 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=25,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第二十五条 设区的市级劳动能力鉴定委员会",
            end_marker="设区的市级劳动能力鉴定委员会应当自收到劳动能力鉴定申请之日起60日内",
            expected_text_sha256="7f42491db77f547b559888c236552bcdea43101820e0e79b88f579a6ff474af6",
        ),
    ),
    CorpusSpec(
        id="social_insurance_administration_article_46",
        local_file="social_insurance_administration_article_46.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="社会保险经办条例（第四十六条节录）",
        title_en="Social Insurance Administration Regulations (Article 46 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2023-08-16",
        amended_date="2023-08-16",
        effective_date="2023-12-01",
        expected_start_article=46,
        document_number="中华人民共和国国务院令第765号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=1693",
            body_selector="class:law-chapter",
            start_marker="第四十六条",
            end_marker="第四十六条",
            expected_text_sha256="b36d17568a6fecffb591f9ceb695a8bcaa1142a6b12d75d0f7921425e672cba3",
        ),
    ),
    CorpusSpec(
        id="personal_pension_tax_notice",
        local_file="personal_pension_tax_notice.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="财政部 税务总局关于在全国范围实施个人养老金个人所得税优惠政策的公告（第一部分节录）",
        title_en="Announcement on Nationwide Individual Income Tax Preferences for Personal Pensions (Section I excerpt)",
        norm_level="normativeDocument",
        enacted_date="2024-12-12",
        amended_date="2024-12-12",
        effective_date="2024-01-01",
        expected_start_article=1,
        document_number="财政部 税务总局公告2024年第21号",
        corpus_format="enumerated_md",
        official_source=OfficialSource(
            url="https://fgk.chinatax.gov.cn/zcfgk/c102416/c5237110/content.html",
            body_selector="class:arc_cont",
            start_marker="一、自2024年1月1日起",
            end_marker="一、自2024年1月1日起",
            mark_headings=False,
            expected_text_sha256="53457c6c2e84431458f92d9cde9b38865795264c18055a355a4920ec035215e3",
        ),
    ),
    CorpusSpec(
        id="labor_inspection_regulation_article_20", local_file="labor_inspection_regulation_article_20.md",
        lawrefbook_path="", china_law_path="",
        title_zh="劳动保障监察条例（第二十条节录）",
        title_en="Regulations on Labor Security Inspection (Article 20 excerpt)",
        norm_level="adminRegulation", enacted_date="2004-10-26", amended_date="2004-11-01",
        effective_date="2004-12-01", expected_start_article=20,
        document_number="中华人民共和国国务院令第423号",
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201208/t20120810_780948.html",
            body_selector="id:mainText", start_marker="第二十条", end_marker="前款规定的期限",
            expected_text_sha256="3d996941fd814aeaafbdca59c1ae7f08eb2b8870df2d99cc0b7ed3db63e8c916",
        ),
    ),
    CorpusSpec(
        id="beijing_social_insurance_bases_2026",
        local_file="beijing_social_insurance_bases_2026.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="北京市人力资源和社会保障局等单位发布关于2026年度各项社会保险缴费工资基数上下限的通告",
        title_en="Beijing Notice on Social Insurance Contribution Base Limits for 2026",
        norm_level="normativeDocument",
        enacted_date="2026-08-20",
        amended_date="2026-08-20",
        # Contribution period in sections I–III, distinct from publication on August 21.
        effective_date="2026-07-01",
        expected_start_article=0,
        parent_law_id="social_insurance_law",
        document_number="京人社发〔2026〕7号",
        corpus_format="unnumbered_notice",
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/202608/t20260821_4831679.html",
            body_selector="class:trs_paper_default",
            start_marker="为确保本市参保单位",
            end_marker="四、因2026年度",
            mark_headings=False,
            expected_text_sha256="fc7a7169e683d04cfc5715a88fd9b0d4115f56d2dfad092ccd733f87a376bee8",
        ),
    ),
    CorpusSpec(
        id="child_labor_prohibition",
        local_file="child_labor_prohibition.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="禁止使用童工规定",
        title_en="Provisions on the Prohibition of Child Labor",
        norm_level="adminRegulation",
        enacted_date="2002-09-18",
        amended_date="2002-10-01",
        effective_date="2002-12-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=604",
            body_selector="class:law-chapter",
            start_marker="(2002年9月18日",
            end_marker="第十四条",
            expected_text_sha256="e7cf4d959f060139d766985c3914f1145cab5c7a5bfc806455694b01945006d3",
        ),
        document_number="中华人民共和国国务院令第364号",
    ),
    CorpusSpec(
        id="beijing_pension_adjustment_2025",
        local_file="beijing_pension_adjustment_2025.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="关于2025年调整本市退休人员基本养老金的通知",
        title_en="Beijing Notice on the 2025 Adjustment of Basic Pensions for Retirees",
        norm_level="normativeDocument",
        enacted_date="2025-07-25",
        amended_date="2025-07-25",
        effective_date="2025-01-01",
        expected_start_article=0,
        document_number="京人社养发〔2025〕6号",
        corpus_format="unnumbered_notice",
        official_source=OfficialSource(
            url="https://rsj.beijing.gov.cn/xxgk/2024zcwj/202507/t20250728_4160549.html",
            body_selector="class:TRS_UEDITOR",
            start_marker="各区人力资源社会保障局、财政局",
            end_marker="2025年7月25日",
            mark_headings=False,
            expected_text_sha256="00cce9267bd43a91ee366563ee39ffbbec894381c569f828e41dfb9f2a34b939",
        ),
    ),
    CorpusSpec(
        id="heat_prevention_measures",
        local_file="heat_prevention_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="防暑降温措施管理办法",
        title_en="Administrative Measures for Heatstroke Prevention and Cooling",
        norm_level="normativeDocument",
        enacted_date="2012-06-29",
        amended_date="2012-06-29",
        effective_date="2012-06-29",
        expected_start_article=1,
        document_number="安监总安健〔2012〕89号",
        official_source=OfficialSource(
            url="https://www.bjdch.gov.cn/zwgk/tzgg/202208/t20220802_3000518.html",
            body_selector="id:mainText",
            start_marker="第一条 为了加强高温作业",
            end_marker="第二十五条 本办法自发布之日起施行",
            expected_text_sha256="ccfef5161319ff9dbb2a27d8d713b74558959cf223ec3ab44aec43d853e1ac2e",
        ),
    ),
    CorpusSpec(
        id="older_unemployed_pension_notice",
        local_file="older_unemployed_pension_notice.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="人力资源社会保障部 财政部 国家税务总局关于大龄领取失业保险金人员参加企业职工基本养老保险有关问题的通知",
        title_en="Notice on Enterprise Employee Basic Pension Insurance for Older Unemployment Benefit Recipients",
        norm_level="normativeDocument",
        enacted_date="2024-10-26",
        amended_date="2024-10-26",
        effective_date="2025-01-01",
        expected_start_article=1,
        document_number="人社部发〔2024〕76号",
        corpus_format="enumerated_md",
        official_source=OfficialSource(
            url="https://app.www.gov.cn/govdata/gov/202411/06/521356/article.html",
            body_selector="id:articleins",
            start_marker="人社部发〔2024〕76号",
            end_marker="本通知自2025年1月1日起开始施行，执行至2039年12月31日。",
            mark_headings=False,
            expected_text_sha256="f4d701dc1275643a79c746e8671a29582607da41df871f9308ca6888aec07351",
        ),
    ),
    CorpusSpec(
        id="social_insurance_administration_article_18",
        local_file="social_insurance_administration_article_18.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="社会保险经办条例（第十八条节录）",
        title_en="Regulations on Social Insurance Administration (Article 18 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2023-07-21",
        amended_date="2023-08-16",
        effective_date="2023-12-01",
        expected_start_article=18,
        document_number="中华人民共和国国务院令第765号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1693",
            body_selector="class:conter-bottom",
            start_marker="第十八条",
            end_marker="第十八条",
            expected_text_sha256="05a486927d135e0df9eb535f06ee43685c66d20dfba0177116bddf06c9a6ddbb",
        ),
    ),
    CorpusSpec(
        id="foreign_worker_insurance",
        local_file="foreign_worker_insurance.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="在中国境内就业的外国人参加社会保险暂行办法",
        title_en="Interim Measures for Participation in Social Insurance by Foreigners Employed in China",
        norm_level="departmentalRule",
        enacted_date="2011-09-06",
        amended_date="2024-12-23",
        effective_date="2024-12-23",
        expected_start_article=1,
        parent_law_id="social_insurance_law",
        document_number="人力资源社会保障部令第16号（第54号令修订）",
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250908_4194428.html",
            body_selector="class:TRS_UEDITOR",
            start_marker="第一条",
            end_marker="第十二条",
            expected_text_sha256="84d9b17eb543456d8e960d0e71a8d0078a340b31b82c7bb0b839a32bcde6be71",
        ),
    ),
    CorpusSpec(
        id="work_injury_regulation_article_37",
        local_file="work_injury_regulation_article_37.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第三十七条节录）",
        title_en="Work Injury Insurance Regulations (Article 37 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=37,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第三十七条 职工因工致残被鉴定为七级至十级伤残的",
            end_marker="(二)劳动、聘用合同期满终止",
            expected_text_sha256="d2f9c61e30e2dee14ef2c8636e1617078fc0f45e260e8552492107370cd0ae89",
        ),
    ),
    CorpusSpec(
        id="work_injury_regulation_article_64",
        local_file="work_injury_regulation_article_64.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第六十四条节录）",
        title_en="Work Injury Insurance Regulations (Article 64 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=64,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第六十四条 本条例所称工资总额",
            end_marker="本条例所称本人工资",
            expected_text_sha256="714a87c015dc911af3b9af6a7b21b4f8344f411434c18743ad4ca2f72b3cc3b9",
        ),
    ),
    CorpusSpec(
        id="wage_payment",
        local_file="wage_payment.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工资支付暂行规定",
        title_en="Interim Provisions on Wage Payment",
        norm_level="departmentalRule",
        enacted_date="1994-12-06",
        amended_date="1994-12-06",
        effective_date="1995-01-01",
        expected_start_article=1,
        parent_law_id="labor_law",
        document_number="劳部发〔1994〕489号",
        official_source=OfficialSource(
            url="https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020220105606656151693.pdf",
            start_marker="第一条",
            end_marker="第二十条",
            expected_text_sha256="2c539b243c6a8e1ba24103554ca238d48cd3cb2bb6a24a7406a14c806d68d1b7",
            pdf_running_lines=("人力资源社会保障部规章", "人力资源社会保障部发布"),
            pdf_paragraph_starts=(
                "国家机关、事业组织", "用人单位可委托银行", "用人单位必须书面记录",
                "实行计件工资", "经劳动行政部门批准", "实行不定时工时制度", "经济补偿和赔偿金",
            ),
        ),
    ),
    CorpusSpec(
        id="collective_contract_rules",
        local_file="collective_contract_rules.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="集体合同规定",
        title_en="Provisions on Collective Contracts",
        norm_level="departmentalRule",
        enacted_date="2003-12-30",
        amended_date="2004-01-20",
        effective_date="2004-05-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388371.html",
            body_selector="id:ivs_content",
            start_marker="第一章总则",
            end_marker="第五十七条",
            expected_text_sha256="af3bd4c1f3415e49081d76d85d531ab8f7b37aacec71cd7110622111e73ea1b1",
        ),
        document_number="中华人民共和国劳动和社会保障部令第22号",
    ),
    CorpusSpec(
        id="social_insurance_handling_article_26", local_file="social_insurance_handling_article_26.md",
        lawrefbook_path="", china_law_path="",
        title_zh="社会保险经办条例（第二十六条节录）",
        title_en="Regulations on Social Insurance Administration (Article 26 excerpt)",
        norm_level="adminRegulation", enacted_date="2023-08-16", amended_date="2023-08-16",
        effective_date="2023-12-01", expected_start_article=26,
        document_number="国务院令第765号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1693",
            body_selector="class:conter-bottom", start_marker="第二十六条",
            end_marker="对涉嫌丧失社会保险待遇享受资格后继续享受待遇的",
            expected_text_sha256="617a1c458547e8959f23d4bb94497dba156b26dc158e5e10cdae84a24ef98c7a",
        ),
    ),
    CorpusSpec(
        id="iit_transition_notice",
        local_file="iit_transition_notice.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="财政部 税务总局关于个人所得税法修改后有关优惠政策衔接问题的通知（第四部分节录）",
        title_en="Notice on Transitional Preferences Following the Individual Income Tax Law Amendment (Part IV excerpt)",
        norm_level="normativeDocument",
        enacted_date="2018-12-27",
        amended_date="2018-12-27",
        effective_date="2019-01-01",
        expected_start_article=0,
        parent_law_id="income_tax_law",
        document_number="财税〔2018〕164号",
        corpus_format="unnumbered_notice",
        official_source=OfficialSource(
            url="https://fgk.chinatax.gov.cn/zcfgk/c102416/c5202364/content.html",
            body_selector="class:arc_cont",
            start_marker="四、关于个人领取企业年金、职业年金的政策",
            end_marker="个人因出境定居而一次性领取的年金个人账户资金",
            expected_text_sha256="c2213965595871579c4294286eb18addba1c0eb291f516be458853824618a61f",
            mark_headings=False,
        ),
    ),
    CorpusSpec(
        id="social_insurance_handling_article_20", local_file="social_insurance_handling_article_20.md",
        lawrefbook_path="", china_law_path="",
        title_zh="社会保险经办条例（第二十条节录）",
        title_en="Regulations on Social Insurance Administration (Article 20 excerpt)",
        norm_level="adminRegulation", enacted_date="2023-07-21", amended_date="2023-08-16",
        effective_date="2023-12-01", expected_start_article=20,
        document_number="国务院令第765号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1693",
            body_selector="class:conter-bottom", start_marker="第二十条",
            end_marker="参加生育保险的个人申领生育津贴",
            expected_text_sha256="17363f3ccaa5bc8d17800afd0ac7bf38355e19dca6f423016ee4ef701141a6cf",
        ),
    ),
    CorpusSpec(
        id="social_insurance_handling_article_55",
        local_file="social_insurance_handling_article_55.md",
        lawrefbook_path="", china_law_path="",
        title_zh="社会保险经办条例（第五十五条节录）",
        title_en="Regulations on Social Insurance Administration (Article 55 excerpt)",
        norm_level="adminRegulation", enacted_date="2023-07-21", amended_date="2023-08-16",
        effective_date="2023-12-01", expected_start_article=55,
        document_number="国务院令第765号",
        parent_law_id="social_insurance_law",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1693",
            body_selector="class:conter-bottom",
            start_marker="第五十五条", end_marker="第五十五条",
            expected_text_sha256="850a75e373eb08e65ea96f6a5a6107965ee11c3f527d485825446b2da950f340",
        ),
    ),
    CorpusSpec(
        id="social_insurance_administration_article_24",
        local_file="social_insurance_administration_article_24.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="社会保险经办条例（第二十四条节录）",
        title_en="Regulations on Social Insurance Administration (Article 24 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2023-07-21",
        amended_date="2023-08-16",
        effective_date="2023-12-01",
        expected_start_article=24,
        document_number="中华人民共和国国务院令第765号",
        official_source=OfficialSource(
            url="https://app.www.gov.cn/govdata/gov/202309/01/506777/article.html",
            body_selector="id:articleins",
            start_marker="第二十四条",
            end_marker="个人申领职业培训等补贴",
            expected_text_sha256="a463c07528d482aede9a8b8601b03e7fde5edbd2b15fa421c8dca123f87f4ec7",
        ),
    ),
    CorpusSpec(
        id="medical_security_fund_regulation",
        local_file="medical_security_fund_regulation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="医疗保障基金使用监督管理条例",
        title_en="Regulation on Supervision and Administration of the Use of Medical Security Funds",
        norm_level="adminRegulation",
        enacted_date="2021-01-15",
        amended_date="2021-01-15",
        effective_date="2021-05-01",
        expected_start_article=1,
        document_number="中华人民共和国国务院令第735号",
        official_source=OfficialSource(
            url="https://jdjc.mof.gov.cn/fgzd/202206/t20220614_3817705.htm",
            body_selector="class:TRS_Editor",
            start_marker="第一章",
            end_marker="第五十条",
            expected_text_sha256="a94ba00a1c77e7b67bcfff688f59894dc9964988ef7789895610937b3bd3adff",
        ),
    ),
    CorpusSpec(
        id="shanghai_resident_pension_measures",
        local_file="shanghai_resident_pension_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="上海市城乡居民基本养老保险办法",
        title_en="Shanghai Measures for Basic Pension Insurance for Urban and Rural Residents",
        norm_level="normativeDocument",
        enacted_date="2023-12-30",
        amended_date="2023-12-30",
        effective_date="2024-05-01",
        expected_start_article=1,
        document_number="沪府规〔2023〕18号",
        official_source=OfficialSource(
            url="https://www.shanghai.gov.cn/qtsj/20250610/ef1f63e47f4d4d0697632a54aacc67cc.html",
            body_selector="id:ivs_content",
            start_marker="第一章 总则",
            end_marker="本办法自2024年5月1日起实施",
            expected_text_sha256="84ed2bfba612b4c0385fe70f266d803e2755a8ec2fde312ebed1712373192b72",
        ),
    ),
    CorpusSpec(
        id="public_institution_personnel",
        local_file="public_institution_personnel.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="事业单位人事管理条例（第十二条、第十三条节录）",
        title_en="Regulations on Personnel Management in Public Institutions (Articles 12–13)",
        norm_level="adminRegulation",
        enacted_date="2014-02-26",
        amended_date="2014-04-25",
        effective_date="2014-07-01",
        expected_start_article=12,
        document_number="中华人民共和国国务院令第652号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=414",
            body_selector="class:law-chapter",
            start_marker="第十二条 事业单位与工作人员订立的聘用合同",
            end_marker="第十三条 初次就业的工作人员",
            expected_text_sha256="898f929ab57eec39bad7330104a94ae84d8a0caa21665bccab493ffd960f328a",
        ),
    ),
    CorpusSpec(
        id="public_institution_personnel_article_14", local_file="public_institution_personnel_article_14.md",
        lawrefbook_path="", china_law_path="",
        title_zh="事业单位人事管理条例（第十四条节录）",
        title_en="Regulations on Personnel Management in Public Institutions (Article 14 excerpt)",
        norm_level="adminRegulation", enacted_date="2014-04-25", amended_date="2014-04-25",
        effective_date="2014-07-01", expected_start_article=14,
        document_number="国务院令第652号",
        official_source=OfficialSource(
            url="https://www.mee.gov.cn/zcwj/gwywj/202001/t20200114_759307.shtml",
            body_selector="class:TRS_Editor", start_marker="第十四条", end_marker="第十四条",
            expected_text_sha256="a11a9d383abaf3088e6de59d14176623c0b6c7fd804087bc49547dfe0c752f28",
        ),
    ),
    CorpusSpec(
        id="construction_wage_guarantee",
        local_file="construction_wage_guarantee.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工程建设领域农民工工资保证金规定",
        title_en="Provisions on Wage Guarantees for Migrant Workers in Construction",
        norm_level="normativeDocument",
        enacted_date="2021-08-17",
        amended_date="2021-08-17",
        effective_date="2021-11-01",
        expected_start_article=1,
        document_number="人社部发〔2021〕65号",
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202204/t20220417_2679306.html",
            body_selector="class:trs_paper_default",
            start_marker="第一章 总则",
            end_marker="本规定施行前已按",
            expected_text_sha256="2fc189c1110df01b50cbdb20ab04d91baccc29d90a969b260327e0acc98f2330",
        ),
    ),
    CorpusSpec(
        id="public_institution_absence",
        local_file="public_institution_absence.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="事业单位人事管理条例（第十五条节录）",
        title_en="Regulations on Personnel Management of Public Institutions (Article 15 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2014-02-26",
        amended_date="2014-04-25",
        effective_date="2014-07-01",
        expected_start_article=15,
        document_number="中华人民共和国国务院令第652号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=414",
            body_selector="class:law-chapter",
            start_marker="第十五条 事业单位工作人员连续旷工",
            end_marker="第十五条 事业单位工作人员连续旷工",
            expected_text_sha256="8e84fad20b68014d19373b17820a308d42ed2915aebdb6e574809392063405b6",
        ),
    ),
    CorpusSpec(
        id="public_institution_article_16", local_file="public_institution_article_16.md",
        lawrefbook_path="", china_law_path="",
        title_zh="事业单位人事管理条例（第十六条节录）",
        title_en="Regulations on Personnel Management of Public Institutions (Article 16 excerpt)",
        norm_level="adminRegulation", enacted_date="2014-02-26", amended_date="2014-04-25",
        effective_date="2014-07-01", expected_start_article=16,
        document_number="中华人民共和国国务院令第652号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=414",
            body_selector="class:law-chapter",
            start_marker="第十六条 事业单位工作人员年度考核不合格",
            end_marker="第十六条 事业单位工作人员年度考核不合格",
            expected_text_sha256="412b8490cce49e5a110a4255edfa404c7cea7f83899d3837c4b8fc5388024034",
        ),
    ),
    CorpusSpec(
        id="labor_inspection_regulation_article_17", local_file="labor_inspection_regulation_article_17.md",
        lawrefbook_path="", china_law_path="",
        title_zh="劳动保障监察条例（第十七条节录）",
        title_en="Regulation on Labor and Social Security Inspection (Article 17 excerpt)",
        norm_level="adminRegulation", enacted_date="2004-10-26", amended_date="2004-11-01",
        effective_date="2004-12-01", expected_start_article=17,
        document_number="国务院令第423号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=128",
            body_selector="class:conter-bottom", start_marker="第十七条", end_marker="第十七条",
            expected_text_sha256="f6cc1ae394830adec71fa691ac9d5a578fd4603ddeefceba4a44f62c0eb011e7",
        ),
    ),
    CorpusSpec(
        id="illegal_employment_compensation",
        local_file="illegal_employment_compensation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="非法用工单位伤亡人员一次性赔偿办法",
        title_en="Measures for Lump-Sum Compensation for Injuries and Deaths in Illegal Employment",
        norm_level="departmentalRule",
        enacted_date="2010-12-31",
        amended_date="2010-12-31",
        effective_date="2011-01-01",
        expected_start_article=1,
        document_number="人力资源社会保障部令第9号",
        official_source=OfficialSource(
            url="https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229574474654247.pdf",
            start_marker="第一条",
            end_marker="第九条",
            expected_text_sha256="e163cf928c2db353eb43ca5e73f30009711bdf72c9679cae2bb04957db8f89d8",
            pdf_running_lines=("人力资源社会保障部规章", "人力资源社会保障部发布"),
            pdf_paragraph_starts=("前款所列单位", "劳动能力鉴定按照", "一级伤残的为", "前款所称赔偿基数"),
        ),
    ),
    CorpusSpec(
        id="social_insurance_administration_article_31",
        local_file="social_insurance_administration_article_31.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="社会保险经办条例（第三十一条节录）",
        title_en="Regulations on Social Insurance Administration (Article 31 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2023-07-21",
        amended_date="2023-08-16",
        effective_date="2023-12-01",
        expected_start_article=31,
        document_number="中华人民共和国国务院令第765号",
        official_source=OfficialSource(
            url="https://app.www.gov.cn/govdata/gov/202309/01/506777/article.html",
            body_selector="id:articleins",
            start_marker="第三十一条",
            end_marker="第三十一条",
            expected_text_sha256="1d4d67a063aa3ab82bb0e4cc4f3bd000108a90ccc4a8760623735c0514e4e279",
        ),
    ),
    CorpusSpec(
        id="pension_fund_investment",
        local_file="pension_fund_investment.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="基本养老保险基金投资管理办法",
        title_en="Measures for the Investment Management of Basic Pension Insurance Funds",
        norm_level="normativeDocument",
        enacted_date="2015-08-17",
        amended_date="2015-08-17",
        effective_date="2015-08-17",
        expected_start_article=1,
        document_number="国发〔2015〕48号",
        official_source=OfficialSource(
            url="https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201508/t20150824_1431696.htm",
            body_selector="class:TRS_Editor",
            start_marker="第一章",
            end_marker="第七十二条",
            expected_text_sha256="7bd84db7155d95b8aa10468a3ac51d687bf6eaaa4087e329f047e15f0c166bb0",
        ),
    ),
    CorpusSpec(
        id="shenzhen_wage_payment",
        local_file="shenzhen_wage_payment.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="深圳市员工工资支付条例",
        title_en="Shenzhen Regulations on Payment of Employee Wages",
        norm_level="localRegulation",
        enacted_date="2004-08-27",
        amended_date="2025-10-30",
        effective_date="2025-12-05",
        expected_start_article=1,
        document_number="深圳市第七届人民代表大会常务委员会公告第二〇五号",
        official_source=OfficialSource(
            url="https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html",
            body_selector="class:news_cont_d_wrap",
            start_marker="第一章",
            start_occurrence=2,  # Skip the table of contents.
            end_marker="第六十条",
            expected_text_sha256="bdea639a757cd69f1c719a031aa1881cfdc04a84fad5e8e0a8deea2ba9f02df8",
        ),
    ),
    CorpusSpec(
        id="shanghai_resident_pension_implementation",
        local_file="shanghai_resident_pension_implementation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="上海市人力资源和社会保障局 上海市财政局 国家税务总局上海市税务局关于实施《上海市城乡居民基本养老保险办法》若干问题处理意见的通知",
        title_en="Shanghai Notice on Implementing the Measures for Basic Pension Insurance for Urban and Rural Residents",
        norm_level="normativeDocument",
        enacted_date="2024-03-20",
        amended_date="2024-03-20",
        effective_date="2024-05-01",
        expected_start_article=0,
        document_number="沪人社规〔2024〕4号",
        corpus_format="unnumbered_notice",
        official_source=OfficialSource(
            url="https://rsj.sh.gov.cn/tshbx_17729/20240424/t0035_1423725.html",
            body_selector="id:ivs_content",
            start_marker="各区人力资源和社会保障局、财政局、税务局",
            end_marker="十三、本通知自",
            expected_text_sha256="ef9c85bf85326f8ba9b6be1666a8b11b40d572702f8207d703a51c32a5b8ba24",
            mark_headings=False,
        ),
    ),
    CorpusSpec(
        id="shanghai_resident_pension_subsidy",
        local_file="shanghai_resident_pension_subsidy.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="上海市人力资源和社会保障局 上海市财政局关于上海市城乡居民基本养老保险个人缴费和政府补贴标准有关事项的通知",
        title_en="Shanghai Notice on Individual Contribution and Government Subsidy Standards for Basic Pension Insurance for Urban and Rural Residents",
        norm_level="normativeDocument",
        enacted_date="2024-03-20",
        amended_date="2024-03-20",
        effective_date="2024-05-01",
        expected_start_article=0,
        document_number="沪人社规〔2024〕5号",
        corpus_format="unnumbered_notice",
        official_source=OfficialSource(
            url="https://www.shanghai.gov.cn/gwk/search/content/t0035_1423726",
            body_selector="id:ivs_content",
            start_marker="各区人力资源和社会保障局、财政局",
            end_marker="三、本通知自",
            expected_text_sha256="ed87107d8c1136df5398e6cef57a7dfef42dbaff63910502b9024b37dc86fc9f",
            mark_headings=False,
        ),
    ),
    CorpusSpec(
        id="migrant_worker_wage_payment_regulation",
        local_file="migrant_worker_wage_payment_regulation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="保障农民工工资支付条例",
        title_en="Regulations on Ensuring Wage Payments to Migrant Workers",
        norm_level="adminRegulation",
        enacted_date="2019-12-04",
        amended_date="2019-12-30",
        effective_date="2020-05-01",
        expected_start_article=1,
        document_number="中华人民共和国国务院令第724号",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=449",
            body_selector="class:conter-bottom",
            start_marker="第一章 总则",
            end_marker="第六十四条 本条例自2020年5月1日起施行。",
            expected_text_sha256="2a56d4c50686de1adcbf528186647fe3bed286e2bcd8f99ea35721c3bf2d1fd9",
        ),
    ),
    CorpusSpec(
        id="medical_leave_regulation",
        local_file="medical_leave_regulation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="企业职工患病或非因工负伤医疗期规定",
        title_en="Provisions on the Medical Leave Period for Enterprise Employees with Illness or Non-Work Injury",
        norm_level="departmentalRule",
        enacted_date="1994-12-01",
        amended_date="1994-12-01",
        effective_date="1995-01-01",
        expected_start_article=1,
        document_number="劳部发〔1994〕479号",
        official_source=OfficialSource(
            url="https://www.mohrss.gov.cn/xxgk2020/gzk/gz/202112/P020211229611332535578.pdf",
            start_marker="第一条",
            end_marker="第九条",
            expected_text_sha256="c9939b9055ad84b1e840122da60f86853b2ffc99e6c98687dd73599ce3335715",
            pdf_running_lines=("人力资源社会保障部规章", "人力资源社会保障部发布"),
        ),
    ),
    CorpusSpec(
        id="shanghai_enterprise_pension_notice",
        local_file="shanghai_enterprise_pension_notice.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="上海市人力资源和社会保障局关于本市企业基本养老金计发办法的通知",
        title_en="Shanghai Notice on Calculating Basic Pensions for Enterprise Employees",
        norm_level="normativeDocument",
        enacted_date="2026-07-24",
        amended_date="2026-07-24",
        effective_date="2026-08-16",
        expected_start_article=0,
        document_number="沪人社规〔2026〕16号",
        corpus_format="unnumbered_notice",
        official_source=OfficialSource(
            url="https://www.shanghai.gov.cn/gwk/search/content/t0035_1443100",
            body_selector="id:ivs_content",
            start_marker="市政府各委、办、局",
            end_marker="五、本通知自2026年8月16日起实施",
            mark_headings=False,
            expected_text_sha256="b72a6604ac6c480e82da145a411c926db68c8a54a70aa63034ac6b8d83967069",
        ),
    ),
    CorpusSpec(
        id=pension_payment_schedule.CORPUS_ID,
        local_file="employee_pension_decision.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="国务院关于完善企业职工基本养老保险制度的决定",
        title_en="State Council Decision on Improving the Basic Pension Insurance System for Enterprise Employees",
        norm_level="normativeDocument",
        enacted_date="2005-12-03",
        amended_date="2005-12-03",
        effective_date="2005-12-03",
        expected_start_article=0,
        document_number="国发〔2005〕38号",
        corpus_format="unnumbered_decision",
        official_source=OfficialSource(
            url="https://www.gov.cn/zhengce/zhengceku/2008-03/28/content_7376.htm",
            body_selector="id:Zoom",
            start_marker="各省、自治区、直辖市人民政府，国务院各部委、各直属机构：",
            end_marker="二○○五年十二月三日",
            mark_headings=False,
            expected_text_sha256="64772aa05fff1debc363cc67e9be303fb32b091a01e54de99cf0470ea40b2453",
        ),
    ),
    CorpusSpec(
        id="pension_system_transition",
        local_file="pension_system_transition.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="城乡养老保险制度衔接暂行办法",
        title_en="Interim Measures for Linking Urban and Rural Pension Insurance Systems",
        norm_level="normativeDocument",
        enacted_date="2014-02-24",
        amended_date="2014-02-24",
        effective_date="2014-07-01",
        expected_start_article=1,
        document_number="人社部发〔2014〕17号",
        official_source=OfficialSource(
            url="https://www.mof.gov.cn/gp/xxgkml/shbzs/201403/t20140304_2512271.htm",
            body_selector="class:sqxzbList2",
            start_marker="第一条",
            end_marker="第十一条",
            expected_text_sha256="5a03b1de08d1b4344c912e18f5cd1bc841ed94d219f7e7bcb15a0e89f4c95bbd",
        ),
    ),
    CorpusSpec(
        id="social_insurance_law",
        local_file="social_insurance_law.md",
        lawrefbook_path="",
        china_law_path="法律/社会保险法",
        title_zh="中华人民共和国社会保险法",
        title_en="Social Insurance Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="2010-10-28",
        amended_date="2018-12-29",
        effective_date="2018-12-29",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://jiangsu.chinatax.gov.cn/art/2018/12/29/art_23636_1723.html",
            body_selector="id:zoom",
            start_marker="第一章总则",
            start_occurrence=2,
            end_marker="第九十八条",
            expected_text_sha256="2decb5c4ac0dfe56dc832b46a0d33f9f61c85a4cbcea71b6ac2364c165b920a5",
        ),
        document_number="中华人民共和国主席令第25号（2018年修法决定）",
    ),
    CorpusSpec(
        id="enterprise_pension_survivor_measures",
        local_file="enterprise_pension_survivor_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="企业职工基本养老保险遗属待遇暂行办法",
        title_en="Interim Measures on Survivor Benefits under Basic Pension Insurance for Enterprise Employees",
        norm_level="normativeDocument",
        enacted_date="2021-02-26",
        amended_date="2021-02-26",
        effective_date="2021-09-01",
        expected_start_article=1,
        parent_law_id="social_insurance_law",
        official_source=OfficialSource(
            url="https://hrss.jl.gov.cn/shbx/ylbx/qyzgylbx/202111/t20211130_8305110.html",
            body_selector="class:TRS_Editor",
            start_marker="第一条",
            end_marker="第十条",
            expected_text_sha256="df092b8cb803c286cf80f77d4a5ec83e57ed4f15dfaabb93779c3d059d3731bc",
        ),
        document_number="人社部发〔2021〕18号",
    ),
    CorpusSpec(
        id="occupational_annuity_measures",
        local_file="occupational_annuity_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="机关事业单位职业年金办法",
        title_en="Measures on Occupational Annuities for Government Agencies and Public Institutions",
        norm_level="normativeDocument",
        enacted_date="2015-03-27",
        amended_date="2015-03-27",
        effective_date="2014-10-01",
        expected_start_article=1,
        document_number="国办发〔2015〕18号",
        official_source=OfficialSource(
            url="https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201504/t20150406_1213145.htm",
            body_selector="class:TRS_Editor",
            start_marker="第一条",
            end_marker="第十七条",
            expected_text_sha256="b4ca614b114883db9208e6dbd352d23c87e9b8ce58e3de4ff3e2d7aa69510035",
        ),
    ),
    CorpusSpec(
        id="social_insurance_law_implementation",
        local_file="social_insurance_law_implementation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="实施《中华人民共和国社会保险法》若干规定",
        title_en="Several Provisions on Implementing the Social Insurance Law of the People's Republic of China",
        norm_level="departmentalRule",
        enacted_date="2011-06-29",
        amended_date="2011-06-29",
        effective_date="2011-07-01",
        expected_start_article=1,
        parent_law_id="social_insurance_law",
        document_number="中华人民共和国人力资源和社会保障部令第13号",
        official_source=OfficialSource(
            url="https://www.mct.gov.cn/preview/whhlyqyzcxxfw/zhgl/202105/t20210513_924442.html",
            body_selector="class:gsj_htmlcon_bot",
            start_marker="为了实施《中华人民共和国社会保险法》",
            end_marker="第三十条",
            expected_text_sha256="48647249fa41a67be88b513e51381733b47bf7175ef2de80b7079362ace7132a",
        ),
    ),
    CorpusSpec(
        id="social_insurance_fund_advance_measures",
        local_file="social_insurance_fund_advance_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="社会保险基金先行支付暂行办法",
        title_en="Interim Measures for Advance Payment by Social Insurance Funds",
        norm_level="departmentalRule",
        enacted_date="2011-06-29",
        amended_date="2018-12-14",
        effective_date="2018-12-14",
        expected_start_article=1,
        parent_law_id="social_insurance_law",
        document_number="人力资源和社会保障部令第15号（第38号令修订）",
        official_source=OfficialSource(
            url="https://fgk.chinatax.gov.cn/zcfgk/c100013/c5192939/content.html",
            body_selector="class:arc_cont",
            start_marker="第一条",
            end_marker="第十八条",
            expected_text_sha256="3f905973f762755072f3dd459db4fbc7f4462066e72edb2d61fe1f01dfca480c",
        ),
    ),
    CorpusSpec(
        id="unemployment_insurance_regulation",
        local_file="unemployment_insurance_regulation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="失业保险条例",
        title_en="Unemployment Insurance Regulations",
        norm_level="adminRegulation",
        enacted_date="1998-12-26",
        amended_date="1999-01-22",
        effective_date="1999-01-22",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=517",
            body_selector="class:law-chapter",
            start_marker="第一章总则",
            end_marker="第三十三条",
            expected_text_sha256="8529352f2730250b762294a32e32b9ca450e2059f56742b407aa77c9c1586780",
        ),
        document_number="中华人民共和国国务院令第258号",
    ),
    CorpusSpec(
        id="work_injury_regulation_article_34",
        local_file="work_injury_regulation_article_34.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第三十四条节录）",
        title_en="Work Injury Insurance Regulations (Article 34 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=34,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第三十四条 工伤职工已经评定伤残等级",
            end_marker="生活护理费按照生活完全不能自理",
            expected_text_sha256="70aa2e4bfb42d499e18b74ee37642167cf82a8fa4def24c6782e89adbffa2a2e",
        ),
    ),
    CorpusSpec(
        id="work_injury_regulation_article_35",
        local_file="work_injury_regulation_article_35.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第三十五条节录）",
        title_en="Work Injury Insurance Regulations (Article 35 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=35,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第三十五条 职工因工致残被鉴定为一级至四级伤残的",
            end_marker="职工因工致残被鉴定为一级至四级伤残的，由用人单位和职工个人以伤残津贴为基数，缴纳基本医疗保险费。",
            expected_text_sha256="5aca5ac18ec64f914041e614242b42ee9ddf00af1f407761521df268297f22b2",
        ),
    ),
    CorpusSpec(
        id="work_injury_regulation_articles_39_41",
        local_file="work_injury_regulation_articles_39_41.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第三十九条至第四十一条节录）",
        title_en="Work Injury Insurance Regulations (Articles 39–41 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=39,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第三十九条 职工因工死亡",
            end_marker="第四十一条 职工因工外出期间发生事故",
            expected_text_sha256="4dd090727d3bc9009b87d903deb77cf012092aa10eba7bcb65c50a4938ca2834",
        ),
    ),
    CorpusSpec(
        id="work_injury_regulation_article_44",
        local_file="work_injury_regulation_article_44.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第四十四条节录）",
        title_en="Work Injury Insurance Regulations (Article 44 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=44,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第四十四条 职工被派遣出境工作",
            end_marker="第四十四条 职工被派遣出境工作",
            expected_text_sha256="758c4463a3750b158ee95b9b392e5a97e2fd79757e7cb3ebdb8defcaa05b57bd",
        ),
    ),
    CorpusSpec(
        id="work_injury_regulation_article_43",
        local_file="work_injury_regulation_article_43.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="工伤保险条例（第四十三条节录）",
        title_en="Work Injury Insurance Regulations (Article 43 excerpt)",
        norm_level="adminRegulation",
        enacted_date="2003-04-27",
        amended_date="2010-12-20",
        effective_date="2011-01-01",
        expected_start_article=43,
        document_number="中华人民共和国国务院令第586号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=610",
            body_selector="class:law-chapter",
            start_marker="第四十三条 用人单位分立、合并、转让的",
            end_marker="企业破产的，在破产清算时依法拨付应当由单位支付的工伤保险待遇费用。",
            expected_text_sha256="314633191788ba8b6d5f1b136e2d1cab45df6d20d17d127955c187397f1b6914",
        ),
    ),
    CorpusSpec(
        id="unemployment_benefit_measures",
        local_file="unemployment_benefit_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="失业保险金申领发放办法",
        title_en="Measures for Claiming and Paying Unemployment Benefits",
        norm_level="departmentalRule",
        enacted_date="2000-10-26",
        amended_date="2024-06-14",
        effective_date="2024-06-14",
        expected_start_article=1,
        parent_law_id="unemployment_insurance_regulation",
        official_source=OfficialSource(
            url="https://rsj.liaoyuan.gov.cn/xxgk/zcwj/202605/t20260521_737509.html",
            body_selector="class:TRS_Editor",
            start_marker="第一章总则",
            end_marker="第三十条",
            expected_text_sha256="51eafef11bbdeb8be5060e2db39c258029a3f3ebce74a50318f9af73f4a6888c",
        ),
        document_number="劳动保障部令第8号（人力资源社会保障部令第53号第三次修订）",
    ),
    CorpusSpec(
        id="disability_allowance_measures",
        local_file="disability_allowance_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="企业职工基本养老保险病残津贴暂行办法",
        title_en="Interim Measures on Sickness and Disability Allowances under Basic Pension Insurance for Enterprise Employees",
        norm_level="normativeDocument",
        enacted_date="2024-09-27",
        amended_date="2024-09-27",
        effective_date="2025-01-01",
        expected_start_article=1,
        parent_law_id="social_insurance_law",
        document_number="人社部发〔2024〕72号",
        official_source=OfficialSource(
            url="https://app.www.gov.cn/govdata/gov/202410/19/520811/article.html",
            body_selector="id:articleins",
            start_marker="第一条",
            end_marker="第十四条",
            expected_text_sha256="295d0044c2a4a00690f9919359e7f2422bc1f66723a105e6f7cce3d103821960",
        ),
    ),
    CorpusSpec(
        id="personal_pension_measures",
        local_file="personal_pension_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="个人养老金实施办法",
        title_en="Measures for the Implementation of Personal Pensions",
        norm_level="normativeDocument",
        enacted_date="2022-10-26",
        amended_date="2022-10-26",
        effective_date="2022-10-26",
        expected_start_article=1,
        document_number="人社部发〔2022〕70号",
        official_source=OfficialSource(
            url="https://app.www.gov.cn/govdata/gov/202211/06/493994/article.html",
            body_selector="id:articleins",
            start_marker="第一章 总则",
            end_marker="第五十一条",
            expected_text_sha256="07fd26130b8cf0d2ba6f1eef8cbcf066db72af87a78416faf6191ea2d577ef06",
        ),
    ),
    CorpusSpec(
        id="personal_pension_withdrawal_notice",
        local_file="personal_pension_withdrawal_notice.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="关于领取个人养老金有关问题的通知",
        title_en="Notice on Matters Concerning Withdrawals from Personal Pensions",
        norm_level="normativeDocument",
        enacted_date="2025-07-13",
        amended_date="2025-07-13",
        effective_date="2025-09-01",
        expected_start_article=1,
        document_number="人社部发〔2025〕39号",
        corpus_format="enumerated_md",
        official_source=OfficialSource(
            url="https://app.www.gov.cn/govdata/gov/202508/19/534954/article.html",
            body_selector="id:articleins",
            start_marker="人社部发〔2025〕39号",
            end_marker="七、本通知自2025年9月1日起实施。",
            mark_headings=False,
            expected_text_sha256="933c6d65d5965ba6fdd402c1c32bd2b57fcb80cc29d5c10f12983c471b6dbaec",
        ),
    ),
    CorpusSpec(
        id="labor_law",
        local_file="labor_law.md",
        lawrefbook_path="",
        china_law_path="法律/劳动法",
        title_zh="中华人民共和国劳动法",
        title_en="Labor Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="1994-07-05",
        amended_date="2018-12-29",
        effective_date="2018-12-29",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191219_1309776.html",
            body_selector="class:trs_paper_default",
            start_marker="（1994年7月5日第八届全国人民代表大会常务委员会第八次会议通过",
            end_marker="第一百零七条",
            expected_text_sha256="18fedfa43fa832908d7c3c7e694b22d0d128efe5cfb1ff2bcb5b02a2b8b2b7fb",
        ),
    ),
    CorpusSpec(
        id="work_time_wage_conversion_2025",
        local_file="work_time_wage_conversion_2025.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="人力资源社会保障部关于职工全年月平均工作时间和工资折算问题的通知",
        title_en="MOHRSS Notice on Average Working Time and Wage Conversion",
        norm_level="normativeDocument",
        enacted_date="2025-01-01",
        amended_date="2025-01-01",
        effective_date="2025-01-01",
        expected_start_article=0,
        parent_law_id="labor_law",
        document_number="人社部发〔2025〕2号",
        corpus_format="unnumbered_signed_notice",
        official_source=OfficialSource(
            url="https://app.www.gov.cn/govdata/gov/202501/02/523227/article.html",
            body_selector="id:articleins",
            start_marker="人社部发〔2025〕2号",
            end_marker="2025年1月1日",
            mark_headings=False,
            expected_text_sha256="db5f393a8f3600a0a6df8c7e60db807cde09a79de9e06a20d307744e329731c9",
        ),
    ),
    CorpusSpec(
        id="labor_contract_law",
        local_file="labor_contract_law.md",
        lawrefbook_path="社会法/劳动合同法(2012-12-28).md",
        china_law_path="法律/劳动合同法",
        title_zh="中华人民共和国劳动合同法",
        title_en="Labor Contract Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="2007-06-29",
        amended_date="2012-12-28",
        effective_date="2013-07-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="labor_contract_law_impl",
        local_file="labor_contract_law_impl.md",
        lawrefbook_path="行政法规/劳动合同法实施条例(2008-09-18).md",
        china_law_path="行政法规/中华人民共和国劳动合同法实施条例",
        title_zh="中华人民共和国劳动合同法实施条例",
        title_en="Implementing Regulations for the Labor Contract Law of the PRC",
        norm_level="adminRegulation",
        enacted_date="2008-09-18",
        amended_date="2008-09-18",
        effective_date="2008-09-18",
        expected_start_article=1,
        parent_law_id="labor_contract_law",
    ),
    CorpusSpec(
        id="labor_dispatch_interim_rules",
        local_file="labor_dispatch_interim_rules.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="劳务派遣暂行规定",
        title_en="Interim Provisions on Labor Dispatch",
        norm_level="departmentalRule",
        enacted_date="2013-12-20",
        amended_date="2014-01-24",
        effective_date="2014-03-01",
        expected_start_article=1,
        parent_law_id="labor_contract_law",
        official_source=OfficialSource(
            url="https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html",
            body_selector="id:ivs_content",
            start_marker="第一章总则",
            end_marker="第二十九条",
            expected_text_sha256="6465a9216c139a97131be2e876426d000c7082f1be20687c60c2fe939562841d",
        ),
        document_number="中华人民共和国人力资源和社会保障部令第22号",
    ),
    CorpusSpec(
        id="labor_arbitration_law",
        local_file="labor_arbitration_law.md",
        lawrefbook_path="",
        china_law_path="法律/劳动争议调解仲裁法",
        title_zh="中华人民共和国劳动争议调解仲裁法",
        title_en="Labor Dispute Mediation and Arbitration Law of the PRC",
        norm_level="nationalLaw",
        enacted_date="2007-12-29",
        amended_date="2007-12-29",
        effective_date="2008-05-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml",
            body_selector="class:detail_article",
            start_marker="第一章总则",
            start_occurrence=2,
            end_marker="第五十四条",
            expected_text_sha256="83a445c446008032dd0892282542dd2b8ed2843779a19a9d0f0889a5942498e3",
        ),
        document_number="中华人民共和国主席令第八十号",
    ),
    CorpusSpec(
        id="labor_arbitration_case_rules",
        local_file="labor_arbitration_case_rules.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="劳动人事争议仲裁办案规则",
        title_en="Rules for Handling Labor and Personnel Dispute Arbitration Cases",
        norm_level="departmentalRule",
        enacted_date="2017-04-24",
        amended_date="2017-05-08",
        effective_date="2017-07-01",
        expected_start_article=1,
        parent_law_id="labor_arbitration_law",
        official_source=OfficialSource(
            url="https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20200617/t0035_1388307.html",
            body_selector="id:ivs_content",
            start_marker="第一章总则",
            end_marker="第八十一条",
            expected_text_sha256="3f36bd35f3557fce6ff0270c1fc394000ab98b2f09f58a17eb10f91552588e3c",
        ),
        document_number="中华人民共和国人力资源和社会保障部令第33号",
    ),
    CorpusSpec(
        id="annual_leave_regulation",
        local_file="annual_leave_regulation.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="职工带薪年休假条例",
        title_en="Regulations on Paid Annual Leave for Employees",
        norm_level="adminRegulation",
        enacted_date="2007-12-07",
        amended_date="2007-12-14",
        effective_date="2008-01-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=208",
            body_selector="class:law-chapter",
            start_marker="第一条",
            end_marker="第十条",
            expected_text_sha256="f8f66ae0c2fbc98767635971c57d3bee2821853d4f6956e3fd9b68c6cd29270a",
        ),
        document_number="中华人民共和国国务院令第514号",
    ),
    CorpusSpec(
        id="annual_leave_measures",
        local_file="annual_leave_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="企业职工带薪年休假实施办法",
        title_en="Implementing Measures for Paid Annual Leave for Enterprise Employees",
        norm_level="departmentalRule",
        enacted_date="2008-07-17",
        amended_date="2008-09-18",
        effective_date="2008-09-18",
        expected_start_article=1,
        parent_law_id="annual_leave_regulation",
        official_source=OfficialSource(
            url="https://www.gov.cn/zhengce/2022-08/31/content_5711300.htm",
            body_selector="id:UCAP-CONTENT",
            start_marker="第一条",
            end_marker="第十九条",
            expected_text_sha256="a47fbc14b8cd41203fbc822d4de934c95a898b66daf2c918a03e4556764ed40d",
        ),
        document_number="中华人民共和国人力资源和社会保障部令第1号",
    ),
    CorpusSpec(
        id="enterprise_annuity_fund",
        local_file="enterprise_annuity_fund.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="企业年金基金管理办法",
        title_en="Measures for the Administration of Enterprise Annuity Funds",
        norm_level="departmentalRule",
        enacted_date="2011-02-12",
        amended_date="2015-04-30",
        effective_date="2015-04-30",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201505/t20150528_1162189.html",
            body_selector="id:mainText",
            start_marker="第一章",
            end_marker="第八十八条",
            expected_text_sha256="7c7c06476a9ea3ad298ba1b8dfa2beebde4de42ea78e55274bf5d61e6edc6736",
        ),
        document_number="人力资源社会保障部、银监会、证监会、保监会令第11号（人力资源社会保障部令第24号修订）",
    ),
    CorpusSpec(
        id="enterprise_annuity_measures",
        local_file="enterprise_annuity_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="企业年金办法",
        title_en="Measures for Enterprise Annuities",
        norm_level="departmentalRule",
        enacted_date="2017-12-18",
        amended_date="2017-12-18",
        effective_date="2018-02-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.gov.cn/zhengce/2022-08/31/content_5711313.htm",
            body_selector="id:UCAP-CONTENT",
            start_marker="第一章",
            end_marker="本办法施行之日已经生效的企业年金方案",
            expected_text_sha256="fade77188b1a036fca8251d8d3603a27b200f0c054ec6741ef35ccf0a6bad937",
        ),
        document_number="人力资源社会保障部、财政部令第36号",
    ),
    CorpusSpec(
        id="pension_transfer_measures",
        local_file="pension_transfer_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="城镇企业职工基本养老保险关系转移接续暂行办法",
        title_en="Interim Measures for the Transfer and Continuation of Basic Pension Insurance for Urban Enterprise Employees",
        norm_level="normativeDocument",
        enacted_date="2009-12-28",
        amended_date="2009-12-28",
        effective_date="2010-01-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/gwywj/201001/t20100101_781119.html",
            body_selector="class:TRS_UEDITOR",
            start_marker="第一条",
            end_marker="第十三条",
            expected_text_sha256="619d6bc5f5848f62efef3de452ab9c499b0791edd25d34b26f2cb184e26ac4f6",
        ),
        document_number="国办发〔2009〕66号",
    ),
    CorpusSpec(
        id="pension_transfer_opinions",
        local_file="pension_transfer_opinions.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="关于城镇企业职工基本养老保险关系转移接续若干具体问题的意见",
        title_en="Opinions on Specific Issues in Transferring Basic Pension Insurance for Urban Enterprise Employees",
        norm_level="normativeDocument",
        enacted_date="2010-09-26",
        amended_date="2010-09-26",
        effective_date="2010-09-26",
        expected_start_article=0,
        parent_law_id="pension_transfer_measures",
        corpus_format="unnumbered_sections",
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201009/t20100926_781284.html",
            body_selector="class:TRS_UEDITOR",
            start_marker="一、关于统筹基金",
            end_marker="参保人员在《暂行办法》实施前已办理了基本养老保险关系转移接续手续",
            mark_headings=False,
            expected_text_sha256="14bd3ec04964cac6f58b453e4b3b65301e39c5a466afe744fb64ddb248b2cd3b",
        ),
        document_number="人社部发〔2010〕70号",
    ),
    CorpusSpec(
        id="income_tax_law",
        local_file="income_tax_law.md",
        lawrefbook_path="经济法/个人所得税法(2018-08-31).md",
        china_law_path="法律/个人所得税法",
        title_zh="中华人民共和国个人所得税法",
        title_en="Individual Income Tax Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="1980-09-10",
        amended_date="2018-08-31",
        effective_date="2019-01-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="income_tax_impl",
        local_file="income_tax_impl.md",
        lawrefbook_path="行政法规/个人所得税法实施条例(2018-12-18).md",
        china_law_path="行政法规/中华人民共和国个人所得税法实施条例",
        title_zh="中华人民共和国个人所得税法实施条例",
        title_en="Implementing Regulations for the Individual Income Tax Law of the PRC",
        norm_level="adminRegulation",
        enacted_date="1994-01-28",
        amended_date="2018-12-18",
        effective_date="2019-01-01",
        expected_start_article=1,
        parent_law_id="income_tax_law",
    ),
    CorpusSpec(
        id="civil_code_property",
        local_file="civil_code_property.md",
        lawrefbook_path="民法典/物权编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第二编 物权）",
        title_en="Civil Code of the PRC (Book II: Real Rights)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=205,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_contracts",
        local_file="civil_code_contracts.md",
        lawrefbook_path="民法典/合同编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第三编 合同）",
        title_en="Civil Code of the PRC (Book III: Contracts)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=463,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_succession",
        local_file="civil_code_succession.md",
        lawrefbook_path="民法典/继承编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第六编 继承）",
        title_en="Civil Code of the PRC (Book VI: Succession)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=1119,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_succession_interp1",
        local_file="civil_code_succession_interp1.md",
        lawrefbook_path="司法解释/最高人民法院关于适用《民法典》继承编的解释（一）(2020-12-29).md",
        china_law_path="司法解释/最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）",
        title_zh="最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）",
        title_en="Supreme People's Court Interpretation (I) on Book VI (Succession) of the Civil Code",
        norm_level="judicialInterpretation",
        enacted_date="2020-12-29",
        amended_date="2020-12-29",
        effective_date="2021-01-01",
        expected_start_article=1,
        parent_law_id="civil_code_succession",
    ),
    CorpusSpec(
        id="enterprise_bankruptcy_law",
        local_file="enterprise_bankruptcy_law.md",
        lawrefbook_path="民法商法/企业破产法(2006-08-27).md",
        china_law_path="法律/企业破产法",
        title_zh="中华人民共和国企业破产法",
        title_en="Enterprise Bankruptcy Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="2006-08-27",
        amended_date="2006-08-27",
        effective_date="2007-06-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="company_law",
        local_file="company_law.md",
        lawrefbook_path="民法商法/公司法(2023-12-29).md",
        china_law_path="法律/公司法",
        title_zh="中华人民共和国公司法",
        title_en="Company Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="1993-12-29",
        amended_date="2023-12-29",
        effective_date="2024-07-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="labor_dispute_interp1",
        local_file="labor_dispute_interp1.md",
        lawrefbook_path="司法解释/最高人民法院关于审理劳动争议案件适用法律问题的解释（一）(2020-12-29).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于审理劳动争议案件适用法律问题的解释（一）",
        title_zh="最高人民法院关于审理劳动争议案件适用法律问题的解释（一）",
        title_en="SPC Interpretation (I) on the Application of Law in Labor Disputes",
        norm_level="judicialInterpretation",
        enacted_date="2020-12-29",
        amended_date="2020-12-29",
        effective_date="2021-01-01",
        expected_start_article=1,
        parent_law_id="labor_contract_law",
        official_source=OfficialSource(
            url="https://www.court.gov.cn/zixun/xiangqing/282121.html",
            start_marker="为正确审理劳动争议案件，根据《中华人民共和国民法典》",
            end_marker="第五十四条",
            expected_text_sha256="41bfd84782086470e6039fbadb90bea38ec6092f234b9b625f7325e4c8cbf17e",
        ),
        document_number="法释〔2020〕26号",
        repealed_paragraphs=(
            ParagraphRepeal(
                32, 1, "2025-09-01", "labor_dispute_interp2", 21,
                authority_evidence=RepealAuthorityEvidence(
                    paragraph=1,
                    sentence="《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》"
                             "（法释〔2020〕26号）第三十二条第一款同时废止。",
                    source_sha256="4ccd4c85abdb96c41183004340b8fae6e4ccf683e21a5b96d09c7263df6b2540",
                ),
            ),
        ),
    ),
    CorpusSpec(
        id="labor_dispute_interp2",
        local_file="labor_dispute_interp2.md",
        lawrefbook_path="司法解释/最高人民法院关于审理劳动争议案件适用法律问题的解释（二）(2025-07-31).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于审理劳动争议案件适用法律问题的解释（二）",
        title_zh="最高人民法院关于审理劳动争议案件适用法律问题的解释（二）",
        title_en="SPC Interpretation (II) on the Application of Law in Labor Disputes",
        norm_level="judicialInterpretation",
        enacted_date="2025-07-31",
        amended_date="2025-07-31",
        effective_date="2025-09-01",
        expected_start_article=1,
        parent_law_id="labor_contract_law",
        official_source=OfficialSource(
            url="https://www.court.gov.cn/fabu/xiangqing/472691.html",
            start_marker="为正确审理劳动争议案件，根据《中华人民共和国民法典》",
            end_marker="第二十一条",
            expected_text_sha256="20cf7bf6a1c15293cd2fdb5409e48af9f08edbaac7eaefdd33b802ee6e16fa9e",
        ),
        document_number="法释〔2025〕12号",
    ),
    CorpusSpec(
        id="public_institution_service_reply",
        local_file="public_institution_service_reply.md",
        lawrefbook_path="",
        china_law_path="司法解释/最高人民法院/最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复",
        title_zh="最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复",
        title_en="SPC Reply on Public Institution Staff Breaching Full-time Study Service Period Agreements",
        norm_level="judicialInterpretation",
        enacted_date="2026-07-29",
        amended_date="2026-07-29",
        effective_date="2026-07-30",
        expected_start_article=0,
        official_source=OfficialSource(
            url="https://www.court.gov.cn/fabu/xiangqing/507301.html",
            start_marker="宁夏回族自治区高级人民法院：",
            end_marker="二、",
            mark_headings=False,
            expected_text_sha256="5dd9a3bf513db104a06237857d249990fdf184a1809615b6e9dd46893ad71718",
        ),
        document_number="法释〔2026〕14号",
        corpus_format="unnumbered_reply",
    ),
    CorpusSpec(
        id="trade_union_law_interp",
        local_file="trade_union_law_interp.md",
        lawrefbook_path="司法解释/最高人民法院关于在民事审判工作中适用《工会法》若干问题的解释(2020-12-29).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释",
        title_zh="最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释",
        title_en="SPC Interpretation on the Application of the Trade Union Law in Civil Trials (2020 Revision)",
        norm_level="judicialInterpretation",
        enacted_date="2003-06-25",
        amended_date="2020-12-29",
        effective_date="2021-01-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.court.gov.cn/zixun/xiangqing/282621.html",
            start_marker="为正确审理涉及工会经费和财产、工会工作人员权利的民事案件",
            end_marker="第八条工会组织就工会经费的拨缴",
            expected_text_sha256="0c5e1fbecc8f662e4f1fe0ea04f822b30ac0755846226b585fcb6ad59cb2c035",
        ),
        document_number="法释〔2003〕11号（法释〔2020〕17号修正并重新公布）",
    ),
    CorpusSpec(
        id="work_injury_admin_interp",
        local_file="work_injury_admin_interp.md",
        lawrefbook_path="司法解释/最高人民法院关于审理工伤保险行政案件若干问题的规定(2014-06-18).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于审理工伤保险行政案件若干问题的规定",
        title_zh="最高人民法院关于审理工伤保险行政案件若干问题的规定",
        title_en="SPC Provisions on Administrative Cases Concerning Work Injury Insurance",
        norm_level="judicialInterpretation",
        enacted_date="2014-06-18",
        amended_date="2014-06-18",
        effective_date="2014-09-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.court.gov.cn/fabu/xiangqing/6775.html",
            start_marker="为正确审理工伤保险行政案件",
            end_marker="第十条",
            expected_text_sha256="56ecece2523be736ab0805d0d888837b6cc0fe1e8b967be733256372df3f2798",
        ),
        document_number="法释〔2014〕9号",
    ),
    CorpusSpec(
        id="public_institution_personnel_interp",
        local_file="public_institution_personnel_interp.md",
        lawrefbook_path="司法解释/最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定(2003-08-27).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定",
        title_zh="最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定",
        title_en="SPC Provisions on Personnel Disputes Involving Public Institutions",
        norm_level="judicialInterpretation",
        enacted_date="2003-08-27",
        amended_date="2003-08-27",
        effective_date="2003-09-05",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://hrss.jl.gov.cn/ldgx/tjzc/201608/t20160823_2400001.html",
            start_marker="为了正确审理事业单位与其工作人员之间的人事争议案件",
            end_marker="第三条",
            expected_text_sha256="0a7c073d95839e9de6b9e9414e44ca57799cf5f2baf9ecd7fb4911265a9dce41",
        ),
        document_number="法释〔2003〕13号",
    ),
]


SPECS.append(
    CorpusSpec(
        id="legislation_law", local_file="legislation_law.md",
        lawrefbook_path="", china_law_path="",
        title_zh="中华人民共和国立法法", title_en="Legislation Law of the People's Republic of China",
        norm_level="nationalLaw", enacted_date="2000-03-15", amended_date="2023-03-13",
        effective_date="2023-03-15", expected_start_article=1,
        document_number="中华人民共和国主席令第三号（2023年修改决定）",
        official_source=OfficialSource(
            url="https://jtyst.jl.gov.cn/zw_133208/zcfg/flfg/202309/t20230904_8792129.html",
            body_selector="class:TRS_Editor", start_marker="第一章 总则", start_occurrence=2,
            end_marker="第一百二十条 本法自2000年7月1日起施行。",
            expected_text_sha256="4bac3b9310b0058145fce89fec08a8a67ea645d344afc167e0554054fc04dace",
        ),
    )
)

SPECS.extend(civil_specs(CorpusSpec))
SPECS.append(
    CorpusSpec(
        id="criminal_law_general",
        local_file="criminal_law_general.md",
        lawrefbook_path="",
        china_law_path="法律/刑法",
        title_zh="中华人民共和国刑法（第一编 总则）",
        title_en="Criminal Law of the PRC (Part I: General Provisions)",
        norm_level="nationalLaw",
        enacted_date="1979-07-01",
        amended_date="2023-12-29",
        effective_date="2024-03-01",  # 本版本中《刑法修正案（十二）》的施行日期。
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html",
            body_selector="class:arc_cont",
            start_marker="第一编 总则",
            start_occurrence=2,  # 第一次出现的位置在目录中。
            end_marker="第一百零一条 本法总则适用于",
            expected_text_sha256="cb5b2720039462e62294ed5846d63811eb29097f3746fdd80401ff7432941233",
        ),
    )
)

SPECS.append(
    CorpusSpec(
        id="beneficial_ownership_measures",
        local_file="beneficial_ownership_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="受益所有人信息管理办法",
        title_en="Administrative Measures for Beneficial Ownership Information",
        norm_level="departmentalRule",
        enacted_date="2024-04-29",
        amended_date="2024-04-29",
        effective_date="2024-11-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.gov.cn/gongbao/2024/issue_11386/202406/content_6955755.html",
            body_selector="class:trs_editor_view",
            start_marker="第一条 为提高市场透明度",
            end_marker="第十七条 本办法自2024年11月1日起施行。",
            expected_text_sha256="af9c87b735fa65d9909ca264d47ca60adff6ae95dd53517f55c675e578feb448",
        ),
        document_number="中国人民银行 国家市场监督管理总局令〔2024〕第3号",
    )
)


SPECS.extend([
    CorpusSpec(
        id="bankruptcy_interp2",
        local_file="bankruptcy_interp2.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（二）",
        title_en="SPC Bankruptcy Interpretation II (2020 Revision)",
        norm_level="judicialInterpretation",
        enacted_date="2013-07-29",
        amended_date="2020-12-23",
        effective_date="2021-01-01",
        expected_start_article=1,
        parent_law_id="enterprise_bankruptcy_law",
        official_source=OfficialSource(
            url="https://www.court.gov.cn/fabu/xiangqing/282631.html",
            start_marker="根据《中华人民共和国民法典》《中华人民共和国企业破产法》等相关法律",
            end_marker="第四十八条本规定施行前本院发布的有关企业破产的司法解释",
            expected_text_sha256="09fa10b304db0a2c3727c5a7134d3958a9016c0cfe542a5816b1a76f734c9eed",
        ),
        document_number="法释〔2013〕22号，依法释〔2020〕18号修正",
    ),
    CorpusSpec(
        id="online_judicial_auction",
        department="Procedural",
        local_file="online_judicial_auction.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="最高人民法院关于人民法院网络司法拍卖若干问题的规定",
        title_en="SPC Provisions on Online Judicial Auctions by People's Courts",
        norm_level="judicialInterpretation",
        enacted_date="2016-05-30",
        amended_date="2016-05-30",
        effective_date="2017-01-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.court.gov.cn/zixun/xiangqing/24391.html",
            start_marker="为了规范网络司法拍卖行为",
            end_marker="第三十八条本规定自2017年1月1日起施行",
            expected_text_sha256="863fe47faedefdf10d0861a2748f81794f5c1b340d7c2782ef16b7ac794e4a13",
        ),
        document_number="法释〔2016〕18号",
    ),
    CorpusSpec(
        id="bankruptcy_pending_cases",
        local_file="bankruptcy_pending_cases.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="最高人民法院关于《中华人民共和国企业破产法》施行时尚未审结的企业破产案件适用法律若干问题的规定",
        title_en="SPC Provisions on Bankruptcy Cases Pending When the Enterprise Bankruptcy Law Took Effect",
        norm_level="judicialInterpretation",
        enacted_date="2007-04-23",
        amended_date="2007-04-23",
        effective_date="2007-06-01",
        expected_start_article=1,
        parent_law_id="enterprise_bankruptcy_law",
        official_source=OfficialSource(
            url="https://www.court.gov.cn/zixun/xiangqing/1171.html",
            start_marker="为正确适用《中华人民共和国企业破产法》，对人民法院审理企业破产法施行前受理的",
            end_marker="第十六条 本规定施行前本院作出的有关司法解释与本规定相抵触的",
            expected_text_sha256="a4e9677ce1176d155e9116c09de9d7aa5669df6c5e4a8d638a911e38a41b135f",
        ),
        document_number="法释〔2007〕10号",
    ),
])

SPECS.append(CorpusSpec(
    id="legislation_law_2015", local_file="legislation_law_2015.md",
    lawrefbook_path="", china_law_path="", title_zh="中华人民共和国立法法（2015年修正）",
    title_en="Legislation Law of the People's Republic of China (2015 revision)",
    norm_level="nationalLaw", enacted_date="2000-03-15", amended_date="2015-03-15",
    effective_date="2015-03-15", expected_start_article=1,
    document_number="中华人民共和国主席令第二十号（2015年修改决定）",
    historical_edition_of="legislation_law",
    official_source=OfficialSource(
        url="https://www.ssf.gov.cn/portal/zcfg/zcfg/webinfo/2015/03/1632636003811927.htm",
        body_selector="class:TRS_Editor", start_marker="第一章 总则",
        end_marker="第一百零五条 本法自2000年7月1日起施行。",
        expected_text_sha256="0d7b96225142142e2a5a8413381deb496c2555a94ff8070d7ea1527c8029cfdd",
    ),
))

SPECS.append(CorpusSpec(
    id="labor_contract_law_2007", local_file="labor_contract_law_2007.md",
    lawrefbook_path="", china_law_path="", title_zh="中华人民共和国劳动合同法",
    title_en="Labor Contract Law of the People's Republic of China (2007 edition)",
    norm_level="nationalLaw", enacted_date="2007-06-29", amended_date="2007-06-29",
    effective_date="2008-01-01", expected_start_article=1,
    document_number="中华人民共和国主席令第六十五号", historical_edition_of="labor_contract_law",
    official_source=OfficialSource(
        url="https://hrss.jl.gov.cn/flfg/gjflfg/201608/t20160824_2401751.html",
        body_selector="class:TRS_Editor", start_marker="第一条 为了完善劳动合同制度",
        end_marker="第九十八条 本法自2008年1月1日起施行。",
        expected_text_sha256="9830645825866b75bff449da51019183179b6cc7000cc8f415839c113c4ee171",
    ),
))


SPECS.append(CorpusSpec(
    id="civil_code_general", local_file="civil_code_general.md",
    lawrefbook_path="", china_law_path="法律/民法典",
    title_zh="中华人民共和国民法典（第一编 总则）", title_en="Civil Code of the PRC (Book I: General Provisions)",
    norm_level="nationalLaw", enacted_date="2020-05-28", amended_date="2020-05-28",
    effective_date="2021-01-01", expected_start_article=1,
    document_number="中华人民共和国主席令第四十五号",
    official_source=OfficialSource(
        url="https://www.court.gov.cn/zixun/xiangqing/233181.html", body_selector="class:txt_txt",
        start_marker="第一编 总则", start_occurrence=2,
        end_marker="第二百零四条 期间的计算方法依照本法的规定，但是法律另有规定或者当事人另有约定的", expected_text_sha256="36f2d5d4c6e4a09a2561e8a66e6798bf2d256fbf208dcd02e13e3514a52b0af5",
    ),
))


SPECS.append(CorpusSpec(
    id="civil_code_personality", local_file="civil_code_personality.md",
    lawrefbook_path="", china_law_path="法律/民法典",
    title_zh="中华人民共和国民法典（第四编 人格权）", title_en="Civil Code of the PRC (Book IV: Personality Rights)",
    norm_level="nationalLaw", enacted_date="2020-05-28", amended_date="2020-05-28",
    effective_date="2021-01-01", expected_start_article=989,
    document_number="中华人民共和国主席令第四十五号",
    official_source=OfficialSource(
        url="https://www.court.gov.cn/zixun/xiangqing/233181.html", body_selector="class:txt_txt",
        start_marker="第四编 人格权", start_occurrence=2,
        end_marker="第一千零三十九条 国家机关、承担行政职能的法定机构及其工作人员对于履行职责过程中", expected_text_sha256="8cb067fb53f231e7f8bb4a6ae2a1ba2e9f7e45e9d20504cdeb5d949082a0ef03",
    ),
))


SPECS.append(CorpusSpec(
    id="civil_code_family", local_file="civil_code_family.md",
    lawrefbook_path="", china_law_path="法律/民法典",
    title_zh="中华人民共和国民法典（第五编 婚姻家庭）", title_en="Civil Code of the PRC (Book V: Marriage and Family)",
    norm_level="nationalLaw", enacted_date="2020-05-28", amended_date="2020-05-28",
    effective_date="2021-01-01", expected_start_article=1040,
    document_number="中华人民共和国主席令第四十五号",
    official_source=OfficialSource(
        url="https://www.court.gov.cn/zixun/xiangqing/233181.html", body_selector="class:txt_txt",
        start_marker="第五编 婚姻家庭", start_occurrence=2,
        end_marker="生父母要求解除收养关系的，养父母可以要求生父母适当补偿收养期间支出的抚养费；但是", expected_text_sha256="9e04ab093b4e3d613a89781b68ad4cc25704e645d89397cfa6026d47ac17f407",
    ),
))


SPECS.append(CorpusSpec(
    id="civil_code_tort", local_file="civil_code_tort.md",
    lawrefbook_path="", china_law_path="法律/民法典",
    title_zh="中华人民共和国民法典（第七编 侵权责任）", title_en="Civil Code of the PRC (Book VII: Tort Liability)",
    norm_level="nationalLaw", enacted_date="2020-05-28", amended_date="2020-05-28",
    effective_date="2021-01-01", expected_start_article=1164,
    document_number="中华人民共和国主席令第四十五号",
    official_source=OfficialSource(
        url="https://www.court.gov.cn/zixun/xiangqing/233181.html", body_selector="class:txt_txt",
        start_marker="第七编 侵权责任", start_occurrence=2,
        end_marker="窨井等地下设施造成他人损害，管理人不能证明尽到管理职责的，应当承担侵权责任。", expected_text_sha256="5aef384632ea490a0e21436c6a274c2977fb566599029b6e31c07ebba0e74dc9",
    ),
))


SPECS.append(CorpusSpec(
    id="civil_code_supplementary", local_file="civil_code_supplementary.md",
    lawrefbook_path="", china_law_path="法律/民法典",
    title_zh="中华人民共和国民法典（附则）", title_en="Civil Code of the PRC (Supplementary Provisions)",
    norm_level="nationalLaw", enacted_date="2020-05-28", amended_date="2020-05-28",
    effective_date="2021-01-01", expected_start_article=1259,
    document_number="中华人民共和国主席令第四十五号",
    official_source=OfficialSource(
        url="https://www.court.gov.cn/zixun/xiangqing/233181.html", body_selector="class:txt_txt",
        start_marker="附则", start_occurrence=2,
        end_marker="第一千二百六十条 本法自2021年1月1日起施行。《中华人民共和国婚姻法》、《中", expected_text_sha256="eb7ee65d8879bf76fb7688414f0f7b77f110825df89bab3f45c89982d98c890a",
    ),
))


SPECS.append(CorpusSpec(
    id="insurance_law_2015_article_56", local_file="insurance_law_2015_article_56.md",
    lawrefbook_path="", china_law_path="法律/保险法",
    title_zh="中华人民共和国保险法（第五十六条节录）",
    title_en="Insurance Law of the PRC (Article 56 excerpt)",
    norm_level="nationalLaw", enacted_date="1995-06-30", amended_date="2015-04-24",
    effective_date="2015-04-24", expected_start_article=56,
    official_source=OfficialSource(
        url="https://fgk.chinatax.gov.cn/zcfgk/c100009/c5211796/content.html",
        body_selector="class:arc_cont", start_marker="第五十六条",
        end_marker="重复保险是指投保人对同一保险标的",
        expected_text_sha256="22e52d056310220ec6e98523eb4effd7c799628f3add1ea7fbb2a6290cfa9aa4",
    ),
))

SPECS.append(CorpusSpec(
    id="work_injury_regulation_article_17", local_file="work_injury_regulation_article_17.md",
    lawrefbook_path="", china_law_path="",
    title_zh="工伤保险条例（第十七条节录）",
    title_en="Regulation on Work Injury Insurance (Article 17 excerpt)",
    norm_level="adminRegulation", enacted_date="2003-04-27", amended_date="2010-12-20",
    effective_date="2011-01-01", expected_start_article=17,
    document_number="国务院令第375号（国务院令第586号修订）",
    official_source=OfficialSource(
        url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610",
        body_selector="class:conter-bottom", start_marker="第十七条",
        end_marker="用人单位未在本条第一款规定的时限内提交",
        expected_text_sha256="bdb5baf5a6aee6a86560b831b9ca1ac82a383a42d81ebe4d9de42d5ba3188d44",
    ),
))

SPECS.append(CorpusSpec(
    id="work_injury_regulation_articles_26_28", local_file="work_injury_regulation_articles_26_28.md",
    lawrefbook_path="", china_law_path="",
    title_zh="工伤保险条例（第二十六条至第二十八条节录）",
    title_en="Regulation on Work Injury Insurance (Articles 26–28 excerpt)",
    norm_level="adminRegulation", enacted_date="2003-04-27", amended_date="2010-12-20",
    effective_date="2011-01-01", expected_start_article=26,
    document_number="国务院令第375号（国务院令第586号修订）",
    official_source=OfficialSource(
        url="https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610",
        body_selector="class:conter-bottom", start_marker="第二十六条",
        end_marker="第二十八条",
        expected_text_sha256="b35f284148fa2a4dde998db0c44a4145805e22da73381095ba91992f1636c32f",
    ),
))

# Consumer fraud: official full-text editions, issue #189.
SPECS.extend([
    CorpusSpec(
        id='consumer_protection_law', local_file='consumer_protection_law.md',
        lawrefbook_path="", china_law_path="", title_zh='中华人民共和国消费者权益保护法',
        title_en='Consumer Rights Protection Law of the PRC', norm_level='nationalLaw',
        enacted_date='1993-10-31', amended_date='2013-10-25', effective_date='2014-03-15',
        expected_start_article=1, document_number='中华人民共和国主席令第七号',
        parent_law_id=None,
        official_source=OfficialSource(
            url='https://nync.ln.gov.cn/nync/index/lnsnyfzfwzx/zcfg/E881B0F5E554459297B7D07DA96041B0/index.shtml', body_selector="class:TRS_Editor",
            start_marker="第一条", end_marker='第六十三条',
            expected_text_sha256='5038038e417a6521fde53645642f96dff64285885d4c2c7a2da78fabab81f07a',
        ),
    ),
    CorpusSpec(
        id='consumer_protection_impl', local_file='consumer_protection_impl.md',
        lawrefbook_path="", china_law_path="", title_zh='中华人民共和国消费者权益保护法实施条例',
        title_en='Implementing Regulations for the Consumer Rights Protection Law of the PRC', norm_level='adminRegulation',
        enacted_date='2024-03-15', amended_date='2024-03-15', effective_date='2024-07-01',
        expected_start_article=1, document_number='中华人民共和国国务院令第778号',
        parent_law_id='consumer_protection_law',
        official_source=OfficialSource(
            url='https://www.mee.gov.cn/zcwj/gwywj/202403/t20240320_1068830.shtml', body_selector="class:TRS_Editor",
            start_marker="第一条", end_marker='第五十三条',
            expected_text_sha256='0174b36229325afcc1dde1061776ab280bc361de4243067b7639f35bffe234c7',
        ),
    ),
])
SPECS.extend([
    CorpusSpec(
        id="road_traffic_safety_law", local_file="road_traffic_safety_law.md",
        lawrefbook_path="", china_law_path="法律/道路交通安全法",
        title_zh="中华人民共和国道路交通安全法",
        title_en="Road Traffic Safety Law of the People's Republic of China",
        norm_level="nationalLaw", enacted_date="2003-10-28", amended_date="2021-04-29",
        effective_date="2021-04-29", expected_start_article=1,
        document_number="中华人民共和国主席令第八十一号（修改决定）",
        official_source=OfficialSource(
            url="https://www.sdcourt.gov.cn/jningweisfy/385991/385992/7417885/index.html",
            body_selector="id:Zoom", start_marker="第一章 总则", start_occurrence=2,
            end_marker="第一百二十四条 本法自2004年5月1日起施行。",
            expected_text_sha256="264dcb4b736b7962979a59171fd6e659870e6974981a06f0427cf9119a127ac0",
        ),
    ),
    CorpusSpec(
        id="road_traffic_safety_law_impl", local_file="road_traffic_safety_law_impl.md",
        lawrefbook_path="", china_law_path="行政法规/道路交通安全法实施条例",
        title_zh="中华人民共和国道路交通安全法实施条例",
        title_en="Implementing Regulations for the Road Traffic Safety Law of the PRC",
        norm_level="adminRegulation", enacted_date="2004-04-30", amended_date="2017-10-07",
        effective_date="2017-10-07", expected_start_article=1, parent_law_id="road_traffic_safety_law",
        document_number="中华人民共和国国务院令第六百八十七号（修改决定）",
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=75",
            body_selector="class:law-chapter", start_marker="第一章 总则",
            end_marker="第一百一十五条 本条例自2004年5月1日起施行。",
            expected_text_sha256="5b9e3d77569a1a6cbfdf2f519e717fc7e28704baaeca1568fbac8431819ae142",
        ),
    ),
])


SPECS.extend([
    CorpusSpec(
        id=retirement_appendices.CORPUS_ID,
        local_file="gradual_retirement_decision.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="全国人民代表大会常务委员会关于实施渐进式延迟法定退休年龄的决定",
        title_en="NPC Standing Committee Decision on Gradually Raising the Statutory Retirement Age",
        norm_level="nationalLaw",
        enacted_date="2024-09-13",
        amended_date="2024-09-13",
        effective_date="2025-01-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.gov.cn/yaowen/liebiao/202409/content_6974294.htm",
            body_selector="id:UCAP-CONTENT",
            start_marker="（2024年9月13日第十四届全国人民代表大会常务委员会第十一次会议通过）",
            end_marker="4．提高最低缴费年限情况表",
            mark_headings=False,
            expected_text_sha256="3e1ba33c1571470b12817518e4dc709448685e247f817627bf0058e2319f7bcb",
        ),
    ),
    CorpusSpec(
        id="flexible_retirement_interim_measures",
        local_file="flexible_retirement_interim_measures.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="实施弹性退休制度暂行办法",
        title_en="Interim Measures for Implementing Flexible Retirement",
        norm_level="normativeDocument",
        enacted_date="2024-12-31",
        amended_date="2024-12-31",
        effective_date="2025-01-01",
        expected_start_article=1,
        parent_law_id=retirement_appendices.CORPUS_ID,
        document_number="人社部发〔2024〕94号",
        official_source=OfficialSource(
            url="https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202509/t20250929_4213668.html",
            body_selector="class:trs_paper_default",
            start_marker="人社部发〔2024〕94号",
            end_marker="第十四条",
            mark_headings=False,
            expected_text_sha256="9e17647cbba97e3dee9c94b70fbb833009f29193a73a525dee7343b2c57b5989",
        ),
    ),
    CorpusSpec(
        id="women_workers_protection",
        local_file="women_workers_protection.md",
        lawrefbook_path="",
        china_law_path="",
        title_zh="女职工劳动保护特别规定",
        title_en="Special Provisions on Labor Protection of Female Employees",
        norm_level="adminRegulation",
        enacted_date="2012-04-18",
        amended_date="2012-04-28",
        effective_date="2012-04-28",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://xzfg.moj.gov.cn/front/law/detail?LawID=343",
            body_selector="class:law-chapter",
            start_marker="(2012年4月18日",
            end_marker="(二)作业场所空气中锰",
            expected_text_sha256="680a584b401d9c70f9dcb529636d85eadc16ca1f787a7699538f332e02e05518",
        ),
        document_number="中华人民共和国国务院令第619号",
    ),
])


SPECS.extend(pinned_specs(CorpusSpec))


def fetch_raw_text(lawrefbook_path: str) -> tuple[str, str]:
    encoded = urllib.parse.quote(lawrefbook_path, safe="/")
    raw_url = RAW_BASE + encoded
    try:
        req = urllib.request.Request(raw_url, headers={"User-Agent": "lean-cn-law/0.1"})
        with urllib.request.urlopen(req, timeout=30) as resp:
            data = resp.read().decode("utf-8")
        return data, raw_url
    except Exception:
        api_path = f"repos/LawRefBook/Laws/contents/{encoded}"
        blob_url = f"https://github.com/LawRefBook/Laws/blob/master/{encoded}"
        try:
            # raw.githubusercontent.com is unreachable on some networks; the REST API serves the same
            # bytes, so the canonical raw URL is still recorded as the source.
            req = urllib.request.Request(
                f"https://api.github.com/{api_path}",
                headers={"User-Agent": "lean-cn-law/0.1", "Accept": "application/vnd.github.raw"},
            )
            with urllib.request.urlopen(req, timeout=30) as resp:
                return resp.read().decode("utf-8"), raw_url
        except Exception:
            out = subprocess.check_output(
                ["gh", "api", "-H", "Accept: application/vnd.github.raw", api_path],
                timeout=30,
            )
            return out.decode("utf-8"), blob_url


def official_markdown_header(spec: CorpusSpec) -> str:
    """Canonical text before the body separator for a registered official edition."""
    if spec.official_source is None:
        raise ValueError(f"{spec.id}: no registered official source")
    return (
        f"# {spec.title_zh}\n\n"
        f"来源：{spec.official_source.url}\n\n"
        f"文号：{spec.document_number or '见官方原文'}；版本日期：{spec.amended_date}；"
        f"生效日期：{spec.effective_date}。\n\n"
    )


def entry_metadata(spec: CorpusSpec, source_url: str, **checksums) -> dict:
    entry = {
        "id": spec.id,
        "local_file": f"corpus/{spec.local_file}",
        "lawrefbook_path": spec.lawrefbook_path,
        "china_law_path": spec.china_law_path,
        "source_url": source_url,
        "title_zh": spec.title_zh,
        "title_en": spec.title_en,
        "norm_level": spec.norm_level,
        "enacted_date": spec.enacted_date,
        "amended_date": spec.amended_date,
        "effective_date": spec.effective_date,
        "expected_start_article": spec.expected_start_article,
        "parent_law_id": spec.parent_law_id,
        **checksums,
    }
    if spec.department is not None:
        entry["department"] = spec.department
    if spec.id == "income_tax_law":
        entry["schedule_source_url"] = SCHEDULE_SOURCE.url
    if spec.id == retirement_appendices.CORPUS_ID:
        entry["appendix_source_url"] = retirement_appendices.SOURCE_URL
    if spec.document_number:
        entry["document_number"] = spec.document_number
    if spec.historical_edition_of:
        entry["historical_edition_of"] = spec.historical_edition_of
    if spec.corpus_format != "single_md":
        entry["format"] = spec.corpus_format
    if spec.repealed_paragraphs:
        rows = []
        for repeal in spec.repealed_paragraphs:
            row = asdict(repeal)
            if repeal.authority_evidence is None:
                del row["authority_evidence"]
            rows.append(row)
        entry["repealed_paragraphs"] = rows
    return entry
def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", choices=[s.id for s in SPECS],
                        help="Refresh these entries, verifying SHA-256 of all other entries.")
    parser.add_argument("--official-html-dir", type=pathlib.Path,
                        help="Read <corpus-id>.html snapshots (plus income_tax_schedules.html, "
                             "retirement_appendices.html or pension_payment_schedule.html "
                             "for the respective appendices).")
    parser.add_argument("--official-pdf-text-dir", type=pathlib.Path,
                        help="Read <corpus-id>.txt from official PDFs instead of downloading and extracting them.")
    args = parser.parse_args()
    selected = args.only
    manifest_path = CORPUS_DIR / "manifest.json"
    previous = {}
    if selected:
        prior = json.loads(manifest_path.read_text(encoding="utf-8"))
        previous = {c["id"]: c for c in prior["corpora"] + prior.get("historical_editions", [])}
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    entries = []
    pending: list[tuple[pathlib.Path, bytes]] = []
    for spec in SPECS:
        if selected and spec.id not in selected:
            if spec.id not in previous:
                raise ValueError(f"Unfetched corpus entry {spec.id}: include it in --only")
            entry = previous[spec.id]
            if hashlib.sha256((ROOT / entry["local_file"]).read_bytes()).hexdigest() != entry["sha256"]:
                raise ValueError(f"Existing corpus SHA-256 mismatch: {spec.id}")
            entries.append(entry)
            continue
        if spec.official_source:
            if spec.official_source.pdf_running_lines and args.official_pdf_text_dir:
                snapshot = args.official_pdf_text_dir / f"{spec.id}.txt"
                body = extract_official_pdf_text(spec.official_source, snapshot.read_text(encoding="utf-8-sig"))
            elif args.official_html_dir and not spec.official_source.pdf_running_lines:
                snapshot = args.official_html_dir / f"{spec.id}.html"
                if not spec.official_source.expected_text_sha256:
                    raise ValueError(f"Offline source must be pinned: {spec.id}")
                body = extract_official_text(
                    spec.official_source, snapshot.read_text(encoding="utf-8-sig"),
                )
            else:
                body = fetch_official_text(spec.official_source)
            source_url = spec.official_source.url
            text = official_markdown_header(spec) + f"<!-- INFO END -->\n\n{body}"
        else:
            text, source_url = fetch_raw_text(spec.lawrefbook_path)
        if spec.id == "income_tax_law":
            if args.official_html_dir:
                snapshot = args.official_html_dir / "income_tax_schedules.html"
                appendix = extract_official_text(SCHEDULE_SOURCE, snapshot.read_text(encoding="utf-8-sig"))
            else:
                appendix = fetch_official_text(SCHEDULE_SOURCE)
            text = with_official_schedules(text, appendix)
        if spec.id == retirement_appendices.CORPUS_ID:
            appendix_html = (
                (args.official_html_dir / "retirement_appendices.html").read_text(encoding="utf-8-sig")
                if args.official_html_dir else fetch_official_html(retirement_appendices.SOURCE_URL)
            )
            text += "\n" + retirement_appendices.extract_appendices(appendix_html)
        if spec.id == pension_payment_schedule.CORPUS_ID:
            appendix_html = (
                (args.official_html_dir / "pension_payment_schedule.html").read_text(encoding="utf-8-sig")
                if args.official_html_dir else fetch_official_html(pension_payment_schedule.SOURCE_URL)
            )
            text += "\n" + pension_payment_schedule.extract_appendix(appendix_html)
        normalized = text.replace("\r\n", "\n").replace("\r", "\n")
        if not normalized.endswith("\n"):
            normalized += "\n"
        out_path = CORPUS_DIR / spec.local_file
        data = normalized.encode("utf-8")
        pending.append((out_path, data))
        sha256 = hashlib.sha256(data).hexdigest()
        entry = {
            "id": spec.id,
            "local_file": f"corpus/{spec.local_file}",
            "lawrefbook_path": spec.lawrefbook_path,
            "china_law_path": spec.china_law_path,
            "source_url": source_url,
            "title_zh": spec.title_zh,
            "title_en": spec.title_en,
            "norm_level": spec.norm_level,
            "enacted_date": spec.enacted_date,
            "amended_date": spec.amended_date,
            "effective_date": spec.effective_date,
            "expected_start_article": spec.expected_start_article,
            "parent_law_id": spec.parent_law_id,
            "sha256": sha256,
            "bytes": len(data),
            "lines": normalized.count("\n"),
        }
        if spec.id == "income_tax_law":
            entry["schedule_source_url"] = SCHEDULE_SOURCE.url
        if spec.id == retirement_appendices.CORPUS_ID:
            entry["appendix_source_url"] = retirement_appendices.SOURCE_URL
        if spec.id == pension_payment_schedule.CORPUS_ID:
            entry["appendix_source_url"] = pension_payment_schedule.SOURCE_URL
        if spec.document_number:
            entry["document_number"] = spec.document_number
        if spec.historical_edition_of:
            entry["historical_edition_of"] = spec.historical_edition_of
        if spec.corpus_format != "single_md":
            entry["format"] = spec.corpus_format
        if spec.repealed_paragraphs:
            entry["repealed_paragraphs"] = [asdict(r) for r in spec.repealed_paragraphs]
        entries.append(entry)
        print(f"Fetched {spec.local_file}: {len(normalized.splitlines())} lines, sha256={sha256[:12]}...")


def verify_pinned_entry(spec: CorpusSpec, entry: dict, verified: dict[str, bytes],
                        matches: dict[str, dict]) -> None:
    expected = entry_metadata(spec, spec.pinned_source.url)
    expected["mirror_commit"] = COMMIT
    for key, value in expected.items():
        if entry.get(key) != value:
            raise ValueError(f"{spec.id}: manifest does not match registered {key}")
    verify_article_bodies(spec, {pathlib.PurePosixPath(path).name: data for path, data in verified.items()})
    verify_mirror_files(spec, entry["files_sha256"], validate_candidate(spec, matches))


def fetch_markdown(spec: CorpusSpec, html_dir: pathlib.Path | None,
                   pdf_text_dir: pathlib.Path | None = None) -> tuple[str, str]:
    if spec.official_source:
        if pdf_text_dir and spec.official_source.pdf_running_lines:
            snapshot = pdf_text_dir / f"{spec.id}.txt"
            body = extract_official_pdf_text(spec.official_source, snapshot.read_text(encoding="utf-8-sig"))
        elif html_dir and not spec.official_source.pdf_running_lines:
            snapshot = html_dir / f"{spec.id}.html"
            if not spec.official_source.expected_text_sha256:
                raise ValueError(f"Offline source must be pinned: {spec.id}")
            body = extract_official_text(spec.official_source, snapshot.read_text(encoding="utf-8-sig"))
        else:
            body = fetch_official_text(spec.official_source)
        source_url = spec.official_source.url
        text = official_markdown_header(spec) + f"<!-- INFO END -->\n\n{body}"
    else:
        text, source_url = fetch_raw_text(spec.lawrefbook_path)
    if spec.id == "income_tax_law":
        if html_dir:
            snapshot = html_dir / "income_tax_schedules.html"
            appendix = extract_official_text(SCHEDULE_SOURCE, snapshot.read_text(encoding="utf-8-sig"))
        else:
            appendix = fetch_official_text(SCHEDULE_SOURCE)
        text = with_official_schedules(text, appendix)
    if spec.id == retirement_appendices.CORPUS_ID:
        appendix_html = (
            (html_dir / "retirement_appendices.html").read_text(encoding="utf-8-sig")
            if html_dir else fetch_official_html(retirement_appendices.SOURCE_URL)
        )
        text += "\n" + retirement_appendices.extract_appendices(appendix_html)
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    if not normalized.endswith("\n"):
        normalized += "\n"
    return normalized, source_url


def refresh_corpus(selected: set[str], mirror: pathlib.Path | None, html_dir: pathlib.Path | None,
                   pdf_text_dir: pathlib.Path | None = None) -> None:
    manifest_path = CORPUS_DIR / "manifest.json"
    old_manifest = manifest_path.read_bytes() if manifest_path.exists() else None
    prior = json.loads(old_manifest) if old_manifest is not None else {}
    previous = {}
    for entry in prior.get("corpora", []) + prior.get("historical_editions", []):
        if entry["id"] in previous:
            raise ValueError(f"Duplicate corpus ID in manifest: {entry['id']}")
        previous[entry["id"]] = entry
    owners = {}
    for entry in previous.values():
        path = entry["local_file"].casefold()
        if path in owners:
            raise ValueError(f"{entry['id']}: corpus path is also registered to {owners[path]}: {path}")
        owners[path] = entry["id"]
    entries = []
    pending: dict[pathlib.Path, bytes | dict[str, bytes]] = {}
    matches = catalog_matches() if any(spec.pinned_source for spec in SPECS) else {}
    # A targeted refresh keeps existing entries in manifest order and appends new ones.
    order = {key: i for i, key in enumerate(previous)}
    for spec in SPECS:
        previous_entry = previous.pop(spec.id, None)
        target = CORPUS_DIR / spec.local_file
        path = f"corpus/{spec.local_file}".casefold()
        if owners.get(path, spec.id) != spec.id:
            raise ValueError(f"{spec.id}: corpus path is registered to {owners[path]}: {path}")
        if spec.pinned_source and spec.id in selected and not mirror:
            raise ValueError(f"{spec.id}: --mirror is required to refresh this pinned entry")
        if (selected and spec.id not in selected) or (spec.pinned_source and not mirror):
            if previous_entry is None:
                raise ValueError(f"Unfetched corpus entry {spec.id}: include it in --only"
                                 + (" with --mirror" if spec.pinned_source else ""))
            verified = read_verified_corpus(ROOT, previous_entry)
            if spec.pinned_source:
                verify_pinned_entry(spec, previous_entry, verified, matches)
            entries.append(previous_entry)
            continue

        if spec.pinned_source:
            checksums, files = prepare_pinned_entry(mirror, spec, matches)
            entry = entry_metadata(spec, spec.pinned_source.url, **checksums)
            if target.exists() or target.is_symlink():
                if not previous_entry or previous_entry.get("local_file") != entry["local_file"]:
                    raise ValueError(f"{spec.id}: existing directory has no matching manifest entry: {target}")
                read_verified_corpus(ROOT, previous_entry)
                if previous_entry["sha256"] != entry["sha256"]:
                    pending[target] = files
            else:
                pending[target] = files
        else:
            if target.is_symlink() or (target.exists() and not target.is_file()):
                raise ValueError(f"{spec.id}: expected a regular corpus file: {target}")
            text, source_url = fetch_markdown(spec, html_dir, pdf_text_dir)
            data = text.encode("utf-8")
            entry = entry_metadata(
                spec, source_url, sha256=hashlib.sha256(data).hexdigest(),
                bytes=len(data), lines=text.count("\n"),
            )
            if not target.is_file() or target.read_bytes() != data:
                pending[target] = data
        entries.append(entry)

    # Preserve verified entries registered by other contributors in the same manifest.
    for entry in previous.values():
        read_verified_corpus(ROOT, entry)
        entries.append(entry)
    if selected:
        entries.sort(key=lambda entry: order.get(entry["id"], len(order)))
    manifest = {
        **prior,
        "schema_version": "0.1.0",
        "source_authority": "国家法律法规数据库 via LawRefBook/Laws；最高人民法院官方发布及政府转载（见各条 source_url）",
        "lexifina_alignment": "lexifina/china-law",
        "corpora": [entry for entry in entries if "historical_edition_of" not in entry],
        "historical_editions": [entry for entry in entries if "historical_edition_of" in entry],
    }
    manifest_bytes = (json.dumps(manifest, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    publish_batch(CORPUS_DIR, old_manifest, manifest_bytes, pending)
    print(f"Verified {len(entries)} corpus entries; updated {len(pending)} corpus paths.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", choices=[s.id for s in SPECS],
                        help="Refresh these entries, verifying SHA-256 of all other entries.")
    parser.add_argument("--mirror", type=pathlib.Path,
                        help=f"Local lexifina/china-law checkout at {COMMIT} for pinned entries.")
    parser.add_argument("--official-html-dir", type=pathlib.Path,
                        help="Read <corpus-id>.html snapshots (plus income_tax_schedules.html or "
                             "retirement_appendices.html for the respective appendices).")
    parser.add_argument("--official-pdf-text-dir", type=pathlib.Path,
                        help="Read <corpus-id>.txt from official PDFs instead of downloading and extracting them.")
    args = parser.parse_args()
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    lock = CORPUS_DIR / ".fetch-lock"
    try:
        lock.mkdir()
    except FileExistsError as error:
        raise ValueError(f"Corpus refresh already in progress: {lock}") from error
    try:
        refresh_corpus(set(args.only or []), args.mirror, args.official_html_dir, args.official_pdf_text_dir)
    finally:
        lock.rmdir()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
