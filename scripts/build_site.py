#!/usr/bin/env python3
"""Build synchronized bilingual (ZH / EN) HTML pages for the LEAN-CHINA-LAW online reader portal.

Site architecture (two serialized publication tracks + cross-phase project pages in ZH & EN):
  Chinese (site/):
    - site/index.html                Portal homepage (hand-authored)
    - site/public/phase-1.html       Phase-1 Public Report (hand-authored)
    - site/docs/about-lean.html      Interactive Lean 4 Primer (hand-authored)
    - site/research/phase-1.html     Phase-1 Research Report (auto-composed from docs/*.md)
    - site/research/phase-2.html     Phase-2 Research Report (published archive)
    - site/research/phase-3.html     Phase-3 Research Report (v0.3 increments from docs/*.md)
    - site/docs/{roadmap,contributing,audit-log,labor-judicial-interpretations,civil-judicial-interpretations}.html (auto-rendered from Markdown)
  English (site/en/):
    - site/en/index.html             English Portal homepage (hand-authored)
    - site/en/public/phase-1.html    English Phase-1 Public Report (hand-authored)
    - site/en/docs/about-lean.html   English Interactive Lean 4 Primer (hand-authored)
    - site/en/research/phase-1.html  English Phase-1 Research Report (auto-composed from docs/en/*.md)
    - site/en/research/phase-2.html  English Phase-2 Research Report (published archive)
    - site/en/research/phase-3.html  English Phase-3 Research Report (v0.3 increments from docs/en/*.md)
    - site/en/docs/{roadmap,contributing,audit-log,labor-judicial-interpretations,civil-judicial-interpretations}.html (auto-rendered from English Markdown)
  Plus legacy compatibility redirects for earlier URLs.
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
SITE_DIR = ROOT / "site"
EN_SITE_DIR = SITE_DIR / "en"
GITHUB_BLOB = "https://github.com/lean-cn-law/lean-cn-law/blob/main"

ZH_DOC_SPECS = [
    {
        "src": ROOT / "docs" / "civil-judicial-interpretations.md",
        "out": SITE_DIR / "docs" / "civil-judicial-interpretations.html",
        "nav": "research",
        "lang": "zh",
        "lang_switch_href": "../en/docs/civil-judicial-interpretations.html",
        "page_title": "民法典配套及相关司法解释",
        "description": "二十六件官方司法解释、版本登记与有限的 Lean 核验规则。",
    },
    {
        "src": ROOT / "docs" / "labor-judicial-interpretations.md",
        "out": SITE_DIR / "docs" / "labor-judicial-interpretations.html",
        "nav": "research",
        "lang": "zh",
        "lang_switch_href": "../en/docs/labor-judicial-interpretations.html",
        "page_title": "劳动与人事争议：司法解释增补",
        "description": "六份司法解释的官方原文、版本边界与可核验的适用条件。",
    },
    {
        "src": ROOT / "docs" / "ROADMAP.md",
        "out": SITE_DIR / "docs" / "roadmap.html",
        "nav": "roadmap",
        "lang": "zh",
        "lang_switch_href": "../en/docs/roadmap.html",
        "page_title": "中国法律体系形式化演进路线图",
        "description": "从三部民生法第一期闭环出发，走向《民法典》全编、商刑主干、历次修订全景追溯，直至立法草案事前压力测试与可信法律 AI 规范底座。",
    },
    {
        "src": ROOT / "CONTRIBUTING.md",
        "out": SITE_DIR / "docs" / "contributing.html",
        "nav": "contributing",
        "lang": "zh",
        "lang_switch_href": "../en/docs/contributing.html",
        "page_title": "参与共建与线索提交指南",
        "description": "向 LEAN-CHINA-LAW 提交疑似法条漏洞线索、法学复核意见、提名新法规或借助 AI 助手参与补充的方式。",
    },
    {
        "src": ROOT / "docs" / "audit-log.md",
        "out": SITE_DIR / "docs" / "audit-log.html",
        "nav": "research",
        "lang": "zh",
        "lang_switch_href": "../en/docs/audit-log.html",
        "page_title": "多轮独立复核与收敛记录",
        "description": "围绕法条原文忠实度、Lean 4 形式化与工程严谨性、立法技术规范开展的多轮独立核验与修订归档。",
    },
    {
        "src": ROOT / "docs" / "developer-guide.md",
        "out": SITE_DIR / "docs" / "developer-guide.html",
        "nav": "contributing",
        "lang": "zh",
        "lang_switch_href": "../en/docs/developer-guide.html",
        "page_title": "仓库架构与开发者指南",
        "description": "面向开发与形式化贡献者的目录结构、Lean 4.36.0 环境配置、一键校验流水线与新增中国法律 5 步指南。",
    },
    {
        "src": ROOT / "docs" / "maintainer-playbook.md",
        "out": SITE_DIR / "docs" / "maintainer-playbook.html",
        "nav": "contributing",
        "lang": "zh",
        "lang_switch_href": "../en/docs/maintainer-playbook.html",
        "page_title": "维护者手册",
        "description": "面向仓库维护者与 AI 协作代理的 PR 分流、独立审查与项目决策、Fork CI 核准、合并发版与自动化治理手册。",
    },
]

EN_DOC_SPECS = [
    {
        "src": ROOT / "docs" / "en" / "civil-judicial-interpretations.md",
        "out": EN_SITE_DIR / "docs" / "civil-judicial-interpretations.html",
        "nav": "research",
        "lang": "en",
        "lang_switch_href": "../../docs/civil-judicial-interpretations.html",
        "page_title": "Civil Code and Related Judicial Interpretations",
        "description": "Edition register and bounded Lean checks for twenty-six official judicial interpretations.",
    },
    {
        "src": ROOT / "docs" / "en" / "labor-judicial-interpretations.md",
        "out": EN_SITE_DIR / "docs" / "labor-judicial-interpretations.html",
        "nav": "research",
        "lang": "en",
        "lang_switch_href": "../../docs/labor-judicial-interpretations.html",
        "page_title": "Labor and Public-Institution Disputes: Additional Judicial Interpretations",
        "description": "Official sources, version boundaries and bounded formal rules for six judicial interpretations.",
    },
    {
        "src": ROOT / "docs" / "en" / "ROADMAP.md",
        "out": EN_SITE_DIR / "docs" / "roadmap.html",
        "nav": "roadmap",
        "lang": "en",
        "lang_switch_href": "../../docs/roadmap.html",
        "page_title": "Evolution Roadmap for Formalizing PRC Law",
        "description": "From the Phase-1 pilot across three everyday statutes to the full Civil Code, corporate and criminal pillars, historical amendment tracing, Legislative Pre-Flight Verification, and deterministic Legal AI.",
    },
    {
        "src": ROOT / "CONTRIBUTING_EN.md",
        "out": EN_SITE_DIR / "docs" / "contributing.html",
        "nav": "contributing",
        "lang": "en",
        "lang_switch_href": "../../docs/contributing.html",
        "page_title": "Contributing Guide & Legal Lead Submissions",
        "description": "How legal scholars, practitioners, and interested readers can submit statutory loophole leads, doctrinal reviews, new statute proposals, or contribute with an AI assistant.",
    },
    {
        "src": ROOT / "docs" / "en" / "audit-log.md",
        "out": EN_SITE_DIR / "docs" / "audit-log.html",
        "nav": "research",
        "lang": "en",
        "lang_switch_href": "../../docs/audit-log.html",
        "page_title": "Multi-Round Independent Audit & Convergence Log",
        "description": "Complete record of independent cross-audits across statutory fidelity, Lean 4 formal rigor, and legislative drafting standards.",
    },
    {
        "src": ROOT / "docs" / "en" / "developer-guide.md",
        "out": EN_SITE_DIR / "docs" / "developer-guide.html",
        "nav": "contributing",
        "lang": "en",
        "lang_switch_href": "../../docs/developer-guide.html",
        "page_title": "Repository Architecture & Developer Guide",
        "description": "Directory boundaries, pinned Lean 4.36.0 toolchain, end-to-end verification pipeline, and the 5-step recipe for formalizing new PRC statutes.",
    },
    {
        "src": ROOT / "docs" / "en" / "maintainer-playbook.md",
        "out": EN_SITE_DIR / "docs" / "maintainer-playbook.html",
        "nav": "contributing",
        "lang": "en",
        "lang_switch_href": "../../docs/maintainer-playbook.html",
        "page_title": "Maintainer Playbook",
        "description": "Standard operating playbook for repository maintainers and AI agents covering PR triage, independent review and project decisions, fork CI approval, and automated contributor governance.",
    },
]

REDIRECT_SPECS = [
    (SITE_DIR / "reports" / "phase-1.html", "../public/phase-1.html", "第一期公众报告"),
    (SITE_DIR / "docs" / "findings.html", "../research/phase-1.html#findings", "第一期研究报告：核心发现"),
    (SITE_DIR / "docs" / "amendments.html", "../research/phase-1.html#amendments", "第一期研究报告：修法与司法解释建议草案"),
    (SITE_DIR / "docs" / "legal-mapping.html", "../research/phase-1.html#mapping", "第一期研究报告：法条与形式化声明映射"),
]

BRAND_SVG = """<svg class="brand-emblem" viewBox="0 0 32 32" aria-hidden="true">
  <rect class="em-ink em-pillar-l" x="5.5" y="7" width="2.4" height="18" rx="0.5"/>
  <rect class="em-ink em-pillar-r" x="24.1" y="7" width="2.4" height="18" rx="0.5"/>
  <rect class="em-cobalt em-beam" x="6.5" y="14.8" width="19" height="2.4" rx="0.5"/>
  <rect class="em-cyan em-axis" x="15" y="4" width="2" height="24" rx="0.5"/>
  <polygon class="em-gold em-fulcrum" points="16,12.2 19.8,16 16,19.8 12.2,16"/>
</svg>
<span class="brand-morph" aria-hidden="true"><span class="bm-solid">LEAN<span class="bm-dash">-</span></span><span class="bm-accent">C</span><span class="bm-fold bm-accent">HI</span><span class="bm-accent">N</span><span class="bm-fold bm-accent">A</span><span class="bm-solid"><span class="bm-dash">-</span>LAW</span></span>"""

EPIGRAPH_CREST = """<svg class="epigraph-crest" viewBox="0 0 24 24" aria-hidden="true">
  <path d="M12 2 L14.8 9.2 L22 12 L14.8 14.8 L12 22 L9.2 14.8 L2 12 L9.2 9.2 Z" fill="none" stroke="currentColor" stroke-width="1.4"/>
  <circle cx="12" cy="12" r="2.2" fill="currentColor"/>
</svg>"""


def rewrite_href(href: str, src_path: Path, lang: str, in_research_page: bool = False) -> str:
    if href.startswith(("http://", "https://", "#", "mailto:")):
        return href
    clean = href.split("#")[0]
    frag = "#" + href.split("#", 1)[1] if "#" in href else ""

    if in_research_page:
        research_map = {
            "labor-judicial-interpretations.md": "../docs/labor-judicial-interpretations.html",
            "docs/labor-judicial-interpretations.md": "../docs/labor-judicial-interpretations.html",
            "docs/en/labor-judicial-interpretations.md": "../docs/labor-judicial-interpretations.html",
            "civil-judicial-interpretations.md": "../docs/civil-judicial-interpretations.html",
            "docs/civil-judicial-interpretations.md": "../docs/civil-judicial-interpretations.html",
            "docs/en/civil-judicial-interpretations.md": "../docs/civil-judicial-interpretations.html",
            "amendment-proposals.md": "#amendments",
            "docs/amendment-proposals.md": "#amendments",
            "docs/en/amendment-proposals.md": "#amendments",
            "findings-for-public.md": "#findings",
            "docs/findings-for-public.md": "#findings",
            "docs/en/findings-for-public.md": "#findings",
            "legal-mapping.md": "#mapping",
            "docs/legal-mapping.md": "#mapping",
            "docs/en/legal-mapping.md": "#mapping",
            "rule-pairs.md": "https://github.com/lean-cn-law/lean-cn-law/blob/main/"
                             + ("docs/en/rule-pairs.md" if lang == "en" else "docs/rule-pairs.md"),
            "audit-log.md": "../docs/audit-log.html",
            "docs/audit-log.md": "../docs/audit-log.html",
            "docs/en/audit-log.md": "../docs/audit-log.html",
            "developer-guide.md": "../docs/developer-guide.html",
            "docs/developer-guide.md": "../docs/developer-guide.html",
            "docs/en/developer-guide.md": "../docs/developer-guide.html",
            "maintainer-playbook.md": "../docs/maintainer-playbook.html",
            "docs/maintainer-playbook.md": "../docs/maintainer-playbook.html",
            "docs/en/maintainer-playbook.md": "../docs/maintainer-playbook.html",
            "ROADMAP.md": "../docs/roadmap.html",
            "docs/ROADMAP.md": "../docs/roadmap.html",
            "docs/en/ROADMAP.md": "../docs/roadmap.html",
            "CONTRIBUTING.md": "../docs/contributing.html",
            "CONTRIBUTING_EN.md": "../docs/contributing.html",
        }
        if clean in research_map:
            return research_map[clean] + (frag if not research_map[clean].startswith("#") else "")
    else:
        doc_map = {
            "labor-judicial-interpretations.md": "labor-judicial-interpretations.html",
            "docs/labor-judicial-interpretations.md": "labor-judicial-interpretations.html",
            "docs/en/labor-judicial-interpretations.md": "labor-judicial-interpretations.html",
            "civil-judicial-interpretations.md": "civil-judicial-interpretations.html",
            "docs/civil-judicial-interpretations.md": "civil-judicial-interpretations.html",
            "docs/en/civil-judicial-interpretations.md": "civil-judicial-interpretations.html",
            "amendment-proposals.md": "../research/phase-1.html#amendments",
            "docs/amendment-proposals.md": "../research/phase-1.html#amendments",
            "docs/en/amendment-proposals.md": "../research/phase-1.html#amendments",
            "findings-for-public.md": "../research/phase-1.html#findings",
            "docs/findings-for-public.md": "../research/phase-1.html#findings",
            "docs/en/findings-for-public.md": "../research/phase-1.html#findings",
            "legal-mapping.md": "../research/phase-1.html#mapping",
            "docs/legal-mapping.md": "../research/phase-1.html#mapping",
            "docs/en/legal-mapping.md": "../research/phase-1.html#mapping",
            "audit-log.md": "audit-log.html",
            "docs/audit-log.md": "audit-log.html",
            "docs/en/audit-log.md": "audit-log.html",
            "developer-guide.md": "developer-guide.html",
            "docs/developer-guide.md": "developer-guide.html",
            "docs/en/developer-guide.md": "developer-guide.html",
            "maintainer-playbook.md": "maintainer-playbook.html",
            "docs/maintainer-playbook.md": "maintainer-playbook.html",
            "docs/en/maintainer-playbook.md": "maintainer-playbook.html",
            "ROADMAP.md": "roadmap.html",
            "docs/ROADMAP.md": "roadmap.html",
            "docs/en/ROADMAP.md": "roadmap.html",
            "CONTRIBUTING.md": "contributing.html",
            "CONTRIBUTING_EN.md": "contributing.html",
        }
        if clean in doc_map:
            return doc_map[clean] + (frag if "#" not in doc_map[clean] else "")

    resolved = (src_path.parent / clean).resolve()
    if resolved in {(ROOT / "CONTRIBUTING.md").resolve(), (ROOT / "CONTRIBUTING_EN.md").resolve()}:
        return ("../docs/contributing.html" if in_research_page else "contributing.html") + frag

    # Resolve paths inside site/ relative to the output page directory
    out_dir = (EN_SITE_DIR if lang == "en" else SITE_DIR) / ("research" if in_research_page else "docs")
    try:
        resolved.relative_to(SITE_DIR)
        rel_out = Path(
            *([".."] * len(out_dir.relative_to(SITE_DIR).parts))
        ) / resolved.relative_to(SITE_DIR)
        return rel_out.as_posix() + frag
    except ValueError:
        pass

    try:
        rel = resolved.relative_to(ROOT).as_posix()
        return f"{GITHUB_BLOB}/{rel}{frag}"
    except ValueError:
        return href


def render_inline(text: str, src_path: Path, lang: str, in_research_page: bool = False) -> str:
    code_tokens: list[str] = []

    def stash_code(m: re.Match[str]) -> str:
        code_tokens.append(f"<code>{html.escape(m.group(1))}</code>")
        return f"\x00CODE{len(code_tokens) - 1}\x00"

    text = re.sub(r"`([^`]+)`", stash_code, text)
    text = text.replace("<br>", "\x00BR\x00").replace("<br/>", "\x00BR\x00")
    text = text.replace("💡 ", "").replace("✅ ", "")
    text = html.escape(text, quote=False)

    link_opens: list[str] = []

    def repl_link(m: re.Match[str]) -> str:
        label = m.group(1)
        href = rewrite_href(m.group(2), src_path, lang=lang, in_research_page=in_research_page)
        ext = ' target="_blank" rel="noopener"' if href.startswith("http") else ""
        link_opens.append(f'<a href="{html.escape(href, quote=True)}"{ext}>')
        return f"\x00AOPEN{len(link_opens) - 1}\x00{label}\x00ACLOSE\x00"

    text = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", repl_link, text)
    text = re.sub(r"\*\*((?:(?!\*\*).)+)\*\*", r"<strong>\1</strong>", text)
    text = re.sub(r"(?<!\*)\*([^*]+)\*(?!\*)", r"<em>\1</em>", text)
    text = re.sub(r"(?<![A-Za-z0-9_])_([^_\n]+)_(?![A-Za-z0-9_])", r"<em>\1</em>", text)
    for idx, tag in enumerate(link_opens):
        text = text.replace(f"\x00AOPEN{idx}\x00", tag)
    text = text.replace("\x00ACLOSE\x00", "</a>")
    text = text.replace("\x00BR\x00", "<br>")
    for idx, tok in enumerate(code_tokens):
        text = text.replace(f"\x00CODE{idx}\x00", tok)
    return text


def split_table_row(line: str) -> list[str]:
    stripped = line.strip()
    if stripped.startswith("|"):
        stripped = stripped[1:]
    if stripped.endswith("|"):
        stripped = stripped[:-1]
    return [cell.strip() for cell in stripped.split("|")]


def is_table_sep(line: str) -> bool:
    cells = split_table_row(line)
    return bool(cells) and all(re.fullmatch(r":?-{3,}:?", c) for c in cells)


def parse_alignments(sep_line: str) -> list[str]:
    aligns: list[str] = []
    for cell in split_table_row(sep_line):
        if cell.startswith(":") and cell.endswith(":"):
            aligns.append("center")
        elif cell.endswith(":"):
            aligns.append("num")
        else:
            aligns.append("")
    return aligns


def markdown_to_html(
    md: str,
    src_path: Path,
    lang: str,
    heading_shift: int = 0,
    in_research_page: bool = False,
    id_prefix: str = "sec",
) -> tuple[str, str, list[tuple[str, str]]]:
    lines = md.splitlines()
    i = 0
    h1_title = ""
    toc: list[tuple[str, str]] = []
    out: list[str] = []
    sec_idx = 0
    asset_root = "../../" if lang == "en" else "../"

    while i < len(lines):
        line = lines[i]
        stripped = line.strip()

        if not stripped or re.fullmatch(r"<!--.*?-->", stripped):
            i += 1
            continue

        if re.fullmatch(r"-{3,}", stripped):
            out.append("<hr>")
            i += 1
            continue

        if stripped.startswith("```"):
            i += 1
            code_lines: list[str] = []
            while i < len(lines) and not lines[i].strip().startswith("```"):
                code_lines.append(lines[i])
                i += 1
            if i < len(lines):
                i += 1
            out.append(f"<pre><code>{html.escape(chr(10).join(code_lines))}</code></pre>")
            continue

        hm = re.match(r"^(#{1,4})\s+(.+)$", stripped)
        if hm:
            raw_level = len(hm.group(1))
            raw_title = hm.group(2).strip()
            if raw_level == 1 and not h1_title:
                h1_title = raw_title
                i += 1
                continue
            level = min(4, raw_level + heading_shift)
            rendered = render_inline(raw_title, src_path, lang=lang, in_research_page=in_research_page)
            if level == 2:
                sec_idx += 1
                sec_id = f"{id_prefix}-{sec_idx}"
                plain = html.unescape(re.sub(r"<[^>]+>", "", rendered))
                toc.append((sec_id, plain))
                out.append(f'<h2 id="{sec_id}">{rendered}</h2>')
            else:
                out.append(f"<h{level}>{rendered}</h{level}>")
            i += 1
            continue

        if stripped.startswith(">"):
            bq_lines: list[str] = []
            while i < len(lines) and lines[i].strip().startswith(">"):
                bq_lines.append(lines[i].strip()[1:].lstrip())
                i += 1
            paras: list[str] = []
            buf: list[str] = []
            for bl in bq_lines:
                if not bl:
                    if buf:
                        paras.append(
                            "<br>".join(render_inline(x, src_path, lang, in_research_page) for x in buf)
                        )
                        buf = []
                else:
                    buf.append(bl)
            if buf:
                paras.append("<br>".join(render_inline(x, src_path, lang, in_research_page) for x in buf))
            inner = "".join(f"<p>{p}</p>" for p in paras)
            out.append(f"<blockquote>{inner}</blockquote>")
            continue

        if "|" in stripped and i + 1 < len(lines) and is_table_sep(lines[i + 1]):
            headers = split_table_row(line)
            aligns = parse_alignments(lines[i + 1])
            i += 2
            rows: list[list[str]] = []
            while i < len(lines) and lines[i].strip().startswith("|"):
                rows.append(split_table_row(lines[i]))
                i += 1
            thead = "".join(
                f'<th{f" class=\"{aligns[idx]}\"" if idx < len(aligns) and aligns[idx] == "num" else ""}>'
                f"{render_inline(cell, src_path, lang, in_research_page)}</th>"
                for idx, cell in enumerate(headers)
            )
            tbody_rows: list[str] = []
            for row in rows:
                tds = "".join(
                    f'<td{f" class=\"{aligns[idx]}\"" if idx < len(aligns) and aligns[idx] == "num" else ""}>'
                    f"{render_inline(cell, src_path, lang, in_research_page)}</td>"
                    for idx, cell in enumerate(row)
                )
                tbody_rows.append(f"<tr>{tds}</tr>")
            out.append(
                '<div class="table-scroll"><table>'
                f"<thead><tr>{thead}</tr></thead>"
                f'<tbody>{"".join(tbody_rows)}</tbody>'
                "</table></div>"
            )
            continue

        if re.match(r"^(\s*)([-*]|\d+\.)\s+", line):
            list_html, i = parse_list(lines, i, src_path, lang, in_research_page)
            out.append(list_html)
            continue

        img_m = re.fullmatch(r"!\[([^\]]*)\]\(([^)]+)\)", stripped)
        if img_m:
            alt = img_m.group(1)
            raw_src = img_m.group(2).strip()
            resolved = (src_path.parent / raw_src).resolve()
            try:
                rel_site = resolved.relative_to(SITE_DIR).as_posix()
                web_src = asset_root + rel_site
            except ValueError:
                web_src = raw_src
            if web_src.lower().endswith((".jpg", ".jpeg", ".png", ".webp")):
                out.append(
                    '<div class="editorial-plate">'
                    f'<img src="{html.escape(web_src, quote=True)}" alt="{html.escape(alt, quote=True)}" loading="lazy">'
                    "</div>"
                )
            else:
                cap = f'<figcaption class="figure-caption">{html.escape(alt)}</figcaption>' if alt else ""
                out.append(
                    '<figure class="figure-block">'
                    f'<img src="{html.escape(web_src, quote=True)}" alt="{html.escape(alt, quote=True)}">'
                    f"{cap}</figure>"
                )
            i += 1
            continue

        para_lines: list[str] = []
        while i < len(lines):
            cur = lines[i]
            s = cur.strip()
            if (
                not s
                or re.fullmatch(r"<!--.*?-->", s)
                or re.fullmatch(r"-{3,}", s)
                or re.fullmatch(r"!\[([^\]]*)\]\(([^)]+)\)", s)
                or s.startswith(("```", "#", ">"))
                or re.match(r"^(\s*)([-*]|\d+\.)\s+", cur)
                or ("|" in s and i + 1 < len(lines) and is_table_sep(lines[i + 1]))
            ):
                break
            para_lines.append(s)
            i += 1
        joined = "<br>".join(render_inline(x, src_path, lang, in_research_page) for x in para_lines)
        out.append(f"<p>{joined}</p>")

    return h1_title, "\n".join(out), toc


def parse_list(
    lines: list[str], start: int, src_path: Path, lang: str, in_research_page: bool = False
) -> tuple[str, int]:
    first_m = re.match(r"^(\s*)([-*]|\d+\.)\s+(.*)$", lines[start])
    assert first_m is not None
    base_indent = len(first_m.group(1))
    ordered = first_m.group(2).endswith(".")
    tag = "ol" if ordered else "ul"
    items: list[str] = []
    i = start

    while i < len(lines):
        line = lines[i]
        if not line.strip():
            break
        m = re.match(r"^(\s*)([-*]|\d+\.)\s+(.*)$", line)
        if not m or len(m.group(1)) < base_indent:
            break
        if len(m.group(1)) > base_indent:
            sub_html, i = parse_list(lines, i, src_path, lang, in_research_page)
            if items:
                items[-1] = items[-1][:-5] + sub_html + "</li>"
            continue
        if m.group(2).endswith(".") != ordered:
            break

        item_text = m.group(3).strip()
        if item_text.startswith(("[x] ", "[X] ")):
            item_text = ("Completed: " if lang == "en" else "已完成：") + item_text[4:]
        elif item_text.startswith("[ ] "):
            item_text = ("Planned: " if lang == "en" else "规划中：") + item_text[4:]

        parts = [render_inline(item_text, src_path, lang, in_research_page)]
        i += 1

        while i < len(lines):
            nxt = lines[i]
            if not nxt.strip():
                j = i + 1
                while j < len(lines) and not lines[j].strip():
                    j += 1
                if j < len(lines) and (len(lines[j]) - len(lines[j].lstrip())) > base_indent:
                    i += 1
                    continue
                break
            nxt_indent = len(nxt) - len(nxt.lstrip())
            if nxt_indent <= base_indent:
                break
            if re.match(r"^(\s*)([-*]|\d+\.)\s+", nxt):
                sub_html, i = parse_list(lines, i, src_path, lang, in_research_page)
                parts.append(sub_html)
            elif nxt.strip().startswith(">"):
                q_text = nxt.strip()[1:].lstrip()
                parts.append(
                    f"<blockquote><p>{render_inline(q_text, src_path, lang, in_research_page)}</p></blockquote>"
                )
                i += 1
            else:
                parts.append("<br>" + render_inline(nxt.strip(), src_path, lang, in_research_page))
                i += 1

        items.append("<li>" + "".join(parts) + "</li>")

    return f"<{tag}>" + "".join(items) + f"</{tag}>", i


def render_shell(
    *,
    lang: str,
    title: str,
    description: str,
    canonical_rel: str,
    nav_active: str,
    lang_switch_href: str,
    h1: str,
    lead_html: str,
    meta_items: list[str],
    toc: list[tuple[str, str]],
    body_html: str,
    author_meta: str | None = None,
) -> str:
    is_en = lang == "en"
    asset_root = "../../" if is_en else "../"
    html_lang = "en" if is_en else "zh-CN"
    author_meta = author_meta or ("Yin-Kai Yu (余荫铠)" if is_en else "余荫铠 (Yin-Kai Yu)")

    def nav_attr(key: str) -> str:
        return ' aria-current="page"' if nav_active == key else ""

    toc_items = "\n".join(
        f'          <li><a href="#{sec_id}">{html.escape(label)}</a></li>'
        for sec_id, label in toc
    )
    meta_html = (
        '\n        <div class="article-meta-line">'
        + "".join(f"<span>{item}</span>" for item in meta_items)
        + "</div>"
        if meta_items
        else ""
    )

    if is_en:
        nav_labels = ("Portal", "About Lean", "Public Reports", "Research Reports", "Roadmap", "Contribute")
        lang_btn = f'<a class="lang-switch" href="{html.escape(lang_switch_href, quote=True)}" aria-label="切换中文">中文</a>'
        theme_label = "Pneuma"
        theme_aria = "Toggle reading theme"
        back_label = "← Back to Portal"
        toc_heading = "Contents"
        footer_note = (
            "<p><strong>Contributors</strong>: Co-built equally by the open-source community, with sincere thanks to every contributor.</p>\n"
            f'        <div class="footer-contributors" data-contributors-root="{asset_root}" aria-label="Contributors">\n'
            '          <a class="contributor-all" href="https://github.com/lean-cn-law/lean-cn-law/graphs/contributors" target="_blank" rel="noopener">All contributors →</a>\n'
            "        </div>\n"
            "        <p>Published for legislative research and public discussion; not formal legal advice.</p>"
        )
        epigraph_default = "As water flows, so justice holds its balance."
        epigraph_title = "Cycle epigraph and tribute"
        footer_links = (
            '<a href="../index.html">Portal</a>'
            '<a href="../public/index.html">Public Reports</a>'
            '<a href="../research/index.html">Research Reports</a>'
            '<a href="https://github.com/lean-cn-law/lean-cn-law" target="_blank" rel="noopener">GitHub Repository</a>'
        )
        brand_aria = "Back to LEAN-CHINA-LAW Portal"
    else:
        nav_labels = ("门户", "认识 Lean", "公众报告", "研究报告", "演进路线", "参与共建")
        lang_btn = f'<a class="lang-switch" href="{html.escape(lang_switch_href, quote=True)}" aria-label="Switch to English">EN</a>'
        theme_label = "芒"
        theme_aria = "切换阅读主题"
        back_label = "← 返回门户首页"
        toc_heading = "目录"
        footer_note = (
            "<p><strong>共建贡献者</strong>：本项目由开源社区平等共建，衷心感谢每一位参与者的支持与贡献。</p>\n"
            f'        <div class="footer-contributors" data-contributors-root="{asset_root}" aria-label="共建贡献者">\n'
            '          <a class="contributor-all" href="https://github.com/lean-cn-law/lean-cn-law/graphs/contributors" target="_blank" rel="noopener">全部贡献者 →</a>\n'
            "        </div>\n"
            "        <p>内容用于立法技术研究与公共讨论，不构成个案法律意见。</p>"
        )
        epigraph_default = "水之流转，法之衡平。"
        epigraph_title = "点击切换题记与彩蛋"
        footer_links = (
            '<a href="../index.html">门户首页</a>'
            '<a href="../public/index.html">公众报告</a>'
            '<a href="../research/index.html">研究报告</a>'
            '<a href="https://github.com/lean-cn-law/lean-cn-law" target="_blank" rel="noopener">GitHub 仓库</a>'
        )
        brand_aria = "返回 LEAN-CHINA-LAW 门户首页"

    return f"""<!DOCTYPE html>
<html lang="{html_lang}">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{html.escape(title)} — LEAN-CHINA-LAW</title>
  <meta name="author" content="{html.escape(author_meta, quote=True)}">
  <meta name="description" content="{html.escape(description, quote=True)}">
  <link rel="canonical" href="https://lean-cn-law.github.io/{canonical_rel}">
  <link rel="icon" href="{asset_root}assets/favicon.svg" type="image/svg+xml">
  <link rel="preconnect" href="https://fonts.googleapis.com">
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
  <link href="https://fonts.googleapis.com/css2?family=Cormorant+Garamond:wght@500;600;700&family=Noto+Serif+SC:wght@400;500;600;700&display=swap" rel="stylesheet">
  <link rel="stylesheet" href="{asset_root}assets/style.css?v=20261210a">
</head>
<body>
  <div class="progress-bar" id="progressBar"></div>

  <header class="site-header">
    <div class="header-inner">
      <a class="brand-link" href="../index.html" aria-label="{brand_aria}">
        {BRAND_SVG}
      </a>
      <nav class="header-nav" aria-label="Main navigation">
        <a href="../index.html">{nav_labels[0]}</a>
        <a href="../docs/about-lean.html"{nav_attr('lean')}>{nav_labels[1]}</a>
        <a href="../public/index.html"{nav_attr('public')}>{nav_labels[2]}</a>
        <a href="../research/index.html"{nav_attr('research')}>{nav_labels[3]}</a>
        <a href="../docs/roadmap.html"{nav_attr('roadmap')}>{nav_labels[4]}</a>
        <a href="../docs/contributing.html"{nav_attr('contributing')}>{nav_labels[5]}</a>
        {lang_btn}
        <button class="theme-toggle" id="themeToggle" type="button" aria-label="{theme_aria}">
          <span class="arkhe-dot"></span>
          <span class="arkhe-label">{theme_label}</span>
        </button>
      </nav>
    </div>
  </header>

  <main class="article-shell">
    <aside class="article-toc" aria-label="{toc_heading}">
      <a class="toc-back" href="../index.html">{back_label}</a>
      <div class="toc-heading">{toc_heading}</div>
      <ul class="toc-list">
{toc_items}
      </ul>
    </aside>

    <article class="article-body">
      <header class="article-header">
        <h1>{html.escape(h1)}</h1>
        {lead_html}{meta_html}
      </header>
      {body_html}
    </article>
  </main>

  <footer class="site-footer">
    <div class="footer-inner">
      <div>
        {footer_note}
        <button class="epigraph-trigger" id="epigraphTrigger" data-root="{asset_root}" type="button" title="{epigraph_title}">
          {EPIGRAPH_CREST}
          <span class="epigraph-text">{epigraph_default}</span>
        </button>
      </div>
      <div class="footer-links">
        {footer_links}
      </div>
    </div>
  </footer>

  <script src="{asset_root}assets/app.js?v=20261210a"></script>
</body>
</html>
"""


def strip_leading_blockquotes(md: str) -> str:
    lines = md.splitlines()
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if not s or s.startswith("# ") or s.startswith(">") or re.fullmatch(r"-{3,}", s):
            i += 1
        else:
            break
    return "\n".join(lines[i:])


def strip_trailing_next_step(md: str) -> str:
    return re.sub(r"\r?\n---\s*\r?\n\*\*(?:下一步阅读|Next Step|Next Reading|Further Reading)\*\*.*$", "", md, flags=re.S)


def split_by_phase(md: str, marker: str = "<!-- phase:v0.2 -->") -> tuple[str, str]:
    """Split a Markdown document into Phase-1 and v0.2-incremental sections at `marker`."""
    if marker not in md:
        return md.strip(), ""
    p1, p2 = md.split(marker, 1)
    p1 = re.sub(r"(?:\r?\n---\s*)+$", "", p1).strip()
    p2 = re.sub(r"^(?:\s*---\r?\n)+", "", p2).strip()
    return p1, p2


def strip_leading_section_number(md: str) -> str:
    """Strip standalone Markdown section numbers (e.g. '四、' or 'IV. ') from top-level '## ' headings for embedded rendering."""
    return re.sub(r"^##\s+(?:[一二三四五六七八九十]+、|[IVX]+\.\s+)", "## ", md, flags=re.M)


def split_findings_two_parts(md: str) -> tuple[str, str]:
    """Split findings-for-public.md at its second top-level '## ' heading."""
    matches = list(re.finditer(r"^## .+$", md, flags=re.M))
    assert len(matches) >= 2, "Expected at least two '##' headings in findings document"
    part1 = md[matches[0].end() : matches[1].start()].strip()
    part2 = md[matches[1].end() :].strip()
    return part1, part2


def render_phase1_research_zh() -> str:
    findings_src = ROOT / "docs" / "findings-for-public.md"
    amendments_src = ROOT / "docs" / "amendment-proposals.md"
    mapping_src = ROOT / "docs" / "legal-mapping.md"

    findings_md, _ = split_by_phase(strip_leading_blockquotes(findings_src.read_text(encoding="utf-8")))
    findings_md = strip_trailing_next_step(findings_md)
    amendments_md, _ = split_by_phase(strip_leading_blockquotes(amendments_src.read_text(encoding="utf-8")))
    mapping_md, _ = split_by_phase(strip_leading_blockquotes(mapping_src.read_text(encoding="utf-8")))

    part1_md, part2_md = split_findings_two_parts(findings_md)
    _, html_skeleton, _ = markdown_to_html(part1_md, findings_src, "zh", heading_shift=1, in_research_page=True, id_prefix="sk")
    _, html_findings, _ = markdown_to_html(part2_md, findings_src, "zh", heading_shift=0, in_research_page=True, id_prefix="fd")
    _, html_amendments, _ = markdown_to_html(amendments_md, amendments_src, "zh", heading_shift=1, in_research_page=True, id_prefix="am")
    _, html_mapping, _ = markdown_to_html(mapping_md, mapping_src, "zh", heading_shift=1, in_research_page=True, id_prefix="mp")
    html_findings = re.sub(r"^\s*<hr>\s*", "", html_findings)

    toc = [
        ("skeleton", "一、语料覆盖与结构静态核验"),
        ("findings", "二、十一项经 Lean 4 证明的核心发现"),
        ("amendments", "三、修法与司法解释建议草案对照表"),
        ("mapping", "四、法条与 Lean 4 形式化声明映射"),
        ("audit", "五、公理审计与四轮独立复核"),
        ("significance", "六、范式意义、规模潜力与长远影响"),
    ]

    body_html = f"""
      <section id="skeleton">
        <h2>一、语料覆盖与结构静态核验</h2>
        {html_skeleton}
      </section>

      <section id="findings">
        <h2>二、十一项经 Lean 4 证明的核心发现与法学甄别</h2>
        {html_findings}
      </section>

      <section id="amendments">
        <h2>三、修法与司法解释建议草案对照表</h2>
        <div class="editorial-note">
          <p><strong>研究草案声明：</strong>以下条文草案均系面向立法与司法研究机关的学术与立法技术建议稿，不具有现行法律效力。对具备明确算术公式或序结构的缺陷，均已在 Lean 4 中完成形式化重写与全称无漏洞补丁证明；对涉及价值权衡与体系衔接的条款，并列呈现不同政策选项及其财政与分配影响。</p>
        </div>
        {html_amendments}
      </section>

      <section id="mapping">
        <h2>四、法条与 Lean 4 形式化声明双向映射</h2>
        {html_mapping}
      </section>

      <section id="audit">
        <h2>五、纯内核公理审计与四轮独立复核</h2>
        <p>
          本研究报告对应的全部 <strong>91 条公开定理</strong>均在纯 <strong>Lean 4.36.0</strong>（无外部数学库依赖）下完成编译与类型检查，17 个形式化源码文件实现零 <code>sorry</code>、零 <code>admit</code>、零自定义 <code>axiom</code>；经 <code>CnLaw/AxiomAudit.lean</code> 全量审计，所有定理的公理依赖严格限定于标准逻辑公理集合 <code>{{propext, Classical.choice, Quot.sound}}</code>。全部 6 份官方语料在校验流水线中执行 SHA-256 指纹核对，所有货币计算采用整数“分”表达，继承份额采用正分母有理数表达，消除浮点舍入误差。
        </p>
        <p>
          发布前，项目围绕法条原文忠实度、形式化与软件工程严谨性、全国人大《立法技术规范》与公共可读性三个独立维度开展了四轮交叉核验与闭环修订，并在多方视角达成一致收敛。完整的修订明细与各轮审查意见见<a href="../docs/audit-log.html">《多轮独立复核与收敛记录》</a>；面向更广泛公众的通俗图文版请参阅<a href="../public/phase-1.html">《第一期公众报告》</a>。
        </p>
      </section>

      <section id="significance">
        <h2>六、范式意义、规模潜力与长远影响</h2>
        <p>
          第一期针对三部民生法领域的 284 条试点，其意义远不止于检出若干具体漏洞，而在于验证了一条可复制、可扩展的<strong>成文法形式化验证新范式</strong>，在立法科学化、司法统一适用与可信法律人工智能三个层面均具有深远潜力：
        </p>
        <ol>
          <li><strong>推动立法技术从“事后司法补救”迈向“事前形式化预检”</strong>：在传统立法流程中，条文阈值耦合、规则盲区或跨法冲突往往要在施行数年、酿成大批争议乃至形成南北裁判口径分裂后，才由最高人民法院司法解释或全国人大修法予以事后修补。本项目验证的“原文解析—算式与序结构建模—定理证明—草案补丁单调性复验”闭环，使立法草案在审议与征求意见阶段即可接受确定性压力测试（Legislative CI/CD），从源头提升立法的精密性与体系一致性。</li>
          <li><strong>面向全中国法律体系的规模化基础设施潜力</strong>：底层内核已按我国《立法法》完整建模规范位阶（<code>NormLevel</code>）、严格遵循《立法技术规范》的“条—款—项”隶属结构，并通过开放纹理标记（<code>OpenTextureTag</code>）清晰划定机器验证与法官自由裁量的宪法性边界；同时双格式解析引擎兼容主流中文法律开源语料与按条拆分的 Git 历史仓。该套基础设施可直接平滑扩展至《民法典》全部 7 编 1,260 条、《公司法》《企业破产法》《社会保险法》与《刑法》总则，并在后续阶段实现跨法典冲突扫描与历史修正案精准溯源（详见<a href="../docs/roadmap.html">演进路线图</a>）。</li>
          <li><strong>构建高可信法律人工智能的确定性规范底座</strong>：大语言模型具备强大的自然语言理解与检索能力，但在精密税率计算、继承顺位递归、多重优先权竞合等零容错任务中存在难以根除的概率性幻觉。将国家现行成文法沉淀为纯内核验证的 Lean 4 形式化底座，可为未来的智能法律咨询、企业合规引擎与智慧法院辅助裁判提供可审计、可证明、零幻觉的确定性推理核，产生广泛的产业与社会溢出效应。</li>
          <li><strong>开源公共产品与国际计算法学影响</strong>：本项目以完全开放的方式同时向立法研究机关、司法实务界、高校法学院及全球计算法学社区开放权威语料校验链、形式化证明代码与双轨报告体系，填补了中国现行法律体系在交互式定理证明器（Lean 4）形式化核验领域的空白，也为法学与计算机科学的深度交叉研究提供了可持续共建的公共基准。</li>
        </ol>
      </section>
    """

    lead_html = (
        '<p class="article-lead">本报告为 LEAN-CHINA-LAW 第一期完整研究成果，面向法学研究者、立法与司法实务工作者及财税人力专业人士。作为构建覆盖中国完整法律体系形式化验证基础设施的奠基性实践，全文基于国家法律法规数据库现行逐字文本（6 部法规与司法解释、284 条、410 款、199 项），系统呈现全量条文结构核验、11 项经 Lean 4.36.0 严格证明的重点发现、逐条修法与司法解释建议草案对照、政策权衡分析、全量法条声明映射，以及成文法事前形式化预检的范式意义与长远前景。</p>'
        '<p class="article-lead">如希望以更直观易懂的方式配合生活算例与插画阅读核心结论，请转至<a href="../public/phase-1.html">第一期公众报告 →</a>。</p>'
    )

    return render_shell(
        lang="zh",
        title="第一期研究报告：三部民生法律及配套规范的形式化验证与立法建议",
        description="LEAN-CHINA-LAW 第一期完整研究报告：覆盖《劳动合同法》《个人所得税法》《民法典》继承编及配套规定共 284 条的结构核验、11 项 Lean 4 定理证明、修法草案对照与法条映射索引。",
        canonical_rel="research/phase-1.html",
        nav_active="research",
        lang_switch_href="../en/research/phase-1.html",
        h1="第一期研究报告：劳动合同法、个人所得税法与民法典继承编的形式化验证与立法建议",
        lead_html=lead_html,
        meta_items=[
            "作者：余荫铠（Yin-Kai Yu）",
            "研究报告系列 第一期（v0.1）",
            "2026年12月",
            "6 部文本 / 284 条 / 90 处互引 / 91 条定理（零 sorry）",
        ],
        toc=toc,
        body_html=body_html,
    )


def render_phase1_research_en() -> str:
    findings_src = ROOT / "docs" / "en" / "findings-for-public.md"
    amendments_src = ROOT / "docs" / "en" / "amendment-proposals.md"
    mapping_src = ROOT / "docs" / "en" / "legal-mapping.md"

    findings_md, _ = split_by_phase(strip_leading_blockquotes(findings_src.read_text(encoding="utf-8")))
    findings_md = strip_trailing_next_step(findings_md)
    amendments_md, _ = split_by_phase(strip_leading_blockquotes(amendments_src.read_text(encoding="utf-8")))
    mapping_md, _ = split_by_phase(strip_leading_blockquotes(mapping_src.read_text(encoding="utf-8")))

    part1_md, part2_md = split_findings_two_parts(findings_md)
    _, html_skeleton, _ = markdown_to_html(part1_md, findings_src, "en", heading_shift=1, in_research_page=True, id_prefix="sk")
    _, html_findings, _ = markdown_to_html(part2_md, findings_src, "en", heading_shift=0, in_research_page=True, id_prefix="fd")
    _, html_amendments, _ = markdown_to_html(amendments_md, amendments_src, "en", heading_shift=1, in_research_page=True, id_prefix="am")
    _, html_mapping, _ = markdown_to_html(mapping_md, mapping_src, "en", heading_shift=1, in_research_page=True, id_prefix="mp")
    html_findings = re.sub(r"^\s*<hr>\s*", "", html_findings)

    toc = [
        ("skeleton", "I. Corpus Coverage & Structural Audit"),
        ("findings", "II. Eleven Formally Proved Findings"),
        ("amendments", "III. Legislative Amendment Proposals"),
        ("mapping", "IV. Statute-to-Theorem Mapping Index"),
        ("audit", "V. Kernel Axiom Audit & Independent Reviews"),
        ("significance", "VI. Paradigm Significance & Long-Term Impact"),
    ]

    body_html = f"""
      <section id="skeleton">
        <h2>I. Corpus Coverage &amp; Structural Static Audit</h2>
        {html_skeleton}
      </section>

      <section id="findings">
        <h2>II. Eleven Formally Proved Findings &amp; Legal Taxonomy</h2>
        {html_findings}
      </section>

      <section id="amendments">
        <h2>III. Legislative &amp; Judicial Amendment Proposals</h2>
        <div class="editorial-note">
          <p><strong>Academic Draft Notice:</strong> All proposed statutory and judicial wording below represents scholarly legislative-drafting proposals and carries no binding legal force. Every arithmetic formula or ordering defect is paired with a universally quantified Lean 4 patch proof eliminating the discontinuity or deadlock; where value judgments and fiscal redistribution are involved, competing legislative options are compared side by side.</p>
        </div>
        {html_amendments}
      </section>

      <section id="mapping">
        <h2>IV. Bidirectional Statute-to-Theorem Mapping Index</h2>
        {html_mapping}
      </section>

      <section id="audit">
        <h2>V. Pure Kernel Axiom Audit &amp; Four-Round Independent Reviews</h2>
        <p>
          All <strong>91 public theorems</strong> underlying this report compile cleanly under pure <strong>Lean 4.36.0</strong> with zero external library dependencies, zero <code>sorry</code>, zero <code>admit</code>, and zero custom <code>axiom</code> declarations across all 17 Lean modules. Verified via <code>CnLaw/AxiomAudit.lean</code>, axiom dependencies are strictly bounded to the standard logical axioms <code>{{propext, Classical.choice, Quot.sound}}</code>. Every statutory corpus file is verified against SHA-256 digests prior to every build; all currency arithmetic uses exact integer cents (fen) and all inheritance shares use exact positive-denominator rationals, eliminating floating-point rounding artifacts.
        </p>
        <p>
          Prior to public release, four independent review rounds converged across three perspectives—statutory text fidelity, formal and software engineering rigor, and PRC legislative drafting standards. See the complete <a href="../docs/audit-log.html">Multi-Round Audit &amp; Convergence Log</a>, or read the illustrated <a href="../public/phase-1.html">Phase-1 Public Report</a>.
        </p>
      </section>

      <section id="significance">
        <h2>VI. Paradigm Significance, Scalability &amp; Long-Term Impact</h2>
        <p>
          Beyond uncovering specific statutory cliffs and deadlocks across 284 articles, this Phase-1 pilot establishes a replicable, scalable paradigm for <strong>machine-verified statutory jurisprudence</strong> with far-reaching impact across legislation, judicial coherence, and trustworthy legal AI:
        </p>
        <ol>
          <li><strong>Shifting from Post-Hoc Judicial Patching to Pre-Enactment Formal Verification</strong>: Under traditional workflows, threshold couplings, textual blind spots, and cross-statute ambiguities surface only after years of litigation and regional divergence. Our end-to-end pipeline—verbatim corpus parsing, executable arithmetic and order modeling, theorem proving, and universal patch verification—enables <em>Legislative Pre-Flight Verification</em> (Legislative CI/CD) before bills and regulations take effect.</li>
          <li><strong>Scalable Infrastructure for the Entire PRC Legal System</strong>: The kernel encodes China's statutory hierarchy under the Legislation Law (<code>NormLevel</code>), models exact Article–Paragraph–Item hierarchies, explicitly preserves judicial discretion via <code>OpenTextureTag</code>, and natively supports both single-file and per-article historical Git corpora. The architecture scales seamlessly to all seven books of the Civil Code (1,260 articles), the Company Law, Enterprise Bankruptcy Law, and General Part of the Criminal Law (see the <a href="../docs/roadmap.html">Evolution Roadmap</a>).</li>
          <li><strong>Deterministic Foundation for Zero-Hallucination Legal AI</strong>: Large language models excel at reading facts and retrieving context, yet remain prone to probabilistic errors on zero-tolerance statutory calculations, recursive subrogation trees, and priority competitions. Grounding future legal AI assistants and compliance engines in a pure, kernel-checked Lean 4 statutory layer combines natural-language fluency with mathematically provable reliability.</li>
          <li><strong>Open Public Infrastructure for Computational Law</strong>: Released openly under Apache 2.0 (with public-domain official statutory texts), this repository fills the formal-verification gap for PRC statutory law and offers an auditable international benchmark for lawmakers, courts, legal scholars, and formal-methods researchers alike.</li>
        </ol>
      </section>
    """

    lead_html = (
        '<p class="article-lead">This report presents the complete Phase-1 research output of LEAN-CHINA-LAW for legal scholars, legislative drafters, judges, lawyers, and tax/HR professionals. Built directly on verbatim official texts from China\'s National Laws and Regulations Database (6 texts, 284 articles, 410 paragraphs, 199 items), it brings together structural static auditing, 11 findings proved in Lean 4.36.0, side-by-side legislative amendment proposals with policy trade-offs, full article-to-theorem mapping, and the broader paradigm of pre-enactment formal verification.</p>'
        '<p class="article-lead">For an illustrated, example-driven narrative tailored to general readers, see the <a href="../public/phase-1.html">Phase-1 Public Report →</a>.</p>'
    )

    return render_shell(
        lang="en",
        title="Phase-1 Research Report: Formal Verification and Legislative Proposals for Three Everyday PRC Statutes",
        description="Complete Phase-1 research report of LEAN-CHINA-LAW covering 284 articles across PRC Labor Contract Law, Individual Income Tax Law, and Civil Code Book VI (Succession), with 91 Lean 4 theorems and verified amendment drafts.",
        canonical_rel="en/research/phase-1.html",
        nav_active="research",
        lang_switch_href="../../research/phase-1.html",
        h1="Phase-1 Research Report: Formal Verification and Legislative Proposals for the Labor Contract Law, Individual Income Tax Law, and Civil Code (Succession)",
        lead_html=lead_html,
        meta_items=[
            "Author: Yin-Kai Yu (余荫铠)",
            "Research Reports Series — Phase 1 (v0.1)",
            "December 2026",
            "6 Texts / 284 Articles / 90 Refs / 91 Theorems (0 sorry)",
        ],
        toc=toc,
        body_html=body_html,
    )


PHASE1_CORPORA = 6
PHASE1_ARTICLES = 284
PHASE1_REFS = 90
PHASE1_THEOREMS = 91


def compute_repo_metrics() -> dict[str, int]:
    """Compute live repository coverage and theorem statistics from single-source files."""
    audit_json = json.loads((ROOT / "reports" / "skeleton_audit.json").read_text(encoding="utf-8"))
    totals = audit_json.get("totals", {})

    total_corpora = int(totals.get("corpora_count", 0))
    total_articles = int(totals.get("articles", 0))
    total_unnumbered = int(totals.get("unnumbered_sections", 0))
    live_refs = int(totals.get("in_scope_resolved_refs", totals.get("resolved_refs", 0)))
    historical_refs = int(totals.get("located_historical_refs", 0))
    external_refs = int(totals.get("external_refs", 0))

    audit_text = (ROOT / "CnLaw" / "AxiomAudit.lean").read_text(encoding="utf-8")
    audited_decls = re.findall(r"^\s*#print\s+axioms\s+(\S+)", audit_text, flags=re.MULTILINE)
    total_theorems = len(audited_decls)
    bankruptcy_semantic = sum(1 for d in audited_decls if d.startswith("CnLaw.Semantics.Bankruptcy."))
    bankruptcy_stems = ("enterprise_bankruptcy_law", "bankruptcy_interp2", "bankruptcy_pending_cases")
    bankruptcy_structure = sum(
        f"CnLaw.Generated.{stem}_{suffix}" in audited_decls
        for stem in bankruptcy_stems for suffix in ("numbering_ok", "increasing_ok")
    )
    labor_semantic = sum(1 for d in audited_decls if d.startswith("CnLaw.Semantics.LaborDispute."))
    civil_semantic = sum(
        1 for d in audited_decls if d.startswith("CnLaw.Semantics.CivilProcedureAndCompensation.")
    )
    voting_semantic = sum(d.startswith("CnLaw.Semantics.OwnersVoting.") for d in audited_decls)
    mortgage_semantic = sum(d.startswith("CnLaw.Semantics.MortgagePriority.") for d in audited_decls)
    deposit_semantic = sum(d.startswith("CnLaw.Semantics.ContractDeposit.") for d in audited_decls)
    company_semantic = sum(1 for d in audited_decls if d.startswith("CnLaw.Semantics.CompanyLaw."))
    criminal_articles = next(c["articles"] for c in audit_json["corpora"] if c["id"] == "criminal_law_general")
    criminal_semantic = sum(d.startswith((
        "CnLaw.Semantics.CriminalLaw.", "CnLaw.Semantics.CriminalSentenceMerge.",
        "CnLaw.Semantics.CriminalCommutationParole.", "CnLaw.Semantics.CriminalApplicability.",
        "CnLaw.Semantics.CriminalPenaltyCombination.",
    )) for d in audited_decls)
    dated_labor_semantic = sum(
        1 for d in audited_decls if d.startswith("CnLaw.Semantics.DatedLaborReference.")
    )
    probation_wage = sum(d.startswith("CnLaw.Semantics.LaborContract.probation_wage_") for d in audited_decls)
    art10_renewal = sum(d.startswith("CnLaw.Semantics.LaborContract.art10_") for d in audited_decls)
    lean_files = len(sorted((ROOT / "CnLaw").rglob("*.lean"))) + 2  # + CnLaw.lean + Main.lean

    return {
        "total_corpora": total_corpora,
        "total_articles": total_articles,
        "total_unnumbered": total_unnumbered,
        "live_refs": live_refs,
        "historical_refs": historical_refs,
        "external_refs": external_refs,
        "v02_corpora": total_corpora - PHASE1_CORPORA,
        "v02_articles": total_articles - PHASE1_ARTICLES,
        "v02_refs": live_refs - PHASE1_REFS,
        "total_theorems": total_theorems,
        "v02_theorems": total_theorems - PHASE1_THEOREMS,
        "bankruptcy_semantic": bankruptcy_semantic,
        "bankruptcy_total": bankruptcy_semantic + bankruptcy_structure,
        "bankruptcy_structure": bankruptcy_structure,
        "labor_semantic": labor_semantic,
        "civil_semantic": civil_semantic,
        "civil_total": civil_semantic + 52,
        "voting_semantic": voting_semantic,
        "mortgage_semantic": mortgage_semantic,
        "deposit_semantic": deposit_semantic,
        "payment_semantic": sum(d.startswith(("CnLaw.Semantics.ContractDebtAllocation.",
                                              "CnLaw.Semantics.ContractPayment.")) for d in audited_decls),
        "company_semantic": company_semantic,
        "company_total": company_semantic + 2,
        "criminal_articles": criminal_articles,
        "criminal_semantic": criminal_semantic,
        "criminal_total": criminal_semantic + 2,
        "dated_labor_semantic": dated_labor_semantic,
        "probation_wage": probation_wage,
        "art10_renewal": art10_renewal,
        "income_tax_v02": sum(1 for d in audited_decls if d.startswith("CnLaw.Semantics.IncomeTax.")) - 16,
        "lean_files": lean_files,
    }


def render_phase3_research(lang: str) -> str:
    import sync_registry

    zh = lang == "zh"
    doc_dir = ROOT / "docs" if zh else ROOT / "docs" / "en"
    sections = [
        ("findings", "findings-for-public.md", "研究发现与复核" if zh else "Findings and review"),
        ("amendments", "amendment-proposals.md", "修法建议" if zh else "Amendment proposals"),
        ("mapping", "legal-mapping.md", "法条与证明映射" if zh else "Provisions and proofs"),
    ]
    body = []
    toc = []
    for anchor, filename, label in sections:
        src = doc_dir / filename
        if filename == "legal-mapping.md":
            raw_md = sync_registry.render_legal_mapping(ROOT, lang=lang)
        else:
            raw_md = src.read_text(encoding="utf-8")
        _, md = split_by_phase(raw_md, "<!-- phase:v0.3 -->")
        if md:
            _, content, _ = markdown_to_html(
                md, src, lang=lang, in_research_page=True,
                heading_shift=1, id_prefix=anchor,
            )
        else:
            content = "<p>本分区暂无条目。</p>" if zh else "<p>No entries in this section yet.</p>"
        body.append(f'<section id="{anchor}"><h2>{label}</h2>{content}</section>')
        toc.append((anchor, label))
    title = "第三期研究报告（进行中）" if zh else "Phase-3 Research Report (In Progress)"
    description = (
        "记录第三阶段的研究发现、法学复核、修法建议和 Lean 证明。"
        if zh else "Findings, legal review, amendment proposals, and Lean proofs from Stage III."
    )
    archive_label = "第二期研究报告（v0.2.0 归档）" if zh else "Phase-2 Research Report (v0.2.0 archive)"
    return render_shell(
        lang=lang,
        title=title,
        description=description,
        canonical_rel="research/phase-3.html" if zh else "en/research/phase-3.html",
        nav_active="research",
        lang_switch_href="../en/research/phase-3.html" if zh else "../../research/phase-3.html",
        h1=title,
        lead_html=f'<p class="article-lead">{description} <a href="phase-2.html">{archive_label}</a></p>',
        meta_items=[],
        toc=toc,
        body_html="\n".join(body),
    )


def render_doc_page(spec: dict) -> str:
    src: Path = spec["src"]
    lang: str = spec["lang"]
    md = src.read_text(encoding="utf-8")
    h1_raw, body_html, toc = markdown_to_html(md, src, lang=lang)
    h1_display = spec["page_title"] or h1_raw
    rel_out = spec["out"].relative_to(SITE_DIR).as_posix()
    return render_shell(
        lang=lang,
        title=h1_display,
        description=spec["description"],
        canonical_rel=rel_out,
        nav_active=spec["nav"],
        lang_switch_href=spec["lang_switch_href"],
        h1=h1_display,
        lead_html=f'<p class="article-lead">{html.escape(spec["description"])}</p>',
        meta_items=[],
        toc=toc,
        body_html=body_html,
    )


def render_redirect(target: str, label: str) -> str:
    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8">
  <meta http-equiv="refresh" content="0; url={html.escape(target, quote=True)}">
  <title>正在前往{html.escape(label)} — LEAN-CHINA-LAW</title>
  <link rel="canonical" href="{html.escape(target, quote=True)}">
</head>
<body>
  <p>页面已迁移至 <a href="{html.escape(target, quote=True)}">{html.escape(label)}</a>。</p>
</body>
</html>
"""


def phase1_archive_urls(page: str) -> str:
    """Reproduce the URLs embedded in the published v0.1 snapshot."""
    return page.replace(
        "https://github.com/lean-cn-law/lean-cn-law",
        "https://github.com/YinkaiYu/lean-cn-law",
    ).replace(
        "https://lean-cn-law.github.io/",
        "https://www.yykspace.com/lean-cn-law/",
    )


# SHA-256 of the published research pages at v0.2.0.
ARCHIVE_DIGESTS = {
    "site/research/phase-1.html": "b324c79bca60b376238fcd2a821e649a6ae9d52deb3c3699ba44c787a9b8b72b",
    "site/research/phase-2.html": "f7b9e8d74ba42f7019aa7266fd95a4c391a7573ad8d78a8ce624d5b431fbe917",
    "site/en/research/phase-1.html": "27114f2538984c285f7c90654351e0437b6377a1b750a578436113b9ba080fa1",
    "site/en/research/phase-2.html": "c77c6a4113ac2ff68e8d45feb0739e2f7e5cd019720bfb05e2fa2c5d0eae1d5c",
}


def check_phase3_isolated(root: Path = ROOT, *, base: str | None = None) -> list[str]:
    """Render Phase-3 research pages in isolation and reject stale partial edits against base."""
    phase3_targets = [
        (root / "site" / "research" / "phase-3.html", "site/research/phase-3.html", render_phase3_research("zh")),
        (root / "site" / "en" / "research" / "phase-3.html", "site/en/research/phase-3.html", render_phase3_research("en")),
    ]
    errors: list[str] = []
    for path, rel, rendered in phase3_targets:
        if not path.is_file():
            errors.append(f"Missing {rel}")
            continue
        if base:
            try:
                prev = subprocess.check_output(["git", "show", f"{base}:{rel}"], cwd=root).decode("utf-8")
            except subprocess.CalledProcessError:
                prev = None
            if prev is not None:
                cur = path.read_text(encoding="utf-8").replace("\r\n", "\n")
                prev_norm = prev.replace("\r\n", "\n")
                if cur != prev_norm and cur != rendered:
                    errors.append(
                        f"Restore base {rel} or regenerate the complete Phase-3 page with scripts/build_site.py"
                    )
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build synchronized bilingual site pages (ZH & EN)")
    parser.add_argument("--check", action="store_true", help="Verify generated HTML files are up to date")
    parser.add_argument(
        "--exclude-phase3",
        action="store_true",
        help="Skip writing/checking site/{,en/}research/phase-3.html (for isolated topic PR checks)",
    )
    parser.add_argument(
        "--check-topic",
        action="store_true",
        help="Check frozen archives, non-Phase-3 doc pages on disk, and Phase-3 research pages in isolation",
    )
    parser.add_argument(
        "--base",
        help="Base commit SHA for detecting partial edits to site/{,en/}research/phase-3.html in PRs",
    )
    args = parser.parse_args(argv)

    if args.base and (not args.check_topic or not re.fullmatch(r"[a-f0-9]{40}", args.base)):
        parser.error("--base requires --check-topic and a full commit SHA")
    if args.check_topic and (args.check or args.exclude_phase3):
        parser.error("--check-topic cannot be combined with --check or --exclude-phase3")

    archives_changed = []
    for rel, expected in ARCHIVE_DIGESTS.items():
        archive = ROOT / rel
        if not archive.is_file() or hashlib.sha256(archive.read_bytes()).hexdigest() != expected:
            archives_changed.append(rel)
    if archives_changed:
        print("Published archives differ from v0.2.0:", ", ".join(archives_changed), file=sys.stderr)
        return 1

    for d in [
        SITE_DIR / "docs",
        SITE_DIR / "research",
        SITE_DIR / "reports",
        EN_SITE_DIR / "docs",
        EN_SITE_DIR / "research",
    ]:
        d.mkdir(parents=True, exist_ok=True)

    outputs: list[tuple[Path, str]] = []
    if not args.exclude_phase3 and not args.check_topic:
        outputs.extend(
            [
                (SITE_DIR / "research" / "phase-3.html", render_phase3_research("zh")),
                (EN_SITE_DIR / "research" / "phase-3.html", render_phase3_research("en")),
            ]
        )
    for spec in ZH_DOC_SPECS + EN_DOC_SPECS:
        outputs.append((spec["out"], render_doc_page(spec)))
    for out_path, target, label in REDIRECT_SPECS:
        outputs.append((out_path, render_redirect(target, label)))

    if args.check_topic:
        phase3_errors = check_phase3_isolated(ROOT, base=args.base)
        if phase3_errors:
            for err in phase3_errors:
                print(err, file=sys.stderr)
            return 1
        mismatches = [
            str(out_path.relative_to(ROOT))
            for out_path, rendered in outputs
            if not out_path.exists() or out_path.read_text(encoding="utf-8") != rendered
        ]
        if mismatches:
            print("Out-of-date generated doc pages:", ", ".join(mismatches), file=sys.stderr)
            return 1
        print(
            f"Topic bilingual site check passed ({len(outputs)} doc/redirect pages synced; "
            "Phase-3 research pages verified in isolation)."
        )
        return 0

    mismatches: list[str] = []
    for out_path, rendered in outputs:
        if args.check:
            if not out_path.exists() or out_path.read_text(encoding="utf-8") != rendered:
                mismatches.append(str(out_path.relative_to(ROOT)))
        else:
            out_path.write_text(rendered, encoding="utf-8", newline="\n")
            print(f"Wrote {out_path.relative_to(ROOT)}")

    if args.check:
        if mismatches:
            print("Out-of-date generated site pages:", ", ".join(mismatches), file=sys.stderr)
            return 1
        print(f"Bilingual site sync check passed ({len(outputs)} generated pages up to date).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
