#!/usr/bin/env python3
"""Render public review evidence differences as one offline HTML file.

Run from the checkout: python scripts/review_diff.py before.json after.json -o report.html
Inputs to render() are decoded review_impact snapshots and their compare() report.
Material changes, declaration paths and coverage gaps retain the report's scope.
This tool neither compiles Lean nor changes review status.
"""
from __future__ import annotations

import argparse
from base64 import b64encode
from hashlib import sha256
from html import escape
import json
from pathlib import Path


_TEXT = {
    "zh": {
        "language": "zh-CN", "title": "证明依据前后对照", "skip": "直达变化或空结果",
        "eyebrow": "公开复核材料 · 离线对照", "before": "旧快照", "after": "新快照",
        "intro": "按主编号对照已列出的证明依据。变化仅供人工复核，不推断法律结论，也不更新正式复核状态。",
        "scope": "材料、声明和覆盖范围均来自所给快照及比较报告；快照标签与摘要不能证明来源或署名。",
        "count": "受影响题目", "question_count": "快照题数", "edition": "语料版本",
        "comparison": "声明比较范围",
        "not_compared": "未进行双侧声明编译比对。不能据此判断证明等价。",
        "compared": "已提供双侧声明比较结果；这不表示证明等价或法律结论成立。",
        "no_affected": "未列出受影响题目；声明变化见下方",
        "empty_title": "本次比较未报告变化",
        "empty_body": "比较报告未列出受影响题目。请结合声明变化和覆盖缺口阅读；没有题目变化提示不表示证明等价，法律适用仍需人工复核。",
        "question_id": "主编号", "question": "复核问题", "reasons": "变化原因",
        "no_material": "材料字段未变；本题因声明依赖变化列入报告。",
        "changed": "有变化", "unchanged": "字段未变", "missing": "此侧未收录",
        "null": "未提供（null）", "blank": "空文本", "empty_list": "空列表",
        "details": "未变材料（仅展示一次）",
        "role_note": "首个证明按 primary.theorem 展示；关联定理集合的排序不代表证明顺序。",
        "footer": "页面中的标题、摘要与定理名均为快照原文，需结合原始材料人工核对。",
        "added": "本题新增", "removed": "本题移除",
        "remaining": "其余新增或移除的材料", "full_other": "完整关联证据（保留原顺序）",
        "order": "关联证据顺序", "paths": "依赖路径", "edge": "此依赖边存在于",
        "path_note": "从关联根定理指向变化声明。路径按旧、新依赖边的并集合成，可能含已移除边；不保证整条路径存在于任一单侧。",
        "edge_unknown": "未在快照确认", "declarations": "声明变化",
        "fingerprints": "类型与定义值是快照中的摘要指纹，不是源码。新增或移除只表示本次采集范围内出现或消失。",
        "value_null": "未记录定义值摘要（null）；不能据此认定没有证明。",
        "decl_details": "未变声明信息（仅展示一次）", "coverage": "覆盖缺口与不确定性",
        "coverage_note": "缺口独立于受影响题目；缺口本身不是变更，也不能据此认定证明等价。",
        "uncertain": "以下覆盖缺口使相关依据的声明影响仍不确定。",
        "no_gaps": "compare 未报告下列覆盖缺口；这仅反映所给快照的采集范围。",
        "unlinked": "无关联证明依据（根定理）", "unresolved": "未解析的根定理",
        "none_reported": "报告未列出", "not_checked": "未执行解析检查，是否存在未解析依据未知。",
        "graph": "已提供声明图", "graph_missing": "未编译；未提供声明图。",
        "unlinked_count": "无关联根定理：{questions} 题",
        "unresolved_count": "未解析：{questions} 题，{references} 条根定理引用",
        "coverage_details": "查看覆盖明细",
    },
    "en": {
        "language": "en", "title": "Proof evidence comparison", "skip": "Jump to changes or empty result",
        "eyebrow": "Public review materials · Offline comparison", "before": "Before", "after": "After",
        "intro": "Compare listed proof evidence by primary question ID. Changes prompt human review; they do not establish legal conclusions or update formal review status.",
        "scope": "Materials, declarations and coverage come from the supplied snapshots and report. Snapshot labels and digests do not authenticate their source or authorship.",
        "count": "Affected questions", "question_count": "Snapshot questions", "edition": "Corpus edition",
        "comparison": "Declaration comparison scope",
        "not_compared": "No compiled declaration comparison across both snapshots. Proof equivalence has not been established.",
        "compared": "A declaration comparison was supplied for both snapshots; it establishes neither proof equivalence nor legal conclusions.",
        "no_affected": "No affected questions listed; see declaration changes below",
        "empty_title": "No changes reported in this comparison",
        "empty_body": "No affected questions were listed. Read declaration changes and coverage gaps alongside this result. This does not establish proof equivalence; legal applicability still needs human review.",
        "question_id": "Primary ID", "question": "Review question", "reasons": "Reasons for comparison",
        "no_material": "Material fields are unchanged; declaration dependencies caused this question to be listed.",
        "changed": "Changed", "unchanged": "Field unchanged", "missing": "Not present on this side",
        "null": "Not supplied (null)", "blank": "Empty text", "empty_list": "Empty list",
        "details": "Unchanged materials (shown once)",
        "role_note": "The first proof comes from primary.theorem; the linked theorem set is not a proof sequence.",
        "footer": "Titles, summaries and theorem names reproduce snapshot text and require human review against the original materials.",
        "added": "Question added", "removed": "Question removed",
        "remaining": "Other added or removed materials", "full_other": "Complete associated evidence (original order)",
        "order": "Associated evidence order", "paths": "Dependency paths", "edge": "This dependency edge exists in",
        "path_note": "From a linked root theorem to a changed declaration. Paths combine edges from both snapshots, including removed edges; a whole path need not exist on either side alone.",
        "edge_unknown": "Not confirmed in the snapshots", "declarations": "Declaration changes",
        "fingerprints": "Type and value digests are snapshot fingerprints, not source code. Added or removed means appearing or disappearing within the collected scope.",
        "value_null": "No value digest recorded (null); this does not establish a missing proof.",
        "decl_details": "Unchanged declaration information (shown once)", "coverage": "Coverage gaps and uncertainty",
        "coverage_note": "Gaps are separate from affected questions. A gap is not itself a change and establishes no proof equivalence.",
        "uncertain": "These coverage gaps leave the declaration impact on the relevant evidence uncertain.",
        "no_gaps": "compare reported none of the gaps below; this only describes the scope collected in the snapshots.",
        "unlinked": "No linked proof evidence (root theorems)", "unresolved": "Unresolved root theorems",
        "none_reported": "None listed in the report", "not_checked": "Resolution was not checked; unresolved evidence is unknown.",
        "graph": "Declaration graph supplied", "graph_missing": "Uncompiled; no declaration graph supplied.",
        "unlinked_count": "No linked root theorems: {questions} questions",
        "unresolved_count": "Unresolved: {questions} questions, {references} root references",
        "coverage_details": "Show coverage details",
    },
}

_FIELDS = {
    "id": ("来源编号", "Source ID"), "date": ("所载日期", "Recorded date"),
    "title": ("法条标题", "Legal provision title"), "headline": ("复核问题标题", "Review question title"),
    "quote": ("引文", "Quotation"), "example": ("情形与算例", "Scenario and example"),
    "summary": ("证明摘要", "Proof summary"), "objection": ("异议", "Objection"),
    "kind": ("材料类型", "Material kind"), "proof": ("证明文件", "Proof file"),
    "theorem": ("首个证明定理", "First proof theorem"), "support": ("支持定理", "Supporting theorems"),
    "url": ("来源地址", "Source URL"), "related": ("关联引用", "Related references"),
    "edition": ("语料版本", "Corpus edition"), "other": ("关联证据", "Associated evidence"),
    "theorems": ("全部关联定理（集合）", "All linked theorems (set)"),
    "sources": ("来源通道与编号", "Source channels and IDs"), "files": ("关联文件", "Linked files"),
    "aliases": ("别名编号", "Alias IDs"), "changes": ("材料修订与重开记录", "Revision and reopening records"),
    "type": ("类型摘要指纹", "Type digest fingerprint"), "value": ("定义值摘要指纹", "Value digest fingerprint"),
    "deps": ("直接依赖", "Direct dependencies"),
    "added": ("采集范围内新增", "Added within collected scope"),
    "removed": ("采集范围内移除", "Removed from collected scope"),
}
_FIRST = ("primary.theorem", "primary.headline", "primary.summary", "primary.title", "primary.proof")
_ABSENT = object()

_REASONS = {
    "primary.theorem": ("首个证明定理调整", "First proof theorem changed"),
    "primary.headline": ("复核问题标题调整", "Review question title changed"),
    "primary.summary": ("证明摘要调整", "Proof summary changed"),
    "primary.title": ("法条标题调整", "Legal provision title changed"),
    "primary.proof": ("证明文件调整", "Proof file changed"),
    "primary.support": ("支持定理列表调整", "Supporting theorem list changed"),
    "theorems": ("关联定理集合调整", "Linked theorem set changed"),
}

_CSS = """
:root { color-scheme: light; font-family: system-ui, -apple-system, BlinkMacSystemFont,
  "Segoe UI", "Noto Sans CJK SC", "Microsoft YaHei", sans-serif; color: #202b38;
  background: #f5f6f7; line-height: 1.65; }
* { box-sizing: border-box; }
body { margin: 0; }
main, .page-head, footer { max-width: 1160px; margin: auto; padding: 28px 32px; }
.page-head { padding-top: 40px; padding-bottom: 12px; }
h1, h2, h3, p { margin: 0 0 12px; }
h1 { font-size: clamp(1.7rem, 3vw, 2.4rem); line-height: 1.25; }
h2 { font-size: 1.25rem; } h3, h4 { font-size: 1rem; } h4 { margin: 18px 0 8px; }
.eyebrow, .side-label, .label { font-size: .85rem; font-weight: 650; color: #49586a; }
.intro, .scope, .muted, footer { color: #49586a; }
.scope, .muted, footer { font-size: .9rem; }
.skip { position: absolute; top: 8px; left: 16px; padding: 10px 16px;
  background: #fff; color: #183f67; transform: translateY(-160%); z-index: 1; }
.skip:focus { transform: translateY(0); }
:focus-visible { outline: 3px solid #185c96; outline-offset: 4px; }
.versions, .pair { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 16px; }
.version, .value, .field, article, .reasons, .coverage-side { min-width: 0; }
.version { padding: 16px 20px; background: #fff; border: 1px solid #d9e0e6; border-radius: 8px; }
.version p:last-child, .value p:last-child { margin-bottom: 0; }
.version .label { display: block; margin-top: 12px; }
.count { margin: 16px 0; font-size: .95rem; }
.notice { border-left: 4px solid #926415; background: #fff6e5; padding: 18px 20px; margin: 20px 0 28px; }
.notice p:last-child { margin-bottom: 0; }
article, .empty, .coverage, .declaration { margin-bottom: 28px; padding: 24px; background: #fff;
  border: 1px solid #d9e0e6; border-radius: 10px; }
.question-head { padding-bottom: 12px; border-bottom: 1px solid #e0e5e9; }
.question-head .label { display: block; }
.reasons { margin: 20px 0; padding: 16px 20px; border: 1px solid #d9e0e6; border-radius: 6px; }
.reasons ul { margin: 8px 0 0; padding-left: 22px; }
.reasons li { margin: 6px 0; }
.reasons code { font-size: .83rem; color: #49586a; }
.field { margin-top: 22px; }
.field h3 { display: flex; flex-wrap: wrap; align-items: baseline; gap: 10px; }
.badge { font-size: .75rem; font-weight: 600; padding: 2px 8px; border-radius: 4px;
  background: #eef1f4; color: #46576a; }
.changed .badge { background: #e6eff9; color: #204f7c; }
.value { padding: 16px; background: #f7f8fa; border: 1px solid #dfe4ea; border-radius: 6px; }
.changed .value { border-top: 3px solid #687d94; }
.changed .value.after { border-top-color: #235d8c; }
.side-label { margin-bottom: 8px; }
.text { white-space: pre-wrap; margin: 0; }
.text, code, h2, .version, .question-head, .path, .coverage-side { overflow-wrap: anywhere; word-break: normal; }
code { font-family: ui-monospace, "Cascadia Code", Consolas, monospace; font-size: .88rem; }
.names { margin: 0; padding-left: 20px; }
.names li + li { margin-top: 10px; }
details { border-top: 1px solid #d9e0e6; margin-top: 24px; padding-top: 18px; }
summary { cursor: pointer; color: #214e76; font-weight: 650; padding: 6px 0; }
details .muted { margin-top: 12px; }
.path { list-style: none; padding: 14px; border-left: 3px solid #d9e0e6; }
.edge { margin: 6px 0; font-size: .85rem; color: #49586a; }
a { color: #214e76; text-underline-offset: 3px; }
.coverage-side { padding: 16px; background: #f7f8fa; border-radius: 6px; }
.field h3 > code { font-weight: normal; }
footer { padding-top: 0; }
@media (max-width: 640px) {
  main, .page-head, footer { padding: 20px 16px; }
  .page-head { padding-top: 28px; padding-bottom: 0; }
  .versions, .pair { grid-template-columns: minmax(0, 1fr); gap: 10px; }
  article, .empty, .coverage, .declaration { padding: 18px 14px; }
  .value, .version, .reasons, .notice { padding: 14px; }
  .field { margin-top: 20px; }
}
@media print {
  :root { background: #fff; } .skip { display: none; }
  main, .page-head, footer { max-width: none; padding: 12px; }
  article, .value, .notice { break-inside: avoid; }
}
"""


def _text(value):
    """All data goes into text nodes; URLs and paths never become links."""
    return escape(str(value), quote=True)


def _value(value, labels, *, code=False, null_label=None):
    if value is _ABSENT:
        return f'<p class="muted">{labels["missing"]}</p>'
    if value is None:
        return f'<p class="muted">{null_label or labels["null"]}</p>'
    if value == []:
        return f'<p class="muted">{labels["empty_list"]}</p>'
    if isinstance(value, list) and all(isinstance(item, str) for item in value):
        return '<ul class="names">' + ''.join(
            f'<li><code>{_text(item)}</code></li>' for item in value) + '</ul>'
    if isinstance(value, (dict, list)):
        return '<pre class="text">' + _text(json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2)) + '</pre>'
    if value == "":
        return f'<p class="muted">{labels["blank"]}</p>'
    content = f'<code>{_text(value)}</code>' if code else _text(value)
    return f'<p class="text">{content}</p>'


def _pair(label, old, new, labels, *, name="", null_label=None):
    state = "changed" if old != new else "unchanged"
    cells = []
    code = name.rsplit('.', 1)[-1] in {"theorem", "proof", "url", "edition", "type", "value"}
    for side, value in (("before", old), ("after", new)):
        content = _value(value, labels, code=code, null_label=null_label)
        cells.append(f'<div class="value {side}"><p class="side-label">{labels[side]}</p>{content}</div>')
    return (f'<section class="field {state}"><h3>{_text(label)} <code>{_text(name)}</code> '
            f'<span class="badge">{labels[state]}</span></h3><div class="pair">'
            + ''.join(cells) + '</div></section>')


def _label(name, lang):
    return _FIELDS.get(name.rsplit('.', 1)[-1], (name, name))[lang == "en"]


def _details(title, content):
    return f'<details><summary>{_text(title)}</summary>{content}</details>' if content else ""


def _common(old, new):
    """Keep equal material once, without reordering or deduplicating lists."""
    if old == new:
        return old
    if isinstance(old, dict) and isinstance(new, dict):
        common = {key: _common(old[key], new[key]) for key in sorted(old.keys() & new.keys())}
        common = {key: value for key, value in common.items() if value is not _ABSENT}
        if common:
            return common
    return _ABSENT


def _get(question, name):
    if question is None:
        return _ABSENT
    return (question["primary"].get(name[8:], _ABSENT) if name.startswith("primary.")
            else question.get(name, _ABSENT))


def _other(old, new, labels, lang):
    # source_material IDs are not guaranteed unique by decode. Never drop duplicates.
    def unique(items):
        return isinstance(items, list) and len({item["id"] for item in items}) == len(items)

    full = _pair(_label("other", lang), old, new, labels, name="other")
    if not unique(old) or not unique(new):
        return full
    left, right = ({item["id"]: item for item in items} for items in (old, new))
    pieces = []
    for rid in sorted(left.keys() | right.keys()):
        a, b = left.get(rid, _ABSENT), right.get(rid, _ABSENT)
        if a is _ABSENT or b is _ABSENT:
            pieces.append(_pair(_label("other", lang), a, b, labels, name=f"other[{rid}]"))
        else:
            for key in sorted(a):
                if a[key] != b[key]:
                    pieces.append(_pair(_label(key, lang), a[key], b[key], labels, name=f"other[{rid}].{key}"))
    old_ids, new_ids = ([item["id"] for item in items] for items in (old, new))
    if old_ids != new_ids:
        pieces.append(_pair(labels["order"], old_ids, new_ids, labels, name="other[*].id"))
    return ''.join(pieces) + _details(labels["full_other"], full)


def _paths(paths, before, after, anchors, labels):
    if not paths:
        return ""
    result = [f'<h3>{labels["paths"]} ({len(paths)})</h3><p class="muted">{labels["path_note"]}</p>']
    for number, path in enumerate(paths, 1):
        result.append(f'<p class="label">{labels["paths"]} {number}</p><ol class="path">')
        for index, name in enumerate(path):
            node = f'<code>{_text(name)}</code>'
            if name in anchors:
                node = f'<a href="#{anchors[name]}">{node}</a>'
            edge = ""
            if index + 1 < len(path):
                sides = [labels[side] for side, data in (("before", before), ("after", after))
                         if path[index + 1] in (data["declarations"] or {}).get(name, {}).get("deps", [])]
                edge = f'<div class="edge">↓ {labels["edge"]}: {", ".join(sides) or labels["edge_unknown"]}</div>'
            result.append(f'<li>{node}{edge}</li>')
        result.append('</ol>')
    return '<section class="paths">' + ''.join(result) + '</section>'


def _question(rid, old, new, change, number, labels, lang, paths):
    source = new if new is not None else old
    title = source["primary"]["title"] or labels["question"]
    items = []
    for name in change["material"]:
        if name in _REASONS:
            reason = _REASONS[name][lang == "en"]
        else:
            reason = labels[name] if name in ("added", "removed") else _label(name, lang) + ' · ' + labels["changed"]
        items.append(f'<li>{_text(reason)} <code>{_text(name)}</code></li>')
    reasons = '<ul>' + ''.join(items) + '</ul>' if items else f'<p>{labels["no_material"]}</p>'
    def field(name):
        a, b = _get(old, name), _get(new, name)
        return (_other(a, b, labels, lang) if name == "other" and old is not None and new is not None
                else _pair(_label(name, lang), a, b, labels, name=name))

    if old is None or new is None:
        keys = ["primary." + key for key in source["primary"]] + [key for key in source if key != "primary"]
        fields = ''.join(field(key) for key in _FIRST)
        fields += _details(labels["remaining"], ''.join(field(key) for key in sorted(keys) if key not in _FIRST))
    else:
        keys = sorted(change["material"], key=lambda name: (_FIRST.index(name) if name in _FIRST else len(_FIRST), name))
        fields = ''.join(field(key) for key in keys)
        common = _common(old, new)
        if common is not _ABSENT:
            fields += _details(labels["details"], _value(common, labels))
    return (f'<article aria-labelledby="question-{number}"><header class="question-head">'
            f'<p><span class="label">{labels["question_id"]}</span><code>{_text(rid)}</code></p>'
            f'<h2 id="question-{number}">{_text(title)}</h2></header>'
            f'<section class="reasons"><h3>{labels["reasons"]}</h3>'
            f'{reasons}</section>{paths}{fields}</article>')


def _declarations(before, after, report, anchors, labels, lang):
    if not anchors:
        return ""
    rows = [f'<h2>{labels["declarations"]} ({len(anchors)})</h2><p class="muted">{labels["fingerprints"]}</p>']
    for name, anchor in anchors.items():
        old, new = ((data["declarations"] or {}).get(name, {}) for data in (before, after))
        kinds = report["declaration_changes"][name]
        badges = ' · '.join(_text(_label(kind, lang)) + f' <code>{_text(kind)}</code>' for kind in kinds)
        keys = ("type", "value", "deps") if "added" in kinds or "removed" in kinds else kinds
        fields = ''.join(_pair(_label(key, lang), old.get(key, _ABSENT), new.get(key, _ABSENT), labels,
                               name=key, null_label=labels["value_null"] if key == "value" else None) for key in keys)
        common = _common(old, new)
        if common is not _ABSENT:
            fields += _details(labels["decl_details"], _value(common, labels))
        rows.append(f'<section class="declaration" id="{anchor}" aria-labelledby="{anchor}-title">'
                    f'<h3 id="{anchor}-title"><code>{_text(name)}</code></h3><p>{badges}</p>{fields}</section>')
    return '<section class="declarations">' + ''.join(rows) + '</section>'


def _coverage(before, after, report, labels):
    gaps = bool(report["uncompiled_sides"] or report["unlinked"] or report["unresolved"])
    sides = []
    for side, data in (("before", before), ("after", after)):
        uncompiled = side in report["uncompiled_sides"]
        graph = labels["graph_missing"] if uncompiled else f'{labels["graph"]}: {len(data["declarations"] or {})}'
        unlinked = sorted(rid for rid, locations in report["unlinked"].items() if side in locations)
        unresolved = {rid: locations[side] for rid, locations in sorted(report["unresolved"].items()) if side in locations}
        resolution = (labels["not_checked"] if uncompiled else labels["unresolved_count"].format(
            questions=len(unresolved), references=sum(len(names) for names in unresolved.values())))
        details = ((f'<h4>{labels["unlinked"]}</h4>{_value(unlinked, labels)}' if unlinked else '')
                   + (f'<h4>{labels["unresolved"]}</h4>{_value(unresolved, labels)}' if unresolved else ''))
        sides.append(f'<section class="coverage-side {side}"><h3>{labels[side]}</h3><p>{graph}</p>'
                     f'<p>{labels["unlinked_count"].format(questions=len(unlinked))}</p><p>{resolution}</p>'
                     f'{_details(labels[side] + " · " + labels["coverage_details"], details)}</section>')
    return (f'<section class="coverage" aria-labelledby="coverage-title"><h2 id="coverage-title">{labels["coverage"]}</h2>'
            f'<p>{labels["coverage_note"]}</p><p>{labels["uncertain" if gaps else "no_gaps"]}</p>'
            '<div class="pair">' + ''.join(sides) + '</div></section>')


def render(before, after, report, *, lang="zh"):
    """Return inert HTML using decoded snapshots and their existing compare report.

    Join only by primary IDs in report['affected']; no alias matching, snapshot
    decoding, comparison recomputation or input mutation happens here.
    Interface labels follow lang; quoted source text is preserved verbatim.
    """
    if lang not in _TEXT:
        raise ValueError("lang must be zh or en")
    if (report["before"], report["after"]) != (before["head"], after["head"]):
        raise ValueError("report heads do not match the supplied snapshots")
    labels = _TEXT[lang]
    affected = report["affected"]
    anchors = {name: f'declaration-{number}' for number, name in enumerate(sorted(report["declaration_changes"]), 1)}
    cards = []
    for number, rid in enumerate(sorted(affected), 1):
        old, new = before["questions"].get(rid), after["questions"].get(rid)
        if old is None and new is None:
            raise ValueError("report question is absent from both snapshots")
        paths = _paths(affected[rid]["paths"], before, after, anchors, labels)
        cards.append(_question(rid, old, new, affected[rid], number, labels, lang, paths))
    versions = []
    for side, data in (("before", before), ("after", after)):
        versions.append(f'<section class="version" aria-label="{labels[side]}">'
                        f'<h2>{labels[side]}</h2><p><code>{_text(data["head"])}</code></p>'
                        f'<p><span class="label">{labels["edition"]}</span>'
                        f'<code>{_text(data["edition"])}</code></p>'
                        f'<p class="muted">{labels["question_count"]}: {len(data["questions"])}</p></section>')
    notice = labels["compared" if report["compared_declarations"] else "not_compared"]
    empty_title = labels["no_affected"] if anchors else labels["empty_title"]
    content = ''.join(cards) or (f'<section class="empty"><h2>{empty_title}</h2>'
                                f'<p>{labels["empty_body"]}</p></section>')
    style_hash = b64encode(sha256(_CSS.encode("utf-8")).digest()).decode("ascii")
    csp = ("default-src 'none'; style-src 'sha256-" + style_hash
           + "'; base-uri 'none'; form-action 'none'")
    return (f'<!doctype html>\n<html lang="{labels["language"]}">\n<head>\n'
            '<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            f'<meta http-equiv="Content-Security-Policy" content="{escape(csp, quote=True)}">\n'
            f'<title>{labels["title"]}</title>\n<style>{_CSS}</style>\n</head>\n<body>\n'
            f'<a class="skip" href="#results">{labels["skip"]}</a>\n'
            f'<header class="page-head"><p class="eyebrow">{labels["eyebrow"]}</p>'
            f'<h1>{labels["title"]}</h1><p><a class="result-jump" href="#results">{labels["skip"]}</a></p>'
            f'<p class="intro">{labels["intro"]}</p>'
            f'<p class="scope">{labels["scope"]}</p><p class="muted">{labels["role_note"]}</p></header>\n'
            f'<main id="comparison" tabindex="-1"><div class="versions">{"".join(versions)}</div>'
            f'<p class="count">{labels["count"]}: <strong>{len(affected)}</strong> · {labels["declarations"]}: {len(anchors)}</p>'
            f'<aside class="notice" aria-labelledby="comparison-scope"><h2 id="comparison-scope">'
            f'{labels["comparison"]}</h2><p>{notice}</p></aside>'
            f'<div id="results" tabindex="-1">{content}{_declarations(before, after, report, anchors, labels, lang)}</div>'
            f'{_coverage(before, after, report, labels)}</main>\n'
            f'<footer><p>{labels["footer"]}</p></footer>\n</body>\n</html>\n')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("-o", "--output", type=Path, required=True, help="new offline HTML file")
    parser.add_argument("--lang", choices=("zh", "en"), default="zh", help="interface language")
    args = parser.parse_args(argv)
    # Keep the renderer importable without loading the checkout's build modules.
    import review_impact

    try:
        before, after = (review_impact.decode(path.read_text(encoding="utf-8"))
                         for path in (args.before, args.after))
        html = render(before, after, review_impact.compare(before, after), lang=args.lang)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x", encoding="utf-8", newline="\n") as output:
            output.write(html)
    except (OSError, ValueError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
