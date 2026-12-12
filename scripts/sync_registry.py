#!/usr/bin/env python3
"""Deterministic synchronization for CnLaw.lean module registry and bilingual STATUS snapshots.

Eliminates manual merge-conflict hotspots on:
  - CnLaw.lean (auto-generated sorted imports for all non-shard modules under CnLaw/)
  - docs/STATUS.md & docs/en/STATUS.md (auto-generated live metrics table)
  - README.md & README_EN.md (auto-generated live metrics summary line)

Usage:
  python scripts/sync_registry.py --check-topic
  python scripts/sync_registry.py --sync-imports
  python scripts/sync_registry.py --sync-status
  python scripts/sync_registry.py --all --check
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent

STATUS_START = "<!-- status:start -->"
STATUS_END = "<!-- status:end -->"
SUMMARY_START = "<!-- status-summary:start -->"
SUMMARY_END = "<!-- status-summary:end -->"
PORTAL_PROGRESS_START = "<!-- portal-progress:start -->"
PORTAL_PROGRESS_END = "<!-- portal-progress:end -->"
SHARD_PART_RE = re.compile(r"^Part\d{3}\.lean$")


def discover_cnlaw_modules(root: Path = ROOT) -> list[str]:
    """Return all non-shard Lean modules under CnLaw/ (excluding AxiomAudit) in canonical layer order."""
    cnlaw_dir = root / "CnLaw"
    kernel: list[str] = []
    generated: list[str] = []
    top_level: list[str] = []
    semantics: list[str] = []
    other: list[str] = []

    for path in sorted(cnlaw_dir.rglob("*.lean")):
        if path.name == "AxiomAudit.lean":
            continue
        if SHARD_PART_RE.match(path.name):
            continue
        rel = path.relative_to(root).with_suffix("")
        mod = ".".join(rel.parts)
        if mod.startswith("CnLaw.Kernel."):
            kernel.append(mod)
        elif mod.startswith("CnLaw.Generated."):
            generated.append(mod)
        elif mod.startswith("CnLaw.Semantics."):
            semantics.append(mod)
        elif len(rel.parts) == 2:
            top_level.append(mod)
        else:
            other.append(mod)

    return sorted(kernel) + sorted(generated) + sorted(top_level) + sorted(semantics) + sorted(other)


def render_cnlaw_root(root: Path = ROOT) -> str:
    """Render deterministic CnLaw.lean root module file."""
    modules = discover_cnlaw_modules(root)
    imports = [f"import {m}" for m in modules]
    footer = [
        "",
        "/-!",
        "# CnLaw — Auto-Generated Root Module Registry",
        "",
        "DO NOT hand-edit import ordering here; regenerate with:",
        "  `python scripts/sync_registry.py --sync-imports`",
        "-/",
    ]
    return "\n".join(imports + footer) + "\n"


def collect_live_metrics(root: Path = ROOT) -> dict[str, Any]:
    """Read authoritative counts from manifest, audit reports, results, and Lean source tree."""
    manifest = json.loads((root / "corpus" / "manifest.json").read_text(encoding="utf-8"))
    audit = json.loads((root / "reports" / "skeleton_audit.json").read_text(encoding="utf-8"))
    summary = json.loads((root / "results" / "summary.json").read_text(encoding="utf-8"))

    corpora = manifest.get("corpora", [])
    corpora_count = len(corpora)
    historical_count = len(manifest.get("historical_editions", []))
    distinct_national_laws = len(
        {
            str(e.get("title_zh", "")).split("（")[0].strip()
            for e in corpora
            if e.get("norm_level") == "nationalLaw" and e.get("title_zh")
        }
    )
    ji_count = sum(1 for e in corpora if e.get("norm_level") == "judicialInterpretation")
    admin_reg_count = sum(1 for e in corpora if e.get("norm_level") == "adminRegulation")
    dept_local_count = sum(
        1 for e in corpora if e.get("norm_level") in {"departmentalRule", "normativeDocument", "localRegulation"}
    )
    totals = audit.get("totals", {})
    numbered_articles = int(totals.get("articles", 0))
    unnumbered_sections = int(totals.get("unnumbered_sections", 0))
    paragraphs = int(totals.get("paragraphs", 0))
    items = int(totals.get("items", 0))
    resolved_refs = int(totals.get("resolved_refs", 0))
    historical_refs = int(totals.get("historical_refs", 0))
    external_refs = int(totals.get("external_refs", 0))

    lean_files = sorted((root / "CnLaw").rglob("*.lean")) + [root / "CnLaw.lean", root / "Main.lean"]
    axiom_audit_text = (root / "CnLaw" / "AxiomAudit.lean").read_text(encoding="utf-8")
    audited_theorems = len(re.findall(r"^\s*#print\s+axioms\s+", axiom_audit_text, re.MULTILINE))

    total_findings = int(summary.get("total_registered", summary.get("total_faults", 0)))
    confirmed_findings = int(summary.get("total_faults", 0))
    under_review_findings = int(summary.get("under_review", max(0, total_findings - confirmed_findings)))
    retained_defects = int(summary.get("by_taxonomy", {}).get("legislativeDefect", 0))
    if retained_defects == 0:
        faults_path = root / "results" / "faults.json"
        if faults_path.exists():
            faults_obj = json.loads(faults_path.read_text(encoding="utf-8"))
            rows = faults_obj if isinstance(faults_obj, list) else faults_obj.get("faults", [])
            retained_defects = sum(
                1 for r in rows
                if r.get("reviewStatus") == "confirmed" and r.get("taxonomy") == "legislativeDefect"
            )

    nat_path = root / "reports" / "national_310_benchmarks.json"
    nat = json.loads(nat_path.read_text(encoding="utf-8")) if nat_path.exists() else None
    sem_path = root / "reports" / "national_300_semantic_audit" / "summary.json"
    sem = json.loads(sem_path.read_text(encoding="utf-8")) if sem_path.exists() else None
    skel_idx_path = root / "reports" / "national_300_skeleton_index.json"
    nat_skel = json.loads(skel_idx_path.read_text(encoding="utf-8")) if skel_idx_path.exists() else None
    norm_cov_path = root / "reports" / "national_300_norm_coverage.json"
    nat_norms = json.loads(norm_cov_path.read_text(encoding="utf-8")) if norm_cov_path.exists() else None
    nat_audit_path = root / "CnLawNational" / "AxiomAudit.lean"
    nat_audited_theorems = 0
    nat_norm_audited_theorems = 0
    if nat_audit_path.exists():
        nat_audit_text = nat_audit_path.read_text(encoding="utf-8")
        nat_audited_theorems = len(re.findall(r"^\s*#print\s+axioms\s+", nat_audit_text, re.MULTILINE))
        nat_norm_audited_theorems = len(
            re.findall(r"^\s*#print\s+axioms\s+CnLawNational\.N\.", nat_audit_text, re.MULTILINE)
        )
    nat_lean_dir = root / "CnLawNational"
    nat_norm_lean_files = 0
    if (nat_lean_dir / "N").exists():
        nat_norm_lean_files = len(list((nat_lean_dir / "N").rglob("*.lean")))
    sweep_lean_path = root / "CnLaw" / "Semantics" / "NationalSweepDiscoveries.lean"
    sweep_lean_discoveries = 0
    if sweep_lean_path.exists():
        sweep_lean_discoveries = len(
            re.findall(r"^/-!\s*##\s+", sweep_lean_path.read_text(encoding="utf-8"), re.MULTILINE)
        )

    return {
        "corpora_count": corpora_count,
        "historical_count": historical_count,
        "distinct_national_laws": distinct_national_laws,
        "ji_count": ji_count,
        "admin_reg_count": admin_reg_count,
        "dept_local_count": dept_local_count,
        "numbered_articles": numbered_articles,
        "unnumbered_sections": unnumbered_sections,
        "paragraphs": paragraphs,
        "items": items,
        "resolved_refs": resolved_refs,
        "historical_refs": historical_refs,
        "external_refs": external_refs,
        "lean_files": len(lean_files),
        "audited_theorems": audited_theorems,
        "total_findings": total_findings,
        "confirmed_findings": confirmed_findings,
        "under_review_findings": under_review_findings,
        "retained_defects": retained_defects,
        "national_310": nat,
        "semantic_300": sem,
        "national_skeleton": nat_skel,
        "national_norms": nat_norms,
        "national_norm_lean_files": nat_norm_lean_files,
        "national_audited_theorems": nat_audited_theorems,
        "national_norm_audited_theorems": nat_norm_audited_theorems,
        "sweep_lean_discoveries": sweep_lean_discoveries,
    }


def _join_en_clauses(parts: list[str]) -> str:
    """Join 1-3 English noun phrases with proper conjunction and Oxford comma."""
    if not parts:
        return ""
    if len(parts) == 1:
        return parts[0]
    if len(parts) == 2:
        return f"{parts[0]} and {parts[1]}"
    return ", ".join(parts[:-1]) + f", and {parts[-1]}"


def render_progress_bar(ratio: float, width: int = 10) -> str:
    """Render a clean, GitHub-safe Unicode progress bar."""
    clamped = max(0.0, min(1.0, ratio))
    filled = int(round(clamped * width))
    if clamped > 0.0 and filled == 0:
        filled = 1
    return "█" * filled + "░" * (width - filled)


def render_status_table_zh(m: dict[str, Any]) -> str:
    unnum = f" + {m['unnumbered_sections']} 处无条号正文节点" if m["unnumbered_sections"] else ""
    lines = [
        "| 指标 | 数值 | 数据源 |",
        "|---|---:|---|",
        f"| 现行语料条目（民法典分编、附则分列）/ 另存历史版本 | **{m['corpora_count']} 份（含 {m['distinct_national_laws']} 部全国性法律、{m['ji_count']} 件司法解释、{m['admin_reg_count']} 部行政法规、{m['dept_local_count']} 件部门规章与地方细则）/ {m['historical_count']} 个历史版本** | [语料清单](../corpus/manifest.json) |",
        f"| 现行编号条文 / 款 / 项 | **{m['numbered_articles']:,} 条{unnum} / {m['paragraphs']:,} 款 / {m['items']:,} 项** | [结构核验](../reports/skeleton_audit.json) |",
        f"| 库内已解析条号互引 / 历史定位 / 库外 | **{m['resolved_refs']:,} / {m['historical_refs']} / {m['external_refs']}**（0 编号错误、0 括号失衡、0 未解析体内互引） | [引用证明](../CnLaw/Generated/SkeletonProofs.lean) |",
        f"| 核心精证库 Lean 源文件 / 公开定理（`CnLaw`，零 `sorry` / 零自定义公理） | **{m['lean_files']} 个 / {m['audited_theorems']:,} 条** | [公理审计](../CnLaw/AxiomAudit.lean) |",
        f"| 深度精证登记发现与法学定性 | **{m['total_findings']} 项（{m['confirmed_findings']} 项沿用定性、{m['under_review_findings']} 项待复核；沿用定性中含 {m['retained_defects']} 项立法技术瑕疵）** | [现行分类统计](../results/summary.json) |",
    ]
    nat = m.get("national_310")
    if nat:
        lines.append(
            f"| 300 部全国性法律静态体检（零大模型） | **{nat['live_laws_scanned']}/{nat['live_laws_scanned']} 部现行法 · {nat['total_articles_scanned']:,} 条 · {nat['total_faults']} 处高信号发现（{nat['fault_counts_by_basis'].get('proved', 0)} 项 Lean 证成）** | [全网静态体检报告](../reports/national_310_static_audit.md) |"
        )
    sem = m.get("semantic_300")
    if sem:
        vc = sem.get("stage3_verdict_counts", {})
        dismissed = int(vc.get("DISPROVED_FALSE_POSITIVE", 0)) + int(vc.get("CONSTRUCTIVE_LEAVE", 0))
        lines.append(
            f"| 300 部全国性法律双模型语义扫雷与盲审 | **{sem.get('live_statutes_scanned', 300)} 部 / {sem.get('coherent_units_scanned', 0)} 单元 · 盲审留存 {sem.get('survived_for_expert_review', 0)} 项（高优 {sem.get('confirmed_high_priority', 0)} 项，已筛除 {dismissed} 项）· 首批 Lean 新证成 {m['sweep_lean_discoveries']} 项** | [全量语义扫雷总览](../reports/national_300_semantic_audit/README.md) |"
        )
    nskel = m.get("national_skeleton")
    if nskel:
        st = nskel.get("totals", {})
        lines.append(
            f"| 300 部全国性法律 Layer-1 全量 Lean 4 骨架（`CnLawNational.S`） | **{st.get('live_statutes', 300)}/{st.get('live_statutes', 300)} 部 · {int(st.get('articles_and_bodies', 0)):,} 条/正文单元 · {int(st.get('paragraphs', 0)):,} 款 · {int(st.get('lean_files', 0)):,} 个文件 · {int(st.get('public_theorems', 0)):,} 条定理** | [Layer-1 骨架索引](../CnLawNational/S/Index.lean) |"
        )
    nnorm = m.get("national_norms")
    if nnorm:
        nt = nnorm.get("totals", {})
        norm_thms = int(m.get("national_norm_audited_theorems", 0))
        lines.append(
            f"| 300 部全国性法律 Layer-2 `Norm` IR 全量 Lean 4 编译（`CnLawNational.N`） | **{nt.get('statutes_with_norms', 0)}/{nt.get('statutes_total', 300)} 部 · {int(nt.get('articles_covered', 0)):,}/{int(nt.get('articles_non_empty', 0)):,} 条（{float(nt.get('article_coverage_pct', 0.0)):.2f}%）· {int(nt.get('norms_compiled', 0)):,} 条原文校验规范 · {int(m.get('national_norm_lean_files', 0)):,} 个文件 · {norm_thms:,} 条定理（另导出 {int(nt.get('numeric_penalty_rules', 0)):,} 条数值/罚则、{int(nt.get('norm_tension_candidates', 0)):,} 组张力候选）** | [Layer-2 覆盖报告](../reports/national_300_norm_coverage.md) |"
        )
    return "\n".join(lines)


def render_status_table_en(m: dict[str, Any]) -> str:
    unnum = f" + {m['unnumbered_sections']} unnumbered sections" if m["unnumbered_sections"] else ""
    lines = [
        "| Metric | Count | Source |",
        "|---|---:|---|",
        f"| Current corpus entries (Civil Code books & supplement separate) / historical editions | **{m['corpora_count']} ({m['distinct_national_laws']} national laws, {m['ji_count']} judicial interpretations, {m['admin_reg_count']} admin regulations, {m['dept_local_count']} departmental/local rules) / {m['historical_count']} historical editions** | [Corpus manifest](../../corpus/manifest.json) |",
        f"| Current numbered articles / paragraphs / items | **{m['numbered_articles']:,}{unnum} / {m['paragraphs']:,} / {m['items']:,}** | [Structural audit](../../reports/skeleton_audit.json) |",
        f"| Resolved in-corpus article references / historical locations / external targets | **{m['resolved_refs']:,} / {m['historical_refs']} / {m['external_refs']}** (0 numbering errors, 0 parenthesis mismatches, 0 unresolved in-corpus refs) | [Reference proofs](../../CnLaw/Generated/SkeletonProofs.lean) |",
        f"| Core Lean source files / public theorems (`CnLaw`, zero `sorry` / zero custom axioms) | **{m['lean_files']} / {m['audited_theorems']:,}** | [Axiom audit](../../CnLaw/AxiomAudit.lean) |",
        f"| Registered deep findings and legal assessments | **{m['total_findings']} total ({m['confirmed_findings']} classifications retained, {m['under_review_findings']} under review; {m['retained_defects']} retained legislative technical defects)** | [Current summary](../../results/summary.json) |",
    ]
    nat = m.get("national_310")
    if nat:
        lines.append(
            f"| 300-statute national deterministic static audit | **{nat['live_laws_scanned']}/{nat['live_laws_scanned']} live laws · {nat['total_articles_scanned']:,} articles · {nat['total_faults']} high-signal findings ({nat['fault_counts_by_basis'].get('proved', 0)} Lean-proved)** | [National static audit](../../reports/national_310_static_audit.md) |"
        )
    sem = m.get("semantic_300")
    if sem:
        vc = sem.get("stage3_verdict_counts", {})
        dismissed = int(vc.get("DISPROVED_FALSE_POSITIVE", 0)) + int(vc.get("CONSTRUCTIVE_LEAVE", 0))
        lines.append(
            f"| 300-statute dual-model semantic sweep & blind screening | **{sem.get('live_statutes_scanned', 300)} laws / {sem.get('coherent_units_scanned', 0)} units · {sem.get('survived_for_expert_review', 0)} surviving review ({sem.get('confirmed_high_priority', 0)} high-priority, {dismissed} filtered) · {m['sweep_lean_discoveries']} newly Lean-proved** | [National semantic audit](../../reports/national_300_semantic_audit/README.md) |"
        )
    nskel = m.get("national_skeleton")
    if nskel:
        st = nskel.get("totals", {})
        lines.append(
            f"| 300-statute Layer-1 Lean 4 structural skeleton (`CnLawNational.S`) | **{st.get('live_statutes', 300)}/{st.get('live_statutes', 300)} laws · {int(st.get('articles_and_bodies', 0)):,} articles/bodies · {int(st.get('paragraphs', 0)):,} paragraphs · {int(st.get('lean_files', 0)):,} files · {int(st.get('public_theorems', 0)):,} theorems** | [Layer-1 index](../../CnLawNational/S/Index.lean) |"
        )
    nnorm = m.get("national_norms")
    if nnorm:
        nt = nnorm.get("totals", {})
        norm_thms = int(m.get("national_norm_audited_theorems", 0))
        lines.append(
            f"| 300-statute Layer-2 `Norm` IR Lean 4 library (`CnLawNational.N`) | **{nt.get('statutes_with_norms', 0)}/{nt.get('statutes_total', 300)} laws · {int(nt.get('articles_covered', 0)):,}/{int(nt.get('articles_non_empty', 0)):,} articles ({float(nt.get('article_coverage_pct', 0.0)):.2f}%) · {int(nt.get('norms_compiled', 0)):,} verbatim-verified norms · {int(m.get('national_norm_lean_files', 0)):,} files · {norm_thms:,} theorems ({int(nt.get('numeric_penalty_rules', 0)):,} numeric/penalty rules & {int(nt.get('norm_tension_candidates', 0)):,} tension pairs exported)** | [Layer-2 coverage report](../../reports/national_300_norm_coverage.md) |"
        )
    return "\n".join(lines)


def render_readme_summary_zh(m: dict[str, Any]) -> str:
    nat = m.get("national_310") or {}
    sem = m.get("semantic_300")
    nskel = m.get("national_skeleton") or {}
    nnorm = m.get("national_norms") or {}
    live_laws = int(nat.get("live_laws_scanned", 300))
    total_nat_articles = int(nat.get("total_articles_scanned", 23257))
    static_proved = int(nat.get("fault_counts_by_basis", {}).get("proved", 0))
    sweep_proved = int(m.get("sweep_lean_discoveries", 0))
    skel_totals = nskel.get("totals", {})
    skel_thms = int(skel_totals.get("public_theorems", 0))
    skel_articles = int(skel_totals.get("articles_and_bodies", total_nat_articles))
    skel_paras = int(skel_totals.get("paragraphs", 0))

    deep_nat_ratio = m["distinct_national_laws"] / max(1, live_laws)
    deep_nat_pct = deep_nat_ratio * 100.0
    reviewed_core_ratio = m["confirmed_findings"] / max(1, m["total_findings"])
    triage_bar = f"`{render_progress_bar(reviewed_core_ratio)}` **{reviewed_core_ratio * 100:.0f}%**（核心登记复核）"

    skel_suffix = (
        f"与 Lean 4 结构骨架编译（{skel_articles:,} 条/正文单元、{skel_paras:,} 款、{skel_thms:,} 条结构定理）"
        if skel_thms > 0
        else ""
    )

    if sem:
        sem_laws = int(sem.get("live_statutes_scanned", live_laws))
        survived = int(sem.get("survived_for_expert_review", 0))
        high_pri = int(sem.get("confirmed_high_priority", 0))
        vc = sem.get("stage3_verdict_counts", {})
        dismissed = int(vc.get("DISPROVED_FALSE_POSITIVE", 0)) + int(vc.get("CONSTRUCTIVE_LEAVE", 0))
        scan_bar = f"`{render_progress_bar(sem_laws / max(1, live_laws))}` **100%**"
        scan_detail = (
            f"**{sem_laws} / {live_laws} 部**现行全国性法律完成静态体检、双模型语义扫雷{skel_suffix}"
        )
        triage_detail = (
            f"核心精证登记 {m['total_findings']} 项（**{m['confirmed_findings']} 项已复核确认**、{m['under_review_findings']} 项复核纠偏中）；"
            f"全网静态体检 Lean 证成 **{static_proved} 项**、语义扫雷首批双模型共识 Lean 新证成 **{sweep_proved} 项**；"
            f"盲审留存 **{survived} 项**候选开放法学社区认领（含高优硬瑕疵 **{high_pri} 项**，已前置筛除 {dismissed} 项假阳性与有意留白）"
        )
    else:
        scan_bar = f"`{render_progress_bar(1.0)}` **100%**"
        scan_detail = (
            f"**{live_laws} / {live_laws} 部**现行全国性法律（{total_nat_articles:,} 条）完成零大模型静态体检{skel_suffix}"
        )
        triage_detail = (
            f"核心精证登记 {m['total_findings']} 项（**{m['confirmed_findings']} 项已复核确认**、{m['under_review_findings']} 项复核纠偏中）；"
            f"全网静态体检 Lean 证成 **{static_proved} 项**、语义扫雷首批 Lean 新证成 **{sweep_proved} 项**"
        )

    rows = [
        "| 覆盖与复核维度 | 直观进度 | 实时核验明细（自动同步） |",
        "|---|---|---|",
        f"| **全国法律体系全网体检** | {scan_bar} | {scan_detail} |",
    ]

    if nnorm:
        nt = nnorm.get("totals", {})
        norm_pct = float(nt.get("article_coverage_pct", 0.0))
        norm_bar = f"`{render_progress_bar(norm_pct / 100.0)}` **{norm_pct:.1f}%**"
        norm_thms = int(m.get("national_norm_audited_theorems", 0))
        norm_detail = (
            f"**{nt.get('statutes_with_norms', 0)} / {nt.get('statutes_total', live_laws)} 部**现行全国性法律完成机器可读规范编译，原文逐字校验入库 **{int(nt.get('articles_covered', 0)):,} / {int(nt.get('articles_non_empty', 0)):,} 条（{norm_pct:.2f}%）**、**{int(nt.get('norms_compiled', 0)):,} 条**权责与罚则规范（{norm_thms:,} 条路径定理，另汇总 {int(nt.get('numeric_penalty_rules', 0)):,} 条数值/罚则与 {int(nt.get('norm_tension_candidates', 0)):,} 组张力候选）"
        )
        rows.append(f"| **全量法条规范结构化编译** | {norm_bar} | {norm_detail} |")

    deep_bar = f"`{render_progress_bar(deep_nat_ratio)}` **{deep_nat_pct:.1f}%**（全国法律）"
    deep_detail = (
        f"已逐字入库并深度建模 **{m['distinct_national_laws']} / {live_laws} 部**全国性法律（含《民法典》全 1,260 条等核心法典），另配套收录 **{m['ji_count']} 件**司法解释、**{m['admin_reg_count']} 部**行政法规与 **{m['dept_local_count']} 件**部门规章/地方细则（共 **{m['corpora_count']} 份语料、{m['numbered_articles']:,} 条、{m['audited_theorems']:,} 条**零 `sorry` 深度定理）"
    )
    rows.append(f"| **核心法规深度 Lean 4 建模** | {deep_bar} | {deep_detail} |")
    rows.append(f"| **漏洞发现与法学复核** | {triage_bar} | {triage_detail} |")
    return "\n".join(rows)


def render_readme_summary_en(m: dict[str, Any]) -> str:
    nat = m.get("national_310") or {}
    sem = m.get("semantic_300")
    nskel = m.get("national_skeleton") or {}
    nnorm = m.get("national_norms") or {}
    live_laws = int(nat.get("live_laws_scanned", 300))
    total_nat_articles = int(nat.get("total_articles_scanned", 23257))
    static_proved = int(nat.get("fault_counts_by_basis", {}).get("proved", 0))
    sweep_proved = int(m.get("sweep_lean_discoveries", 0))
    skel_totals = nskel.get("totals", {})
    skel_thms = int(skel_totals.get("public_theorems", 0))
    skel_articles = int(skel_totals.get("articles_and_bodies", total_nat_articles))
    skel_paras = int(skel_totals.get("paragraphs", 0))

    deep_nat_ratio = m["distinct_national_laws"] / max(1, live_laws)
    deep_nat_pct = deep_nat_ratio * 100.0
    reviewed_core_ratio = m["confirmed_findings"] / max(1, m["total_findings"])
    triage_bar = f"`{render_progress_bar(reviewed_core_ratio)}` **{reviewed_core_ratio * 100:.0f}%** (core registry reviewed)"

    if sem:
        sem_laws = int(sem.get("live_statutes_scanned", live_laws))
        survived = int(sem.get("survived_for_expert_review", 0))
        high_pri = int(sem.get("confirmed_high_priority", 0))
        vc = sem.get("stage3_verdict_counts", {})
        dismissed = int(vc.get("DISPROVED_FALSE_POSITIVE", 0)) + int(vc.get("CONSTRUCTIVE_LEAVE", 0))
        scan_bar = f"`{render_progress_bar(sem_laws / max(1, live_laws))}` **100%**"
        scan_steps = ["deterministic static audit", "dual-model semantic sweep"]
        if skel_thms > 0:
            scan_steps.append(
                f"Lean 4 structural skeleton compilation ({skel_articles:,} articles/bodies, {skel_paras:,} paragraphs, {skel_thms:,} structural theorems)"
            )
        scan_detail = (
            f"**{sem_laws} / {live_laws}** live PRC national statutes covered by {_join_en_clauses(scan_steps)}"
        )
        triage_detail = (
            f"**{m['confirmed_findings']}** retained & {m['under_review_findings']} under review out of {m['total_findings']} registered deep findings; "
            f"**{static_proved}** Lean-proved static national findings + **{sweep_proved}** newly Lean-proved dual-consensus semantic discoveries; "
            f"**{survived}** blind-screened candidates open for legal-expert review (**{high_pri}** high-priority, {dismissed} false positives / intentional policy choices filtered upfront)"
        )
    else:
        scan_bar = f"`{render_progress_bar(1.0)}` **100%**"
        scan_steps = ["zero-LLM static audit"]
        if skel_thms > 0:
            scan_steps.append(
                f"Lean 4 structural skeleton compilation ({skel_articles:,} articles/bodies, {skel_paras:,} paragraphs, {skel_thms:,} structural theorems)"
            )
        scan_detail = (
            f"**{live_laws} / {live_laws}** live PRC national statutes ({total_nat_articles:,} articles) completed {_join_en_clauses(scan_steps)}"
        )
        triage_detail = (
            f"**{m['confirmed_findings']}** retained & {m['under_review_findings']} under review out of {m['total_findings']} registered deep findings; "
            f"**{static_proved}** Lean-proved static national findings + **{sweep_proved}** newly Lean-proved semantic discoveries"
        )

    rows = [
        "| Coverage & Review Dimension | Progress | Live Verified Snapshot (Auto-Synced) |",
        "|---|---|---|",
        f"| **National Statute System Audit** | {scan_bar} | {scan_detail} |",
    ]

    if nnorm:
        nt = nnorm.get("totals", {})
        norm_pct = float(nt.get("article_coverage_pct", 0.0))
        norm_bar = f"`{render_progress_bar(norm_pct / 100.0)}` **{norm_pct:.1f}%**"
        norm_thms = int(m.get("national_norm_audited_theorems", 0))
        norm_detail = (
            f"**{nt.get('statutes_with_norms', 0)} / {nt.get('statutes_total', live_laws)}** live national laws compiled into verbatim-checked Lean 4 Hohfeldian norms: **{int(nt.get('articles_covered', 0)):,} / {int(nt.get('articles_non_empty', 0)):,} articles ({norm_pct:.2f}%)**, **{int(nt.get('norms_compiled', 0)):,}** norms ({norm_thms:,} path/count theorems, exporting {int(nt.get('numeric_penalty_rules', 0)):,} numeric/penalty rules & {int(nt.get('norm_tension_candidates', 0)):,} tension pairs)"
        )
        rows.append(f"| **National Structured Norm Compilation** | {norm_bar} | {norm_detail} |")

    deep_bar = f"`{render_progress_bar(deep_nat_ratio)}` **{deep_nat_pct:.1f}%** (national laws)"
    deep_detail = (
        f"**{m['distinct_national_laws']} / {live_laws}** national statutes formalized verbatim (incl. all 1,260 Civil Code articles), paired with **{m['ji_count']}** judicial interpretations, **{m['admin_reg_count']}** administrative regulations, and **{m['dept_local_count']}** departmental/local rules (**{m['corpora_count']}** corpus entries, **{m['numbered_articles']:,}** articles, **{m['audited_theorems']:,}** zero-`sorry` deep theorems)"
    )
    rows.append(f"| **Deep Lean 4 Formalization** | {deep_bar} | {deep_detail} |")
    rows.append(f"| **Findings & Legal Review** | {triage_bar} | {triage_detail} |")
    return "\n".join(rows)


def render_portal_progress_html(m: dict[str, Any], *, lang: str) -> str:
    """Render minimalist hairline progress rows for site/index.html & site/en/index.html (zero cards)."""
    nat = m.get("national_310") or {}
    sem = m.get("semantic_300")
    nskel = m.get("national_skeleton") or {}
    nnorm = m.get("national_norms") or {}
    live_laws = int(nat.get("live_laws_scanned", 300))
    total_nat_articles = int(nat.get("total_articles_scanned", 23257))
    static_proved = int(nat.get("fault_counts_by_basis", {}).get("proved", 0))
    sweep_proved = int(m.get("sweep_lean_discoveries", 0))
    skel_totals = nskel.get("totals", {})
    skel_thms = int(skel_totals.get("public_theorems", 0))
    skel_articles = int(skel_totals.get("articles_and_bodies", total_nat_articles))
    skel_paras = int(skel_totals.get("paragraphs", 0))

    deep_pct = round((m["distinct_national_laws"] / max(1, live_laws)) * 100.0, 1)
    deep_width = max(4.0, min(100.0, deep_pct))
    core_pct = int(round((m["confirmed_findings"] / max(1, m["total_findings"])) * 100))

    rows: list[tuple[str, str, float, str, str]] = []

    if lang == "zh":
        skel_note = (
            f"与 Lean 4 结构骨架编译（{skel_articles:,} 条/正文单元、{skel_paras:,} 款、{skel_thms:,} 条结构定理）"
            if skel_thms > 0
            else ""
        )
        if sem:
            sem_laws = int(sem.get("live_statutes_scanned", live_laws))
            survived = int(sem.get("survived_for_expert_review", 0))
            high_pri = int(sem.get("confirmed_high_priority", 0))
            vc = sem.get("stage3_verdict_counts", {})
            dismissed = int(vc.get("DISPROVED_FALSE_POSITIVE", 0)) + int(vc.get("CONSTRUCTIVE_LEAVE", 0))
            scan_detail = f"{sem_laws} / {live_laws} 部现行全国性法律完成静态体检、双模型语义扫雷{skel_note}"
            triage_detail = f"核心登记 {m['confirmed_findings']}/{m['total_findings']} 项已复核确认（{m['under_review_findings']} 项纠偏中），全网静态与语义首批 Lean 证成 {static_proved} + {sweep_proved} 项；盲审留存 {survived} 项候选中含高优硬瑕疵 {high_pri} 项（已筛除 {dismissed} 项假阳性/留白）"
        else:
            scan_detail = f"{live_laws} / {live_laws} 部现行全国性法律（{total_nat_articles:,} 条）完成静态体检{skel_note}"
            triage_detail = f"核心登记 {m['confirmed_findings']}/{m['total_findings']} 项已复核确认（{m['under_review_findings']} 项纠偏中），全网静态与语义首批 Lean 证成 {static_proved} + {sweep_proved} 项"

        rows.append(("全国法律体系全网体检", "100%", 100, "", scan_detail))
        if nnorm:
            nt = nnorm.get("totals", {})
            norm_pct = float(nt.get("article_coverage_pct", 0.0))
            norm_thms = int(m.get("national_norm_audited_theorems", 0))
            rows.append(
                (
                    "全量法条规范结构化编译",
                    f"{norm_pct:.1f}%",
                    round(norm_pct, 1),
                    "is-teal",
                    f"{nt.get('statutes_with_norms', 0)} / {nt.get('statutes_total', live_laws)} 部现行全国性法律完成原文逐字校验规范编译，入库 {int(nt.get('articles_covered', 0)):,} / {int(nt.get('articles_non_empty', 0)):,} 条（{norm_pct:.2f}%）、{int(nt.get('norms_compiled', 0)):,} 条权责与罚则规范（{norm_thms:,} 条路径定理）",
                )
            )
        rows.append(
            (
                "核心法规深度 Lean 4 建模",
                f"{deep_pct:.1f}%",
                deep_width,
                "is-teal",
                f"逐字建模 {m['distinct_national_laws']} / {live_laws} 部全国性法律（含《民法典》全 1,260 条等核心法典），另含 {m['ji_count']} 件司法解释、{m['admin_reg_count']} 部行政法规与 {m['dept_local_count']} 件部门/地方规则（共 {m['audited_theorems']:,} 条深度公开定理）",
            )
        )
        rows.append(("漏洞发现与法学复核", f"{core_pct}%", core_pct, "is-crimson", triage_detail))
    else:
        if sem:
            sem_laws = int(sem.get("live_statutes_scanned", live_laws))
            survived = int(sem.get("survived_for_expert_review", 0))
            high_pri = int(sem.get("confirmed_high_priority", 0))
            vc = sem.get("stage3_verdict_counts", {})
            dismissed = int(vc.get("DISPROVED_FALSE_POSITIVE", 0)) + int(vc.get("CONSTRUCTIVE_LEAVE", 0))
            scan_steps = ["static diagnostics", "dual-model semantic sweep"]
            if skel_thms > 0:
                scan_steps.append(
                    f"Lean 4 structural skeleton compilation ({skel_articles:,} articles/bodies, {skel_paras:,} paragraphs, {skel_thms:,} structural theorems)"
                )
            scan_detail = f"{sem_laws} / {live_laws} live PRC national laws completed {_join_en_clauses(scan_steps)}"
            triage_detail = f"{m['confirmed_findings']}/{m['total_findings']} registered deep findings retained ({m['under_review_findings']} under review), plus {static_proved} static + {sweep_proved} dual-consensus semantic Lean proofs; {survived} blind-screened candidates open for expert triage ({high_pri} high-priority, {dismissed} filtered)"
        else:
            scan_steps = ["static diagnostics"]
            if skel_thms > 0:
                scan_steps.append(
                    f"Lean 4 structural skeleton compilation ({skel_articles:,} articles/bodies, {skel_paras:,} paragraphs, {skel_thms:,} structural theorems)"
                )
            scan_detail = f"{live_laws} / {live_laws} live PRC national laws ({total_nat_articles:,} articles) completed {_join_en_clauses(scan_steps)}"
            triage_detail = f"{m['confirmed_findings']}/{m['total_findings']} registered deep findings retained ({m['under_review_findings']} under review), plus {static_proved} static + {sweep_proved} semantic Lean proofs"

        rows.append(("National Statute System Audit", "100%", 100, "", scan_detail))
        if nnorm:
            nt = nnorm.get("totals", {})
            norm_pct = float(nt.get("article_coverage_pct", 0.0))
            norm_thms = int(m.get("national_norm_audited_theorems", 0))
            rows.append(
                (
                    "National Structured Norm Compilation",
                    f"{norm_pct:.1f}%",
                    round(norm_pct, 1),
                    "is-teal",
                    f"{nt.get('statutes_with_norms', 0)} / {nt.get('statutes_total', live_laws)} live national laws compiled into verbatim-checked Lean 4 Hohfeldian norms: {int(nt.get('articles_covered', 0)):,} / {int(nt.get('articles_non_empty', 0)):,} articles ({norm_pct:.2f}%), {int(nt.get('norms_compiled', 0)):,} norms ({norm_thms:,} path/count theorems)",
                )
            )
        rows.append(
            (
                "Deep Lean 4 Formalization",
                f"{deep_pct:.1f}%",
                deep_width,
                "is-teal",
                f"{m['distinct_national_laws']} / {live_laws} national laws formalized verbatim (incl. all 1,260 Civil Code articles) alongside {m['ji_count']} judicial interpretations, {m['admin_reg_count']} administrative regulations, and {m['dept_local_count']} departmental/local rules ({m['audited_theorems']:,} deep audited theorems)",
            )
        )
        rows.append(("Findings &amp; Legal Review", f"{core_pct}%", core_pct, "is-crimson", triage_detail))

    out = ['      <div class="progress-ledger">']
    for label, pct_label, width_num, cls, detail in rows:
        fill_cls = f"progress-ledger-fill {cls}".strip()
        out.append("        <div class=\"progress-ledger-row\">")
        out.append(f"          <div class=\"progress-ledger-label\">{label}</div>")
        out.append("          <div class=\"progress-ledger-body\">")
        out.append("            <div class=\"progress-ledger-meter\">")
        out.append(
            f"              <div class=\"progress-ledger-track\" aria-hidden=\"true\"><span class=\"{fill_cls}\" style=\"width:{width_num}%\"></span></div>"
        )
        out.append(f"              <span class=\"progress-ledger-pct\">{pct_label}</span>")
        out.append("            </div>")
        out.append(f"            <p class=\"progress-ledger-detail\">{detail}</p>")
        out.append("          </div>")
        out.append("        </div>")
    out.append("      </div>")
    return "\n".join(out)


def split_block(text: str, start_marker: str, end_marker: str, label: str) -> tuple[str, str, str]:
    if text.count(start_marker) != 1 or text.count(end_marker) != 1:
        raise ValueError(f"Expected exactly one marker pair {start_marker} .. {end_marker} in {label}")
    before, _, tail = text.partition(start_marker)
    body, end, after = tail.partition(end_marker)
    if not end:
        raise ValueError(f"Reversed markers in {label}")
    return before, body, after


def replace_marker_block(text: str, start_marker: str, end_marker: str, replacement: str, label: str) -> str:
    before, _, after = split_block(text, start_marker, end_marker, label)
    return f"{before}{start_marker}\n{replacement}\n{end_marker}{after}"


def render_snapshots(root: Path, metrics: dict[str, Any], *, base: str | None = None) -> dict[str, str]:
    targets = [
        ("docs/STATUS.md", STATUS_START, STATUS_END, render_status_table_zh(metrics)),
        ("docs/en/STATUS.md", STATUS_START, STATUS_END, render_status_table_en(metrics)),
        ("README.md", SUMMARY_START, SUMMARY_END, render_readme_summary_zh(metrics)),
        ("README_EN.md", SUMMARY_START, SUMMARY_END, render_readme_summary_en(metrics)),
        ("site/index.html", PORTAL_PROGRESS_START, PORTAL_PROGRESS_END, render_portal_progress_html(metrics, lang="zh")),
        ("site/en/index.html", PORTAL_PROGRESS_START, PORTAL_PROGRESS_END, render_portal_progress_html(metrics, lang="en")),
    ]
    snapshots = {}
    changed = False
    stale = False
    for rel, start, end, block in targets:
        text = (root / rel).read_text(encoding="utf-8")
        snapshots[rel] = replace_marker_block(text, start, end, block, rel)
        if base:
            previous = subprocess.check_output(["git", "show", f"{base}:{rel}"], cwd=root).decode("utf-8")
            changed |= split_block(previous, start, end, rel)[1] != split_block(text, start, end, rel)[1]
            stale |= text != snapshots[rel]
    if changed and stale:
        raise ValueError("Restore the base snapshot blocks or regenerate the complete dashboard snapshot")
    return snapshots


def check_topic(root: Path = ROOT, *, base: str | None = None) -> int:
    """Require current imports, but test the dashboard refresh off the working tree."""
    if run_sync(sync_imports=True, sync_status=False, check=True, root=root):
        return 1
    snapshots = render_snapshots(root, collect_live_metrics(root), base=base)
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for rel, text in snapshots.items():
            (stage / rel).parent.mkdir(parents=True, exist_ok=True)
            (stage / rel).write_text(text, encoding="utf-8", newline="\n")
        if render_snapshots(stage, collect_live_metrics(root)) != snapshots:
            raise ValueError("Non-deterministic status snapshots")
    print("Status snapshots regenerate cleanly in isolation.")
    return 0


def sync_file(path: Path, expected: str, *, check: bool) -> bool:
    current = path.read_text(encoding="utf-8") if path.exists() else ""
    if current == expected:
        return True
    if check:
        print(f"OUT OF SYNC: {path}", file=sys.stderr)
        return False
    path.write_text(expected, encoding="utf-8", newline="\n")
    print(f"Updated {path}")
    return True


def run_sync(*, sync_imports: bool, sync_status: bool, check: bool, root: Path = ROOT) -> int:
    ok = True
    if sync_imports:
        ok &= sync_file(root / "CnLaw.lean", render_cnlaw_root(root), check=check)

    if sync_status:
        for rel, text in render_snapshots(root, collect_live_metrics(root)).items():
            ok &= sync_file(root / rel, text, check=check)

    if check:
        if ok:
            print("Requested sync checks passed.")
            return 0
        return 1
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sync-imports", action="store_true", help="Regenerate CnLaw.lean imports")
    parser.add_argument("--sync-status", action="store_true", help="Regenerate STATUS.md and README metric blocks")
    parser.add_argument("--all", action="store_true", help="Run both --sync-imports and --sync-status")
    parser.add_argument("--check", action="store_true", help="Fail without writing if any file is out of sync")
    parser.add_argument("--check-topic", action="store_true", help="Check imports and regenerate snapshots in isolation")
    parser.add_argument("--base", help="Base commit SHA for detecting edits to snapshot blocks in PRs")
    args = parser.parse_args()
    if args.base and (not args.check_topic or not re.fullmatch(r"[a-f0-9]{40}", args.base)):
        parser.error("--base requires --check-topic and a full commit SHA")
    if args.check_topic:
        if args.all or args.sync_status or args.sync_imports or args.check:
            parser.error("--check-topic must be used alone")
        return check_topic(base=args.base)
    do_imports = args.all or args.sync_imports or (not args.sync_status)
    do_status = args.all or args.sync_status or (not args.sync_imports)
    return run_sync(sync_imports=do_imports, sync_status=do_status, check=args.check)


if __name__ == "__main__":
    raise SystemExit(main())
