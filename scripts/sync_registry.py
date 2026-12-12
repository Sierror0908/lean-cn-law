#!/usr/bin/env python3
"""Deterministic synchronization for CnLaw registries, AxiomAudit, sharded legal mappings, and STATUS snapshots.

Eliminates manual merge-conflict hotspots on:
  - CnLaw.lean (auto-generated sorted imports for all non-shard modules under CnLaw/)
  - CnLaw/AxiomAudit.lean (auto-generated #print axioms manifest grouped by layer and department)
  - docs/legal-mapping.md & docs/en/legal-mapping.md (auto-assembled from docs/{,en/}mapping/ shards)
  - docs/STATUS.md & docs/en/STATUS.md (auto-generated live metrics table)
  - README.md & README_EN.md (auto-generated plain-language public progress ledger)
  - site/index.html & site/en/index.html (auto-generated portal progress ledger)

Usage:
  python scripts/sync_registry.py --check-topic [--base <SHA>]
  python scripts/sync_registry.py --sync-imports
  python scripts/sync_registry.py --sync-audit
  python scripts/sync_registry.py --sync-mapping
  python scripts/sync_registry.py --sync-status
  python scripts/sync_registry.py --all [--check]
"""

from __future__ import annotations

import argparse
import json
import os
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
MAPPING_SHARDS_START = "<!-- mapping-shards:start -->"
MAPPING_SHARDS_END = "<!-- mapping-shards:end -->"
SHARD_PART_RE = re.compile(r"^Part\d{3}\.lean$")

SEMANTICS_DEPARTMENTS: tuple[str, ...] = (
    "Administrative",
    "CivilCommercial",
    "Constitutional",
    "Criminal",
    "Economic",
    "Procedural",
    "Shared",
    "Social",
)

MAPPING_DEPARTMENTS: tuple[tuple[str, str, str], ...] = (
    ("constitutional", "宪法与宪法相关法", "Constitutional & Constitution-Related Law"),
    ("civil-commercial", "民法商法", "Civil & Commercial Law"),
    ("administrative", "行政法", "Administrative Law"),
    ("economic", "经济法", "Economic Law"),
    ("social", "社会法", "Social Law"),
    ("ecology", "生态环境法", "Ecological & Environmental Law"),
    ("criminal", "刑法", "Criminal Law"),
    ("procedural", "诉讼与非诉讼程序法", "Procedural & Non-Litigation Procedural Law"),
    ("cross-department", "跨部门与共享基础设施", "Cross-Department & Shared Infrastructure"),
)

_LEAN_KEYWORDS = frozenset(
    {
        "abbrev",
        "attribute",
        "axiom",
        "by",
        "catch",
        "class",
        "def",
        "deriving",
        "do",
        "else",
        "end",
        "example",
        "exists",
        "finally",
        "for",
        "forall",
        "fun",
        "if",
        "import",
        "in",
        "inductive",
        "instance",
        "let",
        "match",
        "mut",
        "mutual",
        "namespace",
        "noncomputable",
        "opaque",
        "open",
        "partial",
        "private",
        "protected",
        "return",
        "section",
        "set_option",
        "structure",
        "then",
        "theorem",
        "try",
        "universe",
        "unsafe",
        "variable",
        "where",
        "with",
    }
)

_LEAN_IDENT_PART = r"(?:«[^»\n]+»|[^\s:({\[⦃.]+)"
_LEAN_IDENT_PATH = rf"{_LEAN_IDENT_PART}(?:\.{_LEAN_IDENT_PART})*"
_LEAN_SCAN_RE = re.compile(
    r"(?:^|\n)[ \t]*(?:"
    r"(?P<ns>namespace)[ \t]+(?P<ns_name>[^\s\n]+)"
    r"|(?P<sec>section)(?:[ \t]+(?P<sec_name>[^\s\n]+))?(?=[ \t]*(?:\n|$))"
    r"|(?P<mut>mutual)(?=[ \t]*(?:\n|$))"
    r"|(?P<end>end)(?:[ \t]+(?P<end_name>[^\s\n]+))?(?=[ \t]*(?:\n|$))"
    r"|(?:(?:open|set_option|attribute|variable|universe)\b[^\n]*?\bin[ \t]+)*"
    r"(?P<thm>(?:(?:@\[[^\]]*\]|private|protected|noncomputable|unsafe|partial)\s+)*theorem)\s+"
    rf"(?P<thm_name>{_LEAN_IDENT_PATH})"
    r")"
)
_MD_LINK_RE = re.compile(r"(?<!!)\[([^\]]+)\]\(([^)]+)\)")


def discover_cnlaw_modules(root: Path = ROOT) -> list[str]:
    """Return all non-shard Lean modules under CnLaw/ (excluding AxiomAudit) in canonical post-#1248 layer order."""
    cnlaw_dir = root / "CnLaw"
    if not cnlaw_dir.exists():
        return []
    kernel: list[str] = []
    generated: list[str] = []
    top_level: list[str] = []
    semantics: list[str] = []
    examples: list[str] = []
    findings: list[str] = []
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
        elif mod.startswith("CnLaw.Examples."):
            examples.append(mod)
        elif mod.startswith("CnLaw.Findings."):
            findings.append(mod)
        elif len(rel.parts) == 2:
            top_level.append(mod)
        else:
            other.append(mod)

    return (
        sorted(kernel)
        + sorted(generated)
        + sorted(top_level)
        + sorted(semantics)
        + sorted(examples)
        + sorted(findings)
        + sorted(other)
    )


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


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove nested Lean block comments `/- ... -/`, `--` line comments, and string literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _split_lean_name_parts(name: str) -> list[str]:
    parts: list[str] = []
    buf: list[str] = []
    in_escape = False
    for ch in name:
        if ch == "«":
            in_escape = True
            buf.append(ch)
        elif ch == "»":
            in_escape = False
            buf.append(ch)
        elif ch == "." and not in_escape:
            parts.append("".join(buf))
            buf = []
        else:
            buf.append(ch)
    if buf:
        parts.append("".join(buf))
    return parts


def _canonicalize_lean_part(part: str) -> str:
    if len(part) >= 2 and part.startswith("«") and part.endswith("»"):
        inner = part[1:-1]
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", inner) and inner not in _LEAN_KEYWORDS:
            return inner
    return part


def _canonicalize_lean_name(parts: list[str]) -> str:
    return ".".join(_canonicalize_lean_part(p) for p in parts if p)


def scan_public_theorems_in_source(source: str) -> list[str]:
    """Extract canonical names of explicit non-private `theorem` declarations from Lean source."""
    cleaned = strip_lean_comments_and_strings(source.replace("\r\n", "\n"))
    stack: list[tuple[str, list[str]]] = []
    ns_parts: list[str] = []
    out: list[str] = []

    for m in _LEAN_SCAN_RE.finditer(cleaned):
        if m.group("ns"):
            parts = _split_lean_name_parts(m.group("ns_name"))
            stack.append(("ns", parts))
            ns_parts.extend(parts)
        elif m.group("sec"):
            sec_name = m.group("sec_name")
            parts = _split_lean_name_parts(sec_name) if sec_name else []
            stack.append(("sec", parts))
        elif m.group("mut"):
            stack.append(("mut", []))
        elif m.group("end"):
            end_name = m.group("end_name")
            if not end_name:
                if stack:
                    kind, parts = stack.pop()
                    if kind == "ns":
                        del ns_parts[-len(parts) :]
            else:
                rem = _split_lean_name_parts(end_name)
                while rem and stack:
                    kind, parts = stack[-1]
                    if parts and parts == rem[-len(parts) :] and len(parts) <= len(rem):
                        stack.pop()
                        if kind == "ns":
                            del ns_parts[-len(parts) :]
                        rem = rem[: -len(parts)]
                    elif parts and len(rem) < len(parts) and parts[-len(rem) :] == rem:
                        stack[-1] = (kind, parts[: -len(rem)])
                        if kind == "ns":
                            del ns_parts[-len(rem) :]
                        rem = []
                    else:
                        break
        elif m.group("thm"):
            prefix = m.group("thm")
            if re.search(r"\bprivate\b", prefix):
                continue
            raw_parts = _split_lean_name_parts(m.group("thm_name"))
            if raw_parts and raw_parts[0] == "_root_":
                full_parts = raw_parts[1:]
            else:
                full_parts = ns_parts + raw_parts
            out.append(_canonicalize_lean_name(full_parts))

    return out


def discover_public_theorems_by_module(root: Path = ROOT) -> dict[str, list[str]]:
    """Map each source module under CnLaw/ (+ CnLaw.lean, Main.lean) to its explicit public theorems."""
    cnlaw_dir = root / "CnLaw"
    paths: list[Path] = []
    if cnlaw_dir.exists():
        paths.extend(sorted(cnlaw_dir.rglob("*.lean")))
    for extra in (root / "CnLaw.lean", root / "Main.lean"):
        if extra.exists():
            paths.append(extra)

    by_module: dict[str, list[str]] = {}
    for path in paths:
        if path == root / "CnLaw" / "AxiomAudit.lean":
            continue
        mod = ".".join(path.relative_to(root).with_suffix("").parts)
        theorems = scan_public_theorems_in_source(path.read_text(encoding="utf-8"))
        if theorems:
            by_module[mod] = sorted(theorems)
    return by_module


def discover_public_theorems(root: Path = ROOT) -> list[str]:
    """Return sorted unique explicit public theorem names across the repository."""
    names: list[str] = []
    for mod_theorems in discover_public_theorems_by_module(root).values():
        names.extend(mod_theorems)
    return sorted(names)


def _audit_group_for_module(module: str) -> tuple[int, str]:
    if module.startswith("CnLaw.Kernel."):
        return (0, "CnLaw.Kernel")
    if module.startswith("CnLaw.Generated."):
        parts = module.split(".")
        if len(parts) >= 4:
            return (1, f"CnLaw.Generated.{parts[2]}")
        return (1, "CnLaw.Generated")
    if module.startswith("CnLaw.Semantics."):
        parts = module.split(".")
        dept = parts[2] if len(parts) >= 3 else "Other"
        return (2, f"CnLaw.Semantics.{dept}")
    if module.startswith("CnLaw.Examples."):
        return (3, "CnLaw.Examples")
    if module.startswith("CnLaw.Findings."):
        return (4, "CnLaw.Findings")
    return (5, "CnLaw.Other")


def render_axiom_audit(root: Path = ROOT) -> str:
    """Render deterministic CnLaw/AxiomAudit.lean grouped by layer and legal department."""
    by_module = discover_public_theorems_by_module(root)
    grouped: dict[tuple[int, str], list[tuple[str, list[str]]]] = {}
    extra_imports: list[str] = []
    for mod, theorems in sorted(by_module.items()):
        if not mod.startswith("CnLaw.") and mod != "CnLaw":
            extra_imports.append(mod)
        key = _audit_group_for_module(mod)
        grouped.setdefault(key, []).append((mod, theorems))

    lines = ["import CnLaw"]
    for mod in sorted(extra_imports):
        lines.append(f"import {mod}")
    lines.extend(
        [
            "",
            "/-!",
            "# CnLaw.AxiomAudit — 全量核心定理公理依赖审计（自动生成）",
            "",
            "DO NOT hand-edit; regenerate with:",
            "  `python scripts/sync_registry.py --sync-audit`",
            "",
            "运行 `lake env lean CnLaw/AxiomAudit.lean` 以确认项目中全部公开定理仅依赖标准逻辑公理",
            "（`propext`、`Classical.choice`、`Quot.sound`），绝对不包含 `sorryAx` 或自定义公理。",
            "-/",
        ]
    )

    for (_, group_name), mod_entries in sorted(grouped.items()):
        lines.append("")
        lines.append(f"-- === {group_name} ===")
        for mod, theorems in sorted(mod_entries):
            lines.append(f"-- {mod}")
            for thm in theorems:
                lines.append(f"#print axioms {thm}")

    return "\n".join(lines) + "\n"


def _rebase_relative_links(md: str, src_dir: Path, target_dir: Path) -> str:
    """Rebase relative Markdown links when assembling shard files into docs/{,en/}legal-mapping.md."""
    code_blocks: list[str] = []

    def stash_fenced(m: re.Match[str]) -> str:
        code_blocks.append(m.group(0))
        return f"\x00FENCE{len(code_blocks) - 1}\x00"

    def stash_inline(m: re.Match[str]) -> str:
        code_blocks.append(m.group(0))
        return f"\x00FENCE{len(code_blocks) - 1}\x00"

    protected = re.sub(r"```[\s\S]*?```", stash_fenced, md)
    protected = re.sub(r"`[^`\n]+`", stash_inline, protected)

    src_resolved = src_dir.resolve()
    target_resolved = target_dir.resolve()

    def repl(m: re.Match[str]) -> str:
        label, href = m.group(1), m.group(2).strip()
        if href.startswith(("http://", "https://", "#", "mailto:")):
            return m.group(0)
        clean, sep, frag = href.partition("#")
        if not clean:
            return m.group(0)
        resolved = (src_resolved / clean).resolve()
        rel = os.path.relpath(resolved, target_resolved).replace("\\", "/")
        return f"[{label}]({rel}{sep}{frag})"

    rebased = _MD_LINK_RE.sub(repl, protected)
    for idx, tok in enumerate(code_blocks):
        rebased = rebased.replace(f"\x00FENCE{idx}\x00", tok)
    return rebased


def _extract_shard_body(md: str) -> str:
    """Strip a shard file's leading H1 title, intro blockquotes, comments, and flanking rules."""
    lines = md.replace("\r\n", "\n").splitlines()
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if (
            not s
            or s.startswith("# ")
            or s.startswith(">")
            or (s.startswith("<!--") and s.endswith("-->"))
            or re.fullmatch(r"-{3,}", s)
        ):
            i += 1
        else:
            break
    body = "\n".join(lines[i:]).strip()
    body = re.sub(r"(?:\n---\s*)+$", "", body).strip()
    return body


def assemble_mapping_shards(root: Path = ROOT, *, lang: str) -> str:
    """Collect and deterministically assemble department-sharded legal mappings."""
    mapping_dir = root / ("docs/mapping" if lang == "zh" else "docs/en/mapping")
    target_dir = root / ("docs" if lang == "zh" else "docs/en")
    if not mapping_dir.is_dir():
        return ""

    known_slugs = [slug for slug, _, _ in MAPPING_DEPARTMENTS]
    extra_slugs = sorted(
        {
            p.stem
            for p in mapping_dir.iterdir()
            if p.name != "README.md" and (p.is_dir() or p.suffix == ".md") and p.stem not in known_slugs
        }
    )

    chunks: list[str] = []
    for slug in known_slugs + extra_slugs:
        shard_files: list[Path] = []
        top_file = mapping_dir / f"{slug}.md"
        if top_file.is_file():
            shard_files.append(top_file)
        sub_dir = mapping_dir / slug
        if sub_dir.is_dir():
            shard_files.extend(
                sorted(p for p in sub_dir.glob("*.md") if p.is_file() and p.name != "README.md")
            )

        for shard_path in shard_files:
            body = _extract_shard_body(shard_path.read_text(encoding="utf-8"))
            if body:
                chunks.append(_rebase_relative_links(body, shard_path.parent, target_dir))

    return "\n\n---\n\n".join(chunks)


def replace_mapping_shards_block(text: str, assembled: str, label: str) -> str:
    """Replace the `<!-- mapping-shards:start --> .. <!-- mapping-shards:end -->` block deterministically."""
    before, _, after = split_block(text, MAPPING_SHARDS_START, MAPPING_SHARDS_END, label)
    if assembled:
        return f"{before}{MAPPING_SHARDS_START}\n\n---\n\n{assembled}\n{MAPPING_SHARDS_END}{after}"
    return f"{before}{MAPPING_SHARDS_START}\n{MAPPING_SHARDS_END}{after}"


def render_legal_mapping(root: Path = ROOT, *, lang: str) -> str:
    """Render docs/{,en/}legal-mapping.md with assembled department shards (auto-appends markers if absent)."""
    rel = "docs/legal-mapping.md" if lang == "zh" else "docs/en/legal-mapping.md"
    path = root / rel
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    assembled = assemble_mapping_shards(root, lang=lang)
    if MAPPING_SHARDS_START in text or MAPPING_SHARDS_END in text:
        return replace_mapping_shards_block(text, assembled, rel)
    base = text.rstrip("\n") + f"\n\n{MAPPING_SHARDS_START}\n{MAPPING_SHARDS_END}\n"
    return replace_mapping_shards_block(base, assembled, rel)


_STATUTE_PART_SUFFIX_RE = re.compile(r"（(?:第[^）]*(?:编|部分|条)[^）]*|附则)）$")


def _canonical_statute_title(title_zh: str) -> str:
    """Normalize book/part/excerpt suffixes while preserving distinct numbered interpretations like （一）/（二）."""
    return _STATUTE_PART_SUFFIX_RE.sub("", title_zh.strip()).strip()


def collect_live_metrics(root: Path = ROOT) -> dict[str, Any]:
    """Read authoritative counts from manifest, audit reports, results, and Lean source tree."""
    manifest = json.loads((root / "corpus" / "manifest.json").read_text(encoding="utf-8"))
    audit = json.loads((root / "reports" / "skeleton_audit.json").read_text(encoding="utf-8"))
    summary = json.loads((root / "results" / "summary.json").read_text(encoding="utf-8"))

    corpora = manifest.get("corpora", [])
    corpora_count = len(corpora)
    historical_count = len(manifest.get("historical_editions", []))

    def _distinct_for_levels(levels: set[str]) -> int:
        titles = {
            _canonical_statute_title(str(e.get("title_zh", "")))
            for e in corpora
            if e.get("norm_level") in levels and e.get("title_zh")
        }
        return len(titles)

    distinct_national_laws = _distinct_for_levels({"nationalLaw"})
    distinct_ji_count = _distinct_for_levels({"judicialInterpretation"})
    distinct_admin_reg_count = _distinct_for_levels({"adminRegulation"})
    distinct_dept_local_count = _distinct_for_levels({"departmentalRule", "normativeDocument", "localRegulation"})
    distinct_total_statutes = (
        distinct_national_laws + distinct_ji_count + distinct_admin_reg_count + distinct_dept_local_count
    )
    deep_departments = sorted(
        {str(e.get("department", "")).strip() for e in corpora if str(e.get("department", "")).strip()}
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
    discovered_theorems = discover_public_theorems(root)
    axiom_audit_path = root / "CnLaw" / "AxiomAudit.lean"
    axiom_audit_text = axiom_audit_path.read_text(encoding="utf-8") if axiom_audit_path.exists() else ""
    audited_in_file = len(re.findall(r"^\s*#print\s+axioms\s+", axiom_audit_text, re.MULTILINE))
    audited_theorems = len(discovered_theorems) if discovered_theorems else audited_in_file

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
    sweep_lean_path = root / "CnLaw" / "Findings" / "NationalSweepDiscoveries.lean"
    sweep_lean_discoveries = 0
    if sweep_lean_path.exists():
        sweep_lean_discoveries = len(
            re.findall(r"^/-!\s*##\s+", sweep_lean_path.read_text(encoding="utf-8"), re.MULTILINE)
        )

    return {
        "corpora_count": corpora_count,
        "historical_count": historical_count,
        "distinct_national_laws": distinct_national_laws,
        "distinct_ji_count": distinct_ji_count,
        "distinct_admin_reg_count": distinct_admin_reg_count,
        "distinct_dept_local_count": distinct_dept_local_count,
        "distinct_total_statutes": distinct_total_statutes,
        "deep_departments": deep_departments,
        "deep_departments_count": len(deep_departments),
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
    distinct_total = int(m.get("distinct_total_statutes", 0))
    distinct_admin = int(m.get("distinct_admin_reg_count", m["admin_reg_count"]))
    distinct_ji = int(m.get("distinct_ji_count", m["ji_count"]))
    distinct_local = int(m.get("distinct_dept_local_count", m["dept_local_count"]))
    lines = [
        "| 指标 | 数值 | 数据源 |",
        "|---|---:|---|",
        f"| 现行语料条目（民法典分编、单条节录分列）/ 另存历史版本 | **{m['corpora_count']} 份（对应 {distinct_total} 部法律法规：含 {m['distinct_national_laws']} 部全国性法律、{distinct_ji} 件司法解释、{distinct_admin} 部行政法规、{distinct_local} 件部门规章与地方细则）/ {m['historical_count']} 个历史版本** | [语料清单](../corpus/manifest.json) |",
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
    distinct_total = int(m.get("distinct_total_statutes", 0))
    distinct_admin = int(m.get("distinct_admin_reg_count", m["admin_reg_count"]))
    distinct_ji = int(m.get("distinct_ji_count", m["ji_count"]))
    distinct_local = int(m.get("distinct_dept_local_count", m["dept_local_count"]))
    lines = [
        "| Metric | Count | Source |",
        "|---|---:|---|",
        f"| Current corpus entries (Civil Code books & excerpts separate) / historical editions | **{m['corpora_count']} ({distinct_total} distinct laws & regulations: {m['distinct_national_laws']} national laws, {distinct_ji} judicial interpretations, {distinct_admin} admin regulations, {distinct_local} departmental/local rules) / {m['historical_count']} historical editions** | [Corpus manifest](../../corpus/manifest.json) |",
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


def _public_ledger_metrics(m: dict[str, Any]) -> dict[str, Any]:
    """Compute plain-language public ledger figures from live repository metrics."""
    nat = m.get("national_310") or {}
    sem = m.get("semantic_300")
    nnorm = m.get("national_norms")
    live_laws = int(nat.get("live_laws_scanned", 300))
    total_nat_articles = int(nat.get("total_articles_scanned", 23257))
    static_proved = int(nat.get("fault_counts_by_basis", {}).get("proved", 0))
    sweep_proved = int(m.get("sweep_lean_discoveries", 0))
    national_proved = static_proved + sweep_proved
    total_confirmed_verified = int(m["confirmed_findings"]) + national_proved

    if nnorm:
        nt = nnorm.get("totals", {})
        baseline_laws_done = int(nt.get("statutes_with_norms", live_laws))
        baseline_laws_total = int(nt.get("statutes_total", live_laws))
        baseline_pct = float(nt.get("article_coverage_pct", 0.0))
        baseline_articles_done = int(nt.get("articles_covered", 0))
        baseline_articles_total = int(nt.get("articles_non_empty", total_nat_articles))
        baseline_rules = int(nt.get("norms_compiled", 0))
    else:
        baseline_laws_done = live_laws
        baseline_laws_total = live_laws
        baseline_pct = 100.0
        baseline_articles_done = total_nat_articles
        baseline_articles_total = total_nat_articles
        baseline_rules = 0

    distinct_total = int(m.get("distinct_total_statutes", m["corpora_count"]))
    distinct_ji = int(m.get("distinct_ji_count", m["ji_count"]))
    distinct_admin = int(m.get("distinct_admin_reg_count", m["admin_reg_count"]))
    distinct_local = int(m.get("distinct_dept_local_count", m["dept_local_count"]))
    deep_depts = int(m.get("deep_departments_count", 0))

    deep_nat_ratio = m["distinct_national_laws"] / max(1, live_laws)
    deep_nat_pct = round(deep_nat_ratio * 100.0, 1)
    core_reviewed_ratio = m["confirmed_findings"] / max(1, m["total_findings"])
    core_reviewed_pct = int(round(core_reviewed_ratio * 100))

    survived = int(sem.get("survived_for_expert_review", 0)) if sem else 0
    high_pri = int(sem.get("confirmed_high_priority", 0)) if sem else 0
    vc = sem.get("stage3_verdict_counts", {}) if sem else {}
    dismissed = int(vc.get("DISPROVED_FALSE_POSITIVE", 0)) + int(vc.get("CONSTRUCTIVE_LEAVE", 0))

    return {
        "live_laws": live_laws,
        "has_norms": bool(nnorm),
        "has_sem": bool(sem),
        "baseline_laws_done": baseline_laws_done,
        "baseline_laws_total": baseline_laws_total,
        "baseline_pct": baseline_pct,
        "baseline_articles_done": baseline_articles_done,
        "baseline_articles_total": baseline_articles_total,
        "baseline_rules": baseline_rules,
        "distinct_total": distinct_total,
        "distinct_national": int(m["distinct_national_laws"]),
        "distinct_ji": distinct_ji,
        "distinct_admin": distinct_admin,
        "distinct_local": distinct_local,
        "deep_depts": deep_depts,
        "deep_articles": int(m["numbered_articles"]),
        "deep_checks": int(m["audited_theorems"]),
        "deep_nat_ratio": deep_nat_ratio,
        "deep_nat_pct": deep_nat_pct,
        "total_confirmed_verified": total_confirmed_verified,
        "confirmed_findings": int(m["confirmed_findings"]),
        "total_findings": int(m["total_findings"]),
        "under_review_findings": int(m["under_review_findings"]),
        "national_proved": national_proved,
        "core_reviewed_ratio": core_reviewed_ratio,
        "core_reviewed_pct": core_reviewed_pct,
        "survived": survived,
        "high_pri": high_pri,
        "dismissed": dismissed,
    }


def render_readme_summary_zh(m: dict[str, Any]) -> str:
    """Plain-language public progress ledger for README.md (zero internal engineering jargon)."""
    p = _public_ledger_metrics(m)

    if p["has_norms"]:
        baseline_bar = f"`{render_progress_bar(p['baseline_pct'] / 100.0)}` **{p['baseline_pct']:.1f}%**"
        baseline_detail = (
            f"全部 **{p['baseline_laws_done']} / {p['baseline_laws_total']} 部**现行全国性法律完成 **100%** 法条骨架梳理与体检，"
            f"并完成 **{p['baseline_pct']:.2f}%** 规范编译（覆盖 **{p['baseline_articles_done']:,} / {p['baseline_articles_total']:,} 条**法条、"
            f"**{p['baseline_rules']:,} 条**权责与罚则规则）"
        )
    else:
        baseline_bar = f"`{render_progress_bar(1.0)}` **100%**"
        baseline_detail = (
            f"全部 **{p['live_laws']} / {p['live_laws']} 部**现行全国性法律完成 **100%** 法条骨架梳理与全网体检"
            f"（覆盖 **{p['baseline_articles_total']:,} 条**法条）"
        )

    dept_prefix = f"已覆盖全部 **{p['deep_depts']} 大法律部门**，" if p["deep_depts"] > 0 else ""
    deep_bar = f"`{render_progress_bar(p['deep_nat_ratio'])}` **{p['deep_nat_pct']:.1f}%**（全国法律）"
    deep_detail = (
        f"{dept_prefix}深度验证 **{p['distinct_total']} 部**法律法规、**{p['deep_articles']:,} 条**法条，"
        f"完成 **{p['deep_checks']:,} 项**规则逻辑验证（含 **{p['distinct_national']} / {p['live_laws']} 部**全国性法律、"
        f"**{p['distinct_ji']} 件**司法解释、**{p['distinct_admin']} 部**行政法规、**{p['distinct_local']} 件**部门规章与地方细则）"
    )

    triage_bar = f"`{render_progress_bar(p['core_reviewed_ratio'])}` **{p['core_reviewed_pct']}%**（核心复核）"
    triage_core = (
        f"已由数学证明器与复核确认 **{p['total_confirmed_verified']} 项**问题"
        f"（重点法规精读已复核确认 **{p['confirmed_findings']} / {p['total_findings']} 项**、{p['under_review_findings']} 项复核纠偏中；"
        f"全国 {p['live_laws']} 部法律体检数学证成 **{p['national_proved']} 项**）"
    )
    if p["has_sem"]:
        triage_detail = (
            f"{triage_core}；盲审后仍有 **{p['survived']} 项**候选等待法学专家复核"
            f"（含高优 **{p['high_pri']} 项**），并已提前过滤 **{p['dismissed']} 项**误报与立法有意留白"
        )
    else:
        triage_detail = triage_core

    rows = [
        "| 公众关切 | 当前进度 | 实时核验明细（每次合并自动同步） |",
        "|---|---|---|",
        f"| **全国 {p['live_laws']} 部法律基础形式化** | {baseline_bar} | {baseline_detail} |",
        f"| **重点法规逐条精读验证** | {deep_bar} | {deep_detail} |",
        f"| **法律漏洞发现与专业核验** | {triage_bar} | {triage_detail} |",
    ]
    return "\n".join(rows)


def render_readme_summary_en(m: dict[str, Any]) -> str:
    """Plain-language public progress ledger for README_EN.md (zero internal engineering jargon)."""
    p = _public_ledger_metrics(m)

    if p["has_norms"]:
        baseline_bar = f"`{render_progress_bar(p['baseline_pct'] / 100.0)}` **{p['baseline_pct']:.1f}%**"
        baseline_detail = (
            f"All **{p['baseline_laws_done']} / {p['baseline_laws_total']}** active PRC national laws completed "
            f"**100%** structural baseline checks and **{p['baseline_pct']:.2f}%** rule formalization "
            f"(**{p['baseline_articles_done']:,} / {p['baseline_articles_total']:,}** articles, "
            f"**{p['baseline_rules']:,}** rights, duties, and penalty rules)"
        )
    else:
        baseline_bar = f"`{render_progress_bar(1.0)}` **100%**"
        baseline_detail = (
            f"All **{p['live_laws']} / {p['live_laws']}** active PRC national laws completed **100%** structural "
            f"baseline and health checks (**{p['baseline_articles_total']:,}** articles)"
        )

    dept_prefix = f"Covering all **{p['deep_depts']} major legal branches**: " if p["deep_depts"] > 0 else ""
    deep_bar = f"`{render_progress_bar(p['deep_nat_ratio'])}` **{p['deep_nat_pct']:.1f}%** (national laws)"
    deep_detail = (
        f"{dept_prefix}**{p['distinct_total']}** laws & regulations, **{p['deep_articles']:,}** articles, and "
        f"**{p['deep_checks']:,}** machine-verified rule logic checks "
        f"(**{p['distinct_national']} / {p['live_laws']}** national laws, **{p['distinct_ji']}** judicial interpretations, "
        f"**{p['distinct_admin']}** administrative regulations, and **{p['distinct_local']}** departmental & local rules)"
    )

    triage_bar = f"`{render_progress_bar(p['core_reviewed_ratio'])}` **{p['core_reviewed_pct']}%** (core reviewed)"
    triage_core = (
        f"**{p['total_confirmed_verified']}** issues mathematically verified and confirmed "
        f"(**{p['confirmed_findings']} / {p['total_findings']}** deep-audit items reviewed with {p['under_review_findings']} under review, "
        f"plus **{p['national_proved']}** proved across the {p['live_laws']}-law audit)"
    )
    if p["has_sem"]:
        triage_detail = (
            f"{triage_core}; **{p['survived']}** blind-screened candidates await legal-expert review "
            f"(**{p['high_pri']}** high-priority), with **{p['dismissed']}** false alarms and intentional legislative "
            f"discretion already filtered out"
        )
    else:
        triage_detail = triage_core

    rows = [
        "| Public Question | Progress | Live Verified Ledger (Auto-Synced on Merge) |",
        "|---|---|---|",
        f"| **{p['live_laws']} National Laws: Baseline Formalization** | {baseline_bar} | {baseline_detail} |",
        f"| **In-Depth Statute-by-Statute Verification** | {deep_bar} | {deep_detail} |",
        f"| **Legal Issues Found & Expert Verification** | {triage_bar} | {triage_detail} |",
    ]
    return "\n".join(rows)


def render_portal_progress_html(m: dict[str, Any], *, lang: str) -> str:
    """Render minimalist plain-language hairline progress rows for site/index.html & site/en/index.html (zero cards)."""
    p = _public_ledger_metrics(m)
    deep_width = max(4.0, min(100.0, p["deep_nat_pct"]))
    rows: list[tuple[str, str, float, str, str]] = []

    if lang == "zh":
        if p["has_norms"]:
            rows.append(
                (
                    f"全国 {p['live_laws']} 部法律基础形式化",
                    f"{p['baseline_pct']:.1f}%",
                    round(p["baseline_pct"], 1),
                    "",
                    f"全部 {p['baseline_laws_done']} / {p['baseline_laws_total']} 部现行全国性法律完成 100% 法条骨架梳理与体检，"
                    f"并完成 {p['baseline_pct']:.2f}% 规范编译（覆盖 {p['baseline_articles_done']:,} / {p['baseline_articles_total']:,} 条法条、"
                    f"{p['baseline_rules']:,} 条权责与罚则规则）",
                )
            )
        else:
            rows.append(
                (
                    f"全国 {p['live_laws']} 部法律基础形式化",
                    "100%",
                    100,
                    "",
                    f"全部 {p['live_laws']} / {p['live_laws']} 部现行全国性法律完成 100% 法条骨架梳理与全网体检（覆盖 {p['baseline_articles_total']:,} 条法条）",
                )
            )

        dept_prefix = f"已覆盖全部 {p['deep_depts']} 大法律部门，" if p["deep_depts"] > 0 else ""
        rows.append(
            (
                "重点法规逐条精读验证",
                f"{p['deep_nat_pct']:.1f}%",
                deep_width,
                "is-teal",
                f"{dept_prefix}深度验证 {p['distinct_total']} 部法律法规、{p['deep_articles']:,} 条法条，"
                f"完成 {p['deep_checks']:,} 项规则逻辑验证（含 {p['distinct_national']} / {p['live_laws']} 部全国性法律、"
                f"{p['distinct_ji']} 件司法解释、{p['distinct_admin']} 部行政法规、{p['distinct_local']} 件部门规章与地方细则）",
            )
        )

        triage_core = (
            f"已由数学证明器与复核确认 {p['total_confirmed_verified']} 项问题"
            f"（重点法规精读已复核确认 {p['confirmed_findings']} / {p['total_findings']} 项、{p['under_review_findings']} 项纠偏中；"
            f"全国 {p['live_laws']} 部法律体检数学证成 {p['national_proved']} 项）"
        )
        triage_detail = (
            f"{triage_core}；盲审后仍有 {p['survived']} 项候选等待法学专家复核（含高优 {p['high_pri']} 项），"
            f"并已提前过滤 {p['dismissed']} 项误报与立法有意留白"
            if p["has_sem"]
            else triage_core
        )
        rows.append(
            (
                "法律漏洞发现与专业核验",
                f"{p['core_reviewed_pct']}%",
                p["core_reviewed_pct"],
                "is-crimson",
                triage_detail,
            )
        )
    else:
        if p["has_norms"]:
            rows.append(
                (
                    f"{p['live_laws']} National Laws: Baseline",
                    f"{p['baseline_pct']:.1f}%",
                    round(p["baseline_pct"], 1),
                    "",
                    f"All {p['baseline_laws_done']} / {p['baseline_laws_total']} active PRC national laws completed "
                    f"100% structural baseline checks and {p['baseline_pct']:.2f}% rule formalization "
                    f"({p['baseline_articles_done']:,} / {p['baseline_articles_total']:,} articles, "
                    f"{p['baseline_rules']:,} rights, duties, and penalty rules)",
                )
            )
        else:
            rows.append(
                (
                    f"{p['live_laws']} National Laws: Baseline",
                    "100%",
                    100,
                    "",
                    f"All {p['live_laws']} / {p['live_laws']} active PRC national laws completed 100% structural baseline "
                    f"and health checks ({p['baseline_articles_total']:,} articles)",
                )
            )

        dept_prefix = f"Covering all {p['deep_depts']} major legal branches: " if p["deep_depts"] > 0 else ""
        rows.append(
            (
                "In-Depth Statute Verification",
                f"{p['deep_nat_pct']:.1f}%",
                deep_width,
                "is-teal",
                f"{dept_prefix}{p['distinct_total']} laws &amp; regulations, {p['deep_articles']:,} articles, and "
                f"{p['deep_checks']:,} machine-verified rule logic checks ({p['distinct_national']} / {p['live_laws']} "
                f"national laws, {p['distinct_ji']} judicial interpretations, {p['distinct_admin']} administrative "
                f"regulations, and {p['distinct_local']} departmental &amp; local rules)",
            )
        )

        triage_core = (
            f"{p['total_confirmed_verified']} issues mathematically verified and confirmed "
            f"({p['confirmed_findings']} / {p['total_findings']} deep-audit items reviewed with {p['under_review_findings']} under review, "
            f"plus {p['national_proved']} proved across the {p['live_laws']}-law audit)"
        )
        triage_detail = (
            f"{triage_core}; {p['survived']} blind-screened candidates await legal-expert review "
            f"({p['high_pri']} high-priority), with {p['dismissed']} false alarms and intentional legislative "
            f"discretion already filtered out"
            if p["has_sem"]
            else triage_core
        )
        rows.append(
            (
                "Issues Found &amp; Expert Review",
                f"{p['core_reviewed_pct']}%",
                p["core_reviewed_pct"],
                "is-crimson",
                triage_detail,
            )
        )

    out = ['      <div class="progress-ledger">']
    for label, pct_label, width_num, cls, detail in rows:
        fill_cls = f"progress-ledger-fill {cls}".strip()
        out.append('        <div class="progress-ledger-row">')
        out.append(f'          <div class="progress-ledger-label">{label}</div>')
        out.append('          <div class="progress-ledger-body">')
        out.append('            <div class="progress-ledger-meter">')
        out.append(
            f'              <div class="progress-ledger-track" aria-hidden="true"><span class="{fill_cls}" style="width:{width_num}%"></span></div>'
        )
        out.append(f'              <span class="progress-ledger-pct">{pct_label}</span>')
        out.append("            </div>")
        out.append(f'            <p class="progress-ledger-detail">{detail}</p>')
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


def _git_show_optional(root: Path, rev: str, rel: str) -> str | None:
    try:
        return subprocess.check_output(["git", "show", f"{rev}:{rel}"], cwd=root).decode("utf-8")
    except subprocess.CalledProcessError:
        return None


def _check_isolated_generated_file(
    root: Path, rel: str, expected: str, *, base: str | None, fix_flag: str
) -> None:
    path = root / rel
    if not path.exists():
        raise FileNotFoundError(f"Missing generated target: {rel}")
    current = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    if base:
        previous = _git_show_optional(root, base, rel)
        if previous is not None:
            previous_norm = previous.replace("\r\n", "\n")
            if current != previous_norm and current != expected:
                raise ValueError(
                    f"Restore base {rel} or regenerate the complete file with {fix_flag}"
                )


def check_topic(root: Path = ROOT, *, base: str | None = None) -> int:
    """Verify generated registries, AxiomAudit, sharded mappings, and dashboard snapshots in isolation.

    Topic PRs never need to edit global conflict hotspots (`CnLaw.lean`, `CnLaw/AxiomAudit.lean`,
    `docs/{,en/}legal-mapping.md`, or the six dashboard snapshot blocks). When `--base` is passed,
    each global generated file/block must either stay unchanged from base or match a complete fresh
    regeneration.
    """
    expected_imports = render_cnlaw_root(root)
    if render_cnlaw_root(root) != expected_imports:
        raise ValueError("Non-deterministic CnLaw.lean generation")
    _check_isolated_generated_file(
        root, "CnLaw.lean", expected_imports, base=base, fix_flag="--sync-imports"
    )

    expected_audit = render_axiom_audit(root)
    if render_axiom_audit(root) != expected_audit:
        raise ValueError("Non-deterministic CnLaw/AxiomAudit.lean generation")
    if (root / "CnLaw" / "AxiomAudit.lean").exists():
        _check_isolated_generated_file(
            root, "CnLaw/AxiomAudit.lean", expected_audit, base=base, fix_flag="--sync-audit"
        )

    for rel, lang in (("docs/legal-mapping.md", "zh"), ("docs/en/legal-mapping.md", "en")):
        mapping_path = root / rel
        if not mapping_path.exists():
            continue
        cur_text = mapping_path.read_text(encoding="utf-8").replace("\r\n", "\n")
        expected_mapping = render_legal_mapping(root, lang=lang)
        # Verify idempotence on the rendered mapping text (including when markers are auto-appended).
        if replace_mapping_shards_block(
            expected_mapping, assemble_mapping_shards(root, lang=lang), rel
        ) != expected_mapping:
            raise ValueError(f"Non-deterministic mapping assembly for {rel}")
        if base and (MAPPING_SHARDS_START in cur_text or MAPPING_SHARDS_END in cur_text):
            prev_text = _git_show_optional(root, base, rel)
            if prev_text is not None and MAPPING_SHARDS_START in prev_text and MAPPING_SHARDS_END in prev_text:
                prev_norm = prev_text.replace("\r\n", "\n")
                prev_block = split_block(prev_norm, MAPPING_SHARDS_START, MAPPING_SHARDS_END, rel)[1]
                cur_block = split_block(cur_text, MAPPING_SHARDS_START, MAPPING_SHARDS_END, rel)[1]
                exp_block = split_block(expected_mapping, MAPPING_SHARDS_START, MAPPING_SHARDS_END, rel)[1]
                if cur_block != prev_block and cur_block != exp_block:
                    raise ValueError(
                        f"Restore base mapping-shards block in {rel} or regenerate with --sync-mapping"
                    )

    metrics = collect_live_metrics(root)
    snapshots = render_snapshots(root, metrics, base=base)
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for rel, text in snapshots.items():
            (stage / rel).parent.mkdir(parents=True, exist_ok=True)
            (stage / rel).write_text(text, encoding="utf-8", newline="\n")
        if render_snapshots(stage, metrics) != snapshots:
            raise ValueError("Non-deterministic status snapshots")
    print("Registries, AxiomAudit, sharded mappings, and status snapshots regenerate cleanly in isolation.")
    return 0


def sync_file(path: Path, expected: str, *, check: bool) -> bool:
    current = path.read_text(encoding="utf-8").replace("\r\n", "\n") if path.exists() else ""
    if current == expected:
        return True
    if check:
        print(f"OUT OF SYNC: {path}", file=sys.stderr)
        return False
    path.write_text(expected, encoding="utf-8", newline="\n")
    print(f"Updated {path}")
    return True


def run_sync(
    *,
    sync_imports: bool = False,
    sync_audit: bool = False,
    sync_mapping: bool = False,
    sync_status: bool = False,
    check: bool = False,
    root: Path = ROOT,
) -> int:
    ok = True
    if sync_imports:
        ok &= sync_file(root / "CnLaw.lean", render_cnlaw_root(root), check=check)

    if sync_audit:
        ok &= sync_file(root / "CnLaw" / "AxiomAudit.lean", render_axiom_audit(root), check=check)

    if sync_mapping:
        for rel, lang in (("docs/legal-mapping.md", "zh"), ("docs/en/legal-mapping.md", "en")):
            if (root / rel).exists():
                ok &= sync_file(root / rel, render_legal_mapping(root, lang=lang), check=check)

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
    parser.add_argument("--sync-audit", action="store_true", help="Regenerate CnLaw/AxiomAudit.lean")
    parser.add_argument("--sync-mapping", action="store_true", help="Assemble docs/{,en/}legal-mapping.md from shards")
    parser.add_argument("--sync-status", action="store_true", help="Regenerate STATUS.md, README, and portal blocks")
    parser.add_argument("--all", action="store_true", help="Run --sync-imports, --sync-audit, --sync-mapping, and --sync-status")
    parser.add_argument("--check", action="store_true", help="Fail without writing if any file is out of sync")
    parser.add_argument(
        "--check-topic",
        action="store_true",
        help="Validate registries, AxiomAudit, mappings, and snapshots in isolation for topic PRs",
    )
    parser.add_argument("--base", help="Base commit SHA for detecting partial edits to global generated blocks in PRs")
    args = parser.parse_args()
    if args.base and (not args.check_topic or not re.fullmatch(r"[a-f0-9]{40}", args.base)):
        parser.error("--base requires --check-topic and a full commit SHA")
    if args.check_topic:
        if args.all or args.sync_status or args.sync_imports or args.sync_audit or args.sync_mapping or args.check:
            parser.error("--check-topic must be used alone")
        return check_topic(base=args.base)
    any_explicit = args.sync_imports or args.sync_audit or args.sync_mapping or args.sync_status
    do_imports = args.all or args.sync_imports or (not any_explicit)
    do_audit = args.all or args.sync_audit or (not any_explicit)
    do_mapping = args.all or args.sync_mapping or (not any_explicit)
    do_status = args.all or args.sync_status or (not any_explicit)
    return run_sync(
        sync_imports=do_imports,
        sync_audit=do_audit,
        sync_mapping=do_mapping,
        sync_status=do_status,
        check=args.check,
    )


if __name__ == "__main__":
    raise SystemExit(main())
