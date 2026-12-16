#!/usr/bin/env python3
"""Guardrail against silently hardcoding statutory month/year periods as fixed day counts.

Checks newly added or modified `CnLaw/Semantics/**/*.lean` code lines for fixed-day
approximations (90 / 180 / 365 / 730 / 1095 / 1825 days) paired with statutory
month/year text (e.g., "六个月", "一年", "五年") on a per-declaration basis when
the declaration does not cite a literal statutory day count (e.g., Company Law
"连续一百八十日以上") and is not explicitly annotated with
`-- time-period-approx-ok: <reason>`. Importing `CnLaw.Kernel.TimePeriod` does not
waive unannotated fixed-day approximations elsewhere in the same file.
Simple 30-day month and 365-day year products are advisory only.

Usage:
  python scripts/check_time_period_hygiene.py --check-topic --base origin/main
  python scripts/check_time_period_hygiene.py --inventory
  python scripts/check_time_period_hygiene.py --files CnLaw/Semantics/.../Foo.lean
"""
from __future__ import annotations

import argparse
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

APPROVAL_MARKER_RE = re.compile(r"--\s*time-period-approx-ok\s*:\s*(\S.*)")
RAW_STRING_RE = re.compile(r'''(?<![\w'.])r(#+)"''')
CHAR_RE = re.compile(r"""(?<![\w'])'(?:[^'\\]|\\.)'""")
QUOTED_ID_RE = re.compile(r"«[^»]*»")
STATUTORY_SOURCE_RE = re.compile(r"第\s*[\d一二三四五六七八九十百千万零〇]+\s*条|法条|原文|明文")
APPROXIMATION_RE = re.compile(r"近似|折算|换算|粗算|暂按|估算|约为|approx", re.IGNORECASE)
MODEL_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    rf"(def|abbrev|structure|instance)\b(?:\s+([A-Za-z_][A-Za-z0-9_']*|{QUOTED_ID_RE.pattern}))?"
)
NON_MODEL_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|example|inductive|class|axiom|opaque|namespace|section|end)\b"
)
STANDALONE_ATTR_LINE_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)+$")

# (fixed_days, statutory month/year pattern, literal-days statutory pattern, human label)
# Accept Arabic day counts only with an explicit local statutory reference (see scan_source).
PERIOD_RULES: tuple[tuple[int, re.Pattern[str], re.Pattern[str], str], ...] = (
    (
        90,
        re.compile(r"(?:三个月|3\s*个月|三个自然月)"),
        re.compile(r"(?:九十日|九十天)"),
        "3 months vs 90 days (Gregorian span is 89–92 days)",
    ),
    (
        180,
        re.compile(r"(?:六个月|6\s*个月|六个自然月|半年)"),
        re.compile(r"(?:一百八十日|一百八十天)"),
        "6 months vs 180 days (Gregorian span is 181–184 days, never 180)",
    ),
    (
        365,
        re.compile(r"(?:一年|1\s*年|一周年)"),
        re.compile(r"(?:三百六十五日|三百六十五天)"),
        "1 year vs 365 days (Gregorian span is 365–366 days across leap years)",
    ),
    (
        730,
        re.compile(r"(?:二年|两年|2\s*年)"),
        re.compile(r"(?:七百三十日|七百三十天)"),
        "2 years vs 730 days (Gregorian span is 730–731 days across leap years)",
    ),
    (
        1095,
        re.compile(r"(?:三年|3\s*年)"),
        re.compile(r"(?:一千零九十五日|一千零九十五天)"),
        "3 years vs 1095 days (Gregorian span is 1095–1096 days across leap years)",
    ),
    (
        1825,
        re.compile(r"(?:五年|5\s*年)"),
        re.compile(r"(?:一千八百二十五日|一千八百二十五天)"),
        "5 years vs 1825 days (Gregorian span is 1825–1827 days across leap years)",
    ),
)

TIME_CONTEXT_RE = re.compile(
    r"(?:day|days|date|period|limit|limitation|window|expiry|expire|deadline|cutoff|"
    r"timeout|duration|grace|notice|retention|suspension|prescrip|"
    r"revocat|retrial|cooling|avoidance|guarantee|preempt|(?<![\w'])elapsed(?![\w']))",
    re.IGNORECASE,
)
# Restrict these cues to the declaration itself: feeForSixMonths and
# elapsedMonths do not mean the constant is a number of days.
PERIOD_NAME_RE = re.compile(r"(?:three|six|half|one|two|five)_?(?:months?|years?)", re.IGNORECASE)
MONTH_UNIT_COMPARE_RE = re.compile(
    r"\bmonths?\b\s*(?:≤|<=|<|≥|>=|>|==|=)\s*(90|180)\b|"
    r"\b(90|180)\b\s*(?:≤|<=|<|≥|>=|>|==|=)\s*\bmonths?\b",
    re.IGNORECASE,
)
DAY_ARITH_RE = re.compile(r"[+\-]\s*(90|180|365|730|1095|1825)\b|\b(90|180|365|730|1095|1825)\s*[+\-]")
NUMBER_RE = re.compile(r"(?<![A-Za-z0-9_'])(90|180|365|730|1095|1825)(?![A-Za-z0-9_'])")


# Only explicit month/year conversions, not arbitrary constant expressions.
# Both operands must be standalone numerals, not suffixes of Lean identifiers.
DAY_PRODUCT_RE = re.compile(
    r"(?<![\w'.])(3|6|30|2|5|365)\s*\*\s*(3|6|30|2|5|365)(?![\w'.])"
)


@dataclass(frozen=True)
class Finding:
    path: str
    line: int
    decl_name: str
    days: int
    label: str
    snippet: str
    approved_reason: str | None = None
    advisory_only: bool = False


def lean_lines(source: str) -> Iterator[tuple[str, str, str | None]]:
    """Keep code positions, local documentation and real line-comment approvals separate."""
    depth = 0
    string_end = ""
    # One brace depth per nested s!"…" string: 0 in its text, >0 in a {term}.
    # Terms can contain strings and comments of their own.
    interpolations: list[int] = []
    after_bang = False
    for line in source.splitlines():
        code = list(line)
        comments: list[str] = []
        approval = None
        i = 0
        while i < len(line):
            start = i
            if depth:
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                elif line.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
                if not interpolations:
                    comments.append(line[start:i])
            elif string_end:
                if line.startswith(string_end, i):
                    if interpolations and interpolations[-1] == 0:
                        interpolations.pop()
                    i += len(string_end)
                    string_end = ""
                elif string_end == '"' and line[i] == "\\":
                    i = min(i + 2, len(line))
                elif interpolations and interpolations[-1] == 0 and line[i] == "{":
                    interpolations[-1] = 1
                    string_end = ""
                    i += 1
                else:
                    i += 1
            elif line.startswith("/-", i):
                depth = 1
                if not interpolations:
                    comments.append(" /-")
                i += 2
            elif line.startswith("--", i):
                if not interpolations:
                    comments.append(" " + line[i:])
                    marker = APPROVAL_MARKER_RE.match(line, i)
                    if marker:
                        approval = marker.group(1).strip()
                i = len(line)
            elif line[i] == "«" and (ident := QUOTED_ID_RE.match(line, i)):
                i = ident.end()
                after_bang = False
                if not interpolations:
                    continue  # Preserve the name as time context, without lexing its contents.
            elif line[i] == '"' or line[i] == "«":
                if line[i] == '"' and after_bang:
                    interpolations.append(0)
                after_bang = False
                string_end = '"' if line[i] == '"' else "»"
                i += 1
            elif line[i] == "r" and (raw := RAW_STRING_RE.match(line, i)):
                string_end = '"' + raw.group(1)
                i = raw.end()
            elif line[i] == "'" and (char := CHAR_RE.match(line, i)):
                i = char.end()
            else:
                if not line[i].isspace():
                    after_bang = line[i] == "!"
                i += 1
                if not interpolations:
                    continue
                if line[start] == "{":
                    interpolations[-1] += 1
                elif line[start] == "}":
                    interpolations[-1] -= 1
                    if interpolations[-1] == 0:
                        string_end = '"'
            code[start:i] = " " * (i - start)
        yield "".join(code), "".join(comments), approval


def scan_source(rel_path: str, source: str, target_lines: set[int] | None = None) -> list[Finding]:
    """Scan a Lean Semantics module for fixed-day approximations of month/year periods."""
    active_rules = [
        (days, month_year_re, literal_days_re, label)
        for days, month_year_re, literal_days_re, label in PERIOD_RULES
        if month_year_re.search(source)
    ]
    if not active_rules:
        return []
    rule_by_days = {
        days: (month_year_re, literal_days_re, label)
        for days, month_year_re, literal_days_re, label in active_rules
    }

    findings: list[Finding] = []

    current_kind: str | None = None
    current_name: str = ""
    decl_approved: str | None = None
    pending_approval: str | None = None
    pending_doc_lines: list[str] = []
    decl_context_lines: list[str] = []
    decl_doc = ""

    for lineno, (code, comment, line_approved) in enumerate(lean_lines(source), start=1):
        non_model_match = NON_MODEL_DECL_START_RE.match(code)
        model_match = None if non_model_match else MODEL_DECL_START_RE.match(code)

        if non_model_match:
            current_kind = non_model_match.group(1)
            current_name = ""
            decl_approved = None
            pending_approval = None
            pending_doc_lines = []
            decl_context_lines = []
            continue
        if model_match:
            current_kind = model_match.group(1)
            current_name = model_match.group(2) or f"<{current_kind}>"
            decl_approved = line_approved or pending_approval
            pending_approval = None
            decl_doc = "\n".join(pending_doc_lines)
            decl_context_lines = [decl_doc, comment]
            pending_doc_lines = []
        elif STANDALONE_ATTR_LINE_RE.match(code):
            # Standalone attribute lines (e.g. `@[simp]` on its own line) attach to the
            # immediately following declaration, so preserve pending docs and opt-out markers.
            if line_approved:
                pending_approval = line_approved
            pending_doc_lines.append(comment)
            continue
        elif not code.strip():
            if line_approved:
                pending_approval = line_approved
            if comment.strip():
                pending_doc_lines.append(comment)
                if current_kind in {"def", "abbrev", "structure", "instance"}:
                    decl_context_lines.append(comment)
            else:
                # Blank line resets detached pending annotations/docstrings for the next decl.
                pending_doc_lines = []
                pending_approval = None
            continue
        else:
            pending_approval = None
            pending_doc_lines = []
            if current_kind in {"def", "abbrev", "structure", "instance"}:
                decl_context_lines.append(comment)

        if current_kind not in {"def", "abbrev", "structure", "instance"}:
            continue
        if target_lines is not None and lineno not in target_lines:
            continue

        # Exempt occurrences before deduplicating values: months ≤ 180 and
        # days ≤ 180 can appear in the very same expression.
        numeric_code = QUOTED_ID_RE.sub(" ", code)
        month_offsets = {m.start(1) if m[1] else m.start(2) for m in MONTH_UNIT_COMPARE_RE.finditer(numeric_code)}
        products = set()
        factor_offsets = set()
        for product in DAY_PRODUCT_RE.finditer(numeric_code):
            days = int(product[1]) * int(product[2])
            if days in {n for n, *_ in PERIOD_RULES}:
                products.add(days)
                factor_offsets.update((product.start(1), product.start(2)))
        # A 365 factor in a two-year product is not a one-year literal. A
        # separate literal on the same line still takes precedence over advice.
        matched_numbers = {
            int(m[1]) for m in NUMBER_RE.finditer(numeric_code)
            if m.start() not in month_offsets and m.start() not in factor_offsets
        }
        relevant = sorted((matched_numbers | products) & rule_by_days.keys())
        if not relevant:
            continue

        # Require time/period context on the line or enclosing declaration name,
        # or direct day arithmetic (+/- N), to avoid flagging monetary/ratio constants.
        has_context = (
            bool(PERIOD_NAME_RE.fullmatch(current_name))
            or bool(TIME_CONTEXT_RE.search(current_name))
            or bool(TIME_CONTEXT_RE.search(code))
            or bool(DAY_ARITH_RE.search(numeric_code))
        )
        if not has_context:
            continue

        decl_context = "\n".join(decl_context_lines)
        approved = line_approved or decl_approved
        for days in relevant:
            month_year_re, literal_days_re, label = rule_by_days[days]
            # A separate provision can activate a rule for the module. Require
            # local evidence of literal days; a bare "90 天" or an approximation
            # note is insufficient. Mixed units stay visible for review.
            if not month_year_re.search(decl_context) and not APPROXIMATION_RE.search(decl_context):
                if literal_days_re.search(decl_context):
                    continue
                if STATUTORY_SOURCE_RE.search(decl_doc) and re.search(rf"(?<!\d){days}\s*[日天]", decl_doc):
                    continue
            findings.append(
                Finding(
                    path=rel_path,
                    line=lineno,
                    decl_name=current_name,
                    days=days,
                    label=label,
                    snippet=code.strip()[:100],
                    approved_reason=approved,
                    advisory_only=days not in matched_numbers,
                )
            )
    return findings


def added_lines_by_file(base: str) -> dict[str, set[int]]:
    """Collect newly added/modified line numbers under CnLaw/Semantics/ vs base."""
    diff = subprocess.check_output(
        [
            "git",
            "diff",
            "--unified=0",
            "--diff-filter=ACMR",
            base,
            "HEAD",
            "--",
            "CnLaw/Semantics",
        ],
        cwd=ROOT,
        text=True,
        encoding="utf-8",
    )
    changed: dict[str, set[int]] = {}
    current_file: str | None = None
    hunk_re = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
    for line in diff.splitlines():
        if line.startswith("+++ b/"):
            candidate = line[6:]
            current_file = candidate if candidate.endswith(".lean") else None
            if current_file is not None:
                changed.setdefault(current_file, set())
        elif current_file is not None and line.startswith("@@ "):
            m = hunk_re.match(line)
            if m:
                start = int(m.group(1))
                count = int(m.group(2)) if m.group(2) is not None else 1
                for ln in range(start, start + count):
                    changed[current_file].add(ln)
    return {k: v for k, v in changed.items() if v}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--check-topic",
        action="store_true",
        help="fail on newly added/modified fixed-day approximations vs --base (no-op without --base)",
    )
    mode.add_argument(
        "--inventory",
        action="store_true",
        help="advisory scan of all existing CnLaw/Semantics/**/*.lean modules",
    )
    mode.add_argument(
        "--files",
        nargs="+",
        help="check specific Lean files (fails on unapproved findings)",
    )
    parser.add_argument("--base", help="Git base commit/ref for --check-topic")
    args = parser.parse_args(argv)

    findings: list[Finding] = []
    scanned_files = 0

    if args.check_topic:
        if not args.base:
            print("Time-period hygiene check skipped (no --base provided; push/main mode).")
            return 0
        changed = added_lines_by_file(args.base)
        if not changed:
            print("Time-period hygiene check passed (no modified CnLaw/Semantics/*.lean lines).")
            return 0
        for rel_path, lines in sorted(changed.items()):
            full_path = ROOT / rel_path
            if not full_path.is_file():
                continue
            scanned_files += 1
            findings.extend(scan_source(rel_path, full_path.read_text(encoding="utf-8"), lines))
    elif args.inventory:
        for full_path in sorted((ROOT / "CnLaw/Semantics").rglob("*.lean")):
            rel_path = full_path.relative_to(ROOT).as_posix()
            scanned_files += 1
            findings.extend(scan_source(rel_path, full_path.read_text(encoding="utf-8")))
    else:
        for raw_path in args.files:
            full_path = Path(raw_path)
            if not full_path.is_absolute():
                full_path = ROOT / full_path
            if not full_path.is_file():
                raise FileNotFoundError(f"File not found: {raw_path}")
            rel_path = full_path.resolve().relative_to(ROOT.resolve()).as_posix()
            scanned_files += 1
            findings.extend(scan_source(rel_path, full_path.read_text(encoding="utf-8")))

    unapproved = [f for f in findings if f.approved_reason is None and not f.advisory_only]
    products = [f for f in findings if f.approved_reason is None and f.advisory_only]
    approved = [f for f in findings if f.approved_reason is not None]

    for f in approved:
        print(
            f"ADVISORY {f.path}:{f.line} ({f.decl_name}): fixed-day {f.days} "
            f"[{f.label}] explicitly annotated ({f.approved_reason})"
        )
    for f in products:
        print(
            f"ADVISORY {f.path}:{f.line} ({f.decl_name}): possible fixed-day product {f.days} "
            f"[{f.label}] -> {f.snippet}"
        )
    for f in unapproved:
        tag = "DEBT" if args.inventory else "ERROR"
        print(
            f"{tag} {f.path}:{f.line} ({f.decl_name}): fixed-day {f.days} "
            f"[{f.label}] -> {f.snippet}"
        )

    if unapproved and not args.inventory:
        print(
            "\nTime-period hygiene check FAILED: "
            f"{len(unapproved)} unapproved fixed-day approximation(s) across {scanned_files} file(s).\n"
            "Fix: import `CnLaw.Kernel.TimePeriod` and use `Ymd` + `PeriodSpec.months`/`.years` + "
            "`computePeriodEnd` (see `CnLaw/Semantics/Shared/StatutoryTimePeriodBridge.lean`), "
            "or document an intentional approximation with `-- time-period-approx-ok: <reason>`."
        )
        return 1

    print(
        f"Time-period hygiene check passed ({scanned_files} file(s) scanned, "
        f"{len(unapproved)} {'legacy debt item(s)' if args.inventory else 'blocking issue(s)'}, "
        f"{len(approved)} explicitly annotated, {len(products)} product hint(s))."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
