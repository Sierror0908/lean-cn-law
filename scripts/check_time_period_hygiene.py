#!/usr/bin/env python3
"""Guardrail against silently hardcoding statutory month/year periods as fixed day counts.

Checks newly added or modified `CnLaw/Semantics/**/*.lean` code lines for fixed-day
approximations (90 / 180 / 365 / 730 / 1095 / 1825 days) paired with statutory
month/year text (e.g., "六个月", "一年", "五年") on a per-declaration basis when
the declaration does not cite a literal statutory day count (e.g., Company Law
"连续一百八十日以上") and is not explicitly annotated with
`-- time-period-approx-ok: <reason>`. Importing `CnLaw.Kernel.TimePeriod` does not
waive unannotated fixed-day approximations elsewhere in the same file.

Usage:
  python scripts/check_time_period_hygiene.py --check-topic --base origin/main
  python scripts/check_time_period_hygiene.py --inventory
  python scripts/check_time_period_hygiene.py --files CnLaw/Semantics/.../Foo.lean
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

APPROVAL_MARKER_RE = re.compile(r"--\s*time-period-approx-ok\s*:\s*(\S.+)")
MODEL_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(def|abbrev|structure|instance)\b(?:\s+([A-Za-z_][A-Za-z0-9_']*))?"
)
NON_MODEL_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|example|inductive|class|axiom|opaque|namespace|section|end)\b"
)
STANDALONE_ATTR_LINE_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)+$")

# (fixed_days, statutory month/year pattern, literal-days statutory pattern, human label)
# Note: PRC statutes write literal statutory day counts in Chinese numerals
# (e.g., "连续一百八十日以上", "九十日内"), whereas approximation comments write
# Arabic digits like "按 180 日近似" or "365 日近似". Matching Chinese statutory
# day forms avoids letting an approximation note mask itself as a literal-day statute.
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
    r"revocat|retrial|cooling|avoidance|guarantee|preempt)",
    re.IGNORECASE,
)
MONTH_UNIT_COMPARE_RE = re.compile(
    r"\bmonths?\b\s*(?:≤|<=|<|≥|>=|>|==|=)\s*(?:90|180)\b|"
    r"\b(?:90|180)\b\s*(?:≤|<=|<|≥|>=|>|==|=)\s*\bmonths?\b",
    re.IGNORECASE,
)
DAY_ARITH_RE = re.compile(r"[+\-]\s*(90|180|365|730|1095|1825)\b|\b(90|180|365|730|1095|1825)\s*[+\-]")
NUMBER_RE = re.compile(r"(?<![A-Za-z0-9_'])(90|180|365|730|1095|1825)(?![A-Za-z0-9_'])")


@dataclass(frozen=True)
class Finding:
    path: str
    line: int
    decl_name: str
    days: int
    label: str
    snippet: str
    approved_reason: str | None = None


def strip_lean_comments_and_strings(source: str) -> list[str]:
    """Return per-line code text with Lean comments and string literals blanked out."""
    out_chars: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out_chars.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out_chars.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out_chars.append("\n")
                i += 1
            else:
                out_chars.append(" ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out_chars.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
            elif ch == '"':
                in_string = False
                out_chars.append(" ")
                i += 1
            elif ch == "\n":
                out_chars.append("\n")
                i += 1
            else:
                out_chars.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out_chars.extend((" ", " "))
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out_chars.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out_chars.append(" ")
            i += 1
        else:
            out_chars.append(ch)
            i += 1
    return "".join(out_chars).splitlines()


def scan_source(rel_path: str, source: str, target_lines: set[int] | None = None) -> list[Finding]:
    """Scan a Lean Semantics module for fixed-day approximations of month/year periods."""
    raw_lines = source.splitlines()
    code_lines = strip_lean_comments_and_strings(source)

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

    for lineno, (raw, code) in enumerate(zip(raw_lines, code_lines), start=1):
        marker = APPROVAL_MARKER_RE.search(raw)
        line_approved = marker.group(1).strip() if marker else None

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
            decl_context_lines = [*pending_doc_lines, raw]
            pending_doc_lines = []
        elif STANDALONE_ATTR_LINE_RE.match(code):
            # Standalone attribute lines (e.g. `@[simp]` on its own line) attach to the
            # immediately following declaration, so preserve pending docs and opt-out markers.
            if line_approved:
                pending_approval = line_approved
            pending_doc_lines.append(raw)
            continue
        elif not code.strip():
            if line_approved:
                pending_approval = line_approved
            if raw.strip():
                pending_doc_lines.append(raw)
                if current_kind in {"def", "abbrev", "structure", "instance"}:
                    decl_context_lines.append(raw)
            else:
                # Blank line resets detached pending annotations/docstrings for the next decl.
                pending_doc_lines = []
                pending_approval = None
            continue
        else:
            pending_approval = None
            pending_doc_lines = []
            if current_kind in {"def", "abbrev", "structure", "instance"}:
                decl_context_lines.append(raw)

        if current_kind not in {"def", "abbrev", "structure", "instance"}:
            continue
        if target_lines is not None and lineno not in target_lines:
            continue

        matched_numbers = {int(m.group(1)) for m in NUMBER_RE.finditer(code)}
        relevant = sorted(n for n in matched_numbers if n in rule_by_days)
        if not relevant:
            continue

        if MONTH_UNIT_COMPARE_RE.search(code):
            continue

        # Require time/period context on the line or enclosing declaration name,
        # or direct day arithmetic (+/- N), to avoid flagging monetary/ratio constants.
        has_context = (
            bool(TIME_CONTEXT_RE.search(current_name))
            or bool(TIME_CONTEXT_RE.search(code))
            or bool(DAY_ARITH_RE.search(code))
        )
        if not has_context:
            continue

        decl_context = "\n".join(decl_context_lines)
        approved = line_approved or decl_approved
        for days in relevant:
            month_year_re, literal_days_re, label = rule_by_days[days]
            # Exempt a declaration as a literal-day statutory rule ONLY when its own
            # declaration/doc context explicitly cites the Chinese literal-day wording
            # (e.g., "连续一百八十日以上") without citing the conflicting month/year unit.
            # Mixed-unit files therefore cannot hide a month/year approximation behind
            # an unrelated literal-day provision elsewhere in the same file.
            if literal_days_re.search(decl_context) and not month_year_re.search(decl_context):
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

    unapproved = [f for f in findings if f.approved_reason is None]
    approved = [f for f in findings if f.approved_reason is not None]

    for f in approved:
        print(
            f"ADVISORY {f.path}:{f.line} ({f.decl_name}): fixed-day {f.days} "
            f"[{f.label}] explicitly annotated ({f.approved_reason})"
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
        f"{len(approved)} explicitly annotated)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
