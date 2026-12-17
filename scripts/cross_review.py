#!/usr/bin/env python3
"""Merge public cross-review annotations into review_exchange results and a replay record."""
from __future__ import annotations

import argparse
from hashlib import sha256
import io
import json
from pathlib import Path
import platform
import re

import review_exchange as exchange


SCHEMA = "cross-review/1"
TOOL = "交叉审查（自报）"
TEXT_FIELDS = ("id", "key", "role", "model", "prompt_version", "reason")
LIST_FIELDS = (
    ("premises", "前提"),
    ("arguments", "论据"),
    ("counterexamples", "反例"),
    ("objections", "异议"),
    ("open_questions", "待核问题"),
    ("sources", "来源"),
)
FIELDS = {
    *TEXT_FIELDS, *(field for field, _ in LIST_FIELDS), "participant", "round", "assessment",
}


def text(value):
    return isinstance(value, str) and bool(value.strip())


def invalid_constant(value):
    raise ValueError(f"invalid JSON number {value}")


def records(raw, name):
    lines = io.StringIO(raw.decode("utf-8-sig"), newline=None)
    for number, line in enumerate(lines, 1):
        try:
            row = json.loads(line, object_pairs_hook=exchange.unique_fields,
                             parse_constant=invalid_constant)
            if not isinstance(row, dict):
                raise ValueError("expected an object")
        except ValueError as exc:
            raise ValueError(f"{name} line {number}: {exc}") from exc
        yield number, row


def question_batch(raw):
    batch = {}
    for number, row in records(raw, "questions"):
        rid = row.get("id")
        choices = exchange.PAIR if row.get("sides") else exchange.SINGLE
        if (not text(rid) or not text(row.get("key")) or row.get("choices") != choices
                or row.get("question_url") != "https://lean-cn-law.com/review.html#" + rid):
            raise ValueError(f"questions line {number}: expected a review_exchange export")
        if rid in batch:
            raise ValueError(f"questions line {number}: duplicate id")
        batch[rid] = row
    if not batch:
        raise ValueError("questions is empty")
    return batch


def annotations_by_question(raw, batch, roster, round_number):
    by_question = {rid: {} for rid in batch}
    annotations = []
    for number, row in records(raw, "annotations"):
        try:
            if row.keys() - {"model_snapshot"} != FIELDS:
                raise ValueError("unexpected or missing annotation fields")
            for field in TEXT_FIELDS:
                if not text(row[field]):
                    raise ValueError(f"{field} must be a non-empty string")
            for field, _ in LIST_FIELDS:
                if not isinstance(row[field], list) or not all(map(text, row[field])):
                    raise ValueError(f"{field} must be a list of non-empty strings")
            snapshot = row.get("model_snapshot")
            if snapshot is not None and not text(snapshot):
                raise ValueError("model_snapshot must be a non-empty string or null")
            if type(row["round"]) is not int or row["round"] != round_number:
                raise ValueError("wrong round")
            rid = row["id"]
            if rid not in batch or row["key"] != batch[rid]["key"]:
                raise ValueError("unknown question id or stale question key")
            participant = row["participant"]
            if not isinstance(participant, str) or participant not in roster:
                raise ValueError("participant outside the declared roster")
            if participant in by_question[rid]:
                raise ValueError("duplicate participant for this question")
            assessment = row["assessment"]
            if not isinstance(assessment, str) or assessment not in batch[rid]["choices"]:
                raise ValueError("invalid assessment for this question")
        except ValueError as exc:
            raise ValueError(f"annotations line {number}: {exc}") from exc
        by_question[rid][participant] = row
        annotations.append(row)

    for rid, opinions in by_question.items():
        missing = roster - opinions.keys()
        if missing:
            raise ValueError(f"question {rid}: missing annotations from {', '.join(sorted(missing))}")
    return by_question, annotations


def inline(value):
    """Keep displayed text on its attributed line. The replay stores the original."""
    return " ⏎ ".join(value.splitlines())


def handoff(packet, opinions):
    choices = {row["assessment"] for row in opinions}
    issues = []
    if len(choices) > 1:
        issues.append("所选判断不同")
    if any(row["objections"] for row in opinions):
        issues.append("有明确异议")
    if any(row["counterexamples"] for row in opinions):
        issues.append("有反例待核")
    if any(row["open_questions"] for row in opinions):
        issues.append("有未决问题")
    if any(not row["sources"] for row in opinions):
        issues.append("有意见未列出来源")
    if "unknown" in choices:
        issues.append("有意见待补材料")

    assessment = "unknown" if issues else opinions[0]["assessment"]
    parts = ["待核事项：" + "、".join(issues) if issues else "所选判断一致，仍需人工核对依据。"]
    for row in opinions:
        parts.append(f"\n[{row['participant']} / {inline(row['role'])}] "
                     f"{packet['choices'][row['assessment']]}（{row['assessment']}）")
        parts.append(f"理由 · {inline(row['reason'])}")
        for field, label in LIST_FIELDS:
            parts.extend(f"{label} · {inline(value)}" for value in row[field])
    sources = dict.fromkeys(source for row in opinions for source in row["sources"])
    result = dict(id=packet["id"], key=packet["key"], assessment=assessment,
                  reason="\n".join(parts), sources=list(map(inline, sources)))
    try:
        # Apply the existing pilot note size and result checks before emitting files.
        exchange.note(packet, result, TOOL)
    except ValueError as exc:
        raise ValueError(f"question {packet['id']}: {exc}") from exc
    return result


def merge(questions, annotations, participants, round_number):
    if (len(participants) < 2 or len(set(participants)) != len(participants)
            or any(not re.fullmatch(r"[a-z0-9][a-z0-9_-]*", value) for value in participants)):
        raise ValueError("declare at least two unique anonymous participant IDs (lowercase ASCII)")
    if round_number < 1:
        raise ValueError("round must be positive")
    batch = question_batch(questions)
    roster = set(participants)
    grouped, original = annotations_by_question(annotations, batch, roster, round_number)
    results = [handoff(packet, [grouped[rid][name] for name in participants])
               for rid, packet in batch.items()]
    return results, original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("questions", type=Path, help="review_exchange export JSONL")
    parser.add_argument("annotations", type=Path, help="Public annotations JSONL")
    parser.add_argument("--participant", action="append", required=True, help="Anonymous ID; repeat in roster order")
    parser.add_argument("--round", type=int, default=1, help="Round shared by all annotations (default: 1)")
    parser.add_argument("-o", "--output", required=True, type=Path, help="New directory for results.jsonl and replay.json")
    args = parser.parse_args()
    output = args.output
    try:
        questions = args.questions.read_bytes()
        annotations = args.annotations.read_bytes()
        results, original = merge(questions, annotations, args.participant, args.round)
        canonical = exchange.build_review.canonical
        results_bytes = ("\n".join(map(canonical, results)) + "\n").encode("utf-8")
        replay = {
            "schema": SCHEMA,
            "python": platform.python_version(),
            "round": args.round,
            "participants": args.participant,
            "import_tool": TOOL,
            "sha256": {
                "questions": sha256(questions).hexdigest(),
                "annotations": sha256(annotations).hexdigest(),
                "results": sha256(results_bytes).hexdigest(),
            },
            "annotations": original,
        }
        replay_bytes = (canonical(replay) + "\n").encode("utf-8")
        output.mkdir(parents=True)
        try:
            (output / "results.jsonl").write_bytes(results_bytes)
            (output / "replay.json").write_bytes(replay_bytes)
        except OSError:
            (output / "results.jsonl").unlink(missing_ok=True)
            (output / "replay.json").unlink(missing_ok=True)
            output.rmdir()
            raise
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(f"{len(results)} questions; {len(original)} annotations")


if __name__ == "__main__":
    main()
