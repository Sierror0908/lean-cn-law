#!/usr/bin/env python3
"""Exchange public questions and unverified research notes with local or external legal tools."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

import build_review

PAIR = dict(duty="义务与相应责任", exception="一般规定与例外", separate="适用情形不同",
            compatible="可以同时遵守", priority="有明确的优先规定", conflict="同一情形下疑似冲突",
            model="摘录或理解有误", unknown="材料不足")
SINGLE = dict(yes="原文支持", no="原文不支持", depends="取决于具体条件", unknown="材料不足")


def packets(data, focus="", kind=None):
    for group, rows in zip(build_review.GROUP_NAMES, data["groups"], strict=True):
        if kind and group != kind:
            continue
        for row in rows:
            if build_review.available(row, focus):
                yield {**row, "group": group, "choices": PAIR if row.get("sides") else SINGLE,
                       "question_url": "https://lean-cn-law.com/review.html#" + row["id"]}


def unique_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def indexed(lines, name):
    items = {}
    for n, line in enumerate(lines, 1):
        try:
            row = json.loads(line, object_pairs_hook=unique_fields)
            if not isinstance(row, dict) or not isinstance(row.get("id"), str) or not row["id"]:
                raise ValueError("expected object with id")
            if row["id"] in items:
                raise ValueError("duplicate id")
            items[row["id"]] = row
        except ValueError as exc:
            raise ValueError(f"{name} line {n}: {exc}") from exc
    if not items:
        raise ValueError(f"{name} is empty")
    return items


def source_shape(source):
    """Syntax only. A revision named by an external record is not a witness."""
    from review_proof_version import REPOSITORY
    return (isinstance(source, dict) and set(source) == {"repository", "revision"} and
            source["repository"] == REPOSITORY and isinstance(source["revision"], str) and
            re.fullmatch(r"[0-9a-f]{40}", source["revision"]) is not None)


def note(packet, result, tool):
    if (set(result) != {"id", "key", "assessment", "reason", "sources"} or
            result["id"] != packet["id"] or result["key"] != packet["key"]):
        raise ValueError("check result fields and key")
    choice, reason, sources = (result[k] for k in ("assessment", "reason", "sources"))
    if not isinstance(choice, str) or choice not in packet["choices"]:
        raise ValueError("invalid assessment for this question")
    if not isinstance(reason, str) or not reason.strip():
        raise ValueError("missing reason or open question")
    if not isinstance(sources, list) or any(not isinstance(s, str) or not s.strip() for s in sources):
        raise ValueError("expected a list of public references")
    if not sources and choice != "unknown":
        raise ValueError("without sources use unknown")
    text = "\n".join([f"【AI 待核】{tool} · {packet['choices'][choice]}", reason,
                      *[f"· {s}" for s in sources or ["尚无可核对的依据"]], packet["question_url"]])
    if len(text.encode("utf-16-le")) > 20000:
        raise ValueError("shorten the note to 10000 UTF-16 units")
    record = dict(id=packet["id"], key=packet["key"], preparation=text, choice="", reason="", finished=False)
    from review_proof_version import basis, required
    if "proofSource" in packet and not source_shape(packet["proofSource"]):
        raise ValueError("invalid reported proof source")
    if required(packet):
        record.update(edition=packet["edition"], basis=basis(packet))
        if "proofSource" in packet:
            record["sourceClaims"] = [dict(packet["proofSource"], files=list(packet["evidence"]["files"]), status="unverified")]
    return record


def same_packet(current, exported):
    """Only a source claim may differ for otherwise identical known evidence.

    This does not verify the exported revision. prepare() binds the result to
    the trusted current packet and retains external claims as unverified.
    """
    from review_proof_version import basis, known_version
    for packet in (current, exported):
        if "proofSource" in packet and not source_shape(packet["proofSource"]):
            return False
        version = packet.get("proofVersion")
        if "proofVersion" in packet and (not isinstance(version, dict) or
                (version.get("state") == "known" and not known_version(version))):
            return False
    if build_review.canonical(current) == build_review.canonical(exported):
        return True
    if build_review.canonical({k:v for k,v in current.items() if k != "proofSource"}) != build_review.canonical(
            {k:v for k,v in exported.items() if k != "proofSource"}):
        return False
    if not (source_shape(current.get("proofSource")) and source_shape(exported.get("proofSource")) and
            known_version(current.get("proofVersion")) and basis(current) == basis(exported)):
        return False
    return True


def prepare(data, questions, results, tool):
    """Require the exact exported batch and current evidence. Preserve its order."""
    if not tool.strip():
        raise ValueError("specify the research tool")
    batch = indexed(questions, "questions")
    # Some assistants wrap even explicitly requested JSONL in one Markdown block.
    lines = list(results)
    if (len(lines) >= 2 and lines[0].strip() in {"```", "```json", "```jsonl"}
            and lines[-1].strip() == "```"):
        lines = lines[1:-1]
    answers = indexed(lines, "results")
    if batch.keys() != answers.keys():
        raise ValueError(f"mismatched batch: {len(batch.keys()-answers.keys())} missing, "
                         f"{len(answers.keys()-batch.keys())} unexpected")
    current = {p["id"]: p for p in packets(data) if p["id"] in batch}
    records = []
    for n, (rid, packet) in enumerate(batch.items(), 1):
        if rid not in current or not same_packet(current[rid], packet):
            raise ValueError(f"questions line {n} changed or unavailable, export again")
        try:
            record = note(packet, answers[rid], tool)
            # Only the locally generated current packet supplies the association.
            # Format-valid external revisions remain separate, unverified claims.
            if "basis" in record and "proofSource" in current[rid]:
                record.update(proofSource=dict(current[rid]["proofSource"]),
                              proofFiles=list(current[rid]["evidence"]["files"]))
            records.append(record)
        except ValueError as exc:
            raise ValueError(f"question {rid}: {exc}") from exc
    return {"version": "review-2/" + data["edition"], "records": records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="cmd", required=True)
    export = commands.add_parser("export", help="Select public questions as JSONL")
    export.add_argument("--focus", default="", help="Department, title, ID or alias")
    export.add_argument("--kind", choices=build_review.GROUP_NAMES)
    export.add_argument("--offset", type=int, default=0)
    export.add_argument("--limit", type=int, default=20)
    load = commands.add_parser("import", help="Prepare local notes for pilot.html")
    load.add_argument("questions", type=Path)
    load.add_argument("results", type=Path)
    load.add_argument("--tool", required=True, help="Tool and retrieval date shown to the reviewer")
    for sub in (export, load):
        sub.add_argument("--proof-evidence", type=Path, help="public compiled binding snapshot")
        sub.add_argument("-o", "--output", type=Path, required=True, help="New local file")
    args = parser.parse_args()
    try:
        from review_proof_version import attach, read_evidence
        evidence = read_evidence(args.proof_evidence, root=build_review.ROOT) if args.proof_evidence else None
        data = attach(build_review.collect(), evidence)
        if args.cmd == "export":
            if args.offset < 0 or args.limit < 1:
                raise ValueError("expected offset >= 0 and limit >= 1")
            rows = list(packets(data, args.focus, args.kind))
            batch = rows[args.offset:args.offset + args.limit]
            if not batch:
                raise ValueError(f"no questions at this offset ({len(rows)} matching)")
            text = "\n".join(map(build_review.canonical, batch))
            print(f"{len(batch)} of {len(rows)} matching questions")
        else:
            with args.questions.open(encoding="utf-8-sig") as q, args.results.open(encoding="utf-8-sig") as a:
                notes = prepare(data, q, a, args.tool)
            text = build_review.canonical(notes)
            if len(text.encode("utf-8")) + 1 > 5_000_000:
                raise ValueError("pilot.html accepts up to 5 MB, use smaller batches")
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x", encoding="utf-8", newline="\n") as output:
            output.write(text + "\n")
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
