#!/usr/bin/env python3
r"""Compose binding hints with the existing public follow-up queue.

This module does not collect, compile, infer bindings, or implement #1918.
Live integration requires #1924 (also contained in #1918) and #2043. On main,
the composition example/tests run independently; missing predecessors are an
explicit incomplete result, never an empty binding comparison.

With no arguments, probe the predecessor interfaces as before. Offline replay:
    python scripts/review_binding_followup.py BEFORE AFTER --packets PUBLIC_JSONL
    python scripts/review_binding_followup.py BEFORE AFTER --packets PUBLIC_JSONL --bundle NEW_DIR
BEFORE/AFTER must be original review_bindings.encode documents. Only explicitly
supplied files are read; no local ledger, personal notes or events are collected.
Missing packets or incomplete evidence keep exit status 2, with any matched
questions and the full comparison retained. Exit 0 is not review approval.
Malformed JSONL, a row without an id/evidence object, or non-public/unsupported
fields in either snapshot or any packet reject the whole replay before export.
Only public revision/reopened history is supported; personal history and anonymous
comparison witnesses are refused, never rewritten into original exchange keys.
Structurally public rows with stale keys or incomplete material remain per-question
queue exclusions: valid rows survive, but the replay is incomplete. An evidence
object may be empty; its presence alone proves neither eligibility nor coverage.
CLI JSON and diagnostics use UTF-8 with LF, including redirected Windows pipes.

Do not feed general review_exchange export JSONL directly into this entry. Its
default batch or full export may contain rows with no evidence, or links such as
work/objection/opinion; these are outside this entry's public input contract.
Select an unchanged public ledger packet and validate it first. Do not remove
fields/history or rewrite keys to make an entire export pass.

Copy from the repository root (bash/PowerShell; creates a new UTF-8 LF file):
python -I -c "
import sys
sys.path.insert(0, 'scripts')
import build_review, review_exchange
from review_binding_followup import public_packets
selected = [p for p in review_exchange.packets(build_review.collect())
            if p['id'] == '352165f06786']
assert len(selected) == 1, 'expected exactly one public packet'
packet = selected[0]
assert isinstance(packet.get('evidence'), dict) and 'links' not in packet
text = build_review.canonical(packet) + '\n'
assert public_packets(text) == selected, 'public packet validation failed'
with open(sys.argv[1], 'x', encoding='utf-8', newline='\n') as output:
    output.write(text)
print('wrote', len(text.encode('utf-8')), 'UTF-8 bytes')
" 352165f06786.public.jsonl

This example checks only that single public question, not the full export.
Replay can still exit 2 with a valid packet and identical before/after snapshots
when binding coverage is incomplete. A readable packet does not complete the
snapshot evidence or establish that a question is available for follow-up.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
import importlib
import json
from pathlib import Path
import re
import sys

import build_review


class BindingUnavailable(ValueError):
    """An incomplete integration, rather than evidence of no change."""


def dependencies():
    try:
        codec = importlib.import_module("review_bindings")
        comparator = importlib.import_module("review_binding_impact")
    except ImportError as exc:
        raise BindingUnavailable("binding_prerequisites_missing") from exc
    import review_impact
    if (not callable(getattr(review_impact, "validate", None))
            or any(not callable(getattr(codec, name, None)) for name in ("decode", "encode", "collect"))
            or not callable(getattr(comparator, "compare", None))):
        raise BindingUnavailable("binding_protocol_incompatible")
    return codec, comparator


def decode_pair(texts):
    """Use the predecessor's strict envelope/record decoder on BOTH sides."""
    if len(texts) != 2:
        raise ValueError("two binding evidence documents required")
    codec, _ = dependencies()
    return tuple(codec.decode(text) for text in texts)


def compare_bindings(pair, binding_pair):
    """Compare only matching decoded evidence, including the complete graph."""
    codec, comparator = dependencies()
    if len(pair) != 2 or len(binding_pair) != 2:
        raise ValueError("two binding snapshots required")
    # Revalidate programmatic callers too; incomplete rows must not become zero.
    checked = tuple(codec.decode(codec.encode(*side)) for side in binding_pair)
    if any(snapshot != side[0] for snapshot, side in zip(pair, checked)):
        raise ValueError("binding snapshots do not match material/declaration snapshots")
    report = comparator.compare(*checked)
    primary_ids = set(pair[0]["questions"]) | set(pair[1]["questions"])
    if any(row["question"] not in primary_ids for row in report["affected"]):
        raise ValueError("binding impact is not associated with a primary identifier")
    return report


def combine(material, bindings):
    """One primary ID, distinct reasons and side-specific binding paths.

    ``bindings`` must be the genuine #1918 compare result in production. This
    pure composition boundary also permits explicitly labelled test fixtures;
    it never treats a model_candidate as a binding_dependency.
    """
    for index, name in enumerate(("before", "after")):
        if (bindings[name] != dict(head=material[name], edition=material["editions"][index])
                or bindings["coverage"][name]["question_count"] != material["questions"][index]):
            raise ValueError("binding report interval/coverage does not match")
    result = deepcopy(material)
    affected = result["affected"]
    for row in affected.values():
        row["bindings"] = dict(before=[], after=[])
    seen = set()
    for row in bindings["affected"]:
        rid = row["question"]
        if rid in seen:
            raise ValueError("duplicate binding impact primary identifier")
        seen.add(rid)
        item = affected.setdefault(rid, dict(material=[], paths=[]))
        item["bindings"] = {side: deepcopy(row[side]) for side in ("before", "after")}
        for matches in item["bindings"].values():
            if any(match["relation"] not in {"binding_dependency", "model_candidate"}
                   for match in matches):
                raise ValueError("unknown binding relation")
    result["affected"] = dict(sorted(affected.items()))
    result["binding_comparison"] = deepcopy(bindings)
    return result


def coverage(comparison):
    report = comparison["binding_comparison"]
    return {key: deepcopy(report[key]) for key in (
        "assessment", "coverage_complete", "definition_comparison", "uncompiled_sides",
        "unmatched_changes", "coverage",
    )}


def unresolved_questions(comparison):
    report = comparison["binding_comparison"]
    return {rid for side in report["coverage"].values()
            for rid in (side["unresolved"] or {})}


def cache_identity(binding_pair, comparison, context):
    """Commit to full inputs (including duplicates), coverage and distribution.

    Never key reuse only by a visible reading status, affected IDs, or a zero
    count. This digest detects different inputs; it is not source attestation.
    """
    return build_review.digest(build_review.canonical(dict(
        binding_inputs=binding_pair, comparison=comparison,
        coverage=coverage(comparison), context=context)))


class NonPublicInput(ValueError):
    """An input cannot be exported unchanged under the public packet contract."""


# Closed shapes of the ledger cards emitted by build_review/review_exchange.
# This is an export check, not a second material/key algorithm. Optional fields
# stay optional so the existing queue can report incomplete/stale public rows.
_TEXT = (str, type(None))
_CARD = {
    **dict.fromkeys(("id", "dep", "date", "title", "headline", "quote", "example",
                     "summary", "objection", "kind", "proof", "url", "supportFile"), _TEXT),
    **dict.fromkeys(("theorems", "support", "related"), [(str,)]),
    **dict.fromkeys(("number", "line"), (int, type(None))),
    **dict.fromkeys(("high", "overlap"), (bool,)),
}
_CHANGE = dict(kind=(str,), source=(str,), ids=[(str,)], edition=(str,), pr=(int,))
# Reopened: the full relative-link rule in build_review.evidence. Revision:
# attach_events emits positive issue/comment integers validated by group_events.
_HISTORY_SOURCE = dict(
    reopened=r"(?:issues|pull|discussions)/[1-9]\d*(?:#[\w-]+)?",
    revision=r"issues/[1-9][0-9]*#issuecomment-[1-9][0-9]*")
_PACKET = dict(
    _CARD, edition=(str,), key=(str,), group=(str,), question_url=(str,),
    aliases=[(str,)], status=(str,), claimed=(bool,), issue=(int,), other=[_CARD],
    evidence=dict(files=[(str,)], theorems=[(str,)], sources=[[(str,)]], extra=[_CARD]),
    links=[_CHANGE], choices=dict)  # Choices are checked against the public constants below.


def _public_value(value, shape):
    """Reject unknown keys and nested objects in scalar fields without echoing them."""
    if isinstance(shape, dict):
        if not isinstance(value, dict) or value.keys() - shape.keys():
            raise NonPublicInput("non_public_input")
        for key, item in value.items():
            _public_value(item, shape[key])
    elif isinstance(shape, list):
        if not isinstance(value, list):
            raise NonPublicInput("non_public_input")
        for item in value:
            _public_value(item, shape[0])
    elif type(value) not in (shape if isinstance(shape, tuple) else (shape,)):
        raise NonPublicInput("non_public_input")


def _public_history(changes):
    _public_value(changes, [_CHANGE])
    for change in changes:
        kind = change.get("kind")
        pattern = _HISTORY_SOURCE.get(kind)
        if (pattern is None or re.fullmatch(pattern, change.get("source", "")) is None
                # The event producer requires a reviewed PR for a revision.
                or kind == "revision" and change.get("pr", 0) <= 0):
            raise NonPublicInput("non_public_input")


def _public_packet(packet):
    from review_exchange import PAIR, SINGLE

    if (not isinstance(packet, dict) or not isinstance(packet.get("id"), str)
            or not packet["id"].strip() or not isinstance(packet.get("evidence"), dict)):
        raise ValueError("expected a public question packet, not a note")
    try:
        build_review.canonical(packet).encode("utf-8")  # Also validate direct Python callers.
    except (TypeError, ValueError, RecursionError):
        raise ValueError("expected a canonical public question packet") from None
    _public_value(packet, _PACKET)
    _public_history(packet.get("links", []))
    if ("choices" in packet and packet["choices"] not in (SINGLE, PAIR)
            or "group" in packet and packet["group"] not in build_review.GROUP_NAMES
            or "status" in packet and packet["status"] not in {
                "open", "confirmed", "independent", "adopted", "decision", "reopened"}):
        raise NonPublicInput("non_public_input")


def public_packets(text):
    """Reject unsafe files whole; retain safe duplicates for the existing queue."""
    from review_exchange import unique_fields

    packets = []
    # JSONL separates records with LF/CRLF, not Unicode characters inside strings.
    for line in text.split("\n"):
        if not line.strip(" \t\r"):
            continue
        packet = json.loads(line, object_pairs_hook=unique_fields)
        _public_packet(packet)
        packets.append(packet)
    return packets


def replay(binding_pair, packets=None):
    """Run the original comparison and queue, retaining partial matched results."""
    import review_queue

    # The original codec validates all other snapshot/record shapes. Its review
    # changes intentionally accept extra fields, so check EVERY question on BOTH
    # sides before comparison, even with no packets or no affected question.
    for snapshot, _ in binding_pair:
        for material in snapshot["questions"].values():
            _public_history(material["changes"])
    checked_packets = [] if packets is None else list(packets)
    for packet in checked_packets:
        _public_packet(packet)  # Cover direct replay callers as well as JSONL.
    before, after = (side[0] for side in binding_pair)
    manifest, questions = review_queue.build_bundle(
        before, after, None, checked_packets, binding_pair=binding_pair)
    report = manifest["binding_comparison"]
    incomplete = []
    if report["assessment"] == "incomplete":
        incomplete.append("binding_assessment_incomplete")
    if not report["coverage_complete"]:
        incomplete.append("binding_coverage_incomplete")
    if report["unmatched_changes"]:
        # A matched change may set assessment=review_required while other changes
        # remain unmatched, even when coverage_complete is true.
        incomplete.append("unmatched_binding_changes")
    if report["definition_comparison"] != "available" or report["uncompiled_sides"]:
        incomplete.append("binding_definitions_unavailable")
    if any(manifest["coverage"][key] for key in ("uncompiled_sides", "unlinked", "unresolved")):
        incomplete.append("material_declaration_coverage_incomplete")
    if packets is None:
        incomplete.append("public_packets_not_supplied")
    # The queue decides "unavailable" before checking packet identity/material.
    # Only "removed" follows directly from the decoded after snapshot.
    if any(row["reason"] != "removed" for row in manifest["excluded"]):
        incomplete.append("public_queue_incomplete")
    manifest.update(
        status="incomplete" if incomplete else "review_required"
        if manifest["evidence"] else "no_observed_change",
        incomplete_reasons=incomplete,
        notice="仅复算提供的公开证据；未匹配到已观测线索不表示无影响或已通过。"
               "摘要用于内容校验，不证明来源真实性。")
    return manifest, questions


def _replay_cli(argv):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("before", type=Path, nargs="?", help="original earlier binding snapshot")
    parser.add_argument("after", type=Path, nargs="?", help="original later binding snapshot")
    parser.add_argument("--packets", type=Path, help="explicit public question packets as JSONL")
    parser.add_argument("--bundle", type=Path, help="create a new local bundle directory")
    args = parser.parse_args(argv)
    if args.before is None or args.after is None:
        parser.error("offline replay requires both before and after")
    reason = "binding_protocol_incompatible"
    try:
        dependencies()
        reason = "binding_inputs_unreadable"
        texts = [path.read_bytes().decode("utf-8") for path in (args.before, args.after)]
        reason = "binding_evidence_invalid"
        binding_pair = decode_pair(texts)
        reason = "public_packets_unreadable"
        packet_text = args.packets.read_bytes().decode("utf-8") if args.packets is not None else None
        reason = "public_packets_invalid"
        packets = public_packets(packet_text) if packet_text is not None else None
        reason = "binding_replay_failed"
        manifest, questions = replay(binding_pair, packets)
        manifest["input_sha256"] = dict(before=build_review.digest(texts[0]),
            after=build_review.digest(texts[1]),
            packets=None if packet_text is None else build_review.digest(packet_text))
        if args.bundle is not None:
            reason = "bundle_unwritable"
            import review_queue
            review_queue.write_bundle(args.bundle, manifest, questions)
        print(build_review.canonical(manifest))
        return 2 if manifest["status"] == "incomplete" else 0
    except BindingUnavailable as exc:
        reason = str(exc)
    except NonPublicInput:
        reason = "non_public_input"
    except (OSError, ValueError, TypeError, KeyError, AttributeError, RuntimeError):
        pass  # Do not echo possibly private contents from an incorrectly supplied file.
    print(build_review.canonical(dict(status="incomplete", reason=reason, binding_comparison=None)))
    return 2


def main(argv=()):
    if argv:
        return _replay_cli(argv)
    try:
        dependencies()
    except BindingUnavailable as exc:
        print(build_review.canonical(dict(status="incomplete", reason=str(exc),
                                          binding_comparison=None)))
        return 2
    print(build_review.canonical(dict(status="available", reason="predecessor_interfaces_present",
                                      binding_comparison=None)))
    return 0


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", newline="\n")
    sys.exit(main(sys.argv[1:]))
