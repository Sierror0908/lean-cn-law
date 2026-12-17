#!/usr/bin/env python3
"""Queue public changes for human follow-up; never record a review decision.

Usage: python scripts/review_queue.py before.json after.json [--bundle NEW_DIR]
Stdout is the queue JSON. A bundle contains unchanged public packet objects in
questions.jsonl and a deterministic manifest.json with evidence and exclusions.
Only existing review_impact snapshots are accepted; no personal records are read.
"""
from __future__ import annotations

import argparse
from contextlib import suppress
from copy import deepcopy
from pathlib import Path

import build_review
import review_exchange
import review_impact


PERSONAL_FIELDS = frozenset({"choice", "reason", "preparation", "finished", "assessment", "reviewer"})


def build_bundle(before, after, report, packets, *, binding_pair=None):
    """Return (manifest, public packets) using decoded snapshots and primary IDs.

    ``report`` is the existing compare result, or None to compute it here. It is
    computed once and a supplied report must match, even when HEADs are equal.
    Optional ``binding_pair`` contains both decoded #1924 evidence tuples;
    #1918 adds reasons without changing the existing material/packet protocol.
    ``packets`` must come from review_exchange.packets over public current data.
    Accepted packets keep their complete format; personal note records never
    substitute for packets. Packets carrying note fields are isolated whole.

    Removed, stale, unavailable, missing, or ambiguous packets exclude only their
    own question. Missing packets do not establish a formal status: the existing
    packet iterator also omits unavailable questions. Coverage gaps are warnings,
    not additional changes or evidence of review approval. Paths can require
    human follow-up even when the material key remains unchanged.
    """
    compared = review_impact.compare(before, after)
    if report is not None and report != compared:
        raise ValueError("report does not match the supplied snapshots")
    report = compared
    if binding_pair is not None:
        # Optional integration: the original comparison is still checked above.
        # The binding comparator, not caller-supplied affected IDs, supplies the
        # additional reasons. No question keys or review states are changed.
        import review_binding_followup
        report = review_binding_followup.combine(
            compared, review_binding_followup.compare_bindings((before, after), binding_pair))
    affected = report["affected"]
    current_packets = {}
    for packet in packets:
        if not isinstance(packet, dict) or "evidence" not in packet:
            continue
        rid = packet.get("id")
        if isinstance(rid, str) and rid in affected:
            current_packets.setdefault(rid, []).append(packet)

    keys = {}

    def basis(material):
        if material is None:
            return None
        text = build_review.canonical(material)
        if text not in keys:
            keys[text] = build_review.digest(text)[:24]
        return dict(key=keys[text], material=deepcopy(material))

    queue, questions, excluded, evidence = [], [], [], {}
    for rid in sorted(affected):
        change = affected[rid]
        old = before["questions"].get(rid)
        current = after["questions"].get(rid)
        evidence[rid] = dict(before=basis(old), after=basis(current),
                             material=list(change["material"]), paths=deepcopy(change["paths"]))
        candidates = current_packets.get(rid, [])
        reason = None
        if current is None:
            reason = "removed"
        elif not candidates:
            reason = "missing_or_unavailable"
        elif len(candidates) != 1:
            reason = "duplicate_packet"
        else:
            packet = candidates[0]
            if PERSONAL_FIELDS.intersection(packet):
                reason = "personal_record"
            elif not build_review.available(packet):
                reason = "unavailable"
            else:
                try:
                    projection = build_review.evidence_material(packet)
                except (KeyError, TypeError, ValueError, AttributeError):
                    reason = "invalid_packet"
                else:
                    if projection != current:
                        reason = "stale_material"
                    elif packet.get("key") != evidence[rid]["after"]["key"]:
                        reason = "stale_key"
        if reason:
            excluded.append(dict(id=rid, reason=reason))
            continue
        queue.append(dict(id=rid, title=current["primary"]["title"],
                          headline=current["primary"]["headline"], key=packet["key"],
                          material=list(change["material"]), paths=deepcopy(change["paths"])))
        questions.append(deepcopy(packet))

    names = set(report["declaration_changes"])
    for change in affected.values():
        for path in change["paths"]:
            names.update(path)
    declarations = {
        name: dict(before=deepcopy((before["declarations"] or {}).get(name)),
                   after=deepcopy((after["declarations"] or {}).get(name)),
                   changes=list(report["declaration_changes"].get(name, [])))
        for name in sorted(names)
    }
    manifest = dict(
        purpose="human_follow_up",
        comparison={key: deepcopy(report[key]) for key in ("before", "after", "editions", "questions")},
        queue=queue, excluded=excluded, evidence=evidence, declaration_evidence=declarations,
        coverage={key: deepcopy(report[key]) for key in
                  ("compared_declarations", "uncompiled_sides", "unlinked", "unresolved")})
    if binding_pair is not None:
        manifest["binding_comparison"] = deepcopy(report["binding_comparison"])
        manifest["coverage"]["bindings"] = review_binding_followup.coverage(report)
        for rid, change in affected.items():
            evidence[rid]["bindings"] = deepcopy(change["bindings"])
        for row in queue:
            row["bindings"] = deepcopy(affected[row["id"]]["bindings"])
    return manifest, questions


def build_queue(before, after, report, packets, *, binding_pair=None):
    """Return the public queue list; stale packets are isolated per primary ID."""
    manifest, _ = build_bundle(before, after, report, packets, binding_pair=binding_pair)
    return manifest["queue"]


def write_bundle(directory, manifest, questions):
    """Create a new directory under an existing parent; never overwrite output.

    Serialize before creating the directory. On a write failure remove only the
    files created by this call, preserving the original exception and any other
    contents. No timestamps or destination paths enter the exported documents.
    """
    documents = {
        "questions.jsonl": "".join(build_review.canonical(packet) + "\n" for packet in questions),
        "manifest.json": build_review.canonical(manifest) + "\n",
    }
    directory = Path(directory)
    directory.mkdir()
    created = []
    try:
        for name, text in documents.items():
            path = directory / name
            with path.open("x", encoding="utf-8", newline="\n") as output:
                created.append(path)
                output.write(text)
    except BaseException:
        for path in reversed(created):
            with suppress(OSError):
                path.unlink()
        with suppress(OSError):
            directory.rmdir()
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path, help="existing review_impact snapshot")
    parser.add_argument("after", type=Path, help="existing review_impact snapshot")
    parser.add_argument("--bundle", type=Path, metavar="DIR",
                        help="create a new directory with questions.jsonl and manifest.json")
    args = parser.parse_args()
    try:
        before, after = [review_impact.decode(path.read_text(encoding="utf-8"))
                         for path in (args.before, args.after)]
        packets = review_exchange.packets(build_review.collect())
        manifest, questions = build_bundle(before, after, None, packets)
        if args.bundle is not None:
            write_bundle(args.bundle, manifest, questions)
        print(build_review.canonical(manifest["queue"]))
    except (OSError, ValueError, TypeError, RuntimeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
