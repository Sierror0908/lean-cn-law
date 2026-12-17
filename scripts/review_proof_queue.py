"""Explicit proof-aware bundles, separate from the unchanged default queue API."""
from __future__ import annotations

import argparse
from copy import deepcopy
from pathlib import Path

import build_review as review
import review_exchange as exchange
import review_impact as impact
import review_proof_version as proof
import review_queue as queue


def _common_root_changes(before, after, rid):
    """Compare only common roots with complete closures and trusted sources."""
    if any(engine.graph is None or engine.evidence.gaps for engine in (before, after)):
        return [], False
    roots = impact.roots(before.snapshot["questions"][rid]) & impact.roots(after.snapshot["questions"][rid])
    paths, binding_changed = [], False
    for root in sorted(roots):
        closures = [engine.closure(root) for engine in (before, after)]
        if any(missing for _, missing in closures):
            continue
        graphs = [{name: engine.graph[name] for name in reached}
                  for engine, (reached, _) in zip((before, after), closures)]
        _, changed = impact.declaration_changes(*graphs)
        if root in changed:
            paths.append(changed[root])
        if all(engine.evidence.bindings is not None for engine in (before, after)):
            descriptions = [engine.evidence.bindings.describe({root: reached}, engine.graph)
                            for engine, (reached, _) in zip((before, after), closures)]
            if not any(gaps for _, gaps in descriptions):
                binding_changed |= descriptions[0][0] != descriptions[1][0]
    return paths, binding_changed


def build_bundle(before, after, data):
    if before.snapshot is None or after.snapshot is None:
        raise ValueError("a decoded graph is required; the optional binding adapter may be unavailable")
    originals = list(exchange.packets(data))
    public = list(exchange.packets(proof.attach(data)))
    # Do not change review_queue.build_bundle or add a competing optional binding
    # argument: B can keep its own binding_pair extension without name collision.
    manifest, packets = queue.build_bundle(before.snapshot, after.snapshot, None, public)
    engines = {"before": proof.Versions(before), "after": proof.Versions(after)}
    versions = {side: {rid: engine.material(q) for rid, q in engine.snapshot["questions"].items()}
                for side, engine in engines.items()}
    rows = {}
    for row in originals:
        rows.setdefault(row["id"], []).append(row)
    accepted = {p["id"]: p for p in packets}
    entries = {p["id"]: p for p in manifest["queue"]}
    changes = {}
    for rid in sorted(versions["before"].keys() & versions["after"].keys()):
        old, new = versions["before"][rid], versions["after"][rid]
        # Loss/recovery of evidence is not a content change. Compare only the
        # components available on both sides; keep unknown coverage explicit.
        graphs_comparable = all(v["graphDigest"] is not None and v.get("coverage", {}).get("graph") == "verified"
                                for v in (old, new))
        root_paths, root_bindings = (_common_root_changes(engines["before"], engines["after"], rid)
                                     if not graphs_comparable or rid in manifest["evidence"] else ([], False))
        graph_changed = bool(root_paths) or (graphs_comparable and old["graphDigest"] != new["graphDigest"])
        sources_verified = all(v.get("coverage", {}).get("sources") == "verified" for v in (old, new))
        evidence_changed = root_bindings or (graphs_comparable and sources_verified and
                                             old["observedDigest"] != new["observedDigest"])
        # Raw declaration/unresolved diagnostics stay intact; per-question
        # reasons must exclude missing roots and dependency-order changes.
        if rid in manifest["evidence"]:
            manifest["evidence"][rid]["paths"] = root_paths
        if rid in entries:
            entries[rid]["paths"] = root_paths
            if not graph_changed and not evidence_changed and not entries[rid]["material"]:
                if not graphs_comparable:
                    manifest["excluded"].append(dict(id=rid, reason="unverified_proof_graph"))
                accepted.pop(rid, None)
                entries.pop(rid)
        if not (graph_changed or evidence_changed):
            continue
        changes[rid] = dict(before=old, after=new)
        if rid not in accepted:
            candidates = rows.get(rid, [])
            if len(candidates) != 1:
                continue
            row = candidates[0]
            if queue.PERSONAL_FIELDS.intersection(row) or not review.available(row) or "evidence" not in row:
                continue
            if (review.evidence_material(row) != after.snapshot["questions"][rid] or
                    row["key"] != review.question_key(row)):
                continue
            accepted[rid] = deepcopy(row)
            entries[rid] = dict(id=rid, key=row["key"], title=row["title"], headline=row["headline"], material=[], paths=root_paths)
    for rid in list(accepted):
        candidates = rows.get(rid, [])
        expected = versions["after"][rid]
        if len(candidates) != 1 or ("proofVersion" in candidates[0] and candidates[0]["proofVersion"] != expected):
            manifest["excluded"].append(dict(id=rid, reason="stale_proof_version"))
            del accepted[rid]
            entries.pop(rid, None)
            continue
        if proof.required(accepted[rid]):
            accepted[rid]["proofVersion"] = deepcopy(expected)
            engine = engines["after"]
            if not engine.evidence.gaps and proof.valid_public(after.source):
                accepted[rid]["proofSource"] = deepcopy(after.source["public"])
    manifest["queue"] = [entries[rid] for rid in sorted(entries)]
    manifest["proof_changes"] = changes
    # Keep coverage-only transitions/reason changes in the existing diagnostics,
    # separate from proof_changes and without extending the public manifest.
    manifest["proof_coverage"] = {side: dict(known=sum(v["state"] == "known" for v in rows.values()),
        none=sum(v["state"] == "none" for v in rows.values()),
        unknown={rid: v["gaps"] for rid, v in rows.items() if v["state"] == "unknown"}) for side, rows in versions.items()}
    adapter = proof.extension()
    if adapter is not None and before.bindings is not None and after.bindings is not None:
        manifest["binding_report"] = adapter.compare(before, after)
    return manifest, [accepted[rid] for rid in sorted(accepted)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--before-root", type=Path, help="optional clean historical checkout to validate the old input")
    parser.add_argument("--root", type=Path, default=review.ROOT)
    parser.add_argument("--bundle", type=Path, required=True)
    args = parser.parse_args()
    try:
        before = proof.read_evidence(args.before, root=args.before_root)
        after = proof.read_evidence(args.after, root=args.root)
        manifest, packets = build_bundle(before, after, review.collect(args.root))
        queue.write_bundle(args.bundle, manifest, packets)
        print(review.canonical(manifest["queue"]))
    except (OSError, ValueError, TypeError, RuntimeError) as error:
        parser.error(str(error))
