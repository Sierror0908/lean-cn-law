"""Bind review questions to compiled declarations and checked corpus editions."""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import re
import sys

import build_review as review
import review_bindings as bindings
import review_binding_impact as association

decode = bindings.decode


class Index:
    def __init__(self, rows, *, root=None):
        self.root = Path(root) if root is not None else None
        self.raw = bindings._bindings(rows) if rows else []
        self.rows = association._bindings(self.raw)
        self.owners = defaultdict(set)
        for name, row in self.rows.items():
            for anchor, _ in association._anchors(row):
                self.owners[anchor].add(name)
        self.registered = None
        self.laws = None
        if root is not None:
            from review_proof_version import loads
            root = Path(root)
            try:
                laws = loads((root / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8"))["statutes"]
                grouped = defaultdict(list)
                for law in laws:
                    grouped[law["law_id"]].append(law)
                self.registered = set()
                self.laws = {}
                for law, values in grouped.items():
                    if len(values) != 1:
                        continue
                    module = values[0]["module"]
                    if isinstance(module, str) and re.fullmatch(r"CnLawNational\.S\.[A-Za-z0-9_.]+", module):
                        norm = module.replace("CnLawNational.S.", "CnLawNational.N.", 1)
                        if root.joinpath(*norm.split(".")).with_suffix(".lean").is_file():
                            self.registered.add(law)
                            self.laws[law] = values[0]
            except (OSError, KeyError, TypeError, ValueError):
                self.registered = None
        from review_proof_sources import Sources
        self.sources = Sources(self.root, self.laws)

    def describe(self, reached_by_root, graph):
        selected, matches, gaps, source_evidence = set(), [], set(), {}
        for root, reached in sorted(reached_by_root.items()):
            exact = reached & self.rows.keys()
            candidates = {name for anchor in reached for name in self.owners.get(anchor, ())}
            chosen = exact | candidates
            if not chosen:
                gaps.add("binding_unmatched")
            if candidates - exact:
                gaps.add("model_candidate")
                if any(len(self.owners[anchor]) > 1 for anchor in reached if anchor in self.owners):
                    gaps.add("ambiguous_binding")
            selected.update(chosen)
            matches.extend([root, name, "binding_dependency" if name in exact else "model_candidate"] for name in sorted(chosen))
        if not self.rows:
            gaps.add("bindings_unavailable")
        for name in sorted(selected):
            row = self.rows[name]
            if row["kind"] in ("scope", "value"):
                detail = row["readingDetail"]
                if (row["reading"] != "declared" or detail is None or not detail["methods"] or
                        not detail["conclusion"].strip() or not detail["scopeNote"].strip() or
                        any(not s["scopeNote"].strip() for s in detail["supports"]) or
                        any(not text.strip() for key in ("assumptions", "externalFacts") for text in detail[key])):
                    gaps.add("reading_incomplete")
                sources = [(row, ["primary"])]
                for source in row["supporting"]:
                    roles = ["supporting:" + s["role"] for s in (detail or {}).get("supports", [])
                             if s["source"] == source]
                    sources.append((source, roles or ["supporting:unspecified"]))
            else:
                # Names are edition references; historical quotations are not
                # a current LegalModel/Reading. Neither can certify reuse. Keep
                # the predecessor's whole entity, including array occurrences.
                gaps.add("binding_kind_unverified:" + row["kind"] + ":" + name)
                sources = []
                if row["kind"] == "historical_projection":
                    sources = [(source, ["historical_projection:" + str(index)])
                               for index, source in enumerate(row["sources"])]
            for source, roles in sources:
                if source["registration"] != "registered":
                    gaps.add("source_registration_pending")
                elif self.registered is None:
                    gaps.add("registration_unverified")
                elif source["law"] not in self.registered:
                    gaps.add("registration_unresolved")
                else:
                    witness, source_gaps = self.sources.describe(source)
                    gaps.update(source_gaps)
                    if witness is not None:
                        for role in roles:
                            item = dict(binding=name, role=role, **witness)
                            source_evidence[review.canonical(item)] = item
                if any(not source[field].strip() for field in ("law", "edition", "quotation")):
                    gaps.add("source_incomplete")
            if any(anchor not in graph for anchor, _ in association._anchors(row)):
                gaps.add("binding_anchor_unresolved")
        metadata = dict(associations=matches, bindings=[self.rows[name] for name in sorted(selected)])
        if source_evidence:
            metadata["sourceEvidence"] = [source_evidence[key] for key in sorted(source_evidence)]
        return metadata, sorted(gaps)


def compare(before, after):
    if not isinstance(before.bindings, Index) or not isinstance(after.bindings, Index):
        return dict(assessment="incomplete", coverage_complete=False, reason="binding_adapter_input_unavailable")
    # Keep unmatched changes and the predecessor's complete evidence boundary.
    return association.compare((before.snapshot, before.bindings.raw), (after.snapshot, after.bindings.raw))


def collection(root, target, data, head):
    if data is None:
        return [sys.executable, str(root / "scripts/review_bindings.py"), "-o", str(target)], None
    code = """import json,sys
from pathlib import Path
sys.path.insert(0,sys.argv[1]+'/scripts')
import review_bindings,review_declarations,review_impact
data=json.load(sys.stdin)
base,rows=review_bindings.collect()
sample=review_impact.snapshot(data,sys.argv[3])
roots=sorted({n for q in sample['questions'].values() for n in review_impact.roots(q)})
graph=review_declarations.collect(roots,modules=sorted({r['module'] for r in rows}))
sample['declarations']=dict(sorted({**base['declarations'],**graph}.items()))
Path(sys.argv[2]).write_text(review_bindings.encode(sample,rows),encoding='utf-8')
"""
    return [sys.executable, "-c", code, str(root), str(target), head], review.canonical(data)


def workspace(root, data, destination, check):
    # The executable example is explicitly separate from the formal ledger.
    if data["edition"] == "compiled-public-example/1" or not (Path(root)/"scripts/build_cross_review.py").is_file():
        return
    import build_cross_review
    from generation.site_output import write_if_changed
    # Earlier workspaces compare entire packets with immutable archives.
    # A proof decoration there would wrongly retire an unchanged batch.
    import review_proof_version as proof
    if "proofReview" in data and getattr(build_cross_review, "PROOF_REVIEW_SCHEMA", None) != proof.SCHEMA:
        data = proof.attach(data)
        data.pop("proofReview", None)
    # Consume the lazy renderer even for checks. Finish validation before any
    # workspace output is written; use the current generator's exact paths.
    outputs = list(build_cross_review.render_outputs(root, data, destination=destination))
    if not check:
        for path, content in outputs:
            write_if_changed(path, content)
