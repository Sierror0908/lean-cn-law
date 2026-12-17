"""Explicit proof-aware generation; ordinary Pages retains material review progress.

Does not modify the ordinary generator, workbench archives or CI executor.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import build_review as review
import review_proof_version as proof


def build(*, root=review.ROOT, destination=None, evidence_path=None, data=None, require_known=False, check=False):
    root = Path(root)
    raw = review.collect(root) if data is None else data
    evidence = proof.read_evidence(evidence_path, root=root) if evidence_path is not None else None
    decorated = proof.attach(raw, evidence)
    decorated["proofReview"] = proof.SCHEMA  # Opt in even when no graph is supplied.
    rows = [r for group in decorated["groups"] for r in group if proof.required(r)]
    counts = {state: sum(proof.basis(row)["state"] == state for row in rows) for state in ("known", "unknown")}
    if require_known and counts["unknown"]:
        raise ValueError("proof coverage/source is unverified; no pages written")
    if not check and destination is None:
        raise ValueError("choose an explicit new output directory outside the checkout")
    if destination is not None:
        destination = Path(destination).resolve()
        if destination.is_relative_to(root.resolve()) or destination.exists():
            raise ValueError("choose a new output directory outside the checkout")
    decorated["revision"] = review.digest(review.canonical(decorated))
    # Render before writing, so validation failures never leave a partial page.
    pages = {(lang, pilot): review.render(review.ROOT, decorated, lang, pilot, portable=True)
             for lang in ("zh", "en") for pilot in (False, True)}
    if evidence is not None and not evidence.gaps:
        changed = proof.check_source(evidence.snapshot, evidence.source, root)
        if changed:
            if require_known:
                raise ValueError("checkout changed during generation; no pages written")
            evidence.gaps = tuple(changed)
            decorated = proof.attach(raw, evidence)
            decorated["proofReview"] = proof.SCHEMA
            decorated["revision"] = review.digest(review.canonical(decorated))
            pages = {(lang, pilot): review.render(review.ROOT, decorated, lang, pilot, portable=True)
                     for lang in ("zh", "en") for pilot in (False, True)}
    rows = [r for group in decorated["groups"] for r in group if proof.required(r)]
    counts = {state: sum(proof.basis(row)["state"] == state for row in rows) for state in ("known", "unknown")}
    print(review.canonical(dict(proof_questions=len(rows), **counts,
                               generation_gate="verified_reuse" if not counts["unknown"] else "unverified_drafts_only")))
    adapter = proof.extension()
    if adapter is not None:
        adapter.workspace(root, decorated, destination, check)
    if not check:
        for (lang, pilot), page in pages.items():
            folder = destination / ("en" if lang == "en" else "")
            folder.mkdir(parents=True, exist_ok=True)
            (folder / ("pilot.html" if pilot else "review.html")).write_text(page, encoding="utf-8", newline="\n")
    return decorated


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=review.ROOT)
    parser.add_argument("--proof-evidence", type=Path)
    parser.add_argument("--portable", type=Path)
    parser.add_argument("--require-known", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        build(root=args.root, destination=args.portable, evidence_path=args.proof_evidence,
              require_known=args.require_known, check=args.check)
    except (OSError, ValueError, RuntimeError) as error:
        parser.error(str(error))
