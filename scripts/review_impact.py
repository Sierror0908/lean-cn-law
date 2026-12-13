#!/usr/bin/env python3
"""Compare public ledger evidence across two builds. Never read or update personal notes."""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import re
import subprocess

import build_review as review
from review_exchange import unique_fields

FORMAT = "cnlaw.review-impact.v1"


def snapshot(data, head, *, lean=False):
    """Use the exact same projection as the site, including closed and claimed questions."""
    questions = {row["id"]: review.evidence_material(row)
                 for group in data["groups"] for row in group if "evidence" in row}
    if not questions:
        raise ValueError("no unified ledger questions")
    declarations = None
    if lean:
        import review_declarations
        declarations = review_declarations.collect(sorted({t for q in questions.values() for t in roots(q)}))
    return dict(format=FORMAT, head=head, edition=data["edition"], questions=questions,
                declarations=declarations)


def roots(question):
    names = set(question["theorems"])
    for part in [question["primary"], *question["other"]]:
        if part["theorem"]:
            names.add(part["theorem"])
        names.update(part["support"])
    return names


def encode(data):
    payload = review.canonical(data)
    return review.canonical({"sha256": review.digest(payload), "snapshot": data}) + "\n"


def _strings(items):
    return isinstance(items, list) and all(isinstance(s, str) and s.strip() for s in items)


def _validate_question(rid, q, edition):
    fields = {"edition", "primary", "other", "theorems", "sources", "files", "aliases", "changes"}
    if (not rid or not isinstance(q, dict) or set(q) != fields or q["edition"] != edition
            or any(not isinstance(q[k], list) for k in fields - {"primary", "edition"})):
        raise ValueError(f"invalid question {rid}")
    if (not all(_strings(q[k]) for k in ("files", "aliases", "theorems"))
            or not all(_strings(pair) and len(pair) == 2 for pair in q["sources"])
            or sorted(s[1] for s in q["sources"]) != sorted([rid, *q["aliases"]])):
        raise ValueError(f"invalid sources for {rid}")
    for change in q["changes"]:
        if (not isinstance(change, dict) or change.get("kind") not in ("revision", "reopened")
                or not isinstance(change.get("source"), str) or not change["source"]):
            raise ValueError(f"invalid review change for {rid}")
    # Missing nullable fields must not compare equal to explicit nulls.
    expected = review.source_material({}).keys()
    for part in [q["primary"], *q["other"]]:
        if (not isinstance(part, dict) or part.keys() != expected or not part["id"]
                or any(part[k] is not None and not isinstance(part[k], str)
                       for k in expected - {"support", "related"})
                or not _strings(part["support"]) or not _strings(part["related"])
                or (part["theorem"] is not None and not part["theorem"].strip())):
            raise ValueError(f"invalid evidence for {rid}")
    if q["primary"]["id"] != rid or any(p["id"] not in q["aliases"] for p in q["other"]):
        raise ValueError(f"invalid source identity for {rid}")


def _is_digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)


def decode(text):
    """Reject partial transfers and unrelated JSON, including notes exported by a browser."""
    doc = json.loads(text, object_pairs_hook=unique_fields)
    if not isinstance(doc, dict) or set(doc) != {"sha256", "snapshot"}:
        raise ValueError("expected a review impact snapshot")
    data = doc["snapshot"]
    if doc["sha256"] != review.digest(review.canonical(data)):
        raise ValueError("snapshot SHA-256 mismatch")
    if (not isinstance(data, dict) or data.get("format") != FORMAT or
            set(data) != {"format", "head", "edition", "questions", "declarations"} or
            not all(isinstance(data[k], str) and data[k] for k in ("head", "edition")) or
            not isinstance(data["questions"], dict) or not data["questions"]):
        raise ValueError("invalid review impact snapshot")
    for rid, q in data["questions"].items():
        _validate_question(rid, q, data["edition"])
    graph = data["declarations"]
    if graph is not None:
        if not isinstance(graph, dict):
            raise ValueError("invalid declaration graph")
        for name, info in graph.items():
            if (not name or not isinstance(info, dict) or set(info) != {"type", "value", "deps"}
                    or not _strings(info["deps"]) or not all(dep in graph for dep in info["deps"])
                    or not _is_digest(info["type"])
                    or (info["value"] is not None and not _is_digest(info["value"]))):
                raise ValueError(f"invalid declaration {name}")
    return data


def declaration_changes(old, new):
    """Find one shortest dependency path per affected declaration, including removed edges."""
    changes = {}
    reverse = defaultdict(set)
    for name in sorted(old.keys() | new.keys()):
        if name not in old or name not in new:
            changes[name] = ["added" if name in new else "removed"]
        elif old[name] != new[name]:
            changes[name] = [k for k in ("type", "value", "deps") if old[name][k] != new[name][k]]
        for graph in (old, new):
            if name in graph:
                for dep in graph[name]["deps"]:
                    reverse[dep].add(name)
    paths = {name: [name] for name in changes}
    queue = deque(changes)
    while queue:
        child = queue.popleft()
        for parent in sorted(reverse[child]):
            if parent not in paths:
                paths[parent] = [parent, *paths[child]]
                queue.append(parent)
    return changes, paths


def material_changes(old, new):
    """Distinguish a changed proof role from changes to the question text."""
    for key in old:
        if old[key] == new[key]:
            continue
        if key == "primary":
            for name in old[key].keys() | new[key].keys():
                if old[key].get(name) != new[key].get(name):
                    yield "primary." + name
        else:
            yield key


def compare(before, after):
    old, new = before["questions"], after["questions"]
    sides = (("before", before), ("after", after))
    uncompiled = [side for side, data in sides if data["declarations"] is None]
    compiled = not uncompiled
    changes, paths = declaration_changes(before["declarations"], after["declarations"]) if compiled else ({}, {})
    affected, unresolved, unlinked = {}, {}, {}
    for rid in sorted(old.keys() | new.keys()):
        names = set()
        missing = {}
        for side, data in sides:
            if rid in data["questions"]:
                refs = roots(data["questions"][rid])
                if not refs:
                    unlinked.setdefault(rid, []).append(side)
                    continue
                names.update(refs)
                if data["declarations"] is not None:
                    absent = refs - data["declarations"].keys()
                    if absent:
                        missing[side] = sorted(absent)
        if missing:
            unresolved[rid] = missing
        if rid not in old or rid not in new:
            fields = ["added" if rid in new else "removed"]
        else:
            fields = sorted(material_changes(old[rid], new[rid]))
        via = [paths[t] for t in sorted(names & paths.keys())]
        if fields or via:
            affected[rid] = dict(material=fields, paths=via)
    return dict(before=before["head"], after=after["head"], editions=[before["edition"], after["edition"]],
                questions=[len(old), len(new)], compared_declarations=compiled,
                uncompiled_sides=uncompiled, unlinked=unlinked, unresolved=unresolved,
                declaration_changes=changes, affected=affected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    save = commands.add_parser("snapshot", help="capture the current checkout's unified review materials")
    save.add_argument("-o", "--output", required=True, type=Path, help="new snapshot file")
    save.add_argument("--lean", action="store_true", help="also build CnLaw and inspect declaration dependencies")
    diff = commands.add_parser("diff", help="report changes for follow-up, without changing review status")
    diff.add_argument("before", type=Path)
    diff.add_argument("after", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "diff":
            pair = [decode(p.read_text(encoding="utf-8")) for p in (args.before, args.after)]
            print(review.canonical(compare(*pair)))
        else:
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=review.ROOT, text=True).strip()

            head = git("rev-parse", "HEAD") + ("+local" if git("status", "--porcelain") else "")
            text = encode(snapshot(review.collect(), head, lean=args.lean))
            args.output.parent.mkdir(exist_ok=True, parents=True)
            with args.output.open("x", encoding="utf-8", newline="\n") as out:
                out.write(text)
    except (OSError, ValueError, TypeError, RuntimeError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
