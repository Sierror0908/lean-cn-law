#!/usr/bin/env python3
"""Read-only work brief from the roadmap, review portal and optional GitHub queues."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import secrets
import sys

import article_dedup_index
import build_review
from repo_rsi_digest import API_BASE, DEFAULT_REPO, _gh_request, _resolve_github_token

ROOT = build_review.ROOT
BOARD = "https://github.com/orgs/lean-cn-law/projects/1"
_LAW_ID_ARTICLE_RE = re.compile(
    r"\b(?P<law_id>cn_\d+_\d+)(?:(?:#|:|\s+)(?P<article>body|art\d+(?:_\d+)?|\d+(?:_\d+)?))?\b",
    re.IGNORECASE,
)
_ZH_ARTICLE_RE = re.compile(r"第\s*(\d+(?:_\d+)?)\s*条")


def compute_compass_priorities(root: Path = ROOT, article_index: dict | None = None) -> dict:
    """Surface post-293/300 Phase-3 deep priorities using live defect-ledger and fragmentation data."""
    candidate_to_review = None
    candidate_with_lean_proof = None
    confirmed_total = None
    ledger_path = root / "results/unified_defects_ledger.json"
    if ledger_path.is_file():
        try:
            ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
            summary = ledger.get("summary") if isinstance(ledger, dict) else None
            if isinstance(summary, dict):
                if isinstance(summary.get("candidate_to_review_total"), int):
                    candidate_to_review = summary["candidate_to_review_total"]
                if isinstance(summary.get("candidate_with_lean_proof"), int):
                    candidate_with_lean_proof = summary["candidate_with_lean_proof"]
                if isinstance(summary.get("confirmed_total"), int):
                    confirmed_total = summary["confirmed_total"]
        except (OSError, json.JSONDecodeError):
            pass

    idx = article_index if article_index is not None else article_dedup_index.build_article_index(root)
    frags = [info for info in idx.get("fragmentation", {}).values() if info.get("fragmented")]
    frags.sort(key=lambda x: (-x["directory_count"], -x["module_count"], x["law_id"]))
    fragmented_law_count = len(frags)
    top_fragmented = [
        {
            "law_id": item["law_id"],
            "directory_count": item["directory_count"],
            "module_count": item["module_count"],
            "canonical_directory": item["canonical_directory"],
        }
        for item in frags[:5]
    ]

    if candidate_to_review is not None:
        proof_note = (
            f", {candidate_with_lean_proof} backed by Lean proofs"
            if candidate_with_lean_proof is not None
            else ""
        )
        p1_summary = (
            f"Review unreviewed defect candidates ({candidate_to_review} candidate_to_review in "
            f"results/unified_defects_ledger.json{proof_note})"
        )
    else:
        p1_summary = "Review unreviewed defect candidates (candidate_to_review in results/unified_defects_ledger.json)"

    p2_summary = (
        "Deepen cross-hierarchy (statute + administrative regulation + judicial interpretation) "
        "and guiding-case calibration"
    )
    p3_summary = (
        f"Consolidate existing fragmented law modules ({fragmented_law_count} laws span >1 module directory) "
        "before creating new micro-slices"
    )

    p4_summary = (
        "Advance article-level verbatim alignment verification (NormVerify) and fix confirmed "
        "engineering bugs (e.g., stock truncation / ledger attribution / corpus errata)"
    )

    return {
        "candidate_to_review": candidate_to_review,
        "candidate_with_lean_proof": candidate_with_lean_proof,
        "confirmed_total": confirmed_total,
        "fragmented_law_count": fragmented_law_count,
        "total_laws_indexed": len(idx.get("fragmentation", {})),
        "top_fragmented": top_fragmented,
        "priorities": [
            {"rank": 1, "key": "defect_candidate_review", "summary": p1_summary},
            {"rank": 2, "key": "cross_hierarchy_and_guiding_case_calibration", "summary": p2_summary},
            {"rank": 3, "key": "consolidate_fragmented_modules", "summary": p3_summary},
            {"rank": 4, "key": "normverify_and_confirmed_bugs", "summary": p4_summary},
        ],
    }


def _resolve_law_article_query(
    root: Path,
    *,
    law_id: str | None = None,
    article: str | None = None,
    focus: str = "",
) -> tuple[str | None, str | None]:
    if law_id and law_id.strip():
        art = article.strip() if article and article.strip() else None
        return law_id.strip(), art

    text = focus.strip()
    if not text:
        return None, None

    match = _LAW_ID_ARTICLE_RE.search(text)
    if match:
        return match.group("law_id").lower(), match.group("article")

    # Resolve unambiguous statute title queries (e.g. "证券法" or "《证券法》第137条") via skeleton index.
    catalog_path = root / "reports/national_300_skeleton_index.json"
    if not catalog_path.is_file():
        return None, None
    try:
        catalog = json.loads(catalog_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None, None
    statutes = catalog.get("statutes") if isinstance(catalog, dict) else None
    if not isinstance(statutes, list):
        return None, None

    art_match = _ZH_ARTICLE_RE.search(text)
    parsed_article = art_match.group(1) if art_match else (article.strip() if article and article.strip() else None)
    clean_title = _ZH_ARTICLE_RE.sub("", text).replace("《", "").replace("》", "").strip()
    if len(clean_title) < 2:
        return None, None

    exact_hits: list[str] = []
    for row in statutes:
        if not isinstance(row, dict) or not row.get("law_id"):
            continue
        title = str(row.get("title_zh", "")).strip()
        short = title.removeprefix("中华人民共和国")
        if clean_title in {title, short}:
            exact_hits.append(str(row["law_id"]))
    if len(exact_hits) == 1:
        return exact_hits[0], parsed_article
    return None, None


def lookup_existing_coverage(
    root: Path = ROOT,
    *,
    law_id: str | None = None,
    article: str | None = None,
    focus: str = "",
    article_index: dict | None = None,
) -> dict | None:
    """Consult article_dedup_index for all existing modules & shards covering a queried law/article."""
    resolved_law, resolved_art = _resolve_law_article_query(
        root, law_id=law_id, article=article, focus=focus
    )
    if not resolved_law:
        return None
    idx = article_index if article_index is not None else article_dedup_index.build_article_index(root)
    return article_dedup_index.lookup_article(idx, resolved_law, resolved_art)


def milestones(text):
    """Keep the roadmap as the source of open milestone work."""
    section = None
    for line, raw in enumerate(text.splitlines(), 1):
        if raw.startswith("#"):
            heading = re.match(r"^#### (M\d+\.\d+)", raw) or re.match(r"^### (第四阶段|Stage IV\b)", raw)
            section = heading[1] if heading else None
        if section and raw.startswith("- [ ] "):
            yield {"milestone": section, "line": line, "task": raw[6:].strip("*").split("**")[0]}


def priority(row):
    kinds = {link["kind"] for link in row.get("links", [])}
    return (row.get("status") == "reopened", "objection" in kinds, bool(row.get("high")))


def historical_references():
    """Index the cascade audit's source repeals separately from target-law status."""
    index = defaultdict(list)
    for item in build_review.rows(ROOT / "results/cross_level_cascade/cascade_items.jsonl"):
        if (item["category"] == "repealed_source_historical_ref"
                and item["source_artifact"] == "results/ji_static_audit/faults.jsonl"):
            index[item["source_id"]].append({
                key: item[key] for key in (
                    "source_id", "target_short_title", "source_repealed_on", "anchor_date",
                    "source_repealing_instrument", "source_repealing_official_url",
                )
            })
    return index


def batches(groups, seed, focus=""):
    """One shortlist per question type. Never infer a legal conclusion or a vacant task."""
    for kind, rows in zip(build_review.GROUP_NAMES, groups, strict=True):
        by_law = defaultdict(list)
        for row in rows:
            if not build_review.available(row, focus):
                continue
            law = row["title"].split("》", 1)[0].lstrip("《")
            by_law[law].append(row)
        if not by_law:
            continue
        # Vary equally suitable batches across simultaneous sessions. Keep related
        # objections together and preserve the same choice when replaying a seed.
        def rank(law):
            items = by_law[law]
            reopened, objection, high = max(map(priority, items))
            return reopened, objection, len(items) > 1, high, build_review.digest(seed + law)

        law = max(by_law, key=rank)
        items = sorted(by_law[law], key=priority, reverse=True)
        historical = historical_references() if kind == "references" else {}
        examples = []
        for row in items[:3]:
            title = row["title"]
            if row.get("sides"):
                title += " " + " / ".join(side["label"] for side in row["sides"])
            proofs = sorted({part["proof"] for part in [row, *row.get("other", [])] if part.get("proof")})
            example = {
                "title": title, "id": row["id"], "status": row.get("status", "pending"),
                "proof_files": proofs, "history": [f"{link['kind']} {link['source']}" for link in row.get("links", [])],
                "url": f"https://lean-cn-law.com/review.html#{row['id']}",
            }
            notes = [
                note for channel, rid in row.get("evidence", {}).get("sources", [])
                if channel == "ji_static_audit" for note in historical.get(rid, [])
            ]
            if notes:
                example["historical_references"] = notes
            examples.append(example)
        yield {"kind": kind, "law": law, "count": len(items), "examples": examples}


# Read links and routing metadata only. Retrieve the full selected thread separately.
_OWNER, _NAME = DEFAULT_REPO.split("/")
_REPOSITORY = f'repository(owner:"{_OWNER}", name:"{_NAME}")'
_PROJECT = f'organization(login:"{_OWNER}") {{ projectV2(number:1)'
_QUERIES = {
    "issues": ("issues(states:OPEN,", "assignees { totalCount } labels(first:20) { nodes { name } }"),
    "prs": ("pullRequests(states:OPEN,", """isDraft headRefOid
        reviews(last:1, states:[CHANGES_REQUESTED]) { nodes { url } }"""),
    "discussions": ("discussions(orderBy:{field:UPDATED_AT,direction:DESC},", "closed isAnswered"),
    "project": ("items(", """
        fullDatabaseId isArchived updatedAt
        status: fieldValueByName(name:"Status") { ... on ProjectV2ItemFieldSingleSelectValue { name } }
        track: fieldValueByName(name:"Track") { ... on ProjectV2ItemFieldSingleSelectValue { name } }
        content {
          __typename
          ... on Issue { title url state assignees { totalCount } }
          ... on DraftIssue { title assignees { totalCount } }
          ... on PullRequest { title url state isDraft }
        }
    """),
}


def fetch_queue(source, token):
    project = source == "project"
    connection, fields = _QUERIES[source]
    if not project:
        fields += " title url updatedAt comments(last:1) { totalCount nodes { url } }"
    query = "query($cursor:String) { " + (_PROJECT if project else _REPOSITORY) + " { items: " + connection + """
      first:50, after:$cursor) {
        totalCount pageInfo { hasNextPage endCursor }
        nodes { """ + fields + """ }
      }
    } }""" + ("}" if project else "")
    nodes, seen = [], set()
    cursor = None
    expected_total = None
    while True:
        result, _ = _gh_request("POST", f"{API_BASE}/graphql", token,
                                {"query": query, "variables": {"cursor": cursor}})
        if result.get("errors"):
            raise ValueError("incomplete GraphQL response")
        data = result["data"]
        page = (data["organization"]["projectV2"] if project else data["repository"])["items"]
        if cursor is None:
            expected_total = page["totalCount"]
        elif page["totalCount"] != expected_total:
            raise ValueError("queue changed during scan")
        nodes.extend(page["nodes"])
        info = page["pageInfo"]
        if not info["hasNextPage"]:
            break
        cursor = info["endCursor"]
        if not cursor or cursor in seen:
            raise ValueError("invalid pagination")
        seen.add(cursor)
    key = "fullDatabaseId" if project else "url"
    if len({node[key] for node in nodes}) != len(nodes) or len(nodes) != expected_total:
        raise ValueError("queue changed during scan")
    return nodes


def summarize(source, nodes):
    active = []
    for node in nodes:
        if source == "project":
            item = node["content"]
            status = (node["status"] or {}).get("name")
            if not item or item["__typename"] == "REDACTED" or not node["fullDatabaseId"]:
                raise ValueError("inaccessible card")
            if node["isArchived"] or status == "Done / 已完成":
                continue
            active.append({**item, "status": status, "track": (node["track"] or {}).get("name"),
                           "updatedAt": node["updatedAt"], "card": f"{BOARD}?pane=issue&itemId={node['fullDatabaseId']}"})
        elif not node.get("closed"):
            active.append(node)
    return {"scanned": len(nodes), "active": active}


def community(token):
    queues = {}
    for source in _QUERIES:
        try:
            if not token:
                raise ValueError("authentication unavailable")
            queues[source] = summarize(source, fetch_queue(source, token))
        except (RuntimeError, OSError, ValueError, KeyError, TypeError, AttributeError):
            queues[source] = {"unavailable": True}
    return queues


def concise(brief, focus):
    yield f"docs/ROADMAP.md • seed {brief['seed']}"
    compass = brief.get("priorities")
    if isinstance(compass, dict) and compass.get("priorities"):
        yield "Phase-3 deep priorities (post-293/300):"
        for item in compass["priorities"]:
            yield f"  {item['rank']}. {item['summary']}"
    coverage = brief.get("existing_coverage")
    if isinstance(coverage, dict):
        label = (
            f"{coverage['law_id']}#{coverage['article']}"
            if coverage.get("article")
            else coverage["law_id"]
        )
        entries = coverage.get("entries") or []
        modules = coverage.get("modules") or []
        shards = coverage.get("shards") or []
        yield (
            f"Existing coverage for {label}: {len(entries)} registration(s) across "
            f"{len(modules)} module(s) / {len(shards)} shard(s)"
        )
        for mod in modules:
            mod_shards = sorted({e["shard"] for e in entries if e.get("module") == mod})
            yield f"  - {mod} ({', '.join(mod_shards)})"
        frag = coverage.get("fragmentation")
        if isinstance(frag, dict):
            yield (
                f"  Canonical directory for {coverage['law_id']}: {frag['canonical_directory']} "
                f"({frag['directory_count']} dir(s), {frag['module_count']} module(s), "
                f"{frag['article_count']} article(s))"
            )
    for item in brief["roadmap"]:
        yield f"L{item['line']} {item['milestone']} {item['task']}"
    for batch in brief["batches"]:
        yield f"{batch['kind']} · {batch['law']} ({batch['count']})"
        for item in batch["examples"]:
            yield "  " + " ".join([item["title"], item["url"], *item["proof_files"], *item["history"]])
            for note in item.get("historical_references", []):
                yield (f"    历史引证 {note['source_id']} → 《{note['target_short_title']}》"
                       f" · 来源司法解释于 {note['source_repealed_on']} 废止，早于对照日 {note['anchor_date']}"
                       f" · {note['source_repealing_instrument']} {note['source_repealing_official_url']}")
    if brief["github"] == "offline":
        yield "GitHub offline"
    else:
        for source, feed in brief["github"].items():
            if feed.get("unavailable"):
                yield f"{source} unavailable"
                continue
            rows = feed["active"]
            hits = [r for r in rows if focus.casefold() in r["title"].casefold()]
            yield f"{source} • {feed['scanned']} scanned / {len(rows)} active / {len(hits)} shown"
            for row in hits:
                line = [row.get("card") or row["url"], row["title"]]
                if row.get("isDraft"):
                    line.append("Draft PR")
                if row.get("status"):
                    line.append(row["status"])
                if row.get("assignees", {}).get("totalCount"):
                    line.append("assigned")
                if row.get("reviews", {}).get("nodes"):
                    line.append("past change request " + row["reviews"]["nodes"][0]["url"])
                yield "  " + " · ".join(line)
    yield brief["next"]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", action="store_true", help="Also read Projects, Discussions, issues and PRs")
    parser.add_argument("--json", action="store_true", help="Include full queue metadata, regardless of title filter")
    parser.add_argument("--focus", default="", help="Filter examples by department/title/ID and GitHub rows by title")
    parser.add_argument("--law-id", default=None, help="Inspect all existing coverage modules/shards for a law_id (e.g. cn_03_013)")
    parser.add_argument("--article", default=None, help="Optional article key paired with --law-id (e.g. 137 or 17_1)")
    parser.add_argument("--seed", help="Replay a selection on the same inputs")
    args = parser.parse_args(argv)
    seed = args.seed or secrets.token_hex(4)
    data = build_review.collect()
    article_index = article_dedup_index.build_article_index(ROOT)
    brief = {
        "roadmap": list(milestones((ROOT / "docs/ROADMAP.md").read_text(encoding="utf-8"))),
        "seed": seed,
        "priorities": compute_compass_priorities(ROOT, article_index=article_index),
        "batches": list(batches(data["groups"], seed, args.focus)),
        "github": community(_resolve_github_token()) if args.live else "offline",
        "next": "Check scope, current claims, replies, PR diffs and main before choosing. Missing data is unknown.",
    }
    existing = lookup_existing_coverage(
        ROOT,
        law_id=args.law_id,
        article=args.article,
        focus=args.focus,
        article_index=article_index,
    )
    if existing is not None:
        brief["existing_coverage"] = existing
    text = json.dumps(brief, ensure_ascii=False) if args.json else "\n".join(concise(brief, args.focus))
    sys.stdout.buffer.write((text + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
