#!/usr/bin/env python3
"""Two-class generated-content isolation for lean-cn-law topic PRs.

Distinguishes:
  - Class A (pure auto-generated global files): must remain untouched on ordinary
    topic PRs unless the PR modifies the corresponding generator script itself.
  - Class B (mixed human-prose + auto-sync marker-block files): manual prose edits
    OUTSIDE paired auto-sync marker blocks are allowed, while any edit INSIDE a
    marker block (without modifying its generator script) or any missing,
    duplicated, or reversed marker fails closed.
"""

from __future__ import annotations

from collections.abc import Sequence
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from topic_base import TopicBaseError, topic_merge_base, read_base_file

ROOT = Path(__file__).resolve().parent.parent
TRUSTED_SYNC_BRANCHES: frozenset[str] = frozenset({"bot/sync-status", "bot/sync-contributors"})
TRUSTED_SYNC_LOGINS: frozenset[str] = frozenset(
    {"github-actions[bot]", "lean-cn-law-sync[bot]", "lean-cn-law-agent[bot]"}
)

# Class A: pure auto-generated global files refreshed by post-merge workflows.
SKELETON_GENERATOR_SCRIPTS: frozenset[str] = frozenset(
    {
        "scripts/build_skeleton.py",
        "scripts/corpus_manifest.py",
        "scripts/parsers.py",
        "scripts/dated_references.py",
        "scripts/edition_history.py",
        "scripts/citation_index.py",
        "scripts/civil_structure.py",
        "scripts/generation/temporal_validity.py",
    }
)

CLASS_A_GENERATED_HOTSPOTS: frozenset[str] = frozenset(
    {
        "CnLaw.lean",
        "CnLaw/AxiomAudit.lean",
        "CnLaw/Generated/CorpusDigests.lean",
        "CnLaw/Generated/SkeletonProofs.lean",
        "CnLaw/Generated/DatedReferenceData.lean",
        "CnLaw/Generated/ValidityEvents.lean",
        "CnLaw/Generated/EditionHistory.lean",
        "reports/citation_index.json",
        "reports/skeleton_audit.json",
        "reports/civil_structure_refs.json",
        "reports/outdated_references.json",
        "results/SCHEMA.md",
        "results/faults.csv",
        "results/faults.json",
        "results/faults.jsonl",
        "results/summary.csv",
        "results/summary.json",
        "results/by-family/reference.csv",
        "results/by-family/numbering.csv",
        "results/by-family/wording.csv",
        "results/by-family/logic.csv",
        "results/by-family/outdated.csv",
        "results/unified_defects_ledger.json",
        "site/assets/defects_ledger.json",
        "site/assets/contributors.json",
        "site/docs/dashboard.html",
        "site/en/docs/dashboard.html",
        "site/defects/index.html",
        "site/en/defects/index.html",
        "site/research/phase-3.html",
        "site/en/research/phase-3.html",
        "site/theorem-map/index.html",
        "site/en/theorem-map/index.html",
        "site/assets/theorem-map/progress-data.js",
        "site/assets/theorem-map/explain-data.js",
        "reports/norm_verify_article_conclusions.json",
        "CnLaw/Generated/NormVerify.lean",
    }
)

# Generator scripts permitted to regenerate their owned Class A targets in the same PR.
CLASS_A_GENERATOR_SCRIPTS: dict[str, frozenset[str]] = {
    "CnLaw.lean": frozenset({"scripts/sync_registry.py"}),
    "CnLaw/AxiomAudit.lean": frozenset({"scripts/sync_registry.py"}),
    "CnLaw/Generated/CorpusDigests.lean": SKELETON_GENERATOR_SCRIPTS,
    "CnLaw/Generated/SkeletonProofs.lean": SKELETON_GENERATOR_SCRIPTS,
    "CnLaw/Generated/DatedReferenceData.lean": SKELETON_GENERATOR_SCRIPTS,
    "CnLaw/Generated/ValidityEvents.lean": SKELETON_GENERATOR_SCRIPTS,
    "CnLaw/Generated/EditionHistory.lean": SKELETON_GENERATOR_SCRIPTS,
    "reports/citation_index.json": SKELETON_GENERATOR_SCRIPTS,
    "reports/skeleton_audit.json": SKELETON_GENERATOR_SCRIPTS,
    "reports/civil_structure_refs.json": SKELETON_GENERATOR_SCRIPTS,
    "reports/outdated_references.json": frozenset(
        {"scripts/scan_outdated_references.py", "scripts/corpus_manifest.py"}
    ),
    "results/SCHEMA.md": SKELETON_GENERATOR_SCRIPTS,
    "results/faults.csv": SKELETON_GENERATOR_SCRIPTS,
    "results/faults.json": SKELETON_GENERATOR_SCRIPTS,
    "results/faults.jsonl": SKELETON_GENERATOR_SCRIPTS,
    "results/summary.csv": SKELETON_GENERATOR_SCRIPTS,
    "results/summary.json": SKELETON_GENERATOR_SCRIPTS,
    "results/by-family/reference.csv": SKELETON_GENERATOR_SCRIPTS,
    "results/by-family/numbering.csv": SKELETON_GENERATOR_SCRIPTS,
    "results/by-family/wording.csv": SKELETON_GENERATOR_SCRIPTS,
    "results/by-family/logic.csv": SKELETON_GENERATOR_SCRIPTS,
    "results/by-family/outdated.csv": SKELETON_GENERATOR_SCRIPTS,
    "results/unified_defects_ledger.json": frozenset({"scripts/build_defect_ledger.py"}),
    "site/assets/defects_ledger.json": frozenset({"scripts/build_defect_ledger.py", "scripts/build_site.py"}),
    "site/assets/contributors.json": frozenset({"scripts/sync_contributors.py"}),
    "site/docs/dashboard.html": frozenset({"scripts/build_site.py"}),
    "site/en/docs/dashboard.html": frozenset({"scripts/build_site.py"}),
    "site/defects/index.html": frozenset({"scripts/build_site.py", "scripts/build_defect_ledger.py"}),
    "site/en/defects/index.html": frozenset({"scripts/build_site.py", "scripts/build_defect_ledger.py"}),
    "site/research/phase-3.html": frozenset({"scripts/build_site.py"}),
    "site/en/research/phase-3.html": frozenset({"scripts/build_site.py"}),
    "site/theorem-map/index.html": frozenset(
        {"scripts/build_site.py", "scripts/theorem_map_build.py", "scripts/build_theorem_map.py"}
    ),
    "site/en/theorem-map/index.html": frozenset(
        {"scripts/build_site.py", "scripts/theorem_map_build.py", "scripts/build_theorem_map.py"}
    ),
    "site/assets/theorem-map/progress-data.js": frozenset(
        {"scripts/theorem_map_build.py", "scripts/build_theorem_map.py", "scripts/build_site.py"}
    ),
    "site/assets/theorem-map/explain-data.js": frozenset(
        {"scripts/theorem_map_build.py", "scripts/build_theorem_map.py", "scripts/build_site.py"}
    ),
    "reports/norm_verify_article_conclusions.json": frozenset({"scripts/build_norm_verify.py"}),
    "CnLaw/Generated/NormVerify.lean": frozenset({"scripts/build_norm_verify.py"}),
}

# Paired auto-sync markers synced with scripts/sync_registry.py & scripts/sync_contributors.py.
MARKER_STATUS_SUMMARY: tuple[str, str] = ("<!-- status-summary:start -->", "<!-- status-summary:end -->")
MARKER_STATUS: tuple[str, str] = ("<!-- status:start -->", "<!-- status:end -->")
MARKER_PORTAL_PROGRESS: tuple[str, str] = ("<!-- portal-progress:start -->", "<!-- portal-progress:end -->")
MARKER_MAPPING_SHARDS: tuple[str, str] = ("<!-- mapping-shards:start -->", "<!-- mapping-shards:end -->")
MARKER_TOPIC_NOTES: tuple[str, str] = ("<!-- topic-notes:start -->", "<!-- topic-notes:end -->")
MARKER_CONTRIBUTORS: tuple[str, str] = ("<!-- contributors:start -->", "<!-- contributors:end -->")

# Class B: mixed human-prose + auto-sync marker-block files.
CLASS_B_MARKER_HOTSPOTS: dict[str, tuple[tuple[str, str], ...]] = {
    "README.md": (MARKER_STATUS_SUMMARY, MARKER_CONTRIBUTORS),
    "README_EN.md": (MARKER_STATUS_SUMMARY, MARKER_CONTRIBUTORS),
    "docs/README.md": (MARKER_TOPIC_NOTES,),
    "docs/en/README.md": (MARKER_TOPIC_NOTES,),
    "docs/STATUS.md": (MARKER_STATUS,),
    "docs/en/STATUS.md": (MARKER_STATUS,),
    "docs/legal-mapping.md": (MARKER_MAPPING_SHARDS,),
    "docs/en/legal-mapping.md": (MARKER_MAPPING_SHARDS,),
    "site/index.html": (MARKER_PORTAL_PROGRESS,),
    "site/en/index.html": (MARKER_PORTAL_PROGRESS,),
}

CLASS_B_MIXED_HOTSPOTS: frozenset[str] = frozenset(CLASS_B_MARKER_HOTSPOTS)

CLASS_B_MARKER_GENERATORS: dict[tuple[str, str], frozenset[str]] = {
    MARKER_STATUS_SUMMARY: frozenset({"scripts/sync_registry.py"}),
    MARKER_STATUS: frozenset({"scripts/sync_registry.py"}),
    MARKER_PORTAL_PROGRESS: frozenset({"scripts/sync_registry.py", "scripts/build_site.py"}),
    MARKER_MAPPING_SHARDS: frozenset({"scripts/sync_registry.py"}),
    MARKER_TOPIC_NOTES: frozenset({"scripts/sync_registry.py"}),
    MARKER_CONTRIBUTORS: frozenset({"scripts/sync_contributors.py"}),
}

MANIFEST_APPEND_ALLOW_SCRIPTS: frozenset[str] = frozenset(
    {"scripts/fetch_corpus.py", "scripts/corpus_manifest.py"}
)

# Backward-compatible union of all Class A and Class B hotspot paths.
FORBIDDEN_TOPIC_HOTSPOTS: frozenset[str] = CLASS_A_GENERATED_HOTSPOTS | CLASS_B_MIXED_HOTSPOTS


def extract_marker_block(text: str, start_marker: str, end_marker: str, label: str) -> str:
    """Extract content strictly inside a single well-formed marker pair, failing closed on corruption."""
    start_count = text.count(start_marker)
    end_count = text.count(end_marker)
    if start_count == 0 or end_count == 0:
        raise ValueError(
            f"{label}: missing required auto-sync marker pair {start_marker} .. {end_marker} "
            f"(found start={start_count}, end={end_count})"
        )
    if start_count > 1 or end_count > 1:
        raise ValueError(
            f"{label}: duplicated auto-sync marker pair {start_marker} .. {end_marker} "
            f"(found start={start_count}, end={end_count})"
        )
    start_idx = text.index(start_marker)
    end_idx = text.index(end_marker)
    if end_idx < start_idx:
        raise ValueError(
            f"{label}: reversed/corrupted auto-sync marker pair {start_marker} .. {end_marker}"
        )
    return text[start_idx + len(start_marker) : end_idx]


def _normalize_rel(path: str) -> str:
    return path.strip().replace("\\", "/")


def _git_nul_paths(root: Path, *args: str) -> list[str]:
    raw = subprocess.check_output(["git", *args, "-z"], cwd=root)
    return sorted(
        {
            _normalize_rel(item)
            for item in raw.decode("utf-8").split("\0")
            if _normalize_rel(item)
        }
    )


def collect_topic_git_paths(root: Path, base_sha: str) -> dict[str, list[str]]:
    """Collect topic, staged, unstaged, and untracked paths preserving deletions & rename endpoints."""
    from semantic_crosscheck import committed_scope

    _, _, topic = committed_scope(root, base_sha)
    committed = sorted({_normalize_rel(p) for p in topic if _normalize_rel(p)})
    staged = _git_nul_paths(root, "diff", "--no-renames", "--cached", "--name-only")
    unstaged = _git_nul_paths(root, "diff", "--no-renames", "--name-only")
    untracked = _git_nul_paths(root, "ls-files", "--others", "--exclude-standard")
    uncommitted = sorted(set(staged) | set(unstaged) | set(untracked))
    all_changed = sorted(set(committed) | set(uncommitted))
    return {
        "committed": committed,
        "staged": staged,
        "unstaged": unstaged,
        "untracked": untracked,
        "uncommitted": uncommitted,
        "all": all_changed,
    }


def check_generated_hotspot_isolation(
    root: Path,
    base_sha: str | None,
    changed_paths: Sequence[str],
    *,
    allow_hotspots: bool = False,
) -> list[str]:
    """Validate two-class generated hotspot isolation for topic PRs.

    Returns a list of error messages (empty when clean).
    """
    normalized = sorted({_normalize_rel(p) for p in changed_paths if _normalize_rel(p)})
    changed_set = set(normalized)
    # The local opt-in and trusted bot dispatches permit only generated
    # outputs. They never exempt the central manifest from its own guard.
    if allow_hotspots:
        normalized = []
    if base_sha and ("corpus/manifest.json" in changed_set or FORBIDDEN_TOPIC_HOTSPOTS.intersection(normalized)):
        try:
            base_sha = topic_merge_base(root, base_sha)
        except TopicBaseError as exc:
            return [str(exc)]
    restore_ref = base_sha if base_sha else "origin/main"
    errors: list[str] = []

    # 1. Class A: pure auto-generated global files.
    disallowed_class_a: list[str] = []
    for rel in normalized:
        if rel not in CLASS_A_GENERATED_HOTSPOTS:
            continue
        allowed_generators = CLASS_A_GENERATOR_SCRIPTS.get(rel, frozenset())
        if changed_set & allowed_generators:
            continue
        disallowed_class_a.append(rel)

    if disallowed_class_a:
        restore_cmd = f"git checkout {restore_ref} -- {' '.join(disallowed_class_a)}"
        errors.append(
            "Topic PR touched Class A pure auto-generated global hotspot file(s) without modifying their "
            f"generator script (restore to base and let post-merge sync-status.yml refresh): {disallowed_class_a}. "
            f"Restore command: `{restore_cmd}`"
        )

    # 2. Class B: mixed human-prose + auto-sync marker-block files.
    for rel in normalized:
        marker_pairs = CLASS_B_MARKER_HOTSPOTS.get(rel)
        if not marker_pairs:
            continue
        target = root / rel
        if not target.is_file():
            errors.append(
                f"{rel}: Class B mixed hotspot file is missing/deleted on disk; "
                f"restore with `git checkout {restore_ref} -- {rel}`"
            )
            continue

        current_text = target.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n")

        # Validate every expected marker pair on the working-tree version first (fail closed).
        current_blocks: dict[tuple[str, str], str] = {}
        marker_corrupted = False
        for start_marker, end_marker in marker_pairs:
            try:
                current_blocks[(start_marker, end_marker)] = extract_marker_block(
                    current_text, start_marker, end_marker, rel
                )
            except ValueError as exc:
                marker_corrupted = True
                errors.append(
                    f"{exc} (Class B hotspot marker integrity check failed; "
                    f"restore with `git checkout {restore_ref} -- {rel}`)"
                )
        if marker_corrupted:
            continue

        # Determine which marker blocks still require comparison against base_sha.
        unchecked_pairs = [
            pair
            for pair in marker_pairs
            if not (changed_set & CLASS_B_MARKER_GENERATORS.get(pair, frozenset()))
        ]
        if not unchecked_pairs:
            continue

        if not base_sha:
            errors.append(
                f"{rel}: Class B mixed hotspot file was modified without a base SHA to verify "
                f"auto-sync marker-block isolation; restore with `git checkout {restore_ref} -- {rel}`"
            )
            continue

        try:
            base_text = read_base_file(root, base_sha, rel)
        except TopicBaseError as exc:
            errors.append(
                f"{rel}: cannot verify Class B auto-sync marker block against base {base_sha} ({exc}); "
                f"restore with `git checkout {restore_ref} -- {rel}`"
            )
            continue

        if base_text is None:
            errors.append(
                f"{rel}: Class B mixed hotspot file not found at base {base_sha}; "
                "cannot verify marker-block isolation"
            )
            continue

        base_norm = base_text.replace("\r\n", "\n")
        for start_marker, end_marker in unchecked_pairs:
            try:
                base_block = extract_marker_block(
                    base_norm, start_marker, end_marker, f"{base_sha}:{rel}"
                )
            except ValueError as exc:
                errors.append(f"{exc} (base Class B marker block unreadable)")
                continue

            if current_blocks[(start_marker, end_marker)] != base_block:
                errors.append(
                    f"{rel}: Class B mixed hotspot altered content INSIDE auto-sync marker block "
                    f"{start_marker} .. {end_marker} (manual prose edits outside marker blocks are allowed, "
                    "but marker-block content must stay identical to base unless its generator script is changed). "
                    f"Restore command: `git checkout {restore_ref} -- {rel}`"
                )

    # 3. Sharded corpus manifest guard: forbid appending new corpus IDs to central corpus/manifest.json.
    if "corpus/manifest.json" in changed_set and not (changed_set & MANIFEST_APPEND_ALLOW_SCRIPTS):
        manifest_path = root / "corpus/manifest.json"
        if not manifest_path.is_file():
            errors.append(
                f"corpus/manifest.json: missing/deleted on disk; restore with `git checkout {restore_ref} -- corpus/manifest.json`"
            )
        elif not base_sha:
            errors.append(
                "corpus/manifest.json: modified without a base SHA to verify no new entries were appended "
                f"(add new statutes via corpus/manifest.d/<id>.json instead). Restore command: `git checkout {restore_ref} -- corpus/manifest.json`"
            )
        else:
            try:
                base_manifest_text = read_base_file(root, base_sha, "corpus/manifest.json")
                cur_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
                base_manifest = json.loads(base_manifest_text) if base_manifest_text is not None else None
            except (TopicBaseError, OSError, json.JSONDecodeError) as exc:
                errors.append(
                    f"corpus/manifest.json: cannot verify manifest shard isolation against base {base_sha} ({exc}); "
                    f"restore with `git checkout {restore_ref} -- corpus/manifest.json`"
                )
            else:
                if not isinstance(cur_manifest, dict) or not isinstance(base_manifest, dict):
                    errors.append(
                        f"corpus/manifest.json: unreadable base or working-tree manifest; restore with `git checkout {restore_ref} -- corpus/manifest.json`"
                    )
                else:
                    def _ids(doc: dict) -> set[str]:
                        out: set[str] = set()
                        for bucket in ("corpora", "historical_editions"):
                            for item in doc.get(bucket, []):
                                if isinstance(item, dict) and isinstance(item.get("id"), str):
                                    out.add(item["id"])
                        return out

                    added_ids = sorted(_ids(cur_manifest) - _ids(base_manifest))
                    if added_ids:
                        examples = ", ".join(f"corpus/manifest.d/{cid}.json" for cid in added_ids[:3])
                        errors.append(
                            f"corpus/manifest.json: do not append new corpus entries ({added_ids}) to central corpus/manifest.json; "
                            f"create one-file shard(s) instead ({examples}) and run `python scripts/build_skeleton.py --only <id>`. "
                            f"Restore command: `git checkout {restore_ref} -- corpus/manifest.json`"
                        )

    return errors


def is_trusted_sync_event(event_path: str | Path | None = None) -> bool:
    """Recognize same-repo rolling sync PRs and their built-in token dispatches.

    Never trusts fork PRs even if a fork names its branch `bot/sync-status`.
    """
    raw_path = event_path if event_path is not None else os.environ.get("GITHUB_EVENT_PATH")
    if not raw_path:
        return False
    path = Path(raw_path)
    if not path.is_file():
        return False
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    if not isinstance(payload, dict):
        return False
    repo = payload.get("repository")
    if not isinstance(repo, dict):
        return False
    repo_full = str(repo.get("full_name", "")).strip()
    # publish_sync_branch.sh dispatches directly on the sync branch with
    # GITHUB_TOKEN. There is no pull_request object in this event.
    if os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch":
        sender = payload.get("sender")
        ref = os.environ.get("GITHUB_REF", "")
        branch = ref.removeprefix("refs/heads/")
        return (
            bool(repo_full)
            and repo_full == os.environ.get("GITHUB_REPOSITORY")
            and ref.startswith("refs/heads/")
            and branch in TRUSTED_SYNC_BRANCHES
            and payload.get("ref") in (branch, ref)
            and isinstance(sender, dict)
            and sender.get("login") == os.environ.get("GITHUB_ACTOR") == "github-actions[bot]"
        )
    pr = payload.get("pull_request")
    if not isinstance(pr, dict):
        return False
    head = pr.get("head")
    user = pr.get("user")
    if not isinstance(head, dict) or not isinstance(user, dict):
        return False
    head_repo = head.get("repo")
    head_repo_full = str(head_repo.get("full_name", "")).strip() if isinstance(head_repo, dict) else ""
    head_ref = str(head.get("ref", "")).strip()
    login = str(user.get("login", "")).strip()
    return (
        bool(repo_full)
        and head_repo_full == repo_full
        and head_ref in TRUSTED_SYNC_BRANCHES
        and login in TRUSTED_SYNC_LOGINS
    )


def _resolve_base_sha(root: Path, ref: str) -> str:
    return subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}"],
        cwd=root,
        text=True,
    ).strip()


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check-topic",
        action="store_true",
        help="Validate two-class generated hotspot isolation against --base",
    )
    parser.add_argument(
        "--base",
        default=None,
        help="Base Git commit or ref; when omitted (e.g. push/no-base), topic diff check exits 0",
    )
    parser.add_argument(
        "--ci",
        action="store_true",
        help="Recognize trusted same-repo sync bot PRs and workflow dispatches",
    )
    parser.add_argument("--allow-hotspots", action="store_true", help="Allow local generation; still check manifest")
    args = parser.parse_args(argv)
    if args.allow_hotspots and (args.ci or not args.base):
        parser.error("--allow-hotspots requires a local --base without --ci")
    if not args.check_topic:
        parser.error("Specify --check-topic")
    if not args.base:
        print("generated_hotspots: no --base specified; skipping topic hotspot isolation check.")
        return 0
    trusted = args.ci and is_trusted_sync_event()
    if trusted:
        print("generated_hotspots: trusted same-repo sync bot event; allowing generated hotspot refresh.")
    base_sha = _resolve_base_sha(ROOT, args.base)
    changed = collect_topic_git_paths(ROOT, base_sha)["all"]
    errors = check_generated_hotspot_isolation(
        ROOT, base_sha, changed, allow_hotspots=args.allow_hotspots or trusted
    )
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    print(f"generated_hotspots: PASS ({len(changed)} changed path(s) checked against {base_sha[:10]})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
