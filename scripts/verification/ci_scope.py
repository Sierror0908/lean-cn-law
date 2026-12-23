"""Decide which checks a PR merge needs. Run from the repository root."""

import os
import re
import subprocess


def _plain_path(path: str) -> bool:
    return path.isprintable() and "\\" not in path and all(
        part not in {"", ".", ".."} and part == part.strip() for part in path.split("/")
    )


def is_document(path: str) -> bool:
    if not _plain_path(path):
        return False
    if path in {
        "README.md", "README_EN.md", "CONTRIBUTING.md", "CONTRIBUTING_EN.md",
        "AGENTS.md", "ARCHITECTURE.md", "GOVERNANCE.md", ".github/PULL_REQUEST_TEMPLATE.md",
    }:
        return True
    # Official Agent Skill Markdown files run doc/infra/brief/RSI-evidence checks
    # without Lean compilation; non-Markdown files under .agents/skills/ stay full CI.
    if path.startswith(".agents/skills/") and path.endswith(".md") and not path.endswith("/.md"):
        return True
    # Only the HTML counterparts of documentation are eligible under site/.
    if re.fullmatch(r"site/(?:en/)?docs/[^/]+\.html", path):
        return not path.endswith("/dashboard.html")
    if not path.startswith("docs/") or not path.endswith(".md"):
        return False
    relative = path.removeprefix("docs/").removeprefix("en/")
    # Mapping shards and calibration reports are checked against model evidence.
    return not relative.startswith("mapping/") and relative not in {
        "legal-mapping.md", "guiding-case-calibration.md",
    }


# Existing regular files only. The lightweight job executes this exact
# governance test and the site checks. New paths and deletions stay full.
PRESENTATION_FILES = frozenset({
    ".github/CODEOWNERS",
    "scripts/tests/test_triage_and_rsi.py",
    "site/assets/wechat-group-qr.png",
    "site/wechat/uplocal/qrcode.png",
    "site/assets/style.css",
    "site/assets/review.css",
    "site/assets/cross-review.css",
    "site/assets/theorem-map/theorem-map.css",
})


# A PR confined to these statute modeling paths still runs every Lean, conformance,
# review-data and site-build check; only the headless-browser probes are skipped.
# Anything else, including new paths outside the allowlist, executable bits,
# symlinks and non-PR events, keeps the browser probes.
STATUTE_PATHS = (
    "CnLaw/Generated/", "CnLaw/Semantics/", "data/semantic_coverage/",
    "docs/en/mapping/", "docs/en/topics/", "docs/mapping/", "docs/topics/",
)

# Non-Lean generated status, dashboard, ledger, and contributor files that
# trusted same-repo bot sync dispatches may refresh without recompiling Lean.
# Any `.lean` file (e.g. CnLaw.lean, AxiomAudit.lean, Generated/*/NormVerify.lean),
# deletion, executable bit, symlink, or untrusted ref/actor stays full CI.
TRUSTED_SYNC_REFS = frozenset({
    "refs/heads/bot/sync-status",
    "refs/heads/bot/sync-contributors",
})
TRUSTED_SYNC_ACTORS = frozenset({"github-actions[bot]"})
TRUSTED_SYNC_REPOSITORIES = frozenset({"lean-cn-law/lean-cn-law"})

SYNC_NON_LEAN_FILES = frozenset({
    "README.md",
    "README_EN.md",
    "docs/README.md",
    "docs/en/README.md",
    "docs/STATUS.md",
    "docs/en/STATUS.md",
    "docs/legal-mapping.md",
    "docs/en/legal-mapping.md",
    "reports/citation_index.json",
    "reports/skeleton_audit.json",
    "reports/civil_structure_refs.json",
    "reports/outdated_references.json",
    "reports/norm_verify_article_conclusions.json",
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
    "site/index.html",
    "site/en/index.html",
    "site/docs/dashboard.html",
    "site/en/docs/dashboard.html",
    "site/defects/index.html",
    "site/en/defects/index.html",
    "site/theorem-map/index.html",
    "site/en/theorem-map/index.html",
    "site/assets/theorem-map/progress-data.js",
    "site/assets/theorem-map/explain-data.js",
    "site/assets/defects_ledger.json",
    "site/assets/contributors.json",
    "site/research/phase-3.html",
    "site/en/research/phase-3.html",
})


# Regression shards receive the needs_browser_tests output under this name.
BROWSER_TESTS_ENV = "NEEDS_BROWSER_TESTS"


def browser_tests_skipped() -> bool:
    """Shards set the env var from needs_browser_tests; unset means run the probes."""
    return os.environ.get(BROWSER_TESTS_ENV, "true").strip().lower() == "false"


def _parse_raw_diff(raw: bytes):
    records = raw.decode("utf-8").split("\0")
    if not raw or records.pop() or len(records) % 2:
        return None
    changes = []
    for header, path in zip(records[::2], records[1::2]):
        old, new, _, _, status = header.split()
        changes.append((old, new, status, path))
    return changes


def _merge_changes(root):
    """Return (old_mode, new_mode, status, path) records for the PR merge, or None."""
    try:
        # Match verify_all --ci. Keep deletions visible even for cross-tree renames.
        subprocess.check_output(["git", "rev-parse", "--quiet", "--verify", "HEAD^2"], cwd=root)
        raw = subprocess.check_output(
            ["git", "diff", "--raw", "-z", "--no-renames", "HEAD^1", "HEAD", "--"], cwd=root,
        )
        return _parse_raw_diff(raw)
    except (OSError, subprocess.CalledProcessError, ValueError):
        return None


def _single_commit_changes(root):
    """Return (old_mode, new_mode, status, path) records for a single non-merge sync commit (HEAD^1..HEAD)."""
    try:
        # Reject merge commits on the single-commit sync fast path.
        merge_probe = subprocess.run(
            ["git", "rev-parse", "--quiet", "--verify", "HEAD^2"],
            cwd=root,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        if merge_probe.returncode == 0:
            return None
        subprocess.check_output(["git", "rev-parse", "--quiet", "--verify", "HEAD^1"], cwd=root)
        raw = subprocess.check_output(
            ["git", "diff", "--raw", "-z", "--no-renames", "HEAD^1", "HEAD", "--"], cwd=root,
        )
        return _parse_raw_diff(raw)
    except (OSError, subprocess.CalledProcessError, ValueError):
        return None


def _is_trusted_sync_dispatch(event: str, ref: str, actor: str, repository: str) -> bool:
    return (
        event == "workflow_dispatch"
        and ref in TRUSTED_SYNC_REFS
        and actor in TRUSTED_SYNC_ACTORS
        and repository in TRUSTED_SYNC_REPOSITORIES
    )


def docs_only(event: str, root=".", *, ref: str = "", actor: str = "", repository: str = "") -> bool:
    if _is_trusted_sync_dispatch(event, ref, actor, repository):
        changes = _single_commit_changes(root)
        if not changes:
            return False
        for old, new, status, path in changes:
            if (old, new, status) not in {
                (":000000", "100644", "A"), (":100644", "100644", "M"),
            } or not _plain_path(path) or path not in SYNC_NON_LEAN_FILES:
                return False
        return True
    if event != "pull_request":
        return False
    changes = _merge_changes(root)
    if changes is None:
        return False
    for old, new, status, path in changes:
        if (old, new, status) == (":100644", "100644", "M") and path in PRESENTATION_FILES:
            continue
        if (old, new, status) not in {
            (":000000", "100644", "A"), (":100644", "100644", "M"), (":100644", "000000", "D"),
        } or not is_document(path):
            return False
    return True


def needs_browser_tests(event: str, root=".") -> bool:
    if event != "pull_request":
        return True
    changes = _merge_changes(root)
    if not changes:
        return True
    for old, new, status, path in changes:
        if (old, new, status) not in {
            (":000000", "100644", "A"), (":100644", "100644", "M"), (":100644", "000000", "D"),
        }:
            return True
        if not _plain_path(path) or not path.startswith(STATUTE_PATHS):
            return True
    return False


if __name__ == "__main__":
    event = os.environ.get("GITHUB_EVENT_NAME", "")
    ref = os.environ.get("GITHUB_REF", "")
    actor = os.environ.get("GITHUB_ACTOR", "")
    repository = os.environ.get("GITHUB_REPOSITORY", "")
    print("docs_only=" + str(docs_only(event, ref=ref, actor=actor, repository=repository)).lower())
    print("needs_browser_tests=" + str(needs_browser_tests(event)).lower())
