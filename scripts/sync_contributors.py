#!/usr/bin/env python3
"""Synchronize the equal contributor wall across contributors.json and bilingual READMEs.

Collects ALL forms of open-source contribution equally:
  - Commit authors, committers, and `Co-authored-by:` trailers
  - Pull request authors
  - Pull request reviewers (via GraphQL with REST `pulls/{n}/reviews` fallback)
  - Issue authors
  - Issue & PR conversation comment authors (`issues/comments`)
  - Inline PR review comment authors (`pulls/comments`)
  - GitHub Discussions authors, comment authors, and nested reply authors (via GraphQL)

Excludes bots, mannequins, organizations, and configured automated agent accounts,
sorts contributors alphabetically by handle (case-insensitive), and updates:
  - site/assets/contributors.json
  - README.md (between <!-- contributors:start --> and <!-- contributors:end -->)
  - README_EN.md (between <!-- contributors:start --> and <!-- contributors:end -->)
"""

from __future__ import annotations

import argparse
import html
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "site" / "assets" / "contributors.json"
README_PATHS = (ROOT / "README.md", ROOT / "README_EN.md")

DEFAULT_REPO = "lean-cn-law/lean-cn-law"
DEFAULT_EXCLUDE = (
    "claude",
    "codex",
    "copilot",
    "dependabot",
    "github-actions",
    "renovate",
    "web-flow",
)
START_MARKER = "<!-- contributors:start -->"
END_MARKER = "<!-- contributors:end -->"
CELLS_PER_ROW = 5
LINK_NEXT_RE = re.compile(r'<([^>]+)>;\s*rel="next"')
COAUTHOR_RE = re.compile(r"(?im)^[ \t]*Co-authored-by:[ \t]*(?P<name>[^<\r\n]*?)[ \t]*<(?P<email>[^>\s]+)>[ \t]*$")
NOREPLY_GITHUB_RE = re.compile(
    r"^(?:(?P<uid>\d+)\+)?(?P<login>[a-z0-9](?:[a-z0-9-]{0,37}[a-z0-9])?(?:\[bot\])?)@users\.noreply\.github\.com$",
    re.IGNORECASE,
)
AT_HANDLE_RE = re.compile(r"^@([A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?)$")

PR_REVIEWS_QUERY = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(first: 100, after: $cursor) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        reviews(first: 100) {
          pageInfo { hasNextPage endCursor }
          nodes {
            author {
              __typename
              login
              avatarUrl
              url
              ... on User { databaseId }
            }
          }
        }
      }
    }
  }
}
"""

PR_REVIEWS_MORE_QUERY = """
query($owner: String!, $name: String!, $number: Int!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      reviews(first: 100, after: $cursor) {
        pageInfo { hasNextPage endCursor }
        nodes {
          author {
            __typename
            login
            avatarUrl
            url
            ... on User { databaseId }
          }
        }
      }
    }
  }
}
"""

DISCUSSIONS_QUERY = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    hasDiscussionsEnabled
    discussions(first: 50, after: $cursor) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        author {
          __typename
          login
          avatarUrl
          url
          ... on User { databaseId }
        }
        comments(first: 50) {
          pageInfo { hasNextPage endCursor }
          nodes {
            id
            author {
              __typename
              login
              avatarUrl
              url
              ... on User { databaseId }
            }
            replies(first: 50) {
              pageInfo { hasNextPage endCursor }
              nodes {
                author {
                  __typename
                  login
                  avatarUrl
                  url
                  ... on User { databaseId }
                }
              }
            }
          }
        }
      }
    }
  }
}
"""

DISCUSSION_COMMENTS_MORE_QUERY = """
query($owner: String!, $name: String!, $number: Int!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    discussion(number: $number) {
      comments(first: 50, after: $cursor) {
        pageInfo { hasNextPage endCursor }
        nodes {
          id
          author {
            __typename
            login
            avatarUrl
            url
            ... on User { databaseId }
          }
          replies(first: 50) {
            pageInfo { hasNextPage endCursor }
            nodes {
              author {
                __typename
                login
                avatarUrl
                url
                ... on User { databaseId }
              }
            }
          }
        }
      }
    }
  }
}
"""

DISCUSSION_REPLIES_MORE_QUERY = """
query($id: ID!, $cursor: String) {
  node(id: $id) {
    ... on DiscussionComment {
      replies(first: 50, after: $cursor) {
        pageInfo { hasNextPage endCursor }
        nodes {
          author {
            __typename
            login
            avatarUrl
            url
            ... on User { databaseId }
          }
        }
      }
    }
  }
}
"""


def is_excluded_user(user: dict[str, Any] | None, exclude_set: set[str]) -> bool:
    if not isinstance(user, dict):
        return True
    login = str(user.get("login") or "").strip()
    if not login:
        return True
    user_type = str(user.get("type") or "").strip()
    lower = login.lower()
    if user_type in {"Bot", "Mannequin", "Organization"} or lower.endswith("[bot]"):
        return True
    if lower in exclude_set:
        return True
    return False


def normalize_contributor(user: dict[str, Any]) -> dict[str, Any]:
    login = str(user["login"]).strip()
    uid = user.get("id")
    avatar_url = str(user.get("avatar_url") or "").strip()
    if not avatar_url and uid is not None:
        avatar_url = f"https://avatars.githubusercontent.com/u/{uid}?v=4"
    elif not avatar_url:
        avatar_url = f"https://github.com/{login}.png"
    html_url = str(user.get("html_url") or f"https://github.com/{login}").strip()
    record: dict[str, Any] = {
        "login": login,
        "avatar_url": avatar_url,
        "html_url": html_url,
    }
    if uid is not None:
        record["id"] = int(uid)
    return record


def _record_quality(rec: dict[str, Any]) -> tuple[int, int]:
    has_id = 1 if "id" in rec else 0
    has_cdn_avatar = 1 if "avatars.githubusercontent.com" in str(rec.get("avatar_url", "")) else 0
    return (has_id, has_cdn_avatar)


def merge_and_sort_contributors(
    users: list[dict[str, Any] | None],
    exclude: list[str] | set[str] | tuple[str, ...],
) -> list[dict[str, Any]]:
    exclude_set = {x.strip().lower() for x in exclude if str(x).strip()}
    by_lower: dict[str, dict[str, Any]] = {}
    for user in users:
        if is_excluded_user(user, exclude_set):
            continue
        assert isinstance(user, dict)
        rec = normalize_contributor(user)
        key = rec["login"].lower()
        existing = by_lower.get(key)
        if existing is None or _record_quality(rec) > _record_quality(existing):
            by_lower[key] = rec
    return sorted(by_lower.values(), key=lambda c: (c["login"].lower(), c["login"]))


def render_avatar_url(base_url: str, size: int) -> str:
    sep = "&" if "?" in base_url else "?"
    return f"{base_url}{sep}s={size}"


def render_readme_table(
    contributors: list[dict[str, Any]],
    cells_per_row: int = CELLS_PER_ROW,
) -> str:
    if not contributors:
        return "<!-- no contributors found -->"
    lines = ["<table>"]
    for idx in range(0, len(contributors), cells_per_row):
        row = contributors[idx : idx + cells_per_row]
        lines.append("  <tr>")
        for c in row:
            login = c["login"]
            href = html.escape(c["html_url"], quote=True)
            img = html.escape(render_avatar_url(c["avatar_url"], 96), quote=True)
            alt = html.escape(login, quote=True)
            label = html.escape(f"@{login}")
            lines.append('    <td align="center" width="145">')
            lines.append(f'      <a href="{href}">')
            lines.append(
                f'        <img src="{img}" width="64" height="64" alt="{alt}" /><br />'
            )
            lines.append(f"        <sub><b>{label}</b></sub>")
            lines.append("      </a>")
            lines.append("    </td>")
        lines.append("  </tr>")
    lines.append("</table>")
    return "\n".join(lines)


def replace_marked_block(content: str, rendered_block: str) -> str:
    start_idx = content.find(START_MARKER)
    end_idx = content.find(END_MARKER)
    if start_idx == -1 or end_idx == -1 or end_idx < start_idx:
        raise ValueError(
            f"Missing or malformed {START_MARKER} ... {END_MARKER} markers"
        )
    before = content[: start_idx + len(START_MARKER)]
    after = content[end_idx:]
    return f"{before}\n{rendered_block}\n{after}"


def resolve_github_token() -> str | None:
    for env_key in ("GITHUB_TOKEN", "GH_TOKEN"):
        val = os.environ.get(env_key, "").strip()
        if val:
            return val
    try:
        out = subprocess.check_output(
            ["gh", "auth", "token"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=10,
        ).strip()
        return out or None
    except (OSError, subprocess.SubprocessError):
        return None


def _api_headers(token: str | None) -> dict[str, str]:
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "lean-cn-law-sync-contributors",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    return headers


def fetch_paginated_api(url: str, token: str | None) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    next_url: str | None = url
    headers = _api_headers(token)

    while next_url:
        req = urllib.request.Request(next_url, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                raw = resp.read().decode("utf-8")
                link_header = resp.headers.get("Link", "")
        except urllib.error.HTTPError as exc:
            body = exc.read().decode("utf-8", errors="replace")
            raise RuntimeError(
                f"GitHub API request failed ({exc.code}) for {next_url}: {body}"
            ) from exc
        payload = json.loads(raw)
        if not isinstance(payload, list):
            raise RuntimeError(f"Expected JSON list from {next_url}")
        items.extend(payload)
        match = LINK_NEXT_RE.search(link_header)
        next_url = match.group(1) if match else None
    return items


def fetch_user_profile(login: str, token: str | None) -> dict[str, Any] | None:
    url = f"https://api.github.com/users/{login}"
    req = urllib.request.Request(url, headers=_api_headers(token))
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
            return payload if isinstance(payload, dict) else None
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return None
        body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"GitHub user lookup failed ({exc.code}) for {login}: {body}") from exc


def fetch_graphql(
    query: str,
    variables: dict[str, Any],
    token: str,
) -> dict[str, Any]:
    headers = _api_headers(token)
    headers["Content-Type"] = "application/json"
    body = json.dumps({"query": query, "variables": variables}).encode("utf-8")
    req = urllib.request.Request("https://api.github.com/graphql", data=body, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"GitHub GraphQL request failed ({exc.code}): {err_body}") from exc
    if not isinstance(payload, dict):
        raise RuntimeError("Expected JSON object from GitHub GraphQL API")
    if payload.get("errors"):
        raise RuntimeError(f"GitHub GraphQL errors: {payload['errors']}")
    data = payload.get("data")
    if not isinstance(data, dict):
        raise RuntimeError("Missing 'data' field in GitHub GraphQL response")
    return data


def graphql_actor_to_user(actor: dict[str, Any] | None) -> dict[str, Any] | None:
    if not isinstance(actor, dict):
        return None
    login = str(actor.get("login") or "").strip()
    if not login:
        return None
    user: dict[str, Any] = {
        "login": login,
        "type": str(actor.get("__typename") or "User"),
        "avatar_url": str(actor.get("avatarUrl") or "").strip(),
        "html_url": str(actor.get("url") or f"https://github.com/{login}").strip(),
    }
    db_id = actor.get("databaseId")
    if db_id is not None:
        user["id"] = int(db_id)
    return user


def parse_coauthored_by_trailers(
    message: str,
    email_to_user: dict[str, dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Extract GitHub contributor records from `Co-authored-by:` commit trailers."""
    found: list[dict[str, Any]] = []
    if not message:
        return found
    for match in COAUTHOR_RE.finditer(message):
        name = match.group("name").strip()
        email_raw = match.group("email").strip()
        email_lower = email_raw.lower()
        noreply = NOREPLY_GITHUB_RE.fullmatch(email_raw)
        if noreply:
            login = noreply.group("login")
            uid_str = noreply.group("uid")
            rec: dict[str, Any] = {
                "login": login,
                "type": "Bot" if login.lower().endswith("[bot]") else "User",
                "html_url": f"https://github.com/{login}",
            }
            if uid_str is not None:
                uid = int(uid_str)
                rec["id"] = uid
                rec["avatar_url"] = f"https://avatars.githubusercontent.com/u/{uid}?v=4"
            found.append(rec)
            continue
        if email_to_user and email_lower in email_to_user:
            found.append(email_to_user[email_lower])
            continue
        at_match = AT_HANDLE_RE.fullmatch(name)
        if at_match:
            login = at_match.group(1)
            found.append(
                {
                    "login": login,
                    "type": "User",
                    "html_url": f"https://github.com/{login}",
                }
            )
    return found


def fetch_pr_review_users_graphql(repo: str, token: str) -> list[dict[str, Any]]:
    """Collect all PR review authors via paginated GraphQL queries."""
    owner, name = repo.split("/", 1)
    collected: list[dict[str, Any]] = []
    cursor: str | None = None

    while True:
        data = fetch_graphql(
            PR_REVIEWS_QUERY,
            {"owner": owner, "name": name, "cursor": cursor},
            token,
        )
        prs = (data.get("repository") or {}).get("pullRequests") or {}
        for pr in prs.get("nodes") or []:
            if not isinstance(pr, dict):
                continue
            reviews = pr.get("reviews") or {}
            for review in reviews.get("nodes") or []:
                user = graphql_actor_to_user((review or {}).get("author"))
                if user:
                    collected.append(user)
            rev_page = reviews.get("pageInfo") or {}
            rev_cursor = rev_page.get("endCursor") if rev_page.get("hasNextPage") else None
            while rev_cursor:
                more = fetch_graphql(
                    PR_REVIEWS_MORE_QUERY,
                    {"owner": owner, "name": name, "number": int(pr["number"]), "cursor": rev_cursor},
                    token,
                )
                more_reviews = ((more.get("repository") or {}).get("pullRequest") or {}).get("reviews") or {}
                for review in more_reviews.get("nodes") or []:
                    user = graphql_actor_to_user((review or {}).get("author"))
                    if user:
                        collected.append(user)
                mp = more_reviews.get("pageInfo") or {}
                rev_cursor = mp.get("endCursor") if mp.get("hasNextPage") else None

        page_info = prs.get("pageInfo") or {}
        if not page_info.get("hasNextPage"):
            break
        cursor = page_info.get("endCursor")

    return collected


def _collect_discussion_comment_node(
    comment: dict[str, Any] | None,
    token: str,
    collected: list[dict[str, Any]],
) -> None:
    if not isinstance(comment, dict):
        return
    c_user = graphql_actor_to_user(comment.get("author"))
    if c_user:
        collected.append(c_user)

    replies = comment.get("replies") or {}
    for reply in replies.get("nodes") or []:
        r_user = graphql_actor_to_user((reply or {}).get("author"))
        if r_user:
            collected.append(r_user)

    rep_page = replies.get("pageInfo") or {}
    rep_cursor = rep_page.get("endCursor") if rep_page.get("hasNextPage") else None
    comment_id = comment.get("id")
    while rep_cursor and comment_id:
        more = fetch_graphql(
            DISCUSSION_REPLIES_MORE_QUERY,
            {"id": comment_id, "cursor": rep_cursor},
            token,
        )
        more_replies = (more.get("node") or {}).get("replies") or {}
        for reply in more_replies.get("nodes") or []:
            r_user = graphql_actor_to_user((reply or {}).get("author"))
            if r_user:
                collected.append(r_user)
        rp = more_replies.get("pageInfo") or {}
        rep_cursor = rp.get("endCursor") if rp.get("hasNextPage") else None


def fetch_discussion_users_graphql(repo: str, token: str) -> list[dict[str, Any]]:
    """Collect GitHub Discussions authors, comment authors, and nested reply authors via GraphQL."""
    owner, name = repo.split("/", 1)
    collected: list[dict[str, Any]] = []
    cursor: str | None = None

    while True:
        data = fetch_graphql(
            DISCUSSIONS_QUERY,
            {"owner": owner, "name": name, "cursor": cursor},
            token,
        )
        repo_data = data.get("repository") or {}
        if not repo_data.get("hasDiscussionsEnabled", True):
            return collected
        discussions = repo_data.get("discussions") or {}
        for disc in discussions.get("nodes") or []:
            if not isinstance(disc, dict):
                continue
            d_user = graphql_actor_to_user(disc.get("author"))
            if d_user:
                collected.append(d_user)
            comments = disc.get("comments") or {}
            for comment in comments.get("nodes") or []:
                _collect_discussion_comment_node(comment, token, collected)

            c_page = comments.get("pageInfo") or {}
            c_cursor = c_page.get("endCursor") if c_page.get("hasNextPage") else None
            while c_cursor:
                more = fetch_graphql(
                    DISCUSSION_COMMENTS_MORE_QUERY,
                    {"owner": owner, "name": name, "number": int(disc["number"]), "cursor": c_cursor},
                    token,
                )
                more_comments = ((more.get("repository") or {}).get("discussion") or {}).get("comments") or {}
                for comment in more_comments.get("nodes") or []:
                    _collect_discussion_comment_node(comment, token, collected)
                cp = more_comments.get("pageInfo") or {}
                c_cursor = cp.get("endCursor") if cp.get("hasNextPage") else None

        page_info = discussions.get("pageInfo") or {}
        if not page_info.get("hasNextPage"):
            break
        cursor = page_info.get("endCursor")

    return collected


def fetch_all_github_users(repo: str, token: str | None) -> list[dict[str, Any]]:
    """Collect all human contribution forms equally across commits, PRs, reviews, issues, comments, and Discussions."""
    api_base = f"https://api.github.com/repos/{repo}"
    collected: list[dict[str, Any]] = []

    # 1. Repository contributors summary
    for item in fetch_paginated_api(f"{api_base}/contributors?per_page=100", token):
        collected.append(item)

    # 2. Full commits feed (authors, committers, and Co-authored-by trailers)
    commits = fetch_paginated_api(f"{api_base}/commits?per_page=100", token)
    email_to_user: dict[str, dict[str, Any]] = {}
    for rec in commits:
        commit_meta = rec.get("commit") if isinstance(rec.get("commit"), dict) else {}
        for role in ("author", "committer"):
            gh_user = rec.get(role)
            if isinstance(gh_user, dict):
                collected.append(gh_user)
                meta_actor = commit_meta.get(role) if isinstance(commit_meta.get(role), dict) else {}
                email = str(meta_actor.get("email") or "").strip().lower()
                if email:
                    email_to_user.setdefault(email, gh_user)
    for rec in commits:
        commit_meta = rec.get("commit") if isinstance(rec.get("commit"), dict) else {}
        message = str(commit_meta.get("message") or "")
        collected.extend(parse_coauthored_by_trailers(message, email_to_user))

    # 3. Pull requests
    pulls = fetch_paginated_api(f"{api_base}/pulls?state=all&per_page=100", token)
    for record in pulls:
        user = record.get("user")
        if isinstance(user, dict):
            collected.append(user)

    # 4. Pull request reviews (GraphQL when authenticated; REST pulls/{n}/reviews fallback)
    if token:
        collected.extend(fetch_pr_review_users_graphql(repo, token))
    else:
        for pr in pulls:
            pr_num = pr.get("number")
            if pr_num is None:
                continue
            for review in fetch_paginated_api(f"{api_base}/pulls/{int(pr_num)}/reviews?per_page=100", token):
                user = review.get("user")
                if isinstance(user, dict):
                    collected.append(user)

    # 5. Issues, issue/PR conversation comments, and inline PR review comments
    endpoints = (
        "issues?state=all&per_page=100",
        "issues/comments?per_page=100",
        "pulls/comments?per_page=100",
    )
    for endpoint in endpoints:
        for record in fetch_paginated_api(f"{api_base}/{endpoint}", token):
            user = record.get("user")
            if isinstance(user, dict):
                collected.append(user)

    # 6. GitHub Discussions (authors + comments + replies via GraphQL)
    if token:
        collected.extend(fetch_discussion_users_graphql(repo, token))

    # 7. Hydrate profile metadata (id / canonical avatar_url) for trailer-only logins when authenticated
    if token:
        have_id = {
            str(u.get("login", "")).strip().lower()
            for u in collected
            if isinstance(u, dict) and u.get("login") and u.get("id") is not None
        }
        seen_lookups: set[str] = set()
        for u in list(collected):
            if is_excluded_user(u, set()):
                continue
            assert isinstance(u, dict)
            login = str(u.get("login") or "").strip()
            lower = login.lower()
            if not login or lower in have_id or lower in seen_lookups:
                continue
            seen_lookups.add(lower)
            profile = fetch_user_profile(login, token)
            if profile:
                collected.append(profile)
                have_id.add(lower)

    return collected


def load_config(path: Path) -> dict[str, Any]:
    if not path.exists():
        return {
            "repo": DEFAULT_REPO,
            "exclude": list(DEFAULT_EXCLUDE),
            "contributors": [],
        }
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"{path} must contain a JSON object")
    return data


def build_payload(
    repo: str,
    exclude: list[str],
    contributors: list[dict[str, Any]],
) -> dict[str, Any]:
    clean_exclude = sorted({x.strip().lower() for x in exclude if str(x).strip()})
    return {
        "repo": repo,
        "exclude": clean_exclude,
        "contributors": contributors,
    }


def write_lf(path: Path, text: str) -> bool:
    normalized = text.replace("\r\n", "\n")
    old = path.read_text(encoding="utf-8") if path.exists() else None
    if old == normalized:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(normalized)
    return True


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Sync contributors.json and README contributor tables."
    )
    parser.add_argument(
        "--from-json",
        action="store_true",
        help="Offline mode: render README tables from existing site/assets/contributors.json.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Offline sync check: verify contributors.json and README tables match without writing.",
    )
    parser.add_argument(
        "--repo",
        default=None,
        help="Override GitHub owner/repo (defaults to repo in contributors.json).",
    )
    args = parser.parse_args(argv)

    cfg = load_config(DATA_PATH)
    repo = args.repo or str(cfg.get("repo") or DEFAULT_REPO)
    exclude = list(cfg.get("exclude") or DEFAULT_EXCLUDE)

    if args.from_json or args.check:
        raw_contributors = cfg.get("contributors")
        if not isinstance(raw_contributors, list):
            raise ValueError(f"{DATA_PATH} must contain a 'contributors' list")
        contributors = merge_and_sort_contributors(raw_contributors, exclude)
    else:
        token = resolve_github_token()
        raw_users = fetch_all_github_users(repo, token)
        contributors = merge_and_sort_contributors(raw_users, exclude)

    payload = build_payload(repo, exclude, contributors)
    expected_json = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    rendered_table = render_readme_table(contributors)

    if args.check:
        mismatches: list[str] = []
        actual_json = (
            DATA_PATH.read_text(encoding="utf-8").replace("\r\n", "\n")
            if DATA_PATH.exists()
            else ""
        )
        if actual_json != expected_json:
            mismatches.append(str(DATA_PATH.relative_to(ROOT)))
        for readme in README_PATHS:
            actual_md = readme.read_text(encoding="utf-8").replace("\r\n", "\n")
            expected_md = replace_marked_block(actual_md, rendered_table)
            if actual_md != expected_md:
                mismatches.append(str(readme.relative_to(ROOT)))
        if mismatches:
            print(
                "Contributor wall out of sync in: " + ", ".join(mismatches),
                file=sys.stderr,
            )
            return 1
        print(
            f"Contributor wall sync check passed ({len(contributors)} contributors)."
        )
        return 0

    changed_files: list[str] = []
    if write_lf(DATA_PATH, expected_json):
        changed_files.append(str(DATA_PATH.relative_to(ROOT)))
    for readme in README_PATHS:
        actual_md = readme.read_text(encoding="utf-8").replace("\r\n", "\n")
        updated_md = replace_marked_block(actual_md, rendered_table)
        if write_lf(readme, updated_md):
            changed_files.append(str(readme.relative_to(ROOT)))

    if changed_files:
        print(
            f"Synced {len(contributors)} contributors; updated: {', '.join(changed_files)}"
        )
    else:
        print(f"Contributors already up to date ({len(contributors)} contributors).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
