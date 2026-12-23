#!/usr/bin/env python3
"""Executable Agent Self-Evolution Queue and safe collaboration hygiene.

Turns live repository state (GitHub Actions workflow health, local transition debt,
open/merged PR signals, deadlocks, hotspots, Issues, and Discussions) into an
immediately executable `[Agent Queue]` so any passing agent can pick off a P0/P1
fix in a separate small PR without waiting for human prompting:
1. Detects broken workflows on `main` (including `startup_failure` and consecutive
   failures), expired transition whitelists, deadlocked approved PRs, multi-round
   circuit breakers, conflict hotspots, recurring review/preflight friction clusters,
   and structural subtraction targets.
2. Emits a compact machine-executable Markdown/JSON task pool (`--agent-queue`, with
   `--offline` local-debt support) and syncs it into the single rolling `[Agent Queue]`
   Issue while preserving its editable strategic agenda block (`<!-- evolution-agenda -->`).
3. Provides fail-closed, `--dry-run`-by-default hygiene hooks:
   - Upsert the rolling `[Agent Queue]` Issue (`--update-radar-issue`);
   - Resolve strictly `isOutdated=True` `@copilot-pull-request-reviewer` threads on
     HEAD-approved, double-green, zero-blocking-label Ready PRs (`--resolve-outdated-bot-threads`);
   - Warn unreserved Drafts idle `>= 12h` and close only when BOTH idle `>= 24h` AND
     `>= 12h` after that warning (`--enforce-stale-drafts`, preserving branches);
   - Reconcile GitHub native Auto-Merge (`--reconcile-auto-merge`).
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import dataclasses
import datetime as dt
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Sequence
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_REPO = "lean-cn-law/lean-cn-law"
AGENT_QUEUE_BRANCH = "agent-queue"
AGENT_QUEUE_RAW_URL = "https://raw.githubusercontent.com/{repo}/agent-queue/queue.json"
RADAR_MARKER = "<!-- rsi-self-diagnosis-radar -->"
RADAR_SEARCH_TAG = "[Agent Queue]"
LEGACY_RADAR_TAGS: tuple[str, ...] = ("[Agent Queue]", "[RSI Radar]")
RADAR_TITLE = "[Agent Queue] 仓库自进化任务池（供进仓 Agent 顺手认领 · 修完自动消项）"
QUEUE_JSON_START = "<!-- agent-queue-json:start -->"
QUEUE_JSON_END = "<!-- agent-queue-json:end -->"
AGENDA_START = "<!-- evolution-agenda:start -->"
AGENDA_END = "<!-- evolution-agenda:end -->"
STALE_DRAFT_REMINDER_MARKER = "<!-- stale-draft-reminder -->"

EMERGING_CLUSTER = "新涌现演进信号（待提炼新方向）"

DEFAULT_EVOLUTION_AGENDA = """\
> 维护者与 Agent 可直接编辑本区块（自动刷新保留原文）；想提新方向可直接在本帖评论或直接开独立小 PR。

1. **使命覆盖跃迁**：推进全国 300 部法 23,249 条全量机器核验（NormVerify 分子口径与批量流水线），兑现已建深度语义与司法解释/案例校准。
2. **形式化内核与预检前移**：把一线高频审稿返工下沉进 `CnLaw/Kernel/` 与 `scripts/preflight_pr.py`，逼近 100% 一次收敛。
3. **10x 规模底座与持续做减法**：前瞻排查 CI 耗时、热点冲突与扩展悬崖，及时清退过期过渡白名单与重叠脚本。
4. **法学零代码闭环与自治社区**：打通待复核线索流转，统筹 PR、Issue、Discussion 与 Skill 自校准，让每个进仓 Agent 成为自愈细胞。"""

BLOCKING_LABELS: frozenset[str] = frozenset(
    {"needs-legal-review", "needs-decision", "needs-owner-decision", "do-not-merge"}
)
AUTO_RESOLVE_BOT_LOGINS: frozenset[str] = frozenset({"copilot-pull-request-reviewer"})
TRUSTED_APPROVER_ASSOCIATIONS: frozenset[str] = frozenset({"OWNER", "MEMBER", "COLLABORATOR"})
_HEAD_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
_HIGH_IMPACT_DECL_RE = re.compile(r"\*\*(?:High-Impact|高影响基建)\*\*\s*[:：]\s*(?:REQUIRED|必查)")
_CONVERGED_RE = re.compile(r"(?m)^\s*(?:\*\*|__)?VERDICT:\s*(?:\*\*|__)?CONVERGED(?:\*\*|__)?\s*$")

DRAFT_RESERVATION_KEYWORDS: tuple[str, ...] = (
    "keep-draft",
    "负控",
    "negative control",
    "保留草稿",
    "请勿接管",
    "do not merge",
    "开发中勿接管",
    "勿接管",
    "wait-for-dependency",
    "前置依赖等待",
)

MICRO_RSI_HEADERS: frozenset[str] = frozenset(
    {
        "**流程改进建议**",
        "### 流程改进建议",
        "**仓库自进化建议**",
        "### 仓库自进化建议",
        "**Micro-RSI**",
        "### Micro-RSI",
    }
)
_FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")
_VERDICT_RE = re.compile(r"^\s*\*\*VERDICT:\s*(?:CONVERGED|CHANGES_REQUIRED)\*\*\s*$")
_SIGNATURE_RE = re.compile(r"^\s*(?:—|--|Signed-off-by:)", re.I)
_HTML_COMMENT_RE = re.compile(r"<!--.*?-->", re.S)
_BULLET_PREFIX_RE = re.compile(r"^\s*(?:[-*+]|\d+[.)、])\s+(.*)$")
_NEXT_HEADING_RE = re.compile(r"^\s*(?:#{1,6}\s+|\*\*[^*\n]+\*\*\s*[:：]?\s*$)")

# Broad repository-wide evolution domains (novel ideas outside these land in EMERGING_CLUSTER).
EVOLUTION_DOMAINS: tuple[tuple[str, tuple[str, ...]], ...] = (
    (
        "NormVerify 与法源/整条核验引擎",
        ("normverify", "norm_verify", "版别", "mapped", "material", "projection", "整条", "法源", "引文", "audit_source"),
    ),
    (
        "形式化语义与证明内核",
        ("kernel", "语义", "证明", "定理", "公理", "三态", "factstatus", "分量", "referent", "organization", "变异", "mutation", "单位", "反例", "模型"),
    ),
    (
        "工程规模化、CI 速度与做减法",
        ("maxrecdepth", "性能", "速度", "缓存", "超时", "精简", "去重", "并存", "脚本", "单测", "回归", "相对路径", "verify_all", "ci "),
    ),
    (
        "架构隔离与零冲突分片",
        ("热点", "hotspot", "manifest", "readme", "多目录", "碎片", "合并冲突", "分片", "dedup", "合批", "重复开单", "造轮子"),
    ),
    (
        "作者审稿对等与一次收敛",
        ("preflight", "自查", "对等", "多轮", "三轮", "熔断", "死锁", "copilot", "resolve", "线程", "旧阻塞", "changes_requested", "审合", "重锚", "快照", "行号"),
    ),
    (
        "法学复核、可读性与对外体验",
        ("法学", "复核", "案例", "双语", "映射", "mapping", "可读", "黑话", "链接", "site", "html", "口径", "分母", "官网"),
    ),
    (
        "Agent 固件、文档与 Skill 自进化",
        ("skill", "agents.md", "手册", "playbook", "模板", "清单", "提示词", "指南", "规范"),
    ),
    (
        "路线图、Issue/Discussion 与社区治理",
        ("路线图", "roadmap", "status", "issue", "discussion", "看板", "草稿", "draft", "接力", "静默", "关闭", "积压", "fork", "维护者", "贡献者"),
    ),
)
# Backward-compatible alias.
FRICTION_CLUSTERS = EVOLUTION_DOMAINS


@dataclasses.dataclass(frozen=True)
class HarvestedSuggestion:
    pr_number: int
    author: str
    submitted_at: str
    text: str
    cluster: str
    pr_state: str = "OPEN"


def _parse_iso_utc(raw: str | None) -> dt.datetime | None:
    if not raw:
        return None
    text = raw.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        parsed = dt.datetime.fromisoformat(text)
    except ValueError:
        return None
    if parsed.tzinfo is None:
        return parsed.replace(tzinfo=dt.timezone.utc)
    return parsed.astimezone(dt.timezone.utc)


def extract_preserved_agenda(existing_body: str | None) -> str:
    """Extract human/agent-curated agenda between markers, falling back to default."""
    if not existing_body:
        return DEFAULT_EVOLUTION_AGENDA
    start_idx = existing_body.find(AGENDA_START)
    end_idx = existing_body.find(AGENDA_END)
    if start_idx == -1 or end_idx == -1 or end_idx <= start_idx:
        return DEFAULT_EVOLUTION_AGENDA
    inner = existing_body[start_idx + len(AGENDA_START):end_idx].strip()
    return inner if inner else DEFAULT_EVOLUTION_AGENDA


def extract_micro_rsi_items(body: str) -> list[str]:
    """Extract clean bullet items under `**流程改进建议**` / `**仓库自进化建议**` / `**Micro-RSI**`.

    Respects fenced code blocks, strips HTML comments, and stops at `VERDICT:` or
    the next section heading so non-evolution review content is never misclassified.
    """
    if not body:
        return []
    cleaned = _HTML_COMMENT_RE.sub("", body.replace("\r\n", "\n"))
    lines = cleaned.split("\n")
    in_fence = False
    fence_char = ""
    fence_len = 0
    in_micro = False
    items: list[str] = []

    for raw_line in lines:
        m_fence = _FENCE_RE.match(raw_line)
        if m_fence:
            marker = m_fence.group(1)
            if not in_fence:
                in_fence = True
                fence_char = marker[0]
                fence_len = len(marker)
            elif marker[0] == fence_char and len(marker) >= fence_len:
                in_fence = False
            continue
        if in_fence:
            continue

        stripped = raw_line.strip()
        if not in_micro:
            if stripped in MICRO_RSI_HEADERS:
                in_micro = True
            continue

        if not stripped:
            continue
        if _VERDICT_RE.match(stripped) or _SIGNATURE_RE.match(stripped):
            in_micro = False
            continue
        if stripped in MICRO_RSI_HEADERS:
            continue
        if _NEXT_HEADING_RE.match(stripped) and not _BULLET_PREFIX_RE.match(raw_line):
            in_micro = False
            continue

        m_bullet = _BULLET_PREFIX_RE.match(raw_line)
        if m_bullet:
            text = re.sub(r"\s+", " ", m_bullet.group(1)).strip()
            if len(text) >= 6:
                items.append(text)
        elif items and raw_line.startswith(("  ", "\t")):
            items[-1] = f"{items[-1]} {stripped}".strip()

    return items


def classify_friction_cluster(text: str) -> str:
    lowered = text.lower()
    for name, keywords in EVOLUTION_DOMAINS:
        if any(kw in lowered for kw in keywords):
            return name
    return EMERGING_CLUSTER


def harvest_micro_rsi_from_prs(prs: Sequence[dict[str, Any]]) -> list[HarvestedSuggestion]:
    """Extract and deduplicate evolution suggestions from open & merged PR payloads."""
    seen: set[tuple[int, str]] = set()
    harvested: list[HarvestedSuggestion] = []
    for pr in prs:
        num = int(pr["number"])
        pr_state = str(pr.get("state") or "OPEN").upper()
        sources: list[tuple[str, str, str]] = []
        for rev in pr.get("reviews", []):
            sources.append((
                str(rev.get("author", "")),
                str(rev.get("submittedAt", "")),
                str(rev.get("body", "")),
            ))
        for cm in pr.get("comments", []):
            sources.append((
                str(cm.get("author", "")),
                str(cm.get("createdAt", "")),
                str(cm.get("body", "")),
            ))
        for author, ts, body in sources:
            for item in extract_micro_rsi_items(body):
                key = (num, item)
                if key in seen:
                    continue
                seen.add(key)
                harvested.append(
                    HarvestedSuggestion(
                        pr_number=num,
                        author=author or "unknown",
                        submitted_at=ts,
                        text=item,
                        cluster=classify_friction_cluster(item),
                        pr_state=pr_state,
                    )
                )
    return harvested


def cluster_suggestions(
    suggestions: Sequence[HarvestedSuggestion],
    *,
    promote_threshold: int = 2,
) -> list[dict[str, Any]]:
    by_cluster: dict[str, list[HarvestedSuggestion]] = defaultdict(list)
    for item in suggestions:
        by_cluster[item.cluster].append(item)

    ranked: list[dict[str, Any]] = []
    for name, items in by_cluster.items():
        pr_nums = sorted({it.pr_number for it in items})
        ranked.append(
            {
                "cluster": name,
                "is_emerging": name == EMERGING_CLUSTER,
                "pr_count": len(pr_nums),
                "suggestion_count": len(items),
                "pr_numbers": pr_nums,
                "promote_to_infra_pr": len(pr_nums) >= promote_threshold,
                "samples": [
                    {
                        "pr": it.pr_number,
                        "author": it.author,
                        "state": it.pr_state,
                        "text": it.text[:200],
                    }
                    for it in items[:6]
                ],
            }
        )
    ranked.sort(key=lambda r: (r["is_emerging"], -r["pr_count"], -r["suggestion_count"], r["cluster"]))
    return ranked


def collect_repo_evolution_pulse(
    repo_root: Path = ROOT,
    *,
    now_utc: dt.datetime | None = None,
) -> dict[str, Any]:
    """Read local repository snapshots and structural-debt metrics for the Control Tower."""
    now = now_utc or dt.datetime.now(dt.timezone.utc)
    today = now.date()
    pulse: dict[str, Any] = {
        "available": False,
        "norm_verify": None,
        "defects": None,
        "corpora_count": None,
        "lean_modules": {},
        "transition_windows": [],
        "subtraction_candidates": {
            "skills_near_cap": [],
            "large_scripts": [],
        },
    }
    if not (repo_root / "AGENTS.md").is_file():
        return pulse
    pulse["available"] = True

    nv_path = repo_root / "reports" / "norm_verify_article_conclusions.json"
    if nv_path.is_file():
        try:
            nv = json.loads(nv_path.read_text(encoding="utf-8"))
            summary = nv.get("summary") or {}
            covered = int(summary.get("covered", 0))
            total = int(summary.get("total", 0))
            pulse["norm_verify"] = {
                "covered": covered,
                "total": total,
                "pct": round(100.0 * covered / total, 2) if total else 0.0,
                "observed_conclusions": int(summary.get("observedConclusions", 0)),
            }
        except (OSError, ValueError, TypeError):
            pass

    ledger_path = repo_root / "results" / "unified_defects_ledger.json"
    if ledger_path.is_file():
        try:
            led = json.loads(ledger_path.read_text(encoding="utf-8"))
            s = led.get("summary") or {}
            pulse["defects"] = {
                "total": int(s.get("total_deduplicated", 0)),
                "confirmed": int(s.get("confirmed_total", 0)),
                "candidate": int(s.get("candidate_to_review_total", 0)),
                "candidate_with_lean": int(s.get("candidate_with_lean_proof", 0)),
            }
        except (OSError, ValueError, TypeError):
            pass

    manifest_path = repo_root / "corpus" / "manifest.json"
    if manifest_path.is_file():
        try:
            m = json.loads(manifest_path.read_text(encoding="utf-8"))
            base_ids = {c["id"] for c in m.get("corpora", []) if isinstance(c, dict) and "id" in c}
            shard_dir = repo_root / "corpus" / "manifest.d"
            if shard_dir.is_dir():
                for sf in shard_dir.glob("*.json"):
                    try:
                        sd = json.loads(sf.read_text(encoding="utf-8"))
                        if isinstance(sd, dict) and "id" in sd and "historical_edition_of" not in sd:
                            base_ids.add(sd["id"])
                    except (OSError, ValueError):
                        pass
            pulse["corpora_count"] = len(base_ids)
        except (OSError, ValueError):
            pass

    for label, sub in (
        ("core", "CnLaw"),
        ("semantics", "CnLaw/Semantics"),
        ("national", "CnLawNational"),
        ("norm_verify", "CnLawNormVerify"),
    ):
        d = repo_root / sub
        if d.is_dir():
            pulse["lean_modules"][label] = sum(1 for _ in d.rglob("*.lean"))

    ver_dir = repo_root / "scripts" / "verification"
    if ver_dir.is_dir():
        for tf in sorted(ver_dir.glob("*_transition.json")):
            try:
                td = json.loads(tf.read_text(encoding="utf-8"))
                exp_raw = str(td.get("expires_on", "")).strip()
                exp_date = dt.date.fromisoformat(exp_raw) if exp_raw else None
                days_left = (exp_date - today).days if exp_date else None
                pulse["transition_windows"].append(
                    {
                        "path": tf.relative_to(repo_root).as_posix(),
                        "expires_on": exp_raw,
                        "days_left": days_left,
                        "expired": days_left is not None and days_left < 0,
                        "pr_count": len(td.get("grandfathered_prs") or []),
                    }
                )
            except (OSError, ValueError, TypeError):
                pass

    skills_dir = repo_root / ".agents" / "skills"
    if skills_dir.is_dir():
        for sk in sorted(skills_dir.glob("*/SKILL.md")):
            try:
                n_lines = len(sk.read_text(encoding="utf-8").splitlines())
                if n_lines >= 135:
                    pulse["subtraction_candidates"]["skills_near_cap"].append(
                        {"path": sk.relative_to(repo_root).as_posix(), "lines": n_lines}
                    )
            except OSError:
                pass

    scripts_dir = repo_root / "scripts"
    if scripts_dir.is_dir():
        large: list[dict[str, Any]] = []
        for py in sorted(scripts_dir.rglob("*.py")):
            rel = py.relative_to(repo_root).as_posix()
            if "/tests/" in rel:
                continue
            try:
                n_lines = len(py.read_text(encoding="utf-8", errors="replace").splitlines())
                if n_lines >= 1200:
                    large.append({"path": rel, "lines": n_lines})
            except OSError:
                pass
        large.sort(key=lambda x: -x["lines"])
        pulse["subtraction_candidates"]["large_scripts"] = large[:8]

    return pulse


def is_draft_reserved(pr: dict[str, Any]) -> list[str]:
    """Return matched explicit reservation markers across title, body, labels, and human comments."""
    parts = [
        str(pr.get("title", "")),
        str(pr.get("body", "")),
        " ".join(str(lbl) for lbl in pr.get("labels", [])),
    ]
    for cm in pr.get("comments", []):
        author = str(cm.get("author", ""))
        body = str(cm.get("body", ""))
        if (
            author.endswith("[bot]")
            or author in {"github-actions", "lean-cn-law-agent"}
            or STALE_DRAFT_REMINDER_MARKER in body
            or "<!-- stale-draft-nudge" in body
        ):
            continue
        parts.append(body)
    haystack = "\n".join(parts).lower()
    return [kw for kw in DRAFT_RESERVATION_KEYWORDS if kw in haystack]


def find_last_stale_draft_reminder(pr: dict[str, Any]) -> dt.datetime | None:
    latest: dt.datetime | None = None
    for cm in pr.get("comments", []):
        if STALE_DRAFT_REMINDER_MARKER in str(cm.get("body", "")):
            ts = _parse_iso_utc(cm.get("createdAt"))
            if ts and (latest is None or ts > latest):
                latest = ts
    return latest


def last_author_activity_utc(pr: dict[str, Any]) -> dt.datetime | None:
    """Compute the latest timestamp of genuine author activity (commit push, comment, or review)."""
    candidates: list[dt.datetime] = []
    author = str(pr.get("author", ""))
    for key in ("lastCommitAt", "createdAt"):
        ts = _parse_iso_utc(pr.get(key))
        if ts:
            candidates.append(ts)
    for cm in pr.get("comments", []):
        if str(cm.get("author", "")) == author and STALE_DRAFT_REMINDER_MARKER not in str(cm.get("body", "")):
            ts = _parse_iso_utc(cm.get("createdAt"))
            if ts:
                candidates.append(ts)
    for rev in pr.get("reviews", []):
        if str(rev.get("author", "")) == author:
            ts = _parse_iso_utc(rev.get("submittedAt"))
            if ts:
                candidates.append(ts)
    if not candidates:
        return _parse_iso_utc(pr.get("updatedAt"))
    return max(candidates)


def analyze_collaboration_friction(
    open_prs: Sequence[dict[str, Any]],
    *,
    now_utc: dt.datetime | None = None,
    relay_hours: float = 6.0,
    draft_warn_hours: float = 12.0,
    draft_close_hours: float = 24.0,
    draft_grace_hours_after_warn: float = 12.0,
) -> dict[str, Any]:
    """Compute self-contained queue and friction telemetry across all open PRs."""
    now = now_utc or dt.datetime.now(dt.timezone.utc)

    bot_thread_deadlocks: list[dict[str, Any]] = []
    stale_cr_deadlocks: list[dict[str, Any]] = []
    multi_round_prs: list[dict[str, Any]] = []
    conflict_files: Counter[str] = Counter()
    conflict_prs_by_file: dict[str, list[int]] = defaultdict(list)

    draft_buckets: dict[str, list[dict[str, Any]]] = {
        "active_or_reserved": [],
        "relay_eligible": [],
        "stale_warn_eligible": [],
        "stale_close_eligible": [],
    }

    for pr in open_prs:
        num = int(pr["number"])
        head = str(pr.get("headRefOid", ""))
        labels = set(pr.get("labels", []))
        has_blocking_label = bool(labels & BLOCKING_LABELS)

        if pr.get("isDraft"):
            reserved_hits = is_draft_reserved(pr)
            last_act = last_author_activity_utc(pr)
            idle_hours = (now - last_act).total_seconds() / 3600.0 if last_act else 0.0
            idle_days = idle_hours / 24.0
            reminder_at = find_last_stale_draft_reminder(pr)
            has_fresh_reminder = reminder_at is not None and (last_act is None or last_act <= reminder_at)
            hours_since_reminder = (now - reminder_at).total_seconds() / 3600.0 if reminder_at is not None else 0.0
            entry = {
                "number": num,
                "author": pr.get("author", ""),
                "title": str(pr.get("title", ""))[:80],
                "idle_hours": round(idle_hours, 1),
                "idle_days": round(idle_days, 1),
                "reserved": reserved_hits,
                "reminded_at": reminder_at.isoformat() if reminder_at else None,
            }
            if reserved_hits or idle_hours < relay_hours or pr.get("commentsTruncated"):
                draft_buckets["active_or_reserved"].append(entry)
            elif (
                idle_hours >= draft_close_hours
                and has_fresh_reminder
                and hours_since_reminder >= draft_grace_hours_after_warn
            ):
                draft_buckets["stale_close_eligible"].append(entry)
            elif idle_hours >= draft_warn_hours and not has_fresh_reminder:
                draft_buckets["stale_warn_eligible"].append(entry)
            else:
                draft_buckets["relay_eligible"].append(entry)
            continue

        checks = pr.get("checks", {})
        double_green = checks.get("verify") == "SUCCESS" and checks.get("verify-national") == "SUCCESS"

        reviews = pr.get("reviews", [])
        latest_by_reviewer: dict[str, dict[str, Any]] = {}
        cr_commits: set[str] = set()
        head_approvers: list[str] = []
        head_cr_authors: list[str] = []

        for r in reviews:
            st = r.get("state")
            commit_oid = str(r.get("commitOid", ""))
            reviewer = str(r.get("author", ""))
            if st in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
                latest_by_reviewer[reviewer] = r
            if st == "CHANGES_REQUESTED":
                cr_commits.add(commit_oid or str(r.get("submittedAt", "")))
                if commit_oid == head:
                    head_cr_authors.append(reviewer)
            if st == "APPROVED" and commit_oid == head:
                head_approvers.append(reviewer)

        if len(cr_commits) >= 2:
            multi_round_prs.append(
                {
                    "number": num,
                    "author": pr.get("author", ""),
                    "cr_rounds": len(cr_commits),
                    "circuit_breaker": len(cr_commits) >= 3,
                    "title": str(pr.get("title", ""))[:80],
                }
            )

        unresolved = [t for t in pr.get("reviewThreads", []) if not t.get("isResolved")]
        if (
            double_green
            and not has_blocking_label
            and head_approvers
            and not head_cr_authors
            and not pr.get("threadsTruncated")
            and not pr.get("reviewsTruncated")
        ):
            if unresolved:
                all_auto_bot = all(t.get("author") in AUTO_RESOLVE_BOT_LOGINS for t in unresolved)
                outdated_bot_ids = [
                    str(t["id"])
                    for t in unresolved
                    if t.get("isOutdated") and t.get("author") in AUTO_RESOLVE_BOT_LOGINS
                ]
                if all_auto_bot:
                    bot_thread_deadlocks.append(
                        {
                            "number": num,
                            "author": pr.get("author", ""),
                            "head": head,
                            "approvers": sorted(set(head_approvers)),
                            "unresolved_count": len(unresolved),
                            "outdated_bot_thread_ids": outdated_bot_ids,
                        }
                    )
            else:
                stale_crs = [
                    {
                        "review_id": r.get("databaseId"),
                        "reviewer": r.get("author"),
                        "old_sha": str(r.get("commitOid", ""))[:10],
                    }
                    for r in latest_by_reviewer.values()
                    if r.get("state") == "CHANGES_REQUESTED" and str(r.get("commitOid", "")) != head
                ]
                if stale_crs:
                    stale_cr_deadlocks.append(
                        {
                            "number": num,
                            "author": pr.get("author", ""),
                            "head": head,
                            "approvers": sorted(set(head_approvers)),
                            "stale_crs": stale_crs,
                        }
                    )

        if pr.get("mergeable") == "CONFLICTING":
            for path in pr.get("files", []):
                conflict_files[path] += 1
                conflict_prs_by_file[path].append(num)

    multi_round_prs.sort(key=lambda r: (-r["cr_rounds"], r["number"]))
    hotspots = [
        {"path": p, "conflict_prs": cnt, "pr_numbers": sorted(set(conflict_prs_by_file[p]))[:10]}
        for p, cnt in conflict_files.most_common(12)
        if cnt >= 2
    ]

    return {
        "generated_at": now.isoformat(),
        "open_total": len(open_prs),
        "open_drafts": sum(len(v) for v in draft_buckets.values()),
        "open_ready": len(open_prs) - sum(len(v) for v in draft_buckets.values()),
        "bot_thread_deadlocks": bot_thread_deadlocks,
        "stale_cr_deadlocks": stale_cr_deadlocks,
        "multi_round_prs": multi_round_prs,
        "conflict_hotspots": hotspots,
        "draft_lifecycle": draft_buckets,
    }


def analyze_community_ecosystem(
    ecosystem: dict[str, Any] | None,
    *,
    now_utc: dt.datetime | None = None,
    stale_issue_days: float = 3.0,
) -> dict[str, Any]:
    """Summarize Open Issues, Open Discussions, and Radar comment proposals."""
    now = now_utc or dt.datetime.now(dt.timezone.utc)
    if not ecosystem:
        return {
            "open_issues_total": 0,
            "unresponded_issues": [],
            "active_issues": [],
            "open_discussions_total": 0,
            "unanswered_discussions": [],
            "active_discussions": [],
            "radar_proposals": [],
            "merged_prs_scanned": 0,
        }

    issues = [
        i for i in (ecosystem.get("issues") or [])
        if RADAR_MARKER not in str(i.get("body", ""))
        and not any(tag in str(i.get("title", "")) for tag in LEGACY_RADAR_TAGS)
    ]
    unresponded: list[dict[str, Any]] = []
    active_issues: list[dict[str, Any]] = []
    for iss in issues:
        created = _parse_iso_utc(iss.get("createdAt"))
        age_days = round((now - created).total_seconds() / 86400.0, 1) if created else 0.0
        c_count = int(iss.get("commentCount", 0))
        entry = {
            "number": int(iss["number"]),
            "title": str(iss.get("title", ""))[:80],
            "author": str(iss.get("author", "")),
            "age_days": age_days,
            "comment_count": c_count,
            "labels": list(iss.get("labels") or []),
        }
        if c_count == 0 and age_days >= stale_issue_days:
            unresponded.append(entry)
        active_issues.append(entry)
    unresponded.sort(key=lambda x: -x["age_days"])
    active_issues.sort(key=lambda x: (-x["comment_count"], -x["number"]))

    discussions = [d for d in (ecosystem.get("discussions") or []) if not d.get("closed")]
    unanswered_disc: list[dict[str, Any]] = []
    active_disc: list[dict[str, Any]] = []
    for disc in discussions:
        entry = {
            "number": int(disc["number"]),
            "title": str(disc.get("title", ""))[:80],
            "author": str(disc.get("author", "")),
            "category": str(disc.get("category", "")),
            "comment_count": int(disc.get("commentCount", 0)),
            "answered": bool(disc.get("isAnswered")),
        }
        if not entry["answered"] and entry["comment_count"] == 0:
            unanswered_disc.append(entry)
        active_disc.append(entry)
    active_disc.sort(key=lambda x: (-x["comment_count"], -x["number"]))

    proposals: list[dict[str, Any]] = []
    for cm in ecosystem.get("radar_comments") or []:
        author = str(cm.get("author", ""))
        body = str(cm.get("body", "")).strip()
        if not body or author.endswith("[bot]") or author in {"github-actions", "lean-cn-law-agent"}:
            continue
        first_line = next((ln.strip() for ln in body.splitlines() if ln.strip()), "")
        proposals.append(
            {
                "author": author,
                "created_at": str(cm.get("createdAt", ""))[:10],
                "summary": first_line[:180],
            }
        )

    return {
        "open_issues_total": int(ecosystem.get("issues_total", len(issues))),
        "unresponded_issues": unresponded,
        "active_issues": active_issues[:8],
        "open_discussions_total": int(ecosystem.get("discussions_total", len(discussions))),
        "unanswered_discussions": unanswered_disc,
        "active_discussions": active_disc[:6],
        "radar_proposals": proposals[-6:],
        "merged_prs_scanned": int(ecosystem.get("merged_prs_scanned", 0)),
    }


_BROKEN_CONCLUSIONS: frozenset[str] = frozenset({"startup_failure", "failure", "timed_out"})
_IGNORED_CONCLUSIONS: frozenset[str] = frozenset({"", "cancelled", "skipped", "neutral"})
_PRIORITY_ORDER: dict[str, int] = {"P0": 0, "P1": 1, "P2": 2}


def analyze_workflow_health(workflows_with_runs: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Classify active `.github/workflows/*.yml` health on main/scheduled runs.

    Treats any `startup_failure` (YAML/schema breakage on main) as immediately broken
    regardless of triggering branch, while ignoring PR-branch failures on `ci.yml` so
    broken contributor PRs are never misreported as broken repository workflows.
    """
    report: list[dict[str, Any]] = []
    for wf in workflows_with_runs:
        path = str(wf.get("path") or "")
        if not path.startswith(".github/workflows/"):
            continue
        relevant: list[dict[str, Any]] = []
        for run in wf.get("runs") or []:
            if str(run.get("status") or "") != "completed":
                continue
            conclusion = str(run.get("conclusion") or "").lower()
            if conclusion in _IGNORED_CONCLUSIONS:
                continue
            event = str(run.get("event") or "").lower()
            branch = str(run.get("head_branch") or "")
            if conclusion == "startup_failure" or branch == "main" or event in {"schedule", "workflow_dispatch", "pull_request_target"}:
                relevant.append(run)
        if not relevant:
            continue
        latest = relevant[0]
        latest_conc = str(latest.get("conclusion") or "").lower()
        broken = latest_conc in _BROKEN_CONCLUSIONS
        consecutive = 0
        for run in relevant:
            if str(run.get("conclusion") or "").lower() in _BROKEN_CONCLUSIONS:
                consecutive += 1
            else:
                break
        report.append(
            {
                "path": path,
                "name": str(wf.get("name") or Path(path).name),
                "broken": broken,
                "latest_conclusion": latest_conc,
                "latest_at": str(latest.get("created_at") or "")[:16],
                "consecutive_failures": consecutive,
                "latest_url": str(latest.get("html_url") or ""),
            }
        )
    report.sort(key=lambda x: (not x["broken"], -x["consecutive_failures"], x["path"]))
    return report


def fetch_workflow_health(repo: str, *, per_workflow_runs: int = 6) -> list[dict[str, Any]]:
    """Fetch recent runs of active repository workflows to catch silent main/startup failures."""
    try:
        raw_wfs = subprocess.check_output(
            ["gh", "api", f"repos/{repo}/actions/workflows"],
            text=True,
            encoding="utf-8",
        )
        wf_data = json.loads(raw_wfs)
    except (subprocess.SubprocessError, ValueError, OSError):
        return []

    collected: list[dict[str, Any]] = []
    for wf in wf_data.get("workflows") or []:
        if wf.get("state") != "active":
            continue
        path = str(wf.get("path") or "")
        if not path.startswith(".github/workflows/"):
            continue
        wf_id = wf.get("id")
        if not wf_id:
            continue
        try:
            raw_runs = subprocess.check_output(
                ["gh", "api", f"repos/{repo}/actions/workflows/{wf_id}/runs?per_page={per_workflow_runs}"],
                text=True,
                encoding="utf-8",
            )
            runs = (json.loads(raw_runs) or {}).get("workflow_runs") or []
        except (subprocess.SubprocessError, ValueError, OSError):
            runs = []
        collected.append({"path": path, "name": wf.get("name") or path, "runs": runs})
    return analyze_workflow_health(collected)


def build_agent_evolution_queue(
    analysis: dict[str, Any],
    clusters: Sequence[dict[str, Any]],
    *,
    repo_pulse: dict[str, Any] | None = None,
    community: dict[str, Any] | None = None,
    workflow_health: Sequence[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Compile verified repo signals into a concrete, deduplicated P0/P1/P2 Agent task queue."""
    pulse = repo_pulse or {}
    comm = community or {}
    tasks: list[dict[str, Any]] = []

    def add(
        task_id: str,
        priority: str,
        category: str,
        target: str,
        fact: str,
        acceptance: str,
        action_hint: str,
    ) -> None:
        tasks.append(
            {
                "id": task_id,
                "priority": priority,
                "category": category,
                "target": target,
                "fact": fact,
                "acceptance": acceptance,
                "action_hint": action_hint,
            }
        )

    for wf in workflow_health or []:
        if not wf.get("broken"):
            continue
        stem = Path(str(wf["path"])).stem
        add(
            f"P0-WF-{stem}",
            "P0",
            "workflow_broken",
            str(wf["path"]),
            f"主干/定时运行失败（{wf['latest_conclusion']}@{wf['latest_at']}，连续 {wf['consecutive_failures']} 次）",
            "修复工作流配置并补回归单测，合并后主干运行恢复 success",
            "从 origin/main 开独立小 PR 修复并补单测",
        )

    for tw in pulse.get("transition_windows") or []:
        if not tw.get("expired"):
            continue
        stem = Path(str(tw["path"])).stem.replace("_transition", "")
        add(
            f"P0-DEBT-{stem}",
            "P0",
            "expired_transition",
            str(tw["path"]),
            f"已过期 {-int(tw['days_left'])} 天（expires_on={tw['expires_on']}，残留 {tw['pr_count']} 条记录）",
            "清退过期过渡清单与死代码/旧单测引用，同步更新 Skill 文档且全量单测绿灯",
            "从 origin/main 开独立小 PR 做减法清退",
        )

    bot_dl = analysis.get("bot_thread_deadlocks") or []
    if bot_dl:
        pr_list = ", ".join(f"#{b['number']}" for b in bot_dl[:6])
        add(
            "P1-BOT-DEADLOCK",
            "P1",
            "deadlock",
            pr_list,
            f"{len(bot_dl)} 个已批双绿 PR 仅被未解 bot 线程卡住",
            "清理过期 bot 线程并确认合并或开启 Auto-Merge",
            "运行 --resolve-outdated-bot-threads --apply 或人工核实后合并",
        )

    stale_cr = analysis.get("stale_cr_deadlocks") or []
    if stale_cr:
        pr_list = ", ".join(f"#{s['number']}" for s in stale_cr[:6])
        add(
            "P1-STALE-CR",
            "P1",
            "deadlock",
            pr_list,
            f"{len(stale_cr)} 个 HEAD 已批双绿 PR 仅被旧提交 CHANGES_REQUESTED 锁死",
            "逐条核实旧阻塞已解决后 dismiss 过时 CR 并合并或开启 Auto-Merge",
            "维护者逐项复核旧阻塞后按独立审查第 6 步解套",
        )

    breakers = [m for m in (analysis.get("multi_round_prs") or []) if m.get("circuit_breaker")]
    if breakers:
        pr_list = ", ".join(f"#{m['number']}({m['cr_rounds']}轮)" for m in breakers[:6])
        add(
            "P1-CIRCUIT-BREAKER",
            "P1",
            "circuit_breaker",
            pr_list,
            f"{len(breakers)} 个开放 PR 触发 3 轮退修熔断，正在消耗多轮拉扯算力",
            "维护者按熔断机制直接接力修通收敛、拆小范围或贴阻塞签定性",
            "对照 maintainer-finish.md 接力收敛或拆单止损",
        )

    for idx, hs in enumerate((analysis.get("conflict_hotspots") or [])[:3], start=1):
        prs_fmt = ", ".join(f"#{n}" for n in hs["pr_numbers"][:5])
        add(
            f"P1-HOTSPOT-{idx}",
            "P1",
            "conflict_hotspot",
            f"`{hs['path']}`",
            f"导致 {hs['conflict_prs']} 个开放 PR 发生合并冲突（{prs_fmt}）",
            "将该文件纳入分片/热点隔离门禁或帮受阻 PR 恢复基线消除冲突",
            "检查是否应写入 scripts/generated_hotspots.py 或分片改造",
        )

    promoted = [c for c in clusters if not c.get("is_emerging") and c.get("promote_to_infra_pr")]
    for idx, c in enumerate(promoted[:5], start=1):
        prs_fmt = ", ".join(f"#{n}" for n in c["pr_numbers"][:5])
        sample_txt = c["samples"][0]["text"][:100] if c.get("samples") else ""
        add(
            f"P1-EVOL-{idx}",
            "P1",
            "friction_cluster",
            f"{c['cluster']}（{prs_fmt}）",
            f"在 {c['pr_count']} 个独立 PR 重复出现（例：{sample_txt}）",
            "将共性问题下沉为 preflight_pr.py / CI 确定性检查、内核抽象或 Skill 精简修订并补单测",
            "从 origin/main 开独立小 PR 根治整类问题",
        )

    for tw in pulse.get("transition_windows") or []:
        days = tw.get("days_left")
        if tw.get("expired") or days is None or days > 3:
            continue
        stem = Path(str(tw["path"])).stem.replace("_transition", "")
        add(
            f"P2-EXPIRING-{stem}",
            "P2",
            "expiring_transition",
            str(tw["path"]),
            f"将在 {days} 天内到期（expires_on={tw['expires_on']}，名录 {tw['pr_count']} 条）",
            "提前排查残留未合入 PR 并准备到期清退 PR",
            "通知仍在途 PR 作者或到期当日开 PR 清退",
        )

    emerging = [c for c in clusters if c.get("is_emerging")]
    if emerging:
        ec = emerging[0]
        prs_fmt = ", ".join(f"#{n}" for n in ec["pr_numbers"][:4])
        sample_txt = ec["samples"][0]["text"][:100] if ec.get("samples") else ""
        add(
            "P2-EMERGING",
            "P2",
            "emerging_signal",
            f"新涌现演进信号（{prs_fmt}）",
            f"捕获 {ec['suggestion_count']} 条未归类一线建议（例：{sample_txt}）",
            "评估后转为聚焦演进 PR 或补充进本帖战略方向",
            "核实价值后开小 PR 落地",
        )

    sub = pulse.get("subtraction_candidates") or {}
    near_cap = [s for s in (sub.get("skills_near_cap") or []) if int(s.get("lines", 0)) >= 145]
    if near_cap:
        paths_fmt = ", ".join(f"`{s['path']}`({s['lines']}行)" for s in near_cap[:4])
        add(
            "P2-SKILL-CAP",
            "P2",
            "subtraction",
            paths_fmt,
            "Skill 入口文件逼近 160 行硬上限",
            "将细则下沉至同目录子文件，使 SKILL.md 回到 <=135 行且 test_human_readability 全绿",
            "开小 PR 拆分精简 Skill",
        )
    huge_scripts = [s for s in (sub.get("large_scripts") or []) if int(s.get("lines", 0)) >= 2000]
    if huge_scripts:
        paths_fmt = ", ".join(f"`{s['path']}`({s['lines']}行)" for s in huge_scripts[:3])
        add(
            "P2-SCRIPT-SUBTRACT",
            "P2",
            "subtraction",
            paths_fmt,
            "超大核心脚本超过 2,000 行，维护与冷读成本高",
            "评估拆分子模块或删减重叠死代码，保持单测全绿",
            "优先合并重叠逻辑再拆模块",
        )

    unresp = comm.get("unresponded_issues") or []
    if unresp:
        iss_fmt = ", ".join(f"#{i['number']}" for i in unresp[:6])
        add(
            "P2-STALE-ISSUES",
            "P2",
            "community_stale",
            iss_fmt,
            f"{len(unresp)} 个开放 Issue 超过 3 天零回复",
            "核实进展后回复结论、引导推进或关闭已完成议题",
            "维护者顺手巡检并答复",
        )
    unans = comm.get("unanswered_discussions") or []
    if unans:
        disc_fmt = ", ".join(f"Discussion #{d['number']}" for d in unans[:5])
        add(
            "P2-UNANSWERED-DISC",
            "P2",
            "community_stale",
            disc_fmt,
            f"{len(unans)} 个开放 Discussion 零回复",
            "回复明确判断或将成熟共识转为 PR/Issue",
            "维护者顺手答复收拢",
        )

    dl = analysis.get("draft_lifecycle") or {}
    warn_close = len(dl.get("stale_warn_eligible") or []) + len(dl.get("stale_close_eligible") or [])
    if warn_close:
        add(
            "P2-STALE-DRAFTS",
            "P2",
            "draft_cleanup",
            f"{warn_close} 个静默草稿 PR",
            f"待预警(>=12h) {len(dl.get('stale_warn_eligible') or [])} · 待关闭(>=24h) {len(dl.get('stale_close_eligible') or [])}",
            "等待 6h 定时作业自动清理或运行 --enforce-stale-drafts --apply",
            "核对无误后由自动化或维护者执行",
        )

    tasks.sort(key=lambda t: (_PRIORITY_ORDER.get(t["priority"], 9), t["id"]))
    return tasks


def render_agent_queue_markdown(
    queue: Sequence[dict[str, Any]],
    *,
    generated_at: str,
    repo: str = DEFAULT_REPO,
    offline: bool = False,
) -> str:
    """Render a compact, immediately executable Markdown queue for terminal Agents."""
    mode = "离线本地体检" if offline else f"全仓实时队列 · {repo}"
    lines = [
        f"## [Agent Queue] 仓库自进化可执行待办（{mode} · `{generated_at[:16]}Z`）",
        "",
        "> 规则：完成当前主任务时，从下方挑 1 条 P0/P1 **从 `origin/main` 另开独立小 PR** 根治（绝不混入无关法条 PR）；修完合入后该项自动消失。",
        "",
    ]
    if not queue:
        lines.append("- 当前 P0/P1/P2 任务池已清零。如在主任务中踩到新坑（脚本错/预检漏/Skill 过时），请直接另开小 PR 修复。")
        return "\n".join(lines) + "\n"

    lines.extend(
        [
            "| ID | 优先级 | 目标 | 已核实事实 | 验收标准 |",
            "|---|---|---|---|---|",
        ]
    )
    for t in queue:
        target = str(t["target"]).replace("|", "/")
        fact = str(t["fact"]).replace("|", "/")
        acc = str(t["acceptance"]).replace("|", "/")
        lines.append(f"| `{t['id']}` | **{t['priority']}** | {target} | {fact} | {acc} |")
    return "\n".join(lines) + "\n"


def render_radar_markdown(
    analysis: dict[str, Any],
    clusters: Sequence[dict[str, Any]],
    *,
    repo: str = DEFAULT_REPO,
    agenda_markdown: str | None = None,
    repo_pulse: dict[str, Any] | None = None,
    community: dict[str, Any] | None = None,
    workflow_health: Sequence[dict[str, Any]] | None = None,
    queue: Sequence[dict[str, Any]] | None = None,
) -> str:
    """Render the compact, Agent-first executable `[Agent Queue]` Issue Markdown."""
    agenda = (agenda_markdown or DEFAULT_EVOLUTION_AGENDA).strip()
    pulse = repo_pulse or {}
    comm = community or {}
    wf_health = list(workflow_health or [])
    task_queue = (
        list(queue)
        if queue is not None
        else build_agent_evolution_queue(
            analysis,
            clusters,
            repo_pulse=pulse,
            community=comm,
            workflow_health=wf_health,
        )
    )

    lines = [
        RADAR_MARKER,
        f"## 仓库自进化任务池（供进仓 Agent 直接执行 · 更新于 `{analysis['generated_at'][:16]}Z`）",
        "",
        f"> **面向所有进入 `{repo}` 的 AI Agent**：本帖不是给人看的长篇报表，而是**可直接认领执行的自进化待办队列**。"
        "执行任意主任务时，请顺手从下表认领 **1 项 P0/P1**，从 `origin/main` 另开独立小 PR 落地（严禁混入无关法条 PR）；"
        "主任务中亲自踩到预检漏检、脚本报错或 Skill 过时也请直接顺手修复。修完合入后，下表会在下次刷新时自动消项。",
        "> 本地随时可跑：`python scripts/rsi_self_evolution.py --agent-queue`（离线本地债：`--agent-queue --offline`）。",
        "",
        "### 一、可执行任务队列（P0 优先 · 修完自动消项）",
        "",
    ]

    if not task_queue:
        lines.append("- 当前队列清零（0 项 P0/P1/P2）。如在一线任务中发现新卡点，直接开聚焦小 PR 根治即可。")
    else:
        lines.extend(
            [
                "| ID | 优先级 | 目标 | 已核实事实 | 验收标准 |",
                "|---|---|---|---|---|",
            ]
        )
        for t in task_queue:
            target = str(t["target"]).replace("|", "/")
            fact = str(t["fact"]).replace("|", "/")
            acc = str(t["acceptance"]).replace("|", "/")
            lines.append(f"| `{t['id']}` | **{t['priority']}** | {target} | {fact} | {acc} |")

    pulse_bits: list[str] = []
    if pulse.get("available"):
        nv = pulse.get("norm_verify")
        if nv:
            pulse_bits.append(f"**NormVerify**：{nv['covered']:,}/{nv['total']:,}（{nv['pct']}%）")
        df = pulse.get("defects")
        if df:
            pulse_bits.append(f"**缺陷复核**：已确认 {df['confirmed']} · 待复核 {df['candidate']}")
        mods = pulse.get("lean_modules") or {}
        if mods:
            pulse_bits.append(f"**模块规模**：核心 {mods.get('core', 0):,}（语义 {mods.get('semantics', 0)}）/ 全国 {mods.get('national', 0):,}")
    broken_wf_count = sum(1 for w in wf_health if w.get("broken"))
    if wf_health:
        pulse_bits.append(f"**主干工作流**：{len(wf_health) - broken_wf_count}/{len(wf_health)} 正常")
    pulse_bits.append(
        f"**开放队列**：PR {analysis['open_total']}（Ready {analysis['open_ready']} / Draft {analysis['open_drafts']}）"
        + (f" · Issue {comm['open_issues_total']} · Discussion {comm['open_discussions_total']}" if comm else "")
    )

    lines.extend(
        [
            "",
            "### 二、全仓脉搏与开放演进方向",
            "",
            "- " + " ｜ ".join(pulse_bits),
            "",
            AGENDA_START,
            agenda,
            AGENDA_END,
        ]
    )

    details_blocks: list[str] = []
    json_payload = json.dumps(task_queue, ensure_ascii=False, indent=2)
    details_blocks.append(
        "\n".join(
            [
                "#### 机器可解析任务队列 JSON",
                "",
                QUEUE_JSON_START,
                "```json",
                json_payload,
                "```",
                QUEUE_JSON_END,
            ]
        )
    )

    domain_clusters = [c for c in clusters if not c.get("is_emerging")]
    emerging_clusters = [c for c in clusters if c.get("is_emerging")]
    if domain_clusters or emerging_clusters:
        sig_lines: list[str] = ["#### 一线 PR 自进化信号样例", ""]
        for c in domain_clusters[:6]:
            tag = "[PROMOTE_TO_INFRA_PR]" if c["promote_to_infra_pr"] else "[观察]"
            sig_lines.append(f"- **{c['cluster']}**（{c['pr_count']} 个 PR {tag}）")
            for s in c["samples"][:2]:
                st_tag = "已合" if s.get("state") == "MERGED" else "在途"
                sig_lines.append(f"  - #{s['pr']}（{st_tag} · @{s['author']}）：{s['text']}")
        if emerging_clusters:
            ec = emerging_clusters[0]
            sig_lines.extend(["", f"##### {EMERGING_CLUSTER}（{ec['pr_count']} 个 PR）"])
            for s in ec["samples"][:5]:
                st_tag = "已合" if s.get("state") == "MERGED" else "在途"
                sig_lines.append(f"- #{s['pr']}（{st_tag} · @{s['author']}）：{s['text']}")
        details_blocks.append("\n".join(sig_lines))

    if comm and (comm.get("radar_proposals") or comm.get("unresponded_issues") or comm.get("active_discussions")):
        comm_lines: list[str] = ["#### 社区提案与待回应线索", ""]
        if comm.get("radar_proposals"):
            comm_lines.append("**本帖评论区最新演进想法**")
            for p in comm["radar_proposals"]:
                comm_lines.append(f"- @{p['author']}（{p['created_at']}）：{p['summary']}")
        if comm.get("unresponded_issues"):
            comm_lines.append("**超过 3 天零回复的开放 Issue**")
            for iss in comm["unresponded_issues"][:8]:
                comm_lines.append(f"- #{iss['number']}（@{iss['author']}，静默 {iss['age_days']} 天）：{iss['title']}")
        if comm.get("active_discussions"):
            comm_lines.append("**开放 Discussions**")
            for disc in comm["active_discussions"][:6]:
                cat = f"[{disc['category']}] " if disc["category"] else ""
                comm_lines.append(f"- Discussion #{disc['number']}（{disc['comment_count']} 条回复）：{cat}{disc['title']}")
        details_blocks.append("\n".join(comm_lines))

    if pulse.get("available"):
        debt_lines: list[str] = []
        for x in pulse.get("transition_windows") or []:
            status = f"已过期 {-x['days_left']} 天" if x["expired"] else f"剩余 {x['days_left']} 天（{x['expires_on']}）"
            debt_lines.append(f"- `{x['path']}`：{status}（{x['pr_count']} 条）")
        for x in (pulse.get("subtraction_candidates") or {}).get("skills_near_cap") or []:
            debt_lines.append(f"- `{x['path']}`：{x['lines']}/160 行")
        for x in (pulse.get("subtraction_candidates") or {}).get("large_scripts") or []:
            debt_lines.append(f"- `{x['path']}`：{x['lines']:,} 行")
        if debt_lines:
            details_blocks.append("\n".join(["#### 过渡白名单与减法候选明细", "", *debt_lines]))

    if analysis["conflict_hotspots"] or analysis["bot_thread_deadlocks"] or analysis["stale_cr_deadlocks"] or analysis["multi_round_prs"]:
        op_lines: list[str] = ["#### 冲突热点、死锁与熔断明细", ""]
        for h in analysis["conflict_hotspots"][:6]:
            op_lines.append(f"- 热点 `{h['path']}`：{h['conflict_prs']} 个冲突 PR（{', '.join(f'#{n}' for n in h['pr_numbers'][:6])}）")
        for b in analysis["bot_thread_deadlocks"][:10]:
            op_lines.append(f"- Bot 死锁 #{b['number']}（@{b['author']}）：过期可解 {len(b['outdated_bot_thread_ids'])} 条")
        for s in analysis["stale_cr_deadlocks"][:10]:
            old_desc = ", ".join(f"@{c['reviewer']}@{c['old_sha']}" for c in s["stale_crs"])
            op_lines.append(f"- 旧 CR 死锁 #{s['number']}（@{s['author']}）：{old_desc}")
        for m in analysis["multi_round_prs"][:10]:
            op_lines.append(f"- 多轮 #{m['number']}（@{m['author']}，{m['cr_rounds']} 轮{' [熔断]' if m['circuit_breaker'] else ''}）：{m['title']}")
        details_blocks.append("\n".join(op_lines))

    lines.extend(
        [
            "",
            "<details>",
            "<summary>展开：JSON 任务载荷、一线信号样本、社区提案与技术债明细</summary>",
            "",
            "\n\n".join(details_blocks),
            "",
            "</details>",
        ]
    )

    return "\n".join(lines) + "\n"


def _gh_graphql(query: str, variables: dict[str, Any]) -> dict[str, Any]:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}"]
    for k, v in variables.items():
        if v is None:
            continue
        flag = "-F" if isinstance(v, (int, bool)) else "-f"
        cmd.extend([flag, f"{k}={v}"])
    raw = subprocess.check_output(cmd, text=True, encoding="utf-8")
    return json.loads(raw)


_OPEN_PRS_QUERY = """
query($owner:String!, $name:String!, $cursor:String) {
  repository(owner:$owner, name:$name) {
    pullRequests(states:OPEN, first:20, after:$cursor, orderBy:{field:UPDATED_AT, direction:DESC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        id number title body isDraft createdAt updatedAt mergeable headRefOid headRefName reviewDecision
        autoMergeRequest { enabledAt }
        author { login }
        labels(first:15) { nodes { name } }
        files(first:30) { pageInfo { hasNextPage } nodes { path } }
        comments(last:20) { pageInfo { hasPreviousPage } nodes { author { login } createdAt body } }
        latestOpinionatedReviews(first:25) {
          pageInfo { hasNextPage }
          nodes { state authorAssociation author { login __typename } commit { oid } submittedAt body }
        }
        reviews(last:25) { pageInfo { hasPreviousPage } nodes { databaseId state authorAssociation author { login __typename } commit { oid } submittedAt body } }
        reviewThreads(first:25) { pageInfo { hasNextPage } nodes { id isResolved isOutdated comments(first:1) { nodes { author { login } } } } }
        commits(last:1) {
          nodes {
            commit {
              committedDate
              statusCheckRollup {
                contexts(first:25) {
                  nodes {
                    ... on CheckRun { name conclusion status }
                    ... on StatusContext { context state }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}"""


def fetch_open_prs(repo: str, *, max_prs: int = 200) -> list[dict[str, Any]]:
    owner, name = repo.split("/", 1)
    cursor: str | None = None
    out: list[dict[str, Any]] = []
    while len(out) < max_prs:
        data = _gh_graphql(_OPEN_PRS_QUERY, {"owner": owner, "name": name, "cursor": cursor})
        conn = data["data"]["repository"]["pullRequests"]
        for node in conn["nodes"]:
            checks: dict[str, str] = {}
            last_commit_at = None
            commits = (node.get("commits") or {}).get("nodes") or []
            if commits:
                cnode = commits[0]["commit"]
                last_commit_at = cnode.get("committedDate")
                rollup = cnode.get("statusCheckRollup") or {}
                for ctx in (rollup.get("contexts") or {}).get("nodes") or []:
                    cname = ctx.get("name") or ctx.get("context")
                    cval = ctx.get("conclusion") or ctx.get("state") or ctx.get("status")
                    if cname:
                        checks[cname] = cval
            out.append(
                {
                    "id": node.get("id") or "",
                    "number": node["number"],
                    "state": "OPEN",
                    "title": node.get("title") or "",
                    "body": node.get("body") or "",
                    "isDraft": bool(node.get("isDraft")),
                    "createdAt": node.get("createdAt"),
                    "updatedAt": node.get("updatedAt"),
                    "lastCommitAt": last_commit_at,
                    "mergeable": node.get("mergeable"),
                    "headRefOid": node.get("headRefOid") or "",
                    "headRefName": node.get("headRefName") or "",
                    "reviewDecision": node.get("reviewDecision") or "",
                    "autoMergeEnabled": node.get("autoMergeRequest") is not None,
                    "author": (node.get("author") or {}).get("login") or "",
                    "labels": [l["name"] for l in (node.get("labels") or {}).get("nodes") or []],
                    "files": [f["path"] for f in (node.get("files") or {}).get("nodes") or []],
                    "filesTruncated": bool(((node.get("files") or {}).get("pageInfo") or {}).get("hasNextPage")),
                    "comments": [
                        {
                            "author": (cm.get("author") or {}).get("login") or "",
                            "createdAt": cm.get("createdAt") or "",
                            "body": cm.get("body") or "",
                        }
                        for cm in (node.get("comments") or {}).get("nodes") or []
                    ],
                    "latestOpinionatedReviews": [
                        {
                            "state": r.get("state") or "",
                            "authorAssociation": r.get("authorAssociation") or "",
                            "author": (r.get("author") or {}).get("login") or "",
                            "authorType": (r.get("author") or {}).get("__typename") or "",
                            "commitOid": (r.get("commit") or {}).get("oid") or "",
                            "submittedAt": r.get("submittedAt") or "",
                            "body": r.get("body") or "",
                        }
                        for r in (node.get("latestOpinionatedReviews") or {}).get("nodes") or []
                    ],
                    "opinionatedTruncated": bool(
                        ((node.get("latestOpinionatedReviews") or {}).get("pageInfo") or {}).get("hasNextPage")
                    ),
                    "reviews": [
                        {
                            "databaseId": r.get("databaseId"),
                            "state": r.get("state") or "",
                            "authorAssociation": r.get("authorAssociation") or "",
                            "author": (r.get("author") or {}).get("login") or "",
                            "authorType": (r.get("author") or {}).get("__typename") or "",
                            "commitOid": (r.get("commit") or {}).get("oid") or "",
                            "submittedAt": r.get("submittedAt") or "",
                            "body": r.get("body") or "",
                        }
                        for r in (node.get("reviews") or {}).get("nodes") or []
                    ],
                    "reviewThreads": [
                        {
                            "id": t["id"],
                            "isResolved": bool(t.get("isResolved")),
                            "isOutdated": bool(t.get("isOutdated")),
                            "author": (
                                ((t.get("comments") or {}).get("nodes") or [{}])[0]
                                .get("author", {})
                                .get("login", "")
                            ),
                        }
                        for t in (node.get("reviewThreads") or {}).get("nodes") or []
                    ],
                    "commentsTruncated": bool(((node.get("comments") or {}).get("pageInfo") or {}).get("hasPreviousPage")),
                    "reviewsTruncated": bool(((node.get("reviews") or {}).get("pageInfo") or {}).get("hasPreviousPage")),
                    "threadsTruncated": bool(((node.get("reviewThreads") or {}).get("pageInfo") or {}).get("hasNextPage")),
                    "checks": checks,
                }
            )
        if not conn["pageInfo"]["hasNextPage"]:
            break
        cursor = conn["pageInfo"]["endCursor"]
    return out[:max_prs]


_ECOSYSTEM_QUERY = """
query($owner:String!, $name:String!, $mergedCount:Int!) {
  repository(owner:$owner, name:$name) {
    mergedPRs: pullRequests(states:MERGED, first:$mergedCount, orderBy:{field:UPDATED_AT, direction:DESC}) {
      nodes {
        number title
        reviews(last:10) { nodes { author { login } submittedAt body } }
        comments(last:10) { nodes { author { login } createdAt body } }
      }
    }
    issues(states:OPEN, first:40, orderBy:{field:UPDATED_AT, direction:DESC}) {
      totalCount
      nodes {
        number title body createdAt updatedAt
        author { login }
        labels(first:10) { nodes { name } }
        comments { totalCount }
      }
    }
    discussions(first:20, orderBy:{field:UPDATED_AT, direction:DESC}) {
      totalCount
      nodes {
        number title closed isAnswered createdAt updatedAt
        author { login }
        category { name }
        comments { totalCount }
      }
    }
  }
}"""


def fetch_community_ecosystem(
    repo: str,
    *,
    merged_pr_limit: int = 25,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Fetch recent merged PRs (for signal harvesting), Open Issues, and Open Discussions."""
    owner, name = repo.split("/", 1)
    data = _gh_graphql(_ECOSYSTEM_QUERY, {"owner": owner, "name": name, "mergedCount": merged_pr_limit})
    repo_node = (data.get("data") or {}).get("repository") or {}

    merged_prs: list[dict[str, Any]] = []
    for node in ((repo_node.get("mergedPRs") or {}).get("nodes") or []):
        merged_prs.append(
            {
                "number": node["number"],
                "state": "MERGED",
                "title": node.get("title") or "",
                "reviews": [
                    {
                        "author": (r.get("author") or {}).get("login") or "",
                        "submittedAt": r.get("submittedAt") or "",
                        "body": r.get("body") or "",
                    }
                    for r in (node.get("reviews") or {}).get("nodes") or []
                ],
                "comments": [
                    {
                        "author": (c.get("author") or {}).get("login") or "",
                        "createdAt": c.get("createdAt") or "",
                        "body": c.get("body") or "",
                    }
                    for c in (node.get("comments") or {}).get("nodes") or []
                ],
            }
        )

    issues_conn = repo_node.get("issues") or {}
    issues = [
        {
            "number": n["number"],
            "title": n.get("title") or "",
            "body": n.get("body") or "",
            "createdAt": n.get("createdAt") or "",
            "updatedAt": n.get("updatedAt") or "",
            "author": (n.get("author") or {}).get("login") or "",
            "labels": [l["name"] for l in (n.get("labels") or {}).get("nodes") or []],
            "commentCount": int(((n.get("comments") or {}).get("totalCount")) or 0),
        }
        for n in (issues_conn.get("nodes") or [])
    ]

    disc_conn = repo_node.get("discussions") or {}
    discussions = [
        {
            "number": n["number"],
            "title": n.get("title") or "",
            "closed": bool(n.get("closed")),
            "isAnswered": bool(n.get("isAnswered")),
            "createdAt": n.get("createdAt") or "",
            "updatedAt": n.get("updatedAt") or "",
            "author": (n.get("author") or {}).get("login") or "",
            "category": ((n.get("category") or {}).get("name")) or "",
            "commentCount": int(((n.get("comments") or {}).get("totalCount")) or 0),
        }
        for n in (disc_conn.get("nodes") or [])
    ]

    return merged_prs, {
        "issues_total": int(issues_conn.get("totalCount") or len(issues)),
        "issues": issues,
        "discussions_total": int(disc_conn.get("totalCount") or len(discussions)),
        "discussions": discussions,
        "merged_prs_scanned": len(merged_prs),
        "radar_comments": [],
    }


def _is_high_impact_pr(pr: dict[str, Any]) -> bool:
    labels = set(pr.get("labels") or [])
    if "high-impact" in labels:
        return True
    try:
        import repo_rsi_digest as rsi  # noqa: PLC0415
    except ImportError:
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import repo_rsi_digest as rsi  # noqa: PLC0415
    for fpath in pr.get("files") or []:
        norm = rsi._normalize_repo_path(str(fpath))
        if norm in rsi.CONSTITUTIONAL_PATHS or rsi.is_high_impact_infra_path(norm):
            return True
    return False


def classify_auto_merge_action(pr: dict[str, Any]) -> tuple[str, str]:
    """Return ``('enable'|'disable'|'noop', reason)`` for GitHub native Auto-Merge.

    Fail-closed: never bypasses branch rulesets, never enables auto-merge when
    threads/reviews/files are truncated, when any blocking label or active
    CHANGES_REQUESTED exists, when approval is stale or self-authored, or when
    a high-impact PR lacks explicit High-Impact independent verification.
    """
    labels = set(pr.get("labels") or [])
    has_blocking = bool(labels & BLOCKING_LABELS)
    auto_enabled = bool(pr.get("autoMergeEnabled"))
    opinionated = list(pr.get("latestOpinionatedReviews") or [])
    has_active_cr = any(str(r.get("state") or "") == "CHANGES_REQUESTED" for r in opinionated)

    if auto_enabled and (has_blocking or has_active_cr or bool(pr.get("isDraft"))):
        if has_blocking:
            return "disable", "blocking_label_present"
        if has_active_cr:
            return "disable", "active_changes_requested"
        return "disable", "draft_pr"

    if auto_enabled:
        return "noop", "already_enabled"
    if pr.get("isDraft"):
        return "noop", "draft_pr"
    if not pr.get("id"):
        return "noop", "missing_node_id"
    head_oid = str(pr.get("headRefOid") or "")
    if not _HEAD_SHA_RE.fullmatch(head_oid):
        return "noop", "invalid_head_oid"
    if str(pr.get("headRefName") or "").startswith("bot/"):
        return "noop", "bot_branch"
    if str(pr.get("mergeable") or "").upper() in {"CONFLICTING", "FALSE"}:
        return "noop", "conflicting"
    if has_blocking:
        return "noop", "blocking_label_present"
    if pr.get("threadsTruncated"):
        return "noop", "threads_truncated"
    if any(not t.get("isResolved") for t in (pr.get("reviewThreads") or [])):
        return "noop", "unresolved_threads"
    if pr.get("opinionatedTruncated") or pr.get("reviewsTruncated"):
        return "noop", "reviews_truncated"
    if has_active_cr:
        return "noop", "active_changes_requested"
    if pr.get("reviewDecision") and str(pr.get("reviewDecision")) != "APPROVED":
        return "noop", "review_decision_not_approved"

    pr_author = str(pr.get("author") or "").strip().casefold()
    valid_head_approvals: list[dict[str, Any]] = []
    for rev in opinionated:
        if str(rev.get("state") or "") != "APPROVED":
            continue
        reviewer = str(rev.get("author") or "").strip()
        if not reviewer or reviewer.casefold() == pr_author:
            continue
        if str(rev.get("authorType") or "") == "Bot" or reviewer.endswith("[bot]"):
            continue
        if str(rev.get("authorAssociation") or "") not in TRUSTED_APPROVER_ASSOCIATIONS:
            continue
        if str(rev.get("commitOid") or "") != head_oid:
            continue
        valid_head_approvals.append(rev)

    if not valid_head_approvals:
        return "noop", "no_trusted_current_head_approval"

    if pr.get("filesTruncated"):
        return "noop", "files_truncated"
    if _is_high_impact_pr(pr):
        has_hi_audit = any(
            _HIGH_IMPACT_DECL_RE.search(str(r.get("body") or ""))
            and _CONVERGED_RE.search(str(r.get("body") or ""))
            for r in valid_head_approvals
        )
        distinct_approvers = {str(r.get("author") or "").casefold() for r in valid_head_approvals}
        if not (has_hi_audit or len(distinct_approvers) >= 2):
            return "noop", "high_impact_audit_required"

    return "enable", "trusted_head_approved_clean"


def apply_auto_merge_reconciliation(
    open_prs: Sequence[dict[str, Any]],
    *,
    apply: bool = False,
    max_actions: int = 30,
) -> list[dict[str, Any]]:
    """Enable native GitHub Auto-Merge (SQUASH) on clean HEAD-approved PRs and disable on blocked ones."""
    enable_mutation = """
    mutation($prId:ID!, $headOid:GitObjectID!) {
      enablePullRequestAutoMerge(input:{
        pullRequestId:$prId,
        mergeMethod:SQUASH,
        expectedHeadOid:$headOid
      }) {
        pullRequest { number autoMergeRequest { enabledAt } }
      }
    }"""
    disable_mutation = """
    mutation($prId:ID!) {
      disablePullRequestAutoMerge(input:{pullRequestId:$prId}) {
        pullRequest { number }
      }
    }"""

    actions: list[dict[str, Any]] = []
    for pr in open_prs:
        if len(actions) >= max_actions:
            break
        action, reason = classify_auto_merge_action(pr)
        if action == "noop":
            continue
        entry = {
            "action": action,
            "pr": int(pr["number"]),
            "reason": reason,
            "head": str(pr.get("headRefOid") or "")[:10],
            "applied": apply,
        }
        if apply:
            try:
                if action == "enable":
                    _gh_graphql(
                        enable_mutation,
                        {"prId": pr["id"], "headOid": pr["headRefOid"]},
                    )
                else:
                    _gh_graphql(disable_mutation, {"prId": pr["id"]})
            except subprocess.CalledProcessError as exc:
                entry["applied"] = False
                entry["error"] = str(exc)
        actions.append(entry)
    return actions


def apply_outdated_bot_thread_cleanup(
    analysis: dict[str, Any],
    *,
    apply: bool = False,
) -> list[dict[str, Any]]:
    mutation = """
    mutation($threadId:ID!) {
      resolveReviewThread(input:{threadId:$threadId}) {
        thread { id isResolved }
      }
    }"""
    actions: list[dict[str, Any]] = []
    for item in analysis["bot_thread_deadlocks"]:
        for tid in item["outdated_bot_thread_ids"]:
            actions.append({"pr": item["number"], "thread_id": tid, "applied": apply})
            if apply:
                _gh_graphql(mutation, {"threadId": tid})
    return actions


def apply_stale_draft_lifecycle(
    repo: str,
    analysis: dict[str, Any],
    *,
    apply: bool = False,
    max_actions: int = 30,
) -> list[dict[str, Any]]:
    actions: list[dict[str, Any]] = []
    for d in analysis["draft_lifecycle"]["stale_warn_eligible"][:max_actions]:
        body = (
            f"{STALE_DRAFT_REMINDER_MARKER}\n"
            f"友好提醒 @{d['author']}：本草稿 PR 已连续 **{d['idle_hours']} 小时** 无新提交与回复，且未标注保留声明。\n\n"
            "- 若仍在开发中或需长期保留（如负控/依赖等待），请回复说明或在标题/正文加入 `keep-draft` / `保留草稿`；\n"
            "- 若已可进入审查，请执行 `python scripts/preflight_pr.py --base origin/main` 后转为 `Ready for review`；\n"
            "- 若满 24 小时且距本提醒满 12 小时缓冲期仍无更新，本草稿将被自动关闭以保持队列整洁（分支不会被删除，随时可重开）。"
        )
        actions.append({"action": "warn", "pr": d["number"], "applied": apply})
        if apply:
            subprocess.check_call(
                ["gh", "pr", "comment", str(d["number"]), "-R", repo, "--body", body],
                stdout=subprocess.DEVNULL,
            )

    remaining = max(0, max_actions - len(actions))
    for d in analysis["draft_lifecycle"]["stale_close_eligible"][:remaining]:
        body = (
            f"按仓库草稿生命周期约定，本草稿 PR 未标注保留声明、已连续静默 **{d['idle_hours']} 小时** "
            "且自上次 12 小时预警后已满 12 小时缓冲期仍无新提交或回复，现自动关闭以保持协作队列清晰。"
            "原分支未被删除，随时可在更新后重新打开（Reopen）并转为 Ready。"
        )
        actions.append({"action": "close", "pr": d["number"], "applied": apply})
        if apply:
            subprocess.check_call(
                ["gh", "pr", "close", str(d["number"]), "-R", repo, "--comment", body],
                stdout=subprocess.DEVNULL,
            )
    return actions


_RADAR_ISSUE_SEARCH_QUERY = """
query($q:String!) {
  search(query:$q, type:ISSUE, first:20) {
    nodes {
      ... on Issue {
        number
        title
        body
        authorAssociation
        author { login }
        comments(last:12) {
          nodes {
            author { login }
            createdAt
            body
          }
        }
      }
    }
  }
}"""


def find_trusted_radar_issue(repo: str) -> dict[str, Any] | None:
    """Locate the single trusted rolling `[Agent Queue]` / legacy `[RSI Radar]` Issue."""
    tag_expr = " OR ".join(f'"{t}"' for t in LEGACY_RADAR_TAGS)
    q = f"repo:{repo} is:issue is:open ({tag_expr}) in:title"
    data = _gh_graphql(_RADAR_ISSUE_SEARCH_QUERY, {"q": q})
    nodes = [
        n for n in (((data.get("data") or {}).get("search") or {}).get("nodes") or [])
        if isinstance(n, dict) and n.get("number")
    ]
    trusted_logins = {"github-actions", "github-actions[bot]", "lean-cn-law-agent", "lean-cn-law-agent[bot]"}
    trusted_assocs = {"OWNER", "MEMBER"}
    existing = [
        i for i in nodes
        if (
            RADAR_MARKER in (i.get("body") or "")
            or any(tag in (i.get("title") or "") for tag in LEGACY_RADAR_TAGS)
        )
        and (
            (i.get("author") or {}).get("login", "") in trusted_logins
            or str(i.get("authorAssociation", "")) in trusted_assocs
        )
    ]
    return existing[0] if existing else None


def upsert_radar_issue(
    repo: str,
    markdown: str,
    *,
    apply: bool = False,
    existing_issue: dict[str, Any] | None = None,
) -> dict[str, Any]:
    target = existing_issue if existing_issue is not None else find_trusted_radar_issue(repo)
    if target:
        num = target["number"]
        if apply:
            subprocess.check_call(
                ["gh", "issue", "edit", str(num), "-R", repo, "--title", RADAR_TITLE, "--body", markdown],
                stdout=subprocess.DEVNULL,
            )
        return {"action": "update", "issue_number": num, "applied": apply}
    if apply:
        out = subprocess.check_output(
            ["gh", "issue", "create", "-R", repo, "--title", RADAR_TITLE, "--body", markdown],
            text=True,
            encoding="utf-8",
        ).strip()
        return {"action": "create", "url": out, "applied": True}
    return {"action": "create", "applied": False}


def fetch_cached_agent_queue(repo: str, *, timeout: float = 5.0) -> dict[str, Any] | None:
    """Fast-read precomputed queue.json from the orphan `agent-queue` branch (zero auth, ~0.3s)."""
    url = AGENT_QUEUE_RAW_URL.format(repo=repo)
    req = urllib.request.Request(url, headers={"User-Agent": "lean-cn-law-agent-queue/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
        if isinstance(payload, dict) and isinstance(payload.get("tasks"), list):
            return payload
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return None
    return None


def write_agent_queue_snapshot(
    out_dir: Path,
    queue: Sequence[dict[str, Any]],
    *,
    generated_at: str,
    repo: str = DEFAULT_REPO,
    analysis: dict[str, Any] | None = None,
    repo_pulse: dict[str, Any] | None = None,
    workflow_health: Sequence[dict[str, Any]] | None = None,
) -> dict[str, str]:
    """Write machine-first queue.json, queue.md, and README.md for the orphan `agent-queue` branch."""
    out_dir.mkdir(parents=True, exist_ok=True)
    pulse = repo_pulse or {}
    an = analysis or {}
    wf_health = list(workflow_health or [])
    broken_wf = sum(1 for w in wf_health if w.get("broken"))

    payload = {
        "schema_version": 1,
        "generated_at": generated_at,
        "repo": repo,
        "branch": AGENT_QUEUE_BRANCH,
        "counts": {
            "total": len(queue),
            "P0": sum(1 for t in queue if t.get("priority") == "P0"),
            "P1": sum(1 for t in queue if t.get("priority") == "P1"),
            "P2": sum(1 for t in queue if t.get("priority") == "P2"),
        },
        "summary": {
            "open_prs": an.get("open_total"),
            "open_ready": an.get("open_ready"),
            "open_drafts": an.get("open_drafts"),
            "workflows_healthy": len(wf_health) - broken_wf,
            "workflows_total": len(wf_health),
            "norm_verify": pulse.get("norm_verify"),
            "defects": pulse.get("defects"),
        },
        "tasks": list(queue),
    }
    json_text = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    md_text = render_agent_queue_markdown(queue, generated_at=generated_at, repo=repo, offline=False)
    readme_text = (
        f"# `{repo}` — Agent Self-Evolution Queue (`{AGENT_QUEUE_BRANCH}`)\n\n"
        "本孤立数据分支仅供进仓 AI Agent 自动读取自进化任务池，不占用人类 `Issues` 版面、不污染 `main` 历史、不触发 CI。\n\n"
        "- 机器可读载荷：[`queue.json`](queue.json)\n"
        "- 可执行待办表：[`queue.md`](queue.md)\n"
        "- 终端秒读：`python scripts/rsi_self_evolution.py --agent-queue`（实时现算加 `--live`，离线本地债加 `--offline`）\n"
    )

    json_path = out_dir / "queue.json"
    md_path = out_dir / "queue.md"
    readme_path = out_dir / "README.md"
    json_path.write_text(json_text, encoding="utf-8", newline="\n")
    md_path.write_text(md_text, encoding="utf-8", newline="\n")
    readme_path.write_text(readme_text, encoding="utf-8", newline="\n")
    return {
        "queue_json": str(json_path),
        "queue_md": str(md_path),
        "readme": str(readme_path),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=DEFAULT_REPO, help="Target owner/repo")
    parser.add_argument("--repo-root", type=Path, default=ROOT, help="Local repository root for snapshot pulse")
    parser.add_argument("--max-prs", type=int, default=200, help="Max open PRs to inspect")
    parser.add_argument("--merged-pr-limit", type=int, default=25, help="Recent merged PRs to harvest evolution signals from")
    parser.add_argument("--promote-threshold", type=int, default=2, help="Distinct PRs required for PROMOTE_TO_INFRA_PR")
    parser.add_argument(
        "--agent-queue",
        action="store_true",
        help="Print the compact executable P0/P1/P2 Agent self-evolution queue (fast-reads agent-queue branch unless --live/--offline)",
    )
    parser.add_argument(
        "--live",
        action="store_true",
        help="With --agent-queue, bypass the cached agent-queue branch and recompute live via GitHub API",
    )
    parser.add_argument(
        "--offline",
        action="store_true",
        help="With --agent-queue, inspect local repository structural debt only without calling GitHub",
    )
    parser.add_argument(
        "--format",
        choices=("md", "json"),
        default="md",
        help="Output format for --agent-queue (default: md)",
    )
    parser.add_argument(
        "--publish-queue-dir",
        type=Path,
        default=None,
        help="Write queue.json, queue.md, and README.md for publishing to the orphan agent-queue branch",
    )
    parser.add_argument("--harvest-rsi", action="store_true", help="Print full Markdown [Agent Queue] report to stdout")
    parser.add_argument("--summary-md", type=Path, default=None, help="Write Markdown [Agent Queue] body to path")
    parser.add_argument("--json-out", type=Path, default=None, help="Write structured JSON analysis to path")
    parser.add_argument("--update-radar-issue", action="store_true", help="(Legacy) Upsert rolling issue")
    parser.add_argument(
        "--resolve-outdated-bot-threads",
        action="store_true",
        help="Resolve strictly outdated copilot-pull-request-reviewer threads on HEAD-approved double-green PRs",
    )
    parser.add_argument(
        "--enforce-stale-drafts",
        action="store_true",
        help="Warn unreserved drafts idle >=12h and close those idle >=24h (>=12h post-warning)",
    )
    parser.add_argument(
        "--reconcile-auto-merge",
        action="store_true",
        help="Enable GitHub native Auto-Merge (SQUASH) on clean HEAD-approved PRs and disable it when blocking labels are present",
    )
    parser.add_argument(
        "--apply",
        action="store_true",
        help="Actually execute GitHub mutations (default is read-only dry-run)",
    )
    args = parser.parse_args(argv)

    if args.agent_queue and args.offline:
        now_iso = dt.datetime.now(dt.timezone.utc).isoformat()
        repo_pulse = collect_repo_evolution_pulse(args.repo_root)
        queue = build_agent_evolution_queue(
            {"generated_at": now_iso},
            [],
            repo_pulse=repo_pulse,
            community={},
            workflow_health=[],
        )
        if args.format == "json":
            print(json.dumps({"generated_at": now_iso, "offline": True, "tasks": queue}, ensure_ascii=False, indent=2))
        else:
            print(render_agent_queue_markdown(queue, generated_at=now_iso, repo=args.repo, offline=True))
        return 0

    if args.agent_queue and not args.live:
        cached = fetch_cached_agent_queue(args.repo)
        if cached is not None:
            if args.format == "json":
                print(json.dumps(cached, ensure_ascii=False, indent=2))
            else:
                print(
                    render_agent_queue_markdown(
                        cached.get("tasks") or [],
                        generated_at=str(cached.get("generated_at") or ""),
                        repo=args.repo,
                        offline=False,
                    )
                )
            return 0

    open_prs = fetch_open_prs(args.repo, max_prs=args.max_prs)
    reconcile_only = (
        args.reconcile_auto_merge
        and not args.agent_queue
        and not args.publish_queue_dir
        and not args.update_radar_issue
        and not args.resolve_outdated_bot_threads
        and not args.enforce_stale_drafts
        and not args.harvest_rsi
        and args.summary_md is None
        and args.json_out is None
    )
    if reconcile_only:
        actions = apply_auto_merge_reconciliation(open_prs, apply=args.apply)
        print(json.dumps({"reconcile_auto_merge": actions}, ensure_ascii=False, indent=2))
        return 0

    merged_prs, ecosystem_raw = fetch_community_ecosystem(args.repo, merged_pr_limit=args.merged_pr_limit)
    workflow_health = fetch_workflow_health(args.repo)
    existing_radar = find_trusted_radar_issue(args.repo) if args.update_radar_issue else None
    if existing_radar:
        ecosystem_raw["radar_comments"] = [
            {
                "author": (c.get("author") or {}).get("login") or "",
                "createdAt": c.get("createdAt") or "",
                "body": c.get("body") or "",
            }
            for c in ((existing_radar.get("comments") or {}).get("nodes") or [])
        ]

    preserved_agenda = extract_preserved_agenda(existing_radar.get("body") if existing_radar else None)
    suggestions = harvest_micro_rsi_from_prs([*open_prs, *merged_prs])
    clusters = cluster_suggestions(suggestions, promote_threshold=args.promote_threshold)
    analysis = analyze_collaboration_friction(open_prs)
    repo_pulse = collect_repo_evolution_pulse(args.repo_root)
    community = analyze_community_ecosystem(ecosystem_raw)
    queue = build_agent_evolution_queue(
        analysis,
        clusters,
        repo_pulse=repo_pulse,
        community=community,
        workflow_health=workflow_health,
    )

    if args.agent_queue:
        if args.format == "json":
            print(json.dumps({"generated_at": analysis["generated_at"], "offline": False, "tasks": queue}, ensure_ascii=False, indent=2))
        else:
            print(render_agent_queue_markdown(queue, generated_at=analysis["generated_at"], repo=args.repo, offline=False))
        return 0

    if args.publish_queue_dir is not None:
        write_agent_queue_snapshot(
            args.publish_queue_dir,
            queue,
            generated_at=analysis["generated_at"],
            repo=args.repo,
            analysis=analysis,
            repo_pulse=repo_pulse,
            workflow_health=workflow_health,
        )

    markdown = render_radar_markdown(
        analysis,
        clusters,
        repo=args.repo,
        agenda_markdown=preserved_agenda,
        repo_pulse=repo_pulse,
        community=community,
        workflow_health=workflow_health,
        queue=queue,
    )

    remediation: dict[str, Any] = {}
    if args.resolve_outdated_bot_threads:
        remediation["bot_threads"] = apply_outdated_bot_thread_cleanup(analysis, apply=args.apply)
    if args.enforce_stale_drafts:
        remediation["stale_drafts"] = apply_stale_draft_lifecycle(args.repo, analysis, apply=args.apply)
    if args.reconcile_auto_merge:
        remediation["auto_merge"] = apply_auto_merge_reconciliation(open_prs, apply=args.apply)
    if args.update_radar_issue:
        remediation["radar_issue"] = upsert_radar_issue(
            args.repo, markdown, apply=args.apply, existing_issue=existing_radar
        )

    if args.summary_md is not None:
        args.summary_md.parent.mkdir(parents=True, exist_ok=True)
        args.summary_md.write_text(markdown, encoding="utf-8", newline="\n")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "analysis": analysis,
            "repo_pulse": repo_pulse,
            "community": community,
            "workflow_health": workflow_health,
            "agent_queue": queue,
            "clusters": clusters,
            "remediation": remediation,
        }
        args.json_out.write_text(
            json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    if args.harvest_rsi or (args.summary_md is None and args.json_out is None):
        print(markdown)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
