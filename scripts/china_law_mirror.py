#!/usr/bin/env python3
"""Shared read-only helpers for pinned `lexifina/china-law` mirror snapshots.

Provides deterministic directory hashing, Git commit-history & trailer parsing,
README metadata extraction, and enactment-clause statutory basis extraction.
"""

from __future__ import annotations

import collections
from datetime import date
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from typing import Any

PINNED_COMMIT = "8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f"
ARTICLE_FILE_RE = re.compile(r"^第[0-9]+条(?:之[一二三四五六七八九十百零〇0-9]+)?\.md$")
ATTACHMENT_FILE_RE = re.compile(r"^附件[0-9]*\.md$")
ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
ISO_DATE_SEARCH_RE = re.compile(r"\d{4}-\d{2}-\d{2}")
CN_DATE_RE = re.compile(r"(\d{4})年(\d{1,2})月(\d{1,2})日")

_COMMIT_START_MARKER = "@@@CNLAW_COMMIT_START@@@"
_COMMIT_BODY_END_MARKER = "@@@CNLAW_COMMIT_BODY_END@@@"
_TRAILER_KEY_RE = re.compile(r"^([A-Za-z][A-Za-z0-9-]*):\s*(.*)$")

_README_EFFECTIVE_RE = re.compile(r"\(the last from (\d{4}-\d{2}-\d{2})\)")
_README_REPEAL_ZH_RE = re.compile(
    r"^已废止[：:]\s*(\d{4}-\d{2}-\d{2})(?:[，,]\s*由《([^《》]+)》废止(?:[（(]([^）)]+)[）)])?)?"
)
_README_REPEAL_EN_RE = re.compile(
    r"^Repealed (?:on|from) (\d{4}-\d{2}-\d{2})(?:\s+by\s+([^(;]+?)(?:\s*\(([^)]+)\))?)?(?:;|$)"
)
_README_REPEAL_LINE_RE = re.compile(r"^(?:已废止[。：:]|Repealed (?:on|from) )")

# Enactment clause pattern in Article 1 / opening paragraph of administrative regulations.
# Restricts extraction to clauses ending in 制定/制订本... or 规定如下/通知如下 so incidental
# 《...》 mentions (e.g., repeal clauses or annexes) are skipped.
_ENACTMENT_CLAUSE_RE = re.compile(
    r"(?:根据|依据|依照|按照|为(?:了)?(?:贯彻|实施|落实|执行|适应)?)"
    r"[^。\n]*?《[^《》\n]+》[^。\n]*?"
    r"(?:"
    r"特?制[定订](?:本|如下)?(?:条例|实施条例|办法|实施办法|规定|细则|实施细则|规则|制度|措施|暂行条例|暂行办法|暂行规定)"
    r"|(?:作如下规定|规定如下|通知如下|按照下列规定执行)"
    r")"
)
_BOOK_TITLE_RE = re.compile(r"《([^《》\n]+)》")
_IN_FORCE_TEXT_RE = re.compile(
    r"本(?:条例|办法|规定|细则|规则|实施条例|实施办法|实施细则|暂行条例|暂行办法|暂行规定)"
    r"自(\d{4})年(\d{1,2})月(\d{1,2})日起施行"
)


def strip_prc_prefix(title: str) -> str:
    """Remove whitespace and leading '中华人民共和国' prefix."""
    compact = re.sub(r"\s+", "", title)
    if compact.startswith("中华人民共和国"):
        compact = compact[len("中华人民共和国"):]
    return compact


def normalize_title_key(title: str) -> str:
    """Normalize whitespace, bracket punctuation, and PRC prefix for catalog matching."""
    compact = "".join(title.split())
    compact = (
        compact.replace("(", "（")
        .replace(")", "）")
        .replace("〈", "《")
        .replace("〉", "》")
        .replace("<", "《")
        .replace(">", "》")
        .replace("·", "")
    )
    if compact.startswith("中华人民共和国"):
        compact = compact[len("中华人民共和国"):]
    return compact


def encode_json_bytes(value: Any) -> bytes:
    """Encode a JSON object deterministically as UTF-8 bytes with trailing LF."""
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def _try_iso_date(raw: str) -> str:
    """Return validated ISO YYYY-MM-DD date if raw is or starts with one, else ''."""
    s = raw.strip()
    if ISO_DATE_RE.match(s):
        try:
            return date.fromisoformat(s).isoformat()
        except ValueError:
            return ""
    m = ISO_DATE_SEARCH_RE.search(s)
    if m:
        try:
            return date.fromisoformat(m.group(0)).isoformat()
        except ValueError:
            return ""
    return ""


def _parse_cn_date(year: str, month: str, day: str) -> str:
    try:
        return date(int(year), int(month), int(day)).isoformat()
    except ValueError:
        return ""


def unquote_git_path(raw: str) -> str:
    """Decode Git C-escaped quoted paths if core.quotepath was enabled."""
    p = raw.strip()
    if p.startswith('"') and p.endswith('"'):
        return (
            p[1:-1]
            .encode("latin1")
            .decode("unicode_escape")
            .encode("latin1")
            .decode("utf-8", errors="replace")
        )
    return p


def verify_pinned_mirror(
    mirror: Path,
    *,
    scopes: tuple[str, ...],
    commit: str = PINNED_COMMIT,
) -> None:
    """Verify mirror checkout is at the exact pinned commit with clean scoped paths."""
    head = subprocess.check_output(
        ["git", "-C", str(mirror), "rev-parse", "HEAD"],
        text=True,
        encoding="utf-8",
    ).strip()
    if head != commit:
        raise ValueError(f"Expected china-law commit {commit}, got {head}")
    status = subprocess.check_output(
        ["git", "-C", str(mirror), "-c", "core.quotepath=false", "status", "--porcelain", "--", *scopes],
        text=True,
        encoding="utf-8",
    ).strip()
    if status:
        raise ValueError(f"Mirror checkout has uncommitted modifications under {scopes}: {status[:200]}")


def batch_git_last_dates(
    mirror: Path,
    rel_paths: list[str],
    *,
    scopes: tuple[str, ...] = ("法律", "宪法", "决定"),
    commit: str | None = None,
) -> dict[str, str]:
    """Resolve last commit author date for mirror paths efficiently via single git log walk."""
    needed = set(rel_paths)
    dates: dict[str, str] = {}
    cmd = [
        "git", "-C", str(mirror), "-c", "core.quotepath=false", "log",
        "--format=@@@%ad", "--date=short", "--name-only",
    ]
    if commit:
        cmd.append(commit)
    cmd.extend(["--", *scopes])
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=True,
    )
    cur_date = ""
    scope_set = set(scopes)
    for line in proc.stdout.splitlines():
        if line.startswith("@@@"):
            cur_date = line[3:].strip()
            continue
        if not line.strip():
            continue
        p = unquote_git_path(line)
        if p in needed and p not in dates:
            dates[p] = cur_date
        parts = p.split("/")
        if len(parts) >= 2 and parts[0] in scope_set:
            dkey = f"{parts[0]}/{parts[1]}"
            if dkey in needed and dkey not in dates:
                dates[dkey] = cur_date
        if parts[0] in needed and parts[0] not in dates:
            dates[parts[0]] = cur_date
        if len(dates) == len(needed):
            break
    return dates


def parse_commit_trailers(message: str) -> dict[str, Any]:
    """Parse commit subject and structured Key: Value trailers from a china-law commit message."""
    lines = message.splitlines()
    subject = lines[0].strip() if lines else ""
    single: dict[str, str] = {}
    multi: dict[str, list[str]] = collections.defaultdict(list)
    multi_keys = {"Act-path", "Corrects", "Supersedes", "Files"}

    for raw in lines[1:]:
        line = raw.strip()
        if not line:
            continue
        m = _TRAILER_KEY_RE.match(line)
        if not m:
            continue
        k, v = m.group(1), m.group(2).strip()
        if k in multi_keys:
            multi[k].append(v)
        elif k not in single:
            single[k] = v

    promulgated_raw = single.get("Promulgated", "")
    in_force_raw = single.get("In-force", "")
    adopted_raw = single.get("Adopted", "")

    return {
        "subject": subject,
        "kind": single.get("Kind", ""),
        "issuer": single.get("Issuer", ""),
        "doc_no": single.get("Doc-No", ""),
        "promulgated": _try_iso_date(promulgated_raw),
        "promulgated_raw": promulgated_raw,
        "in_force": _try_iso_date(in_force_raw),
        "in_force_raw": in_force_raw,
        "adopted": _try_iso_date(adopted_raw),
        "in_force_evidence": single.get("In-force-evidence", ""),
        "status": single.get("Status", ""),
        "headnote": single.get("Headnote", ""),
        "repealed_by": single.get("Repealed-By", ""),
        "repealed_by_path": single.get("Repealed-By-Path", ""),
        "source": single.get("Source", ""),
        "mirror": single.get("Mirror", ""),
        "verified_against": single.get("Verified-against", ""),
        "note": single.get("Note", ""),
        "reason": single.get("Reason", ""),
        "flk_id": single.get("Flk-Id", ""),
        "act_paths": multi.get("Act-path", []),
        "corrects": multi.get("Corrects", []),
        "supersedes": multi.get("Supersedes", []),
    }


def batch_git_directory_history(
    mirror: Path,
    scope: str = "行政法规",
    *,
    commit: str = PINNED_COMMIT,
) -> dict[str, list[dict[str, Any]]]:
    """Walk Git history once for `scope` and return chronological (oldest -> newest) commits per directory.

    Keys are relative directory paths like ``行政法规/<dir_name>``.
    """
    shallow = subprocess.check_output(
        ["git", "-C", str(mirror), "rev-parse", "--is-shallow-repository"],
        text=True,
    ).strip()
    if shallow != "false":
        raise ValueError(
            "Directory history requires a full mirror. For a shallow clone, "
            "run `git fetch --unshallow` in the mirror or use a full clone."
        )

    fmt = f"{_COMMIT_START_MARKER}%n%H%x1f%ad%x1f%an%n%B%n{_COMMIT_BODY_END_MARKER}"
    proc = subprocess.run(
        [
            "git", "-C", str(mirror), "-c", "core.quotepath=false", "log",
            f"--format={fmt}", "--date=short", "--name-only",
            commit, "--", scope,
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=True,
    )

    by_dir_rev: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    blocks = proc.stdout.split(_COMMIT_START_MARKER)
    prefix = f"{scope}/"

    for block in blocks[1:]:
        body_part, sep, files_part = block.partition(_COMMIT_BODY_END_MARKER)
        if not sep:
            continue
        body_lines = body_part.lstrip("\r\n").splitlines()
        if not body_lines:
            continue
        header_parts = body_lines[0].split("\x1f")
        if len(header_parts) < 3:
            continue
        sha, author_date, author = header_parts[0].strip(), header_parts[1].strip(), header_parts[2].strip()
        message = "\n".join(body_lines[1:]).strip()
        trailers = parse_commit_trailers(message)

        touched_by_dir: dict[str, list[str]] = collections.defaultdict(list)
        for raw_file in files_part.splitlines():
            if not raw_file.strip():
                continue
            rel = unquote_git_path(raw_file)
            if not rel.startswith(prefix):
                continue
            parts = rel.split("/")
            if len(parts) < 3:
                continue
            dpath = f"{parts[0]}/{parts[1]}"
            touched_by_dir[dpath].append("/".join(parts[2:]))

        for dpath, rel_files in touched_by_dir.items():
            non_meta = [f for f in rel_files if f not in {"README.md", "目录.md"}]
            by_dir_rev[dpath].append({
                "commit": sha,
                "author_date": author_date,
                "author": author,
                "subject": trailers["subject"],
                "trailers": trailers,
                "touched_body": bool(non_meta),
                "touched_readme_only": (not non_meta) and ("README.md" in rel_files),
            })

    # Reverse each list so versions are strictly chronological: oldest -> newest.
    return {dpath: list(reversed(commits)) for dpath, commits in sorted(by_dir_rev.items())}


def parse_readme_metadata(readme_text: str) -> dict[str, Any]:
    """Extract structured heading, effective date, repeal notice, and correction count from README.md."""
    title = ""
    readme_effective = ""
    repealed = False
    repealed_on = ""
    repealed_by = ""
    repealed_by_path = ""
    in_corrections = False
    correction_count = 0

    for raw in readme_text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("# ") and not title:
            title = line[2:].strip()
            continue
        if line.startswith("## "):
            in_corrections = ("更正" in line) or ("correction" in line.lower())
            continue
        if in_corrections:
            if line.startswith("- "):
                correction_count += 1
            elif line.startswith("|") and not line.startswith("| ---") and not line.startswith("| 日期"):
                correction_count += 1
            continue

        eff_m = _README_EFFECTIVE_RE.search(line)
        if eff_m and not readme_effective:
            readme_effective = eff_m.group(1)

        if _README_REPEAL_LINE_RE.match(line):
            repealed = True
            zh_m = _README_REPEAL_ZH_RE.match(line)
            if zh_m:
                if not repealed_on:
                    repealed_on = zh_m.group(1)
                if zh_m.group(2) and not repealed_by:
                    repealed_by = zh_m.group(2).strip()
                if zh_m.group(3) and not repealed_by_path:
                    repealed_by_path = zh_m.group(3).strip()
            en_m = _README_REPEAL_EN_RE.match(line)
            if en_m:
                if not repealed_on:
                    repealed_on = en_m.group(1)
                if en_m.group(2) and not repealed_by:
                    repealed_by = en_m.group(2).strip()
                if en_m.group(3) and not repealed_by_path:
                    repealed_by_path = en_m.group(3).strip()

    return {
        "title": title,
        "readme_effective": readme_effective,
        "repealed": repealed,
        "repealed_on": repealed_on,
        "repealed_by": repealed_by,
        "repealed_by_path": repealed_by_path,
        "correction_count": correction_count,
    }


def extract_statutory_basis(text: str, *, self_title: str = "") -> list[dict[str, str]]:
    """Extract explicit upper-law citations from the enactment clause in Article 1 / opening text.

    Only book titles 《...》 inside an enactment clause ending with `制定本(条例|办法|规定|细则|...)`
    are extracted, avoiding false positives from incidental law mentions. Self-references matching
    `self_title` are excluded.
    """
    if not text:
        return []
    self_key = normalize_title_key(self_title) if self_title else ""
    results: list[dict[str, str]] = []
    seen_keys: set[str] = set()

    for clause_match in _ENACTMENT_CLAUSE_RE.finditer(text):
        clause = " ".join(clause_match.group(0).split())
        for title_match in _BOOK_TITLE_RE.finditer(clause):
            raw_title = title_match.group(1).strip()
            if not raw_title:
                continue
            norm_key = normalize_title_key(raw_title)
            if self_key and norm_key == self_key:
                continue
            if norm_key in seen_keys:
                continue
            seen_keys.add(norm_key)
            results.append({
                "title": raw_title,
                "short_title": strip_prc_prefix(raw_title),
                "clause": clause,
            })
    return results


def _strip_info_header(text: str) -> str:
    marker = "<!-- INFO END -->"
    idx = text.find(marker)
    return text[idx + len(marker):].strip() if idx != -1 else text.strip()


def read_directory_snapshot(root: Path, directory: Path, files: list[Path]) -> dict[str, Any]:
    """Read a regulation directory deterministically and compute body/tree SHA-256 and structural metadata."""
    readme_path = directory / "README.md"
    toc_path = directory / "目录.md"
    preface_path = directory / "序言.md"
    full_text_path = directory / "全文.md"

    body_entries: list[list[str]] = []
    tree_entries: list[list[str]] = []
    article_files: list[Path] = []
    attachments: list[str] = []
    readme_meta: dict[str, Any] = {
        "title": "",
        "readme_effective": "",
        "repealed": False,
        "repealed_on": "",
        "repealed_by": "",
        "repealed_by_path": "",
        "correction_count": 0,
    }
    has_readme = False
    has_toc = False
    has_preface = False
    has_full_text = False
    opening_parts: list[str] = []
    preface_date = ""
    text_in_force_date = ""

    sorted_files = sorted(files, key=lambda p: p.relative_to(directory).as_posix())
    for path in sorted_files:
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"missing regular mirror input: {path.relative_to(root).as_posix()}")
        rel_name = path.relative_to(directory).as_posix()
        raw_bytes = path.read_bytes()
        digest = sha256(raw_bytes).hexdigest()
        tree_entries.append([rel_name, digest])

        if path == readme_path:
            has_readme = True
            readme_meta = parse_readme_metadata(raw_bytes.decode("utf-8"))
            continue
        if path == toc_path:
            has_toc = True
            continue

        body_entries.append([rel_name, digest])
        if ARTICLE_FILE_RE.match(path.name):
            article_files.append(path)
        elif ATTACHMENT_FILE_RE.match(path.name):
            attachments.append(rel_name)
        elif path == preface_path:
            has_preface = True
            preface_txt = _strip_info_header(raw_bytes.decode("utf-8"))
            opening_parts.append(preface_txt[:1500])
            dates = CN_DATE_RE.findall(preface_txt)
            if dates:
                y, m, d = dates[-1]
                preface_date = _parse_cn_date(y, m, d)
        elif path == full_text_path:
            has_full_text = True
            full_txt = _strip_info_header(raw_bytes.decode("utf-8"))
            opening_parts.append(full_txt[:2000])
            in_force_m = _IN_FORCE_TEXT_RE.search(full_txt[-1500:])
            if in_force_m:
                text_in_force_date = _parse_cn_date(*in_force_m.groups())

    # Capture Article 1 (for statutory basis) and final article (for commencement fallback)
    if article_files:
        first_art = min(article_files, key=lambda p: p.name)
        last_art = max(article_files, key=lambda p: p.name)
        first_txt = _strip_info_header(first_art.read_text(encoding="utf-8"))
        opening_parts.insert(0, first_txt[:2000])
        if not text_in_force_date:
            last_txt = _strip_info_header(last_art.read_text(encoding="utf-8"))
            in_force_m = _IN_FORCE_TEXT_RE.search(last_txt)
            if in_force_m:
                text_in_force_date = _parse_cn_date(*in_force_m.groups())

    body_sha256 = sha256(encode_json_bytes(body_entries)).hexdigest() if body_entries else None
    tree_sha256 = sha256(encode_json_bytes(tree_entries)).hexdigest() if tree_entries else None

    repealed = bool(readme_meta["repealed"])
    if body_entries:
        mirror_state = "repealed_text" if repealed else "text"
    elif repealed:
        mirror_state = "repeal_notice"
    else:
        mirror_state = "no_text"

    return {
        "path": directory.relative_to(root).as_posix(),
        "dir_name": directory.name,
        "has_readme": has_readme,
        "has_toc": has_toc,
        "has_preface": has_preface,
        "has_full_text": has_full_text,
        "article_count": len(article_files),
        "body_files_count": len(body_entries),
        "attachments": sorted(attachments),
        "body_sha256": body_sha256,
        "tree_sha256": tree_sha256,
        "mirror_state": mirror_state,
        "readme_meta": readme_meta,
        "opening_text": "\n".join(p for p in opening_parts if p),
        "preface_date": preface_date,
        "text_in_force_date": text_in_force_date,
    }
