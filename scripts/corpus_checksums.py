"""Verify manifest SHA-256 pins against the complete bytes of local corpus files."""

import hashlib
import json
import os
import re
import stat
from pathlib import Path, PurePosixPath

from parsers import is_china_law_article_filename


def article_directory_digest(member_digests: dict[str, str]) -> str:
    """Hash the compact, sorted UTF-8 JSON object of relative paths and SHA-256 pins."""
    payload = json.dumps(member_digests, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _require_digest(relative_path: str, expected: str, actual: str) -> None:
    if actual != expected:
        raise ValueError(f"Checksum mismatch for {relative_path}: expected {expected}, got {actual}")


# `pathlib.PurePath.is_reserved()` was removed in Python 3.15. Its documented replacement,
# `os.path.isreserved()`, is only available on Windows (`ntpath`) from Python 3.13, so it is absent
# on the POSIX CI even after an interpreter upgrade. The sibling conditions in `_relative_path`
# already reject empty segments, traversal, trailing dots and spaces, and every reserved character,
# so the only part of the standard-library check left to reproduce is its DOS device name set.
_RESERVED_DOS_NAMES = frozenset(
    {"CON", "PRN", "AUX", "NUL", "CONIN$", "CONOUT$"}
    | {f"COM{suffix}" for suffix in "123456789\xb9\xb2\xb3"}
    | {f"LPT{suffix}" for suffix in "123456789\xb9\xb2\xb3"}
)


def _is_reserved_device_name(name: str) -> bool:
    """Mirror Python 3.12's `pathlib` reserved-name check for one separator-free segment."""
    return name.partition(".")[0].rstrip(" ").upper() in _RESERVED_DOS_NAMES


def _relative_path(value: object, field: str) -> PurePosixPath:
    if not isinstance(value, str) or any(
        part in ("", ".", "..")
        or part.endswith((".", " "))
        or re.search(r'[<>:"\\|?*\x00-\x1f]', part)
        or _is_reserved_device_name(part)
        for part in value.split("/")
    ):
        raise ValueError(f"{field}: invalid relative path {value!r}")
    return PurePosixPath(value)


def _plain_mode(path: Path, label: str) -> int:
    info = path.lstat()
    reparse_point = getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    if stat.S_ISLNK(info.st_mode) or reparse_point:
        raise ValueError(f"Links and reparse points are not allowed in corpus paths: {label}")
    return info.st_mode


def _scan_directory(directory: Path, root: Path) -> dict[str, Path]:
    members: dict[str, Path] = {}
    dir_rel = directory.relative_to(root).as_posix()
    pending: list[tuple[str, str]] = [(os.fspath(directory), "")]
    while pending:
        cur_dir, rel_dir = pending.pop()
        with os.scandir(cur_dir) as it:
            entries = sorted(it, key=lambda e: e.name)
        for entry in entries:
            rel_path = f"{rel_dir}/{entry.name}" if rel_dir else entry.name
            label = f"{dir_rel}/{rel_path}" if dir_rel != "." else rel_path
            member = Path(entry.path)
            mode = _plain_mode(member, label)
            if stat.S_ISDIR(mode):
                pending.append((entry.path, rel_path))
            elif stat.S_ISREG(mode):
                members[rel_path] = member
            else:
                raise ValueError(f"Unsupported corpus file type: {label}")
    return members


def inspect_corpus_paths(root: Path, entry: dict) -> tuple[Path, dict[str, Path]]:
    """Validate an entry and enumerate its regular members without following links."""
    relative = _relative_path(entry["local_file"], "local_file")
    is_directory = entry.get("format") == "per_article_dir"
    expected_type = "directory" if is_directory else "file"
    path = root
    try:
        if not stat.S_ISDIR(_plain_mode(root, ".")):
            raise NotADirectoryError(root)
        for index, part in enumerate(relative.parts):
            path = path / part
            mode = _plain_mode(path, path.relative_to(root).as_posix())
            expected_directory = is_directory or index < len(relative.parts) - 1
            if not (stat.S_ISDIR(mode) if expected_directory else stat.S_ISREG(mode)):
                raise NotADirectoryError(path)
    except (FileNotFoundError, NotADirectoryError) as error:
        raise ValueError(f"Missing corpus {expected_type}: {relative}") from error
    return path, _scan_directory(path, root) if is_directory else {}


def read_verified_corpus(root: Path, entry: dict) -> dict[str, bytes]:
    """Verify every pinned file and return only the source bytes used by the parser."""
    relative_path = entry["local_file"]
    path, members = inspect_corpus_paths(root, entry)
    expected = entry.get("sha256", "")
    if entry.get("format") != "per_article_dir":
        data = path.read_bytes()
        _require_digest(relative_path, expected, hashlib.sha256(data).hexdigest())
        return {relative_path: data}

    pins = entry.get("files_sha256")
    if not isinstance(pins, dict) or not pins:
        raise ValueError(f"{relative_path}: per_article_dir requires a nonempty files_sha256 map")
    for name, digest in pins.items():
        _relative_path(name, f"{relative_path}/files_sha256")
        if not isinstance(digest, str) or re.fullmatch(r"[0-9a-f]{64}", digest) is None:
            raise ValueError(f"{relative_path}/{name}: expected a lowercase SHA-256 digest")

    missing = pins.keys() - members.keys()
    added = members.keys() - pins.keys()
    if missing or added:
        issues = [f"Missing corpus file: {relative_path}/{name}" for name in sorted(missing)]
        issues += [f"Unexpected corpus file: {relative_path}/{name}" for name in sorted(added)]
        raise ValueError("\n".join(issues))

    article_names = {name for name in members if is_china_law_article_filename(name)}
    if not article_names:
        raise ValueError(f"No article Markdown files in corpus directory: {relative_path}")
    verified = {}
    rel_prefix = f"{relative_path}/" if relative_path != "." else ""
    for name in sorted(members):
        member = members[name]
        source = f"{rel_prefix}{name}"
        data = member.read_bytes()
        _require_digest(source, pins[name], hashlib.sha256(data).hexdigest())
        if name in article_names:
            verified[source] = data
    _require_digest(relative_path, expected, article_directory_digest(pins))
    return verified
