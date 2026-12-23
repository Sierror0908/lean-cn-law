"""Load and validate the unified corpus manifest (`corpus/manifest.json` + `corpus/manifest.d/*.json`).

Eliminates the central `corpus/manifest.json` and `scripts/build_skeleton.py` `MODULE_NAMES`
merge-conflict hotspots for parallel statute/regulation onboarding PRs:
  - New corpus entries live in isolated one-file shards under `corpus/manifest.d/<id>.json`.
  - Lean module names derive deterministically from `id` (snake_case -> PascalCase) unless
    explicitly overridden via an optional `"module_name"` field or legacy `MODULE_NAMES`.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
import json
from pathlib import Path
import re
import stat
from typing import Any

from law_departments import DEPARTMENT_NAMES

ROOT = Path(__file__).resolve().parent.parent


def _plain_mode(path: Path, label: str) -> int:
    info = path.lstat()
    reparse_point = getattr(info, "st_file_attributes", 0) & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0)
    if stat.S_ISLNK(info.st_mode) or reparse_point:
        raise ValueError(f"Links and reparse points are not allowed in corpus paths: {label}")
    return info.st_mode
MANIFEST_PATH = "corpus/manifest.json"
MANIFEST_SHARDS_DIR = "corpus/manifest.d"

CORPUS_ID_RE = re.compile(r"^[a-z0-9]+(?:_[a-z0-9]+)*$")
MODULE_NAME_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")

REQUIRED_SHARD_FIELDS: tuple[str, ...] = (
    "id",
    "local_file",
    "title_zh",
    "title_en",
    "norm_level",
    "enacted_date",
    "effective_date",
    "expected_start_article",
    "sha256",
)

VALID_NORM_LEVELS: frozenset[str] = frozenset(
    {
        "constitution",
        "nationalLaw",
        "adminRegulation",
        "supervisionRegulation",
        "judicialInterpretation",
        "departmentalRule",
        "localRegulation",
        "normativeDocument",
    }
)


def snake_to_pascal(corpus_id: str) -> str:
    """Convert a snake_case corpus ID into a deterministic Lean PascalCase module name."""
    if not isinstance(corpus_id, str) or not CORPUS_ID_RE.fullmatch(corpus_id):
        raise ValueError(
            f"Invalid corpus id {corpus_id!r}: expected lowercase ASCII snake_case (e.g. 'food_safety_law')"
        )
    name = "".join(part[:1].upper() + part[1:] for part in corpus_id.split("_") if part)
    if not MODULE_NAME_RE.fullmatch(name):
        raise ValueError(
            f"Cannot derive a valid Lean module name from corpus id {corpus_id!r} (got {name!r}); "
            "provide an explicit PascalCase 'module_name' field in the shard."
        )
    return name


def resolve_module_name(
    entry_or_id: str | Mapping[str, Any],
    legacy_map: Mapping[str, str] | None = None,
) -> str:
    """Resolve the Lean generated module name for a corpus entry or ID."""
    if isinstance(entry_or_id, Mapping):
        corpus_id = entry_or_id.get("id")
        if not isinstance(corpus_id, str) or not corpus_id:
            raise ValueError("Corpus entry is missing a non-empty string 'id'")
        explicit = entry_or_id.get("module_name")
        if explicit is not None:
            if not isinstance(explicit, str) or not MODULE_NAME_RE.fullmatch(explicit):
                raise ValueError(
                    f"{corpus_id}: invalid 'module_name' {explicit!r}; expected PascalCase identifier"
                )
            if legacy_map and corpus_id in legacy_map and legacy_map[corpus_id] != explicit:
                raise ValueError(
                    f"{corpus_id}: explicit module_name {explicit!r} conflicts with registered {legacy_map[corpus_id]!r}"
                )
            return explicit
        if legacy_map and corpus_id in legacy_map:
            return legacy_map[corpus_id]
        return snake_to_pascal(corpus_id)

    corpus_id = str(entry_or_id)
    if legacy_map and corpus_id in legacy_map:
        return legacy_map[corpus_id]
    return snake_to_pascal(corpus_id)


# These Lean modules have independent producers. Reserve even absent files:
# statute rendering first builds a flat map and only then relocates departments.
RESERVED_MODULES = frozenset({
    "AdminRegAudit", "AdminVersionRegression", "BoundaryWitnesses", "CorpusDigests",
    "CrossLevelCascadeAudit", "DatedReferenceData", "EditionHistory", "JudicialInterpAudit",
    "JudicialInterpAuthority", "NationalAudit310", "NormVerify", "SkeletonProofs", "ValidityEvents",
})


def build_module_name_map(
    editions: Iterable[Mapping[str, Any]],
    legacy_map: Mapping[str, str] | None = None,
) -> dict[str, str]:
    """Build a collision-checked `{corpus_id: ModuleName}` map for all editions."""
    resolved: dict[str, str] = {}
    owners = {name.casefold(): "reserved generated module" for name in RESERVED_MODULES}
    for entry in editions:
        corpus_id = entry["id"]
        mod = resolve_module_name(entry, legacy_map)
        prev = owners.get(mod.casefold())
        if prev is not None:
            path = Path("CnLaw/Generated") / (entry.get("department") or "") / f"{mod}.lean"
            raise ValueError(
                f"Lean generated module name collision: {prev!r} and {corpus_id!r} at {path.as_posix()}"
            )
        owners[mod.casefold()] = corpus_id
        resolved[corpus_id] = mod
    return resolved


def _validate_shard_entry(path: Path, raw: Any) -> tuple[str, dict[str, Any]]:
    label = path.as_posix()
    if not isinstance(raw, dict):
        raise ValueError(f"{label}: corpus manifest shard must be a JSON object")

    for field in REQUIRED_SHARD_FIELDS:
        if field not in raw:
            raise ValueError(f"{label}: missing required field {field!r}")

    corpus_id = raw["id"]
    if not isinstance(corpus_id, str) or not CORPUS_ID_RE.fullmatch(corpus_id):
        raise ValueError(
            f"{label}: invalid 'id' {corpus_id!r}; expected lowercase ASCII snake_case"
        )
    if path.stem != corpus_id:
        raise ValueError(
            f"{label}: shard filename stem {path.stem!r} must match entry 'id' {corpus_id!r}"
        )

    for str_field in ("local_file", "title_zh", "title_en", "enacted_date", "effective_date"):
        val = raw.get(str_field)
        if not isinstance(val, str) or not val.strip():
            raise ValueError(f"{label}: {str_field!r} must be a non-empty string")

    norm_level = raw["norm_level"]
    if not isinstance(norm_level, str) or norm_level not in VALID_NORM_LEVELS:
        raise ValueError(f"{label}: unsupported 'norm_level' {norm_level!r}")

    start_art = raw["expected_start_article"]
    if type(start_art) is not int or start_art < 0:
        raise ValueError(f"{label}: 'expected_start_article' must be a non-negative integer")

    sha = raw["sha256"]
    if not isinstance(sha, str) or not SHA256_RE.fullmatch(sha):
        raise ValueError(f"{label}: 'sha256' must be a 64-character lowercase hex digest")

    if "department" in raw and raw["department"] is not None:
        dept = raw["department"]
        if not isinstance(dept, str) or dept not in DEPARTMENT_NAMES:
            raise ValueError(f"{label}: unknown legal department {dept!r}")

    if "module_name" in raw and raw["module_name"] is not None:
        mod = raw["module_name"]
        if not isinstance(mod, str) or not MODULE_NAME_RE.fullmatch(mod):
            raise ValueError(f"{label}: invalid 'module_name' {mod!r}")
    else:
        # Fail fast if id cannot derive a valid Lean module identifier.
        snake_to_pascal(corpus_id)

    if "sharded" in raw and not isinstance(raw["sharded"], bool):
        raise ValueError(f"{label}: 'sharded' must be a boolean when provided")

    historical_of = raw.get("historical_edition_of")
    explicit_group = raw.get("group")
    if explicit_group is not None and explicit_group not in ("corpora", "historical_editions"):
        raise ValueError(
            f"{label}: 'group' must be 'corpora' or 'historical_editions', got {explicit_group!r}"
        )
    if historical_of is not None:
        if not isinstance(historical_of, str) or not historical_of.strip():
            raise ValueError(f"{label}: 'historical_edition_of' must be a non-empty string or null")
        if explicit_group == "corpora":
            raise ValueError(f"{label}: historical edition cannot set group='corpora'")
        group = "historical_editions"
    else:
        if explicit_group == "historical_editions":
            raise ValueError(f"{label}: group='historical_editions' requires 'historical_edition_of'")
        group = "corpora"

    entry = dict(raw)
    entry.pop("group", None)
    if group == "corpora":
        entry.pop("historical_edition_of", None)
    entry.setdefault("china_law_path", "")
    if not isinstance(entry["china_law_path"], str):
        raise ValueError(f"{label}: 'china_law_path' must be a string")
    return group, entry


def _unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate JSON key in registration or manifest payload")
    return result


def iter_manifest_shards(root: Path = ROOT) -> list[tuple[Path, str, dict[str, Any]]]:
    """Read and validate all one-file corpus manifest shards under `corpus/manifest.d/*.json`."""
    shards_dir = root / MANIFEST_SHARDS_DIR
    try:
        mode = _plain_mode(shards_dir, MANIFEST_SHARDS_DIR)
    except FileNotFoundError:
        return []
    if not stat.S_ISDIR(mode):
        raise ValueError(f"{MANIFEST_SHARDS_DIR}: expected a regular directory")

    entries: list[tuple[Path, str, dict[str, Any]]] = []
    for path in sorted(shards_dir.iterdir(), key=lambda p: p.name):
        rel = f"{MANIFEST_SHARDS_DIR}/{path.name}"
        entry_mode = _plain_mode(path, rel)
        if path.name == "README.md":
            if not stat.S_ISREG(entry_mode):
                raise ValueError(f"{rel}: expected a regular file")
            continue
        if not stat.S_ISREG(entry_mode):
            raise ValueError(f"{rel}: unexpected non-regular entry in {MANIFEST_SHARDS_DIR}/")
        if path.suffix != ".json":
            raise ValueError(
                f"{rel}: only '<corpus_id>.json' shards (and README.md) are allowed in {MANIFEST_SHARDS_DIR}/"
            )
        raw_bytes = path.read_bytes()
        if raw_bytes.startswith(b"\xef\xbb\xbf"):
            raise ValueError(f"{rel}: UTF-8 BOM is not permitted")
        try:
            payload = json.loads(raw_bytes.decode("utf-8"), object_pairs_hook=_unique_json_object)
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ValueError(f"{rel}: invalid JSON ({exc})") from exc
        group, entry = _validate_shard_entry(path, payload)
        entries.append((path, group, entry))
    return entries


def list_manifest_shard_ids(root: Path = ROOT) -> list[str]:
    """Return sorted corpus IDs declared in `corpus/manifest.d/*.json`."""
    return [entry["id"] for _, _, entry in iter_manifest_shards(root)]


def load_corpus_manifest(root: Path = ROOT) -> dict[str, Any]:
    """Load `corpus/manifest.json` merged deterministically with `corpus/manifest.d/*.json`."""
    manifest_path = root / MANIFEST_PATH
    base = json.loads(manifest_path.read_text(encoding="utf-8"), object_pairs_hook=_unique_json_object)
    if not isinstance(base, dict):
        raise ValueError(f"{MANIFEST_PATH}: expected a JSON object")

    for field in ("corpora", "historical_editions"):
        if not isinstance(base.get(field, []), list):
            raise ValueError(f"{MANIFEST_PATH}: {field} must be a list")
        for entry in base.get(field, []):
            if not isinstance(entry, dict) or not isinstance(entry.get("id"), str) or not entry["id"]:
                raise ValueError(f"{MANIFEST_PATH}: invalid or missing corpus id in {field}")
    corpora = list(base.get("corpora", []))
    historical = list(base.get("historical_editions", []))

    seen_ids: dict[str, str] = {}
    seen_files: dict[str, str] = {}
    for group_name, items in (("corpora", corpora), ("historical_editions", historical)):
        for entry in items:
            cid = entry["id"]
            if cid in seen_ids:
                raise ValueError(f"Duplicate corpus id {cid!r} in {MANIFEST_PATH} ({seen_ids[cid]} and {group_name})")
            seen_ids[cid] = f"{MANIFEST_PATH}:{group_name}"
            local_file = entry.get("local_file")
            if isinstance(local_file, str) and local_file:
                if local_file in seen_files:
                    raise ValueError(
                        f"Duplicate local_file {local_file!r} in {MANIFEST_PATH} ({seen_files[local_file]} and {cid})"
                    )
                seen_files[local_file] = cid

    for path, group, entry in iter_manifest_shards(root):
        cid = entry["id"]
        rel = path.relative_to(root).as_posix()
        if cid in seen_ids:
            raise ValueError(f"Duplicate corpus id {cid!r}: already declared in {seen_ids[cid]} and {rel}")
        seen_ids[cid] = rel
        local_file = entry["local_file"]
        if local_file in seen_files:
            raise ValueError(
                f"Duplicate local_file {local_file!r}: already declared by {seen_files[local_file]!r} and {rel}"
            )
        seen_files[local_file] = cid
        if group == "historical_editions":
            historical.append(entry)
        else:
            corpora.append(entry)

    merged = dict(base)
    merged["corpora"] = corpora
    if historical or "historical_editions" in base:
        merged["historical_editions"] = historical
    return merged
