"""Required incremental architecture check; semantic agreement is a separate advisory."""
import argparse
from collections import Counter
from datetime import date, datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TRANSITION_MANIFEST = Path(__file__).resolve().with_name("semantics_conformance_transition.json")
NORMVERIFY_TRANSITION_MANIFEST = Path(__file__).resolve().with_name("normverify_transition.json")
ANTI_BYPASS_TRANSITION_MANIFEST = Path(__file__).resolve().with_name("anti_bypass_transition.json")
ANTI_BYPASS_GUARDED_INFRA = (
    "CnLaw/Kernel/",
    "CnLawNormVerify/",
    "scripts/verification/",
    "scripts/check_semantics_conformance.py",
    "scripts/verify",
    ".github/workflows/",
    ".agents/skills/",
)
sys.path.insert(0, str(ROOT / "scripts"))

from verify import strip_lean_comments_and_strings  # noqa: E402

ARCHITECTURE_TAGS: frozenset[str] = frozenset({
    "legal_source",
    "legal_model",
    "legal_organization",
    "legal_organization_use",
    "legal_organization_distinction",
    "legal_action",
    "legal_non_action",
    "legal_validity_event",
    "legal_edition_family",
    "edition_selection",
    "legal_provision_change",
    "norm_projection",
    "norm_verify_defer",
    "legal_auxiliary",
    "legal_versioned_model",
    "legal_versioned_mapping",
})
IMPORT_MODULE_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
    r"((?:«[^»\n]+»|[A-Za-z_][A-Za-z0-9_]*)(?:\.(?:«[^»\n]+»|[A-Za-z0-9_]+))*)",
    re.MULTILINE,
)
ATTR_BLOCK_START_RE = re.compile(r"(?:@|\battribute\s+)\[")
IDENT_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
THEOREM_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|meta|scoped|local)\s+)*"
    r"(?:theorem|lemma)\b",
    re.MULTILINE,
)
_LEAN_METADATA_BUILT: bool = False


def complete_source_articles(source: dict, root: Path | None = None):
    """Read independently pinned source articles; no model quotation as authority."""
    from norm_verify_registrations import complete_source_articles as _complete_source_articles
    return _complete_source_articles(source, root=ROOT if root is None else root)


def complete_source_rows(source: dict, root: Path | None = None) -> list[str]:
    """Lean source anchors for the independent structural check."""
    from parsers import lean_article_id, child_paths, ITEM_RE, parse_cn_numeral
    articles = complete_source_articles(source, root=root)
    q = lambda x: json.dumps(x, ensure_ascii=False)
    result = []
    for article in articles:
        article_id = lean_article_id(article.article_no)
        paragraphs = "[" + ", ".join(q(str(p.para_no)) for p in article.paragraphs) + "]"
        children = json.dumps(child_paths(article))
        def add(path: str, quote: str) -> None:
            if quote.strip():
                result.append(f"⟨⟨⟨.registered {q(source['law'])}, {q(source['edition'])}, "
                              f"{article_id}, {q(path)}⟩, {q(quote)}⟩, {paragraphs}, {children}⟩")
        add("0", article.full_text)
        for para in article.paragraphs:
            add(str(para.para_no), "\n".join([para.text, *para.items]))
            for item in para.items:
                label = ITEM_RE.match(item)
                if label:
                    n = parse_cn_numeral(label.group(1) or label.group(2))
                    add(f"{para.para_no}.{n}", item)
    return result


def render_chunked_complete_sources(
    complete_rows: list[str],
    *,
    chunk_size: int = 32,
) -> tuple[str, str]:
    """Emit bounded top-level `private def` chunks so Lean's LCNF codegen stays O(1) depth."""
    if not complete_rows:
        return "", "[]"
    defs: list[str] = []
    names: list[str] = []
    for idx in range(0, len(complete_rows), chunk_size):
        name = f"_completeChunk_{idx // chunk_size}"
        names.append(name)
        body = ",\n".join(complete_rows[idx:idx + chunk_size])
        defs.append(
            f"private def {name} : List NormSemanticsPilot.CompleteSourceEvidence := [\n{body}]\n"
        )
    defs.append(
        "private def _allCompleteSources : List NormSemanticsPilot.CompleteSourceEvidence := "
        f"List.flatten [{', '.join(names)}]\n"
    )
    return "\n".join(defs) + "\n", "_allCompleteSources"


def structural_snapshot_driver_inputs(
    relevant_laws: set[str] | None = None,
    *,
    registrations: dict | None = None,
    root: Path | None = None,
) -> tuple[list[str], str, str, str]:
    """Return `(imports, structures_expr, prelude_defs, complete_sources_arg)` for `Audit.lean`."""
    from norm_verify_registrations import load_registrations
    active_root = ROOT if root is None else root
    reg_data = (
        load_registrations(active_root / "scripts/norm_verify_registrations.json", root=active_root)
        if registrations is None
        else registrations
    )
    records = reg_data["sources"]
    if relevant_laws is not None:
        records = [s for s in records if s["law"] in relevant_laws]
    imports, values, complete = set(), [], []
    for source in records:
        statute, fingerprint = source["statute"], source["fingerprint"]
        for decl in (statute, fingerprint):
            if not all(part.isidentifier() for part in decl.split(".")):
                raise ValueError(f"Invalid structural source declaration: {decl}")
            imports.add(decl.rsplit(".", 1)[0])
        quote = lambda key: json.dumps(source[key], ensure_ascii=False)
        values.append(f"⟨⟨{quote('law')}, {quote('edition')}⟩, {statute}, "
                      f"{quote('effective')}, {fingerprint}, {quote('sha256')}⟩")
        complete.extend(complete_source_rows(source, root=active_root))
    prelude, complete_ref = render_chunked_complete_sources(complete)
    return sorted(imports), "[" + ", ".join(values) + "]", prelude, complete_ref


def structural_snapshot_inputs(
    relevant_laws: set[str] | None = None,
    *,
    registrations: dict | None = None,
    root: Path | None = None,
) -> tuple[list[str], str, str]:
    """Reuse independently reviewed snapshot metadata; import skeletons only.

    When `relevant_laws` is a set of registered `law_id`s, only those statutes'
    skeleton imports, `SourceStructure` records, and `complete_text` evidence rows
    are inlined into `Audit.lean`. `None` loads all registered sources fail-closed.
    """
    from norm_verify_registrations import load_registrations
    active_root = ROOT if root is None else root
    reg_data = (
        load_registrations(active_root / "scripts/norm_verify_registrations.json", root=active_root)
        if registrations is None
        else registrations
    )
    records = reg_data["sources"]
    if relevant_laws is not None:
        records = [s for s in records if s["law"] in relevant_laws]
    imports, values, complete = set(), [], []
    for source in records:
        statute, fingerprint = source["statute"], source["fingerprint"]
        for decl in (statute, fingerprint):
            if not all(part.isidentifier() for part in decl.split(".")):
                raise ValueError(f"Invalid structural source declaration: {decl}")
            imports.add(decl.rsplit(".", 1)[0])
        quote = lambda key: json.dumps(source[key], ensure_ascii=False)
        values.append(f"⟨⟨{quote('law')}, {quote('edition')}⟩, {statute}, "
                      f"{quote('effective')}, {fingerprint}, {quote('sha256')}⟩")
        complete.extend(complete_source_rows(source, root=active_root))
    # Bound elaboration depth without changing the Lean proof budget.
    chunks = ["[" + ",\n".join(complete[i:i+64]) + "]" for i in range(0,len(complete),64)]
    rendered_complete = "(List.flatten [" + ",\n".join(chunks) + "])"
    return sorted(imports), "[" + ", ".join(values) + "]", rendered_complete


def inventory_module_batches(modules: list[str], max_batch_size: int = 120) -> list[list[str]]:
    """Group `--inventory` modules by top-level department in bounded chunks."""
    by_group: dict[str, list[str]] = {}
    for mod in sorted(modules):
        parts = mod.split(".")
        key = parts[2] if len(parts) > 2 and parts[:2] == ["CnLaw", "Semantics"] else "Other"
        by_group.setdefault(key, []).append(mod)
    batches: list[list[str]] = []
    for key in sorted(by_group):
        group_mods = by_group[key]
        for idx in range(0, len(group_mods), max_batch_size):
            batches.append(group_mods[idx:idx + max_batch_size])
    return batches


def registered_law_catalog_inputs(root: Path = ROOT) -> str:
    """Render registered `(law_id, title_zh)` pairs from corpus manifest and national index."""
    pairs: list[tuple[str, str]] = []
    seen: set[tuple[str, str]] = set()

    def unique_fields(fields):
        obj = dict(fields)
        if len(obj) != len(fields):
            raise ValueError("duplicate JSON field")
        return obj

    def add_source(filename: str, id_key: str, primary: str, *optional: str) -> None:
        try:
            data = json.loads((root / filename).read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
        except (OSError, ValueError) as exc:
            raise ValueError(f"{filename}: cannot load registered law catalog: {exc}") from exc
        if not isinstance(data, dict):
            raise ValueError(f"{filename}: expected a JSON object")
        for bucket in (primary, *optional):
            entries = data.get(bucket, [])
            if not isinstance(entries, list):
                raise ValueError(f"{filename}: {bucket} must be a list")
            if bucket == primary and not entries:
                raise ValueError(f"{filename}: missing or empty {bucket}")
            for index, entry in enumerate(entries):
                location = f"{filename}: {bucket}[{index}]"
                if not isinstance(entry, dict):
                    raise ValueError(f"{location} must be an object")
                for key in (id_key, "title_zh"):
                    value = entry.get(key)
                    if not isinstance(value, str) or not value.strip():
                        raise ValueError(f"{location}.{key} must be a non-empty string")
                row = (entry[id_key].strip(), entry["title_zh"].strip())
                if row not in seen:
                    seen.add(row)
                    pairs.append(row)

    add_source("corpus/manifest.json", "id", "corpora", "historical_editions")
    from corpus_manifest import iter_manifest_shards

    for _, _, entry in iter_manifest_shards(root):
        row = (entry["id"].strip(), entry["title_zh"].strip())
        if row not in seen:
            seen.add(row)
            pairs.append(row)
    add_source("reports/national_300_skeleton_index.json", "law_id", "statutes")
    q = lambda x: json.dumps(x, ensure_ascii=False)
    rendered = [f"({q(lid)}, {q(title)})" for lid, title in pairs]
    chunks = ["[" + ",\n".join(rendered[i:i + 64]) + "]" for i in range(0, len(rendered), 64)]
    return "(List.flatten [" + ",\n".join(chunks) + "])"


def _is_positive_int(value) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def load_transition_config(manifest_path: Path = TRANSITION_MANIFEST) -> dict | None:
    """Load and validate the bounded pre-#1864 transition manifest; None restores full strictness."""
    if not manifest_path.is_file():
        return None
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Transition manifest must be a JSON object: {manifest_path}")
    expires_raw = data.get("expires_on")
    if not isinstance(expires_raw, str):
        raise ValueError(f"Transition manifest missing string expires_on: {manifest_path}")
    date.fromisoformat(expires_raw)
    grandfathered = data.get("grandfathered_prs", [])
    excluded = data.get("excluded_negative_controls", [])
    if not isinstance(grandfathered, list) or not all(_is_positive_int(n) for n in grandfathered):
        raise ValueError(f"Transition manifest grandfathered_prs must be positive ints: {manifest_path}")
    if not isinstance(excluded, list) or not all(_is_positive_int(n) for n in excluded):
        raise ValueError(f"Transition manifest excluded_negative_controls must be positive ints: {manifest_path}")
    overlap = sorted(set(grandfathered) & set(excluded))
    if overlap:
        raise ValueError(f"Transition manifest lists excluded negative controls as grandfathered: {overlap}")
    return {
        "expires_on": expires_raw,
        "grandfathered_prs": frozenset(grandfathered),
        "excluded_negative_controls": frozenset(excluded),
    }


def detect_pr_number(explicit_pr: int | None = None, environ: dict[str, str] | None = None) -> int | None:
    """Resolve the current PR number from CLI override or GitHub Actions pull_request payload."""
    if explicit_pr is not None:
        if not _is_positive_int(explicit_pr):
            raise ValueError(f"--pr-number must be a positive integer, got {explicit_pr!r}")
        return explicit_pr
    env = os.environ if environ is None else environ
    if env.get("GITHUB_EVENT_NAME") not in {"pull_request", "pull_request_target"}:
        return None
    event_path = env.get("GITHUB_EVENT_PATH")
    if not event_path:
        return None
    path = Path(event_path)
    if not path.is_file():
        return None
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    pr = payload.get("pull_request") if isinstance(payload, dict) else None
    number = pr.get("number") if isinstance(pr, dict) else None
    return number if _is_positive_int(number) else None


def is_grandfathered_pr(
    pr_number: int | None,
    *,
    today: date | None = None,
    manifest_path: Path = TRANSITION_MANIFEST,
) -> tuple[bool, str | None]:
    """Return (True, expires_on) only for an explicitly listed pre-#1864 PR within the active window."""
    if pr_number is None:
        return (False, None)
    config = load_transition_config(manifest_path)
    if config is None:
        return (False, None)
    current_day = datetime.now(timezone.utc).date() if today is None else today
    expires = date.fromisoformat(config["expires_on"])
    if current_day > expires:
        return (False, None)
    if pr_number in config["excluded_negative_controls"]:
        return (False, None)
    if pr_number in config["grandfathered_prs"]:
        return (True, config["expires_on"])
    return (False, None)


def new_gate_transition(pr_number: int | None, paths: set[str], *,
                        today: date | None = None,
                        manifest_path: Path = NORMVERIFY_TRANSITION_MANIFEST) -> tuple[bool, str | None]:
    """Only frozen topical PR scopes receive #2074-specific transition relief."""
    active, expires = is_grandfathered_pr(pr_number, today=today, manifest_path=manifest_path)
    if not active:
        return False, None
    config = json.loads(manifest_path.read_text(encoding="utf-8"))
    allowed = config.get("semantics_paths", {}).get(str(pr_number), [])
    semantics = {p for p in paths if p.startswith("CnLaw/Semantics/") and p.endswith(".lean")}
    infrastructure = ("CnLaw/Kernel/", "CnLawNormVerify/", "scripts/",
                      ".github/workflows/", ".agents/skills/")
    if (not isinstance(allowed, list) or not all(isinstance(p, str) for p in allowed)
            or not semantics or not semantics <= set(allowed)
            or any(p.startswith(infrastructure) for p in paths)):
        return False, None
    return True, expires


def new_gate_transition_for_base(base: str, pr_number: int | None) -> tuple[bool, str | None]:
    # No Git diff or scope probe is needed for an unlisted PR or expired window.
    # This also prevents an unrelated CI run's PR environment from activating
    # transition-specific probes in the existing architecture check.
    if not is_grandfathered_pr(pr_number, manifest_path=NORMVERIFY_TRANSITION_MANIFEST)[0]:
        return False, None
    paths = set(subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "-z", base, "HEAD"], cwd=ROOT
    ).decode().split("\0"))
    return new_gate_transition(pr_number, paths)


def anti_bypass_transition(
    pr_number: int | None,
    paths: set[str],
    *,
    today: date | None = None,
    manifest_path: Path = ANTI_BYPASS_TRANSITION_MANIFEST,
) -> tuple[bool, str | None]:
    """Only frozen topical PR scopes receive #2348 anti-bypass transition relief."""
    active, expires = is_grandfathered_pr(pr_number, today=today, manifest_path=manifest_path)
    if not active:
        return False, None
    config = json.loads(manifest_path.read_text(encoding="utf-8"))
    allowed = config.get("semantics_paths", {}).get(str(pr_number), [])
    semantics = {p for p in paths if p.startswith("CnLaw/Semantics/") and p.endswith(".lean")}
    if (not isinstance(allowed, list) or not all(isinstance(p, str) for p in allowed)
            or not semantics or not semantics <= set(allowed)
            or any(p.startswith(ANTI_BYPASS_GUARDED_INFRA) for p in paths)):
        return False, None
    return True, expires


def anti_bypass_transition_for_base(base: str, pr_number: int | None) -> tuple[bool, str | None]:
    if not is_grandfathered_pr(pr_number, manifest_path=ANTI_BYPASS_TRANSITION_MANIFEST)[0]:
        return False, None
    paths = set(subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "-z", base, "HEAD"], cwd=ROOT
    ).decode().split("\0"))
    return anti_bypass_transition(pr_number, paths)


def _normalize_lean_module_name(raw_name: str) -> str:
    return ".".join(part.strip("«»") for part in raw_name.split("."))


def _python_parse_imports(cleaned: str) -> list[str]:
    return [_normalize_lean_module_name(m) for m in IMPORT_MODULE_RE.findall(cleaned)]


def _python_has_architecture_tags(cleaned: str) -> bool:
    for match in ATTR_BLOCK_START_RE.finditer(cleaned):
        idx = match.end()
        depth = 1
        while idx < len(cleaned) and depth > 0:
            ch = cleaned[idx]
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
            idx += 1
        body = cleaned[match.end(): max(match.end(), idx - 1)]
        if any(tok in ARCHITECTURE_TAGS for tok in IDENT_TOKEN_RE.findall(body)):
            return True
    return False


def _ensure_lean_metadata_tools() -> bool:
    global _LEAN_METADATA_BUILT
    if _LEAN_METADATA_BUILT:
        return True
    if shutil.which("lake") is None:
        return False
    proc = subprocess.run(
        ["lake", "build", "CnLawNormVerify.Inventory", "CnLaw.Kernel.LegalModel.Attributes"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        return False
    _LEAN_METADATA_BUILT = True
    return True


def _lean_parse_imports(root: Path, rel_paths: list[str]) -> dict[str, list[str]] | None:
    """Parse Lean module import headers via Lean's own `Lean.Elab.parseImports`."""
    if not rel_paths or not _ensure_lean_metadata_tools():
        return None
    with tempfile.TemporaryDirectory() as tmp:
        payload_path = Path(tmp) / "imports_req.json"
        payload_path.write_text(
            json.dumps({"root": root.resolve().as_posix(), "paths": rel_paths}, ensure_ascii=False),
            encoding="utf-8",
            newline="\n",
        )
        driver = (
            "import CnLawNormVerify.Inventory\n"
            "open Lean Elab Command\n"
            f"run_cmd CnLawAudit.collectModuleImportsFile {json.dumps(payload_path.as_posix())}\n"
        )
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=ROOT,
            input=driver,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
    if proc.returncode != 0:
        return None
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    if not isinstance(parsed, dict):
        return None
    return {
        k: [str(item) for item in v]
        for k, v in parsed.items()
        if isinstance(v, list)
    }


def _lean_parse_source_imports(entries: list[tuple[str, str]]) -> dict[str, list[str]] | None:
    """Parse Lean import headers from in-memory sources via `Lean.Elab.parseImports`."""
    if not entries or not _ensure_lean_metadata_tools():
        return None
    with tempfile.TemporaryDirectory() as tmp:
        payload_path = Path(tmp) / "source_imports_req.json"
        payload_path.write_text(
            json.dumps([{"label": label, "source": src} for label, src in entries], ensure_ascii=False),
            encoding="utf-8",
            newline="\n",
        )
        driver = (
            "import CnLawNormVerify.Inventory\n"
            "open Lean Elab Command\n"
            f"run_cmd CnLawAudit.collectSourceImportsFile {json.dumps(payload_path.as_posix())}\n"
        )
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=ROOT,
            input=driver,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
    if proc.returncode != 0:
        return None
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    if not isinstance(parsed, dict):
        return None
    return {
        k: [str(item) for item in v]
        for k, v in parsed.items()
        if isinstance(v, list)
    }


def _lean_parse_source_attributes(entries: list[tuple[str, str]]) -> dict[str, list[str] | None] | None:
    """Parse Lean declaration attributes via Lean's module parser with LegalModel.Attributes."""
    if not entries or not _ensure_lean_metadata_tools():
        return None
    with tempfile.TemporaryDirectory() as tmp:
        payload_path = Path(tmp) / "attrs_req.json"
        payload_path.write_text(
            json.dumps([{"label": label, "source": src} for label, src in entries], ensure_ascii=False),
            encoding="utf-8",
            newline="\n",
        )
        driver = (
            "import CnLaw.Kernel.LegalModel.Attributes\n"
            "import CnLawNormVerify.Inventory\n"
            "open Lean Elab Command\n"
            f"run_cmd CnLawAudit.collectSourceAttributesFile {json.dumps(payload_path.as_posix())}\n"
        )
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=ROOT,
            input=driver,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
    if proc.returncode != 0:
        return None
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    if not isinstance(parsed, dict):
        return None
    return {
        k: ([str(item) for item in v] if isinstance(v, list) else None)
        for k, v in parsed.items()
    }


def _lean_parse_source_summaries(entries: list[tuple[str, str]]) -> dict[str, dict | None] | None:
    """Parse Lean attributes and theorem/non-theorem declaration summary via Lean's parser."""
    if not entries or not _ensure_lean_metadata_tools():
        return None
    with tempfile.TemporaryDirectory() as tmp:
        payload_path = Path(tmp) / "summary_req.json"
        payload_path.write_text(
            json.dumps([{"label": label, "source": src} for label, src in entries], ensure_ascii=False),
            encoding="utf-8",
            newline="\n",
        )
        driver = (
            "import CnLaw.Kernel.LegalModel.Attributes\n"
            "import CnLawNormVerify.Inventory\n"
            "open Lean Elab Command\n"
            f"run_cmd CnLawAudit.collectSourceSummaryFile {json.dumps(payload_path.as_posix())}\n"
        )
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=ROOT,
            input=driver,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
    if proc.returncode != 0:
        return None
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    if not isinstance(parsed, dict):
        return None
    return {
        k: (v if isinstance(v, dict) else None)
        for k, v in parsed.items()
    }


def _sources_with_architecture_tags(entries: list[tuple[str, str]]) -> set[str]:
    """Return labels whose Lean source carries any Semantics architecture attribute."""
    if not entries:
        return set()
    lean_attrs = _lean_parse_source_attributes(entries)
    tagged: set[str] = set()
    for label, src in entries:
        attrs = lean_attrs.get(label) if lean_attrs is not None else None
        if attrs is not None:
            if any(attr in ARCHITECTURE_TAGS for attr in attrs):
                tagged.add(label)
        else:
            cleaned = strip_lean_comments_and_strings(src)
            if _python_has_architecture_tags(cleaned):
                tagged.add(label)
    return tagged


def _sources_requiring_reverse_conformance(entries: list[tuple[str, str]]) -> set[str]:
    """Return labels that either carry Semantics architecture tags or contain theorem statements."""
    if not entries:
        return set()
    lean_summaries = _lean_parse_source_summaries(entries)
    selected: set[str] = set()
    for label, src in entries:
        summary = lean_summaries.get(label) if lean_summaries is not None else None
        if isinstance(summary, dict):
            attrs = summary.get("attrs", [])
            has_tag = isinstance(attrs, list) and any(str(a) in ARCHITECTURE_TAGS for a in attrs)
            # A local instance or helper does not make a proof independent of imported models.
            if has_tag or summary.get("has_theorem"):
                selected.add(label)
        else:
            cleaned = strip_lean_comments_and_strings(src)
            if _python_has_architecture_tags(cleaned) or THEOREM_DECL_RE.search(cleaned):
                selected.add(label)
    return selected


def _git_batch_read_blobs(blob_shas: list[str], root: Path = ROOT) -> dict[str, str]:
    """Read multiple Git blobs in a single `git cat-file --batch` invocation."""
    if not blob_shas:
        return {}
    unique_shas = list(dict.fromkeys(blob_shas))
    contents: dict[str, str] = {}
    # Drain stdout while sending object IDs. Writing all IDs before reading large
    # replies can fill both pipes and leave the parent and Git waiting on each other.
    proc = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=root,
        input=("\n".join(unique_shas) + "\n").encode("ascii"),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        stderr_out = proc.stderr.decode("utf-8", errors="replace")
        raise RuntimeError(f"git cat-file --batch failed ({proc.returncode}): {stderr_out}")
    stream = io.BytesIO(proc.stdout)
    for sha in unique_shas:
        parts = stream.readline().decode("ascii").split()
        if len(parts) != 3 or parts[:2] != [sha, "blob"]:
            raise RuntimeError(f"git cat-file --batch: expected blob {sha}")
        size = int(parts[2])
        raw = stream.read(size)
        if len(raw) != size or stream.read(1) != b"\n":
            raise RuntimeError(f"git cat-file --batch: truncated blob {sha}")
        contents[sha] = raw.decode("utf-8")
    return contents


def _semantics_reverse_imports(root: Path = ROOT) -> tuple[dict[str, set[str]], dict[str, Path]]:
    """Build reverse-import edges among CnLaw/Semantics modules on disk using Lean's header parser."""
    semantics_dir = root / "CnLaw" / "Semantics"
    if not semantics_dir.is_dir():
        return {}, {}
    files = sorted(semantics_dir.rglob("*.lean"))
    rel_to_mod: dict[str, str] = {}
    mod_to_path: dict[str, Path] = {}
    rel_paths: list[str] = []
    for path in files:
        rel = path.relative_to(root).as_posix()
        mod = ".".join(path.relative_to(root).with_suffix("").parts)
        rel_to_mod[rel] = mod
        mod_to_path[mod] = path
        rel_paths.append(rel)
    known_modules = set(mod_to_path)
    lean_imports = _lean_parse_imports(root, rel_paths)
    reverse_imports: dict[str, set[str]] = {}
    for rel, mod in rel_to_mod.items():
        if lean_imports is not None and rel in lean_imports:
            imported_mods = lean_imports[rel]
        else:
            cleaned = strip_lean_comments_and_strings(mod_to_path[mod].read_text(encoding="utf-8"))
            imported_mods = _python_parse_imports(cleaned)
        for imported in imported_mods:
            if imported in known_modules:
                reverse_imports.setdefault(imported, set()).add(mod)
    return reverse_imports, mod_to_path


def _semantics_reverse_imports_at_ref(ref: str, root: Path = ROOT) -> dict[str, set[str]]:
    """Build reverse-import edges among CnLaw/Semantics modules as committed at `ref`."""
    proc = subprocess.run(
        ["git", "ls-tree", "-r", "-z", ref, "--", "CnLaw/Semantics"],
        cwd=root,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return {}
    mod_to_blob: dict[str, str] = {}
    for entry in proc.stdout.split(b"\x00"):
        if not entry:
            continue
        meta, sep, path_bytes = entry.partition(b"\t")
        if not sep:
            continue
        parts = meta.decode("ascii").split()
        if len(parts) != 3 or parts[1] != "blob":
            continue
        rel = path_bytes.decode("utf-8")
        if not rel.endswith(".lean"):
            continue
        mod = rel[:-5].replace("/", ".")
        mod_to_blob[mod] = parts[2]
    if not mod_to_blob:
        return {}
    blob_texts = _git_batch_read_blobs(list(mod_to_blob.values()), root=root)
    entries = [(mod, blob_texts.get(blob, "")) for mod, blob in sorted(mod_to_blob.items())]
    known_modules = set(mod_to_blob)
    lean_imports = _lean_parse_source_imports(entries)
    reverse_imports: dict[str, set[str]] = {}
    for mod, src in entries:
        if lean_imports is not None and mod in lean_imports:
            imported_mods = lean_imports[mod]
        else:
            imported_mods = _python_parse_imports(strip_lean_comments_and_strings(src))
        for imported in imported_mods:
            if imported in known_modules:
                reverse_imports.setdefault(imported, set()).add(mod)
    return reverse_imports


def _walk_reverse_dependents(seeds: set[str], reverse_imports: dict[str, set[str]]) -> set[str]:
    visited = set(seeds)
    queue = list(seeds)
    reached: set[str] = set()
    while queue:
        current = queue.pop()
        for importer in reverse_imports.get(current, ()):
            if importer in visited:
                continue
            visited.add(importer)
            queue.append(importer)
            reached.add(importer)
    return reached


def transitive_tagged_reverse_dependents(
    seed_modules: list[str],
    root: Path = ROOT,
    *,
    base: str | None = None,
) -> list[str]:
    """Find architecture-tagged or theorem-bearing Semantics modules that transitively import any seed.

    When `base` is provided, traces reverse dependencies in BOTH the baseline Git tree and the
    current tree so renames/moves/deletions of underlying modules still reach surviving upstream
    modules.
    """
    if not seed_modules:
        return []
    reverse_head, mod_to_path = _semantics_reverse_imports(root)
    seed_set = set(seed_modules)
    reached_base: set[str] = set()
    if base is not None:
        reverse_base = _semantics_reverse_imports_at_ref(base, root=root)
        reached_base = _walk_reverse_dependents(seed_set, reverse_base)
    reached_head = _walk_reverse_dependents(seed_set | reached_base, reverse_head)
    reachable = sorted(((reached_base | reached_head) - seed_set) & set(mod_to_path))
    if not reachable:
        return []
    entries = [(mod, mod_to_path[mod].read_text(encoding="utf-8")) for mod in reachable]
    return sorted(_sources_requiring_reverse_conformance(entries))


def _reverse_seeds_at_ref(ref: str, modules: list[str], root: Path = ROOT) -> list[str]:
    """Select tagged modules and intermediaries that could re-export other Semantics modules."""
    entries: list[tuple[str, str]] = []
    for module in modules:
        rel_path = module.replace(".", "/") + ".lean"
        proc = subprocess.run(
            ["git", "show", f"{ref}:{rel_path}"],
            cwd=root,
            capture_output=True,
            check=False,
        )
        if proc.returncode == 0:
            entries.append((module, proc.stdout.decode("utf-8", errors="replace")))
    seeds = _sources_with_architecture_tags(entries)
    # A module can change which model a theorem names just by redirecting an
    # export or import. Such an intermediary need not declare any model of its own.
    untagged = [(mod, src) for mod, src in entries if mod not in seeds]
    parsed = _lean_parse_source_imports(untagged) or {}
    for mod, src in untagged:
        imports = parsed.get(mod)
        if imports is None:
            imports = _python_parse_imports(strip_lean_comments_and_strings(src))
        if any(dep.startswith("CnLaw.Semantics.") for dep in imports):
            seeds.add(mod)
    return sorted(seeds)


def changed_modules(base, root=ROOT, head="HEAD", *, include_reverse_deps: bool = True):
    # Direct modules: added, copied, modified, renamed-to, or type-changed modules existing in `head`.
    output = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", "--diff-filter=ACMRT", base, head, "--", "CnLaw/Semantics"],
        cwd=root,
    )
    direct = sorted({p[:-5].replace("/", ".") for p in output.decode().split("\0") if p.endswith(".lean")})
    if not include_reverse_deps:
        return direct
    # Preserve pre-rename and deleted paths via `--no-renames` + `D` so renaming/deleting a
    # baseline-tagged module still traces its surviving upstream consumers.
    all_output = subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "-z", "--diff-filter=ACDMRT", base, head, "--", "CnLaw/Semantics"],
        cwd=root,
    )
    all_changed = sorted({p[:-5].replace("/", ".") for p in all_output.decode().split("\0") if p.endswith(".lean")})
    if not all_changed:
        return direct
    # Untagged legacy leaves cannot re-export a Semantics model. Keep their
    # migration isolated, but trace changed intermediaries even without tags.
    seeds = _reverse_seeds_at_ref(base, all_changed, root=root)
    extra = transitive_tagged_reverse_dependents(seeds, root=root, base=base)
    return sorted(set(direct) | set(extra))


def scripts_lean_violations(base, root=ROOT, head="HEAD"):
    """Legacy Lean scripts can shrink; new Lean belongs to a library or test target."""
    changes = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", "--diff-filter=AMT",
         base, head, "--", ":(icase,glob)scripts/**/*.lean"], cwd=root,
    )
    violations = []
    for path in filter(None, changes.decode().split("\0")):
        before = subprocess.run(["git", "show", f"{base}:{path}"], cwd=root,
                                capture_output=True, check=False)
        after = subprocess.check_output(["git", "show", f"{head}:{path}"], cwd=root)
        # Require an ordered byte-line subsequence, so migrations can remove
        # legacy material but cannot add or rewrite Lean inside scripts.
        old_lines = iter(before.stdout.splitlines(keepends=True))
        if before.returncode or not all(
            any(new == old for old in old_lines) for new in after.splitlines(keepends=True)
        ):
            violations.append(path)
    return violations


def edition_owner_candidates(root=ROOT) -> set[str]:
    """Find import candidates, not owners. Lean checks actual compiled attributes.

    Keep dedicated Editions modules visible for older direct metadata. An explicit
    family attribute in an ordinary single-file topic must also be visible even
    if a new duplicate owner deliberately does not import it.
    """
    return {".".join(p.relative_to(root).with_suffix("").parts)
            for p in (root / "CnLaw/Semantics").rglob("*.lean")
            if p.name == "Editions.lean" or
            "legal_edition_family" in p.read_text(encoding="utf-8")}


def organization_owner_candidates(root=ROOT) -> set[str]:
    """Load explicit owner/adapter candidates; compiled attributes decide identity.

    This does not search source for institution names or classify legal content.
    """
    return {".".join(p.relative_to(root).with_suffix("").parts)
            for p in (root / "CnLaw/Semantics").rglob("*.lean")
            if "legal_organization" in p.read_text(encoding="utf-8")}


def changed_edition_candidates(changed: list[str], candidates: set[str],
                               base: str | None, root=ROOT) -> set[str]:
    """Also inspect previous text so deleting a family marker cannot hide its consumers."""
    result = set(changed) & candidates
    if base is not None:
        for module in set(changed) - result:
            path = module.replace(".", "/") + ".lean"
            previous = subprocess.run(["git", "show", f"{base}:{path}"], cwd=root,
                                      stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                      check=False)
            if previous.returncode == 0 and b"legal_edition_family" in previous.stdout:
                result.add(module)
    return result


def edition_reverse_dependents(changed_owners: set[str], root=ROOT) -> set[str]:
    """Import candidates only: the authoritative identity/key check is in Lean.

    If an Editions owner changes, validate its contract against source bindings
    in unchanged consumers without turning all of their old architecture debt
    into a new required gate.
    """
    if not changed_owners:
        return set()
    from semantic_mutation_check import direct_imports

    # Build the reverse graph once per invocation. Never reuse it across trees.
    importers: dict[str, set[str]] = {}
    for path in (root / "CnLaw/Semantics").rglob("*.lean"):
        relative = path.relative_to(root)
        if any(part.startswith(".") or part == "__pycache__" for part in relative.parts):
            continue
        module = ".".join(relative.with_suffix("").parts)
        for dependency in direct_imports(path.read_text(encoding="utf-8")):
            importers.setdefault(dependency, set()).add(module)
    seen = set()
    queue = list(changed_owners)
    same_topics = {".".join(p.relative_to(root).with_suffix("").parts)
                   for owner in changed_owners if owner.endswith(".Editions")
                   for p in (root / owner.replace(".", "/")).parent.rglob("*.lean")}
    while queue:
        module = queue.pop()
        if module not in seen:
            seen.add(module)
            queue.extend(importers.get(module, ()))
    return seen | same_topics


def module_argument(modules):
    # The caller accepts only dot-separated identifiers. A flat string avoids
    # a deeply nested List.cons expression in the generated Lean driver.
    if len(modules) > 64:
        return '("' + " ".join(modules) + '".splitOn " ")'
    return "[" + ", ".join(f'"{m}"' for m in modules) + "]"


def audit_imports(modules, structural_imports, base, *, inventory):
    imports = set(modules) | set(structural_imports)
    # Inventory already includes *every* Semantics file, including every
    # edition owner, organization and reverse dependent.
    if not inventory:
        owners = edition_owner_candidates()
        changed = changed_edition_candidates(modules, owners, base)
        imports.update(owners, organization_owner_candidates(), edition_reverse_dependents(changed))
    return sorted(imports)


def module_build_batches(imports, platform=None):
    """Use a single Lake graph on POSIX when safely within the argument budget."""
    if (os.name if platform is None else platform) == "nt":
        return [imports[i:i + 140] for i in range(0, len(imports), 140)]
    # Bound the direct subprocess argv (not a shell string). Keep space for
    # the environment and fixed command, even on systems with lower ARG_MAX.
    limit = 60_000
    batches, batch = [], []
    used = 0
    for module in imports:
        size = len(os.fsencode(module)) + 1
        if batch and used + size > limit:
            batches.append(batch)
            batch, used = [], 0
        batch.append(module)
        used += size
    if batch:
        batches.append(batch)
    return batches


def filter_new_reverse_dep_errors(head_errors: list[str], baseline_errors: list[str]) -> list[str]:
    """Return error lines newly introduced in untouched reverse-dependent modules vs baseline."""
    remaining = Counter(baseline_errors)
    new_errors: list[str] = []
    for err in head_errors:
        if remaining[err] > 0:
            remaining[err] -= 1
        else:
            new_errors.append(err)
    return new_errors


_REVIEW_SUMMARY = re.compile(r"^ARCHITECTURE REVIEW (\S+): (\d+) issue\(s\)$", re.MULTILINE)


def _extract_error_lines(stdout: str) -> list[str]:
    # auditSemantics accumulates global diagnostics first and per-module rows
    # in summary order. A debt in one importer cannot excuse another's error.
    errors = [line for line in stdout.splitlines() if line.startswith("ERROR ")]
    offset = len(errors)
    for mod, count in reversed(_REVIEW_SUMMARY.findall(stdout)):
        start = offset - int(count)
        if start < 0:
            raise RuntimeError("Incomplete auditSemantics diagnostic output")
        for idx in range(start, offset):
            errors[idx] = f"{mod}: {errors[idx]}"
        offset = start
    return errors


def _extract_failing_modules(stdout: str) -> list[str]:
    return [mod for mod, count in _REVIEW_SUMMARY.findall(stdout) if int(count)]


def _baseline_errors_for_modules(
    base: str,
    modules: list[str],
    *,
    new_gate_advisory: bool = False,
    anti_bypass_advisory: bool = False,
    root: Path = ROOT,
) -> list[str]:
    """Run advisory `auditSemantics` on `modules` in an isolated checkout of `base`."""
    if not modules:
        return []
    with tempfile.TemporaryDirectory(prefix="cnlaw-conf-base-") as tmp:
        tmp_path = Path(tmp)
        tar_path = tmp_path / "base.tar"
        work_dir = tmp_path / "work"
        work_dir.mkdir()
        subprocess.run(
            ["git", "archive", "--format=tar", f"--output={tar_path}", base],
            cwd=root,
            check=True,
        )
        with tarfile.open(tar_path, "r:") as tf:
            try:
                tf.extractall(work_dir, filter="data")
            except TypeError:
                tf.extractall(work_dir)
        tar_path.unlink(missing_ok=True)
        existing = [
            m for m in modules
            if (work_dir / (m.replace(".", "/") + ".lean")).is_file()
        ]
        if not existing:
            return []
        owners = edition_owner_candidates(work_dir)
        org_owners = organization_owner_candidates(work_dir)
        structural_imports, structures, base_prelude, complete_sources = structural_snapshot_driver_inputs(root=work_dir)
        imports = sorted(set(existing) | owners | org_owners | set(structural_imports))
        env = os.environ.copy()
        for var in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH"):
            env.pop(var, None)
        for batch in module_build_batches(imports):
            subprocess.run(
                ["lake", "build", "CnLawNormVerify.Conformance", *batch],
                cwd=work_dir,
                env=env,
                check=True,
            )
        driver = tmp_path / "AuditBase.lean"
        conf_src = (work_dir / "CnLawNormVerify/Conformance.lean").read_text(encoding="utf-8")
        anti_bypass_args = ""
        if "registeredCatalog" in conf_src:
            anti_bypass_args += f" (registeredCatalog := {registered_law_catalog_inputs(work_dir)})"
        if anti_bypass_advisory and "antiBypassAdvisory" in conf_src:
            anti_bypass_args += " (antiBypassAdvisory := true)"
        driver.write_text(
            "".join(f"import {m}\n" for m in imports)
            + "import CnLawNormVerify.Conformance\n\n"
            + base_prelude
            + "#eval auditSemantics " + module_argument(existing)
            + ' "." true false ' + structures + " " + complete_sources
            + (" true" if new_gate_advisory else "")
            + anti_bypass_args + "\n",
            encoding="utf-8",
            newline="\n",
        )
        proc = subprocess.run(
            ["lake", "env", "lean", str(driver)],
            cwd=work_dir,
            env=env,
            check=True,
            stdout=subprocess.PIPE,
            text=True,
            encoding="utf-8",
        )
        return _extract_error_lines(proc.stdout)


def main(argv: list[str] | None = None):
    parser = argparse.ArgumentParser(__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base")
    mode.add_argument("--new-gate-transition-base", help="report the bounded #2074 transition decision for CI")
    mode.add_argument("--inventory", action="store_true", help="report all existing Semantics files; advisory")
    parser.add_argument(
        "--pr-number",
        type=int,
        default=None,
        help="PR number for bounded pre-#1864 transition check; auto-detected in GitHub Actions PR runs",
    )
    parser.add_argument(
        "--transition-manifest",
        type=Path,
        default=TRANSITION_MANIFEST,
        help=argparse.SUPPRESS,
    )
    args = parser.parse_args(argv)
    if args.new_gate_transition_base:
        pr_number = detect_pr_number()
        active, expires = new_gate_transition_for_base(args.new_gate_transition_base, pr_number)
        if active:
            print(f"::warning::PR #{pr_number}: #2074 new gates are advisory until {expires}; existing gates remain required.")
            if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
                with open(summary, "a", encoding="utf-8") as fh:
                    fh.write(f"\n### #2074 新门禁过渡期：PR #{pr_number}（截止 {expires}）\n"
                             "旧门禁仍严格执行；组织与条文核验由审阅者查看 advisory 报告。\n")
        if output := os.environ.get("GITHUB_OUTPUT"):
            with open(output, "a", encoding="utf-8") as fh:
                fh.write(f"advisory={str(active).lower()}\n")
        return 0
    new_gate_advisory = False
    anti_bypass_advisory = False
    advisory_transition = False
    expires_on = None
    pr_number = None
    direct_modules: list[str] = []
    reverse_dep_modules: list[str] = []
    if args.inventory:
        modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                         for p in (ROOT / "CnLaw/Semantics").rglob("*.lean"))
    else:
        violations = scripts_lean_violations(args.base)
        if violations:
            raise SystemExit(
                "New or rewritten Lean is not allowed in scripts; move it to its owning "
                "Lean library or reviewed test module:\n" + "\n".join(violations)
            )
        direct_modules = changed_modules(args.base, include_reverse_deps=False)
        modules = changed_modules(args.base, include_reverse_deps=True)
        reverse_dep_modules = sorted(set(modules) - set(direct_modules))
        pr_number = detect_pr_number(args.pr_number)
        advisory_transition, expires_on = is_grandfathered_pr(
            pr_number, manifest_path=args.transition_manifest
        )
        # CLI-only PR overrides cannot activate the newer transitions.
        detected_pr = detect_pr_number()
        new_gate_advisory, new_expires = new_gate_transition_for_base(args.base, detected_pr)
        if new_gate_advisory:
            print(f"::warning::#2074 new architecture gates advisory until {new_expires}; other diagnostics remain strict.")
        anti_bypass_advisory, anti_bypass_expires = anti_bypass_transition_for_base(args.base, detected_pr)
        if anti_bypass_advisory:
            print(f"::warning::#2348 anti-bypass architecture gates advisory until {anti_bypass_expires}; existing diagnostics remain strict.")
    if not modules:
        print("No added or modified Semantics modules.")
        return 0
    if any(not all(part.isidentifier() for part in m.split(".")) for m in modules):
        raise ValueError("Unsupported module name in Semantics change")
    # Central owners must be visible even if a parallel definition does not
    # import the pre-existing owner. The checked set remains the diff only.
    from norm_verify_registrations import load_registrations, referenced_laws_in_closure
    owners = edition_owner_candidates()
    organization_owners = organization_owner_candidates()
    registrations = load_registrations(ROOT / "scripts/norm_verify_registrations.json", root=ROOT)
    registered_catalog = registered_law_catalog_inputs()

    if args.inventory:
        batches = inventory_module_batches(modules)
        batch_plans: list[tuple[list[str], list[str], str, str, str]] = []
        all_build_targets: set[str] = set(owners) | set(organization_owners)
        for batch_mods in batches:
            rel_laws = referenced_laws_in_closure(batch_mods, registrations["sources"], root=ROOT)
            s_imports, s_values, s_prelude, s_complete = structural_snapshot_driver_inputs(
                relevant_laws=rel_laws,
                registrations=registrations,
            )
            b_imports = sorted(set(batch_mods) | owners | organization_owners | set(s_imports))
            all_build_targets.update(b_imports)
            batch_plans.append((batch_mods, b_imports, s_values, s_prelude, s_complete))
        for build_batch in module_build_batches(sorted(all_build_targets)):
            subprocess.run(["lake", "build", "CnLawNormVerify.Conformance", *build_batch],
                           cwd=ROOT, check=True)
        total_errors = 0
        with tempfile.TemporaryDirectory() as tmp:
            for idx, (batch_mods, b_imports, s_values, s_prelude, s_complete) in enumerate(batch_plans):
                driver = Path(tmp) / f"Audit_{idx:03d}.lean"
                driver.write_text(
                    "".join(f"import {m}\n" for m in b_imports)
                    + "import CnLawNormVerify.Conformance\n\n"
                    + s_prelude
                    + "set_option maxHeartbeats 4000000 in\n"
                    + "#eval auditSemantics " + module_argument(batch_mods)
                    + ' "." true false ' + s_values + ' ' + s_complete
                    + f" (registeredCatalog := {registered_catalog})\n",
                    encoding="utf-8",
                )
                proc = subprocess.run(
                    ["lake", "env", "lean", str(driver)],
                    cwd=ROOT,
                    check=False,
                    stdout=subprocess.PIPE,
                    text=True,
                    encoding="utf-8",
                )
                for line in proc.stdout.splitlines(keepends=True):
                    if line.startswith("Semantics architecture: "):
                        continue
                    if line.startswith("ERROR "):
                        total_errors += 1
                    sys.stdout.write(line)
                if proc.returncode:
                    raise subprocess.CalledProcessError(proc.returncode, proc.args, output=proc.stdout)
        print(f"Semantics architecture: {len(modules)} module(s), {total_errors} structural issue(s) (not a legal verdict)")
        return 0

    changed_owners = changed_edition_candidates(modules, owners, args.base)
    reverse_deps = edition_reverse_dependents(changed_owners)
    relevant_laws = referenced_laws_in_closure(
        set(modules) | reverse_deps,
        registrations["sources"],
        root=ROOT,
    )
    structural_imports, structures, complete_prelude, complete_sources = structural_snapshot_driver_inputs(
        relevant_laws=relevant_laws,
        registrations=registrations,
    )
    imports = sorted(set(modules) | owners | organization_owners | reverse_deps | set(structural_imports))
    for batch in module_build_batches(imports):
        subprocess.run(["lake", "build", "CnLawNormVerify.Conformance", *batch],
                       cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        anti_bypass_args = (
            f" (registeredCatalog := {registered_catalog})"
            + (" (antiBypassAdvisory := true)" if anti_bypass_advisory else "")
        )
        if advisory_transition or args.inventory or not reverse_dep_modules:
            driver = Path(tmp) / "Audit.lean"
            # Bound just the diagnostic evaluation over the entire catalog.
            # Imports, proofs and incremental PR checks keep their normal budgets.
            budget = "set_option maxHeartbeats 4000000 in\n" if args.inventory else ""
            driver.write_text("".join(f"import {m}\n" for m in imports)
                              + "import CnLawNormVerify.Conformance\n\n"
                              + complete_prelude + budget
                              + "#eval auditSemantics " + module_argument(modules)
                              + (' "." true true' if advisory_transition else ' "." true false' if args.inventory else ' "." false false')
                              + ' ' + structures + ' ' + complete_sources + (" true" if new_gate_advisory else "")
                              + anti_bypass_args + "\n",
                              encoding="utf-8")
            if advisory_transition:
                proc = subprocess.run(
                    ["lake", "env", "lean", str(driver)],
                    cwd=ROOT,
                    check=False,
                    stdout=subprocess.PIPE,
                    text=True,
                    encoding="utf-8",
                )
                sys.stdout.write(proc.stdout)
                if proc.returncode:
                    raise subprocess.CalledProcessError(proc.returncode, proc.args, output=proc.stdout)
                error_count = sum(1 for line in proc.stdout.splitlines() if line.startswith("ERROR "))
                if error_count:
                    warning = (
                        f"Pre-#1864 grandfathered PR #{pr_number}: {error_count} Semantics conformance "
                        f"diagnostic(s) recorded as migration debt under bounded transition window "
                        f"(expires {expires_on})."
                    )
                    print(f"::warning::{warning}")
                    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
                    if summary_path:
                        with open(summary_path, "a", encoding="utf-8") as fh:
                            fh.write(
                                f"\n### Semantics 架构过渡期提示（PR #{pr_number}）\n"
                                f"- 过渡窗口截止日期：`{expires_on}`（到期自动恢复严格门禁）\n"
                                f"- 本次记录存量迁移诊断：**{error_count}** 项（详见步骤日志）\n"
                            )
                else:
                    print(
                        f"Pre-#1864 grandfathered PR #{pr_number} passed strict Semantics conformance "
                        f"with 0 structural issues."
                    )
            else:
                subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, check=True)
        else:
            # 1) Directly changed modules are always strictly enforced.
            if direct_modules:
                direct_driver = Path(tmp) / "AuditDirect.lean"
                direct_driver.write_text(
                    "".join(f"import {m}\n" for m in imports)
                    + "import CnLawNormVerify.Conformance\n\n"
                    + complete_prelude
                    + "#eval auditSemantics " + module_argument(direct_modules)
                    + ' "." false false ' + structures + " " + complete_sources
                    + (" true" if new_gate_advisory else "")
                    + anti_bypass_args + "\n",
                    encoding="utf-8",
                )
                subprocess.run(["lake", "env", "lean", str(direct_driver)], cwd=ROOT, check=True)
            # 2) Untouched reverse-dependent modules (tagged or theorem-bearing) block on NEW regressions vs base.
            rev_driver = Path(tmp) / "AuditReverseDeps.lean"
            rev_driver.write_text(
                "".join(f"import {m}\n" for m in imports)
                + "import CnLawNormVerify.Conformance\n\n"
                + complete_prelude
                + "#eval auditSemantics " + module_argument(reverse_dep_modules)
                + ' "." true false ' + structures + " " + complete_sources
                + (" true" if new_gate_advisory else "")
                + anti_bypass_args + "\n",
                encoding="utf-8",
            )
            proc = subprocess.run(
                ["lake", "env", "lean", str(rev_driver)],
                cwd=ROOT,
                check=False,
                stdout=subprocess.PIPE,
                text=True,
                encoding="utf-8",
            )
            sys.stdout.write(proc.stdout)
            if proc.returncode:
                raise subprocess.CalledProcessError(proc.returncode, proc.args, output=proc.stdout)
            head_errors = _extract_error_lines(proc.stdout)
            if head_errors:
                failing_mods = _extract_failing_modules(proc.stdout) or reverse_dep_modules
                baseline_errors = _baseline_errors_for_modules(
                    args.base,
                    failing_mods,
                    new_gate_advisory=new_gate_advisory,
                    anti_bypass_advisory=anti_bypass_advisory,
                    root=ROOT,
                )
                new_errors = filter_new_reverse_dep_errors(head_errors, baseline_errors)
                if new_errors:
                    raise SystemExit(
                        "Transitive conformance regression(s) introduced in untouched reverse-dependent "
                        f"Semantics modules ({len(new_errors)} new vs {args.base}):\n  "
                        + "\n  ".join(new_errors)
                    )
                print(
                    f"ADVISORY: {len(head_errors)} diagnostic(s) in untouched reverse-dependent module(s) "
                    f"were already pre-existing at {args.base}; 0 new regressions."
                )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
