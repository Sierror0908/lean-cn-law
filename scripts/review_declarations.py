"""Optional declaration fingerprints from a freshly built CnLaw environment."""

from __future__ import annotations

import hashlib
import json
import shlex
import subprocess
from pathlib import Path

from review_exchange import unique_fields
from verify import lean_cmd

ROOT = Path(__file__).resolve().parents[1]
EXTRACTOR = "CnLawNormVerify/ReviewDeclarations.lean"


def _digest(encoded: str) -> str:
    if not isinstance(encoded, str) or not encoded:
        raise ValueError("invalid encoded expression")
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def collect(theorems: list[str], *, modules=(), anchors=()) -> dict[str, dict]:
    """Return public theorems, discovered model anchors and their dependency closure.

    Rebuild CnLaw and every requested module before extraction, including modules
    outside the umbrella. Callers need not prebuild them. Missing roots are absent;
    build failures, incomplete graphs and extractor errors never become empty results.
    """
    if not theorems and not anchors:
        return {}
    # Direct collect/snapshot callers may not have run binding discovery first.
    modules = sorted(set(modules))
    for module in modules:
        if not module.startswith("CnLaw.Semantics.") or not all(p.isidentifier() for p in module.split(".")):
            raise ValueError(f"invalid model module: {module!r}")
    # Bash receives the whole command as one argument. Even two copies of the
    # current module list exceed Linux's per-argument limit. Validated names
    # contain neither spaces nor NUL. Read that prefix once, leaving Lean's
    # original JSON request on stdin and passing each name as a separate word.
    command = (
        "IFS=' ' read -r -d '' -a cnlaw_modules && "
        'lake build CnLaw "${cnlaw_modules[@]}" </dev/null >&2 && '
        f'lake env lean --run {shlex.quote(EXTRACTOR)} "${{cnlaw_modules[@]}}"'
    )
    request = json.dumps([sorted(set(theorems)), sorted(set(anchors))], ensure_ascii=False)
    proc = subprocess.run(
        lean_cmd(command), cwd=ROOT, input=" ".join(modules) + "\0" + request,
        capture_output=True, text=True, encoding="utf-8",
    )
    if proc.returncode:
        raise RuntimeError(f"Lean declaration extraction failed: {proc.stderr}{proc.stdout}")
    result = {}
    try:
        rows = json.loads(proc.stdout, object_pairs_hook=unique_fields)
        if not isinstance(rows, list):
            raise ValueError("expected a list")
        for row in rows:
            name, deps, value = row["name"], row["deps"], row["value"]
            if not isinstance(name, str) or not name or name in result:
                raise ValueError("invalid or duplicate declaration")
            if not isinstance(deps, list) or not all(isinstance(d, str) and d for d in deps):
                raise ValueError("invalid dependencies")
            result[name] = {
                "type": _digest(row["type"]),
                "value": None if value is None else _digest(value),
                "deps": sorted(set(deps)),
            }
        for name, row in result.items():
            for dep in row["deps"]:
                if dep not in result:
                    raise ValueError(f"{name} references missing declaration {dep}")
    except (KeyError, TypeError, ValueError) as exc:
        raise RuntimeError(f"Invalid Lean declaration output: {exc}") from exc
    return dict(sorted(result.items()))
