"""Optional declaration fingerprints from a freshly built CnLaw environment."""

from __future__ import annotations

import hashlib
import json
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


def collect(theorems: list[str]) -> dict[str, dict]:
    """Return resolved public theorems and their project dependency closure.

    Rebuild the project first. Missing roots are absent; incomplete dependency
    graphs and extractor errors must never be treated as an empty result.
    """
    if not theorems:
        return {}
    proc = subprocess.run(
        lean_cmd(f"lake build CnLaw </dev/null >&2 && lake env lean --run {EXTRACTOR}"),
        cwd=ROOT, input=json.dumps(sorted(set(theorems)), ensure_ascii=False),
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
