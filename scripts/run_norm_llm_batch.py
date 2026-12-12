#!/usr/bin/env python3
"""Concurrent LLM Batch Norm-IR Extractor wired directly into norm_batch.py Fail-Closed gates.

Reads pinned PRC statutes, dispatches concurrent extraction requests to any OpenAI-compatible
LLM endpoint configured via environment variables (zero hardcoded secrets), validates every
returned `cnlaw.norm.v1` JSONL line through `scripts/norm_batch.py` (exact path, verbatim
substring quote, and dated validity check), and emits accepted/rejected reports + Lean 4 proofs.

Environment variables (when running live LLM batch extraction):
  NORM_LLM_API_KEY   : API key for your provider (OpenAI / DeepSeek / Gemini OpenAI-compat / vLLM)
  NORM_LLM_BASE_URL  : Base URL (default: https://api.openai.com/v1)
  NORM_LLM_MODEL     : Model identifier (default: gpt-4.1-mini)

Can also run in `--validate-only <jsonl>` mode with zero network/API keys to verify offline or
agent-extracted `cnlaw.norm.v1` batches and emit Lean 4 coverage proofs.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import sys
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from norm_batch import KINDS, SCHEMA, compile_lines, render_lean  # noqa: E402
from norm_sources import CorpusIndex  # noqa: E402

PROMPT_VERSION = "cnlaw-norm-extract-v1.0"
SYSTEM_PROMPT = f"""You are a strict PRC statutory norm extractor for Lean 4 formalization.
Given one official PRC statutory article (with its exact corpus id, sha256, article number,
paragraph numbers, and verbatim Chinese text), extract every distinct normative rule as a JSON
array of objects matching schema `{SCHEMA}`.

STRICT ANTI-HALLUCINATION RULES:
1. Keep all structural keys in ASCII English, and keep `who`, `what`, `when`, `amt`, `scope`,
   `cond`, `exc`, `external_facts`, and `quote` in original verbatim Chinese (NEVER translate
   Chinese statutory terms into invented English).
2. `quote` MUST be an EXACT contiguous verbatim substring copied character-for-character from
   the paragraph text provided. Do not alter punctuation or whitespace.
3. `kind` MUST be one of: {", ".join(sorted(KINDS))}.
4. `source` MUST be `{{"corpus": ..., "sha256": ..., "article": int, "path": [para_no]}}` (add
   `"suffix": int` only for inserted articles like 第X条之一).
5. `refs` MUST be `[]` unless citing a verified target position present in the provided catalog.
6. Return ONLY a valid JSON object: `{{"rules": [ ... ]}}`."""


def call_openai_compat(base_url: str, api_key: str, model: str, user_prompt: str) -> list[dict[str, Any]]:
    payload = json.dumps({
        "model": model,
        "temperature": 0.0,
        "response_format": {"type": "json_object"},
        "messages": [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": user_prompt},
        ],
    }).encode("utf-8")
    req = urllib.request.Request(
        base_url.rstrip("/") + "/chat/completions",
        data=payload,
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=90) as resp:
        body = json.loads(resp.read().decode("utf-8"))
    content = body["choices"][0]["message"]["content"]
    parsed = json.loads(content)
    rules = parsed.get("rules", []) if isinstance(parsed, dict) else []
    return [r for r in rules if isinstance(r, dict)]


def run_validate_only(jsonl_path: Path, emit_lean_path: Path | None, report_path: Path | None) -> int:
    index = CorpusIndex()
    raw_lines = jsonl_path.read_text(encoding="utf-8").splitlines()
    result = compile_lines(raw_lines, index)
    if report_path:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    if emit_lean_path:
        emit_lean_path.parent.mkdir(parents=True, exist_ok=True)
        emit_lean_path.write_text(render_lean(result, index), encoding="utf-8", newline="\n")
    counts = result["counts"]
    total = counts["accepted"] + counts["rejected"]
    rate = (counts["accepted"] / total * 100.0) if total else 0.0
    print(f"Fail-Closed Norm Compiler: {counts['accepted']}/{total} accepted ({rate:.1f}%), {counts['rejected']} rejected: {counts['by_reason']}")
    return 0 if counts["accepted"] > 0 and counts["rejected"] == 0 else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validate-only", type=Path, help="Validate an existing cnlaw.norm.v1 JSONL file without API calls")
    parser.add_argument("--corpora", nargs="+", help="Corpus IDs from corpus/manifest.json to extract via LLM API")
    parser.add_argument("--as-of", default="2026-12-12", help="ISO effective date for validity checking")
    parser.add_argument("--workers", type=int, default=8, help="Concurrent API workers")
    parser.add_argument("--out-jsonl", type=Path, help="Output JSONL path")
    parser.add_argument("--out-report", type=Path, help="Output compiler report JSON path")
    parser.add_argument("--emit-lean", type=Path, help="Output Lean 4 coverage proof path")
    args = parser.parse_args()

    if args.validate_only:
        return run_validate_only(args.validate_only, args.emit_lean, args.out_report)

    api_key = os.environ.get("NORM_LLM_API_KEY", "").strip()
    if not api_key:
        print("Error: set NORM_LLM_API_KEY (and optionally NORM_LLM_BASE_URL, NORM_LLM_MODEL) for live API extraction, or use --validate-only.", file=sys.stderr)
        return 2
    base_url = os.environ.get("NORM_LLM_BASE_URL", "https://api.openai.com/v1")
    model = os.environ.get("NORM_LLM_MODEL", "gpt-4.1-mini")

    index = CorpusIndex()
    targets = args.corpora or []
    jobs = []
    for cid in targets:
        if cid not in index.parsed:
            raise ValueError(f"Unknown corpus id: {cid}")
        sha = index.meta[cid]["sha256"]
        for art_no, art in sorted(index.parsed[cid].items(), key=lambda kv: str(kv[0])):
            body = "\n".join(f"[款{p.para_no}] {p.text}" + ("\n" + "\n".join(p.items) if p.items else "") for p in art.paragraphs)
            prompt = (
                f"corpus: {cid}\nsha256: {sha}\nas_of: {args.as_of}\narticle: {art_no}\n"
                f"model: {model}\nprompt: {PROMPT_VERSION}\n\nTEXT:\n{body}"
            )
            jobs.append((cid, art_no, prompt))

    extracted_lines: list[str] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        futs = [pool.submit(call_openai_compat, base_url, api_key, model, pr) for _, _, pr in jobs]
        for fut in concurrent.futures.as_completed(futs):
            for rule in fut.result():
                rule.setdefault("schema", SCHEMA)
                rule.setdefault("model", model)
                rule.setdefault("prompt", PROMPT_VERSION)
                rule.setdefault("as_of", args.as_of)
                rule.setdefault("refs", [])
                extracted_lines.append(json.dumps(rule, ensure_ascii=False))

    out_jsonl = args.out_jsonl or (ROOT / "results" / "norm_pilot" / "extracted.jsonl")
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    out_jsonl.write_text("\n".join(extracted_lines) + "\n", encoding="utf-8", newline="\n")
    return run_validate_only(out_jsonl, args.emit_lean, args.out_report)


if __name__ == "__main__":
    raise SystemExit(main())
