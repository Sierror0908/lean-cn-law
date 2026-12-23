"""按固定镜像核对全国规范库中达到旧抽取上限的字段，只读输出 JSON。

python scripts/national_norm_limits.py --mirror /path/to/china-law
见 docs/tooling/national-norm-limits.md。长度相等和前六项吻合都不能证明历史截断。
"""

import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path

import national_norm_review as review
import numeric_rule_trace as numeric
from china_law_mirror import PINNED_COMMIT
from compile_national_norms import NUMERIC_SIGNAL_RE, format_norm_expr, render_statute_norms
from national_norm_extract import art_key, norm_ws, para_full_text, validate_norm
from parsers import ITEM_RE, parse_cn_numeral

ROOT = Path(__file__).resolve().parents[1]
# national_norm_extract.validate_norm at 1c6b5c83, before #1213.
LIMITS = {
    "who": 160,
    "what": 300,
    "cond": 180,
    "exc": 180,
    "when": 120,
    "amt": 180,
    "scope": 120,
    "quote": 220,
}
LIST_LIMIT = 6
# Reject malformed ordinals such as 一一 even if the numeral parser reads them as 1.
ORDINAL = re.compile(r"[一二三四五六七八九]|[二三四五六七八九]?十[一二三四五六七八九]?")
KIND = re.compile(r"⟨\.(\w+), ")
ITEM = re.compile(
    r"def i_\d+ : Item := ⟨⟨(CnLawNational\.S\.\w+\.S\d+)\.s_(\d+(?:_\d+)?), "
    r'"(\d+)", some \d+⟩, \[(.*)\], true⟩'
)


def compare_list(values, items):
    """Only compare separate, consecutively numbered items, without paraphrase."""
    if len(items) < len(values) or not values:
        return {"status": "review"}
    bodies = []
    for i, item in enumerate(items, 1):
        label = ITEM_RE.match(item)
        if not label:
            return {"status": "review"}
        number = label[1] or label[2]
        if (
            not ORDINAL.fullmatch(number)
            or parse_cn_numeral(number) != i
            or "\n" in item
            or item[-1] not in "；。"
            or not item[label.end() : -1].strip()
        ):
            return {"status": "review"}
        bodies.append(item[label.end() : -1])
    if bodies[: len(values)] != values:
        return {"status": "review"}
    tail = bodies[len(values) :]
    return {"status": "prefix" if tail else "complete", "remaining_items": tail}


def signals(rule, paragraph):
    for field, limit in LIMITS.items():
        value = rule[field]
        many = field in ("cond", "exc")
        if many and len(value) == LIST_LIMIT:
            yield dict(
                field=field,
                unit="items",
                limit=LIST_LIMIT,
                **compare_list(value, paragraph.items),
            )
        for i, text in enumerate(value if many else [value], 1):
            if len(text) == limit:
                full = paragraph.text + "".join(paragraph.items)
                status = (
                    "whole_paragraph" if norm_ws(text) == norm_ws(full) else "review"
                )
                yield {
                    "field": field,
                    "unit": "characters",
                    "limit": limit,
                    "item": i if many else None,
                    "status": status,
                }


def parse_rules(raw):
    """Read the generator's tuple syntax. Never split on delimiters inside strings."""
    decoder = json.JSONDecoder()
    rules = []
    pos = 0
    while pos < len(raw):
        kind = KIND.match(raw, pos)
        if not kind:
            raise ValueError("expected a generated Norm")
        pos = kind.end()
        rule = {"kind": kind[1]}
        for field in (
            "who",
            "what",
            "cond",
            "exc",
            "when",
            "amt",
            "scope",
            "refs",
            "quote",
        ):
            rule[field], pos = decoder.raw_decode(raw, pos)
            separator = "⟩" if field == "quote" else ", "
            if not raw.startswith(separator, pos):
                raise ValueError(f"invalid separator after {field}")
            pos += len(separator)
        if rule.pop("refs") != []:
            raise ValueError("unexpected references")
        rules.append(rule)
        if pos < len(raw):
            if not raw.startswith(", ", pos):
                raise ValueError("invalid rule separator")
            pos += 2
    if not rules or ", ".join(map(format_norm_expr, rules)) != raw:
        raise ValueError("generated Norm does not round-trip")
    return rules


def read_rules(root, laws):
    grouped = defaultdict(list)
    positions = set()
    for path in sorted((root / "CnLawNational/N").rglob("*.lean")):
        for line_no, line in enumerate(
            path.read_text(encoding="utf-8").splitlines(), 1
        ):
            if not line.startswith("def i_"):
                continue
            location = f"{path.relative_to(root).as_posix()}#L{line_no}"
            match = ITEM.fullmatch(line)
            if not match or match[1] not in laws:
                raise ValueError(f"unsupported item at {location}")
            lid = laws[match[1]]["law_id"]
            key = lid, match[2], int(match[3])
            if key in positions:
                raise ValueError(f"duplicate position at {location}")
            positions.add(key)
            for rank, fields in enumerate(parse_rules(match[4]), 1):
                rule = dict(law_id=lid, article=key[1], para=key[2], **fields)
                grouped[lid].append((location, rank, rule))
    return grouped, len(positions)


def catalog_key(row):
    # Earlier exports omit scope. Preserve all other values and list order.
    return (
        row["law_id"],
        row["article"],
        row["para"],
        row["kind"],
        row["who"],
        row["what"],
        tuple(row["cond"]),
        tuple(row["exc"]),
        row["when"],
        row["amt"],
        row["quote"],
    )


def catalog_links(records, rules):
    # 8d938deba introduced both scope export and whitespace-normalized quotes.
    # The compiler writes a single generation per batch, including empty scopes.
    records = list(records)
    formats = {"scope" in record["rule"] for record in records}
    if len(formats) > 1:
        raise ValueError("mixed catalog export formats")
    normalize_quotes = True in formats
    by_key = defaultdict(list)
    expected = set()
    for location, rank, rule in rules:
        by_key[catalog_key(rule)].append((location, rank, rule["scope"]))
        quote = norm_ws(rule["quote"]) if normalize_quotes else rule["quote"]
        if rule["kind"] == "penalty" or NUMERIC_SIGNAL_RE.search(rule["amt"] + quote):
            expected.add((location, rank))
    result = {}
    for record in records:
        entry = record["rule"]
        matches = [
            (loc, rank)
            for loc, rank, scope in by_key[catalog_key(entry)]
            if "scope" not in entry or scope == entry["scope"]
        ]
        if len(matches) != 1 or matches[0] in result:
            raise ValueError(
                f"unmatched or ambiguous catalog line {record['catalog_lines']}"
            )
        result[matches[0]] = {
            "lines": record["catalog_lines"],
            "includes_scope": "scope" in entry,
        }
    if result.keys() != expected:
        missing = sorted(expected - result.keys())
        extra = sorted(result.keys() - expected)
        raise ValueError(
            f"catalog membership mismatch: missing={missing[:1]}, extra={extra[:1]}"
        )
    return result


def inspect_law(mirror, law, sources, rows, links):
    articles = {
        art_key(a.article_no): a for a in review.load_law(mirror, law, sources).values()
    }
    norms = []
    found = []
    for loc, rank, rule in rows:
        clean, error = validate_norm(rule, law["law_id"], articles)
        if error or any(clean[k] != v for k, v in rule.items()):
            raise ValueError(
                f"invalid stored rule at {loc}, rule {rank}: {error or 'value drift'}"
            )
        norms.append(rule)
        article = articles[rule["article"]]
        paragraph = article.paragraphs[rule["para"] - 1]
        flags = list(signals(rule, paragraph))
        if not flags:
            continue
        data = review.pinned_source_bytes(mirror, PINNED_COMMIT, article.source_file)
        found.append(
            {
                "rule": rule,
                "title": law["title_zh"],
                "effective_date": law["effective_date"],
                "lean": loc,
                "rank": rank,
                "signals": flags,
                "numeric": links.get((loc, rank)),
                "source": article.source_file,
                "source_line": paragraph.line_no,
                "source_sha256": sha256(data).hexdigest(),
                "paragraph": para_full_text(article, rule["para"]),
            }
        )
    # Also check which definitions actually belong to the statute's item list.
    files, _, _ = render_statute_norms(law, articles, norms)
    for relative, expected in files.items():
        if (ROOT / relative).read_bytes() != expected.encode("utf-8"):
            raise ValueError(f"generated module does not round-trip: {relative}")
    return found


def audit(mirror):
    index = review.read_json(numeric.INDEX)
    coverage = review.read_json(numeric.COVERAGE)
    catalog = review.read_json(ROOT / "corpus/catalog/mirror_8cfb75c.json")
    if (
        index["pinned_mirror_commit"] != PINNED_COMMIT
        or catalog["commit"] != PINNED_COMMIT
    ):
        raise ValueError("unexpected mirror version")
    with numeric.CATALOG.open(encoding="utf-8") as lines:
        records, diagnostics = numeric.trace_export(index, coverage, lines)
    if diagnostics:
        raise ValueError(f"invalid numeric catalog: {diagnostics[0]}")
    sources = {s["path"]: s for s in catalog["instruments"]}
    laws = {m["module"]: m for m in index["statutes"]}
    if len(laws) != len(index["statutes"]) or len(sources) != len(
        catalog["instruments"]
    ):
        raise ValueError("duplicate module or mirror path")
    review.check_checkout(
        mirror, PINNED_COMMIT, [m["mirror_path"] for m in laws.values()]
    )
    grouped, positions = read_rules(ROOT, laws)
    rules = [row for group in grouped.values() for row in group]
    totals = coverage["totals"]
    if (
        positions != totals["paragraphs_covered"]
        or len(rules) != totals["norms_compiled"]
        or len(grouped) != totals["statutes_with_norms"]
        or dict(Counter(n["kind"] for _, _, n in rules)) != coverage["by_kind"]
    ):
        raise ValueError("rule inventory disagrees with coverage report")
    links = catalog_links(records.values(), rules)
    results = []
    for law in index["statutes"]:
        results.extend(inspect_law(mirror, law, sources, grouped[law["law_id"]], links))
    statuses = Counter(
        s["status"] for row in results for s in row["signals"] if s["unit"] == "items"
    )
    remaining = sum(
        len(s.get("remaining_items", [])) for row in results for s in row["signals"]
    )
    chars = [
        row for row in results if any(s["unit"] == "characters" for s in row["signals"])
    ]
    return {
        "pinned_mirror_commit": PINNED_COMMIT,
        "as_of_date": index["as_of_date"],
        "rules_scanned": len(rules),
        "flagged_rules": len(results),
        "list_status": dict(statuses),
        "character_limit_rules": len(chars),
        "numeric_matches": sum(bool(r["numeric"]) for r in results),
        "remaining_items": remaining,
        "records": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = audit(args.mirror.resolve())
    except (ValueError, OSError, KeyError, TypeError, IndexError) as error:
        print(f"national_norm_limits: {error}", file=sys.stderr)
        return 1
    print(json.dumps(report, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
