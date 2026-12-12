#!/usr/bin/env python3
"""Fetch, parse, and validate the official State Council administrative regulations catalog.

Source: 国家行政法规库 (Ministry of Justice / Chinese Government Portal)
- Official catalog search page: https://xzfg.moj.gov.cn/search2.html
- Portal host page: https://www.gov.cn/zhengce/xzfgk/
"""

from __future__ import annotations

import argparse
import csv
import html.parser
import re
import sys
import time
import urllib.error
import urllib.request
from datetime import date
from pathlib import Path
from typing import Any

CATALOG_URL = "https://xzfg.moj.gov.cn/search2.html"
PORTAL_URL = "https://www.gov.cn/zhengce/xzfgk/"
AS_OF = "2026-12-12"
FIELDS = [
    "serial",
    "law_id",
    "title",
    "promulgated",
    "effective",
    "history_count",
    "history_dates",
    "detail_url",
]
ISO_DATE_RE = re.compile(r"\d{4}-\d{2}-\d{2}")
LAW_ID_RE = re.compile(r"LawID=(\d+)")


def _normalize_iso_date(text: str) -> str:
    """Extract and validate an ISO YYYY-MM-DD date from text, or return empty string."""
    match = ISO_DATE_RE.search(text)
    if not match:
        return ""
    return date.fromisoformat(match.group(0)).isoformat()


class _SearchPageParser(html.parser.HTMLParser):
    """Deterministic HTML parser for xzfg.moj.gov.cn/search2.html."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.total: int | None = None
        self.page_count: int | None = None
        self.items: list[dict[str, Any]] = []

        self._in_item = False
        self._item_depth = 0
        self._cur: dict[str, Any] | None = None
        self._capture_stack: list[tuple[str, int]] = []
        self._text_buf: list[str] = []
        self._in_title_link = False
        self._title_link_depth = 0

    def _classes(self, attrs: list[tuple[str, str | None]]) -> set[str]:
        for k, v in attrs:
            if k == "class" and v:
                return set(v.split())
        return set()

    def _attr(self, attrs: list[tuple[str, str | None]], name: str) -> str:
        for k, v in attrs:
            if k == name and v is not None:
                return v
        return ""

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag == "input":
            el_id = self._attr(attrs, "id")
            val = self._attr(attrs, "value").strip()
            if el_id == "law-total" and val.isdecimal():
                self.total = int(val)
            elif el_id == "page-count" and val.isdecimal():
                self.page_count = int(val)

        classes = self._classes(attrs)
        if not self._in_item and tag == "li" and "list-item" in classes:
            self._in_item = True
            self._item_depth = 1
            self._cur = {
                "serial": len(self.items) + 1,
                "law_id": "",
                "title": "",
                "promulgated": "",
                "effective": "",
                "history_dates": [],
                "detail_url": "",
            }
            return

        if not self._in_item or self._cur is None:
            return

        if tag not in {"input", "img", "br", "hr", "meta", "link"}:
            self._item_depth += 1

        if "title" in classes and tag == "div":
            self._capture_stack.append(("title_div", self._item_depth))
        elif tag == "a" and self._capture_stack and self._capture_stack[-1][0] == "title_div":
            href = self._attr(attrs, "href").strip()
            if href and not self._cur["detail_url"]:
                self._cur["detail_url"] = href
                m = LAW_ID_RE.search(href)
                if m:
                    self._cur["law_id"] = m.group(1)
            self._in_title_link = True
            self._title_link_depth = self._item_depth
            self._text_buf = []
        elif tag == "li" and "publish-date" in classes:
            self._capture_stack.append(("publish", self._item_depth))
            self._text_buf = []
        elif tag == "li" and "implemented-date" in classes:
            self._capture_stack.append(("implemented", self._item_depth))
            self._text_buf = []
        elif "incident-record" in classes:
            dt = _normalize_iso_date(self._attr(attrs, "data-time"))
            if dt:
                self._cur["history_dates"].append(dt)

    def handle_endtag(self, tag: str) -> None:
        if not self._in_item or self._cur is None:
            return

        if self._in_title_link and tag == "a" and self._item_depth == self._title_link_depth:
            self._cur["title"] = " ".join("".join(self._text_buf).split())
            self._in_title_link = False
            self._text_buf = []

        if self._capture_stack and self._item_depth == self._capture_stack[-1][1]:
            kind, _ = self._capture_stack.pop()
            raw = " ".join("".join(self._text_buf).split())
            if kind == "publish" and raw:
                self._cur["promulgated"] = _normalize_iso_date(raw)
            elif kind == "implemented" and raw:
                self._cur["effective"] = _normalize_iso_date(raw)
            self._text_buf = []

        self._item_depth -= 1
        if self._item_depth == 0:
            hd: list[str] = self._cur["history_dates"]
            self._cur["history_count"] = str(len(hd))
            self._cur["history_dates"] = ";".join(hd)
            if self._cur["title"] and self._cur["law_id"]:
                self.items.append(self._cur)
            self._in_item = False
            self._cur = None

    def handle_data(self, data: str) -> None:
        if self._in_title_link or (
            self._capture_stack and self._capture_stack[-1][0] in {"publish", "implemented"}
        ):
            self._text_buf.append(data)


def parse_search_page(html: str) -> tuple[int, int, list[dict[str, Any]]]:
    """Parse one search2.html page and return ``(total, page_count, items)``."""
    parser = _SearchPageParser()
    parser.feed(html)
    parser.close()
    if parser.total is None or parser.page_count is None:
        raise ValueError("Missing #law-total or #page-count in MOJ search page HTML")
    return parser.total, parser.page_count, parser.items


def _fetch_url(url: str, *, retries: int = 3, timeout: float = 15.0) -> str:
    last_err: Exception | None = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": "lean-cn-law-catalog-reconciler/1.0"},
            )
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8", errors="replace")
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            last_err = exc
            if attempt + 1 < retries:
                time.sleep(0.5 * (attempt + 1))
    raise RuntimeError(f"Failed to fetch {url}: {last_err}") from last_err


def fetch_all_pages(*, delay_s: float = 0.15) -> tuple[int, list[dict[str, Any]]]:
    """Fetch all paginated currently-in-force regulations from xzfg.moj.gov.cn."""
    first_html = _fetch_url(f"{CATALOG_URL}?PageIndex=1")
    total, page_count, page1_items = parse_search_page(first_html)
    all_rows: list[dict[str, Any]] = list(page1_items)
    for page in range(2, page_count + 1):
        if delay_s > 0:
            time.sleep(delay_s)
        html = _fetch_url(f"{CATALOG_URL}?PageIndex={page}")
        page_total, _, items = parse_search_page(html)
        if page_total != total:
            raise ValueError(f"Catalog total changed mid-fetch on page {page}: {page_total} != {total}")
        all_rows.extend(items)

    for idx, row in enumerate(all_rows, 1):
        row["serial"] = str(idx)
    validate_catalog(all_rows, expected_total=total)
    return total, all_rows


def validate_catalog(rows: list[dict[str, Any]], expected_total: int | None = None) -> None:
    """Validate structural integrity of an MOJ administrative regulations catalog snapshot."""
    if not rows:
        raise ValueError("MOJ catalog cannot be empty")
    if expected_total is not None and len(rows) != expected_total:
        raise ValueError(f"Expected {expected_total} MOJ catalog rows, got {len(rows)}")
    seen_ids: set[str] = set()
    for idx, row in enumerate(rows, 1):
        if int(row["serial"]) != idx:
            raise ValueError(f"Non-contiguous serial at index {idx}: {row['serial']!r}")
        law_id = str(row["law_id"]).strip()
        if not law_id.isdecimal():
            raise ValueError(f"Invalid law_id at serial {idx}: {law_id!r}")
        if law_id in seen_ids:
            raise ValueError(f"Duplicate law_id in MOJ catalog: {law_id}")
        seen_ids.add(law_id)
        if not str(row["title"]).strip():
            raise ValueError(f"Blank title at serial {idx}")
        for col in ("promulgated", "effective"):
            val = str(row.get(col, "")).strip()
            if val:
                date.fromisoformat(val)


def write_moj_catalog(path: Path, rows: list[dict[str, Any]]) -> None:
    """Write normalized MOJ catalog CSV with UTF-8 encoding and LF newlines."""
    validate_catalog(rows)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS, lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({k: row.get(k, "") for k in FIELDS})


def load_moj_catalog(path: Path) -> list[dict[str, str]]:
    """Load and validate an MOJ administrative regulations catalog CSV."""
    with path.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    validate_catalog(rows)
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="Fetch live catalog from xzfg.moj.gov.cn")
    parser.add_argument("--from-html-dir", type=Path, help="Parse saved page_*.html files offline")
    parser.add_argument("--output", type=Path, help="Output CSV path")
    parser.add_argument("--check", type=Path, help="Validate an existing CSV catalog file")
    args = parser.parse_args()

    if args.check:
        rows = load_moj_catalog(args.check)
        print(f"MOJ catalog valid: {len(rows)} entries in {args.check.as_posix()}")
        return 0

    if args.from_html_dir:
        pages = sorted(args.from_html_dir.glob("*.html"))
        if not pages:
            raise ValueError(f"No HTML files found in {args.from_html_dir}")
        all_rows: list[dict[str, Any]] = []
        expected_total: int | None = None
        for p in pages:
            total, _, items = parse_search_page(p.read_text(encoding="utf-8"))
            if expected_total is None:
                expected_total = total
            all_rows.extend(items)
        for idx, row in enumerate(all_rows, 1):
            row["serial"] = str(idx)
        validate_catalog(all_rows, expected_total=expected_total)
        if args.output:
            write_moj_catalog(args.output, all_rows)
            print(f"Wrote {len(all_rows)} rows to {args.output.as_posix()}")
        else:
            print(f"Parsed {len(all_rows)} rows offline")
        return 0

    if args.fetch:
        total, rows = fetch_all_pages()
        out = args.output or Path("corpus/catalog/moj_xzfg_20261212.csv")
        write_moj_catalog(out, rows)
        print(f"Fetched {total} entries from {CATALOG_URL} -> {out.as_posix()}")
        return 0

    parser.print_help()
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))
