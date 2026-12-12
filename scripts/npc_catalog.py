"""Rebuild the dated NPC catalogue from its PDF text and an official dated table."""
import argparse
import csv
from datetime import date, datetime
from pathlib import Path
import re
import sys

from court_sources import official_paragraphs

AS_OF = "2026-03-12"
DEPARTMENTS = {"宪法": 1, "宪法相关法": 56, "民法商法": 24, "行政法": 81, "经济法": 68,
               "社会法": 30, "生态环境法": 36, "刑法": 4, "诉讼与非诉讼程序法": 10}
FIELDS = ["department", "serial", "title", "history", "related", "effective", "repeal"]

# These three resolutions have the Fifth NPC's session number in the
# dated table but use the standing committee's short name in the PDF.
TITLES_WITH_SESSION = {
    "关于批准《国务院关于老干部离职休养的暂行规定》的决议",
    "关于批准《广东省经济特区条例》的决议",
    "关于批准《国务院关于职工探亲待遇的规定》的决议",
}


# The PDF places the same page footnote on pp. 27 and 28. The ten titles
# are confirmed by Article 1242 of the Ecological and Environmental Code.
REPEAL_NOTE = "“*”表示该法律将于2026年8月15日废止"
AUGUST_REPEALS = {
    "中华人民共和国" + title for title in (
        "环境保护法", "环境影响评价法", "海洋环境保护法", "大气污染防治法", "水污染防治法",
        "土壤污染防治法", "固体废物污染环境防治法", "噪声污染防治法", "放射性污染防治法", "清洁生产促进法",
    )
}


def compact(text):
    return "".join(text.split()).replace("(", "（").replace(")", "）")

def effective_dates(html):
    """The supplementary government table gives full dates where the NPC prints only years."""
    lines = official_paragraphs(html, "id:xilan_cont")
    if not any("2026年3月12日" in compact(s) for s in lines[:3]):
        raise ValueError("unexpected date for the supplementary table")
    result = {}
    for i, text in enumerate(lines):
        if not text.isdecimal() or i + 3 >= len(lines):
            continue
        title, promulgated, effective = lines[i+1:i+4]
        if not re.fullmatch(r"[0-9]{4}\.[0-9]{1,2}\.[0-9]{1,2}", promulgated):
            continue
        key = compact(title).removesuffix("【北大法宝整理版】")
        key = re.sub(r"（\d{4}(?:年?(?:修订|修正|修正本|修订本))?）$", "", key)
        prefix = "第五届全国人民代表大会常务委员会"
        if key.startswith(prefix) and key[len(prefix):] in TITLES_WITH_SESSION:
            key = key.removeprefix("第五届")
        if key in result:
            raise ValueError(f"duplicate dated title: {key}")
        try:
            result[key] = datetime.strptime(effective, "%Y.%m.%d").date().isoformat()
        except ValueError as error:
            raise ValueError(f"invalid effective date for {key}: {effective!r}") from error
    return result

def records(pdf_text, dated):
    """Retain attachments and amendment notes within the numbered parent record."""
    paragraphs = [compact(l) for l in pdf_text.splitlines() if l.strip()]
    if "现行有效法律目录（310件）" not in paragraphs or not any("截至2026年3月12日" in s for s in paragraphs[:5]):
        raise ValueError("unrecognised NPC catalogue snapshot")
    if REPEAL_NOTE not in paragraphs:
        raise ValueError("missing 2026 repeal note in the dated catalogue")
    rows = []
    group = None
    for line in paragraphs:
        if line == REPEAL_NOTE:
            continue
        line = line.replace("*", "")
        if not line or line.isdecimal():
            continue  # printed page number
        heading = re.fullmatch(r"(.+)（(\d+)件）", line)
        if heading and heading[1] in DEPARTMENTS:
            group = heading[1]
            if int(heading[2]) != DEPARTMENTS[group]:
                raise ValueError(f"unexpected subtotal: {group}")
            continue
        if line.startswith("中华人民共和国宪法（"):
            group = "宪法"
            rows.append([group, 1, [line]])
            continue
        start = re.match(r"^(\d+)[．.](.*)$", line)
        if start and group:
            rows.append([group, int(start[1]), [start[2]]])
        elif rows:
            rows[-1][2].append(line)

    result = []
    for group, serial, lines in rows:
        # Parenthetical dates mark the end of the title. Other title parentheses
        # (e.g. a trial measure) are part of its identity.
        text = "".join(lines)
        history = re.search(r"（\d{4}年", text)
        if not history:
            raise ValueError(f"missing publication history for {group} {serial}")
        title = text[:history.start()]
        end = text.index("）", history.start()) + 1
        result.append(dict(department=group, serial=serial, title=title,
                           history=text[history.start():end], related=text[end:],
                           effective=dated.get(title, ""),
                           repeal="2026-08-15" if title in AUGUST_REPEALS else ""))
    validate(result)
    return result

def validate(rows):
    if len({r["title"] for r in rows}) != len(rows):
        raise ValueError("duplicate official title")
    expected = {r["title"] for r in rows if r["department"] == "生态环境法" and 27 <= int(r["serial"]) <= 36}
    if expected != AUGUST_REPEALS or any(r["repeal"] != ("2026-08-15" if r["title"] in expected else "") for r in rows):
        raise ValueError("repeal note does not match the ten catalogue entries")
    for name, count in DEPARTMENTS.items():
        serials = [int(r["serial"]) for r in rows if r["department"] == name]
        if serials != list(range(1, count + 1)):
            raise ValueError(f"missing, duplicated or unordered entries in {name}")
    if len(rows) != sum(DEPARTMENTS.values()):
        raise ValueError("unexpected catalogue size")
    # The supplementary table covers this entire snapshot. Only the separate
    # mirror can legitimately lack a date when producing the comparison.
    for row in rows:
        value = row.get("effective")
        try:
            canonical = date.fromisoformat(value).isoformat()
        except (TypeError, ValueError) as error:
            raise ValueError(f"missing or invalid effective date for {row['title']}: {value!r}") from error
        if value != canonical:
            raise ValueError(f"noncanonical effective date for {row['title']}: {value!r}")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf_text", type=Path, help="UTF-8 text from the March 2026 NPC PDF")
    parser.add_argument("dated_html", type=Path, help="Yuanjiang official supplementary table")
    args = parser.parse_args()
    rows = records(args.pdf_text.read_text(encoding="utf-8"),
                   effective_dates(args.dated_html.read_text(encoding="utf-8")))
    writer = csv.DictWriter(sys.stdout, fieldnames=FIELDS, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)

if __name__ == "__main__":
    main()
