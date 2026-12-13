#!/usr/bin/env python3
"""列出全国库中没有 Norm 的款，供逐款复核。位置缺口本身不能判定抽取错误。

在仓库根目录用 lake build CnLawNational 准备已编译数据，再运行
python3 scripts/national_norm_gaps.py，标准输出为 UTF-8 JSON。程序离线读取每部法律汇总分片的
statute.sections 和 items。输出按 law_id、条号、增设号和款号排序。article 为 0
表示无编号正文。unit_line 是镜像文件中该条或正文单元的起始行，非款的行号。
whole 表示整条无记录，partial 表示仅部分款缺失。空单元单列计数，不产生缺口。
一款内的多条 Norm 只覆盖一个位置。此处不评价 Item.read、语义或引文质量。
输入缺失、编译结果过期、位置重复或不匹配时返回非零退出码，不输出部分清单。
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import ROOT, lean_cmd

INDEX = ROOT / "reports/national_300_skeleton_index.json"


def lean_query(statutes: list[dict]) -> str:
    """Only module identifiers enter Lean source. The indexed order pairs S with N."""
    if not isinstance(statutes, list) or not statutes:
        raise ValueError(f"{INDEX.name}: missing statutes")
    commands = ["import CnLawNormVerify.NationalNormPositions", "open CnLawNormVerify.NationalNormPositions", "#eval emitHeader"]
    seen = set()
    for law in statutes:
        module = law["module"]
        if not re.fullmatch(r"CnLawNational\.S\.[A-Za-z]+\.S[0-9]{3}", module):
            raise ValueError(f"{INDEX.name}: invalid statute module {module!r}")
        if module in seen:
            raise ValueError(f"{INDEX.name}: duplicate module {module}")
        seen.add(module)
        norms = module.replace(".S.", ".N.")
        commands.append(f"#eval positions {module}.statute {norms}.items")
    return "\n".join(commands) + "\n"


def query_compiled(statutes: list[dict]) -> tuple[dict, list[dict]]:
    source = lean_query(statutes)
    for command, data in [("lake build --no-build CnLawNational", None), ("lake build CnLawNormVerify.NationalNormPositions", None), ("lake env lean --stdin", source)]:
        result = subprocess.run(
            lean_cmd(command), input=data, capture_output=True, cwd=ROOT, encoding="utf-8",
        )
        if result.returncode:
            # Successful #eval commands can surround an error with megabytes of JSON.
            diagnostics = [line for line in result.stdout.splitlines() if not line.startswith("{")]
            details = result.stderr + "\n".join(diagnostics[:20])
            raise ValueError(f"{command} failed. Run lake build CnLawNational first.\n{details}")
    try:
        header, *laws = (json.loads(row) for row in result.stdout.splitlines())
    except ValueError as error:
        raise ValueError(f"Invalid Lean position output: {error}") from error
    return header, laws


def check_section(law: dict, sec: dict) -> None:
    base, suffix = sec["article"], sec["suffix"]
    key = f"art{base}" if base else "body"
    if suffix:
        key += f"_{suffix}"
    if (
        sec["id"] != f"{law['law_id']}#{key}"
        or (base == 0) != law["is_unnumbered_body"]
        or (not base and suffix)
    ):
        raise ValueError(f"{law['law_id']}: mismatched section {sec['id']} ({base}, {suffix})")
    path = law["mirror_path"]
    source = sec["source"]
    if not (source == path or source.startswith(path + "/")) or not sec["line"]:
        raise ValueError(f"{sec['id']}: invalid source {sec['source']}:{sec['line']}")
    for number, label in enumerate(sec["paragraphs"], 1):
        if label != str(number):
            raise ValueError(f"{sec['id']}: expected paragraph {number}, found {label!r}")


def report(index: dict, header: dict, laws: list[dict]) -> dict:
    for key in ("pinned_mirror_commit", "as_of_date"):
        if not header[key] or header[key] != index[key]:
            raise ValueError(f"{INDEX.name}: mismatched {key}")
    if not laws or len(laws) != len(index["statutes"]):
        raise ValueError(f"{INDEX.name}: expected {len(index['statutes'])} laws, received {len(laws)}")
    totals = dict(statutes=len(laws), units=0, empty_units=0, paragraphs=0, items=0, norms=0,
                  whole_units=0, whole_paragraphs=0, partial_units=0, partial_paragraphs=0)
    gaps = []
    seen = set()
    for law, compiled in zip(index["statutes"], laws, strict=True):
        law_id = law["law_id"]
        if law_id in seen:
            raise ValueError(f"Duplicate statute {law_id}")
        seen.add(law_id)
        for key in ("law_id", "title_zh", "mirror_path"):
            if not law[key] or law[key] != compiled[key]:
                raise ValueError(f"{law['module']}: mismatched {key} for {law_id}")
        sections = {}
        for sec in compiled["sections"]:
            check_section(law, sec)
            if sec["id"] in sections:
                raise ValueError(f"Duplicate section {sec['id']}")
            sections[sec["id"]] = sec
        paragraphs = sum(len(sec["paragraphs"]) for sec in sections.values())
        if not sections or len(sections) != law["article_count"] or paragraphs != law["paragraph_count"]:
            raise ValueError(f"{law_id}: section or paragraph count differs from {INDEX.name}")
        totals["units"] += len(sections)
        totals["paragraphs"] += paragraphs

        covered = set()
        for section_id, (path, count) in compiled["items"]:
            location = (section_id, path)
            if section_id not in sections or path not in sections[section_id]["paragraphs"]:
                raise ValueError(f"{law_id}: orphan Item at {location}")
            if location in covered:
                raise ValueError(f"Duplicate Item at {location}")
            if count <= 0:
                raise ValueError(f"Item without Norm at {location}")
            covered.add(location)
            totals["norms"] += count
        totals["items"] += len(covered)

        for sec in sections.values():
            paths = sec["paragraphs"]
            if not paths:
                totals["empty_units"] += 1
                continue
            missing = [int(p) for p in paths if (sec["id"], p) not in covered]
            if not missing:
                continue
            kind = "whole" if len(missing) == len(paths) else "partial"
            totals[kind + "_units"] += 1
            totals[kind + "_paragraphs"] += len(missing)
            for paragraph in missing:
                gaps.append(dict(
                    law_id=law_id, title_zh=law["title_zh"], section_id=sec["id"],
                    article=sec["article"], suffix=sec["suffix"], paragraph=paragraph,
                    kind=kind, source=sec["source"], unit_line=sec["line"],
                ))

    for key in ("statutes", "units", "paragraphs", "items", "norms"):
        if totals[key] != header[key]:
            raise ValueError(f"Compiled {key}: expected {header[key]}, found {totals[key]}")
    if totals["statutes"] != header["compiled_statutes"]:
        raise ValueError("S and N index statute counts differ")
    totals["missing_paragraphs"] = len(gaps)
    gaps.sort(key=lambda g: (g["law_id"], g["article"], g["suffix"], g["paragraph"]))
    return dict(pinned_mirror_commit=header["pinned_mirror_commit"], as_of_date=header["as_of_date"],
                totals=totals, gaps=gaps)


def main() -> int:
    argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter).parse_args()
    try:
        index = json.loads(INDEX.read_text(encoding="utf-8"))
        result = report(index, *query_compiled(index["statutes"]))
    except (OSError, KeyError, TypeError, ValueError) as error:
        print(f"national_norm_gaps: {error}", file=sys.stderr)
        return 1
    sys.stdout.buffer.write((json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
