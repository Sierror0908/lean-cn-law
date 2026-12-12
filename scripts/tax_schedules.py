"""Reproduce the statutory schedules and check their link to the Lean tax model."""
import re

from court_sources import OfficialSource


SCHEDULE_TITLES = ("个人所得税税率表一（综合所得适用）", "个人所得税税率表二（经营所得适用）")
SCHEDULE_SOURCE = OfficialSource(
    url="https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3517131.html",
    start_marker=SCHEDULE_TITLES[0],
    end_marker="（注：本表所称全年应纳税所得额",
    body_selector="class:c_content",
    expected_text_sha256="817da5954f63021c30539fe318a0aa69fd4077e383bd13e9b2f26c69b6662ecd",
    mark_headings=False,
)


def with_official_schedules(mirror: str, official_appendix: str) -> str:
    """Keep the mirrored articles and attach the pinned official schedules and notes."""
    body, marker, _ = mirror.partition(SCHEDULE_TITLES[0])
    if not marker:
        raise ValueError("Missing start of Individual Income Tax Law schedules in mirror")
    blocks = official_appendix.rstrip("\n").split("\n\n")
    for title, count in zip(SCHEDULE_TITLES, (7, 5)):
        start = blocks.index(title) + 1
        stop = start + 3 * (count + 1)
        if blocks[start:start + 3] != ["级数", "全年应纳税所得额", "税率（%）"]:
            raise ValueError(f"Unexpected schedule header: {title}")
        lines = []
        for index in range(start, stop, 3):
            lines.append("| " + " | ".join(blocks[index:index + 3]) + " |")
        lines.insert(1, "|---|---|---|")
        blocks[start:stop] = ["\n".join(lines)]
    return body + "\n\n".join(blocks) + "\n"


def schedule_brackets(corpus: str, title: str, count: int) -> list[tuple[int | None, int]]:
    """Read yuan thresholds and percentage rates, checking that brackets are contiguous."""
    if corpus.count(title) != 1:
        raise ValueError(f"Expected exactly one schedule: {title}")
    rows = corpus.split(title + "\n\n", 1)[1].split("\n\n", 1)[0].splitlines()
    if len(rows) != count + 2 or rows[:2] != [
        "| 级数 | 全年应纳税所得额 | 税率（%） |", "|---|---|---|"
    ]:
        raise ValueError(f"Invalid schedule: {title}")
    brackets = []
    previous = 0
    for n, row in enumerate(rows[2:], start=1):
        cells = re.fullmatch(rf"\| {n} \| ([^|]+) \| ([0-9]+) \|", row)
        if not cells:
            raise ValueError(f"Invalid row {n}: {row}")
        wording, rate = cells.groups()
        if n == count:
            if wording != f"超过{previous}元的部分":
                raise ValueError(f"Unexpected final bracket: {wording}")
            upper = None
        else:
            pattern = r"不超过([0-9]+)元的" if n == 1 else rf"超过{previous}元至([0-9]+)元的部分"
            bound = re.fullmatch(pattern, wording)
            if not bound or int(bound[1]) <= previous:
                raise ValueError(f"Non-contiguous bracket: {wording}")
            upper = previous = int(bound[1])
        brackets.append((upper, int(rate)))
    return brackets


def comprehensive_schedule_check(corpus: str) -> str:
    """Lean checks the entire quick-tax function against a formula derived from Schedule I."""
    brackets = schedule_brackets(corpus, SCHEDULE_TITLES[0], 7)
    # There is currently no Lean business-income tax function. Validate Schedule II's shape.
    schedule_brackets(corpus, SCHEDULE_TITLES[1], 5)
    clauses = []
    lower_fen = previous_rate = deduction = 0
    for upper_yuan, rate in brackets:
        deduction += lower_fen * (rate - previous_rate) // 100
        tax = f"(x * {rate}) / 100" + (f" - {deduction}" if deduction else "")
        if upper_yuan is None:
            clauses.append(tax)
        else:
            lower_fen = upper_yuan * 100
            clauses.append(f"if x ≤ {lower_fen} then {tax} else")
        previous_rate = rate
    return ("import CnLaw.Semantics.Economic.Taxation.IncomeTax\n"
            "open CnLaw.Semantics.IncomeTax\n"
            "example (x : Nat) : comprehensiveTaxQuickFen x =\n    "
            + "\n    ".join(clauses) + " := by rfl\n")
