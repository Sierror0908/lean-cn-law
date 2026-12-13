"""Shared syntax for numerical comparison candidates, not a legal interpretation."""
from dataclasses import dataclass
from fractions import Fraction
import re

CN_DIG = {
    "零": 0, "〇": 0, "一": 1, "二": 2, "两": 2,
    "三": 3, "四": 4, "五": 5, "六": 6, "七": 7, "八": 8, "九": 9,
}

CN_UNIT = {"十": 10, "百": 100, "千": 1000, "万": 10000, "亿": 100000000}

CN_N = r"[一二三四五六七八九十百千万亿两零〇0-9]+(?:\.[0-9]+|点[零一二三四五六七八九]+)?"

CN_INT_N = r"[一二三四五六七八九十百千万亿两零〇0-9]+"

def parse_cn_number(text: str) -> Fraction | None:
    """Parse exact numerals; reject ambiguous or malformed unit combinations."""
    s = text.strip()
    if not s or any(ch.isspace() for ch in s):
        return None
    if re.fullmatch(r"\d+(?:\.\d+)?", s):
        return Fraction(s)
    m = re.fullmatch(r"(\d+(?:\.\d+)?)(万亿|十|百|千|万|亿)", s)
    if m:
        scale = CN_UNIT["万"] * CN_UNIT["亿"] if m[2] == "万亿" else CN_UNIT[m[2]]
        return Fraction(m[1]) * scale
    if "点" in s:
        left, right = s.split("点", 1)
        if "." in left or not right or any(ch not in CN_DIG or ch == "两" for ch in right):
            return None
        left_val = parse_cn_number(left)
        if left_val is None:
            return None
        digits = 0
        for ch in right:
            digits = digits * 10 + CN_DIG[ch]
        return left_val + Fraction(digits, 10 ** len(right))

    def positional(part: str) -> int | None:
        if not part or any(ch not in CN_DIG for ch in part):
            return None
        if len(part) > 1 and "两" in part:
            return None
        value = 0
        for ch in part:
            value = value * 10 + CN_DIG[ch]
        return value

    def small(part: str) -> int | None:
        """A digit string or a descending ten/hundred/thousand section."""
        value = positional(part)
        if value is not None:
            return value
        if len(part) == 2 and part[0] in ("零", "〇") and part[1] in ("十", "百", "千"):
            return 0
        total, previous = 0, 10000
        pending = None
        zero = False
        for i, ch in enumerate(part):
            if ch in CN_DIG:
                digit = CN_DIG[ch]
                if digit == 0:
                    if total == 0 or pending is not None or zero:
                        return None
                    zero = True
                else:
                    if pending is not None:
                        return None
                    pending = digit
            elif ch in ("十", "百", "千"):
                unit = CN_UNIT[ch]
                if pending is None:
                    if i != 0 or ch != "十":
                        return None
                    pending = 1
                if unit >= previous or (zero and unit * 10 >= previous):
                    return None
                total += pending * unit
                previous, pending, zero = unit, None, False
            else:
                return None
        if zero and (pending is None or previous == 10):
            return None
        # A bare final digit after 百/千 is colloquially ambiguous without 零.
        if pending is not None and previous > 10 and not zero:
            return None
        return total + (pending if pending is not None else 0)

    def grouped(part: str, units: tuple[str, ...]) -> int | None:
        """Split on 亿 before 万; a left 万 section scales with 亿."""
        if not part:
            return None
        if not units:
            return small(part)
        unit, rest = units[0], units[1:]
        if unit not in part:
            return grouped(part, rest)
        if part.count(unit) != 1:
            return None
        left, right = part.split(unit)
        scale = CN_UNIT[unit]
        high = grouped(left, rest)
        if high is None or high >= scale:
            return None
        if not right:
            return high * scale
        # A zero high section cannot introduce a nonzero additive tail.
        if high == 0:
            return None
        marked = right[0] in ("零", "〇")
        if marked:
            right = right[1:]
        if not right or right[0] in ("零", "〇"):
            return None
        low = grouped(right, rest)
        if low is None or not 0 < low < scale:
            return None
        if marked and low >= scale // 10:
            return None
        # A digit-only additive tail must be a single, zero-marked ones digit.
        if positional(right) is not None and (not marked or len(right) != 1):
            return None
        return high * scale + low

    value = grouped(s, ("亿", "万"))
    return Fraction(value) if value is not None else None

def comparison_patterns(val_re: str) -> tuple[tuple[str, str], ...]:
    """Pair the existing scanner's boundary vocabulary with a caller's value shape."""
    # Scanners run each pattern independently. Match 未超过 as a whole and
    # prevent a second match on 超过, even inside a compound negation.
    start = r"(?<!不)(?<!未)(?<!不得)"
    negation = r"(?:未|不得|不)"
    greater = r"(?:超过|高于|多于|大于)"
    less = r"(?:低于|少于|小于)"
    return (
        (rf"{start}{greater}{val_re}", ">"),
        (rf"{start}(?:{less}|不满|不足|未满|未达到){val_re}", "<"),
        # Do not restart inside a negated prefix or its compound 满 form.
        (rf"{start}(?:达到|年满|已满|(?<!年)(?<!已)满){val_re}(?:以上)?", ">="),
        (rf"{val_re}以上", ">="),
        (rf"{val_re}(?:以下|以内)", "<="),
        (rf"{start}{negation}{greater}{val_re}", "<="),
        (rf"{start}{negation}{less}{val_re}", ">="),
    )

@dataclass(frozen=True)
class Token:
    op: str
    amount: int
    unit: str
    span: tuple[int, int]
    text: str

# Full-token patterns, using the M3.4 comparison vocabulary. The context that
# determines the quantity or period being constrained comes from the caller.
QUANTITY = rf"(?P<num>{CN_N})(?P<unit>个工作日|工作日|个月|日|天|元|人|名)"
UNITS = {"日": "calendarDay", "天": "calendarDay", "个月": "calendarMonth",
         "工作日": "workingDay", "个工作日": "workingDay",
         "元": "yuan", "人": "count", "名": "count"}

def parse_at(text: str, start: int, end: int) -> Token | None:
    if not 0 <= start < end <= len(text):
        return None
    quote = text[start:end]
    forms = [(pattern, {"<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[op])
             for pattern, op in comparison_patterns(QUANTITY)]
    for form, op in forms:
        if m := re.fullmatch(form, quote):
            v = parse_cn_number(m["num"])
            if v is not None and v.denominator == 1 and v >= 0:
                return Token(op, int(v), UNITS[m["unit"]], (start, end), quote)
    return None
