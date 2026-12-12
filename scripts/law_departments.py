"""Shared legal-department names and identifiers."""

DEPT_SPECS: list[tuple[str, str, str]] = [
    ("宪法", "Constitution", "01"),
    ("宪法相关法", "Constitutional", "02"),
    ("民法商法", "CivilCommercial", "03"),
    ("行政法", "Administrative", "04"),
    ("经济法", "Economic", "05"),
    ("社会法", "Social", "06"),
    ("生态环境法", "Ecology", "07"),
    ("刑法", "Criminal", "08"),
    ("诉讼与非诉讼程序法", "Procedural", "09"),
]
DEPT_MAP = {zh: (en, code) for zh, en, code in DEPT_SPECS}
DEPARTMENT_NAMES = frozenset(name for _, name, _ in DEPT_SPECS)
