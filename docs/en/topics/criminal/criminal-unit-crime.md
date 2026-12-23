# Unit crimes: boundaries of Criminal Law Arts. 30–31

[中文](../../../topics/criminal/criminal-unit-crime.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrime.lean) · [Mapping](../../mapping/criminal/criminal-unit-crime.md)

A unit crime is not simply “the entity did it, so punish the entity”. Article 30 limits the subjects to five categories and requires that the law provide the conduct as a unit crime; Article 31 establishes double punishment—fining the unit and punishing the directly responsible persons in charge and other directly responsible personnel—while preserving priority for “otherwise provided in the Specific Provisions or other laws”. This topic decomposes the two articles into checkable elements and exceptions.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 30–31.
- Not covered: unit personality, capacity of internal bodies and branches, whether villagers' committees and other organizations are among the five subjects, specific offences, scope of directly responsible personnel, the content of Specific-Provisions or other-law exceptions, succession of liability after merger or deregistration, unit surrender and compliance leniency, and individual sentencing.

## Boundaries proved by the model

- **Subject scope (Article 30)**: companies, enterprises, institutions, organs and groups, bound with a `UnitKind` enumeration and `EnumerationMapping`.
- **Unit-crime liability (Article 30)**: being one of the listed units, committing a socially harmful act, and the law providing it as a unit crime must all hold for criminal liability.
- **General double punishment (Article 31)**: where a unit crime is established and the Specific Provisions or other laws do not provide otherwise, the unit is fined and the directly responsible persons in charge and other directly responsible personnel are punished.
- **Special provision priority (Article 31)**: where the Specific Provisions or other laws provide otherwise, the general double punishment does not directly apply and the special provision governs; if no unit crime is established, neither applies.

## Examples and boundaries

- Listed unit + socially harmful act + statutory unit-crime provision: unit-crime liability is established.
- Listed unit but no statutory unit-crime provision: no unit crime.
- Unit crime established without any special provision: unit fine and punishment of directly responsible personnel both apply.
- Unit crime established with a special provision: general double punishment is displaced; the special provision governs.
- Unit crime not established: neither general double punishment nor special-provision priority arises.

## Questions for legal review

1. **Scope of unit-crime subjects**: how should companies, enterprises, institutions, organs and groups be defined; do internal bodies, branches, villagers' committees or single-shareholder companies fall within the five categories; where is the line between disregarding unit personality and individual crimes?
2. **Directly responsible personnel and exceptions to double punishment**: the scope of “directly responsible persons in charge and other directly responsible personnel”; the content and order of Specific-Provisions or other-law exceptions (including single-punishment provisions).
3. **Succession and supporting institutions**: succession of liability after merger, split, change or deregistration; how unit surrender and compliance leniency interact with other general-part rules.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 30–31 on given facts; unit personality, harmful conduct, specific offences, directly responsible personnel, special provisions and individual sentencing are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrime.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 27 candidates (0 invalid, 27 valid), killed 27 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-unit-crime.json`](../../../../data/semantic_coverage/criminal-unit-crime.json).
