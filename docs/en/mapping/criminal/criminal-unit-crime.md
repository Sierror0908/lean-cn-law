## Criminal Law Arts. 30–31: scope of unit-crime subjects and the double-punishment exception

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 30–31: where a company, enterprise, institution, organ or group commits a socially harmful act and the law provides it as a unit crime, criminal liability is imposed; for a unit crime, the unit is fined and the directly responsible persons in charge and other directly responsible personnel are punished, unless the Specific Provisions or other laws provide otherwise.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrime` · namespace `CnLaw.Semantics.CriminalUnitCrime`.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 30 (subject types) | Unit-crime subjects are companies, enterprises, institutions, organs and groups; bound with a `UnitKind` enumeration and `EnumerationMapping`. | `unit_subjects_exact` |
| Article 30 (liability) | Being one of the listed units, committing a socially harmful act, and the law providing it as a unit crime are all required; failing any element defeats liability under this article. | `art30_unit_liability_iff`, `art30_unit_liability_exact`, `art30_unit_liability_undetermined_edges`, `art30_unit_liability_edges` |
| Article 31 (general double punishment) | Where a unit crime is established and the Specific Provisions or other laws do not provide otherwise, the unit is fined and directly responsible persons in charge and other directly responsible personnel are punished. | `art31_punishment_iff`, `art31_punishment_exact`, `art31_punishment_undetermined_edges`, `art31_punishment_edges` |
| Article 31 (special provision priority) | Where the Specific Provisions or other laws provide otherwise, the general double punishment does not directly apply and the special provision governs. | `art31_special_displaces_general`, `art31_no_unit_crime` |

**Outside this module.** Unit personality, the capacity of internal bodies and branches, whether villagers' committees or other organizations fall within the five listed subjects, specific offence definitions, the scope of directly responsible personnel, the content of Specific-Provisions or other-law exceptions, succession of liability after merger or deregistration, unit surrender and compliance leniency, and individual sentencing.

**Scope note.** Article 30's subject scope is fixed by the enumeration mapping to five categories; Article 31 separates general double punishment (unit fine and punishment of directly responsible personnel) from the “Specific Provisions or other laws provide otherwise” clause; the content of special provisions is not modelled, and other punishments not provided in the Specific Provisions are not presumed to be exceptions. None of these are stated as legislative defects.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrime`; `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module. `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrime.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 27 candidates (0 invalid, 27 valid), killed 27 and left 0 survivors. `#print axioms` for its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-unit-crime.json`](../../../../data/semantic_coverage/criminal-unit-crime.json).
