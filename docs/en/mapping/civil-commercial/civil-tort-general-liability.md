## Civil Code Arts. 1165–1167: fault liability, no-fault liability and preventive tort liability

The [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 1165–1167: ordinary fault liability and statutory presumption of fault; statutory no-fault liability; preventive tort liability where an infringing act endangers personal or property safety.

Module `CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules` · namespace `CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules`.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1165 | Ordinary fault liability requires fault, infringement of civil rights and damage; the statutory fault-presumption path requires a legal presumption of fault, inability to prove no fault, infringement of civil rights and damage; the two components are recorded separately. | `art1165_fault_liability_exact`, `art1165_ordinary_fault_iff`, `art1165_ordinary_fault_negated_iff`, `art1165_presumed_fault_iff`, `art1165_presumed_fault_negated_iff`, `art1165_edges` |
| Article 1166 | Where an actor causes damage to another's civil rights and the law provides liability regardless of fault, no-fault liability is established; fault is not an element. | `art1166_no_fault_exact`, `art1166_no_fault_iff`, `art1166_no_fault_negated_iff`, `art1166_edges` |
| Article 1167 | A claim for cessation of infringement, removal of obstruction or elimination of danger requires both an infringing act and danger to another person or their property. If the act is uncertain, ruling out danger gives no, while confirming danger leaves the claim undetermined. | `art1167_preventive_claim_exact`, `art1167_preventive_claim_iff`, `art1167_preventive_claim_negated_iff`, `art1167_edges` |

**Outside this module.** Concrete findings on fault, infringement of civil rights, damage and causation; specific statutory provisions for presumed fault or no-fault liability and defences; findings of danger to personal/property safety and application or enforcement of cessation, removal, elimination and other measures are external norms or adjudicator findings.

**Scope note.** The module separates ordinary fault liability from the statutory fault-presumption path; no-fault liability requires express statutory provision; preventive tort liability requires an infringing act endangering personal or property safety without requiring actual damage. None of these are stated as legislative defects.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules`; `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module. `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/GeneralLiabilityRules.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 35 candidates (2 invalid, 33 valid), killed 33 and left 0 survivors. `#print axioms` for its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/civil_code_tort.md`; national coverage entries are in [`data/semantic_coverage/civil-tort-general-liability.json`](../../../../data/semantic_coverage/civil-tort-general-liability.json).
