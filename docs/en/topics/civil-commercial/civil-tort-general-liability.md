# When does tort liability arise? Basic rules of Civil Code Arts. 1165–1167

[中文](../../../topics/civil-commercial/civil-tort-general-liability.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Tort/GeneralLiabilityRules.lean) · [Mapping](../../mapping/civil-commercial/civil-tort-general-liability.md)

Tort liability is based on fault liability, while statutes may provide fault presumption and no-fault liability; where an infringing act has not yet caused actual damage but endangers personal or property safety, preventive tort liability applies. Articles 1165–1167 of the Civil Code Tort Liability Book establish these general rules. This topic models each article.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 1165–1167.
- Not covered: concrete findings on fault, infringement of civil rights, damage and causation; specific statutory provisions for fault presumption and no-fault liability and defences; findings of danger to personal/property safety and application or enforcement of cessation, removal, elimination and other measures.

## Boundaries proved by the model

- **Fault liability and presumed fault (Article 1165)**: ordinary fault liability requires fault, infringement of civil rights and damage; where law presumes fault and the actor cannot prove no fault, tort liability follows. The model separates ordinary fault liability from statutory fault presumption.
- **No-fault liability (Article 1166)**: where an actor causes damage to another's civil rights, regardless of fault, and the law provides tort liability, those provisions govern; no-fault liability requires express statutory provision and does not take fault as an element.
- **Preventive tort liability (Article 1167)**: where an infringing act endangers another's personal or property safety, the victim may request cessation of infringement, removal of obstruction, elimination of danger and similar tort liability; both an infringing act and endangerment must hold, without requiring actual damage.

## Examples and boundaries

- Fault, infringement of civil rights and damage all hold: ordinary fault liability established; fault negated or pending: liability respectively negated or undetermined.
- Law presumes fault, the actor cannot prove no fault, infringement and damage hold: presumed-fault liability established; the actor proves no fault: not established.
- No-fault liability: established where damage and statutory provision both hold; absence of fault does not matter; no statutory provision: not established.
- An infringing act that threatens another person’s safety or property can support a preventive claim before any damage occurs. If either element is ruled out, the conditions are not met. For example, if the act is uncertain but danger to both people and property has been ruled out, the result is no. With the same uncertainty about the act and a confirmed danger, the result is undetermined.

## Questions for legal review

1. Standards for fault, infringement, damage and causation under Article 1165 and concrete statutory grounds for presumed fault.
2. Statutory no-fault grounds, defences and their relationship with fault liability under Article 1166.
3. Findings of “endangering personal or property safety” and application of preventive remedies under Article 1167.

## Scope and verification

- Proofs establish logical consequences of Articles 1165–1167 on given facts; fault, damage, statutory basis and danger are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/GeneralLiabilityRules.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 35 candidates (2 invalid, 33 valid), killed 33 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_tort.md`; national coverage entries are in [`data/semantic_coverage/civil-tort-general-liability.json`](../../../../data/semantic_coverage/civil-tort-general-liability.json).
