# Who is liable under force majeure, self-defence or necessity? Boundaries of Civil Code Arts. 180–182

[中文](../../../topics/civil-commercial/civil-code-defense-grounds.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilCodeDefenses.lean) · [Mapping](../../mapping/civil-commercial/civil-code-defense-grounds.md)

Force majeure, self-defence and necessity are grounds for exemption or allocation of civil liability under the Civil Code General Part. What constitutes force majeure, how liability works for excessive self-defence, and who bears liability when necessity causes damage require clear articulation of each element and exception. This topic models each article.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 180–182.
- Not covered: concrete findings on the four force majeure elements, causation between force majeure and non-performance, the content of other statutory provisions; defensive intent, necessary limits, damage and the amount of “appropriate” liability; source of danger in necessity, propriety of measures, necessary limits, damage and compensation amounts, third-party fault and multi-party allocation.

## Boundaries proved by the model

- **Force majeure (Article 180)**: force majeure requires an objective circumstance that is unforeseeable, unavoidable and insurmountable; where non-performance is due to force majeure and no law provides otherwise, no civil liability is borne. Any negative finding rules out force majeure. It remains open only if none of the four conditions fails and at least one is unresolved.
- **Self-defence (Article 181)**: where damage is caused by justified defence without exceeding the necessary limit or causing undue damage, no civil liability is borne; where defence exceeds the necessary limit and causes undue damage, the defender bears appropriate civil liability; the two outcomes are mutually exclusive.
- **Necessity (Article 182)**: four components record the liability of the person causing the danger, the necessity actor's appropriate liability, the necessity actor's non-liability, and permitted appropriate compensation for natural causes. The actor's liability requires improper measures or exceeding the necessary limit plus undue damage; natural-cause exemption and compensation presuppose exclusion of paragraph 3 liability.

## Examples and boundaries

- Assume force majeure is established and no law provides otherwise. Inability to perform caused by that event establishes the Article 180 exemption. If causation is open, so is the exemption. A special statutory rule takes precedence even if causation is unresolved.
- Self-defence causes damage without exceeding the necessary limit: no civil liability; exceeds the limit without undue damage: no excessive liability; exceeds the limit and causes undue damage: appropriate liability applies.
- Necessity causes damage and the danger was caused by another person: the danger creator is liable; danger from natural causes with no excess: the necessity actor bears no liability and compensation is permitted; improper measures or exceeding the limit with undue damage: the necessity actor bears appropriate liability.
- Where the source of danger or propriety of measures is pending and no other path is established, the corresponding liability component remains undetermined.

## Questions for legal review

1. Findings of each force majeure element and causation with non-performance.
2. Defensive intent, necessary limits and the amount of “appropriate” civil liability.
3. Source of danger, proportionality of necessity measures, nature and amount of natural-cause compensation, and allocation among multiple parties.

## Scope and verification

- Proofs establish logical consequences of Articles 180–182 on given facts; findings of force majeure, self-defence, necessity and damage are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilCodeDefenses` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilCodeDefenses.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 73 candidates (4 invalid, 69 valid), killed 69 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-code-defense-grounds.json`](../../../../data/semantic_coverage/civil-code-defense-grounds.json).
