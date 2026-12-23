# Victim-compensation priority and recovery of illegal gains: boundaries of Criminal Law Arts. 36 and 64

[中文](../../../topics/criminal/criminal-proceeds-recovery.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/Sentencing/ProceedsRecovery.lean) · [Mapping](../../mapping/criminal/criminal-proceeds-recovery.md)

How losses caused by crime are compensated, whether victims' lawful property is returned first, how illegal gains and contraband are handled, and how confiscated property and fines are turned over to the treasury directly affect victim protection and enforcement of property punishments. This topic decomposes Article 36 (compensation for economic loss and priority of civil compensation) and Article 64 (recovery/restitution of illegal gains, return of victims' property, confiscation and treasury payment) into checkable duties and boundaries.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 36 and 64.
- Complements the existing `CriminalFine` (Articles 52–53) and `CriminalConfiscation` (Articles 59–60) topics without duplication.
- Not covered: the scope and amount of compensation, incidental civil actions versus separate civil suits, the scope of illegal gains (fruits, proceeds, converted or mixed property), the choice between recovery and restitution, good-faith third-party rights, return procedures, determination of contraband and personal property used in crime, treasury deadlines and authorities, fine enforcement, consequences of breach, competing claims and individual sentencing.

## Boundaries proved by the model

- **Compensation for economic loss (Article 36(1))**: where crime causes a victim economic loss, compensation is ordered according to circumstances in addition to criminal punishment; loss establishes the duty to order compensation.
- **Priority of civil compensation (Article 36(2))**: where civil compensation liability is owed and the offender is simultaneously fined with insufficient property to pay all, or property is confiscated, civil compensation to victims has priority; a fine alone with sufficient property and no confiscation does not trigger priority.
- **Illegal gains and involved property (Article 64 first part)**: illegal gains shall be recovered or restitution ordered; victims' lawful property shall be returned promptly; contraband or personal property used in crime shall be confiscated. Three separate components may coexist.
- **Treasury payment and no misappropriation (Article 64 second part)**: confiscated property and fines shall be turned over to the treasury and shall not be misappropriated or self-disposed of; where the subject exists, payment is made and misuse absent, compliance holds.

## Examples and boundaries

- Crime causes economic loss: the duty to order compensation arises; even without a fine or confiscation, compensation is still ordered according to circumstances.
- Civil compensation liability plus a fine with insufficient property to pay all: civil compensation to the victim has priority.
- Civil compensation liability plus confiscation of property: civil compensation has priority, without separately requiring proof of insufficient property.
- Only a fine with sufficient property and no confiscation: the Article 36(2) priority condition is not met.
- The same property is both illegal gain and the victim's lawful property: recovery/restitution and timely return can both apply; the statute does not prescribe their order.
- Contraband or personal property used in crime: confiscation applies if either holds.
- Confiscated property or fine paid to the treasury and not misappropriated or self-disposed of: Article 64 second part complied with; otherwise not.

## Questions for legal review

1. **Scope and amount of Article 36 compensation**: how should direct loss, indirect loss and emotional distress be handled; how do incidental civil actions and separate civil suits interact?
2. **Competition with other property dispositions**: priority among civil compensation, return of victims' lawful property, recovery/restitution, fines (Article 53), confiscation (Articles 59–60) and ordinary civil claims over the same property.
3. **Scope and enforcement under Article 64**: whether illegal gains include fruits, proceeds, converted or mixed property; how to choose between recovery and restitution; good-faith third-party rights; prompt return procedures; criteria for contraband and personal property used in crime.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 36 and 64 on given facts; loss scope, compensation amount, scope of involved property, enforcement procedure and sentencing are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.Sentencing.ProceedsRecovery` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/ProceedsRecovery.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 37 candidates (1 invalid, 36 valid), killed 36 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-proceeds-recovery.json`](../../../../data/semantic_coverage/criminal-proceeds-recovery.json).
