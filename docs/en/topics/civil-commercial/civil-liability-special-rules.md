# Rescue harm, heroes' and martyrs' personality interests, and priority of civil liability: boundaries of Civil Code Arts. 183, 185 and 187

[中文](../../../topics/civil-commercial/civil-liability-special-rules.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilitySpecialRules.lean) · [Mapping](../../mapping/civil-commercial/civil-liability-special-rules.md)

How compensation works when a person is harmed protecting another's rights, when infringing the name, portrait, reputation or honour of heroes and martyrs gives rise to liability, and how insufficient property is allocated when the same act triggers civil, administrative and criminal liability are special rules in the Civil Code General Part. This topic models each article; Article 184 voluntary emergency rescue immunity and Article 186 concurrence of claims are covered by existing topics.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 183, 185 and 187.
- Article 184 voluntary emergency rescue immunity and Article 186 concurrence of contract and tort claims are handled by existing `GoodSamaritanImmunity` and `VictimChoiceElection` modules and not duplicated here.
- Not covered: findings on protecting another's civil rights, tortfeasor liability, escape or inability to pay, beneficiary scope and compensation amount; scope of heroes and martyrs, infringement and harm to public interests; concrete findings on insufficient property, administrative or criminal liability scope and priority among different civil liabilities.

## Boundaries proved by the model

- **Harm while protecting another's rights (Article 183)**: where a person is harmed protecting another's civil rights, the tortfeasor bears civil liability and the beneficiary may give appropriate compensation; where there is no tortfeasor, the tortfeasor has escaped or is unable to bear liability, and the victim requests compensation, the beneficiary shall give appropriate compensation. The model separates tortfeasor liability, discretionary beneficiary compensation and mandatory beneficiary compensation.
- **Heroes' and martyrs' personality interests (Article 185)**: infringing any of the name, portrait, reputation or honour of heroes and martyrs and harming social public interests gives rise to civil liability; liability is excluded if all four infringements are ruled out or harm to the public interest is ruled out. It remains open only if neither condition fails and at least one is unresolved.
- **Priority of civil liability (Article 187)**: where the same act triggers civil liability, administrative or criminal liability does not affect civil liability; where administrative or criminal liability also exists and property is insufficient, civil liability has priority.

## Examples and boundaries

- Harm protecting another's rights and the tortfeasor is liable: tortfeasor liability is established and the beneficiary may give appropriate compensation; no tortfeasor, escape or inability to pay plus the victim's request: the beneficiary shall give compensation.
- Assume harm from protecting another’s civil rights and a request for compensation. Proven flight makes appropriate compensation mandatory even if ability to pay is unknown. The duty remains open only if none of the three grounds (no tortfeasor, flight or inability to pay) is established and at least one is unresolved. Without a request, compensation remains optional.
- Infringing a hero's or martyr's reputation and harming public interests: civil liability is established; infringement established but harm to public interests pending: liability undetermined; all four personality interests negated or public-interest harm clearly negated: liability not established.
- Same act triggers civil liability and administrative or criminal liability: civil liability is still borne; property insufficient and administrative or criminal liability exists: civil liability has priority; only civil liability with insufficient property or no administrative/criminal liability: the priority rule is not triggered.

## Questions for legal review

1. Scope of “protecting another's civil rights,” beneficiary identification, amount of appropriate compensation and findings on escape or inability to pay under Article 183.
2. Scope of “heroes and martyrs,” forms of infringement and harm to public interests under Article 185.
3. Scope of concurrence of civil, administrative and criminal liability and concrete application and enforcement of civil priority under Article 187.

## Scope and verification

- Proofs establish logical consequences of Articles 183, 185 and 187 on given facts; protection of others' rights, tortfeasor liability, heroes' and martyrs' personality interests and insufficient property are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilLiabilitySpecialRules` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilLiabilitySpecialRules.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 60 candidates (2 invalid, 58 valid), killed 58 and left 0 survivors. CI for `4b1335f1` separately sampled 6 of the 60 candidates and killed all 6 in the sample.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-liability-special-rules.json`](../../../../data/semantic_coverage/civil-liability-special-rules.json).
