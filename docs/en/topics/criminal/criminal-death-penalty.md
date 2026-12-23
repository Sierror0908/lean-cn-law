# Death penalty and death with reprieve: application, changes and period calculation under Criminal Law Arts. 48–51

[中文](../../../topics/criminal/criminal-death-penalty.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/Sentencing/DeathPenalty.lean) · [Mapping](../../mapping/criminal/criminal-death-penalty.md)

The death penalty applies only to offenders whose crimes are extremely serious; where immediate execution is not necessary, death may be imposed with a two-year reprieve. Approval routes, the bars for minors, pregnant women and persons aged 75 or above, outcomes after intentional crime or major meritorious service during reprieve, restriction on commutation, and period calculation together form the boundaries of Articles 48–51. This topic models each article and separates “shall” from “may”.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 48–51.
- Complements the existing `CommutationParole` (minimum served terms and parole under Articles 78, 79 and 81); the commutation floors for restricted-reprieve offenders remain there and are not duplicated.
- Not covered: concrete standards for “extremely serious” and “not necessary to execute immediately”, Supreme People's Court approval procedure, high-court reprieve authority, timing of pregnancy and age 75, especially cruel means causing death, intentional crime/egregious circumstances/major merit during reprieve, restriction discretion, judgment-final and reprieve-expiry dates, execution procedure and interaction with prior convictions or combined punishment.

## Boundaries proved by the model

- **Eligibility and reprieve (Article 48(1))**: death applies only to extremely serious crimes; where death is warranted but immediate execution is not necessary, death may be imposed with a two-year reprieve.
- **Approval routes (Article 48(2))**: immediate death requires Supreme People's Court approval unless decided by that court; death with reprieve may be decided or approved by a high people's court.
- **Death-penalty bars (Article 49)**: persons under 18 at the crime and women pregnant at trial are not subject to death; persons aged 75 or above at trial are not subject to death except where death is caused by especially cruel means.
- **Reprieve outcomes (Article 50(1))**: no intentional crime and two years expired → life imprisonment; major meritorious service and two years expired → 25 years; intentional crime with egregious circumstances → report for Supreme People's Court approval to execute; after intentional crime, recalculation is undetermined while approval is pending, established once non-execution is lawfully determined, and negated where execution has been approved but not yet carried out.
- **Restriction on commutation (Article 50(2))**: death-reprieve recidivists and offenders sentenced to death with reprieve for intentional homicide, rape, robbery, kidnapping, arson, explosion, dangerous substances or organized violent crime may have commutation restricted by court decision according to circumstances.
- **Start dates (Article 51)**: the reprieve period runs from the judgment-final date; the reduced fixed-term sentence runs from the reprieve-expiry date.

## Examples and boundaries

- Extremely serious crime not established: death penalty cannot apply.
- Death warranted and immediate execution not necessary: death with a two-year reprieve is permitted (not mandatory).
- Immediate death: either Supreme People's Court judgment or approval must hold; high-court judgment/approval alone does not satisfy the route.
- Under 18 at the crime or pregnant at trial: death is barred; aged 75 or above at trial without especially cruel means causing death: death is barred; with that exception: the age bar does not apply.
- No intentional crime, two years expired, no major merit: life imprisonment; major merit (in this model also premised on no intentional crime and expiry of two years): 25 years; intentional crime with egregious circumstances: report for execution; intentional crime pending approval: recalculation undetermined; non-execution lawfully determined: recalculate the reprieve period; execution approved but not yet carried out: no recalculation.
- Death reprieve plus recidivism or one of the eight serious violent crimes: restriction on commutation is permitted; death reprieve without those grounds: no permission under this paragraph.
- Start date equal to judgment-final date (or reprieve-expiry date for reduced fixed term): compliant; one day off: non-compliant.

## Questions for legal review

1. **Standards for death and reprieve**: the criteria for “extremely serious” and “not necessary to execute immediately”, whether the two-year reprieve is fixed, and discretion in the approval procedure.
2. **Major merit and recalculation under Article 50**: whether reduction to 25 years for major merit requires no intentional crime and expiry of two years; how recalculation and Supreme People's Court approval/filing interact when intentional crime does not lead to execution.
3. **Article 49 subjects and Article 50(2) restriction**: timing for pregnancy, age 75 and especially cruel means causing death; the criteria for discretionary restriction on commutation and the scope of the eight crimes.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 48–51 on given facts; seriousness, necessity of immediate execution, age, pregnancy, major merit, recidivism, specific offences and dates are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.Sentencing.DeathPenalty` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/DeathPenalty.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 83 candidates (9 invalid, 74 valid), killed 74 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-death-penalty.json`](../../../../data/semantic_coverage/criminal-death-penalty.json).
