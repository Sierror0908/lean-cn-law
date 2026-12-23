# Deprivation of political rights: scope, duration and execution boundaries under Criminal Law Arts. 54–58

[中文](../../../topics/criminal/criminal-political-rights.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/Sentencing/PoliticalRights.lean) · [Mapping](../../mapping/criminal/criminal-political-rights.md)

Deprivation of political rights is both an accessory punishment and, where the Specific Provisions expressly authorize, an independently applied punishment. Which rights it removes, how long it lasts, when attachment is mandatory or discretionary, how death or life imprisonment leads to life deprivation, how the term changes on commutation, when the term starts, and whether it applies during the main sentence are regulated separately by Criminal Law Articles 54–58. This topic models those boundaries article by article.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 54–58.
- Not covered: specific crimes and the open category of “other serious public-order crimes”, specific Specific-Provisions authorization for independent application, classification of immediate death sentence versus death with reprieve, findings of completion and parole dates, interaction with suspension or control attachment, specific supervision rules, consequences of breach and individual sentencing.

## Boundaries proved by the model

- **Scope of rights (Article 54)**: four rights are enumerated with an enumeration mapping: election and standing; freedom of speech, press, assembly, association, procession and demonstration; holding state-office positions; holding leadership positions in state-owned companies, enterprises, institutions and people's organizations.
- **General term (Article 55(1))**: except where Article 57 applies, one to five years inclusive, i.e. 12–60 months inclusive.
- **Control attachment (Article 55(2))**: where deprivation of political rights is attached to control, the term must equal the control term and be executed simultaneously.
- **Mandatory versus discretionary attachment (Article 56(1))**: national security offenders shall have it attached; offenders of intentional homicide, rape, arson, explosion, poisoning, robbery and other serious public-order crimes may have it attached. The model separates mandatory attachment from the permission range.
- **Independent application (Article 56(2))**: must follow the Specific Provisions; authorization in the Specific Provisions establishes the basis.
- **Death, life imprisonment and commutation (Article 57)**: death or life imprisonment requires life deprivation; when death with reprieve or life imprisonment is commuted to fixed-term imprisonment, the attached term is changed to three to ten years inclusive, i.e. 36–120 months inclusive.
- **Start and effect during main sentence (Article 58(1))**: the term runs from completion of fixed-term imprisonment/detention or the date of parole; parole uses the parole date, otherwise completion date; if the path is undetermined and the two dates coincide the start is determined, otherwise it is undetermined. The effect applies during the main sentence.
- **Execution duties (Article 58(2))**: comply with laws, administrative regulations and public-security supervision rules and accept supervision; must not exercise the Article 54 rights.

## Examples and boundaries

- Outside Article 57, a term of 12 or 60 months falls within the general range; 11 or 61 months does not.
- Control of 24 months with 24 months of attached deprivation executed simultaneously conforms; 23 months fails; non-simultaneous execution fails.
- National security offender only: mandatory and within the permission range; serious violent crime only: permitted but not mandatory; neither: no attachment basis under this paragraph.
- Death or life imprisonment: life deprivation required; commuted to fixed-term: the attached term must be within 36–120 months; 35 or 121 months fails.
- Parole: start is the parole date; otherwise completion date; undetermined path with equal dates determines the start, different dates leave it undetermined.
- During execution: complying with supervision and not exercising Article 54 rights conforms; exercising any Article 54 right or failing supervision does not.

## Questions for legal review

1. **Scope of Article 56's “other serious public-order crimes” and independent application**: how should the open category beyond intentional homicide, rape, arson, explosion, poisoning and robbery be defined? Which Specific Provisions authorize independent application need to be checked against the specific-offences topics.
2. **Scope of “death sentence” in Article 57 and commutation interplay**: does “death sentence” cover both immediate execution and death with reprieve; how does the three-to-ten-year term on commutation interact with the original life deprivation, and with the commutation/parole models?
3. **Article 58 start, effect during main sentence and interaction with other punishments**: how do suspension and control attachment interact with Articles 55 and 58; what are the exact start and end of “effect during the main sentence”; and what do the supervision rules require?

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 54–58 on given facts; specific crimes, sentencing, execution dates, parole/completion facts, supervision rules and individual discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.Sentencing.PoliticalRights` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/PoliticalRights.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 73 candidates (0 invalid, 73 valid), killed 73 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-political-rights.json`](../../../../data/semantic_coverage/criminal-political-rights.json).
