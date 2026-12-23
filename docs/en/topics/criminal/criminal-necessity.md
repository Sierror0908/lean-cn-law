# Necessity and excessive necessity: boundaries of Criminal Law Art. 21

[中文](../../../topics/criminal/criminal-necessity.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/Necessity.lean) · [Mapping](../../mapping/criminal/criminal-necessity.md)

Necessity and self-defence are separated by one line: self-defence responds to an ongoing unlawful infringement, while necessity responds to an ongoing danger, requires that the act be “unavoidable”, and is bounded by necessity; a person with specific duties in office or business cannot invoke paragraph 1 to avoid danger to themselves. This topic models Article 21 paragraph by paragraph: justification, excess, sentencing range and the special-duty exclusion.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 21.
- Not covered: the source of danger and whether it is ongoing, proportionality of interests, concrete standards for “unavoidable” and “necessary limit”, occupational scope of specific-duty persons, whether the damaged interest must belong to a third party, overlap with Article 20 self-defence, and individual sentencing.

## Boundaries proved by the model

The model requires four basic elements. The act protects a covered interest, the danger is ongoing, the act is unavoidable and it causes damage. The model also applies the exclusion in paragraph 3 to liability under paragraph 2. That extension is an interpretive choice.

- **Justified necessity** requires all four elements, a finding that the exclusion does not apply and a negative finding on at least one of the two elements of excess.
- **Liability for excessive necessity** requires all four elements, a finding that the exclusion does not apply and affirmative findings on both exceeding the necessary limit and causing undue damage.
- **Sentencing options** follow the liability finding. The model always rules out lighter punishment under paragraph 2. When liability is undetermined, mitigation and exemption both remain undetermined. When liability is established, the court must choose one of the two.
- **Mutual exclusion**: on the same facts, justified necessity (no liability) and excessive necessity (liability) cannot both hold.
- **The special-duty exclusion** applies if the person has a specific duty and acts to avoid danger to themselves. A negative finding on either element rules it out. If one or both elements are unknown and neither has been ruled out, the exclusion remains undetermined.

## Examples and boundaries

Assume the four basic elements are established and the exclusion in paragraph 3 has been ruled out.

| Limit exceeded | Undue damage caused | Justified necessity | Liability for excess |
| --- | --- | --- | --- |
| No | Any status | Yes | No |
| Yes or unknown | No | Yes | No |
| Yes | Yes | No | Yes |
| Yes | Unknown | Unknown | Unknown |
| Unknown | Yes | Unknown | Unknown |
| Unknown | Unknown | Unknown | Unknown |

- A person with a special duty acts solely to rescue someone else. The fact-finder has ruled out self-protection, so the exclusion in Article 21(3) does not apply. Justified necessity still depends on the other elements. If the person acts to protect both themselves and others, the fact-finder must determine whether the self-protection condition is met.
- If the act clearly exceeded the limit but the damage is still under review, both findings remain undetermined. The same holds if undue damage is established but it remains unclear whether the act exceeded the necessary limit. In either case, mitigation and exemption remain undetermined.

## Questions for legal review

1. **Relationship between “exceeding the necessary limit” and “causing undue damage”**: are they cumulative elements or two sides of one proportionality judgment? The model treats them as independent elements and leaves this for review.
2. **Scope of special-duty persons and the boundary of danger to oneself**: which occupations fall under “specific duties in office or business”, and how should cases protecting both oneself and others be distinguished?
3. **“Unavoidable” and the necessary limit**: the concrete standards for the source of danger, ongoing danger, unavoidability and proportionality, and the boundary/overlap with self-defence.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 21 on given facts; danger, unavoidability, necessity, undue damage, special-duty status and sentencing are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.Necessity` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/Necessity.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 60 candidates (2 invalid, 58 valid), killed 58 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-necessity.json`](../../../../data/semantic_coverage/criminal-necessity.json).
