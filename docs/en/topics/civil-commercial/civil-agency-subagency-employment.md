# How subagency and employment-based agency work: boundaries of Civil Code Arts. 169–170

[中文](../../../topics/civil-commercial/civil-agency-subagency-employment.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencySubagencyEmployment.lean) · [Mapping](../../mapping/civil-commercial/civil-agency-subagency-employment.md)

Whether an agent may delegate to a subagent, who may directly instruct the subagent and what liability the original agent bears are recurring questions in agency law; similarly, when a worker acts in an organization's name, the boundary of the organization's restrictions on official authority against the counterparty must be clear. Articles 169 and 170 of the Civil Code General Part address subagency and employment-based agency. This topic models each paragraph.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 169–170.
- Article 168 self-dealing, Article 171 unauthorized agency, Article 172 apparent authority and related rules are covered by existing modules and not duplicated here.
- Not covered: whether subagency is “needed,” concrete findings on consent or ratification, whether selection or instructions were at fault or improper, findings on emergency and the principal's interests, liability and damage from the subagent's acts, whether the person is carrying out work tasks, the boundary of official authority and restrictions, findings of good faith and burden of proof.

## Boundaries proved by the model

- **Subagency authorization (Article 169(1))**: subagency requires the principal's consent or ratification; either consent or ratification establishes authorization, both negated means no authorization, and a pending fact with no established ground remains undetermined.
- **Consequences of authorized subagency (Article 169(2))**: where subagency is consented to or ratified, the principal may directly instruct the subagent; the original agent is liable only for the subagent's selection and instructions, grounded in fault or impropriety in selection or instruction.
- **Unauthorized subagency liability and emergency exception (Article 169(3))**: without consent or ratification the agent is liable for the subagent's acts, except in an emergency for the principal's interests; this liability basis is established only where authorization is negated and the emergency exception is negated.
- Article 170(1) requires a person performing work for the organization to act in its name on a matter within the ordinary scope of the person’s duties. Given these facts, the act binds the organization directly if it stays within applicable internal limits or the counterparty acts in good faith regarding the limit.
- Article 170(2) tests the defense separately. The organization cannot invoke an internal limit against the counterparty if the person performs work for it, the act exceeds the applicable internal limit and the counterparty acts in good faith. Any negative finding defeats this protection. With no negative finding and at least one open condition, it remains unresolved. Protection alone cannot establish ordinary authority.

## Examples and boundaries

- The principal consents to subagency or later ratifies it: subagency is authorized; both negated: no authorization; only consent or ratification pending: authorization undetermined.
- After authorized subagency, the principal may directly instruct the subagent; if the original agent was at fault or improper in selection or instruction: the liability basis holds; if neither: the original agent does not bear liability for the subagent's other acts beyond selection and instruction.
- Subagency without authorization and without an emergency exception: the basis for the original agent's liability for the subagent's acts is established; an emergency subagency to protect the principal's interests: that basis is negated.
- A buyer procures goods for the company in its name. An ordinary purchase within its spending limit binds the company. An ordinary purchase exceeding only that limit also binds it if the seller acts in good faith. If the seller knew or should have known of the limit, this route to direct effect fails.
- If the law reserves the transaction to the company’s decision-making body, the buyer acts outside ordinary authority. The seller’s good faith about an internal limit cannot establish direct effect. If authority is unresolved and the other conditions hold, direct effect remains unresolved.
- Assume an ordinary purchase exceeds only the internal limit and the seller acts in good faith. With no work assignment both results are negative. Acting in the company’s name with the assignment unresolved leaves both open. Carrying out the assignment in another name establishes only the protection against the internal limit.

## Questions for legal review

1. Findings of “needing to delegate” under Article 169, forms and scope of consent or ratification, and the boundary of selection and instruction liability.
2. Elements of the emergency exception under Article 169(3) and the basis of the original agent's liability for the subagent's acts.
3. For contracts, [Article 21 of the Supreme People’s Court interpretation on the general provisions of the Contracts Book](https://www.court.gov.cn/zixun/xiangqing/419382.html) (No. 13 of 2023, effective 5 December 2023) distinguishes ordinary authority from internal limits. The organization must prove the counterparty knew or should have known of the limit. The model takes the resulting findings as inputs. Apparent authority is a separate question under Article 172.

## Scope and verification

- Proofs establish logical consequences of Articles 169–170 on given facts; subagency necessity, consent or ratification, selection or instruction fault, emergency, restrictions and good faith are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencySubagencyEmployment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencySubagencyEmployment.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 48 candidates (0 invalid, 48 valid), killed 48 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md` and `corpus/civil_code_contract_general_interp.md`; national coverage entries are in [`data/semantic_coverage/civil-agency-subagency-employment.json`](../../../../data/semantic_coverage/civil-agency-subagency-employment.json).
