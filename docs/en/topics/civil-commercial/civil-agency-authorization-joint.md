# How to authorize, how multiple agents act, and who is liable for unlawful agency: boundaries of Civil Code Arts. 165–167

[中文](../../../topics/civil-commercial/civil-agency-authorization-joint.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyAuthorizationJoint.lean) · [Mapping](../../mapping/civil-commercial/civil-agency-authorization-joint.md)

Entrusted agency requires not only asking whether an agent has authority, but also what a written authorization must state, how several agents for the same matter exercise authority, and who is liable when the agency matter is unlawful. Articles 165–167 of the Civil Code General Part regulate written authorizations, joint agency and joint liability for unlawful agency. This topic models each article and links to neighbouring agency topics.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 165–167.
- Articles 161–164 on scope, attribution and agent liability, and Articles 168–173 on self-dealing, subagency, employee authority, unauthorized agency, apparent authority and termination are covered by existing modules or separate topics and are not duplicated here.
- Not covered: whether written form is mandatory or authorization is genuine and valid; concrete findings on the items and signature of a written authorization; consequences of failing to exercise joint authority; concrete findings on unlawful agency matters, knowledge or constructive knowledge, objection, scope of liability, internal shares and recourse.

## Boundaries proved by the model

- **Written authorization (Article 165)**: where entrusted agency authorization is in writing, the authorization must state the agent's name, the agency matters, scope and duration and be signed or sealed by the principal; where no written form is used, the written-record requirement is not triggered. The model separates whether written form is triggered from whether the written authorization is compliant; when writing is used, a missing requirement defeats compliance. It remains open only if no requirement fails and at least one is unresolved.
- **Joint agency (Article 166)**: where several persons are agents for the same agency matters, they shall jointly exercise authority unless the parties agree otherwise. The model addresses only the existence of the joint-exercise duty and the contrary-agreement exception, without inventing effects for failure to act jointly.
- **Joint liability for unlawful agency (Article 167)**: where the agent knows or should know the agency matter is unlawful and still performs the agency act, or the principal knows or should know the agent's act is unlawful and fails to object, both the principal and the agent bear joint liability; either path suffices and the two liability components are always equal.

## Examples and boundaries

- No written form is used: Article 165's written-record requirement is not triggered and compliance is established; non-use of writing must not be treated as violating written-record requirements.
- Written authorization states the agent's name, agency matters, scope and duration and is signed or sealed: compliant; any missing item or signature: non-compliant; only one item pending: compliance undetermined.
- Several persons are agents for the same matters and the parties did not agree otherwise: the joint-exercise duty is established; contrary agreement: the duty is not established.
- The agent knows the agency matter is unlawful and still acts: joint liability of both principal and agent is established; the principal knows the act is unlawful and fails to object: likewise; both paths fail: joint liability negated.
- If the agent did not act and the principal objected, both routes fail even if knowledge of illegality remains unknown. Both parties’ liability remains open only when neither route is established and at least one is still possible.

## Questions for legal review

1. Findings of “in writing” under Article 165 and the relationship between formal defects in authorization and the validity of the authorization act.
2. The scope of “same agency matters” under Article 166, modes of joint exercise and effects against the counterparty when authority is not exercised jointly.
3. Timing of “knows or should know” under Article 167, findings of objection, scope of joint liability and internal recourse.

## Scope and verification

- Proofs establish logical consequences of Articles 165–167 on given facts; written form, stated items, signature, joint agency and unlawful-agency facts are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyAuthorizationJoint` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyAuthorizationJoint.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 30 candidates (2 invalid, 28 valid), killed 28 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-agency-authorization-joint.json`](../../../../data/semantic_coverage/civil-agency-authorization-joint.json).
