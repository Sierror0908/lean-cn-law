# When entrusted and statutory agency terminate: boundaries of Civil Code Arts. 173 and 175

[中文](../../../topics/civil-commercial/civil-agency-termination-grounds.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyTerminationGrounds.lean) · [Mapping](../../mapping/civil-commercial/civil-agency-termination-grounds.md)

Agency relationships do not last indefinitely; the law separately specifies grounds for termination of entrusted agency and statutory agency. This topic enumerates the termination grounds in Articles 173 and 175 of the Civil Code General Part and combines them into a termination status. Whether acts after the principal's death remain effective (Article 174) is covered by existing `AgencyAfterDeath` and not repeated here.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 173 and 175.
- Whether acts after the principal's death remain effective (Article 174) is handled by existing `AgencyAfterDeath` and not duplicated here.
- Not covered: concrete findings on each termination ground, the exact time of termination, reference application to termination of legal persons or unincorporated organizations, and the scope of “other circumstances provided by law” in statutory agency.

## Boundaries proved by the model

- **Termination of entrusted agency (Article 173)**: five grounds—expiry of the agency term or completion of agency affairs; the principal cancels the entrustment or the agent resigns; the agent loses civil capacity; the agent or principal dies; or the legal person or unincorporated organization acting as agent or principal terminates. Any established ground terminates, all negated means no termination, and a pending fact with no established ground remains undetermined.
- **Termination of statutory agency (Article 175)**: four grounds—the principal obtains or restores full civil capacity; the agent loses civil capacity; the agent or principal dies; or other circumstances provided by law. Any established ground terminates, all negated means no termination, and a pending fact with no established ground remains undetermined.

## Examples and boundaries

- Expiry of the agency term or completion of agency affairs: entrusted agency terminates; both negated and other termination grounds also negated: entrusted agency does not terminate; one ground pending with no established ground: termination undetermined.
- The principal cancels the entrustment or the agent resigns: entrusted agency terminates; agent loses civil capacity, agent or principal dies, or organization terminates: also Article 173 grounds.
- The principal obtains or restores full civil capacity: statutory agency terminates; agent loses civil capacity, agent or principal dies, or other statutory circumstances: also Article 175 grounds.
- All statutory termination grounds negated: statutory agency does not terminate; a pending ground with no established ground: termination undetermined.

## Questions for legal review

1. Findings of expiry/completion and cancellation/resignation and their concurrence.
2. Relationship between post-death effectiveness under Article 174 and Article 173 termination grounds.
3. Scope of “other circumstances provided by law” in statutory agency and findings of restoration of the principal's capacity.

## Scope and verification

- Proofs establish logical consequences of Articles 173 and 175 on given facts; factual findings are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyTerminationGrounds` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyTerminationGrounds.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 10 candidates (0 invalid, 10 valid), killed 10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-agency-termination-grounds.json`](../../../../data/semantic_coverage/civil-agency-termination-grounds.json).
