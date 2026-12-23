# When may tort liability be mitigated or exempted? Boundaries of Civil Code Arts. 1173–1175 and 1178

[中文](../../../topics/civil-commercial/civil-tort-mitigation-exemptions.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Tort/MitigationAndExemptions.lean) · [Mapping](../../mapping/civil-commercial/civil-tort-mitigation-exemptions.md)

Once tort liability otherwise exists, the victim's own fault may mitigate liability, the victim's intent may exempt the actor, a third party's cause may place liability on the third party, and other laws may provide exemption or mitigation. Articles 1173–1175 and 1178 of the Civil Code Tort Liability Book address these mitigation and exemption grounds. This topic models each article.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 1173, 1174, 1175 and 1178.
- Not covered: concrete findings on victim fault, same harm, victim intent, third-party cause, other statutory exemptions or mitigations and causation; extent of mitigation, relationship with other liability paths and content of specific statutory provisions.

## Boundaries proved by the model

- **Contributory fault mitigation (Article 1173)**: where the victim is at fault in the occurrence or aggravation of the same harm, the tortfeasor's liability may be mitigated; fault in either occurrence or aggravation creates the permission, both negated means no permission, and the result remains open only if neither ground is established and at least one is unresolved.
- **Victim intent exemption (Article 1174)**: where harm is intentionally caused by the victim, the actor bears no liability; victim intent and causation by that intent must both hold.
- **Third-party cause (Article 1175)**: where harm is caused by a third party, the third party bears tort liability; harm and causation by the third party must both hold; this article does not automatically exempt other parties, whose liability is assessed separately.
- **Other statutory exemptions or mitigations (Article 1178)**: where this Law or other laws provide otherwise for exemption or mitigation, those provisions govern; the model separates statutory exemption from statutory mitigation.

## Examples and boundaries

- Fault of the injured party in causing or aggravating harm permits mitigation. Proven fault in causing harm suffices even if aggravation is unresolved. Two negative findings rule out mitigation. Permission remains open only if neither ground is established and at least one is unresolved.
- Victim intent and harm caused by that intent hold: the actor bears no liability; either victim intent or causation negated: no exemption; pending: undetermined.
- Harm is caused by a third party: third-party liability established; no harm or not caused by a third party: not established; pending: undetermined.
- Other law provides exemption: statutory exemption component established; provides mitigation: statutory mitigation component established; neither: both negated; pending: undetermined.

## Questions for legal review

1. Findings of victim fault in the occurrence or aggravation of the same harm and extent of mitigation under Article 1173.
2. Findings of victim intent and causation under Article 1174.
3. Relationship between third-party cause under Article 1175 and joint tort, separate tort and security-duty liability.
4. Relationship between other statutory exemptions or mitigations under Article 1178 and general tort rules.

## Scope and verification

- Proofs establish logical consequences of Articles 1173–1175 and 1178 on given facts; fault, intent, third-party cause and other statutory provisions are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/MitigationAndExemptions.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 23 candidates (0 invalid, 23 valid), killed 23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_tort.md`; national coverage entries are in [`data/semantic_coverage/civil-tort-mitigation-exemptions.json`](../../../../data/semantic_coverage/civil-tort-mitigation-exemptions.json).
