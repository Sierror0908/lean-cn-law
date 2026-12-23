## Civil Code Arts. 1173–1175 and 1178: mitigation of and exemptions from tort liability

The [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 1173, 1174, 1175 and 1178: victim fault may mitigate liability; where harm is intentionally caused by the victim the actor bears no liability; where harm is caused by a third party the third party bears tort liability; other statutory exemptions or mitigations apply according to their provisions.

Module `CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions` · namespace `CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions`.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1173 | Where the victim is at fault in the occurrence or aggravation of the same harm, the tortfeasor's liability may be mitigated; fault in either occurrence or aggravation permits mitigation, both negated means no permission, and the result remains open only if neither ground is established and at least one is unresolved. | `art1173_mitigation_exact`, `art1173_mitigation_iff`, `art1173_mitigation_negated_iff`, `art1173_edges` |
| Article 1174 | Where harm is intentionally caused by the victim, the actor bears no liability; victim intent and causation by that intent must both hold. | `art1174_victim_intent_exact`, `art1174_victim_intent_iff`, `art1174_victim_intent_negated_iff`, `art1174_edges` |
| Article 1175 | Where harm is caused by a third party, the third party bears tort liability; harm and causation by the third party must both hold; other parties' liability is not automatically excluded and is assessed separately. | `art1175_third_party_exact`, `art1175_third_party_iff`, `art1175_third_party_negated_iff`, `art1175_edges` |
| Article 1178 | Where this Law or other laws provide otherwise for exemption or mitigation of liability, those provisions govern; two components record whether statutory exemption and statutory mitigation apply. | `art1178_statutory_defences_exact`, `art1178_exemption_iff`, `art1178_exemption_negated_iff`, `art1178_mitigation_iff`, `art1178_mitigation_negated_iff`, `art1178_edges` |

**Outside this module.** Concrete findings on victim fault, same harm, victim intent, third-party cause, other statutory exemptions or mitigations and causation; extent of mitigation, relationship with other liability paths and content of specific statutory provisions are external norms or adjudicator findings.

**Scope note.** Article 1173 checks only the permission to mitigate the tortfeasor's liability; Article 1174 requires victim intent and causation; Article 1175 identifies the third-party liability path without automatically excluding other parties' liability; Article 1178 separates statutory exemption and statutory mitigation. None of these are stated as legislative defects.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions`; `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module. `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Tort/MitigationAndExemptions.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 23 candidates (0 invalid, 23 valid), killed 23 and left 0 survivors. `#print axioms` for its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/civil_code_tort.md`; national coverage entries are in [`data/semantic_coverage/civil-tort-mitigation-exemptions.json`](../../../../data/semantic_coverage/civil-tort-mitigation-exemptions.json).
