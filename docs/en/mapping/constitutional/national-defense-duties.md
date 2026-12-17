## National defense decisions, asset use and duties

[National Defense Law of the People’s Republic of China](https://xzca.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_b0172c706da44ac1a2b19ab25fb13a90.html) · cn_02_031 · revised 2020-12-26, effective 2021-01-01 · [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=5)

Module `CnLaw.Semantics.Constitutional.NationalDefense.Duties` · Namespace `CnLaw.Semantics.NationalDefense.Duties`

| Article | Test and limits | Proofs |
| --- | --- | --- |
| 12(1–2) | The National People’s Congress (NPC) decides questions of war and peace. Its Standing Committee may decide on declaring a state of war during recess given armed infringement or the need to fulfil a treaty on joint prevention of aggression. | `committee_basis` |
| 13 | For a presidential declaration, either competent body’s prior decision must support that declaration. A mobilization order requires a matching Standing Committee decision. Partial mobilization cannot supply the nationwide basis. | `announcement_iff`, `order_scope` |
| 40(1–2) | For technical results, this route to state ownership requires derivation from the resources in paragraph 1 and a national defense purpose. | `ownership_path` |
| 42(2) | Direct approval or approval by a duly authorized body suffices for the approval test. The latter requires both authorization and the same body’s approval. Possessing or using units may not change the defense purpose without approval. | `joint_approval`, `change_bar` |
| 42(2) | Test joint versus individual competence separately for approval and delegation. The readings diverge when only the State Council approves with no agency approval, or only the Central Military Commission delegates and the agency approves with no direct approval. | `unilateral_difference`, `delegated_difference` |
| 42(2–3) | Other uses of technical results require defense priority, safety and compliance with state rules. When defense use ceases, administrators or possessing or using units must submit for approval as prescribed. Filing alone does not establish approval. | `secondary_conditions`, `outstanding_filing` |
| 55(2) | Citizens and organizations must protect national defense facilities even absent damage or endangerment. Either act triggers the prohibition. | `facility_prohibition`, `protection_without_damage` |
| 57 | Suggestions concern defense development. Stopping or reporting concerns acts harmful to defense interests. Unknown, contradictory or out-of-scope identities leave both articles unresolved. | `rights_independent`, `outsider_pending` |
| 60 | Execution of orders does not substitute for exemplary observance of the Constitution and laws, compliance with military regulations or strict discipline. | `cumulative_duties`, `execution_limit` |
| 62(4) | Protection under this paragraph requires lawful performance of duties by service members. If performance is established but lawfulness is unknown, protection remains unresolved. | `protection_iff` |

The quoted text matches the official web text and the pinned mirror. Article 12 incorporates the [Constitution](https://www.samr.gov.cn/jjz/djfg/gjflfg/art/2023/art_3c7e4c52d64a4f849ffb578e7fb167c5.html), in particular Article 67(1)(19–20). Article 13 lists the decision makers by competence. The model checks the prior basis for an act of the President, without inferring that the act occurred. It does not require both bodies to decide every matter.

Article 42(2) needs legal review. Each pair of names admits a sensitivity test. With no settled reading the test reports only shared outcomes. Participation must concern the same approval or delegation. Other use need not imply a change of purpose. The model determines neither the legality of disposal nor a legislative defect.

Article 55 uses national defense facilities, without equating them with military facilities under another law. Article 60 does not expressly grant a right to refuse unlawful orders. Where applicability is unclear the execution requirement is unknown. No refusal right or liability is inferred. Articles 51 and 58 remain in the compensation module.
