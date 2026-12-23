## A canopy collapses or a wall panel comes loose. Who must prove what, and who can seek recourse?

A shopping centre’s canopy collapses and injures a pedestrian. The evidence submitted by the project owner and the contractor is still under review. In another incident, a wall panel detaches and injures someone. The building manager has proved absence of fault. Whose liability does each finding affect? Can someone ordered to pay compensation seek recourse before paying?

Module `CnLaw.Semantics.CivilCommercial.Tort.StructuralDamage` · namespace `CnLaw.Semantics.CivilCommercial.Tort.StructuralDamage`.
[Lean model](../../../../CnLaw/Semantics/CivilCommercial/Tort/StructuralDamage.lean) · [Civil Code coverage](../../../../data/semantic_coverage/civil-tort-structural-damage.json) · [中文](../../../mapping/civil-commercial/civil-tort-structural-damage.md)

The source is Articles 1252 and 1253 in Chapter 10 of the Tort Liability Book of the [Civil Code of the People’s Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted on 28 May 2020 and effective from 1 January 2021. See the [Chinese text](../../../../corpus/civil_code_tort.md#L271-L275). The examples assume the incidents have been classified as a collapse and a detachment respectively. Each assessment concerns one structure, one incident and the same harm throughout.

### Identify the event and the evidence

| Provision | Conditions | Proofs |
| --- | --- | --- |
| Article 1252(1), first sentence | If collapse or subsidence of a building, structure or other facility causes harm to another, the project owner and contractor are jointly and severally liable unless they can prove the absence of a quality defect. | `joint_iff`, `joint_negated_iff` |
| Article 1252(2) | Assess each owner, manager, user or third party separately. The person is liable if they caused the collapse that caused the harm, or caused the subsidence that caused the harm. Either causal chain suffices. | `cause_iff`, `cause_negated_iff`, `event_match`, `separate_grounds` |
| Article 1253, first sentence | A building, structure, other facility or an object placed on or suspended from it detaches or falls and causes harm. An owner, manager or user who cannot prove their own absence of fault is liable. | `liability_iff`, `liability_negated_iff`, `manager_proof` |

- **Canopy collapse.** Assume a covered structure and harm caused by the collapse. While evidence concerning the absence of a quality defect is under review, joint and several liability remains unresolved. Failure of that proof after review establishes liability under this rule. Successful proof excludes it. Failed proof alone does not establish a defect as a fact.
- **Matching causes to events.** Suppose only the collapse caused the injury. Someone who caused subsidence but did not cause the collapse is outside paragraph 2 for that harm. If that person caused the harmful collapse, paragraph 2 still applies even if the project owner and contractor have proved there was no quality defect. The model assesses the two paragraphs separately and leaves allocation open.
- **Detached panel.** Confirmed management status and harm from detachment suffice for those two elements even if ownership and a subsequent fall are unresolved. The manager’s successful proof excludes liability under Article 1253 for that manager. A user whose evidence is still under review cannot rely on the manager’s result.

### Identify the payer and the proposed defendant in recourse

| Provision | Requirements for recourse | Proofs |
| --- | --- | --- |
| Article 1252(1), second sentence | Assess the project owner and contractor individually. The claimant must have paid compensation under this paragraph and the specified other person must be responsible for the same harm. | `unit_recourse_iff`, `unit_recourse_negated_iff`, `payment_boundary` |
| Article 1253, second sentence | Check which owner, manager or user paid compensation and whether the specified other person is responsible. A qualifying role alone, with no payment, gives no recourse. | `keeper_recourse_iff`, `keeper_recourse_negated_iff`, `claim_examples` |

Suppose the contractor has paid, the project owner has not, and a materials supplier is independently found responsible for the same harm. On this individual reading, the contractor may seek recourse against the supplier. The project owner cannot count the contractor’s payment as its own. If the supplier’s responsibility is unresolved, the contractor’s recourse remains open. If that responsibility is ruled out, uncertainty about payment cannot create recourse against this supplier.

The recourse inquiry concerns performance of the compensation obligation under the relevant provision. A demand, an unpaid judgment or payment for other harm does not qualify. Treating each of the two entities in Article 1252 as a potential claimant in its own right is an interpretive choice. Evidentiary sufficiency, the legal nature of payments, partial satisfaction, amounts recoverable, overlap between the two paragraphs and the boundary with [Article 1254](../../../../CnLaw/Semantics/CivilCommercial/Tort/HighAltitudeThrowingLayers.lean) require separate assessment.
