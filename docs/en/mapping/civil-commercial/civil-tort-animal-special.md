## Animal liability under Articles 1248–1250 of the Civil Code

The [Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html) was adopted on 2020-05-28 and took effect on 2021-01-01 (`cn_03_001`). Each rule in the [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Tort/AnimalSpecialLiability.lean) cites the [Chinese text of the Tort Liability Book](../../../../corpus/civil_code_tort.md).

Module `CnLaw.Semantics.CivilCommercial.Tort.AnimalSpecialLiability` · namespace `CnLaw.Semantics.CivilCommercial.Tort.AnimalSpecialLiability`.

| Provision | What the model checks | Proofs |
| --- | --- | --- |
| Article 1248 | When a zoo animal causes harm, the zoo bears tort liability if it fails to prove that it fulfilled its management duties. Proof of compliance establishes the statutory exemption. The model tracks these outcomes separately. | `art1248_liability_iff`, `art1248_liability_negated_iff`, `art1248_exemption_iff`, `art1248_exemption_negated_iff` |
| Article 1248, evidence | Once harm by a zoo animal is established, pending proof leaves both outcomes open. If the animal falls outside the provision, both outcomes are negative. | `art1248_proof_outcomes`, `art1248_outside_zoo` |
| Article 1249 | For each person, check the period of abandonment and the period of escape separately. The animal must cause harm during the relevant period and the person must be the original keeper or manager for that incident. | `art1249_former_keeper_iff`, `art1249_former_keeper_negated_iff` |
| Article 1249, timing | The role in one incident cannot be paired with the period of a different incident. One complete match suffices even if the other remains uncertain. | `art1249_no_cross_match`, `art1249_period_edges` |
| Article 1250, first sentence | If a third party’s fault leads the animal to cause harm, the injured person may claim compensation from the keeper or manager or from the third party. Both routes arise on the same facts. | `art1250_claims_iff`, `art1250_claims_negated_iff` |
| Article 1250, second sentence | Recourse against the third party also requires that the keeper or manager seeking recourse has paid compensation for that harm. Payment alone cannot establish causation. | `art1250_recourse_iff`, `art1250_recourse_negated_iff`, `art1250_before_payment`, `art1250_payment_effect`, `art1250_causation` |

The decision maker supplies the findings on the animal, evidence of compliance, periods, parties, fault, causation and payment. The model leaves priority between provisions, outstanding balances and the amount recoverable to separate analysis.

[Worked examples](../../topics/civil-commercial/civil-tort-animal-special.md) · [Coverage entries](../../../../data/semantic_coverage/civil-tort-animal-special.json) · [中文](../../../mapping/civil-commercial/civil-tort-animal-special.md)
