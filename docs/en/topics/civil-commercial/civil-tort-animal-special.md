# Who can claim compensation for harm caused by an animal?

[中文](../../../topics/civil-commercial/civil-tort-animal-special.md) · [Provisions and proofs](../../mapping/civil-commercial/civil-tort-animal-special.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Tort/AnimalSpecialLiability.lean)

Suppose someone negligently startles a dog and the dog bites a passerby. The causal link is established. The keeper has yet to pay compensation. Who can the passerby claim against? Can the keeper already seek reimbursement from the person who startled the dog?

Article 1250 of the [Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html) (adopted 2020-05-28, effective 2021-01-01) answers the two questions in separate sentences. The injured person can seek compensation from the keeper or manager or from the third party. The keeper or manager acquires a right of recourse against the third party after paying compensation.

## What changes when the keeper pays?

The table concerns the same animal, harm and third party at fault. Causation is established in the first three rows and varies in the last two. The third column records the two routes that arose when the harm occurred. It does not imply a right to double recovery.

| Did the fault lead to this harm? | Has the keeper or manager paid? | Injured person’s choice of claims | Recourse against the third party |
| --- | --- | --- | --- |
| Yes | No | Established | Negated |
| Yes | Unknown | Established | Undetermined |
| Yes | Yes | Established | Established |
| Unknown | Yes | Undetermined | Undetermined |
| No | Yes | Negated | Negated |

The payment must cover this harm and come from the keeper or manager seeking recourse. A payment by the third party cannot establish that fact. The model leaves the effect of partial payment and the amount recoverable open.

## Does submitting records establish the zoo’s exemption?

Under Article 1248, the question is whether the zoo can prove that it fulfilled its management duties. Suppose a zoo animal injured a visitor and the zoo submits inspection records. Both liability and exemption remain undetermined while the evidence is under review. If the zoo proves compliance, it is exempt. If it fails to do so after review, it bears liability. If the animal falls outside the provision, both results are negative. Other grounds for liability require separate analysis.

## Is an earlier escape enough to hold a former manager liable?

Article 1249 connects the period of harm to the original keeper or manager for that incident. Suppose a dog escapes while under one person’s management. After it is recovered, a second person keeps it. The dog is later abandoned and bites a passerby during that period. Assume the first person was involved only in the earlier escape and the second was the original keeper for the abandonment. The earlier role cannot establish liability for the later incident. The second person’s role matches the relevant period. If the time of the bite is still unknown and no other ground under Article 1249 is established, that person’s liability remains undetermined.

## Scope

The examples apply each provision separately to one animal, one injury and the relevant parties. An undetermined result leaves a fact open. A negative result rules out only the specified consequence. Assessing evidence, dating each period, identifying parties, finding causation and resolving overlapping grounds of liability require separate review. See the [model for Articles 1245–1247](../../../../CnLaw/Semantics/CivilCommercial/Tort/AnimalLiabilityLadder.lean).
