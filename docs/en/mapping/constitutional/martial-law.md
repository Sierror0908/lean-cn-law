---

## Lifting martial law and returning temporarily requisitioned property

[PRC Martial Law](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3512088.html), adopted, promulgated and effective on 1 March 1996. See the [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf).
Module `CnLaw.Semantics.Constitutional.MartialLaw.Lifting` uses namespace `CnLaw.Semantics.Constitutional.MartialLaw`. The checks cover the specified statutory conditions only. Facts may be established, negated or undetermined.

| Provision | Rule and boundary | Theorems |
| --- | --- | --- |
| Art. 3(1)–(2) | Nationwide or across entire provincial-level units, the State Council submits the proposal, the NPC Standing Committee decides and the President issues the order on that decision. For part of a provincial-level unit, the State Council decides and the Premier issues the order. | `procedure_iff` |
| Art. 12(1)–(2) | Once the emergency underlying martial law under Art. 2 ends, martial law must be lifted promptly. Check the lifting steps separately for the relevant territory. Unverified scope leaves the procedure undetermined. | `mustLift_iff`, `lifting_routes` |
| Art. 17(1), final sentence, and (2) | Requisition requires a receipt. Completion of use or lifting of martial law triggers prompt return. For damage caused by requisition, a people's government at or above county level must provide corresponding compensation under relevant state rules. | `returnDue_iff`, `either_event`, `return_pending`, `compensationDue_iff`, `lifting_duty_before_return` |

In a synthetic case the emergency has ended, martial law remains in place, use continues and requisition caused damage. Receipt and compensation duties have arisen. Return becomes due if either use ends or martial law is lifted. With continuing use and unverified lifting, return remains undetermined. The model sets no fixed deadline and leaves requisition powers, the specific government responsible and amounts outside its scope.

**Prior evidence and review**　[PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) supplied `CnLaw.Findings.NationalAudit.Constitutional.martialLaw_art31_non_martial_detention_lacks_art27_safeguard`, registered once under Art. 31. Its Boolean witness compares Arts. 21 and 27 without exhausting detention conditions or other safeguards. Finding `0f594a205803` remains open for review. Reviewers should also check whether Art. 12(2) carries over the issuance step.
