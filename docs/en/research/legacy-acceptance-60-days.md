# When does the 60-day period to accept a legacy start if the legatee learns of the death 75 days later?

In this hypothetical, the starting date still needs legal review. The legatee knew of the gift in advance, learned of the death 75 days later and accepted the next day. Acceptance is late if time runs from death and timely if it runs from notice as proposed in a consultation draft.

## One declaration, two deadlines

A valid will leaves personal property to a friend outside the class of statutory heirs. The friend already knows about the gift. Suppose the testator dies on 10 January 2026. The friend learns of the death on 26 March, 75 days later, and makes and delivers a declaration of acceptance on 27 March.

Assume the dates of knowledge are supported by evidence, there was no earlier acceptance or waiver, the declaration is otherwise valid and neither deadline needs an extension. Change only the triggering event. Day one is the following day.

| Assumed trigger | Day 1 | Day 60 | Declaration on 27 March |
| --- | --- | --- | --- |
| Death on 10 January (unverified extrapolation) | 11 January | 11 March | Day 76, late |
| Notice of death on 26 March (draft proposal) | 27 March | 25 May | Day 1, timely |

## What do the sources establish?

**Statute in force.** China adopted the [Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html) on 28 May 2020. It took effect on 1 January 2021. Under Article 1121(1), succession opens at death. [Article 1124(2)](https://sdcourt.gov.cn/dyzy/372897/xfsd57/6177965/index.html) gives a legatee sixty days after learning of the legacy to accept or decline it. Silence through expiry counts as a waiver. Articles 201 and 203 govern counting and the final day. The date of death alone cannot establish when the friend learned of it.

**Case commentary.** According to the [Beijing Shijingshan District People’s Court account of 27 February 2024](https://sjsqfy.bjcourt.gov.cn/article/detail/2024/02/id/7818576.shtml), the testator died on 3 July 2022 and the legatee presented the will at the funeral on 5 July. Applying the court’s explanation about counting from death to a delay of 75 days still needs direct support.

**Proposed rule.** On 10 November 2026 the Supreme People’s Court published a [consultation draft of Succession Interpretation II](https://www.court.gov.cn/hudong/xiangqing/516691.html). Article 12(1) proposes counting from knowledge of death if the legatee already knew of the gift before succession opened. This comparison gives the draft no binding force.

## What did Lean prove?

With 10 January as day zero, the friend learns of the death on day 75 and declares acceptance on day 76. These two lines from [the proof of `march_declaration`](https://github.com/lean-cn-law/lean-cn-law/blob/22a3141e50847fce61c74cdf86687ae5d0c270b2/CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance.lean#L215-L223) show the two outcomes.

```lean
assess some .caseDeath 0 (.beforeDeath (some 75)) 76 = .late ∧
assess some .draftNotice 0 (.beforeDeath (some 75)) 76 = .within
```

[The disagreement proof](https://github.com/lean-cn-law/lean-cn-law/blob/22a3141e50847fce61c74cdf86687ae5d0c270b2/CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance.lean#L225-L229) uses the same declaration under both readings. [The model’s scope rule](https://github.com/lean-cn-law/lean-cn-law/blob/22a3141e50847fce61c74cdf86687ae5d0c270b2/CnLaw/Semantics/CivilCommercial/Succession/LegacyAcceptance.lean#L31-L38) excludes both late-notice comparisons from its current rule set. Lean checks the consequences of each assumption. It cannot weigh evidence or decide which date a court should use.

## Which judgment would help?

[Contribute to the legal review](https://github.com/lean-cn-law/lean-cn-law/issues/172) with the text, date and relevant passages of a final judgment. Separate findings of fact from the court’s reasoning. We are looking for prior knowledge of the gift, first notice of death more than sixty days later, no earlier declaration and a result that turns on the starting date.

- **Source check (2026-12-16)** covers the editions above. If a final interpretation appears, preserve the draft comparison and [trace the impact of the change](https://github.com/lean-cn-law/lean-cn-law/issues/2147) by checking wording, effective dates and affected conclusions separately.
- **Proof check (2026-12-16)** passed for the linked version of the legacy module with Lean 4.36.0.
- **Human review (2026-12-16)** remains open for the late-notice trigger and this account of the law.
