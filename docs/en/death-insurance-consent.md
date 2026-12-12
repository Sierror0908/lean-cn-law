# Death cover, the insured’s consent, ratification and withdrawal

[中文](../death-insurance-consent.md) · [Lean model and proofs](../../CnLaw/Semantics/DeathInsuranceConsent.lean)

A policyholder with an insurable interest at formation takes out death cover on another adult with full civil capacity. After formation the insured orally ratifies the cover and expressly accepts the agreed CNY 200,000 (20,000,000 fen). The insured later gives written notice of withdrawal only to the insurer. Consent under Article 34(1) was established. Without notice to the policyholder, those facts alone do not support termination under Article 2 of Interpretation III.

## Sources and scope

- [PRC Insurance Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html), third amendment of 24 April 2015, Articles 33–34. Article 33 bars both taking out and underwriting death cover on a person without civil capacity, with an exception and aggregate death benefit cap for parents insuring minor children. Article 34(3) exempts those parents from paragraph 1. The model excludes all minors, others lacking full capacity and other guardians under Article 6 of Interpretation III. It omits written consent for assignment or pledge of the policy under Article 34(2).
- [SPC Interpretation III on the Insurance Law](https://www.court.gov.cn/fabu/xiangqing/16100.html), Fa Shi [2015] No. 21, Articles 1–3. Under Article 26 it took effect on 1 December 2015 and covers cases awaiting final judgment, excluding retrials sought or ordered in cases already final before then. [Item 19 of Fa Shi [2020] No. 18](https://www.court.gov.cn/fabu/xiangqing/282631.html) amended the introduction and Article 9 effective 1 January 2021. We use the amended text and leave temporal applicability to external review.

## Reading review

Article 3 requires courts to examine insurable interest at formation and the insured’s consent to death cover and acceptance of the sum on their own initiative. Supply verified facts for one contract. An unestablished interest, an excluded insured or a zero sum yields `none`. Positive integer fen are an input constraint.

1. Article 1(1) allows valid written, oral or other expressions. Direct evidence requires agreement to cover and acceptance of the contractual sum. For every positive sum, `oral_ratification_and_formation` proves that later oral ratification gives the same result as an equivalent expression at formation.
2. Under Article 1(2), any of three findings establishes both elements independently. The insured knowingly left another person’s signature of consent on their behalf unchallenged, approved the beneficiary designated by the policyholder, or other evidence sufficiently establishes agreement to the cover. Sufficiency is assessed externally. If no route succeeds, only completed findings confirming absence of the requirement (`complete`) yield invalidity under Article 34(1). Otherwise the issue remains unresolved.
3. Record the insured’s subsequent withdrawal of that consent separately for each recipient, preferring written notice where present. Use `none` for unestablished notice. Delivery time is outside scope. Under Article 2, `termination_iff` requires prior consent and written notice to both insurer and policyholder for `mayRecognizeTermination`, leaving the decision to the court. With prior consent, oral-only or missing notice on either side yields `consentMet`, confirming only that earlier consent. We draw no conclusions about other grounds for termination, overall validity or legislative defects.
