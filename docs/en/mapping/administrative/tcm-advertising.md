---

## Review, revocation and subsequent applications for TCM medical advertising

[PRC Law on Traditional Chinese Medicine](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6955e10a898d449b8b8adb3b0f25f25d.html) (`cn_04_063`), adopted 2016-12-25, effective 2017-07-01 under Article 63.
Module `CnLaw.Semantics.Administrative.TraditionalChineseMedicine.Advertising`. Theorem prefix `CnLaw.Semantics.TCM.Advertising`.

`reviewMapping` links lack of approval and matching content in Article 19 to the corresponding review states, and mismatch to Article 57(1). Unknown approval and pending comparison remain evidence states. Anonymous examples retain the synthetic controls.

| Provision | Rule and synthetic controls | Public theorems |
|---|---|---|
| 19 | A medical institution needs approval from the provincial TCM authority where it is located, matching content and Advertising Law compliance. A known Advertising Law violation defeats compliance even if approval is unknown. | `compliant_iff`, `approval_limits` |
| 57(1) | Publication of content differing from the approved version requires the original reviewer to revoke that approval. No publication means no trigger. Without approval there is no such document to revoke. | `revoke_iff` |
| 57(1) | The reviewer must decline the same institution’s ad review applications for one year. Before (−1), during (0) and after one full year (1) yield no, yes and no. A different institution falls outside this bar. Unknown timing remains unresolved if other conditions hold. | `refuse_iff`, `missing_period` |
| 57(2) | Publication without approval or a separate violation outside paragraph 1 leads to referral to the Advertising Law. Mismatch alone does not. A distinct violation can trigger referral alongside revocation. | `refer_iff` |

Ad classification, institution, valid approval, publication, content comparison, other violations and timing require external findings. Completed legal years use negative values for pre-period dates. No start date or fixed day count is assumed. A duty to revoke does not establish execution. Expiry removes only this ground for refusal.

**Pending legal review** covers the distinction by conduct when one ad involves different violations. Compare [Advertising Law Art. 46](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_5474cf75173c45d6a0379730fb4e8d97.html), [Measures for Medical Advertising Arts. 13, 17 and 21](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_6584dc1c94c2408db7c73f0b5e3d225a.html) and [Medical Advertising Supervision Guidelines item 4](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2025/art_cd56662cf13b4ad59eabfe31cb1122e1.html). Certificate validity and the application bar are separate. Referral leaves penalties, cumulation and non-penalization open. Independent Norm comparison is pending. No new defect is asserted.

### Cross-reference and registration of existing proofs

- Article 28 (cross-reference only). The proof from [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) is registered only in [#1862](https://github.com/lean-cn-law/lean-cn-law/pull/1862). `tcm_art28_and_firearms_art30_prefecture_city_gap` shows only the absence of a city government with districts in two modeled divisions (lead `0b92a912c319`). It does not establish the absence of a filing authority in practice.
- Article 54(1), [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771). `ClinicScope.admissible_iff` and `ClinicScope.edges1` verify the mandatory fine of 1,000,000–3,000,000 fen inclusive for TCM clinics conducting medical activities beyond their filed scope.
