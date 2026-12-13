---

## Police rank adjustments after a change of post

[Regulations of the PRC on Police Ranks of the People's Police](https://www.zsfy.gov.cn/article/view/cateid/7383/id/48894.html), adopted on 1 July 1992. The model uses the revision of 27 August 2009, checked on 13 December 2026. National ID `cn_04_017`. Module and namespace `CnLaw.Semantics.Administrative.PoliceRank.Adjustment`.

| Provision | Model and public theorems | Scope of verification |
| --- | --- | --- |
| Art. 7 para. 1 | `level`, `level_injective` | The 13 ranks in five classes have distinct values from 1 (二级警员) to 13 (总警监). |
| Art. 8 items 1–10 | `band`, `endpoints`, `administrative_ranges` | All ten administrative bands include both endpoints. The clerk post covers exactly five ranks from 一级警司 down to 二级警员. |
| Art. 9 items 1–3 | `inBand`, `technical_ranges` | The three technical posts have separate bands. The junior band covers exactly five ranks from 三级警督 down to 一级警员, excluding 二级警员. |
| Art. 16 | `promotion_iff`, `promotion_boundary` | Promotion in post requires a raise to the new minimum only if the current rank falls below it. For 处级正职, 三级警督 must rise to 二级警督. Equality triggers no adjustment. |
| Art. 20 first sentence | `reassignment_iff`, `reassignment_boundary` | Reassignment to a lower post due to unfitness requires a reduction to the new maximum only when exceeded. For a junior technical post, 二级警督 must fall to 三级警督. Equality triggers no adjustment. |

`within_band` rules out both duties inside the band. `pending_iff` distinguishes missing evidence from a negative finding. For an officer above the ceiling after reassignment to a lower post, ruling out unfitness as the cause defeats the Art. 20 trigger. An unknown cause leaves it pending.

Officer status, current rank and new post must be known. The technical prefix adds no rank. The result identifies the statutory target only. Other promotion routes, training, approval authority and actual implementation remain outside scope. No conflict surfaced within these rules. The interaction between Art. 17 training and Art. 16 targets awaits legal review and the model awaits independent Norm comparison.
