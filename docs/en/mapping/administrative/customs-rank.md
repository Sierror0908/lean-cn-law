---

## Customs rank adjustments after a change of post

The [PRC Customs Ranks Regulations and Presidential Order No. 85](https://www.shanghai.gov.cn/nw9771/20200906/0001-9771_681.html) record adoption, promulgation and entry into force on 2003-02-28. National ID `cn_04_041`, module `CnLaw.Semantics.Administrative.CustomsRank.Adjustment`, namespace `CnLaw.Semantics.CustomsRank`.

| Provision | Executable rule and result | Public theorems |
| --- | --- | --- |
| Art. 7(1)–(5) | `level` assigns consecutive values 1 through 13 from 二级关务员 to 海关总监 without duplicates or gaps. | `level_unique`, `levels_exact` |
| Art. 8(1)–(10) | `band` returns inclusive lower and upper ranks for the new post. Only 署级正职 and 署级副职 have single-rank bands. | `band_ordered`, `single_rank_iff` |
| Art. 15 | `raiseToFloor` requires promotion to the floor when the post is upgraded and the old rank falls strictly below it. | `raise_iff`, `raise_pending_iff` |
| Art. 19 | `lowerToCeiling` requires reduction to the ceiling upon reassignment to a lower post for inability to perform the current duties if the old rank strictly exceeds that ceiling. Approval authority follows the original rank. | `lower_iff`, `lower_pending_iff` |
| Arts. 15 and 19 | Neither rule triggers inside the band. The same original rank and new post cannot require both adjustments. | `within_band`, `exclusive` |

For a new 科级正职 post, a post upgrade requires moving from 三级关务督办 to 二级关务督办. Neither 二级关务督办 nor 一级关务督办 triggers that duty. For the specified downward reassignment, 一级关务督察 must fall to 二级关务督察, with approval authority determined by 一级关务督察. Neither 二级关务督察 nor 三级关务督察 triggers the reduction. Above the ceiling, an unverified cause leaves the duty pending and a disproved cause rules it out.

The caller verifies customs rank status, original rank and new post. The model neither maps modern civil service grades to statutory posts nor covers police ranks. It decides only the specified duties and leaves other promotion grounds, training, approval and actual implementation open. Procedures under Arts. 11, 16 and 17 and disciplinary reduction under Art. 20 need separate review.
