## Property remedies under Article 36(2)–(5) of the State Compensation Law

The [State Compensation Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c51fa794e71343f2b1ff9f42502df99a.html) was amended for the second time on 26 October 2012, [effective 1 January 2013](https://www.audit.gov.cn/n7/n34/n58/c109673/content.html). The national library locator is `cn_02_025#art36`. In `CnLaw.Semantics.StateCompensationProperty`, `decideRelief` returns a result only when infringement of property rights causing harm has been established (`result_iff`, `excluded_iff`). Each input covers one path for one asset. Causation and the duty to return are determined externally.

| Item | Facts and outcome | Theorems |
|---|---|---|
| (2) | Lift the corresponding sealing, seizure or freeze. This is the only step under this item unless the measure caused damage or loss, in which case items (3) and (4) also govern as applicable. | `release_iff`, `release_only`, `release_and_remedy` |
| (3)–(4) | Restore damaged property due for return when possible. Otherwise assess compensation according to the extent of damage. Defer if feasibility is unknown. Loss requires corresponding compensation. | `restore_iff`, `damage_outcomes`, `loss_iff` |
| (5) | Pay auction proceeds or the proceeds of a non-auction sale where manifest undervaluation has been ruled out. A non-auction price manifestly below the property's value calls for assessment of corresponding compensation. Defer if that finding is pending. | `proceeds_iff`, `sale_findings`, `ordinary_prices` |

Proceeds are in whole fen. The proceeds path accepts one fen and above and flags zero solely for input review. The model takes manifest undervaluation as an external finding without a percentage test. It leaves compensation amounts, interest under item (7) and competing claims after successive dispositions outside its scope.
