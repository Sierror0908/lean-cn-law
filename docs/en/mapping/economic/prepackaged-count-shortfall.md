# Can every package stay within tolerance while the lot average falls short?

Yes. Consider a complete lot of two identical packages marked 101 items each. Assume verified counts and no mandatory national standard prescribing the permissible deficiency. One percent of 101 is 1.01, so the count table allows a deficiency of two items.

| Actual counts | Individual comparison under Article 8 | Lot mean under Article 9(1) |
| --- | --- | --- |
| 99, 99 | Both within tolerance | 99, short |
| 98, 104 | First exceeds tolerance | 101, exactly enough |
| 100, 101 | Both within tolerance | 100.5, short |

If these packages are a sample, Article 9(2) directs the lot assessment to the metrological specifications. Individual comparisons describe the inspected packages only. The last column cannot establish the lot result.

## Sources and proofs

Module `CnLaw.Semantics.Economic.PrepackagedGoods.CountShortfall`, namespace `CnLaw.Semantics.PrepackagedGoods.CountShortfall`.

SAMR issued the [Measures for Metrological Supervision of Prepackaged Commodities](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_7ca30c3e1b47458cace623dbaab78389.html) by Order 70 on 16 March 2023. Article 21 brought them into effect on 1 June 2023 and repealed the earlier measures under Order 75. The [Lean model](../../../../CnLaw/Semantics/Economic/PrepackagedGoods/CountShortfall.lean) cites the count cells and double-asterisk note in [Annex 3](https://www.samr.gov.cn/cms_files/filemanager/1647978232/attach/20234/W020230322568972597689.docx) through Article 8, using plain text for the subscript in Qn. Counts refer to items inside each package.

| Authority | Boundary | Theorems |
| --- | --- | --- |
| Articles 8 and 20(5), Annex 3 | A shortage of one exceeds tolerance at 50 and falls within it at 51. Above 50 use the smallest integer covering one percent. The allowance rises from one at 100 to two at 101 | `no_shortfall_through_fifty`, `least_whole_count`, `hundred_step`, `shortage_iff` |
| Article 9 | Compare the total with the declared count times the number of packages. Separate empty lots, samples and unknown evidence | `whole_iff`, `incomplete_evidence` |
| Articles 8 and 9 | Above 50, two packages each short by one lower the mean. An equal surplus can offset an excessive shortage in the mean | `each_within_batch_below`, `batch_equal_first_below` |
| Article 10 | Defer to a mandatory national provision on deficiency or flag uncertainty. Keep the mean separate | `standard_priority`, `standard_keeps_average` |
| Articles 2 and 20(3) | Exclude medicines, hazardous chemicals and cases outside scope. Withhold comparisons for unverified counts | `outside_scope`, `unverified` |

Before calling `assess`, establish domestic activity, sale purpose, prepackaging, quantity range and uniform count markings. External checks cover authorized inspection under technical specifications, product and lot identity, moisture and environmental effects under Articles 11–13 and 20. The arithmetic accepts zero without validating the label. The model leaves overfill, overall compliance and penalties open. Mass and volume rounding rules are outside scope.

## When is more evidence needed?

`assess` checks Article 2 first. Cases known to be outside scope return `excluded`, including medicines and hazardous chemicals. Callers must establish scope before calling the model. An unknown fact cannot establish exclusion. For an in-scope case with unverified counts, the individual list is empty and the lot result is `unresolved`.

Once counts are verified, uncertainty about the Article 10 standard suspends only individual comparisons. Uncertainty about whether the data cover the whole lot suspends only the mean comparison. Each `unknown` input produces `unresolved` for the affected comparison. Only an empty list submitted as a whole lot yields `noData`. These states record missing evidence or data. For each comparison, `within` means the corresponding inequality holds and `below` means it fails.

For verified inputs in scope, `each_position` preserves the result at each original index and `whole_below_iff` characterizes a shortfall for a nonempty whole batch. For 101 declared units and counts of 98, 104 and 101, only the first package exceeds the allowance. The mean is exactly 101. `report_boundaries` keeps an empty list, sampling and unknown evidence distinct.

For verified whole lots in scope, `report_whole_average` shows that the report preserves the Article 9(1) mean comparison whether a separate shortfall standard applies, is absent or is still being checked. If all three packages in a lot contain exactly the declared 101 units each, the mean meets the threshold.

For any marked and actual counts, `within_iff` covers the single-package result when no special standard applies. With 102 marked items, the tolerance is two. A package containing exactly 100 items is within tolerance. If the only other package contains 104 items, the lot mean is exactly 102.
