---

## Officers in active service · Posting restrictions and recusal

[Chapter IV, Arts. 30–32](https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html) of the PRC Law on Officers in Active Service (`cn_04_014`), second amendment of 28 December 2000. The [amending decision](https://zfgb.fujian.gov.cn//7308) took effect on promulgation.
Module `CnLaw.Semantics.Administrative.ActiveOfficers.Recusal` tests the text of this edition. Check the [temporary adjustments during reform](https://npc.people.com.cn/n1/2016/1226/c14576-28975268.html) separately for appointments in individual cases.

| Article | Model and theorems | Conditions and synthetic boundaries |
| --- | --- | --- |
| 30 | `withinThree`, `collateral_status`, `listed_iff` | Spouse, lineal blood relative, collateral blood relative within three generations, or close relative by marriage. Counting oneself as generation 1 is an input convention. Counts 0 and 1 are unresolved, 2 and 3 qualify, and 4 or more exclude only the collateral branch. |
| 30 | `pairBan_iff`, `posting_boundary` | Both officers must be listed relatives. Direct hierarchy, one intervening level of leadership, direct reporting to the same superior in the same unit, or serving in the office where the other holds leadership suffices. A shared direct superior alone across units is insufficient. |
| 31 | `homeBan_iff`, `home_exception`, `home_boundary` | An officer heads a military subdistrict (division-level garrison) or a county, city or municipal district people's armed forces department at their place of origin. In the district example, special work needs denied, confirmed or unknown yield a prohibition established, excluded or unresolved respectively. |
| 32 | `relativeInterest_iff`, `recusal_iff`, `task_exception`, `recusal_boundary` | An officer on duty must recuse for their own interests or those of a listed relative. Combat and other emergency duties each exclude this obligation. Only kinship carries over. A generation-3 relative without an interest and a generation-4 relative with one do not trigger recusal absent other ties or personal interests. |

The list is exhaustive. An empty list means no other persons after checking. Represent incomplete inquiries with an unknown entry. Close affinity, place of origin, special needs and task classification require external findings. Failure to trigger one rule grants no permission. Independent Norm comparison and legal review remain pending.

### Existing audit proofs registered here

[PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) supplied both proofs in `CnLaw.Findings.NationalAudit.Administrative`. Each unchanged proof can be registered only once.

- Art. 45 records `activeDutyOfficer_art45_art47_direct_deontic_conflict` (`d5bd7d3c5737`). Read with Arts. 43 and 47, the prior model produces both a bar and a duty to leave service given 5 years against 8 and a staffing constraint. Exceptions and coordination remain under review.
- Art. 54 records `activeDutyOfficer_art54_1989_vs_2000_conflict` (`77743d706c5e`). The year comparisons differ in 1989–1999. Distinguish commencement of the original regulations from that of the amendment. The proof does not establish retroactivity.
