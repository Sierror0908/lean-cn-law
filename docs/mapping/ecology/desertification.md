---

## 防沙治沙法 · 治理方案、验收与并处罚款

[《中华人民共和国防沙治沙法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673626.shtml)（2002-01-01 起施行，2018-10-26 修正施行文本，`cn_07_012`）。
模块 `CnLaw.Semantics.Ecology.Desertification.Treatment`，命名空间 `CnLaw.Semantics.Desertification`。

| 条款 | 规则和证明范围 | 公开定理 |
|---|---|---|
| 第28条第1款 | 从事营利性治沙的单位或个人未按方案治理，构成第一路径。 | `planBreach_iff` |
| 第29条 | 完成任务触发申请验收义务。合格由受理部门发证，不合格由治理者继续治理。未验收与情况不明分开。 | `duties_spec` |
| 第41条 | 第一条路径或验收不合格又不按要求继续治理。县级以上地方政府负责受理营利性治沙申请的行政主管部门责令停止违法行为、限期改正。 | `violation_iff`、`order_iff` |
| 第41条 | 可并处治理费用一至三倍罚款，两端均含。费用未定不能确认金额合规。 | `fine_iff`、`unverified_cost`、`fine_boundaries`、`zero_cost` |

**合成对照**　营利性治沙者按方案治理但验收不合格，按要求继续治理则两路径均不成立，未按要求继续则第二路径成立，履行情况不明则待核。费用为 1 分时，1、2、3 分在区间内，0、4 分在区间外。费用为 0 分时只有 0 分满足倍数关系，不能据此认定可以作出零元处罚。

**待复核**　第二路径沿用第29条的治理者表述，未将受理机关名称中的营利性另作主体限制。具体适用范围、费用核定与并罚裁量需另核。
第46条另见全国扫描 `e1244cc168b9`（[PR #380 快照](https://github.com/lean-cn-law/lean-cn-law/pull/380)已有 `CnLaw.Generated.NationalAudit310.all_repealed_citations_verified`）。该批量证明检查目标法的废止时间，未计入本专题登记。
