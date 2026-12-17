---

## 中医医疗广告的审查、撤销与后续申请

[《中华人民共和国中医药法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_6955e10a898d449b8b8adb3b0f25f25d.html)（`cn_04_063`，2016-12-25 通过，依第 63 条自 2017-07-01 施行）。
模块 `CnLaw.Semantics.Administrative.TraditionalChineseMedicine.Advertising`，定理前缀 `CnLaw.Semantics.TCM.Advertising`。

`reviewMapping` 将未经批准、内容相符对应到第 19 条，将内容不符对应到第 57 条第 1 款。批准未明和比对未定仅为证据状态。合成对照保留为匿名示例。

| 条款 | 规则与合成对照 | 公开定理 |
|---|---|---|
| 19 | 医疗机构拟发布中医医疗广告，须经所在地省级中医药主管部门批准、内容相符且符合广告法。批准未明而广告法已确认不合规，仍不满足条件。 | `compliant_iff`、`approval_limits` |
| 57 第 1 款 | 已发布且与批准内容不符，原审查部门应撤销该广告批准文件。未发布不触发，未经批准无该文件可撤。 | `revoke_iff` |
| 57 第 1 款 | 同一机构的广告审查申请一年内不受理。期前（−1）、期内（0）、已满一年（1）依次为否、是、否。换机构不触发；其他要件齐备而期间未知则待定。 | `refuse_iff`、`missing_period` |
| 57 第 2 款 | 未经批准发布或另有前款以外违法行为，转致广告法。仅内容不符不触发该转致；另有违法时两项判断可同时成立。 | `refer_iff` |

广告属性、机构及批准效力、发布、内容比对、其他违法与法定期间位置均由外部核定。期间用已满年数，负值表示期前，不推定起算日或固定天数。撤销义务不表示已经执行。只判断本条事由，期满不保证受理。

**待法学复核**：按行为区分两款是否适当，尤其是同一广告兼有不同违法行为时。参照[广告法第 46 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_5474cf75173c45d6a0379730fb4e8d97.html)、[医疗广告管理办法第 13、17、21 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_6584dc1c94c2408db7c73f0b5e3d225a.html)与[医疗广告监管工作指南第 4 项](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2025/art_cd56662cf13b4ad59eabfe31cb1122e1.html)。证明有效期与不受理期分开。转致不决定处罚、并罚或不予处罚。尚无独立 Norm 对照，未认定新缺陷。

### 同法既有证明的交叉引用与补登记

- 第 28 条（仅交叉引用，由 [#1862](https://github.com/lean-cn-law/lean-cn-law/pull/1862) 登记，此处不重复登记），[#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `tcm_art28_and_firearms_art30_prefecture_city_gap` 仅证明模型中两类区划无设区的市级政府（线索 `0b92a912c319`），不推断现实无备案机关。
- 第 54 条第 1 款，[#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `ClinicScope.admissible_iff`、`ClinicScope.edges1` 核验中医诊所超备案范围开展医疗活动的必处罚款闭区间 1,000,000–3,000,000 分。
