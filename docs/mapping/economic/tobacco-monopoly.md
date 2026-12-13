---

## 烟草专卖法｜邮寄、异地携带与个人入境

[《中华人民共和国烟草专卖法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_e3403edbcb0d4b469b4d430191d10030.html)（cn_05_010，2015-04-24 第三次修正）与[实施条例](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1679)（2023-07-20 第四次修订，国家行政法规库 LawID 1679）。[数量模型](../../../CnLaw/Semantics/Economic/TobaccoMonopoly/QuantityLimits.lean)的命名空间为 `CnLaw.Semantics.TobaccoMonopoly`。

| 条款 | 核验问题 | 定理 |
|---|---|---|
| 第2条第1、2款 | 九种专卖品中仅卷烟、雪茄烟、烟丝、复烤烟叶为明列制品。 | `product_iff` |
| 第22条 | 邮寄、异地携带各取本行为限量。烟叶或制品严格超限才违反本条。 | `excess_iff`、`breach22_iff` |
| 第23条 | 个人入境携带仅就制品判断，另取入境限量。 | `breach23_iff` |
| 第29条第3款 | 转引第1款须异地携带、超限且数量较大。已超限时，后者未核定则转引未定。 | `refer29_iff`、`carry_large_decides` |
| 条例第52条第（四）项 | 邮寄和异地携带均列入。按超出部分至少等于限量理解，超限且总量达到两倍即转引第（一）项。 | `refer52_iff`、`below_double`、`mail_split` |
| 缺证与端点 | 限量缺证保留未定。合成限量 10 时邮寄烟叶 9、10 未超，11 已超，19 未达条例门槛，20、21 达到。零限量下 0、1 仅测算术边界。 | `missing_limit`、`boundaries` |

品类、行为、适用限量及同尺度数量须外部核实。两层比较使用已核定相同的限量。入境事实和异地携带事实可分别核验。不推定海关后果、处罚金额或新型烟草制品的参照适用。

### 待法学复核

[历史初筛](../../../reports/national_300_semantic_audit/all_screened.jsonl)的 `d14ffa0245a4`、`1b4acd17759e` 涉及邮寄处罚。对任一正限量，邮寄烟叶恰达两倍时，法律第29条第3款不转引，条例第52条第（四）项转引。故不能从前者推得邮寄一概无罚则。后条线索提到的法律第38条涉及检查与妨碍执行职务。请复核条例列入邮寄的授权依据、倍数口径与“数量较大”的关系。此处仅证转引范围差别，未认定立法缺陷。

### 第41条第1款补登记

[PR #1517](https://github.com/lean-cn-law/lean-cn-law/pull/1517) 的[全国扫描证明](../../../CnLaw/Findings/NationalZ3Discoveries.lean)未改动。`reconsideration_15day_clashes_with_art20` 比较相同计日输入下第16至60日的复议期限判断（已有线索 `3d4b281cbd25`）。`reconsideration_patched_consistent` 仅为统一至60日的假设修法对照。未核定个案起算、时际适用或救济结果。
