---

## 行政诉讼法第82–84条 · 简易程序准入、独任审限与转普通程序

[法律原文](https://ipc.court.gov.cn/zh-cn/news/view-396.html)（cn_09_002），2017-07-01 施行，2026-12-15 核对。

模块 `CnLaw.Semantics.Procedural.AdministrativeLitigation.SummaryTrack`，命名空间 `CnLaw.Semantics.AdministrativeLitigation.SummaryTrack`。

| 条文 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| 82 | 仅涉款案件按分比较。0、1、199999、200000分通过数额项，200001分不符。涉款但数额缺证为未定，非涉款不按零元。 | `amount_iff`、`cent_boundary` |
| 82 | 依法当场作出、额度内或政府信息公开三者择一，另须事实清楚、权义明确、争议不大。超过门槛仍可走信息公开一项，需要法院调查则未通过事实筛查。 | `merits_iff`、`disclosure_and_investigation` |
| 82 | 其他一审案件须征求意见。各方同意可行，依意见第8条各自收悉后五日均届满且无按期异议也可行。仅沉默而未届满不够。 | `consultation_iff`、`silence_requires_expiry` |
| 82 | 仅一审可依上述路径准入。发回重审、审判监督再审或已经转普均排除，不能以同意覆盖。 | `access_iff`、`exclusions_override` |
| 83 | 保持简易至审结，须一名审判员独任。立案起核定用时0、44、45日符合，46日不符，缺证未定。两人或无审判员资格不符。 | `completion_iff`、`time_and_seats` |
| 84 | 简易在审发现不宜适用即应裁定转普。因复杂需转普另核届满前裁定及向双方书面通知合议庭组成和相关事项，单有裁定不够。 | `transfer_iff`、`complex_performance`、`ruling_alone` |

[行诉法解释第102、105条](https://www.court.gov.cn/zixun/xiangqing/80342.html)（2018-02-08）要求当事人事实陈述基本一致、有相应证据、无需法院调查即可查明。权义能够区分，合法性、责任等无实质分歧，均以法院判断为据。转普审限仍自立案起算。

[繁简分流意见第8、12条](https://www.court.gov.cn/shenpan/xiangqing/306061.html)（2021-06-01）分别支持征询和不得转回。各方反馈矛盾须先核实。第二款“前款规定以外”的归类另核，第一款证据不足不自动转入第二款。准入不强制适用。依第101条等另核期间起点、扣除与顺延。转普第二输出只查复杂情形的履行，其他不宜事由下该项为否不代表违法。
