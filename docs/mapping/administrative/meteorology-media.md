## 气象预报与灾害性天气警报的媒体传播

[《中华人民共和国气象法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230714_3162873.html)（2016-11-07 第三次修正并施行，`cn_04_037`）。
模块 `CnLaw.Semantics.Administrative.Meteorology.Media`，定理命名空间 `CnLaw.Semantics.Meteorology.Media`。
先核实主体和行为，再分别检查每日播刊、单次传播和责任。事实未定不按否定处理。

| 条款 | 判断与边界 | 公开定理 |
| --- | --- | --- |
| 第24条第1款 | 广播、电视台站或省级人民政府指定的报纸须安排专门时间或版面，每天至少播刊公众预报或灾害性天气警报之一。仅播警报也可满足内容要求。报纸当日两者均未刊且指定待查，违反待定。 | `dailyBreach_iff`、`silentPaper` |
| 第25条首句 | 广播、电视、报纸、电信等媒体向社会传播气象预报或灾害性天气警报，逐项查主管机构所属台站供稿、适时性、发布时间及台站名称标注。指定报纸的限制不带入本条。 | `transmissionBreach_iff` |
| 第38条第（二）项 | 就公众预报或灾害性天气警报，未使用规定的适时信息触发有权气象主管机构责令改正、给予警告。该项成立必违反第25条首句，反向不成立。仅漏标发布时间或仅传播其他预报时有反例。 | `correctionAndWarning_iff`、`response_implies_breach`、`properSource`、`missingTimeOnly` |
| 第38条序文及第（二）项 | 成立时可不并处罚款（0），或并处 1 至 5,000,000 分。4,999,999 和 5,000,000 分在内，5,000,001 分在外。触发事实未定时，限额内选择仍待定。 | `fineChoice_iff`、`unresolvedFine` |

另补录 [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的第38条第（一）项非法发布罚款证明
`CnLaw.Semantics.FixedFine.WeatherBulletin.admissible_iff` 与 `edges1`。沿用原模块，不将传播等同于发布。

**复核范围**　[《气象预报发布与传播管理办法》](https://www.cma.gov.cn/gzk/202005/W020220627381908754024.pdf)（中国气象局令第26号，2015-05-01 施行）第3、9、12、14条另涉传播范围、当地最新预报及漏标责任。请复核仅缺一项标注时第14条第（三）项的适用，以及当地最新与适时的关系。本模型未据规章扩大本法罚则。未触发本项不能推出免责。未建模第24条其余两款、第25条收益提取、裁量及个案管辖，未认定立法缺陷。
