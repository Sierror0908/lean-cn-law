---

## 密码法 · 商用密码违法所得与可选并罚

[《中华人民共和国密码法》](https://www.oscca.gov.cn/sca/xxgk/2023-06/04/content_1057225.shtml)（2019 年通过，依第 44 条自 2020-01-01 施行）。模块 `CnLaw.Semantics.Administrative.Cryptography.AdditionalFines`，定理前缀 `CnLaw.Semantics.Cryptography.AdditionalFines`。

| 条款 | 同一行为须核定的事实 | 全称刻画与正反例 |
| --- | --- | --- |
| 35 → 25 第 2、3 款 | 商用密码检测、认证机构开展检测认证，违反资质或活动要求、保密义务中的任一项 | `art35_iff`、`agency_cases` |
| 36 → 26 第 1、2 款 | 分别核定强制范围。销售或提供产品，或提供服务，且相应检测认证（服务为认证）缺失或不合格 | `art36_iff`、`supply_cases` |
| 39 → 29 | 采用商用密码技术从事电子政务电子认证服务，且未经认定。认定情况不明时不能推定未经认定 | `art39_iff`、`recognition_cases` |

仅检查本条并罚选项。金额按分输入，所得为 0 表示查明无所得，所得缺证不能核定罚款额（`missing_gain`）。不并罚与罚款 0 分分开。适用时可不并罚（`omission`）。决定并罚时，`amount_iff` 和 `endpoints` 证明两端可取、越界一分不可取。警告、没收、资质吊销、职权配置与个案减免另审。

### 待法学复核的初筛线索

| 初筛编号 | 条款 | 门槛（元） | 所得差一分到达门槛时，并罚区间变化（元） |
| --- | --- | ---: | --- |
| `5ed3161833a9` | 35、39 | 300,000 | [100,000, 300,000] → [300,000, 900,000] |
| `a23b9f128b45` | 36 | 100,000 | [30,000, 100,000] → [100,000, 300,000] |

`positive_jumps`、`crossing` 证明最低正额分别跳升 20 万、7 万元。门槛前一分与恰达门槛的区间仅在门槛额相交。再增加一分，原交点低于所得一倍。不能据此推断必罚或实际负担必升。请复核阶梯设计的性质及第 35 条所引义务分别违反时的适用。[《商用密码管理条例》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_10e1c1e13f6d49bda70487902a92112d.html)（2023-07-01 施行）第 50–53 条用于核对金额，检测与认证机构的具体情形、执法分工另审。

第 37 条第 1 款补登记自 [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771)。关键信息基础设施运营者违反使用或评估要求且拒不改正或导致法定后果时，运营者与直接负责的主管人员罚款区间仅在 10 万元相交。原模块 `CnLaw.Semantics.Administrative.FixedFines.Administrative` 的 `CnLaw.Semantics.FixedFine.CommercialCrypto` 下四条定理为 `admissible_iff`、`edges1`、`edges2`、`common_positive_iff`，未改动。
