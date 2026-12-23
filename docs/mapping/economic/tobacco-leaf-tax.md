
## 烟叶税纳税人、征税对象、计税依据与税率

《中华人民共和国烟叶税法》 · cn_05_050 · 2018-07-01 施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.Taxation.TobaccoLeafTax` · 命名空间 `CnLaw.Semantics.TobaccoLeafTax`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 纳税人须同时满足境内、依照烟草专卖法规定收购烟叶、收购者为单位三要件；任一要件被否定即非纳税人，无被否定而有未定时地位未定，不把未定当作不成立。 | `taxpayer_iff`, `taxpayer_negated_of_any_negated`, `taxpayer_undetermined_propagates` |
| 2 | 烟叶指烤烟叶、晾晒烟叶两类。 | `leafKinds_count` |
| 3、4、5 | 计税依据为收购实际支付的价款总额，税率百分之二十，应纳税额为价款总额乘以税率；价款以分计、税额以百分之一分为单位精确计分子，不作舍入；价款为零时税额为零，税额随价款单调不减且对分笔收购可加。 | `taxDue_zero`, `taxDue_twenty_percent`, `taxDue_mono`, `taxDue_additive` |
| 6、7 | 烟叶税由税务机关征收管理，纳税人向烟叶收购地的主管税务机关申报缴纳；收购地到主管税务机关的对应关系由外部配置映射给定：已确定的收购地解析到为该地配置的主管机关，收购地未确定或未配置机关时无从确定主管机关；条文不保证不同收购地对应不同机关，多个收购地可以同属一个主管机关。 | `competentAuthority_of_place`, `competentAuthority_empty_none`, `competentAuthority_none_iff`, `competentAuthority_same_authority_allowed` |
| 8 | 纳税义务发生时间为收购烟叶的当日，无提前或递延。 | `obligationDay_eq_acquisition` |

所引原文逐字核对仓库固定镜像逐条规范层。第9条按月计征与十五日申报缴纳期限已有既有专题登记，本专题不重证；第10条施行与废止暂行条例仅作版本定位。价款总额的具体构成与申报舍入的配套口径、跨地区收购的分别申报口径另核。独立原文对照与法学复核均待开展，未主张立法缺陷。
