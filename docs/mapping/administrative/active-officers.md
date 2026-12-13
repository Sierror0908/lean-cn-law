---

## 现役军官法 · 任职限制与履职回避

《中华人民共和国现役军官法》（`cn_04_014`）[第四章第30–32条](https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html)，2000年12月28日第二次修正，[修改决定](https://zfgb.fujian.gov.cn//7308)自公布日起施行。
模块 `CnLaw.Semantics.Administrative.ActiveOfficers.Recusal` 只计算该版条文的触发状态。[改革期间暂时调整适用的决定](https://npc.people.com.cn/n1/2016/1226/c14576-28975268.html)涉及职务任免，个案须另核适用规范。

| 条款 | 模型与定理 | 触发条件及合成边界 |
| --- | --- | --- |
| 第30条 | `withinThree`、`collateral_status`、`listed_iff` | 夫妻、直系血亲、三代以内旁系血亲、近姻亲任一即可。以本人为第一代是输入约定，旁系代数0、1待核，2、3纳入，4及以上仅排除此分支。 |
| 第30条 | `pairBan_iff`、`posting_boundary` | 双方均为军官且属列举亲属。直接上下级、间隔一级领导关系、同单位且双方直接隶属同一首长、在任领导一方机关任职，任一即禁。仅有共同直接首长且不同单位不足。 |
| 第31条 | `homeBan_iff`、`home_exception`、`home_boundary` | 军官在原籍所在地的军分区（师级警备区）或县、市、市辖区人民武装部担任主官。以市辖区为例，工作特别需要被否定、成立、未定时，禁任依次为成立、排除、未定。 |
| 第32条 | `relativeInterest_iff`、`recusal_iff`、`task_exception`、`recusal_boundary` | 军官履职涉及本人或第30条所列亲属利益时应回避，作战或其他紧急任务各自除外。仅转引亲属范围。三代者无利益、四代者有利益，且无其他关系或本人利益时，不触发。 |

名单按已穷尽理解，空表表示已核无其他人，漏查风险用未知项表示。近姻亲、原籍、工作特别需要和任务性质均待外部认定。单条未触发不等于许可。尚无本专题独立 Norm 对照或法学复核。

### 补登记已有审计证明

[PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `CnLaw.Findings.NationalAudit.Administrative` 保持原样。登记要求每个证明仅用一次。

- 第45条登记 `activeDutyOfficer_art45_art47_direct_deontic_conflict`（`d5bd7d3c5737`）。联读第43、47条，给定5年低于8年及编制限制等事实，旧模型同时输出禁退与应退。例外和规范衔接待核。
- 第54条登记 `activeDutyOfficer_art54_1989_vs_2000_conflict`（`77743d706c5e`）。仅证1989至1999年两项年份比较不同。原条例施行与修改决定施行须区分，不能据此推断修正内容溯及既往。
