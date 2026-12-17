## 消防设计审查、营业许可与单位及现场职责

[《中华人民共和国消防法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230726_3207767.html)（`cn_04_034`），第二次修正，[2021-04-29 起施行](https://www.caac.gov.cn/PHONE/XXGK_17/XXGK/FLFG/202106/t20210602_207794.html)。模块 `CnLaw.Semantics.Administrative.FireProtection.Regime`，命名空间 `CnLaw.Semantics.FireProtection.Regime`。

| 条款 | 条件与效果 | 证明 |
| --- | --- | --- |
| 10, 11(1–2) | 按国家标准需要消防设计时，特殊工程由建设单位报审。其他工程在申请施工许可证或批准开工报告时提供图纸及技术资料。特殊工程与无需设计同时出现时，两项待核。 | `design_scope`、`design_routes` |
| 12 | 特殊工程未经审查或审查不合格，建设单位、施工单位不得施工。其他工程欠缺足用图纸或技术资料，有关部门不得发证或批准开工报告。 | `construction_bars` |
| 13(1–3) | 须消防验收的工程竣工后申请，未验收或不合格禁止投入使用。其他工程验收后备案，主管部门抽查，依法抽查不合格应停用。未竣工却已竣工验收时，两项程序判断待核，抽查范围仍按工程类别判断。 | `filing_sequence`、`use_triggers`、`filing_duty_and_stop` |
| 15(1–4) | 公众聚集场所作出承诺后，材料齐全且形式合法应予许可，仍须及时核查。不采用承诺的，自受理起第 9、10 个工作日检查合限，第 11 个逾期，检查符合要求应予许可。即使消防验收合格或已符合许可条件，未取得许可仍禁止投入使用、营业。 | `permit_routes`、`inspection_limit`、`inspection_edges`、`duty_without_permission`、`acceptance_without_opening` |
| 17(2)(3) | 已确定的重点单位须每日巡查并建记录。仅核此项及其与第 16 条基本职责的合并履行。 | `patrol_cumulative` |
| 39(1)(4–5) | 第 4 项要求前三项以外的大型企业火灾危险性较大且距国家综合性消防救援队较远。第 5 项独立核对古建筑群管理单位、全国重点文物保护单位资格和距离。只判断两项建队条件。 | `residual_enterprise`、`heritage_conditions`、`distinct_team_routes` |
| 45(2)(1, 3) | 只核火灾现场总指挥决定使用水源、实行局部交通管制的权限。各查扑救需要，身份不符或未核时两项待定。 | `separate_powers` |

[住建部规定](https://www.mohurd.gov.cn/gongkai/zhengce/gzk/art/2024/art_17337_763780.html)第 2、15、27 条将特殊工程与审查、消防验收衔接。各阶段类别由外部核定，纳入抽查范围不表示必被抽中。[应急管理部通知](https://www.mem.gov.cn/gk/zfxxgkpt/fdzdgknr/202107/t20210712_391764.shtml)区分许可后核查和非承诺方式检查。只有后者适用本模型的 10 个工作日上限，“内”包含本数。输入自受理至检查依法核定的工作日数，计入零日合限，日数或路径未明则期限待核。

同一事实证据冲突填未定。条件不成立只否定该项触发，危险性与距离不自设数值。第 28、60、65 条沿用已有模型。第 49 条沿用既有审计，区分不得收费与扑救外单位火灾的政府损耗补偿。

引文均与固定镜像及北京市政府全文一致。[全国人大常委会公报](https://wb.flk.npc.gov.cn/flfg/PDF/8434808135f8473a81b079c022b9fe76.pdf)网页提取文本在第 15 条第 1 款的“承诺”和“材料”间少一个“和”字。修正决定有该字，不能据提取差异认定纸本异文。
