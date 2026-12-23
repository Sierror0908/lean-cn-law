---

## 危险化学品安全法 · 其余 122 条全链条安全管理与法律责任

[《中华人民共和国危险化学品安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_4e160e51cc134696a183a5f531f097e5.html)（全国目录 `cn_06_030`）于 2025-12-27 经全国人大常委会通过，依第 127 条自 2026-05-01 起施行。本专题在规范目录 `CnLaw/Semantics/Social/HazardousChemicals/` 下按章新增 10 个纯内核 Lean 4 模块（9 个专题模块加 1 个共用辅助模块 `Common.lean`，与既有 `SafeUse.lean` 严格零冲突），严格避开主分支既有条款（第 48、71、100 条）与在途开放专题条款（第 120、124 条），完整覆盖其余全部 **122 条**条款（共 133 条覆盖定理登记项、381 处 `SourceText.mk` 条文引文）。仓内 `CnLawNational/N/Social/S030/Part001.lean`（`L8–L135`）与 `Part002.lean`（`L8–L130`）程序化全量核验结果：**240 处**逐字完全一致、**34 处**逐字子串或分项正文匹配骨架规范、**6 处**多规范拼接仅标点归一（零字差）、**9 处**包含骨架逐字核定句（骨架截断/省前后句，完整正文核自固定镜像）、**92 处**独立分项或导语拆条引文（骨架以导语/概化字段存储，逐字正文锚定固定官方镜像 `lexifina/china-law@8cfb75cfc5/法律/危险化学品安全法`，见 `corpus/catalog/mirror_8cfb75c.json`，`sha256: 5af36d14a40a2962...`），零字面错漏，详见下文全部 122 条对照表。

### 分模块映射总览

| 模块（`CnLaw.Semantics.Social.HazardousChemicals.*`） | 覆盖条款 | 核心法律规则与关键边界 | 代表定理 |
| --- | --- | --- | --- |
| `GeneralProvisions` | 第 1–15 条（15 条） | 立法目的与五环节适用范围、废弃危化品处置环保法转致、危险化学品定义与目录管理、单位主体责任与从业人员持证、禁止/限制目录、十类监管部门法定职责分工及新兴行业指定、监督检查不少于 2 人亮证及查封扣押须主要负责人批准、举报奖励保密、电子标识全生命周期信息化、重大危险源“等于或超过临界量”定义及港区双轨备案 | `art2_scope_iff`、`art5_unit_responsibility_iff`、`art7_department_competence_injective`、`art8_inspection_authority_iff`、`art13_major_hazard_source_iff` |
| `PlanningAndLayout` | 第 16–22 条（7 条） | 统筹规划与国土空间专门区域、化工园区省级认定复核与动态监测、新建扩建生产项目强制进园（附两项例外）及非化工企业禁入（附配套服务企业例外）、化工园区每三年精确公历整体性安全风险评估（含闰年 2028-02-29 至 2031-02-28 截断见证）及变更重评、周边规划安全控制线入规管控、运输物流停车与服务区规划、九类敏感目标安全距离（含许可危化品装卸码头例外）与重大危险源避险选址 | `art18_park_entry_iff`、`art19_park_risk_assessment_iff`、`art19_three_year_leap_boundary`、`art22_sensitive_distance_and_siting_iff` |
| `ProductionConstructionAndSafety` | 第 23–33 条（11 条） | 建设项目安全条件审查（一般项目设区市级以上应急管理 20 个精确工作日审查 vs 港口项目港口行政管理分流）、“三同时”与概算、设计责任、安全设施设计双轨审查、按图施工同步监理与验收合格投产门禁、公共区域危化品管道开工前精确七日书面通知与专人现场指导、生产企业管理层考核与从业人员学历培训、安全生产/工业产品双许可及试生产检验合格销售、中文说明书与标签及新危险特性公告修订、包装适配性与重复使用包装容器检查及精确三年记录保存 | `art23_safety_condition_review_iff`、`art27_construction_and_acceptance_iff`、`art28_pipeline_safety_iff`、`art30_producer_permit_iff`、`art33_packaging_and_reuse_iff` |
| `ProductionOpsAndStorage` | 第 34–45 条（12 条） | 风险分级管控变更重评与禁止使用淘汰工艺设备、全环节过程安全管理、自控系统/SIS 与监测预警互联、作业场所安全设施维护与警示标志、通信报警适用与绝对禁止关闭破坏设施及篡改销毁数据、每三年精确公历安全评价及港区双轨备案、剧毒易制爆流向记录防盗报案与治安保卫机构备案、专用储存与剧毒/重大危险源单独存放双人收发保管及精确三年记录保存、出入库核查与剧毒储存三方备案、物防技防与定期检测不合格停用、新工艺小试/中试/工业化试验三阶段硬门槛及技术转让论证报告、整体/部分关停解散妥善处置禁丢弃及五部门备案 | `art34_risk_control_and_banned_tech_iff`、`art38_alarm_and_anti_tampering_iff`、`art39_periodic_safety_evaluation_iff`、`art41_dedicated_storage_and_dual_custody_iff`、`art44_rd_trial_gate_and_transfer_iff`、`art45_closure_disposal_iff` |
| `SafeUseAndOperation` | 第 46–47、49–63 条（17 条；互斥第 48 条） | 使用监管与使用条件规程、安全使用许可六项法定条件、设区市级应急管理 20 个精确工作日审查公开、使用单位告知培训与个人安全使用、第 52 条两层主体（一般使用单位 vs 生产型使用企业）精准转致；经营许可及两项法定豁免（生产企业厂区自销、港口经营人港区仓储）、六项经营条件、市县管辖划分与 20 个精确工作日现场核查及先证后照、商店民用小包装限定、销售说明书标签与买方索取权、剧毒与易制爆三层购买资质及个人禁购两项例外、剧毒购买许可 3 个精确工作日审查、销售查验、精确三年保存与三日备案（附起算日双候选分歧）、严禁出借与限条件转让、禁止互联网销售与购买剧毒易制爆 | `art49_safe_use_permit_conditions_iff`、`art50_safe_use_permit_procedure_iff`、`art52_use_cross_application_iff`、`art53_operation_permit_and_exemptions_iff`、`art55_operation_approval_and_samr_iff`、`art58_purchase_qualification_iff`、`art59_toxic_purchase_permit_procedure_iff`、`art61_sales_record_and_three_day_filing_iff`、`art61_three_day_filing_rule_iff`、`art61_three_day_candidates_disagreement_iff`、`art62_lending_and_transfer_iff`、`art63_online_controlled_trade_ban_iff` |
| `TransportSafety` | 第 64–70、72–84 条（20 条；互斥第 71 条） | 道路水路法规遵守、持证/备案承运独占与严禁车辆挂靠及普通货物转化例外、六类从业人员资格与装卸/集装箱装箱监督及装箱证明书、防护器材与槽罐封口阀件、道路精确不超载与车检标志卫星定位反篡改、押运监控与精确整分钟连续驾驶硬限（日间 ≤ 240 分钟、夜间 ≤ 120 分钟、休息 ≥ 20 分钟）及剧毒易制爆长停报公安、限行区公安批准、途中突发丢失泄漏报公安及四部门通报、海事安全运输条件评估确认、内河封闭水域禁运剧毒与内河禁运目录、内河分类管理、适装证书与污染保险随船副本、内河单船限量、内河码头饮用水取水口距离与验收、进出港/装卸过驳/过通航建筑物三轨报批、专用标志信号引航、水源与自然保护地保护、托运单证稳定剂与装货人查验、反夹带匿报反寄递收寄与开拆查验、铁路航空转致 | `art65_carrier_licensing_and_no_affiliation_iff`、`art66_personnel_qual_and_loading_iff`、`art68_road_vehicle_compliance_iff`、`art69_escort_and_driving_limits_iff`、`art74_inland_waterway_prohibition_iff`、`art79_inland_port_reporting_iff`、`art83_anti_concealment_and_postal_ban_iff` |
| `RegistrationAndEmergency` | 第 85–97 条（13 条） | 危化品登记制度、生产/进口企业六项登记内容及同企业同品种不重复登记与变更登记、研发/试产试销低量低释放低暴露免予登记、向十类行政部门与军事机关数据共享、新化学物质环境管理登记环保法转致；县级以上地方与部门应急预案及军警依中央军委命令参援、单位应急准备与小规模不建队但指定兼职人员例外、化工园区专业救援力量与联合建队、事故主要负责人立即救援/五部门报告/通知受影响方及道路水路叠加报交通、直接危及人身安全一线停产撤人命令权、地方政府五部门无拖延救援与四项处置措施、有关单位技术指导协助、环境污染生态破坏信息统一发布 | `art86_registration_duty_and_amendment_iff`、`art87_registration_exemption_iff`、`art91_unit_emergency_prep_iff`、`art93_accident_immediate_report_iff`、`art94_emergency_evacuation_authority_iff`、`art95_govt_rescue_and_measures_iff` |
| `LegalLiabilityPart1` | 第 98–99、101–107 条（9 条；互斥第 100 条） | 第 98 条禁止类与限制性使用罚则（精确整数分 10 万元分档衔接无倒挂，及第 3 款无害化处理双候选严格区分结论相反与事实待核）、第 99 条五项建设项目违规两档罚则与港口分流、第 101 条十七项日常合规三档罚则与港口/公安/内保分流、第 102 条包装物容器及船舶未检投用罚则、第 103 条九项重大安全储存评估违规两档罚则与吊证联动市场监管、第 104 条公安六项记录报案备案及安评/重大危险源备案两档罚则、第 105 条关停处置与方案备案两档罚则、第 106 条无证渠道采购罚则与吊证联动、第 107 条四款罚则（第 1/4 款单位与逾期个人罚款、吊证联动同第 3 款单位罚款与单独逾期停产整顿完全分离）及与第 63 条“互联网购买”衔接留白双候选（严格区分结论相反与事实待核） | `art98_prohibited_and_restricted_liability_iff`、`art98_threshold_boundary_continuity`、`art98_restricted_use_disposal_candidates_disagreement_iff`、`art99_construction_liability_iff`、`art101_seventeen_compliance_liability_iff`、`art103_major_safety_and_storage_liability_iff`、`art104_record_and_filing_liability_iff`、`art107_controlled_trade_liability_iff`、`art107_fine_and_overdue_isolation`、`art107_online_purchase_eval_iff`、`art107_online_purchase_candidates_disagreement_iff` |
| `LegalLiabilityPart2AndSupplementary` | 第 108–119、121–123、125–127 条（18 条；互斥第 120、124 条） | 无证道路水路运输转致、交通十项违规及水路申报员/检查员阶梯罚则、五项严重运输违规与邮政法转致、公安四项重违（10–20 万元）与四项一般违规（5–10 万元）、全责/主责事故车辆消除隐患前禁驶、交通两项二档罚则、内河四项转致内河交通安全法及港内装卸转致港口法、许可证伪造倒卖双轨罚则（生产/工业许可转致 vs 本法其他许可 20–30 万元）、事故主要负责人行政/从业限制/民事赔偿、地方政府救援失职与监管人员渎职处分；五类绝对排除与三类特别法优先、进出口外贸与出口管制法衔接、无主与没收品接收处置政府担费、港区内储罐三态精确分区、军警双轨管理、2026-05-01 精确施行日 | `art109_transport_ten_violations_liability_iff`、`art110_serious_transport_and_postal_liability_iff`、`art111_police_road_heavy_liability_iff`、`art116_forged_or_transferred_permit_liability_iff`、`art121_special_category_exclusions_iff`、`art125_port_tank_supervision_split_iff`、`art127_effective_date_iff` |

### 关键解释分歧与规范边界说明（留交法学复核）

1. **第 61 条第 2 款与第 62 条“三日内”公安备案起算日双候选分歧（`art61_three_day_candidates_disagreement_iff`、`art61_three_day_candidates_disagree_witness`）**：条文规定在销售、购买或转让后“三日内”向县级公安机关备案，正文未明示是否排除交易当日。模型基于 `CnLaw.Kernel.TimePeriod` 并列呈现排除交易当日（`eventDay + 3`）与字面包含交易当日（`eventDay + 2`）两项未核验候选读法，证出二者恰好在第 3 顺延日产生分歧，并给出 2026-05-01 施行日及 2028 闰年 2 月跨月见证，留交配套公安规章核定。
2. **第 98 条第 1 款十万元货值分界与第 3 款无害化处理转致双候选分歧（`art98_threshold_boundary_continuity`、`art98_restricted_use_disposal_candidates_disagreement_iff`）**：一方面，精确整数分核验证明货值 `9_999_999` 分（不足十万元）对应 `[30万, 50万]`、`10_000_000` 分（十万元整）起对应 `[5×货值, 10×货值]` = `[50万, 100万]`，临界点处下限恰等于低档上限 50 万元，无倒挂断崖；另一方面，第 98 条第 3 款对违反限制性使用规定仅明文转致“依照本条第一款的规定处理、处罚”，未明示是否并及第 2 款责令无害化处理。模型以双未核验候选读法并列证明三态分界：两个三态输入的 9 组组合中，仅“禁止类行为明确否定且违反限制性使用规定成立”1 组呈严格相反（一是、一否），另 1 组“禁止类行为未查明且违反限制性使用规定成立”呈目的读法成立、文义读法待核（一是、一待核），现有“是否已证成存在差异”（成立与未成立）恰为上述两组之并，留交法学复核。
3. **第 63 条与第 107 条第 2、4 款“互联网购买剧毒/易制爆危化品”罚则衔接留白线索（`art107_online_purchase_candidates_disagreement_iff`、`art107_online_purchase_disagree_witness`）**：第 63 条同时禁止在互联网上“销售、购买”剧毒化学品和易制爆危险化学品（第 63 条禁购本身由 `SafeUseAndOperation.art63OnlineControlledTradeBanModel` 独立刻画），但第 107 条第 4 款仅明文处罚“在互联网上销售”，第 107 条第 2 款仅处罚无第 58 条凭证的单位或禁购个人购买。模型在 `OnlinePurchaseGapFacts` 中显式单列单位身份 `buyerIsUnit`，以 `buyerIsUnit.and buyerUnitHoldsArt58Credential.not` 刻画无证单位购买，从而确保购买明文例外剧毒农药的个人不因无单位凭证而误落入第 2 款，无证单位网购仍命中第 2 款。在网购成立前提下的 27 组三态组合中，定理严格区分：（a）严格相反（扩张成立、文义明确否定，一是、一否）：非禁购个人且属于非单位例外主体（如购买剧毒农药的个人，无论单位凭证字段为何值）或明确持第 58 条凭证的单位；（b）事实待核分离（扩张成立、文义待核，一是、一待核）：未命中第 2 款且主体或持证关键事实未查明；（c）“是否已证成存在差异”（成立 vs 未成立）涵盖以上两者，不能由此反推买方确定持证。两候选均留交法学复核。
4. **第 125 条港区内储罐监管二分与独立未连接储罐边界（`art125_port_tank_supervision_split_iff`）**：条文将港区内与生产或使用危化品生产装置相连的储罐划归应急管理部门，仅与危化品码头相连的储罐划归港口行政管理部门；对港区内既不连生产/使用装置也不连码头的独立中转储罐，模型显性保留未明示分支 `none`（`Option PortTankSupervisor`），提示须回归一般监管与港口法条款判定。

### 全部 122 条引文行号与仓内 `S030` 分层核验对照表

- **381 处引文可复现计数口径**：统计 9 个专题模块中全部内联 `SourceText.mk` 引文字面量（`Common.lean` 0 处）：`GeneralProvisions.lean` 62 + `LegalLiabilityPart1.lean` 65 + `LegalLiabilityPart2AndSupplementary.lean` 57 + `PlanningAndLayout.lean` 26 + `ProductionConstructionAndSafety.lean` 27 + `ProductionOpsAndStorage.lean` 23 + `RegistrationAndEmergency.lean` 31 + `SafeUseAndOperation.lean` 47 + `TransportSafety.lean` 43 = **381 处**。
- **仓内 `S030` 分层汇总**：逐字完全一致 240 处 + 逐字子串/分项匹配规范 34 处 + 多规范拼接标点归一（零字差）6 处 + 含骨架核定句/截断续句 9 处 + 独立分项/导语拆条（锚定固定镜像 `8cfb75cfc5`）92 处 = **381/381（0 错漏）**；下表完整覆盖全部 122 条，并标出复审点名补核的全部 54 条（第 41–43、45–47、51–60、66–68、70、72–74、76–92、94、96、101、108–115、117–118、123 条）。

| 条号 | 模型引文行号 | 仓内 `S030` 行号与核验分层 |
| --- | --- | --- |
| 第 1 条 | `GeneralProvisions.lean`: `L29` | `S030/Part001.lean:8`（1 处：骨架逐字完全一致） |
| 第 2 条 | `GeneralProvisions.lean`: `L49`/`L55` | `S030/Part001.lean:9`、`S030/Part001.lean:10`（2 处：骨架逐字完全一致） |
| 第 3 条 | `GeneralProvisions.lean`: `L74`/`L81` | `S030/Part001.lean:11`、`S030/Part001.lean:12`（1×骨架逐字完全一致；1×含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 4 条 | `GeneralProvisions.lean`: `L102`/`L108`/`L111` | `S030/Part001.lean:15`、`S030/Part001.lean:13`、`S030/Part001.lean:14`（3 处：骨架逐字完全一致） |
| 第 5 条 | `GeneralProvisions.lean`: `L142`/`L158` | `S030/Part001.lean:16`、`S030/Part001.lean:17`（1×骨架逐字完全一致；1×骨架同款多规范逐字一致） |
| 第 6 条 | `GeneralProvisions.lean`: `L191`/`L197` | `S030/Part001.lean:18`、`S030/Part001.lean:19`（2 处：骨架逐字完全一致） |
| 第 7 条 | `GeneralProvisions.lean`: `L253`/`L264`/`L278`/`L289`/`L300`/`L321`/`L332`/`L343`/`L353`/`L363`/`L374`/`L388`/`L408`/`L411`/`L414`/`L417`/`L420`/`L423`/`L426`/`L429`/`L432`/`L434`/`L437` | `S030/Part001.lean:20`、`S030/Part001.lean:21`（18×分项正文逐字匹配骨架规范；2×含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）；2×骨架逐字完全一致；1×分项导语引文（骨架按项拆分，核自固定镜像）） |
| 第 8 条 | `GeneralProvisions.lean`: `L472`/`L478`/`L484`/`L491`/`L498`/`L504`/`L516`/`L527`/`L530`/`L532`/`L534`/`L537`/`L540`/`L542` | `S030/Part001.lean:22`、`S030/Part001.lean:23`（12×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）；2×骨架逐字完全一致） |
| 第 9 条 | `GeneralProvisions.lean`: `L567`/`L574` | `S030/Part001.lean:25`、`S030/Part001.lean:24`（2 处：骨架逐字完全一致） |
| 第 10 条 | `GeneralProvisions.lean`: `L598` | `S030/Part001.lean:26`（1 处：骨架同款多规范逐字一致） |
| 第 11 条 | `GeneralProvisions.lean`: `L624`/`L632` | `S030/Part001.lean:27`、`S030/Part001.lean:28`（2 处：骨架逐字完全一致） |
| 第 12 条 | `GeneralProvisions.lean`: `L652` | `S030/Part001.lean:29`（1 处：骨架逐字完全一致） |
| 第 13 条 | `GeneralProvisions.lean`: `L683`/`L695`/`L698` | `S030/Part001.lean:32`、`S030/Part001.lean:30`、`S030/Part001.lean:31`（3 处：骨架逐字完全一致） |
| 第 14 条 | `GeneralProvisions.lean`: `L729`/`L736`/`L739` | `S030/Part001.lean:34`、`S030/Part001.lean:33`、`S030/Part001.lean:35`（3 处：骨架逐字完全一致） |
| 第 15 条 | `GeneralProvisions.lean`: `L755` | `S030/Part001.lean:36`（1 处：骨架逐字完全一致） |
| 第 16 条 | `PlanningAndLayout.lean`: `L29`/`L35`/`L38` | `S030/Part001.lean:39`、`S030/Part001.lean:37`、`S030/Part001.lean:38`（3 处：骨架逐字完全一致） |
| 第 17 条 | `PlanningAndLayout.lean`: `L54`/`L61`/`L64` | `S030/Part001.lean:40`、`S030/Part001.lean:41`、`S030/Part001.lean:42`（3 处：骨架逐字完全一致） |
| 第 18 条 | `PlanningAndLayout.lean`: `L95`/`L108` | `S030/Part001.lean:43`、`S030/Part001.lean:44`（2 处：骨架逐字完全一致） |
| 第 19 条 | `PlanningAndLayout.lean`: `L143`/`L153` | `S030/Part001.lean:45`、`S030/Part001.lean:46`（2 处：骨架逐字完全一致） |
| 第 20 条 | `PlanningAndLayout.lean`: `L187`/`L195`/`L198` | `S030/Part001.lean:48`、`S030/Part001.lean:47`、`S030/Part001.lean:49`（3 处：骨架逐字完全一致） |
| 第 21 条 | `PlanningAndLayout.lean`: `L220` | `S030/Part001.lean:50`（1 处：骨架逐字完全一致） |
| 第 22 条 | `PlanningAndLayout.lean`: `L254`/`L266`/`L268`/`L270`/`L273`/`L276`/`L278`/`L280`/`L282`/`L284`/`L287`/`L290` | `S030/Part001.lean:51`、`S030/Part001.lean:52`、`S030/Part001.lean:53`（2×骨架逐字完全一致；9×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）；1×含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 23 条 | `ProductionConstructionAndSafety.lean`: `L25`/`L35`/`L38`/`L40` | `S030/Part001.lean:55`、`S030/Part001.lean:54`、`S030/Part001.lean:56`、`S030/Part001.lean:57`（1×多规范衔接标点归一（零字差）；3×骨架逐字完全一致） |
| 第 24 条 | `ProductionConstructionAndSafety.lean`: `L71` | `S030/Part001.lean:58`（1 处：骨架同款多规范逐字一致） |
| 第 25 条 | `ProductionConstructionAndSafety.lean`: `L91` | `S030/Part001.lean:59`（1 处：骨架同款多规范逐字一致） |
| 第 26 条 | `ProductionConstructionAndSafety.lean`: `L111`/`L118` | `S030/Part001.lean:60`、`S030/Part001.lean:61`（1×骨架同款多规范逐字一致；1×骨架逐字完全一致） |
| 第 27 条 | `ProductionConstructionAndSafety.lean`: `L145`/`L154`/`L157` | `S030/Part001.lean:62`、`S030/Part001.lean:63`、`S030/Part001.lean:64`（1×骨架同款多规范逐字一致；2×骨架逐字完全一致） |
| 第 28 条 | `ProductionConstructionAndSafety.lean`: `L205`/`L216`/`L219` | `S030/Part001.lean:67`、`S030/Part001.lean:65`、`S030/Part001.lean:66`（1×骨架同款多规范逐字一致；2×骨架逐字完全一致） |
| 第 29 条 | `ProductionConstructionAndSafety.lean`: `L297`/`L304`/`L307` | `S030/Part001.lean:68`、`S030/Part001.lean:69`、`S030/Part001.lean:70`（3 处：骨架逐字完全一致） |
| 第 30 条 | `ProductionConstructionAndSafety.lean`: `L335`/`L346`/`L349` | `S030/Part001.lean:71`、`S030/Part001.lean:72`、`S030/Part001.lean:73`（2×骨架逐字完全一致；1×骨架同款多规范逐字一致） |
| 第 31 条 | `ProductionConstructionAndSafety.lean`: `L379`/`L388` | `S030/Part001.lean:74`、`S030/Part001.lean:75`（1×骨架同款多规范逐字一致；1×骨架逐字完全一致） |
| 第 32 条 | `ProductionConstructionAndSafety.lean`: `L409`/`L416` | `S030/Part001.lean:76`、`S030/Part001.lean:77`（2 处：骨架逐字完全一致） |
| 第 33 条 | `ProductionConstructionAndSafety.lean`: `L449`/`L463`/`L466` | `S030/Part001.lean:80`、`S030/Part001.lean:78`、`S030/Part001.lean:79`（1×骨架同款多规范逐字一致；1×多规范衔接标点归一（零字差）；1×骨架逐字完全一致） |
| 第 34 条 | `ProductionOpsAndStorage.lean`: `L25`/`L32`/`L35` | `S030/Part001.lean:81`、`S030/Part001.lean:82`、`S030/Part001.lean:83`（2×骨架逐字完全一致；1×多规范衔接标点归一（零字差）） |
| 第 35 条 | `ProductionOpsAndStorage.lean`: `L57` | `S030/Part001.lean:84`（1 处：骨架逐字完全一致） |
| 第 36 条 | `ProductionOpsAndStorage.lean`: `L77` | `S030/Part001.lean:85`（1 处：骨架逐字完全一致） |
| 第 37 条 | `ProductionOpsAndStorage.lean`: `L97`/`L103` | `S030/Part001.lean:86`、`S030/Part001.lean:87`（2 处：骨架逐字完全一致） |
| 第 38 条 | `ProductionOpsAndStorage.lean`: `L124`/`L130` | `S030/Part001.lean:89`、`S030/Part001.lean:88`（1×含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）；1×骨架逐字完全一致） |
| 第 39 条 | `ProductionOpsAndStorage.lean`: `L160`/`L172`/`L175` | `S030/Part001.lean:90`、`S030/Part001.lean:91`、`S030/Part001.lean:92`（3 处：骨架逐字完全一致） |
| 第 40 条 | `ProductionOpsAndStorage.lean`: `L221`/`L232` | `S030/Part001.lean:93`、`S030/Part001.lean:94`（1×多规范衔接标点归一（零字差）；1×骨架逐字完全一致） |
| 第 41 条（补核重点） | `ProductionOpsAndStorage.lean`: `L269`/`L279` | `S030/Part001.lean:95`、`S030/Part001.lean:96`（2 处：骨架逐字完全一致） |
| 第 42 条（补核重点） | `ProductionOpsAndStorage.lean`: `L314`/`L322` | `S030/Part001.lean:98`、`S030/Part001.lean:97`（2 处：骨架逐字完全一致） |
| 第 43 条（补核重点） | `ProductionOpsAndStorage.lean`: `L353`/`L364` | `S030/Part001.lean:99`、`S030/Part001.lean:100`（2 处：骨架逐字完全一致） |
| 第 44 条 | `ProductionOpsAndStorage.lean`: `L399`/`L409` | `S030/Part001.lean:101`、`S030/Part001.lean:102`（1×多规范衔接标点归一（零字差）；1×骨架逐字完全一致） |
| 第 45 条（补核重点） | `ProductionOpsAndStorage.lean`: `L443` | `S030/Part001.lean:103`（1 处：多规范衔接标点归一（零字差）） |
| 第 46 条（补核重点） | `SafeUseAndOperation.lean`: `L29` | `S030/Part001.lean:104`（1 处：骨架逐字完全一致） |
| 第 47 条（补核重点） | `SafeUseAndOperation.lean`: `L49` | `S030/Part001.lean:105`（1 处：骨架逐字完全一致） |
| 第 49 条 | `SafeUseAndOperation.lean`: `L77`/`L87`/`L89`/`L91`/`L93`/`L95` | `S030/Part001.lean:108`（1×骨架逐字完全一致；5×分项对应骨架 what（全文核自固定镜像）） |
| 第 50 条 | `SafeUseAndOperation.lean`: `L117`/`L128` | `S030/Part001.lean:109`、`S030/Part001.lean:110`（2 处：骨架逐字完全一致） |
| 第 51 条（补核重点） | `SafeUseAndOperation.lean`: `L160`/`L168` | `S030/Part001.lean:111`、`S030/Part001.lean:112`（2 处：骨架逐字完全一致） |
| 第 52 条（补核重点） | `SafeUseAndOperation.lean`: `L190` | `S030/Part001.lean:113`（1 处：骨架逐字完全一致） |
| 第 53 条（补核重点） | `SafeUseAndOperation.lean`: `L227`/`L238`/`L241` | `S030/Part001.lean:114`、`S030/Part001.lean:115`、`S030/Part001.lean:116`（1×含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）；2×骨架逐字完全一致） |
| 第 54 条（补核重点） | `SafeUseAndOperation.lean`: `L278`/`L290`/`L292`/`L294`/`L297`/`L299`/`L301` | `S030/Part001.lean:117`（1×骨架逐字完全一致；6×分项对应骨架 what（全文核自固定镜像）） |
| 第 55 条（补核重点） | `SafeUseAndOperation.lean`: `L349`/`L367`/`L370` | `S030/Part001.lean:118`、`S030/Part001.lean:119`、`S030/Part001.lean:120`（1×骨架前半句逐字+续句载于骨架结构化字段及固定镜像；2×骨架逐字完全一致） |
| 第 56 条（补核重点） | `SafeUseAndOperation.lean`: `L416` | `S030/Part001.lean:121`（1 处：骨架逐字完全一致） |
| 第 57 条（补核重点） | `SafeUseAndOperation.lean`: `L442`/`L450` | `S030/Part001.lean:122`、`S030/Part001.lean:123`（2 处：骨架逐字完全一致） |
| 第 58 条（补核重点） | `SafeUseAndOperation.lean`: `L477`/`L508`/`L521`/`L524` | `S030/Part001.lean:124`、`S030/Part001.lean:125`、`S030/Part001.lean:126`（3×骨架同款多规范逐字一致；1×骨架逐字完全一致） |
| 第 59 条（补核重点） | `SafeUseAndOperation.lean`: `L571`/`L581`/`L583`/`L585`/`L587`/`L589`/`L591` | `S030/Part001.lean:128`、`S030/Part001.lean:127`、`S030/Part001.lean:129`（1×骨架同款多规范逐字一致；2×骨架逐字完全一致；4×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 60 条（补核重点） | `SafeUseAndOperation.lean`: `L630`/`L640` | `S030/Part001.lean:130`、`S030/Part001.lean:131`（1×骨架同款多规范逐字一致；1×骨架逐字完全一致） |
| 第 61 条 | `SafeUseAndOperation.lean`: `L688`/`L697`/`L775` | `S030/Part001.lean:132`、`S030/Part001.lean:133`（1×骨架同款多规范逐字一致；2×骨架逐字完全一致） |
| 第 62 条 | `SafeUseAndOperation.lean`: `L938` | `S030/Part001.lean:134`（1 处：骨架同款多规范逐字一致） |
| 第 63 条 | `LegalLiabilityPart1.lean`: `L812`；`SafeUseAndOperation.lean`: `L1018` | `S030/Part001.lean:135`（2 处：骨架逐字完全一致） |
| 第 64 条 | `TransportSafety.lean`: `L29` | `S030/Part002.lean:8`（1 处：骨架逐字完全一致） |
| 第 65 条 | `TransportSafety.lean`: `L60`/`L71`/`L73`/`L76` | `S030/Part002.lean:10`、`S030/Part002.lean:9`、`S030/Part002.lean:11`、`S030/Part002.lean:12`（1×骨架同款多规范拼接逐字一致；3×骨架逐字完全一致） |
| 第 66 条（补核重点） | `TransportSafety.lean`: `L113`/`L122` | `S030/Part002.lean:13`、`S030/Part002.lean:14`（2 处：骨架同款多规范逐字一致） |
| 第 67 条（补核重点） | `TransportSafety.lean`: `L149`/`L156`/`L159` | `S030/Part002.lean:16`、`S030/Part002.lean:15`、`S030/Part002.lean:17`（3 处：骨架逐字完全一致） |
| 第 68 条（补核重点） | `TransportSafety.lean`: `L184`/`L192`/`L194`/`L197` | `S030/Part002.lean:18`、`S030/Part002.lean:19`、`S030/Part002.lean:20`、`S030/Part002.lean:21`（4 处：骨架逐字完全一致） |
| 第 69 条 | `TransportSafety.lean`: `L239`/`L253`/`L256` | `S030/Part002.lean:23`、`S030/Part002.lean:22`、`S030/Part002.lean:24`（3 处：骨架同款多规范逐字一致） |
| 第 70 条（补核重点） | `TransportSafety.lean`: `L291`/`L297` | `S030/Part002.lean:25`、`S030/Part002.lean:26`（1×骨架同款多规范逐字一致；1×骨架逐字完全一致） |
| 第 72 条（补核重点） | `TransportSafety.lean`: `L318` | `S030/Part002.lean:31`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 73 条（补核重点） | `TransportSafety.lean`: `L346`/`L352` | `S030/Part002.lean:33`、`S030/Part002.lean:32`（2 处：骨架逐字完全一致） |
| 第 74 条（补核重点） | `TransportSafety.lean`: `L369`/`L376` | `S030/Part002.lean:34`、`S030/Part002.lean:35`（1×骨架逐字完全一致；1×骨架同款多规范逐字一致） |
| 第 75 条 | `TransportSafety.lean`: `L397` | `S030/Part002.lean:36`（1 处：骨架逐字完全一致） |
| 第 76 条（补核重点） | `TransportSafety.lean`: `L418`/`L426` | `S030/Part002.lean:37`、`S030/Part002.lean:38`（2 处：骨架逐字完全一致） |
| 第 77 条（补核重点） | `TransportSafety.lean`: `L447` | `S030/Part002.lean:39`（1 处：骨架逐字完全一致） |
| 第 78 条（补核重点） | `TransportSafety.lean`: `L471`/`L478` | `S030/Part002.lean:40`、`S030/Part002.lean:41`（2 处：骨架逐字完全一致） |
| 第 79 条（补核重点） | `TransportSafety.lean`: `L510`/`L519`/`L522` | `S030/Part002.lean:42`、`S030/Part002.lean:43`、`S030/Part002.lean:44`（2×骨架同款多规范逐字一致；1×骨架逐字完全一致） |
| 第 80 条（补核重点） | `TransportSafety.lean`: `L542`/`L549` | `S030/Part002.lean:45`、`S030/Part002.lean:46`（2 处：骨架逐字完全一致） |
| 第 81 条（补核重点） | `TransportSafety.lean`: `L571` | `S030/Part002.lean:47`（1 处：骨架同款多规范逐字一致） |
| 第 82 条（补核重点） | `TransportSafety.lean`: `L602`/`L611`/`L613` | `S030/Part002.lean:48`、`S030/Part002.lean:49`、`S030/Part002.lean:50`（3 处：骨架逐字完全一致） |
| 第 83 条（补核重点） | `TransportSafety.lean`: `L640`/`L648`/`L650` | `S030/Part002.lean:52`、`S030/Part002.lean:51`、`S030/Part002.lean:53`（1×骨架同款多规范逐字一致；2×骨架逐字完全一致） |
| 第 84 条（补核重点） | `TransportSafety.lean`: `L669` | `S030/Part002.lean:54`（1 处：骨架逐字完全一致） |
| 第 85 条（补核重点） | `RegistrationAndEmergency.lean`: `L26` | `S030/Part002.lean:55`（1 处：骨架逐字完全一致） |
| 第 86 条（补核重点） | `RegistrationAndEmergency.lean`: `L56`/`L67`/`L69`/`L71`/`L73`/`L75`/`L77`/`L79`/`L82`/`L84` | `S030/Part002.lean:56`、`S030/Part002.lean:57`、`S030/Part002.lean:58`、`S030/Part002.lean:59`（2×骨架逐字完全一致；7×骨架逐字子串；1×骨架同款多规范逐字一致） |
| 第 87 条（补核重点） | `RegistrationAndEmergency.lean`: `L115` | `S030/Part002.lean:60`（1 处：骨架同款多规范逐字一致） |
| 第 88 条（补核重点） | `RegistrationAndEmergency.lean`: `L135` | `S030/Part002.lean:61`（1 处：骨架逐字完全一致） |
| 第 89 条（补核重点） | `RegistrationAndEmergency.lean`: `L154` | `S030/Part002.lean:62`（1 处：骨架逐字完全一致） |
| 第 90 条（补核重点） | `RegistrationAndEmergency.lean`: `L177`/`L184`/`L186` | `S030/Part002.lean:63`、`S030/Part002.lean:64`、`S030/Part002.lean:65`（3 处：骨架逐字完全一致） |
| 第 91 条（补核重点） | `RegistrationAndEmergency.lean`: `L216`/`L225` | `S030/Part002.lean:66`、`S030/Part002.lean:67`（1×骨架同款多规范逐字一致；1×骨架逐字完全一致） |
| 第 92 条（补核重点） | `RegistrationAndEmergency.lean`: `L251`/`L257` | `S030/Part002.lean:68`、`S030/Part002.lean:69`（2 处：骨架逐字完全一致） |
| 第 93 条 | `RegistrationAndEmergency.lean`: `L287` | `S030/Part002.lean:70`（1 处：骨架同款多规范逐字一致） |
| 第 94 条（补核重点） | `RegistrationAndEmergency.lean`: `L326` | `S030/Part002.lean:71`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 95 条 | `RegistrationAndEmergency.lean`: `L355`/`L366`/`L368`/`L370`/`L372`/`L374` | `S030/Part002.lean:72`、`S030/Part002.lean:73`（6 处：骨架逐字完全一致） |
| 第 96 条（补核重点） | `RegistrationAndEmergency.lean`: `L399` | `S030/Part002.lean:74`（1 处：骨架逐字完全一致） |
| 第 97 条 | `RegistrationAndEmergency.lean`: `L419` | `S030/Part002.lean:75`（1 处：骨架逐字完全一致） |
| 第 98 条 | `LegalLiabilityPart1.lean`: `L55`/`L64`/`L66` | `S030/Part002.lean:76`、`S030/Part002.lean:77`、`S030/Part002.lean:78`（3 处：骨架逐字完全一致） |
| 第 99 条 | `LegalLiabilityPart1.lean`: `L230`/`L249`/`L251`/`L253`/`L255`/`L257`/`L259` | `S030/Part002.lean:79`、`S030/Part002.lean:80`（7 处：骨架逐字完全一致） |
| 第 101 条（补核重点） | `LegalLiabilityPart1.lean`: `L305`/`L320`/`L322`/`L324`/`L326`/`L328`/`L330`/`L332`/`L334`/`L336`/`L338`/`L340`/`L342`/`L344`/`L346`/`L348`/`L350`/`L352`/`L354`/`L356` | `S030/Part002.lean:84`、`S030/Part002.lean:85`、`S030/Part002.lean:86`（2×骨架逐字完全一致；17×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）；1×骨架同款多规范逐字一致） |
| 第 102 条 | `LegalLiabilityPart1.lean`: `L389`/`L398` | `S030/Part002.lean:87`、`S030/Part002.lean:88`（2 处：骨架逐字完全一致） |
| 第 103 条 | `LegalLiabilityPart1.lean`: `L433`/`L448`/`L450`/`L452`/`L454`/`L456`/`L458`/`L460`/`L462`/`L464`/`L466` | `S030/Part002.lean:89`、`S030/Part002.lean:90`（2×骨架逐字完全一致；9×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 104 条 | `LegalLiabilityPart1.lean`: `L502`/`L514`/`L516`/`L518`/`L520`/`L522`/`L524`/`L526`/`L528` | `S030/Part002.lean:91`、`S030/Part002.lean:92`、`S030/Part002.lean:93`（3×骨架逐字完全一致；6×分项正文逐字匹配骨架规范） |
| 第 105 条 | `LegalLiabilityPart1.lean`: `L558`/`L571` | `S030/Part002.lean:94`、`S030/Part002.lean:95`（2 处：骨架逐字完全一致） |
| 第 106 条 | `LegalLiabilityPart1.lean`: `L601` | `S030/Part002.lean:96`（1 处：骨架逐字完全一致） |
| 第 107 条 | `LegalLiabilityPart1.lean`: `L673`/`L690`/`L692`/`L694`/`L696`/`L698`/`L700`/`L803`/`L814` | `S030/Part002.lean:97`、`S030/Part002.lean:98`、`S030/Part002.lean:99`、`S030/Part002.lean:100`（6×骨架逐字完全一致；3×分项正文逐字匹配骨架规范） |
| 第 108 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L24` | `S030/Part002.lean:101`（1 处：骨架逐字完全一致） |
| 第 109 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L45`/`L54`/`L56`/`L58`/`L60`/`L62`/`L64`/`L66`/`L68`/`L70`/`L72`/`L74` | `S030/Part002.lean:102`、`S030/Part002.lean:103`（2×骨架逐字完全一致；10×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 110 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L103`/`L112`/`L114`/`L116`/`L118`/`L120`/`L122` | `S030/Part002.lean:104`、`S030/Part002.lean:105`（2×骨架逐字完全一致；1×分项对应骨架 cond（全文核自固定镜像）；4×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 111 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L149`/`L156`/`L158`/`L160`/`L162` | `S030/Part002.lean:106`（1×骨架逐字完全一致；1×分项对应骨架 cond（全文核自固定镜像）；3×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 112 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L184`/`L191`/`L193`/`L195`/`L197` | `S030/Part002.lean:107`（1×骨架逐字完全一致；4×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 113 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L220` | `S030/Part002.lean:108`（1 处：骨架逐字完全一致） |
| 第 114 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L246`/`L258`/`L260` | `S030/Part002.lean:109`（1×骨架逐字完全一致；1×分项对应骨架 cond（全文核自固定镜像）；1×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 115 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L287`/`L294`/`L296`/`L298`/`L300`/`L302` | `S030/Part002.lean:110`、`S030/Part002.lean:111`（2×骨架逐字完全一致；4×分项独立引文（骨架以导语/概化字段存储，核自固定镜像）） |
| 第 116 条 | `LegalLiabilityPart2AndSupplementary.lean`: `L324`/`L332` | `S030/Part002.lean:113`、`S030/Part002.lean:112`（2 处：骨架逐字完全一致） |
| 第 117 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L357`/`L365`/`L367` | `S030/Part002.lean:114`、`S030/Part002.lean:115`、`S030/Part002.lean:116`（3 处：骨架逐字完全一致） |
| 第 118 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L387` | `S030/Part002.lean:117`（1 处：骨架逐字完全一致） |
| 第 119 条 | `LegalLiabilityPart2AndSupplementary.lean`: `L408` | `S030/Part002.lean:118`（1 处：骨架逐字完全一致） |
| 第 121 条 | `LegalLiabilityPart2AndSupplementary.lean`: `L440`/`L450`/`L452`/`L454` | `S030/Part002.lean:121`、`S030/Part002.lean:120`、`S030/Part002.lean:122`、`S030/Part002.lean:123`（4 处：骨架逐字完全一致） |
| 第 122 条 | `LegalLiabilityPart2AndSupplementary.lean`: `L479` | `S030/Part002.lean:124`（1 处：骨架逐字完全一致） |
| 第 123 条（补核重点） | `LegalLiabilityPart2AndSupplementary.lean`: `L503` | `S030/Part002.lean:125`（1 处：骨架同款多规范逐字一致） |
| 第 125 条 | `LegalLiabilityPart2AndSupplementary.lean`: `L535`/`L553` | `S030/Part002.lean:128`（2 处：骨架同款多规范逐字一致） |
| 第 126 条 | `LegalLiabilityPart2AndSupplementary.lean`: `L576` | `S030/Part002.lean:129`（1 处：骨架逐字完全一致） |
| 第 127 条 | `LegalLiabilityPart2AndSupplementary.lean`: `L596` | `S030/Part002.lean:130`（1 处：骨架逐字完全一致） |
