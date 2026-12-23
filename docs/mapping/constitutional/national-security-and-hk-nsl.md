## 《国家安全法》与《香港特别行政区维护国家安全法》全法实质语义规则与边界证明

本专题在不改动既有[国家安全协助保护（第 80–81 条）](../../../CnLaw/Semantics/Constitutional/NationalSecurity/Assistance.lean)、[国家安全决定权限与审查职责（第 35–38、40、59–60、64、83 条）](../../../CnLaw/Semantics/Constitutional/NationalSecurity/Duties.lean)及[香港国安法效力范围与两级管辖程序（第 36–42、44、46–47、55–57、62、66 条）](../../../CnLaw/Semantics/Constitutional/HongKongNationalSecurity/JurisdictionAndProcedure.lean)的前提下，补齐两部法律其余全部 124 条未覆盖条款的形式化建模与覆盖登记，并登记于[条文覆盖分片](../../../data/semantic_coverage/national-security-and-hk-nsl.json)：

1. [《中华人民共和国国家安全法》](http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_259980.html)（全国目录 `cn_02_040`，2015 年 7 月 1 日第十二届全国人大常委会第十五次会议通过，同日公布施行，主席令第二十九号）：本次新增登记其余全部 73 条（第 1–34、39、41–58、61–63、65–79、82、84 条），与既有 11 条合共在条号覆盖登记上达成 84/84 条；
2. [《中华人民共和国香港特别行政区维护国家安全法》](http://www.npc.gov.cn/npc/c2/c30834/202007/t20200701_306793.html)（全国目录 `cn_02_047`，2020 年 6 月 30 日第十三届全国人大常委会第二十次会议通过，同日公布施行；香港特区 2020 年第 136 号法律公告于 2020 年 6 月 30 日 23 时起施行）：本次新增登记其余全部 51 条（第 1–35、43、45、48–54、58–61、63–65 条），与既有 15 条合共在条号覆盖登记上达成 66/66 条。

全部 165 处法源引文（`cn_02_040` 83 处、`cn_02_047` 82 处，覆盖全部 124 条新增条款）已经程序逐一核对仓内基线 `CnLawNational/N/Constitutional/S040.lean`、`S047.lean` 与固定镜像索引 `corpus/catalog/mirror_8cfb75c.json`（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）：其中 154/165 处在仓内直接闭合（135 处逐字一致 + 17 处标点/分句归一 + 2 处骨架引导句/结构化字段，0 处误引），余 11/165 处仓内已核引导句或核心句、分项/同款余文锚定至固定镜像（全量逐条对读台账见第四节；外部网页原件与 `NormVerify` 逐条语料入库不在本 PR 范围内）。条号登记比例、可执行函数输出与各定理已证范围三者彼此独立：所有外部核定事实输入（含香港国安法第 35 条在任状态 `holdsListedIncumbentOfficeStatus`，严格区分确无在任职务与尚未查清在任）采用三态逻辑 `FactStatus`（已确立 / 已否定 / 未核定）防止静默折叠，而有限法定枚举与档次/对象分流字段则要求传入已核定类别（未传入枚举时以 `Option` 保留未决）。

### 一、《中华人民共和国国家安全法》（`cn_02_040`）新增 73 条映射

| 依据 | 模块 | 核心规范要件与边界 | 代表公开定理 |
|---|---|---|---|
| 第 1–14、84 条 | [GeneralPrinciples.lean](../../../CnLaw/Semantics/Constitutional/NationalSecurity/GeneralPrinciples.lean) | 立法目的与依宪依据；第 2 条国家安全“六类核心利益无险无威胁状态 + 持续保障能力”双要件；第 3–6 条总体国家安全观五支柱、领导体制、中央国家安全领导机构四职责与国家安全战略；第 7–10 条法治人权、四对安全关系统筹、预防与专门/群众结合、国际合作四原则；第 11–13 条普遍主体义务与双轨追责；第 14 条每年公历 4 月 15 日全民国家安全教育日（`TimePeriod.Ymd` 校验）；第 84 条 2015 年 7 月 1 日施行日边界 | `art2_national_security_dual_limb_iff`、`art2_capability_alone_insufficient`、`art11_art13_foreign_subject_asymmetry`、`art14_april_15_established`、`art84_effective_day_boundary` |
| 第 15–34 条 | [SecurityTasks.lean](../../../CnLaw/Semantics/Constitutional/NationalSecurity/SecurityTasks.lean) | 第二章全部 20 条维护国家安全任务：政治安全正反双维度、人民安全、领陆内水领海领空四域、军事积极防御与四类涉外行动、经济/金融/资源能源/粮食、文化/科技/四类网络违法犯罪、民族与第 27 条五分立（正常宗教受保护不受境外干涉取消、反对境外干涉、惩治利用宗教违法犯罪、依法取缔邪教组织、防范制止并惩治邪教违法犯罪活动）、第 28 条反恐五分立（能力建设、五类工作授权、反极端主义、独立取缔恐怖活动组织、独立惩治暴恐）、社会公共安全、生态保护红线与大气水土壤、核安全四对象、外层空间/国际海底区域/极地、第 33 条海外利益预防保护与应急响应分离及任务动态完善 | `art15_political_security_iff`、`art17_territorial_security_iff`、`art25_cyber_security_iff`、`art27_foreign_interference_does_not_cancel_normal_protection`、`art27_cult_activity_separated_from_org_ban`、`art28_ban_and_punishment_independent_of_five_works`、`art31_nuclear_security_iff`、`art32_frontier_security_iff`、`art33_preventive_without_threat_and_unlawful_barred` |
| 第 39、41–58、61–63、65–68 条 | [OrgansAndMechanisms.lean](../../../CnLaw/Semantics/Constitutional/NationalSecurity/OrgansAndMechanisms.lean) | 中央部门分工；第 41 条法院审判权与检察院检察权严格分离；第 42–43 条专门机关职权与不越权/不滥权/不侵权红线；第 44–50 条协调督查会商四维协同与咨询机制；第 51–54 条专门搜集、一般部门上报与“四不得”禁令；第 55–58 条风险预案评估预警与县级以上逐级/必要时越级上报（乡级政府排除边界）；第 61–63、65–68 条省级审查、重大事件启动、紧急/战争/动员后特别限权增义门槛、比例与最小侵害原则、四阶段统一发布及威胁控制消除后及时解除 | `art41_judicial_power_bijection`、`art54_any_prohibition_negates_compliance`、`art58_township_excluded_boundary`、`art63_major_event_without_art65_state_decision_blocks_special_measures`、`art66_proportionality_when_multiple_options`、`art68_lift_measures_iff` |
| 第 69–79、82 条 | [SafeguardsAndCitizenDuties.lean](../../../CnLaw/Semantics/Constitutional/NationalSecurity/SafeguardsAndCitizenDuties.lean) | 保障体系、法治建设、经费装备、战略物资储备四环节、科技创新、专门人才与身份人身安置保护、专门工作手段与部门地方配合、国民教育与公务员培训双体系纳入；第 77 条公民组织七项义务、“任何个人和组织”双项绝对禁令及境内外国自然人第 1 款适用双候选解释分歧；第 78–79 条单位教育动员与企业事业配合；第 82 条批评建议权（不以违法失职为前提）与申诉控告检举权双轨监督 | `art72_reserve_compliance_iff`、`art76_education_integration_iff`、`art77_prohibition_applies_to_any_actor`、`art77_foreign_individual_p1_disagreement`、`art82_criticism_right_independent_of_misconduct` |

### 二、《中华人民共和国香港特别行政区维护国家安全法》（`cn_02_047`）新增 51 条映射

| 依据 | 模块 | 核心规范要件与边界 | 代表公开定理 |
|---|---|---|---|
| 第 1–19 条 | [GeneralAndOrgans.lean](../../../CnLaw/Semantics/Constitutional/HongKongNationalSecurity/GeneralAndOrgans.lean) | 立法目的与基本法第 1/12 条根本性条款红线；中央根本责任/特区宪制责任/三机关职责；七项人权自由；第 5 条罪刑法定、无罪推定、辩护权与一事不再理；第 6 条公职宣誓确认；第 7–11 条基本法第 23 条立法、执法司法执行、学校社团媒体网络监管教育与行政长官年度/特定报告；第 12–19 条国安委 10 名法定成员与秘书长任命、三项职责与不受干涉/不公开/不受司法复核三重屏障、顾问列席、警务处与律政司专门部门双轨任免程序（公署书面征询 vs 国安委同意）及专项经费与立法会年度报告 | `art2_fundamental_ceiling_iff`、`art5_nullum_crimen_and_double_jeopardy`、`art13_seat_count_and_sg_appointment`、`art14_shield_iff`、`art16_police_ns_head_requires_osns_consultation`、`art18_prosecutor_vs_head_appointment_iff`、`art19_funding_and_annual_report_iff` |
| 第 20–35 条 | [OffencesAndPenalties.lean](../../../CnLaw/Semantics/Constitutional/HongKongNationalSecurity/OffencesAndPenalties.lean) | 分裂国家罪（第 20 条不以武力或威胁为要件）与煽动/协助/教唆/资助罪（第 21 条）；颠覆国家政权罪（第 22 条以武力/威胁/其他非法手段为要件）与煽动/协助/教唆/资助罪（第 23 条）及四条全档法定刑穷举等值；恐怖活动罪、组织、支持准备（第 26 条第 2 款竞合以最高有期徒刑年数示例比较，不替代附加刑综合裁量）、宣扬煽动与香港本地反恐法保留（第 24–28 条）；勾结外国或境外势力罪双轨构造（第 29 条第 2/3/5 项“可能造成严重后果”要件 vs 第 1/4 项）与第 30 条限定第 20/22 条涉外从重；单位犯罪与吊销牌照、追缴没收、自首立功减免、非永久性居民驱逐出境与定罪即时丧失公职/参选资格（第 31–35 条，含在任状态三态刻画） | `art20_force_irrelevant`、`art20_vs_art22_unlawful_means_asymmetry`、`art20_to_art23_all_tiers_exact_spec`、`art21_middle_severity_disagreement`、`art26_concurrence_heavier_offence_selected`、`art29_item2_obstruction_requires_serious_consequence`、`art30_scoped_strictly_to_art20_art22`、`art34_permanent_resident_immune_from_deportation`、`art35_sworn_incumbent_loses_office_on_conviction` |
| 第 43、45、48–54、58–61、63–65 条 | [MeasuresOfficeAndSupplementary.lean](../../../CnLaw/Semantics/Constitutional/HongKongNationalSecurity/MeasuresOfficeAndSupplementary.lean) | 第 43 条警务处国安部门七项特别措施（第 1–5 项显式核验对象要件、第 6 项须行政长官批准 + 合理怀疑、第 7 项须合理怀疑）、国安委常态制度监督与跨有关执法机构具体行为监督分离及第 3 款联合制定细则外核传递；第 45 条四级法院剩余本地程序法规则；第 48–54 条驻港国安公署设立、四项职责（第 4 项办案挂钩第 55 条）、人员双重守法与国家监察监督、中央财政保障及各方协同；第 58–61 条第 55 条管辖下委托律师时点/公正审判权/作证义务、第 60 条公署人员行为管辖豁免与持证执行职务人员及车辆免检搜扣分离及港府配合；第 63–65 条三级保密义务、第 64 条 7 项内地—香港刑罚术语转换表及第 65 条全国人大常委会专属解释权 | `art43_item6_interception_requires_ce_approval_and_suspicion`、`art43_object_preconditions_and_other_agency_supervision`、`art45_other_hk_law_applies_iff_no_nsl_override`、`art49_case_handling_requires_art55`、`art50_art60_non_duty_acts_not_immune`、`art60_vehicle_credentialed_vs_uncredentialed_contrasts`、`art58_defence_lawyer_right_iff`、`art64_translation_scope_and_narrowing`、`art65_exclusive_to_npcsc` |

### 三、关键边界、跨条文张力与待法学复核事项

以下均基于纯内核定理显性证成，不越权代替法学专家作最终定性（立法技术瑕疵 / 待补解释空白 / 立法有意留白）：

1. **《国家安全法》第 11 条第 1 款、第 77 条第 1 款（“中华人民共和国公民”/“公民”）与第 13 条第 2 款、第 77 条第 2 款（“任何个人和组织”）主体外延分歧**：`art11_art13_foreign_subject_asymmetry` 与 `art77_foreign_individual_p1_disagreement` 证明，境内非中国籍自然人明确受第 77 条第 2 款绝对禁令及第 13 条第 2 款违法危害追责约束，但就第 77 条第 1 款七项积极义务而言，严格文义读法与结合宪法第 32 条的属地体系读法结论相反，留交法学复核。
2. **《国家安全法》第 63 条“重大事件”与第 65 条特别限权增义措施门槛边界**：`art63_major_event_without_art65_state_decision_blocks_special_measures` 证明，仅触发第 63 条重大事件应急预案而国家未决定进入紧急状态、战争状态或实施国防动员的，不能单独激活第 65 条限制公民组织权利、增加义务的特别措施；同时第 65 条授权与第 83 条一般国家安全工作限权条款的适用衔接值得进一步体系研究。
3. **《香港国安法》第 20/22 条与第 21/23 条法定刑端点对照及“情节一般”文本空白**：`art20_art21_sentencing_floor_and_ceiling_inversion`、`art22_art23_sentencing_inversion` 与全档穷举等值定理 `art20_to_art23_all_tiers_exact_spec` 严格锁定四条全部档次（含未列档 `none`），证成两组对应档次中煽动/协助/教唆/资助罪“情节严重”法定最低刑（5 年）高于实行犯“积极参加”（3 年，但 5–10 年与 3–10 年存在交集，端点差不推出个案必然倒挂），“情节较轻”法定最高刑（5 年）高于实行犯“其他参加”（3 年）；同时第 21、23 条仅列“情节严重的”与“情节较轻的”，未如第 24、26、27 条采用“其他情形”兜底，`art21_middle_severity_disagreement` 仅证明两种 `.unverified` 候选读法在未明列“情节一般”上的判断分歧，未主张一般情节依法必须入高档。
4. **《香港国安法》第 50 条第 2–3 款与第 60 条第 1–3 款职务豁免与车辆边界**：`art50_art60_non_duty_acts_not_immune`、`art60_vehicle_credentialed_vs_uncredentialed_contrasts` 与 `art60_universal_immunity_iff` 证明：驻港国安公署人员非依据本法执行职务的个人行为不享有第 60 条第 1、2 款豁免（同时保留第 3 款其他权利豁免并受第 50 条守法及国家监察约束）；持证执行职务的公署车辆享有第 2 款免受检查搜查扣押豁免而不自动赋予第 1 款行为管辖豁免，未持证车辆则两款均不享有。
5. **《香港国安法》第 64 条“没收财产”→“充公犯罪所得”转换及第 14/47 条 2022 年释法衔接**：第 64 条在香港特区适用本法时将“没收财产”对应为“充公犯罪所得”（`art64_translation_scope_and_narrowing`），可供与内地《刑法》第 59 条可及合法个人财产的一般没收财产比较，但绝不得据此推定删除第 32 条对用于或拟用于犯罪资金、工具之追缴没收；第 14 条与第 47 条在 2022 年 12 月 30 日全国人大常委会释法（针对不具有香港特区全面执业资格的海外律师）后的协同适用边界已于模块注释如实注明。

### 四、全量法源引文程序化对读台账

以下台账由程序遍历本 PR 全部新增 `.lean` 模块中的法源引文构造项生成（口径可复现：按源码非注释区法源引文出现次数计，共 **165 处**已登记成文法引文，对应 **163 组**去重条款项锚点与本 PR 全部 **124 条**新登记条款），并与仓库既有 `CnLawNational/N/` 逐款规范文本、`reports/national_300_skeleton_index.json` 及 `corpus/catalog/mirror_8cfb75c.json` 固定镜像哈希（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）逐一比对：**仓内既有基线范围内零字符实质偏差（0 处误引）**。

#### 1. 仓内基线与固定镜像哈希锚点

| 法律编号 | 法律名称 | 仓内规范文本路径 | 骨架索引锚点 | 固定镜像目录锚点与全文 SHA-256（`8cfb75cfc5`） |
|---|---|---|---|---|
| `cn_02_040` | 国家安全法 | `CnLawNational/N/Constitutional/S040.lean` | `reports/national_300_skeleton_index.json:718` | `corpus/catalog/mirror_8cfb75c.json:2442` · `8a9eef7ea84edc59b4d7f4425a6e1603e690b3de1f70c19b3ca943239b0ef256` |
| `cn_02_047` | 香港国安法 | `CnLawNational/N/Constitutional/S047.lean` | `reports/national_300_skeleton_index.json:830` | `corpus/catalog/mirror_8cfb75c.json:4130` · `bf427d68d74d95f3464a5b50b7b8cb5e3727f233a2b7143fc5048f44de58a844` |

#### 2. 分类统计汇总（按核验层级）

| 核验分级 | 处数 | 占比（已登记引文） | 口径说明 |
|---|---:|---:|---|
| 仓内逐字一致（`in-repo verbatim exact`） | 135 | 81.8% | 引文与仓内 `CnLawNational/N/` 对应款引文字符串逐字一致（含完整条款或精确子句摘录） |
| 仓内标点/分句归一一致（`in-repo punctuation/split normalized`） | 17 | 10.3% | 仓内 `CnLawNational/N/` 将同款拆为多条规范或省略末句号/换行，合并后全部汉字与数字零偏差 |
| 仓内骨架引导句/结构化字段一致（`in-repo skeleton lead/structured field`） | 2 | 1.2% | 仓内 `CnLawNational/N/` 原文引证列存引导句，各分项全文已结构化收载于同条 `content`/`conditions` 字段且零偏差 |
| 仓内引导句 + 固定镜像分项全文（`skeleton lead + pinned mirror`） | 6 | 3.6% | 仓内 `CnLawNational/N/` 精确收载该款引导句（以冒号结尾），分项全文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`（无仓内第二副本） |
| 仓内核心句 + 固定镜像全款全文（`skeleton partial + pinned mirror`） | 5 | 3.0% | 仓内 `CnLawNational/N/` 精确收载该款核心规范句，同款其余句子锚定至固定镜像 `lexifina/china-law@8cfb75cfc5` |
| **已登记成文法引文小计** | **165** | **100.0%** | **仓内直接验证闭合 154/165 处，固定镜像补全 11/165 处，仓内基线实质误引 0 处** |

按模块可复现计数：`GeneralPrinciples.lean`（18）、`SecurityTasks.lean`（22）、`OrgansAndMechanisms.lean`（29）、`SafeguardsAndCitizenDuties.lean`（14）、`GeneralAndOrgans.lean`（28）、`OffencesAndPenalties.lean`（29）、`MeasuresOfficeAndSupplementary.lean`（25）；合计 165 处（已登记 165 处）。

- **核验边界说明**：上述 165 处引文中，154/165 处（135 处逐字一致 + 17 处标点/分句归一 + 2 处结构化字段）已在仓库 `CnLawNational/N/Constitutional/S040.lean`、`S047.lean` 内直接验证闭合；余 11/165 处（6 处分项列举款与 5 处多句款）在仓内精确匹配引导句或核心句，余文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`。全国人大网／香港特区政府宪报在线原件的逐字节同一性及 `corpus/` 逐条语料入库与 `NormVerify` 完整文本登记不在本 PR 范围内，留待后续语料入库专题推进。

#### 3. 固定镜像补全项及外部配套引文明细

| 模块与行号 | 法律与条款项 | 核验分级 | 仓内部分锚点 | 固定镜像锚点与说明 |
|---|---|---|---|---|
| `GeneralPrinciples.lean:628` | `cn_02_040` 第 11 条第 2 款/项 | 核心句+镜像全款 | `S040.lean:27` | `mirror_8cfb75c.json:2442`（`8a9eef7ea84e...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `SafeguardsAndCitizenDuties.lean:335` | `cn_02_040` 第 77 条第 1 款/项 | 引导句+镜像分项 | `S040.lean:105` | `mirror_8cfb75c.json:2442`（`8a9eef7ea84e...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `OffencesAndPenalties.lean:79` | `cn_02_047` 第 26 条第 1 款/项 | 核心句+镜像全款 | `S047.lean:55` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `OffencesAndPenalties.lean:109` | `cn_02_047` 第 20 条第 1 款/项 | 引导句+镜像分项 | `S047.lean:45` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `OffencesAndPenalties.lean:359` | `cn_02_047` 第 22 条第 1 款/项 | 引导句+镜像分项 | `S047.lean:48` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `OffencesAndPenalties.lean:531` | `cn_02_047` 第 24 条第 1 款/项 | 引导句+镜像分项 | `S047.lean:51` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `OffencesAndPenalties.lean:725` | `cn_02_047` 第 26 条第 1 款/项 | 核心句+镜像全款 | `S047.lean:55` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `OffencesAndPenalties.lean:865` | `cn_02_047` 第 29 条第 1 款/项 | 引导句+镜像分项 | `S047.lean:59` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `MeasuresOfficeAndSupplementary.lean:72` | `cn_02_047` 第 43 条第 1 款/项 | 引导句+镜像分项 | `S047.lean:84` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `MeasuresOfficeAndSupplementary.lean:212` | `cn_02_047` 第 48 条第 1 款/项 | 核心句+镜像全款 | `S047.lean:94` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `MeasuresOfficeAndSupplementary.lean:242` | `cn_02_047` 第 49 条第 1 款/项 | 核心句+镜像全款 | `S047.lean:96` | `mirror_8cfb75c.json:4130`（`bf427d68d74d...`），仓内已核引导句或核心句、余文锚定固定镜像 |

#### 4. 逐条引文对读总表（覆盖全部新登记条款及跨条引证）

| 法律与条号 | 源码引文位置与款项 | 核验分级 | 仓内规范锚点（`CnLawNational/N`） | 登记定理 / 说明 |
|---|---|---|---|---|
| `cn_02_040` 第 1 条 | `GeneralPrinciples.lean:64` (p.1) | 逐字一致 | `S040.lean:15` | `art1_purpose_requires_constitution_and_goal` |
| `cn_02_040` 第 2 条 | `GeneralPrinciples.lean:131` (p.1) | 逐字一致 | `S040.lean:16` | `art2_national_security_dual_limb_iff`, `art2_capability_alone_insufficient` |
| `cn_02_040` 第 3 条 | `GeneralPrinciples.lean:214` (p.1) | 逐字一致 | `S040.lean:17` | `art3_holistic_compliance_iff` |
| `cn_02_040` 第 4 条 | `GeneralPrinciples.lean:271` (p.1) | 逐字一致 | `S040.lean:18` | `art4_leadership_system_iff` |
| `cn_02_040` 第 5 条 | `GeneralPrinciples.lean:298` (p.1) | 逐字一致 | `S040.lean:19` | `art5_central_competence_iff` |
| `cn_02_040` 第 6 条 | `GeneralPrinciples.lean:346` (p.1) | 逐字一致 | `S040.lean:20` | `art6_strategy_complete_iff` |
| `cn_02_040` 第 7 条 | `GeneralPrinciples.lean:410` (p.1) | 逐字一致 | `S040.lean:21` | `art7_rule_of_law_iff` |
| `cn_02_040` 第 8 条 | `GeneralPrinciples.lean:440` (p.2), `GeneralPrinciples.lean:458` (p.1) | 逐字一致 | `S040.lean:23`, `S040.lean:22` | `art8_coordination_iff` |
| `cn_02_040` 第 9 条 | `GeneralPrinciples.lean:498` (p.1) | 逐字一致 | `S040.lean:24` | `art9_prevention_mass_line_iff` |
| `cn_02_040` 第 10 条 | `GeneralPrinciples.lean:528` (p.1) | 逐字一致 | `S040.lean:25` | `art10_intl_cooperation_iff` |
| `cn_02_040` 第 11 条 | `GeneralPrinciples.lean:600` (p.1), `GeneralPrinciples.lean:628` (p.2) | 逐字一致 / 核心句+镜像全款 | `S040.lean:26`, `S040.lean:27` | `art11_listed_subject_has_duty`, `art11_art13_foreign_subject_asymmetry` |
| `cn_02_040` 第 12 条 | `GeneralPrinciples.lean:657` (p.1) | 逐字一致 | `S040.lean:28` | `art12_commendation_iff` |
| `cn_02_040` 第 13 条 | `GeneralPrinciples.lean:678` (p.1), `GeneralPrinciples.lean:739` (p.2) | 逐字一致 | `S040.lean:29`, `S040.lean:30` | `art13_official_liability_iff`, `art13_general_liability_iff` |
| `cn_02_040` 第 14 条 | `GeneralPrinciples.lean:770` (p.1) | 逐字一致 | `S040.lean:31` | `art14_april_15_established`, `art14_adjacent_days_negated` |
| `cn_02_040` 第 15 条 | `SecurityTasks.lean:68` (p.2), `SecurityTasks.lean:88` (p.1) | 逐字一致 | `S040.lean:33`, `S040.lean:32` | `art15_political_security_iff` |
| `cn_02_040` 第 16 条 | `SecurityTasks.lean:133` (p.1) | 逐字一致 | `S040.lean:34` | `art16_people_security_iff` |
| `cn_02_040` 第 17 条 | `SecurityTasks.lean:160` (p.1) | 逐字一致 | `S040.lean:35` | `art17_territorial_security_iff` |
| `cn_02_040` 第 18 条 | `SecurityTasks.lean:231` (p.1) | 逐字一致 | `S040.lean:36` | `art18_military_security_iff` |
| `cn_02_040` 第 19 条 | `SecurityTasks.lean:297` (p.1) | 逐字一致 | `S040.lean:37` | `art19_economic_security_iff` |
| `cn_02_040` 第 20 条 | `SecurityTasks.lean:361` (p.1) | 逐字一致 | `S040.lean:38` | `art20_financial_security_iff` |
| `cn_02_040` 第 21 条 | `SecurityTasks.lean:389` (p.1) | 逐字一致 | `S040.lean:39` | `art21_resource_energy_iff` |
| `cn_02_040` 第 22 条 | `SecurityTasks.lean:417` (p.1) | 逐字一致 | `S040.lean:40` | `art22_food_security_iff` |
| `cn_02_040` 第 23 条 | `SecurityTasks.lean:447` (p.1) | 逐字一致 | `S040.lean:41` | `art23_cultural_security_iff` |
| `cn_02_040` 第 24 条 | `SecurityTasks.lean:474` (p.1) | 逐字一致 | `S040.lean:42` | `art24_scitech_security_iff` |
| `cn_02_040` 第 25 条 | `SecurityTasks.lean:502` (p.1) | 逐字一致 | `S040.lean:43` | `art25_cyber_security_iff` |
| `cn_02_040` 第 26 条 | `SecurityTasks.lean:558` (p.1) | 逐字一致 | `S040.lean:44` | `art26_ethnic_security_iff` |
| `cn_02_040` 第 27 条 | `SecurityTasks.lean:586` (p.1), `SecurityTasks.lean:599` (p.2) | 逐字一致 | `S040.lean:45`, `S040.lean:46` | `art27_normal_religion_protected_and_cult_outlawed`, `art27_cult_activity_separated_from_org_ban` |
| `cn_02_040` 第 28 条 | `SecurityTasks.lean:662` (p.1) | 逐字一致 | `S040.lean:47` | `art28_counter_terrorism_iff` |
| `cn_02_040` 第 29 条 | `SecurityTasks.lean:741` (p.1) | 逐字一致 | `S040.lean:48` | `art29_social_public_safety_iff` |
| `cn_02_040` 第 30 条 | `SecurityTasks.lean:771` (p.1) | 逐字一致 | `S040.lean:49` | `art30_ecological_security_iff` |
| `cn_02_040` 第 31 条 | `SecurityTasks.lean:836` (p.1) | 逐字一致 | `S040.lean:50` | `art31_nuclear_security_iff` |
| `cn_02_040` 第 32 条 | `SecurityTasks.lean:899` (p.1) | 逐字一致 | `S040.lean:51` | `art32_frontier_security_iff` |
| `cn_02_040` 第 33 条 | `SecurityTasks.lean:957` (p.1) | 逐字一致 | `S040.lean:52` | `art33_overseas_protection_iff` |
| `cn_02_040` 第 34 条 | `SecurityTasks.lean:1022` (p.1) | 逐字一致 | `S040.lean:53` | `art34_dynamic_task_iff` |
| `cn_02_040` 第 39 条 | `OrgansAndMechanisms.lean:69` (p.1) | 逐字一致 | `S040.lean:59` | `art39_central_dept_duty_iff` |
| `cn_02_040` 第 41 条 | `OrgansAndMechanisms.lean:97` (p.1) | 逐字一致 | `S040.lean:63` | `art41_judicial_power_bijection` |
| `cn_02_040` 第 42 条 | `OrgansAndMechanisms.lean:170` (p.1) | 逐字一致 | `S040.lean:64` | `art42_specialized_authority_iff` |
| `cn_02_040` 第 43 条 | `OrgansAndMechanisms.lean:224` (p.2), `OrgansAndMechanisms.lean:230` (p.1) | 逐字一致 | `S040.lean:67`, `S040.lean:66` | `art43_official_red_lines_iff` |
| `cn_02_040` 第 44 条 | `OrgansAndMechanisms.lean:262` (p.1) | 逐字一致 | `S040.lean:68` | `art44_unified_mechanism_iff` |
| `cn_02_040` 第 45 条 | `OrgansAndMechanisms.lean:281` (p.1) | 逐字一致 | `S040.lean:69` | `art45_key_field_coord_iff` |
| `cn_02_040` 第 46 条 | `OrgansAndMechanisms.lean:300` (p.1) | 逐字一致 | `S040.lean:70` | `art46_supervision_accountability_iff` |
| `cn_02_040` 第 47 条 | `OrgansAndMechanisms.lean:324` (p.1) | 逐字一致 | `S040.lean:71` | `art47_strategy_implementation_iff` |
| `cn_02_040` 第 48 条 | `OrgansAndMechanisms.lean:344` (p.1) | 逐字一致 | `S040.lean:72` | `art48_cross_dept_consultation_iff` |
| `cn_02_040` 第 49 条 | `OrgansAndMechanisms.lean:367` (p.1) | 逐字一致 | `S040.lean:73` | `art49_synergy_mechanism_iff` |
| `cn_02_040` 第 50 条 | `OrgansAndMechanisms.lean:412` (p.1) | 逐字一致 | `S040.lean:74` | `art50_advisory_mechanism_iff` |
| `cn_02_040` 第 51 条 | `OrgansAndMechanisms.lean:438` (p.1) | 逐字一致 | `S040.lean:75` | `art51_intel_system_iff` |
| `cn_02_040` 第 52 条 | `OrgansAndMechanisms.lean:465` (p.1), `OrgansAndMechanisms.lean:490` (p.2) | 逐字一致 | `S040.lean:76`, `S040.lean:77` | `art52_collection_and_reporting_iff` |
| `cn_02_040` 第 53 条 | `OrgansAndMechanisms.lean:526` (p.1) | 逐字一致 | `S040.lean:78` | `art53_intel_analysis_iff` |
| `cn_02_040` 第 54 条 | `OrgansAndMechanisms.lean:581` (p.1) | 逐字一致 | `S040.lean:79` | `art54_intel_report_compliance_iff`, `art54_any_prohibition_negates_compliance` |
| `cn_02_040` 第 55 条 | `OrgansAndMechanisms.lean:662` (p.1) | 逐字一致 | `S040.lean:80` | `art55_risk_plans_iff` |
| `cn_02_040` 第 56 条 | `OrgansAndMechanisms.lean:680` (p.1), `OrgansAndMechanisms.lean:685` (p.2) | 逐字一致 | `S040.lean:81`, `S040.lean:82` | `art56_risk_assessment_iff` |
| `cn_02_040` 第 57 条 | `OrgansAndMechanisms.lean:699` (p.1) | 逐字一致 | `S040.lean:83` | `art57_risk_warning_iff` |
| `cn_02_040` 第 58 条 | `OrgansAndMechanisms.lean:726` (p.1) | 逐字一致 | `S040.lean:84` | `art58_reporting_and_leapfrog_iff`, `art58_township_excluded_boundary` |
| `cn_02_040` 第 61 条 | `OrgansAndMechanisms.lean:790` (p.1) | 逐字一致 | `S040.lean:87` | `art61_provincial_review_iff` |
| `cn_02_040` 第 62 条 | `OrgansAndMechanisms.lean:837` (p.1) | 逐字一致 | `S040.lean:88` | `art62_crisis_system_iff` |
| `cn_02_040` 第 63 条 | `OrgansAndMechanisms.lean:858` (p.1) | 逐字一致 | `S040.lean:89` | `art63_major_event_activation_iff`, `art63_major_event_without_art65_state_decision_blocks_special_measures` |
| `cn_02_040` 第 65 条 | `OrgansAndMechanisms.lean:887` (p.1) | 逐字一致 | `S040.lean:91` | `art65_special_measures_iff` |
| `cn_02_040` 第 66 条 | `OrgansAndMechanisms.lean:964` (p.1) | 逐字一致 | `S040.lean:92` | `art66_proportionality_when_multiple_options`, `art66_undetermined_options_does_not_collapse_when_best_negated` |
| `cn_02_040` 第 67 条 | `OrgansAndMechanisms.lean:1015` (p.2) | 逐字一致 | `S040.lean:94` | `art67_crisis_info_release_iff` |
| `cn_02_040` 第 68 条 | `OrgansAndMechanisms.lean:1079` (p.1) | 逐字一致 | `S040.lean:95` | `art68_lift_measures_iff` |
| `cn_02_040` 第 69 条 | `SafeguardsAndCitizenDuties.lean:60` (p.1) | 逐字一致 | `S040.lean:96` | `art69_safeguard_system_iff` |
| `cn_02_040` 第 70 条 | `SafeguardsAndCitizenDuties.lean:78` (p.1) | 逐字一致 | `S040.lean:97` | `art70_legal_system_iff` |
| `cn_02_040` 第 71 条 | `SafeguardsAndCitizenDuties.lean:97` (p.1) | 逐字一致 | `S040.lean:98` | `art71_budget_equipment_iff` |
| `cn_02_040` 第 72 条 | `SafeguardsAndCitizenDuties.lean:124` (p.1) | 逐字一致 | `S040.lean:99` | `art72_reserve_compliance_iff` |
| `cn_02_040` 第 73 条 | `SafeguardsAndCitizenDuties.lean:196` (p.1) | 逐字一致 | `S040.lean:100` | `art73_scitech_innovation_iff` |
| `cn_02_040` 第 74 条 | `SafeguardsAndCitizenDuties.lean:215` (p.2), `SafeguardsAndCitizenDuties.lean:220` (p.1) | 逐字一致 | `S040.lean:102`, `S040.lean:101` | `art74_talent_and_staff_protection_iff` |
| `cn_02_040` 第 75 条 | `SafeguardsAndCitizenDuties.lean:239` (p.1) | 分句/标点归一 | `S040.lean:103` | `art75_specialized_means_and_support_iff` |
| `cn_02_040` 第 76 条 | `SafeguardsAndCitizenDuties.lean:282` (p.1) | 逐字一致 | `S040.lean:104` | `art76_education_integration_iff` |
| `cn_02_040` 第 77 条 | `SafeguardsAndCitizenDuties.lean:335` (p.1), `SafeguardsAndCitizenDuties.lean:379` (p.2) | 引导句+镜像分项 / 逐字一致 | `S040.lean:105`, `S040.lean:106` | `art77_prohibition_applies_to_any_actor`, `art77_citizen_obligations_iff`, `art77_foreign_individual_p1_disagreement` |
| `cn_02_040` 第 78 条 | `SafeguardsAndCitizenDuties.lean:502` (p.1) | 逐字一致 | `S040.lean:107` | `art78_unit_education_iff` |
| `cn_02_040` 第 79 条 | `SafeguardsAndCitizenDuties.lean:550` (p.1) | 逐字一致 | `S040.lean:108` | `art79_enterprise_cooperation_iff` |
| `cn_02_040` 第 82 条 | `SafeguardsAndCitizenDuties.lean:575` (p.1) | 逐字一致 | `S040.lean:112` | `art82_dual_supervision_rights_iff`, `art82_criticism_right_independent_of_misconduct` |
| `cn_02_040` 第 84 条 | `GeneralPrinciples.lean:839` (p.1) | 逐字一致 | `S040.lean:114` | `art84_effective_day_boundary` |
| `cn_02_047` 第 1 条 | `GeneralAndOrgans.lean:69` (p.1) | 逐字一致 | `S047.lean:15` | `art1_purpose_iff` |
| `cn_02_047` 第 2 条 | `GeneralAndOrgans.lean:113` (p.1) | 分句/标点归一 | `S047.lean:16` | `art2_fundamental_ceiling_iff` |
| `cn_02_047` 第 3 条 | `GeneralAndOrgans.lean:152` (p.3), `GeneralAndOrgans.lean:170` (p.1), `GeneralAndOrgans.lean:178` (p.2) | 逐字一致 | `S047.lean:19`, `S047.lean:17`, `S047.lean:18` | `art3_responsibility_iff` |
| `cn_02_047` 第 4 条 | `GeneralAndOrgans.lean:228` (p.1) | 逐字一致 | `S047.lean:20` | `art4_human_rights_iff` |
| `cn_02_047` 第 5 条 | `GeneralAndOrgans.lean:296` (p.1), `GeneralAndOrgans.lean:305` (p.2) | 逐字一致 | `S047.lean:21`, `S047.lean:22` | `art5_nullum_crimen_and_double_jeopardy` |
| `cn_02_047` 第 6 条 | `GeneralAndOrgans.lean:337` (p.3), `GeneralAndOrgans.lean:348` (p.1), `GeneralAndOrgans.lean:351` (p.2) | 逐字一致 | `S047.lean:25`, `S047.lean:23`, `S047.lean:24` | `art6_oath_required_iff` |
| `cn_02_047` 第 7 条 | `GeneralAndOrgans.lean:383` (p.1) | 逐字一致 | `S047.lean:26` | `art7_legislation_duty_iff` |
| `cn_02_047` 第 8 条 | `GeneralAndOrgans.lean:402` (p.1) | 逐字一致 | `S047.lean:27` | `art8_enforcement_duty_iff` |
| `cn_02_047` 第 9 条 | `GeneralAndOrgans.lean:429` (p.1) | 逐字一致 | `S047.lean:28` | `art9_supervision_requires_measures_when_sector_involves_ns` |
| `cn_02_047` 第 10 条 | `GeneralAndOrgans.lean:509` (p.1) | 逐字一致 | `S047.lean:29` | `art10_education_iff` |
| `cn_02_047` 第 11 条 | `GeneralAndOrgans.lean:546` (p.1), `GeneralAndOrgans.lean:559` (p.2) | 逐字一致 | `S047.lean:30`, `S047.lean:31` | `art11_ce_reporting_iff` |
| `cn_02_047` 第 12 条 | `GeneralAndOrgans.lean:579` (p.1) | 逐字一致 | `S047.lean:32` | `art12_committee_establishment_iff` |
| `cn_02_047` 第 13 条 | `GeneralAndOrgans.lean:612` (p.1), `GeneralAndOrgans.lean:639` (p.2) | 逐字一致 / 引导句/结构化字段 | `S047.lean:33`, `S047.lean:34` | `art13_seat_count_and_sg_appointment` |
| `cn_02_047` 第 14 条 | `GeneralAndOrgans.lean:661` (p.1), `GeneralAndOrgans.lean:685` (p.2) | 分句/标点归一 / 逐字一致 | `S047.lean:35`, `S047.lean:36` | `art14_shield_iff` |
| `cn_02_047` 第 15 条 | `GeneralAndOrgans.lean:706` (p.1) | 逐字一致 | `S047.lean:37` | `art15_adviser_iff` |
| `cn_02_047` 第 16 条 | `GeneralAndOrgans.lean:729` (p.2) | 分句/标点归一 | `S047.lean:39` | `art16_police_ns_head_requires_osns_consultation` |
| `cn_02_047` 第 17 条 | `GeneralAndOrgans.lean:811` (p.1) | 分句/标点归一 | `S047.lean:41` | `art17_police_ns_competence_iff` |
| `cn_02_047` 第 18 条 | `GeneralAndOrgans.lean:853` (p.1), `GeneralAndOrgans.lean:862` (p.2) | 分句/标点归一 | `S047.lean:42`, `S047.lean:43` | `art18_prosecutor_vs_head_appointment_iff` |
| `cn_02_047` 第 19 条 | `GeneralAndOrgans.lean:914` (p.1) | 分句/标点归一 | `S047.lean:44` | `art19_funding_and_annual_report_iff` |
| `cn_02_047` 第 20 条 | `OffencesAndPenalties.lean:109` (p.1), `OffencesAndPenalties.lean:129` (p.2) | 引导句+镜像分项 / 分句/标点归一 | `S047.lean:45`, `S047.lean:46` | `art20_secession_iff`, `art20_force_irrelevant`, `art20_art21_sentencing_floor_and_ceiling_inversion` |
| `cn_02_047` 第 21 条 | `OffencesAndPenalties.lean:207` (p.1) | 分句/标点归一 | `S047.lean:47` | `art21_inciting_secession_iff`, `art21_middle_severity_disagreement` |
| `cn_02_047` 第 22 条 | `OffencesAndPenalties.lean:359` (p.1), `OffencesAndPenalties.lean:391` (p.2) | 引导句+镜像分项 / 分句/标点归一 | `S047.lean:48`, `S047.lean:49` | `art20_vs_art22_unlawful_means_asymmetry`, `art22_subversion_requires_unlawful_means` |
| `cn_02_047` 第 23 条 | `OffencesAndPenalties.lean:452` (p.1) | 分句/标点归一 | `S047.lean:50` | `art23_inciting_subversion_iff`, `art22_art23_sentencing_inversion` |
| `cn_02_047` 第 24 条 | `OffencesAndPenalties.lean:531` (p.1), `OffencesAndPenalties.lean:555` (p.2) | 引导句+镜像分项 / 分句/标点归一 | `S047.lean:51`, `S047.lean:52` | `art24_other_circumstances_minimum_three_years` |
| `cn_02_047` 第 25 条 | `OffencesAndPenalties.lean:74` (p.1), `OffencesAndPenalties.lean:641` (p.1), `OffencesAndPenalties.lean:658` (p.2) | 分句/标点归一 / 逐字一致 | `S047.lean:53`, `S047.lean:54` | `art25_leader_mandatory_confiscation` |
| `cn_02_047` 第 26 条 | `OffencesAndPenalties.lean:79` (p.1), `OffencesAndPenalties.lean:706` (p.2), `OffencesAndPenalties.lean:725` (p.1) | 核心句+镜像全款 / 逐字一致 | `S047.lean:55`, `S047.lean:56` | `art26_concurrence_heavier_offence_selected` |
| `cn_02_047` 第 27 条 | `OffencesAndPenalties.lean:799` (p.1) | 逐字一致 | `S047.lean:57` | `art27_advocating_iff` |
| `cn_02_047` 第 28 条 | `OffencesAndPenalties.lean:844` (p.1) | 逐字一致 | `S047.lean:58` | `art28_savings_preserves_hk_law` |
| `cn_02_047` 第 29 条 | `OffencesAndPenalties.lean:865` (p.1), `OffencesAndPenalties.lean:896` (p.2), `OffencesAndPenalties.lean:917` (p.3) | 引导句+镜像分项 / 逐字一致 | `S047.lean:59`, `S047.lean:60`, `S047.lean:61` | `art29_item4_sanctions_no_serious_consequence_prong`, `art29_item2_obstruction_requires_serious_consequence` |
| `cn_02_047` 第 30 条 | `OffencesAndPenalties.lean:1000` (p.1) | 逐字一致 | `S047.lean:62` | `art30_scoped_strictly_to_art20_art22` |
| `cn_02_047` 第 31 条 | `OffencesAndPenalties.lean:1038` (p.1), `OffencesAndPenalties.lean:1045` (p.2) | 逐字一致 | `S047.lean:63`, `S047.lean:64` | `art31_corporate_liability_iff` |
| `cn_02_047` 第 32 条 | `OffencesAndPenalties.lean:1066` (p.1) | 逐字一致 | `S047.lean:65` | `art32_confiscation_iff` |
| `cn_02_047` 第 33 条 | `OffencesAndPenalties.lean:1089` (p.1), `OffencesAndPenalties.lean:1115` (p.2) | 引导句/结构化字段 / 逐字一致 | `S047.lean:66`, `S047.lean:67` | `art33_exemption_requires_minor_offence`, `art33_p2_excludes_non_nsl_or_known_offence` |
| `cn_02_047` 第 34 条 | `OffencesAndPenalties.lean:1172` (p.1), `OffencesAndPenalties.lean:1177` (p.2) | 逐字一致 | `S047.lean:68`, `S047.lean:69` | `art34_permanent_resident_immune_from_deportation`, `art34_non_permanent_resident_deportation_iff` |
| `cn_02_047` 第 35 条 | `OffencesAndPenalties.lean:1206` (p.1), `OffencesAndPenalties.lean:1233` (p.2) | 逐字一致 | `S047.lean:70`, `S047.lean:71` | `art35_requires_court_conviction`, `art35_sworn_incumbent_loses_office_on_conviction` |
| `cn_02_047` 第 43 条 | `MeasuresOfficeAndSupplementary.lean:72` (p.1) | 引导句+镜像分项 | `S047.lean:84` | `art43_item6_interception_requires_ce_approval_and_suspicion` |
| `cn_02_047` 第 45 条 | `MeasuresOfficeAndSupplementary.lean:170` (p.1) | 逐字一致 | `S047.lean:90` | `art45_other_hk_law_applies_iff_no_nsl_override` |
| `cn_02_047` 第 48 条 | `MeasuresOfficeAndSupplementary.lean:212` (p.1), `MeasuresOfficeAndSupplementary.lean:217` (p.2) | 核心句+镜像全款 / 逐字一致 | `S047.lean:94`, `S047.lean:95` | `art48_osns_establishment_iff` |
| `cn_02_047` 第 49 条 | `MeasuresOfficeAndSupplementary.lean:242` (p.1) | 核心句+镜像全款 | `S047.lean:96` | `art49_case_handling_requires_art55` |
| `cn_02_047` 第 50 条 | `MeasuresOfficeAndSupplementary.lean:295` (p.2), `MeasuresOfficeAndSupplementary.lean:302` (p.1), `MeasuresOfficeAndSupplementary.lean:305` (p.3) | 逐字一致 | `S047.lean:98`, `S047.lean:97`, `S047.lean:99` | `art50_osns_compliance_iff` |
| `cn_02_047` 第 51 条 | `MeasuresOfficeAndSupplementary.lean:334` (p.1) | 逐字一致 | `S047.lean:100` | `art51_central_funding_iff` |
| `cn_02_047` 第 52 条 | `MeasuresOfficeAndSupplementary.lean:355` (p.1) | 逐字一致 | `S047.lean:101` | `art52_coordination_iff` |
| `cn_02_047` 第 53 条 | `MeasuresOfficeAndSupplementary.lean:398` (p.1), `MeasuresOfficeAndSupplementary.lean:403` (p.2) | 逐字一致 | `S047.lean:102`, `S047.lean:103` | `art53_dual_coordination_iff` |
| `cn_02_047` 第 54 条 | `MeasuresOfficeAndSupplementary.lean:419` (p.1) | 逐字一致 | `S047.lean:104` | `art54_management_iff` |
| `cn_02_047` 第 58 条 | `MeasuresOfficeAndSupplementary.lean:472` (p.1), `MeasuresOfficeAndSupplementary.lean:479` (p.2) | 分句/标点归一 / 逐字一致 | `S047.lean:109`, `S047.lean:110` | `art58_defence_lawyer_right_iff` |
| `cn_02_047` 第 59 条 | `MeasuresOfficeAndSupplementary.lean:505` (p.1) | 逐字一致 | `S047.lean:111` | `art59_witness_duty_iff` |
| `cn_02_047` 第 60 条 | `MeasuresOfficeAndSupplementary.lean:533` (p.1), `MeasuresOfficeAndSupplementary.lean:544` (p.2), `MeasuresOfficeAndSupplementary.lean:547` (p.3) | 逐字一致 | `S047.lean:112`, `S047.lean:113`, `S047.lean:114` | `art50_art60_non_duty_acts_not_immune` |
| `cn_02_047` 第 61 条 | `MeasuresOfficeAndSupplementary.lean:598` (p.1) | 逐字一致 | `S047.lean:115` | `art61_cooperation_iff` |
| `cn_02_047` 第 63 条 | `MeasuresOfficeAndSupplementary.lean:631` (p.1), `MeasuresOfficeAndSupplementary.lean:637` (p.2), `MeasuresOfficeAndSupplementary.lean:640` (p.3) | 逐字一致 | `S047.lean:117`, `S047.lean:118`, `S047.lean:119` | `art63_confidentiality_iff` |
| `cn_02_047` 第 64 条 | `MeasuresOfficeAndSupplementary.lean:684` (p.1) | 分句/标点归一 | `S047.lean:120` | `art64_translation_scope_and_narrowing` |
| `cn_02_047` 第 65 条 | `MeasuresOfficeAndSupplementary.lean:745` (p.1) | 逐字一致 | `S047.lean:121` | `art65_exclusive_to_npcsc` |
