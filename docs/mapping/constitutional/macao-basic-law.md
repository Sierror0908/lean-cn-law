## 《中华人民共和国澳门特别行政区基本法》全法核心制度与宪制边界建模

[《中华人民共和国澳门特别行政区基本法》全文](https://www.npc.gov.cn/zgrdw/npc/lfzt/rlys/2014-10/21/content_1882895.htm)（`cn_02_024`）于 1993-03-31 经第八届全国人民代表大会第一次会议通过并公布，自 1999-12-20 施行，全文共 9 章 145 条。全专题 9 个分章模块共含 254 处 `macaoBasicLawFamily.source` 法源引文（去重 249 组条-款锚点，覆盖全部 144 条新增条款），已经程序逐一核对仓内 `CnLawNational/N/Constitutional/S024/Part001.lean`、`Part002.lean` 与 `corpus/catalog/mirror_8cfb75c.json:3370`（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`，SHA-256 `b194df5c261995e7cadffc412d27895582b19d39cd33fa395caf0e340788d263`）：其中 242/254 处在仓内直接闭合（192 处逐字一致 + 44 处分句/末句号归一 + 6 处引导句/结构化字段，0 处误引），余 12/254 处仓内已核引导句或核心句、余文锚定至上述固定镜像（完整 144 条 / 254 处逐条对读台账见第四节；`cn_02_024` 尚未入 `scripts/norm_verify_registrations.json` 逐条语料库，外部原件与机器语料登记另票推进）。

本专题在既有第 55 条（行政长官短期不能履职代理与出缺 120 日重选，`CnLaw.Semantics.Procedural.StatutoryPeriods.Institutions` 中 `Macao.vacancy_duties`）的基础上，于独立目录 `CnLaw/Semantics/Constitutional/MacaoBasicLaw/` 下设立共用辅助模块 `Common` 及按章对应的九个纯内核语义模块，完成其余全部 144 条未登记条款的实质形式化建模（第 1–54、56–145 条），使本法在仓库全国语义覆盖中达到 145/145 条完整覆盖。全部公历年期（第 5、48、69、120、145 条）统一采用 `CnLaw.Kernel.TimePeriod` 精确公历运算，全部人数比例门槛（第 51、54、68、71、77、144 条）统一复用 `CnLaw.Kernel.VotingThreshold` 精确整数交叉相乘，全部金额底线（第 53、98、103、104、108 条）统一以整数“分”精确表达，未查明事实统一保留三态未决值 `FactStatus.undetermined`。

### 一、模块结构与条款覆盖总览

| 模块（`CnLaw.Semantics.Constitutional.MacaoBasicLaw.*`） | 覆盖条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `Common` | 共用基础 | 统一版别家族 `macaoBasicLawFamily`、澳门特区成立日 `1999-12-20` 与分界日 `1999-12-19` 常量、强克林三态逻辑组合辅助 | — |
| `GeneralPrinciples` | 第 1–11 条 | 领土不可分离、全国人大授权四项高度自治权、永久性居民组成行政与立法机关、五十年不变精确公历届满日（`2049-12-20`）、私有土地例外与国有土地全额收入支配、原有规范保留两类排除、中葡双正式语文、区旗区徽要素及基本法最高效力 | `art5_fifty_year_exact_calendar_end`、`art7_state_land_regime_iff`、`art8_retention_iff`、`art11_conflict_invalidates_any_local_norm` |
| `CentralSarRelations` | 第 12–23 条 | 直辖于中央人民政府、外交/对外与防务/治安分工、中央任免三类职位、第 17 条备案不影响生效与常委会“只发回不修改”及原则无溯及力、第 18 条附件三双征询及战时紧急状态命令、第 19 条国家行为无管辖与严格先取中央证明书的两级证明文件链条、内地驻澳机构双同意批准与守法、第 23 条七项维护国家安全立法义务 | `art17_direct_amendment_forbidden_and_non_retroactive_default`、`art18_annex_addition_requires_dual_consultation_and_non_autonomy`、`art19_act_of_state_bars_jurisdiction_and_cert_requires_central_certificate`、`art23_complete_iff` |
| `FundamentalRights` | 第 24–44 条 | 第 24 条六项永久性居民（7 年/18 周岁精确界限、第（六）项亲子派生范围限制与本人第（五）项 7 年对照）、十项反歧视、永久性居民选举权、九项表达结社罢工自由、第 28 条禁止逮捕拘留监禁与限拘留监禁之人身保护令分列、罪刑法定与无罪推定、通讯检查三要件、出境免特批、行政诉讼权、第 40 条国际公约及权利限制双重闸门、非居民权利与守法义务 | `art24_seven_year_and_eighteen_age_boundaries`、`art24_item6_limited_to_item5_parents_boundary`、`art28_full_outcome_universal`、`art32_inspection_requires_purpose_authority_and_law`、`art40_restriction_double_gate_iff` |
| `ChiefExecutiveAndExecutive` | 第 45–54、56–66 条 | 行政长官双重负责、40 周岁与连续 20 年资格、5 年公历任期与连任一次上限、18 项职权、第 51–54 条 90/30 日发回解散辞职闭环（第 51 条显式接入第 52 条解散合法性及一任一次上限，并证两项子条件双读法分歧）、临时短期拨款、行政会 7–11 人及四必征询三豁免、廉政公署与审计署、司局厅处四级与主要官员 15 年资格、政府六职权及对立法会负责 | `art51_art52_exhausted_dissolution_quota_forces_signing`、`art51_day_counting_candidates_disagree_at_boundary`、`art54_two_thirds_candidates_disagree_at_33_seats_22_votes`、`art57_size_seven_to_eleven_exact_bounds` |
| `Legislature` | 第 67–81 条 | 议员永久性居民与多数选举产生、4 年公历任期、解散后 90 日内重组、八项职权与第 71 条第（七）项行政长官弹劾六关口、主席副主席 15 年资格与六项职权、第 75 条议员提案三级分层及与第 50 条第（十四）项衔接张力、第 77 条普通多数奇偶席次算术性质、签署公布生效、发言豁免与现行犯例外、第 81 条丧失资格五事由精确阈值 | `art71_impeachment_exact_one_third_and_two_thirds_thresholds_on_33_seats`、`art50_art75_fiscal_motion_initiative_tension`、`art77_even_size_bare_quorum_cannot_pass_vs_odd_can`、`art81_exact_absence_and_imprisonment_thresholds` |
| `JudiciaryAndPublicService` | 第 82–102 条 | 独立审判、三级法院与终审权、刑事起诉法庭保留、行政法院上诉中级法院、第 87 条法官任命与免职独立备案、行政长官免职决定、普通法官 3 人审议庭与终审法院法官立法会审议委员会免职程序及实体事由分层、终审法院院长中国籍与备案、检察院与检察长、区际与国际司法协助（协助与授权合取）、非政权性市政机构、公务人员永久性居民四例外与留用待遇不降底线（整数分）、第 101–102 条正文九种职务两级宣誓全称分层 | `art87_tribunal_three_judge_min_and_cfa_asymmetry`、`art88_cfa_president_requires_chinese_pr_and_npcsc_filing`、`art94_requires_central_assistance_and_authorization`、`art98_pay_or_pension_cut_by_one_fen_violates`、`art101_art102_two_tier_oath_stratification` |
| `Economy` | 第 103–120 条 | 私人与法人四项财产权及征用全额补偿（整数分任意金额充要刻画）、财政独立零上缴零中央税、预算原则、独立低税与专营税制、澳门元 100% 准备金硬底线（整数分任意金额充要刻画）、无外汇管制、自由港免税例外、货物无形财产资本三自由流动、单独关税地区“中国澳门”、三方劳工协调组织、第 116 条外国军舰进入特区中央特别许可及船舶登记依法冠名发证三要件、民航具体授权、旅游娱乐政策、第 120 条 `1999-12-19` 土地契约精确公历分界 | `art103_underpayment_by_one_fen_violates`、`art104_any_remittance_or_central_tax_violates`、`art108_hundred_percent_reserve_exact_fen_boundary`、`art116_full_outcome_universal`、`art120_exact_1999_12_19_cutoff_boundary` |
| `CultureAndSocialAffairs` | 第 121–134 条 | 教育政策义务教育与学校自主学术自由、医疗中西医药、科技专利与标准、文化作者权益与文物保护、新闻出版与体育政策、第 128 条宗教组织三不干预原则与办学财产捐献、第 129 条个人既有资格保留、成立前已获承认团体继续承认与新团体“社会发展需要+咨询”三对象分立、社会福利与社会服务自主、九类民间组织资助、十六类民间团体和宗教组织同内地“互不隶属、互不干涉、互相尊重”三原则及对外冠用“中国澳门” | `art128_restricting_lawful_religious_activity_violates`、`art129_new_profession_recognition_requires_consultation`、`art132_all_nine_subvention_fields_covered`、`art133_three_principles_conjunction` |
| `ExternalAffairsAndInterpretation` | 第 135–145 条 | 涉澳外交谈判、九类领域以“中国澳门”单独签约、第 137 条国际组织四款完整矩阵（一般国家/非国家参与与第 3、4 款既往席位维持/延续分立）、国际协议征询与延续、护照（中国籍永久性居民）与其他旅行证件、互免签证“协助或授权”析取、驻外经贸机构备案、外国驻澳机构三档外交状态与四级形态限制、第 143 条终审法院强制提请释法（严格分离当前终局前触发窗口与历史上是否按时在终局判决前提请之履责合规，终局判决后漏提请或仅事后补提均判不合规、缺证保留未定）与此前判决不受影响、第 144 条修改权与澳门三重同意门槛、第 145 条原法、第 2 款原有文件证件契约权利义务与第 3 款 `1999-12-19` 原政府契约三层完整过渡 | `art137_state_limited_vs_non_state_orgs`、`art142_unrecognized_state_restricted_to_ngo`、`art143_mandatory_referral_and_prior_judgment_protection`、`art144_macao_triple_consent_and_basic_policy_red_line`、`art145_full_outcome_universal` |

### 二、已用纯内核证明的六项待法学复核边界、竞争读法与结构张力

所有证明均严格忠实于法定原文（绝不擅自增补原文之外的前置条件或隐性例外），以下各项均标记为待法学专家复核事项（区分立法技术瑕疵、待补解释空白与立法有意留白），并如实列明配套规范依据与相反依据：

1. **第 51 条与第 52 条第 3 款：行政长官一任一次解散权用尽后，面临立法会 2/3 再次通过法案时的处置收缩**（`art51_art52_exhausted_dissolution_quota_forces_signing`）
   - 第 51 条模型已显式接入第 52 条解散合法性（一任一次额度、征询行政会、向公众说明理由）；全称定理证明：对所有立法会有效以不少于全体议员 2/3 多数再次通过原案且本任期内已至少解散过一次的情形，无论是否声称援引第 52 条再次解散，第 52 条解散必不合法，第 51 条后续处置合规性严格等价于在 30 日内签署公布。
2. **第 51 条（及第 70 条）：“九十日内”“三十日内”起算当日含/不含双候选读法分歧**（`art51_day_counting_candidates_disagree_at_boundary`）
   - 澳门《民法典》第 272 条 b 项、第 289 条及中级法院第 160/2020 号案为“不计触发当日”（`elapsed ≤ limit`）提供一般依据，且尚未找到要求计入首日的专门依据，故含起算日口径（`elapsed < limit`）仅保留作 `.unverified` 假设对照；基准函数输入未经外部顺延的自然日距（《澳门立法会议事规则》第 89 条休会暂停与非工作日顺延是否约束行政长官宪制期限待核；第 70 条按澳门第 3/2000 号法律第 2、3 条须输入解散至新会重组日距而非首次开会日距）。
3. **第 51 条 vs 第 54 条第（二）项（及第 71 条第（七）项、第 144 条第 2 款）：“三分之二多数”比较器在 33 席立法会 `22/33` 端点上的含本数与严格大于对照**（`art54_two_thirds_candidates_disagree_at_33_seats_22_votes`）
   - 第 51 条明写“不少于全体议员三分之二多数”（含本数 `≥ 2/3`），第 54 条第（二）项、第 71 条第（七）项与第 144 条第 2 款写作“三分之二多数”。《澳门立法会议事规则》第 56 条 b、c 项、第 81 条第 1 款与第 133 条第 1 款将重选后通过原案与发回后再次通过纳入同一特定多数，故含本数具有更强体系依据，严格大于仅作 `.unverified` 敏感性测试；另须注意子条件比较器在 `2 * total = 3 * yes` 端点分歧不自动推出各项最终决定必然不同（例如弹劾证据不足或修法欠缺行政长官同意时，两路最终均不成立）。
4. **第 50 条第（十四）项 vs 第 75 条：行政长官批准财政收支动议权与议员禁止涉公共收支提案的文本衔接张力**（`art50_art75_fiscal_motion_initiative_tension`）
   - 本定理仅证明第 50 条第（十四）项确立行政长官的财政动议批准权且第 75 条排除议员提出涉公共收支议案。相反配套依据：在澳门宪制与议事架构下，由政府提出财政议案即可消解制度冲突，且《澳门特别行政区立法会议事规则》第 104 至 105 条明确将公共收支提案权保留给政府（涉政府政策议案另查行政长官书面许可）。
5. **第 24 条第 2 款第（五）、（六）项：非中国籍/非葡籍未成年人无法单凭第（六）项亲子派生取得永久性居民资格，但可保留本人第（五）项七年路径对照**（`art24_item6_limited_to_item5_parents_boundary`）
   - 第 24 条第 2 款第（六）项字面仅指向“第（五）项所列永久性居民”在澳门出生的未满 18 周岁子女；对父母并非第（五）项（例如属第（一）至（四）项）的澳门出生非中国籍/非葡籍未成年人，仅凭亲子关系无法归入第（六）项（连续通常居住 3 年时整体为 `.negated`），但若本人以澳门为永久居住地并连续通常居住满 7 年，仍可独立依据本人第（五）项取得永久性居民资格（`some 7 -> .established`）。实务衔接另见澳门第 8/1999 号法律第 1 条第 1 款第 9 项。
6. **第 87 条第 2–4 款、第 77 条第 1 款与第 101–102 条：程序与实体分层、奇偶席次算术性质及两级宣誓列名**（`art87_tribunal_three_judge_min_and_cfa_asymmetry`、`art77_even_size_bare_quorum_cannot_pass_vs_odd_can`、`art101_art102_two_tier_oath_stratification`）
   - 第 87 条模型分别输出任命合规（独立核验任命备案）、免职程序合规（普通法官 ≥ 3 人审议庭 + 行政长官决定；终审法院法官立法会议员审议委员会 + 行政长官决定 + 独立免职备案）与完整免职合规（合取实体法定事由，否定无事由免职；配套参看澳门第 10/1999 号法律《司法官通则》第 5、60、61、72、83 条及第 8/2025 号法律修订，第 2 款两类事由能否穷尽全部退出情形留交法学复核）；第 77 条第 1 款定理仅为普通多数算术性质（奇偶席次比较不断言实务中存在偶数席僵局）；第 101 条与第 102 条定理全称锁定基本法正文全部九种细分职务的两级列名分层，不外推澳门第 4/1999 号法律（2024 年重新公布版）附件中的实际誓词内容。

### 三、模型边界与既有模块隔离说明

- **第 55 条复用隔离**：未改动既有 `CnLaw/Semantics/Procedural/StatutoryPeriods/Institutions.lean` 及 `data/semantic_coverage/periods.json` 中已登记的第 55 条模型；本专题分片 `data/semantic_coverage/macao-basic-law.json` 严格登记其余 144 条未覆盖条款，避免重复登记。
- **附件演进与引文断段说明**：本专题聚焦《澳门特别行政区基本法》正文全部 145 条；附件一、附件二及 2012 年修正案与附件三全国性法律增减决定仅作为相关条款背景说明，不冒充正文条款。另注：第 50 条在官方正文中为同一十八项职权清单（仓库骨架 `CnLawNational/S/Constitutional/S024/Part001.lean` 因镜像排版断段将第（四）至（十八）项拆至段 2）。
- **全称定理与单项算例边界**：各入口均给出全输出/全分支全称等式或充要刻画定理（不再仅以单项算例充数），单项边界算例仅作直观见证与全称结论分列说明。

### 四、全量法源引文程序化对读台账

以下台账由程序遍历本 PR 全部新增 `.lean` 模块中的法源引文构造项生成（口径可复现：按源码非注释区法源引文出现次数计，共 **254 处**已登记成文法引文，对应 **249 组**去重条款项锚点与本 PR 全部 **144 条**新登记条款），并与仓库既有 `CnLawNational/N/` 逐款规范文本、`reports/national_300_skeleton_index.json` 及 `corpus/catalog/mirror_8cfb75c.json` 固定镜像哈希（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）逐一比对：**仓内既有基线范围内零字符实质偏差（0 处误引）**。

#### 1. 仓内基线与固定镜像哈希锚点

| 法律编号 | 法律名称 | 仓内规范文本路径 | 骨架索引锚点 | 固定镜像目录锚点与全文 SHA-256（`8cfb75cfc5`） |
|---|---|---|---|---|
| `cn_02_024` | 澳门特别行政区基本法 | `CnLawNational/N/Constitutional/S024/Part001.lean`、`Part002.lean` | `reports/national_300_skeleton_index.json:462` | `corpus/catalog/mirror_8cfb75c.json:3370` · `b194df5c261995e7cadffc412d27895582b19d39cd33fa395caf0e340788d263` |

#### 2. 分类统计汇总（按核验层级）

| 核验分级 | 处数 | 占比（已登记引文） | 口径说明 |
|---|---:|---:|---|
| 仓内逐字一致（`in-repo verbatim exact`） | 192 | 75.6% | 引文与仓内 `CnLawNational/N/` 对应款引文字符串逐字一致（含完整条款或精确子句摘录） |
| 仓内标点/分句归一一致（`in-repo punctuation/split normalized`） | 44 | 17.3% | 仓内 `CnLawNational/N/` 将同款拆为多条规范或省略末句号/换行，合并后全部汉字与数字零偏差 |
| 仓内骨架引导句/结构化字段一致（`in-repo skeleton lead/structured field`） | 6 | 2.4% | 仓内 `CnLawNational/N/` 原文引证列存引导句，各分项全文已结构化收载于同条 `content`/`conditions` 字段且零偏差 |
| 仓内引导句 + 固定镜像分项全文（`skeleton lead + pinned mirror`） | 5 | 2.0% | 仓内 `CnLawNational/N/` 精确收载该款引导句（以冒号结尾），分项全文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`（无仓内第二副本） |
| 仓内核心句 + 固定镜像全款全文（`skeleton partial + pinned mirror`） | 7 | 2.8% | 仓内 `CnLawNational/N/` 精确收载该款核心规范句，同款其余句子锚定至固定镜像 `lexifina/china-law@8cfb75cfc5` |
| **已登记成文法引文小计** | **254** | **100.0%** | **仓内直接验证闭合 242/254 处，固定镜像补全 12/254 处，仓内基线实质误引 0 处** |

按模块可复现计数：`GeneralPrinciples.lean`（15）、`CentralSarRelations.lean`（27）、`FundamentalRights.lean`（34）、`ChiefExecutiveAndExecutive.lean`（32）、`Legislature.lean`（21）、`JudiciaryAndPublicService.lean`（38）、`Economy.lean`（36）、`CultureAndSocialAffairs.lean`（24）、`ExternalAffairsAndInterpretation.lean`（27）；合计 254 处（已登记 254 处）。

- **可复现统计口径与核验边界**：`254` 处系 9 个分章模块非注释区 `macaoBasicLawFamily.source` 构造调用总次数（`15+27+34+32+21+38+36+24+27 = 254`；去重 `(条号, 款号)` 锚点 `249` 组，覆盖第 1–54、56–145 条全部 `144` 条新增条款）。其中 `242/254` 处已在仓内 `CnLawNational/N/Constitutional/S024/Part001.lean` 与 `Part002.lean` 直接闭合（192 处逐字一致 + 44 处分句/末句号归一 + 6 处骨架引导句/结构化字段，0 处误引），余 `12/254` 处仓内已核引导句或核心句、分项/同款余文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`（`corpus/catalog/mirror_8cfb75c.json:3370`，SHA-256 `b194df5c261995e7cadffc412d27895582b19d39cd33fa395caf0e340788d263`）。`cn_02_024` 尚未在 `scripts/norm_verify_registrations.json` 登记 `complete_text` 逐条语料，该入库工作留待后续语料专票推进。

#### 3. 固定镜像补全项及外部配套引文明细

| 模块与行号 | 法律与条款项 | 核验分级 | 仓内部分锚点 | 固定镜像锚点与说明 |
|---|---|---|---|---|
| `ChiefExecutiveAndExecutive.lean:251` | `cn_02_024` 第 50 条第 1 款/项 | 引导句+镜像分项 | `S024/Part001.lean:90` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `ChiefExecutiveAndExecutive.lean:511` | `cn_02_024` 第 52 条第 1 款/项 | 引导句+镜像分项 | `S024/Part001.lean:93` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `ChiefExecutiveAndExecutive.lean:664` | `cn_02_024` 第 54 条第 1 款/项 | 引导句+镜像分项 | `S024/Part001.lean:97` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `ChiefExecutiveAndExecutive.lean:1166` | `cn_02_024` 第 64 条第 1 款/项 | 引导句+镜像分项 | `S024/Part001.lean:112` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `Legislature.lean:179` | `cn_02_024` 第 71 条第 1 款/项 | 引导句+镜像分项 | `S024/Part001.lean:122` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `Legislature.lean:361` | `cn_02_024` 第 74 条第 1 款/项 | 核心句+镜像全款 | `S024/Part001.lean:127` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `CultureAndSocialAffairs.lean:478` | `cn_02_024` 第 133 条第 1 款/项 | 核心句+镜像全款 | `S024/Part002.lean:103` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `CultureAndSocialAffairs.lean:519` | `cn_02_024` 第 134 条第 1 款/项 | 核心句+镜像全款 | `S024/Part002.lean:104` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `ExternalAffairsAndInterpretation.lean:75` | `cn_02_024` 第 136 条第 1 款/项 | 核心句+镜像全款 | `S024/Part002.lean:106` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `ExternalAffairsAndInterpretation.lean:140` | `cn_02_024` 第 137 条第 1 款/项 | 核心句+镜像全款 | `S024/Part002.lean:107` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `ExternalAffairsAndInterpretation.lean:235` | `cn_02_024` 第 139 条第 1 款/项 | 核心句+镜像全款 | `S024/Part002.lean:113` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `ExternalAffairsAndInterpretation.lean:450` | `cn_02_024` 第 143 条第 3 款/项 | 核心句+镜像全款 | `S024/Part002.lean:123` | `mirror_8cfb75c.json:3370`（`b194df5c2619...`），仓内已核引导句或核心句、余文锚定固定镜像 |

#### 4. 逐条引文对读总表（覆盖全部新登记条款及跨条引证）

| 法律与条号 | 源码引文位置与款项 | 核验分级 | 仓内规范锚点（`CnLawNational/N`） | 登记定理 / 说明 |
|---|---|---|---|---|
| `cn_02_024` 第 1 条 | `GeneralPrinciples.lean:42` (p.1) | 逐字一致 | `S024/Part001.lean:8` | `art1_inalienable_part_iff`, `art1_separation_claim_negates` |
| `cn_02_024` 第 2 条 | `GeneralPrinciples.lean:71` (p.1) | 逐字一致 | `S024/Part001.lean:9` | `art2_autonomy_requires_npc_authorization_and_basic_law` |
| `cn_02_024` 第 3 条 | `GeneralPrinciples.lean:120` (p.1) | 逐字一致 | `S024/Part001.lean:10` | `art3_composition_requires_permanent_resident` |
| `cn_02_024` 第 4 条 | `GeneralPrinciples.lean:166` (p.1) | 逐字一致 | `S024/Part001.lean:11` | `art4_safeguard_applies_to_both_holders` |
| `cn_02_024` 第 5 条 | `GeneralPrinciples.lean:206` (p.1) | 逐字一致 | `S024/Part001.lean:12` | `art5_fifty_year_exact_calendar_end`, `art5_window_boundary_and_outside_undetermined` |
| `cn_02_024` 第 6 条 | `GeneralPrinciples.lean:272` (p.1) | 逐字一致 | `S024/Part001.lean:13` | `art6_non_private_or_unknown_leaves_undetermined`, `art6_private_property_requires_legal_protection` |
| `cn_02_024` 第 7 条 | `GeneralPrinciples.lean:297` (p.1) | 逐字一致 | `S024/Part001.lean:14` | `art7_pre_handover_private_land_excluded`, `art7_state_land_regime_iff` |
| `cn_02_024` 第 8 条 | `GeneralPrinciples.lean:362` (p.1) | 逐字一致 | `S024/Part001.lean:15` | `art8_conflict_or_amendment_excludes_retention`, `art8_retention_iff` |
| `cn_02_024` 第 9 条 | `GeneralPrinciples.lean:425` (p.1) | 逐字一致 | `S024/Part001.lean:16` | `art9_both_official_languages_permitted` |
| `cn_02_024` 第 10 条 | `GeneralPrinciples.lean:470` (p.1), `GeneralPrinciples.lean:495` (p.2), `GeneralPrinciples.lean:506` (p.1), `GeneralPrinciples.lean:508` (p.3) | 逐字一致 | `S024/Part001.lean:17`, `S024/Part001.lean:18`, `S024/Part001.lean:19` | `art10_regional_flag_and_emblem_requirements` |
| `cn_02_024` 第 11 条 | `GeneralPrinciples.lean:537` (p.2), `GeneralPrinciples.lean:546` (p.1) | 逐字一致 | `S024/Part001.lean:21`, `S024/Part001.lean:20` | `art11_conflict_invalidates_any_local_norm`, `art11_supremacy_iff` |
| `cn_02_024` 第 12 条 | `CentralSarRelations.lean:43` (p.1) | 逐字一致 | `S024/Part001.lean:22` | `art12_status_conjunction` |
| `cn_02_024` 第 13 条 | `CentralSarRelations.lean:73` (p.1), `CentralSarRelations.lean:79` (p.2), `CentralSarRelations.lean:81` (p.3) | 逐字一致 | `S024/Part001.lean:23`, `S024/Part001.lean:24`, `S024/Part001.lean:25` | `art13_diplomatic_vs_external_split` |
| `cn_02_024` 第 14 条 | `CentralSarRelations.lean:126` (p.1), `CentralSarRelations.lean:132` (p.2) | 逐字一致 | `S024/Part001.lean:26`, `S024/Part001.lean:27` | `art14_defense_and_public_order_separation` |
| `cn_02_024` 第 15 条 | `CentralSarRelations.lean:190` (p.1) | 逐字一致 | `S024/Part001.lean:28` | `art15_requires_central_govt_decision` |
| `cn_02_024` 第 16 条 | `CentralSarRelations.lean:239` (p.1) | 逐字一致 | `S024/Part001.lean:29` | `art16_admin_power_iff` |
| `cn_02_024` 第 17 条 | `CentralSarRelations.lean:285` (p.3), `CentralSarRelations.lean:303` (p.1), `CentralSarRelations.lean:304` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:32`, `S024/Part001.lean:30`, `S024/Part001.lean:31` | `art17_direct_amendment_forbidden_and_non_retroactive_default`, `art17_filing_never_blocks_entry_into_force`, `art17_full_outcome_universal` |
| `cn_02_024` 第 18 条 | `CentralSarRelations.lean:346` (p.1), `CentralSarRelations.lean:352` (p.2), `CentralSarRelations.lean:354` (p.3), `CentralSarRelations.lean:356` (p.4) | 逐字一致 / 分句/标点归一 | `S024/Part001.lean:33`, `S024/Part001.lean:34`, `S024/Part001.lean:35`, `S024/Part001.lean:36` | `art18_annex_addition_requires_dual_consultation_and_non_autonomy`, `art18_full_tuple_universal`, `art18_non_annex_non_emergency_national_law_inapplicable` |
| `cn_02_024` 第 19 条 | `CentralSarRelations.lean:461` (p.3), `CentralSarRelations.lean:478` (p.1), `CentralSarRelations.lean:479` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:39`, `S024/Part001.lean:37`, `S024/Part001.lean:38` | `art19_act_of_state_bars_jurisdiction_and_cert_requires_central_certificate`, `art19_full_outcome_universal` |
| `cn_02_024` 第 20 条 | `CentralSarRelations.lean:526` (p.1) | 逐字一致 | `S024/Part001.lean:40` | `art20_grant_valid_iff` |
| `cn_02_024` 第 21 条 | `CentralSarRelations.lean:574` (p.2), `CentralSarRelations.lean:582` (p.1) | 逐字一致 | `S024/Part001.lean:42`, `S024/Part001.lean:41` | `art21_election_requirements_iff`, `art21_non_chinese_citizen_ineligible` |
| `cn_02_024` 第 22 条 | `CentralSarRelations.lean:627` (p.2), `CentralSarRelations.lean:641` (p.1), `CentralSarRelations.lean:643` (p.3), `CentralSarRelations.lean:645` (p.4), `CentralSarRelations.lean:647` (p.5) | 逐字一致 | `S024/Part001.lean:44`, `S024/Part001.lean:43`, `S024/Part001.lean:45`, `S024/Part001.lean:46`, `S024/Part001.lean:47` | `art22_full_outcome_universal`, `art22_interference_is_non_compliant`, `art22_office_requires_dual_consent_and_macao_law` |
| `cn_02_024` 第 23 条 | `CentralSarRelations.lean:698` (p.1) | 逐字一致 | `S024/Part001.lean:48` | `art23_complete_iff` |
| `cn_02_024` 第 24 条 | `FundamentalRights.lean:40` (p.2), `FundamentalRights.lean:48` (p.1), `FundamentalRights.lean:50` (p.3), `FundamentalRights.lean:52` (p.4) | 引导句/结构化字段 / 逐字一致 | `S024/Part001.lean:50`, `S024/Part001.lean:49`, `S024/Part001.lean:51`, `S024/Part001.lean:52` | `art24_item6_limited_to_item5_parents_boundary`, `art24_permanent_resident_universal`, `art24_seven_year_and_eighteen_age_boundaries` |
| `cn_02_024` 第 25 条 | `FundamentalRights.lean:187` (p.1) | 逐字一致 | `S024/Part001.lean:53` | `art25_discrimination_on_any_ground_violates` |
| `cn_02_024` 第 26 条 | `FundamentalRights.lean:244` (p.1) | 逐字一致 | `S024/Part001.lean:54` | `art26_requires_permanent_resident` |
| `cn_02_024` 第 27 条 | `FundamentalRights.lean:277` (p.1) | 逐字一致 | `S024/Part001.lean:55` | `art27_resident_enjoys_all_nine_freedoms` |
| `cn_02_024` 第 28 条 | `FundamentalRights.lean:330` (p.2), `FundamentalRights.lean:344` (p.1), `FundamentalRights.lean:345` (p.3), `FundamentalRights.lean:346` (p.4) | 逐字一致 | `S024/Part001.lean:57`, `S024/Part001.lean:56`, `S024/Part001.lean:58`, `S024/Part001.lean:59` | `art28_full_outcome_universal`, `art28_unlawful_restraint_triggers_habeas_corpus_and_violates` |
| `cn_02_024` 第 29 条 | `FundamentalRights.lean:387` (p.1), `FundamentalRights.lean:395` (p.2) | 逐字一致 | `S024/Part001.lean:60`, `S024/Part001.lean:61` | `art29_full_outcome_universal`, `art29_no_retroactive_punishment_and_presumption_of_innocence` |
| `cn_02_024` 第 30 条 | `FundamentalRights.lean:423` (p.1), `FundamentalRights.lean:429` (p.2) | 逐字一致 | `S024/Part001.lean:62`, `S024/Part001.lean:63` | `art30_insult_or_privacy_infringement_violates` |
| `cn_02_024` 第 31 条 | `FundamentalRights.lean:454` (p.1) | 逐字一致 | `S024/Part001.lean:64` | `art31_arbitrary_home_search_prohibited` |
| `cn_02_024` 第 32 条 | `FundamentalRights.lean:484` (p.1) | 逐字一致 | `S024/Part001.lean:65` | `art32_inspection_requires_purpose_authority_and_law` |
| `cn_02_024` 第 33 条 | `FundamentalRights.lean:518` (p.1) | 逐字一致 | `S024/Part001.lean:66` | `art33_valid_doc_unrestrained_leaves_freely` |
| `cn_02_024` 第 34 条 | `FundamentalRights.lean:542` (p.2), `FundamentalRights.lean:548` (p.1) | 逐字一致 | `S024/Part001.lean:68`, `S024/Part001.lean:67` | `art34_protects_all_four_belief_activities` |
| `cn_02_024` 第 35 条 | `FundamentalRights.lean:580` (p.1) | 逐字一致 | `S024/Part001.lean:69` | `art35_occupation_freedom_iff` |
| `cn_02_024` 第 36 条 | `FundamentalRights.lean:604` (p.1), `FundamentalRights.lean:610` (p.2) | 逐字一致 | `S024/Part001.lean:70`, `S024/Part001.lean:71` | `art36_administrative_litigation_right_guaranteed` |
| `cn_02_024` 第 37 条 | `FundamentalRights.lean:646` (p.1) | 逐字一致 | `S024/Part001.lean:72` | `art37_all_cultural_activities_protected` |
| `cn_02_024` 第 38 条 | `FundamentalRights.lean:684` (p.1), `FundamentalRights.lean:690` (p.2), `FundamentalRights.lean:691` (p.3) | 逐字一致 | `S024/Part001.lean:73`, `S024/Part001.lean:74`, `S024/Part001.lean:75` | `art38_all_five_categories_protected` |
| `cn_02_024` 第 39 条 | `FundamentalRights.lean:727` (p.1) | 分句/标点归一 | `S024/Part001.lean:76` | `art39_welfare_and_retirement_distinct` |
| `cn_02_024` 第 40 条 | `FundamentalRights.lean:759` (p.1), `FundamentalRights.lean:781` (p.2) | 逐字一致 | `S024/Part001.lean:77`, `S024/Part001.lean:78` | `art40_covenant_conflict_blocks_even_statutory_restriction`, `art40_restriction_double_gate_iff` |
| `cn_02_024` 第 41 条 | `FundamentalRights.lean:812` (p.1) | 逐字一致 | `S024/Part001.lean:79` | `art41_other_rights_iff` |
| `cn_02_024` 第 42 条 | `FundamentalRights.lean:837` (p.1) | 逐字一致 | `S024/Part001.lean:80` | `art42_portuguese_descent_requires_both` |
| `cn_02_024` 第 43 条 | `FundamentalRights.lean:863` (p.1) | 逐字一致 | `S024/Part001.lean:81` | `art43_non_resident_in_macao_enjoys_chapter3_rights` |
| `cn_02_024` 第 44 条 | `FundamentalRights.lean:897` (p.1) | 逐字一致 | `S024/Part001.lean:82` | `art44_both_residents_and_others_bound_to_obey` |
| `cn_02_024` 第 45 条 | `ChiefExecutiveAndExecutive.lean:37` (p.2), `ChiefExecutiveAndExecutive.lean:43` (p.1) | 逐字一致 | `S024/Part001.lean:84`, `S024/Part001.lean:83` | `art45_dual_accountability_iff` |
| `cn_02_024` 第 46 条 | `ChiefExecutiveAndExecutive.lean:75` (p.1) | 逐字一致 | `S024/Part001.lean:85` | `art46_exact_age_and_residence_boundaries` |
| `cn_02_024` 第 47 条 | `ChiefExecutiveAndExecutive.lean:118` (p.1), `ChiefExecutiveAndExecutive.lean:124` (p.2) | 逐字一致 | `S024/Part001.lean:86`, `S024/Part001.lean:87` | `art47_requires_both_local_selection_and_central_appointment` |
| `cn_02_024` 第 48 条 | `ChiefExecutiveAndExecutive.lean:170` (p.1) | 逐字一致 | `S024/Part001.lean:88` | `art48_five_year_calendar_and_two_term_cap`, `art48_term_and_reelection_universal` |
| `cn_02_024` 第 49 条 | `ChiefExecutiveAndExecutive.lean:200` (p.1) | 分句/标点归一 | `S024/Part001.lean:89` | `art49_conduct_compliant_iff` |
| `cn_02_024` 第 50 条 | `ChiefExecutiveAndExecutive.lean:251` (p.1) | 引导句+镜像分项 | `S024/Part001.lean:90` | `art50_testimony_decision_requires_security_or_public_interest` |
| `cn_02_024` 第 51 条 | `ChiefExecutiveAndExecutive.lean:355` (p.1), `ChiefExecutiveAndExecutive.lean:444` (p.1), `ChiefExecutiveAndExecutive.lean:750` (p.1) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:92` | `art51_day_counting_candidates_disagree_at_boundary`, `art51_day_counting_exact_disagreement_domain`, `art51_full_outcome_universal`, `art51_ninety_day_and_two_thirds_boundaries` |
| `cn_02_024` 第 52 条 | `ChiefExecutiveAndExecutive.lean:511` (p.1), `ChiefExecutiveAndExecutive.lean:517` (p.2), `ChiefExecutiveAndExecutive.lean:519` (p.3) | 引导句+镜像分项 / 逐字一致 | `S024/Part001.lean:93`, `S024/Part001.lean:94`, `S024/Part001.lean:95` | `art51_art52_exhausted_dissolution_quota_forces_signing`, `art52_once_per_term_cap_blocks_second_dissolution` |
| `cn_02_024` 第 53 条 | `ChiefExecutiveAndExecutive.lean:618` (p.1) | 逐字一致 | `S024/Part001.lean:96` | `art53_exceeding_previous_year_standard_disallowed` |
| `cn_02_024` 第 54 条 | `ChiefExecutiveAndExecutive.lean:664` (p.1), `ChiefExecutiveAndExecutive.lean:741` (p.1) | 引导句+镜像分项 / 引导句/结构化字段 | `S024/Part001.lean:97` | `art54_any_ground_triggers_mandatory_resignation`, `art54_two_thirds_candidates_disagree_at_33_seats_22_votes`, `art54_two_thirds_exact_disagreement_domain` |
| `cn_02_024` 第 56 条 | `ChiefExecutiveAndExecutive.lean:825` (p.1) | 逐字一致 | `S024/Part001.lean:100` | `art56_exec_council_assists_only` |
| `cn_02_024` 第 57 条 | `ChiefExecutiveAndExecutive.lean:846` (p.1), `ChiefExecutiveAndExecutive.lean:852` (p.2), `ChiefExecutiveAndExecutive.lean:854` (p.3) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:101`, `S024/Part001.lean:102`, `S024/Part001.lean:103` | `art57_size_seven_to_eleven_exact_bounds` |
| `cn_02_024` 第 58 条 | `ChiefExecutiveAndExecutive.lean:928` (p.1), `ChiefExecutiveAndExecutive.lean:935` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:104`, `S024/Part001.lean:105` | `art58_consultation_exemptions_and_rejection_record_duty` |
| `cn_02_024` 第 59 条 | `ChiefExecutiveAndExecutive.lean:1013` (p.1) | 分句/标点归一 | `S024/Part001.lean:106` | `art59_cac_independence_and_accountability` |
| `cn_02_024` 第 60 条 | `ChiefExecutiveAndExecutive.lean:1034` (p.1) | 分句/标点归一 | `S024/Part001.lean:107` | `art60_audit_independence_and_accountability` |
| `cn_02_024` 第 61 条 | `ChiefExecutiveAndExecutive.lean:1056` (p.1) | 逐字一致 | `S024/Part001.lean:108` | `art61_government_status_iff` |
| `cn_02_024` 第 62 条 | `ChiefExecutiveAndExecutive.lean:1078` (p.1) | 分句/标点归一 | `S024/Part001.lean:109` | `art62_four_tier_strict_order` |
| `cn_02_024` 第 63 条 | `ChiefExecutiveAndExecutive.lean:1121` (p.1), `ChiefExecutiveAndExecutive.lean:1133` (p.2) | 逐字一致 | `S024/Part001.lean:110`, `S024/Part001.lean:111` | `art63_fifteen_year_exact_boundary` |
| `cn_02_024` 第 64 条 | `ChiefExecutiveAndExecutive.lean:1166` (p.1) | 引导句+镜像分项 | `S024/Part001.lean:112` | `art64_external_affairs_requires_central_authorization` |
| `cn_02_024` 第 65 条 | `ChiefExecutiveAndExecutive.lean:1210` (p.1) | 逐字一致 | `S024/Part001.lean:113` | `art65_accountability_conjunction` |
| `cn_02_024` 第 66 条 | `ChiefExecutiveAndExecutive.lean:1238` (p.1) | 逐字一致 | `S024/Part001.lean:114` | `art66_advisory_body_iff` |
| `cn_02_024` 第 67 条 | `Legislature.lean:37` (p.1) | 逐字一致 | `S024/Part001.lean:115` | `art67_legislature_status_iff` |
| `cn_02_024` 第 68 条 | `Legislature.lean:62` (p.1), `Legislature.lean:72` (p.2), `Legislature.lean:73` (p.3), `Legislature.lean:74` (p.4) | 逐字一致 | `S024/Part001.lean:116`, `S024/Part001.lean:117`, `S024/Part001.lean:118`, `S024/Part001.lean:119` | `art68_majority_elected_exact_half_fails` |
| `cn_02_024` 第 69 条 | `Legislature.lean:105` (p.1) | 逐字一致 | `S024/Part001.lean:120` | `art69_first_term_excluded_and_four_year_calendar` |
| `cn_02_024` 第 70 条 | `Legislature.lean:136` (p.1) | 逐字一致 | `S024/Part001.lean:121` | `art70_ninety_day_boundary` |
| `cn_02_024` 第 71 条 | `Legislature.lean:179` (p.1) | 引导句+镜像分项 | `S024/Part001.lean:122` | `art71_impeachment_exact_one_third_and_two_thirds_thresholds_on_33_seats` |
| `cn_02_024` 第 72 条 | `Legislature.lean:284` (p.2), `Legislature.lean:295` (p.1) | 逐字一致 | `S024/Part001.lean:124`, `S024/Part001.lean:123` | `art72_fifteen_year_residence_boundary` |
| `cn_02_024` 第 73 条 | `Legislature.lean:326` (p.1), `Legislature.lean:335` (p.2) | 逐字一致 | `S024/Part001.lean:125`, `S024/Part001.lean:126` | `art73_vacancy_requires_new_election` |
| `cn_02_024` 第 74 条 | `Legislature.lean:361` (p.1) | 核心句+镜像全款 | `S024/Part001.lean:127` | `art74_ce_priority_request_binds_agenda` |
| `cn_02_024` 第 75 条 | `Legislature.lean:417` (p.1) | 分句/标点归一 | `S024/Part001.lean:128` | `art50_art75_fiscal_motion_initiative_tension`, `art75_three_tier_initiative_boundaries` |
| `cn_02_024` 第 76 条 | `Legislature.lean:465` (p.1) | 逐字一致 | `S024/Part001.lean:129` | `art76_question_right_iff` |
| `cn_02_024` 第 77 条 | `Legislature.lean:504` (p.1), `Legislature.lean:521` (p.2) | 分句/标点归一 / 逐字一致 | `S024/Part001.lean:130`, `S024/Part001.lean:131` | `art77_even_size_bare_quorum_cannot_pass_vs_odd_can`, `art77_full_outcome_universal` |
| `cn_02_024` 第 78 条 | `Legislature.lean:573` (p.1) | 逐字一致 | `S024/Part001.lean:132` | `art78_requires_pass_sign_and_promulgate` |
| `cn_02_024` 第 79 条 | `Legislature.lean:600` (p.1) | 逐字一致 | `S024/Part001.lean:133` | `art79_immunity_limited_to_la_meetings` |
| `cn_02_024` 第 80 条 | `Legislature.lean:622` (p.1) | 逐字一致 | `S024/Part001.lean:134` | `art80_flagrante_exception_and_consent_rule` |
| `cn_02_024` 第 81 条 | `Legislature.lean:651` (p.1) | 分句/标点归一 | `S024/Part001.lean:135` | `art81_exact_absence_and_imprisonment_thresholds` |
| `cn_02_024` 第 82 条 | `JudiciaryAndPublicService.lean:33` (p.1) | 逐字一致 | `S024/Part002.lean:8` | `art82_court_power_iff` |
| `cn_02_024` 第 83 条 | `JudiciaryAndPublicService.lean:53` (p.1) | 逐字一致 | `S024/Part002.lean:9` | `art83_interference_violates_independence` |
| `cn_02_024` 第 84 条 | `JudiciaryAndPublicService.lean:76` (p.1), `JudiciaryAndPublicService.lean:82` (p.2), `JudiciaryAndPublicService.lean:83` (p.3) | 逐字一致 | `S024/Part002.lean:10`, `S024/Part002.lean:11`, `S024/Part002.lean:12` | `art84_only_cfa_has_final_adjudication` |
| `cn_02_024` 第 85 条 | `JudiciaryAndPublicService.lean:113` (p.2), `JudiciaryAndPublicService.lean:119` (p.1) | 逐字一致 | `S024/Part002.lean:14`, `S024/Part002.lean:13` | `art85_criminal_instruction_tribunal_mandatory` |
| `cn_02_024` 第 86 条 | `JudiciaryAndPublicService.lean:140` (p.1) | 分句/标点归一 | `S024/Part002.lean:15` | `art86_admin_and_tax_appeals_go_to_intermediate_court` |
| `cn_02_024` 第 87 条 | `JudiciaryAndPublicService.lean:196` (p.2), `JudiciaryAndPublicService.lean:223` (p.1), `JudiciaryAndPublicService.lean:225` (p.3), `JudiciaryAndPublicService.lean:227` (p.4) | 逐字一致 / 分句/标点归一 | `S024/Part002.lean:17`, `S024/Part002.lean:16`, `S024/Part002.lean:18`, `S024/Part002.lean:19` | `art87_full_outcome_universal`, `art87_tribunal_three_judge_min_and_cfa_asymmetry` |
| `cn_02_024` 第 88 条 | `JudiciaryAndPublicService.lean:298` (p.2), `JudiciaryAndPublicService.lean:308` (p.1), `JudiciaryAndPublicService.lean:309` (p.3) | 逐字一致 | `S024/Part002.lean:21`, `S024/Part002.lean:20`, `S024/Part002.lean:22` | `art88_cfa_president_requires_chinese_pr_and_npcsc_filing` |
| `cn_02_024` 第 89 条 | `JudiciaryAndPublicService.lean:343` (p.1), `JudiciaryAndPublicService.lean:354` (p.2), `JudiciaryAndPublicService.lean:355` (p.3) | 逐字一致 | `S024/Part002.lean:23`, `S024/Part002.lean:24`, `S024/Part002.lean:25` | `art89_full_outcome_universal`, `art89_only_art19p3_exception_and_strict_incompatibility` |
| `cn_02_024` 第 90 条 | `JudiciaryAndPublicService.lean:391` (p.2), `JudiciaryAndPublicService.lean:401` (p.1), `JudiciaryAndPublicService.lean:402` (p.3), `JudiciaryAndPublicService.lean:403` (p.4) | 逐字一致 | `S024/Part002.lean:27`, `S024/Part002.lean:26`, `S024/Part002.lean:28`, `S024/Part002.lean:29` | `art90_procurator_general_vs_prosecutor_channels` |
| `cn_02_024` 第 91 条 | `JudiciaryAndPublicService.lean:432` (p.1) | 逐字一致 | `S024/Part002.lean:30` | `art91_auxiliary_system_retained` |
| `cn_02_024` 第 92 条 | `JudiciaryAndPublicService.lean:453` (p.1) | 逐字一致 | `S024/Part002.lean:31` | `art92_lawyer_regime_iff` |
| `cn_02_024` 第 93 条 | `JudiciaryAndPublicService.lean:480` (p.1) | 逐字一致 | `S024/Part002.lean:32` | `art93_interregional_assistance_iff` |
| `cn_02_024` 第 94 条 | `JudiciaryAndPublicService.lean:507` (p.1) | 逐字一致 | `S024/Part002.lean:33` | `art94_requires_central_assistance_and_authorization` |
| `cn_02_024` 第 95 条 | `JudiciaryAndPublicService.lean:544` (p.1) | 分句/标点归一 | `S024/Part002.lean:34` | `art95_political_municipal_organ_prohibited` |
| `cn_02_024` 第 96 条 | `JudiciaryAndPublicService.lean:588` (p.1) | 逐字一致 | `S024/Part002.lean:35` | `art96_municipal_law_reservation_iff` |
| `cn_02_024` 第 97 条 | `JudiciaryAndPublicService.lean:614` (p.1) | 逐字一致 | `S024/Part002.lean:36` | `art97_non_pr_allowed_only_under_four_exceptions` |
| `cn_02_024` 第 98 条 | `JudiciaryAndPublicService.lean:655` (p.1), `JudiciaryAndPublicService.lean:668` (p.2) | 逐字一致 | `S024/Part002.lean:37`, `S024/Part002.lean:38` | `art98_pay_or_pension_cut_by_one_fen_violates` |
| `cn_02_024` 第 99 条 | `JudiciaryAndPublicService.lean:707` (p.1), `JudiciaryAndPublicService.lean:716` (p.2), `JudiciaryAndPublicService.lean:718` (p.3) | 逐字一致 | `S024/Part002.lean:39`, `S024/Part002.lean:40`, `S024/Part002.lean:41` | `art99_non_individual_capacity_barred` |
| `cn_02_024` 第 100 条 | `JudiciaryAndPublicService.lean:748` (p.1) | 逐字一致 | `S024/Part002.lean:42` | `art100_merit_conjunction` |
| `cn_02_024` 第 101 条 | `JudiciaryAndPublicService.lean:785` (p.1) | 逐字一致 | `S024/Part002.lean:43` | `art101_all_six_office_groups_require_sar_oath` |
| `cn_02_024` 第 102 条 | `JudiciaryAndPublicService.lean:792` (p.1), `JudiciaryAndPublicService.lean:818` (p.1) | 逐字一致 | `S024/Part002.lean:44` | `art101_art102_two_tier_oath_stratification` |
| `cn_02_024` 第 103 条 | `Economy.lean:35` (p.1), `Economy.lean:41` (p.2), `Economy.lean:43` (p.3) | 逐字一致 | `S024/Part002.lean:45`, `S024/Part002.lean:46`, `S024/Part002.lean:47` | `art103_underpayment_by_one_fen_violates` |
| `cn_02_024` 第 104 条 | `Economy.lean:118` (p.2), `Economy.lean:128` (p.1), `Economy.lean:129` (p.3) | 逐字一致 | `S024/Part002.lean:49`, `S024/Part002.lean:48`, `S024/Part002.lean:50` | `art104_any_remittance_or_central_tax_violates` |
| `cn_02_024` 第 105 条 | `Economy.lean:156` (p.1) | 逐字一致 | `S024/Part002.lean:51` | `art105_budget_principles_conjunction` |
| `cn_02_024` 第 106 条 | `Economy.lean:189` (p.2), `Economy.lean:197` (p.1) | 逐字一致 | `S024/Part002.lean:53`, `S024/Part002.lean:52` | `art106_franchise_tax_separate_law_branch` |
| `cn_02_024` 第 107 条 | `Economy.lean:221` (p.2), `Economy.lean:230` (p.1) | 逐字一致 | `S024/Part002.lean:55`, `S024/Part002.lean:54` | `art107_monetary_conjunction` |
| `cn_02_024` 第 108 条 | `Economy.lean:258` (p.2), `Economy.lean:269` (p.1), `Economy.lean:270` (p.3) | 逐字一致 | `S024/Part002.lean:57`, `S024/Part002.lean:56`, `S024/Part002.lean:58` | `art108_hundred_percent_reserve_exact_fen_boundary` |
| `cn_02_024` 第 109 条 | `Economy.lean:314` (p.1), `Economy.lean:325` (p.2), `Economy.lean:326` (p.3) | 逐字一致 | `S024/Part002.lean:59`, `S024/Part002.lean:60`, `S024/Part002.lean:61` | `art109_fx_control_prohibited` |
| `cn_02_024` 第 110 条 | `Economy.lean:349` (p.1) | 逐字一致 | `S024/Part002.lean:62` | `art110_tariff_requires_statutory_exception` |
| `cn_02_024` 第 111 条 | `Economy.lean:373` (p.1) | 逐字一致 | `S024/Part002.lean:63` | `art111_all_three_flows_required` |
| `cn_02_024` 第 112 条 | `Economy.lean:424` (p.2), `Economy.lean:432` (p.1), `Economy.lean:433` (p.3) | 逐字一致 | `S024/Part002.lean:65`, `S024/Part002.lean:64`, `S024/Part002.lean:66` | `art112_customs_territory_iff` |
| `cn_02_024` 第 113 条 | `Economy.lean:460` (p.1) | 逐字一致 | `S024/Part002.lean:67` | `art113_origin_cert_iff` |
| `cn_02_024` 第 114 条 | `Economy.lean:483` (p.1), `Economy.lean:491` (p.2) | 逐字一致 | `S024/Part002.lean:68`, `S024/Part002.lean:69` | `art114_commerce_conjunction` |
| `cn_02_024` 第 115 条 | `Economy.lean:519` (p.2), `Economy.lean:525` (p.1) | 逐字一致 | `S024/Part002.lean:71`, `S024/Part002.lean:70` | `art115_requires_all_three_parties` |
| `cn_02_024` 第 116 条 | `Economy.lean:579` (p.3), `Economy.lean:595` (p.1), `Economy.lean:597` (p.2), `Economy.lean:599` (p.4) | 逐字一致 | `S024/Part002.lean:74`, `S024/Part002.lean:72`, `S024/Part002.lean:73`, `S024/Part002.lean:75` | `art116_foreign_warship_requires_central_special_permission`, `art116_full_outcome_universal` |
| `cn_02_024` 第 117 条 | `Economy.lean:637` (p.1) | 逐字一致 | `S024/Part002.lean:76` | `art117_aviation_requires_specific_central_authorization` |
| `cn_02_024` 第 118 条 | `Economy.lean:660` (p.1) | 逐字一致 | `S024/Part002.lean:77` | `art118_tourism_policy_iff` |
| `cn_02_024` 第 119 条 | `Economy.lean:680` (p.1) | 逐字一致 | `S024/Part002.lean:78` | `art119_env_protection_iff` |
| `cn_02_024` 第 120 条 | `Economy.lean:706` (p.1), `Economy.lean:717` (p.2) | 逐字一致 | `S024/Part002.lean:79`, `S024/Part002.lean:80` | `art120_exact_1999_12_19_cutoff_boundary` |
| `cn_02_024` 第 121 条 | `CultureAndSocialAffairs.lean:34` (p.1), `CultureAndSocialAffairs.lean:44` (p.2), `CultureAndSocialAffairs.lean:45` (p.3) | 逐字一致 | `S024/Part002.lean:81`, `S024/Part002.lean:82`, `S024/Part002.lean:83` | `art121_education_conjunction` |
| `cn_02_024` 第 122 条 | `CultureAndSocialAffairs.lean:73` (p.1), `CultureAndSocialAffairs.lean:84` (p.2) | 分句/标点归一 | `S024/Part002.lean:84`, `S024/Part002.lean:85` | `art122_school_autonomy_conjunction` |
| `cn_02_024` 第 123 条 | `CultureAndSocialAffairs.lean:115` (p.1) | 分句/标点归一 | `S024/Part002.lean:86` | `art123_healthcare_iff` |
| `cn_02_024` 第 124 条 | `CultureAndSocialAffairs.lean:136` (p.1), `CultureAndSocialAffairs.lean:144` (p.2) | 逐字一致 | `S024/Part002.lean:87`, `S024/Part002.lean:88` | `art124_scitech_conjunction` |
| `cn_02_024` 第 125 条 | `CultureAndSocialAffairs.lean:172` (p.1), `CultureAndSocialAffairs.lean:182` (p.2), `CultureAndSocialAffairs.lean:184` (p.3) | 逐字一致 | `S024/Part002.lean:89`, `S024/Part002.lean:90`, `S024/Part002.lean:91` | `art125_culture_conjunction` |
| `cn_02_024` 第 126 条 | `CultureAndSocialAffairs.lean:211` (p.1) | 逐字一致 | `S024/Part002.lean:92` | `art126_press_policy_iff` |
| `cn_02_024` 第 127 条 | `CultureAndSocialAffairs.lean:231` (p.1) | 分句/标点归一 | `S024/Part002.lean:93` | `art127_sports_iff` |
| `cn_02_024` 第 128 条 | `CultureAndSocialAffairs.lean:258` (p.1), `CultureAndSocialAffairs.lean:271` (p.2), `CultureAndSocialAffairs.lean:273` (p.3) | 逐字一致 / 分句/标点归一 | `S024/Part002.lean:94`, `S024/Part002.lean:95`, `S024/Part002.lean:96` | `art128_restricting_lawful_religious_activity_violates` |
| `cn_02_024` 第 129 条 | `CultureAndSocialAffairs.lean:320` (p.3), `CultureAndSocialAffairs.lean:340` (p.1), `CultureAndSocialAffairs.lean:342` (p.2) | 逐字一致 | `S024/Part002.lean:99`, `S024/Part002.lean:97`, `S024/Part002.lean:98` | `art129_new_profession_recognition_requires_consultation` |
| `cn_02_024` 第 130 条 | `CultureAndSocialAffairs.lean:379` (p.1) | 逐字一致 | `S024/Part002.lean:100` | `art130_welfare_policy_iff` |
| `cn_02_024` 第 131 条 | `CultureAndSocialAffairs.lean:410` (p.1) | 逐字一致 | `S024/Part002.lean:101` | `art131_service_autonomy_iff` |
| `cn_02_024` 第 132 条 | `CultureAndSocialAffairs.lean:437` (p.1) | 逐字一致 | `S024/Part002.lean:102` | `art132_all_nine_subvention_fields_covered` |
| `cn_02_024` 第 133 条 | `CultureAndSocialAffairs.lean:478` (p.1) | 核心句+镜像全款 | `S024/Part002.lean:103` | `art133_three_principles_conjunction` |
| `cn_02_024` 第 134 条 | `CultureAndSocialAffairs.lean:519` (p.1) | 核心句+镜像全款 | `S024/Part002.lean:104` | `art134_ngo_external_iff` |
| `cn_02_024` 第 135 条 | `ExternalAffairsAndInterpretation.lean:38` (p.1) | 引导句/结构化字段 | `S024/Part002.lean:105` | `art135_negotiation_iff` |
| `cn_02_024` 第 136 条 | `ExternalAffairsAndInterpretation.lean:75` (p.1) | 核心句+镜像全款 | `S024/Part002.lean:106` | `art136_requires_macao_china_name` |
| `cn_02_024` 第 137 条 | `ExternalAffairsAndInterpretation.lean:140` (p.1), `ExternalAffairsAndInterpretation.lean:156` (p.2), `ExternalAffairsAndInterpretation.lean:158` (p.3), `ExternalAffairsAndInterpretation.lean:160` (p.4) | 核心句+镜像全款 / 分句/标点归一 / 引导句/结构化字段 | `S024/Part002.lean:107`, `S024/Part002.lean:108`, `S024/Part002.lean:109`, `S024/Part002.lean:110` | `art137_state_limited_vs_non_state_orgs` |
| `cn_02_024` 第 138 条 | `ExternalAffairsAndInterpretation.lean:201` (p.1), `ExternalAffairsAndInterpretation.lean:210` (p.2) | 引导句/结构化字段 / 分句/标点归一 | `S024/Part002.lean:111`, `S024/Part002.lean:112` | `art138_prc_treaty_requires_consultation_and_decision` |
| `cn_02_024` 第 139 条 | `ExternalAffairsAndInterpretation.lean:235` (p.1), `ExternalAffairsAndInterpretation.lean:241` (p.2) | 核心句+镜像全款 / 分句/标点归一 | `S024/Part002.lean:113`, `S024/Part002.lean:114` | `art139_passport_restricted_to_chinese_pr_id_holders` |
| `cn_02_024` 第 140 条 | `ExternalAffairsAndInterpretation.lean:295` (p.1) | 分句/标点归一 | `S024/Part002.lean:115` | `art140_assistance_or_authorization_suffices` |
| `cn_02_024` 第 141 条 | `ExternalAffairsAndInterpretation.lean:321` (p.1) | 分句/标点归一 | `S024/Part002.lean:116` | `art141_overseas_mission_requires_filing` |
| `cn_02_024` 第 142 条 | `ExternalAffairsAndInterpretation.lean:350` (p.2), `ExternalAffairsAndInterpretation.lean:356` (p.1), `ExternalAffairsAndInterpretation.lean:358` (p.3), `ExternalAffairsAndInterpretation.lean:360` (p.4) | 分句/标点归一 | `S024/Part002.lean:118`, `S024/Part002.lean:117`, `S024/Part002.lean:119`, `S024/Part002.lean:120` | `art142_unrecognized_state_restricted_to_ngo` |
| `cn_02_024` 第 143 条 | `ExternalAffairsAndInterpretation.lean:450` (p.3), `ExternalAffairsAndInterpretation.lean:468` (p.1), `ExternalAffairsAndInterpretation.lean:469` (p.2), `ExternalAffairsAndInterpretation.lean:471` (p.4) | 核心句+镜像全款 / 分句/标点归一 | `S024/Part002.lean:123`, `S024/Part002.lean:121`, `S024/Part002.lean:122`, `S024/Part002.lean:124` | `art143_full_outcome_universal`, `art143_mandatory_referral_and_prior_judgment_protection` |
| `cn_02_024` 第 144 条 | `ExternalAffairsAndInterpretation.lean:544` (p.2), `ExternalAffairsAndInterpretation.lean:550` (p.1), `ExternalAffairsAndInterpretation.lean:551` (p.3), `ExternalAffairsAndInterpretation.lean:553` (p.4) | 分句/标点归一 | `S024/Part002.lean:126`, `S024/Part002.lean:125`, `S024/Part002.lean:127`, `S024/Part002.lean:128` | `art144_macao_triple_consent_and_basic_policy_red_line` |
| `cn_02_024` 第 145 条 | `ExternalAffairsAndInterpretation.lean:671` (p.3), `ExternalAffairsAndInterpretation.lean:693` (p.1), `ExternalAffairsAndInterpretation.lean:695` (p.2) | 逐字一致 / 分句/标点归一 | `S024/Part002.lean:131`, `S024/Part002.lean:129`, `S024/Part002.lean:130` | `art145_full_outcome_universal`, `art145_transition_and_1999_12_19_contract_boundary` |
