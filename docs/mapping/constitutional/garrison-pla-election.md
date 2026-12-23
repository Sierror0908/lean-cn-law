## 宪法相关法：解放军选举人大代表办法、香港与澳门驻军法及反分裂国家法全法补齐

本专题补齐四部宪法相关法剩余全部 86 条未建模条款，与仓库既有司法管辖、核心措施与差额反例模块衔接，完成四部法律合计 **110/110 条号登记**。全专题 6 个模块共含 156 处 `SourceText.mk` 引文（146 组去重条-款锚点，修正前版 155 手计口径），已经程序逐一核对仓内 `CnLawNational/N/Constitutional/S029.lean`、`S030.lean`、`S034.lean`、`S037.lean` 与固定镜像索引 `corpus/catalog/mirror_8cfb75c.json`（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）：其中 149/156 处在仓内直接闭合（124 处逐字一致 + 25 处分句/换行归一，0 处误引），余 7/156 处仓内已核引导句或核心句、分项/同款余文锚定至固定镜像（全量逐条对读台账见文末；公报与数据库在线网页逐字节核对不在离线仓内核验范围内）。下列映射逐法写明各条的实际证明范围与局部边界，不将条号登记等同于替代个案事实认定或未明文配套细则。条文级登记见 [constitutional-garrison-pla-election.json](../../../data/semantic_coverage/constitutional-garrison-pla-election.json)。

- 《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》（`cn_02_029`，1981 年通过，1996 年修订，2012 年第一次修正，2021 年 4 月 29 日第二次修正，自 2021-04-30 起施行；补齐第 1–18、20–40 条共 39 条，衔接第 19 条既有反例，合计 40/40 条号登记）：[OrgAndFranchise.lean](../../../CnLaw/Semantics/Constitutional/PlaElection/OrgAndFranchise.lean)、[NominationAndVoting.lean](../../../CnLaw/Semantics/Constitutional/PlaElection/NominationAndVoting.lean)、[SupervisionRecallAndByElection.lean](../../../CnLaw/Semantics/Constitutional/PlaElection/SupervisionRecallAndByElection.lean)。
- 《中华人民共和国香港特别行政区驻军法》（`cn_02_030`，1996 年 12 月 30 日通过，自 1997-07-01 起施行；补齐第 1–6、8–19、28–30 条共 21 条，衔接既有第 7、20–27 条，合计 30/30 条号登记）：[DutiesAndRelations.lean](../../../CnLaw/Semantics/Constitutional/HongKongGarrison/DutiesAndRelations.lean)。
- 《中华人民共和国澳门特别行政区驻军法》（`cn_02_034`，1999 年 6 月 28 日通过，自 1999-12-20 起施行；补齐第 1–19、28–30 条共 22 条，衔接既有第 20–27 条，合计 30/30 条号登记）：[DutiesAndRelations.lean](../../../CnLaw/Semantics/Constitutional/MacaoGarrison/DutiesAndRelations.lean)。
- 《反分裂国家法》（`cn_02_037`，2005 年 3 月 14 日通过并同日施行；补齐第 1–4 条共 4 条，衔接既有第 5–10 条，合计 10/10 条号登记）：[PrinciplesAndSovereignty.lean](../../../CnLaw/Semantics/Constitutional/AntiSecession/PrinciplesAndSovereignty.lean)。

### 关键条款、实际证明范围与形式化验证对照

| 法律与条款 | 核验内容、关键边界与实际证明范围 | 代表定理 |
|---|---|---|
| 《反分裂国家法》第 1–4 条 | 第 1 条枚举五项立法目的，每次调用核验其中一项目的与宪法依据合取（不证五项同时满足）；第 2 条第 1 款与第 4 条对包括台湾同胞在内的全中国人民同等确立维护主权领土完整与完成祖国统一两项职责义务；第 2 条第 2 款对“台独”分裂势力分裂国家的绝对禁止对任何名义与任何方式不变（行为是否构成由外部事实输入）；第 3 条中国内战遗留问题定性及排斥任何外国势力干涉的内部事务原则（不推导制裁后果） | `art1_basis_aligned_iff`、`art2_secession_prohibited_invariant_to_name_and_method`、`art3_foreign_interference_barred_iff`、`art2_art4_taiwan_compatriots_equal_duty` |
| 《香港特别行政区驻军法》第 1–6、8–19、28–30 条 | 第 2 条穷举陆海空单兵种归属（不判断实务是否缺一军）；第 4 条常规费用由中央人民政府负担且非肯定输入必返 `none`，与第 13 条第 2 款特区公共用途换地由特区政府负担所有费用形成对照；第 6 条战争/动乱紧急状态须叠加中央人民政府决定在港实施全国性法律；第 10 条第 2 款涉驻军政策与法案征求意见；第 12 条分立建模禁区设立（第 2 款）、非驻军准入批准（第 4 款前段）、警卫依法制止擅入或破坏危害设施权（第 4 款后段，显性以实际进入/试图进入为擅入行为域，且已准入后破坏仍可独立制止）及持续治理合规（第 1、3、5 款共同保护、特区协助维护安全与非军事权益保护，仅改变特区协助状态使治理在是/待定/否间变化而不改设立与准入）；第 14 条协助维持治安与救助灾害三级程序及全链合规；第 18 条机构与人员非对称禁令；第 30 条 1997-07-01 精确公历施行边界 | `art2_all_three_branches_covered`、`art4_vs_art13_cost_bearer_contrast`、`art6_requires_cpg_national_law_decision`、`art12_entry_permitted_iff`、`art12_zone_requires_both_delineation_and_announcement`、`art14_dispatch_authorized_iff`、`art14_full_operation_compliant_iff`、`art18_personnel_broader_than_unit_for_nonprofit_incompatible`、`art30_effective_date_boundaries` |
| 《澳门特别行政区驻军法》第 1–19、28–30 条 | 忠实保留相较香港驻军法的四项文本差异：第 2 条部队组成与员额均依澳门防务需要确定、第 10 条第 3 款征求意见涵盖草拟行政法规、第 13 条第 1 款军事用地由澳门特区政府无偿提供、第 14 条第 3 款协助任务权力限定为与执行任务相适应的相关执法人员权力；第 5 条常规费用由中央人民政府负担并全称证明非肯定必返 `none` 且永不归澳门特区政府；第 8 条执法豁免与另法权利保留；第 12 条分立建模禁区设立、准入批准、警卫制止权（显性以实际进入/试图进入为擅入行为域，避免未进入且无危害者被误判为擅入，且已准入后破坏设施仍可制止）与持续治理合规（共同保护、澳门特区政府协助维护安全与非军事权益保护，仅改变协助状态时治理经是/待定/否转换而不改设立与准入）；第 30 条 1999-12-20 精确公历施行边界 | `art2_structure_compliant_iff`、`art5_regular_expense_central_only`、`art8_exemption_boundaries`、`art10_admin_regulation_involving_garrison_requires_consultation`、`art12_guard_may_stop_iff`、`art5_vs_art13_cost_bearer_contrast`、`art14_disproportionate_power_rejected`、`art14_full_operation_compliant_iff`、`art30_effective_date_boundaries` |
| 《解放军选举人大代表办法》第 1–17 条 | 第 2 条排除乡级人大；第 3–4 条三级机构归属；第 5 条随军家属附三要件参选（不代替第 7 条选民资格）；第 7 条 18 周岁边界、九项非歧视属性不变性及精神病患者须经选举委员会确认方可不参选；第 8 条批准层级、五年任期、新委产生前后旧委继续行权判定、成员出缺及时增补合规判定及自行终止与应当免除二分；第 9 条推导出全军选举委员会委员必落于 7–17 人、其他各级必落于 4–15 人；第 15 条每选区 1–3 名代表边界；第 17 条召集主体与路径（仅核召集与路径，未证跨届起止） | `art2_township_excluded`、`art7_age_boundary_17_vs_18`、`art7_mental_illness_without_committee_confirmation_does_not_exclude`、`art8_approval_and_termination_distinct`、`art9_members_forced_positive_range`、`art15_district_seats_exact_bounds`、`art17_brigade_always_assembly_and_servicemens_committee_cannot_convene_congress` |
| 《解放军选举人大代表办法》第 18、20–31 条 | 第 18 条十人以上联名推荐门槛（9 vs 10）与基本情况不实通报义务；第 20 条直接选举初步名单“十五日以前”与正式名单“七日以前”各自接入 `.unverified` 并列候选解释并证与两输出字段严格一致、精确分歧域及日距 15→16 消除初步分歧，间接选举酝酿不少于 2 天及单名额不进入直投分支；第 21 条对任意两个三值状态证明候选人资格恒等于一般资格；第 22 条选举日停止介绍（选后返否属选前程序窗口范围假设）及选举日前直选选民要求触发组织见面义务；第 24 条无记名、秘密写票处与三值代写前提；第 25 条受托投票上限 3 人；第 27 条近亲属监票回避；第 28 条票数有效边界；第 29 条直选双过半与间选全体过半及平票否决；第 30 条含零席人数必拒绝、另行选举只选一人候选人为二人及县级 `≥ 1/3`（仅最低票数底线）vs 间选全体过半不对称；第 31 条有效并宣布判定（不以否认定程序违法） | `art18_joint_nomination_boundary_9_vs_10`、`art20_deadline_candidates_disagree_at_exact_boundary`、`art20_deadline_candidates_exact_disagreement_iff`、`art20_indirect_one_seat_never_direct_ballot`、`art21_non_deputy_eligible`、`art22_must_stop_on_election_day`、`art25_proxy_cap_3_vs_4`、`art29_direct_vs_indirect_divergence_and_tie_deadlock`、`art30_runoff_one_seat_and_threshold_asymmetry` |
| 《解放军选举人大代表办法》第 32–40 条 | 第 33 条县级罢免十人联名边界；第 34 条间选罢免须在会议期间提出；第 36 条县级罢免全体选民过半数（与第 29 条第 1 款参投选民过半数构成显性分母不对称）及双重备案；第 37 条分级书面辞职受理机关，县级常规军人大会全体过半数表决严格独立于团级以上军人代表大会能否召开（50 票否、51 票是，仅有委员会代受而无合格表决不得通过），并对设区的市及以上/全国人大代表在能否召开大会已证实、已否定及待定三种状态下均全称刻画最终接受及双重备案结果（待定分支显式合取书面、双备案与“常规票决通过 ∨（待定前提 ∧ 委员会代受 ∧ 及时通报）”，保留待核不塌缩为否）；第 38 条普通补选主体资格（原选区/原选举单位 vs 无关选区对照）、地方代表调离本行政区域资格自行终止、补选允许等额及应急委员会补选（排除县级属结合第 15–16 条的体系解释）；第 39 条军费开支；第 40 条武警部队全面适用 | `art33_petitioner_threshold_9_vs_10`、`art29_vs_art36_county_election_vs_recall_asymmetry`、`art37_emergency_bypass_excludes_county_level`、`art38_equal_candidate_and_local_transfer_rules`、`art40_pap_covered_for_county_and_above` |

### 显性揭示的跨条边界与待法学复核事项（`needs-legal-review`）

1. **《解放军选举人大代表办法》第 20 条第 1 款“选举日的十五日以前 / 七日以前”端点计日口径（多解释并列 / 待法学复核）**：`art20_deadline_candidates_disagree_at_exact_boundary` 与 `art20_deadline_candidates_exact_disagreement_iff` 将初步名单（15 日）与正式名单（7 日）分别接入含端点日（`gap ≥ 15 / 7`）与严格早于（`gap > 15 / 7`）两对 `.unverified` 候选解释，证明四项候选与对应输出字段严格一致，且在日距恰好等于 15 日 / 7 日时产生精确分歧（仅将初步日距由 15 日改为 16 日即消除初步分歧）。在取得同时解释两处“以前”的军队适用文件或有权解释前，不单方选定其一，亦不据此断言已构成已确认规范空白。
2. **《解放军选举人大代表办法》第 19 条第 2 款、第 20 条第 2 款与第 30 条第 2 款单名额差额衔接（算术线索 / 待法学复核）**：`art20_indirect_one_seat_never_direct_ballot` 的已证范围限于：按第 19 条第 2 款比例直算时，军人代表大会首轮选举仅选 1 名代表不存在自然数候选人数可落入五分之一至二分之一区间从而进入第 20 条第 2 款直接投票分支（第 30 条第 2 款“只选一人候选人应为二人”仅适用于缺额另行选举，第 38 条等额仅适用于补选）。模型未证明预选后一定无解，亦不据此断定实务无法产生代表；首轮是否存在配套取整或单席特别规定留待法学与实务复核。
3. **《解放军选举人大代表办法》第 29 条第 1 款与第 36 条第 1 款县级当选与罢免分母不对称（制度设计候选 / 待法学复核）**：`art29_vs_art36_county_election_vs_recall_asymmetry` 证明 100 名选民选区中 60 人参投、31 票满足第 29 条第 1 款当选门槛，而第 36 条第 1 款罢免须全体选民过半数（至少 51 票）。该分母差异本身经核实成立；至于立法动机系“审慎罢免门槛”抑或普通直选放宽当选门槛所生不对称，目前标为解释假说，留待立法史料核查，绝不夸大为立法漏洞。
4. **模型边界与输入类型声明**：全部需经实务查明的事实前提（含第 24 条是否采用代写、第 37–38 条是否因执行任务无法召开军人代表大会等）均以三值认识状态 `FactStatus` 建模，未知事实不塌缩为否定；其余 `Bool`、枚举、`Nat` 与 `Ymd` 参数限定为已知结构性场景与算术边界选择（如选举层级、直选/间选模式、全军/其他委员会层级、末位是否同票、票数及公历日期）。模型不替代个案事实认定、军事指挥决定或配套实施细则审查。

### 四法全量引文程序化对读台账（86 条新增 + 跨条引证 / 156 处 `SourceText.mk`）

以下台账由程序遍历本 PR 全部新增 `.lean` 模块中的法源引文构造项生成（口径可复现：按源码非注释区法源引文出现次数计，共 **156 处**已登记成文法引文，对应 **146 组**去重条款项锚点与本 PR 全部 **86 条**新登记条款），并与仓库既有 `CnLawNational/N/` 逐款规范文本、`reports/national_300_skeleton_index.json` 及 `corpus/catalog/mirror_8cfb75c.json` 固定镜像哈希（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）逐一比对：**仓内既有基线范围内零字符实质偏差（0 处误引）**。

#### 1. 仓内基线与固定镜像哈希锚点

| 法律编号 | 法律名称 | 仓内规范文本路径 | 骨架索引锚点 | 固定镜像目录锚点与全文 SHA-256（`8cfb75cfc5`） |
|---|---|---|---|---|
| `cn_02_037` | 反分裂国家法 | `CnLawNational/N/Constitutional/S037.lean` | `reports/national_300_skeleton_index.json:670` | `corpus/catalog/mirror_8cfb75c.json:2242` · `2cf2c3bfae2435ca4451a75d8af63cf2970a95a374c178cccaf7100bcc6d4705` |
| `cn_02_030` | 香港特别行政区驻军法 | `CnLawNational/N/Constitutional/S030.lean` | `reports/national_300_skeleton_index.json:558` | `corpus/catalog/mirror_8cfb75c.json:4138` · `d4a0f515ffa611a43382383149ba11a79c4e50312d7a5bc0d071b63d36cc8e2f` |
| `cn_02_034` | 澳门特别行政区驻军法 | `CnLawNational/N/Constitutional/S034.lean` | `reports/national_300_skeleton_index.json:622` | `corpus/catalog/mirror_8cfb75c.json:3378` · `528c58fd9a5bb99b5dec240ba27a01da630eecc4fee14fa823c783025048e8d2` |
| `cn_02_029` | 解放军选举人大代表办法 | `CnLawNational/N/Constitutional/S029.lean` | `reports/national_300_skeleton_index.json:542` | `corpus/catalog/mirror_8cfb75c.json:1666` · `e63bf6ae83290796f3ab9b1d175e7b8ba3c1d971b8bc958097b271e9d6b4b0d2` |

#### 2. 分类统计汇总（按核验层级）

| 核验分级 | 处数 | 占比（已登记引文） | 口径说明 |
|---|---:|---:|---|
| 仓内逐字一致（`in-repo verbatim exact`） | 124 | 79.5% | 引文与仓内 `CnLawNational/N/` 对应款引文字符串逐字一致（含完整条款或精确子句摘录） |
| 仓内标点/分句归一一致（`in-repo punctuation/split normalized`） | 25 | 16.0% | 仓内 `CnLawNational/N/` 将同款拆为多条规范或省略末句号/换行，合并后全部汉字与数字零偏差 |
| 仓内引导句 + 固定镜像分项全文（`skeleton lead + pinned mirror`） | 3 | 1.9% | 仓内 `CnLawNational/N/` 精确收载该款引导句（以冒号结尾），分项全文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`（无仓内第二副本） |
| 仓内核心句 + 固定镜像全款全文（`skeleton partial + pinned mirror`） | 4 | 2.6% | 仓内 `CnLawNational/N/` 精确收载该款核心规范句，同款其余句子锚定至固定镜像 `lexifina/china-law@8cfb75cfc5` |
| **已登记成文法引文小计** | **156** | **100.0%** | **仓内直接验证闭合 149/156 处，固定镜像补全 7/156 处，仓内基线实质误引 0 处** |

按模块可复现计数：`AntiSecession/PrinciplesAndSovereignty.lean`（7）、`HongKongGarrison/DutiesAndRelations.lean`（32）、`MacaoGarrison/DutiesAndRelations.lean`（34）、`PlaElection/OrgAndFranchise.lean`（36）、`PlaElection/NominationAndVoting.lean`（26）、`PlaElection/SupervisionRecallAndByElection.lean`（21）；合计 156 处（已登记 156 处）。

- **统计口径纠偏与核验边界**：经程序逐行重算，6 个新增模块实含 `156` 处 `SourceText.mk` 引文（分模块为反分裂 `7`、香港驻军 `32`、澳门驻军 `34`、解放军选举组织 `36`、投票 `26`、监督 `21`，共 `146` 组去重 `(law_id, 条号, 款号)`；前版手计误写作 `155` 系漏计 `SupervisionRecallAndByElection.lean` 中第 37 条第 1 款在 `:265` 与 `:324` 两次出现，现统一更正为 `156`）。其中 `149/156` 处已在仓内 `CnLawNational/N/Constitutional/S029/S030/S034/S037.lean` 直接闭合（124 处逐字一致 + 25 处分句/换行归一，0 处误引），余 `7/156` 处仓内已核引导句或核心句、分项/同款余文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`。全国人大常委会公报／国家法律法规数据库在线网页逐字节同一性及 `corpus/` 逐条入库门禁留待后续专票推进。

#### 3. 固定镜像补全项及外部配套引文明细

| 模块与行号 | 法律与条款项 | 核验分级 | 仓内部分锚点 | 固定镜像锚点与说明 |
|---|---|---|---|---|
| `AntiSecession/PrinciplesAndSovereignty.lean:108` | `cn_02_037` 第 2 条第 1 款/项 | 核心句+镜像全款 | `S037.lean:16` | `mirror_8cfb75c.json:2242`（`2cf2c3bfae24...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `AntiSecession/PrinciplesAndSovereignty.lean:163` | `cn_02_037` 第 2 条第 2 款/项 | 核心句+镜像全款 | `S037.lean:17` | `mirror_8cfb75c.json:2242`（`2cf2c3bfae24...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `HongKongGarrison/DutiesAndRelations.lean:191` | `cn_02_030` 第 5 条第 1 款/项 | 引导句+镜像分项 | `S030.lean:20` | `mirror_8cfb75c.json:4138`（`d4a0f515ffa6...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `HongKongGarrison/DutiesAndRelations.lean:741` | `cn_02_030` 第 16 条第 1 款/项 | 核心句+镜像全款 | `S030.lean:41` | `mirror_8cfb75c.json:4138`（`d4a0f515ffa6...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `MacaoGarrison/DutiesAndRelations.lean:205` | `cn_02_034` 第 6 条第 1 款/项 | 引导句+镜像分项 | `S034.lean:22` | `mirror_8cfb75c.json:3378`（`528c58fd9a5b...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `MacaoGarrison/DutiesAndRelations.lean:746` | `cn_02_034` 第 16 条第 1 款/项 | 引导句+镜像分项 | `S034.lean:43` | `mirror_8cfb75c.json:3378`（`528c58fd9a5b...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `PlaElection/SupervisionRecallAndByElection.lean:40` | `cn_02_029` 第 32 条第 1 款/项 | 核心句+镜像全款 | `S029.lean:70` | `mirror_8cfb75c.json:1666`（`e63bf6ae8329...`），仓内已核引导句或核心句、余文锚定固定镜像 |

#### 4. 逐条引文对读总表（覆盖全部新登记条款及跨条引证）

| 法律与条号 | 源码引文位置与款项 | 核验分级 | 仓内规范锚点（`CnLawNational/N`） | 登记定理 / 说明 |
|---|---|---|---|---|
| `cn_02_037` 第 1 条 | `AntiSecession/PrinciplesAndSovereignty.lean:39` (p.1) | 逐字一致 | `S037.lean:15` | `art1_basis_aligned_iff` |
| `cn_02_037` 第 2 条 | `AntiSecession/PrinciplesAndSovereignty.lean:108` (p.1), `AntiSecession/PrinciplesAndSovereignty.lean:163` (p.2) | 核心句+镜像全款 | `S037.lean:16`, `S037.lean:17` | `art2_secession_prohibited_invariant_to_name_and_method`, `art2_secession_prohibited_iff` |
| `cn_02_037` 第 3 条 | `AntiSecession/PrinciplesAndSovereignty.lean:219` (p.1), `AntiSecession/PrinciplesAndSovereignty.lean:226` (p.2), `AntiSecession/PrinciplesAndSovereignty.lean:248` (p.2) | 逐字一致 | `S037.lean:18`, `S037.lean:19` | `art3_foreign_interference_barred_iff` |
| `cn_02_037` 第 4 条 | `AntiSecession/PrinciplesAndSovereignty.lean:121` (p.1) | 逐字一致 | `S037.lean:20` | `art2_art4_taiwan_compatriots_equal_duty` |
| `cn_02_030` 第 1 条 | `HongKongGarrison/DutiesAndRelations.lean:40` (p.1) | 逐字一致 | `S030.lean:15` | `art1_purpose_satisfied_iff` |
| `cn_02_030` 第 2 条 | `HongKongGarrison/DutiesAndRelations.lean:85` (p.1) | 逐字一致 | `S030.lean:16` | `art2_all_three_branches_covered` |
| `cn_02_030` 第 3 条 | `HongKongGarrison/DutiesAndRelations.lean:119` (p.1), `HongKongGarrison/DutiesAndRelations.lean:126` (p.2) | 逐字一致 | `S030.lean:17`, `S030.lean:18` | `art3_command_compliant_iff` |
| `cn_02_030` 第 4 条 | `HongKongGarrison/DutiesAndRelations.lean:148` (p.1) | 逐字一致 | `S030.lean:19` | `art4_regular_expense_central_only` |
| `cn_02_030` 第 5 条 | `HongKongGarrison/DutiesAndRelations.lean:191` (p.1) | 引导句+镜像分项 | `S030.lean:20` | `art5_defense_duties_complete` |
| `cn_02_030` 第 6 条 | `HongKongGarrison/DutiesAndRelations.lean:239` (p.1) | 逐字一致 | `S030.lean:21` | `art6_war_branch_sufficient_with_cpg_order`, `art6_requires_cpg_national_law_decision` |
| `cn_02_030` 第 8 条 | `HongKongGarrison/DutiesAndRelations.lean:286` (p.1) | 逐字一致 | `S030.lean:24` | `art8_stop_obstruction_iff` |
| `cn_02_030` 第 9 条 | `HongKongGarrison/DutiesAndRelations.lean:308` (p.1) | 逐字一致 | `S030.lean:25` | `art9_local_affair_without_art14_prohibited` |
| `cn_02_030` 第 10 条 | `HongKongGarrison/DutiesAndRelations.lean:327` (p.2), `HongKongGarrison/DutiesAndRelations.lean:356` (p.1) | 逐字一致 | `S030.lean:27`, `S030.lean:26` | `art10_involving_garrison_requires_consultation` |
| `cn_02_030` 第 11 条 | `HongKongGarrison/DutiesAndRelations.lean:380` (p.1) | 逐字一致 | `S030.lean:28` | `art11_prior_notice_iff` |
| `cn_02_030` 第 12 条 | `HongKongGarrison/DutiesAndRelations.lean:401` (p.4), `HongKongGarrison/DutiesAndRelations.lean:451` (p.1), `HongKongGarrison/DutiesAndRelations.lean:458` (p.2), `HongKongGarrison/DutiesAndRelations.lean:460` (p.3), `HongKongGarrison/DutiesAndRelations.lean:463` (p.5) | 分句/标点归一 / 逐字一致 | `S030.lean:32`, `S030.lean:29`, `S030.lean:30`, `S030.lean:31`, `S030.lean:33` | `art12_entry_permitted_iff`, `art12_zone_requires_both_delineation_and_announcement` |
| `cn_02_030` 第 13 条 | `HongKongGarrison/DutiesAndRelations.lean:564` (p.2), `HongKongGarrison/DutiesAndRelations.lean:575` (p.1) | 分句/标点归一 / 逐字一致 | `S030.lean:35`, `S030.lean:34` | `art13_public_use_compliant_iff`, `art4_vs_art13_cost_bearer_contrast` |
| `cn_02_030` 第 14 条 | `HongKongGarrison/DutiesAndRelations.lean:613` (p.1), `HongKongGarrison/DutiesAndRelations.lean:646` (p.2), `HongKongGarrison/DutiesAndRelations.lean:654` (p.3), `HongKongGarrison/DutiesAndRelations.lean:657` (p.4) | 逐字一致 | `S030.lean:36`, `S030.lean:37`, `S030.lean:38`, `S030.lean:39` | `art14_dispatch_authorized_iff`, `art14_full_operation_compliant_iff` |
| `cn_02_030` 第 15 条 | `HongKongGarrison/DutiesAndRelations.lean:718` (p.1) | 逐字一致 | `S030.lean:40` | `art15_liaison_compliant_iff` |
| `cn_02_030` 第 16 条 | `HongKongGarrison/DutiesAndRelations.lean:741` (p.1) | 核心句+镜像全款 | `S030.lean:41` | `art16_all_duties_fulfilled_iff` |
| `cn_02_030` 第 17 条 | `HongKongGarrison/DutiesAndRelations.lean:790` (p.1) | 逐字一致 | `S030.lean:42` | `art17_membership_prohibited_iff` |
| `cn_02_030` 第 18 条 | `HongKongGarrison/DutiesAndRelations.lean:829` (p.1) | 分句/标点归一 | `S030.lean:43` | `art18_personnel_broader_than_unit_for_nonprofit_incompatible` |
| `cn_02_030` 第 19 条 | `HongKongGarrison/DutiesAndRelations.lean:874` (p.1), `HongKongGarrison/DutiesAndRelations.lean:880` (p.2) | 逐字一致 | `S030.lean:44`, `S030.lean:45` | `art19_dual_track_iff` |
| `cn_02_030` 第 28 条 | `HongKongGarrison/DutiesAndRelations.lean:900` (p.1) | 逐字一致 | `S030.lean:56` | `art28_judicial_assistance_iff` |
| `cn_02_030` 第 29 条 | `HongKongGarrison/DutiesAndRelations.lean:924` (p.1) | 逐字一致 | `S030.lean:57` | `art29_only_npcsc_has_interpretation_power` |
| `cn_02_030` 第 30 条 | `HongKongGarrison/DutiesAndRelations.lean:956` (p.1) | 逐字一致 | `S030.lean:58` | `art30_effective_date_boundaries` |
| `cn_02_034` 第 1 条 | `MacaoGarrison/DutiesAndRelations.lean:39` (p.1) | 逐字一致 | `S034.lean:15` | `art1_purpose_satisfied_iff` |
| `cn_02_034` 第 2 条 | `MacaoGarrison/DutiesAndRelations.lean:89` (p.2), `MacaoGarrison/DutiesAndRelations.lean:96` (p.1), `MacaoGarrison/DutiesAndRelations.lean:98` (p.3) | 逐字一致 | `S034.lean:17`, `S034.lean:16`, `S034.lean:18` | `art2_structure_compliant_iff` |
| `cn_02_034` 第 3 条 | `MacaoGarrison/DutiesAndRelations.lean:127` (p.1) | 分句/标点归一 | `S034.lean:19` | `art3_non_interference_and_request_iff` |
| `cn_02_034` 第 4 条 | `MacaoGarrison/DutiesAndRelations.lean:147` (p.1) | 逐字一致 | `S034.lean:20` | `art4_dual_law_compliance_iff` |
| `cn_02_034` 第 5 条 | `MacaoGarrison/DutiesAndRelations.lean:165` (p.1) | 逐字一致 | `S034.lean:21` | `art5_regular_expense_central_only` |
| `cn_02_034` 第 6 条 | `MacaoGarrison/DutiesAndRelations.lean:205` (p.1) | 引导句+镜像分项 | `S034.lean:22` | `art6_defense_duties_complete` |
| `cn_02_034` 第 7 条 | `MacaoGarrison/DutiesAndRelations.lean:247` (p.1) | 逐字一致 | `S034.lean:23` | `art7_requires_cpg_order_and_trigger` |
| `cn_02_034` 第 8 条 | `MacaoGarrison/DutiesAndRelations.lean:278` (p.1), `MacaoGarrison/DutiesAndRelations.lean:302` (p.2) | 逐字一致 | `S034.lean:24`, `S034.lean:25` | `art8_exemption_boundaries` |
| `cn_02_034` 第 9 条 | `MacaoGarrison/DutiesAndRelations.lean:331` (p.1) | 逐字一致 | `S034.lean:26` | `art9_stop_obstruction_iff` |
| `cn_02_034` 第 10 条 | `MacaoGarrison/DutiesAndRelations.lean:355` (p.3), `MacaoGarrison/DutiesAndRelations.lean:386` (p.1), `MacaoGarrison/DutiesAndRelations.lean:392` (p.2) | 逐字一致 | `S034.lean:29`, `S034.lean:27`, `S034.lean:28` | `art10_admin_regulation_involving_garrison_requires_consultation` |
| `cn_02_034` 第 11 条 | `MacaoGarrison/DutiesAndRelations.lean:414` (p.1) | 逐字一致 | `S034.lean:30` | `art11_prior_notice_iff` |
| `cn_02_034` 第 12 条 | `MacaoGarrison/DutiesAndRelations.lean:435` (p.4), `MacaoGarrison/DutiesAndRelations.lean:483` (p.1), `MacaoGarrison/DutiesAndRelations.lean:490` (p.2), `MacaoGarrison/DutiesAndRelations.lean:492` (p.3), `MacaoGarrison/DutiesAndRelations.lean:495` (p.5) | 分句/标点归一 / 逐字一致 | `S034.lean:34`, `S034.lean:31`, `S034.lean:32`, `S034.lean:33`, `S034.lean:35` | `art12_guard_may_stop_iff` |
| `cn_02_034` 第 13 条 | `MacaoGarrison/DutiesAndRelations.lean:583` (p.3), `MacaoGarrison/DutiesAndRelations.lean:605` (p.1), `MacaoGarrison/DutiesAndRelations.lean:611` (p.2) | 逐字一致 | `S034.lean:38`, `S034.lean:36`, `S034.lean:37` | `art13_public_use_compliant_iff`, `art5_vs_art13_cost_bearer_contrast` |
| `cn_02_034` 第 14 条 | `MacaoGarrison/DutiesAndRelations.lean:646` (p.1) | 逐字一致 | `S034.lean:39` | `art14_disproportionate_power_rejected`, `art14_full_operation_compliant_iff` |
| `cn_02_034` 第 15 条 | `MacaoGarrison/DutiesAndRelations.lean:723` (p.1) | 逐字一致 | `S034.lean:42` | `art15_liaison_compliant_iff` |
| `cn_02_034` 第 16 条 | `MacaoGarrison/DutiesAndRelations.lean:746` (p.1) | 引导句+镜像分项 | `S034.lean:43` | `art16_all_duties_fulfilled_iff` |
| `cn_02_034` 第 17 条 | `MacaoGarrison/DutiesAndRelations.lean:795` (p.1) | 逐字一致 | `S034.lean:44` | `art17_membership_prohibited_iff` |
| `cn_02_034` 第 18 条 | `MacaoGarrison/DutiesAndRelations.lean:834` (p.1) | 逐字一致 | `S034.lean:45` | `art18_personnel_broader_than_unit` |
| `cn_02_034` 第 19 条 | `MacaoGarrison/DutiesAndRelations.lean:878` (p.1), `MacaoGarrison/DutiesAndRelations.lean:884` (p.2) | 逐字一致 | `S034.lean:46`, `S034.lean:47` | `art19_dual_track_iff` |
| `cn_02_034` 第 28 条 | `MacaoGarrison/DutiesAndRelations.lean:904` (p.1) | 逐字一致 | `S034.lean:58` | `art28_judicial_assistance_iff` |
| `cn_02_034` 第 29 条 | `MacaoGarrison/DutiesAndRelations.lean:928` (p.1) | 逐字一致 | `S034.lean:59` | `art29_only_npcsc_has_interpretation_power` |
| `cn_02_034` 第 30 条 | `MacaoGarrison/DutiesAndRelations.lean:960` (p.1) | 逐字一致 | `S034.lean:60` | `art30_effective_date_boundaries` |
| `cn_02_029` 第 1 条 | `PlaElection/OrgAndFranchise.lean:37` (p.1) | 逐字一致 | `S029.lean:15` | `art1_basis_aligned_iff` |
| `cn_02_029` 第 2 条 | `PlaElection/OrgAndFranchise.lean:85` (p.1), `PlaElection/SupervisionRecallAndByElection.lean:641` (p.1) | 逐字一致 | `S029.lean:16` | `art2_township_excluded` |
| `cn_02_029` 第 3 条 | `PlaElection/OrgAndFranchise.lean:134` (p.2), `PlaElection/OrgAndFranchise.lean:141` (p.1), `PlaElection/OrgAndFranchise.lean:153` (p.1) | 逐字一致 | `S029.lean:18`, `S029.lean:17` | `art3_pla_and_regiment_committees_exact` |
| `cn_02_029` 第 4 条 | `PlaElection/OrgAndFranchise.lean:143` (p.1), `PlaElection/OrgAndFranchise.lean:158` (p.1) | 逐字一致 | `S029.lean:19` | `art4_grassroots_servicemens_committee_exact` |
| `cn_02_029` 第 5 条 | `PlaElection/OrgAndFranchise.lean:195` (p.1), `PlaElection/OrgAndFranchise.lean:202` (p.2) | 逐字一致 | `S029.lean:20`, `S029.lean:21` | `art5_dependent_requires_all_three_conditions` |
| `cn_02_029` 第 6 条 | `PlaElection/OrgAndFranchise.lean:253` (p.1) | 逐字一致 | `S029.lean:22` | `art6_both_categories_permitted` |
| `cn_02_029` 第 7 条 | `PlaElection/OrgAndFranchise.lean:312` (p.1), `PlaElection/OrgAndFranchise.lean:319` (p.2), `PlaElection/OrgAndFranchise.lean:321` (p.3) | 逐字一致 | `S029.lean:23`, `S029.lean:24`, `S029.lean:25` | `art7_age_boundary_17_vs_18`, `art7_mental_illness_without_committee_confirmation_does_not_exclude` |
| `cn_02_029` 第 8 条 | `PlaElection/OrgAndFranchise.lean:399` (p.3), `PlaElection/OrgAndFranchise.lean:447` (p.1), `PlaElection/OrgAndFranchise.lean:455` (p.2) | 逐字一致 | `S029.lean:28`, `S029.lean:26`, `S029.lean:27` | `art8_approval_and_termination_distinct` |
| `cn_02_029` 第 9 条 | `PlaElection/OrgAndFranchise.lean:501` (p.1) | 逐字一致 | `S029.lean:29` | `art9_members_forced_positive_range` |
| `cn_02_029` 第 10 条 | `PlaElection/OrgAndFranchise.lean:549` (p.1) | 分句/标点归一 | `S029.lean:30` | `art10_duties_complete` |
| `cn_02_029` 第 11 条 | `PlaElection/OrgAndFranchise.lean:577` (p.1), `PlaElection/OrgAndFranchise.lean:583` (p.2) | 逐字一致 | `S029.lean:31`, `S029.lean:32` | `art11_office_compliant_iff` |
| `cn_02_029` 第 12 条 | `PlaElection/OrgAndFranchise.lean:603` (p.1) | 逐字一致 | `S029.lean:33` | `art12_npc_quota_decided_by_npcsc` |
| `cn_02_029` 第 13 条 | `PlaElection/OrgAndFranchise.lean:609` (p.1), `PlaElection/OrgAndFranchise.lean:660` (p.1) | 分句/标点归一 | `S029.lean:34` | `art13_npc_quota_allocation_and_cmc_direct_agency` |
| `cn_02_029` 第 14 条 | `PlaElection/OrgAndFranchise.lean:612` (p.1), `PlaElection/OrgAndFranchise.lean:652` (p.2), `PlaElection/OrgAndFranchise.lean:663` (p.1) | 逐字一致 | `S029.lean:35`, `S029.lean:36` | `art14_local_consultation_iff` |
| `cn_02_029` 第 15 条 | `PlaElection/OrgAndFranchise.lean:695` (p.1), `PlaElection/OrgAndFranchise.lean:726` (p.2) | 分句/标点归一 / 逐字一致 | `S029.lean:37`, `S029.lean:38` | `art15_district_seats_exact_bounds` |
| `cn_02_029` 第 16 条 | `PlaElection/OrgAndFranchise.lean:702` (p.1), `PlaElection/OrgAndFranchise.lean:704` (p.2), `PlaElection/OrgAndFranchise.lean:733` (p.1), `PlaElection/OrgAndFranchise.lean:735` (p.2) | 逐字一致 | `S029.lean:39`, `S029.lean:40` | `art16_indirect_levels_exact` |
| `cn_02_029` 第 17 条 | `PlaElection/OrgAndFranchise.lean:765` (p.1), `PlaElection/OrgAndFranchise.lean:772` (p.2), `PlaElection/OrgAndFranchise.lean:774` (p.3), `PlaElection/OrgAndFranchise.lean:776` (p.4) | 分句/标点归一 / 逐字一致 | `S029.lean:41`, `S029.lean:42`, `S029.lean:43`, `S029.lean:44` | `art17_brigade_always_assembly_and_servicemens_committee_cannot_convene_congress` |
| `cn_02_029` 第 18 条 | `PlaElection/NominationAndVoting.lean:39` (p.2), `PlaElection/NominationAndVoting.lean:45` (p.1) | 分句/标点归一 / 逐字一致 | `S029.lean:46`, `S029.lean:45` | `art18_joint_nomination_boundary_9_vs_10`, `art18_untruthful_profile_triggers_notification` |
| `cn_02_029` 第 19 条 | `PlaElection/NominationAndVoting.lean:177` (p.2), `PlaElection/NominationAndVoting.lean:183` (p.1) | 分句/标点归一 / 逐字一致 | `S029.lean:48`, `S029.lean:47` | 跨条/跨法引证（不重复登记） |
| `cn_02_029` 第 20 条 | `PlaElection/NominationAndVoting.lean:239` (p.1), `PlaElection/NominationAndVoting.lean:435` (p.2) | 分句/标点归一 | `S029.lean:49`, `S029.lean:50` | `art20_deadline_candidates_disagree_at_exact_boundary`, `art20_deadline_candidates_exact_disagreement_iff`, `art20_indirect_one_seat_never_direct_ballot`, `art20_deliberation_days_boundary` |
| `cn_02_029` 第 21 条 | `PlaElection/NominationAndVoting.lean:158` (p.1) | 逐字一致 | `S029.lean:51` | `art21_non_deputy_eligible` |
| `cn_02_029` 第 22 条 | `PlaElection/NominationAndVoting.lean:551` (p.2), `PlaElection/NominationAndVoting.lean:557` (p.1) | 分句/标点归一 / 逐字一致 | `S029.lean:53`, `S029.lean:52` | `art22_must_stop_on_election_day` |
| `cn_02_029` 第 23 条 | `PlaElection/NominationAndVoting.lean:618` (p.1), `PlaElection/NominationAndVoting.lean:624` (p.2) | 分句/标点归一 / 逐字一致 | `S029.lean:54`, `S029.lean:55` | `art23_mobile_box_requires_statutory_condition` |
| `cn_02_029` 第 24 条 | `PlaElection/NominationAndVoting.lean:666` (p.1), `PlaElection/NominationAndVoting.lean:672` (p.2) | 分句/标点归一 / 逐字一致 | `S029.lean:56`, `S029.lean:57` | `art24_proxy_writing_requires_inability_and_trust` |
| `cn_02_029` 第 25 条 | `PlaElection/NominationAndVoting.lean:704` (p.1) | 分句/标点归一 | `S029.lean:58` | `art25_proxy_cap_3_vs_4` |
| `cn_02_029` 第 26 条 | `PlaElection/NominationAndVoting.lean:772` (p.1) | 逐字一致 | `S029.lean:59` | `art26_all_four_choices_lawful` |
| `cn_02_029` 第 27 条 | `PlaElection/NominationAndVoting.lean:798` (p.1), `PlaElection/NominationAndVoting.lean:805` (p.2) | 逐字一致 | `S029.lean:60`, `S029.lean:61` | `art27_close_relative_disqualified` |
| `cn_02_029` 第 28 条 | `PlaElection/NominationAndVoting.lean:830` (p.1), `PlaElection/NominationAndVoting.lean:835` (p.2) | 逐字一致 | `S029.lean:62`, `S029.lean:63` | `art28_exact_validity_boundaries` |
| `cn_02_029` 第 29 条 | `PlaElection/NominationAndVoting.lean:867` (p.1), `PlaElection/NominationAndVoting.lean:874` (p.2) | 逐字一致 | `S029.lean:64`, `S029.lean:65` | `art29_direct_vs_indirect_divergence_and_tie_deadlock` |
| `cn_02_029` 第 30 条 | `PlaElection/NominationAndVoting.lean:915` (p.1), `PlaElection/NominationAndVoting.lean:921` (p.2), `PlaElection/NominationAndVoting.lean:968` (p.3), `PlaElection/NominationAndVoting.lean:976` (p.2) | 逐字一致 | `S029.lean:66`, `S029.lean:67`, `S029.lean:68` | `art30_runoff_one_seat_and_threshold_asymmetry` |
| `cn_02_029` 第 31 条 | `PlaElection/NominationAndVoting.lean:1108` (p.1) | 逐字一致 | `S029.lean:69` | `art31_result_valid_and_announced_iff` |
| `cn_02_029` 第 32 条 | `PlaElection/SupervisionRecallAndByElection.lean:40` (p.1) | 核心句+镜像全款 | `S029.lean:70` | `art32_recall_standing_iff` |
| `cn_02_029` 第 33 条 | `PlaElection/SupervisionRecallAndByElection.lean:80` (p.1), `PlaElection/SupervisionRecallAndByElection.lean:87` (p.2), `PlaElection/SupervisionRecallAndByElection.lean:89` (p.3), `PlaElection/SupervisionRecallAndByElection.lean:91` (p.4) | 逐字一致 / 分句/标点归一 | `S029.lean:71`, `S029.lean:72`, `S029.lean:73`, `S029.lean:74` | `art33_petitioner_threshold_9_vs_10` |
| `cn_02_029` 第 34 条 | `PlaElection/SupervisionRecallAndByElection.lean:168` (p.1), `PlaElection/SupervisionRecallAndByElection.lean:175` (p.2) | 分句/标点归一 | `S029.lean:75`, `S029.lean:76` | `art34_indirect_recall_requires_session` |
| `cn_02_029` 第 35 条 | `PlaElection/SupervisionRecallAndByElection.lean:199` (p.1) | 逐字一致 | `S029.lean:77` | `art35_secret_ballot_required` |
| `cn_02_029` 第 36 条 | `PlaElection/SupervisionRecallAndByElection.lean:223` (p.1), `PlaElection/SupervisionRecallAndByElection.lean:229` (p.2), `PlaElection/SupervisionRecallAndByElection.lean:231` (p.3) | 逐字一致 | `S029.lean:78`, `S029.lean:79`, `S029.lean:80` | `art29_vs_art36_county_election_vs_recall_asymmetry` |
| `cn_02_029` 第 37 条 | `PlaElection/SupervisionRecallAndByElection.lean:265` (p.1), `PlaElection/SupervisionRecallAndByElection.lean:324` (p.1), `PlaElection/SupervisionRecallAndByElection.lean:332` (p.2) | 分句/标点归一 | `S029.lean:81`, `S029.lean:82` | `art37_emergency_bypass_excludes_county_level` |
| `cn_02_029` 第 38 条 | `PlaElection/SupervisionRecallAndByElection.lean:554` (p.3), `PlaElection/SupervisionRecallAndByElection.lean:562` (p.1), `PlaElection/SupervisionRecallAndByElection.lean:564` (p.2), `PlaElection/SupervisionRecallAndByElection.lean:566` (p.4) | 逐字一致 | `S029.lean:85`, `S029.lean:83`, `S029.lean:84`, `S029.lean:86` | `art38_equal_candidate_and_local_transfer_rules` |
| `cn_02_029` 第 39 条 | `PlaElection/SupervisionRecallAndByElection.lean:608` (p.1) | 逐字一致 | `S029.lean:87` | `art39_funding_source_iff` |
| `cn_02_029` 第 40 条 | `PlaElection/SupervisionRecallAndByElection.lean:635` (p.1) | 逐字一致 | `S029.lean:88` | `art40_pap_covered_for_county_and_above` |
