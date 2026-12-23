## 涉外宪法相关法四法全覆盖建模：《对外关系法》《缔结条约程序法》《反外国制裁法》与《外国中央银行财产司法强制措施豁免法》

本专题在不修改任何既有语义模块与覆盖分片的前提下，在四部法律各自标准目录（`CnLaw/Semantics/Constitutional/{ForeignRelations,TreatyProcedure,AntiForeignSanctions,Immunity}/`）下新增五个纯内核 Lean 4 模块，补齐四部涉外宪法相关法尚未登记的全部 66 条条款，使四部法律在**按条号去重登记口径**下达到 100% 覆盖（合计 86/86 条；各条具体已证法律后果、外部事实前提及待法学复核的候选解释分歧详见下表与各模块 `scopeNote`）：

- [《中华人民共和国对外关系法》](http://www.npc.gov.cn/npc/c2/c30834/202306/t20230628_430341.html)（`cn_02_051`，2023-06-28 通过，2023-07-01 施行，共 45 条）：既有模块已覆第 30、31、33、35、45 条，本专题补齐其余全部 40 条（第 1–29、32、34、36–44 条）。
- [《中华人民共和国缔结条约程序法》](https://flk.npc.gov.cn/)（`cn_02_020`，1990-12-28 通过并同日施行，共 21 条）：既有模块已覆第 5、7、8、9、12 条，本专题补齐其余全部 16 条（第 1–4、6、10、11、13–21 条）。
- [《中华人民共和国反外国制裁法》](http://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311892.html)（`cn_02_048`，2021-06-10 通过并同日施行，共 16 条）：既有模块已覆第 3–6、8、11、12 条，本专题补齐其余全部 9 条（第 1、2、7、9、10、13–16 条）。
- [《中华人民共和国外国中央银行财产司法强制措施豁免法》](https://flk.npc.gov.cn/)（`cn_02_038`，2005-10-25 通过并同日施行，共 4 条）：既有模块已覆第 1–3 条，本专题补齐最后 1 条（第 4 条施行时间窗口与时态适用边界）并建立四法跨法对照证明。

五个新增模块共含 99 处直接 `.registered` 法源引文（另含 5 处严格隔离的 `.pending` 配套行政法规引文），已经程序逐一核对仓内 `CnLawNational/N/Constitutional/S051.lean`、`S020.lean`、`S048.lean`、`S038.lean` 与固定镜像索引 `corpus/catalog/mirror_8cfb75c.json`（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）：其中 94/99 处在仓内直接闭合（89 处逐字一致 + 5 处分句归一，0 处误引），余 5/99 处（《对外关系法》第 20 条第 4 款与《缔结条约程序法》第 4 条第 1 款、第 6 条第 1–2 款、第 11 条第 2 款，其中第 6 条第 2 款四项分项全文无仓内第二副本）仓内已核引导句或核心句、分项/伴随句全文锚定至上述固定镜像（完整 66 条 / 99 处 + 5 处配套对读台账见第四节）。未查明事实统一保留三态未决值 `FactStatus.undetermined`，施行日期统一采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历运算。

### 一、模块结构与条款覆盖总览

| 模块（按各自法律标准目录归位） | 覆盖法律与条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `ForeignRelations.ForeignRelationsGeneralAndOrgans` | `cn_02_051` 第 1–16 条（16 条） | 总则立法目的、适用双轨、指导思想、和平共处五项原则与不使用武力红线、党的领导、七类主体五项国家利益义务、民间交流与表彰、第 8 条“违反本法和有关法律”择一与累计双读法；第二章中央外事工作领导机构至省级地方双层授权职权矩阵 | `art2_applicable_iff`、`art4_use_of_force_violates_policy`、`art8_liability_iff`、`art15_mfa_unified_leadership_exclusive`、`art16_subprovincial_outside_both` |
| `ForeignRelations.ForeignRelationsTasksRegimesGuarantees` | `cn_02_051` 第 17–29、32、34、36–44 条（24 条） | 第三章目标任务、维和行动安理会授权与防扩散红线、对外援助三项禁令、十类交流领域；第四章涉外法治、涉外执法司法、一个中国原则建交前提、第 36 条特权豁免双候选解释、海外利益保护、第 38 条三款制度（按活动发生地 `activityInChinaTerritory` 判定外国组织境内活动管理）、执法司法双轨合作；第五章综合保障、经费与人才五环节 | `art20_peacekeeping_and_wmd_boundaries`、`art27_political_condition_bars_aid`、`art34_one_china_required_for_diplomatic_ties`、`art36_basis_reading_disagree`、`art38_para2_subject_asymmetry` |
| `TreatyProcedure.TreatyProcedureFull` | `cn_02_020` 第 1–4、6、10、11、13–21 条（16 条） | 第 1 条本法身份与宪法制定依据、双多边与三类文书适用范围、四机关缔约批准废除二步制、三种法定名义、代表委派与全权/授权证书签署矩阵、第 6 条第 2 款第 4 项阶段限定与身份限定双读法、第 10 条第 1 款生效事实与第 2 款办理职责分离及双读法、第 11 条范围待核全称三态刻画与外长统一签署、第 13 条双文本/附加第三国文字/解释优先独立同意与单语例外、第 14 条签字正本/核证副本资格区分与未列明对象分离、公报公布、条约集、国际登记、第 19 条文本轨道路由对比与施行日期边界 | `art1_basis_iff`、`art3_president_requires_npcsc_decision`、`art6_item4_dual_reading_disagree`、`art10_effective_iff`、`art11_unknown_scope_never_collapses_to_state_council_track`、`art13_language_iff`、`art14_custodian_full_characterization`、`art19_art12_acceptance_exit_bypasses_npcsc` |
| `AntiForeignSanctions.AntiForeignSanctionsComplement` | `cn_02_048` 第 1、2、7、9、10、13–16 条（9 条） | 立法目的与外交原则、第 7 条终局决定范围边界（排除第 8 条及第 11 条第 2 款）、四类状态变动命令公布、协调机制与部门协同、第 13 条授权规范三层级红线（排除地方规范）、第 14 条与第 11 条第 1 款属地张力双候选解释、第 15 条参照适用触发与终局性传导双候选解释及施行日期边界 | `art7_excludes_art8_and_art11p2`、`art13_local_norm_barred`、`art14_territorial_reading_disagree`、`art15_finality_reading_disagree`、`art16_effective_boundary` |
| `Immunity.CentralBankImmunityAndCrossStatute` | `cn_02_038` 第 4 条（1 条）及四法跨法对照 | `cn_02_038` 公布兼施行日期精确公历边界（2005-10-25）及司法强制措施时态适用窗口；跨法对照《对外关系法》第 10 条与《缔结条约程序法》第 3 条批准废除主体张力、四法精确公历施行时间链及《对外关系法》第 36 条与央行豁免法衔接分歧 | `cn02038_art4_temporal_applicable_iff`、`cross_art10_vs_treaty_art3_ratification_asymmetry`、`cross_four_statutes_chronological_commencement_chain`、`cross_art36_and_cn02038_immunity_basis_window` |

### 二、待法学复核的显性规范张力、边界不对称与候选解释分歧

全部结论均忠实源自法定原文，不擅自增删前提，相关配套行政法规与规章（如国务院令第 803 号《实施〈中华人民共和国反外国制裁法〉的规定》，2025-03-23 公布施行；《缔结条约管理办法》，2023-01-01 施行）均以辅助依据标注，最终定性（立法技术瑕疵、待补解释空白或立法有意留白）留交法学专家独立判断：

1. **《对外关系法》第 8 条“违反本法和有关法律”与第 36 条“依据有关法律和缔结或者参加的条约和协定”双候选解释分歧**（`art8_liability_iff`、`art36_basis_reading_disagree`、`cross_art36_and_cn02038_immunity_basis_window`）
   - 第 8 条并列择一读法（违反本法或有关法律之一）与累计读法（同时违反本法与有关法律），在仅违反有关法律且其余要件成立时两读法结论相反（均标 `status := .unverified`，交法学复核）。
   - 第 36 条并列严格合取读法（须同时具备国内有关法律与适用条约）与体系析取读法（仅有国内单行豁免法如 `cn_02_038` 或《外国国家豁免法》即可构成依据），在仅有国内法依据时产生确切分歧，不预先保证个案实际豁免。
2. **《对外关系法》第 10 条第 1 款 vs.《缔结条约程序法》第 3 条第 2、3 款条约批准废除表述张力**（`cross_art10_vs_treaty_art3_ratification_asymmetry`）
   - 《对外关系法》第 10 条第 1 款概括表述为“全国人民代表大会及其常务委员会批准和废除同外国缔结的条约和重要协定”，而《缔结条约程序法》第 3 条严格区分全国人大常委会“决定批准和废除”与国家主席“根据常委会决定，批准和废除”的宪法二步制；两步制与概括授权可在宪法体系下并存，不直接认定为法律冲突。
3. **《缔结条约程序法》第 6 条第 2 款第 4 项国际会议/组织代表签署豁免双读法与第 10 条生效/办理分离**（`art6_item4_negotiate_only_asymmetry`、`art6_item4_dual_reading_disagree`、`art10_effective_iff`）
   - 第 6 条第 2 款统领句同时列明“谈判、签署”，而第 4 项原文仅明文写及“并在该会议或者该组织内参加条约、协定谈判的代表”。模型严格区分**明文谈判范围**与**身份限定扩张假设**：并列**阶段限定读法**（依第 4 项明文仅豁免谈判、不及于签署）与**身份限定读法**（以参加谈判限定代表身份、结合统领句扩张及于签署的假设）两项 `.unverified` 候选读法交法学复核，避免在共用注释或模型中将任一读法宣称为唯一结论；同时注明《维也纳条约法公约》第 7 条第 2 款（丙）项仅指“议定约文”，不能直接等同于一般谈判。
   - 第 10 条分开输出第 1 款生效事实（双方完成国内程序并外交照会互告）与第 2 款外交部办理职责，并并列第 1 款独立生效与体系综合合规两种 `.unverified` 读法交法学复核。
4. **《缔结条约程序法》第 14 条文本保存资格/未列明对象与第 19 条文本轨道路由对比**（`art14_custodian_full_characterization`、`art14_omits_other_treaty_nature_custodian`、`art19_art12_acceptance_exit_bypasses_npcsc`）
   - 第 14 条末端模型 `art14CustodyModel` 严格从输入文书类别、双边/多边种类、缔约名义与双边“签字正本”/多边“保存国或国际组织核证无误副本”三值事实独立导出全部三个输出分量（`inArt14ListedScope`、`documentCopyQualified`、`custodian`），明确分立合格保存、证件不合格（`unqualifiedDocumentCopy`）、缺证待核（`qualificationUndetermined`）与 1990 年法第 14 条字面未列明对象（`unspecifiedInArt14`）；上述未列明输出仅限定于 1990 年法律第 14 条字面范围，配套《缔结条约管理办法》（2023-01-01 施行）第 2 条统称范围涵括其他性质文件、第 32 条涉及送存，故法律第 14 条字面未列不推出全法域无保存机关。
   - 第 19 条“比照各该条约、协定的缔结的程序办理”在模型中限定为**不同 `TreatyEntryTrack` 轨道标签的文本路由输出比较**：给定已进入第 12 条国务院接受轨道的标签时，比照路由映射至国务院决定，与第 7 条批准或第 11 条第 2 款第 1 项加入的常委会轨道输出不同；须特别说明，定理 `art19_art12_acceptance_exit_bypasses_npcsc` 为保持既有覆盖分片兼容沿用原标识符，其实际命题**仅比较不同已知轨道标签的映射输出差异、不证明条约的可达性切换，也不证明同一重要条约可绕过全国人大常委会任意改走第 12 条接受轨道**（具体条约能否适用接受须另具备第 12 条规定的接受条款及签署或免签前提）。
5. **《反外国制裁法》第 7 条终局决定范围边界及第 14、15 条双候选解释分歧**（`art7_excludes_art8_and_art11p2`、`art14_territorial_reading_disagree`、`art15_finality_reading_disagree`）
   - 第 7 条字面仅涵盖第 4 至 6 条决定，第 8 条暂停/变更/取消决定与第 11 条第 2 款对境内主体处理决定不在字面终局范围内（仅第 7 条未列举不直接推出可以起诉）；第 14 条“任何组织和个人不执行、不配合实施”与第 11 条第 1 款“我国境内的组织和个人应当执行”存在属地范围张力（配套规定第 13 条亦未附加境内字样）；第 15 条“参照本法有关规定执行”是否自动包含第 7 条终局效力（配套规定第 3、19 条未明文重申终局性）亦存在字面限定与体系参照两种分歧读法，均保持 `.unverified` 留待法学复核，不认定为已证实的立法瑕疵。

### 三、模型边界与零冲突隔离

- **未改动任何既有文件**：既有 `CnLaw/Semantics/Constitutional/{ForeignRelations,TreatyProcedure,AntiForeignSanctions,Immunity}/` 模块及其覆盖分片保持原样，本专题新增登记分片 `data/semantic_coverage/foreign-relations-treaties.json` 仅登记本次新建的 66 条未覆盖条款，避免重复计数。
- **配套规范严格隔离**：《实施〈中华人民共和国反外国制裁法〉的规定》（国务院令第 803 号，2025-03-23 公布施行）与《缔结条约管理办法》（2023-01-01 施行）仅作辅助背景说明，未静默改变法律原文构成要件。
- **版本异文备注（《缔结条约程序法》第 13 条第 1 款）**：源码与仓内基线 `CnLawNational/N/Constitutional/S020.lean:39` 及固定镜像均作“一种第三国文字”，外交部公开网页作“另一种第三国文字”；本专题尚未核定异文优先版本，仅如实注明版本差异，该异文不影响模型中的双方同意条件。

### 四、全量法源引文程序化对读台账

以下台账由程序遍历本 PR 全部新增 `.lean` 模块中的法源引文构造项生成（口径可复现：按源码非注释区法源引文出现次数计，共 **99 处**已登记成文法引文，对应 **98 组**去重条款项锚点与本 PR 全部 **66 条**新登记条款；另含 **5 处**明确隔离的 `.pending` 配套规范背景引文），并与仓库既有 `CnLawNational/N/` 逐款规范文本、`reports/national_300_skeleton_index.json` 及 `corpus/catalog/mirror_8cfb75c.json` 固定镜像哈希（提交 `8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`）逐一比对：**仓内既有基线范围内零字符实质偏差（0 处误引）**。

#### 1. 仓内基线与固定镜像哈希锚点

| 法律编号 | 法律名称 | 仓内规范文本路径 | 骨架索引锚点 | 固定镜像目录锚点与全文 SHA-256（`8cfb75cfc5`） |
|---|---|---|---|---|
| `cn_02_051` | 对外关系法 | `CnLawNational/N/Constitutional/S051.lean` | `reports/national_300_skeleton_index.json:894` | `corpus/catalog/mirror_8cfb75c.json:2754` · `cd1de7540958813a0db554a39a156b5c9e768a5b1731e0b7f1252f0e5c0842f0` |
| `cn_02_020` | 缔结条约程序法 | `CnLawNational/N/Constitutional/S020.lean` | `reports/national_300_skeleton_index.json:398` | `corpus/catalog/mirror_8cfb75c.json:3730` · `b7ee01c6011e4b190b635b8ab692dd4b30d3865d95d2928378011903b504ba70` |
| `cn_02_048` | 反外国制裁法 | `CnLawNational/N/Constitutional/S048.lean` | `reports/national_300_skeleton_index.json:846` | `corpus/catalog/mirror_8cfb75c.json:2258` · `39688e5a7717ae4443cc53e867841e9df5391e38cb5204e0fe998d362c675cc0` |
| `cn_02_038` | 外国央行财产豁免法 | `CnLawNational/N/Constitutional/S038.lean` | `reports/national_300_skeleton_index.json:686` | `corpus/catalog/mirror_8cfb75c.json:2642` · `3d28e6bc79ae09c519e699a1040cd26ef00a8d8f2c9513baf79cd676247f2580` |

#### 2. 分类统计汇总（按核验层级）

| 核验分级 | 处数 | 占比（已登记引文） | 口径说明 |
|---|---:|---:|---|
| 仓内逐字一致（`in-repo verbatim exact`） | 89 | 89.9% | 引文与仓内 `CnLawNational/N/` 对应款引文字符串逐字一致（含完整条款或精确子句摘录） |
| 仓内标点/分句归一一致（`in-repo punctuation/split normalized`） | 5 | 5.1% | 仓内 `CnLawNational/N/` 将同款拆为多条规范或省略末句号/换行，合并后全部汉字与数字零偏差 |
| 仓内引导句 + 固定镜像分项全文（`skeleton lead + pinned mirror`） | 4 | 4.0% | 仓内 `CnLawNational/N/` 精确收载该款引导句（以冒号结尾），分项全文锚定至固定镜像 `lexifina/china-law@8cfb75cfc5`（无仓内第二副本） |
| 仓内核心句 + 固定镜像全款全文（`skeleton partial + pinned mirror`） | 1 | 1.0% | 仓内 `CnLawNational/N/` 精确收载该款核心规范句，同款其余句子锚定至固定镜像 `lexifina/china-law@8cfb75cfc5` |
| **已登记成文法引文小计** | **99** | **100.0%** | **仓内直接验证闭合 94/99 处，固定镜像补全 5/99 处，仓内基线实质误引 0 处** |
| 配套行政法规/规章引文（`.pending`） | 5 | 另计 | 显式标注 `.pending` 未登记键，仅作外部背景对照，不计入上述已登记全国法律引文口径 |

按模块可复现计数：`ForeignRelationsGeneralAndOrgans.lean`（24）、`ForeignRelationsTasksRegimesGuarantees.lean`（38）、`TreatyProcedureFull.lean`（24）、`AntiForeignSanctionsComplement.lean`（16）、`CentralBankImmunityAndCrossStatute.lean`（2）；合计 104 处（已登记 99 处 + 配套 `.pending` 5 处）。

- **重点披露：《缔结条约程序法》第 6 条第 2 款等 5 处镜像补全项**：`TreatyProcedureFull.lean:492` 所引《缔结条约程序法》第 6 条第 2 款四项分项全文在仓内 `CnLawNational/N/Constitutional/S020.lean:25` 中仅存精确引导句（`"下列人员谈判、签署条约、协定，无须出具全权证书："`）与抽取后的主体/但书原子，无第二处仓内副本；该款及同模块第 4 条第 1 款（`:353`）、第 6 条第 1 款（`:393`）、第 11 条第 2 款（`:888`）四处分项全文，以及 `ForeignRelationsTasksRegimesGuarantees.lean:253`（《对外关系法》第 20 条第 4 款伴随句），均明确锚定至固定外部镜像 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`（`cn_02_020` SHA-256 `b7ee01c6011e4b190b635b8ab692dd4b30d3865d95d2928378011903b504ba70`，`cn_02_051` SHA-256 `cd1de7540958813a0db554a39a156b5c9e768a5b1731e0b7f1252f0e5c0842f0`），而非由仓内骨架独立承载。其余 `94/99` 处 `.registered` 引文已全部在仓内 `S051/S020/S048/S038.lean` 直接闭合（89 处逐字一致 + 5 处分句归一，0 处误引）；另 `5` 处配套行政法规引文均以 `.pending` 隔离登记。

#### 3. 固定镜像补全项及外部配套引文明细

| 模块与行号 | 法律与条款项 | 核验分级 | 仓内部分锚点 | 固定镜像锚点与说明 |
|---|---|---|---|---|
| `ForeignRelationsTasksRegimesGuarantees.lean:253` | `cn_02_051` 第 20 条第 4 款/项 | 核心句+镜像全款 | `S051.lean:46` | `mirror_8cfb75c.json:2754`（`cd1de7540958...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `TreatyProcedureFull.lean:353` | `cn_02_020` 第 4 条第 1 款/项 | 引导句+镜像分项 | `S020.lean:21` | `mirror_8cfb75c.json:3730`（`b7ee01c6011e...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `TreatyProcedureFull.lean:393` | `cn_02_020` 第 6 条第 1 款/项 | 引导句+镜像分项 | `S020.lean:24` | `mirror_8cfb75c.json:3730`（`b7ee01c6011e...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `TreatyProcedureFull.lean:492` | `cn_02_020` 第 6 条第 2 款/项 | 引导句+镜像分项 | `S020.lean:25` | `mirror_8cfb75c.json:3730`（`b7ee01c6011e...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `TreatyProcedureFull.lean:888` | `cn_02_020` 第 11 条第 2 款/项 | 引导句+镜像分项 | `S020.lean:36` | `mirror_8cfb75c.json:3730`（`b7ee01c6011e...`），仓内已核引导句或核心句、余文锚定固定镜像 |
| `AntiForeignSanctionsComplement.lean:220` | `.pending impl-anti-foreign-sanctions-2025` 第 11 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《实施〈中华人民共和国反外国制裁法〉的规定》（2025-03-23），仅作辅助对照 |
| `AntiForeignSanctionsComplement.lean:319` | `.pending impl-anti-foreign-sanctions-2025` 第 10 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《实施〈中华人民共和国反外国制裁法〉的规定》（2025-03-23），仅作辅助对照 |
| `AntiForeignSanctionsComplement.lean:443` | `.pending impl-anti-foreign-sanctions-2025` 第 13 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《实施〈中华人民共和国反外国制裁法〉的规定》（2025-03-23），仅作辅助对照 |
| `AntiForeignSanctionsComplement.lean:626` | `.pending impl-anti-foreign-sanctions-2025` 第 3 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《实施〈中华人民共和国反外国制裁法〉的规定》（2025-03-23），仅作辅助对照 |
| `AntiForeignSanctionsComplement.lean:630` | `.pending impl-anti-foreign-sanctions-2025` 第 19 条第 1 款 | 配套 `.pending` | 无（未入国家目录） | 外部配套规范《实施〈中华人民共和国反外国制裁法〉的规定》（2025-03-23），仅作辅助对照 |

#### 4. 逐条引文对读总表（覆盖全部新登记条款及跨条引证）

| 法律与条号 | 源码引文位置与款项 | 核验分级 | 仓内规范锚点（`CnLawNational/N`） | 登记定理 / 说明 |
|---|---|---|---|---|
| `cn_02_051` 第 1 条 | `ForeignRelationsGeneralAndOrgans.lean:79` (p.1) | 逐字一致 | `S051.lean:15` | `art1_purpose_iff` |
| `cn_02_051` 第 2 条 | `ForeignRelationsGeneralAndOrgans.lean:120` (p.1) | 逐字一致 | `S051.lean:16` | `art2_applicable_iff` |
| `cn_02_051` 第 3 条 | `ForeignRelationsGeneralAndOrgans.lean:180` (p.1) | 逐字一致 | `S051.lean:17` | `art3_guidance_iff` |
| `cn_02_051` 第 4 条 | `ForeignRelationsGeneralAndOrgans.lean:216` (p.1), `ForeignRelationsGeneralAndOrgans.lean:268` (p.2), `ForeignRelationsGeneralAndOrgans.lean:271` (p.3) | 逐字一致 | `S051.lean:18`, `S051.lean:19`, `S051.lean:20` | `art4_use_of_force_violates_policy` |
| `cn_02_051` 第 5 条 | `ForeignRelationsGeneralAndOrgans.lean:342` (p.1) | 逐字一致 | `S051.lean:21` | `art5_leadership_iff` |
| `cn_02_051` 第 6 条 | `ForeignRelationsGeneralAndOrgans.lean:372` (p.1) | 逐字一致 | `S051.lean:22` | `art6_duty_fulfilled_iff` |
| `cn_02_051` 第 7 条 | `ForeignRelationsGeneralAndOrgans.lean:495` (p.1), `ForeignRelationsGeneralAndOrgans.lean:502` (p.2) | 逐字一致 | `S051.lean:23`, `S051.lean:24` | `art7_reward_eligible_iff` |
| `cn_02_051` 第 8 条 | `ForeignRelationsGeneralAndOrgans.lean:561` (p.1) | 逐字一致 | `S051.lean:25` | `art8_liability_iff`, `art8_no_harm_negates_liability` |
| `cn_02_051` 第 9 条 | `ForeignRelationsGeneralAndOrgans.lean:668` (p.1) | 逐字一致 | `S051.lean:26` | `art9_leading_organ_exclusive` |
| `cn_02_051` 第 10 条 | `ForeignRelationsGeneralAndOrgans.lean:673` (p.1), `ForeignRelationsGeneralAndOrgans.lean:746` (p.2) | 逐字一致 | `S051.lean:27`, `S051.lean:28` | `art10_npc_ratify_and_parliamentary_iff` |
| `cn_02_051` 第 11 条 | `ForeignRelationsGeneralAndOrgans.lean:676` (p.1) | 逐字一致 | `S051.lean:29` | `art11_president_represents_state_iff` |
| `cn_02_051` 第 12 条 | `ForeignRelationsGeneralAndOrgans.lean:679` (p.1) | 逐字一致 | `S051.lean:30` | `art12_state_council_concludes_treaties_iff` |
| `cn_02_051` 第 13 条 | `ForeignRelationsGeneralAndOrgans.lean:682` (p.1) | 逐字一致 | `S051.lean:31` | `art13_cmc_military_exchange_iff` |
| `cn_02_051` 第 14 条 | `ForeignRelationsGeneralAndOrgans.lean:685` (p.1), `ForeignRelationsGeneralAndOrgans.lean:688` (p.2) | 分句/标点归一 / 逐字一致 | `S051.lean:32`, `S051.lean:33` | `art14_mfa_and_central_organs_boundaries` |
| `cn_02_051` 第 15 条 | `ForeignRelationsGeneralAndOrgans.lean:691` (p.1), `ForeignRelationsGeneralAndOrgans.lean:749` (p.2), `ForeignRelationsGeneralAndOrgans.lean:920` (p.1) | 逐字一致 | `S051.lean:34`, `S051.lean:35` | `art15_mfa_unified_leadership_exclusive` |
| `cn_02_051` 第 16 条 | `ForeignRelationsGeneralAndOrgans.lean:965` (p.1), `ForeignRelationsGeneralAndOrgans.lean:1015` (p.2) | 逐字一致 | `S051.lean:36`, `S051.lean:37` | `art16_para1_iff`, `art16_para2_iff`, `art16_subprovincial_outside_both` |
| `cn_02_051` 第 17 条 | `ForeignRelationsTasksRegimesGuarantees.lean:48` (p.1) | 逐字一致 | `S051.lean:38` | `art17_goal_iff` |
| `cn_02_051` 第 18 条 | `ForeignRelationsTasksRegimesGuarantees.lean:108` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:145` (p.2) | 逐字一致 | `S051.lean:39`, `S051.lean:40` | `art18_layout_iff` |
| `cn_02_051` 第 19 条 | `ForeignRelationsTasksRegimesGuarantees.lean:182` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:189` (p.2) | 逐字一致 | `S051.lean:41`, `S051.lean:42` | `art19_order_iff` |
| `cn_02_051` 第 20 条 | `ForeignRelationsTasksRegimesGuarantees.lean:240` (p.3), `ForeignRelationsTasksRegimesGuarantees.lean:247` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:250` (p.2), `ForeignRelationsTasksRegimesGuarantees.lean:253` (p.4) | 逐字一致 / 核心句+镜像全款 | `S051.lean:45`, `S051.lean:43`, `S051.lean:44`, `S051.lean:46` | `art20_peacekeeping_and_wmd_boundaries` |
| `cn_02_051` 第 21 条 | `ForeignRelationsTasksRegimesGuarantees.lean:313` (p.1) | 逐字一致 | `S051.lean:47` | `art21_development_iff` |
| `cn_02_051` 第 22 条 | `ForeignRelationsTasksRegimesGuarantees.lean:347` (p.1) | 逐字一致 | `S051.lean:48` | `art22_human_rights_iff` |
| `cn_02_051` 第 23 条 | `ForeignRelationsTasksRegimesGuarantees.lean:377` (p.1) | 逐字一致 | `S051.lean:49` | `art23_common_values_iff` |
| `cn_02_051` 第 24 条 | `ForeignRelationsTasksRegimesGuarantees.lean:440` (p.1) | 逐字一致 | `S051.lean:50` | `art24_civilization_iff` |
| `cn_02_051` 第 25 条 | `ForeignRelationsTasksRegimesGuarantees.lean:474` (p.1) | 逐字一致 | `S051.lean:51` | `art25_climate_iff` |
| `cn_02_051` 第 26 条 | `ForeignRelationsTasksRegimesGuarantees.lean:513` (p.1) | 逐字一致 | `S051.lean:52` | `art26_protectionism_violates_policy` |
| `cn_02_051` 第 27 条 | `ForeignRelationsTasksRegimesGuarantees.lean:557` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:587` (p.3), `ForeignRelationsTasksRegimesGuarantees.lean:595` (p.2) | 逐字一致 | `S051.lean:53`, `S051.lean:55`, `S051.lean:54` | `art27_aid_redlines_iff`, `art27_political_condition_bars_aid` |
| `cn_02_051` 第 28 条 | `ForeignRelationsTasksRegimesGuarantees.lean:640` (p.1) | 逐字一致 | `S051.lean:56` | `art28_domain_exchange_iff` |
| `cn_02_051` 第 29 条 | `ForeignRelationsTasksRegimesGuarantees.lean:691` (p.1) | 逐字一致 | `S051.lean:57` | `art29_rule_of_law_iff` |
| `cn_02_051` 第 32 条 | `ForeignRelationsTasksRegimesGuarantees.lean:730` (p.1) | 逐字一致 | `S051.lean:62` | `art32_enforcement_iff` |
| `cn_02_051` 第 34 条 | `ForeignRelationsTasksRegimesGuarantees.lean:777` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:784` (p.2) | 逐字一致 | `S051.lean:66`, `S051.lean:67` | `art34_one_china_required_for_diplomatic_ties`, `art34_outcomes_iff` |
| `cn_02_051` 第 36 条 | `ForeignRelationsTasksRegimesGuarantees.lean:819` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:824` (p.2) | 逐字一致 | `S051.lean:71`, `S051.lean:72` | `art36_basis_reading_disagree` |
| `cn_02_051` 第 37 条 | `ForeignRelationsTasksRegimesGuarantees.lean:953` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:960` (p.2) | 逐字一致 | `S051.lean:73`, `S051.lean:74` | `art37_protection_iff` |
| `cn_02_051` 第 38 条 | `ForeignRelationsTasksRegimesGuarantees.lean:990` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:1049` (p.2), `ForeignRelationsTasksRegimesGuarantees.lean:1052` (p.3) | 逐字一致 / 分句/标点归一 | `S051.lean:75`, `S051.lean:76`, `S051.lean:77` | `art38_para3_compliance_iff`, `art38_para2_subject_asymmetry` |
| `cn_02_051` 第 39 条 | `ForeignRelationsTasksRegimesGuarantees.lean:1108` (p.2), `ForeignRelationsTasksRegimesGuarantees.lean:1115` (p.1), `ForeignRelationsTasksRegimesGuarantees.lean:1118` (p.3) | 逐字一致 | `S051.lean:79`, `S051.lean:78`, `S051.lean:80` | `art39_cooperation_iff` |
| `cn_02_051` 第 40 条 | `ForeignRelationsTasksRegimesGuarantees.lean:1147` (p.1) | 逐字一致 | `S051.lean:81` | `art40_guarantee_iff` |
| `cn_02_051` 第 41 条 | `ForeignRelationsTasksRegimesGuarantees.lean:1175` (p.1) | 逐字一致 | `S051.lean:82` | `art41_funding_iff` |
| `cn_02_051` 第 42 条 | `ForeignRelationsTasksRegimesGuarantees.lean:1205` (p.1) | 逐字一致 | `S051.lean:83` | `art42_talent_iff` |
| `cn_02_051` 第 43 条 | `ForeignRelationsTasksRegimesGuarantees.lean:1261` (p.1) | 逐字一致 | `S051.lean:84` | `art43_public_support_iff` |
| `cn_02_051` 第 44 条 | `ForeignRelationsTasksRegimesGuarantees.lean:1287` (p.1) | 逐字一致 | `S051.lean:85` | `art44_comm_iff` |
| `cn_02_051` 第 45 条 | `CentralBankImmunityAndCrossStatute.lean:145` (p.1) | 逐字一致 | `S051.lean:86` | 跨条/跨法引证（不重复登记） |
| `cn_02_020` 第 1 条 | `TreatyProcedureFull.lean:73` (p.1) | 逐字一致 | `S020.lean:15` | `art1_basis_iff` |
| `cn_02_020` 第 2 条 | `TreatyProcedureFull.lean:131` (p.1) | 逐字一致 | `S020.lean:16` | `art2_all_three_categories_in_scope` |
| `cn_02_020` 第 3 条 | `TreatyProcedureFull.lean:202` (p.1), `TreatyProcedureFull.lean:207` (p.2), `TreatyProcedureFull.lean:210` (p.3), `TreatyProcedureFull.lean:213` (p.4) | 逐字一致 | `S020.lean:17`, `S020.lean:18`, `S020.lean:19`, `S020.lean:20` | `art3_president_requires_npcsc_decision`, `art3_npcsc_decides_not_ratifies_directly` |
| `cn_02_020` 第 4 条 | `TreatyProcedureFull.lean:353` (p.1) | 引导句+镜像分项 | `S020.lean:21` | `art4_name_permitted_iff` |
| `cn_02_020` 第 6 条 | `TreatyProcedureFull.lean:393` (p.1), `TreatyProcedureFull.lean:492` (p.2) | 引导句+镜像分项 | `S020.lean:24`, `S020.lean:25` | `art6_item4_negotiate_only_asymmetry` |
| `cn_02_020` 第 10 条 | `TreatyProcedureFull.lean:704` (p.2), `TreatyProcedureFull.lean:767` (p.1) | 逐字一致 | `S020.lean:34`, `S020.lean:33` | `art10_effective_iff` |
| `cn_02_020` 第 11 条 | `TreatyProcedureFull.lean:881` (p.1), `TreatyProcedureFull.lean:888` (p.2) | 逐字一致 / 引导句+镜像分项 | `S020.lean:35`, `S020.lean:36` | `art11_item1_requires_npcsc_and_fm_signature`, `art11_unknown_scope_never_collapses_to_state_council_track` |
| `cn_02_020` 第 13 条 | `TreatyProcedureFull.lean:985` (p.1), `TreatyProcedureFull.lean:1054` (p.2) | 分句/标点归一 / 逐字一致 | `S020.lean:39`, `S020.lean:40` | `art13_single_language_barred_for_general_bilateral_treaty` |
| `cn_02_020` 第 14 条 | `TreatyProcedureFull.lean:1156` (p.1) | 分句/标点归一 | `S020.lean:41` | `art14_omits_other_treaty_nature_custodian` |
| `cn_02_020` 第 15 条 | `TreatyProcedureFull.lean:1272` (p.1) | 分句/标点归一 | `S020.lean:42` | `art15_gazette_iff` |
| `cn_02_020` 第 16 条 | `TreatyProcedureFull.lean:1319` (p.1) | 逐字一致 | `S020.lean:43` | `art16_compilation_exclusive_to_mfa` |
| `cn_02_020` 第 17 条 | `TreatyProcedureFull.lean:1344` (p.1), `TreatyProcedureFull.lean:1349` (p.2) | 逐字一致 | `S020.lean:44`, `S020.lean:45` | `art17_un_registration_exclusive_to_mfa` |
| `cn_02_020` 第 18 条 | `TreatyProcedureFull.lean:1434` (p.1) | 逐字一致 | `S020.lean:46` | `art18_io_treaty_iff` |
| `cn_02_020` 第 19 条 | `TreatyProcedureFull.lean:1468` (p.1) | 逐字一致 | `S020.lean:47` | `art19_art12_acceptance_exit_bypasses_npcsc` |
| `cn_02_020` 第 20 条 | `TreatyProcedureFull.lean:1557` (p.1) | 逐字一致 | `S020.lean:48` | `art20_impl_reg_iff` |
| `cn_02_020` 第 21 条 | `TreatyProcedureFull.lean:1586` (p.1) | 逐字一致 | `S020.lean:49` | `art21_effective_boundary` |
| `cn_02_048` 第 1 条 | `AntiForeignSanctionsComplement.lean:65` (p.1) | 逐字一致 | `S048.lean:15` | `art1_purpose_iff` |
| `cn_02_048` 第 2 条 | `AntiForeignSanctionsComplement.lean:102` (p.1) | 逐字一致 | `S048.lean:16` | `art2_principle_iff` |
| `cn_02_048` 第 7 条 | `AntiForeignSanctionsComplement.lean:149` (p.1) | 逐字一致 | `S048.lean:22` | `art7_finality_iff`, `art7_excludes_art8_and_art11p2` |
| `cn_02_048` 第 9 条 | `AntiForeignSanctionsComplement.lean:214` (p.1) | 逐字一致 | `S048.lean:24` | `art9_publication_iff` |
| `cn_02_048` 第 10 条 | `AntiForeignSanctionsComplement.lean:308` (p.1), `AntiForeignSanctionsComplement.lean:315` (p.2) | 逐字一致 | `S048.lean:25`, `S048.lean:26` | `art10_coordination_iff` |
| `cn_02_048` 第 11 条 | `AntiForeignSanctionsComplement.lean:439` (p.1) | 逐字一致 | `S048.lean:27` | 跨条/跨法引证（不重复登记） |
| `cn_02_048` 第 13 条 | `AntiForeignSanctionsComplement.lean:355` (p.1) | 逐字一致 | `S048.lean:31` | `art13_local_norm_barred`, `art13_authorized_iff` |
| `cn_02_048` 第 14 条 | `AntiForeignSanctionsComplement.lean:432` (p.1) | 逐字一致 | `S048.lean:32` | `art14_territorial_reading_disagree` |
| `cn_02_048` 第 15 条 | `AntiForeignSanctionsComplement.lean:522` (p.1) | 逐字一致 | `S048.lean:33` | `art15_finality_reading_disagree` |
| `cn_02_048` 第 16 条 | `AntiForeignSanctionsComplement.lean:767` (p.1) | 逐字一致 | `S048.lean:34` | `art16_effective_boundary` |
| `cn_02_038` 第 4 条 | `CentralBankImmunityAndCrossStatute.lean:59` (p.1) | 逐字一致 | `S038.lean:19` | `cn02038_art4_effective_boundary`, `cn02038_art4_temporal_applicable_iff` |
