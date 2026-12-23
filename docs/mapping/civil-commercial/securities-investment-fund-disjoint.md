## 《中华人民共和国证券投资基金法》未认领条款全量增补实质语义映射（共 141 条）

- **法律标识与版本**：《中华人民共和国证券投资基金法》（`cn_03_018`，2012 年 12 月 28 日第十一届全国人民代表大会常务委员会第三十次会议修订，2015 年 4 月 24 日第十二届全国人民代表大会常务委员会第十四次会议修正并施行，版别键 `2015-04-24`）。
- **覆盖范围与零重叠边界**：完整建模全法 154 条中尚未覆盖亦未被在途社区 PR 认领的全部 **141 条**实质条文（第 1–57、61–71、74–82、88–118、120–128、131–154 条）。以下 13 条严格排除、保持零重叠与零冲突：
  - 仓库既有模块已覆盖 8 条：第 58–60 条（`SecuritiesFunds/PublicOffering.lean`）、第 83–86 条（`SecuritiesFunds/HolderMeeting.lean`）、第 119 条（`Findings`）；
  - 社区在途 PR 覆盖 5 条：第 72、73、87、129、130 条。
- **共用约定与内核保障**：全部未查明事实保持 `Organization.FactStatus.undetermined` 绝不塌缩为否定；全部法定自然日/月/年期限基于 `CnLaw.TimePeriod.Ymd` 失败关闭计算；全部注册资本、募集门槛、净值计价、清偿顺位与行政罚款采用人民币整数“分”与无除法交叉相乘；不声明全仓唯一 `Edition.Family`（统一采用 `LawSource.SourceText.inEdition` 精确绑定版别），确保与其他在途 PR 任意顺序零冲突合入。

### 模块与条款总览

| 语义模块 | 覆盖条款 | 核心建模内容与代表定理 |
|---|---|---|
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/Common.lean` | 共用辅助原语 | `fsImplies`、`fsAny`、`fsIf`、`fsOfOptionBool`、强 Kleene 三值双向充要引理、`calendarDaysBetween?`、`withinCalendarDays`、`meetsAdvanceNoticeDays`、`withinCalendarMonths`、`withinCalendarYears`、`hasReachedCalendarYears`、`onOrAfterEffectiveDate`、`inFineRange`、`dualTierFineValid` |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/GeneralProvisions.lean` | 第 1–11 条（11 条） | 立法宗旨、境内募集适用域与《信托法》/《证券法》补漏顺位（`art2_scope_and_fallback_iff`）、公募按份额 vs 私募合同约定收益风险二分（`art3_rights_and_risk_iff`）、第 5–7 条基金财产独立性与出资额封顶/清算破产隔离/双向抵销禁止/强制执行隔离（`art5_independence_iff`、`art6_setoff_prohibition_iff`、`art7_enforcement_immunity_iff`）、税收代扣代缴、忠实勤勉与审慎经营、行业协会设立与证监会及派出机构授权监管 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/FundManagers.lean` | 第 12–31 条（20 条） | 一般/公募管理人主体资格二分、第 13 条公募公司八项条件（实缴货币注册资本 ≥ 1 亿元人民币及主要股东最近 3 自然年无违法 `art13_establishment_iff`）、第 14 条设立 6 自然月与 ≥ 5% 股权/实控人/重大事项 60 自然日审批（将公司是否获准实施变更 `changeImplementationPermitted` 与证监会 60 日决定、通知及驳回说明理由程序合规 `changeAgencyProcedureCompliant` 显式分离，`art14_approval_timelines_iff`、`art14_change_review_iff`、`art14_denial_reason_and_five_percent_witnesses`）、第 15 条六类任职禁止（破产吊销未逾 5 自然年）、第 16 条 3 自然年经历及高管额外从业资格非对称（`art16_officer_qualifications_iff`）、第 17–22 条投资申报/竞业禁止/十二项职责/八项禁令/持有人利益优先/风险准备金优先赔付守恒（`art22_risk_reserve_iff_and_conservation`）、第 23–27 条股东限权/违规两步监管与验收后 3 日解除/边控冻结、第 28–31 条职责终止/6 自然月承接/离任审计/私募规范授权 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/FundCustodians.lean` | 第 32–43 条（12 条） | 第 32 条商业银行（证监会会同国务院银行业监管机构联合核准）vs 其他金融机构（证监会单独核准）双轨核准（`art32_custodian_approval_iff`）、八项托管条件、第 34 条专门托管部门人员准用第 15/17/18 条与高管准用第 16 条二分（`art34_cross_reference_iff`）、第 35 条管理人托管人彻底隔离、十一项托管职责、第 37 条违法指令未生效拒执 vs 已生效通知报告双轨（`art37_instruction_handling_iff`）、准用第 20/22 条、第 39–43 条两步监管及 3 日解除/连续 3 自然年未开展业务取消资格/职责终止/6 自然月承接与离任审计 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/OperationAndPublicOffering.lean` | 第 44–57 条（14 条） | 封闭式与开放式定义及互斥证明（`art45_closed_and_open_mutually_exclusive`）、持有人七项权利及信息查阅权公私募二分（`art46_holder_rights_iff`）、持有人大会与日常机构职权及禁干涉投资红线、第 50 条公开募集法定界定（向特定对象累计超过 200 人 `art50_public_offering_iff`）、注册六文件/合同十七项/招募书九项/6 自然月审查、第 56 条发售 3 日前公布双候选精确分歧（`art56_advance_3days_candidates_disagree_iff`、`art56_advance_3days_disagreement_witness`）、第 57 条 6 自然月内募集及超期备案/重新注册双分流 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/TradingAndDisclosure.lean` | 第 61–71、74–77 条（15 条） | 第 62 条上市交易五项条件（合同期 ≥ 5 自然年、募资 ≥ 2 亿元、持有人 ≥ 1000 人 `art62_listing_conditions_iff`）、上市规则批准与终止上市四类事由、第 66 条默认每工作日办理 vs 合同另约须按约履行（履行待查保留待核）及申购/赎回“成立 vs 生效”双阶段区分（`art66_formation_effectiveness_iff`、`art66_contract_schedule_regression`）、第 67 条按时付赎回款与三类法定例外及独立当日报备义务（纳入整体合规判断且保留无例外按时支付正例 `art67_redemption_payment_iff`、`art67_same_day_filing_regression`）、第 68 条依证监会配套口径核定合格流动性资产与计算基数并支持特殊品种豁免的通用比例检验（直接机器证明与既有《运作管理办法》第 28 条 `SecuritiesFunds/InvestmentLimits.lean` 基金资产净值 5%、现金及一年内到期政府债券口径完全对齐 `art68_liquidity_reserve_iff`、`art68_measures_art28_alignment_and_boundaries`）、第 69 条申赎价格整数分加减与失败关闭、第 70 条净值计价错误 0.5% 公告备案门槛及双候选精确分歧（`art70_half_percent_candidates_disagree_iff`、`art70_half_percent_disagreement_witness`）、第 71 条资产组合投资与第 74–77 条信息披露质量/时效/十一类范围/五项禁令 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ContractChangeAndPrivateFunds.lean` | 第 78–82、88–96 条（14 条） | 转换运作方式或合并、第 79 条封闭式扩募延期四条件（最近 2 自然年无行政/刑事处罚）、第 80 条合同终止四事由（6 自然月无承接）、清算组程序与第 82 条剩余财产按份额比例分配精确界定理（`art82_distribution_bounds`）、第 88–96 条私募默认托管与合同另约例外/协会登记/未经登记禁称“基金”/禁向非合格投资者募集及公众推介/私募合同十一项及转让合规/第 93 条无限连带责任私募差额守恒（`art93_unlimited_joint_iff_and_conservation`）/募集完毕备案与投资标的/按约提供信息/私募核准转公募 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ServiceProvidersAndAssociation.lean` | 第 97–118 条（22 条） | 公募七类服务机构注册备案准入、销售风险揭示与适当性匹配、支付安全及时划付、第 100 条结算资金与份额破产强执隔离及禁挪用、第 101 条管理人/托管人委托代办范围及法定责任不因委托免除（`art101_delegation_non_exemption_iff`）、第 102 条份额质权登记设立与销户起不少于 20 自然年数据保存（`art102_registration_retention_iff`）、投顾/评价/IT/律所会所连带赔偿（`art106_intermediary_liability_iff`）/灾备保密、第 108–111 条协会强制与自愿入会二分/治理/章程/八项职责、第 112–118 条证监会职责/七项执法措施（主要负责人批准与 15+15 交易日上限 `art113_enforcement_measures_iff`）/不少于 2 人双人执法/廉洁/配合/刑案移送/旋转门禁止 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/LegalLiabilityCore.lean` | 第 120–128、131–137 条（16 条） | 第 120 条违反第 17 条双款处罚、第 121/123/124/125/133/135 条 100 万元分界 1–5 倍 vs 10 万–100 万元双档及责任人员追责（含第 123 条第 2 款侵占挪用所得归入基金财产及法定例外 `art123_penalty_and_disgorgement_iff`）、第 122 条分账处罚、第 126/132 条裁量“可以处罚”上限边界、第 127 条擅自公募返本付息与所募金额 1%–5% 精确交叉相乘罚款（`art127_penalty_iff`）、第 128 条 50 万元分界双档、第 131/134/137 条信披/私募未备案/误导销售罚则与第 136 条 30 万元分界双档 |
| `CnLaw/Semantics/CivilCommercial/SecuritiesFunds/LegalLiabilityAndSupplementary.lean` | 第 138–154 条（17 条） | 第 138–139 条支付违规与挪用罚则、第 140 条登记机构两款严格分级责任（条件停业 vs 必令停业 `art140_registrar_penalties_iff`）、第 141–142/144 条投顾评价/IT/灾备泄密罚则、第 143 条会所律所 1–5 倍业务收入罚款及零收入无固定兜底档边界（`art143_zero_revenue_positive_fine_rejected`）、第 145 条民事赔偿各自担责 vs 共同行为连带责任（`art145_civil_liability_iff`）、第 146–149 条行政处分/非暴力治安处罚/市场禁入/刑责衔接、第 150 条民事赔偿优先清偿瀑布守恒（`art150_waterfall_conservation_and_priority`）及是否涵盖没收违法所得双候选精确分歧（`art150_confiscation_priority_candidates_disagree_iff`）、第 151 条固有财产承担与罚没款上缴国库、第 152–154 条 QDII/QFII 批准/公司型合伙型基金适用与 2013-06-01 施行日期边界 |

### 关键待复核边界与开放候选解释

1. **第 56 条第 1 款“发售的三日前”计日边界（`interpretiveGap` 开放候选 `.unverified`）**：`art56Advance3DaysInclusiveCandidate`（`d ≥ 3`）与 `art56Advance3DaysStrictCandidate`（`d > 3`）由 `art56_advance_3days_candidates_disagree_iff` 与 `art56_advance_3days_disagreement_witness` 证成当且仅当公历日距恰为 3 日时分歧。
2. **第 70 条第 1 款净值计价错误“达到百分之零点五”边界（`interpretiveGap` 开放候选 `.unverified`）**：`art70HalfPercentInclusiveCandidate`（`nav ≤ 200 * err`）与 `art70HalfPercentStrictCandidate`（`nav < 200 * err`）由 `art70_half_percent_candidates_disagree_iff` 证成在正净值域当且仅当 `nav = 200 * err` 时分歧。
3. **第 143 条会计师事务所/律师事务所无固定兜底罚款档边界（待法学复核线索）**：对比同章第 121、123–125、128、133、135–136、139 条均设有“没有违法所得或者违法所得不足 X 万元的，处固定区间罚款”，第 143 条仅规定“并处业务收入一倍以上五倍以下罚款”；`art143_zero_revenue_positive_fine_rejected` 忠实证明零业务收入情形下任何正数机构罚款均落出 `1x..5x` 区间，交由法学专家定性。
4. **第 150 条民事赔偿优先清偿是否涵盖“没收违法所得”（`interpretiveGap` 开放候选 `.unverified`）**：对比第 150 条明文仅写“罚款、罚金”与第 151 条第 2 款并列写“罚款、罚金和没收的违法所得”，`art150LiteralFinesOnlyCandidate`（`0 < finesDue ∧ assets < civilDue + finesDue`）与 `art150SystematicIncludesConfiscationCandidate`（`assets < civilDue + finesDue + confiscationDue`）均非恒真恒假，在 `(finesDue = 0 ∨ civilDue + finesDue ≤ assets) ∧ assets < civilDue + finesDue + confiscationDue` 域精确分歧（`art150_confiscation_priority_candidates_disagree_iff`、`art150_confiscation_priority_disagreement_witness`）。
5. **第 154 条历史留存原施行日（非立法瑕疵）**：2015 年 4 月 24 日修正决定自公布之日起施行，修正后文本第 154 条仍保留 2012 年修订原施行日“本法自2013年6月1日起施行”；模型忠实刻画 `2013-06-01` 边界并显性标注 2015 年修正条文效力区别。

### 全部 141 条 / 200 处引文与仓内 `S018` 分层比对及差异说明

- **200 处引文可复现计数口径**：统计 9 个专题模块中全部 `LawSource.SourceText.inEdition` 原文字面量（`Common.lean` 0 处）：`ContractChangeAndPrivateFunds.lean` 19 + `FundCustodians.lean` 17 + `FundManagers.lean` 30 + `GeneralProvisions.lean` 18 + `LegalLiabilityAndSupplementary.lean` 22 + `LegalLiabilityCore.lean` 18 + `OperationAndPublicOffering.lean` 26 + `ServiceProvidersAndAssociation.lean` 27 + `TradingAndDisclosure.lean` 23 = **200 处**。
- **仓内 `S018` 分层核验与显性差异清单**：全部 200 处引文源自现行官方全文及固定镜像 `lexifina/china-law@8cfb75cfc5/法律/证券投资基金法`（`corpus/catalog/mirror_8cfb75c.json`，`sha256: e72bf4ccf175c48c...`），经程序逐条与仓内 `CnLawNational/N/CivilCommercial/S018/Part001.lean`（`L8–L135`）及 `Part002.lean`（`L8–L98`）比对，分层结果如下：
  1. **逐字完全一致 125 处**：与仓内 `S018` 的 `quote` 字段（单条或同款多规范拼接）零字符差异。
  2. **标点与排版归一（零字差）25 处**：包括 `S018` 省略句末句号 8 处（第 65、66(1)、67(2)–(3)、69、70(2)、71(1)–(2) 条）、多规范拆分省略句间标点 15 处（含复审提及的 `TradingAndDisclosure.lean:607`、`:704`、`:723` 第 70 条第 1 款 ↔ `S018/Part001.lean:114`，以及第 61、63、66(2)–(3)、68、100(2)、101、102(3)、103、104、107、108(2) 条）及换行排版差异 2 处（第 13 条 `FundManagers.lean:84`、第 77 条 `TradingAndDisclosure.lean:875`）。
  3. **首句逐字一致 + 责任人员第二句载于骨架结构化字段 13 处**：`S018/Part002.lean` 在第十四章罚则中系统性地将机构处罚首句写入 `quote` 字段，而将第二句“对直接负责的主管人员和其他直接责任人员给予警告，并处……”拆分存储于 `what` 与 `amt` 结构化字段；模型完整保留官方原文双句，覆盖第 133 条（`LegalLiabilityCore.lean:544` ↔ `Part002.lean:74`）、**第 134 条**（`LegalLiabilityCore.lean:586` ↔ `Part002.lean:75`）、第 135 条（`:624` ↔ `:76`）、**第 136 条**（`LegalLiabilityCore.lean:668` ↔ `Part002.lean:77`）、第 137 条（`:712` ↔ `:78`）、第 138–142 条（`LegalLiabilityAndSupplementary.lean:36, :78, :133, :154, :202, :243` ↔ `Part002.lean:79–84`）、**第 143 条**（`LegalLiabilityAndSupplementary.lean:285` ↔ `Part002.lean:85`）及第 144 条（`:335` ↔ `:86`）共 13 处。
  4. **骨架导语逐字 + 分项载于 `cond`/固定镜像 24 处**及**含骨架核定句完整条款 13 处**（第 121–124、126、97、106 条系 `S018` 将法定主体拆入 `who` 字段而 `quote` 从谓词起算；第 39、46–48、64 条系 `S018` 省分项/导语，完整文本核自固定镜像）。

| 条号 | 模型引文行号 | 仓内 `S018` 行号与核验分层 |
| --- | --- | --- |
| 第 1 条 | `GeneralProvisions.lean`: `L33` | `S018/Part001.lean:8`（1 处：骨架逐字完全一致） |
| 第 2 条 | `GeneralProvisions.lean`: `L71` | `S018/Part001.lean:9`（1 处：骨架逐字完全一致） |
| 第 3 条 | `GeneralProvisions.lean`: `L133`/`L143`/`L146` | `S018/Part001.lean:10`、`S018/Part001.lean:11`、`S018/Part001.lean:12`（3 处：骨架逐字完全一致） |
| 第 4 条 | `GeneralProvisions.lean`: `L180` | `S018/Part001.lean:13`（1 处：骨架逐字完全一致） |
| 第 5 条 | `GeneralProvisions.lean`: `L218`/`L230`/`L233`/`L236` | `S018/Part001.lean:14`、`S018/Part001.lean:15`、`S018/Part001.lean:16`、`S018/Part001.lean:17`（4 处：骨架逐字完全一致） |
| 第 6 条 | `GeneralProvisions.lean`: `L276` | `S018/Part001.lean:18`（1 处：骨架逐字完全一致） |
| 第 7 条 | `GeneralProvisions.lean`: `L305` | `S018/Part001.lean:19`（1 处：骨架逐字完全一致） |
| 第 8 条 | `GeneralProvisions.lean`: `L335` | `S018/Part001.lean:20`（1 处：骨架逐字完全一致） |
| 第 9 条 | `GeneralProvisions.lean`: `L372`/`L384`/`L387` | `S018/Part001.lean:21`、`S018/Part001.lean:22`、`S018/Part001.lean:23`（3 处：骨架逐字完全一致） |
| 第 10 条 | `GeneralProvisions.lean`: `L426` | `S018/Part001.lean:24`（1 处：骨架逐字完全一致） |
| 第 11 条 | `GeneralProvisions.lean`: `L457` | `S018/Part001.lean:25`（1 处：骨架逐字完全一致） |
| 第 12 条 | `FundManagers.lean`: `L40`/`L49` | `S018/Part001.lean:26`、`S018/Part001.lean:27`（2 处：骨架逐字完全一致） |
| 第 13 条 | `FundManagers.lean`: `L84` | `S018/Part001.lean:28`（1 处：换行排版归一（零字差）） |
| 第 14 条 | `FundManagers.lean`: `L177`/`L197` | `S018/Part001.lean:29`、`S018/Part001.lean:30`（1×骨架逐字完全一致；1×骨架同款多规范拼接逐字一致） |
| 第 15 条 | `FundManagers.lean`: `L323` | `S018/Part001.lean:31`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 16 条 | `FundManagers.lean`: `L383` | `S018/Part001.lean:32`（1 处：骨架逐字完全一致） |
| 第 17 条 | `FundManagers.lean`: `L425`/`L435` | `S018/Part001.lean:33`、`S018/Part001.lean:34`（2 处：骨架逐字完全一致） |
| 第 18 条 | `FundManagers.lean`: `L464` | `S018/Part001.lean:35`（1 处：骨架逐字完全一致） |
| 第 19 条 | `FundManagers.lean`: `L499` | `S018/Part001.lean:36`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 20 条 | `FundManagers.lean`: `L543` | `S018/Part001.lean:37`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 21 条 | `FundManagers.lean`: `L581`/`L590`/`L593` | `S018/Part001.lean:38`、`S018/Part001.lean:39`、`S018/Part001.lean:40`（3 处：骨架逐字完全一致） |
| 第 22 条 | `FundManagers.lean`: `L629`/`L640` | `S018/Part001.lean:41`、`S018/Part001.lean:42`（2 处：骨架逐字完全一致） |
| 第 23 条 | `FundManagers.lean`: `L682`/`L696`/`L699` | `S018/Part001.lean:43`、`S018/Part001.lean:44`、`S018/Part001.lean:45`（1×骨架导语逐字+分项载于 cond/固定镜像；2×骨架逐字完全一致） |
| 第 24 条 | `FundManagers.lean`: `L755`/`L768` | `S018/Part001.lean:46`、`S018/Part001.lean:47`（1×骨架导语逐字+分项载于 cond/固定镜像；1×骨架同款多规范拼接逐字一致） |
| 第 25 条 | `FundManagers.lean`: `L804` | `S018/Part001.lean:48`（1 处：骨架逐字完全一致） |
| 第 26 条 | `FundManagers.lean`: `L825` | `S018/Part001.lean:49`（1 处：骨架逐字完全一致） |
| 第 27 条 | `FundManagers.lean`: `L849` | `S018/Part001.lean:50`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 28 条 | `FundManagers.lean`: `L876` | `S018/Part001.lean:51`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 29 条 | `FundManagers.lean`: `L905`/`L916` | `S018/Part001.lean:52`、`S018/Part001.lean:53`（2 处：骨架同款多规范逐字一致） |
| 第 30 条 | `FundManagers.lean`: `L948` | `S018/Part001.lean:54`（1 处：骨架逐字完全一致） |
| 第 31 条 | `FundManagers.lean`: `L977` | `S018/Part001.lean:55`（1 处：骨架逐字完全一致） |
| 第 32 条 | `FundCustodians.lean`: `L33`/`L45` | `S018/Part001.lean:56`、`S018/Part001.lean:57`（1×骨架逐字完全一致；1×骨架同款多规范逐字一致） |
| 第 33 条 | `FundCustodians.lean`: `L80` | `S018/Part001.lean:58`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 34 条 | `FundCustodians.lean`: `L120`/`L129` | `S018/Part001.lean:59`、`S018/Part001.lean:60`（2 处：骨架逐字完全一致） |
| 第 35 条 | `FundCustodians.lean`: `L159` | `S018/Part001.lean:61`（1 处：骨架逐字完全一致） |
| 第 36 条 | `FundCustodians.lean`: `L195` | `S018/Part001.lean:62`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 37 条 | `FundCustodians.lean`: `L240`/`L252` | `S018/Part001.lean:63`、`S018/Part001.lean:64`（2 处：骨架逐字完全一致） |
| 第 38 条 | `FundCustodians.lean`: `L285` | `S018/Part001.lean:65`（1 处：骨架逐字完全一致） |
| 第 39 条 | `FundCustodians.lean`: `L320`/`L333` | `S018/Part001.lean:66`、`S018/Part001.lean:67`（1×含骨架核定句+分项/前后句（核自固定镜像）；1×骨架同款多规范逐字一致） |
| 第 40 条 | `FundCustodians.lean`: `L371` | `S018/Part001.lean:68`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 41 条 | `FundCustodians.lean`: `L415` | `S018/Part001.lean:69`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 42 条 | `FundCustodians.lean`: `L444`/`L455` | `S018/Part001.lean:70`、`S018/Part001.lean:71`（2 处：骨架同款多规范逐字一致） |
| 第 43 条 | `FundCustodians.lean`: `L487` | `S018/Part001.lean:72`（1 处：骨架逐字完全一致） |
| 第 44 条 | `OperationAndPublicOffering.lean`: `L32` | `S018/Part001.lean:73`（1 处：骨架逐字完全一致） |
| 第 45 条 | `OperationAndPublicOffering.lean`: `L61`/`L71`/`L74` | `S018/Part001.lean:74`、`S018/Part001.lean:75`、`S018/Part001.lean:76`（2×骨架逐字完全一致；1×骨架同款多规范逐字一致） |
| 第 46 条 | `OperationAndPublicOffering.lean`: `L126`/`L136` | `S018/Part001.lean:77`、`S018/Part001.lean:78`（1×含骨架核定句+分项/前后句（核自固定镜像）；1×骨架同款多规范逐字一致） |
| 第 47 条 | `OperationAndPublicOffering.lean`: `L170` | `S018/Part001.lean:79`（1 处：含骨架核定句+分项/前后句（核自固定镜像）） |
| 第 48 条 | `OperationAndPublicOffering.lean`: `L209`/`L220` | `S018/Part001.lean:80`、`S018/Part001.lean:81`（1×含骨架核定句+分项/前后句（核自固定镜像）；1×骨架逐字完全一致） |
| 第 49 条 | `OperationAndPublicOffering.lean`: `L252` | `S018/Part001.lean:82`（1 处：骨架逐字完全一致） |
| 第 50 条 | `OperationAndPublicOffering.lean`: `L292`/`L303`/`L306` | `S018/Part001.lean:83`、`S018/Part001.lean:84`、`S018/Part001.lean:85`（1×骨架同款多规范逐字一致；2×骨架逐字完全一致） |
| 第 51 条 | `OperationAndPublicOffering.lean`: `L345` | `S018/Part001.lean:86`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 52 条 | `OperationAndPublicOffering.lean`: `L380` | `S018/Part001.lean:87`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 53 条 | `OperationAndPublicOffering.lean`: `L421` | `S018/Part001.lean:88`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 54 条 | `OperationAndPublicOffering.lean`: `L452` | `S018/Part001.lean:89`（1 处：骨架逐字完全一致） |
| 第 55 条 | `OperationAndPublicOffering.lean`: `L485`/`L492` | `S018/Part001.lean:90`、`S018/Part001.lean:91`（2 处：骨架逐字完全一致） |
| 第 56 条 | `OperationAndPublicOffering.lean`: `L518`/`L528`/`L531`/`L555`/`L574` | `S018/Part001.lean:92`、`S018/Part001.lean:93`、`S018/Part001.lean:94`（5 处：骨架逐字完全一致） |
| 第 57 条 | `OperationAndPublicOffering.lean`: `L631`/`L644` | `S018/Part001.lean:95`、`S018/Part001.lean:96`（2 处：骨架同款多规范逐字一致） |
| 第 61 条 | `TradingAndDisclosure.lean`: `L35` | `S018/Part001.lean:101`（1 处：多规范衔接标点归一（零字差）） |
| 第 62 条 | `TradingAndDisclosure.lean`: `L64` | `S018/Part001.lean:102`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 63 条 | `TradingAndDisclosure.lean`: `L103` | `S018/Part001.lean:103`（1 处：多规范衔接标点归一（零字差）） |
| 第 64 条 | `TradingAndDisclosure.lean`: `L133` | `S018/Part001.lean:104`（1 处：含骨架核定句+分项/前后句（核自固定镜像）） |
| 第 65 条 | `TradingAndDisclosure.lean`: `L174` | `S018/Part001.lean:105`（1 处：句末标点归一（骨架省句号）） |
| 第 66 条 | `TradingAndDisclosure.lean`: `L211`/`L227`/`L230` | `S018/Part001.lean:106`、`S018/Part001.lean:107`、`S018/Part001.lean:108`（1×句末标点归一（骨架省句号）；2×多规范衔接标点归一（零字差）） |
| 第 67 条 | `TradingAndDisclosure.lean`: `L305`/`L320`/`L323` | `S018/Part001.lean:109`、`S018/Part001.lean:110`、`S018/Part001.lean:111`（1×骨架导语逐字+分项载于 cond/固定镜像；2×句末标点归一（骨架省句号）） |
| 第 68 条 | `TradingAndDisclosure.lean`: `L408` | `S018/Part001.lean:112`（1 处：多规范衔接标点归一（零字差）） |
| 第 69 条 | `TradingAndDisclosure.lean`: `L556` | `S018/Part001.lean:113`（1 处：句末标点归一（骨架省句号）） |
| 第 70 条 | `TradingAndDisclosure.lean`: `L607`/`L625`/`L704`/`L723` | `S018/Part001.lean:114`、`S018/Part001.lean:115`（3×多规范衔接标点归一（零字差）；1×句末标点归一（骨架省句号）） |
| 第 71 条 | `TradingAndDisclosure.lean`: `L766`/`L773` | `S018/Part001.lean:116`、`S018/Part001.lean:117`（2 处：句末标点归一（骨架省句号）） |
| 第 74 条 | `TradingAndDisclosure.lean`: `L797` | `S018/Part001.lean:121`（1 处：骨架逐字完全一致） |
| 第 75 条 | `TradingAndDisclosure.lean`: `L820` | `S018/Part001.lean:122`（1 处：骨架逐字完全一致） |
| 第 76 条 | `TradingAndDisclosure.lean`: `L845` | `S018/Part001.lean:123`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 77 条 | `TradingAndDisclosure.lean`: `L875` | `S018/Part001.lean:124`（1 处：换行排版归一（零字差）） |
| 第 78 条 | `ContractChangeAndPrivateFunds.lean`: `L32` | `S018/Part001.lean:125`（1 处：骨架逐字完全一致） |
| 第 79 条 | `ContractChangeAndPrivateFunds.lean`: `L57` | `S018/Part001.lean:126`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 80 条 | `ContractChangeAndPrivateFunds.lean`: `L110` | `S018/Part001.lean:127`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 81 条 | `ContractChangeAndPrivateFunds.lean`: `L151`/`L162`/`L165` | `S018/Part001.lean:128`、`S018/Part001.lean:129`、`S018/Part001.lean:130`（3 处：骨架逐字完全一致） |
| 第 82 条 | `ContractChangeAndPrivateFunds.lean`: `L197` | `S018/Part001.lean:131`（1 处：骨架逐字完全一致） |
| 第 88 条 | `ContractChangeAndPrivateFunds.lean`: `L252` | `S018/Part002.lean:17`（1 处：骨架逐字完全一致） |
| 第 89 条 | `ContractChangeAndPrivateFunds.lean`: `L273` | `S018/Part002.lean:18`（1 处：骨架逐字完全一致） |
| 第 90 条 | `ContractChangeAndPrivateFunds.lean`: `L295` | `S018/Part002.lean:19`（1 处：骨架逐字完全一致） |
| 第 91 条 | `ContractChangeAndPrivateFunds.lean`: `L323` | `S018/Part002.lean:20`（1 处：骨架逐字完全一致） |
| 第 92 条 | `ContractChangeAndPrivateFunds.lean`: `L360`/`L371` | `S018/Part002.lean:21`、`S018/Part002.lean:22`（1×骨架导语逐字+分项载于 cond/固定镜像；1×骨架逐字完全一致） |
| 第 93 条 | `ContractChangeAndPrivateFunds.lean`: `L413`/`L427` | `S018/Part002.lean:23`、`S018/Part002.lean:24`（1×骨架逐字完全一致；1×骨架导语逐字+分项载于 cond/固定镜像） |
| 第 94 条 | `ContractChangeAndPrivateFunds.lean`: `L468`/`L479` | `S018/Part002.lean:25`、`S018/Part002.lean:26`（2 处：骨架逐字完全一致） |
| 第 95 条 | `ContractChangeAndPrivateFunds.lean`: `L510` | `S018/Part002.lean:27`（1 处：骨架逐字完全一致） |
| 第 96 条 | `ContractChangeAndPrivateFunds.lean`: `L535` | `S018/Part002.lean:28`（1 处：骨架逐字完全一致） |
| 第 97 条 | `ServiceProvidersAndAssociation.lean`: `L33` | `S018/Part002.lean:29`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 98 条 | `ServiceProvidersAndAssociation.lean`: `L56` | `S018/Part002.lean:30`（1 处：骨架逐字完全一致） |
| 第 99 条 | `ServiceProvidersAndAssociation.lean`: `L79` | `S018/Part002.lean:31`（1 处：骨架逐字完全一致） |
| 第 100 条 | `ServiceProvidersAndAssociation.lean`: `L108`/`L118` | `S018/Part002.lean:32`、`S018/Part002.lean:33`（1×骨架同款多规范逐字一致；1×多规范衔接标点归一（零字差）） |
| 第 101 条 | `ServiceProvidersAndAssociation.lean`: `L153` | `S018/Part002.lean:34`（1 处：多规范衔接标点归一（零字差）） |
| 第 102 条 | `ServiceProvidersAndAssociation.lean`: `L197`/`L208`/`L211` | `S018/Part002.lean:35`、`S018/Part002.lean:36`、`S018/Part002.lean:37`（2×骨架同款多规范逐字一致；1×多规范衔接标点归一（零字差）） |
| 第 103 条 | `ServiceProvidersAndAssociation.lean`: `L243` | `S018/Part002.lean:38`（1 处：多规范衔接标点归一（零字差）） |
| 第 104 条 | `ServiceProvidersAndAssociation.lean`: `L270` | `S018/Part002.lean:39`（1 处：多规范衔接标点归一（零字差）） |
| 第 105 条 | `ServiceProvidersAndAssociation.lean`: `L296` | `S018/Part002.lean:40`（1 处：骨架同款多规范逐字一致） |
| 第 106 条 | `ServiceProvidersAndAssociation.lean`: `L331` | `S018/Part002.lean:41`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 107 条 | `ServiceProvidersAndAssociation.lean`: `L362` | `S018/Part002.lean:42`（1 处：多规范衔接标点归一（零字差）） |
| 第 108 条 | `ServiceProvidersAndAssociation.lean`: `L399`/`L408` | `S018/Part002.lean:43`、`S018/Part002.lean:44`（1×骨架逐字完全一致；1×多规范衔接标点归一（零字差）） |
| 第 109 条 | `ServiceProvidersAndAssociation.lean`: `L435`/`L441` | `S018/Part002.lean:45`、`S018/Part002.lean:46`（2 处：骨架逐字完全一致） |
| 第 110 条 | `ServiceProvidersAndAssociation.lean`: `L462` | `S018/Part002.lean:47`（1 处：骨架逐字完全一致） |
| 第 111 条 | `ServiceProvidersAndAssociation.lean`: `L486` | `S018/Part002.lean:48`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 112 条 | `ServiceProvidersAndAssociation.lean`: `L522` | `S018/Part002.lean:49`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 113 条 | `ServiceProvidersAndAssociation.lean`: `L562` | `S018/Part002.lean:50`（1 处：骨架导语逐字+分项载于 cond/固定镜像） |
| 第 114 条 | `ServiceProvidersAndAssociation.lean`: `L615` | `S018/Part002.lean:51`（1 处：骨架逐字完全一致） |
| 第 115 条 | `ServiceProvidersAndAssociation.lean`: `L645` | `S018/Part002.lean:52`（1 处：骨架逐字完全一致） |
| 第 116 条 | `ServiceProvidersAndAssociation.lean`: `L670` | `S018/Part002.lean:53`（1 处：骨架逐字完全一致） |
| 第 117 条 | `ServiceProvidersAndAssociation.lean`: `L692` | `S018/Part002.lean:54`（1 处：骨架逐字完全一致） |
| 第 118 条 | `ServiceProvidersAndAssociation.lean`: `L714` | `S018/Part002.lean:55`（1 处：骨架逐字完全一致） |
| 第 120 条 | `LegalLiabilityCore.lean`: `L47`/`L63` | `S018/Part002.lean:58`、`S018/Part002.lean:59`（2 处：骨架逐字完全一致） |
| 第 121 条 | `LegalLiabilityCore.lean`: `L105` | `S018/Part002.lean:60`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 122 条 | `LegalLiabilityCore.lean`: `L145` | `S018/Part002.lean:61`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 123 条 | `LegalLiabilityCore.lean`: `L195`/`L214` | `S018/Part002.lean:62`、`S018/Part002.lean:63`（2 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 124 条 | `LegalLiabilityCore.lean`: `L261` | `S018/Part002.lean:64`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 125 条 | `LegalLiabilityCore.lean`: `L306` | `S018/Part002.lean:65`（1 处：骨架逐字完全一致） |
| 第 126 条 | `LegalLiabilityCore.lean`: `L348` | `S018/Part002.lean:66`（1 处：含骨架核定句+主体/前后句（核自骨架结构化字段与固定镜像）） |
| 第 127 条 | `LegalLiabilityCore.lean`: `L382` | `S018/Part002.lean:67`（1 处：骨架逐字完全一致） |
| 第 128 条 | `LegalLiabilityCore.lean`: `L425` | `S018/Part002.lean:68`（1 处：骨架逐字完全一致） |
| 第 131 条 | `LegalLiabilityCore.lean`: `L468` | `S018/Part002.lean:72`（1 处：骨架逐字完全一致） |
| 第 132 条 | `LegalLiabilityCore.lean`: `L508` | `S018/Part002.lean:73`（1 处：骨架逐字完全一致） |
| 第 133 条 | `LegalLiabilityCore.lean`: `L544` | `S018/Part002.lean:74`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 134 条 | `LegalLiabilityCore.lean`: `L586` | `S018/Part002.lean:75`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 135 条 | `LegalLiabilityCore.lean`: `L624` | `S018/Part002.lean:76`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 136 条 | `LegalLiabilityCore.lean`: `L668` | `S018/Part002.lean:77`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 137 条 | `LegalLiabilityCore.lean`: `L712` | `S018/Part002.lean:78`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 138 条 | `LegalLiabilityAndSupplementary.lean`: `L36` | `S018/Part002.lean:79`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 139 条 | `LegalLiabilityAndSupplementary.lean`: `L78` | `S018/Part002.lean:80`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 140 条 | `LegalLiabilityAndSupplementary.lean`: `L133`/`L154` | `S018/Part002.lean:81`、`S018/Part002.lean:82`（2 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 141 条 | `LegalLiabilityAndSupplementary.lean`: `L202` | `S018/Part002.lean:83`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 142 条 | `LegalLiabilityAndSupplementary.lean`: `L243` | `S018/Part002.lean:84`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 143 条 | `LegalLiabilityAndSupplementary.lean`: `L285` | `S018/Part002.lean:85`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 144 条 | `LegalLiabilityAndSupplementary.lean`: `L335` | `S018/Part002.lean:86`（1 处：首句逐字+责任人员第二句载于骨架 what/amt 及固定镜像） |
| 第 145 条 | `LegalLiabilityAndSupplementary.lean`: `L384`/`L394` | `S018/Part002.lean:87`、`S018/Part002.lean:88`（1×骨架逐字完全一致；1×骨架同款多规范逐字一致） |
| 第 146 条 | `LegalLiabilityAndSupplementary.lean`: `L430` | `S018/Part002.lean:89`（1 处：骨架逐字完全一致） |
| 第 147 条 | `LegalLiabilityAndSupplementary.lean`: `L459` | `S018/Part002.lean:90`（1 处：骨架逐字完全一致） |
| 第 148 条 | `LegalLiabilityAndSupplementary.lean`: `L481` | `S018/Part002.lean:91`（1 处：骨架逐字完全一致） |
| 第 149 条 | `LegalLiabilityAndSupplementary.lean`: `L502` | `S018/Part002.lean:92`（1 处：骨架逐字完全一致） |
| 第 150 条 | `LegalLiabilityAndSupplementary.lean`: `L532`/`L570`/`L590` | `S018/Part002.lean:93`（3 处：骨架逐字完全一致） |
| 第 151 条 | `LegalLiabilityAndSupplementary.lean`: `L651`/`L659` | `S018/Part002.lean:94`、`S018/Part002.lean:95`（2 处：骨架逐字完全一致） |
| 第 152 条 | `LegalLiabilityAndSupplementary.lean`: `L686` | `S018/Part002.lean:96`（1 处：骨架逐字完全一致） |
| 第 153 条 | `LegalLiabilityAndSupplementary.lean`: `L717` | `S018/Part002.lean:97`（1 处：骨架逐字完全一致） |
| 第 154 条 | `LegalLiabilityAndSupplementary.lean`: `L746` | `S018/Part002.lean:98`（1 处：骨架逐字完全一致） |
