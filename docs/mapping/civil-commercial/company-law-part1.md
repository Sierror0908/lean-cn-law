## 《中华人民共和国公司法》第一章至第五章第四节实质语义映射（第 1–115、117–133 条）

- **法律标识与版本**：《中华人民共和国公司法》（`cn_03_007`，2023 年 12 月 29 日第十四届全国人民代表大会常务委员会第七次会议第二次修订，2024 年 7 月 1 日起施行，版别键 `2023-12-29`）。
- **覆盖范围（语义台账口径）**：面向语义覆盖台账（`data/semantic_coverage/`）尚未登记的 **132 条**条文（第 1–115、117–133 条，共登记 136 条公开定理），补齐第一章总则、第二章公司登记、第三章有限责任公司的设立和组织机构、第四章有限责任公司的股权转让、第五章第一节至第四节股份有限公司的设立和治理机构的统一三态模型。第 116 条已由 `CnLaw/Semantics/CivilCommercial/Company/ReductionRepurchase.lean` 在 `data/semantic_coverage/reduction-repurchase.json` 登记，本专题不重复登记；此外，主干 `CnLaw/Semantics/CivilCommercial/Company/` 目录中已有若干未入语义覆盖台账的早期专项模型与本专题区间存在条款重叠，完整清单、口径换算与共存策略详见下文「主干既有未登记形式化对读」一节。
- **共用约定与边界**：全部未查明事实保持 `Organization.FactStatus.undetermined` 不塌缩为否定；全部公历日数、自然月与自然年期限基于 `CnLaw.TimePeriod.Ymd`（`addMonthsClamped?`、`addYearsClamped?`、`addYearsInclusive?`）及节假日顺延原语 `withinStatutoryPeriodWithHolidayRollover`（显式区分未顺延公历日差与含法定节假日顺延的法定起诉期间）失败关闭计算；全部金额与比例使用精确整数分额与交叉相乘。所有模块统一归置于公司法标准目录 `CnLaw/Semantics/CivilCommercial/Company/`（声明命名空间沿用 `CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.*`，文件名与既有 `Company/` 专项模块零冲突）。

### 模块与条款总览

| 语义模块 | 覆盖条款 | 核心建模内容与代表定理 |
|---|---|---|
| `CnLaw/Semantics/CivilCommercial/Company/Part1Common.lean` | 共用辅助原语 | `fsImplies`、`fsAny`、强 Kleene 三值双向充要引理、`calendarDaysBetween?`、`withinCalendarDays`（未顺延原始公历日差）、`withinStatutoryPeriodWithHolidayRollover`（含节假日顺延与时间先后顺序失败关闭检查）、`meetsAdvanceNoticeDays`、`withinCalendarMonths`、`withinCalendarYears`、`withinCalendarYearsInclusive`、`meetsAdvanceNoticeDays_exact_disagreement_iff` |
| `CnLaw/Semantics/CivilCommercial/Company/GeneralProvisions.lean` | 第 1–28 条（28 条） | 企业法人与有限责任、章程名称住所、法定代表人 30 日补选与善意相对人保护、形式变更与子分公司、第 15 条关联担保回避表决及全员关联僵局（`art15_all_interested_recusal_deadlock`，对读既有 `Company/Basic.lean`）、职工民主管理与社会责任、第 23 条纵向/横向人格否认（第 2 款显式区分共同控制关系与实际利用两个以上受控公司实施前款滥用行为：`art23_veil_piercing_iff`、`art23_horizontal_requires_actual_use_not_mere_control`，对读既有 `Company/CompanyVeil.lean`）及一人公司举证倒置、第 24–28 条决议无效/可撤销（60 日/1 年双期间及轻微瑕疵但书不豁免内容违章 `art26_minor_defect_does_not_excuse_charter_content_violation`）/不成立与善意相对人保护（对读既有 `Company/ResolutionRemedies.lean`） |
| `CnLaw/Semantics/CivilCommercial/Company/Registration.lean` | 第 29–41 条（13 条） | 设立登记前置审批与一次性告知补正、分类登记、六项登记事项与公示、营业执照签发成立日及电子纸质同等效力、变更登记对抗善意相对人、第 35 条第 3 款变更法定代表人由变更后法定代表人签署（`art35_change_filing_iff`）、换照注销、欺诈登记撤销及第 40 条四类公示义务 |
| `CnLaw/Semantics/CivilCommercial/Company/LlcFormation.lean` | 第 42–57 条（16 条） | 1–50 名股东边界（`art42_boundary_counts`）、设立协议与四款设立责任、章程八项必备条款、第 47 条五年认缴期限（`Ymd.addYearsClamped?` 闰日截断与起算当日含/不含双候选精确分歧 `art47_calendar_leap_day_and_candidate_disagreement`、`art47_candidates_exact_disagreement_iff`）、非货币出资评估、设立连带责任、董事会核查催缴、第 52 条股东失权（≥60 日宽限期、通知发出生效、6 个月处置期与接到通知 30 日起诉，显式区分原始公历日差 `objectionSuitRawCalendarWithin30` 与按《民法典》第 203 条顺延节假日及核验日期先后顺序的 `objectionSuitTimelyWithHolidayRollover`：`art52_forfeiture_iff`、`art52_grace_and_6month_clamping_boundaries`）、抽逃出资、第 54 条加速到期、出资证明书、股东名册与第 57 条有限公司股东查阅复制权及全资子公司穿透（`art57_inspection_right_iff`） |
| `CnLaw/Semantics/CivilCommercial/Company/LlcGovernance.lean` | 第 58–83 条（26 条） | 股东会九项职权/授权发债/全体书面一致免开会、一人公司不设股东会、首次股东会、临时会 1/10 表决权/1/3 董事/监事会触发、三级召集主持顺位、第 64 条 15 日前通知双候选精确分歧（`art64_15day_candidates_exact_disagreement_iff`、`art64_15day_candidates_disagree_witness`）、普通决议过半数与特别决议 2/3、董事会 ≥3 人与 300 人职工董事、第 69 条审计委员会、董事 3 年上限任期（对比第 77 条监事固定 3 年 `art70_vs_art77_term_asymmetry`）、无因提前解任赔偿、董事会双过半一人一票、任意设经理、小规模公司单名董事、监事会 ≥3 人且职工代表 ≥1/3 及第 83 条小规模有限公司全体股东一致同意不设监事 |
| `CnLaw/Semantics/CivilCommercial/Company/LlcEquityTransfer.lean` | 第 84–90 条（7 条） | 第 84 条内部自由转让与对外书面通知 30 日优先购买权视为放弃、第 85 条强制执行满 20 日视为放弃（两者主模型统一采用《民法典》第 201、203 条排除起算当日原语 `withinCalendarDays ... false` 即 `d ≥ 31` / `d ≥ 21`，并各并列 `.unverified` 含起算日/已届满日数候选 `d ≥ 30` / `d ≥ 20`，证成 `art84_30day_candidates_exact_disagreement_iff`、`art84_30day_candidates_disagree_witness`、`art85_20day_candidates_exact_disagreement_iff`、`art85_20day_candidates_disagree_witness`、六档临界对照 `art84_art85_six_boundary_points` 及跨条对比 `art84_vs_art85_preemption_period_asymmetry`，并明示与既有 `Company/EquityPreemption.lean` 的日数单位换算）、第 86 条记载于股东名册起主张行权、第 87 条股权转让修章免股东会表决、第 88 条未届期转让补充责任与逾期/低估转让连带责任及善意受让人免责（`art88_transfer_contribution_liability_iff`）、第 89 条异议股东回购与控股股东压迫回购及 60/90 日与 6 个月处置期、第 90 条自然人股东资格继承 |
| `CnLaw/Semantics/CivilCommercial/Company/JscFormation.lean` | 第 91–110 条（20 条） | 发起设立与募集设立、第 92 条 1–200 名发起人且半数以上境内住所（`art92_promoter_boundaries`）、强制发起人协议、章程十三项必备条款、缴足前禁止募集、第 97 条募集设立发起人 35% 认购下限（`art97_35pct_exact_boundaries`）、成立前全额实缴与连带责任、公开募集招股书与验资、股东名册、成立大会（30 日召开、15 日通知、过半数出席及出席过半数通过）、退还股款加息与不得抽回股本例外、会后 30 日登记、第 108 条股改折股不高于净资产、文件置备及第 110 条股份公司 180 日+3% 会计账簿凭证查阅门槛（`art110_jsc_inspection_iff`） |
| `CnLaw/Semantics/CivilCommercial/Company/JscGovernance.lean` | 第 111–115、117–133 条（22 条） | 股份公司股东会职权与一人股份公司准用、第 113 条 2 个月临时股东会六项情形、第 114 条连续 90 日 10% 股东自行召集与 10 日书面答复、第 115 条 20 日/15 日通知（双候选精确分歧 `art115_20day_candidates_exact_disagreement_iff`、`art115_20day_candidates_disagree_witness`）与 1% 股东 10 日前临时提案（禁止提高比例）、累积投票制、代理委托书、会议记录、董事会准用、第 121 条股份公司审计委员会 ≥3 人且过半数非执行独立、董事长选举、每年至少两次董事会与 10 日前通知、过半数出席与通过、异议记入记录免责、第 126 条必设经理（对比第 74 条 `art74_vs_art126_manager_mandatory_asymmetry`）、小规模单名董事、薪酬披露、股份公司监事会每 6 个月至少一次会议与第 133 条小规模股份公司仅限单名监事（对比第 83 条 `art83_vs_art133_zero_supervisor_asymmetry`） |
| `CnLaw/Semantics/CivilCommercial/Company/NormVerifySupplementPart1.lean` | 第 1–115、117–133 条全量条文逐字 NormVerify 对照 | 逐段绑定全部 132 条（259 款）仓内官方语料原文至 `LegalModel.mapSingleExplicit`，与 `nvP1_first_clause_decode_sound` 共同补全 `cn_03_007` 本专题逐字覆盖核验 |

### 关键跨条文对照与待复核边界

1. **第 15 条第 3 款全员关联担保回避僵局（解释空白 / 配套司法解释衔接线索）**：`art15_all_interested_recusal_deadlock` 证成当出席股东全部为利害关系股东（非关联出席表决权为 0）时，字面“出席会议的其他股东所持表决权过半数”在合法计票范围内恒不成立；该结论与主干既有 `Company/Basic.lean` 发现四一致，实务须结合《民法典》担保制度司法解释第 10 条（及既有 `Company/UltraViresCorporateSurety.lean`）等配套规范认定。
2. **五处期限端点计日口径双候选（第 47 条 5 年、第 64 条 15 日前、第 84 条 30 日内、第 85 条满 20 日、第 115 条 20 日前 — 待复核解释空白）**：五处均以 `.unverified` 状态并列建模双候选 `Interpretation.Candidate` 并证成精确分歧域与非空 `DisagreeOn` 见证，不单方裁定计日惯例。其中第 84、85 条主模型统一采用排除起算当日的 `withinCalendarDays ... false`（公历日距 `d ≥ 31` / `d ≥ 21` 始视为放弃），与含起算日/已届满日数候选（`d ≥ 30` / `d ≥ 20`）经 `art84_art85_six_boundary_points` 在 `d = 19/20/21` 与 `d = 29/30/31` 六档逐点对照，仅在 `d = 20` 与 `d = 30` 恰好分化。
3. **有限公司与股份公司四项结构性制度差异（立法有意制度设计 `constructiveLeave`）**：`art70_vs_art77_term_asymmetry`（董事任期不超 3 年 vs 监事固定 3 年）、`art74_vs_art126_manager_mandatory_asymmetry`（有限公司任意设经理 vs 股份公司必设经理）、`art83_vs_art133_zero_supervisor_asymmetry`（小规模有限公司可一致同意不设监事 vs 小规模股份公司仅可设 1 名监事）、`art84_vs_art85_preemption_period_asymmetry`（意定对外转让 30 日 vs 法院强制执行 20 日，在 `d = 25` 于两种端点口径下均呈现精确分化）。

### 主干既有未登记形式化对读与共存策略

主干目录 `CnLaw/Semantics/CivilCommercial/Company/` 下已存在若干早期的深度专项模型，除 `ReductionRepurchase.lean`（第 116、146、162、224 条，`data/semantic_coverage/reduction-repurchase.json`）与 `Transactions.lean`（第 146 条，`data/semantic_coverage/baseline.json`）外，其余涉及本专题第 1–115、117–133 条区间的模块此前均未在 `data/semantic_coverage/` 登记。本 PR **不改动、不删除、不退役任何既有 `Company/` 模块**，在语义覆盖台账 `data/semantic_coverage/company-law-part1.json` 中统一以本专题三态全章模型作为第 1–115、117–133 条的登记入口，并与既有专项模型保持明确对读与共存：

| 既有模块（`CnLaw/Semantics/CivilCommercial/Company/`） | 涉及第 1–133 条范围 | 原台账状态 | 与本 PR 关系及共存/换算策略 |
|---|---|---|---|
| `Basic.lean` | 第 10、15、52、58–60、65–66、92、103–104、112、115、116 条（含 `:868` 第 15 条全员回避僵局“发现四”） | 未入台账 | 保留不动；本 PR `GeneralProvisions.lean`（`art15_all_interested_recusal_deadlock`）与 `LlcFormation.lean`/`LlcGovernance.lean`/`JscGovernance.lean` 以三态 `FactStatus` 全章口径入账，与 `Basic.lean` 布尔/算术专项证明互证共存。 |
| `CompanyVeil.lean` | 第 23 条（人格否认三款） | 未入台账 | 保留不动；本 PR `GeneralProvisions.lean`（`art23_veil_piercing_iff`）提供三态全称刻画入账，既有模块继续服务多名股东与控制关系名册专项验证。 |
| `ResolutionRemedies.lean` | 第 25–28 条（决议无效、可撤销、不成立与对外效力） | 未入台账 | 保留不动；本 PR `GeneralProvisions.lean`（`art25`–`art28`）以 `Ymd` 精确公历与三态口径入账，既有模块继续提供专项状态枚举核验。 |
| `ForfeitureLifecycle.lean` | 第 47、49、50、51、52、66、98、107 条（催缴失权生命周期） | 未入台账 | 保留不动；本 PR `LlcFormation.lean` 与 `JscFormation.lean` 按单条三态全称刻画入账，既有模块继续保留多阶段状态机专项分析。 |
| `Formation.lean` | 第 50 条（设立时股东出资不足连带责任） | 未入台账 | 保留不动；本 PR `LlcFormation.lean`（`art50_founder_joint_liability_iff`）按三态全章口径入账，既有模块继续保留分额算术核算。 |
| `CompanyAcceleratedCapital.lean`、`CompanyAcceleratedCapitalTiming.lean` | 第 54 条（出资加速到期分配与认定时点双读法） | 未入台账 | 保留不动；本 PR `LlcFormation.lean`（`art54_accelerated_maturity_iff`）以三态触发条件入账，既有两模块继续保留多债权人分配与终本/实质认定时点专项分析。 |
| `ShareholderInspection.lean` | 第 57、110 条（有限公司与股份公司股东查阅权） | 未入台账 | 保留不动；本 PR `LlcFormation.lean`（`art57_inspection_right_iff`）与 `JscFormation.lean`（`art110_jsc_inspection_iff`）按三态口径入账，与既有专项核验共存。 |
| `Meeting.lean` | 第 61–63 条（有限公司临时股东会提议与召集主持） | 未入台账 | 保留不动；本 PR `LlcGovernance.lean`（`art61`–`art63`）按三态全章口径入账，既有模块继续保留专项决策流。 |
| `CompanyEmployeeDirector.lean`、`EmployeeRepresentativeDirector.lean` | 第 68、69、120、121 条（300 人职工董事强制席位） | 未入台账 | 保留不动；本 PR `LlcGovernance.lean`（`art68`–`art69`）与 `JscGovernance.lean`（`art120`–`art121`）按三态全章口径入账，既有两模块继续保留席位守恒专项证明。 |
| `BoardRecusal.lean` | 第 68、73、120、124、125 条（普通董事会双过半与一人一票；另含第 139 条） | 未入台账 | 保留不动；本 PR `LlcGovernance.lean`（`art68`/`art73`）与 `JscGovernance.lean`（`art120`/`art124`/`art125`）按三态全章口径入账，既有模块继续保留僵局与回避专项证明。 |
| `EquityPreemption.lean` | 第 84、85 条（意定转让 30 日与强制执行 20 日优先购买权） | 未入台账 | 保留不动；**单位换算对读**：`EquityPreemption.lean:4` 将 `days : Nat` 界定为“相应起点后已届满的法定日数”，故其 `days ≥ 30` / `days ≥ 20` 对应按《民法典》第 201、203 条排除起算当日时的公历日距 `d ≥ 31` / `d ≥ 21`（本 PR 主模型及候选 A），或在含起算日口径下对应 `d ≥ 30` / `d ≥ 20`（本 PR 候选 B）。本 PR `LlcEquityTransfer.lean` 已以双候选和六档临界证明完成显式对读并入账。 |
| `EquityTransfer.lean` | 第 88 条（未届期/瑕疵出资股权转让责任） | 未入台账 | 保留不动；本 PR `LlcEquityTransfer.lean`（`art88_transfer_contribution_liability_iff`）按三态全章口径入账，与既有模块共存。 |
| `Transactions.lean` | 第 116、124 条（另含第 146、162、266 条） | 仅第 146 条已入 `baseline.json` | 保留不动；第 116 条由 `reduction-repurchase.json` 覆盖（本 PR 除外），第 124 条由本 PR `JscGovernance.lean` 入账。 |
| `CompanyAuditCommittee.lean` | 第 121 条（非上市股份公司审计委员会） | 未入台账 | 保留不动；本 PR `JscGovernance.lean`（`art121_jsc_audit_committee_iff`）按三态全章口径入账，与既有专项核验共存。 |
| `ReductionRepurchase.lean` | 第 116 条（另含第 146、162、224 条） | 已入 `reduction-repurchase.json` | 保留不动；本 PR 严格排除第 116 条并在 `JscGovernance.lean:11` 明示衔接，不重复登记。 |
| `UltraViresCorporateSurety.lean` | 配套《民法典担保制度解释》第 7–9、17 条（衔接公司法第 15、16 条） | 未入台账（司法解释专题） | 保留不动；与本 PR `GeneralProvisions.lean` 第 15、16 条构成公司法正文与担保司法解释外延衔接。 |

> 后续若维护者决定将上述既有专项模型并入统一分片或归档迁移，可在独立整理 PR 中统筹处理；本专题全部新模块统一归置于 `CnLaw/Semantics/CivilCommercial/Company/` 目录且与既有专项文件零命名冲突，对全部既有 `Company/` 文件零改动。

### 132 条仓内语料逐条对照表（`corpus/company_law.md`，可离线复算）

本专题全部 **269 处**法源引文已逐条对照仓内现行语料 `corpus/company_law.md` 编程校验（`269/269` 逐字一致，零字符差异；132 条共登记 136 条公开定理，含第 84、85 条四条双候选分歧定理）：

| 条号 | 仓内语料 `path:line` | 模块与登记公开定理（`file:line`） | 逐字核验 |
| --- | --- | --- | --- |
| 第 1 条 | `corpus/company_law.md:L21` | `GeneralProvisions.lean:49` (`art1_purpose_iff`) | 1/1 逐字一致 |
| 第 2 条 | `corpus/company_law.md:L23` | `GeneralProvisions.lean:75` (`art2_scope_iff`) | 1/1 逐字一致 |
| 第 3 条 | `corpus/company_law.md:L25-L27` | `GeneralProvisions.lean:104` (`art3_personality_iff`) | 2/2 逐字一致 |
| 第 4 条 | `corpus/company_law.md:L29-L31` | `GeneralProvisions.lean:141` (`art4_liability_and_rights_iff`) | 2/2 逐字一致 |
| 第 5 条 | `corpus/company_law.md:L33` | `GeneralProvisions.lean:169` (`art5_charter_binding_iff`) | 1/1 逐字一致 |
| 第 6 条 | `corpus/company_law.md:L35-L37` | `GeneralProvisions.lean:192` (`art6_company_name_iff`) | 2/2 逐字一致 |
| 第 7 条 | `corpus/company_law.md:L39-L41` | `GeneralProvisions.lean:218` (`art7_name_suffix_iff`) | 2/2 逐字一致 |
| 第 8 条 | `corpus/company_law.md:L43` | `GeneralProvisions.lean:240` (`art8_domicile_iff`) | 1/1 逐字一致 |
| 第 9 条 | `corpus/company_law.md:L45-L47` | `GeneralProvisions.lean:263` (`art9_business_scope_iff`) | 2/2 逐字一致 |
| 第 10 条 | `corpus/company_law.md:L49-L53` | `GeneralProvisions.lean:306` (`art10_legal_rep_iff`) | 3/3 逐字一致 |
| 第 11 条 | `corpus/company_law.md:L55-L59` | `GeneralProvisions.lean:363` (`art11_legal_rep_effects_iff`) | 3/3 逐字一致 |
| 第 12 条 | `corpus/company_law.md:L61-L63` | `GeneralProvisions.lean:414` (`art12_form_conversion_iff`) | 2/2 逐字一致 |
| 第 13 条 | `corpus/company_law.md:L65-L67` | `GeneralProvisions.lean:452` (`art13_subsidiary_vs_branch_iff`) | 2/2 逐字一致 |
| 第 14 条 | `corpus/company_law.md:L69-L71` | `GeneralProvisions.lean:479` (`art14_investment_iff`) | 2/2 逐字一致 |
| 第 15 条 | `corpus/company_law.md:L73-L77` | `GeneralProvisions.lean:524` (`art15_investment_and_guarantee_iff`) | 3/3 逐字一致 |
| 第 16 条 | `corpus/company_law.md:L79-L81` | `GeneralProvisions.lean:583` (`art16_employee_protection_iff`) | 2/2 逐字一致 |
| 第 17 条 | `corpus/company_law.md:L83-L87` | `GeneralProvisions.lean:618` (`art17_union_and_democracy_iff`) | 3/3 逐字一致 |
| 第 18 条 | `corpus/company_law.md:L89` | `GeneralProvisions.lean:644` (`art18_party_org_iff`) | 1/1 逐字一致 |
| 第 19 条 | `corpus/company_law.md:L91` | `GeneralProvisions.lean:666` (`art19_good_faith_iff`) | 1/1 逐字一致 |
| 第 20 条 | `corpus/company_law.md:L93-L95` | `GeneralProvisions.lean:698` (`art20_social_responsibility_iff`) | 2/2 逐字一致 |
| 第 21 条 | `corpus/company_law.md:L97-L99` | `GeneralProvisions.lean:728` (`art21_abuse_liability_iff`) | 2/2 逐字一致 |
| 第 22 条 | `corpus/company_law.md:L101-L103` | `GeneralProvisions.lean:752` (`art22_related_party_harm_iff`) | 2/2 逐字一致 |
| 第 23 条 | `corpus/company_law.md:L105-L109` | `GeneralProvisions.lean:799` (`art23_veil_piercing_iff`)；`GeneralProvisions.lean:823` (`art23_horizontal_requires_actual_use_not_mere_control`) | 3/3 逐字一致 |
| 第 24 条 | `corpus/company_law.md:L111` | `GeneralProvisions.lean:847` (`art24_electronic_meetings_iff`) | 1/1 逐字一致 |
| 第 25 条 | `corpus/company_law.md:L113` | `GeneralProvisions.lean:864` (`art25_resolution_void_iff`) | 1/1 逐字一致 |
| 第 26 条 | `corpus/company_law.md:L115-L117` | `GeneralProvisions.lean:908` (`art26_revocable_iff`) | 2/2 逐字一致 |
| 第 27 条 | `corpus/company_law.md:L119-L127` | `GeneralProvisions.lean:960` (`art27_non_existent_iff`) | 1/1 逐字一致 |
| 第 28 条 | `corpus/company_law.md:L129-L131` | `GeneralProvisions.lean:996` (`art28_post_invalidation_iff`) | 2/2 逐字一致 |
| 第 29 条 | `corpus/company_law.md:L135-L137` | `Registration.lean:41` (`art29_incorporation_application_iff`) | 2/2 逐字一致 |
| 第 30 条 | `corpus/company_law.md:L139-L141` | `Registration.lean:79` (`art30_filing_materials_iff`) | 2/2 逐字一致 |
| 第 31 条 | `corpus/company_law.md:L143` | `Registration.lean:113` (`art31_registration_decision_iff`) | 1/1 逐字一致 |
| 第 32 条 | `corpus/company_law.md:L145-L159` | `Registration.lean:152` (`art32_registration_items_iff`) | 2/2 逐字一致 |
| 第 33 条 | `corpus/company_law.md:L161-L165` | `Registration.lean:197` (`art33_business_license_iff`) | 3/3 逐字一致 |
| 第 34 条 | `corpus/company_law.md:L167-L169` | `Registration.lean:232` (`art34_change_registration_iff`) | 2/2 逐字一致 |
| 第 35 条 | `corpus/company_law.md:L171-L175` | `Registration.lean:271` (`art35_change_filing_iff`) | 3/3 逐字一致 |
| 第 36 条 | `corpus/company_law.md:L177` | `Registration.lean:300` (`art36_license_reissue_iff`) | 1/1 逐字一致 |
| 第 37 条 | `corpus/company_law.md:L179` | `Registration.lean:329` (`art37_deregistration_iff`) | 1/1 逐字一致 |
| 第 38 条 | `corpus/company_law.md:L181` | `Registration.lean:355` (`art38_branch_registration_iff`) | 1/1 逐字一致 |
| 第 39 条 | `corpus/company_law.md:L183` | `Registration.lean:382` (`art39_fraud_revocation_iff`) | 1/1 逐字一致 |
| 第 40 条 | `corpus/company_law.md:L185-L195` | `Registration.lean:415` (`art40_enterprise_publicity_iff`) | 2/2 逐字一致 |
| 第 41 条 | `corpus/company_law.md:L197-L199` | `Registration.lean:451` (`art41_digital_service_iff`) | 2/2 逐字一致 |
| 第 42 条 | `corpus/company_law.md:L205` | `LlcFormation.lean:36` (`art42_shareholder_cap_iff`) | 1/1 逐字一致 |
| 第 43 条 | `corpus/company_law.md:L207` | `LlcFormation.lean:68` (`art43_formation_agreement_iff`) | 1/1 逐字一致 |
| 第 44 条 | `corpus/company_law.md:L209-L215` | `LlcFormation.lean:119` (`art44_pre_incorporation_iff`) | 4/4 逐字一致 |
| 第 45 条 | `corpus/company_law.md:L217` | `LlcFormation.lean:157` (`art45_joint_charter_iff`) | 1/1 逐字一致 |
| 第 46 条 | `corpus/company_law.md:L219-L237` | `LlcFormation.lean:190` (`art46_charter_contents_iff`) | 2/2 逐字一致 |
| 第 47 条 | `corpus/company_law.md:L239-L241` | `LlcFormation.lean:234` (`art47_five_year_limit_iff`) | 4/4 逐字一致 |
| 第 48 条 | `corpus/company_law.md:L243-L245` | `LlcFormation.lean:350` (`art48_contribution_forms_iff`) | 2/2 逐字一致 |
| 第 49 条 | `corpus/company_law.md:L247-L251` | `LlcFormation.lean:396` (`art49_contribution_default_iff`) | 3/3 逐字一致 |
| 第 50 条 | `corpus/company_law.md:L253` | `LlcFormation.lean:442` (`art50_founders_joint_liability_iff`) | 1/1 逐字一致 |
| 第 51 条 | `corpus/company_law.md:L255-L257` | `LlcFormation.lean:485` (`art51_board_call_iff`) | 2/2 逐字一致 |
| 第 52 条 | `corpus/company_law.md:L259-L263` | `LlcFormation.lean:558` (`art52_forfeiture_iff`) | 3/3 逐字一致 |
| 第 53 条 | `corpus/company_law.md:L265-L267` | `LlcFormation.lean:657` (`art53_capital_withdrawal_iff`) | 2/2 逐字一致 |
| 第 54 条 | `corpus/company_law.md:L269` | `LlcFormation.lean:689` (`art54_accelerated_contribution_iff`) | 1/1 逐字一致 |
| 第 55 条 | `corpus/company_law.md:L271-L283` | `LlcFormation.lean:727` (`art55_contribution_cert_iff`) | 2/2 逐字一致 |
| 第 56 条 | `corpus/company_law.md:L285-L295` | `LlcFormation.lean:766` (`art56_shareholder_register_iff`) | 2/2 逐字一致 |
| 第 57 条 | `corpus/company_law.md:L297-L305` | `LlcFormation.lean:831` (`art57_inspection_right_iff`) | 5/5 逐字一致 |
| 第 58 条 | `corpus/company_law.md:L309` | `LlcGovernance.lean:35` (`art58_shareholders_meeting_iff`) | 1/1 逐字一致 |
| 第 59 条 | `corpus/company_law.md:L311-L333` | `LlcGovernance.lean:72` (`art59_meeting_powers_iff`) | 3/3 逐字一致 |
| 第 60 条 | `corpus/company_law.md:L335` | `LlcGovernance.lean:104` (`art60_single_shareholder_iff`) | 1/1 逐字一致 |
| 第 61 条 | `corpus/company_law.md:L337` | `LlcGovernance.lean:127` (`art61_first_meeting_iff`) | 1/1 逐字一致 |
| 第 62 条 | `corpus/company_law.md:L339-L341` | `LlcGovernance.lean:160` (`art62_extraordinary_trigger_iff`) | 2/2 逐字一致 |
| 第 63 条 | `corpus/company_law.md:L343-L345` | `LlcGovernance.lean:214` (`art63_convocation_ladder_iff`) | 2/2 逐字一致 |
| 第 64 条 | `corpus/company_law.md:L347-L349` | `LlcGovernance.lean:270` (`art64_notice_and_minutes_iff`) | 4/4 逐字一致 |
| 第 65 条 | `corpus/company_law.md:L351` | `LlcGovernance.lean:359` (`art65_voting_weight_iff`) | 1/1 逐字一致 |
| 第 66 条 | `corpus/company_law.md:L353-L357` | `LlcGovernance.lean:405` (`art66_resolution_thresholds_iff`) | 3/3 逐字一致 |
| 第 67 条 | `corpus/company_law.md:L359-L383` | `LlcGovernance.lean:466` (`art67_board_powers_iff`) | 3/3 逐字一致 |
| 第 68 条 | `corpus/company_law.md:L385-L387` | `LlcGovernance.lean:510` (`art68_board_composition_iff`) | 2/2 逐字一致 |
| 第 69 条 | `corpus/company_law.md:L389` | `LlcGovernance.lean:539` (`art69_llc_audit_committee_iff`) | 1/1 逐字一致 |
| 第 70 条 | `corpus/company_law.md:L391-L395` | `LlcGovernance.lean:578` (`art70_director_term_iff`) | 3/3 逐字一致 |
| 第 71 条 | `corpus/company_law.md:L397-L399` | `LlcGovernance.lean:619` (`art71_director_removal_iff`) | 2/2 逐字一致 |
| 第 72 条 | `corpus/company_law.md:L401` | `LlcGovernance.lean:658` (`art72_board_convocation_iff`) | 1/1 逐字一致 |
| 第 73 条 | `corpus/company_law.md:L403-L409` | `LlcGovernance.lean:707` (`art73_llc_board_voting_iff`) | 4/4 逐字一致 |
| 第 74 条 | `corpus/company_law.md:L411-L413` | `LlcGovernance.lean:756` (`art74_llc_manager_iff`) | 2/2 逐字一致 |
| 第 75 条 | `corpus/company_law.md:L415` | `LlcGovernance.lean:785` (`art75_llc_sole_director_iff`) | 1/1 逐字一致 |
| 第 76 条 | `corpus/company_law.md:L417-L423` | `LlcGovernance.lean:832` (`art76_llc_supervisory_board_iff`) | 4/4 逐字一致 |
| 第 77 条 | `corpus/company_law.md:L425-L427` | `LlcGovernance.lean:876` (`art77_supervisor_term_iff`) | 2/2 逐字一致 |
| 第 78 条 | `corpus/company_law.md:L429-L443` | `LlcGovernance.lean:910` (`art78_supervisory_powers_iff`) | 1/1 逐字一致 |
| 第 79 条 | `corpus/company_law.md:L445-L447` | `LlcGovernance.lean:941` (`art79_supervisor_investigation_iff`) | 2/2 逐字一致 |
| 第 80 条 | `corpus/company_law.md:L449-L451` | `LlcGovernance.lean:974` (`art80_officer_cooperation_iff`) | 2/2 逐字一致 |
| 第 81 条 | `corpus/company_law.md:L453-L461` | `LlcGovernance.lean:1019` (`art81_llc_supervisory_meetings_iff`) | 5/5 逐字一致 |
| 第 82 条 | `corpus/company_law.md:L463` | `LlcGovernance.lean:1056` (`art82_supervisory_expenses_iff`) | 1/1 逐字一致 |
| 第 83 条 | `corpus/company_law.md:L465` | `LlcGovernance.lean:1082` (`art83_small_llc_supervisor_iff`) | 1/1 逐字一致 |
| 第 84 条 | `corpus/company_law.md:L469-L473` | `LlcEquityTransfer.lean:63` (`art84_transfer_and_preemption_iff`)；`LlcEquityTransfer.lean:117` (`art84_30day_candidates_exact_disagreement_iff`)；`LlcEquityTransfer.lean:129` (`art84_30day_candidates_disagree_witness`) | 5/5 逐字一致 |
| 第 85 条 | `corpus/company_law.md:L475` | `LlcEquityTransfer.lean:164` (`art85_enforcement_transfer_iff`)；`LlcEquityTransfer.lean:211` (`art85_20day_candidates_exact_disagreement_iff`)；`LlcEquityTransfer.lean:223` (`art85_20day_candidates_disagree_witness`) | 3/3 逐字一致 |
| 第 86 条 | `corpus/company_law.md:L477-L479` | `LlcEquityTransfer.lean:297` (`art86_register_effect_iff`) | 2/2 逐字一致 |
| 第 87 条 | `corpus/company_law.md:L481` | `LlcEquityTransfer.lean:332` (`art87_post_transfer_docs_iff`) | 1/1 逐字一致 |
| 第 88 条 | `corpus/company_law.md:L483-L485` | `LlcEquityTransfer.lean:382` (`art88_transfer_contribution_liability_iff`) | 2/2 逐字一致 |
| 第 89 条 | `corpus/company_law.md:L487-L499` | `LlcEquityTransfer.lean:452` (`art89_buyout_right_iff`) | 4/4 逐字一致 |
| 第 90 条 | `corpus/company_law.md:L501` | `LlcEquityTransfer.lean:494` (`art90_inheritance_iff`) | 1/1 逐字一致 |
| 第 91 条 | `corpus/company_law.md:L507-L511` | `JscFormation.lean:51` (`art91_incorporation_modes_iff`) | 3/3 逐字一致 |
| 第 92 条 | `corpus/company_law.md:L513` | `JscFormation.lean:81` (`art92_promoter_count_iff`) | 1/1 逐字一致 |
| 第 93 条 | `corpus/company_law.md:L515-L517` | `JscFormation.lean:119` (`art93_promoter_agreement_iff`) | 2/2 逐字一致 |
| 第 94 条 | `corpus/company_law.md:L519` | `JscFormation.lean:140` (`art94_promoter_charter_iff`) | 1/1 逐字一致 |
| 第 95 条 | `corpus/company_law.md:L521-L547` | `JscFormation.lean:165` (`art95_jsc_charter_iff`) | 1/1 逐字一致 |
| 第 96 条 | `corpus/company_law.md:L549-L551` | `JscFormation.lean:200` (`art96_offering_bar_iff`) | 2/2 逐字一致 |
| 第 97 条 | `corpus/company_law.md:L553-L555` | `JscFormation.lean:239` (`art97_promoter_subscription_iff`) | 2/2 逐字一致 |
| 第 98 条 | `corpus/company_law.md:L557-L559` | `JscFormation.lean:283` (`art98_pre_establishment_payment_iff`) | 2/2 逐字一致 |
| 第 99 条 | `corpus/company_law.md:L561` | `JscFormation.lean:312` (`art99_promoters_joint_liability_iff`) | 1/1 逐字一致 |
| 第 100 条 | `corpus/company_law.md:L563` | `JscFormation.lean:338` (`art100_public_offering_iff`) | 1/1 逐字一致 |
| 第 101 条 | `corpus/company_law.md:L565` | `JscFormation.lean:363` (`art101_capital_verification_iff`) | 1/1 逐字一致 |
| 第 102 条 | `corpus/company_law.md:L567-L575` | `JscFormation.lean:390` (`art102_jsc_register_iff`) | 1/1 逐字一致 |
| 第 103 条 | `corpus/company_law.md:L577-L579` | `JscFormation.lean:438` (`art103_organizational_meeting_iff`) | 2/2 逐字一致 |
| 第 104 条 | `corpus/company_law.md:L581-L595` | `JscFormation.lean:480` (`art104_org_meeting_vote_iff`) | 2/2 逐字一致 |
| 第 105 条 | `corpus/company_law.md:L597-L599` | `JscFormation.lean:515` (`art105_refund_and_withdrawal_iff`) | 2/2 逐字一致 |
| 第 106 条 | `corpus/company_law.md:L601` | `JscFormation.lean:545` (`art106_post_meeting_registration_iff`) | 1/1 逐字一致 |
| 第 107 条 | `corpus/company_law.md:L603` | `JscFormation.lean:570` (`art107_cross_ref_iff`) | 1/1 逐字一致 |
| 第 108 条 | `corpus/company_law.md:L605` | `JscFormation.lean:599` (`art108_net_asset_cap_iff`) | 1/1 逐字一致 |
| 第 109 条 | `corpus/company_law.md:L607` | `JscFormation.lean:625` (`art109_doc_placement_iff`) | 1/1 逐字一致 |
| 第 110 条 | `corpus/company_law.md:L609-L615` | `JscFormation.lean:681` (`art110_jsc_inspection_iff`) | 4/4 逐字一致 |
| 第 111 条 | `corpus/company_law.md:L619` | `JscGovernance.lean:37` (`art111_jsc_meeting_iff`) | 1/1 逐字一致 |
| 第 112 条 | `corpus/company_law.md:L621-L623` | `JscGovernance.lean:68` (`art112_jsc_powers_iff`) | 2/2 逐字一致 |
| 第 113 条 | `corpus/company_law.md:L625-L637` | `JscGovernance.lean:116` (`art113_extraordinary_meeting_iff`) | 1/1 逐字一致 |
| 第 114 条 | `corpus/company_law.md:L639-L643` | `JscGovernance.lean:173` (`art114_jsc_convocation_iff`) | 3/3 逐字一致 |
| 第 115 条 | `corpus/company_law.md:L645-L651` | `JscGovernance.lean:253` (`art115_notice_and_proposal_iff`) | 6/6 逐字一致 |
| 第 117 条 | `corpus/company_law.md:L659-L661` | `JscGovernance.lean:370` (`art117_cumulative_voting_iff`) | 2/2 逐字一致 |
| 第 118 条 | `corpus/company_law.md:L663` | `JscGovernance.lean:398` (`art118_proxy_iff`) | 1/1 逐字一致 |
| 第 119 条 | `corpus/company_law.md:L665` | `JscGovernance.lean:423` (`art119_jsc_minutes_iff`) | 1/1 逐字一致 |
| 第 120 条 | `corpus/company_law.md:L669-L671` | `JscGovernance.lean:451` (`art120_jsc_board_iff`) | 2/2 逐字一致 |
| 第 121 条 | `corpus/company_law.md:L673-L683` | `JscGovernance.lean:502` (`art121_jsc_audit_committee_iff`) | 6/6 逐字一致 |
| 第 122 条 | `corpus/company_law.md:L685-L687` | `JscGovernance.lean:547` (`art122_jsc_chair_iff`) | 2/2 逐字一致 |
| 第 123 条 | `corpus/company_law.md:L689-L693` | `JscGovernance.lean:617` (`art123_jsc_board_meetings_iff`) | 3/3 逐字一致 |
| 第 124 条 | `corpus/company_law.md:L695-L699` | `JscGovernance.lean:678` (`art124_jsc_board_voting_iff`) | 3/3 逐字一致 |
| 第 125 条 | `corpus/company_law.md:L701-L703` | `JscGovernance.lean:738` (`art125_board_proxy_and_dissent_iff`) | 2/2 逐字一致 |
| 第 126 条 | `corpus/company_law.md:L705-L707` | `JscGovernance.lean:778` (`art126_jsc_manager_iff`) | 2/2 逐字一致 |
| 第 127 条 | `corpus/company_law.md:L709` | `JscGovernance.lean:806` (`art127_concurrent_manager_iff`) | 1/1 逐字一致 |
| 第 128 条 | `corpus/company_law.md:L711` | `JscGovernance.lean:830` (`art128_jsc_sole_director_iff`) | 1/1 逐字一致 |
| 第 129 条 | `corpus/company_law.md:L713` | `JscGovernance.lean:854` (`art129_remuneration_disclosure_iff`) | 1/1 逐字一致 |
| 第 130 条 | `corpus/company_law.md:L717-L725` | `JscGovernance.lean:900` (`art130_jsc_supervisory_board_iff`) | 5/5 逐字一致 |
| 第 131 条 | `corpus/company_law.md:L727-L729` | `JscGovernance.lean:939` (`art131_jsc_supervisory_powers_iff`) | 2/2 逐字一致 |
| 第 132 条 | `corpus/company_law.md:L731-L739` | `JscGovernance.lean:984` (`art132_jsc_supervisory_meetings_iff`) | 5/5 逐字一致 |
| 第 133 条 | `corpus/company_law.md:L741` | `JscGovernance.lean:1022` (`art133_small_jsc_supervisor_iff`) | 1/1 逐字一致 |
