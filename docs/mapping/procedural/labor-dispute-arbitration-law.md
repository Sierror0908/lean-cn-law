## 《中华人民共和国劳动争议调解仲裁法》全法核心程序、时效与终局裁决建模

[《中华人民共和国劳动争议调解仲裁法》全文](https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml)（`cn_09_007`）于 2007-12-29 经第十届全国人民代表大会常务委员会第三十一次会议通过（中华人民共和国主席令第八十号），自 2008-05-01 施行，全文共 4 章 54 条。所引原文逐字核对自仓库固定语料 `corpus/labor_arbitration_law.md`（与固定镜像 `lexifina/china-law@8cfb75cf/法律/劳动争议调解仲裁法` 逐字一致）。

本专题在既有三个专题覆盖的 12 条条文（`CnLaw.Semantics.Procedural.LaborArbitration.MediationAccess` 覆盖第 5、6、14、15、16、29、39 条，`FormationRecusal` 覆盖第 31 至 34 条，`Period` 覆盖第 43 条）的基础上，于独立目录 `CnLaw/Semantics/Procedural/LaborDisputeArbitration/` 下新增六个纯内核语义模块，补齐其余全部 42 条尚未登记条文，使本法在仓库语义覆盖中达到 54/54 条全法覆盖。全部公历年与自然日/工作日期限复用 `CnLaw.Kernel.TimePeriod`，金额采用精确整数“分”（`Nat`），所有待证事实保留三态 `FactStatus`（已核定成立 / 已核定否定 / 事实未决）。

### 一、模块结构与条款覆盖总览

| 模块（`CnLaw.Semantics.Procedural.LaborDisputeArbitration.*`） | 覆盖条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `Editions` | 第 54 条 | 统一版别家族 `laborDisputeArbitrationFamily` 与整法施行登记（关联 `CnLaw.Generated.ValidityEvents.review_labor_arbitration_law_2007_12_29_54_1`）及 2008-04-30 / 2008-05-01 生效边界 | `art54_commencement_directive`、`art54_effective_date_boundary` |
| `GeneralAndMediation` | 第 1 至 4、7 至 13 条 | 立法目的、六类适用范围与第 6 项兜底法定依据门槛、六项处理原则、自行协商与工会/第三方共同协商、十人以上共同请求推举代表、县级以上三方机制、四类给付行政投诉、三类调解组织与企业调委会组成、成年调解员任职条件、书面/口头调解申请及当场记录、双边听取陈述 | `art2_other_statutory_requires_norm_basis`、`art7_headcount_boundary`、`art9_remuneration_underpayment_and_violation_gate`、`art10_enterprise_committee_iff`、`art11_mediator_adult_boundary`、`art12_written_vs_oral_record` |
| `ArbitrationInstitutionsAndParties` | 第 17 至 26 条 | 仲裁委设立权限与不按区划层层设立、国务院制定规则与省级指导分工、三方单数构成与四项职责、仲裁员第 1 款机构名册义务单列与第 2 款所主张路径核查及四项替代资格析取总资格（公道正派前提、满 5 年/满 3 年，个人总资格不随申报路径或名册状态翻转）、地域管辖与双向申请履行地优先、劳务派遣双共同当事人、利害关系第三人、委托书签章与权限、无/限制行为能力与死亡劳动者代理顺位、公开仲裁与四项不公开例外 | `art19_odd_tripartite_composition`、`art20_overall_invariant_under_track_and_roster`、`art20_thresholds_and_integrity_gate`、`art21_performance_place_dominates`、`art22_dispatch_requires_both_units`、`art25_statutory_agent_priority_and_deceased_branch`、`art26_public_principle_and_exceptions` |
| `LimitationAndFiling` | 第 27、28、30 条 | 精确公历一年仲裁时效（含闰年 2 月 29 日截断至次年 2 月 28 日）、起算日排他/包含双候选读法分歧、三类中断重启、两类中止接续剩余日数、存续期间拖欠报酬豁免与终止后一年、书面申请副本数与口头申请例外、五日/十日/五日流转期限及未提交答辩书不阻断程序 | `art27_one_year_exact_calendar_and_leap`、`art27_start_day_candidates_disagree`、`art27_interruption_timely_vs_late`、`art27_suspension_preserves_remaining_days`、`art27_wage_arrears_ongoing_vs_terminated`、`art28_copies_and_oral_exception`、`art30_missing_defense_never_blocks_proceedings` |
| `HearingAndMediationProcedure` | 第 35 至 38、40 至 42 条 | 开庭五日前书面通知与三日前延期请求（仲裁委决定）、缺席与未经同意中途退庭的申请人撤回/被申请人缺席裁决双轨后果、鉴定机构约定优先与鉴定人出庭及许可提问、质证辩论终结征询最后意见、开庭笔录补正与拒补记录义务、仲裁中自行和解撤回、裁决前先行调解与调解书双方签收生效及送达前反悔及时裁决 | `art35_five_day_notice_and_three_day_postponement`、`art36_asymmetric_consequences_and_guards`、`art37_agreed_priority_and_questioning_permission`、`art38_final_opinion_triggered_at_conclusion`、`art40_unrecorded_refusal_of_correction_fails`、`art42_receipt_effectiveness_and_retraction` |
| `AwardsRemediesAndSupplementary` | 第 44 至 53 条 | 四类先予执行双要件与劳动者免担保、三人合议庭多数决与首席破僵及少数意见记入笔录、裁决书五要素与不同意见仲裁员可不签名、终局裁决十二个月最低工资单项/合计双候选读法分歧与国家劳动标准无上限终局、劳动者 15 日起诉单向权、用人单位 30 日中院撤裁六项事由与撤销后 15 日起诉、非终局裁决期满生效、生效文书法院执行、第 47/48/49/51 条并行救济衔接张力、事业单位聘用制特别规定优先、仲裁不收费与财政保障 | `art44_worker_no_security_and_two_conditions`、`art45_majority_overrides_chief_and_three_way_tie_uses_chief`、`art46_dissenting_signature_optional`、`art47_cap_candidates_disagree_and_exact_endpoints`、`art48_worker_fifteen_day_suit_and_employer_barred`、`art49_thirty_day_set_aside_and_post_suit`、`art50_non_final_window_and_expiry_effect`、`art47_48_49_51_concurrent_remedy_tension`、`art53_zero_fee_and_fiscal_guarantee` |

### 二、已用纯内核证明的三项解释分歧与跨条衔接线索（待法学复核）

所有模型均严格忠实于法定原文，不借增设法外前置条件掩盖张力；以下三项结论均标明配套部门规章或司法解释背景，交由法学复核者独立定性（待补解释空白、立法技术瑕疵或立法有意留白）：

1. **第 27 条第 1 款起算当日计入与否双候选分歧**（`art27_start_day_candidates_disagree`）
   - 本法原文仅称“从当事人知道或者应当知道其权利被侵害之日起计算”，未独立载明起算当日是否计入。模型并列刻画参照民事期间通例排除起算日（`StartRule.excludeStartDay`）与字面包含起算日（`StartRule.includeStartDay`）两项 `.unverified` 候选解释，并证出在 2024-03-01 知悉侵权、2025-03-01 申请仲裁的临界情形下二者结论相反。
2. **第 47 条第 1 项十二个月最低工资上限的单项与合计双候选分歧**（`art47_cap_candidates_disagree_and_exact_endpoints`）
   - 原文表述为“追索劳动报酬、工伤医疗费、经济补偿或者赔偿金，不超过当地月最低工资标准十二个月金额的争议”，未明示多笔追索事项逐项核定抑或合并计算。模型以整数分精确证出：当地月最低工资 2000 元（12 个月门槛 24000 元）下，同案裁决 20000 元报酬与 10000 元经济补偿时，单项读法（配套见《劳动人事争议仲裁办案规则》第 50 条及《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》第 19 条）认定为终局裁决，合计读法认定为非终局裁决。
3. **第 47、48、49、51 条终局裁决即刻生效与双轨救济并行张力**（`art47_48_49_51_concurrent_remedy_tension`）
   - 单就本法正文而言，第 47 条规定终局裁决“自作出之日起发生法律效力”（满足履行期满未履行条件即触发第 51 条申请强制执行），但同一时期内第 48 条仍赋予劳动者收到裁决书起 15 日内起诉权、第 49 条仍赋予用人单位收到裁决书起 30 日内向中级人民法院申请撤裁权，法典正文未明文规定三线并行时的中止执行或程序顺位（实务中已由《劳动争议司法解释（一）》第 21、25 条作出衔接规定，属典型的待补解释空白线索）。

### 三、版本、计日口径与目录隔离说明

- **统一版别与效力登记**：全部六个模块统一复用 `Editions.laborDisputeArbitrationFamily`，第 54 条直接通过 `@[legal_validity_event]` 与 `LegalModel.validity` 绑定仓库生成登记 `review_labor_arbitration_law_2007_12_29_54_1`。
- **计日与配套规范边界**：本法正文对第 30、35 条“三日”“五日”“十日”未区分自然日与工作日；配套部门规章《劳动人事争议仲裁办案规则》（2017-07-01 施行）第 80 条明确“三日”“五日”“十日”指工作日、“十五日”“四十五日”指自然日。第 30 条模型显式提供 `calendarDays` / `workingDays` 参数对照，第 27、48、49、50 条复用 `CnLaw.Kernel.TimePeriod` 精确公历运算。
- **既有文件隔离**：未改动 `CnLaw/Semantics/Procedural/LaborArbitration/` 下既有模块及既有覆盖分片 `labor-arbitration-mediation-access.json`、`labor-arbitration-formation-recusal.json` 与 `baseline.json`。
