import CnLaw.Kernel.TimePeriod

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
/-!
# CnLaw.Semantics.NuclearSafetyTimeline — 《中华人民共和国核安全法》建造许可证期限与审查时钟

法律层级与来源（两层规范分别建模，不相互替代）：

- **法律**：《中华人民共和国核安全法》（`cn_04_066`，2018-01-01 施行）第 26 条第 2 款、
  第 32 条。文本源为仓内 Layer-2 骨架 `CnLawNational/N/Administrative/S066/Part001.lean`
  （i_49、i_62、i_63），本模块逐字引文照录，不另行编造。
  - 第 26 条第 2 款（i_49）：「核设施建造许可证的有效期不得超过十年。有效期届满，
    需要延期建造的，应当报国务院核安全监督管理部门审查批准。但是，有下列情形之一
    且经评估不存在安全风险的除外：」
  - 第 32 条第 1 款（i_62）：「国务院核安全监督管理部门应当依照法定条件和程序，对
    核设施安全许可申请组织安全技术审查，满足核安全要求的，在技术审查完成之日起
    二十日内，依法作出准予许可的决定。」
  - 第 32 条第 2 款（i_63）：「国务院核安全监督管理部门审批核设施建造、运行许可
    申请时，应当向国务院有关部门和核设施所在地省、自治区、直辖市人民政府征询意见，
    被征询意见的单位应当在三个月内给予答复。」
- **配套规章**：《核动力厂、研究堆、核燃料循环设施安全许可程序规定》（生态环境部令
  第 8 号，2019-08-26 公布，2019-10-01 施行；官方页
  <https://www.mee.gov.cn/gzk/gz/202112/t20211214_964042.shtml>，2026-12-13 核对）。
  与第 26、32 条直接相关的条款：
  - 第 2 条：适用范围为中华人民共和国领域及管辖的其他海域内「民用核动力厂、研究堆、
    核燃料循环设施（以下统称核设施）」的选址、建造、运行、退役等安全许可程序；
  - 第 7 条第 4 款：「核设施建造许可证的有效期不得超过十年。」（与法第 26 条上限一致）
  - 第 21 条第 5 款：「技术审查时间不计入作出核设施安全许可的期限。」
  - 第 23 条：「国家核安全局对满足核安全要求的核设施安全许可申请，在技术审查完成
    之日起二十个工作日内，依法作出准予许可的决定……」（工作日口径）
  - 第 28 条：「核设施建造许可证有效期届满，尚未建造完成的，核设施营运单位应当在
    核设施建造许可证有效期届满三十日前向国家核安全局办理延期手续，经国家核安全局
    审查批准后方可继续建造活动。有下列情形之一且经评估不存在安全风险的，无需办理
    延期审批手续，核设施营运单位应当将安全风险评估报告提交国家核安全局备案：……」

本模块对两层规范**分别**建模并显式标注其层级，任何一层的结论都不自动推广到另一层：

1. **第 26 条有效期上限**：法第 26 条与规章第 7 条第 4 款均为「十年」，本模块以月计
   （十年 = 120 个月，「不得超过」含端点：120 个月有效、121 个月无效）。
2. **第 26 条延期程序**：
   - 法条文义层：以「有效期届满 ∧ 需要延期建造 ∧ 非例外」为报请审查批准条件；
   - 规章程序层：以「需要延期（届满尚未建造完成）∧ 非例外」为「届满三十日前办理
     延期手续」的申请义务，以「需要延期 ∧ 例外（四情形且经评估不存在安全风险）」为
     免审批但仍应「将安全风险评估报告提交备案」的义务。
   因此「未届满时永远不须报请」只是**法条文义层**对「届满后审批」的描述，不能读成
   「未届满前无任何手续」：规章第 28 条要求在届满三十日前办理延期手续，且免审批者
   仍负备案义务。两层的差异本模块以定理分别钉定，不合并断言。
   **适用范围限定（法律术语相对性）**：规章第 2 条把「核设施」限定为民用核动力厂、
   研究堆、核燃料循环设施（规章第 3 条另规定配套废物处理、贮存设施随主体许可一并
   办理）；而法第 2 条第 2 款的核设施还含第四类「放射性废物的处理、贮存、处置设施」。
   因此规章第 28 条的「届满三十日前」程序是否适用于独立的放射性废物处理、贮存、处置
   设施，须按两法各自适用范围复核；本模型把设施类别作为外部认定，不把规章程序层
   一般化到所有第 26 条建造许可证。
3. **第 32 条审查时钟**：
   - 法律第 32 条第 1 款作「二十日」，规章第 23 条具体化为「二十个工作日」——本模块
     同时给出「二十个日历日」与「二十个工作日（经核定工作日历）」两套截止日，供法学
     复核选择口径；两者都是法定期限的核验，不把其中一个当作另一个的算术换算。
   - 法律第 32 条第 2 款作「三个月」——以日历月精确截止（末日含本日），不使用
     「90 日」近似；（此前版本把三个月与二十日都折算为固定日数并断言固定 70 日差，
     该算术关系不是法定期限结论，已删除。）本模型取 `noRollover`（末日遇法定休假日
     不顺延）；民法典第 203 条的期间末日顺延规则可否类推适用于本条答复期限，待法学
     复核，本模块不预设结论。
   - 时间点以通用内核 `CnLaw.Kernel.TimePeriod` 的 `Ymd`（精确公历）、
     `computePeriodEnd`（含工作日与日历月、末日顺延策略）与 `TimeOutcome`
     （未录入节假日、日程冲突、日期非法时 fail-closed）表示，不引入浮点数。
4. **顺序异常与错误优先级**：三个包装层（法文二十日、规章二十个工作日、三个月答复）
   统一采用「**非法日期 > 逆序 > 期限未定**」的优先级：先校验起算日与行为日是否合法
   （否返回 `.unknown .invalidDate`），再校验行为日是否早于起算日（否返回
   `.unknown .chronologyViolation`，不依赖已知截止日），最后才计算截止日并判定及时性
   （截止日未确定时返回相应未定原因）。因此工作日历缺证或日程冲突不会掩盖日期非法或
   逆序的事实。及时性只在 `[起算日, 截止日]` 内按日期比较，单调性定理也只在同一
   `[起算日, 截止日]` 起点内成立。

建模边界：规章适用范围（第 2 条）内的设施类别、是否「尚未建造完成 / 需要延期」、
是否属第 28 条四项情形、是否经评估不存在安全风险、国家法定节假日与调休安排
（`DaySchedule` / `RangeSchedule` 外部输入）均由外部认定；本模块不判定个案事实，
不主张两层规范冲突，也不就规章细化法律作出缺陷定性。

Claim：GitHub issue #1249（https://github.com/lean-cn-law/lean-cn-law/issues/1249），
与 NuclearSafetyCore 同一 claim 下的互补模块。
-/

namespace CnLaw.Semantics.NuclearSafetyTimeline

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

open CnLaw.TimePeriod

/-! ## 一、第 26 条 — 建造许可证有效期上限（不得超过十年） -/

/-- 第 26 条第 2 款首句（骨架 i_49；规章第 7 条第 4 款同）：
「核设施建造许可证的有效期不得超过十年。」
建模约定：以月计，十年 = 120 个月；「不得超过」含端点，故恰 120 个月仍有效。 -/
@[legal_model]
def constructionLicenceValid (validityMonths : Nat) : Bool := decide (validityMonths ≤ 120)

/-- 建造许可证有效期不超过十年当且仅当月数不超过 120。 -/
theorem art26_validity_cap_iff (m : Nat) :
    constructionLicenceValid m = true ↔ m ≤ 120 := by
  simp [constructionLicenceValid]

/-- 悬崖算例：恰十年（120 个月）仍有效，121 个月失效，0 个月（下界）在上限内。 -/
theorem art26_validity_cliff_concrete :
    constructionLicenceValid 120 = true ∧ constructionLicenceValid 121 = false ∧
    constructionLicenceValid 0 = true := by
  decide

/-! ## 二、第 26 条 — 延期程序：法条文义层与规章程序层 -/

/-- 第 26 条延期事实（全部由外部认定）：
- `expired`：建造许可证有效期是否已经届满（法条文义层的触发事实）；
- `needsExtension`：**前瞻性**事实——到有效期届满时是否将尚未建造完成、需要延期建造
  （规章第 28 条表述为「有效期届满，尚未建造完成」）；它与「当前是否已经届满」
  `expired` 相互独立，提前申请阶段可取 `expired = false ∧ needsExtension = true`；
- `exceptionApplies`：是否属于法第 26 条 / 规章第 28 条列举情形之一——「国家政策或者
  行为导致核设施延期建造」「用于科学研究的核设施」「用于工程示范的核设施」
  「用于乏燃料后处理的核设施」；
- `noSafetyRiskAssessed`：是否经评估不存在安全风险（与 `exceptionApplies` 同时成立才
  构成例外）。 -/
@[legal_auxiliary "外部事实输入记录：是否届满/需延期、四项情形与安全风险评估；部令适用范围不在此结构内"]
structure ConstructionExtensionFacts where
  expired : Bool
  needsExtension : Bool
  exceptionApplies : Bool
  noSafetyRiskAssessed : Bool
  deriving Repr, DecidableEq

/-- 第 26 条例外（法条与规章同文）：列举情形之一 **且** 经评估不存在安全风险。
两要件缺一，例外不成立（仅具其一仍须报请/办理延期手续）。 -/
@[legal_model]
def constructionExtensionExempt (f : ConstructionExtensionFacts) : Bool :=
  f.exceptionApplies && f.noSafetyRiskAssessed

/-- **法条文义层**：法第 26 条第 2 款——「有效期届满，需要延期建造的，应当报……审查
批准」，但「有下列情形之一且经评估不存在安全风险的除外」。本谓词只刻画法条文义，
不等于规章程序层的全部手续（见 `regulationExtensionApplicationRequired` 与
`regulationAssessmentFilingRequired`）。 -/
@[legal_model]
def statuteExtensionApprovalRequired (f : ConstructionExtensionFacts) : Bool :=
  f.expired && f.needsExtension && !constructionExtensionExempt f

/-- **规章程序层**（第 28 条前段）：需要延期（届满尚未建造完成）且非例外的，应当在
建造许可证有效期届满三十日前办理延期手续，经审查批准后方可继续建造。该申请义务
不以「已经届满」为前提——申请本应在届满前提出，故 `expired` 不参与本谓词。 -/
@[legal_model]
def regulationExtensionApplicationRequired (f : ConstructionExtensionFacts) : Bool :=
  f.needsExtension && !constructionExtensionExempt f

/-- **规章程序层**（第 28 条后段）：属于四项情形之一且经评估不存在安全风险的，无需
办理延期审批手续，但仍应当将安全风险评估报告提交国家核安全局备案。 -/
@[legal_model]
def regulationAssessmentFilingRequired (f : ConstructionExtensionFacts) : Bool :=
  f.needsExtension && constructionExtensionExempt f

/-- 法条文义层：须报请延期建造审查批准，当且仅当许可证已届满、需要延期建造，且不属于
「列举情形之一且经评估不存在安全风险」的例外。 -/
theorem art26_statute_approval_iff (f : ConstructionExtensionFacts) :
    statuteExtensionApprovalRequired f = true ↔
      f.expired = true ∧ f.needsExtension = true ∧
        ¬(f.exceptionApplies = true ∧ f.noSafetyRiskAssessed = true) := by
  obtain ⟨e, n, x, r⟩ := f
  cases e <;> cases n <;> cases x <;> cases r <;> simp [statuteExtensionApprovalRequired,
    constructionExtensionExempt]

/-- 法条文义层：未届满时，法第 26 条的「报请审查批准」条件不成立。
**限定**：本定理只陈述法条文义层（届满后审批），不得读成「未届满前无任何手续」；
规章第 28 条另设届满前三十日的延期手续义务（见下文 `art26_regulation_application_iff`
与 `art26_regulation_application_not_requires_expiry`）。 -/
theorem art26_statute_not_expired_no_approval (f : ConstructionExtensionFacts)
    (h : f.expired = false) :
    statuteExtensionApprovalRequired f = false := by
  simp [statuteExtensionApprovalRequired, h]

/-- 规章程序层：延期手续申请义务成立，当且仅当需要延期且不属于例外。 -/
theorem art26_regulation_application_iff (f : ConstructionExtensionFacts) :
    regulationExtensionApplicationRequired f = true ↔
      f.needsExtension = true ∧
        ¬(f.exceptionApplies = true ∧ f.noSafetyRiskAssessed = true) := by
  obtain ⟨e, n, x, r⟩ := f
  cases e <;> cases n <;> cases x <;> cases r <;> simp [regulationExtensionApplicationRequired,
    constructionExtensionExempt]

/-- 规章程序层：备案义务成立，当且仅当需要延期且属于例外（四情形之一 + 经评估不存在
安全风险）。 -/
theorem art26_regulation_filing_iff (f : ConstructionExtensionFacts) :
    regulationAssessmentFilingRequired f = true ↔
      f.needsExtension = true ∧ f.exceptionApplies = true ∧
        f.noSafetyRiskAssessed = true := by
  obtain ⟨e, n, x, r⟩ := f
  cases e <;> cases n <;> cases x <;> cases r <;> simp [regulationAssessmentFilingRequired,
    constructionExtensionExempt]

/-- 规章程序层的两分支在「需要延期」时互斥且穷尽：申请审批与备案恰有一个成立。 -/
theorem art26_regulation_routes_exclusive (f : ConstructionExtensionFacts)
    (h : f.needsExtension = true) :
    (regulationExtensionApplicationRequired f = true ↔
        regulationAssessmentFilingRequired f = false) ∧
      (regulationAssessmentFilingRequired f = true ↔
        regulationExtensionApplicationRequired f = false) := by
  obtain ⟨e, n, x, r⟩ := f
  cases e <;> cases n <;> cases x <;> cases r <;> simp_all [regulationExtensionApplicationRequired,
    regulationAssessmentFilingRequired, constructionExtensionExempt]

/-- 规章程序层的关键见证：尚未届满（`expired = false`）但需要延期且非例外时，办理延期
手续的义务已经成立——直接反驳把法条文义层读成「未届满永远不须报请」的误读。 -/
theorem art26_regulation_application_not_requires_expiry :
    regulationExtensionApplicationRequired ⟨false, true, false, false⟩ = true ∧
      statuteExtensionApprovalRequired ⟨false, true, false, false⟩ = false := by
  decide

/-- 规章第 28 条「届满三十日前」的日序刻画：`expiryDay` 为届满日（整数日序，外部给定），
申请截止日 = 届满日 − 30。 -/
@[legal_model]
def advanceApplicationDeadlineDay (expiryDay : Int) : Int := expiryDay - 30

/-- 延期手续是否在规章第 28 条「届满三十日前」的期限内提出（含截止日当日）。 -/
@[legal_model]
def advanceApplicationTimely (applicationDay expiryDay : Int) : Bool :=
  decide (applicationDay ≤ advanceApplicationDeadlineDay expiryDay)

/-- 期限内提出当且仅当申请日不晚于届满日前三十日（等价写法：申请日 + 30 ≤ 届满日）。 -/
theorem art26_advance_timely_iff (applicationDay expiryDay : Int) :
    advanceApplicationTimely applicationDay expiryDay = true ↔
      applicationDay + 30 ≤ expiryDay := by
  unfold advanceApplicationTimely advanceApplicationDeadlineDay
  by_cases h : applicationDay ≤ expiryDay - 30 <;> simp [h] <;> omega

/-- 末日/次日边界：恰在届满前第三十日提出及时，晚一日（届满前第二十九日）即逾期。 -/
theorem art26_advance_window_edges (expiryDay : Int) :
    advanceApplicationTimely (expiryDay - 30) expiryDay = true ∧
      advanceApplicationTimely (expiryDay - 29) expiryDay = false := by
  unfold advanceApplicationTimely advanceApplicationDeadlineDay
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  constructor <;> omega

/-- 期限内提出者必在届满前完成申请（申请日严格早于届满日），即「提前申请」而非
届满后补办。 -/
theorem art26_advance_strictly_before_expiry (applicationDay expiryDay : Int)
    (h : advanceApplicationTimely applicationDay expiryDay = true) :
    applicationDay < expiryDay := by
  unfold advanceApplicationTimely advanceApplicationDeadlineDay at h
  simp only [decide_eq_true_eq] at h
  omega

/-! ## 三、第 32 条 — 审查时钟（两层期限分别建模） -/

/-- 第 32 条第 1 款法文期限：技术审查完成之日起「二十日」内作出决定。
日期采用通用内核 `Ymd`；起算日不计入（`excludeStartDay`，与民法典第 201 条第 1 款
的期间起算规则一致），节假日不顺延（`noRollover`；本款法文未设顺延规则，是否顺延
待法学复核）。
**分支前提**：本款期限只适用于「满足核安全要求 → 作出准予许可决定」分支（法第 32 条
第 1 款原文）；不满足核安全要求的分支，部令第 23 条第 1 款为书面通知申请单位并说明
理由、未设此期限，本模型不为该分支计算截止日。 -/
@[legal_model]
def statuteDecisionDeadline (reviewDoneDay : Ymd) : TimeOutcome Ymd :=
  computePeriodEnd reviewDoneDay (.days 20) .excludeStartDay .noRollover
    (fun _ => DayClass.unknown)

/-- 第 32 条第 1 款在规章第 23 条中的具体化：技术审查完成之日起「二十个工作日」内
作出决定。工作日由经核定的法定节假日/调休安排 `DaySchedule` 决定；未录入日期
（`.unknown`）或日程冲突（`.conflict`）时 `computePeriodEnd` 返回 `.unknown`，
本模型不猜测截止日。
**分支前提**：同部令第 23 条第 1 款，本期限只适用于「满足核安全要求 → 作出准予许可
决定」分支；不满足分支为书面通知申请单位并说明理由、未设期限。 -/
@[legal_model]
def regulationDecisionDeadline (schedule : DaySchedule) (reviewDoneDay : Ymd) : TimeOutcome Ymd :=
  computePeriodEnd reviewDoneDay (.workingDays 20) .excludeStartDay .rolloverToNextWorkday schedule

/-- 第 32 条第 2 款法文期限：被征询意见的单位应当在「三个月」内给予答复。以日历月
精确截止（`excludeStartDay`，末日为对应日；月末日按 `addMonthsClamped?` 规则处理），
不采用 90 日近似。
**范围前提**：仅及法第 32 条第 2 款「审批核设施建造、运行许可申请」的征询；部令
第 23 条第 2、3 款关于转让、变更营运单位、迁移的征询未重申三个月期限，本模型不为
这些情形计算答复截止。 -/
@[legal_model]
def replyDeadline (consultationDay : Ymd) : TimeOutcome Ymd :=
  computePeriodEnd consultationDay (.months 3) .excludeStartDay .noRollover
    (fun _ => DayClass.unknown)

/-- 期限内/逾期两值结果；逆序或日期非法时以 `TimeOutcome` 的 `.unknown` 表示异常，
不塌缩为「及时」或「逾期」。 -/
@[legal_auxiliary "结果分级枚举：及时/逾期，不承载条文解释"]
inductive Timeliness where
  | timely
  | expired
  deriving DecidableEq, Repr

/-- 在 `[起算日, 截止日]` 内判定行为日是否及时：
- 任一日期非法 → `.unknown .invalidDate`；
- 行为日早于起算日，或截止日早于起算日（逆序日期）→ `.unknown .chronologyViolation`；
- 行为日不晚于截止日（末日含本日）→ `.determined .timely`；
- 否则 → `.determined .expired`。 -/
@[legal_model]
def withinDeadline (startDay deadlineDay eventDay : Ymd) : TimeOutcome Timeliness :=
  if startDay.valid && deadlineDay.valid && eventDay.valid then
    if deadlineDay.toOrdinal < startDay.toOrdinal ∨
        eventDay.toOrdinal < startDay.toOrdinal then
      .unknown .chronologyViolation
    else if eventDay.toOrdinal ≤ deadlineDay.toOrdinal then .determined .timely
    else .determined .expired
  else .unknown .invalidDate

/-- `withinDeadline` 判定为「及时」的充要条件（供单调性等定理使用）。 -/
theorem withinDeadline_timely_iff (startDay deadlineDay eventDay : Ymd) :
    withinDeadline startDay deadlineDay eventDay = .determined .timely ↔
      startDay.valid = true ∧ deadlineDay.valid = true ∧ eventDay.valid = true ∧
        ¬(deadlineDay.toOrdinal < startDay.toOrdinal) ∧
        ¬(eventDay.toOrdinal < startDay.toOrdinal) ∧
        eventDay.toOrdinal ≤ deadlineDay.toOrdinal := by
  unfold withinDeadline
  by_cases hs : startDay.valid = true <;> by_cases hd : deadlineDay.valid = true <;>
    by_cases he : eventDay.valid = true <;>
    by_cases hdlt : deadlineDay.toOrdinal < startDay.toOrdinal <;>
    by_cases helt : eventDay.toOrdinal < startDay.toOrdinal <;>
    by_cases hle : eventDay.toOrdinal ≤ deadlineDay.toOrdinal <;>
    simp [hs, hd, he, hdlt, helt, hle]

/-- 第 32 条第 1 款（法文二十日口径）的及时性判定。
**错误优先级**：先校验两个日期是否合法（非法日期优先报 `.invalidDate`），再校验
是否逆序（`.chronologyViolation`），最后才计算法定期限；期限未确定时结论随之未定。
这样日历缺证或日程冲突不会掩盖日期本身非法或逆序的事实。 -/
@[legal_model]
def statuteDecisionTimeliness (reviewDoneDay decisionDay : Ymd) : TimeOutcome Timeliness :=
  if !reviewDoneDay.valid || !decisionDay.valid then .unknown .invalidDate
  else if decisionDay.toOrdinal < reviewDoneDay.toOrdinal then .unknown .chronologyViolation
  else
    TimeOutcome.bind (statuteDecisionDeadline reviewDoneDay)
      (fun deadlineDay => withinDeadline reviewDoneDay deadlineDay decisionDay)

/-- 第 32 条第 1 款（规章第 23 条二十个工作日口径）的及时性判定。
**错误优先级**同法文口径：非法日期 > 逆序 > 日历缺证/冲突 > 及时性结论。 -/
@[legal_model]
def regulationDecisionTimeliness (schedule : DaySchedule) (reviewDoneDay decisionDay : Ymd) :
    TimeOutcome Timeliness :=
  if !reviewDoneDay.valid || !decisionDay.valid then .unknown .invalidDate
  else if decisionDay.toOrdinal < reviewDoneDay.toOrdinal then .unknown .chronologyViolation
  else
    TimeOutcome.bind (regulationDecisionDeadline schedule reviewDoneDay)
      (fun deadlineDay => withinDeadline reviewDoneDay deadlineDay decisionDay)

/-- 第 32 条第 2 款（三个月口径）的及时性判定。
**错误优先级**同前：非法日期 > 逆序 > 期限未定。 -/
@[legal_model]
def replyTimeliness (consultationDay replyDay : Ymd) : TimeOutcome Timeliness :=
  if !consultationDay.valid || !replyDay.valid then .unknown .invalidDate
  else if replyDay.toOrdinal < consultationDay.toOrdinal then .unknown .chronologyViolation
  else
    TimeOutcome.bind (replyDeadline consultationDay)
      (fun deadlineDay => withinDeadline consultationDay deadlineDay replyDay)

/-- 逆序日期（行为日早于起算日）判为异常而非「及时」：本定理取代旧版把
`decisionTimely 100 99` / `opinionReplyTimely 10 9` 判为真的口径。 -/
theorem withinDeadline_reversed (startDay deadlineDay eventDay : Ymd)
    (hs : startDay.valid = true) (hd : deadlineDay.valid = true)
    (he : eventDay.valid = true) (h : eventDay.toOrdinal < startDay.toOrdinal) :
    withinDeadline startDay deadlineDay eventDay = .unknown .chronologyViolation := by
  simp [withinDeadline, hs, hd, he, h]

/-- 截止日早于起算日的逆序区间同样判为异常（不把荒诞区间当作「永远及时」）。 -/
theorem withinDeadline_deadline_before_start (startDay deadlineDay eventDay : Ymd)
    (hs : startDay.valid = true) (hd : deadlineDay.valid = true)
    (he : eventDay.valid = true) (h : deadlineDay.toOrdinal < startDay.toOrdinal) :
    withinDeadline startDay deadlineDay eventDay = .unknown .chronologyViolation := by
  simp [withinDeadline, hs, hd, he, h]

/-- 末日含本日：行为日恰为截止日时及时。 -/
theorem withinDeadline_last_day (startDay deadlineDay : Ymd)
    (hs : startDay.valid = true) (hd : deadlineDay.valid = true)
    (hord : ¬deadlineDay.toOrdinal < startDay.toOrdinal) :
    withinDeadline startDay deadlineDay deadlineDay = .determined .timely := by
  simp [withinDeadline, hs, hd, hord]

/-- 次日即逾期：截止日的次日行为判为逾期（需截止日、次日均为合法日期）。 -/
theorem withinDeadline_next_day_expired (startDay deadlineDay nextDay : Ymd)
    (hs : startDay.valid = true) (hd : deadlineDay.valid = true)
    (hn : deadlineDay.nextDay? = some nextDay)
    (hord : ¬deadlineDay.toOrdinal < startDay.toOrdinal) :
    withinDeadline startDay deadlineDay nextDay = .determined .expired := by
  obtain ⟨_, hnv, hno⟩ := addDays?_spec hn
  unfold withinDeadline
  rw [hno]
  have hlt : ¬(deadlineDay.toOrdinal + 1 < startDay.toOrdinal) := by omega
  have hgt : ¬(deadlineDay.toOrdinal + 1 ≤ deadlineDay.toOrdinal) := by omega
  simp [hs, hd, hnv, hord, hlt, hgt]

/-- 及时性单调（限定在 `[起算日, 截止日]` 起点内）：行为日 e₂ 及时、e₁ 不早于起算日且
e₁ 不晚于 e₂ 时，e₁ 亦及时。本定理不覆盖逆序日期（逆序由 `withinDeadline_reversed`
判为异常），也不允许把及时性外推到截止日之后。 -/
theorem withinDeadline_mono (startDay deadlineDay e1 e2 : Ymd)
    (hs : startDay.valid = true) (hd : deadlineDay.valid = true)
    (h1v : e1.valid = true)
    (hstart : ¬e1.toOrdinal < startDay.toOrdinal)
    (h12 : e1.toOrdinal ≤ e2.toOrdinal)
    (h2 : withinDeadline startDay deadlineDay e2 = .determined .timely) :
    withinDeadline startDay deadlineDay e1 = .determined .timely := by
  rw [withinDeadline_timely_iff] at h2 ⊢
  obtain ⟨_, _, _, hds, he2s, he2d⟩ := h2
  exact ⟨hs, hd, h1v, hds, hstart, by omega⟩

/-- 非法日期分支：2024-02-30 不是合法公历日期，及时性返回 `.unknown .invalidDate`
（既非「及时」也非「逾期」）。 -/
theorem withinDeadline_invalid_date :
    withinDeadline ⟨2024, 2, 30⟩ ⟨2024, 3, 1⟩ ⟨2024, 2, 28⟩ = .unknown .invalidDate := by
  decide

/-- 法文二十日口径的包装层逆序日期定理（日期合法时）：即使截止日尚未算出，也优先返回
`.unknown .chronologyViolation`，不依赖任何已知截止日。 -/
theorem statuteDecisionTimeliness_reversed (reviewDoneDay decisionDay : Ymd)
    (hrd : reviewDoneDay.valid = true) (hdv : decisionDay.valid = true)
    (hrev : decisionDay.toOrdinal < reviewDoneDay.toOrdinal) :
    statuteDecisionTimeliness reviewDoneDay decisionDay = .unknown .chronologyViolation := by
  simp [statuteDecisionTimeliness, hrd, hdv, hrev]

/-- 规章二十个工作日口径的包装层逆序日期定理（日期合法时），同样不依赖已知截止日。 -/
theorem regulationDecisionTimeliness_reversed (schedule : DaySchedule)
    (reviewDoneDay decisionDay : Ymd)
    (hrd : reviewDoneDay.valid = true) (hdv : decisionDay.valid = true)
    (hrev : decisionDay.toOrdinal < reviewDoneDay.toOrdinal) :
    regulationDecisionTimeliness schedule reviewDoneDay decisionDay =
      .unknown .chronologyViolation := by
  simp [regulationDecisionTimeliness, hrd, hdv, hrev]

/-- 三个月答复口径的包装层逆序日期定理（日期合法时），同样不依赖已知截止日。 -/
theorem replyTimeliness_reversed (consultationDay replyDay : Ymd)
    (hcd : consultationDay.valid = true) (hrv : replyDay.valid = true)
    (hrev : replyDay.toOrdinal < consultationDay.toOrdinal) :
    replyTimeliness consultationDay replyDay = .unknown .chronologyViolation := by
  simp [replyTimeliness, hcd, hrv, hrev]

/-- 截止日未确定时，及时性结论同样未定，fail-closed 不猜测：法文二十日口径。
**前提**：两个日期合法且不逆序；否则按错误优先级先报非法日期或逆序。 -/
theorem statuteDecisionTimeliness_unknown (reviewDoneDay decisionDay : Ymd)
    {reason : TimeUnknownReason}
    (hrd : reviewDoneDay.valid = true) (hdv : decisionDay.valid = true)
    (hord : ¬decisionDay.toOrdinal < reviewDoneDay.toOrdinal)
    (h : statuteDecisionDeadline reviewDoneDay = .unknown reason) :
    statuteDecisionTimeliness reviewDoneDay decisionDay = .unknown reason := by
  simp [statuteDecisionTimeliness, hrd, hdv, hord, h, TimeOutcome.bind]

/-- 截止日未确定时，及时性结论同样未定：规章二十个工作日口径（工作日历资料不足时
不得假设为「已确定」）。前提同法文口径。 -/
theorem regulationDecisionTimeliness_unknown (schedule : DaySchedule)
    (reviewDoneDay decisionDay : Ymd) {reason : TimeUnknownReason}
    (hrd : reviewDoneDay.valid = true) (hdv : decisionDay.valid = true)
    (hord : ¬decisionDay.toOrdinal < reviewDoneDay.toOrdinal)
    (h : regulationDecisionDeadline schedule reviewDoneDay = .unknown reason) :
    regulationDecisionTimeliness schedule reviewDoneDay decisionDay = .unknown reason := by
  simp [regulationDecisionTimeliness, hrd, hdv, hord, h, TimeOutcome.bind]

/-- 截止日未确定时，答复及时性同样未定：三个月口径。前提同前。 -/
theorem replyTimeliness_unknown (consultationDay replyDay : Ymd)
    {reason : TimeUnknownReason}
    (hcd : consultationDay.valid = true) (hrv : replyDay.valid = true)
    (hord : ¬replyDay.toOrdinal < consultationDay.toOrdinal)
    (h : replyDeadline consultationDay = .unknown reason) :
    replyTimeliness consultationDay replyDay = .unknown reason := by
  simp [replyTimeliness, hcd, hrv, hord, h, TimeOutcome.bind]

/-- 法文二十日口径的末日本身及时（截止日由内核确定且严格晚于起算日）。 -/
theorem statuteDecision_last_day_timely (reviewDoneDay deadlineDay : Ymd)
    (hrd : reviewDoneDay.valid = true)
    (h : statuteDecisionDeadline reviewDoneDay = .determined deadlineDay) :
    statuteDecisionTimeliness reviewDoneDay deadlineDay = .determined .timely := by
  have hdv : deadlineDay.valid = true := computePeriodEnd_valid h
  have hgt : reviewDoneDay.toOrdinal < deadlineDay.toOrdinal :=
    computePeriodEnd_excludeStart_gt h
  have hord : ¬deadlineDay.toOrdinal < reviewDoneDay.toOrdinal := by omega
  simp [statuteDecisionTimeliness, hrd, hdv, h, hord, TimeOutcome.bind]
  exact withinDeadline_last_day reviewDoneDay deadlineDay hrd hdv hord

/-- 规章二十个工作日口径的末日本身及时。 -/
theorem regulationDecision_last_day_timely (schedule : DaySchedule)
    (reviewDoneDay deadlineDay : Ymd) (hrd : reviewDoneDay.valid = true)
    (h : regulationDecisionDeadline schedule reviewDoneDay = .determined deadlineDay) :
    regulationDecisionTimeliness schedule reviewDoneDay deadlineDay =
      .determined .timely := by
  have hdv : deadlineDay.valid = true := computePeriodEnd_valid h
  have hgt : reviewDoneDay.toOrdinal < deadlineDay.toOrdinal :=
    computePeriodEnd_excludeStart_gt h
  have hord : ¬deadlineDay.toOrdinal < reviewDoneDay.toOrdinal := by omega
  simp [regulationDecisionTimeliness, hrd, hdv, h, hord, TimeOutcome.bind]
  exact withinDeadline_last_day reviewDoneDay deadlineDay hrd hdv hord

/-- 三个月答复期限的末日本身及时。 -/
theorem reply_last_day_timely (consultationDay deadlineDay : Ymd)
    (hcd : consultationDay.valid = true)
    (h : replyDeadline consultationDay = .determined deadlineDay) :
    replyTimeliness consultationDay deadlineDay = .determined .timely := by
  have hdv : deadlineDay.valid = true := computePeriodEnd_valid h
  have hgt : consultationDay.toOrdinal < deadlineDay.toOrdinal :=
    computePeriodEnd_excludeStart_gt h
  have hord : ¬deadlineDay.toOrdinal < consultationDay.toOrdinal := by omega
  simp [replyTimeliness, hcd, hdv, h, hord, TimeOutcome.bind]
  exact withinDeadline_last_day consultationDay deadlineDay hcd hdv hord

/-- 法文二十日决策期限的次日即逾期（末日/次日边界；截止日由内核确定）。 -/
theorem statuteDecision_next_day_expired (reviewDoneDay deadlineDay nextDay : Ymd)
    (hrd : reviewDoneDay.valid = true)
    (h : statuteDecisionDeadline reviewDoneDay = .determined deadlineDay)
    (hn : deadlineDay.nextDay? = some nextDay) :
    statuteDecisionTimeliness reviewDoneDay nextDay = .determined .expired := by
  have hdv : deadlineDay.valid = true := computePeriodEnd_valid h
  have hgt : reviewDoneDay.toOrdinal < deadlineDay.toOrdinal :=
    computePeriodEnd_excludeStart_gt h
  obtain ⟨_, hnv, hno⟩ := addDays?_spec hn
  have hord : ¬nextDay.toOrdinal < reviewDoneDay.toOrdinal := by omega
  have hnv' : (nextDay.valid = false) = False := by simp [hnv]
  simp [statuteDecisionTimeliness, hrd, hnv', h, hord, TimeOutcome.bind]
  exact withinDeadline_next_day_expired reviewDoneDay deadlineDay nextDay hrd hdv hn (by omega)

/-- 规章二十个工作日决策期限的次日即逾期。 -/
theorem regulationDecision_next_day_expired (schedule : DaySchedule)
    (reviewDoneDay deadlineDay nextDay : Ymd)
    (hrd : reviewDoneDay.valid = true)
    (h : regulationDecisionDeadline schedule reviewDoneDay = .determined deadlineDay)
    (hn : deadlineDay.nextDay? = some nextDay) :
    regulationDecisionTimeliness schedule reviewDoneDay nextDay = .determined .expired := by
  have hdv : deadlineDay.valid = true := computePeriodEnd_valid h
  have hgt : reviewDoneDay.toOrdinal < deadlineDay.toOrdinal :=
    computePeriodEnd_excludeStart_gt h
  obtain ⟨_, hnv, hno⟩ := addDays?_spec hn
  have hord : ¬nextDay.toOrdinal < reviewDoneDay.toOrdinal := by omega
  have hnv' : (nextDay.valid = false) = False := by simp [hnv]
  simp [regulationDecisionTimeliness, hrd, hnv', h, hord, TimeOutcome.bind]
  exact withinDeadline_next_day_expired reviewDoneDay deadlineDay nextDay hrd hdv hn (by omega)

/-- 三个月答复期限的次日即逾期（用于钉定「末日/次日」边界；截止日由内核确定）。 -/
theorem reply_next_day_expired (consultationDay deadlineDay nextDay : Ymd)
    (hcd : consultationDay.valid = true)
    (h : replyDeadline consultationDay = .determined deadlineDay)
    (hn : deadlineDay.nextDay? = some nextDay) :
    replyTimeliness consultationDay nextDay = .determined .expired := by
  have hdv : deadlineDay.valid = true := computePeriodEnd_valid h
  have hgt : consultationDay.toOrdinal < deadlineDay.toOrdinal :=
    computePeriodEnd_excludeStart_gt h
  obtain ⟨_, hnv, hno⟩ := addDays?_spec hn
  have hord : ¬nextDay.toOrdinal < consultationDay.toOrdinal := by omega
  have hnv' : (nextDay.valid = false) = False := by simp [hnv]
  simp [replyTimeliness, hcd, hnv', h, hord, TimeOutcome.bind]
  exact withinDeadline_next_day_expired consultationDay deadlineDay nextDay hcd hdv hn (by omega)

/-- 错误优先级回归：工作日历缺失或日程冲突时，逆序日期与非法日期仍按
「非法日期 > 逆序 > 日历缺证/冲突」优先报告，不被日历缺证掩盖。 -/
theorem regulationDecisionTimeliness_priority_concrete :
    regulationDecisionTimeliness (fun _ => DayClass.unknown) ⟨2024, 1, 10⟩ ⟨2024, 1, 9⟩ =
        .unknown .chronologyViolation ∧
      regulationDecisionTimeliness (fun _ => DayClass.conflict) ⟨2024, 1, 10⟩ ⟨2024, 2, 30⟩ =
        .unknown .invalidDate ∧
      regulationDecisionTimeliness (fun _ => DayClass.conflict) ⟨2024, 1, 10⟩ ⟨2024, 1, 9⟩ =
        .unknown .chronologyViolation := by
  decide

/-! ## 四、算例（日历月与二十日法文口径） -/

/-- 法文二十日算例：技术审查 2024-01-01 完成，法文二十日口径截止于 2024-01-21。 -/
theorem art32_statute_decision_deadline_concrete :
    statuteDecisionDeadline ⟨2024, 1, 1⟩ = .determined ⟨2024, 1, 21⟩ := by
  decide

/-- 三个月算例：2024-01-31 征询，三个月后按月末日规则截止于 2024-04-30（末日含本日）。 -/
theorem art32_reply_deadline_concrete :
    replyDeadline ⟨2024, 1, 31⟩ = .determined ⟨2024, 4, 30⟩ := by
  decide

/-- 逆序日期算例（旧版曾判为「及时」）：行为日早于起算日时，及时性为异常未定，
既非 timely 也非 expired。 -/
theorem art32_reversed_date_is_chronology_violation :
    withinDeadline ⟨2024, 1, 10⟩ ⟨2024, 2, 10⟩ ⟨2024, 1, 9⟩ =
      .unknown .chronologyViolation ∧
    withinDeadline ⟨2024, 1, 10⟩ ⟨2024, 4, 10⟩ ⟨2024, 1, 9⟩ =
      .unknown .chronologyViolation := by
  decide

/-- Main.lean 演示输出入口（可执行演示入口，可由 Main 接入调用；本专题 PR 不修改 Main.lean）：第 26 条有效期悬崖、规章延期申请
截止边界与第 32 条两套期限及逆序日期异常口径。 -/
@[legal_auxiliary "可执行演示输出，不承载法律判断"]
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第26条建造许可证期限与延期程序、第32条审查时钟"
  IO.println s!"    - 第26条 有效期月数 120/121/0 时有效={constructionLicenceValid 120} / {constructionLicenceValid 121} / {constructionLicenceValid 0}; 法文层报请（届满+需延期+非例外）={statuteExtensionApprovalRequired ⟨true, true, false, false⟩}; 规章层届满前申请（未届满+需延期+非例外）={regulationExtensionApplicationRequired ⟨false, true, false, false⟩}; 规章层免审批备案={regulationAssessmentFilingRequired ⟨false, true, true, true⟩}"
  IO.println s!"    - 第26条 届满日100的延期申请截止={advanceApplicationDeadlineDay 100}（第70日及时/第71日逾期={advanceApplicationTimely 70 100}/{advanceApplicationTimely 71 100}）"
  IO.println s!"    - 第32条 法文二十日: 2024-01-01审查完成→截止2024-01-21; 三个月: 2024-01-31征询→截止2024-04-30; 逆序日期(2024-01-09早于2024-01-10)判为异常而非及时"


/-! ## 法源与解释绑定

法律条文逐字取自仓内骨架 `CnLawNational/N/Administrative/S066/Part001.lean`（i_49、i_62、i_63）；
配套程序规定取《核动力厂、研究堆、核燃料循环设施安全许可程序规定》（生态环境部令第 8 号，
2019-10-01 施行），本仓库尚无国家库编号，按待登记来源登记并保留逐字引文。 -/

@[legal_source] def art26p2 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 26, "2"⟩, "核设施建造许可证的有效期不得超过十年。有效期届满，需要延期建造的，应当报国务院核安全监督管理部门审查批准。但是，有下列情形之一且经评估不存在安全风险的除外：\n（一）国家政策或者行为导致核设施延期建造；\n（二）用于科学研究的核设施；\n（三）用于工程示范的核设施；\n（四）用于乏燃料后处理的核设施。"⟩
@[legal_source] def art32p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 32, "1"⟩, "国务院核安全监督管理部门应当依照法定条件和程序，对核设施安全许可申请组织安全技术审查，满足核安全要求的，在技术审查完成之日起二十日内，依法作出准予许可的决定。"⟩
@[legal_source] def art32p2 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 32, "2"⟩, "国务院核安全监督管理部门审批核设施建造、运行许可申请时，应当向国务院有关部门和核设施所在地省、自治区、直辖市人民政府征询意见，被征询意见的单位应当在三个月内给予答复。"⟩
@[legal_source] def meeOrder8Art2 : SourceText :=
  ⟨⟨.pending "mee-order-8" "核动力厂、研究堆、核燃料循环设施安全许可程序规定", "2019-10-01", 2, "1"⟩, "在中华人民共和国领域及管辖的其他海域内，民用核动力厂、研究堆、核燃料循环设施（以下统称核设施）的选址、建造、运行、退役等安全许可事项的许可程序，适用本规定。"⟩
@[legal_source] def meeOrder8Art23 : SourceText :=
  ⟨⟨.pending "mee-order-8" "核动力厂、研究堆、核燃料循环设施安全许可程序规定", "2019-10-01", 23, "1"⟩, "国家核安全局对满足核安全要求的核设施安全许可申请，在技术审查完成之日起二十个工作日内，依法作出准予许可的决定，予以公告；对不满足核安全要求的，应当书面通知申请单位并说明理由。"⟩
@[legal_source] def meeOrder8Art28 : SourceText :=
  ⟨⟨.pending "mee-order-8" "核动力厂、研究堆、核燃料循环设施安全许可程序规定", "2019-10-01", 28, "1"⟩, "核设施建造许可证有效期届满，尚未建造完成的，核设施营运单位应当在核设施建造许可证有效期届满三十日前向国家核安全局办理延期手续，经国家核安全局审查批准后方可继续建造活动。有下列情形之一且经评估不存在安全风险的，无需办理延期审批手续，核设施营运单位应当将安全风险评估报告提交国家核安全局备案："⟩

@[legal_model] def modelArt26Cap : LegalModel (Nat → Bool) := LegalModel.mk
  { source := art26p2
    methods := [.literal]
    conclusion := "建造许可证有效期不得超过十年，以月计为不超过一百二十个月且含端点。"
    scopeNote := "只核验法定上限；十年按月折算为建模约定。"
    assumptions := ["一年按十二个月折算。"]
    externalFacts := ["许可证有效期月数。"] } constructionLicenceValid

@[legal_model] def modelArt26Exempt : LegalModel (ConstructionExtensionFacts → Bool) := LegalModel.mk
  { source := art26p2
    methods := [.literal]
    conclusion := "第26条例外须「属于四项列举情形之一」与「经评估不存在安全风险」同时成立；仅具其一仍须报请。"
    scopeNote := "只刻画例外两要件；四项情形的个案归属由外部认定。"
    assumptions := ["四项情形与风险评估均为外部事实。"]
    externalFacts := ["是否属四项情形、是否经评估不存在安全风险。"] } constructionExtensionExempt

@[legal_model] def modelArt26Statute : LegalModel (ConstructionExtensionFacts → Bool) := LegalModel.mk
  { source := art26p2
    methods := [.literal]
    conclusion := "法条文义层：届满且需要延期、又不属例外时，须报国务院核安全监督管理部门审查批准；未届满时该层审批条件不成立。"
    scopeNote := "仅法条文义层的届满后审批；不得读成未届满前无任何手续，配套程序另见第28条。"
    assumptions := ["是否届满与是否需延期为外部事实。"]
    externalFacts := ["届满、需延期、例外。"] } statuteExtensionApprovalRequired

@[legal_model] def modelArt28Apply : LegalModel (ConstructionExtensionFacts → Bool) := LegalModel.mk
  { source := meeOrder8Art28
    methods := [.literal, .systematic]
    supporting := [⟨meeOrder8Art2, .companionNorm, "仅适用于部令第2条范围内设施"⟩]
    conclusion := "部令第28条前段：范围内设施需要延期且非例外的，应当在届满三十日前办理延期手续；该义务不以已经届满为前提。"
    scopeNote := "仅部令第2条范围内的设施；独立的放射性废物处理、贮存、处置设施是否适用待按两法适用范围复核。"
    assumptions := ["本模型不编码部令第2条适用范围；设施是否属部令范围由调用方在建模边界外认定。"]
    externalFacts := ["是否在部令范围内、是否需延期、是否属例外。"] } regulationExtensionApplicationRequired

@[legal_model] def modelArt28File : LegalModel (ConstructionExtensionFacts → Bool) := LegalModel.mk
  { source := meeOrder8Art28
    methods := [.literal, .systematic]
    supporting := [⟨meeOrder8Art2, .companionNorm, "仅适用于部令第2条范围内设施"⟩]
    conclusion := "部令第28条后段：范围内设施属四项情形之一且经评估不存在安全风险的，无需延期审批，但仍应当提交安全风险评估报告备案。"
    scopeNote := "仅部令第2条范围内的设施；备案不是审批，两者不得混同。"
    assumptions := ["本模型不编码部令第2条适用范围；设施是否属部令范围由调用方在建模边界外认定。"]
    externalFacts := ["是否需延期、是否属例外。"] } regulationAssessmentFilingRequired

@[legal_model] def modelArt28Deadline : LegalModel (Int → Int) := LegalModel.mk
  { source := meeOrder8Art28
    methods := [.literal]
    conclusion := "届满三十日前的日序截止为届满日减三十。"
    scopeNote := "只作日序换算；工作日与法定节假日另行核定。"
    assumptions := ["以整数日序表示日期。"]
    externalFacts := ["届满日。"] } advanceApplicationDeadlineDay

@[legal_model] def modelArt28Timely : LegalModel (Int → Int → Bool) := LegalModel.mk
  { source := meeOrder8Art28
    methods := [.literal]
    conclusion := "申请日不晚于届满日减三十即为期限内提出，恰在截止日当日仍属及时。"
    scopeNote := "只判断是否落在「届满三十日前」期限内，不判断材料是否齐备。"
    assumptions := ["含端点读法。"]
    externalFacts := ["申请日与届满日。"] } advanceApplicationTimely

@[legal_model] def modelStatuteDecision : LegalModel (Ymd → TimeOutcome Ymd) := LegalModel.mk
  { source := art32p1
    methods := [.literal]
    conclusion := "法文期限为技术审查完成之日起二十日（本模型取起算日不计入、末日不顺延的口径）；仅适用于满足核安全要求并作出准予许可决定的分支。"
    scopeNote := "仅第32条第1款满足要求分支；不满足分支为书面通知说明理由、未设期限。末日遇休假日是否顺延原文未明，本模型取不顺延。"
    assumptions := ["起算日不计入参考民法典第201条；末日不顺延为建模口径，是否类推第203条待法学复核。"]
    externalFacts := ["技术审查完成日。"] } statuteDecisionDeadline

@[legal_model] def modelRegDecision : LegalModel (DaySchedule → Ymd → TimeOutcome Ymd) := LegalModel.mk
  { source := meeOrder8Art23
    methods := [.literal, .systematic]
    supporting := [⟨art32p1, .companionNorm, "法律第32条第1款二十日口径，部令具体化为工作日"⟩,
                   ⟨meeOrder8Art2, .companionNorm, "适用范围"⟩]
    conclusion := "部令第23条把法文二十日具体化为二十个工作日；工作日历为外部输入，资料不足或冲突时 fail-closed。"
    scopeNote := "仅满足核安全要求分支；不与法文二十日相互折算。"
    assumptions := ["工作日历经核定。"]
    externalFacts := ["技术审查完成日与法定节假日安排。"] } regulationDecisionDeadline

@[legal_model] def modelReply : LegalModel (Ymd → TimeOutcome Ymd) := LegalModel.mk
  { source := art32p2
    methods := [.literal]
    conclusion := "被征询单位应当在征询后三个月内答复，以日历月精确截止、末日含本日。"
    scopeNote := "仅第32条第2款建造、运行许可审批的征询；转让、变更、迁移征询未重申期限。"
    assumptions := ["不使用九十日近似；末日不顺延待复核。"]
    externalFacts := ["征询日。"] } replyDeadline

@[legal_model] def modelWithin : LegalModel (Ymd → Ymd → Ymd → TimeOutcome Timeliness) := LegalModel.mk
  { source := art32p1
    methods := [.literal, .systematic]
    supporting := [⟨art32p2, .relatedProvision, "第32条第2款征询答复期限同样以该判定器核验"⟩,
                   ⟨meeOrder8Art23, .companionNorm, "部令第23条第1款二十个工作日口径同样以该判定器核验"⟩]
    conclusion := "在起算日至截止日之间判定及时性：末日含本日及时、次日逾期；逆序日期判为异常、非法日期判为未定。"
    scopeNote := "只给出两值及时性判定与异常分支，不判定其他程序条件。"
    assumptions := ["日期合法性与截止日确定性由调用方保证。"]
    externalFacts := ["起算日、截止日与行为日。"] } withinDeadline

@[legal_model] def modelStatuteTimeliness : LegalModel (Ymd → Ymd → TimeOutcome Timeliness) := LegalModel.mk
  { source := art32p1
    methods := [.literal, .systematic]
    conclusion := "法文二十日口径的及时性：截止日由二十日期间计算，末日本身及时、次日逾期，逆序日期为异常。"
    scopeNote := "仅满足核安全要求分支的期限核验。"
    assumptions := ["截止日由内核日期运算确定。"]
    externalFacts := ["技术审查完成日与决定日。"] } statuteDecisionTimeliness

@[legal_model] def modelRegTimeliness : LegalModel (DaySchedule → Ymd → Ymd → TimeOutcome Timeliness) := LegalModel.mk
  { source := meeOrder8Art23
    methods := [.literal, .systematic]
    conclusion := "规章二十个工作日口径的及时性，工作日历未核定或冲突时结果为未定。"
    scopeNote := "仅满足核安全要求分支；不与其他期限口径混用。"
    assumptions := ["工作日历经核定。"]
    externalFacts := ["技术审查完成日、决定日与节假日安排。"] } regulationDecisionTimeliness

@[legal_model] def modelReplyTimeliness : LegalModel (Ymd → Ymd → TimeOutcome Timeliness) := LegalModel.mk
  { source := art32p2
    methods := [.literal]
    conclusion := "三个月答复期限的及时性：末日含本日及时、次日逾期，逆序答复为异常。"
    scopeNote := "仅第32条第2款征询答复期限。"
    assumptions := ["日历月精确截止。"]
    externalFacts := ["征询日与答复日。"] } replyTimeliness

/-! ### 第 26、32 条全量官方条款单元映射与 NormVerify 结构化对照 -/

/-- 第 26、32 条全部官方款项规范单元标识。 -/
@[legal_model, legal_non_action]
inductive TimelineNormUnit where
  | art26p1
  | art26p2Intro
  | art26p2Item1
  | art26p2Item2
  | art26p2Item3
  | art26p2Item4
  | art26p3
  | art32p1
  | art32p2
  deriving DecidableEq, Repr

@[legal_model] def art26p1UnitModel : LegalModel (List TimelineNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 26, "1"⟩,
     "核设施营运单位取得核设施建造许可证后，应当确保核设施整体性能满足核安全标准的要求。"⟩
    "第26条第1款规定取得建造许可证后确保核设施整体性能满足核安全标准的义务。"
    "仅核对第26条第1款全文与抽取记录对照。"
    [.art26p1]

@[legal_model] def art26p1UnitMapping : EnumerationMapping art26p1UnitModel :=
  art26p1UnitModel.mapSingleExplicit "核设施营运单位取得核设施建造许可证后，应当确保核设施整体性能满足核安全标准的要求。" [.art26p1]

@[norm_projection] def art26p1UnitProjection : EnumerationProjection art26p1UnitModel :=
  art26p1UnitMapping.statement .duty "核设施营运单位"
    (decode := art26p1UnitMapping.decodeWrapped "核设施营运单位取得核设施建造许可证后，应当" "。")
    (prerequisites := ["取得核设施建造许可证后"])

@[legal_model] def art26p2IntroUnitModel : LegalModel (List TimelineNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 26, "2"⟩,
     "核设施建造许可证的有效期不得超过十年。有效期届满，需要延期建造的，应当报国务院核安全监督管理部门审查批准。但是，有下列情形之一且经评估不存在安全风险的除外："⟩
    "第26条第2款规定建造许可证十年上限、延期审批义务及经评估无安全风险的四项例外导语。"
    "仅核对第26条第2款导语与抽取记录对照；四项例外情形另按子项映射。"
    [.art26p2Intro]

@[legal_model] def art26p2IntroUnitMapping : EnumerationMapping art26p2IntroUnitModel :=
  art26p2IntroUnitModel.mapSingleExplicit
    "核设施建造许可证的有效期不得超过十年。有效期届满，需要延期建造的，应当报国务院核安全监督管理部门审查批准。但是，有下列情形之一且经评估不存在安全风险的除外："
    [.art26p2Intro]

@[norm_projection] def art26p2IntroUnitProjection : EnumerationProjection art26p2IntroUnitModel :=
  art26p2IntroUnitMapping.statement .duty "核设施营运单位"
    (decode := art26p2IntroUnitMapping.decodeExact
      "报国务院核安全监督管理部门审查批准延期建造"
      "核设施建造许可证的有效期不得超过十年。有效期届满，需要延期建造的，应当报国务院核安全监督管理部门审查批准。但是，有下列情形之一且经评估不存在安全风险的除外：")
    (prerequisites := ["核设施建造许可证有效期届满", "需要延期建造"])
    (exceptions := [
      "国家政策或者行为导致核设施延期建造",
      "用于科学研究的核设施",
      "用于工程示范的核设施",
      "用于乏燃料后处理的核设施"
    ])
    (proceduralTiming := some "有效期届满")
    (quantityConstraint := some "有效期不得超过十年")

@[legal_model] def art26p2ItemsModel : LegalModel (List TimelineNormUnit) :=
  LegalModel.literal art26p2
    "第26条第2款列明四项经评估不存在安全风险的建造许可证延期例外情形。"
    "逐项覆盖第26条第2款第（一）项至第（四）项全部实质原文。"
    [.art26p2Item1, .art26p2Item2, .art26p2Item3, .art26p2Item4]
    (supporting := [
      .related (art26p2.atPosition 26 "2.1" "（一）国家政策或者行为导致核设施延期建造；") "第26条第2款第（一）项",
      .related (art26p2.atPosition 26 "2.2" "（二）用于科学研究的核设施；") "第26条第2款第（二）项",
      .related (art26p2.atPosition 26 "2.3" "（三）用于工程示范的核设施；") "第26条第2款第（三）项",
      .related (art26p2.atPosition 26 "2.4" "（四）用于乏燃料后处理的核设施。") "第26条第2款第（四）项"])

@[legal_model] def art26p2ItemsMapping : EnumerationMapping art26p2ItemsModel :=
  art26p2ItemsModel.mapAtoms [
    ("（一）国家政策或者行为导致核设施延期建造；", .art26p2Item1),
    ("（二）用于科学研究的核设施；", .art26p2Item2),
    ("（三）用于工程示范的核设施；", .art26p2Item3),
    ("（四）用于乏燃料后处理的核设施。", .art26p2Item4)]

@[legal_model] def art26p3UnitModel : LegalModel (List TimelineNormUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 26, "3"⟩,
     "核设施建造完成后应当进行调试，验证其是否满足设计的核安全要求。"⟩
    "第26条第3款规定核设施建造完成后进行调试并验证设计核安全要求的义务。"
    "仅核对第26条第3款全文与抽取记录对照。"
    [.art26p3]

@[legal_model] def art26p3UnitMapping : EnumerationMapping art26p3UnitModel :=
  art26p3UnitModel.mapSingleExplicit "核设施建造完成后应当进行调试，验证其是否满足设计的核安全要求。" [.art26p3]

@[norm_projection] def art26p3UnitProjection : EnumerationProjection art26p3UnitModel :=
  art26p3UnitMapping.statement .duty "核设施营运单位"
    (decode := art26p3UnitMapping.decodeWrapped "核设施建造完成后应当" "。")
    (prerequisites := ["核设施建造完成后"])
    (proceduralTiming := some "建造完成后")

@[legal_model] def art32p1UnitModel : LegalModel (List TimelineNormUnit) :=
  art32p1.literalModel
    "第32条第1款规定组织安全技术审查并在技术审查完成之日起二十日内依法作出准予许可决定。"
    "仅核对第32条第1款全文与抽取记录对照。"
    [.art32p1]

@[legal_model] def art32p1UnitMapping : EnumerationMapping art32p1UnitModel :=
  art32p1UnitModel.mapSingleExplicit
    "国务院核安全监督管理部门应当依照法定条件和程序，对核设施安全许可申请组织安全技术审查，满足核安全要求的，在技术审查完成之日起二十日内，依法作出准予许可的决定。"
    [.art32p1]

@[norm_projection] def art32p1UnitProjection : EnumerationProjection art32p1UnitModel :=
  art32p1UnitMapping.statement .procedure "国务院核安全监督管理部门"
    (decode := art32p1UnitMapping.decodeExact
      "组织安全技术审查，在技术审查完成之日起二十日内依法作出准予许可的决定"
      "国务院核安全监督管理部门应当依照法定条件和程序，对核设施安全许可申请组织安全技术审查，满足核安全要求的，在技术审查完成之日起二十日内，依法作出准予许可的决定。")
    (prerequisites := ["核设施安全许可申请满足核安全要求"])
    (proceduralTiming := some "技术审查完成之日起二十日内")
    (quantityConstraint := some "二十日")

@[legal_model] def art32p2UnitModel : LegalModel (List TimelineNormUnit) :=
  art32p2.literalModel
    "第32条第2款规定审批建造、运行许可申请时的征询意见及被征询单位三个月答复期限。"
    "仅核对第32条第2款全文与抽取记录对照。"
    [.art32p2]

@[legal_model] def art32p2UnitMapping : EnumerationMapping art32p2UnitModel :=
  art32p2UnitModel.mapSingleExplicit
    "国务院核安全监督管理部门审批核设施建造、运行许可申请时，应当向国务院有关部门和核设施所在地省、自治区、直辖市人民政府征询意见，被征询意见的单位应当在三个月内给予答复。"
    [.art32p2]

@[norm_projection] def art32p2UnitProjection : EnumerationProjection art32p2UnitModel :=
  art32p2UnitMapping.statement .procedure "国务院核安全监督管理部门"
    (decode := art32p2UnitMapping.decodeWrapped
      "国务院核安全监督管理部门审批核设施建造、运行许可申请时，应当"
      "，被征询意见的单位应当在三个月内给予答复。")
    (prerequisites := ["审批核设施建造、运行许可申请时"])
    (quantityConstraint := some "三个月内给予答复")

end CnLaw.Semantics.NuclearSafetyTimeline
