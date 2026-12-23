import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions

/-!
# 《中华人民共和国劳动争议调解仲裁法》仲裁时效、申请与答辩送达（第27、28、30条）

- 官方法源：《中华人民共和国劳动争议调解仲裁法》（2007年12月29日通过，2008年5月1日施行，
  `cn_09_007`，固定语料 `corpus/labor_arbitration_law.md`）。
- 覆盖范围：第三章第二节申请和受理第27、28、30条。
  第29条（五日受理审查与不予受理或逾期起诉）已由同法律专题
  `CnLaw.Semantics.Procedural.LaborArbitration.MediationAccess` 建模覆盖，本文件不重复登记。
- 精确日历与多解释口径：
  1. 第27条一年仲裁时效严格复用 `CnLaw.TimePeriod.computePeriodEnd`（`PeriodSpec.years 1`），
     杜绝 365 天近似，精确处理闰年 2 月 29 日截断至次年 2 月 28 日；
  2. 就第27条第1款“从当事人知道或者应当知道其权利被侵害之日起计算”是否包含起算当日，
     并列建模排除起算日（`StartRule.excludeStartDay`）与包含起算日（`StartRule.includeStartDay`）
     两项 `.unverified` 候选解释并证明非空 `DisagreeOn` 边界分歧；
  3. 第30条“五日内”“十日内”在本法原文未明示自然日或工作日，配套规章《劳动人事争议仲裁办案规则》
     第80条明确“三日”“五日”“十日”指工作日；本模块以 `PeriodSpec.workingDays` 与 `PeriodSpec.days`
     显式对照呈现，不做静默混同。
-/

namespace CnLaw.Semantics.Procedural.LaborDisputeArbitration.LimitationAndFiling

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Procedural.LaborDisputeArbitration.Editions

/-- 便捷纯工作日历（全部自然日均视为工作日，用于无节假日顺延场景的精确公历测试）。 -/
@[legal_auxiliary "用于纯公历到期日核验的无节假日日历基线"]
def calendarOnlySchedule : DaySchedule := fun _ => .workday

/-- 两个有效 `Ymd` 之间的小于等于比较（基于严格保序的公历序数 `toOrdinal`）。 -/
@[legal_auxiliary "公历日期有效性校验与序数先后比较"]
def ymdLe? (a b : Ymd) : Option Bool :=
  if a.valid && b.valid then some (decide (a.toOrdinal ≤ b.toOrdinal)) else none

/-! ## 第27条：一年仲裁时效、中断、中止与存续期间拖欠劳动报酬例外 -/

/-- 第27条第2款明列的三项仲裁时效中断事由。 -/
@[legal_model, legal_non_action] inductive Art27InterruptionGround where
  | assertedRightToOtherParty
  | requestedReliefFromAuthority
  | otherPartyAgreedToPerform
  deriving DecidableEq, Repr

/-- 第27条第2款仲裁时效中断事由清单。 -/
@[legal_model] def art27InterruptionGrounds : LegalModel (List Art27InterruptionGround) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 27) "2"
      "前款规定的仲裁时效，因当事人一方向对方当事人主张权利，或者向有关部门请求权利救济，或者对方当事人同意履行义务而中断。从中断时起，仲裁时效期间重新计算。")
    "当事人主张权利、向有关部门请求权利救济或对方同意履行义务三项事由均可触发仲裁时效中断并重新计算一年。"
    "仅刻画第27条第2款明列的三项中断事由；具体送达与证据认定另由外部事实核定。"
    [.assertedRightToOtherParty, .requestedReliefFromAuthority, .otherPartyAgreedToPerform]

/-- 第27条第2款中断事由原文词项映射。 -/
@[legal_model] def art27InterruptionGroundTerms :
    LegalModel.EnumerationMapping art27InterruptionGrounds :=
  art27InterruptionGrounds.mapAtoms [
    ("当事人一方向对方当事人主张权利", .assertedRightToOtherParty),
    ("向有关部门请求权利救济", .requestedReliefFromAuthority),
    ("对方当事人同意履行义务", .otherPartyAgreedToPerform)
  ]

/-- 第27条第3款明列的两项仲裁时效中止事由。 -/
@[legal_model, legal_non_action] inductive Art27SuspensionGround where
  | forceMajeure
  | otherJustifiableReason
  deriving DecidableEq, Repr

/-- 第27条第3款仲裁时效中止事由清单。 -/
@[legal_model] def art27SuspensionGrounds : LegalModel (List Art27SuspensionGround) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 27) "3"
      "因不可抗力或者有其他正当理由，当事人不能在本条第一款规定的仲裁时效期间申请仲裁的，仲裁时效中止。从中止时效的原因消除之日起，仲裁时效期间继续计算。")
    "因不可抗力或其他正当理由不能在时效期间内申请仲裁的，仲裁时效中止，自原因消除之日起继续计算剩余期间。"
    "未对“其他正当理由”作封闭列举，须结合个案客观障碍由外部核定。"
    [.forceMajeure, .otherJustifiableReason]

/-- 第27条第3款中止事由原文词项映射。 -/
@[legal_model] def art27SuspensionGroundTerms :
    LegalModel.EnumerationMapping art27SuspensionGrounds :=
  art27SuspensionGrounds.mapAtoms [
    ("不可抗力", .forceMajeure),
    ("其他正当理由", .otherJustifiableReason)
  ]

/-- 第27条第1款一年仲裁时效期满日精确公历计算输入。 -/
@[legal_model] structure Art27PeriodInput where
  startDate : Ymd
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第27条第1款：按精确公历计算一年仲裁时效届满日（复用 `TimePeriod.computePeriodEnd`）。 -/
@[legal_model] def art27OneYearDeadline : LegalModel (Art27PeriodInput → TimeOutcome Ymd) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 27) "1"
      "劳动争议申请仲裁的时效期间为一年。仲裁时效期间从当事人知道或者应当知道其权利被侵害之日起计算。")
    "一年仲裁时效按精确公历年计算（含闰年 2 月 29 日截断至次年 2 月 28 日），支持显式选择排除或包含起算日以及法定节假日顺延规则。"
    "本函数计算法定期间届满日，不替代仲裁委员会对当事人实际知悉时间点的证据认定。"
    (assumptions := ["复用 CnLaw.TimePeriod.computePeriodEnd 计算精确公历一年，禁止 365 天近似。"])
    (externalFacts := ["当事人知道或应当知道权利被侵害之日、所适用的起算日计日规则与节假日日历。"])
    (fun inp =>
      computePeriodEnd inp.startDate (.years 1) inp.startRule inp.holidayPolicy inp.schedule)

/-- 第27条第1款全称计算等式：对任意日期、起算日规则、节假日顺延策略与日历，精确委托 `TimePeriod.computePeriodEnd (.years 1)`。 -/
theorem art27_one_year_deadline_eq (inp : Art27PeriodInput) :
    art27OneYearDeadline.expected inp =
      computePeriodEnd inp.startDate (.years 1) inp.startRule inp.holidayPolicy inp.schedule := rfl

/-- 第27条第1款精确公历年与闰年边界：2024-02-29 起算排除当日届满于 2025-02-28（非365天近似）；
2024-03-01 起算排除当日届满于 2025-03-01，包含当日届满于 2025-02-28。 -/
theorem art27_one_year_exact_calendar_and_leap :
    art27OneYearDeadline.expected
      ⟨⟨2024, 2, 29⟩, .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .determined ⟨2025, 2, 28⟩ ∧
    art27OneYearDeadline.expected
      ⟨⟨2024, 3, 1⟩, .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .determined ⟨2025, 3, 1⟩ ∧
    art27OneYearDeadline.expected
      ⟨⟨2024, 3, 1⟩, .includeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .determined ⟨2025, 2, 28⟩ := by
  decide

/-- 第27条第1款起算日计日规则双读法对照场景。 -/
@[legal_model] structure Art27StartDayBoundaryCase where
  startDate : Ymd
  filingDate : Ymd
  deriving DecidableEq, Repr

/-- 第27条第1款双起算日读法并行核验输出（模型对照结果结构，非条文明列）。 -/
@[legal_auxiliary "第27条起算日双候选读法并行输出结构"]
structure Art27DualStartDayResult where
  timelyIfExcludeStartDay : Option Bool
  timelyIfIncludeStartDay : Option Bool
  deriving DecidableEq, Repr

/-- 第27条第1款起算日双读法对照模型：在无节假日顺延条件下并行计算“起算日不计入”与“起算日计入”两种时效结论。 -/
@[legal_model] def art27StartDayDualEval :
    LegalModel (Art27StartDayBoundaryCase → Art27DualStartDayResult) :=
  LegalModel.literal
    art27OneYearDeadline.reading.source
    "本法原文表述为“从……之日起计算”，未独立规定起算当日是否计入；本模型在无节假日顺延基线上并行评估排除起算日（类推《民法典》第201条第1款）与包含起算日（字面含当日）两项读法。"
    "两项读法在候选解释层均标为 `.unverified` 待法学复核，不自动选边。"
    (methods := [.literal, .systematic])
    (externalFacts := ["知悉侵权日 `startDate` 与申请仲裁日 `filingDate` 均经核定且不涉及法定节假日顺延。"])
    (fun c =>
      let check (rule : StartRule) : Option Bool :=
        match art27OneYearDeadline.expected ⟨c.startDate, rule, .noRollover, calendarOnlySchedule⟩ with
        | .determined endDay =>
          match ymdLe? c.startDate c.filingDate, ymdLe? c.filingDate endDay with
          | some true, some ok => some ok
          | _, _ => none
        | .unknown _ => none
      ⟨check .excludeStartDay, check .includeStartDay⟩)

/-- 候选解释一（排除起算日）：参照民事期间通例不计入起算当日，自次日起算满一年。 -/
@[legal_model] def art27ExcludeStartDayCandidate :
    Interpretation.Candidate Art27StartDayBoundaryCase where
  id := "cn_09_007-art27-exclude-start-day"
  provisionId := "cn_09_007:2008-05-01:27.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《劳动争议调解仲裁法》第27条第1款（参照民事期间起算日不计入口径）"
             scopeNote := "无节假日顺延基线；未核验本法是否直接适用《民法典》第201条第1款，待法学复核。" }
  status := .unverified
  applies := fun c => c.startDate.valid = true ∧ c.filingDate.valid = true
  holds := fun c => (art27StartDayDualEval.expected c).timelyIfExcludeStartDay = some true

/-- 候选解释二（包含起算日）：依“从……之日起计算”字面含起算当日，届满日提前一日。 -/
@[legal_model] def art27IncludeStartDayCandidate :
    Interpretation.Candidate Art27StartDayBoundaryCase where
  id := "cn_09_007-art27-include-start-day"
  provisionId := "cn_09_007:2008-05-01:27.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《劳动争议调解仲裁法》第27条第1款（字面包含起算当日口径）"
             scopeNote := "无节假日顺延基线；按字面包含起算日计算，待法学复核。" }
  status := .unverified
  applies := fun c => c.startDate.valid = true ∧ c.filingDate.valid = true
  holds := fun c => (art27StartDayDualEval.expected c).timelyIfIncludeStartDay = some true

/-- 第27条第1款双候选读法并列容器（不自动选边，交法学复核）。 -/
@[legal_model] structure Art27StartDayCandidatePair where
  excludeStartDay : Interpretation.Candidate Art27StartDayBoundaryCase
  includeStartDay : Interpretation.Candidate Art27StartDayBoundaryCase

/-- 第27条第1款双候选解释直接法源绑定。 -/
@[legal_model] def art27StartDayCandidates : LegalModel Art27StartDayCandidatePair :=
  LegalModel.literal
    art27OneYearDeadline.reading.source
    "将第27条第1款“从……之日起计算”的排除起算日与包含起算日两项未核验候选解释并列绑定于本法源。"
    "两项候选均保持 `.unverified` 状态，不进入现行规则集，交由法学复核者裁断。"
    (methods := [.literal, .systematic])
    ⟨art27ExcludeStartDayCandidate, art27IncludeStartDayCandidate⟩

/-- 第27条第1款双起算日读法全称精确刻画与分歧域：对任意有效起算日与申请日，
精确刻画排除起算日与包含起算日两项候选读法的成立条件及其精确分歧域（即 `filingDate` 恰落在包含起算日届满日之后且不超过排除起算日届满日，或二者序数不等的区间）。 -/
theorem art27_start_day_dual_full_spec (c : Art27StartDayBoundaryCase)
    (hs : c.startDate.valid = true) (hf : c.filingDate.valid = true) :
    (art27StartDayCandidates.expected.excludeStartDay.holds c ↔
      ∃ eEx, c.startDate.addYearsClamped? 1 = some eEx ∧ eEx.valid = true ∧
        c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eEx.toOrdinal) ∧
    (art27StartDayCandidates.expected.includeStartDay.holds c ↔
      ∃ eIn, c.startDate.addYearsInclusive? 1 = some eIn ∧ eIn.valid = true ∧
        c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eIn.toOrdinal) ∧
    (((art27StartDayCandidates.expected.excludeStartDay.holds c ∧
       ¬ art27StartDayCandidates.expected.includeStartDay.holds c) ∨
      (art27StartDayCandidates.expected.includeStartDay.holds c ∧
       ¬ art27StartDayCandidates.expected.excludeStartDay.holds c)) ↔
      (∃ eEx eIn, c.startDate.addYearsClamped? 1 = some eEx ∧ eEx.valid = true ∧
        c.startDate.addYearsInclusive? 1 = some eIn ∧ eIn.valid = true ∧
        c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧
        ((c.filingDate.toOrdinal ≤ eEx.toOrdinal ∧ eIn.toOrdinal < c.filingDate.toOrdinal) ∨
         (c.filingDate.toOrdinal ≤ eIn.toOrdinal ∧ eEx.toOrdinal < c.filingDate.toOrdinal)))) := by
  have hExEq :
      art27StartDayCandidates.expected.excludeStartDay.holds c ↔
        ∃ eEx, c.startDate.addYearsClamped? 1 = some eEx ∧ eEx.valid = true ∧
          c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eEx.toOrdinal := by
    simp only [art27StartDayCandidates, art27ExcludeStartDayCandidate, art27StartDayDualEval,
      art27OneYearDeadline, LegalModel.literal, computePeriodEnd, computeRawPeriodEnd, hs,
      Bool.not_true, Bool.false_eq_true, ite_false]
    cases h1 : c.startDate.addYearsClamped? 1 with
    | none => simp
    | some eEx =>
      by_cases hv : eEx.valid = true
      · by_cases hle1 : c.startDate.toOrdinal ≤ c.filingDate.toOrdinal
        · by_cases hle2 : c.filingDate.toOrdinal ≤ eEx.toOrdinal <;>
            simp [ymdLe?, hs, hf, hv, hle1, hle2]
        · simp [ymdLe?, hs, hf, hv, hle1]
      · simp [ymdLe?, hs, hf, hv]
  have hInEq :
      art27StartDayCandidates.expected.includeStartDay.holds c ↔
        ∃ eIn, c.startDate.addYearsInclusive? 1 = some eIn ∧ eIn.valid = true ∧
          c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eIn.toOrdinal := by
    simp only [art27StartDayCandidates, art27IncludeStartDayCandidate, art27StartDayDualEval,
      art27OneYearDeadline, LegalModel.literal, computePeriodEnd, computeRawPeriodEnd, hs,
      Bool.not_true, Bool.false_eq_true, ite_false]
    cases h2 : c.startDate.addYearsInclusive? 1 with
    | none => simp
    | some eIn =>
      by_cases hv : eIn.valid = true
      · by_cases hle1 : c.startDate.toOrdinal ≤ c.filingDate.toOrdinal
        · by_cases hle2 : c.filingDate.toOrdinal ≤ eIn.toOrdinal <;>
            simp [ymdLe?, hs, hf, hv, hle1, hle2]
        · simp [ymdLe?, hs, hf, hv, hle1]
      · simp [ymdLe?, hs, hf, hv]
  refine ⟨hExEq, hInEq, ?_⟩
  rw [hExEq, hInEq]
  cases h1 : c.startDate.addYearsClamped? 1 with
  | none =>
    cases h2 : c.startDate.addYearsInclusive? 1 with
    | none => simp
    | some eIn =>
      have hne : c.startDate.addYearsClamped? 1 ≠ none := by
        simp [Ymd.addYearsClamped?, hs]
      exact absurd h1 hne
  | some eEx =>
    cases h2 : c.startDate.addYearsInclusive? 1 with
    | none =>
      have hne : c.startDate.addYearsInclusive? 1 ≠ none := by
        simp [Ymd.addYearsInclusive?, Ymd.addMonthsInclusive?, hs]
        split <;> simp
      exact absurd h2 hne
    | some eIn =>
      have hv1 : eEx.valid = true := (addYearsClamped?_valid h1).2
      have hv2 : eIn.valid = true := (addMonthsInclusive?_valid h2).2
      have hExSimpl : (∃ eEx_1, some eEx = some eEx_1 ∧ eEx_1.valid = true ∧
          c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eEx_1.toOrdinal) ↔
          (c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eEx.toOrdinal) := by
        constructor
        · rintro ⟨e, he, _, hle1, hle2⟩; injection he with he'; subst he'; exact ⟨hle1, hle2⟩
        · rintro ⟨hle1, hle2⟩; exact ⟨eEx, rfl, hv1, hle1, hle2⟩
      have hInSimpl : (∃ eIn_1, some eIn = some eIn_1 ∧ eIn_1.valid = true ∧
          c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eIn_1.toOrdinal) ↔
          (c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧ c.filingDate.toOrdinal ≤ eIn.toOrdinal) := by
        constructor
        · rintro ⟨e, he, _, hle1, hle2⟩; injection he with he'; subst he'; exact ⟨hle1, hle2⟩
        · rintro ⟨hle1, hle2⟩; exact ⟨eIn, rfl, hv2, hle1, hle2⟩
      have hRhsSimpl : (∃ eEx_1 eIn_1, some eEx = some eEx_1 ∧ eEx_1.valid = true ∧
          some eIn = some eIn_1 ∧ eIn_1.valid = true ∧ c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧
          ((c.filingDate.toOrdinal ≤ eEx_1.toOrdinal ∧ eIn_1.toOrdinal < c.filingDate.toOrdinal) ∨
           (c.filingDate.toOrdinal ≤ eIn_1.toOrdinal ∧ eEx_1.toOrdinal < c.filingDate.toOrdinal))) ↔
          (c.startDate.toOrdinal ≤ c.filingDate.toOrdinal ∧
           ((c.filingDate.toOrdinal ≤ eEx.toOrdinal ∧ eIn.toOrdinal < c.filingDate.toOrdinal) ∨
            (c.filingDate.toOrdinal ≤ eIn.toOrdinal ∧ eEx.toOrdinal < c.filingDate.toOrdinal))) := by
        constructor
        · rintro ⟨e1, e2, he1, _, he2, _, hle0, hdis⟩
          injection he1 with he1'; injection he2 with he2'; subst he1'; subst he2'
          exact ⟨hle0, hdis⟩
        · rintro ⟨hle0, hdis⟩; exact ⟨eEx, eIn, rfl, hv1, rfl, hv2, hle0, hdis⟩
      rw [hExSimpl, hInSimpl, hRhsSimpl]
      by_cases h0 : c.startDate.toOrdinal ≤ c.filingDate.toOrdinal <;>
        by_cases ha : c.filingDate.toOrdinal ≤ eEx.toOrdinal <;>
        by_cases hb : c.filingDate.toOrdinal ≤ eIn.toOrdinal <;>
        simp [h0, ha, hb] <;> omega

/-- 第27条第1款双读法非空且非重言分歧定理：2024-03-01 知悉侵权并于 2025-03-01 申请仲裁时，
排除起算日读法认定未逾期、包含起算日读法认定已逾期；在 2025-02-28 申请时两读法均成立，
在 2025-03-02 申请时两读法均不成立（证明两项候选均非重言真或恒假，且均保持 `.unverified`）。 -/
theorem art27_start_day_candidates_disagree :
    let witness : Art27StartDayBoundaryCase := ⟨⟨2024, 3, 1⟩, ⟨2025, 3, 1⟩⟩
    Interpretation.DisagreeOn
      (fun c => c.startDate.valid = true ∧ c.filingDate.valid = true)
      art27StartDayCandidates.expected.excludeStartDay.holds
      art27StartDayCandidates.expected.includeStartDay.holds ∧
    (art27StartDayDualEval.expected witness) = ⟨some true, some false⟩ ∧
    (art27StartDayDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2025, 2, 28⟩⟩) = ⟨some true, some true⟩ ∧
    (art27StartDayDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2025, 3, 2⟩⟩) = ⟨some false, some false⟩ ∧
    art27StartDayCandidates.expected.excludeStartDay.isCurrent = false ∧
    art27StartDayCandidates.expected.includeStartDay.isCurrent = false := by
  refine ⟨⟨⟨⟨2024, 3, 1⟩, ⟨2025, 3, 1⟩⟩, by decide, Or.inl ⟨?_, ?_⟩⟩,
    by decide, by decide, by decide, rfl, rfl⟩
  · simp only [art27StartDayCandidates, LegalModel.literal, art27ExcludeStartDayCandidate]; decide
  · simp only [art27StartDayCandidates, LegalModel.literal, art27IncludeStartDayCandidate]; decide

/-- 第27条第2款仲裁时效中断重启判定输出（模型输出标签，非条文明列）。 -/
@[legal_auxiliary "第27条第2款中断后重启计算输出"]
inductive Art27InterruptionOutcome where
  | restarted (newDeadline : Ymd)
  | noInterruptionOrExpired
  | undetermined
  deriving DecidableEq, Repr

/-- 第27条第2款时效中断事实输入。 -/
@[legal_model] structure Art27InterruptionFacts where
  initialStart : Ymd
  ground : Art27InterruptionGround
  groundEstablished : FactStatus
  interruptionDate : Ymd
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第27条第2款：在原一年时效期间内发生法定中断事由的，自中断之日起重新计算一年；逾期发生的中断不能复活已届满时效。 -/
@[legal_model] def art27InterruptionRestart :
    LegalModel (Art27InterruptionFacts → Art27InterruptionOutcome) :=
  LegalModel.literal
    art27InterruptionGrounds.reading.source
    "三类法定中断事由须核定成立且发生在原一年时效期间内，方自中断日起重新起算一年；中断事由未决返回未决，逾期则不得重启。"
    "仅处理单次中断；多次顺次中断可通过重复应用本规则组合。"
    (externalFacts := ["原起算日、中断事由是否成立及中断发生日期。"])
    (fun f =>
      match f.groundEstablished with
      | .negated => .noInterruptionOrExpired
      | .undetermined => .undetermined
      | .established =>
        let _ := f.ground
        match computePeriodEnd f.initialStart (.years 1) f.startRule f.holidayPolicy f.schedule with
        | .unknown _ => .undetermined
        | .determined initialEnd =>
          match ymdLe? f.initialStart f.interruptionDate, ymdLe? f.interruptionDate initialEnd with
          | some true, some true =>
            match computePeriodEnd f.interruptionDate (.years 1) f.startRule f.holidayPolicy f.schedule with
            | .determined nextEnd => .restarted nextEnd
            | .unknown _ => .undetermined
          | some true, some false => .noInterruptionOrExpired
          | _, _ => .undetermined)

/-- 第27条第2款全称分流与未决保留：精确刻画中断事由否定、未决及成立（期内重启 vs 逾期不重启）全部分支。 -/
theorem art27_interruption_tristate_universal (f : Art27InterruptionFacts) :
    (f.groundEstablished = .undetermined → art27InterruptionRestart.expected f = .undetermined) ∧
    (f.groundEstablished = .negated → art27InterruptionRestart.expected f = .noInterruptionOrExpired) ∧
    (∀ initialEnd nextEnd,
      f.groundEstablished = .established →
      computePeriodEnd f.initialStart (.years 1) f.startRule f.holidayPolicy f.schedule =
        .determined initialEnd →
      ymdLe? f.initialStart f.interruptionDate = some true →
      ymdLe? f.interruptionDate initialEnd = some true →
      computePeriodEnd f.interruptionDate (.years 1) f.startRule f.holidayPolicy f.schedule =
        .determined nextEnd →
      art27InterruptionRestart.expected f = .restarted nextEnd) ∧
    (∀ initialEnd,
      f.groundEstablished = .established →
      computePeriodEnd f.initialStart (.years 1) f.startRule f.holidayPolicy f.schedule =
        .determined initialEnd →
      ymdLe? f.initialStart f.interruptionDate = some true →
      ymdLe? f.interruptionDate initialEnd = some false →
      art27InterruptionRestart.expected f = .noInterruptionOrExpired) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [art27InterruptionRestart, LegalModel.literal, h]
  · intro h; simp [art27InterruptionRestart, LegalModel.literal, h]
  · intro ie ne h1 h2 h3 h4 h5
    simp [art27InterruptionRestart, LegalModel.literal, h1, h2, h3, h4, h5]
  · intro ie h1 h2 h3 h4
    simp [art27InterruptionRestart, LegalModel.literal, h1, h2, h3, h4]

/-- 第27条第2款：期内中断自中断日起重新计算精确一年；届满次日主张权利不能重启时效；事由未决保持未决。 -/
theorem art27_interruption_timely_vs_late :
    art27InterruptionRestart.expected
      ⟨⟨2024, 3, 1⟩, .assertedRightToOtherParty, .established, ⟨2024, 9, 15⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .restarted ⟨2025, 9, 15⟩ ∧
    art27InterruptionRestart.expected
      ⟨⟨2024, 3, 1⟩, .requestedReliefFromAuthority, .established, ⟨2025, 3, 2⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .noInterruptionOrExpired ∧
    art27InterruptionRestart.expected
      ⟨⟨2024, 3, 1⟩, .otherPartyAgreedToPerform, .undetermined, ⟨2024, 9, 15⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .undetermined := by
  decide

/-- 第27条第3款时效中止继续计算输出（模型输出标签，非条文明列）。 -/
@[legal_auxiliary "第27条第3款中止后继续计算输出"]
inductive Art27SuspensionOutcome where
  | resumed (newDeadline : Ymd)
  | noSuspension
  | undetermined
  deriving DecidableEq, Repr

/-- 第27条第3款仲裁时效中止事实输入。 -/
@[legal_model] structure Art27SuspensionFacts where
  initialStart : Ymd
  ground : Art27SuspensionGround
  groundEstablished : FactStatus
  inabilityToApply : FactStatus
  pauseStart : Ymd
  causeEliminatedDate : Ymd
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第27条第3款：因不可抗力或其他正当理由在时效期间内不能申请仲裁的，中止期间不计入，自原因消除日起继续计算剩余天数。 -/
@[legal_model] def art27SuspensionContinue :
    LegalModel (Art27SuspensionFacts → Art27SuspensionOutcome) :=
  LegalModel.literal
    art27SuspensionGrounds.reading.source
    "中止事由与客观不能申请仲裁两要件均成立，且中止始日落于原名义一年期间内、原因消除日晚于中止始日时，自消除日起接续原剩余自然日数。"
    "仅以原名义到期日计算剩余日数，避免将节假日顺延重复累加。"
    (assumptions := ["剩余期间按原名义到期日与中止始日之间的精确公历序数差（initialEnd.toOrdinal - pauseStart.toOrdinal）自原因消除日起顺延。"])
    (externalFacts := ["中止事由是否成立、是否导致无法申请仲裁、障碍起止日期。"])
    (fun f =>
      match f.groundEstablished.and f.inabilityToApply with
      | .negated => .noSuspension
      | .undetermined => .undetermined
      | .established =>
        let _ := f.ground
        match computePeriodEnd f.initialStart (.years 1) f.startRule .noRollover f.schedule with
        | .unknown _ => .undetermined
        | .determined initialEnd =>
          if f.initialStart.valid && f.pauseStart.valid && f.causeEliminatedDate.valid &&
             decide (f.initialStart.toOrdinal ≤ f.pauseStart.toOrdinal) &&
             decide (f.pauseStart.toOrdinal < f.causeEliminatedDate.toOrdinal) then
            if decide (f.pauseStart.toOrdinal ≤ initialEnd.toOrdinal) then
              let remaining := initialEnd.toOrdinal - f.pauseStart.toOrdinal
              match f.causeEliminatedDate.addDays? remaining with
              | some resumedRaw =>
                match f.holidayPolicy with
                | .noRollover => .resumed resumedRaw
                | .rolloverToNextWorkday =>
                  match adjustForHoliday f.schedule resumedRaw with
                  | .determined adj => .resumed adj
                  | .unknown _ => .undetermined
              | none => .undetermined
            else .noSuspension
          else .undetermined)

/-- 第27条第3款全称分流与未决保留：完整刻画否定、未决、逾期不中止以及有效中止后接续剩余日数（无顺延分支）。 -/
theorem art27_suspension_tristate_universal (f : Art27SuspensionFacts) :
    (f.groundEstablished = .negated → art27SuspensionContinue.expected f = .noSuspension) ∧
    (f.inabilityToApply = .negated → art27SuspensionContinue.expected f = .noSuspension) ∧
    (f.groundEstablished = .established → f.inabilityToApply = .undetermined →
      art27SuspensionContinue.expected f = .undetermined) ∧
    (f.groundEstablished = .undetermined → f.inabilityToApply = .established →
      art27SuspensionContinue.expected f = .undetermined) ∧
    (∀ initialEnd resumedRaw,
      f.groundEstablished = .established → f.inabilityToApply = .established →
      f.holidayPolicy = .noRollover →
      computePeriodEnd f.initialStart (.years 1) f.startRule .noRollover f.schedule =
        .determined initialEnd →
      f.initialStart.valid = true → f.pauseStart.valid = true → f.causeEliminatedDate.valid = true →
      f.initialStart.toOrdinal ≤ f.pauseStart.toOrdinal →
      f.pauseStart.toOrdinal < f.causeEliminatedDate.toOrdinal →
      f.pauseStart.toOrdinal ≤ initialEnd.toOrdinal →
      f.causeEliminatedDate.addDays? (initialEnd.toOrdinal - f.pauseStart.toOrdinal) = some resumedRaw →
      art27SuspensionContinue.expected f = .resumed resumedRaw) ∧
    (∀ initialEnd,
      f.groundEstablished = .established → f.inabilityToApply = .established →
      computePeriodEnd f.initialStart (.years 1) f.startRule .noRollover f.schedule =
        .determined initialEnd →
      f.initialStart.valid = true → f.pauseStart.valid = true → f.causeEliminatedDate.valid = true →
      f.initialStart.toOrdinal ≤ f.pauseStart.toOrdinal →
      f.pauseStart.toOrdinal < f.causeEliminatedDate.toOrdinal →
      initialEnd.toOrdinal < f.pauseStart.toOrdinal →
      art27SuspensionContinue.expected f = .noSuspension) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [art27SuspensionContinue, LegalModel.literal, h, FactStatus.and]
  · intro h; cases hg : f.groundEstablished <;>
      simp [art27SuspensionContinue, LegalModel.literal, h, hg, FactStatus.and]
  · intro h1 h2; simp [art27SuspensionContinue, LegalModel.literal, h1, h2, FactStatus.and]
  · intro h1 h2; simp [art27SuspensionContinue, LegalModel.literal, h1, h2, FactStatus.and]
  · intro ie rr h1 h2 hp h3 hv1 hv2 hv3 h4 h5 h6 h7
    simp [art27SuspensionContinue, LegalModel.literal, h1, h2, hp, h3, hv1, hv2, hv3, h4, h5, h6, h7,
      FactStatus.and]
  · intro ie h1 h2 h3 hv1 hv2 hv3 h4 h5 h6
    have hnotle : ¬ f.pauseStart.toOrdinal ≤ ie.toOrdinal := Nat.not_le.mpr h6
    simp [art27SuspensionContinue, LegalModel.literal, h1, h2, h3, hv1, hv2, hv3, h4, h5, hnotle,
      FactStatus.and]

/-- 第27条第3款：2024-03-01 起算（原届满 2025-03-01），若 2025-02-20 至 2025-03-10 发生不可抗力，
剩余 9 日自 2025-03-10 起继续计算至 2025-03-19。 -/
theorem art27_suspension_preserves_remaining_days :
    art27SuspensionContinue.expected
      ⟨⟨2024, 3, 1⟩, .forceMajeure, .established, .established, ⟨2025, 2, 20⟩, ⟨2025, 3, 10⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .resumed ⟨2025, 3, 19⟩ ∧
    art27SuspensionContinue.expected
      ⟨⟨2024, 3, 1⟩, .otherJustifiableReason, .established, .negated, ⟨2025, 2, 20⟩, ⟨2025, 3, 10⟩,
       .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .noSuspension := by
  decide

/-- 第27条第4款存续期间拖欠劳动报酬特殊时效输出（模型输出标签，非条文明列）。 -/
@[legal_auxiliary "第27条第4款劳动报酬特别时效判定输出"]
inductive Art27WageLimitationOutcome where
  | exemptWhileEmployed
  | terminatedDeadline (deadline : Ymd)
  | ordinaryTrackRequired
  | undetermined
  deriving DecidableEq, Repr

/-- 第27条第4款劳动报酬争议特别时效输入。 -/
@[legal_model] structure Art27WageArrearsFacts where
  isWageArrearsDuringEmployment : FactStatus
  employmentOngoingAtApplication : FactStatus
  terminationDate : Option Ymd
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第27条第4款：劳动关系存续期间因拖欠劳动报酬发生争议的，存续期间不受一年限制；
劳动关系终止的，自劳动关系终止之日起一年内提出。 -/
@[legal_model] def art27WageArrearsLimitation :
    LegalModel (Art27WageArrearsFacts → Art27WageLimitationOutcome) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 27) "4"
      "劳动关系存续期间因拖欠劳动报酬发生争议的，劳动者申请仲裁不受本条第一款规定的仲裁时效期间的限制；但是，劳动关系终止的，应当自劳动关系终止之日起一年内提出。")
    "拖欠劳动报酬争议在劳动关系存续期间不受第1款一年时效限制；劳动关系终止后，自终止之日起按精确公历计算一年提出期限。"
    "劳动关系是否存续未决或已终止但终止日缺失时保持未决，不错误回退至普通时效。"
    (externalFacts := ["是否属于劳动关系存续期间拖欠劳动报酬争议、申请时劳动关系是否存续及终止日期。"])
    (fun f =>
      match f.isWageArrearsDuringEmployment with
      | .negated => .ordinaryTrackRequired
      | .undetermined => .undetermined
      | .established =>
        match f.employmentOngoingAtApplication with
        | .established => .exemptWhileEmployed
        | .undetermined => .undetermined
        | .negated =>
          match f.terminationDate with
          | none => .undetermined
          | some termDate =>
            match computePeriodEnd termDate (.years 1) f.startRule f.holidayPolicy f.schedule with
            | .determined d => .terminatedDeadline d
            | .unknown _ => .undetermined)

/-- 第27条第4款全称分流与未决保留：完整覆盖普通轨道、存续豁免、终止后精确一年到期日以及关键事实或终止日缺失未决全部情形。 -/
theorem art27_wage_arrears_tristate_universal (f : Art27WageArrearsFacts) :
    (f.isWageArrearsDuringEmployment = .negated →
      art27WageArrearsLimitation.expected f = .ordinaryTrackRequired) ∧
    (f.isWageArrearsDuringEmployment = .undetermined →
      art27WageArrearsLimitation.expected f = .undetermined) ∧
    (f.isWageArrearsDuringEmployment = .established → f.employmentOngoingAtApplication = .established →
      art27WageArrearsLimitation.expected f = .exemptWhileEmployed) ∧
    (f.isWageArrearsDuringEmployment = .established → f.employmentOngoingAtApplication = .undetermined →
      art27WageArrearsLimitation.expected f = .undetermined) ∧
    (f.isWageArrearsDuringEmployment = .established → f.employmentOngoingAtApplication = .negated →
     f.terminationDate = none → art27WageArrearsLimitation.expected f = .undetermined) ∧
    (∀ termDate deadline,
      f.isWageArrearsDuringEmployment = .established → f.employmentOngoingAtApplication = .negated →
      f.terminationDate = some termDate →
      computePeriodEnd termDate (.years 1) f.startRule f.holidayPolicy f.schedule =
        .determined deadline →
      art27WageArrearsLimitation.expected f = .terminatedDeadline deadline) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [art27WageArrearsLimitation, LegalModel.literal, h]
  · intro h; simp [art27WageArrearsLimitation, LegalModel.literal, h]
  · intro h1 h2; simp [art27WageArrearsLimitation, LegalModel.literal, h1, h2]
  · intro h1 h2; simp [art27WageArrearsLimitation, LegalModel.literal, h1, h2]
  · intro h1 h2 h3; simp [art27WageArrearsLimitation, LegalModel.literal, h1, h2, h3]
  · intro td dl h1 h2 h3 h4; simp [art27WageArrearsLimitation, LegalModel.literal, h1, h2, h3, h4]

/-- 第27条第4款：存续期间豁免一年时效；终止后自终止日起精确满一年（含闰年处理）；终止状态未决保持未决。 -/
theorem art27_wage_arrears_ongoing_vs_terminated :
    art27WageArrearsLimitation.expected
      ⟨.established, .established, none, .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .exemptWhileEmployed ∧
    art27WageArrearsLimitation.expected
      ⟨.established, .negated, some ⟨2024, 2, 29⟩, .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .terminatedDeadline ⟨2025, 2, 28⟩ ∧
    art27WageArrearsLimitation.expected
      ⟨.established, .undetermined, none, .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .undetermined ∧
    art27WageArrearsLimitation.expected
      ⟨.negated, .established, none, .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      .ordinaryTrackRequired := by
  decide

/-! ## 第28条：书面仲裁申请要件、副本份数与口头申请例外 -/

/-- 第28条明列的仲裁申请提交方式（书面仲裁申请、口头申请）。 -/
@[legal_model, legal_non_action] inductive Art28ApplicationForm where
  | written
  | oral
  deriving DecidableEq, Repr

/-- 第28条仲裁申请方式清单。 -/
@[legal_model] def art28ApplicationForms : LegalModel (List Art28ApplicationForm) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 28) "1"
      "申请人申请仲裁应当提交书面仲裁申请，并按照被申请人人数提交副本。")
    "仲裁申请以书面提交为原则，书写确有困难的依第3款可以口头申请。"
    "仅刻画形式分类；各自程序要件见 `art28ApplicationCompliant`。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 28) "3"
        "书写仲裁申请确有困难的，可以口头申请，由劳动争议仲裁委员会记入笔录，并告知对方当事人。")
        "第28条第3款规定口头申请例外。"
    ])
    [.written, .oral]

/-- 第28条申请方式原文词项映射。 -/
@[legal_model] def art28ApplicationFormTerms : LegalModel.EnumerationMapping art28ApplicationForms :=
  art28ApplicationForms.mapAtoms [
    ("书面仲裁申请", .written),
    ("口头申请", .oral)
  ]

/-- 第28条第2款明列的仲裁申请书三项法定载明事项。 -/
@[legal_model, legal_non_action] inductive Art28RequiredContent where
  | partyIdentitiesAndDomiciles
  | claimsFactsAndReasons
  | evidenceSourcesAndWitnesses
  deriving DecidableEq, Repr

/-- 第28条第2款仲裁申请书法定载明事项清单。 -/
@[legal_model] def art28RequiredContents : LegalModel (List Art28RequiredContent) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 28) "2"
      "仲裁申请书应当载明下列事项：")
    "书面仲裁申请书应当载明当事人基本信息、仲裁请求及事实理由、证据来源与证人信息三项内容。"
    "欠缺部分内容时是否允许补正由配套办案规则另行规范。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 28) "2.1"
        "（一）劳动者的姓名、性别、年龄、职业、工作单位和住所，用人单位的名称、住所和法定代表人或者主要负责人的姓名、职务；")
        "第28条第2款第1项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 28) "2.2"
        "（二）仲裁请求和所根据的事实、理由；")
        "第28条第2款第2项",
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 28) "2.3"
        "（三）证据和证据来源、证人姓名和住所。")
        "第28条第2款第3项"
    ])
    [.partyIdentitiesAndDomiciles, .claimsFactsAndReasons, .evidenceSourcesAndWitnesses]

/-- 第28条第2款载明事项原文词项映射。 -/
@[legal_model] def art28RequiredContentTerms : LegalModel.EnumerationMapping art28RequiredContents :=
  art28RequiredContents.mapAtoms [
    ("劳动者的姓名、性别、年龄、职业、工作单位和住所，用人单位的名称、住所和法定代表人或者主要负责人的姓名、职务",
     .partyIdentitiesAndDomiciles),
    ("仲裁请求和所根据的事实、理由", .claimsFactsAndReasons),
    ("证据和证据来源、证人姓名和住所", .evidenceSourcesAndWitnesses)
  ]

/-- 第28条仲裁申请形式与内容核验输入。 -/
@[legal_model] structure Art28FilingFacts where
  form : Art28ApplicationForm
  respondentCount : Option Nat
  copiesSubmitted : Option Nat
  hasPartyDetails : FactStatus
  hasClaimsFactsReasons : FactStatus
  hasEvidenceAndWitnesses : FactStatus
  genuineWritingDifficulty : FactStatus
  recordedInMinutesByCommission : FactStatus
  counterpartyNotified : FactStatus
  deriving DecidableEq, Repr

/-- 第28条：书面申请须按被申请人人数提交足额副本并载明三项法定事项；口头申请须确有书写困难、记入笔录并告知对方。 -/
@[legal_model] def art28ApplicationCompliant : LegalModel (Art28FilingFacts → FactStatus) :=
  LegalModel.literal
    art28ApplicationForms.reading.source
    "书面申请须满足副本数不少于被申请人人数（且被申请人人数不少于1）及三项法定内容；口头申请仅在书写确有困难且已记入笔录并告知对方当事人时合法。"
    "人数或副本份数缺失时保持未决，不静默判否。"
    (methods := [.literal, .systematic])
    (supporting := art28ApplicationForms.reading.supporting ++ art28RequiredContents.reading.supporting)
    (externalFacts := ["申请形式、被申请人人数与副本份数、三项内容完备性及口头申请时的困难与笔录告知事实。"])
    (fun f =>
      match f.form with
      | .written =>
        let copiesOk : FactStatus := match f.respondentCount, f.copiesSubmitted with
          | some r, some c => FactStatus.ofBool (decide (1 ≤ r ∧ r ≤ c))
          | _, _ => .undetermined
        FactStatus.all [copiesOk, f.hasPartyDetails, f.hasClaimsFactsReasons, f.hasEvidenceAndWitnesses]
      | .oral =>
        FactStatus.all [f.genuineWritingDifficulty, f.recordedInMinutesByCommission, f.counterpartyNotified])

/-- 第28条全称三态刻画：书面与口头申请在成立与否定两态的完整充要条件（人数或副本数缺失且其余无否定时保持未决）。 -/
theorem art28_application_iff (f : Art28FilingFacts) :
    (art28ApplicationCompliant.expected f = .established ↔
      match f.form with
      | .written =>
        (∃ r c, f.respondentCount = some r ∧ f.copiesSubmitted = some c ∧ 1 ≤ r ∧ r ≤ c) ∧
        f.hasPartyDetails = .established ∧ f.hasClaimsFactsReasons = .established ∧
        f.hasEvidenceAndWitnesses = .established
      | .oral =>
        f.genuineWritingDifficulty = .established ∧
        f.recordedInMinutesByCommission = .established ∧
        f.counterpartyNotified = .established) ∧
    (art28ApplicationCompliant.expected f = .negated ↔
      match f.form with
      | .written =>
        (∃ r c, f.respondentCount = some r ∧ f.copiesSubmitted = some c ∧ (r = 0 ∨ c < r)) ∨
        f.hasPartyDetails = .negated ∨ f.hasClaimsFactsReasons = .negated ∨
        f.hasEvidenceAndWitnesses = .negated
      | .oral =>
        f.genuineWritingDifficulty = .negated ∨
        f.recordedInMinutesByCommission = .negated ∨
        f.counterpartyNotified = .negated) := by
  cases f with
  | mk frm rc cc pd cf ew wd rec notf =>
    constructor
    · cases frm with
      | oral =>
        simp only [art28ApplicationCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      | written =>
        cases rc with
        | none =>
          simp [art28ApplicationCompliant, LegalModel.literal, FactStatus.all_eq_established_iff]
        | some r =>
          cases cc with
          | none =>
            simp [art28ApplicationCompliant, LegalModel.literal, FactStatus.all_eq_established_iff]
          | some c =>
            by_cases h1 : 1 ≤ r <;> by_cases h2 : r ≤ c <;>
              simp [art28ApplicationCompliant, LegalModel.literal, h1, h2, FactStatus.ofBool,
                FactStatus.all_eq_established_iff]
    · cases frm with
      | oral =>
        simp only [art28ApplicationCompliant, LegalModel.literal, FactStatus.all,
          factAnd_eq_negated_iff, reduceCtorEq, or_false]
      | written =>
        cases rc with
        | none =>
          simp [art28ApplicationCompliant, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff]
        | some r =>
          cases cc with
          | none =>
            simp [art28ApplicationCompliant, LegalModel.literal, FactStatus.all, factAnd_eq_negated_iff]
          | some c =>
            by_cases h1 : 1 ≤ r
            · have hr0 : r ≠ 0 := by omega
              by_cases h2 : r ≤ c
              · have hnotlt : ¬ c < r := by omega
                simp [art28ApplicationCompliant, LegalModel.literal, h1, hr0, h2, hnotlt,
                  FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]
              · have hlt : c < r := by omega
                simp [art28ApplicationCompliant, LegalModel.literal, h1, h2, hlt,
                  FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]
            · have hr0 : r = 0 := by omega
              simp [art28ApplicationCompliant, LegalModel.literal, hr0,
                FactStatus.ofBool, FactStatus.all, factAnd_eq_negated_iff]

/-- 第28条：书面申请副本不足（2名被申请人仅交1份）不合规；口头申请无书写困难或未告知对方亦不合规。 -/
theorem art28_copies_and_oral_exception :
    art28ApplicationCompliant.expected
      ⟨.written, some 2, some 1, .established, .established, .established,
       .negated, .negated, .negated⟩ = .negated ∧
    art28ApplicationCompliant.expected
      ⟨.written, some 2, some 2, .established, .established, .established,
       .negated, .negated, .negated⟩ = .established ∧
    art28ApplicationCompliant.expected
      ⟨.oral, none, none, .negated, .negated, .negated,
       .negated, .established, .established⟩ = .negated ∧
    art28ApplicationCompliant.expected
      ⟨.oral, none, none, .negated, .negated, .negated,
       .established, .established, .established⟩ = .established := by
  decide

/-! ## 第30条：申请书副本五日送达、十日答辩、五日送达答辩书及未答辩不阻断程序 -/

/-- 第30条短期间的日历口径选择（`calendarDays` 对应纯自然日，`workingDays` 对应办案规则第80条工作日口径）。 -/
@[legal_auxiliary "第30条期间自然日与工作日口径参数，反映原文未明示与配套办案规则第80条的关系"]
inductive ShortPeriodDayBasis where
  | calendarDays
  | workingDays
  deriving DecidableEq, Repr

/-- 第30条三项流转期间的到期日计算结果（模型输出结构，非条文明列）。 -/
@[legal_auxiliary "第30条申请书副本送达、答辩提交与答辩书副本送达三段期限计算输出"]
structure Art30Deadlines where
  serveApplicationCopyBy : TimeOutcome Ymd
  submitDefenseBy : Option (TimeOutcome Ymd)
  serveDefenseCopyBy : Option (TimeOutcome Ymd)
  deriving DecidableEq, Repr

/-- 第30条送达与答辩期间计算输入。 -/
@[legal_model] structure Art30TimingFacts where
  acceptedDate : Ymd
  respondentReceiptDate : Option Ymd
  defenseReceivedDate : Option Ymd
  dayBasis : ShortPeriodDayBasis
  startRule : StartRule
  holidayPolicy : HolidayPolicy
  schedule : DaySchedule

/-- 第30条第1、2款：受理后五日内送达申请书副本、收到副本后十日内提交答辩书、收到答辩书后五日内送达答辩书副本。 -/
@[legal_model] def art30ServiceAndDefenseDeadlines :
    LegalModel (Art30TimingFacts → Art30Deadlines) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 30) "1"
      "劳动争议仲裁委员会受理仲裁申请后，应当在五日内将仲裁申请书副本送达被申请人。")
    "依次按受理日+5日、被申请人签收日+10日、仲裁委收到答辩书日+5日计算三项期间；支持显式切换自然日或《办案规则》第80条工作日口径。"
    "本法原文对“五日”“十日”未明示自然日或工作日；《劳动人事争议仲裁办案规则》（2017-07-01施行）第80条明确其为工作日。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 30) "2"
        "被申请人收到仲裁申请书副本后，应当在十日内向劳动争议仲裁委员会提交答辩书。劳动争议仲裁委员会收到答辩书后，应当在五日内将答辩书副本送达申请人。被申请人未提交答辩书的，不影响仲裁程序的进行。")
        "第30条第2款规定十日答辩期、五日送达答辩书副本及未答辩不阻断程序规则。"
    ])
    (externalFacts := ["受理日期、被申请人收到副本日期、仲裁委收到答辩书日期及所适用日历/工作日规则。"])
    (fun f =>
      let spec (n : Nat) : PeriodSpec := match f.dayBasis with
        | .calendarDays => .days n
        | .workingDays => .workingDays n
      let serveApp := computePeriodEnd f.acceptedDate (spec 5) f.startRule f.holidayPolicy f.schedule
      let submitDef := f.respondentReceiptDate.map fun d =>
        computePeriodEnd d (spec 10) f.startRule f.holidayPolicy f.schedule
      let serveDef := f.defenseReceivedDate.map fun d =>
        computePeriodEnd d (spec 5) f.startRule f.holidayPolicy f.schedule
      ⟨serveApp, submitDef, serveDef⟩)

/-- 第30条第2款末句：仲裁程序推进不受被申请人是否提交答辩书阻断的事实输入。 -/
@[legal_model] structure Art30ProceedingFacts where
  applicationAccepted : FactStatus
  applicationCopyServed : FactStatus
  defenseSubmitted : FactStatus
  deriving DecidableEq, Repr

/-- 第30条第2款末句：被申请人未提交答辩书的，不影响仲裁程序的进行。 -/
@[legal_model] def art30ProceedingsContinue : LegalModel (Art30ProceedingFacts → FactStatus) :=
  LegalModel.literal
    (laborDisputeArbitrationFamily.source .enacted2007 (.ordinary 30) "2"
      "被申请人收到仲裁申请书副本后，应当在十日内向劳动争议仲裁委员会提交答辩书。劳动争议仲裁委员会收到答辩书后，应当在五日内将答辩书副本送达申请人。被申请人未提交答辩书的，不影响仲裁程序的进行。")
    "仲裁申请已受理且申请书副本已依法送达被申请人时，无论被申请人是否提交答辩书（或提交状态是否待核），仲裁程序均可继续进行。"
    "不免除仲裁委员会依第30条第1款送达申请书副本的法定前置义务。"
    (externalFacts := ["案件是否已受理、申请书副本是否已送达被申请人，以及被申请人是否提交答辩书。"])
    (fun f =>
      match f.defenseSubmitted with
      | .established | .negated | .undetermined =>
        f.applicationAccepted.and f.applicationCopyServed)

/-- 第30条第2款末句全称三态刻画：对任意答辩书状态，程序继续成立当且仅当已受理且已送达副本，否定当且仅当二者任一否定。 -/
theorem art30_proceedings_continue_iff (f : Art30ProceedingFacts) :
    (art30ProceedingsContinue.expected f = .established ↔
      f.applicationAccepted = .established ∧ f.applicationCopyServed = .established) ∧
    (art30ProceedingsContinue.expected f = .negated ↔
      f.applicationAccepted = .negated ∨ f.applicationCopyServed = .negated) := by
  cases f with
  | mk acc srv defS =>
    constructor
    · cases defS <;>
        simp only [art30ProceedingsContinue, LegalModel.literal, FactStatus.and_eq_established_iff]
    · cases defS <;>
        simp only [art30ProceedingsContinue, LegalModel.literal, factAnd_eq_negated_iff]

/-- 第30条第2款末句不变式：对任意答辩书提交状态（已交、未交、未决），只要已受理且已送达副本，程序均继续进行。 -/
theorem art30_missing_defense_never_blocks_proceedings (defStatus : FactStatus) :
    art30ProceedingsContinue.expected ⟨.established, .established, defStatus⟩ = .established ∧
    art30ProceedingsContinue.expected ⟨.established, .negated, defStatus⟩ = .negated := by
  cases defStatus <;> decide

/-- 第30条三段期限全称等式（覆盖自然日与工作日两种口径的全部三个输出字段）。 -/
theorem art30_deadlines_universal_eq (f : Art30TimingFacts) :
    let spec (n : Nat) : PeriodSpec := match f.dayBasis with
      | .calendarDays => .days n
      | .workingDays => .workingDays n
    art30ServiceAndDefenseDeadlines.expected f =
      ⟨computePeriodEnd f.acceptedDate (spec 5) f.startRule f.holidayPolicy f.schedule,
       f.respondentReceiptDate.map (fun d => computePeriodEnd d (spec 10) f.startRule f.holidayPolicy f.schedule),
       f.defenseReceivedDate.map (fun d => computePeriodEnd d (spec 5) f.startRule f.holidayPolicy f.schedule)⟩ := rfl

/-- 第30条期间计算校验：对照纯自然日与《办案规则》第80条工作日口径（2024-03-04 周一受理，跳过周末 03-09/03-10，
自然日五日为 2024-03-09、工作日五日顺延至 2024-03-11）。 -/
theorem art30_five_ten_five_deadlines :
    let weekendSched : DaySchedule := fun d =>
      match d.dayOfWeek? with
      | some dow => if dow.isWeekend then .statutoryHoliday else .workday
      | none => .unknown
    art30ServiceAndDefenseDeadlines.expected
      ⟨⟨2024, 3, 4⟩, some ⟨2024, 3, 9⟩, some ⟨2024, 3, 19⟩,
       .calendarDays, .excludeStartDay, .noRollover, calendarOnlySchedule⟩ =
      ⟨.determined ⟨2024, 3, 9⟩, some (.determined ⟨2024, 3, 19⟩), some (.determined ⟨2024, 3, 24⟩)⟩ ∧
    art30ServiceAndDefenseDeadlines.expected
      ⟨⟨2024, 3, 4⟩, some ⟨2024, 3, 11⟩, some ⟨2024, 3, 25⟩,
       .workingDays, .excludeStartDay, .noRollover, weekendSched⟩ =
      ⟨.determined ⟨2024, 3, 11⟩, some (.determined ⟨2024, 3, 25⟩), some (.determined ⟨2024, 4, 1⟩)⟩ := by
  decide

end CnLaw.Semantics.Procedural.LaborDisputeArbitration.LimitationAndFiling
