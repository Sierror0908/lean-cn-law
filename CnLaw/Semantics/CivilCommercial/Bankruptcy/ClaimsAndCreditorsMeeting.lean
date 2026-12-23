import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Bankruptcy.GeneralAndAcceptance

/-!
# 《中华人民共和国企业破产法》第六章债权申报与第七章债权人会议（未覆盖条款，21条）

- 官方法源：《中华人民共和国企业破产法》（2006年8月27日通过，2007年6月1日起施行，`cn_03_020`）。
- 覆盖范围：
  - 第六章 债权申报（第44—58条，全部15条）；
  - 第七章 债权人会议（第59—63、69条，共6条；严格跳过开放PR涵盖的第64、65、66条与主分支已覆盖的第67、68条）。
- 共计 21 条；第45、62、63条均委托 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 精确公历运算；第62条四分之一债权额提议门槛采用精确整数分交叉相乘；
- **待法学复核的非重言解释分歧线索（`.unverified`）**：第45条债权申报期限“自人民法院发布受理破产申请公告之日起计算，最短不得少于三十日，最长不得超过三个月”结合第4条准用《民事诉讼法》第85条第2款（起算日不计）与字面含起算日两项候选读法，全称证出精确分歧域与三点具体日期见证。
-/

namespace CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.ClaimsAndCreditorsMeeting

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

/-! ## 第六章 债权申报（第44—58条） -/

/-- 第44条债权人依本法行权事实输入。 -/
@[legal_model] structure Art44Facts where
  heldClaimAtAcceptance : FactStatus
  followsStatutoryProcedure : FactStatus

/-- 第44条：受理破产申请时对债务人享有债权的债权人，依照本法规定的程序行使权利。 -/
@[legal_model] def art44Model : LegalModel (Art44Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 44, "1"⟩, "人民法院受理破产申请时对债务人享有债权的债权人，依照本法规定的程序行使权利。"⟩)
    "受理破产申请时对债务人享有债权的债权人，必须依照本法规定的破产程序行使债权人权利。"
    "限受理破产申请时已成立之债权；受理后形成的破产费用与共益债务另依第41—43条随时清偿。"
    (fun f => f.heldClaimAtAcceptance.and f.followsStatutoryProcedure)
    (externalFacts := ["债权是否于受理破产申请时存在、是否依照本法规定程序行使权利。"])

/-- 第44条全称成立与否定充要定理。 -/
theorem art44_creditor_exercise_under_law_iff (f : Art44Facts) :
    (art44Model.expected f = .established ↔
      f.heldClaimAtAcceptance = .established ∧ f.followsStatutoryProcedure = .established) ∧
    (art44Model.expected f = .negated ↔
      f.heldClaimAtAcceptance = .negated ∨ f.followsStatutoryProcedure = .negated) := by
  simp only [art44Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第45条债权申报期限法定区间（30日至3个月）事实输入。 -/
@[legal_model] structure Art45Facts where
  announcementDate : Ymd
  setDeadlineDate : Ymd
  schedule : DaySchedule

/-- 第45条三轨输出：精确30日下限日、精确3个月上限日、法院确定期限是否在法定区间内。 -/
@[legal_model] structure Art45Result where
  minThirtyDayEnd : TimeOutcome Ymd
  maxThreeMonthEnd : TimeOutcome Ymd
  deadlineWithinStatutoryBounds : FactStatus
  deriving DecidableEq, Repr

/-- 第45条：债权申报期限自公告之日起计算，最短不少于三十日，最长不超过三个月（默认按第4条准用排除起算日）。 -/
@[legal_model] def art45Model : LegalModel (Art45Facts → Art45Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 45, "1"⟩,
      "人民法院受理破产申请后，应当确定债权人申报债权的期限。债权申报期限自人民法院发布受理破产申请公告之日起计算，最短不得少于三十日，最长不得超过三个月。"⟩)
    "债权申报期限自受理破产申请公告发布之日起计算，精确公历最短不少于三十日、最长不超过三个月；法定界限以外确定的申报期限不合本条规定。"
    "主模型按第4条准用民事诉讼法排除起算日规则计算，同时于下方并列 `.unverified` 起算日双候选读法供法学复核。"
    (fun f =>
      let minEnd := computePeriodEnd f.announcementDate (.days 30)
        .excludeStartDay .rolloverToNextWorkday f.schedule
      let maxEnd := computePeriodEnd f.announcementDate (.months 3)
        .excludeStartDay .rolloverToNextWorkday f.schedule
      let validBounds :=
        match minEnd, maxEnd with
        | .determined lo, .determined hi =>
          (optBoolToFact (ymdLe? lo f.setDeadlineDate)).and
            (optBoolToFact (ymdLe? f.setDeadlineDate hi))
        | _, _ => .undetermined
      { minThirtyDayEnd := minEnd
        maxThreeMonthEnd := maxEnd
        deadlineWithinStatutoryBounds := validBounds })
    (externalFacts := ["受理公告发布日、法院确定的债权申报截止日及适用日历。"])

/-- 第45条全称三轨定理。 -/
theorem art45_claim_filing_period_iff (f : Art45Facts) :
    (art45Model.expected f).minThirtyDayEnd =
      computePeriodEnd f.announcementDate (.days 30)
        .excludeStartDay .rolloverToNextWorkday f.schedule ∧
    (art45Model.expected f).maxThreeMonthEnd =
      computePeriodEnd f.announcementDate (.months 3)
        .excludeStartDay .rolloverToNextWorkday f.schedule ∧
    ((art45Model.expected f).deadlineWithinStatutoryBounds = .established ↔
      ∃ lo hi,
        computePeriodEnd f.announcementDate (.days 30)
          .excludeStartDay .rolloverToNextWorkday f.schedule = .determined lo ∧
        computePeriodEnd f.announcementDate (.months 3)
          .excludeStartDay .rolloverToNextWorkday f.schedule = .determined hi ∧
        optBoolToFact (ymdLe? lo f.setDeadlineDate) = .established ∧
        optBoolToFact (ymdLe? f.setDeadlineDate hi) = .established) ∧
    ((art45Model.expected f).deadlineWithinStatutoryBounds = .negated ↔
      ∃ lo hi,
        computePeriodEnd f.announcementDate (.days 30)
          .excludeStartDay .rolloverToNextWorkday f.schedule = .determined lo ∧
        computePeriodEnd f.announcementDate (.months 3)
          .excludeStartDay .rolloverToNextWorkday f.schedule = .determined hi ∧
        (optBoolToFact (ymdLe? lo f.setDeadlineDate) = .negated ∨
         optBoolToFact (ymdLe? f.setDeadlineDate hi) = .negated)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [art45Model, LegalModel.literal]
    cases h1 : computePeriodEnd f.announcementDate (.days 30)
        .excludeStartDay .rolloverToNextWorkday f.schedule <;>
    cases h2 : computePeriodEnd f.announcementDate (.months 3)
        .excludeStartDay .rolloverToNextWorkday f.schedule <;>
      simp [FactStatus.and_eq_established_iff]
  · simp only [art45Model, LegalModel.literal]
    cases h1 : computePeriodEnd f.announcementDate (.days 30)
        .excludeStartDay .rolloverToNextWorkday f.schedule <;>
    cases h2 : computePeriodEnd f.announcementDate (.months 3)
        .excludeStartDay .rolloverToNextWorkday f.schedule <;>
      simp [factAnd_eq_negated_iff]

/-- 第45条三十日下限与三个月月末截断精确边界见证：2023-11-30 公告，最短30日至 2023-12-30，最长3个月截断至 2024-02-29。 -/
theorem art45_thirty_day_and_three_month_boundaries :
    let mk := fun d => art45Model.expected
      { announcementDate := ⟨2023, 11, 30⟩
        setDeadlineDate := d
        schedule := calendarOnlySchedule }
    (mk ⟨2023, 12, 29⟩).deadlineWithinStatutoryBounds = .negated ∧
    (mk ⟨2023, 12, 30⟩).deadlineWithinStatutoryBounds = .established ∧
    (mk ⟨2024, 2, 29⟩).deadlineWithinStatutoryBounds = .established ∧
    (mk ⟨2024, 3, 1⟩).deadlineWithinStatutoryBounds = .negated := by
  decide

/-! ### 第45条起算日口径非重言解释分歧（`.unverified` 双候选读法） -/

/-- 第45条起算日边界核验情形：公告日与法院拟定的30日最短申报截止日（纯公历无休假日基线）。 -/
@[legal_model] structure Art45StartDayCase where
  announcementDate : Ymd
  deadlineDate : Ymd
  deriving DecidableEq, Repr

/-- 第45条起算日有效适用域：公告日与截止日均为有效公历日期。 -/
@[legal_auxiliary "第45条起算日候选读法的有效公历日期适用域"]
def art45ValidDateDomain (c : Art45StartDayCase) : Prop :=
  c.announcementDate.valid = true ∧ c.deadlineDate.valid = true

/-- 第45条候选读法 A 绑定规则（体系排除起算日）：依第4条准用民事诉讼法第85条第2款，公告当日不计入。 -/
@[legal_model] def art45ExcludeStartRule : LegalModel (Art45StartDayCase → Prop) :=
  LegalModel.literal
    art45Model.reading.source
    "体系读法（待复核）：依第4条准用民事诉讼法第85条第2款，公告当日不计入，30日最短下限为公告日后第30日。"
    "待法学复核的体系候选读法，不自动取代字面候选读法。"
    (fun c =>
      match computePeriodEnd c.announcementDate (.days 30)
          .excludeStartDay .noRollover calendarOnlySchedule with
      | .determined lo => lo.toOrdinal ≤ c.deadlineDate.toOrdinal
      | .unknown _ => False)
    (methods := [.systematic])

/-- 第45条候选读法 B 绑定规则（字面包含起算日）：按“自……之日起计算”包含公告当日。 -/
@[legal_model] def art45IncludeStartRule : LegalModel (Art45StartDayCase → Prop) :=
  LegalModel.literal
    art45Model.reading.source
    "字面读法（待复核）：按“自人民法院发布受理破产申请公告之日起计算”包含公告当日，30日最短下限为公告日后第29日。"
    "待法学复核的字面候选读法，与体系读法并列对照。"
    (fun c =>
      match computePeriodEnd c.announcementDate (.days 30)
          .includeStartDay .noRollover calendarOnlySchedule with
      | .determined lo => lo.toOrdinal ≤ c.deadlineDate.toOrdinal
      | .unknown _ => False)

/-- 第45条候选读法 A（体系读法，`.unverified`）：绑定 `art45ExcludeStartRule`。 -/
@[legal_model] def art45CandidateExcludeStartDay : Candidate Art45StartDayCase :=
  { id := "ebl_art45_min30_exclude_start_day"
    provisionId := "cn_03_020:art45"
    methods := [.systematic]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国企业破产法第45条、第4条与民事诉讼法第85条第2款"
        effectiveDate := some 20070601
        scopeNote := "体系准用民事诉讼法期间开始之日不计算规则（待法学复核）" }
    status := .unverified
    applies := art45ValidDateDomain
    holds := art45ExcludeStartRule.expected }

/-- 第45条候选读法 A 的法源模型绑定。 -/
@[legal_model] def art45CandidateExcludeBinding :
    LegalModel (Candidate Art45StartDayCase) :=
  ⟨art45ExcludeStartRule.reading, art45CandidateExcludeStartDay⟩

/-- 第45条候选读法 B（字面读法，`.unverified`）：绑定 `art45IncludeStartRule`。 -/
@[legal_model] def art45CandidateIncludeStartDay : Candidate Art45StartDayCase :=
  { id := "ebl_art45_min30_include_start_day"
    provisionId := "cn_03_020:art45"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国企业破产法第45条“自人民法院发布受理破产申请公告之日起计算”"
        effectiveDate := some 20070601
        scopeNote := "字面包含公告当日计入三十日（待法学复核）" }
    status := .unverified
    applies := art45ValidDateDomain
    holds := art45IncludeStartRule.expected }

/-- 第45条候选读法 B 的法源模型绑定。 -/
@[legal_model] def art45CandidateIncludeBinding :
    LegalModel (Candidate Art45StartDayCase) :=
  ⟨art45IncludeStartRule.reading, art45CandidateIncludeStartDay⟩

/-- 辅助引理：纯自然日无顺延下 `computePeriodEnd d (.days 30) .excludeStartDay` 的精确序数值。 -/
@[legal_auxiliary "纯自然日30日排除起算日序数精确计算引理"]
theorem computePeriodEnd_days30_exclude_ordinal (d : Ymd) (hv : d.valid = true) :
    ∃ lo, computePeriodEnd d (.days 30) .excludeStartDay .noRollover calendarOnlySchedule = .determined lo ∧
      lo.toOrdinal = d.toOrdinal + 30 := by
  have hpos : 1 ≤ d.toOrdinal + 30 := by omega
  obtain ⟨lo, hlo⟩ := ofOrdinal?_pos_exists hpos
  refine ⟨lo, ?_, (toOrdinal_ofOrdinal?_eq hlo).1⟩
  simp [computePeriodEnd, computeRawPeriodEnd, Ymd.addDays?, hv, hlo]

/-- 辅助引理：纯自然日无顺延下 `computePeriodEnd d (.days 30) .includeStartDay` 的精确序数值。 -/
@[legal_auxiliary "纯自然日30日包含起算日序数精确计算引理"]
theorem computePeriodEnd_days30_include_ordinal (d : Ymd) (hv : d.valid = true) :
    ∃ lo, computePeriodEnd d (.days 30) .includeStartDay .noRollover calendarOnlySchedule = .determined lo ∧
      lo.toOrdinal = d.toOrdinal + 29 := by
  have hpos : 1 ≤ d.toOrdinal + 29 := by omega
  obtain ⟨lo, hlo⟩ := ofOrdinal?_pos_exists hpos
  refine ⟨lo, ?_, (toOrdinal_ofOrdinal?_eq hlo).1⟩
  simp [computePeriodEnd, computeRawPeriodEnd, Ymd.addDays?, hv, hlo]

/-- 第45条两项 `.unverified` 起算日候选读法的全称精确分歧域定理：当且仅当截止日恰为公告日后第29日时二者给出相反结论。 -/
theorem art45_start_day_disagreement_domain_iff (c : Art45StartDayCase)
    (hv : art45ValidDateDomain c) :
    ((art45CandidateIncludeStartDay.holds c ∧ ¬ art45CandidateExcludeStartDay.holds c) ∨
     (art45CandidateExcludeStartDay.holds c ∧ ¬ art45CandidateIncludeStartDay.holds c)) ↔
      c.deadlineDate.toOrdinal = c.announcementDate.toOrdinal + 29 := by
  obtain ⟨loEx, hEx, hExOrd⟩ := computePeriodEnd_days30_exclude_ordinal c.announcementDate hv.1
  obtain ⟨loIn, hIn, hInOrd⟩ := computePeriodEnd_days30_include_ordinal c.announcementDate hv.1
  simp only [art45CandidateExcludeStartDay, art45CandidateIncludeStartDay,
    art45ExcludeStartRule, art45IncludeStartRule, LegalModel.literal, hEx, hIn]
  omega

/-- 第45条起算日候选读法非重言三点见证：2024-03-01 公告，2024-03-29 双否定、2024-03-30 分歧、2024-03-31 双成立，且在有效域上构成 `DisagreeOn`。 -/
theorem art45_start_day_candidates_non_tautological_witness :
    let c29 : Art45StartDayCase := ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 29⟩⟩
    let c30 : Art45StartDayCase := ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 30⟩⟩
    let c31 : Art45StartDayCase := ⟨⟨2024, 3, 1⟩, ⟨2024, 3, 31⟩⟩
    (¬ art45CandidateExcludeStartDay.holds c29 ∧ ¬ art45CandidateIncludeStartDay.holds c29) ∧
    (art45CandidateIncludeStartDay.holds c30 ∧ ¬ art45CandidateExcludeStartDay.holds c30) ∧
    (art45CandidateExcludeStartDay.holds c31 ∧ art45CandidateIncludeStartDay.holds c31) ∧
    DisagreeOn art45ValidDateDomain art45CandidateExcludeStartDay.holds art45CandidateIncludeStartDay.holds := by
  have hEx : computePeriodEnd ⟨2024, 3, 1⟩ (.days 30)
      .excludeStartDay .noRollover calendarOnlySchedule = .determined ⟨2024, 3, 31⟩ := by decide
  have hIn : computePeriodEnd ⟨2024, 3, 1⟩ (.days 30)
      .includeStartDay .noRollover calendarOnlySchedule = .determined ⟨2024, 3, 30⟩ := by decide
  refine ⟨?_, ?_, ?_, ⟨⟨⟨2024, 3, 1⟩, ⟨2024, 3, 30⟩⟩, ?_, Or.inr ?_⟩⟩
  · simp only [art45CandidateExcludeStartDay, art45CandidateIncludeStartDay,
      art45ExcludeStartRule, art45IncludeStartRule, LegalModel.literal, hEx, hIn]; decide
  · simp only [art45CandidateExcludeStartDay, art45CandidateIncludeStartDay,
      art45ExcludeStartRule, art45IncludeStartRule, LegalModel.literal, hEx, hIn]; decide
  · simp only [art45CandidateExcludeStartDay, art45CandidateIncludeStartDay,
      art45ExcludeStartRule, art45IncludeStartRule, LegalModel.literal, hEx, hIn]; decide
  · simp only [art45ValidDateDomain]; decide
  · simp only [art45CandidateExcludeStartDay, art45CandidateIncludeStartDay,
      art45ExcludeStartRule, art45IncludeStartRule, LegalModel.literal, hEx, hIn]; decide

/-- 第46条未到期债权加速到期与附息债权停止计息事实输入。 -/
@[legal_model] structure Art46Facts where
  afterBankruptcyAcceptance : FactStatus
  claimUnmaturedAtAcceptance : FactStatus
  claimBearsInterest : FactStatus

/-- 第46条双轨输出：未到期债权视为到期、附息债权自受理时停止计息。 -/
@[legal_model] structure Art46Result where
  deemedMaturedAtAcceptance : FactStatus
  interestAccrualStopsAtAcceptance : FactStatus
  deriving DecidableEq, Repr

/-- 第46条：未到期的债权在破产申请受理时视为到期；附利息的债权自破产申请受理时起停止计息。 -/
@[legal_model] def art46Model : LegalModel (Art46Facts → Art46Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 46, "1"⟩, "未到期的债权，在破产申请受理时视为到期。"⟩)
    "受理破产申请时未到期债权视为加速到期，附利息债权自受理时起停止计息。"
    "两项效果分别依未到期属性与附息属性触发。"
    (fun f =>
      { deemedMaturedAtAcceptance := f.afterBankruptcyAcceptance.and f.claimUnmaturedAtAcceptance
        interestAccrualStopsAtAcceptance := f.afterBankruptcyAcceptance.and f.claimBearsInterest })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 46, "2"⟩, "附利息的债权自破产申请受理时起停止计息。"⟩) "第46条第2款停止计息"
    ])
    (externalFacts := ["是否已受理破产申请、债权是否未到期、债权是否附有利息。"])

/-- 第46条全称双轨成立与否定充要定理。 -/
theorem art46_acceleration_and_interest_stop_iff (f : Art46Facts) :
    ((art46Model.expected f).deemedMaturedAtAcceptance = .established ↔
      f.afterBankruptcyAcceptance = .established ∧ f.claimUnmaturedAtAcceptance = .established) ∧
    ((art46Model.expected f).deemedMaturedAtAcceptance = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨ f.claimUnmaturedAtAcceptance = .negated) ∧
    ((art46Model.expected f).interestAccrualStopsAtAcceptance = .established ↔
      f.afterBankruptcyAcceptance = .established ∧ f.claimBearsInterest = .established) ∧
    ((art46Model.expected f).interestAccrualStopsAtAcceptance = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨ f.claimBearsInterest = .negated) := by
  simp only [art46Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第47条特殊债权可申报性事实输入。 -/
@[legal_model] structure Art47Facts where
  isConditionalClaim : FactStatus
  isTermAttachedClaim : FactStatus
  isPendingLitigationOrArbitrationClaim : FactStatus

/-- 第47条：附条件、附期限的债权和诉讼、仲裁未决的债权，债权人可以申报。 -/
@[legal_model] def art47Model : LegalModel (Art47Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 47, "1"⟩, "附条件、附期限的债权和诉讼、仲裁未决的债权，债权人可以申报。"⟩)
    "附条件债权、附期限债权及诉讼或仲裁未决债权任一情形均依法享有申报资格。"
    "三类特殊债权在分配阶段适用第117条、第119条提存规则。"
    (fun f => factAny [
      f.isConditionalClaim,
      f.isTermAttachedClaim,
      f.isPendingLitigationOrArbitrationClaim
    ])
    (externalFacts := ["债权是否附条件、是否附期限、是否处于诉讼或仲裁未决状态。"])

/-- 第47条全称成立与否定充要定理。 -/
theorem art47_special_claims_filable_iff (f : Art47Facts) :
    (art47Model.expected f = .established ↔
      f.isConditionalClaim = .established ∨
      f.isTermAttachedClaim = .established ∨
      f.isPendingLitigationOrArbitrationClaim = .established) ∧
    (art47Model.expected f = .negated ↔
      f.isConditionalClaim = .negated ∧
      f.isTermAttachedClaim = .negated ∧
      f.isPendingLitigationOrArbitrationClaim = .negated) := by
  simp only [art47Model, LegalModel.literal, factAny, factOr_eq_established_iff,
    factOr_eq_negated_iff, factNeg_eq_est, or_false, and_true, and_self]

/-- 第48条普通债权申报与职工债权免申报公示及救济事实输入。 -/
@[legal_model] structure Art48Facts where
  isStatutoryEmployeeClaim : FactStatus
  filedWithinCourtPeriodToAdmin : FactStatus
  adminInvestigatedListedPublicized : FactStatus
  employeeObjectsToList : FactStatus
  employeeDemandedCorrection : FactStatus
  adminRefusedCorrection : FactStatus

/-- 第48条四轨输出：须在期限内向管理人申报、职工债权免申报由管理人调查公示、职工有权要求更正、职工有权向法院起诉。 -/
@[legal_model] structure Art48Result where
  ordinaryFilingRequiredAndTimely : FactStatus
  employeeClaimExemptAndAdminMustList : FactStatus
  employeeCanDemandCorrection : FactStatus
  employeeCanSueInCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第48条：普通债权须期内向管理人申报；职工工资医疗伤残抚恤及个人账户基本社保补偿金免申报，由管理人调查公示，有异议可要求更正，不更正可起诉。 -/
@[legal_model] def art48Model : LegalModel (Art48Facts → Art48Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 48, "2"⟩,
      "债务人所欠职工的工资和医疗、伤残补助、抚恤费用，所欠的应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金，不必申报，由管理人调查后列出清单并予以公示。职工对清单记载有异议的，可以要求管理人更正；管理人不予更正的，职工可以向人民法院提起诉讼。"⟩)
    "普通债权须于法院确定期限内向管理人申报；法定职工债权免于申报而由管理人调查列出清单并公示，职工有异议时前置要求管理人更正，管理人不予更正方产生向法院起诉权。"
    "严格区分非职工债权与职工债权两条程序轨道，并锁定要求更正作为起诉之前置条件。"
    (fun f =>
      let empDemand := f.isStatutoryEmployeeClaim.and f.employeeObjectsToList
      { ordinaryFilingRequiredAndTimely :=
          f.isStatutoryEmployeeClaim.not.and f.filedWithinCourtPeriodToAdmin
        employeeClaimExemptAndAdminMustList :=
          f.isStatutoryEmployeeClaim.and f.adminInvestigatedListedPublicized
        employeeCanDemandCorrection := empDemand
        employeeCanSueInCourt := FactStatus.all [
          empDemand,
          f.employeeDemandedCorrection,
          f.adminRefusedCorrection
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 48, "1"⟩, "债权人应当在人民法院确定的债权申报期限内向管理人申报债权。"⟩)
        "第48条第1款普通债权期内申报义务"
    ])
    (externalFacts := ["是否属法定职工债权、普通债权是否按期申报、管理人是否调查公示、职工异议与要求更正及管理人拒不更正情况。"])

/-- 第48条全称四轨成立与否定充要定理。 -/
theorem art48_filing_and_employee_claim_remedy_iff (f : Art48Facts) :
    ((art48Model.expected f).ordinaryFilingRequiredAndTimely = .established ↔
      f.isStatutoryEmployeeClaim = .negated ∧ f.filedWithinCourtPeriodToAdmin = .established) ∧
    ((art48Model.expected f).ordinaryFilingRequiredAndTimely = .negated ↔
      f.isStatutoryEmployeeClaim = .established ∨ f.filedWithinCourtPeriodToAdmin = .negated) ∧
    ((art48Model.expected f).employeeClaimExemptAndAdminMustList = .established ↔
      f.isStatutoryEmployeeClaim = .established ∧ f.adminInvestigatedListedPublicized = .established) ∧
    ((art48Model.expected f).employeeClaimExemptAndAdminMustList = .negated ↔
      f.isStatutoryEmployeeClaim = .negated ∨ f.adminInvestigatedListedPublicized = .negated) ∧
    ((art48Model.expected f).employeeCanDemandCorrection = .established ↔
      f.isStatutoryEmployeeClaim = .established ∧ f.employeeObjectsToList = .established) ∧
    ((art48Model.expected f).employeeCanDemandCorrection = .negated ↔
      f.isStatutoryEmployeeClaim = .negated ∨ f.employeeObjectsToList = .negated) ∧
    ((art48Model.expected f).employeeCanSueInCourt = .established ↔
      f.isStatutoryEmployeeClaim = .established ∧
      f.employeeObjectsToList = .established ∧
      f.employeeDemandedCorrection = .established ∧
      f.adminRefusedCorrection = .established) ∧
    ((art48Model.expected f).employeeCanSueInCourt = .negated ↔
      f.isStatutoryEmployeeClaim = .negated ∨
      f.employeeObjectsToList = .negated ∨
      f.employeeDemandedCorrection = .negated ∨
      f.adminRefusedCorrection = .negated) := by
  simp only [art48Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_assoc, or_assoc, and_self]

/-- 第49条债权申报书面说明与证据事实输入。 -/
@[legal_model] structure Art49Facts where
  statedAmountInWriting : FactStatus
  statedSecurityStatusInWriting : FactStatus
  submittedRelevantEvidence : FactStatus
  isJointClaim : FactStatus
  disclosedJointClaimStatus : FactStatus

/-- 第49条：书面说明债权数额和有无财产担保并提交证据；属连带债权的还应当说明。 -/
@[legal_model] def art49Model : LegalModel (Art49Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 49, "1"⟩,
      "债权人申报债权时，应当书面说明债权的数额和有无财产担保，并提交有关证据。申报的债权是连带债权的，应当说明。"⟩)
    "债权申报材料须书面载明数额与有无财产担保并提交证据；如系连带债权，还必须予以说明。"
    "非连带债权无须说明连带属性；连带属性未明时整体合规性保留未决。"
    (fun f => FactStatus.all [
      f.statedAmountInWriting,
      f.statedSecurityStatusInWriting,
      f.submittedRelevantEvidence,
      f.isJointClaim.not.or f.disclosedJointClaimStatus
    ])
    (externalFacts := ["书面数额说明、财产担保说明、证据提交、是否连带债权及连带说明情况。"])

/-- 第49条全称成立与否定充要定理。 -/
theorem art49_written_claim_filing_requirements_iff (f : Art49Facts) :
    (art49Model.expected f = .established ↔
      f.statedAmountInWriting = .established ∧
      f.statedSecurityStatusInWriting = .established ∧
      f.submittedRelevantEvidence = .established ∧
      (f.isJointClaim = .negated ∨ f.disclosedJointClaimStatus = .established)) ∧
    (art49Model.expected f = .negated ↔
      f.statedAmountInWriting = .negated ∨
      f.statedSecurityStatusInWriting = .negated ∨
      f.submittedRelevantEvidence = .negated ∨
      (f.isJointClaim = .established ∧ f.disclosedJointClaimStatus = .negated)) := by
  simp only [art49Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第50条连带债权人申报方式事实输入。 -/
@[legal_model] structure Art50Facts where
  areJointCreditors : FactStatus
  filedByOneRepresentativeForAll : FactStatus
  filedJointlyByAll : FactStatus

/-- 第50条：连带债权人可以由其中一人代表全体连带债权人申报债权，也可以共同申报债权。 -/
@[legal_model] def art50Model : LegalModel (Art50Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 50, "1"⟩, "连带债权人可以由其中一人代表全体连带债权人申报债权，也可以共同申报债权。"⟩)
    "连带债权人依法可通过一人代表全体申报或共同申报两种路径之一合法申报债权。"
    "两路径择一满足即可成立有效申报方式。"
    (fun f =>
      f.areJointCreditors.and (f.filedByOneRepresentativeForAll.or f.filedJointlyByAll))
    (externalFacts := ["是否属连带债权人、是否由一人代表全体申报或共同申报。"])

/-- 第50条全称成立与否定充要定理。 -/
theorem art50_joint_creditors_filing_iff (f : Art50Facts) :
    (art50Model.expected f = .established ↔
      f.areJointCreditors = .established ∧
      (f.filedByOneRepresentativeForAll = .established ∨ f.filedJointlyByAll = .established)) ∧
    (art50Model.expected f = .negated ↔
      f.areJointCreditors = .negated ∨
      (f.filedByOneRepresentativeForAll = .negated ∧ f.filedJointlyByAll = .negated)) := by
  simp only [art50Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第51条保证人及其他连带债务人求偿权与将来求偿权申报事实输入。 -/
@[legal_model] structure Art51Facts where
  isGuarantorOrJointDebtor : FactStatus
  alreadyPaidDebtForDebtor : FactStatus
  creditorAlreadyFiledFullClaim : FactStatus

/-- 第51条双轨输出：以现有求偿权申报、以将来求偿权申报（债权人已申报全部债权时排除）。 -/
@[legal_model] structure Art51Result where
  canFileCurrentRecourseClaim : FactStatus
  canFileFutureRecourseClaim : FactStatus
  deriving DecidableEq, Repr

/-- 第51条：保证人或其他连带债务人已代偿的以求偿权申报；未代偿的以将来求偿权申报，但债权人已申报全部债权的除外。 -/
@[legal_model] def art51Model : LegalModel (Art51Facts → Art51Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 51, "2"⟩,
      "债务人的保证人或者其他连带债务人尚未代替债务人清偿债务的，以其对债务人的将来求偿权申报债权。但是，债权人已经向管理人申报全部债权的除外。"⟩)
    "保证人或其他连带债务人已代为清偿的以现实求偿权申报；尚未代偿的仅在债权人未向管理人申报全部债权时方可以将来求偿权申报，避免双重申报。"
    "严格区分已代偿与未代偿两轨，并锁定债权人已申报全部债权对将来求偿权之排除。"
    (fun f =>
      { canFileCurrentRecourseClaim :=
          f.isGuarantorOrJointDebtor.and f.alreadyPaidDebtForDebtor
        canFileFutureRecourseClaim := FactStatus.all [
          f.isGuarantorOrJointDebtor,
          f.alreadyPaidDebtForDebtor.not,
          f.creditorAlreadyFiledFullClaim.not
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 51, "1"⟩,
        "债务人的保证人或者其他连带债务人已经代替债务人清偿债务的，以其对债务人的求偿权申报债权。"⟩)
        "第51条第1款已代偿现实求偿权申报"
    ])
    (externalFacts := ["主体是否保证人或连带债务人、是否已代偿、债权人是否已向管理人申报全部债权。"])

/-- 第51条全称双轨成立与否定充要定理。 -/
theorem art51_guarantor_recourse_filing_iff (f : Art51Facts) :
    ((art51Model.expected f).canFileCurrentRecourseClaim = .established ↔
      f.isGuarantorOrJointDebtor = .established ∧ f.alreadyPaidDebtForDebtor = .established) ∧
    ((art51Model.expected f).canFileCurrentRecourseClaim = .negated ↔
      f.isGuarantorOrJointDebtor = .negated ∨ f.alreadyPaidDebtForDebtor = .negated) ∧
    ((art51Model.expected f).canFileFutureRecourseClaim = .established ↔
      f.isGuarantorOrJointDebtor = .established ∧
      f.alreadyPaidDebtForDebtor = .negated ∧
      f.creditorAlreadyFiledFullClaim = .negated) ∧
    ((art51Model.expected f).canFileFutureRecourseClaim = .negated ↔
      f.isGuarantorOrJointDebtor = .negated ∨
      f.alreadyPaidDebtForDebtor = .established ∨
      f.creditorAlreadyFiledFullClaim = .established) := by
  simp only [art51Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第52条数名连带债务人破产分别全额申报事实输入。 -/
@[legal_model] structure Art52Facts where
  multipleJointDebtorsInBankruptcy : FactStatus
  holdsClaimAgainstThoseJointDebtors : FactStatus

/-- 第52条：连带债务人数人被裁定适用本法程序的，其债权人有权就全部债权分别在各破产案件中申报债权。 -/
@[legal_model] def art52Model : LegalModel (Art52Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 52, "1"⟩,
      "连带债务人数人被裁定适用本法规定的程序的，其债权人有权就全部债权分别在各破产案件中申报债权。"⟩)
    "数名连带债务人分别进入破产程序时，债权人有权就全部债权分别向各个破产案件申报。"
    "限申报阶段之全额分别申报权，实际受偿总额仍受总债权额上限约束。"
    (fun f => f.multipleJointDebtorsInBankruptcy.and f.holdsClaimAgainstThoseJointDebtors)
    (externalFacts := ["是否有数名连带债务人进入本法程序、债权人是否对各该连带债务人享有债权。"])

/-- 第52条全称成立与否定充要定理。 -/
theorem art52_multiple_joint_debtors_full_filing_iff (f : Art52Facts) :
    (art52Model.expected f = .established ↔
      f.multipleJointDebtorsInBankruptcy = .established ∧
      f.holdsClaimAgainstThoseJointDebtors = .established) ∧
    (art52Model.expected f = .negated ↔
      f.multipleJointDebtorsInBankruptcy = .negated ∨
      f.holdsClaimAgainstThoseJointDebtors = .negated) := by
  simp only [art52Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第53条合同解除损害赔偿请求权申报事实输入。 -/
@[legal_model] structure Art53Facts where
  contractRescindedUnderThisLaw : FactStatus
  damagesResultedFromRescission : FactStatus

/-- 第53条：管理人或债务人依法解除合同的，对方当事人以因合同解除所产生的损害赔偿请求权申报债权。 -/
@[legal_model] def art53Model : LegalModel (Art53Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 53, "1"⟩,
      "管理人或者债务人依照本法规定解除合同的，对方当事人以因合同解除所产生的损害赔偿请求权申报债权。"⟩)
    "管理人或债务人依法解除合同并致对方产生损害赔偿请求权的，对方当事人有权以此申报债权。"
    "不含管理人决定继续履行合同所生共益债务（第42条第1项）。"
    (fun f => f.contractRescindedUnderThisLaw.and f.damagesResultedFromRescission)
    (externalFacts := ["管理人或债务人是否依法解除合同、对方是否因解除产生损害赔偿请求权。"])

/-- 第53条全称成立与否定充要定理。 -/
theorem art53_rescission_damages_filing_iff (f : Art53Facts) :
    (art53Model.expected f = .established ↔
      f.contractRescindedUnderThisLaw = .established ∧
      f.damagesResultedFromRescission = .established) ∧
    (art53Model.expected f = .negated ↔
      f.contractRescindedUnderThisLaw = .negated ∨
      f.damagesResultedFromRescission = .negated) := by
  simp only [art53Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第54条委托合同受托人不知破产继续处理事务请求权申报事实输入。 -/
@[legal_model] structure Art54Facts where
  debtorIsPrincipalOfEntrustment : FactStatus
  debtorEnteredBankruptcyProcedure : FactStatus
  agentUnawareOfBankruptcy : FactStatus
  agentContinuedHandlingAffairs : FactStatus

/-- 第54条：委托人破产，受托人不知该事实继续处理委托事务的，以由此产生的请求权申报债权。 -/
@[legal_model] def art54Model : LegalModel (Art54Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 54, "1"⟩,
      "债务人是委托合同的委托人，被裁定适用本法规定的程序，受托人不知该事实，继续处理委托事务的，受托人以由此产生的请求权申报债权。"⟩)
    "债务人作为委托人被裁定适用破产程序，受托人不知该事实而继续处理委托事务的，有权以由此产生的请求权申报债权。"
    "受托人已知破产事实仍继续处理的，不适用本条善意保护。"
    (fun f => FactStatus.all [
      f.debtorIsPrincipalOfEntrustment,
      f.debtorEnteredBankruptcyProcedure,
      f.agentUnawareOfBankruptcy,
      f.agentContinuedHandlingAffairs
    ])
    (externalFacts := ["委托合同关系、裁定进入本法程序、受托人善意不知情及继续处理委托事务事实。"])

/-- 第54条全称成立与否定充要定理。 -/
theorem art54_entrustment_agent_claim_filing_iff (f : Art54Facts) :
    (art54Model.expected f = .established ↔
      f.debtorIsPrincipalOfEntrustment = .established ∧
      f.debtorEnteredBankruptcyProcedure = .established ∧
      f.agentUnawareOfBankruptcy = .established ∧
      f.agentContinuedHandlingAffairs = .established) ∧
    (art54Model.expected f = .negated ↔
      f.debtorIsPrincipalOfEntrustment = .negated ∨
      f.debtorEnteredBankruptcyProcedure = .negated ∨
      f.agentUnawareOfBankruptcy = .negated ∨
      f.agentContinuedHandlingAffairs = .negated) := by
  simp only [art54Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第55条票据出票人破产付款人继续付款承兑请求权申报事实输入。 -/
@[legal_model] structure Art55Facts where
  debtorIsNegotiableDrawer : FactStatus
  debtorEnteredBankruptcyProcedure : FactStatus
  draweeContinuedPaymentOrAcceptance : FactStatus

/-- 第55条：票据出票人破产，付款人继续付款或者承兑的，以由此产生的请求权申报债权。 -/
@[legal_model] def art55Model : LegalModel (Art55Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 55, "1"⟩,
      "债务人是票据的出票人，被裁定适用本法规定的程序，该票据的付款人继续付款或者承兑的，付款人以由此产生的请求权申报债权。"⟩)
    "债务人作为票据出票人被裁定适用破产程序，付款人继续付款或承兑的，有权以由此产生的请求权申报债权。"
    "本条条文未附加受托人条款（第54条）之明文不知情字样，忠实按原条文三要件建模。"
    (fun f => FactStatus.all [
      f.debtorIsNegotiableDrawer,
      f.debtorEnteredBankruptcyProcedure,
      f.draweeContinuedPaymentOrAcceptance
    ])
    (externalFacts := ["债务人是否为票据出票人、是否裁定适用本法程序、付款人是否继续付款或承兑。"])

/-- 第55条全称成立与否定充要定理。 -/
theorem art55_bill_drawee_claim_filing_iff (f : Art55Facts) :
    (art55Model.expected f = .established ↔
      f.debtorIsNegotiableDrawer = .established ∧
      f.debtorEnteredBankruptcyProcedure = .established ∧
      f.draweeContinuedPaymentOrAcceptance = .established) ∧
    (art55Model.expected f = .negated ↔
      f.debtorIsNegotiableDrawer = .negated ∨
      f.debtorEnteredBankruptcyProcedure = .negated ∨
      f.draweeContinuedPaymentOrAcceptance = .negated) := by
  simp only [art55Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第56条补充申报及未申报失权事实输入。 -/
@[legal_model] structure Art56Facts where
  filedWithinInitialPeriod : FactStatus
  beforeFinalDistribution : FactStatus
  submittedSupplementaryFiling : FactStatus

/-- 第56条四轨输出：允许补充申报、先前分配不再补充分配、审查确认费用由补充申报人承担、可依本法程序行使权利。 -/
@[legal_model] structure Art56Result where
  supplementaryFilingAllowed : FactStatus
  noCatchUpOnPriorDistributions : FactStatus
  filerBearsVerificationCosts : FactStatus
  canExerciseProceduralRights : FactStatus
  deriving DecidableEq, Repr

/-- 第56条：逾期未申报可在最后分配前补充申报，不追溯已分配且费用自担；未依法申报不得依本法程序行权。 -/
@[legal_model] def art56Model : LegalModel (Art56Facts → Art56Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 56, "1"⟩,
      "在人民法院确定的债权申报期限内，债权人未申报债权的，可以在破产财产最后分配前补充申报；但是，此前已进行的分配，不再对其补充分配。为审查和确认补充申报债权的费用，由补充申报人承担。"⟩)
    "未在原定申报期内申报的，可在最后分配前补充申报，但不得对先前已分配部分要求补充分配且须承担审查确认费用；既未按期申报又未有效补充申报的，不得依本法程序行使权利。"
    "限需依法申报之债权，免申报职工债权另依第48条第2款。"
    (fun f =>
      let suppAllowed := f.filedWithinInitialPeriod.not.and f.beforeFinalDistribution
      let suppEffective := suppAllowed.and f.submittedSupplementaryFiling
      { supplementaryFilingAllowed := suppAllowed
        noCatchUpOnPriorDistributions := suppEffective
        filerBearsVerificationCosts := suppEffective
        canExerciseProceduralRights := f.filedWithinInitialPeriod.or suppEffective })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 56, "2"⟩, "债权人未依照本法规定申报债权的，不得依照本法规定的程序行使权利。"⟩)
        "第56条第2款未申报不得依本法行权"
    ])
    (externalFacts := ["是否在原期限内申报、是否在最后分配前、是否提交补充申报。"])

/-- 第56条全称四轨成立与否定充要定理。 -/
theorem art56_supplementary_filing_and_bar_iff (f : Art56Facts) :
    ((art56Model.expected f).supplementaryFilingAllowed = .established ↔
      f.filedWithinInitialPeriod = .negated ∧ f.beforeFinalDistribution = .established) ∧
    ((art56Model.expected f).supplementaryFilingAllowed = .negated ↔
      f.filedWithinInitialPeriod = .established ∨ f.beforeFinalDistribution = .negated) ∧
    ((art56Model.expected f).noCatchUpOnPriorDistributions = .established ↔
      f.filedWithinInitialPeriod = .negated ∧ f.beforeFinalDistribution = .established ∧
      f.submittedSupplementaryFiling = .established) ∧
    ((art56Model.expected f).noCatchUpOnPriorDistributions = .negated ↔
      f.filedWithinInitialPeriod = .established ∨ f.beforeFinalDistribution = .negated ∨
      f.submittedSupplementaryFiling = .negated) ∧
    ((art56Model.expected f).filerBearsVerificationCosts =
      (art56Model.expected f).noCatchUpOnPriorDistributions) ∧
    ((art56Model.expected f).canExerciseProceduralRights = .established ↔
      f.filedWithinInitialPeriod = .established ∨
      (f.filedWithinInitialPeriod = .negated ∧ f.beforeFinalDistribution = .established ∧
        f.submittedSupplementaryFiling = .established)) ∧
    ((art56Model.expected f).canExerciseProceduralRights = .negated ↔
      f.filedWithinInitialPeriod = .negated ∧
      (f.beforeFinalDistribution = .negated ∨ f.submittedSupplementaryFiling = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp only [art56Model, LegalModel.literal, FactStatus.and_eq_established_iff,
      factNot_eq_established_iff]
  · simp only [art56Model, LegalModel.literal, factAnd_eq_negated_iff, factNot_eq_negated_iff]
  · simp only [art56Model, LegalModel.literal, FactStatus.and_eq_established_iff,
      factNot_eq_established_iff, and_assoc]
  · simp only [art56Model, LegalModel.literal, factAnd_eq_negated_iff, factNot_eq_negated_iff,
      or_assoc]
  · simp only [art56Model, LegalModel.literal, factOr_eq_established_iff,
      FactStatus.and_eq_established_iff, factNot_eq_established_iff, and_assoc]
  · rcases f with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide

/-- 第57条管理人登记造册审查编表及保存查阅事实输入。 -/
@[legal_model] structure Art57Facts where
  adminReceivedFilingMaterials : FactStatus
  registeredAndExaminedClaims : FactStatus
  compiledClaimRoster : FactStatus
  preservedForInterestedPartyInspection : FactStatus

/-- 第57条：管理人收到申报材料后须登记造册、审查并编制债权表，保存供利害关系人查阅。 -/
@[legal_model] def art57Model : LegalModel (Art57Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 57, "1"⟩, "管理人收到债权申报材料后，应当登记造册，对申报的债权进行审查，并编制债权表。"⟩)
    "管理人收到债权申报材料后须依次完成登记造册审查、编制债权表并妥善保存供利害关系人查阅，方属完整履职。"
    "仅核验管理人登记编表保存流程。"
    (fun f => FactStatus.all [
      f.adminReceivedFilingMaterials,
      f.registeredAndExaminedClaims,
      f.compiledClaimRoster,
      f.preservedForInterestedPartyInspection
    ])
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 57, "2"⟩, "债权表和债权申报材料由管理人保存，供利害关系人查阅。"⟩)
        "第57条第2款保存与利害关系人查阅权"
    ])
    (externalFacts := ["收到申报材料、登记审查、编表及保存供查阅执行情况。"])

/-- 第57条全称成立与否定充要定理。 -/
theorem art57_claim_roster_and_inspection_iff (f : Art57Facts) :
    (art57Model.expected f = .established ↔
      f.adminReceivedFilingMaterials = .established ∧
      f.registeredAndExaminedClaims = .established ∧
      f.compiledClaimRoster = .established ∧
      f.preservedForInterestedPartyInspection = .established) ∧
    (art57Model.expected f = .negated ↔
      f.adminReceivedFilingMaterials = .negated ∨
      f.registeredAndExaminedClaims = .negated ∨
      f.compiledClaimRoster = .negated ∨
      f.preservedForInterestedPartyInspection = .negated) := by
  simp only [art57Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第58条债权表提交首次会议核查、无异议确认与有异议起诉事实输入。 -/
@[legal_model] structure Art58Facts where
  rosterSubmittedToFirstMeeting : FactStatus
  debtorOrCreditorObjects : FactStatus

/-- 第58条双轨输出：由法院裁定确认、可向受理破产法院提起债权确认诉讼。 -/
@[legal_model] structure Art58Result where
  courtConfirmsByRuling : FactStatus
  objectorCanSueInAcceptingCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第58条：债权表提交首次债权人会议核查；无异议由法院裁定确认，有异议可向受理破产申请法院起诉。 -/
@[legal_model] def art58Model : LegalModel (Art58Facts → Art58Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 58, "2"⟩, "债务人、债权人对债权表记载的债权无异议的，由人民法院裁定确认。"⟩)
    "经提交首次债权人会议核查的债权表，债务人及债权人均无异议的由法院裁定确认；有异议的，异议人可向受理破产申请的人民法院提起诉讼。"
    "无异议与有异议在提交核查前提下互斥分流。"
    (fun f =>
      { courtConfirmsByRuling :=
          f.rosterSubmittedToFirstMeeting.and f.debtorOrCreditorObjects.not
        objectorCanSueInAcceptingCourt :=
          f.rosterSubmittedToFirstMeeting.and f.debtorOrCreditorObjects })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 58, "1"⟩, "依照本法第五十七条规定编制的债权表，应当提交第一次债权人会议核查。"⟩)
        "第58条第1款提交首次会议核查",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 58, "3"⟩, "债务人、债权人对债权表记载的债权有异议的，可以向受理破产申请的人民法院提起诉讼。"⟩)
        "第58条第3款债权确认之诉"
    ])
    (externalFacts := ["债权表是否已提交首次会议核查、债务人或债权人是否提出异议。"])

/-- 第58条全称双轨成立与否定充要定理。 -/
theorem art58_claim_verification_and_lawsuit_iff (f : Art58Facts) :
    ((art58Model.expected f).courtConfirmsByRuling = .established ↔
      f.rosterSubmittedToFirstMeeting = .established ∧ f.debtorOrCreditorObjects = .negated) ∧
    ((art58Model.expected f).courtConfirmsByRuling = .negated ↔
      f.rosterSubmittedToFirstMeeting = .negated ∨ f.debtorOrCreditorObjects = .established) ∧
    ((art58Model.expected f).objectorCanSueInAcceptingCourt = .established ↔
      f.rosterSubmittedToFirstMeeting = .established ∧ f.debtorOrCreditorObjects = .established) ∧
    ((art58Model.expected f).objectorCanSueInAcceptingCourt = .negated ↔
      f.rosterSubmittedToFirstMeeting = .negated ∨ f.debtorOrCreditorObjects = .negated) := by
  simp only [art58Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第七章 债权人会议（第59—63、69条；跳过开放PR第64—66条与主分支第67—68条） -/

/-- 第59条债权人会议成员资格、表决权限制、代理及职工代表列席事实输入。 -/
@[legal_model] structure Art59Facts where
  lawfullyFiledClaim : FactStatus
  claimConfirmed : FactStatus
  courtSetProvisionalVotingAmount : FactStatus
  holdsSecurityOnDebtorSpecificProperty : FactStatus
  waivedPriorityRight : FactStatus
  matterIsCompositionOrDistribution : FactStatus
  usesProxy : FactStatus
  proxySubmittedPowerOfAttorney : FactStatus
  employeeAndUnionRepsAttend : FactStatus

/-- 第59条三轨输出：系会议成员、就当前事项享有表决权（含代理手续）、职工与工会代表列席发表意见合规。 -/
@[legal_model] structure Art59Result where
  isMeetingMember : FactStatus
  hasVotingRightOnMatter : FactStatus
  employeeRepresentationCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第59条：依法申报债权人为成员；未确定债权须法院临时确定方有表决权；有担保未放弃优先权者对和解与分配方案无表决权；代理须交委托书；须有职工与工会代表参加。 -/
@[legal_model] def art59Model : LegalModel (Art59Facts → Art59Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 59, "1"⟩, "依法申报债权的债权人为债权人会议的成员，有权参加债权人会议，享有表决权。"⟩)
    "依法申报债权者成为会议成员；行使表决权须债权已确定或获法院临时确定、对和解协议（第61条第1款第7项）与财产分配方案（第10项）不属未放弃优先权之担保债权人，且委托代理出席须提交授权委托书；会议须有职工和工会代表参加发表意见。"
    "完整耦合五款核心表决权限制与列席要求。"
    (fun f =>
      let amountReady := f.claimConfirmed.or f.courtSetProvisionalVotingAmount
      let excludedBySecurity :=
        FactStatus.all [
          f.holdsSecurityOnDebtorSpecificProperty,
          f.waivedPriorityRight.not,
          f.matterIsCompositionOrDistribution
        ]
      let proxyOk := f.usesProxy.not.or f.proxySubmittedPowerOfAttorney
      { isMeetingMember := f.lawfullyFiledClaim
        hasVotingRightOnMatter := FactStatus.all [
          f.lawfullyFiledClaim,
          amountReady,
          excludedBySecurity.not,
          proxyOk
        ]
        employeeRepresentationCompliant := f.employeeAndUnionRepsAttend })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 59, "2"⟩,
        "债权尚未确定的债权人，除人民法院能够为其行使表决权而临时确定债权额的外，不得行使表决权。"⟩)
        "第59条第2款未确定债权临时表决额",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 59, "3"⟩,
        "对债务人的特定财产享有担保权的债权人，未放弃优先受偿权利的，对于本法第六十一条第一款第七项、第十项规定的事项不享有表决权。"⟩)
        "第59条第3款担保权人表决权限制",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 59, "4"⟩,
        "债权人可以委托代理人出席债权人会议，行使表决权。代理人出席债权人会议，应当向人民法院或者债权人会议主席提交债权人的授权委托书。"⟩)
        "第59条第4款委托代理授权委托书",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 59, "5"⟩,
        "债权人会议应当有债务人的职工和工会的代表参加，对有关事项发表意见。"⟩)
        "第59条第5款职工和工会代表参加"
    ])
    (externalFacts := ["是否依法申报、债权确定或临时确定、担保优先权及表决事项、代理委托书及职工工会代表列席情况。"])

/-- 第59条全称三轨成立与否定充要定理。 -/
theorem art59_meeting_membership_and_voting_iff (f : Art59Facts) :
    ((art59Model.expected f).isMeetingMember = .established ↔
      f.lawfullyFiledClaim = .established) ∧
    ((art59Model.expected f).isMeetingMember = .negated ↔
      f.lawfullyFiledClaim = .negated) ∧
    ((art59Model.expected f).hasVotingRightOnMatter = .established ↔
      f.lawfullyFiledClaim = .established ∧
      (f.claimConfirmed = .established ∨ f.courtSetProvisionalVotingAmount = .established) ∧
      (f.holdsSecurityOnDebtorSpecificProperty = .negated ∨
        f.waivedPriorityRight = .established ∨
        f.matterIsCompositionOrDistribution = .negated) ∧
      (f.usesProxy = .negated ∨ f.proxySubmittedPowerOfAttorney = .established)) ∧
    ((art59Model.expected f).hasVotingRightOnMatter = .negated ↔
      f.lawfullyFiledClaim = .negated ∨
      (f.claimConfirmed = .negated ∧ f.courtSetProvisionalVotingAmount = .negated) ∨
      (f.holdsSecurityOnDebtorSpecificProperty = .established ∧
        f.waivedPriorityRight = .negated ∧
        f.matterIsCompositionOrDistribution = .established) ∨
      (f.usesProxy = .established ∧ f.proxySubmittedPowerOfAttorney = .negated)) ∧
    ((art59Model.expected f).employeeRepresentationCompliant = .established ↔
      f.employeeAndUnionRepsAttend = .established) ∧
    ((art59Model.expected f).employeeRepresentationCompliant = .negated ↔
      f.employeeAndUnionRepsAttend = .negated) := by
  simp only [art59Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第60条债权人会议主席指定与主持事实输入。 -/
@[legal_model] structure Art60Facts where
  chairCount : Nat
  designatedByCourt : FactStatus
  selectedFromVotingCreditors : FactStatus
  presidedByChair : FactStatus

/-- 第60条双轨输出：主席指定合法（唯一一人且由法院从有表决权债权人中指定）、会议主持程序合法。 -/
@[legal_model] structure Art60Result where
  chairDesignationValid : FactStatus
  meetingPresidingValid : FactStatus
  deriving DecidableEq, Repr

/-- 第60条：债权人会议设主席一人，由法院从有表决权的债权人中指定并主持会议。 -/
@[legal_model] def art60Model : LegalModel (Art60Facts → Art60Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 60, "1"⟩, "债权人会议设主席一人，由人民法院从有表决权的债权人中指定。"⟩)
    "债权人会议仅设主席一人，必须由人民法院从享有表决权的债权人中指定，并由该主席主持会议。"
    "人数严格等于1（`chairCount = 1`）；无表决权者不得被指定为主席。"
    (fun f =>
      let validChair := FactStatus.all [
        FactStatus.ofBool (decide (f.chairCount = 1)),
        f.designatedByCourt,
        f.selectedFromVotingCreditors
      ]
      { chairDesignationValid := validChair
        meetingPresidingValid := validChair.and f.presidedByChair })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 60, "2"⟩, "债权人会议主席主持债权人会议。"⟩) "第60条第2款主席主持会议"
    ])
    (externalFacts := ["主席人数、是否法院指定、是否来自有表决权债权人及是否由主席主持。"])

/-- 第60条全称双轨成立与否定充要定理。 -/
theorem art60_meeting_chair_iff (f : Art60Facts) :
    ((art60Model.expected f).chairDesignationValid = .established ↔
      f.chairCount = 1 ∧ f.designatedByCourt = .established ∧
      f.selectedFromVotingCreditors = .established) ∧
    ((art60Model.expected f).chairDesignationValid = .negated ↔
      f.chairCount ≠ 1 ∨ f.designatedByCourt = .negated ∨
      f.selectedFromVotingCreditors = .negated) ∧
    ((art60Model.expected f).meetingPresidingValid = .established ↔
      (art60Model.expected f).chairDesignationValid = .established ∧
      f.presidedByChair = .established) ∧
    ((art60Model.expected f).meetingPresidingValid = .negated ↔
      (art60Model.expected f).chairDesignationValid = .negated ∨
      f.presidedByChair = .negated) := by
  have h1 : FactStatus.ofBool (decide (f.chairCount = 1)) = .established ↔ f.chairCount = 1 := by
    by_cases h : f.chairCount = 1 <;> simp [FactStatus.ofBool, h]
  have h2 : FactStatus.ofBool (decide (f.chairCount = 1)) = .negated ↔ f.chairCount ≠ 1 := by
    by_cases h : f.chairCount = 1 <;> simp [FactStatus.ofBool, h]
  simp only [art60Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, h1, h2, and_self]

/-- 第61条第1款明列的债权人会议十一项法定职权。 -/
@[legal_model, legal_non_action] inductive Art61MeetingPower where
  | verifyClaims
  | applyReplaceAdminAndReviewFees
  | superviseAdministrator
  | electAndReplaceCommitteeMembers
  | decideContinueOrStopBusiness
  | adoptReorganizationPlan
  | adoptCompositionAgreement
  | adoptEstateManagementPlan
  | adoptEstateRealizationPlan
  | adoptEstateDistributionPlan
  | otherCourtAssignedPowers
  deriving DecidableEq, Repr

/-- 第61条第1款债权人会议十一项职权清单。 -/
@[legal_model] def art61Powers : LegalModel (List Art61MeetingPower) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 61, "1"⟩,
      "债权人会议行使下列职权：\n\n（一）核查债权；\n\n（二）申请人民法院更换管理人，审查管理人的费用和报酬；\n\n（三）监督管理人；\n\n（四）选任和更换债权人委员会成员；\n\n（五）决定继续或者停止债务人的营业；\n\n（六）通过重整计划；\n\n（七）通过和解协议；\n\n（八）通过债务人财产的管理方案；\n\n（九）通过破产财产的变价方案；\n\n（十）通过破产财产的分配方案；\n\n（十一）人民法院认为应当由债权人会议行使的其他职权。"⟩)
    "债权人会议依法行使核查债权、更换监督管理人、选任债委会、决定营业、通过重整/和解/管理/变价/分配方案等十一项职权，并须对所议决议作成会议记录。"
    "第7项与第10项表决受第59条第3款担保权人表决权限制。"
    [.verifyClaims, .applyReplaceAdminAndReviewFees, .superviseAdministrator,
     .electAndReplaceCommitteeMembers, .decideContinueOrStopBusiness,
     .adoptReorganizationPlan, .adoptCompositionAgreement, .adoptEstateManagementPlan,
     .adoptEstateRealizationPlan, .adoptEstateDistributionPlan, .otherCourtAssignedPowers]

/-- 第61条十一项职权原文词项映射。 -/
@[legal_model] def art61PowersMapping : LegalModel.EnumerationMapping art61Powers :=
  art61Powers.mapAtoms [
    ("核查债权", .verifyClaims),
    ("申请人民法院更换管理人，审查管理人的费用和报酬", .applyReplaceAdminAndReviewFees),
    ("监督管理人", .superviseAdministrator),
    ("选任和更换债权人委员会成员", .electAndReplaceCommitteeMembers),
    ("决定继续或者停止债务人的营业", .decideContinueOrStopBusiness),
    ("通过重整计划", .adoptReorganizationPlan),
    ("通过和解协议", .adoptCompositionAgreement),
    ("通过债务人财产的管理方案", .adoptEstateManagementPlan),
    ("通过破产财产的变价方案", .adoptEstateRealizationPlan),
    ("通过破产财产的分配方案", .adoptEstateDistributionPlan),
    ("人民法院认为应当由债权人会议行使的其他职权", .otherCourtAssignedPowers)
  ]

/-- 第61条职权行使与会议记录合规事实输入。 -/
@[legal_model] structure Art61Facts where
  matterWithinElevenPowers : FactStatus
  resolutionMinutesRecorded : FactStatus

/-- 第61条：职权事项落入法定范围且对决议作成会议记录。 -/
@[legal_model] def art61Model : LegalModel (Art61Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 61, "2"⟩, "债权人会议应当对所议事项的决议作成会议记录。"⟩)
    "债权人会议决议在程序上须属于第61条第1款十一项职权范围，且依法作成会议记录。"
    "表决通过比例由各对应实体条款（如第84、97条）另行核验。"
    (fun f => f.matterWithinElevenPowers.and f.resolutionMinutesRecorded)
    (supporting := [.related art61Powers.reading.source "第61条第1款十一项职权清单"])
    (externalFacts := ["所议事项是否属法定十一项职权、是否已作成会议记录。"])

/-- 第61条全称成立与否定充要定理。 -/
theorem art61_meeting_powers_and_minutes_iff (f : Art61Facts) :
    (art61Model.expected f = .established ↔
      f.matterWithinElevenPowers = .established ∧ f.resolutionMinutesRecorded = .established) ∧
    (art61Model.expected f = .negated ↔
      f.matterWithinElevenPowers = .negated ∨ f.resolutionMinutesRecorded = .negated) := by
  simp only [art61Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第62条首次及以后债权人会议召集事实输入（精确15日 + 1/4债权总额整数分交叉相乘）。 -/
@[legal_model] structure Art62Facts where
  isFirstMeeting : Bool
  claimPeriodEndDate : Ymd
  firstMeetingDate : Ymd
  schedule : DaySchedule
  convenedByCourt : FactStatus
  courtDeemsNecessary : FactStatus
  proposedToChairByAdmin : FactStatus
  proposedToChairByCommittee : FactStatus
  proposingCreditorsClaimFen : Nat
  totalClaimFen : Nat
  proposedToChairByCreditors : FactStatus

/-- 第62条双轨输出：债权人四分之一提议门槛是否满足（无浮点误差）、会议召集是否合法。 -/
@[legal_model] structure Art62Result where
  quarterClaimThresholdMet : FactStatus
  meetingConveningLawful : FactStatus
  deriving DecidableEq, Repr

/-- 第62条：首次会议由法院自申报期届满起15日内召集；以后会议在法院认为必要，或管理人、债委会、占债权总额四分之一以上债权人向主席提议时召开。 -/
@[legal_model] def art62Model : LegalModel (Art62Facts → Art62Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 62, "1"⟩, "第一次债权人会议由人民法院召集，自债权申报期限届满之日起十五日内召开。"⟩)
    "首次债权人会议须由法院自债权申报期届满起精确十五日内召集；以后会议在法院认为必要，或管理人、债权人委员会、占债权总额四分之一以上（`0 < totalFen ∧ totalFen ≤ 4 * proposingFen`）的债权人向主席提议时召开。"
    "总债权额为零时比例未定（保留 `.undetermined`），避免零除误判；15日委托 `TimePeriod.computePeriodEnd` 计算。"
    (fun f =>
      let quarterMet : FactStatus :=
        if f.totalClaimFen = 0 then .undetermined
        else FactStatus.ofBool (decide (f.totalClaimFen ≤ 4 * f.proposingCreditorsClaimFen))
      let lawful :=
        if f.isFirstMeeting then
          f.convenedByCourt.and
            (withinPeriodExcludeStart f.claimPeriodEndDate f.firstMeetingDate (.days 15) f.schedule)
        else
          factAny [
            f.courtDeemsNecessary,
            f.proposedToChairByAdmin,
            f.proposedToChairByCommittee,
            f.proposedToChairByCreditors.and quarterMet
          ]
      { quarterClaimThresholdMet := quarterMet
        meetingConveningLawful := lawful })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 62, "2"⟩,
        "以后的债权人会议，在人民法院认为必要时，或者管理人、债权人委员会、占债权总额四分之一以上的债权人向债权人会议主席提议时召开。"⟩)
        "第62条第2款后续债权人会议召集事由"
    ])
    (externalFacts := ["是否首次会议、申报期满日、开会日、法院召集/必要认定、各方提议及债权额（分）。"])

/-- 第62条全称双轨及四分之一门槛精确充要定理。 -/
theorem art62_meeting_convening_iff (f : Art62Facts) :
    ((art62Model.expected f).quarterClaimThresholdMet = .established ↔
      0 < f.totalClaimFen ∧ f.totalClaimFen ≤ 4 * f.proposingCreditorsClaimFen) ∧
    ((art62Model.expected f).quarterClaimThresholdMet = .negated ↔
      0 < f.totalClaimFen ∧ 4 * f.proposingCreditorsClaimFen < f.totalClaimFen) ∧
    (f.isFirstMeeting = true →
      ((art62Model.expected f).meetingConveningLawful = .established ↔
        f.convenedByCourt = .established ∧
        withinPeriodExcludeStart f.claimPeriodEndDate f.firstMeetingDate (.days 15) f.schedule = .established) ∧
      ((art62Model.expected f).meetingConveningLawful = .negated ↔
        f.convenedByCourt = .negated ∨
        withinPeriodExcludeStart f.claimPeriodEndDate f.firstMeetingDate (.days 15) f.schedule = .negated)) ∧
    (f.isFirstMeeting = false →
      ((art62Model.expected f).meetingConveningLawful = .established ↔
        f.courtDeemsNecessary = .established ∨
        f.proposedToChairByAdmin = .established ∨
        f.proposedToChairByCommittee = .established ∨
        (f.proposedToChairByCreditors = .established ∧
          (art62Model.expected f).quarterClaimThresholdMet = .established)) ∧
      ((art62Model.expected f).meetingConveningLawful = .negated ↔
        f.courtDeemsNecessary = .negated ∧
        f.proposedToChairByAdmin = .negated ∧
        f.proposedToChairByCommittee = .negated ∧
        (f.proposedToChairByCreditors = .negated ∨
          (art62Model.expected f).quarterClaimThresholdMet = .negated))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [art62Model, LegalModel.literal]
    by_cases hz : f.totalClaimFen = 0
    · simp [hz]
    · by_cases hq : f.totalClaimFen ≤ 4 * f.proposingCreditorsClaimFen <;>
        simp [hz, hq, FactStatus.ofBool] <;> omega
  · simp only [art62Model, LegalModel.literal]
    by_cases hz : f.totalClaimFen = 0
    · simp [hz]
    · by_cases hq : f.totalClaimFen ≤ 4 * f.proposingCreditorsClaimFen <;>
        simp [hz, hq, FactStatus.ofBool] <;> omega
  · intro hf
    simp only [art62Model, LegalModel.literal, hf, ite_true,
      FactStatus.and_eq_established_iff, factAnd_eq_negated_iff, and_self]
  · intro hf
    simp only [art62Model, LegalModel.literal, hf, Bool.false_eq_true, ite_false, factAny,
      FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
      factOr_eq_established_iff, factOr_eq_negated_iff,
      factNeg_eq_est, or_false, and_true, and_self]

/-- 第62条15日召集与四分之一一分钱门槛精确见证。 -/
theorem art62_fifteen_day_and_quarter_one_fen_boundaries :
    let firstOk : Art62Facts :=
      { isFirstMeeting := true
        claimPeriodEndDate := ⟨2024, 4, 1⟩
        firstMeetingDate := ⟨2024, 4, 16⟩
        schedule := calendarOnlySchedule
        convenedByCourt := .established
        courtDeemsNecessary := .negated
        proposedToChairByAdmin := .negated
        proposedToChairByCommittee := .negated
        proposingCreditorsClaimFen := 0
        totalClaimFen := 400
        proposedToChairByCreditors := .negated }
    let subBase : Art62Facts :=
      { firstOk with
        isFirstMeeting := false
        totalClaimFen := 400
        proposingCreditorsClaimFen := 100
        proposedToChairByCreditors := .established }
    (art62Model.expected firstOk).meetingConveningLawful = .established ∧
    (art62Model.expected { firstOk with firstMeetingDate := ⟨2024, 4, 17⟩ }).meetingConveningLawful = .negated ∧
    (art62Model.expected subBase).meetingConveningLawful = .established ∧
    (art62Model.expected { subBase with proposingCreditorsClaimFen := 99 }).meetingConveningLawful = .negated := by
  decide

/-- 第63条召开债权人会议提前十五日通知已知债权人事实输入。 -/
@[legal_model] structure Art63Facts where
  noticeDate : Ymd
  meetingDate : Ymd
  schedule : DaySchedule
  notifiedKnownCreditors : FactStatus

/-- 第63条双轨输出：是否满足提前至少精确15日、通知程序是否合规。 -/
@[legal_model] structure Art63Result where
  atLeastFifteenDaysInAdvance : FactStatus
  noticeCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第63条：召开债权人会议，管理人应当提前十五日通知已知的债权人。 -/
@[legal_model] def art63Model : LegalModel (Art63Facts → Art63Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 63, "1"⟩, "召开债权人会议，管理人应当提前十五日通知已知的债权人。"⟩)
    "召开债权人会议，管理人须自通知日起至少满精确十五日后方可召开会议，并向已知债权人发出通知。"
    "提前十五日委托 `TimePeriod.computePeriodEnd noticeDate (.days 15)` 验证 `earliestMeetingDate ≤ meetingDate`。"
    (fun f =>
      let advanceOk :=
        match computePeriodEnd f.noticeDate (.days 15) .excludeStartDay .noRollover f.schedule with
        | .determined earliestMeeting => optBoolToFact (ymdLe? earliestMeeting f.meetingDate)
        | .unknown _ => .undetermined
      { atLeastFifteenDaysInAdvance := advanceOk
        noticeCompliant := advanceOk.and f.notifiedKnownCreditors })
    (externalFacts := ["通知发出日、会议召开日及管理人是否通知全部已知债权人。"])

/-- 第63条全称双轨成立与否定充要定理。 -/
theorem art63_fifteen_day_advance_notice_iff (f : Art63Facts) :
    (art63Model.expected f).atLeastFifteenDaysInAdvance =
      (match computePeriodEnd f.noticeDate (.days 15) .excludeStartDay .noRollover f.schedule with
       | .determined earliestMeeting => optBoolToFact (ymdLe? earliestMeeting f.meetingDate)
       | .unknown _ => .undetermined) ∧
    ((art63Model.expected f).noticeCompliant = .established ↔
      (art63Model.expected f).atLeastFifteenDaysInAdvance = .established ∧
      f.notifiedKnownCreditors = .established) ∧
    ((art63Model.expected f).noticeCompliant = .negated ↔
      (art63Model.expected f).atLeastFifteenDaysInAdvance = .negated ∨
      f.notifiedKnownCreditors = .negated) := by
  simp only [art63Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第63条提前十五日精确边界见证：2024-05-01 通知，2024-05-16 召开合规，2024-05-15 召开不足15日不合规。 -/
theorem art63_fifteen_day_advance_boundaries :
    let mk := fun mDay => art63Model.expected
      { noticeDate := ⟨2024, 5, 1⟩
        meetingDate := mDay
        schedule := calendarOnlySchedule
        notifiedKnownCreditors := .established }
    (mk ⟨2024, 5, 16⟩).noticeCompliant = .established ∧
    (mk ⟨2024, 5, 15⟩).noticeCompliant = .negated := by
  decide

/-- 第69条第1款明列的管理人十类须及时报告的重大财产处分行为。 -/
@[legal_model, legal_non_action] inductive Art69MajorAct where
  | realEstateRightsTransfer
  | miningOrIpRightsTransfer
  | entireInventoryOrBusinessTransfer
  | borrowingLoan
  | creatingPropertySecurity
  | transferClaimsOrSecurities
  | performExecutoryContract
  | waiverOfRights
  | collateralRedemption
  | otherMaterialAssetDisposition
  deriving DecidableEq, Repr

/-- 第69条第1款十类重大财产处分行为清单。 -/
@[legal_model] def art69MajorActs : LegalModel (List Art69MajorAct) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 69, "1"⟩,
      "管理人实施下列行为，应当及时报告债权人委员会：\n\n（一）涉及土地、房屋等不动产权益的转让；\n\n（二）探矿权、采矿权、知识产权等财产权的转让；\n\n（三）全部库存或者营业的转让；\n\n（四）借款；\n\n（五）设定财产担保；\n\n（六）债权和有价证券的转让；\n\n（七）履行债务人和对方当事人均未履行完毕的合同；\n\n（八）放弃权利；\n\n（九）担保物的取回；\n\n（十）对债权人利益有重大影响的其他财产处分行为。"⟩)
    "管理人实施不动产转让、采矿/知识产权转让、全部库存或营业转让、借款、设定担保、债权有价证券转让、履行未完毕合同、放弃权利、取回担保物或其他重大财产处分十类行为，须及时报告债权人委员会；未设债委会的须及时报告法院。"
    "严格依是否设立债权人委员会分流唯一法定报告对象。"
    [.realEstateRightsTransfer, .miningOrIpRightsTransfer, .entireInventoryOrBusinessTransfer,
     .borrowingLoan, .creatingPropertySecurity, .transferClaimsOrSecurities,
     .performExecutoryContract, .waiverOfRights, .collateralRedemption,
     .otherMaterialAssetDisposition]

/-- 第69条十类行为原文词项映射。 -/
@[legal_model] def art69MajorActsMapping : LegalModel.EnumerationMapping art69MajorActs :=
  art69MajorActs.mapAtoms [
    ("涉及土地、房屋等不动产权益的转让", .realEstateRightsTransfer),
    ("探矿权、采矿权、知识产权等财产权的转让", .miningOrIpRightsTransfer),
    ("全部库存或者营业的转让", .entireInventoryOrBusinessTransfer),
    ("借款", .borrowingLoan),
    ("设定财产担保", .creatingPropertySecurity),
    ("债权和有价证券的转让", .transferClaimsOrSecurities),
    ("履行债务人和对方当事人均未履行完毕的合同", .performExecutoryContract),
    ("放弃权利", .waiverOfRights),
    ("担保物的取回", .collateralRedemption),
    ("对债权人利益有重大影响的其他财产处分行为", .otherMaterialAssetDisposition)
  ]

/-- 第69条重大财产处分报告对象分流事实输入。 -/
@[legal_model] structure Art69Facts where
  actInTenMajorCategories : FactStatus
  creditorsCommitteeEstablished : FactStatus
  timelyReportedToCommittee : FactStatus
  timelyReportedToCourt : FactStatus

/-- 第69条三轨输出：应向债委会报告、应向法院报告、实际报告是否合规。 -/
@[legal_model] structure Art69Result where
  mustReportToCommittee : FactStatus
  mustReportToCourt : FactStatus
  reportingCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第69条：实施十类重大行为，已设债委会的及时报告债委会，未设债委会的及时报告人民法院。 -/
@[legal_model] def art69Model : LegalModel (Art69Facts → Art69Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 69, "2"⟩, "未设立债权人委员会的，管理人实施前款规定的行为应当及时报告人民法院。"⟩)
    "管理人实施第69条十类重大行为时，已设立债权人委员会的须及时报告债委会，未设立的须及时报告人民法院；未报告对应法定对象的构成报告不合规。"
    "向非对应对象报告不能替代向法定报告对象的报告义务。"
    (fun f =>
      let toCommittee := f.actInTenMajorCategories.and f.creditorsCommitteeEstablished
      let toCourt := f.actInTenMajorCategories.and f.creditorsCommitteeEstablished.not
      let compliant :=
        f.actInTenMajorCategories.not.or
          ((f.creditorsCommitteeEstablished.and f.timelyReportedToCommittee).or
            (f.creditorsCommitteeEstablished.not.and f.timelyReportedToCourt))
      { mustReportToCommittee := toCommittee
        mustReportToCourt := toCourt
        reportingCompliant := compliant })
    (supporting := [.related art69MajorActs.reading.source "第69条第1款十类须报告行为清单"])
    (externalFacts := ["行为是否属十类重大行为、是否设立债权人委员会、是否及时向债委会或法院报告。"])

/-- 第69条全称三轨成立与否定充要定理。 -/
theorem art69_major_act_reporting_iff (f : Art69Facts) :
    ((art69Model.expected f).mustReportToCommittee = .established ↔
      f.actInTenMajorCategories = .established ∧ f.creditorsCommitteeEstablished = .established) ∧
    ((art69Model.expected f).mustReportToCommittee = .negated ↔
      f.actInTenMajorCategories = .negated ∨ f.creditorsCommitteeEstablished = .negated) ∧
    ((art69Model.expected f).mustReportToCourt = .established ↔
      f.actInTenMajorCategories = .established ∧ f.creditorsCommitteeEstablished = .negated) ∧
    ((art69Model.expected f).mustReportToCourt = .negated ↔
      f.actInTenMajorCategories = .negated ∨ f.creditorsCommitteeEstablished = .established) ∧
    ((art69Model.expected f).reportingCompliant = .established ↔
      f.actInTenMajorCategories = .negated ∨
      (f.creditorsCommitteeEstablished = .established ∧ f.timelyReportedToCommittee = .established) ∨
      (f.creditorsCommitteeEstablished = .negated ∧ f.timelyReportedToCourt = .established)) ∧
    ((art69Model.expected f).reportingCompliant = .negated ↔
      f.actInTenMajorCategories = .established ∧
      (f.creditorsCommitteeEstablished = .negated ∨ f.timelyReportedToCommittee = .negated) ∧
      (f.creditorsCommitteeEstablished = .established ∨ f.timelyReportedToCourt = .negated)) := by
  simp only [art69Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

end CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.ClaimsAndCreditorsMeeting
