import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.Procedural.Arbitration.AwardSetAside

/-!
# CnLaw.Semantics.Procedural.Arbitration.AwardSetAsideExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Arbitration Law (2025)
Arts. 72–73 and legacy Art. 59 (`AwardSetAside.lean`, tracking `#2260`).
Imports only `CnLaw.Kernel.*`, `CnLaw.Semantics.Shared.GregorianPeriodBounds`, and
`CnLaw.Semantics.Procedural.Arbitration.AwardSetAside` (zero CivilCommercial dependencies).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.ArbitrationAwardSetAside

/-- Exact Gregorian + `StatutoryHolidayCalendar` adapter for Arbitration Law (2025) Art. 72
(3 calendar months) or legacy Art. 59 (`months = 6`) feeding `SetAsideWindowInput`.
Fails closed to `.unknown .invalidDate` if any supplied `Ymd` is invalid (even when the
paired date is `none`). -/
@[legal_model] def setAsideWindowExactInput
    (cal : StatutoryHolidayCalendar)
    (receiptDay applicationDay : Option Ymd)
    (months : Nat := 3)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome SetAsideWindowInput :=
  if !optionYmdValid receiptDay || !optionYmdValid applicationDay then .unknown .invalidDate
  else if months == 0 then .unknown .nonPositivePeriod
  else
    match receiptDay, applicationDay with
    | some r, some a =>
      match computeRawPeriodEnd r (.months months) .excludeStartDay cal.classify with
      | .unknown reason => .unknown reason
      | .determined rawEnd =>
        match cal.computePeriodEnd r (.months months) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined adjEnd =>
          .determined {
            receiptDay := some r.toOrdinal
            applicationDay := some a.toOrdinal
            windowDays := rawEnd.toOrdinal - r.toOrdinal
            holidayExtensionDays := adjEnd.toOrdinal - rawEnd.toOrdinal
          }
    | _, _ =>
      .determined {
        receiptDay := receiptDay.map Ymd.toOrdinal
        applicationDay := applicationDay.map Ymd.toOrdinal
        windowDays := 0
        holidayExtensionDays := 0
      }

/-- Exact Gregorian + `StatutoryHolidayCalendar` adapter for Arbitration Law (2025) Art. 73
(2 calendar months court adjudication window) feeding `AdjudicationPeriodInput`.
Fails closed to `.unknown .invalidDate` if any supplied `Ymd` is invalid. -/
@[legal_model] def adjudicationPeriodExactInput
    (cal : StatutoryHolidayCalendar)
    (acceptanceDay rulingDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome AdjudicationPeriodInput :=
  if !optionYmdValid acceptanceDay || !optionYmdValid rulingDay then .unknown .invalidDate
  else
    match acceptanceDay, rulingDay with
    | some acc, some rul =>
      match computeRawPeriodEnd acc (.months 2) .excludeStartDay cal.classify with
      | .unknown reason => .unknown reason
      | .determined rawEnd =>
        match cal.computePeriodEnd acc (.months 2) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined adjEnd =>
          .determined {
            acceptanceDay := some acc.toOrdinal
            rulingDay := some rul.toOrdinal
            adjudicationDays := rawEnd.toOrdinal - acc.toOrdinal
            holidayExtensionDays := adjEnd.toOrdinal - rawEnd.toOrdinal
          }
    | _, _ =>
      .determined {
        acceptanceDay := acceptanceDay.map Ymd.toOrdinal
        rulingDay := rulingDay.map Ymd.toOrdinal
        adjudicationDays := 0
        holidayExtensionDays := 0
      }

/-- Art. 73 (2025 revision): the raw two-month anniversary and the next day
give different adjudication statuses before any holiday adjustment. -/
theorem art73_exact_two_month_boundary :
    let cal := StatutoryHolidayCalendar.empty "no-rollover-only"
    let ruleOn := fun day =>
      (adjudicationPeriodExactInput cal (some ⟨2026, 3, 1⟩) (some day)
        .noRollover).map evalAdjudicationPeriod
    ruleOn ⟨2026, 5, 1⟩ = .determined (some .withinAdjudicationPeriod) ∧
    ruleOn ⟨2026, 5, 2⟩ = .determined (some .overdueAdjudicationPeriod) := by
  decide

/-- Universal divergence theorem for legacy Arbitration Law 6-month set-aside window:
for EVERY valid receipt date `r`, application date `a`, and `StatutoryHolidayCalendar`,
the exact 6-month `setAsideWindowExactInput` span strictly exceeds `legacySixMonthSetAsideDays` (`180` days). -/
theorem arbitration_legacy_six_months_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {r a : Ymd} {policy : HolidayPolicy} {inp : SetAsideWindowInput}
    (h : setAsideWindowExactInput cal (some r) (some a) 6 policy = .determined inp) :
    legacySixMonthSetAsideDays < inp.windowDays + inp.holidayExtensionDays := by
  unfold setAsideWindowExactInput at h
  by_cases hinv : (!optionYmdValid (some r) || !optionYmdValid (some a)) = true
  · simp [hinv] at h
  · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at h
    have h6 : ((6 == 0) : Bool) = false := by decide
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
    cases hraw : computeRawPeriodEnd r (.months 6) .excludeStartDay cal.classify with
    | unknown _ => simp [hraw] at h
    | determined rawEnd =>
      simp only [hraw] at h
      cases hadj : cal.computePeriodEnd r (.months 6) .excludeStartDay policy with
      | unknown _ => simp [hadj] at h
      | determined adjEnd =>
        simp only [hadj, TimeOutcome.determined.injEq] at h
        subst h
        have hgt := (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days hadj).1
        have hraw_noRoll : cal.computePeriodEnd r (.months 6) .excludeStartDay .noRollover =
            .determined rawEnd := by
          unfold StatutoryHolidayCalendar.computePeriodEnd TimePeriod.computePeriodEnd
          rw [hraw]
        have hraw_gt : r.toOrdinal + 180 < rawEnd.toOrdinal :=
          (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days hraw_noRoll).1
        have hle : rawEnd.toOrdinal ≤ adjEnd.toOrdinal := by
          unfold StatutoryHolidayCalendar.computePeriodEnd TimePeriod.computePeriodEnd at hadj
          rw [hraw] at hadj
          cases policy with
          | noRollover =>
            simp only [TimeOutcome.determined.injEq] at hadj
            subst hadj
            exact Nat.le_refl _
          | rolloverToNextWorkday =>
            exact (adjustForHoliday_sound hadj).2.2.2.1
        unfold legacySixMonthSetAsideDays
        dsimp only
        omega

@[legal_source] def arbLaw2025Art72Source : SourceText where
  provision := ⟨.registered "cn_09_004", "2026-03-01", 72, "1"⟩
  quotation := "当事人申请撤销裁决的，应当自收到裁决书之日起三个月内提出。"

@[legal_source] def arbLaw2025Art73Source : SourceText where
  provision := ⟨.registered "cn_09_004", "2026-03-01", 73, "1"⟩
  quotation := "人民法院应当在受理撤销裁决申请之日起两个月内作出撤销裁决或者驳回申请的裁定。"

@[legal_model] def setAsideWindowExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome SetAsideWindowInput) :=
  ⟨{ source := arbLaw2025Art72Source, methods := [.literal, .systematic]
     conclusion := "按现行第七十二条固定使用公历三个月，结合多年度节假日历核算撤销仲裁裁决申请期限。"
     scopeNote := "仅用于已核定适用现行法的申请。旧法六个月仅在通用适配器中作对照，实体撤销事由仍由 ArbitrationAwardSetAside 判定。"
     externalFacts := ["多年度法定节假日日历表、收到裁决书之日、提出撤销申请之日。"] },
    fun cal receipt application policy => setAsideWindowExactInput cal receipt application 3 policy⟩

/-- Art. 72 (2025 revision): check the three-month model from the effective
date of the revision. This witness isolates month arithmetic from holiday rollover. -/
theorem art72_exact_three_month_boundary :
    let cal := StatutoryHolidayCalendar.empty "no-rollover-only"
    let applyOn := fun day =>
      (setAsideWindowExactModel.expected cal (some ⟨2026, 3, 1⟩) (some day) .noRollover).map evalSetAsideWindow
    applyOn ⟨2026, 3, 1⟩ = .determined (some .excludedStartOrPrior) ∧
    applyOn ⟨2026, 6, 1⟩ = .determined (some .timely) ∧
    applyOn ⟨2026, 6, 2⟩ = .determined (some .expired) := by
  decide

@[legal_model] def adjudicationPeriodExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome AdjudicationPeriodInput) :=
  ⟨{ source := arbLaw2025Art73Source, methods := [.literal]
     conclusion := "按公历两个月与多年度节假日历核算人民法院审理撤销裁决申请期限并适配 AdjudicationPeriodInput。"
     scopeNote := "仅核算公历两个月跨度（59–62 日）与节假日顺延，不含重新仲裁中止扣减。"
     externalFacts := ["多年度法定节假日日历表、法院受理之日、作出裁定之日。"] },
    @adjudicationPeriodExactInput⟩

/-- Universal field-binding specification for Arbitration Law (2025) Art. 72: for valid dates,
`setAsideWindowExactModel` binds `windowDays` to the exact 3-calendar-month raw span and
`holidayExtensionDays` to the exact holiday rollover increment. -/
theorem art72_exact_window_fields
    {cal : StatutoryHolidayCalendar} {r a rawEnd adjEnd : Ymd} {policy : HolidayPolicy}
    (hr : r.valid = true) (ha : a.valid = true)
    (hraw : computeRawPeriodEnd r (.months 3) .excludeStartDay cal.classify = .determined rawEnd)
    (hadj : cal.computePeriodEnd r (.months 3) .excludeStartDay policy = .determined adjEnd) :
    setAsideWindowExactModel.expected cal (some r) (some a) policy =
      .determined {
        receiptDay := some r.toOrdinal
        applicationDay := some a.toOrdinal
        windowDays := rawEnd.toOrdinal - r.toOrdinal
        holidayExtensionDays := adjEnd.toOrdinal - rawEnd.toOrdinal
      } := by
  unfold setAsideWindowExactModel setAsideWindowExactInput
  simp [optionYmdValid, hr, ha, hraw, hadj]

/-- Universal field-binding specification for Arbitration Law (2025) Art. 73: for valid dates,
`adjudicationPeriodExactModel` binds `adjudicationDays` to the exact 2-calendar-month raw span
and `holidayExtensionDays` to the exact holiday rollover increment. -/
theorem art73_exact_adjudication_fields
    {cal : StatutoryHolidayCalendar} {acc rul rawEnd adjEnd : Ymd} {policy : HolidayPolicy}
    (hacc : acc.valid = true) (hrul : rul.valid = true)
    (hraw : computeRawPeriodEnd acc (.months 2) .excludeStartDay cal.classify = .determined rawEnd)
    (hadj : cal.computePeriodEnd acc (.months 2) .excludeStartDay policy = .determined adjEnd) :
    adjudicationPeriodExactModel.expected cal (some acc) (some rul) policy =
      .determined {
        acceptanceDay := some acc.toOrdinal
        rulingDay := some rul.toOrdinal
        adjudicationDays := rawEnd.toOrdinal - acc.toOrdinal
        holidayExtensionDays := adjEnd.toOrdinal - rawEnd.toOrdinal
      } := by
  unfold adjudicationPeriodExactModel adjudicationPeriodExactInput
  simp [optionYmdValid, hacc, hrul, hraw, hadj]

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
