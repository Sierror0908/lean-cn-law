import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Contracts.SuretyshipContract

/-!
# CnLaw.Semantics.CivilCommercial.Contracts.SuretyshipContractExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 692(2)
default 6-month guarantee period (`SuretyshipContract.lean`, tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.SuretyshipContract

/-- Exact calendar guarantee-period clause for Civil Code Art. 692(2), eliminating
inconsistent combinations of `GuaranteePeriodClause` and a separate `Option Ymd`. -/
@[legal_auxiliary "第 692 条第 2 款精确公历保证期间条款输入结构，消除约定形态与日期参数的不一致组合"]
inductive ExactGuaranteePeriodClause where
  | noneOrUnclear
  | untilPaidOff
  | agreedEndDay (endDay : Ymd)
  deriving DecidableEq, Repr

/-- Exact Gregorian 6-month default guarantee period under Civil Code Art. 692(1)–(2):
- Art. 692(1): guarantee period admits no suspension, interruption, or extension;
- Art. 692(2): absent/unclear agreement, "until paid off" (Guaranty Interp Art. 32), or
  agreed expiry on or before main-debt due date defaults to **6 calendar months** from `due`.
  Fails closed to `.unknown .invalidDate` if any supplied `Ymd` (`due` or `agreedEndDay`) is invalid. -/
@[legal_model] def effectiveGuaranteePeriodEndExact
    (cal : StatutoryHolidayCalendar) (due : Option Ymd)
    (clause : ExactGuaranteePeriodClause)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome (Option Ymd) :=
  let clauseValid := match clause with
    | .agreedEndDay g => g.valid
    | _ => true
  if !optionYmdValid due || !clauseValid then .unknown .invalidDate
  else
    match due with
    | none => .determined none
    | some d =>
      let defaultSixMonths :=
        match cal.computePeriodEnd d (.months 6) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined endDay => .determined (some endDay)
      match clause with
      | .noneOrUnclear | .untilPaidOff => defaultSixMonths
      | .agreedEndDay g =>
        if g.le d then defaultSixMonths
        else .determined (some g)

/-- Universal divergence theorem for Civil Code Art. 692(2): for EVERY valid main-debt due
date `d` and EVERY `StatutoryHolidayCalendar`, the exact 6-month default guarantee period
ends strictly after the legacy `d + 180` approximation. -/
theorem surety_default_six_months_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {d endDay : Ymd} {policy : HolidayPolicy}
    (h : effectiveGuaranteePeriodEndExact cal (some d) .noneOrUnclear policy =
      .determined (some endDay)) :
    d.toOrdinal + 180 < endDay.toOrdinal := by
  unfold effectiveGuaranteePeriodEndExact at h
  by_cases hv : d.valid = true
  · simp only [optionYmdValid, hv, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : cal.computePeriodEnd d (.months 6) .excludeStartDay policy with
    | unknown _ => simp [hc] at h
    | determined e =>
      simp only [hc, TimeOutcome.determined.injEq, Option.some.injEq] at h
      subst h
      exact (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days hc).1
  · simp [optionYmdValid, hv] at h

/-- Universal specification across all `ExactGuaranteePeriodClause` branches under Civil Code
Art. 692(2): for valid dates, `noneOrUnclear`, `untilPaidOff`, and any `agreedEndDay g` on or
before `due` all resolve via the exact 6-calendar-month default from `due`, while an
`agreedEndDay g` strictly after `due` resolves directly to `.determined (some g)`. -/
theorem surety_exact_all_branches_spec
    (cal : StatutoryHolidayCalendar) (d g : Ymd) (policy : HolidayPolicy)
    (hd : d.valid = true) (hg : g.valid = true) :
    let defaultSix :=
      match cal.computePeriodEnd d (.months 6) .excludeStartDay policy with
      | .unknown reason => TimeOutcome.unknown reason
      | .determined endDay => .determined (some endDay)
    effectiveGuaranteePeriodEndExact cal (some d) .noneOrUnclear policy = defaultSix ∧
    effectiveGuaranteePeriodEndExact cal (some d) .untilPaidOff policy = defaultSix ∧
    (g.le d = true →
      effectiveGuaranteePeriodEndExact cal (some d) (.agreedEndDay g) policy = defaultSix) ∧
    (g.le d = false →
      effectiveGuaranteePeriodEndExact cal (some d) (.agreedEndDay g) policy = .determined (some g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold effectiveGuaranteePeriodEndExact; simp [optionYmdValid, hd]
  · unfold effectiveGuaranteePeriodEndExact; simp [optionYmdValid, hd]
  · intro hle; unfold effectiveGuaranteePeriodEndExact; simp [optionYmdValid, hd, hg, hle]
  · intro hle; unfold effectiveGuaranteePeriodEndExact; simp [optionYmdValid, hd, hg, hle]

@[legal_source] def civilCodeArt692p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 692, "2"⟩
  quotation := "债权人与保证人可以约定保证期间，但是约定的保证期间早于主债务履行期限或者与主债务履行期限同时届满的，视为没有约定；没有约定或者约定不明确的，保证期间为主债务履行期限届满之日起六个月。"

@[legal_model] def suretyGuaranteeEndExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → ExactGuaranteePeriodClause → HolidayPolicy → TimeOutcome (Option Ymd)) :=
  ⟨{ source := civilCodeArt692p2Source, methods := [.literal]
     conclusion := "无约定、约定不明或早于/同时于主债务届满时，保证期间按主债务履行期限届满之日起六个公历月核算。"
     scopeNote := "仅核算第 692 条第 2 款法定六个月默认保证期间，不含第 693 条行权事实判定。"
     externalFacts := ["法定节假日日历表、主债务履行期限届满日及约定保证期间条款。"] },
    @effectiveGuaranteePeriodEndExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
