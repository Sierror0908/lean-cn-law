import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Property.UsufructHabitationPossession

/-!
# CnLaw.Semantics.CivilCommercial.Property.UsufructHabitationPossessionExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 462(2)
possession-recovery 1-year exclusion period (`UsufructHabitationPossession.lean`, tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.UsufructHabitationPossession

/-- Exact Gregorian 1-year exclusion period for possession recovery (Civil Code Art. 462(2),
Art. 199: immune to suspension and interruption). -/
@[legal_model] def isPossessionRecoveryAliveExact
    (cal : StatutoryHolidayCalendar) (dispossessionDay : Ymd) (claimDay : Option Ymd)
    (suspensionOrInterruptionDays : Nat := 0)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome Bool :=
  let _ := suspensionOrInterruptionDays
  if !dispossessionDay.valid then .unknown .invalidDate
  else
    match claimDay with
    | none => .determined false
    | some c =>
      if !c.valid then .unknown .invalidDate
      else
        match cal.computePeriodEnd dispossessionDay (.years 1) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined endDay => .determined (dispossessionDay.le c && c.le endDay)

/-- Universal exclusion-period immunity for Civil Code Art. 462(2): `isPossessionRecoveryAliveExact`
is invariant under arbitrary `suspensionOrInterruptionDays`. -/
theorem art462_exact_immune_to_suspension_interruption
    (cal : StatutoryHolidayCalendar) (disp : Ymd) (claim : Option Ymd) (s : Nat)
    (policy : HolidayPolicy) :
    isPossessionRecoveryAliveExact cal disp claim s policy =
      isPossessionRecoveryAliveExact cal disp claim 0 policy := rfl

/-- Universal value-binding specification for Civil Code Art. 462(2): when `dispossessionDay`
and `claimDay` are valid and the exact 1-year period ends on `endDay`, recovery is alive
if and only if `dispossessionDay ≤ claimDay ≤ endDay` (excluding pre-dispossession and
post-expiry claims). -/
theorem art462_exact_window_iff
    {cal : StatutoryHolidayCalendar} {disp c endDay : Ymd} {s : Nat} {policy : HolidayPolicy}
    (hd : disp.valid = true) (hc : c.valid = true)
    (h : cal.computePeriodEnd disp (.years 1) .excludeStartDay policy = .determined endDay) :
    isPossessionRecoveryAliveExact cal disp (some c) s policy =
      .determined (disp.le c && c.le endDay) ∧
    (isPossessionRecoveryAliveExact cal disp (some c) s policy = .determined true ↔
      disp.toOrdinal ≤ c.toOrdinal ∧ c.toOrdinal ≤ endDay.toOrdinal) := by
  have hev : endDay.valid = true := computePeriodEnd_valid h
  have heq : isPossessionRecoveryAliveExact cal disp (some c) s policy =
      .determined (disp.le c && c.le endDay) := by
    unfold isPossessionRecoveryAliveExact
    simp [hd, hc, h]
  refine ⟨heq, ?_⟩
  rw [heq]
  simp [ymd_le_iff_toOrdinal_le hd hc, ymd_le_iff_toOrdinal_le hc hev]

@[legal_source] def civilCodeArt462p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 462, "2"⟩
  quotation := "占有人返还原物的请求权，自侵占发生之日起一年内未行使的，该请求权消灭。"

@[legal_model] def possessionRecoveryExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Option Ymd → Nat → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt462p2Source, methods := [.literal]
     conclusion := "占有返还原物请求权一年除斥期间按公历一年核算，且不受中止或中断影响。"
     scopeNote := "仅核算第 462 条第 2 款除斥期间，不影响所有权人第 235 条返还请求权。"
     externalFacts := ["法定节假日日历表、侵占发生日与主张返还日。"] },
    @isPossessionRecoveryAliveExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
