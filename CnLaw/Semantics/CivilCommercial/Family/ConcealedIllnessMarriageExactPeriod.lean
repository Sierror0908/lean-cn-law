import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Family.ConcealedIllnessMarriage

/-!
# CnLaw.Semantics.CivilCommercial.Family.ConcealedIllnessMarriageExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 1053(2)
concealed-illness marriage annulment 1-year exclusion period (`ConcealedIllnessMarriage.lean`,
tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.ConcealedIllnessMarriage

/-- Exact Gregorian 1-year marriage annulment exclusion period (Civil Code Art. 1053(2)). -/
@[legal_model] def evaluateConcealedIllnessAnnulmentExact
    (cal : StatutoryHolidayCalendar)
    (hasMajorDisease concealedBeforeRegistration : Bool)
    (knowDay requestDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome AnnulmentStatus :=
  if !optionYmdValid knowDay || !optionYmdValid requestDay then .unknown .invalidDate
  else if !hasMajorDisease || !concealedBeforeRegistration then .determined .noGround
  else
    match knowDay, requestDay with
    | none, _ => .determined .periodNotStarted
    | some _, none => .determined .notRequested
    | some k, some r =>
      if r.le k then .determined .prematureOnKnowDay
      else
        match cal.computePeriodEnd k (.years 1) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined endDay =>
          .determined (if r.le endDay then .validAnnulmentRequest else .periodExpired)

/-- Invalid date input fails closed for Civil Code Art. 1053(2) exact annulment period. -/
theorem concealedIllness_invalid_date_fails_closed
    (cal : StatutoryHolidayCalendar) (hasDisease concealed : Bool)
    (knowDay requestDay : Option Ymd) (policy : HolidayPolicy)
    (hinv : optionYmdValid knowDay = false ∨ optionYmdValid requestDay = false) :
    evaluateConcealedIllnessAnnulmentExact cal hasDisease concealed knowDay requestDay policy =
      .unknown .invalidDate := by
  unfold evaluateConcealedIllnessAnnulmentExact
  rcases hinv with h | h <;> simp [h]

/-- Missing `knowDay` or `requestDay` can never establish `.determined .validAnnulmentRequest`. -/
theorem concealedIllness_missing_date_never_valid
    (cal : StatutoryHolidayCalendar) (hasDisease concealed : Bool)
    (knowDay requestDay : Option Ymd) (policy : HolidayPolicy)
    (hmiss : knowDay = none ∨ requestDay = none) :
    evaluateConcealedIllnessAnnulmentExact cal hasDisease concealed knowDay requestDay policy ≠
      .determined .validAnnulmentRequest := by
  unfold evaluateConcealedIllnessAnnulmentExact
  rcases hmiss with rfl | rfl
  · split
    · simp
    · split <;> simp
  · split
    · simp
    · split
      · simp
      · cases knowDay <;> simp

/-- Three-region exact 1-year boundary characterization for Civil Code Art. 1053(2)
(start day excluded under Art. 201(1), inclusive through exact 1-year `endDay`, expired after). -/
theorem concealedIllness_exact_one_year_boundary
    {cal : StatutoryHolidayCalendar} {k r endDay : Ymd} {policy : HolidayPolicy}
    (hk : k.valid = true) (hr : r.valid = true)
    (h : cal.computePeriodEnd k (.years 1) .excludeStartDay policy = .determined endDay) :
    (r.toOrdinal ≤ k.toOrdinal →
      evaluateConcealedIllnessAnnulmentExact cal true true (some k) (some r) policy =
        .determined .prematureOnKnowDay) ∧
    (k.toOrdinal < r.toOrdinal ∧ r.toOrdinal ≤ endDay.toOrdinal →
      evaluateConcealedIllnessAnnulmentExact cal true true (some k) (some r) policy =
        .determined .validAnnulmentRequest) ∧
    (endDay.toOrdinal < r.toOrdinal →
      evaluateConcealedIllnessAnnulmentExact cal true true (some k) (some r) policy =
        .determined .periodExpired) := by
  have hendV : endDay.valid = true := computePeriodEnd_valid h
  have hgt_start : k.toOrdinal < endDay.toOrdinal := computePeriodEnd_excludeStart_gt h
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have hrk : r.le k = true := (ymd_le_iff_toOrdinal_le hr hk).mpr hle
    unfold evaluateConcealedIllnessAnnulmentExact
    simp only [optionYmdValid, hk, hr, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hrk]
  · rintro ⟨hgt, hle⟩
    have hnotrk : r.le k = false := by
      cases h' : r.le k
      · rfl
      · have := (ymd_le_iff_toOrdinal_le hr hk).mp h'; omega
    have hrend : r.le endDay = true := (ymd_le_iff_toOrdinal_le hr hendV).mpr hle
    unfold evaluateConcealedIllnessAnnulmentExact
    simp only [optionYmdValid, hk, hr, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hnotrk, h, hrend]
  · intro hgt
    have hnotrend : r.le endDay = false := by
      cases h' : r.le endDay
      · rfl
      · have := (ymd_le_iff_toOrdinal_le hr hendV).mp h'; omega
    have hnotrk : r.le k = false := by
      cases h' : r.le k
      · rfl
      · have := (ymd_le_iff_toOrdinal_le hr hk).mp h'; omega
    unfold evaluateConcealedIllnessAnnulmentExact
    simp only [optionYmdValid, hk, hr, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hnotrk, h, hnotrend]

@[legal_source] def civilCodeArt1053p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1053, "2"⟩
  quotation := "请求撤销婚姻的，应当自知道或者应当知道撤销事由之日起一年内提出。"

@[legal_model] def concealedIllnessAnnulmentExactModel :
    LegalModel (StatutoryHolidayCalendar → Bool → Bool → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome AnnulmentStatus) :=
  ⟨{ source := civilCodeArt1053p2Source, methods := [.literal]
     conclusion := "隐瞒重大疾病请求撤销婚姻的一年除斥期间按公历一年核算，始日不计入。"
     scopeNote := "仅核算第 1053 条第 2 款一年期，不含重大疾病实体医学认定。"
     externalFacts := ["法定节假日日历表、是否患有重大疾病并隐瞒、知道撤销事由日与请求撤销日。"] },
    @evaluateConcealedIllnessAnnulmentExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
