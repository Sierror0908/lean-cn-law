import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Property.LostPropertyAcquisition

/-!
# CnLaw.Semantics.CivilCommercial.Property.LostPropertyAcquisitionExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapters for Civil Code Arts. 312
and 318 (`LostPropertyAcquisition.lean`, tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.LostPropertyAcquisition

/-- Exact Gregorian 2-year lost-property recovery check (Civil Code Art. 312):
returns `some true` iff `claimDay` is within the exact 2-calendar-year period from `knownDay`
(inclusive of the rolled-over last day under `policy`), `some false` if expired, and `none`
when either date is missing. -/
@[legal_model] def lostPropertyRecoveryTimelyExact
    (cal : StatutoryHolidayCalendar) (knownDay claimDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome (Option Bool) :=
  if !optionYmdValid knownDay || !optionYmdValid claimDay then .unknown .invalidDate
  else
    match knownDay, claimDay with
    | some k, some c =>
      match cal.computePeriodEnd k (.years 2) .excludeStartDay policy with
      | .unknown reason => .unknown reason
      | .determined endDay => .determined (some (k.le c && c.le endDay))
    | _, _ => .determined none

/-- Exact Gregorian 1-year public-notice escheat evaluation (Civil Code Art. 318):
returns `.ownerCanStillClaim` if claimed or `queryDay ≤ pubDay + 1 calendar year`,
otherwise `.escheatedToState`. -/
@[legal_model] def evaluatePublicNoticeEscheatExact
    (cal : StatutoryHolidayCalendar) (pubDay queryDay : Ymd) (claimedByOwner : Bool)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : TimeOutcome NoticeOutcome :=
  if !pubDay.valid || !queryDay.valid then .unknown .invalidDate
  else if claimedByOwner then .determined .ownerCanStillClaim
  else
    match cal.computePeriodEnd pubDay (.years 1) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined endDay =>
      .determined (if queryDay.le endDay then .ownerCanStillClaim else .escheatedToState)

/-- Invalid date input fails closed for Civil Code Art. 312 exact recovery check. -/
theorem lostPropertyRecovery_invalid_date_fails_closed
    (cal : StatutoryHolidayCalendar) (knownDay claimDay : Option Ymd) (policy : HolidayPolicy)
    (hinv : optionYmdValid knownDay = false ∨ optionYmdValid claimDay = false) :
    lostPropertyRecoveryTimelyExact cal knownDay claimDay policy = .unknown .invalidDate := by
  unfold lostPropertyRecoveryTimelyExact
  rcases hinv with h | h <;> simp [h]

/-- Missing `knownDay` or `claimDay` (with valid dates) yields `.determined none` under Art. 312. -/
theorem lostPropertyRecovery_missing_date_returns_none
    (cal : StatutoryHolidayCalendar) (knownDay claimDay : Option Ymd) (policy : HolidayPolicy)
    (hk : optionYmdValid knownDay = true) (hc : optionYmdValid claimDay = true)
    (hmiss : knownDay = none ∨ claimDay = none) :
    lostPropertyRecoveryTimelyExact cal knownDay claimDay policy = .determined none := by
  unfold lostPropertyRecoveryTimelyExact
  rcases hmiss with rfl | rfl
  · simp only [hk, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  · cases knownDay <;> simp only [hk, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- Two-sided exact 2-year boundary characterization for Civil Code Art. 312:
timely iff `k ≤ c ≤ endDay`, expired once `endDay < c`. -/
theorem lostPropertyRecovery_exact_two_year_boundary
    {cal : StatutoryHolidayCalendar} {k c endDay : Ymd} {policy : HolidayPolicy}
    (hk : k.valid = true) (hc : c.valid = true)
    (h : cal.computePeriodEnd k (.years 2) .excludeStartDay policy = .determined endDay) :
    (k.toOrdinal ≤ c.toOrdinal ∧ c.toOrdinal ≤ endDay.toOrdinal →
      lostPropertyRecoveryTimelyExact cal (some k) (some c) policy = .determined (some true)) ∧
    (endDay.toOrdinal < c.toOrdinal →
      lostPropertyRecoveryTimelyExact cal (some k) (some c) policy = .determined (some false)) := by
  have hendV : endDay.valid = true := computePeriodEnd_valid h
  constructor
  · rintro ⟨h1, h2⟩
    have hle1 : k.le c = true := (ymd_le_iff_toOrdinal_le hk hc).mpr h1
    have hle2 : c.le endDay = true := (ymd_le_iff_toOrdinal_le hc hendV).mpr h2
    unfold lostPropertyRecoveryTimelyExact
    simp only [optionYmdValid, hk, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, h, hle1, hle2, Bool.and_self]
  · intro hgt
    have hnotle : c.le endDay = false := by
      cases hle : c.le endDay
      · rfl
      · have := (ymd_le_iff_toOrdinal_le hc hendV).mp hle; omega
    unfold lostPropertyRecoveryTimelyExact
    simp only [optionYmdValid, hk, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, h, hnotle, Bool.and_false]

/-- Two-sided exact 1-year public-notice escheat boundary for Civil Code Art. 318:
invalid dates fail closed, owner claim preserves ownership, and unclaimed property stays
claimable through `endDay` and escheats on any later day. -/
theorem publicNoticeEscheat_exact_one_year_boundary
    {cal : StatutoryHolidayCalendar} {pubDay queryDay endDay : Ymd} {policy : HolidayPolicy}
    (hp : pubDay.valid = true) (hq : queryDay.valid = true)
    (h : cal.computePeriodEnd pubDay (.years 1) .excludeStartDay policy = .determined endDay) :
    evaluatePublicNoticeEscheatExact cal pubDay queryDay true policy =
      .determined .ownerCanStillClaim ∧
    (queryDay.toOrdinal ≤ endDay.toOrdinal →
      evaluatePublicNoticeEscheatExact cal pubDay queryDay false policy =
        .determined .ownerCanStillClaim) ∧
    (endDay.toOrdinal < queryDay.toOrdinal →
      evaluatePublicNoticeEscheatExact cal pubDay queryDay false policy =
        .determined .escheatedToState) := by
  have hendV : endDay.valid = true := computePeriodEnd_valid h
  refine ⟨?_, ?_, ?_⟩
  · unfold evaluatePublicNoticeEscheatExact
    simp only [hp, hq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  · intro hle
    have hqle : queryDay.le endDay = true := (ymd_le_iff_toOrdinal_le hq hendV).mpr hle
    unfold evaluatePublicNoticeEscheatExact
    simp only [hp, hq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h, hqle]
  · intro hgt
    have hnotle : queryDay.le endDay = false := by
      cases hle : queryDay.le endDay
      · rfl
      · have := (ymd_le_iff_toOrdinal_le hq hendV).mp hle; omega
    unfold evaluatePublicNoticeEscheatExact
    simp only [hp, hq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h, hnotle]

@[legal_source] def civilCodeArt312Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 312, "1"⟩
  quotation := "所有权人或者其他权利人有权追回遗失物。该遗失物通过转让被他人占有的，权利人有权向无处分权人请求损害赔偿，或者自知道或者应当知道受让人之日起二年内向受让人请求返还原物；但是，受让人通过拍卖或者向具有经营资格的经营者购得该遗失物的，权利人请求返还原物时应当支付受让人所付的费用。权利人向受让人支付所付费用后，有权向无处分权人追偿。"

@[legal_source] def civilCodeArt318Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 318, "1"⟩
  quotation := "遗失物自发布招领公告之日起一年内无人认领的，归国家所有。"

@[legal_model] def lostPropertyRecoveryExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome (Option Bool)) :=
  ⟨{ source := civilCodeArt312Source, methods := [.literal]
     conclusion := "遗失物原物返还请求权按自知道或者应当知道受让人之日起二个公历年核算。"
     scopeNote := "仅核算第 312 条二年期间，不含拍卖或经营者购得费用偿还计算。"
     externalFacts := ["法定节假日日历表、权利人知情日与主张返还日。"] },
    @lostPropertyRecoveryTimelyExact⟩

@[legal_model] def publicNoticeEscheatExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Ymd → Bool → HolidayPolicy → TimeOutcome NoticeOutcome) :=
  ⟨{ source := civilCodeArt318Source, methods := [.literal]
     conclusion := "遗失物招领公告一年期间按公历一年（365 或 366 日）核算并支持节假日顺延。"
     scopeNote := "仅核算第 318 条一年归国家期限。"
     externalFacts := ["法定节假日日历表、发布招领公告日、核查日及认领事实。"] },
    @evaluatePublicNoticeEscheatExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
