import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Contracts.SaleInspectionPeriod

/-!
# CnLaw.Semantics.CivilCommercial.Contracts.SaleInspectionPeriodExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Art. 621(2)–(3)
sale inspection notice limits (`SaleInspectionPeriod.lean`, tracking `#2260`).

Aligned with `#2381` (`SaleInspectionPeriod.evaluateInspectionNotice`):
- The 2-year (or quality-guarantee) outer cap and the case-specific reasonable notice period
  are two independent constraints under Civil Code Art. 621(2).
- Exceeding the outer cap independently yields `.determined .deemedConforming` even when
  `discoveryDay` or `reasonableNoticeDays` is omitted.
- Staying within the outer cap does **not** establish `.timelyNotice` on its own: both
  `discoveryDay` and `reasonableNoticeDays` must be supplied, otherwise the adapter fails
  closed to `.determined .undetermined`.
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.SaleInspectionPeriod

/-- Exact Gregorian 2-year statutory inspection outer limit coupled with the independent
reasonable-period check under Civil Code Art. 621(2)–(3) (aligned with `#2381`):
- Fails closed to `.unknown .invalidDate` if any supplied `Ymd` is invalid;
- Returns `.determined .unrestrictedSellerBadFaith` when `sellerKnewOrShouldKnow = true`;
- Exceeding `qualityGuaranteeEnd` (when present) or the exact 2-calendar-year outer limit
  independently yields `.determined .deemedConforming` (note: callers applying Civil Code
  Art. 622(2) statutory minimum periods should pass a `qualityGuaranteeEnd` already adjusted
  for any statutory minimum floor);
- Within the outer limit, returns `.determined .timelyNotice` only when both `discoveryDay`
  and `reasonableNoticeDays` are supplied and `discoveryDay ≤ noticeDay ≤ discoveryDay + reasonableNoticeDays`;
  otherwise returns `.determined .undetermined` (missing/premature reasonable-period input)
  or `.determined .deemedConforming` (exceeded reasonable period). -/
@[legal_model] def evaluateSaleInspectionOuterLimitExact
    (cal : StatutoryHolidayCalendar)
    (deliveryDay noticeDay : Ymd)
    (qualityGuaranteeEnd : Option Ymd := none)
    (sellerKnewOrShouldKnow : Bool := false)
    (policy : HolidayPolicy := .rolloverToNextWorkday)
    (discoveryDay : Option Ymd := none)
    (reasonableNoticeDays : Option Nat := none) :
    TimeOutcome InspectionNoticeResult :=
  if !deliveryDay.valid || !noticeDay.valid || !optionYmdValid qualityGuaranteeEnd ||
      !optionYmdValid discoveryDay then
    .unknown .invalidDate
  else if sellerKnewOrShouldKnow then .determined .unrestrictedSellerBadFaith
  else if noticeDay.lt deliveryDay then .determined .undetermined
  else
    let evalReasonable : InspectionNoticeResult :=
      match discoveryDay, reasonableNoticeDays with
      | some disc, some r =>
        if noticeDay.lt disc then .undetermined
        else if noticeDay.toOrdinal ≤ disc.toOrdinal + r then .timelyNotice
        else .deemedConforming
      | _, _ => .undetermined
    if evalReasonable == .deemedConforming then
      .determined .deemedConforming
    else
      match qualityGuaranteeEnd with
      | some qg =>
        .determined (if noticeDay.le qg then evalReasonable else .deemedConforming)
      | none =>
        match cal.computePeriodEnd deliveryDay (.years 2) .excludeStartDay policy with
        | .unknown reason => .unknown reason
        | .determined twoYearEnd =>
          .determined (if noticeDay.le twoYearEnd then evalReasonable else .deemedConforming)

/-- Independent-branch priority (Art. 621(2)): when dates are valid, the seller is not in bad
faith, notice is not before delivery or discovery, and the externally determined reasonable
period has already expired (`disc + r < notice`), `.determined .deemedConforming` holds
immediately regardless of whether the 2-year outer limit has holiday-calendar coverage. -/
theorem sale_inspection_reasonable_expired_independent_of_two_year_calendar
    (cal : StatutoryHolidayCalendar) (deliveryDay noticeDay disc : Ymd)
    (qualityGuaranteeEnd : Option Ymd) (policy : HolidayPolicy) (r : Nat)
    (hd : deliveryDay.valid = true) (hn : noticeDay.valid = true)
    (hqg : optionYmdValid qualityGuaranteeEnd = true) (hdisc : disc.valid = true)
    (hnd : noticeDay.lt deliveryDay = false) (hndisc : noticeDay.lt disc = false)
    (hexp : disc.toOrdinal + r < noticeDay.toOrdinal) :
    evaluateSaleInspectionOuterLimitExact cal deliveryDay noticeDay qualityGuaranteeEnd false
      policy (some disc) (some r) = .determined .deemedConforming := by
  have hnotle : ¬ (noticeDay.toOrdinal ≤ disc.toOrdinal + r) := Nat.not_le.mpr hexp
  unfold evaluateSaleInspectionOuterLimitExact
  rw [hqg]
  simp [optionYmdValid, hd, hn, hdisc, hnd, hndisc, hnotle]

/-- Universal fail-closed guarantee aligned with `#2381`: when the seller is not in bad faith
and either `discoveryDay` or `reasonableNoticeDays` is omitted, staying within the 2-year
or quality-guarantee outer limit can never produce `.determined .timelyNotice`. -/
theorem sale_inspection_missing_reasonable_never_timely
    (cal : StatutoryHolidayCalendar) (deliveryDay noticeDay : Ymd)
    (qualityGuaranteeEnd : Option Ymd) (policy : HolidayPolicy)
    (discoveryDay : Option Ymd) (reasonableNoticeDays : Option Nat)
    (hmiss : discoveryDay = none ∨ reasonableNoticeDays = none) :
    evaluateSaleInspectionOuterLimitExact cal deliveryDay noticeDay qualityGuaranteeEnd false
      policy discoveryDay reasonableNoticeDays ≠ .determined .timelyNotice := by
  unfold evaluateSaleInspectionOuterLimitExact
  rcases hmiss with rfl | rfl
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · have hne : (InspectionNoticeResult.undetermined == .deemedConforming) = false := by decide
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases qualityGuaranteeEnd with
          | some qg =>
            dsimp only
            split <;> simp
          | none =>
            cases cal.computePeriodEnd deliveryDay (.years 2) .excludeStartDay policy with
            | unknown _ => simp
            | determined _ =>
              dsimp only
              split <;> simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · cases discoveryDay <;>
          (have hne : (InspectionNoticeResult.undetermined == .deemedConforming) = false := by decide
           simp only [hne, Bool.false_eq_true, ↓reduceIte]
           cases qualityGuaranteeEnd with
           | some qg =>
             dsimp only
             split <;> simp
           | none =>
             cases cal.computePeriodEnd deliveryDay (.years 2) .excludeStartDay policy with
             | unknown _ => simp
             | determined _ =>
               dsimp only
               split <;> simp)

/-- Concrete witnesses reproducing the `#2381` reasonable-period boundary (`2024-01-01` delivery,
day 10 discovery, day 100 notice) and the leap-year 2-year outer limit (`2023-03-11` → `2025-03-11`,
731 days vs legacy 730 days). -/
theorem sale_inspection_art621_exact_boundaries :
    let emptyCal := StatutoryHolidayCalendar.empty "no-rollover-only"
    -- #2381 review scenario: within 2-year outer limit, missing reasonable period stays undetermined
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2024, 1, 1⟩ ⟨2024, 4, 10⟩ none false .noRollover
      (some ⟨2024, 1, 11⟩) none = .determined .undetermined ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2024, 1, 1⟩ ⟨2024, 4, 10⟩ none false .noRollover
      (some ⟨2024, 1, 11⟩) (some 30) = .determined .deemedConforming ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2024, 1, 1⟩ ⟨2024, 4, 10⟩ none false .noRollover
      (some ⟨2024, 1, 11⟩) (some 90) = .determined .timelyNotice ∧
    -- Leap-year 2-year outer limit: day 731 (2025-03-11) is within exact 2 years, day 732 exceeds it
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ none false .noRollover
      (some ⟨2025, 3, 1⟩) (some 30) = .determined .timelyNotice ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ none false .noRollover
      none none = .determined .undetermined ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 12⟩ none false .noRollover
      none none = .determined .deemedConforming := by
  decide

@[legal_source] def civilCodeArt621p2Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 621, "2"⟩
  quotation := "当事人没有约定检验期限的，买受人应当在发现或者应当发现标的物的数量或者质量不符合约定的合理期限内通知出卖人。买受人在合理期限内未通知或者自收到标的物之日起二年内未通知出卖人的，视为标的物的数量或者质量符合约定；但是，对标的物有质量保证期的，适用质量保证期，不适用该二年的规定。"

@[legal_source] def civilCodeArt621p3Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 621, "3"⟩
  quotation := "出卖人知道或者应当知道提供的标的物不符合约定的，买受人不受前两款规定的通知时间的限制。"

@[legal_model] def saleInspectionLimitExactModel :
    LegalModel (StatutoryHolidayCalendar → Ymd → Ymd → Option Ymd → Bool → HolidayPolicy → Option Ymd → Option Nat → TimeOutcome InspectionNoticeResult) :=
  ⟨{ source := civilCodeArt621p2Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt621p3Source, .relatedProvision, "第 621 条第 3 款规定出卖人知道或者应当知道不符合约定时买受人不受通知时间限制。"⟩]
     conclusion := "买卖合同无约定检验期限时，须同时满足自发现或者应当发现之日起的合理期限与自收到标的物之日起二个公历年（有质量保证期的适用质量保证期）的外部上限；超过外部上限可直接认定视为符合约定，未超过外部上限但发现日或合理期限缺失时返回未定，出卖人知道或者应当知道不符合约定的不受通知时间限制。"
     scopeNote := "核算第 621 条第 2 款精确公历二年外限与质量保证期优先，并与 SaleInspectionPeriod 保持一致：合理期限由外部认定并传入，未超外限时缺少发现日或合理期限一律返回未定而非及时。"
     externalFacts := ["法定节假日日历表、收到标的物日、通知日、质量保证期届满日、出卖人是否明知或应知、发现或应发现之日以及外部认定的合理期限日数。"] },
    @evaluateSaleInspectionOuterLimitExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
