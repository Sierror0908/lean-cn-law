import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.StatutoryHolidayCalendarBridge
import CnLaw.Semantics.Procedural.Arbitration.AwardSetAsideExactPeriod
import CnLaw.Semantics.CivilCommercial.Contracts.SuretyshipContractExactPeriod
import CnLaw.Semantics.CivilCommercial.Property.CoOwnershipPreemptionExactPeriod
import CnLaw.Semantics.CivilCommercial.Property.LostPropertyAcquisitionExactPeriod
import CnLaw.Semantics.CivilCommercial.Property.SecurityLiquidationAndLimitsExactPeriod
import CnLaw.Semantics.CivilCommercial.Property.UsufructHabitationPossessionExactPeriod
import CnLaw.Semantics.CivilCommercial.Contracts.TerminationExactPeriod
import CnLaw.Semantics.CivilCommercial.Contracts.SaleInspectionPeriodExactPeriod
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.DuressRevocableWindowExactPeriod
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSpecialStartExactPeriod
import CnLaw.Semantics.CivilCommercial.Family.ConcealedIllnessMarriageExactPeriod
import CnLaw.Semantics.CivilCommercial.Family.DivorceLitigationExactPeriod

/-!
# CnLaw.Examples.ExactPeriodRetrospectiveBridge

Joint cross-department regression witness aggregating all 12 topic-level exact-calendar
adapters (`#2260`). The new shared `CnLaw.Semantics.Shared.GregorianPeriodBounds` module
introduced by this bridge depends only on `CnLaw.Kernel.*`, and each statutory adapter lives
next to its own department topic module so this bridge adds zero reverse department
dependencies under `Shared/` (pre-existing legacy bridges under `Shared/` are tracked
separately in `#2252`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw.TimePeriod
open CnLaw.Semantics.StatutoryHolidayCalendarBridge
open CnLaw.Semantics.ArbitrationAwardSetAside
open CnLaw.Semantics.LostPropertyAcquisition
open CnLaw.Semantics.UsufructHabitationPossession
open CnLaw.Semantics.DivorceLitigation

/-- Concrete witnesses proving exact Gregorian + `StatutoryHolidayCalendar` divergence from
legacy hardcoded `60`/`90`/`180`/`365`/`730`/`1095`-day approximations across all 12 modules. -/
theorem retrospective_twelve_modules_divergence_witnesses :
    let cal := OfficialReplay.replayCalendar2024To2025
    let emptyCal := StatutoryHolidayCalendar.empty "no-rollover-only"
    -- 1. Arbitration Law (2025) Arts. 72–73 (2m = 59d/62d, 3m + National Day rollover)
    ((⟨2023, 3, 1⟩ : Ymd).toOrdinal - (⟨2023, 1, 1⟩ : Ymd).toOrdinal = 59) ∧
    ((⟨2024, 9, 1⟩ : Ymd).toOrdinal - (⟨2024, 7, 1⟩ : Ymd).toOrdinal = 62) ∧
    (match setAsideWindowExactInput cal (some ⟨2024, 7, 1⟩) (some ⟨2024, 10, 8⟩) 3 .rolloverToNextWorkday with
      | .determined inp => inp.windowDays == 92 && inp.holidayExtensionDays == 7 &&
          evalSetAsideWindow inp == some .timely
      | .unknown _ => false) = true ∧
    (match adjudicationPeriodExactInput emptyCal (some ⟨2023, 1, 1⟩) (some ⟨2023, 3, 2⟩) .noRollover with
      | .determined inp => inp.adjudicationDays == 59 &&
          evalAdjudicationPeriod inp == some .overdueAdjudicationPeriod
      | .unknown _ => false) = true ∧
    -- 2. Civil Code Art. 692(2) Suretyship & Property Interp Art. 11(4) Preemption (184d vs 180d)
    effectiveGuaranteePeriodEndExact emptyCal (some ⟨2024, 3, 11⟩) .noneOrUnclear .noRollover =
      .determined (some ⟨2024, 9, 11⟩) ∧
    preemptionFallbackSixMonthEndExact emptyCal ⟨2024, 3, 11⟩ .noRollover =
      .determined ⟨2024, 9, 11⟩ ∧
    -- 3. LostPropertyAcquisition Art. 312 (731d vs 730d) & Art. 318 (366d vs 365d)
    lostPropertyRecoveryTimelyExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2025, 3, 11⟩) .noRollover =
      .determined (some true) ∧
    evaluatePublicNoticeEscheatExact emptyCal ⟨2023, 3, 11⟩ ⟨2024, 3, 11⟩ false .noRollover =
      .determined .ownerCanStillClaim ∧
    evaluatePublicNoticeEscheat (some (⟨2023, 3, 11⟩ : Ymd).toOrdinal) (⟨2024, 3, 11⟩ : Ymd).toOrdinal false =
      .escheatedToState ∧
    -- 4. SecurityLiquidationAndLimits Art. 423(2) (731d vs 730d)
    isMaxMortgageCrystallizedByTwoYearRequestExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 10⟩ ⟨2025, 3, 10⟩ .noRollover =
      .determined false ∧
    isMaxMortgageCrystallizedByTwoYearRequestExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ ⟨2025, 3, 11⟩ .noRollover =
      .determined true ∧
    -- 5. UsufructHabitationPossession Art. 462(2) (366d vs 365d)
    isPossessionRecoveryAliveExact emptyCal ⟨2023, 3, 11⟩ (some ⟨2024, 3, 11⟩) 500 .noRollover =
      .determined true ∧
    isPossessionRecoveryAlive (⟨2023, 3, 11⟩ : Ymd).toOrdinal (some (⟨2024, 3, 11⟩ : Ymd).toOrdinal) 0 = false ∧
    -- 6. ContractTermination Art. 564(2) (366d vs 365d) & SaleInspectionPeriod Art. 621(2) (731d vs 730d, aligned with #2381)
    evaluateTerminationRightPeriodExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2024, 3, 11⟩) none .noRollover =
      .determined .alive ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ none false .noRollover
      (some ⟨2025, 3, 1⟩) (some 30) = .determined .timelyNotice ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ none false .noRollover
      none none = .determined .undetermined ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2025, 3, 12⟩ none false .noRollover
      none none = .determined .deemedConforming ∧
    -- 7. DuressRevocableWindow Art. 152 (366d vs 365d) & PrescriptionSpecialStart Arts. 190-191 (1096d vs 1095d)
    evaluateDuressRevocationExact emptyCal ⟨2022, 1, 1⟩ (some ⟨2023, 3, 11⟩) ⟨2024, 3, 11⟩ .noRollover =
      .determined .timely ∧
    specialPeriodDeadlineExact emptyCal (some ⟨2023, 3, 11⟩) .noRollover =
      .determined (some ⟨2026, 3, 11⟩) ∧
    ((⟨2026, 3, 11⟩ : Ymd).toOrdinal - (⟨2023, 3, 11⟩ : Ymd).toOrdinal = 1096) ∧
    -- 8. ConcealedIllnessMarriage Art. 1053(2) (366d vs 365d) & DivorceLitigation Arts. 1079/1082
    evaluateConcealedIllnessAnnulmentExact emptyCal true true (some ⟨2023, 3, 11⟩) (some ⟨2024, 3, 11⟩) .noRollover =
      .determined .validAnnulmentRequest ∧
    hasFullTwoYearSeparationExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2025, 3, 10⟩) .noRollover =
      .determined false ∧
    hasFullTwoYearSeparationExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2025, 3, 11⟩) .noRollover =
      .determined true ∧
    isHusbandDivorceFilingBarredExact emptyCal false false false none (some ⟨2024, 3, 11⟩) (some ⟨2024, 9, 11⟩) .noRollover =
      .determined true ∧
    isHusbandDivorceFilingBarred
      ⟨false, false, false, none, some (⟨2024, 3, 11⟩ : Ymd).toOrdinal, some (⟨2024, 9, 11⟩ : Ymd).toOrdinal⟩ = false ∧
    -- 9. Fail-closed invalid-date, zero-period & Art. 564(2) demand-only checks
    setAsideWindowExactInput emptyCal (some ⟨2024, 2, 30⟩) none 3 .noRollover = .unknown .invalidDate ∧
    setAsideWindowExactInput emptyCal none none 0 .noRollover = .unknown .nonPositivePeriod ∧
    effectiveGuaranteePeriodEndExact emptyCal none (.agreedEndDay ⟨2024, 2, 30⟩) .noRollover = .unknown .invalidDate ∧
    lostPropertyRecoveryTimelyExact emptyCal (some ⟨2024, 2, 30⟩) none .noRollover = .unknown .invalidDate ∧
    evaluateTerminationRightPeriodExact emptyCal (some ⟨2023, 3, 11⟩) (some ⟨2023, 6, 1⟩) (some ⟨2024, 2, 30⟩) .noRollover =
      .unknown .invalidDate ∧
    evaluateTerminationRightPeriodExact emptyCal none none none .noRollover = .determined .unexercised ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 5, 1⟩) (some ⟨2024, 4, 30⟩) .noRollover =
      .determined .extinguished ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩) .noRollover =
      .determined .undeterminedNoStart ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩)
        .noRollover (some ⟨2024, 4, 10⟩) = .determined .undeterminedNoStart ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩)
        .noRollover (some ⟨2024, 4, 1⟩) = .determined .alive ∧
    evaluateTerminationRightPeriodExact emptyCal none (some ⟨2024, 4, 1⟩) (some ⟨2024, 4, 30⟩)
        .noRollover (some ⟨2024, 5, 1⟩) = .unknown .chronologyViolation ∧
    evaluateTerminationRightPeriodExact emptyCal none none none .noRollover (some ⟨2024, 2, 30⟩) =
      .unknown .invalidDate ∧
    evaluateDuressRevocationExact emptyCal ⟨2024, 3, 1⟩ (some ⟨2024, 3, 3⟩) ⟨2024, 2, 29⟩ .noRollover =
      .unknown .chronologyViolation ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2023, 3, 11⟩ (some ⟨2024, 2, 30⟩) true .noRollover =
      .unknown .invalidDate ∧
    evaluateSaleInspectionOuterLimitExact emptyCal ⟨2023, 3, 11⟩ ⟨2023, 3, 11⟩ none true .noRollover
      (some ⟨2024, 2, 30⟩) none = .unknown .invalidDate ∧
    evaluateDuressRevocationExact emptyCal ⟨2020, 1, 1⟩ (some ⟨2024, 2, 30⟩) ⟨2026, 1, 1⟩ .noRollover =
      .unknown .invalidDate ∧
    isHusbandDivorceFilingBarredExact emptyCal true false false (some ⟨2024, 2, 30⟩) none none .noRollover =
      .unknown .invalidDate := by
  decide

/-- Concrete witnesses reproducing the `#2331` review scenarios on `OfficialReplay.replayCalendar2024To2025`:
- Art. 564(2): an independently expired demand window stays `.determined .extinguished` even
  when `knownGroundDay` (`2025-03-03`) has no 2026 holiday data; when still within the demand
  window (`2025-05-20 ≤ 2025-05-30`), uncovered 2026 data preserves `.unknown .missingHolidayData`.
- Art. 152(1)(2)/(2): an independently expired 1-year duress window (`2023-03-11` → `2024-03-11`,
  claim `2024-03-12`) stays `.determined .extinguished` even when the 5-year outer ceiling from
  `2021-03-11` (`2026-03-11`) has no 2026 holiday data; on `2024-03-11` (still within the 1-year
  window), uncovered 2026 data preserves `.unknown .missingHolidayData`.
- Art. 621(2): an independently expired reasonable notice period (`2024-03-01` + 10d, notice
  `2024-03-12`) stays `.determined .deemedConforming` even when the 2-year outer ceiling
  (`2026-03-01`) has no 2026 holiday data; on `2024-03-11` (still within the reasonable period),
  uncovered 2026 data preserves `.unknown .missingHolidayData`.
- Art. 1082: an independently confirmed 6-month post-termination bar (`2024-01-04` → `2024-04-01`)
  stays `.determined true` even when an earlier `childbirthDay` (`2020-01-04`) has no 2021 holiday
  data; once past the 6-month window (`2024-08-01`), uncovered 2021 data preserves
  `.unknown .missingHolidayData`. -/
theorem independent_branch_shortcircuit_witnesses :
    let cal := OfficialReplay.replayCalendar2024To2025
    evaluateTerminationRightPeriodExact cal none (some ⟨2025, 6, 10⟩) (some ⟨2025, 5, 30⟩)
        .rolloverToNextWorkday (some ⟨2025, 4, 1⟩) = .determined .extinguished ∧
    evaluateTerminationRightPeriodExact cal (some ⟨2025, 3, 3⟩) (some ⟨2025, 6, 10⟩) (some ⟨2025, 5, 30⟩)
        .rolloverToNextWorkday (some ⟨2025, 4, 1⟩) = .determined .extinguished ∧
    evaluateTerminationRightPeriodExact cal (some ⟨2025, 3, 3⟩) (some ⟨2025, 5, 20⟩) (some ⟨2025, 5, 30⟩)
        .rolloverToNextWorkday (some ⟨2025, 4, 1⟩) = .unknown .missingHolidayData ∧
    evaluateDuressRevocationExact cal ⟨2021, 3, 11⟩ (some ⟨2023, 3, 11⟩) ⟨2024, 3, 12⟩
        .rolloverToNextWorkday = .determined .extinguished ∧
    evaluateDuressRevocationExact cal ⟨2021, 3, 11⟩ (some ⟨2023, 3, 11⟩) ⟨2024, 3, 11⟩
        .rolloverToNextWorkday = .unknown .missingHolidayData ∧
    evaluateSaleInspectionOuterLimitExact cal ⟨2024, 3, 1⟩ ⟨2024, 3, 12⟩ none false
        .rolloverToNextWorkday (some ⟨2024, 3, 1⟩) (some 10) = .determined .deemedConforming ∧
    evaluateSaleInspectionOuterLimitExact cal ⟨2024, 3, 1⟩ ⟨2024, 3, 11⟩ none false
        .rolloverToNextWorkday (some ⟨2024, 3, 1⟩) (some 10) = .unknown .missingHolidayData ∧
    isHusbandDivorceFilingBarredExact cal false false false none (some ⟨2024, 1, 4⟩) (some ⟨2024, 4, 1⟩)
        .rolloverToNextWorkday = .determined true ∧
    isHusbandDivorceFilingBarredExact cal false false false (some ⟨2020, 1, 4⟩) (some ⟨2024, 1, 4⟩) (some ⟨2024, 4, 1⟩)
        .rolloverToNextWorkday = .determined true ∧
    isHusbandDivorceFilingBarredExact cal false false false (some ⟨2020, 1, 4⟩) (some ⟨2024, 1, 4⟩) (some ⟨2024, 8, 1⟩)
        .rolloverToNextWorkday = .unknown .missingHolidayData := by
  decide

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
