import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSpecialStart

/-!
# CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSpecialStartExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapter for Civil Code Arts. 188(1),
190, and 191 special-start 3-year limitation deadline (`PrescriptionSpecialStart.lean`,
tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.PrescriptionSpecialStart

/-- Exact Gregorian 3-year limitation deadline for Civil Code Arts. 190 (end of statutory
representation) and 191 (minor victim's 18th birthday) with `StatutoryHolidayCalendar`. -/
@[legal_model] def specialPeriodDeadlineExact
    (cal : StatutoryHolidayCalendar) (startDay : Option Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) :
    TimeOutcome (Option Ymd) :=
  match startDay with
  | none => .determined none
  | some s =>
    match cal.computePeriodEnd s (.years 3) .excludeStartDay policy with
    | .unknown reason => .unknown reason
    | .determined endDay => .determined (some endDay)

/-- The distinct Art. 190 and 191 anchors can each initiate the Art. 188(1)
three-year period. The leap day makes this raw deadline one day later than
the 1,095-day approximation. A missing anchor stays undetermined. -/
theorem art190_191_exact_three_year_boundary :
    let cal := StatutoryHolidayCalendar.empty "no-rollover-only"
    let start := (⟨2023, 3, 11⟩ : Ymd).toOrdinal
    let expiry := fun (anchor : Option Nat) =>
      specialPeriodDeadlineExact cal (anchor.bind Ymd.ofOrdinal?) .noRollover
    expiry (representationStart start (some start)) = .determined (some ⟨2026, 3, 11⟩) ∧
    expiry (minorAssaultStart (start - 1) start) = .determined (some ⟨2026, 3, 11⟩) ∧
    expiry (representationStart start none) = .determined none ∧
    expiry (minorAssaultStart start start) = .determined none ∧
    (⟨2026, 3, 11⟩ : Ymd).toOrdinal = specialPeriodDeadline start + 1 := by
  have hv : (⟨2023, 3, 11⟩ : Ymd).valid = true := by decide
  have hs : (⟨2023, 3, 11⟩ : Ymd).toOrdinal - 1 < (⟨2023, 3, 11⟩ : Ymd).toOrdinal := by decide
  simp only [representationStart, minorAssaultStart, Nat.le_refl, Nat.lt_irrefl, hs,
    ↓reduceIte, Option.bind_some, Option.bind_none, ofOrdinal?_toOrdinal_eq_some hv]
  decide

@[legal_source] def civilCodeArt188p1Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 188, "1"⟩
  quotation := "向人民法院请求保护民事权利的诉讼时效期间为三年。法律另有规定的，依照其规定。"

@[legal_source] def civilCodeArt190Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 190, "1"⟩
  quotation := "无民事行为能力人或者限制民事行为能力人对其法定代理人的请求权的诉讼时效期间，自该法定代理终止之日起计算。"

@[legal_source] def civilCodeArt191Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 191, "1"⟩
  quotation := "未成年人遭受性侵害的损害赔偿请求权的诉讼时效期间，自受害人年满十八周岁之日起计算。"

@[legal_model] def specialPrescriptionDeadlineExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → HolidayPolicy → TimeOutcome (Option Ymd)) :=
  ⟨{ source := civilCodeArt190Source, methods := [.literal, .systematic]
     supporting := [⟨civilCodeArt188p1Source, .relatedProvision, "第 188 条第 1 款规定三年普通诉讼时效，法律另有规定的除外。"⟩,
                    ⟨civilCodeArt191Source, .relatedProvision, "第 191 条规定未成年人受性侵害损害赔偿请求权自受害人年满十八周岁之日起算。"⟩]
     conclusion := "第 190、191 条特殊起算点后的三年普通诉讼时效按公历三年（1095 或 1096 日）与节假日顺延核算。"
     scopeNote := "仅核算公历三年届满日，不含二十年最长保护期及中止中断事件序列。"
     externalFacts := ["法定节假日日历表、法定代理终止日或受害人年满十八周岁之日。"] },
    @specialPeriodDeadlineExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
