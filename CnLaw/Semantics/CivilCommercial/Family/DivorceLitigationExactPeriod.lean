import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.GregorianPeriodBounds
import CnLaw.Semantics.CivilCommercial.Family.DivorceLitigation

/-!
# CnLaw.Semantics.CivilCommercial.Family.DivorceLitigationExactPeriod

Topic-level exact Gregorian + `StatutoryHolidayCalendar` adapters for Civil Code Arts. 1079
and 1082 divorce litigation periods (`DivorceLitigation.lean`, tracking `#2260`).
-/

namespace CnLaw.Semantics.ExactPeriodRetrospectiveBridge

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.DivorceLitigation

/-- Exact Gregorian 2-year separation check under Civil Code Art. 1079(3)(4). -/
@[legal_model] def hasFullTwoYearSeparationExact
    (cal : StatutoryHolidayCalendar) (sepStart evalDay : Option Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !optionYmdValid sepStart || !optionYmdValid evalDay then .unknown .invalidDate
  else
    match sepStart, evalDay with
    | some s, some e =>
      match cal.computePeriodEnd s (.years 2) .excludeStartDay policy with
      | .unknown reason => .unknown reason
      | .determined twoYearEnd => .determined (twoYearEnd.le e)
    | _, _ => .determined false

/-- Exact Gregorian 1-year post-denial separation check under Civil Code Art. 1079(5). -/
@[legal_model] def hasFullOneYearPostDenialSeparationExact
    (cal : StatutoryHolidayCalendar) (sepStart evalDay : Option Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !optionYmdValid sepStart || !optionYmdValid evalDay then .unknown .invalidDate
  else
    match sepStart, evalDay with
    | some s, some e =>
      match cal.computePeriodEnd s (.years 1) .excludeStartDay policy with
      | .unknown reason => .unknown reason
      | .determined oneYearEnd => .determined (oneYearEnd.le e)
    | _, _ => .determined false

/-- Exact Gregorian husband divorce-filing bar under Civil Code Art. 1082:
1 calendar year after childbirth or 6 calendar months after pregnancy termination
(subject to wife-initiated and court-necessity exceptions). -/
@[legal_model] def isHusbandDivorceFilingBarredExact
    (cal : StatutoryHolidayCalendar)
    (filedByWife courtDeemsNecessary wifeIsPregnant : Bool)
    (childbirthDay pregnancyTerminationDay filingDay : Option Ymd)
    (policy : HolidayPolicy := .noRollover) : TimeOutcome Bool :=
  if !optionYmdValid childbirthDay || !optionYmdValid pregnancyTerminationDay || !optionYmdValid filingDay then
    .unknown .invalidDate
  else if filedByWife || courtDeemsNecessary then .determined false
  else if wifeIsPregnant then .determined true
  else
    match filingDay with
    | none => .determined false
    | some f =>
      let checkBirth : TimeOutcome Bool :=
        match childbirthDay with
        | none => .determined false
        | some b =>
          match cal.computePeriodEnd b (.years 1) .excludeStartDay policy with
          | .unknown reason => .unknown reason
          | .determined endDay => .determined (b.le f && f.le endDay)
      let checkTerm : TimeOutcome Bool :=
        match pregnancyTerminationDay with
        | none => .determined false
        | some t =>
          match cal.computePeriodEnd t (.months 6) .excludeStartDay policy with
          | .unknown reason => .unknown reason
          | .determined endDay => .determined (t.le f && f.le endDay)
      match checkBirth, checkTerm with
      | .determined true, _ => .determined true
      | _, .determined true => .determined true
      | .unknown r, _ => .unknown r
      | _, .unknown r => .unknown r
      | .determined false, .determined false => .determined false

/-- Independent-branch priority for Civil Code Art. 1082 (pregnancy termination): when the
6-month post-termination bar is independently established as `.determined true`, missing
holiday data for an earlier `childbirthDay` cannot downgrade the result to `.unknown`. -/
theorem art1082_confirmed_term_bar_dominates_unknown_birth
    {cal : StatutoryHolidayCalendar} {t f endDay : Ymd} {birthDay : Option Ymd}
    {policy : HolidayPolicy}
    (hb : optionYmdValid birthDay = true) (ht : t.valid = true) (hf : f.valid = true)
    (h : cal.computePeriodEnd t (.months 6) .excludeStartDay policy = .determined endDay)
    (htf : t.toOrdinal ≤ f.toOrdinal) (hfe : f.toOrdinal ≤ endDay.toOrdinal) :
    isHusbandDivorceFilingBarredExact cal false false false birthDay (some t) (some f) policy =
      .determined true := by
  have hendV : endDay.valid = true := computePeriodEnd_valid h
  have hle1 : t.le f = true := (ymd_le_iff_toOrdinal_le ht hf).mpr htf
  have hle2 : f.le endDay = true := (ymd_le_iff_toOrdinal_le hf hendV).mpr hfe
  unfold isHusbandDivorceFilingBarredExact
  rw [hb]
  simp only [optionYmdValid, ht, hf, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, h, hle1, hle2, Bool.and_self]
  cases birthDay with
  | none => rfl
  | some b =>
    dsimp only
    cases cal.computePeriodEnd b (.years 1) .excludeStartDay policy with
    | unknown _ => rfl
    | determined endB =>
      dsimp only
      cases (b.le f && f.le endB) <;> rfl

/-- Independent-branch priority for Civil Code Art. 1082 (childbirth): when the 1-year
post-childbirth bar is independently established as `.determined true`, missing holiday
data for `pregnancyTerminationDay` cannot downgrade the result to `.unknown`. -/
theorem art1082_confirmed_birth_bar_dominates_unknown_term
    {cal : StatutoryHolidayCalendar} {b f endDay : Ymd} {termDay : Option Ymd}
    {policy : HolidayPolicy}
    (hb : b.valid = true) (ht : optionYmdValid termDay = true) (hf : f.valid = true)
    (h : cal.computePeriodEnd b (.years 1) .excludeStartDay policy = .determined endDay)
    (hbf : b.toOrdinal ≤ f.toOrdinal) (hfe : f.toOrdinal ≤ endDay.toOrdinal) :
    isHusbandDivorceFilingBarredExact cal false false false (some b) termDay (some f) policy =
      .determined true := by
  have hendV : endDay.valid = true := computePeriodEnd_valid h
  have hle1 : b.le f = true := (ymd_le_iff_toOrdinal_le hb hf).mpr hbf
  have hle2 : f.le endDay = true := (ymd_le_iff_toOrdinal_le hf hendV).mpr hfe
  unfold isHusbandDivorceFilingBarredExact
  rw [ht]
  simp only [optionYmdValid, hb, hf, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, h, hle1, hle2, Bool.and_self]

/-- Fail-closed preservation for Civil Code Art. 1082: when the pregnancy-termination branch
evaluates to `.determined false` and the childbirth branch is `.unknown reason`, the combined
bar status remains `.unknown reason`. -/
theorem art1082_false_term_and_unknown_birth_remains_unknown
    {cal : StatutoryHolidayCalendar} {b t f termEnd : Ymd} {policy : HolidayPolicy}
    {reason : TimeUnknownReason}
    (hb : b.valid = true) (ht : t.valid = true) (hf : f.valid = true)
    (hbunk : cal.computePeriodEnd b (.years 1) .excludeStartDay policy = .unknown reason)
    (htdet : cal.computePeriodEnd t (.months 6) .excludeStartDay policy = .determined termEnd)
    (hout : termEnd.toOrdinal < f.toOrdinal) :
    isHusbandDivorceFilingBarredExact cal false false false (some b) (some t) (some f) policy =
      .unknown reason := by
  have hendV : termEnd.valid = true := computePeriodEnd_valid htdet
  have hnotle : f.le termEnd = false := by
    cases h : f.le termEnd
    · rfl
    · have := (ymd_le_iff_toOrdinal_le hf hendV).mp h; omega
  unfold isHusbandDivorceFilingBarredExact
  simp only [optionYmdValid, hb, ht, hf, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hbunk, htdet, hnotle, Bool.and_false]

/-- Universal divergence theorem for Civil Code Art. 1082: for EVERY valid pregnancy-termination
date `t` and EVERY `StatutoryHolidayCalendar`, when the exact 6-month period resolves to `endDay`,
`endDay` strictly exceeds the legacy `t + 180` approximation and `isHusbandDivorceFilingBarredExact`
still bars a husband filing on `endDay`. -/
theorem art1082_six_months_bar_strictly_exceeds_180
    {cal : StatutoryHolidayCalendar} {t endDay : Ymd} {policy : HolidayPolicy}
    (ht : t.valid = true)
    (h : cal.computePeriodEnd t (.months 6) .excludeStartDay policy = .determined endDay) :
    t.toOrdinal + 180 < endDay.toOrdinal ∧
    isHusbandDivorceFilingBarredExact cal false false false none (some t) (some endDay) policy =
      .determined true := by
  have hgt := (StatutoryHolidayCalendar.six_months_strictly_exceeds_180_days h).1
  have hendV : endDay.valid = true := computePeriodEnd_valid h
  have hlt : t.lt endDay = true := (toOrdinal_lt_iff ht hendV).mp (by omega)
  refine ⟨hgt, ?_⟩
  unfold isHusbandDivorceFilingBarredExact
  simp only [optionYmdValid, ht, hendV, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, h, Ymd.le, hlt, Bool.or_true, beq_self_eq_true, Bool.true_or, Bool.and_self]

/-- Universal value-binding specification for Civil Code Art. 1079(3)(4): for valid separation
start `s` and evaluation date `e`, when exact 2 calendar years resolves to `twoYearEnd`,
full 2-year separation holds if and only if `twoYearEnd ≤ e`. -/
theorem art1079_two_year_exact_spec
    {cal : StatutoryHolidayCalendar} {s e twoYearEnd : Ymd} {policy : HolidayPolicy}
    (hs : s.valid = true) (he : e.valid = true)
    (h : cal.computePeriodEnd s (.years 2) .excludeStartDay policy = .determined twoYearEnd) :
    hasFullTwoYearSeparationExact cal (some s) (some e) policy = .determined (twoYearEnd.le e) ∧
    (hasFullTwoYearSeparationExact cal (some s) (some e) policy = .determined true ↔
      twoYearEnd.toOrdinal ≤ e.toOrdinal) := by
  have htv : twoYearEnd.valid = true := computePeriodEnd_valid h
  have heq : hasFullTwoYearSeparationExact cal (some s) (some e) policy =
      .determined (twoYearEnd.le e) := by
    unfold hasFullTwoYearSeparationExact
    simp [optionYmdValid, hs, he, h]
  refine ⟨heq, ?_⟩
  rw [heq]
  simp [ymd_le_iff_toOrdinal_le htv he]

/-- Universal value-binding specification for Civil Code Art. 1079(5): for valid post-denial
separation start `s` and evaluation date `e`, when exact 1 calendar year resolves to
`oneYearEnd`, full 1-year separation holds if and only if `oneYearEnd ≤ e`. -/
theorem art1079_one_year_exact_spec
    {cal : StatutoryHolidayCalendar} {s e oneYearEnd : Ymd} {policy : HolidayPolicy}
    (hs : s.valid = true) (he : e.valid = true)
    (h : cal.computePeriodEnd s (.years 1) .excludeStartDay policy = .determined oneYearEnd) :
    hasFullOneYearPostDenialSeparationExact cal (some s) (some e) policy = .determined (oneYearEnd.le e) ∧
    (hasFullOneYearPostDenialSeparationExact cal (some s) (some e) policy = .determined true ↔
      oneYearEnd.toOrdinal ≤ e.toOrdinal) := by
  have hov : oneYearEnd.valid = true := computePeriodEnd_valid h
  have heq : hasFullOneYearPostDenialSeparationExact cal (some s) (some e) policy =
      .determined (oneYearEnd.le e) := by
    unfold hasFullOneYearPostDenialSeparationExact
    simp [optionYmdValid, hs, he, h]
  refine ⟨heq, ?_⟩
  rw [heq]
  simp [ymd_le_iff_toOrdinal_le hov he]

@[legal_source] def civilCodeArt1079p3Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1079, "3"⟩
  quotation := "有下列情形之一，调解无效的，应当准予离婚：（一）重婚或者与他人同居；（二）实施家庭暴力或者虐待、遗弃家庭成员；（三）有赌博、吸毒等恶习屡教不改；（四）因感情不和分居满二年；（五）其他导致夫妻感情破裂的情形。"

@[legal_source] def civilCodeArt1079p5Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1079, "5"⟩
  quotation := "经人民法院判决不准离婚后，双方又分居满一年，一方再次提起离婚诉讼的，应当准予离婚。"

@[legal_source] def civilCodeArt1082Source : SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 1082, "1"⟩
  quotation := "女方在怀孕期间、分娩后一年内或者终止妊娠后六个月内，男方不得提出离婚；但是，女方提出离婚或者人民法院认为确有必要受理男方离婚请求的除外。"

@[legal_model] def art1079TwoYearSeparationExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt1079p3Source, methods := [.literal]
     conclusion := "第 1079 条第 3 款第（四）项因感情不和分居满二年按公历二年（730 或 731 日）核算。"
     scopeNote := "仅核算因感情不和分居满二年的公历门槛，不含调解无效与感情破裂综合认定。"
     externalFacts := ["法定节假日日历表、分居起算日与核查日。"] },
    @hasFullTwoYearSeparationExact⟩

@[legal_model] def art1079OneYearSeparationExactModel :
    LegalModel (StatutoryHolidayCalendar → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt1079p5Source, methods := [.literal]
     conclusion := "第 1079 条第 5 款经法院判决不准离婚后双方又分居满一年按公历一年（365 或 366 日）核算。"
     scopeNote := "仅核算判决不准离婚后分居满一年的公历门槛，不含前诉判决生效及再次起诉事实认定。"
     externalFacts := ["法定节假日日历表、判决不准离婚后的分居起算日与再次起诉核查日。"] },
    @hasFullOneYearPostDenialSeparationExact⟩

@[legal_model] def art1082HusbandBarExactModel :
    LegalModel (StatutoryHolidayCalendar → Bool → Bool → Bool → Option Ymd → Option Ymd → Option Ymd → HolidayPolicy → TimeOutcome Bool) :=
  ⟨{ source := civilCodeArt1082Source, methods := [.literal]
     conclusion := "第 1082 条分娩后一年内按公历一年核算，终止妊娠后六个月内按公历六个月核算，并保留女方起诉与法院认为确有必要两项例外。"
     scopeNote := "仅核算第 1082 条期限边界，不替代法院对确有必要受理的裁量。"
     externalFacts := ["法定节假日日历表、是否女方起诉、法院是否认为确有必要、怀孕/分娩/终止妊娠日及男方起诉日。"] },
    @isHusbandDivorceFilingBarredExact⟩

end CnLaw.Semantics.ExactPeriodRetrospectiveBridge
