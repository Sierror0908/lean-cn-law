import Std

/-!
《超龄劳动者基本权益保障暂行规定》五部门令第56号，2026-05-10公布。
第2、6至8、23、24条 https://fgk.chinatax.gov.cn/zcfgk/c100013/c5249960/content.html
The assessment concerns one engagement on the day in question. Qualification,
chronology and agreement facts are externally established for that engagement.
-/

namespace CnLaw.Semantics.RetirementEngagement

/-- Exact comparison with the worker's own statutory age. -/
inductive Age where
  | below | exactly | above
  deriving DecidableEq, Repr

/-- A confirmed early retirement must precede the hiring in question.
Active delay concerns the continuing original relationship. -/
inductive Status where
  | ordinary | hiredAfterLawfulEarlyRetirement | activeFlexibleDelay
  deriving DecidableEq, Repr

structure Facts where
  domesticHire : Bool
  status : Status
  age : Age
  underManagement : Bool
  assignedPaidWork : Bool
  deriving Repr

inductive Route where
  | beforeCommencement | pending | outside | existingRegime | agreement
  deriving DecidableEq, Repr

/-- Signed days from 2026-07-01. Supply no record if material facts are unresolved. -/
def route (day : Int) (record : Option Facts) : Route :=
  if day < 0 then .beforeCommencement else
  match record with
  | none => .pending
  | some f =>
    if !f.domesticHire then .outside else
    match f.status with
    | .activeFlexibleDelay => .existingRegime
    | .hiredAfterLawfulEarlyRetirement => .agreement
    | .ordinary =>
      if f.age == .above && f.underManagement && f.assignedPaidWork then
        .agreement
      else .outside

/-- Facts under the operative terms. Consent to vary and actual mutual
rescission are separate events. -/
structure Events where
  variationAgreed : Bool
  expired : Bool
  agreedWorkComplete : Bool
  agreedConditionMet : Bool
  mutuallyRescinded : Bool
  deriving Repr

/-- Only the effects of Articles 6–8. Absence of a result makes no
determination under other laws. -/
structure Effects where
  writtenAgreementRequired : Bool
  variationPermittedByArt7 : Bool
  endsUnderArt8 : Bool
  deriving DecidableEq, Repr

def assess (day : Int) (record : Option Facts) (e : Events) : Option Effects :=
  if route day record = .agreement then
    some ⟨true, e.variationAgreed,
      e.expired || e.agreedWorkComplete || e.agreedConditionMet || e.mutuallyRescinded⟩
  else none

theorem before_commencement (d : Int) (r : Option Facts) (e : Events) (h : d < 0) :
    route d r = .beforeCommencement ∧ assess d r e = none := by
  simp [route, assess, h]

theorem unknown_pending (d : Int) (e : Events) (h : 0 ≤ d) :
    route d none = .pending ∧ assess d none e = none := by
  simp [route, assess, Int.not_lt.mpr h]

theorem agreement_iff (d : Int) (f : Facts) :
    route d (some f) = .agreement ↔
      0 ≤ d ∧ f.domesticHire = true ∧
      (f.status = .hiredAfterLawfulEarlyRetirement ∨
       (f.status = .ordinary ∧ f.age = .above ∧ f.underManagement = true ∧
        f.assignedPaidWork = true)) := by
  by_cases hd : d < 0
  · simp [route, hd, Int.not_le.mpr hd]
  cases hs : f.status <;> cases hb : f.domesticHire <;>
    simp [route, hd, Int.not_lt.mp hd, hs, hb, and_assoc]

theorem ordinary_at_or_below (d : Int) (f : Facts) (e : Events)
    (hs : f.status = .ordinary) (ha : f.age ≠ .above) :
    assess d (some f) e = none := by
  simp [assess, agreement_iff, hs, ha]

theorem delay_priority (d : Int) (f : Facts) (e : Events) (hd : 0 ≤ d)
    (hb : f.domesticHire = true) (hs : f.status = .activeFlexibleDelay) :
    route d (some f) = .existingRegime ∧ assess d (some f) e = none := by
  simp [assess, route, Int.not_lt.mpr hd, hb, hs]

theorem no_effects_iff (d : Int) (r : Option Facts) (e : Events) :
    assess d r e = none ↔ route d r ≠ .agreement := by
  simp [assess]

theorem writing_iff (d : Int) (r : Option Facts) (e : Events) :
    (assess d r e).map Effects.writtenAgreementRequired = some true ↔
      route d r = .agreement := by
  unfold assess
  split <;> simp_all

theorem variation_iff (d : Int) (r : Option Facts) (e : Events) :
    (assess d r e).map Effects.variationPermittedByArt7 = some true ↔
      route d r = .agreement ∧ e.variationAgreed = true := by
  unfold assess
  split <;> simp_all

theorem termination_iff (d : Int) (r : Option Facts) (e : Events) :
    (assess d r e).map Effects.endsUnderArt8 = some true ↔
      route d r = .agreement ∧ (e.expired = true ∨ e.agreedWorkComplete = true ∨
        e.agreedConditionMet = true ∨ e.mutuallyRescinded = true) := by
  unfold assess
  split <;> simp_all [or_assoc]

theorem early_rehire_completion (d : Int) (f : Facts) (e : Events) (hd : 0 ≤ d)
    (hb : f.domesticHire = true) (hs : f.status = .hiredAfterLawfulEarlyRetirement)
    (hw : e.agreedWorkComplete = true) :
    assess d (some f) e = some ⟨true, e.variationAgreed, true⟩ := by
  simp [assess, agreement_iff, hd, hb, hs, hw]

/-- Whole-month examples only. Actual age comparisons are supplied independently. -/
def sample (s : Status) (monthsFromAge : Int) : Facts :=
  ⟨true, s, if monthsFromAge < 0 then .below else
    if monthsFromAge = 0 then .exactly else .above, true, true⟩

def completed : Events := ⟨false, false, true, false, false⟩

theorem opening_day_examples :
    assess 0 (some (sample .hiredAfterLawfulEarlyRetirement (-8))) completed =
      some ⟨true, false, true⟩ ∧
    assess 0 (some (sample .activeFlexibleDelay 1)) completed = none ∧
    assess 0 (some (sample .ordinary 0)) completed = none ∧
    assess 0 (some (sample .ordinary 1)) completed = some ⟨true, false, true⟩ := by
  decide

def demoOutput : IO Unit := do
  IO.println s!"第56号令 约定工作完成，提前退休返聘 {repr (assess 0 (some (sample .hiredAfterLawfulEarlyRetirement (-8))) completed)}"
  IO.println s!"弹性延迟退休期间 {repr (route 0 (some (sample .activeFlexibleDelay 1)))}"

end CnLaw.Semantics.RetirementEngagement
