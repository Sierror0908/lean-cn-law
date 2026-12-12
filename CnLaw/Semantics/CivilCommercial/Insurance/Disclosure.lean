import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-!
《保险法》（2015 年第三次修正）第十六条及保险法解释（二）（2020 年修正）
第五至八条。一次判断针对同一与保险标的或被保险人有关的未告知事项、首次行使时点和此前已发生的保险事故。
只核验本条抗辩，法源及范围见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.InsuranceDisclosure

inductive Inquiry where
  | outsideOrUnproved
  | bareGeneral
  | generalWithSpecificContent
  | specific
  deriving DecidableEq, Repr

inductive Omission where
  | noQualifyingBreach
  | intentional
  | grossNegligence
  deriving DecidableEq, Repr

/-- 限于订约时与保险标的或被保险人有关的情况。询问范围有争议时由保险人举证。 -/
structure Facts where
  inquiry : Inquiry
  applicantKnew : Bool
  omission : Omission
  affectsAcceptance : Bool
  warrantsHigherRate : Bool
  insurerKnewAtContract : Bool
  /-- 成立后知道或应当知道未告知，仍收取保险费。 -/
  continuedCollection : Bool
  seriousImpactOnOccurrence : Bool

def grounds (f : Facts) : Bool :=
  (f.inquiry == .specific || f.inquiry == .generalWithSpecificContent) &&
  f.applicantKnew && f.omission != .noQualifyingBreach &&
  (f.affectsAcceptance || f.warrantsHigherRate) &&
  !f.insurerKnewAtContract && !f.continuedCollection

/-- 日序号。known 为实际知道解除事由之日。两年末日与三十日顺延天数由
适用日历提供。两项末日的截止时刻比较分别给定，恰到截止时填 false。 -/
structure Timing where
  formed : Nat
  known : Nat
  day : Nat
  twoYearLast : Nat
  extensionDays : Nat
  pastShortClosing : Bool
  pastLongClosing : Bool
  formedFirst : formed ≤ known
  knownFirst : known ≤ day
  validLast : formed < twoYearLast

def Timing.shortLast (t : Timing) := t.known + 30 + t.extensionDays

private def late (start last day : Nat) (pastClosing : Bool) : Bool :=
  CivilTimeLimits.afterCutoff start last day (some pastClosing) == some true

def longExpired (t : Timing) := late t.formed t.twoYearLast t.day t.pastLongClosing

def available (f : Facts) (t : Timing) : Bool :=
  grounds f && !longExpired t && !late t.known t.shortLast t.day t.pastShortClosing

private theorem timely (s l d : Nat) (c : Bool) (hs : s ≤ d) (hl : s < l) :
    late s l d c = false ↔ d < l ∨ (d = l ∧ c = false) := by
  simp [late, CivilTimeLimits.afterCutoff, Nat.not_lt.mpr hs, Nat.not_le.mpr hl]
  split <;> cases c <;> simp_all <;> omega

theorem available_iff (f : Facts) (t : Timing) :
    available f t = true ↔ grounds f = true ∧
      (t.day < t.twoYearLast ∨ (t.day = t.twoYearLast ∧ t.pastLongClosing = false)) ∧
      (t.day < t.shortLast ∨ (t.day = t.shortLast ∧ t.pastShortClosing = false)) := by
  simp [available, longExpired, timely _ _ _ _ (Nat.le_trans t.formedFirst t.knownFirst) t.validLast,
    timely _ t.shortLast _ _ t.knownFirst (by unfold Timing.shortLast; omega), and_assoc]

theorem either_expired (f : Facts) (t : Timing)
    (h : t.shortLast < t.day ∨ t.twoYearLast < t.day) : available f t = false := by
  apply Bool.eq_false_iff.mpr
  intro ha
  have hw := (available_iff f t).mp ha
  omega

theorem day30_31 (f : Facts) (t : Timing) (hg : grounds f = true)
    (he : t.extensionDays = 0) (hc : t.pastShortClosing = false)
    (hl : t.day < t.twoYearLast) :
    (t.day = t.known + 30 → available f t = true) ∧
    (t.day = t.known + 31 → available f t = false) := by
  constructor
  · intro hd
    exact (available_iff f t).mpr ⟨hg, .inl hl, .inr ⟨by simp [Timing.shortLast, he, hd], hc⟩⟩
  · intro hd
    exact either_expired f t (.inl (by unfold Timing.shortLast; omega))

theorem excluded (f : Facts) (t : Timing)
    (h : f.inquiry = .outsideOrUnproved ∨ f.inquiry = .bareGeneral ∨
      f.applicantKnew = false ∨ f.omission = .noQualifyingBreach ∨
      (f.affectsAcceptance = false ∧ f.warrantsHigherRate = false) ∨
      f.insurerKnewAtContract = true ∨ f.continuedCollection = true) :
    available f t = false := by
  rcases h with h | h | h | h | ⟨a,b⟩ | h | h <;> simp_all [available, grounds]

inductive Action where
  | exercise
  | directDenial
  | directDenialWithAgreement
  deriving DecidableEq, Repr

inductive Result where
  | payUnderArt16
  | denialUnsupported
  | reviewAgreement
  | terminatedOnly
  | denyKeep
  | denyRefund
  deriving DecidableEq, Repr

/-- 另行协议只标记第八条例外，不推定协议效力。解除前事故以外的退费不在范围内。 -/
def assess (f : Facts) (t : Timing) (a : Action) : Result :=
  if f.insurerKnewAtContract || longExpired t then .payUnderArt16
  else match a with
    | .directDenialWithAgreement => .reviewAgreement
    | .directDenial => .denialUnsupported
    | .exercise =>
      if available f t then
        match f.omission with
        | .intentional => .denyKeep
        | .grossNegligence =>
          if f.seriousImpactOnOccurrence then .denyRefund else .terminatedOnly
        | .noQualifyingBreach => .denialUnsupported
      else .denialUnsupported

private theorem clear_of_bars (f : Facts) (t : Timing) (h : available f t = true) :
    (f.insurerKnewAtContract || longExpired t) = false := by
  simp [available, grounds] at h
  simp [h.1.1.1.2, h.1.2]

theorem keep_iff (f : Facts) (t : Timing) (a : Action) :
    assess f t a = .denyKeep ↔
      a = .exercise ∧ available f t = true ∧ f.omission = .intentional := by
  by_cases h : available f t = true
  · cases a <;> simp [assess, clear_of_bars f t h, h] <;> cases f.omission <;> simp <;> split <;> simp
  · cases a <;> simp [assess, h] <;> split <;> simp

theorem refund_iff (f : Facts) (t : Timing) (a : Action) :
    assess f t a = .denyRefund ↔ a = .exercise ∧ available f t = true ∧
      f.omission = .grossNegligence ∧ f.seriousImpactOnOccurrence = true := by
  by_cases h : available f t = true
  · cases a <;> simp [assess, clear_of_bars f t h, h] <;> cases f.omission <;>
      cases f.seriousImpactOnOccurrence <;> simp
  · cases a <;> simp [assess, h] <;> split <;> simp

theorem no_serious_impact (f : Facts) (t : Timing) (h : available f t = true)
    (g : f.omission = .grossNegligence) (i : f.seriousImpactOnOccurrence = false) :
    assess f t .exercise = .terminatedOnly := by
  simp [assess, clear_of_bars f t h, h, g, i]

theorem direct_denial (f : Facts) (t : Timing)
    (h : (f.insurerKnewAtContract || longExpired t) = false) :
    assess f t .directDenial = .denialUnsupported ∧
    assess f t .directDenialWithAgreement = .reviewAgreement := by
  simp [assess, h]

theorem payment (f : Facts) (t : Timing) (a : Action)
    (h : f.insurerKnewAtContract = true ∨ t.twoYearLast < t.day) :
    assess f t a = .payUnderArt16 := by
  rcases h with k | l
  · simp [assess, k]
  · simp [assess, longExpired, late, CivilTimeLimits.after_cutoff_later _ _ _ _ t.validLast l]

private def sample (o : Omission) : Facts :=
  ⟨.specific, true, o, true, false, false, false, true⟩

-- 两个平年，成立日记为 0，知悉日记为 335，末日无需顺延。
private def atDay (n : Nat) : Timing :=
  ⟨0, 335, 335 + n, 730, 0, false, false, by decide, by omega, by decide⟩

theorem year_one :
    assess (sample .intentional) (atDay 30) .exercise = .denyKeep ∧
    assess (sample .grossNegligence) (atDay 30) .exercise = .denyRefund ∧
    assess (sample .intentional) (atDay 31) .exercise = .denialUnsupported := by decide

def demoOutput : IO Unit := do
  for n in [30, 31] do
    for o in [Omission.intentional, .grossNegligence] do
      IO.println s!"保险法第16条 第{n}日 {repr o} → {repr (assess (sample o) (atDay n) .exercise)}"

end CnLaw.Semantics.InsuranceDisclosure
