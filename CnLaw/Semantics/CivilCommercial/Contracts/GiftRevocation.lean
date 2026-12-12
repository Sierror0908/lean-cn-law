import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits
import Std.Time.Date.PlainDate

/-! 《民法典》第658、663–665条。每次核验一个主体就一个事由的行使，
同一赠与可分别核验多项事由。适用2021年起的通常公历期间规则。 -/
namespace CnLaw.Semantics.GiftRevocation
open Std.Time CivilTimeLimits

inductive Holder where
  | donor | heir | legalRepresentative | other
  deriving DecidableEq, Repr

structure Gift where
  delivered : Bool
  rightsTransferred : Bool
  notarized : Bool
  /-- 已认定属于依法不得撤销的公益、道德义务性质赠与。 -/
  protectedPurpose : Bool

def atWill (g : Gift) (h : Holder) : Bool :=
  h == .donor && !g.rightsTransferred && !g.notarized && !g.protectedPurpose

/-- 事由均指受赠人的行为。致赠与人死亡或丧失民事行为能力两项须已查明违法及其与结果的因果关系。 -/
inductive Ground where
  | seriousInjuryToDonorRights | seriousInjuryToCloseRelativeRights
  | unmetSupportDutyToDonor | unmetGiftContractDuty
  | unlawfulDeathOfDonor | unlawfulLossOfCivilCapacity
  | noneEstablished
  deriving DecidableEq, Repr

inductive Term where
  | oneYear | sixMonths
  deriving DecidableEq, Repr

def term : Holder → Ground → Option Term
  | .donor, .seriousInjuryToDonorRights
  | .donor, .seriousInjuryToCloseRelativeRights
  | .donor, .unmetSupportDutyToDonor
  | .donor, .unmetGiftContractDuty => some .oneYear
  | .heir, .unlawfulDeathOfDonor
  | .legalRepresentative, .unlawfulLossOfCivilCapacity => some .sixMonths
  | _, _ => none

/-- 经核实的首次知道与首次应知日。单侧缺省表示排除了该侧更早起算。 -/
def anchor : Option PlainDate → Option PlainDate → Option PlainDate
  | some a, some b => some (if a.toEpochDay.val ≤ b.toEpochDay.val then a else b)
  | a, none => a
  | none, b => b

/-- 适用民法典的现代日期，以公历日序比较。 -/
def day (d : PlainDate) : Nat := d.toEpochDay.val.toNat

def due (t : Term) (start : PlainDate) (extension : Nat) : Nat :=
  day (match t with
    | .oneYear => start.addYearsClip 1
    | .sixMonths => start.addMonthsClip 6) + extension

structure Timing where
  known : Option PlainDate
  shouldKnow : Option PlainDate
  exercise : PlainDate
  holidayDays : Option Nat
  afterClosingOnLastDay : Option Bool

/-- none 保留证据不足或时间倒置。开始当日已具备事由时可行使，当日不计入期间。 -/
def timely (t : Term) (w : Timing) : Option Bool := do
  let start ← anchor w.known w.shouldKnow
  let ext ← w.holidayDays
  let late ← afterCutoff (day start) (due t start ext) (day w.exercise) w.afterClosingOnLastDay
  return !late

def statutory (h : Holder) (r : Ground) (w : Timing) : Option Bool :=
  match term h r with
  | none => some false
  | some t => timely t w

def mayRevoke (g : Gift) (h : Holder) (r : Ground) (w : Timing) : Option Bool :=
  if atWill g h then some true else statutory h r w

/-- 仅核验第665条请求权基础。exercised 指该主体在核验时点实际作出撤销，
其余生效条件已具备。返还标的及执行另审。 -/
def mayDemandReturn (g : Gift) (h : Holder) (r : Ground) (w : Timing)
    (exercised : Bool) : Option Bool :=
  if exercised then mayRevoke g h r w else some false

theorem atWill_iff (g : Gift) (h : Holder) :
    atWill g h = true ↔ h = .donor ∧ g.rightsTransferred = false ∧
      g.notarized = false ∧ g.protectedPurpose = false := by
  simp [atWill, and_assoc]

theorem oneYear_iff (h : Holder) (r : Ground) :
    term h r = some .oneYear ↔ h = .donor ∧
      (r = .seriousInjuryToDonorRights ∨ r = .seriousInjuryToCloseRelativeRights ∨
       r = .unmetSupportDutyToDonor ∨ r = .unmetGiftContractDuty) := by
  cases h <;> cases r <;> decide

theorem sixMonths_iff (h : Holder) (r : Ground) :
    term h r = some .sixMonths ↔
      (h = .heir ∧ r = .unlawfulDeathOfDonor) ∨
      (h = .legalRepresentative ∧ r = .unlawfulLossOfCivilCapacity) := by
  cases h <;> cases r <;> decide

theorem anchor_single_or_known_first (a b : PlainDate) :
    anchor (some a) none = some a ∧ anchor none (some b) = some b ∧
    (a.toEpochDay.val ≤ b.toEpochDay.val → anchor (some a) (some b) = some a) := by
  refine ⟨rfl, rfl, ?_⟩
  intro first
  simp [anchor, first]

theorem earlier_shouldKnow (a b : PlainDate) (earlier : b.toEpochDay.val < a.toEpochDay.val) :
    anchor (some a) (some b) = some b := by
  simp [anchor, Int.not_le.mpr earlier]

theorem missing_anchor (t : Term) (w : Timing) :
    timely t { w with known := none, shouldKnow := none } = none := rfl

theorem missing_extension (t : Term) (w : Timing) :
    timely t { w with holidayDays := none } = none := by
  simp [timely, bind, Option.bind]
  split <;> rfl

theorem timely_iff (t : Term) (w : Timing) (s : PlainDate) (n : Nat)
    (ha : anchor w.known w.shouldKnow = some s) (hn : w.holidayDays = some n) :
    timely t w = some true ↔ day s ≤ day w.exercise ∧ day s < due t s n ∧
      (day w.exercise < due t s n ∨
        (day w.exercise = due t s n ∧ w.afterClosingOnLastDay = some false)) := by
  simp [timely, ha, hn, afterCutoff]
  split
  · simp <;> omega
  · split
    · cases hc : w.afterClosingOnLastDay with
      | none => simp <;> omega
      | some b => cases b <;> simp <;> omega
    · simp <;> omega

theorem reversed_dates (t : Term) (w : Timing) (s : PlainDate)
    (ha : anchor w.known w.shouldKnow = some s) (early : day w.exercise < day s) :
    timely t w = none := by
  cases hn : w.holidayDays <;> simp [timely, ha, hn, afterCutoff, early]

theorem last_day (t : Term) (w : Timing) (s : PlainDate) (n : Nat)
    (ha : anchor w.known w.shouldKnow = some s) (hn : w.holidayDays = some n)
    (valid : day s < due t s n) (last : day w.exercise = due t s n) :
    timely t w = w.afterClosingOnLastDay.map (!·) := by
  cases hc : w.afterClosingOnLastDay <;>
    simp [timely, ha, hn, afterCutoff, last, hc, Nat.not_le.mpr valid,
      Nat.not_lt.mpr (Nat.le_of_lt valid)]

theorem expired (t : Term) (w : Timing) (s : PlainDate) (n : Nat)
    (ha : anchor w.known w.shouldKnow = some s) (hn : w.holidayDays = some n)
    (valid : day s < due t s n) (late : due t s n < day w.exercise) :
    timely t w = some false := by
  simp [timely, ha, hn, after_cutoff_later _ _ _ _ valid late]

theorem statutory_survives (g : Gift) (h : Holder) (r : Ground) (w : Timing)
    (ok : statutory h r w = some true) :
    mayRevoke g h r w = some true ∧
    mayRevoke { g with delivered := true, rightsTransferred := true } h r w = some true := by
  simp [mayRevoke, ok]

theorem excluded_atWill (g : Gift) (h : Holder) (r : Ground) (w : Timing)
    (blocked : g.rightsTransferred ∨ g.notarized ∨ g.protectedPurpose ∨ h ≠ .donor) :
    mayRevoke g h r w = statutory h r w := by
  have no : ¬ atWill g h = true := by
    rw [atWill_iff]
    intro ⟨hd, ht, hn, hp⟩
    simp [hd, ht, hn, hp] at blocked
  simp [mayRevoke, no]

theorem return_iff (g : Gift) (h : Holder) (r : Ground) (w : Timing) (acted : Bool) :
    mayDemandReturn g h r w acted = some true ↔ acted = true ∧
      (atWill g h = true ∨ statutory h r w = some true) := by
  cases acted <;> cases ha : atWill g h <;> simp [mayDemandReturn, mayRevoke, ha]

theorem statutory_iff (h : Holder) (r : Ground) (w : Timing) :
    statutory h r w = some true ↔
      (term h r = some .oneYear ∧ timely .oneYear w = some true) ∨
      (term h r = some .sixMonths ∧ timely .sixMonths w = some true) := by
  cases ht : term h r with
  | none => simp [statutory, ht]
  | some t => cases t <;> simp [statutory, ht]

theorem calendar_examples :
    let leap := PlainDate.ofYearMonthDayClip 2024 2 29
    let aug := PlainDate.ofYearMonthDayClip 2024 8 31
    let feb := PlainDate.ofYearMonthDayClip 2025 2 28
    let w : Timing := ⟨some aug, some leap, feb, some 0, some false⟩
    due .oneYear leap 0 = day feb ∧ due .sixMonths aug 0 = day feb ∧
    statutory .donor .unmetGiftContractDuty w = some true ∧
    statutory .legalRepresentative .unlawfulLossOfCivilCapacity w = some false ∧
    statutory .legalRepresentative .unlawfulLossOfCivilCapacity
      { w with shouldKnow := none } = some true ∧
    statutory .heir .unlawfulLossOfCivilCapacity { w with shouldKnow := none } =
      some false := by
  decide +kernel

theorem notarized_heir_example :
    let g : Gift := ⟨true, true, true, false⟩
    let ask := fun d => mayDemandReturn g .heir .unlawfulDeathOfDonor
      ⟨some (PlainDate.ofYearMonthDayClip 2025 1 15), none, d, some 0, none⟩
    ask (PlainDate.ofYearMonthDayClip 2025 6 15) true = some true ∧
    ask (PlainDate.ofYearMonthDayClip 2025 6 15) false = some false ∧
    ask (PlainDate.ofYearMonthDayClip 2025 8 15) true = some false := by
  decide +kernel

end CnLaw.Semantics.GiftRevocation
