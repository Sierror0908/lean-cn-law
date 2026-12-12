import CnLaw.Generated.Social.EmployeePensionDecision

/-!
国发〔2005〕38号第六部分第二段及附件的个人账户养老金月标准。
调用方先核实该表适用，并提供已核定的退休年龄和个人账户储存额。
不推算退休资格、时间或待遇发放期限，也不处理非整岁计发口径。
-/

namespace CnLaw.Semantics.EmployeePensionPaymentMonths

open CnLaw.Generated.EmployeePensionDecision (paymentMonthsByAge)

/-- 已核定年龄如非整岁，不以截断、舍入或插值冒充表内年龄。 -/
inductive RetirementAge where
  | wholeYears (years : Nat)
  | nonWholeYears
  deriving DecidableEq, Repr

/-- 月标准的精确表示为 `balanceFen / paymentMonths` 分，不执行分币舍入。 -/
structure MonthlyStandard where
  balanceFen : Nat
  paymentMonths : Nat
  positiveMonths : 0 < paymentMonths
  deriving DecidableEq, Repr

def MonthlyStandard.monthlyFen (result : MonthlyStandard) : Rat :=
  Rat.divInt (Int.ofNat result.balanceFen) (Int.ofNat result.paymentMonths)

def scheduleMonths? (years : Nat) : Option Nat :=
  if years < 40 then none else paymentMonthsByAge[years - 40]?

theorem scheduleMonths_none_iff (years : Nat) :
    scheduleMonths? years = none ↔ years < 40 ∨ 70 < years := by
  have size : paymentMonthsByAge.length = 31 := by decide
  unfold scheduleMonths?
  split
  · simp [*]
  · rw [List.getElem?_eq_none_iff, size]
    omega

theorem scheduleMonths_pos (years months : Nat) (found : scheduleMonths? years = some months) :
    0 < months := by
  unfold scheduleMonths? at found
  split at found
  · contradiction
  · have allPositive : paymentMonthsByAge.all (fun m => decide (0 < m)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp allPositive months (List.mem_of_getElem? found))

/-- `none` means 待核 (needs verification), not zero or a denial of benefits. -/
def monthlyStandard (age : Option RetirementAge) (balanceFen : Option Nat) : Option MonthlyStandard :=
  match age, balanceFen with
  | some (.wholeYears years), some fen =>
    match h : scheduleMonths? years with
    | some months => some ⟨fen, months, scheduleMonths_pos years months h⟩
    | none => none
  | _, _ => none

theorem monthlyStandard_none_iff (age : Option RetirementAge) (balanceFen : Option Nat) :
    monthlyStandard age balanceFen = none ↔
      ¬ (∃ years fen, age = some (.wholeYears years) ∧ balanceFen = some fen ∧
        40 ≤ years ∧ years ≤ 70) := by
  cases age with
  | none => simp [monthlyStandard]
  | some approved =>
    cases approved with
    | nonWholeYears => simp [monthlyStandard]
    | wholeYears years =>
      cases balanceFen with
      | none => simp [monthlyStandard]
      | some fen =>
        simp only [monthlyStandard]
        split
        next months h =>
          have inside : ¬ (years < 40 ∨ 70 < years) := by
            intro outside
            rw [(scheduleMonths_none_iff years).mpr outside] at h
            contradiction
          simp [show 40 ≤ years ∧ years ≤ 70 by omega]
        next h =>
          have outside := (scheduleMonths_none_iff years).mp h
          simp
          omega

theorem monthlyStandard_of_schedule (years fen months : Nat)
    (found : scheduleMonths? years = some months) :
    monthlyStandard (some (.wholeYears years)) (some fen) =
      some ⟨fen, months, scheduleMonths_pos years months found⟩ := by
  simp only [monthlyStandard]
  split
  next actual h =>
    have same := Option.some.inj (h.symm.trans found)
    subst actual
    rfl
  next h => rw [found] at h; contradiction

theorem monthlyStandard_zero_and_one_fen (years months : Nat)
    (found : scheduleMonths? years = some months) :
    (monthlyStandard (some (.wholeYears years)) (some 0)).map MonthlyStandard.monthlyFen =
      some (Rat.divInt 0 (Int.ofNat months)) ∧
    (monthlyStandard (some (.wholeYears years)) (some 1)).map MonthlyStandard.monthlyFen =
      some (Rat.divInt 1 (Int.ofNat months)) := by
  rw [monthlyStandard_of_schedule years 0 months found, monthlyStandard_of_schedule years 1 months found]
  exact ⟨rfl, rfl⟩

theorem schedule_endpoints : scheduleMonths? 40 = some 233 ∧ scheduleMonths? 70 = some 56 := by
  decide

theorem same_balance_examples :
    let result := fun years => (monthlyStandard (some (.wholeYears years)) (some 13_900_000)).map
      (fun r => (r.paymentMonths, r.monthlyFen))
    result 60 = some (139, 100_000) ∧ result 62 = some (125, 111_200) := by
  decide

end CnLaw.Semantics.EmployeePensionPaymentMonths
