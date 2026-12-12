import CnLaw.Generated.Social.ShenzhenWagePayment
import Std

/-! 《深圳市员工工资支付条例》第十四条第二款（2025-12-05 施行）。
只核验已确认属于本款的月度奖、季度奖和年终奖。适用主体、奖金资格、
约定效力和企业规章制度是否依法制定由外部核实。金额单位为分。 -/
namespace CnLaw.Semantics.ShenzhenBonus

theorem source_location :
    Generated.ShenzhenWagePayment.sec_14.hasPath [2] = true := by decide

/-- Only confirmed facts pass the scope checks. -/
structure Scope where
  covered : Bool
  employmentEnded : Bool
  cycleUnfinished : Bool

def Scope.applies (s : Scope) : Bool :=
  s.covered && s.employmentEnded && s.cycleUnfinished

/-- An applicable term supplies its evaluated amount, including an explicit zero. -/
inductive Term where
  | absent
  | unresolved
  | amount (fen : Nat)
  deriving DecidableEq

inductive Basis where
  | individual | collective | rules | actualTime
  deriving DecidableEq, Repr

structure TimeData where
  fullFen : Nat
  worked : Nat
  total : Nat

/-- Both times use the same verified unit and reference period. A full workload
can occur before the payment cycle ends. Do not round fractional fen. -/
def prorate (data : Option TimeData) : Option Rat :=
  match data with
  | none => none
  | some d =>
    if 0 < d.total ∧ d.worked ≤ d.total then
      some (Rat.divInt (d.fullFen * d.worked : Nat) d.total)
    else none

/-- Only verified absence allows descent to the next source. -/
def choose (individual collective rules : Term) (data : Option TimeData) :
    Option (Basis × Rat) :=
  match individual, collective, rules with
  | .amount n, _, _ => some (.individual, n)
  | .absent, .amount n, _ => some (.collective, n)
  | .absent, .absent, .amount n => some (.rules, n)
  | .absent, .absent, .absent => (prorate data).map (Basis.actualTime, ·)
  | _, _, _ => none

def assess (s : Scope) (i c r : Term) (data : Option TimeData) : Option (Basis × Rat) :=
  if s.applies then choose i c r data else none

theorem scope_iff (s : Scope) :
    s.applies = true ↔ s.covered ∧ s.employmentEnded ∧ s.cycleUnfinished := by
  simp [Scope.applies, and_assoc]

theorem outside (s : Scope) (i c r : Term) (d : Option TimeData)
    (h : s.covered = false ∨ s.employmentEnded = false ∨ s.cycleUnfinished = false) :
    assess s i c r d = none := by
  rcases h with h | h | h <;> simp [assess, Scope.applies, h]

theorem individual_first (n : Nat) (c r : Term) (d : Option TimeData) :
    choose (.amount n) c r d = some (Basis.individual, (n : Rat)) := rfl

theorem collective_next (n : Nat) (r : Term) (d : Option TimeData) :
    choose .absent (.amount n) r d = some (Basis.collective, (n : Rat)) := rfl

theorem lawful_rules_next (n : Nat) (d : Option TimeData) :
    choose .absent .absent (.amount n) d = some (Basis.rules, (n : Rat)) := rfl

theorem prorate_none_iff (b w t : Nat) :
    prorate (some ⟨b,w,t⟩) = none ↔ t = 0 ∨ t < w := by
  simp only [prorate]
  split <;> simp <;> omega

theorem missing_time (s : Scope) :
    assess s .absent .absent .absent none = none := by
  cases h : s.applies <;> simp [assess, h, choose, prorate]

theorem assess_none_iff (s : Scope) (i c r : Term) (d : Option TimeData) :
    assess s i c r d = none ↔
      s.applies = false ∨ i = .unresolved ∨
      (i = .absent ∧ (c = .unresolved ∨
        (c = .absent ∧ (r = .unresolved ∨ (r = .absent ∧ prorate d = none))))) := by
  cases h : s.applies <;> cases i <;> cases c <;> cases r <;> simp [assess, h, choose]

theorem actual_time_iff (s : Scope) (i c r : Term) (b w t : Nat) (x : Rat) :
    assess s i c r (some ⟨b,w,t⟩) = some (.actualTime, x) ↔
      s.applies ∧ i = .absent ∧ c = .absent ∧ r = .absent ∧
      0 < t ∧ w ≤ t ∧ Rat.divInt (b * w : Nat) t = x := by
  cases h : s.applies <;> cases i <;> cases c <;> cases r <;>
    simp [assess, h, choose, prorate]
  exact and_assoc

theorem zero_work (b t : Nat) (ht : 0 < t) :
    prorate (some ⟨b,0,t⟩) = some 0 := by
  simp [prorate, ht]

theorem zero_base (w t : Nat) (ht : 0 < t) (hw : w ≤ t) :
    prorate (some ⟨0,w,t⟩) = some 0 := by
  simp [prorate, ht, hw]

theorem full_work (b t : Nat) (ht : 0 < t) :
    prorate (some ⟨b,t,t⟩) = some (Rat.divInt b 1) := by
  have hn : (t : Int) ≠ 0 := by omega
  have he := Rat.divInt_mul_right (n := b) (d := 1) hn
  simpa [prorate, ht] using he

theorem half_work (b w : Nat) (hw : 0 < w) :
    prorate (some ⟨b,w,2*w⟩) = some (Rat.divInt b 2) := by
  have hn : (w : Int) ≠ 0 := by omega
  simp [prorate, show 0 < 2*w by omega, show w ≤ 2*w by omega, Rat.divInt_mul_right hn]

theorem half_fen (w : Nat) (hw : 0 < w) :
    prorate (some ⟨1,w,2*w⟩) = some (Rat.divInt 1 2) := half_work 1 w hw

def annualExample := assess ⟨true,true,true⟩ .absent .absent .absent (some ⟨1200000,1,2⟩)

theorem annual_example : annualExample = some (.actualTime, 600000) := by decide

end CnLaw.Semantics.ShenzhenBonus
