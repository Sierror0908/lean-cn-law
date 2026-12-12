import CnLaw.Generated.CivilCommercial.EnterpriseBankruptcyLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-! 企业破产法（2007-06-01 施行）第三十七条。仅核对取回方式和金额，
程序另核。金额单位为分。 -/
namespace CnLaw.Semantics.Bankruptcy.Redemption

def source (paragraph : Nat) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.EnterpriseBankruptcyLaw.sec_37 [paragraph]

theorem sources_exist : (source 1).isSome = true ∧ (source 2).isSome = true := by decide

inductive Asset where
  | pledge
  | lien
  deriving Repr, DecidableEq

structure Facts where
  asset : Asset
  petitionAccepted : Bool
  validSecurity : Bool
  claimFen : Nat
  marketFen : Option Nat
  deriving Repr

inductive Route where
  | paid (fen : Nat)
  | substitute (fen : Nat) (creditorAccepted : Bool)
  deriving Repr

inductive Outcome where
  | supported
  | unaccepted
  | review
  deriving Repr, DecidableEq

/-- 只复用取小的算术。市价不作变价款，差额不在此转为普通债权。 -/
def ceiling (f : Facts) : Option Nat := do
  guard (f.petitionAccepted && f.validSecurity && f.claimFen > 0)
  let value ← f.marketFen
  return securedRecoveryFen value f.claimFen

/-- 按限额清偿为充分情形。对较低清偿额、超额或零额另核，不从上限推出最低额。 -/
def assess (f : Facts) (route : Route) : Option (Nat × Outcome) := do
  let cap ← ceiling f
  let result := match route with
    | .paid n => if 0 < n ∧ n = cap then .supported else .review
    | .substitute _ false => .unaccepted
    | .substitute n true => if 0 < n ∧ n ≤ cap then .supported else .review
  return (cap, result)

theorem outside_iff (f : Facts) (r : Route) :
    assess f r = none ↔ f.petitionAccepted = false ∨ f.validSecurity = false ∨
      f.claimFen = 0 ∨ f.marketFen = none := by
  obtain ⟨a, p, s, c, v⟩ := f
  cases p <;> cases s <;> cases v <;> cases c <;> simp [assess, ceiling, guard, failure, Alternative.failure]

def known (a : Asset) (c v : Nat) : Facts := ⟨a, true, true, c, some v⟩

variable (a : Asset) (c v n : Nat)

private theorem known_cap (hc : 0 < c) :
    ceiling (known a c v) = some (min v c) := by
  simp [known, ceiling, hc, guard, securedRecoveryFen]

theorem payment_iff (hc : 0 < c) :
    assess (known a c v) (.paid n) = some (min v c, .supported) ↔
      0 < n ∧ n = min v c := by
  simp [assess, known_cap a c v hc]

theorem substitute_iff (hc : 0 < c) (accepted : Bool) :
    assess (known a c v) (.substitute n accepted) = some (min v c, .supported) ↔
      accepted = true ∧ 0 < n ∧ n ≤ v ∧ n ≤ c := by
  cases accepted <;> simp [assess, known_cap a c v hc, Nat.le_min]

theorem rejected (hc : 0 < c) :
    assess (known a c v) (.substitute n false) = some (min v c, .unaccepted) := by
  simp [assess, known_cap a c v hc]

theorem below_claim (h : v < c) (r : Route) :
    (assess (known a c v) r).map Prod.fst = some v := by
  simp [assess, known_cap a c v (by omega), Nat.min_eq_left (Nat.le_of_lt h)]

theorem at_or_above_claim (hc : 0 < c) (h : c ≤ v) (r : Route) :
    (assess (known a c v) r).map Prod.fst = some c := by
  simp [assess, known_cap a c v hc, Nat.min_eq_right h]

/-- 提高债权后，同一方案的限额与核对结果均不变。 -/
theorem increase_invariant (h : v < c) (d : Nat) (hd : c ≤ d) (r : Route) :
    assess (known a d v) r = assess (known a c v) r := by
  simp [assess, known_cap a c v (by omega), known_cap a d v (by omega),
    Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt h) hd)]

theorem zero_value (hc : 0 < c) (r : Route) :
    assess (known a c 0) r ≠ some (0, .supported) := by
  cases r with
  | paid m => simp [assess, known_cap a c 0 hc]; omega
  | substitute m b => cases b <;> simp [assess, known_cap a c 0 hc] <;> omega

theorem example_800k :
    let f := known .pledge 80000000 50000000
    assess f (.paid 50000000) = some (50000000, .supported) ∧
    assess f (.substitute 50000000 true) = some (50000000, .supported) ∧
    assess f (.substitute 50000000 false) = some (50000000, .unaccepted) := by decide

end CnLaw.Semantics.Bankruptcy.Redemption
