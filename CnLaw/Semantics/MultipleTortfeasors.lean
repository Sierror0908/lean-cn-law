import Std

/-! Civil Code 1168 and 1170–1172. Multiple actors and one injury. -/
namespace CnLaw.Semantics.MultipleTortfeasors

/-- Each constructor represents an established factual and legal basis.
    The dangerous-acts case requires endangerment and proof that one or more of the actors caused harm.
    The separate-acts case requires independent tortious acts causing the same harm. -/
inductive Basis where
  | jointTort
  | dangerousActs (specificTortfeasorsIdentified : Bool)
  | separateActs (eachSufficientForEntireHarm respectiveSharesAscertainable : Bool)

inductive Consequence where
  | jointAndSeveral
  | identifiedTortfeasors
  | respectiveShares
  | equalShares
  deriving DecidableEq

/-- All four articles require two or more actors. Article 1170's identified group
    bears liability; this route does not decide how members of that group share it. -/
def liability (actors : Nat) (basis : Basis) : Option Consequence :=
  if actors < 2 then none else some <| match basis with
    | .jointTort => .jointAndSeveral
    | .dangerousActs true => .identifiedTortfeasors
    | .dangerousActs false => .jointAndSeveral
    | .separateActs true _ => .jointAndSeveral
    | .separateActs false true => .respectiveShares
    | .separateActs false false => .equalShares

theorem requires_multiple (n : Nat) (b : Basis) :
    liability n b = none ↔ n < 2 := by simp [liability]

theorem dangerous_acts_identification (n : Nat) (h : 2 ≤ n) :
    liability n (.dangerousActs true) = some .identifiedTortfeasors ∧
    liability n (.dangerousActs false) = some .jointAndSeveral := by
  simp [liability, Nat.not_lt.mpr h]

theorem independent_sufficiency_controls (n : Nat) (shares : Bool) (h : 2 ≤ n) :
    liability n (.separateActs true shares) = some .jointAndSeveral := by
  simp [liability, Nat.not_lt.mpr h]

theorem separate_acts_fallback (n : Nat) (h : 2 ≤ n) :
    liability n (.separateActs false true) = some .respectiveShares ∧
    liability n (.separateActs false false) = some .equalShares := by
  simp [liability, Nat.not_lt.mpr h]

/-- Exact share under the equal-division branch, as numerator and denominator of a ratio.
    This specifies each actor's fraction of liability before monetary rounding. -/
def equalFraction (n : Nat) (b : Basis) : Option (Nat × Nat) :=
  if liability n b = some .equalShares then some (1, n) else none

theorem equal_fraction_only_on_fallback (n : Nat) (b : Basis) :
    equalFraction n b = some (1, n) ↔ liability n b = some .equalShares := by
  simp [equalFraction]

theorem group_boundaries :
    liability 1 .jointTort = none ∧ liability 2 .jointTort = some .jointAndSeveral ∧
    equalFraction 3 (.separateActs false false) = some (1, 3) ∧
    equalFraction 3 (.separateActs true false) = none := by decide

/-- A common denominator and one numerator per actor, in the caller's fixed order.
    Used for both fractions of liability and exact amounts in fen. -/
structure Portions where
  den : Nat
  nums : List Nat
  deriving DecidableEq, Repr

/-- Only Article 1172 yields an allocation here. The caller has ruled out special
    rules and determined the net award. Missing or malformed assessed shares
    cannot establish that the shares are difficult to determine. -/
def allocate (n : Nat) (b : Basis) (award : Nat) (assessed : Option Portions) :
    Option Portions :=
  match liability n b, assessed with
  | some .respectiveShares, some s =>
    if 0 < s.den ∧ s.nums.length = n ∧ s.nums.sum = s.den then
      some ⟨s.den, s.nums.map (award * ·)⟩
    else none
  | some .equalShares, none => some ⟨n, List.replicate n award⟩
  | _, _ => none

theorem allocation_none_iff (n award : Nat) (b : Basis) (a : Option Portions) :
    allocate n b award a = none ↔
      (liability n b = some .equalShares → a ≠ none) ∧
      (liability n b = some .respectiveShares →
        ∀ s, a = some s → s.den = 0 ∨ s.nums.length ≠ n ∨ s.nums.sum ≠ s.den) := by
  unfold allocate
  cases liability n b with
  | none => simp
  | some c =>
    cases c <;> cases a <;> simp <;> omega

theorem assessed_amounts (n award : Nat) (s : Portions) (hn : 2 ≤ n)
    (hd : 0 < s.den) (hl : s.nums.length = n) (hs : s.nums.sum = s.den) :
    allocate n (.separateActs false true) award (some s) =
      some ⟨s.den, s.nums.map (award * ·)⟩ := by
  simp [allocate, (separate_acts_fallback n hn).1, hd, hl, hs]

private theorem scale_sum (xs : List Nat) (k : Nat) :
    (xs.map (k * ·)).sum = k * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- Summing exact amounts over their common positive denominator recovers
    the award, including zero and one fen, without rounding each entry. -/
theorem allocation_conserves (n award : Nat) (b : Basis) (a : Option Portions)
    (r : Portions) (h : allocate n b award a = some r) :
    0 < r.den ∧ r.nums.length = n ∧ r.nums.sum = award * r.den := by
  have hn : 2 ≤ n := by
    apply Nat.le_of_not_lt
    intro hlt
    simp [allocate, (requires_multiple n b).2 hlt] at h
  unfold allocate at h
  split at h
  · split at h
    · rename_i valid
      cases h
      simp [scale_sum, valid.1, valid.2.1, valid.2.2]
    · contradiction
  · cases h
    simp [List.sum_replicate_nat, Nat.mul_comm, show 0 < n by omega]
  · contradiction

/-- Uncertain shares among causal actors and uncertain identity in a
    dangerous group have distinct consequences even for the same award. -/
theorem uncertainty_boundary (n award : Nat) (hn : 2 ≤ n) (a : Option Portions) :
    allocate n (.separateActs false false) award none =
      some ⟨n, List.replicate n award⟩ ∧
    liability n (.dangerousActs false) = some .jointAndSeveral ∧
    allocate n (.dangerousActs false) award a = none ∧
    allocate n (.dangerousActs true) award a = none := by
  obtain ⟨hid, hunknown⟩ := dangerous_acts_identification n hn
  simp [allocate, (separate_acts_fallback n hn).2, hid, hunknown]

example :
    allocate 3 (.separateActs false false) 100 none = some ⟨3, [100, 100, 100]⟩ ∧
    liability 3 (.dangerousActs false) = some .jointAndSeveral ∧
    allocate 3 (.separateActs false true) 100 (some ⟨10, [2, 3, 5]⟩) =
      some ⟨10, [200, 300, 500]⟩ := by decide

end CnLaw.Semantics.MultipleTortfeasors
