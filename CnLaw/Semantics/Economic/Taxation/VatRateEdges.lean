import Lean

namespace CnLaw.Semantics.VatRateEdges
-- General-method, ordinary domestic positive rates only; exactly two preclassified components.
inductive Rate | six | nine | thirteen deriving DecidableEq
def Rate.pct : Rate → Nat | .six => 6 | .nine => 9 | .thirteen => 13
inductive Side | left | right deriving DecidableEq
inductive Facts
  | plural (separate : Option Bool) -- separate accounting of the sales amounts at each rate, not separate invoicing
  | single (main : Option Side) -- some only after article 10 main/ancillary relationship established
  | unresolved -- transaction classification not established
inductive Result
  | split (left right : Rate)
  | one (r : Rate)
  | unknown
  | sameRateOutsideSlice
  deriving DecidableEq

def route (a b : Rate) (f : Facts) : Result :=
  if a = b then .sameRateOutsideSlice else
  match f with
  | .plural (some true) => .split a b
  | .plural (some false) => .one (if a.pct ≤ b.pct then b else a)
  | .single (some .left) => .one a
  | .single (some .right) => .one b
  | _ => .unknown

theorem split_exact (a b : Rate) (h : a ≠ b) :
    route a b (.plural (some true)) = .split a b := by simp [route,h]
theorem nonseparate_max (a b : Rate) (h : a ≠ b) :
    ∃ r, route a b (.plural (some false)) = .one r ∧ r.pct = max a.pct b.pct := by
  by_cases le : a.pct ≤ b.pct
  · exact ⟨b, by simp [route,h,le], (Nat.max_eq_right le).symm⟩
  · exact ⟨a, by simp [route,h,le], (Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge le))).symm⟩
theorem main_exact (a b : Rate) (h : a ≠ b) (s : Side) :
    route a b (.single (some s)) = .one (match s with | .left => a | .right => b) := by
  cases s <;> simp [route,h]
theorem unknown_iff (a b : Rate) (h : a ≠ b) (f : Facts) :
    route a b f = .unknown ↔
      f = .unresolved ∨ f = .plural none ∨ f = .single none := by
  cases f with
  | unresolved => simp [route,h]
  | plural p => cases p with
    | none => simp [route,h]
    | some t => cases t <;> simp [route,h]
  | single p => cases p with
    | none => simp [route,h]
    | some t => cases t <;> simp [route,h]
theorem same_outside (r : Rate) (f : Facts) :
    route r r f = .sameRateOutsideSlice := by simp [route]
theorem lower_main_not_high (a b : Rate) (lt : a.pct < b.pct) :
    route a b (.single (some .left)) ≠ route a b (.plural (some false)) := by
  have h : a ≠ b := by intro e; subst b; exact (Nat.lt_irrefl _) lt
  simp [route,h,Nat.le_of_lt lt]
example : route .nine .thirteen (.single (some .left)) = .one .nine := by decide
example : route .nine .thirteen (.plural (some false)) = .one .thirteen := by decide
example : route .nine .thirteen (.plural none) ≠ .one .thirteen := by decide
example : route .nine .thirteen (.single none) ≠ .one .thirteen := by decide
end CnLaw.Semantics.VatRateEdges
