/-!
# Beijing wage payment rules (2007 amendment), Art. 44

Monthly comparison in integer fen before conversion. Only Arts. 14 and 19
are in scope. Applicability, wage components and the effect of agreements
(including changes in practice) must already have been determined.
-/

namespace CnLaw.Semantics.BeijingWageBasis

inductive Purpose where
  | overtime
  | paidLeave

/-- For this purpose, the employee's contractual wage and the corresponding
collective standard. Only confirmed absence permits moving down one rank.
Zero is a defensive marker for unusable data, including unresolved terms. -/
structure Terms where
  individual : Option Nat
  collective : Option Nat
  normalFen : Nat

inductive Source where
  | individual
  | collective
  | normal
  deriving DecidableEq

/-- Keep the source even when the floor changes the amount. -/
structure Basis where
  source : Source
  rawFen : Nat
  protectedFen : Nat
  deriving DecidableEq

def protect (minimum : Nat) (s : Source) (raw : Nat) : Option Basis :=
  if minimum = 0 ∨ raw = 0 then none else some ⟨s, raw, max raw minimum⟩

def assess (terms : Purpose → Terms) (p : Purpose) (minimum : Nat) : Option Basis :=
  let t := terms p
  match t.individual, t.collective with
  | some w, _ => protect minimum .individual w
  | none, some w => protect minimum .collective w
  | none, none => protect minimum .normal t.normalFen

/-- Independent specification of Art. 44(1)(i)–(iii). -/
def selected (t : Terms) (s : Source) (w : Nat) : Prop :=
  match s with
  | .individual => t.individual = some w
  | .collective => t.individual = none ∧ t.collective = some w
  | .normal => t.individual = none ∧ t.collective = none ∧ t.normalFen = w

variable (terms : Purpose → Terms) (p : Purpose) (m : Nat)

theorem assessment_iff (s : Source) (w b : Nat) :
    assess terms p m = some ⟨s, w, b⟩ ↔
      selected (terms p) s w ∧ 0 < m ∧ 0 < w ∧ b = max w m := by
  unfold assess
  generalize terms p = t
  obtain ⟨i, c, n⟩ := t
  cases i <;> cases c <;> cases s <;>
    simp [selected, protect, Nat.pos_iff_ne_zero] <;> grind

/-- An unusable higher rank blocks fallback. Unused lower ranks need no data. -/
theorem unavailable_iff :
    assess terms p m = none ↔ m = 0 ∨
      (terms p).individual = some 0 ∨
      ((terms p).individual = none ∧ (terms p).collective = some 0) ∨
      ((terms p).individual = none ∧ (terms p).collective = none ∧
        (terms p).normalFen = 0) := by
  unfold assess
  generalize terms p = t
  obtain ⟨i, c, n⟩ := t
  cases i <;> cases c <;> simp [protect] <;> grind

/-- Art. 44(2) gives the least amount meeting both constraints. -/
theorem least_basis {r : Basis} (h : assess terms p m = some r) (candidate : Nat) :
    r.protectedFen ≤ candidate ↔ r.rawFen ≤ candidate ∧ m ≤ candidate := by
  obtain ⟨s, w, b⟩ := r
  have hb := ((assessment_iff terms p m s w b).mp h).2.2.2
  simp [hb, Nat.max_le]

theorem floor_boundary {r : Basis} (h : assess terms p m = some r) :
    (r.rawFen < r.protectedFen ↔ r.rawFen < m) ∧
    (r.protectedFen = m ↔ r.rawFen ≤ m) := by
  obtain ⟨s, w, b⟩ := r
  have hb := ((assessment_iff terms p m s w b).mp h).2.2.2
  simp only
  omega

theorem purpose_independent (other : Purpose → Terms) (h : terms p = other p) :
    assess terms p m = assess other p m := by
  simp [assess, h]

/-- Hypothetical monthly amounts, with a collective term only for overtime. -/
example :
    let t : Purpose → Terms
      | .overtime => ⟨none, some 280000, 500000⟩
      | .paidLeave => ⟨none, none, 500000⟩
    assess t .overtime 300000 = some ⟨.collective, 280000, 300000⟩ ∧
    assess t .paidLeave 300000 = some ⟨.normal, 500000, 500000⟩ := by decide

end CnLaw.Semantics.BeijingWageBasis
