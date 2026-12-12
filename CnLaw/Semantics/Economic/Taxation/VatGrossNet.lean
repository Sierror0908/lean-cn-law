import CnLaw.Semantics.Economic.Taxation.VatRateEdges

namespace CnLaw.Semantics.VatGrossNet

inductive PriceBasis | inclusive | exclusive | unknown deriving DecidableEq, Repr
structure Split where
  netFen : Nat
  taxFen : Nat
  grossFen : Nat
  deriving DecidableEq, Repr

open CnLaw.Semantics.VatRateEdges (Rate)

def Matches (b : PriceBasis) (a : Nat) (s : Split) : Prop :=
  match b with
  | .inclusive => s.grossFen = a
  | .exclusive => s.netFen = a
  | .unknown => False

def Exact (p : Nat) (s : Split) : Prop :=
  s.grossFen = s.netFen + s.taxFen ∧ s.netFen * p = s.taxFen * 100

instance (p : Nat) (s : Split) : Decidable (Exact p s) := by unfold Exact; infer_instance

private def guardExact (p : Nat) (s : Split) : Option Split :=
  if Exact p s then some s else none

/-- Arithmetic only; p is a whole-number percentage, not a legal classification. -/
def splitAtPct? (p : Nat) (b : PriceBasis) (a : Nat) : Option Split :=
  match b with
  | .unknown => none
  | .exclusive =>
    let t := a * p / 100
    guardExact p ⟨a, t, a + t⟩
  | .inclusive =>
    let n := a * 100 / (100 + p)
    guardExact p ⟨n, a - n, a⟩

def split? (r : Rate) := splitAtPct? r.pct

private theorem guardSpec {p : Nat} {x s : Split} :
    guardExact p x = some s ↔ x = s ∧ Exact p s := by
  unfold guardExact
  split <;> simp_all <;> rintro rfl <;> assumption

theorem split_spec (p a : Nat) (b : PriceBasis) (s : Split) :
    splitAtPct? p b a = some s ↔ Matches b a s ∧ Exact p s := by
  cases s with
  | mk n t g =>
    cases b with
    | unknown => simp [splitAtPct?, Matches]
    | exclusive =>
      simp only [splitAtPct?, guardSpec, Matches, Split.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, _, _⟩, h⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩
        obtain ⟨hg, ht⟩ := h
        change g = n + t at hg
        change n * p = t * 100 at ht
        simp [ht, hg, Exact]
    | inclusive =>
      simp only [splitAtPct?, guardSpec, Matches, Split.mk.injEq]
      constructor
      · rintro ⟨⟨_, _, rfl⟩, h⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩
        obtain ⟨hg, ht⟩ := h
        change g = n + t at hg
        change n * p = t * 100 at ht
        have eq : g * 100 = n * (100 + p) := by rw [hg, Nat.add_mul, Nat.mul_add, ht]
        have pos : 0 < 100 + p := by omega
        have hn : g * 100 / (100 + p) = n := by rw [eq, Nat.mul_div_cancel _ pos]
        exact ⟨⟨hn, by rw [hn]; omega, rfl⟩, ⟨hg, ht⟩⟩

theorem unique (p a : Nat) (b : PriceBasis) {s u : Split}
    (hs : Matches b a s ∧ Exact p s) (hu : Matches b a u ∧ Exact p u) : s = u :=
  Option.some.inj (((split_spec p a b s).2 hs).symm.trans ((split_spec p a b u).2 hu))

theorem rejects_iff (p a : Nat) (b : PriceBasis) :
    splitAtPct? p b a = none ↔ ¬ ∃ s, Matches b a s ∧ Exact p s := by
  constructor
  · rintro h ⟨s, hs⟩
    have := (split_spec p a b s).2 hs
    simp_all
  · intro h
    cases e : splitAtPct? p b a with
    | none => rfl
    | some s => exact False.elim (h ⟨s, (split_spec p a b s).1 e⟩)

theorem rejects_unknown (p a : Nat) : splitAtPct? p .unknown a = none := rfl

theorem known_zero (p : Nat) (b : PriceBasis) (h : b ≠ .unknown) :
    splitAtPct? p b 0 = some ⟨0,0,0⟩ := by
  apply (split_spec ..).2
  cases b <;> simp_all [Matches, Exact]

example : split? .six .inclusive 106 = some ⟨100,6,106⟩ := rfl
example : split? .six .exclusive 100 = some ⟨100,6,106⟩ := rfl
example : split? .six .inclusive 53 = some ⟨50,3,53⟩ := rfl
example : split? .nine .inclusive 109 = some ⟨100,9,109⟩ := rfl
example : split? .thirteen .inclusive 113 = some ⟨100,13,113⟩ := rfl
example : split? .six .inclusive 105 = none := rfl
example : split? .six .exclusive 99 = none := rfl
example : split? .six .unknown 0 = none := rfl

end CnLaw.Semantics.VatGrossNet
