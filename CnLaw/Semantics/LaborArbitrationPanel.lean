import CnLaw.Kernel.Basic

/-!
《中华人民共和国劳动争议调解仲裁法》第31、45、46条，办案规则第52、53条。
限已依法组成的三人庭，同一事项的最终意见只在给付金额上可能不同。
零分表示主张不给付。独任、缺席或尚未表态均不能用零分补位。
-/

namespace CnLaw.Semantics.LaborArbitrationPanel

inductive Seat where
  | chair | first | second
  deriving DecidableEq, Repr

structure Panel where
  chair : Nat
  first : Nat
  second : Nat
  deriving Repr

def Panel.opinion (p : Panel) : Seat → Nat
  | .chair => p.chair
  | .first => p.first
  | .second => p.second

/-- 区分首席参与多数和无法形成多数。 -/
inductive Basis where
  | majority | fallback
  deriving DecidableEq, Repr

def Panel.award (p : Panel) : Basis × Nat :=
  if p.first = p.second then (.majority, p.first)
  else if p.chair = p.first ∨ p.chair = p.second then (.majority, p.chair)
  else (.fallback, p.chair)

/-- 逐席保留异议原值。三说并立时不推断免记，也不判定两项意见的法定记载范围。 -/
inductive Minutes where
  | agrees
  | mustRecord (fen : Nat)
  | splitDissent (fen : Nat)
  deriving DecidableEq, Repr

def Panel.minutes (p : Panel) (s : Seat) : Minutes :=
  if p.opinion s = p.award.2 then .agrees
  else match p.award.1 with
    | .majority => .mustRecord (p.opinion s)
    | .fallback => .splitDissent (p.opinion s)

/-- 仅检查本席对裁决书的签名选择。委员会印章另为必需。 -/
def Panel.signatureAllowed (p : Panel) (s : Seat) (signed : Bool) : Bool :=
  signed || p.opinion s != p.award.2

/-- 独立于计算顺序的多数判据，覆盖任意两席和全体一致。 -/
def Panel.majorityFor (p : Panel) (n : Nat) : Prop :=
  (p.chair = n ∧ p.first = n) ∨ (p.chair = n ∧ p.second = n) ∨
    (p.first = n ∧ p.second = n)

theorem majority_iff (p : Panel) (n : Nat) :
    p.award = (.majority, n) ↔ p.majorityFor n := by
  unfold Panel.award Panel.majorityFor
  grind

theorem fallback_iff (p : Panel) (n : Nat) :
    p.award = (.fallback, n) ↔
      p.chair ≠ p.first ∧ p.chair ≠ p.second ∧ p.first ≠ p.second ∧ n = p.chair := by
  unfold Panel.award
  grind

theorem minority_iff (p : Panel) (s : Seat) (n : Nat) :
    p.minutes s = .mustRecord n ↔
      p.majorityFor p.award.2 ∧ p.opinion s ≠ p.award.2 ∧ n = p.opinion s := by
  rw [← majority_iff]
  unfold Panel.minutes
  cases h : p.award with
  | mk b a => cases b <;> by_cases he : p.opinion s = a <;> simp [he, eq_comm]

theorem agrees_iff (p : Panel) (s : Seat) :
    p.minutes s = .agrees ↔ p.opinion s = p.award.2 := by
  unfold Panel.minutes
  split
  · simp_all
  · cases p.award.1 <;> simp_all

theorem signature_iff (p : Panel) (s : Seat) (signed : Bool) :
    p.signatureAllowed s signed = true ↔ signed = true ∨ p.opinion s ≠ p.award.2 := by
  simp [Panel.signatureAllowed]

theorem dissent_choices (p : Panel) (s : Seat) (h : p.opinion s ≠ p.award.2) :
    p.signatureAllowed s true = true ∧ p.signatureAllowed s false = true := by
  simp [signature_iff, h]

theorem outvoted_chair (c a : Nat) (h : c ≠ a) :
    let p : Panel := ⟨c, a, a⟩
    p.award = (.majority, a) ∧ p.minutes .chair = .mustRecord c ∧
    p.signatureAllowed .chair false = true ∧ p.signatureAllowed .chair true = true := by
  simp [Panel.minutes, Panel.opinion, signature_iff, Panel.award, h]

theorem split_three (c a b : Nat) (ha : c ≠ a) (hb : c ≠ b) (hab : a ≠ b) :
    let p : Panel := ⟨c, a, b⟩
    p.award = (.fallback, c) ∧ p.minutes .chair = .agrees ∧
    p.minutes .first = .splitDissent a ∧ p.minutes .second = .splitDissent b ∧
    p.signatureAllowed .chair false = false ∧
    p.signatureAllowed .first false = true ∧ p.signatureAllowed .second false = true := by
  simp [Panel.minutes, Panel.opinion, Panel.signatureAllowed, Panel.award,
    ha, hb, hab, Ne.symm ha, Ne.symm hb]

theorem unanimous (n : Nat) (s : Seat) :
    let p : Panel := ⟨n, n, n⟩
    p.award = (.majority, n) ∧ p.minutes s = .agrees ∧ p.signatureAllowed s false = false := by
  cases s <;> simp [Panel.award, Panel.minutes, Panel.opinion, Panel.signatureAllowed]

theorem zero_and_one_fen (c : Nat) :
    (Panel.mk c 0 0).award = (.majority, 0) ∧
    (Panel.mk c 1 1).award = (.majority, 1) := by
  simp [Panel.award]

example : (Panel.mk 1_000_000 2_000_000 2_000_000).minutes .chair = .mustRecord 1_000_000 ∧
    (Panel.mk 1_000_000 2_000_000 2_000_000).award = (.majority, 2_000_000) ∧
    (Panel.mk 1_000_000 2_000_000 2_000_000).signatureAllowed .chair false = true ∧
    (Panel.mk 1_000_000 2_000_000 3_000_000).award = (.fallback, 1_000_000) := by decide

end CnLaw.Semantics.LaborArbitrationPanel
