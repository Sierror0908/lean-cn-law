import CnLaw.Kernel.Basic

/-!
《事业单位工作人员处分规定》（人社部发〔2023〕58号）第2、4–6、8、43条。
https://zsgx.mohrss.gov.cn/zsgx/htmlDocument/2024-01-10/detail_49961.html
仅核验分别定性后的执行种类与整月期限。适用版本、责任、处分轻重及余期由调用方核实。
-/
namespace CnLaw.Semantics.PublicInstitutionDiscipline

inductive Scope where
  | applicableNonManager | management | retired | otherOrUnknown
  deriving DecidableEq

inductive Kind where
  | warning | demerit | downgrade | dismissal
  deriving DecidableEq, Repr
open Kind

def months : Kind → Option Nat
  | warning => some 6
  | demerit => some 12
  | downgrade => some 24
  | dismissal => none

/-- 第4条列举顺序作为轻重顺序。异类仅报告最重种类，开除无定期。 -/
inductive Execution where
  | heaviest (kind : Kind)
  | interval (kind : Kind) (lower upper : Nat)
  deriving DecidableEq, Repr

private def strongest (first : Kind) (rest : List Kind) : Kind :=
  let xs := first :: rest
  if dismissal ∈ xs then dismissal
  else if downgrade ∈ xs then downgrade
  else if demerit ∈ xs then demerit
  else warning

/-- 列表每项对应一种需处分的行为。空表和单项不进入第8条第1款。 -/
def simultaneous (s : Scope) (xs : List Kind) : Option Execution :=
  if s ≠ .applicableNonManager then none else
  match xs with
  | a :: b :: tail =>
    match months a with
    | none => some (.heaviest dismissal)
    | some m =>
      if ∀ k ∈ b :: tail, k = a then
        some (.interval a m (min 48 (m * (tail.length + 2))))
      else some (.heaviest (strongest a (b :: tail)))
  | _ => none

theorem simultaneous_none_iff (s : Scope) (xs : List Kind) :
    simultaneous s xs = none ↔ s ≠ .applicableNonManager ∨ xs.length < 2 := by
  unfold simultaneous
  split
  · simp_all
  · split
    · split <;> simp_all <;> split <;> simp
    · cases xs with
      | nil => simp
      | cons a rest => cases rest <;> simp_all

theorem same_kind (k : Kind) (m : Nat) (h : months k = some m)
    (b : Kind) (tail : List Kind) (same : ∀ j ∈ b :: tail, j = k) :
    simultaneous .applicableNonManager (k :: b :: tail) =
      some (.interval k m (min 48 (m * (tail.length + 2)))) := by
  simp only [simultaneous, h, ne_eq, not_true_eq_false, ite_false]
  rw [ite_eq_left same]

theorem interval_bounds (k : Kind) (m n : Nat) (h : months k = some m) (hn : 2 ≤ n) :
    0 < m ∧ m ≤ min 48 (m * n) ∧ min 48 (m * n) ≤ 48 ∧
    (min 48 (m * n) = 48 ↔ 48 ≤ m * n) := by
  cases k <;> simp [months] at h <;> subst m <;> omega

theorem repeated_downgrade (tail : List Kind) (same : ∀ j ∈ tail, j = downgrade) :
    simultaneous .applicableNonManager (downgrade :: downgrade :: tail) =
      some (.interval downgrade 24 48) := by
  rw [same_kind downgrade 24 rfl _ _ (by simp; exact same)]
  have h : min 48 (24 * (tail.length + 2)) = 48 := by omega
  rw [h]

theorem three_downgrades :
    simultaneous .applicableNonManager [downgrade, downgrade, downgrade] =
      some (.interval downgrade 24 48) := by decide

theorem dismissal_controls (a b : Kind) (tail : List Kind)
    (h : dismissal ∈ a :: b :: tail) :
    simultaneous .applicableNonManager (a :: b :: tail) = some (.heaviest dismissal) := by
  cases a <;> simp [simultaneous, months, strongest] at *
  all_goals grind

theorem mixed (a b : Kind) (tail : List Kind)
    (diff : ¬ ∀ k ∈ b :: tail, k = a) :
    simultaneous .applicableNonManager (a :: b :: tail) =
      some (.heaviest (if dismissal ∈ a :: b :: tail then dismissal
        else if downgrade ∈ a :: b :: tail then downgrade
        else if demerit ∈ a :: b :: tail then demerit else warning)) := by
  cases a <;> simp only [simultaneous, months, strongest, diff] <;> simp

/-- 第8条第2款。新处分为已核定的有期处分（可含第1款合并结果）。
开除、期限不明均无可相加的月数。零余期不表示已自动解除。 -/
def subsequent (s : Scope) (remaining : Nat) (newTerm : Option Nat) : Option Nat :=
  match newTerm with
  | none => none
  | some m =>
    if s = .applicableNonManager ∧ 0 < remaining ∧ remaining ≤ 48 ∧ 6 ≤ m ∧ m ≤ 48
    then some (min 48 (remaining + m)) else none

theorem subsequent_none_iff (s : Scope) (r : Nat) (t : Option Nat) :
    subsequent s r t = none ↔ s ≠ .applicableNonManager ∨ r = 0 ∨ 48 < r ∨
      t = none ∨ ∃ m, t = some m ∧ (m < 6 ∨ 48 < m) := by
  cases t <;> simp [subsequent]
  grind

theorem subsequent_exact (r m : Nat) (hr : 0 < r) (hr' : r ≤ 48)
    (hm : 6 ≤ m) (hm' : m ≤ 48) :
    subsequent .applicableNonManager r (some m) =
      some (if r + m < 48 then r + m else 48) ∧
    (subsequent .applicableNonManager r (some m) = some 48 ↔ 48 ≤ r + m) := by
  simp [subsequent, hr, hr', hm, hm']
  split <;> omega

theorem thirty_plus_downgrade :
    subsequent .applicableNonManager 30 (months downgrade) = some 48 := by decide

end CnLaw.Semantics.PublicInstitutionDiscipline
