import CnLaw.Generated.Social.WorkInjuryRegulationArticle34
import Std.Tactic

/-! Article 34, Work Injury Insurance Regulations (2010 amendment, effective 2011-01-01).
The worker's work injury is established. Care dependency is distinct from disability grade. -/
namespace CnLaw.Semantics.WorkInjuryLivingCare

inductive Dependency where
  | partialCare | substantial | complete
  deriving DecidableEq, Repr

def Dependency.rank : Dependency → Nat
  | .partialCare => 1
  | .substantial => 2
  | .complete => 3

/-- Numerator over ten. The wage is in fen, so no rounding is needed. -/
def Dependency.tenths : Dependency → Nat
  | .partialCare => 3
  | .substantial => 4
  | .complete => 5

structure Facts where
  disabilityGraded : Option Bool
  /-- Whether the work capacity appraisal committee has confirmed the need for care. -/
  careConfirmed : Option Bool
  dependency : Option Dependency
  /-- Prior year's average monthly employee wage in the pooling area, in fen. -/
  averageFen : Option Nat
  deriving DecidableEq, Repr

/-- Monthly amount payable by the work injury insurance fund, in tenths of a fen.
Missing affirmative evidence or a zero wage base leaves the calculation pending. -/
def monthlyFundTenthsFen (f : Facts) : Option Nat :=
  match f.disabilityGraded, f.careConfirmed, f.dependency, f.averageFen with
  | some true, some true, some d, some (w + 1) => some ((w + 1) * d.tenths)
  | _, _, _, _ => none

theorem source_paths :
    Generated.WorkInjuryRegulationArticle34.sec_34.hasPath [1] = true ∧
    Generated.WorkInjuryRegulationArticle34.sec_34.hasPath [2] = true ∧
    Generated.WorkInjuryRegulationArticle34.sec_34.hasPath [3] = false := by decide

theorem payable_iff (f : Facts) (amount : Nat) :
    monthlyFundTenthsFen f = some amount ↔
      f.disabilityGraded = some true ∧ f.careConfirmed = some true ∧
      ∃ d w, f.dependency = some d ∧ f.averageFen = some w ∧
        0 < w ∧ amount = w * d.tenths := by
  unfold monthlyFundTenthsFen
  split
  · simp_all [eq_comm]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hg, hc, d, _ | w, hd, hw, hp, _⟩
    · exact Nat.lt_irrefl 0 hp
    · exact h d w hg hc hd hw

theorem pending_iff (f : Facts) :
    monthlyFundTenthsFen f = none ↔
      f.disabilityGraded ≠ some true ∨ f.careConfirmed ≠ some true ∨
      f.dependency = none ∨ f.averageFen = none ∨ f.averageFen = some 0 := by
  unfold monthlyFundTenthsFen
  split
  · simp_all
  · rename_i h
    simp only [true_iff]
    by_cases hg : f.disabilityGraded = some true
    · by_cases hc : f.careConfirmed = some true
      · cases hd : f.dependency with
        | none => simp
        | some d =>
          match hw : f.averageFen with
          | none | some 0 => simp
          | some (w + 1) => exact False.elim (h d w hg hc hd hw)
      · simp [hc]
    · simp [hg]

def confirmed (d : Dependency) (w : Nat) : Facts :=
  ⟨some true, some true, some d, some w⟩

theorem confirmed_amount (d : Dependency) (w : Nat) (hw : 0 < w) :
    monthlyFundTenthsFen (confirmed d w) = some (w * d.tenths) :=
  (payable_iff _ _).mpr ⟨rfl, rfl, d, w, rfl, rfl, hw, rfl⟩

theorem three_rates (w : Nat) (hw : 0 < w) :
    monthlyFundTenthsFen (confirmed .complete w) = some (w * 5) ∧
    monthlyFundTenthsFen (confirmed .substantial w) = some (w * 4) ∧
    monthlyFundTenthsFen (confirmed .partialCare w) = some (w * 3) :=
  ⟨confirmed_amount _ _ hw, confirmed_amount _ _ hw, confirmed_amount _ _ hw⟩

/-- Holds with either input fixed and also when both increase. -/
theorem payment_mono (d e : Dependency) (w v a b : Nat)
    (hd : d.rank ≤ e.rank) (hw : w ≤ v)
    (ha : monthlyFundTenthsFen (confirmed d w) = some a)
    (hb : monthlyFundTenthsFen (confirmed e v) = some b) : a ≤ b := by
  have hr : d.tenths ≤ e.tenths := by
    cases d <;> cases e <;> simp_all [Dependency.rank, Dependency.tenths]
  rw [payable_iff] at ha hb
  simp [confirmed] at ha hb
  rw [ha.2, hb.2]
  exact Nat.mul_le_mul hw hr

theorem zero_pending (d : Dependency) :
    monthlyFundTenthsFen (confirmed d 0) = none := rfl

theorem one_fen (d : Dependency) :
    monthlyFundTenthsFen (confirmed d 1) = some d.tenths := by
  rw [confirmed_amount d 1 (by decide), Nat.one_mul]

theorem monthly_examples :
    monthlyFundTenthsFen (confirmed .complete 900000) = some (450000 * 10) ∧
    monthlyFundTenthsFen (confirmed .substantial 900000) = some (360000 * 10) ∧
    monthlyFundTenthsFen (confirmed .partialCare 900000) = some (270000 * 10) ∧
    monthlyFundTenthsFen { confirmed .substantial 900000 with careConfirmed := none } = none := by
  decide

end CnLaw.Semantics.WorkInjuryLivingCare
