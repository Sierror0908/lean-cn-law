import Lean

/-!
# 工程项目欠薪的先行垫付与清偿

《保障农民工工资支付条例》（国务院令第 724 号，2020 年 5 月 1 日起施行）
第 29 条第 2 款与第 30 条第 3 款。金额为同一项目相关欠薪的整数分。
本模块接收已核定的适用事实和金额，不认定证据或工程结算口径。
-/

namespace CnLaw.Semantics.ConstructionWageAdvance

inductive OwnerDecision where
  | needsReview
  | notTriggered
  /-- 应垫付额及假定足额垫付后仍未覆盖的欠薪，不是支付凭证。 -/
  | advance (dueFen uncoveredFen : Nat)
  deriving DecidableEq, Repr

inductive ContractorDecision where
  | needsReview
  | notTriggered
  /-- 应先行清偿的工资，然后才依法追偿。不核定追偿额或追偿结果。 -/
  | clearThenSeekRecourse (dueFen : Nat)
  deriving DecidableEq, Repr

/-- `ownerDelayCausedArrears` 核定的是欠薪由建设单位未按合同约定及时拨付
工程款导致，而非仅核定拨款迟延。欠薪额和未结清工程款均对应同一工程。
已知欠薪为零或要件不成立时，不触发本款。其余缺失事实不视为零或否。 -/
def assessArt29 (ownerDelayCausedArrears : Option Bool)
    (wagesFen unsettledFen : Option Nat) : OwnerDecision :=
  match wagesFen, ownerDelayCausedArrears with
  | some 0, _ | _, some false => .notTriggered
  | some (n + 1), some true =>
    match unsettledFen with
    | none => .needsReview
    | some balance =>
      let due := min (n + 1) balance
      .advance due (n + 1 - due)
  | _, _ => .needsReview

/-- `subcontractorDefault` 核定的是分包单位拖欠其招用的农民工工资。
本款只用该欠薪金额，不使用建设单位的工程款余额或欠薪原因。
不处理第 30 条第 4 款的转包情形。 -/
def assessArt30 (subcontractorDefault : Option Bool)
    (wagesFen : Option Nat) : ContractorDecision :=
  match wagesFen, subcontractorDefault with
  | some 0, _ | _, some false => .notTriggered
  | some (n + 1), some true => .clearThenSeekRecourse (n + 1)
  | _, _ => .needsReview

theorem art29_no_wages (cause : Option Bool) (balance : Option Nat) :
    assessArt29 cause (some 0) balance = .notTriggered := rfl

theorem art29_cause_ruled_out (wages balance : Option Nat) :
    assessArt29 (some false) wages balance = .notTriggered := by
  rcases wages with _ | (_ | n) <;> rfl

theorem art29_needs_review_iff (cause : Option Bool) (wages balance : Option Nat) :
    assessArt29 cause wages balance = .needsReview ↔
      cause ≠ some false ∧ wages ≠ some 0 ∧
        (cause = none ∨ wages = none ∨ balance = none) := by
  rcases wages with _ | (_ | n) <;> rcases cause with _ | (_ | _) <;>
    cases balance <;> simp [assessArt29]

theorem art29_calculation (wages balance : Nat) (positive : 0 < wages) :
    assessArt29 (some true) (some wages) (some balance) =
      .advance (min wages balance) (wages - min wages balance) := by
  cases wages with
  | zero => omega
  | succ n => rfl

theorem art29_bounded_and_conserves (wages balance : Nat) (positive : 0 < wages) :
    ∃ due uncovered,
      assessArt29 (some true) (some wages) (some balance) = .advance due uncovered ∧
      due ≤ balance ∧ due ≤ wages ∧ due + uncovered = wages := by
  refine ⟨min wages balance, wages - min wages balance, art29_calculation wages balance positive,
    Nat.min_le_right .., Nat.min_le_left .., ?_⟩
  omega

theorem art29_balance_shortfall (wages balance : Nat) (short : balance < wages) :
    assessArt29 (some true) (some wages) (some balance) = .advance balance (wages - balance) ∧
      0 < wages - balance := by
  rw [art29_calculation wages balance (by omega), Nat.min_eq_right (by omega)]
  exact ⟨rfl, by omega⟩

theorem art29_balance_covers (wages balance : Nat) (positive : 0 < wages) (enough : wages ≤ balance) :
    assessArt29 (some true) (some wages) (some balance) = .advance wages 0 := by
  rw [art29_calculation wages balance positive, Nat.min_eq_left enough, Nat.sub_self]

theorem art29_zero_balance (wages : Nat) (positive : 0 < wages) :
    assessArt29 (some true) (some wages) (some 0) = .advance 0 wages := by
  rw [art29_calculation wages 0 positive, Nat.min_zero, Nat.sub_zero]

theorem art29_one_fen_boundary (balance : Nat) (positive : 0 < balance) :
    assessArt29 (some true) (some balance) (some balance) = .advance balance 0 ∧
    assessArt29 (some true) (some (balance + 1)) (some balance) = .advance balance 1 := by
  refine ⟨art29_balance_covers balance balance positive (Nat.le_refl _), ?_⟩
  have h := (art29_balance_shortfall (balance + 1) balance (by omega)).1
  simpa using h

theorem art30_no_wages (default : Option Bool) :
    assessArt30 default (some 0) = .notTriggered := rfl

theorem art30_default_ruled_out (wages : Option Nat) :
    assessArt30 (some false) wages = .notTriggered := by
  rcases wages with _ | (_ | n) <;> rfl

theorem art30_needs_review_iff (default : Option Bool) (wages : Option Nat) :
    assessArt30 default wages = .needsReview ↔
      default ≠ some false ∧ wages ≠ some 0 ∧ (default = none ∨ wages = none) := by
  rcases wages with _ | (_ | n) <;> rcases default with _ | (_ | _) <;> simp [assessArt30]

theorem art30_clears_full_wages (wages : Nat) (positive : 0 < wages) :
    assessArt30 (some true) (some wages) = .clearThenSeekRecourse wages := by
  cases wages with
  | zero => omega
  | succ n => rfl

theorem acceptance :
    assessArt29 (some true) (some 10_000_000) (some 6_000_000) = .advance 6_000_000 4_000_000 ∧
    assessArt29 (some true) (some 10_000_000) (some 12_000_000) = .advance 10_000_000 0 ∧
    assessArt30 (some true) (some 10_000_000) = .clearThenSeekRecourse 10_000_000 ∧
    assessArt29 none (some 10_000_000) (some 6_000_000) = .needsReview ∧
    assessArt30 none (some 10_000_000) = .needsReview := by decide

end CnLaw.Semantics.ConstructionWageAdvance
