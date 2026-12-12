import CnLaw.Generated.Social.PersonalPensionWithdrawalNotice

/-!
《关于领取个人养老金有关问题的通知》（人社部发〔2025〕39号）
第四条，限 2025-09-01 起的账户状态。第三条核实结果由经办环节提供。
-/

namespace CnLaw.Semantics.PersonalPensionRecontribution

open CnLaw.Generated.PersonalPensionWithdrawalNotice

theorem provision_pinned :
    statute.effectiveDate = "2025-09-01" ∧
    sec_4.hasPath [1] = true ∧ sec_4.hasPath [2] = true ∧
    sec_1.hasPath [1, 1] = true ∧ sec_1.hasPath [1, 6] = true := by decide

/-- 第一条中除达龄以外的五项。-/
inductive OtherGround where
  | totalIncapacity | settledAbroad | medicalExpenses | unemployment | minimumLivingAllowance
  deriving DecidableEq, Repr

inductive Ground where
  | age
  | other (reason : OtherGround)
  deriving DecidableEq, Repr

/-- 领取状态记录实际据以领取的事由，不用当前年龄反推。-/
inductive Status where
  | saving
  | receiving (basis : Ground)
  deriving DecidableEq, Repr

inductive Review where
  | pending
  | noGround
  | verified (current : Ground)
  deriving DecidableEq, Repr

inductive Event where
  /-- 已向本人个人养老金资金账户实际缴入的分数，零表示没有再缴费。-/
  | contribution (fen : Nat)
  | review (result : Review)
  deriving Repr

/-- 仅处理再缴费和缴存状态下的新申领核实，不判断缴费许可或资金划转。-/
def step (s : Status) (e : Event) : Status :=
  match s, e with
  | .receiving (.other _), .contribution (_ + 1) => .saving
  | .saving, .review (.verified g) => .receiving g
  | _, _ => s

theorem age_permanent (events : List Event) :
    events.foldl step (.receiving .age) = .receiving .age := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih

theorem reset_iff (g : Ground) (fen : Nat) :
    step (.receiving g) (.contribution fen) = .saving ↔ g ≠ .age ∧ 0 < fen := by
  cases g <;> cases fen <;> simp [step]

theorem zero_unchanged (s : Status) : step s (.contribution 0) = s := by
  cases s with
  | saving => rfl
  | receiving g => cases g <;> rfl

theorem one_fen (r : OtherGround) :
    step (.receiving (.other r)) (.contribution 1) = .saving := rfl

theorem saving_contribution (fen : Nat) :
    step .saving (.contribution fen) = .saving := rfl

/-- 再缴后回到领取状态的第一步必须有新的核实通过事件，事由可以不同。-/
theorem reentry_iff (r : OtherGround) (fen : Nat) (paid : 0 < fen) (e : Event) (g : Ground) :
    step (step (.receiving (.other r)) (.contribution fen)) e = .receiving g ↔
      e = .review (.verified g) := by
  rw [(reset_iff _ _).mpr ⟨by simp, paid⟩]
  cases e with
  | contribution n => simp [step]
  | review result => cases result <;> simp [step]

theorem no_carry_over (r : OtherGround) (fen : Nat) (paid : 0 < fen) :
    let s := step (.receiving (.other r)) (.contribution fen)
    step s (.review .pending) = .saving ∧ step s (.review .noGround) = .saving := by
  rw [(reset_iff _ _).mpr ⟨by simp, paid⟩]
  exact ⟨rfl, rfl⟩

/-- 原因是低保，已退出且无其他事由。再缴 1000 元后分别考察未达标和后来达龄。-/
theorem allowance_example :
    let s := step (.receiving (.other .minimumLivingAllowance)) (.contribution 100_000)
    s = .saving ∧ step s (.review .noGround) = .saving ∧
      step s (.review (.verified .age)) = .receiving .age := by decide

end CnLaw.Semantics.PersonalPensionRecontribution
