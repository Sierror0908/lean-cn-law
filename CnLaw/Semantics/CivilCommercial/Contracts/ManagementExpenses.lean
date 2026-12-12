import Init

/-!
《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）
第 979 条两款、第 980 条及第 984 条。见 corpus/civil_code_contracts.md。
管理他人事务、仅请求已支出的必要费用为共同前提。金额以分计，不计算损失补偿。
-/
namespace CnLaw.Semantics.ManagementExpenses

inductive Ratification where
  | absent
  | confirmed
  | confirmedWithDifferentIntent  -- 管理人另有意思表示
  deriving DecidableEq, Repr

/-- 各事实均须查明。第 980 条另行认定适用，受益额本身不能替代认定。 -/
structure Facts where
  statutoryDuty : Bool
  agreedDuty : Bool
  ratification : Ratification
  preventLoss : Bool
  matchesIntent : Bool
  intentUnlawful : Bool
  intentAgainstPublicOrderOrMorals : Bool
  art980Established : Bool
  expenses : Nat
  benefit : Nat

inductive Outcome where
  | outsideScope
  | mandateFromStart
  | ratificationException
  | full (fen : Nat)
  | limited (fen : Nat)
  | noBasisEstablished
  deriving DecidableEq, Repr

/-- 第 979 条的目的与意思要件。义务和追认在入口另查。 -/
def qualifies (f : Facts) : Bool :=
  f.preventLoss && (f.matchesIntent || f.intentUnlawful || f.intentAgainstPublicOrderOrMorals)

/-- 仅报告两条费用路径的上限。未能确认依据时不推断其他请求权消灭。 -/
def assess (f : Facts) : Outcome :=
  if f.statutoryDuty || f.agreedDuty then .outsideScope
  else match f.ratification with
    | .confirmed => .mandateFromStart
    | .confirmedWithDifferentIntent => .ratificationException
    | .absent =>
      if qualifies f then .full f.expenses
      else if f.art980Established && 0 < f.benefit then .limited (min f.expenses f.benefit)
      else .noBasisEstablished

def freeOfDuty (f : Facts) : Prop := f.statutoryDuty = false ∧ f.agreedDuty = false

theorem duty_excludes (f : Facts) (h : f.statutoryDuty = true ∨ f.agreedDuty = true) :
    assess f = .outsideScope := by
  rcases h with h | h <;> simp [assess, h]

theorem ratification_routes (f : Facts) (h : freeOfDuty f) :
    assess { f with ratification := .confirmed } = .mandateFromStart ∧
    assess { f with ratification := .confirmedWithDifferentIntent } = .ratificationException := by
  simp [assess, h.1, h.2]

theorem full_iff (f : Facts) (n : Nat) :
    assess f = .full n ↔ freeOfDuty f ∧ f.ratification = .absent ∧
      f.preventLoss = true ∧ (f.matchesIntent = true ∨ f.intentUnlawful = true ∨
      f.intentAgainstPublicOrderOrMorals = true) ∧ f.expenses = n := by
  cases hr : f.ratification <;>
    simp [assess, hr, freeOfDuty, qualifies, and_assoc, or_assoc] <;> grind

theorem limited_iff (f : Facts) (n : Nat) :
    assess f = .limited n ↔ freeOfDuty f ∧ f.ratification = .absent ∧
      qualifies f = false ∧ f.art980Established = true ∧ 0 < f.benefit ∧
      min f.expenses f.benefit = n := by
  cases hr : f.ratification <;>
    simp [assess, hr, freeOfDuty, and_assoc] <;> grind

theorem no_basis_iff (f : Facts) :
    assess f = .noBasisEstablished ↔ freeOfDuty f ∧ f.ratification = .absent ∧
      qualifies f = false ∧ (f.art980Established = false ∨ f.benefit = 0) := by
  cases hr : f.ratification <;>
    simp [assess, hr, freeOfDuty, and_assoc] <;> grind

/-- 第 980 条的上限恰为两个约束共同允许的最大金额，包括费用为零和两额相等。 -/
theorem limited_greatest (f : Facts) (n : Nat) (h : assess f = .limited n) (x : Nat) :
    x ≤ n ↔ x ≤ f.expenses ∧ x ≤ f.benefit := by
  rw [← ((limited_iff f n).mp h).2.2.2.2.2]
  omega

theorem limited_boundary (f : Facts) (n : Nat) (h : assess f = .limited n) :
    n ≤ min f.expenses f.benefit ∧
    (n < f.expenses ↔ f.benefit < f.expenses) ∧
    (n = 0 ↔ f.expenses = 0) := by
  obtain ⟨_, _, _, _, hb, he⟩ := (limited_iff f n).mp h
  omega

private def scenario : Facts :=
  ⟨false, false, .absent, true, true, false, false, false, 80000, 50000⟩

example : assess scenario = .full 80000 := by decide
example : assess { scenario with preventLoss := false, art980Established := true } =
    .limited 50000 := by decide

end CnLaw.Semantics.ManagementExpenses
