import Std

/-! 《企业年金基金管理办法》（2015 年修订）第 56 条。
每行是一户一个月合并后的管理费（分）。账户性质、合同授权及适用版本由外部核实。 -/
namespace CnLaw.Semantics.AnnuityAccountFee

inductive Account where
  | ordinary
  | retained
  | retired
  deriving DecidableEq

inductive Payment where
  | establishingEnterpriseSeparately
  | beneficiaryOwnAccount
  deriving DecidableEq

structure Charge where
  account : Account
  contractAllowsDeduction : Bool
  payment : Payment
  fen : Nat

def limitFen : Nat := 500

/-- 仅核验法条允许的路径，不判断合同是否另行指定了具体付款义务。 -/
def accepts (c : Charge) : Bool :=
  decide (c.fen ≤ limitFen) &&
    match c.payment with
    | .establishingEnterpriseSeparately => true
    | .beneficiaryOwnAccount => c.contractAllowsDeduction && c.account != .ordinary

theorem enterprise_iff (a : Account) (b : Bool) (n : Nat) :
    accepts ⟨a, b, .establishingEnterpriseSeparately, n⟩ = true ↔ n ≤ 500 := by
  simp [accepts] <;> simp [limitFen]

theorem deduction_iff (a : Account) (b : Bool) (n : Nat) :
    accepts ⟨a, b, .beneficiaryOwnAccount, n⟩ = true ↔
      n ≤ 500 ∧ b = true ∧ (a = .retained ∨ a = .retired) := by
  cases a <;> simp [accepts] <;> simp [limitFen]

theorem accepted_bound (c : Charge) (h : accepts c = true) : c.fen ≤ limitFen :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

def ceilingFen (accounts months : Nat) := accounts * months * limitFen

theorem over_limit_rejects (cs : List Charge) (c : Charge) (mem : c ∈ cs)
    (over : 500 < c.fen) : cs.all accepts = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_le_of_lt over (accepted_bound c (List.all_eq_true.mp h c mem))

theorem total_bound (cs : List Charge) (ok : cs.all accepts = true) :
    (cs.map Charge.fen).sum ≤ cs.length * limitFen := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (accepted_bound c ok.1) (ih ok.2)

theorem full_period_bound (cs : List Charge) (accounts months : Nat)
    (size : cs.length = accounts * months) (ok : cs.all accepts = true) :
    (cs.map Charge.fen).sum ≤ ceilingFen accounts months := by
  simpa [size, ceilingFen] using total_bound cs ok

/-- 每户月都取上限，普通账户由建计划企业另缴。 -/
def ordinaryAt (n : Nat) : Charge := ⟨.ordinary, false, .establishingEnterpriseSeparately, n⟩

theorem attainable (accounts months : Nat) :
    let cs := List.replicate (accounts * months) (ordinaryAt 500)
    cs.all accepts = true ∧ (cs.map Charge.fen).sum = ceilingFen accounts months := by
  simp [ordinaryAt, enterprise_iff, ceilingFen, limitFen]

example : ceilingFen 100 12 = 600000 := by decide
example : let cs := [ordinaryAt 501, ordinaryAt 499]
          (cs.map Charge.fen).sum = ceilingFen 2 1 ∧ cs.all accepts = false := by decide

end CnLaw.Semantics.AnnuityAccountFee
