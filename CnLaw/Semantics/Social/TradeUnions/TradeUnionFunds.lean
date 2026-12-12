import CnLaw.Kernel.Basic

/-! 《工会法》（2021 年修正，2022-01-01 起施行）第 43 条第 1 款第（一）（二）项。
工资按工会法司法解释第 4 条第 2 款所指标准在外部核定。两组互斥且穷尽同一单位同月全部职工。
-/
namespace CnLaw.Semantics.TradeUnionFunds

/-- 金额以分输入。会费是会员缴纳的独立来源。 -/
structure Month where
  hasUnion : Bool
  memberWagesFen : Nat
  nonmemberWagesFen : Nat
  duesFen : Nat
  employerPaidFen : Nat

/-- 百分之一分为计算单位，保留法定比例的精确值，不预设取整规则。 -/
structure Account where
  dueHundredths : Nat
  shortfallHundredths : Nat
  duesFen : Nat
  deriving DecidableEq, Repr

/-- 未建会时本项不作判断。超额拨缴时缺口为零。 -/
def assess (m : Month) : Option Account :=
  if m.hasUnion then
    let due := (m.memberWagesFen + m.nonmemberWagesFen) * 2
    some ⟨due, due - m.employerPaidFen * 100, m.duesFen⟩
  else none

theorem none_iff (m : Month) : assess m = none ↔ m.hasUnion = false := by
  simp [assess]

theorem account_iff (m : Month) (a : Account) :
    assess m = some a ↔ m.hasUnion = true ∧
      a.dueHundredths = (m.memberWagesFen + m.nonmemberWagesFen) * 2 ∧
      a.shortfallHundredths = a.dueHundredths - m.employerPaidFen * 100 ∧
      a.duesFen = m.duesFen := by
  cases a
  simp [assess, Account.mk.injEq]
  grind

variable {m : Month} {a : Account}

theorem zero_due_iff (h : assess m = some a) :
    a.dueHundredths = 0 ↔ m.memberWagesFen = 0 ∧ m.nonmemberWagesFen = 0 := by
  rw [((account_iff m a).mp h).2.1]
  omega

theorem shortfall_iff (h : assess m = some a) :
    0 < a.shortfallHundredths ↔ m.employerPaidFen * 50 < m.memberWagesFen + m.nonmemberWagesFen := by
  obtain ⟨_, hd, hs, _⟩ := (account_iff m a).mp h
  omega

theorem covered_iff (h : assess m = some a) :
    a.shortfallHundredths = 0 ↔ m.memberWagesFen + m.nonmemberWagesFen ≤ m.employerPaidFen * 50 := by
  have := shortfall_iff h
  omega

/-- 实拨恰为会员工资的 2% 时，少拨额恰为非会员工资的 2%。 -/
theorem members_only (h : assess m = some a)
    (hp : m.employerPaidFen * 100 = m.memberWagesFen * 2) :
    a.shortfallHundredths = m.nonmemberWagesFen * 2 := by
  obtain ⟨_, hd, hs, _⟩ := (account_iff m a).mp h
  omega

theorem dues_separate (h : assess m = some a) (d : Nat) :
    assess { m with duesFen := d } = some { a with duesFen := d } := by
  exact (account_iff _ _).mpr (by
    obtain ⟨hu, hd, hs, _⟩ := (account_iff m a).mp h
    exact ⟨hu, hd, hs, rfl⟩)

theorem one_fen_more (h : assess m = some a) :
    ∃ b, assess { m with nonmemberWagesFen := m.nonmemberWagesFen + 1 } = some b ∧
      b.dueHundredths = a.dueHundredths + 2 := by
  obtain ⟨hu, hd, _⟩ := (account_iff m a).mp h
  simp [assess, hu]
  omega

theorem payment_boundary (p d : Nat) :
    assess ⟨true, p * 50, 0, d, p⟩ = some ⟨p * 100, 0, d⟩ ∧
    assess ⟨true, p * 50, 1, d, p⟩ = some ⟨p * 100 + 2, 2, d⟩ ∧
    assess ⟨true, p * 50, 50, d, p⟩ = some ⟨p * 100 + 100, 100, d⟩ := by
  simp [assess]
  omega

def sample (dues : Nat) : Month := ⟨true, 30000000, 20000000, dues, 600000⟩

theorem sample_result (d : Nat) :
    assess (sample d) = some ⟨1000000 * 100, 400000 * 100, d⟩ := by
  rw [account_iff]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · change 1000000 * 100 = (30000000 + 20000000) * 2
    decide
  · symm
    apply Nat.sub_eq_of_eq_add
    change 1000000 * 100 = 400000 * 100 + 600000 * 100
    decide

end CnLaw.Semantics.TradeUnionFunds
