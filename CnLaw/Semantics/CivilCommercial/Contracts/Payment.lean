import Init.Omega

/-!
# 《民法典》第561条：普通还款的费用、利息、本金抵充

本模块对一笔已经确定的金钱债务计算普通自愿还款的抵充，前提是当事人没有
另行约定，费用确属实现债权的有关费用，利息及本金余额均已依法确认且应当支付。
金额以整数分输入；不从约定利率自动推断合法利息，也不新增计息或费用。

第560条的多笔债务选择与本模块分别建模，不宣称两条组合的唯一通用算法。
不自动扩展至抵销，也不包括强制执行中的加倍迟延履行利息。
多付的款项仅记为本笔债务的未抵充余额，不在此决定其返还或其他抵充依据。
第561条的法定顺序仅对给付不足的情形适用；足额及超额算例是记账核对。
这些证明核验现行规则的计算实现，不主张存在立法缺陷。
-/

namespace CnLaw.Semantics.ContractPayment

/-- 第561条的三类已依法确认、应当支付的余额，单位：分。 -/
structure DebtAmounts where
  feesFen : Nat
  interestFen : Nat
  principalFen : Nat
  deriving DecidableEq, Repr

def DebtAmounts.totalFen (debt : DebtAmounts) : Nat :=
  debt.feesFen + debt.interestFen + debt.principalFen

/--
第561条第（一）至（三）项的法定顺序。自然数截断减法只用于计算前顺位
用尽后的可用付款，不对比例、利率或不足一分的金额作取整。
-/
def allocate (paymentFen : Nat) (debt : DebtAmounts) : DebtAmounts :=
  { feesFen := min paymentFen debt.feesFen
    interestFen := min (paymentFen - debt.feesFen) debt.interestFen
    principalFen := min (paymentFen - debt.feesFen - debt.interestFen) debt.principalFen }

/-- 仅在普通给付、没有另行约定且各项合法余额已经确认时，适用第561条的不足额抵充顺序。 -/
def statutoryAllocation (ordinaryTermsConfirmed : Bool) (paymentFen : Nat) (debt : DebtAmounts) :
    Option DebtAmounts :=
  if ordinaryTermsConfirmed && decide (0 < paymentFen ∧ paymentFen < debt.totalFen) then
    some (allocate paymentFen debt)
  else none

theorem statutoryAllocation_iff (confirmed : Bool) (payment : Nat) (debt paid : DebtAmounts) :
    statutoryAllocation confirmed payment debt = some paid ↔
      confirmed = true ∧ 0 < payment ∧ payment < debt.totalFen ∧ allocate payment debt = paid := by
  by_cases h₁ : payment = 0 <;> by_cases h₂ : payment < debt.totalFen <;>
    cases confirmed <;> simp_all [statutoryAllocation, Nat.pos_iff_ne_zero]

theorem statutoryAllocation_none_iff (confirmed : Bool) (payment : Nat) (debt : DebtAmounts) :
    statutoryAllocation confirmed payment debt = none ↔
      confirmed = false ∨ payment = 0 ∨ debt.totalFen ≤ payment := by
  by_cases h₁ : payment = 0 <;> by_cases h₂ : payment < debt.totalFen <;>
    cases confirmed <;> simp_all [statutoryAllocation, Nat.pos_iff_ne_zero]

/-- 零付款保留在记账层，不能触发第561条的法定顺位。 -/
example (c : Bool) (debt : DebtAmounts) : statutoryAllocation c 0 debt = none := by
  simp [statutoryAllocation]

/-- 抵充后本笔债务的余额；不包含两次付款之间可能新增的合法利息或费用。 -/
def remaining (paymentFen : Nat) (debt : DebtAmounts) : DebtAmounts :=
  let paid := allocate paymentFen debt
  { feesFen := debt.feesFen - paid.feesFen
    interestFen := debt.interestFen - paid.interestFen
    principalFen := debt.principalFen - paid.principalFen }

/-- 未用于本笔债务的付款；不直接推出应返还或抵充其他债务的法律结论。 -/
def unappliedFen (paymentFen : Nat) (debt : DebtAmounts) : Nat :=
  paymentFen - debt.totalFen

/-- 实际抵充总额恰为付款与债务总额中较小者。 -/
theorem allocation_total (paymentFen : Nat) (debt : DebtAmounts) :
    (allocate paymentFen debt).totalFen = min paymentFen debt.totalFen := by
  simp only [allocate, DebtAmounts.totalFen]
  omega

/-- 各项抵充均不超过其已确认余额。 -/
theorem allocation_bounds (paymentFen : Nat) (debt : DebtAmounts) :
    (allocate paymentFen debt).feesFen ≤ debt.feesFen ∧
    (allocate paymentFen debt).interestFen ≤ debt.interestFen ∧
    (allocate paymentFen debt).principalFen ≤ debt.principalFen := by
  simp only [allocate]
  omega

/-- 每一项的已抵充金额加剩余余额恰等于原余额。 -/
theorem component_conservation (paymentFen : Nat) (debt : DebtAmounts) :
    (allocate paymentFen debt).feesFen + (remaining paymentFen debt).feesFen = debt.feesFen ∧
    (allocate paymentFen debt).interestFen + (remaining paymentFen debt).interestFen =
      debt.interestFen ∧
    (allocate paymentFen debt).principalFen + (remaining paymentFen debt).principalFen =
      debt.principalFen := by
  simp only [remaining, allocate]
  omega

/-- 付款拆分为实际抵充和本笔未抵充余额，金额守恒。 -/
theorem payment_conservation (paymentFen : Nat) (debt : DebtAmounts) :
    (allocate paymentFen debt).totalFen + unappliedFen paymentFen debt = paymentFen := by
  rw [allocation_total]
  unfold unappliedFen
  omega

/-- 未抵充的债务总额准确反映付款后的差额。 -/
theorem remaining_total (paymentFen : Nat) (debt : DebtAmounts) :
    (remaining paymentFen debt).totalFen = debt.totalFen - paymentFen := by
  simp only [remaining, allocate, DebtAmounts.totalFen]
  omega

/-- 费用尚未清偿完毕时，利息和本金均不得抢先获得抵充。 -/
theorem fees_before_interest_and_principal (paymentFen : Nat) (debt : DebtAmounts)
    (h : (allocate paymentFen debt).feesFen < debt.feesFen) :
    (allocate paymentFen debt).interestFen = 0 ∧
    (allocate paymentFen debt).principalFen = 0 := by
  simp only [allocate] at *
  omega

/-- 利息尚未清偿完毕时，本金不得获得抵充。 -/
theorem interest_before_principal (paymentFen : Nat) (debt : DebtAmounts)
    (h : (allocate paymentFen debt).interestFen < debt.interestFen) :
    (allocate paymentFen debt).principalFen = 0 := by
  simp only [allocate] at *
  omega

/-- 本金获得正数抵充的充要条件：本金非零且付款超过费用与利息之和。 -/
theorem principal_payment_iff (paymentFen : Nat) (debt : DebtAmounts) :
    0 < (allocate paymentFen debt).principalFen ↔
      0 < debt.principalFen ∧ debt.feesFen + debt.interestFen < paymentFen := by
  simp only [allocate]
  omega

/-- 固定债务余额时，增加付款不会减少任何一项的抵充金额。 -/
theorem allocation_monotone (first second : Nat) (debt : DebtAmounts)
    (h : first ≤ second) :
    (allocate first debt).feesFen ≤ (allocate second debt).feesFen ∧
    (allocate first debt).interestFen ≤ (allocate second debt).interestFen ∧
    (allocate first debt).principalFen ≤ (allocate second debt).principalFen := by
  simp only [allocate]
  omega

/-- 固定债务余额时，增加付款不会增加任何一项的剩余余额。 -/
theorem remaining_antitone (first second : Nat) (debt : DebtAmounts)
    (h : first ≤ second) :
    (remaining second debt).feesFen ≤ (remaining first debt).feesFen ∧
    (remaining second debt).interestFen ≤ (remaining first debt).interestFen ∧
    (remaining second debt).principalFen ≤ (remaining first debt).principalFen := by
  simp only [remaining, allocate]
  omega

/-- 无新增计息、费用或余额调整时，分两次还款与合并还款的各项剩余余额相同。 -/
theorem remaining_after_split_payment (first second : Nat) (debt : DebtAmounts) :
    remaining second (remaining first debt) = remaining (first + second) debt := by
  simp only [remaining, allocate, DebtAmounts.mk.injEq]
  omega

/-- 同一静态余额下，分次付款的各项抵充之和等于合并付款的对应抵充。 -/
theorem allocation_after_split_payment (first second : Nat) (debt : DebtAmounts) :
    (allocate first debt).feesFen + (allocate second (remaining first debt)).feesFen =
      (allocate (first + second) debt).feesFen ∧
    (allocate first debt).interestFen + (allocate second (remaining first debt)).interestFen =
      (allocate (first + second) debt).interestFen ∧
    (allocate first debt).principalFen + (allocate second (remaining first debt)).principalFen =
      (allocate (first + second) debt).principalFen := by
  simp only [remaining, allocate]
  omega

/-- 分次付款产生的本笔未抵充余额也守恒，不因拆分付款重复抵充。 -/
theorem unapplied_after_split_payment (first second : Nat) (debt : DebtAmounts) :
    unappliedFen first debt + unappliedFen second (remaining first debt) =
      unappliedFen (first + second) debt := by
  simp only [unappliedFen, remaining_total]
  omega

/-- 零付款不抵充任何余额。 -/
theorem zero_payment (debt : DebtAmounts) :
    allocate 0 debt = ⟨0, 0, 0⟩ ∧ remaining 0 debt = debt := by
  cases debt
  simp [allocate, remaining]

/-- 付款达到总额后，本笔债务恰好清偿，不因多付而超额冲减。 -/
theorem full_payment (paymentFen : Nat) (debt : DebtAmounts)
    (h : debt.totalFen ≤ paymentFen) :
    allocate paymentFen debt = debt ∧ remaining paymentFen debt = ⟨0, 0, 0⟩ := by
  cases debt
  simp only [allocate, remaining, DebtAmounts.totalFen, DebtAmounts.mk.injEq] at *
  omega

/-- 费用100元、利息200元、本金1万元，付1000元仅冲减本金700元。 -/
theorem payment_example :
    allocate 100_000 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 20_000, 70_000⟩ ∧
    remaining 100_000 ⟨10_000, 20_000, 1_000_000⟩ = ⟨0, 0, 930_000⟩ := by
  decide

/-- 费用和费用加利息两道阈值前后各一分，下一顺位只获得超过阈值的部分。 -/
theorem priority_one_cent_boundaries :
    allocate 9_999 ⟨10_000, 20_000, 1_000_000⟩ = ⟨9_999, 0, 0⟩ ∧
    allocate 10_000 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 0, 0⟩ ∧
    allocate 10_001 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 1, 0⟩ ∧
    allocate 29_999 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 19_999, 0⟩ ∧
    allocate 30_000 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 20_000, 0⟩ ∧
    allocate 30_001 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 20_000, 1⟩ := by
  decide

/-- 恰好清偿和多付一分：后者仅增加本笔未抵充余额。 -/
theorem payoff_one_cent_boundary :
    allocate 1_030_000 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 20_000, 1_000_000⟩ ∧
    unappliedFen 1_030_000 ⟨10_000, 20_000, 1_000_000⟩ = 0 ∧
    allocate 1_030_001 ⟨10_000, 20_000, 1_000_000⟩ = ⟨10_000, 20_000, 1_000_000⟩ ∧
    unappliedFen 1_030_001 ⟨10_000, 20_000, 1_000_000⟩ = 1 := by
  decide

end CnLaw.Semantics.ContractPayment
