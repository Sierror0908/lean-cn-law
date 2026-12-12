import CnLaw.Kernel.Basic

/-!
# 非因本人原因调动后的经济补偿工作年限

《劳动合同法实施条例》第十条及劳动争议司法解释（一）第四十六条第一款的交集。
仅处理一次调动、两段已核实且不重叠的正整数月工龄。零月、零头未核清或部分支付待核。
不推断调动原因，不计算补偿金额、折算或封顶，不处理赔偿金或劳动者主动解除。
-/

namespace CnLaw.Semantics.LaborTransferService

inductive PriorPayment where
  | unpaid
  | fullyPaid
  deriving DecidableEq, Repr

structure Facts where
  /-- 已认定非因本人原因被安排至新单位，含第四十六条第二款所列情形。 -/
  transferred : Option Bool
  /-- 新单位提出并依法解除或终止。 -/
  employerExit : Option Bool
  compensationDue : Option Bool
  formerMonths : Option Nat
  currentMonths : Option Nat
  /-- 仅就原单位相应工作期间的经济补偿分类。部分支付或不明均填 none。 -/
  payment : Option PriorPayment

/-- 共同事实齐备。缺失的月份用零测试，不能作为有效工龄参与计算。 -/
def eligible (f : Facts) : Bool :=
  f.transferred == some true && f.employerExit == some true &&
  f.compensationDue == some true && f.formerMonths.getD 0 > 0 &&
  f.currentMonths.getD 0 > 0

/-- 实施条例第十条。none 表示待核或超出范围，不表示零工龄。 -/
def serviceMonths (f : Facts) : Option Nat :=
  if eligible f then
    f.payment.map fun
      | .unpaid => f.formerMonths.getD 0 + f.currentMonths.getD 0
      | .fullyPaid => f.currentMonths.getD 0
  else none

/-- 第四十六条第一款在本范围内应予支持的合并月数。none 不推断法院驳回。 -/
def supportedMonths (f : Facts) (requested : Option Bool) : Option Nat :=
  if requested = some true ∧ f.payment = some .unpaid then serviceMonths f else none

theorem service_none_iff (f : Facts) :
    serviceMonths f = none ↔
      f.transferred ≠ some true ∨ f.employerExit ≠ some true ∨
      f.compensationDue ≠ some true ∨ f.formerMonths.getD 0 = 0 ∨
      f.currentMonths.getD 0 = 0 ∨ f.payment = none := by
  simp [serviceMonths, eligible, ite_eq_right_iff]
  grind

theorem unpaid_combines (f : Facts) (h : eligible f = true) (p : f.payment = some .unpaid) :
    serviceMonths f = some (f.formerMonths.getD 0 + f.currentMonths.getD 0) := by
  simp [serviceMonths, h, p]

theorem paid_excludes_former (f : Facts) (h : eligible f = true)
    (p : f.payment = some .fullyPaid) :
    serviceMonths f = some (f.currentMonths.getD 0) := by
  simp [serviceMonths, h, p]

theorem former_counted_once (f : Facts) (h : eligible f = true) :
    serviceMonths { f with payment := some .unpaid } =
      (serviceMonths { f with payment := some .fullyPaid }).map (f.formerMonths.getD 0 + ·) ∧
    serviceMonths { f with payment := some .unpaid } ≠
      serviceMonths { f with payment := some .fullyPaid } := by
  have pos : 0 < f.formerMonths.getD 0 := by
    simp [eligible] at h
    exact h.1.2
  simp [serviceMonths, eligible] at h ⊢
  simp [h, Nat.ne_of_gt pos]

theorem supported_none_iff (f : Facts) (r : Option Bool) :
    supportedMonths f r = none ↔
      r ≠ some true ∨ f.payment ≠ some .unpaid ∨ eligible f = false := by
  by_cases hp : f.payment = some .unpaid
  · simp [supportedMonths, hp, serviceMonths, ite_eq_right_iff]
    grind
  · simp [supportedMonths, hp]

theorem requested_unpaid_supported (f : Facts) (h : eligible f = true)
    (p : f.payment = some .unpaid) :
    supportedMonths f (some true) =
      some (f.formerMonths.getD 0 + f.currentMonths.getD 0) := by
  simp [supportedMonths, p, unpaid_combines f h p]

private def transferExample (p : PriorPayment) : Facts :=
  ⟨some true, some true, some true, some (8 * 12), some (4 * 12), some p⟩

theorem eight_plus_four :
    serviceMonths (transferExample .unpaid) = some (12 * 12) ∧
    supportedMonths (transferExample .unpaid) (some true) = some (12 * 12) ∧
    serviceMonths (transferExample .fullyPaid) = some (4 * 12) := by
  decide

end CnLaw.Semantics.LaborTransferService
