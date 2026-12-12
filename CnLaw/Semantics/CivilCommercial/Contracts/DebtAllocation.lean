import Init.Omega

/-!
# 《民法典》第560条：两笔金钱债务的清偿抵充

这是普通自愿还款的两债有限模型，不是任意数量债务的通用求解器。
同一债权人、债务种类相同、债务及余额有效等适用事实须由外部确认。
法定入口要求实际给付为正，且确有两笔正余额待清偿债务。
`Instruction` 表示已确认的清偿指示状态；有其他约定或事实未核实时返回待判断，
不能忽略约定而直接套用法定顺序。`designatedFirst` / `designatedSecond` 表示
无优先约定且债务人在清偿时已合法指定对应债务。
指定分支只接受付款不超过所指定债务余额的情形；超出时返回待判断，
不擅自决定剩余付款如何抵充另一笔债务。

无指定的法定分支仅处理两债均已到期、担保程度与负担轻重可比较且已经确认的情形。
优先等级不是对担保价值、法律负担或日期的自动认定：较小的 `securityOrder`
表示更缺乏担保，较小的 `burdenOrder` 表示负担更重，较小的 `dueOrder` 表示到期更早。
所有等级相同时按债务余额比例分配；不能用任意编号打破同顺位。

输入金额是整数分，输出金额是 `firstNum / denominator`、`secondNum / denominator` 分。
共同分母始终正，保留分以下精确比例，不擅自规定实际支付尾差的归属。
第560条的法定抵充以给付不足为前提。算术层也可核对足额与超额付款；
多出的金额只作为未抵充余额，不从这里推出其返还依据。
本模块与第561条的单债本息费用模型分别验证，不声明两者在所有场景的唯一组合算法；
不覆盖强制执行或自动决定合同编通则解释第56条下法院是否参照适用于抵销。
这是现行规则的实现核验，不登记法律缺陷或修法主张。
-/

namespace CnLaw.Semantics.ContractDebtAllocation

structure PriorityKey where
  securityOrder : Nat
  burdenOrder : Nat
  dueOrder : Nat
  deriving DecidableEq, Repr

inductive DebtOrder where
  | first
  | second
  | proportional
  deriving DecidableEq, Repr

/-- 第560条第2款；调用者已确认两债到期及三个比较维度。 -/
def statutoryOrder (a b : PriorityKey) : DebtOrder :=
  if a.securityOrder < b.securityOrder then .first
  else if b.securityOrder < a.securityOrder then .second
  else if a.burdenOrder < b.burdenOrder then .first
  else if b.burdenOrder < a.burdenOrder then .second
  else if a.dueOrder < b.dueOrder then .first
  else if b.dueOrder < a.dueOrder then .second
  else .proportional

inductive Instruction where
  | otherAgreement
  | designatedFirst
  | designatedSecond
  | unspecified
  | unverified
  deriving DecidableEq, Repr

/-- 有其他约定时交回约定审查；本模块不推断该约定的内容、效力或分配结果。 -/
def route (ordinaryCaseConfirmed : Bool) (instruction : Instruction)
    (dueAndRanksConfirmed : Bool) (a b : PriorityKey) : Option DebtOrder :=
  if !ordinaryCaseConfirmed then none
  else match instruction with
    | .otherAgreement | .unverified => none
    | .designatedFirst => some .first
    | .designatedSecond => some .second
    | .unspecified => if dueAndRanksConfirmed then some (statutoryOrder a b) else none

structure ExactAllocation where
  firstNum : Nat
  secondNum : Nat
  denominator : Nat
  unappliedFen : Nat
  deriving DecidableEq, Repr

/-- 经确认的两债顺位下抵充；金额单位为分，比例输出保留共同分母。 -/
def allocate (order : DebtOrder) (paymentFen debt1Fen debt2Fen : Nat) : ExactAllocation :=
  match order with
  | .first =>
    let first := min paymentFen debt1Fen
    let second := min (paymentFen - first) debt2Fen
    ⟨first, second, 1, paymentFen - (debt1Fen + debt2Fen)⟩
  | .second =>
    let second := min paymentFen debt2Fen
    let first := min (paymentFen - second) debt1Fen
    ⟨first, second, 1, paymentFen - (debt1Fen + debt2Fen)⟩
  | .proportional =>
    let total := debt1Fen + debt2Fen
    let paid := min paymentFen total
    ⟨paid * debt1Fen, paid * debt2Fen, if total = 0 then 1 else total,
      paymentFen - total⟩

/-- 面向调用者的入口：未确认的法律适用分支不会产出金额分配。 -/
def allocationFor (ordinaryCaseConfirmed : Bool) (instruction : Instruction)
    (dueAndRanksConfirmed : Bool) (a b : PriorityKey)
    (paymentFen debt1Fen debt2Fen : Nat) : Option ExactAllocation :=
  let designationFits := match instruction with
    | .designatedFirst => decide (paymentFen ≤ debt1Fen)
    | .designatedSecond => decide (paymentFen ≤ debt2Fen)
    | _ => true
  if paymentFen = 0 ∨ debt1Fen = 0 ∨ debt2Fen = 0 ∨ debt1Fen + debt2Fen ≤ paymentFen ∨ !designationFits then none
  else (route ordinaryCaseConfirmed instruction dueAndRanksConfirmed a b).map
    (fun order => allocate order paymentFen debt1Fen debt2Fen)

/-- 两债入口恰在部分给付、适用事实已确认，并具有效指定或可判定的法定顺位时返回分配。 -/
theorem allocationFor_supported_iff (ordinary : Bool) (i : Instruction) (ranks : Bool)
    (a b : PriorityKey) (p d₁ d₂ : Nat) :
    (allocationFor ordinary i ranks a b p d₁ d₂).isSome = true ↔
      0 < p ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ p < d₁ + d₂ ∧ ordinary = true ∧
        (match i with
         | .designatedFirst => p ≤ d₁
         | .designatedSecond => p ≤ d₂
         | .unspecified => ranks = true
         | .otherAgreement | .unverified => False) := by
  cases ordinary <;> cases i <;> cases ranks <;>
    simp [allocationFor, route, apply_ite, Nat.not_le, Nat.pos_iff_ne_zero, and_comm, and_assoc]

/-- 零付款不会启动任何两债抵充路径。 -/
example (c r : Bool) (i : Instruction) (a b : PriorityKey) (x y : Nat) :
    allocationFor c i r a b 0 x y = none := by simp [allocationFor]

/-- 任一债务已清偿时，不再调用两债法定抵充规则。 -/
example (i : Instruction) (a b : PriorityKey) (p n : Nat) :
    allocationFor true i true a b p 0 n = none ∧ allocationFor true i true a b p n 0 = none := by
  simp [allocationFor]

theorem agreement_requires_review (confirmed dueConfirmed : Bool) (a b : PriorityKey) :
    route confirmed .otherAgreement dueConfirmed a b = none := by
  cases confirmed <;> rfl

theorem unconfirmed_case_requires_review (instruction : Instruction)
    (dueConfirmed : Bool) (a b : PriorityKey) :
    route false instruction dueConfirmed a b = none := rfl

theorem unconfirmed_statutory_order_requires_review (a b : PriorityKey) :
    route true .unspecified false a b = none := rfl

/-- 合法指定在本模块的法定顺序之前适用，不由排序结果覆盖。 -/
theorem designation_overrides_statutory_order (dueConfirmed : Bool) (a b : PriorityKey) :
    route true .designatedFirst dueConfirmed a b = some .first ∧
    route true .designatedSecond dueConfirmed a b = some .second := by
  exact ⟨rfl, rfl⟩

/-- 超过指定债务余额的付款需要另行确认余款的清偿指示，不能自动溢流到另一债务。 -/
theorem designation_excess_requires_review (dueConfirmed : Bool) (a b : PriorityKey)
    (p d1 d2 : Nat) :
    (d1 < p → allocationFor true .designatedFirst dueConfirmed a b p d1 d2 = none) ∧
    (d2 < p → allocationFor true .designatedSecond dueConfirmed a b p d1 d2 = none) := by
  constructor
  · intro h
    simp [allocationFor, show ¬p ≤ d1 by omega]
  · intro h
    simp [allocationFor, show ¬p ≤ d2 by omega]

theorem less_security_first (a b : PriorityKey) (h : a.securityOrder < b.securityOrder) :
    statutoryOrder a b = .first := by
  simp [statutoryOrder, h]

theorem heavier_burden_first (a b : PriorityKey)
    (hs : a.securityOrder = b.securityOrder) (hb : a.burdenOrder < b.burdenOrder) :
    statutoryOrder a b = .first := by
  simp [statutoryOrder, hs, hb]

theorem earlier_due_first (a b : PriorityKey)
    (hs : a.securityOrder = b.securityOrder) (hb : a.burdenOrder = b.burdenOrder)
    (hd : a.dueOrder < b.dueOrder) : statutoryOrder a b = .first := by
  simp [statutoryOrder, hs, hb, hd]

theorem equal_priority_is_proportional (a : PriorityKey) :
    statutoryOrder a a = .proportional := by
  simp [statutoryOrder]

/-- 未指定且三个等级均确认时，路由恰好采用法定比较结果。 -/
theorem confirmed_statutory_route (a b : PriorityKey) :
    route true .unspecified true a b = some (statutoryOrder a b) := rfl

theorem allocation_denominator_positive (order : DebtOrder) (p a b : Nat) :
    0 < (allocate order p a b).denominator := by
  cases order <;> simp [allocate]
  split <;> omega

/-- 零余额不产生零分母或虚构冲减额；所有付款保留为未抵充余额。 -/
theorem zero_balances_leave_payment_unapplied (order : DebtOrder) (p : Nat) :
    allocate order p 0 0 = ⟨0, 0, 1, p⟩ := by
  cases order <;> simp [allocate]

/-- 两债实际冲减总和恰为付款与总余额较小者，以下等式在共同分母下成立。 -/
theorem allocation_conserved (order : DebtOrder) (p a b : Nat) :
    (allocate order p a b).firstNum + (allocate order p a b).secondNum =
      min p (a + b) * (allocate order p a b).denominator := by
  cases order with
  | first => simp [allocate]; omega
  | second => simp [allocate]; omega
  | proportional =>
    simp only [allocate]
    split
    · rename_i h
      simp [h]
    · exact (Nat.mul_add _ _ _).symm

/-- 计入未抵充余额后，所有付款均有去向；不把多付款计为债务已消灭额。 -/
theorem payment_accounted_for (order : DebtOrder) (p a b : Nat) :
    (allocate order p a b).firstNum + (allocate order p a b).secondNum +
        (allocate order p a b).unappliedFen * (allocate order p a b).denominator =
      p * (allocate order p a b).denominator := by
  rw [allocation_conserved, ← Nat.add_mul]
  have h : min p (a + b) + (allocate order p a b).unappliedFen = p := by
    cases order <;> simp [allocate] <;> omega
  rw [h]

theorem allocation_no_overpayment (order : DebtOrder) (p a b : Nat) :
    (allocate order p a b).firstNum ≤ a * (allocate order p a b).denominator ∧
    (allocate order p a b).secondNum ≤ b * (allocate order p a b).denominator := by
  cases order with
  | first => simp [allocate]; omega
  | second => simp [allocate]; omega
  | proportional =>
    simp only [allocate]
    split
    · rename_i h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb]
    · constructor
      · simpa [Nat.mul_comm] using Nat.mul_le_mul_right a (Nat.min_le_right p (a + b))
      · simpa [Nat.mul_comm] using Nat.mul_le_mul_right b (Nat.min_le_right p (a + b))

theorem first_priority_not_bypassed (p a b : Nat)
    (h : (allocate .first p a b).firstNum < a) :
    (allocate .first p a b).secondNum = 0 := by
  simp [allocate] at *
  omega

theorem second_priority_not_bypassed (p a b : Nat)
    (h : (allocate .second p a b).secondNum < b) :
    (allocate .second p a b).firstNum = 0 := by
  simp [allocate] at *
  omega

/-- 固定两债余额及顺位时，增加付款不会降低任一债项的精确冲减额。 -/
theorem allocation_monotone_payment (order : DebtOrder) (p q a b : Nat) (h : p ≤ q) :
    (allocate order p a b).firstNum ≤ (allocate order q a b).firstNum ∧
    (allocate order p a b).secondNum ≤ (allocate order q a b).secondNum ∧
    (allocate order p a b).denominator = (allocate order q a b).denominator := by
  cases order with
  | first => simp [allocate]; omega
  | second => simp [allocate]; omega
  | proportional =>
    simp only [allocate]
    have hm : min p (a + b) ≤ min q (a + b) := by omega
    exact ⟨Nat.mul_le_mul_right a hm, Nat.mul_le_mul_right b hm, True.intro⟩

/-- 同顺位交换债务列的次序只交换输出，不会优待先列出的债务。 -/
theorem proportional_swap (p a b : Nat) :
    (allocate .proportional p a b).firstNum = (allocate .proportional p b a).secondNum ∧
    (allocate .proportional p a b).secondNum = (allocate .proportional p b a).firstNum ∧
    (allocate .proportional p a b).denominator =
      (allocate .proportional p b a).denominator := by
  simp [allocate, Nat.add_comm]

/-- 交叉相乘核验同顺位两债始终保持债务比例；零余额项也得到零分配。 -/
theorem proportional_ratio (p a b : Nat) :
    (allocate .proportional p a b).firstNum * b =
      (allocate .proportional p a b).secondNum * a := by
  simp [allocate, Nat.mul_comm, Nat.mul_left_comm]

/-- 6000元、4000元同顺位债务，付3000元：分别精确冲减1800元、1200元。 -/
theorem proportional_ordinary_example :
    (allocate .proportional 300_000 600_000 400_000).firstNum =
      180_000 * (allocate .proportional 300_000 600_000 400_000).denominator ∧
    (allocate .proportional 300_000 600_000 400_000).secondNum =
      120_000 * (allocate .proportional 300_000 600_000 400_000).denominator := by
  decide

/-- 付1分，债务余额1分、2分且同顺位：精确输出1/3分、2/3分，而非各自向下取整。 -/
theorem fractional_fen_preserved :
    allocate .proportional 1 1 2 = ⟨1, 2, 3, 0⟩ ∧
    (1 / 3 : Nat) + 2 / 3 < 1 := by
  decide

/-- 较少担保优先于较重负担，较重负担优先于更早到期；完全相同才比例分配。 -/
theorem priority_dimension_examples :
    statutoryOrder ⟨0, 9, 9⟩ ⟨1, 0, 0⟩ = .first ∧
    statutoryOrder ⟨1, 2, 0⟩ ⟨1, 1, 9⟩ = .second ∧
    statutoryOrder ⟨1, 2, 3⟩ ⟨1, 2, 4⟩ = .first ∧
    statutoryOrder ⟨1, 2, 3⟩ ⟨1, 2, 3⟩ = .proportional := by
  decide

/-- 同一付款：合法指定可产生与法定排序不同的结果；未知排序不给出自动分配。 -/
theorem designation_and_review_examples :
    allocationFor true .designatedSecond false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 100 100 100 =
      some ⟨0, 100, 1, 0⟩ ∧
    allocationFor true .unspecified true ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 100 100 100 =
      some ⟨100, 0, 1, 0⟩ ∧
    allocationFor true .unspecified false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 100 100 100 = none := by
  decide

end CnLaw.Semantics.ContractDebtAllocation
