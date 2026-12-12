/-!
# 《民法典》第586—588条：违约定金的限额、本金拆分与救济择一

本模块仅在主合同有效、款项已依法认定为普通违约定金，且第587条定金罚则的
适用条件已经确定时计算金额。实际交付额不是预付款或押金，也不再以原约定额封顶
（第586条第2款规定实际交付多于或少于约定的，视为变更约定数额）。

输入金额以分计；带 `FifthFen` 的金额以五分之一分计，精确表达20%上限，
不对不足一分的金额擅自取整，也不规定实际支付的尾差处理。
第588条第2款中的可赔损失及第585条下可支持的违约金数额由外部法律判断提供。
返还本金与不含本金的救济额分别计算；超额交付款的返还或抵价依据须另行确定。

不建模订约、成约、解约定金、一般部分履行、无效合同以及罚则不适用的情形；
不能机械覆盖双方均有致使合同目的不能实现的违约或依法免责等情形。
适用边界参照最高人民法院合同编通则解释第67、68条，裁量与事实认定不由金额函数决定。
本模块验证规则及实现边界，不主张这些条款存在立法漏洞。
-/

namespace CnLaw.Semantics.ContractDeposit

/-- 第586条第2款：将 min(实际交付额, 主合同标的额/5) 精确表示为以五分之一分计的整数。 -/
def effectiveDepositFifthFen (principalFen deliveredFen : Nat) : Nat :=
  min (5 * deliveredFen) principalFen

/-- 超过20%上限而不产生定金效力的交付款；不在此决定其返还或抵价依据。 -/
def excessFifthFen (principalFen deliveredFen : Nat) : Nat :=
  5 * deliveredFen - effectiveDepositFifthFen principalFen deliveredFen

/-- 实际交付款精确拆分为有效定金和不具有定金效力的超额部分。 -/
theorem deposit_split_conserved (principalFen deliveredFen : Nat) :
    effectiveDepositFifthFen principalFen deliveredFen + excessFifthFen principalFen deliveredFen
      = 5 * deliveredFen := by
  simp only [excessFifthFen, effectiveDepositFifthFen]
  omega

/-- 有效定金同时不超过实际交付额和主合同标的额的20%。 -/
theorem effective_deposit_bounds (principalFen deliveredFen : Nat) :
    effectiveDepositFifthFen principalFen deliveredFen ≤ 5 * deliveredFen ∧
    effectiveDepositFifthFen principalFen deliveredFen ≤ principalFen := by
  unfold effectiveDepositFifthFen
  omega

/-- 未超过法定上限时，全部实际交付定金均有效。 -/
theorem effective_deposit_below_cap (principalFen deliveredFen : Nat)
    (h : 5 * deliveredFen ≤ principalFen) :
    effectiveDepositFifthFen principalFen deliveredFen = 5 * deliveredFen := by
  exact Nat.min_eq_left h

/-- 达到20%上限后，增加交付额不再增加有效定金。 -/
theorem effective_deposit_saturated (principalFen deliveredFen : Nat)
    (h : principalFen ≤ 5 * deliveredFen) :
    effectiveDepositFifthFen principalFen deliveredFen = principalFen := by
  exact Nat.min_eq_right h

/-- 实交金额增加不会减少有效定金。 -/
theorem effective_deposit_monotone (principalFen a b : Nat) (h : a ≤ b) :
    effectiveDepositFifthFen principalFen a ≤ effectiveDepositFifthFen principalFen b := by
  unfold effectiveDepositFifthFen
  omega

/-- 未实际交付时，没有可供适用罚则的定金金额；不对其他合同责任作判断。 -/
theorem effective_deposit_zero_delivery (principalFen : Nat) :
    effectiveDepositFifthFen principalFen 0 = 0 := by
  simp [effectiveDepositFifthFen]

/-- 第587条收受方违约时，有效定金部分的双倍返还：本金加同额罚则，不含超额交付款。 -/
def receiverDefaultReturnFifthFen (principalFen deliveredFen : Nat) : Nat :=
  2 * effectiveDepositFifthFen principalFen deliveredFen

/-- 双倍返还包含本金；扣除有效定金本金后，净罚则只有一倍有效定金。 -/
theorem receiver_return_principal_split (principalFen deliveredFen : Nat) :
    receiverDefaultReturnFifthFen principalFen deliveredFen =
      effectiveDepositFifthFen principalFen deliveredFen +
        effectiveDepositFifthFen principalFen deliveredFen ∧
    receiverDefaultReturnFifthFen principalFen deliveredFen -
      effectiveDepositFifthFen principalFen deliveredFen =
        effectiveDepositFifthFen principalFen deliveredFen := by
  unfold receiverDefaultReturnFifthFen
  omega

/-- 第588条第2款：对方请求赔偿超过定金的损失且依法可获支持时，计算罚则与差额赔偿之和。本金返还另计。 -/
def depositNetReliefFifthFen (depositFifthFen lossFen : Nat) : Nat :=
  depositFifthFen + (5 * lossFen - depositFifthFen)

/-- 损失补足后的净救济恰为定金与可赔损失中较大者，不将全部损失重复叠加。 -/
theorem deposit_net_relief_eq_max (depositFifthFen lossFen : Nat) :
    depositNetReliefFifthFen depositFifthFen lossFen = max depositFifthFen (5 * lossFen) := by
  unfold depositNetReliefFifthFen
  omega

/-- 损失未超过有效定金时，不再另加损失赔偿。 -/
theorem deposit_net_relief_when_loss_covered (depositFifthFen lossFen : Nat)
    (h : 5 * lossFen ≤ depositFifthFen) :
    depositNetReliefFifthFen depositFifthFen lossFen = depositFifthFen := by
  unfold depositNetReliefFifthFen
  omega

/-- 损失超过有效定金时，罚则与补充赔偿合计等于可赔损失。 -/
theorem deposit_net_relief_when_loss_exceeds (depositFifthFen lossFen : Nat)
    (h : depositFifthFen ≤ 5 * lossFen) :
    depositNetReliefFifthFen depositFifthFen lossFen = 5 * lossFen := by
  unfold depositNetReliefFifthFen
  omega

/-- 第588条第1款：双方同时约定违约金与定金，一方违约时，对方可以选择其中一项条款。 -/
inductive RemedyChoice where
  | deposit
  | liquidatedDamages
  deriving DecidableEq, Repr

/--
双方同时约定定金与违约金、一方违约时，对方所选的净救济。定金分支中，损失超额赔偿以对方已请求且获得支持为前提。本金返还另计。`depositFifthFen` 应取有效定金金额，
`damagesFen` 是依第585条已确定可支持的违约金，不是未经审查的约定额。
-/
def chosenNetReliefFifthFen (choice : RemedyChoice)
    (depositFifthFen lossFen damagesFen : Nat) : Nat :=
  match choice with
  | .deposit => depositNetReliefFifthFen depositFifthFen lossFen
  | .liquidatedDamages => 5 * damagesFen

/-- 任一选择的净救济只来自一种条款，不额外叠加另一条款的罚则。 -/
theorem remedy_choice_no_stacking (choice : RemedyChoice)
    (depositFifthFen lossFen damagesFen : Nat) :
    chosenNetReliefFifthFen choice depositFifthFen lossFen damagesFen =
        max depositFifthFen (5 * lossFen) ∨
    chosenNetReliefFifthFen choice depositFifthFen lossFen damagesFen = 5 * damagesFen := by
  cases choice with
  | deposit => exact Or.inl (deposit_net_relief_eq_max _ _)
  | liquidatedDamages => exact Or.inr rfl

/-- 选择违约金时不叠加定金罚则或重复增加损失；本金返还另行处理。 -/
theorem liquidated_damages_choice (depositFifthFen lossFen damagesFen : Nat) :
    chosenNetReliefFifthFen .liquidatedDamages depositFifthFen lossFen damagesFen =
      5 * damagesFen := rfl

/-- 标的1万元、原约定1000元但实际交付1500元：有效定金为1500元，不被旧约定额截断。 -/
theorem actual_delivery_changes_agreed_amount :
    effectiveDepositFifthFen 1_000_000 150_000 = 750_000 ∧
    5 * 100_000 < effectiveDepositFifthFen 1_000_000 150_000 := by
  decide

/-- 标的1万元，在2000元的20%上限前后各一分钱处精确计算，并在上限处饱和。 -/
theorem deposit_cap_one_cent_boundaries :
    effectiveDepositFifthFen 1_000_000 199_999 = 999_995 ∧
    effectiveDepositFifthFen 1_000_000 200_000 = 1_000_000 ∧
    effectiveDepositFifthFen 1_000_000 200_001 = 1_000_000 ∧
    excessFifthFen 1_000_000 200_001 = 5 := by
  decide

/-- 标的100.01元、交付20.01元：有效定金为20.002元，保留精确值而不偷偷向下取整到分。 -/
theorem deposit_fractional_cent_preserved :
    effectiveDepositFifthFen 10_001 2_001 = 10_001 ∧
    excessFifthFen 10_001 2_001 = 4 ∧
    effectiveDepositFifthFen 10_001 2_001 ≠ 5 * (10_001 / 5) := by
  decide

/-- 标的1万元、交付3000元：仅2000元有定金效力；有效部分双倍返还4000元，不是6000元。 -/
theorem excess_not_doubled :
    effectiveDepositFifthFen 1_000_000 300_000 = 1_000_000 ∧
    excessFifthFen 1_000_000 300_000 = 500_000 ∧
    receiverDefaultReturnFifthFen 1_000_000 300_000 = 2_000_000 ∧
    receiverDefaultReturnFifthFen 1_000_000 300_000 < 2 * (5 * 300_000) := by
  decide

/-- 有效定金2000元、可赔损失2500元：净救济为2500元；本金返还不得再当作赔偿比较。 -/
theorem relief_comparison_excludes_principal :
    depositNetReliefFifthFen 1_000_000 250_000 = 1_250_000 ∧
    chosenNetReliefFifthFen .liquidatedDamages 1_000_000 250_000 300_000 = 1_500_000 ∧
    chosenNetReliefFifthFen .deposit 1_000_000 250_000 300_000 <
      chosenNetReliefFifthFen .liquidatedDamages 1_000_000 250_000 300_000 := by
  decide

end CnLaw.Semantics.ContractDeposit
