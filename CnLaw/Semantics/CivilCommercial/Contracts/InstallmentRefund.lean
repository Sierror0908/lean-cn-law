import Init.Omega

/-!
# 分期付款买卖解除后，买受人请求返还超扣价金

依据《民法典》第634条和《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》
（2020年修正）第27条第1款、第28条，均自2021年1月1日起施行。
对应语料为 `corpus/civil_code_contracts.md`、`corpus/sale_contract_interp.md`。

`InstallmentSaleTermination` 处理出卖人的选择权和使用费请求。这里以解除效力已查明为前提，
仅核验买受人请求返还全部超额部分的情形。部分请求另行审查。
卖方主张的使用费不能替代核定额。未约定使用费时，
是否参照当地同类标的物的租金标准及具体数额由法院判断。金额均以分计。
-/

namespace CnLaw.Semantics.InstallmentRefund

/-- 按付款安排计应向出卖人支付总价款的次数，不按已履行的笔数计。
其余字段分别表示在一定期限内支付、合同已有效解除、约定允许在解除时扣留已收价金、
买受人已请求返还全部超额部分。约定效力等法律事实由外部认定。 -/
structure Sale where
  installments : Nat
  fixedPeriod : Bool
  terminated : Bool
  retentionAgreed : Bool
  buyerClaimsExcess : Bool

/-- 第27条第1款、第28条第1款在本模型所覆盖的全额请求场景中的适用前提。 -/
def Sale.inScope (s : Sale) : Prop :=
  3 ≤ s.installments ∧ s.fixedPeriod = true ∧ s.terminated = true ∧
    s.retentionAgreed = true ∧ s.buyerClaimsExcess = true

instance (s : Sale) : Decidable s.inScope := by
  unfold Sale.inScope
  infer_instance

/-- 实扣超过已收属于账目矛盾。outside 仅表示超出模型范围，不判断部分请求或其他救济。 -/
inductive Result where
  | invalid
  | outside
  | pending
  | noExcess
  | refund (fen : Nat)
  deriving DecidableEq, Repr

/-- 第28条。以实际扣留额与核定使用费、标的物受损赔偿额之和比较。
先核对账目及请求前提。任一费用待核时暂不结算，核定为零须明确传入 some 0。 -/
def assess (s : Sale) (received retained : Nat) (fee damage : Option Nat) : Result :=
  if received < retained then .invalid
  else if s.inScope then
    match fee, damage with
    | some u, some d =>
      if u + d < retained then .refund (retained - (u + d)) else .noExcess
    | _, _ => .pending
  else .outside

variable (s : Sale) (received retained : Nat) (fee damage : Option Nat)

theorem invalid_iff :
    assess s received retained fee damage = .invalid ↔ received < retained := by
  unfold assess
  split
  · simp_all
  · split
    · cases fee <;> cases damage <;> simp_all <;> split <;> simp_all
    · simp_all

theorem outside_iff :
    assess s received retained fee damage = .outside ↔ retained ≤ received ∧ ¬ s.inScope := by
  by_cases bad : received < retained
  · simp [assess, bad, Nat.not_le.mpr bad]
  by_cases hs : s.inScope
  · cases fee <;> cases damage <;> simp [assess, bad, hs] <;> split <;> simp
  · simp [assess, bad, hs, Nat.le_of_not_gt bad]

theorem pending_iff :
    assess s received retained fee damage = .pending ↔
      retained ≤ received ∧ s.inScope ∧ (fee = none ∨ damage = none) := by
  by_cases bad : received < retained
  · simp [assess, bad, Nat.not_le.mpr bad]
  by_cases hs : s.inScope
  · cases fee <;> cases damage <;> simp [assess, bad, hs, Nat.le_of_not_gt bad] <;> split <;> simp
  · simp [assess, bad, hs]

theorem no_excess_iff :
    assess s received retained fee damage = .noExcess ↔
      retained ≤ received ∧ s.inScope ∧
        ∃ u d, fee = some u ∧ damage = some d ∧ retained ≤ u + d := by
  by_cases bad : received < retained
  · simp [assess, bad, Nat.not_le.mpr bad]
  by_cases hs : s.inScope
  · cases fee <;> cases damage <;> simp [assess, bad, hs, Nat.le_of_not_gt bad]
  · simp [assess, bad, hs]

/-- 返还数额的充要条件用加法表达，排除自然数截断减法产生的伪零值。 -/
theorem refund_iff (r : Nat) :
    assess s received retained fee damage = .refund r ↔
      retained ≤ received ∧ s.inScope ∧ 0 < r ∧
        ∃ u d, fee = some u ∧ damage = some d ∧ u + d + r = retained := by
  by_cases bad : received < retained
  · simp [assess, bad, Nat.not_le.mpr bad]
  by_cases hs : s.inScope
  · cases fee <;> cases damage <;> simp [assess, bad, hs, Nat.le_of_not_gt bad]
    split <;> simp <;> omega
  · simp [assess, bad, hs]

/-- 未扣留部分、两项核定额和超额返还数恰好还原已收价金。未扣留部分的实际去向另查。 -/
theorem refund_accounting (r : Nat) (h : assess s received retained fee damage = .refund r) :
    0 < r ∧ r ≤ retained ∧ retained ≤ received ∧
      ∃ u d, fee = some u ∧ damage = some d ∧ (received - retained) + (u + d) + r = received := by
  obtain ⟨bound, _, pos, u, d, hu, hd, total⟩ := (refund_iff ..).mp h
  exact ⟨pos, by omega, bound, u, d, hu, hd, by omega⟩

/-- 其他前提相同，约定分两次和分三次在本项请求上的差别。 -/
theorem installments_boundary (u d : Nat) (room : u + d < retained) (paid : retained ≤ received) :
    assess ⟨2, true, true, true, true⟩ received retained (some u) (some d) = .outside ∧
    assess ⟨3, true, true, true, true⟩ received retained (some u) (some d) =
      .refund (retained - (u + d)) := by
  simp [assess, Sale.inScope, Nat.not_lt.mpr paid, room]

theorem one_fen_boundary (hs : s.inScope) (u d : Nat) (room : u + d < received) :
    assess s received (u + d) (some u) (some d) = .noExcess ∧
    assess s received (u + d + 1) (some u) (some d) = .refund 1 := by
  exact ⟨(no_excess_iff ..).2 ⟨by omega, hs, u, d, rfl, rfl, Nat.le_refl _⟩,
    (refund_iff ..).2 ⟨by omega, hs, by decide, u, d, rfl, rfl, rfl⟩⟩

theorem zero_charges (hs : s.inScope) (paid : retained ≤ received) :
    assess s received 0 (some 0) (some 0) = .noExcess ∧
    (0 < retained → assess s received retained (some 0) (some 0) = .refund retained) := by
  simp [assess, hs, Nat.not_lt.mpr paid]
  omega

/-- 少退任何一分仍有超额。退回模型给出的金额后，扣留余额恰为两项核定额之和。 -/
theorem refund_minimum (u d r : Nat)
    (h : assess s received retained (some u) (some d) = .refund r) :
    retained - r = u + d ∧ ∀ p, retained - p ≤ u + d ↔ r ≤ p := by
  obtain ⟨_, _, _, _, _, hu, hd, total⟩ := (refund_iff ..).mp h
  cases hu
  cases hd
  exact ⟨by omega, fun p => by omega⟩

/-- 已有超额时，实扣再增加任意金额，仍在已收范围内的，返还数额等量增加。 -/
theorem refund_increases (r extra : Nat) (h : assess s received retained fee damage = .refund r)
    (paid : retained + extra ≤ received) :
    assess s received (retained + extra) fee damage = .refund (r + extra) := by
  obtain ⟨_, hs, pos, u, d, hu, hd, total⟩ := (refund_iff ..).mp h
  exact (refund_iff ..).2 ⟨paid, hs, by omega, u, d, hu, hd, by omega⟩

/-- 已确认在一定期限内分三次支付，合同已解除，有扣留约定，买受人请求返还超额部分。 -/
def exampleSale : Sale := ⟨3, true, true, true, true⟩

theorem refund_example :
    assess exampleSale 600000 400000 (some 120000) (some 30000) = .refund 250000 ∧
    assess exampleSale 600000 150000 (some 120000) (some 30000) = .noExcess ∧
    assess exampleSale 600000 150001 (some 120000) (some 30000) = .refund 1 ∧
    assess exampleSale 600000 400000 none (some 30000) = .pending := by decide

private def display : Result → String
  | .invalid => "实扣超过已收，核对账目"
  | .outside => "超出模型范围"
  | .pending => "费用待核"
  | .noExcess => "无超额"
  | .refund r => if r % 100 = 0 then s!"返还{r / 100}元" else s!"返还{r}分"

def demoOutput : IO Unit := do
  let calculate := fun held fee => display (assess exampleSale 600000 held fee (some 30000))
  IO.println "分期买卖解除后请求返还超扣价金（买卖合同解释第28条）"
  IO.println s!"  已收6000元，使用费1200元、受损赔偿300元。实扣4000元，{calculate 400000 (some 120000)}"
  IO.println s!"  实扣1500元，{calculate 150000 (some 120000)}。实扣1500.01元，{calculate 150001 (some 120000)}"
  IO.println s!"  实扣4000元，使用费尚未认定，{calculate 400000 none}"

end CnLaw.Semantics.InstallmentRefund
