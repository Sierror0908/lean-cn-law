import Std

/-!
# 残保金减免与缓缴申请（财税〔2015〕72号第17条第1、2款）

财政部原文 https://www.mof.gov.cn/gkml/caizhengwengao/wg2015/201510wg/201602/t20160202_1662806.htm
自2015年10月1日起施行。限用人单位单项申请，事由及因果损失由外部认定。
仅核对国家层面的前提和上限，不输出地方受理、审批或第3款公告结论。
-/

namespace CnLaw.Semantics.DisabilityFundRelief

inductive Event where
  | forceMajeureNaturalDisaster
  | otherEmergency
  deriving DecidableEq

structure Facts where
  /-- none 表示未确认任一法定事由。 -/
  event : Option Event
  /-- 已确认因该事由遭受重大直接经济损失。 -/
  causedMajorDirectEconomicLoss : Bool

def ground (f : Facts) : Prop :=
  f.event.isSome = true ∧ f.causedMajorDirectEconomicLoss = true

inductive Request where
  | reduction (fen : Nat)
  | deferral (months : Nat)

inductive Result where
  | groundUnconfirmed
  | overCap
  | withinCap
  deriving DecidableEq

/-- 一年应缴额已另行核定。零仅作数值比较，不据此判断申请有效性。 -/
def check (f : Facts) (annualFen : Nat) (r : Request) : Result :=
  if f.event.isSome && f.causedMajorDirectEconomicLoss then
    match r with
    | .reduction amount => if amount ≤ annualFen then .withinCap else .overCap
    | .deferral months => if months ≤ 6 then .withinCap else .overCap
  else .groundUnconfirmed

theorem unconfirmed_iff (f : Facts) (annual : Nat) (r : Request) :
    check f annual r = .groundUnconfirmed ↔
      f.event = none ∨ f.causedMajorDirectEconomicLoss = false := by
  rcases f with ⟨_ | e, _ | _⟩ <;> cases r <;> simp [check] <;> split <;> simp

theorem reduction_within_iff (f : Facts) (annual amount : Nat) :
    check f annual (.reduction amount) = .withinCap ↔ ground f ∧ amount ≤ annual := by
  simp [check, ground]
  split <;> simp_all <;> split <;> simp_all

theorem reduction_over_iff (f : Facts) (annual amount : Nat) :
    check f annual (.reduction amount) = .overCap ↔ ground f ∧ annual < amount := by
  simp [check, ground]
  split <;> simp_all <;> split <;> simp_all

theorem deferral_within_iff (f : Facts) (annual months : Nat) :
    check f annual (.deferral months) = .withinCap ↔ ground f ∧ months ≤ 6 := by
  simp [check, ground]
  split <;> simp_all <;> split <;> simp_all

theorem deferral_over_iff (f : Facts) (annual months : Nat) :
    check f annual (.deferral months) = .overCap ↔ ground f ∧ 6 < months := by
  simp [check, ground]
  split <;> simp_all <;> split <;> simp_all

theorem endpoints (e : Event) (annual : Nat) :
    let assess := check ⟨some e, true⟩ annual
    assess (.reduction annual) = .withinCap ∧
    assess (.reduction (annual + 1)) = .overCap ∧
    assess (.deferral 6) = .withinCap ∧ assess (.deferral 7) = .overCap := by
  simp [check]

example :
    let assess := check ⟨some .otherEmergency, true⟩ 8000000
    assess (.reduction 8000000) = .withinCap ∧
    assess (.reduction 8000100) = .overCap ∧
    assess (.deferral 6) = .withinCap ∧ assess (.deferral 7) = .overCap := by
  decide

end CnLaw.Semantics.DisabilityFundRelief
