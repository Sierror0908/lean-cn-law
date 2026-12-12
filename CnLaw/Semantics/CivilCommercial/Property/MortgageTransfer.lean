import CnLaw.Generated.CivilCommercial.CivilCodeProperty
import CnLaw.Generated.CivilCommercial.CivilCodeSecurityInterp

/-!
《民法典》第406条第1款与法释〔2020〕28号第43条第1、2款（均自2021年1月1日起施行）。
只比较抵押权人基于同一禁限转约定提出的两项请求。转让本身不消灭抵押权。
第406条第2款的通知与价款处理、第43条第1款的违约责任请求另论。
-/

namespace CnLaw.Semantics.MortgageTransfer

/-- 只核对语料骨架中的款位及状态，不据此判断个案的时间效力。 -/
theorem source_paragraphs_live :
    Generated.CivilCodeProperty.sec_406.live "1" = true ∧
    Generated.CivilCodeSecurityInterp.sec_43.live "1" = true ∧
    Generated.CivilCodeSecurityInterp.sec_43.live "2" = true := by decide

/-- 受让人代替债务人清偿及其因果结果，由外部认定。 -/
inductive Payment where
  | none
  | mortgageRemains
  | extinguishedByPayment
  deriving DecidableEq, Repr

structure Facts where
  /-- 抵押期间违反双方禁止或限制转让抵押财产的约定。 -/
  breachDuringMortgage : Bool
  noOtherInvalidity : Bool
  /-- 依标的物适用的规则完成交付或转让登记。 -/
  transferCompleted : Bool
  /-- 禁限转约定本身的登记。 -/
  restrictionRegistered : Bool
  /-- 抵押权人有证据证明受让人知道该约定。 -/
  knowledgeProved : Bool
  payment : Payment
  deriving Repr

def inScope (f : Facts) : Bool :=
  f.breachDuringMortgage && f.noOtherInvalidity && f.transferCompleted

inductive Claim where
  | invalidateContract
  | denyRealEffect
  deriving Repr

/-- 两个除外分别排除第1款的不支持规则与第2款的支持规则。 -/
inductive Ruling where
  | unsupported
  | knowledgeException
  | supported
  | supportExcludedByPayment
  deriving DecidableEq, Repr

/-- none 仅表示超出本专题范围。 -/
def assess (f : Facts) (claim : Claim) : Option Ruling :=
  if inScope f then
    match claim with
    | .invalidateContract => some .unsupported
    | .denyRealEffect =>
      if f.restrictionRegistered then
        if f.payment == .extinguishedByPayment then some .supportExcludedByPayment
        else some .supported
      else if f.knowledgeProved then some .knowledgeException
      else some .unsupported
  else none

theorem outside_iff (f : Facts) (c : Claim) :
    assess f c = none ↔ f.breachDuringMortgage = false ∨
      f.noOtherInvalidity = false ∨ f.transferCompleted = false := by
  cases c <;> simp [assess, inScope] <;> grind

theorem contract_iff (f : Facts) :
    assess f .invalidateContract = some .unsupported ↔ inScope f = true := by
  simp [assess]

theorem unregistered_iff (f : Facts) :
    assess f .denyRealEffect = some .unsupported ↔
      inScope f = true ∧ f.restrictionRegistered = false ∧ f.knowledgeProved = false := by
  simp [assess] <;> grind

theorem knowledge_exception_iff (f : Facts) :
    assess f .denyRealEffect = some .knowledgeException ↔
      inScope f = true ∧ f.restrictionRegistered = false ∧ f.knowledgeProved = true := by
  simp [assess] <;> grind

theorem support_iff (f : Facts) :
    assess f .denyRealEffect = some .supported ↔
      inScope f = true ∧ f.restrictionRegistered = true ∧
      f.payment ≠ .extinguishedByPayment := by
  simp [assess] <;> grind

theorem payment_exception_iff (f : Facts) :
    assess f .denyRealEffect = some .supportExcludedByPayment ↔
      inScope f = true ∧ f.restrictionRegistered = true ∧
      f.payment = .extinguishedByPayment := by
  simp [assess] <;> grind

/-- 固定其他事实，仅登记约定恰在何时使物权请求由不支持转为支持，同时合同结论不变。 -/
theorem registration_switch_iff (f : Facts) :
    let u := { f with restrictionRegistered := false }
    let r := { f with restrictionRegistered := true }
    (assess u .denyRealEffect = some .unsupported ∧
     assess r .denyRealEffect = some .supported ∧
     assess u .invalidateContract = assess r .invalidateContract) ↔
    inScope f = true ∧ f.knowledgeProved = false ∧ f.payment ≠ .extinguishedByPayment := by
  simp only [unregistered_iff, support_iff]
  simp [assess, inScope, and_assoc, and_left_comm, and_comm]

/-- 对任意知情举证状态和代偿结果，两种登记情形均有域内实例。 -/
theorem scope_witness (registered proved : Bool) (p : Payment) :
    ∃ f : Facts, inScope f = true ∧ f.restrictionRegistered = registered ∧
      f.knowledgeProved = proved ∧ f.payment = p :=
  ⟨⟨true, true, true, registered, proved, p⟩, rfl, rfl, rfl, rfl⟩

def demoOutput : IO Unit := do
  let f : Facts := ⟨true, true, true, true, false, .mortgageRemains⟩
  IO.println s!"担保制度解释第43条（约定已登记，代偿后抵押权仍存）：合同无效请求 {repr (assess f .invalidateContract)}，否定物权效力请求 {repr (assess f .denyRealEffect)}"

end CnLaw.Semantics.MortgageTransfer
