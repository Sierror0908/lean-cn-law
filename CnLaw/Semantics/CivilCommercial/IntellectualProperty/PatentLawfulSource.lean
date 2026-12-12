import CnLaw.Kernel.RulePair

/-!
《专利法》第七十七条与专利侵权解释（二）第二十五条（均为 2020 年修正）。
逐项评价被诉行为。侵权认定、证据采信与第二十六条的公益裁量由外部处理。
官方文本与生效日期见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.PatentLawfulSource

open CnLaw.RulePair

inductive Act where
  | use | offerForSale | sell | manufacture | importProduct
  deriving DecidableEq, Repr

structure Facts where
  commercialPurpose : Bool
  /-- 被诉产品属于未经专利权人许可而制造并售出的专利侵权产品。 -/
  infringingProduct : Bool
  actuallyKnew : Bool
  shouldHaveKnown : Bool
  ordinaryAcquisition : Bool
  /-- 已提供符合交易习惯且足以证明取得来源的证据。 -/
  sourceShown : Bool
  /-- 已举证证明支付了该产品的合理对价。 -/
  paymentShown : Bool
  deriving Repr

def eligible (f : Facts) : Bool :=
  f.commercialPurpose && f.infringingProduct && !f.actuallyKnew && !f.shouldHaveKnown &&
    f.ordinaryAcquisition && f.sourceShown

def exempt (a : Act) (f : Facts) : Bool :=
  match a with
  | .use | .offerForSale | .sell => eligible f
  | .manufacture | .importProduct => false

inductive Stop where
  | noRequest | support | userException
  deriving DecidableEq, Repr

/-- 只评价权利人对同一行为的停止请求。 -/
def cessation (a : Act) (requested : Bool) : Rule Facts Stop where
  applies f := exempt a f && requested
  blocked f := decide (a = .use) && f.paymentShown
  effect := .support

/-- none 表示两条规定未在此给出抗辩成立的效果。some 均免赔，另列停止请求结果。 -/
def decideClaim (a : Act) (f : Facts) (requested : Bool) : Option Stop :=
  let rule := cessation a requested
  if !exempt a f then none
  else if !requested then some .noRequest
  else if rule.active f then some rule.effect
  else some .userException

theorem exempt_iff (a : Act) (f : Facts) :
    exempt a f = true ↔ (a = .use ∨ a = .offerForSale ∨ a = .sell) ∧
      f.commercialPurpose ∧ f.infringingProduct ∧ f.actuallyKnew = false ∧
      f.shouldHaveKnown = false ∧ f.ordinaryAcquisition ∧ f.sourceShown := by
  cases a <;> simp [exempt, eligible, and_assoc]

theorem outside_iff (a : Act) (f : Facts) (r : Bool) :
    decideClaim a f r = none ↔ exempt a f = false := by
  cases h : exempt a f <;> cases r <;> simp [decideClaim, h] <;> split <;> simp

theorem unrequested (a : Act) (f : Facts) :
    decideClaim a f false = if exempt a f then some .noRequest else none := by
  cases h : exempt a f <;> simp [decideClaim, h]

theorem exception_iff (a : Act) (f : Facts) (r : Bool) :
    decideClaim a f r = some .userException ↔
      exempt a f ∧ r ∧ a = .use ∧ f.paymentShown := by
  cases h : exempt a f <;> cases r <;>
    simp [decideClaim, Rule.active, cessation, h]

theorem support_iff (a : Act) (f : Facts) (r : Bool) :
    decideClaim a f r = some .support ↔
      exempt a f ∧ r ∧ (a ≠ .use ∨ f.paymentShown = false) := by
  cases h : exempt a f <;> cases r <;> cases a <;>
    simp [decideClaim, Rule.active, cessation, h]

/-- 保持其余认定不变，补足对价证明恰在哪些情形改变结果？ -/
theorem payment_changes_iff (a : Act) (f : Facts) (r : Bool) :
    decideClaim a { f with paymentShown := true } r ≠
      decideClaim a { f with paymentShown := false } r ↔
      a = .use ∧ eligible f ∧ r := by
  have invariant (b : Bool) : eligible { f with paymentShown := b } = eligible f := rfl
  cases a <;> cases r <;> cases h : eligible f <;>
    simp [decideClaim, Rule.active, cessation, exempt, invariant, h]

theorem use_vs_resale (f : Facts) (h : eligible f) (paid : f.paymentShown) :
    decideClaim .use f true = some .userException ∧
    decideClaim .offerForSale f true = some .support ∧
    decideClaim .sell f true = some .support := by
  simp [exception_iff, support_iff, exempt, h, paid]

example : eligible ⟨true, true, false, false, true, true, true⟩ = true := rfl

end CnLaw.Semantics.PatentLawfulSource
