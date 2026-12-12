import Std

/-!
# 《中华人民共和国民法典》第545条（2021年1月1日起施行）

对拟全部或部分转让的债权，先查第1款第1、3项，再查第2项约定及第2款。
第三人限于受让人。善意由外部认定，不从“不明知”反推。结果不判断通知、
转让合同效力或原当事人间的违约责任。原文见 corpus/civil_code_contracts.md。
-/

namespace CnLaw.Semantics.AssignmentRestriction

inductive Claim where
  | money (fen : { n : Nat // 0 < n })
  | nonMoney
  deriving DecidableEq

structure Facts where
  byNature : Bool
  byLaw : Bool
  otherRequirementsMet : Bool
  byAgreement : Bool
  claim : Claim
  goodFaith : Option Bool

inductive Result where
  | independentBar
  | outsideScope
  | noRestriction
  | cannotInvoke
  | noProtectionUnderPara2
  | pendingGoodFaith
  deriving DecidableEq, Repr

/-- 其他要件未确认齐备时不评判约定。善意待核只阻止需要善意的判断。 -/
def assess (f : Facts) : Result :=
  if f.byNature || f.byLaw then .independentBar
  else if !f.otherRequirementsMet then .outsideScope
  else if !f.byAgreement then .noRestriction
  else match f.claim, f.goodFaith with
    | .money _, _ | .nonMoney, some true => .cannotInvoke
    | .nonMoney, some false => .noProtectionUnderPara2
    | .nonMoney, none => .pendingGoodFaith

/-- 只剩约定禁转这一事由。 -/
def agreementOnly (f : Facts) : Prop :=
  f.byNature = false ∧ f.byLaw = false ∧ f.otherRequirementsMet = true ∧ f.byAgreement = true

theorem independentBar_iff (f : Facts) :
    assess f = .independentBar ↔ f.byNature = true ∨ f.byLaw = true := by
  cases hn : f.byNature <;> cases hl : f.byLaw <;> cases ho : f.otherRequirementsMet <;>
    cases ha : f.byAgreement <;> simp [assess, hn, hl, ho, ha]
  cases f.claim <;> rcases f.goodFaith with _ | (_ | _) <;> simp

theorem outsideScope_iff (f : Facts) :
    assess f = .outsideScope ↔
      f.byNature = false ∧ f.byLaw = false ∧ f.otherRequirementsMet = false := by
  cases hn : f.byNature <;> cases hl : f.byLaw <;> cases ho : f.otherRequirementsMet <;>
    cases ha : f.byAgreement <;> simp [assess, hn, hl, ho, ha]
  cases f.claim <;> rcases f.goodFaith with _ | (_ | _) <;> simp

theorem noRestriction_iff (f : Facts) :
    assess f = .noRestriction ↔
      f.byNature = false ∧ f.byLaw = false ∧ f.otherRequirementsMet = true ∧
        f.byAgreement = false := by
  cases hn : f.byNature <;> cases hl : f.byLaw <;> cases ho : f.otherRequirementsMet <;>
    cases ha : f.byAgreement <;> simp [assess, hn, hl, ho, ha]
  cases f.claim <;> rcases f.goodFaith with _ | (_ | _) <;> simp

theorem cannotInvoke_iff (f : Facts) :
    assess f = .cannotInvoke ↔
      agreementOnly f ∧ (f.claim ≠ .nonMoney ∨ f.goodFaith = some true) := by
  cases hn : f.byNature <;> cases hl : f.byLaw <;> cases ho : f.otherRequirementsMet <;>
    cases ha : f.byAgreement <;> simp [assess, agreementOnly, hn, hl, ho, ha]
  cases f.claim <;> rcases f.goodFaith with _ | (_ | _) <;> simp

theorem noProtection_iff (f : Facts) :
    assess f = .noProtectionUnderPara2 ↔
      agreementOnly f ∧ f.claim = .nonMoney ∧ f.goodFaith = some false := by
  cases hn : f.byNature <;> cases hl : f.byLaw <;> cases ho : f.otherRequirementsMet <;>
    cases ha : f.byAgreement <;> simp [assess, agreementOnly, hn, hl, ho, ha]
  cases f.claim <;> rcases f.goodFaith with _ | (_ | _) <;> simp

theorem pending_iff (f : Facts) :
    assess f = .pendingGoodFaith ↔
      agreementOnly f ∧ f.claim = .nonMoney ∧ f.goodFaith = none := by
  cases hn : f.byNature <;> cases hl : f.byLaw <;> cases ho : f.otherRequirementsMet <;>
    cases ha : f.byAgreement <;> simp [assess, agreementOnly, hn, hl, ho, ha]
  cases f.claim <;> rcases f.goodFaith with _ | (_ | _) <;> simp

/-- 任意正金额及任意善意认定（含待核）均适用。 -/
theorem money_cannotInvoke (f : Facts) (h : agreementOnly f)
    (fen : { n : Nat // 0 < n }) (faith : Option Bool) :
    assess { f with claim := .money fen, goodFaith := faith } = .cannotInvoke := by
  exact (cannotInvoke_iff _).2 ⟨h, Or.inl (by simp)⟩

/-- 仅在约定是唯一障碍且标的非金钱时，改变善意认定才改变结果。 -/
theorem faith_changes_result_iff (f : Facts) (a b : Option Bool) :
    assess { f with goodFaith := a } ≠ assess { f with goodFaith := b } ↔
      agreementOnly f ∧ f.claim = .nonMoney ∧ a ≠ b := by
  cases hn : f.byNature <;> cases hl : f.byLaw <;> cases ho : f.otherRequirementsMet <;>
    cases ha : f.byAgreement <;> simp [assess, agreementOnly, hn, hl, ho, ha]
  cases f.claim <;> rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp

def demoOutput : IO Unit := do
  let price : Facts := ⟨false, false, true, true, .money ⟨10_000_000, by decide⟩, some false⟩
  let delivery := { price with claim := Claim.nonMoney }
  IO.println s!"民法典第545条 明知禁转：10万元货款 {repr (assess price)}，交货请求权 {repr (assess delivery)}"
  IO.println s!"善意受让交货请求权 {repr (assess { delivery with goodFaith := some true })}"

end CnLaw.Semantics.AssignmentRestriction
