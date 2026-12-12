import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp2
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 婚姻家庭编解释（二）第十八、十九条，自 2025-02-01 施行。
同一继父母与继子女在两个时点的已查明事实。第十八条的综合认定由法院作出。 -/

namespace CnLaw.Semantics.Stepfamily

open Generated.CivilCodeFamilyInterp2

theorem sources_exist :
    (TextPosition.ofPath? Generated.corpusDigest? sec_18 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? sec_19 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? sec_19 [2]).isSome = true := by
  decide

structure DivorceClaim where
  parentsDivorced : Bool
  nonapplicationClaimed : Bool
  lawfulAdoption : Bool
  stillLivingTogether : Bool
  deriving Repr

/-- 第一款的应予支持路径。返回否不判断其他请求或关系是否实际解除。 -/
def mustSupport (raised : Bool) (d : DivorceClaim) : Bool :=
  raised && d.parentsDivorced && d.nonapplicationClaimed &&
    !(d.lawfulAdoption || d.stillLivingTogether)

theorem mustSupport_iff (raised : Bool) (d : DivorceClaim) :
    mustSupport raised d = true ↔
      raised = true ∧ d.parentsDivorced = true ∧ d.nonapplicationClaimed = true ∧
      d.lawfulAdoption = false ∧ d.stillLivingTogether = false := by
  simp [mustSupport, and_assoc]

theorem either_exception_blocks (raised : Bool) (d : DivorceClaim)
    (h : d.lawfulAdoption = true ∨ d.stillLivingTogether = true) :
    mustSupport raised d = false := by
  rcases h with h | h <;> simp [mustSupport, h]

structure ExpenseClaim where
  relationshipEnded : Bool
  paymentRequested : Bool
  adultStepchild : Bool
  lacksWorkCapacity : Bool
  lacksMeans : Bool
  pastAbuse : Bool
  pastAbandonment : Bool
  otherExclusion : Bool
  deriving Repr

/-- 第二款仅将裁量材料交给法院，保留抚养教育情况、成年继子女负担能力等的原始表示。 -/
structure Factors (α β : Type) where
  upbringing : α
  abilityToPay : β
  deriving Repr

variable {α β : Type}

def forDiscretion (raised : Bool) (e : ExpenseClaim) (f : Factors α β) : Option (Factors α β) :=
  if raised && e.relationshipEnded && e.paymentRequested && e.adultStepchild &&
      e.lacksWorkCapacity && e.lacksMeans &&
      !(e.pastAbuse || e.pastAbandonment || e.otherExclusion) then some f
  else none

theorem discretion_iff (raised : Bool) (e : ExpenseClaim) (f : Factors α β) :
    forDiscretion raised e f = some f ↔
      raised = true ∧ e.relationshipEnded = true ∧ e.paymentRequested = true ∧
      e.adultStepchild = true ∧ e.lacksWorkCapacity = true ∧ e.lacksMeans = true ∧
      e.pastAbuse = false ∧ e.pastAbandonment = false ∧ e.otherExclusion = false := by
  simp [forDiscretion, and_assoc]

theorem no_discretion_iff (raised : Bool) (e : ExpenseClaim) (f : Factors α β) :
    forDiscretion raised e f = none ↔
      raised = false ∨ e.relationshipEnded = false ∨ e.paymentRequested = false ∨
      e.adultStepchild = false ∨ e.lacksWorkCapacity = false ∨ e.lacksMeans = false ∨
      e.pastAbuse = true ∨ e.pastAbandonment = true ∨ e.otherExclusion = true := by
  simp [forDiscretion]
  grind

/-- 第一款的应予支持条件成立，仍不能据此推定关系已解除。 -/
theorem support_before_termination (d : DivorceClaim) (e : ExpenseClaim) (f : Factors α β)
    (hd : d.parentsDivorced = true) (hc : d.nonapplicationClaimed = true)
    (ha : d.lawfulAdoption = false) (hl : d.stillLivingTogether = false)
    (he : e.relationshipEnded = false) :
    mustSupport true d = true ∧ forDiscretion true e f = none := by
  simp [mustSupport_iff, no_discretion_iff, hd, hc, ha, hl, he]

/-- 两个时点的对照：对任意裁量材料，单独改变既往虐待事实即可排除生活费支持路径。 -/
theorem abuse_boundary (f : Factors α β) :
    let d : DivorceClaim := ⟨true, true, false, false⟩
    let e : ExpenseClaim := {
      relationshipEnded := true, paymentRequested := true,
      adultStepchild := true, lacksWorkCapacity := true, lacksMeans := true,
      pastAbuse := false, pastAbandonment := false, otherExclusion := false }
    mustSupport true d = true ∧ forDiscretion true e f = some f ∧
      forDiscretion true { e with pastAbuse := true } f = none := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Stepfamily
