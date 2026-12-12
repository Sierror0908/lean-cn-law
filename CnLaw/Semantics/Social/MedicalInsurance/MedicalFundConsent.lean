import CnLaw.Generated.Social.MedicalSecurityFundRegulation

/-! 国务院令第735号（2021-05-01 起施行）第15条第2款、第39条第（六）项。
仅输入本版适用期间内已查明的事实。各项同意指提供时依法有效的同意，
不从亲属身份、沉默或事后追认推断。特殊情形由外部认定。 -/
namespace CnLaw.Semantics.MedicalFundConsent

structure Service where
  designated : Bool
  provided : Bool
  outsideScope : Bool
  emergency : Bool
  rescue : Bool
  otherSpecial : Bool
  insuredConsent : Bool
  closeRelativeConsent : Bool
  guardianConsent : Bool
  feeFen : Nat

/-- 针对拟提供的医药服务判断是否须取得同意。 -/
def requiresConsent (s : Service) : Bool :=
  s.designated && s.outsideScope && !(s.emergency || s.rescue || s.otherSpecial)

/-- 仅判断第39条第（六）项列举的情形，不决定行政处罚。 -/
def itemSix (s : Service) : Bool :=
  s.provided && requiresConsent s &&
    !(s.insuredConsent || s.closeRelativeConsent || s.guardianConsent)

/-- 第15条第2款前段独立约束基金支付。fundPaid 指该笔费用由基金支付。 -/
def paymentOutsideScope (s : Service) (fundPaid : Bool) : Bool :=
  s.designated && fundPaid && s.outsideScope

theorem requiresConsent_iff (s : Service) :
    requiresConsent s = true ↔ s.designated = true ∧ s.outsideScope = true ∧
      s.emergency = false ∧ s.rescue = false ∧ s.otherSpecial = false := by
  simp [requiresConsent, and_assoc]

theorem itemSix_iff (s : Service) :
    itemSix s = true ↔ s.provided = true ∧ s.designated = true ∧ s.outsideScope = true ∧
      s.emergency = false ∧ s.rescue = false ∧ s.otherSpecial = false ∧
      s.insuredConsent = false ∧ s.closeRelativeConsent = false ∧ s.guardianConsent = false := by
  simp [itemSix, requiresConsent_iff, and_assoc]

theorem anyConsent_excludes (s : Service)
    (h : s.insuredConsent = true ∨ s.closeRelativeConsent = true ∨ s.guardianConsent = true) :
    itemSix s = false := by
  rcases h with h | h | h <;> simp [itemSix, h]

theorem special_excludes (s : Service)
    (h : s.emergency = true ∨ s.rescue = true ∨ s.otherSpecial = true) :
    requiresConsent s = false ∧ itemSix s = false := by
  rcases h with h | h | h <;> simp [itemSix, requiresConsent, h]

theorem paymentOutsideScope_iff (s : Service) (paid : Bool) :
    paymentOutsideScope s paid = true ↔
      s.designated = true ∧ paid = true ∧ s.outsideScope = true := by
  simp [paymentOutsideScope, and_assoc]

theorem fee_irrelevant (s : Service) (n : Nat) :
    itemSix { s with feeFen := n } = itemSix s := rfl

def outpatient (feeFen : Nat) : Service :=
  { designated := true, provided := true, outsideScope := true,
    emergency := false, rescue := false, otherSpecial := false,
    insuredConsent := false, closeRelativeConsent := false, guardianConsent := false,
    feeFen := feeFen }

theorem outpatient_boundary (n : Nat) :
    itemSix (outpatient n) = true ∧
    itemSix { outpatient n with rescue := true } = false ∧
    paymentOutsideScope { outpatient n with rescue := true } true = true :=
  ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.MedicalFundConsent
