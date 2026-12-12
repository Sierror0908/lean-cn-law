import CnLaw.Kernel.RulePair

/-!
《著作权法》（2020 年修正）第十一、十八条及实施条例（2013 年修订）
第十一、十二条。仅处理已查明事实下作者许可第三人的情形。
-/
namespace CnLaw.Semantics.EmploymentWork

open CnLaw.RulePair

structure Work where
  naturalCreator : Bool
  /-- 为履行在法人或非法人组织中的职责而创作。 -/
  forDuty : Bool
  /-- 单位主持、代表其意志创作并由其承担责任，按第十一条视为作者。 -/
  unitDeemedAuthor : Bool
  /-- 第十八条第二款第一项列举或依法纳入“等”的作品类型。 -/
  qualifyingKind : Bool
  /-- 主要利用单位为创作专门提供的资金、设备或者资料。 -/
  primarilyUsesResources : Bool
  unitResponsible : Bool
  /-- 报社、期刊社、通讯社、广播电台、电视台的工作人员。 -/
  listedMediaStaff : Bool
  /-- 法律或行政法规规定归单位。 -/
  assignedByLaw : Bool
  assignedByContract : Bool

def inScope (w : Work) : Bool :=
  w.naturalCreator && w.forDuty && !w.unitDeemedAuthor

def special (w : Work) : Bool :=
  (w.qualifyingKind && w.primarilyUsesResources && w.unitResponsible) ||
    w.listedMediaStaff || w.assignedByLaw || w.assignedByContract

inductive Rights where
  | outside
  /-- 作者享有著作权，单位可在业务范围内优先使用。 -/
  | authorWithUnitPriority
  /-- 作者享有署名权，其余著作权归单位。 -/
  | authorCreditUnitOtherRights
  deriving DecidableEq, Repr

private def ordinary : Rule Work Rights :=
  ⟨inScope, special, .authorWithUnitPriority⟩

def rights (w : Work) : Rights :=
  if ordinary.active w then ordinary.effect
  else if inScope w then .authorCreditUnitOtherRights else .outside

inductive Restriction where
  | outsideOrdinaryRule
  | needsConsent
  /-- 经同意，此次许可所获报酬按约定比例分配。 -/
  | shareProceedsAsAgreed
  | noBarUnderThisClause
  deriving DecidableEq, Repr

/-- 交付后已届满的整月数，24 表示两年期间已经届满。日历换算在外部完成。 -/
def assess (w : Work) (monthsSinceDelivery : Nat) (sameMode consent : Bool) :
    Rights × Restriction :=
  let r := rights w
  (r, if r != .authorWithUnitPriority then .outsideOrdinaryRule
      else if monthsSinceDelivery < 24 && sameMode then
        if consent then .shareProceedsAsAgreed else .needsConsent
      else .noBarUnderThisClause)

theorem outside_iff (w : Work) :
    rights w = .outside ↔
      w.naturalCreator = false ∨ w.forDuty = false ∨ w.unitDeemedAuthor = true := by
  simp [rights, Rule.active, ordinary, inScope]
  grind

theorem split_iff (w : Work) :
    rights w = .authorCreditUnitOtherRights ↔ inScope w = true ∧
      ((w.qualifyingKind = true ∧ w.primarilyUsesResources = true ∧ w.unitResponsible = true) ∨
       w.listedMediaStaff = true ∨ w.assignedByLaw = true ∨ w.assignedByContract = true) := by
  simp [rights, Rule.active, ordinary, special]
  grind

theorem ordinary_iff (w : Work) :
    rights w = .authorWithUnitPriority ↔ inScope w = true ∧ special w = false := by
  simp [rights, Rule.active, ordinary]
  grind

theorem restriction_iff (w : Work) (n : Nat) (same consent : Bool) :
    (assess w n same consent).2 = .needsConsent ↔
      inScope w = true ∧ special w = false ∧ n < 24 ∧ same = true ∧ consent = false := by
  simp [assess, bne_iff_ne, ordinary_iff]
  grind [ordinary_iff]

theorem sharing_iff (w : Work) (n : Nat) (same consent : Bool) :
    (assess w n same consent).2 = .shareProceedsAsAgreed ↔
      rights w = .authorWithUnitPriority ∧ n < 24 ∧ same = true ∧ consent = true := by
  simp [assess, bne_iff_ne]
  grind

theorem no_bar_iff (w : Work) (n : Nat) (same consent : Bool) :
    (assess w n same consent).2 = .noBarUnderThisClause ↔
      rights w = .authorWithUnitPriority ∧ (24 ≤ n ∨ same = false) := by
  simp [assess, bne_iff_ne]
  grind

theorem nonordinary (w : Work) (n : Nat) (same consent : Bool)
    (h : rights w ≠ .authorWithUnitPriority) :
    assess w n same consent = (rights w, .outsideOrdinaryRule) := by
  simp [assess, h]

theorem rights_invariant (w : Work) (m n : Nat) (a b c d : Bool) :
    (assess w m a b).1 = (assess w n c d).1 := rfl

theorem delivery_to_expiry (w : Work) (h : rights w = .authorWithUnitPriority)
    (n : Nat) (same consent : Bool) :
    assess w 0 true false = (.authorWithUnitPriority, .needsConsent) ∧
    assess w (24 + n) same consent = (.authorWithUnitPriority, .noBarUnderThisClause) := by
  simp [assess, h, show ¬ (24 + n < 24) by omega]

private def manuscript : Work :=
  ⟨true, true, false, false, false, false, false, false, false⟩

example : assess manuscript 23 true false = (.authorWithUnitPriority, .needsConsent) ∧
    assess manuscript 25 true false = (.authorWithUnitPriority, .noBarUnderThisClause) := by
  decide

example : assess { manuscript with listedMediaStaff := true } 25 true true =
    (.authorCreditUnitOtherRights, .outsideOrdinaryRule) := by decide

def demoOutput : IO Unit := do
  for n in [23, 24, 25] do
    IO.println s!"职务文稿交付后 {n} 个月，同方式许可第三人、未经同意：{repr (assess manuscript n true false)}"

end CnLaw.Semantics.EmploymentWork
