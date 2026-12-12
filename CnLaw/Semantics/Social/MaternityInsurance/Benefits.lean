import CnLaw.Generated.Social.SocialInsuranceLaw

/-!
《社会保险法》（2018 年修正）第 54–56 条，见 corpus/social_insurance_law.md。
两个申请共用缴费与身份事实，分别核验。none 表示相关事实待核，some true
表示进入国家规定下的待遇核验，some false 只排除本次主张的依据。
身份、费用归类及休假等情形由外部查明。不给出支付决定、天数或计发金额。
-/

namespace CnLaw.Semantics.MaternityBenefits

/-- 第 54 条。配偶分支限于仅凭未就业配偶身份申请。 -/
inductive Basis where
  | employee
  | nonEmployedSpouse
  | neither

/-- 第 55 条第（一）至（三）项及经确认不属于这些项目的费用。 -/
inductive Expense where
  | childbirth
  | familyPlanning
  | otherStatutory
  | outside

/-- 第 56 条第 1 款。首项指女职工生育享受产假，第二项指计划生育手术休假。 -/
inductive Circumstance where
  | maternityLeave
  | familyPlanningSurgeryLeave
  | otherStatutory
  | outside

structure Claim where
  premiumPaid : Option Bool
  basis : Option Basis

/-- 两项共用的事实缺失时均待核。已知未缴费只排除第 54 条已缴费路径。 -/
private def assess (c : Claim) (employee spouse : Option Bool) : Option Bool := do
  let paid ← c.premiumPaid
  let basis ← c.basis
  if !paid then return false
  match basis with
  | .employee => employee
  | .nonEmployedSpouse => spouse
  | .neither => some false

def medical (c : Claim) (item : Option Expense) : Option Bool :=
  let covered := item.map fun e => match e with
    | .childbirth | .familyPlanning | .otherStatutory => true
    | .outside => false
  assess c covered covered

def allowance (c : Claim) (event : Option Circumstance) : Option Bool :=
  assess c (event.map fun e => match e with
    | .maternityLeave | .familyPlanningSurgeryLeave | .otherStatutory => true
    | .outside => false) (some false)

theorem missing_common_facts (c : Claim) (item : Option Expense) (event : Option Circumstance)
    (h : c.premiumPaid = none ∨ c.basis = none) :
    medical c item = none ∧ allowance c event = none := by
  rcases h with h | h
  · simp [medical, allowance, assess, h]
  · cases hp : c.premiumPaid <;> simp [medical, allowance, assess, h, hp]

theorem unpaid (b : Basis) (item : Option Expense) (event : Option Circumstance) :
    medical ⟨some false, some b⟩ item = some false ∧
    allowance ⟨some false, some b⟩ event = some false := by
  exact ⟨rfl, rfl⟩

theorem neither_basis (item : Option Expense) (event : Option Circumstance) :
    medical ⟨some true, some .neither⟩ item = some false ∧
    allowance ⟨some true, some .neither⟩ event = some false := by
  exact ⟨rfl, rfl⟩

theorem medical_scope (b : Basis) (hb : b ≠ .neither) (e : Expense) :
    medical ⟨some true, some b⟩ (some e) = some true ↔ e ≠ .outside := by
  cases b <;> cases e <;> simp_all [medical, assess]

theorem employee_allowance_scope (e : Circumstance) :
    allowance ⟨some true, some .employee⟩ (some e) = some true ↔ e ≠ .outside := by
  cases e <;> simp [allowance, assess]

theorem missing_expense (b : Basis) (hb : b ≠ .neither) :
    medical ⟨some true, some b⟩ none = none := by
  cases b <;> simp_all [medical, assess]

theorem outside_expense (b : Basis) :
    medical ⟨some true, some b⟩ (some .outside) = some false := by
  cases b <;> rfl

theorem outside_event :
    allowance ⟨some true, some .employee⟩ (some .outside) = some false := rfl

theorem missing_employee_event :
    allowance ⟨some true, some .employee⟩ none = none := rfl

theorem same_medical_scope (item : Option Expense) :
    medical ⟨some true, some .employee⟩ item = medical ⟨some true, some .nonEmployedSpouse⟩ item := rfl

/-- 未就业配偶不需要提交职工休假事实，任何此类输入也不能补足职工身份。 -/
theorem spouse_no_allowance (event : Option Circumstance) :
    allowance ⟨some true, some .nonEmployedSpouse⟩ event = some false := rfl

/-- 男职工单位已缴费，未就业配偶生育后同时申请医疗费用和 98 天津贴。
申请天数不影响身份门槛。 -/
theorem spouse_joint_claim :
    let c : Claim := ⟨some true, some .nonEmployedSpouse⟩
    (medical c (some .childbirth), allowance c none) = (some true, some false) := rfl

end CnLaw.Semantics.MaternityBenefits
