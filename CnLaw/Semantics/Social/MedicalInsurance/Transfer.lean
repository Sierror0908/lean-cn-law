import CnLaw.Kernel.Organization

/-!
《社会保险经办条例》（国务院令第765号，2023-12-01 施行）第13条第1、2款。
https://xzfg.moj.gov.cn/mobile/law/detail?LawID=1693

仅判断已确认参保、制度内转移时的条文效果。第3款跨制度转移另依规定。
各事实分别包含跨统筹地区这一要件，不能把一次跨区出行与区内迁户拼接。
-/

namespace CnLaw.Semantics.MedicalInsuranceTransfer

open CnLaw.Organization

/-- 以所涉参保关系选择分支。居住地指经常居住地，事实由外部查明。 -/
inductive Case where
  | employee (employmentAcross : FactStatus)
  | resident (registrationAcross residenceAcross : FactStatus)
  deriving Repr

/-- 限于前两款。随同转移不表示手续已办结，未触发也不表示禁止转移。 -/
inductive Effect where
  | followsEmployment
  | mayFollowUnderRules
  | notTriggered
  | undetermined
  deriving DecidableEq, Repr

def assess : Case → Effect
  | .employee .established => .followsEmployment
  | .employee .negated => .notTriggered
  | .employee .undetermined => .undetermined
  | .resident registration residence =>
    match registration.or residence with
    | .established => .mayFollowUnderRules
    | .negated => .notTriggered
    | .undetermined => .undetermined

theorem follows_iff (c : Case) :
    assess c = .followsEmployment ↔ c = .employee .established := by
  cases c with
  | employee e => cases e <;> simp [assess]
  | resident r h => cases r <;> cases h <;> simp [assess, FactStatus.or]

theorem employee_never_optional (e : FactStatus) :
    assess (.employee e) ≠ .mayFollowUnderRules := by
  cases e <;> decide

theorem employee_negative_iff (e : FactStatus) :
    assess (.employee e) = .notTriggered ↔ e = .negated := by
  cases e <;> decide

theorem employee_pending_iff (e : FactStatus) :
    assess (.employee e) = .undetermined ↔ e = .undetermined := by
  cases e <;> decide

theorem resident_permission_iff (r h : FactStatus) :
    assess (.resident r h) = .mayFollowUnderRules ↔
      r = .established ∨ h = .established := by
  cases r <;> cases h <;> decide

theorem resident_negative_iff (r h : FactStatus) :
    assess (.resident r h) = .notTriggered ↔ r = .negated ∧ h = .negated := by
  cases r <;> cases h <;> decide

theorem resident_pending_iff (r h : FactStatus) :
    assess (.resident r h) = .undetermined ↔
      r ≠ .established ∧ h ≠ .established ∧ (r = .undetermined ∨ h = .undetermined) := by
  cases r <;> cases h <;> decide

-- 户籍未动，经常居住地从甲统筹区迁到乙统筹区。
example : assess (.resident .negated .established) = .mayFollowUnderRules := rfl
-- 仅短期出差，户籍和经常居住地均未变化。
example : assess (.resident .negated .negated) = .notTriggered := rfl

end CnLaw.Semantics.MedicalInsuranceTransfer
