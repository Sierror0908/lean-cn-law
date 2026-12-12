import Init

/-!
# 事业单位工作人员处分规定（人社部发〔2023〕58号）第2、4、14、26、43条
https://zsgx.mohrss.gov.cn/zsgx/htmlDocument/2024-01-10/detail_49961.html

以第42条时际适用已核定为前提。分别查询在职程序限制和退休后实体效果。
-/
namespace CnLaw.Semantics.InstitutionRetirement

inductive Role where
  | management
  | other

inductive Stage where
  | preliminary
  | underInvestigation
  | closed

/-- 第26条第2款，仅问本款是否禁止所在单位为在职被调查人办理退休。 -/
def retirementBar (_role : Role) : Stage → Bool
  | .underInvestigation => true
  | _ => false

theorem retirementBar_iff (r : Role) (s : Stage) :
    retirementBar r s = true ↔ s = .underInvestigation := by
  cases s <;> simp [retirementBar]

inductive ConductTime where
  | beforeRetirement
  | afterRetirement

/-- 第4条，应受的处分种类，不表示已经作出处分决定。 -/
inductive Sanction where
  | warning
  | demerit
  | lowerPostGrade
  | dismissal

inductive Finding where
  | unresolved
  | noSanction
  | warrants (level : Sanction)

inductive BenefitDuty where
  | notTriggered
  | adjust
  deriving Repr

/-- 最后一项同时表示可以立案调查、不再作出处分决定，并给出第14条待遇结论。 -/
inductive Result where
  | referToPublicOfficialsSanctionsLaw
  | pending
  | noArticle14Trigger
  | mayInvestigateWithoutDecision (duty : BenefitDuty)
  deriving Repr

def retired (role : Role) (_when : ConductTime) (finding : Finding) : Result :=
  match role, finding with
  | .management, _ => .referToPublicOfficialsSanctionsLaw
  | .other, .unresolved => .pending
  | .other, .noSanction => .noArticle14Trigger
  | .other, .warrants level =>
    .mayInvestigateWithoutDecision (match level with
      | .warning | .demerit => .notTriggered
      | .lowerPostGrade | .dismissal => .adjust)

theorem management_referral (t : ConductTime) (f : Finding) :
    retired .management t f = .referToPublicOfficialsSanctionsLaw := by cases f <;> rfl

theorem unresolved_and_noSanction (t : ConductTime) :
    retired .other t .unresolved = .pending ∧
    retired .other t .noSanction = .noArticle14Trigger := by exact ⟨rfl, rfl⟩

theorem investigation_iff (r : Role) (t : ConductTime) (f : Finding) :
    (∃ d, retired r t f = .mayInvestigateWithoutDecision d) ↔
      r = .other ∧ ∃ level, f = .warrants level := by
  cases r <;> cases f <;> simp [retired]

theorem adjustment_iff (r : Role) (t : ConductTime) (f : Finding) :
    retired r t f = .mayInvestigateWithoutDecision .adjust ↔
      r = .other ∧ (f = .warrants .lowerPostGrade ∨ f = .warrants .dismissal) := by
  cases r <;> cases f <;> simp [retired]
  rename_i level
  cases level <;> simp

theorem below_threshold_iff (r : Role) (t : ConductTime) (f : Finding) :
    retired r t f = .mayInvestigateWithoutDecision .notTriggered ↔
      r = .other ∧ (f = .warrants .warning ∨ f = .warrants .demerit) := by
  cases r <;> cases f <;> simp [retired]
  rename_i level
  cases level <;> simp

def demoOutput : IO Unit := do
  let check := fun level => retired .other .beforeRetirement (.warrants level)
  IO.println s!"事业单位非管理人员退休前行为（已退休）：记过 {repr (check .demerit)}，降低岗位等级 {repr (check .lowerPostGrade)}"
  IO.println s!"在职立案调查期间单位不得办理退休：{retirementBar .other .underInvestigation}"

end CnLaw.Semantics.InstitutionRetirement
