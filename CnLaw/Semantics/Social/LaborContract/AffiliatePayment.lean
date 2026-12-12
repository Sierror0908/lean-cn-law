import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.Social.LaborDisputeInterp2
import CnLaw.Kernel.Organization

/-!
《最高人民法院关于审理劳动争议案件适用法律问题的解释（二）》
（法释〔2025〕12号，2025-09-01 施行）第3条第2款及第1款第（二）项。
限已核定本解释适用的案件。按同一劳动者、同组单位、同一期间和同一给付事项判断。
-/

namespace CnLaw.Semantics.LaborAffiliatePayment

open CnLaw.Organization

private def sourceAt (path : StructuralPath) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp2.sec_3 path

theorem source_locations_exist :
    (sourceAt [1, 2]).isSome = true ∧ (sourceAt [2]).isSome = true := by decide

structure Facts where
  /-- 多个存在关联关系的单位交替或者同时用工。 -/
  affiliatedUse : FactStatus
  writtenContract : FactStatus
  /-- 经用工管理行为及工时、工作内容、报酬支付、社保缴费等综合审查，
  所请求的单位符合前款第二项的用工事实要求。由外部认定。 -/
  employmentFacts : FactStatus
  /-- 劳动者请求这些单位共同承担支付劳动报酬、福利待遇等责任。 -/
  jointRequest : FactStatus
  /-- 关联单位之间已依法就本项给付作出约定。 -/
  lawfulAgreement : FactStatus
  /-- 劳动者同意该项约定。未查明时填 undetermined。 -/
  consent : FactStatus
  deriving Repr

def scope (f : Facts) : FactStatus :=
  f.affiliatedUse.and (f.writtenContract.not.and (f.employmentFacts.and f.jointRequest))

inductive Result where
  | outside
  | pending
  | support
  | exceptionApplies
  deriving DecidableEq, Repr

/-- 但书仅排除本款的支持规则，不裁定各单位最终责任或是否连带。 -/
private def classify : FactStatus → FactStatus → Result
  | .negated, _ => .outside
  | .established, .negated => .support
  | .established, .established => .exceptionApplies
  | _, _ => .pending

def assess (f : Facts) : Result :=
  classify (scope f) (f.lawfulAgreement.and f.consent)

theorem scope_iff (f : Facts) :
    scope f = .established ↔ f.affiliatedUse = .established ∧
      f.writtenContract = .negated ∧ f.employmentFacts = .established ∧
      f.jointRequest = .established := by
  simp only [scope, FactStatus.and_eq_established_iff]
  cases f.writtenContract <;> simp [FactStatus.not]

theorem outside_iff (f : Facts) :
    assess f = .outside ↔ f.affiliatedUse = .negated ∨
      f.writtenContract = .established ∨ f.employmentFacts = .negated ∨
      f.jointRequest = .negated := by
  have neg (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  have out (a b : FactStatus) : classify a b = .outside ↔ a = .negated := by
    cases a <;> cases b <;> decide
  simp only [assess, out, scope, neg]
  cases f.writtenContract <;> simp [FactStatus.not]

theorem support_iff (f : Facts) :
    assess f = .support ↔ scope f = .established ∧
      (f.lawfulAgreement = .negated ∨ f.consent = .negated) := by
  unfold assess
  cases scope f <;> cases f.lawfulAgreement <;> cases f.consent <;> decide

theorem exception_iff (f : Facts) :
    assess f = .exceptionApplies ↔ scope f = .established ∧
      f.lawfulAgreement = .established ∧ f.consent = .established := by
  unfold assess
  cases scope f <;> cases f.lawfulAgreement <;> cases f.consent <;> decide

theorem pending_iff (f : Facts) :
    assess f = .pending ↔ scope f = .undetermined ∨
      (scope f = .established ∧ f.lawfulAgreement.and f.consent = .undetermined) := by
  unfold assess
  cases scope f <;> cases f.lawfulAgreement.and f.consent <;> decide

/-- 即使约定是否合法尚未查明，已查明劳动者未同意即足以排除但书。 -/
theorem support_without_consent (f : Facts) (hs : scope f = .established)
    (hc : f.consent = .negated) : assess f = .support :=
  (support_iff f).mpr ⟨hs, Or.inr hc⟩

/-- 甲乙交替用工，未签书面合同，劳动者请求共同付薪。假设由甲付薪的内部约定合法。 -/
private def wageClaim : Facts where
  affiliatedUse := .established
  writtenContract := .negated
  employmentFacts := .established
  jointRequest := .established
  lawfulAgreement := .established
  consent := .negated

theorem wage_consent_boundary :
    assess wageClaim = .support ∧
    assess { wageClaim with consent := .undetermined } = .pending ∧
    assess { wageClaim with consent := .established } = .exceptionApplies ∧
    assess { wageClaim with writtenContract := .established } = .outside := by decide

end CnLaw.Semantics.LaborAffiliatePayment
