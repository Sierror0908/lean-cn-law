import CnLaw.Kernel.Organization

/-!
人身安全保护令：法释〔2022〕17号第1–3、6条（2022-08-01施行），
反家庭暴力法第23、27条（2016-03-01施行）。只判断解释第2条路径。
See docs/protection-order.md for sources, scope and the meaning of negative results.
-/
namespace CnLaw.Semantics.ProtectionOrder

open CnLaw.Organization
open FactStatus

/-- 第2条两处“等”均为开放列举。其他情形由外部依法评价。 -/
inductive Cause where
  | oldAge | disability | seriousIllness | other (covered : FactStatus)

inductive Filer where
  | closeRelative | police | civilAffairs | womensFederation
  | residentsCommittee | villagersCommittee | disabledPersonsFederation
  | seniorsOrganization (lawfullyEstablished : FactStatus)
  | reliefManagementAgency | other (qualified : FactStatus)

def causeCovered : Cause → FactStatus
  | .other s => s
  | _ => established

def qualified : Filer → FactStatus
  | .seniorsOrganization s | .other s => s
  | _ => established

structure Application where
  cause : Cause
  unableBecauseOfCause : FactStatus
  filer : Filer
  accordsWithWishes : FactStatus
  /-- 以遭受家暴或面临其现实危险为由提出申请，区别于法院的证据判断。 -/
  allegesViolence : FactStatus
  allegesDanger : FactStatus
  otherFilingConditions : FactStatus

/-- 第3条的一个充分情形。侵害须由该跟踪行为造成。 -/
structure Stalking where
  betweenFamilyMembers : FactStatus
  repeated : FactStatus
  physicalHarm : FactStatus
  mentalHarm : FactStatus

def stalkingViolence (s : Stalking) : FactStatus :=
  s.betweenFamilyMembers.and (s.repeated.and (s.physicalHarm.or s.mentalHarm))

/-- 法院就相应事实作出的较大可能性评价。跟踪分支评价的是完整侵害事实，
不能从单项证据、行为标签或各要素的边际概率推算。 -/
structure Review where
  respondentClear : FactStatus
  requestSpecific : FactStatus
  familyStalking : Stalking
  stalkingWholeLikely : FactStatus
  otherViolenceLikely : FactStatus
  realDangerLikely : FactStatus

def mustAccept (a : Application) : FactStatus :=
  all [causeCovered a.cause, a.unableBecauseOfCause, qualified a.filer,
    a.accordsWithWishes, a.allegesViolence.or a.allegesDanger, a.otherFilingConditions]

def proofMet (r : Review) : FactStatus :=
  ((stalkingViolence r.familyStalking).and r.stalkingWholeLikely).or
    (r.otherViolenceLikely.or r.realDangerLikely)

structure CaseFile where
  application : Application
  review : Review
  divorceFiled : Bool

structure Result where
  acceptanceRequired : FactStatus
  issuancePermitted : FactStatus
  deriving DecidableEq, Repr

def evaluate (c : CaseFile) : Result :=
  let a := mustAccept c.application
  let r := c.review
  ⟨a, all [a, r.respondentClear, r.requestSpecific, proofMet r]⟩

private theorem either (x y : FactStatus) :
    x.or y = established ↔ x = established ∨ y = established := by
  cases x <;> cases y <;> decide

theorem stalking_iff (s : Stalking) :
    stalkingViolence s = established ↔
      s.betweenFamilyMembers = established ∧ s.repeated = established ∧
      (s.physicalHarm = established ∨ s.mentalHarm = established) := by
  simp only [stalkingViolence, and_eq_established_iff, either]

theorem accept_iff (a : Application) :
    mustAccept a = established ↔
      causeCovered a.cause = established ∧ a.unableBecauseOfCause = established ∧
      qualified a.filer = established ∧ a.accordsWithWishes = established ∧
      (a.allegesViolence = established ∨ a.allegesDanger = established) ∧
      a.otherFilingConditions = established := by
  simp [mustAccept, FactStatus.all, and_eq_established_iff, either]

theorem issue_iff (c : CaseFile) :
    (evaluate c).issuancePermitted = established ↔
      (evaluate c).acceptanceRequired = established ∧
      c.review.respondentClear = established ∧ c.review.requestSpecific = established ∧
      ((stalkingViolence c.review.familyStalking = established ∧
        c.review.stalkingWholeLikely = established) ∨
       c.review.otherViolenceLikely = established ∨ c.review.realDangerLikely = established) := by
  simp [evaluate, FactStatus.all, proofMet, and_eq_established_iff, either]

theorem divorce_irrelevant (c : CaseFile) (b : Bool) :
    evaluate { c with divorceFiled := b } = evaluate c := rfl

theorem review_independent_acceptance (c : CaseFile) (r : Review) :
    (evaluate { c with review := r }).acceptanceRequired =
      (evaluate c).acceptanceRequired := rfl

private theorem and_yes (s : FactStatus) : s.and established = s := by
  cases s <;> rfl

/-- 其余要件齐备时，两阶段结果均精确反映代请资格，包含待查情形。 -/
theorem proxy_boundary (c : CaseFile)
    (hg : c.application.allegesViolence.or c.application.allegesDanger = established)
    (ho : c.application.otherFilingConditions = established)
    (hr : c.review.respondentClear = established) (hq : c.review.requestSpecific = established)
    (hp : proofMet c.review = established) :
    let a := c.application
    let status := all [causeCovered a.cause, a.unableBecauseOfCause,
      qualified a.filer, a.accordsWithWishes]
    evaluate c = ⟨status, status⟩ := by
  simp only [evaluate, mustAccept, hg, ho, hr, hq, hp, FactStatus.all, and_yes]

/-- 无已往家暴分支支持时，现实危险可独立支持发令；未决与未达标有别。 -/
theorem danger_boundary (c : CaseFile) (ha : mustAccept c.application = established)
    (hr : c.review.respondentClear = established) (hq : c.review.requestSpecific = established)
    (hs : c.review.stalkingWholeLikely = negated)
    (hv : c.review.otherViolenceLikely = negated) :
    evaluate c = ⟨established, c.review.realDangerLikely⟩ := by
  simp only [evaluate, proofMet, ha, hr, hq, hs, hv]
  cases stalkingViolence c.review.familyStalking <;> cases c.review.realDangerLikely <;> rfl

/-- 重病致无法申请，近亲属依本人意愿代请，家庭成员经常性跟踪造成精神侵害。 -/
def illnessCase (courtAssessment : FactStatus) : CaseFile where
  application := ⟨.seriousIllness, established, .closeRelative, established,
    established, negated, established⟩
  review := ⟨established, established, ⟨established, established, negated, established⟩,
    courtAssessment, negated, negated⟩
  divorceFiled := false

theorem illness_stalking_boundary (assessment : FactStatus) :
    evaluate (illnessCase assessment) = ⟨established, assessment⟩ := by
  cases assessment <;> rfl

end CnLaw.Semantics.ProtectionOrder
