import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Kernel.TextPosition

/-!
《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》
（法释〔2020〕26号，2021 年 1 月 1 日起施行）第十四条。
逐项核验法院对新增诉讼请求的程序义务。请求与讼争劳动争议的关系由外部认定。
-/

namespace CnLaw.Semantics.LaborAddedClaim

def source : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_14 [1]

theorem source_exists : source.isSome = true := by decide

/-- 无法确定不可分性，不能据此推定为独立劳动争议。 -/
inductive Relation where
  | inseparable
  | independentLaborDispute
  | undetermined
  deriving DecidableEq, Repr

/-- 仅对法院受理劳动争议案件后当事人增加的请求记录关系。 -/
inductive Claim where
  | beforeAcceptance
  | noAddedClaim
  | addedAfterAcceptance (relation : Relation)
  deriving DecidableEq, Repr

inductive Outcome where
  | outsideScope
  | pendingClassification
  | hearTogether
  | informPartyToApplyForLaborArbitration
  deriving DecidableEq, Repr

/-- 告知申请仲裁不表示法院移送案件，也不要求原争议重新仲裁。 -/
def assess : Claim → Outcome
  | .beforeAcceptance | .noAddedClaim => .outsideScope
  | .addedAfterAcceptance .undetermined => .pendingClassification
  | .addedAfterAcceptance .inseparable => .hearTogether
  | .addedAfterAcceptance .independentLaborDispute => .informPartyToApplyForLaborArbitration

theorem outside_scope_iff (c : Claim) :
    assess c = .outsideScope ↔ c = .beforeAcceptance ∨ c = .noAddedClaim := by
  cases c with
  | addedAfterAcceptance r => cases r <;> decide
  | _ => decide

theorem pending_iff (c : Claim) :
    assess c = .pendingClassification ↔ c = .addedAfterAcceptance .undetermined := by
  cases c with
  | addedAfterAcceptance r => cases r <;> decide
  | _ => decide

theorem hear_together_iff (c : Claim) :
    assess c = .hearTogether ↔ c = .addedAfterAcceptance .inseparable := by
  cases c with
  | addedAfterAcceptance r => cases r <;> decide
  | _ => decide

theorem arbitration_notice_iff (c : Claim) :
    assess c = .informPartyToApplyForLaborArbitration ↔
      c = .addedAfterAcceptance .independentLaborDispute := by
  cases c with
  | addedAfterAcceptance r => cases r <;> decide
  | _ => decide

-- 甲、乙的新增请求分别核验。
example : [.addedAfterAcceptance .inseparable, .addedAfterAcceptance .independentLaborDispute].map
    assess = [.hearTogether, .informPartyToApplyForLaborArbitration] := by decide

end CnLaw.Semantics.LaborAddedClaim
