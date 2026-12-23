import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国行政许可法》审查决定、期限与送达：准予与不予许可决定、证件颁发、公开、全国效力及法定期限

本文件核对 2003-08-27 通过、2019-04-23 修正施行的《中华人民共和国行政许可法》（`cn_04_043`）第37条、第38条、第39条、第40条、第41条、第42条、第43条、第44条与第45条：行政机关对行政许可申请审查后，除当场作出决定的外，应当在法定期限内按照规定程序作出行政许可决定；申请符合法定条件、标准的应当依法作出准予行政许可的书面决定，作出不予许可书面决定的应当说明理由并告知复议、诉讼权利；作出准予许可决定需要颁发行政许可证件的应当颁发加盖本行政机关印章的行政许可证件；准予行政许可决定应当予以公开，公众有权查阅；法律、行政法规设定且适用范围没有地域限制的行政许可在全国范围内有效；除当场决定外应当自受理之日起二十日内作出决定、经本机关负责人批准延长十日并告知理由的为三十日，统一办理、联合办理、集中办理的不得超过四十五日、经本级人民政府负责人批准延长十五日并告知理由的为六十日；下级行政机关应当自受理之日起二十日内审查完毕；作出准予决定后应当自作出决定之日起十日内颁发、送达许可证件或者加贴标签、加盖印章；依法需要听证、招标、拍卖、检验、检测、检疫、鉴定和专家评审的所需时间不计算在内，并应当将所需时间书面告知申请人。

每个模型只覆盖条文的一个义务、禁止结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定；期限模型以 `Option Nat` 天数加阈值判定，未提供天数的为未定。
-/

open CnLaw CnLaw.Organization

namespace CnLaw.Semantics.Administrative.Licensing.DecisionAndTimeLimits

/-- 第37条：审查后依法定期限和程序作出决定 -/
@[legal_model] structure Art37DecisionOutcome where
  /-- 审查完毕且未当场作出行政许可决定时，应当在法定期限内按照规定程序作出行政许可决定的义务成立 -/
  dutyApplies : FactStatus
  /-- 未在法定期限内或者未按照规定程序作出行政许可决定 -/
  violated : FactStatus

@[legal_model] def art37Decision :
    LegalModel (FactStatus → FactStatus → FactStatus → Art37DecisionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 37 "1"
       "行政机关对行政许可申请进行审查后，除当场作出行政许可决定的外，应当在法定期限内按照规定程序作出行政许可决定。"
     methods := [.literal]
     conclusion := "对行政许可申请审查完毕（`reviewCompleted`），且未当场作出行政许可决定（`madeOnTheSpot` 为否定）时，在法定期限内按照规定程序作出行政许可决定（`decisionWithinTimeAndProcedure`）的义务（`dutyApplies`）成立；义务成立而未在法定期限内或者未按照规定程序作出决定的，违反（`violated`）成立；义务成立而决定情况未定时未定。当场作出行政许可决定（`madeOnTheSpot` 明确肯定）的，本模型不设该义务。"
     scopeNote := "只核第37条“行政机关对行政许可申请进行审查后，除当场作出行政许可决定的外，应当在法定期限内按照规定程序作出行政许可决定”。第一事实按条文原文以是否“当场作出行政许可决定”的实际事实判断，不以第42条第1款的“可以当场作出”判断；客观上可以当场作出但并未当场作出的，不属于本模型的当场除外，仍落入本模型。法定期限的具体长度由第42条至第45条另设模型；决定的实体内容（准予或者不予）另设模型。"
     externalFacts := [
       "行政机关对行政许可申请已经审查完毕的事实",
       "行政机关已经当场作出行政许可决定的事实（已经当场作出为肯定，未当场作出为否定）",
       "在法定期限内按照规定程序作出行政许可决定的事实"
     ] },
   fun reviewCompleted madeOnTheSpot decisionWithinTimeAndProcedure =>
     let duty := reviewCompleted.and madeOnTheSpot.not
     { dutyApplies := duty
       violated := duty.and decisionWithinTimeAndProcedure.not }⟩

-- `reviewCompleted`：行政机关对行政许可申请已经审查完毕
-- `madeOnTheSpot`：行政机关已经当场作出行政许可决定
-- `decisionWithinTimeAndProcedure`：在法定期限内按照规定程序作出行政许可决定

theorem art37_duty_iff (a b c : FactStatus) :
    (art37Decision.expected a b c).dutyApplies = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art37_duty_negated_iff (a b c : FactStatus) :
    (art37Decision.expected a b c).dutyApplies = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art37_duty_undetermined_iff (a b c : FactStatus) :
    (art37Decision.expected a b c).dutyApplies = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art37_violation_iff (a b c : FactStatus) :
    (art37Decision.expected a b c).violated = .established ↔
      a = .established ∧ b = .negated ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art37_violation_negated_iff (a b c : FactStatus) :
    (art37Decision.expected a b c).violated = .negated ↔
      a = .negated ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art37_violation_undetermined_iff (a b c : FactStatus) :
    (art37Decision.expected a b c).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art37_boundaries :
    (art37Decision.expected .established .negated .negated).violated = .established ∧
      (art37Decision.expected .established .negated .established).violated = .negated ∧
      (art37Decision.expected .established .established .negated).violated = .negated ∧
      (art37Decision.expected .established .undetermined .negated).violated = .undetermined ∧
      (art37Decision.expected .established .negated .negated).dutyApplies = .established := by
  decide

theorem art37_unknown_boundaries :
    (art37Decision.expected .established .negated .undetermined).violated = .undetermined ∧
      (art37Decision.expected .undetermined .negated .negated).violated = .undetermined ∧
      (art37Decision.expected .undetermined .negated .established).violated = .negated ∧
      (art37Decision.expected .undetermined .negated .undetermined).dutyApplies = .undetermined ∧
      (art37Decision.expected .established .undetermined .negated).dutyApplies = .undetermined := by
  decide

/-- 第38条第1款：符合条件、标准的应当作出准予许可的书面决定 -/
@[legal_model] structure Art38ApprovalOutcome where
  /-- 申请符合法定条件、标准时依法作出准予行政许可书面决定的义务成立 -/
  dutyApplies : FactStatus
  /-- 申请符合法定条件、标准而未作出准予行政许可的书面决定 -/
  violated : FactStatus

@[legal_model] def art38Approval :
    LegalModel (FactStatus → FactStatus → Art38ApprovalOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 38 "1"
       "申请人的申请符合法定条件、标准的，行政机关应当依法作出准予行政许可的书面决定。"
     methods := [.literal]
     conclusion := "申请人的申请符合法定条件、标准（`applicationMeetsConditionsStandards`）时，依法作出准予行政许可的书面决定（`writtenApprovalDecisionMade`）的义务（`dutyApplies`）成立；义务成立而未作出书面准予决定的，违反（`violated`）成立；义务成立而决定情况未定时未定。"
     scopeNote := "只核第38条第1款“申请人的申请符合法定条件、标准的，行政机关应当依法作出准予行政许可的书面决定”。法定条件、标准的具体内容和审查方法不在本模型范围；不予许可的书面决定另设模型；决定期限适用第42条等另设模型。"
     externalFacts := [
       "申请人的行政许可申请符合法定条件、标准的事实",
       "行政机关依法作出准予行政许可书面决定的事实"
     ] },
   fun applicationMeetsConditionsStandards writtenApprovalDecisionMade =>
     { dutyApplies := applicationMeetsConditionsStandards
       violated := applicationMeetsConditionsStandards.and writtenApprovalDecisionMade.not }⟩

-- `applicationMeetsConditionsStandards`：申请人的申请符合法定条件、标准
-- `writtenApprovalDecisionMade`：依法作出准予行政许可的书面决定

theorem art38_approval_duty_iff (a b : FactStatus) :
    (art38Approval.expected a b).dutyApplies = .established ↔ a = .established := by
  cases a <;> cases b <;> decide

theorem art38_approval_duty_negated_iff (a b : FactStatus) :
    (art38Approval.expected a b).dutyApplies = .negated ↔ a = .negated := by
  cases a <;> cases b <;> decide

theorem art38_approval_duty_undetermined_iff (a b : FactStatus) :
    (art38Approval.expected a b).dutyApplies = .undetermined ↔ a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art38_approval_violation_iff (a b : FactStatus) :
    (art38Approval.expected a b).violated = .established ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art38_approval_violation_negated_iff (a b : FactStatus) :
    (art38Approval.expected a b).violated = .negated ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art38_approval_violation_undetermined_iff (a b : FactStatus) :
    (art38Approval.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art38_approval_boundaries :
    (art38Approval.expected .established .negated).violated = .established ∧
      (art38Approval.expected .established .established).violated = .negated ∧
      (art38Approval.expected .negated .negated).violated = .negated ∧
      (art38Approval.expected .established .negated).dutyApplies = .established := by
  decide

theorem art38_approval_unknown_boundaries :
    (art38Approval.expected .established .undetermined).violated = .undetermined ∧
      (art38Approval.expected .undetermined .negated).violated = .undetermined ∧
      (art38Approval.expected .undetermined .established).violated = .negated ∧
      (art38Approval.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第38条第2款：不予许可书面决定的说明理由与权利告知义务 -/
@[legal_model] structure Art38RejectionOutcome where
  /-- 作出不予行政许可书面决定时说明理由并告知救济权利人的义务成立 -/
  dutyApplies : FactStatus
  /-- 作出不予许可的书面决定而未说明理由或者未告知复议、诉讼权利 -/
  violated : FactStatus

@[legal_model] def art38Rejection :
    LegalModel (FactStatus → FactStatus → Art38RejectionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 38 "2"
       "行政机关依法作出不予行政许可的书面决定的，应当说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利。"
     methods := [.literal]
     conclusion := "依法作出不予行政许可的书面决定（`writtenRejectionDecisionMade`）时，说明理由并告知申请人享有依法申请行政复议或者提起行政诉讼权利（`reasonAndRightsInformed`）的义务（`dutyApplies`）成立；义务成立而未说明理由或者未告知权利的，违反（`violated`）成立；义务成立而说明、告知情况未定时未定。"
     scopeNote := "只核第38条第2款“行政机关依法作出不予行政许可的书面决定的，应当说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利”。说明理由的程度、告知的形式以及救济期限不在本模型范围；准予许可的书面决定另设模型。"
     externalFacts := [
       "行政机关依法作出不予行政许可书面决定的事实",
       "在书面决定中说明理由并告知申请人享有依法申请行政复议或者提起行政诉讼权利的事实"
     ] },
   fun writtenRejectionDecisionMade reasonAndRightsInformed =>
     { dutyApplies := writtenRejectionDecisionMade
       violated := writtenRejectionDecisionMade.and reasonAndRightsInformed.not }⟩

-- `writtenRejectionDecisionMade`：依法作出不予行政许可的书面决定
-- `reasonAndRightsInformed`：说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利

theorem art38_rejection_duty_iff (a b : FactStatus) :
    (art38Rejection.expected a b).dutyApplies = .established ↔ a = .established := by
  cases a <;> cases b <;> decide

theorem art38_rejection_duty_negated_iff (a b : FactStatus) :
    (art38Rejection.expected a b).dutyApplies = .negated ↔ a = .negated := by
  cases a <;> cases b <;> decide

theorem art38_rejection_duty_undetermined_iff (a b : FactStatus) :
    (art38Rejection.expected a b).dutyApplies = .undetermined ↔ a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art38_rejection_violation_iff (a b : FactStatus) :
    (art38Rejection.expected a b).violated = .established ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art38_rejection_violation_negated_iff (a b : FactStatus) :
    (art38Rejection.expected a b).violated = .negated ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art38_rejection_violation_undetermined_iff (a b : FactStatus) :
    (art38Rejection.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art38_rejection_boundaries :
    (art38Rejection.expected .established .negated).violated = .established ∧
      (art38Rejection.expected .established .established).violated = .negated ∧
      (art38Rejection.expected .negated .negated).violated = .negated ∧
      (art38Rejection.expected .established .negated).dutyApplies = .established := by
  decide

theorem art38_rejection_unknown_boundaries :
    (art38Rejection.expected .established .undetermined).violated = .undetermined ∧
      (art38Rejection.expected .undetermined .negated).violated = .undetermined ∧
      (art38Rejection.expected .undetermined .established).violated = .negated ∧
      (art38Rejection.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第39条第1款：颁发加盖印章的行政许可证件 -/
@[legal_model] structure Art39CertificateOutcome where
  /-- 作出准予许可决定需要颁发行政许可证件时向申请人颁发加盖印章的许可证件的义务成立 -/
  dutyApplies : FactStatus
  /-- 未向申请人颁发加盖本行政机关印章的行政许可证件 -/
  violated : FactStatus

@[legal_model] def art39Certificate :
    LegalModel (FactStatus → FactStatus → Art39CertificateOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 39 "1"
       "行政机关作出准予行政许可的决定，需要颁发行政许可证件的，应当向申请人颁发加盖本行政机关印章的下列行政许可证件：（一）许可证、执照或者其他许可证书；（二）资格证、资质证或者其他合格证书；（三）行政机关的批准文件或者证明文件；（四）法律、法规规定的其他行政许可证件。"
     methods := [.literal]
     conclusion := "作出准予行政许可的决定且需要颁发行政许可证件（`approvalDecisionRequiresCertificate`）时，向申请人颁发加盖本行政机关印章的行政许可证件（`certificateIssuedWithSeal`）的义务（`dutyApplies`）成立；义务成立而未颁发的，违反（`violated`）成立；义务成立而颁发情况未定时未定。"
     scopeNote := "只核第39条第1款颁发加盖本行政机关印章的行政许可证件：许可证、执照或者其他许可证书，资格证、资质证或者其他合格证书，行政机关的批准文件或者证明文件，法律、法规规定的其他行政许可证件。证件的具体类型、编号和送达方式不在本模型范围；第39条第2款检验、检测、检疫合格后加贴标签或者加盖印章的授权未单列模型；颁发、送达期限另设时间模型。"
     externalFacts := [
       "行政机关作出准予行政许可决定且需要颁发行政许可证件的事实",
       "行政机关向申请人颁发加盖本行政机关印章的行政许可证件的事实"
     ] },
   fun approvalDecisionRequiresCertificate certificateIssuedWithSeal =>
     { dutyApplies := approvalDecisionRequiresCertificate
       violated := approvalDecisionRequiresCertificate.and certificateIssuedWithSeal.not }⟩

-- `approvalDecisionRequiresCertificate`：作出准予行政许可的决定且需要颁发行政许可证件
-- `certificateIssuedWithSeal`：向申请人颁发加盖本行政机关印章的行政许可证件

theorem art39_certificate_duty_iff (a b : FactStatus) :
    (art39Certificate.expected a b).dutyApplies = .established ↔ a = .established := by
  cases a <;> cases b <;> decide

theorem art39_certificate_duty_negated_iff (a b : FactStatus) :
    (art39Certificate.expected a b).dutyApplies = .negated ↔ a = .negated := by
  cases a <;> cases b <;> decide

theorem art39_certificate_duty_undetermined_iff (a b : FactStatus) :
    (art39Certificate.expected a b).dutyApplies = .undetermined ↔ a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art39_certificate_violation_iff (a b : FactStatus) :
    (art39Certificate.expected a b).violated = .established ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art39_certificate_violation_negated_iff (a b : FactStatus) :
    (art39Certificate.expected a b).violated = .negated ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art39_certificate_violation_undetermined_iff (a b : FactStatus) :
    (art39Certificate.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art39_certificate_boundaries :
    (art39Certificate.expected .established .negated).violated = .established ∧
      (art39Certificate.expected .established .established).violated = .negated ∧
      (art39Certificate.expected .negated .negated).violated = .negated ∧
      (art39Certificate.expected .established .negated).dutyApplies = .established := by
  decide

theorem art39_certificate_unknown_boundaries :
    (art39Certificate.expected .established .undetermined).violated = .undetermined ∧
      (art39Certificate.expected .undetermined .negated).violated = .undetermined ∧
      (art39Certificate.expected .undetermined .established).violated = .negated ∧
      (art39Certificate.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第40条：准予行政许可决定的公开 -/
@[legal_model] structure Art40PublicationOutcome where
  /-- 准予行政许可决定应当公开的义务成立 -/
  dutyApplies : FactStatus
  /-- 未将准予行政许可决定予以公开 -/
  violated : FactStatus

@[legal_model] def art40Publication :
    LegalModel (FactStatus → FactStatus → Art40PublicationOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 40 "1"
       "行政机关作出的准予行政许可决定，应当予以公开，公众有权查阅。"
     methods := [.literal]
     conclusion := "行政机关作出准予行政许可决定（`approvalDecisionMade`）时，将准予行政许可决定予以公开、供公众查阅（`approvalDecisionPublished`）的义务（`dutyApplies`）成立；义务成立而未公开的，违反（`violated`）成立；义务成立而公开情况未定时未定。"
     scopeNote := "只核第40条“行政机关作出的准予行政许可决定，应当予以公开，公众有权查阅”。公开的载体、时间和范围不在本模型范围；涉及国家秘密、商业秘密或者个人隐私的依法处理不在本模型范围；不予许可决定是否公开不适用本条。"
     externalFacts := [
       "行政机关作出准予行政许可决定的事实",
       "已将准予行政许可决定予以公开供公众查阅的事实"
     ] },
   fun approvalDecisionMade approvalDecisionPublished =>
     { dutyApplies := approvalDecisionMade
       violated := approvalDecisionMade.and approvalDecisionPublished.not }⟩

-- `approvalDecisionMade`：行政机关作出准予行政许可决定
-- `approvalDecisionPublished`：将准予行政许可决定予以公开，供公众查阅

theorem art40_duty_iff (a b : FactStatus) :
    (art40Publication.expected a b).dutyApplies = .established ↔ a = .established := by
  cases a <;> cases b <;> decide

theorem art40_duty_negated_iff (a b : FactStatus) :
    (art40Publication.expected a b).dutyApplies = .negated ↔ a = .negated := by
  cases a <;> cases b <;> decide

theorem art40_duty_undetermined_iff (a b : FactStatus) :
    (art40Publication.expected a b).dutyApplies = .undetermined ↔ a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art40_violation_iff (a b : FactStatus) :
    (art40Publication.expected a b).violated = .established ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art40_violation_negated_iff (a b : FactStatus) :
    (art40Publication.expected a b).violated = .negated ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art40_violation_undetermined_iff (a b : FactStatus) :
    (art40Publication.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art40_boundaries :
    (art40Publication.expected .established .negated).violated = .established ∧
      (art40Publication.expected .established .established).violated = .negated ∧
      (art40Publication.expected .negated .negated).violated = .negated ∧
      (art40Publication.expected .established .negated).dutyApplies = .established := by
  decide

theorem art40_unknown_boundaries :
    (art40Publication.expected .established .undetermined).violated = .undetermined ∧
      (art40Publication.expected .undetermined .negated).violated = .undetermined ∧
      (art40Publication.expected .undetermined .established).violated = .negated ∧
      (art40Publication.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第41条：法律、行政法规设定且无地域限制的许可在全国范围内有效 -/
@[legal_model] def art41NationalEffect :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 41 "1"
       "法律、行政法规设定的行政许可，其适用范围没有地域限制的，申请人取得的行政许可在全国范围内有效。"
     methods := [.literal]
     conclusion := "行政许可由法律、行政法规设定（`establishedByLawOrAdminReg`），且其适用范围没有地域限制（`noTerritorialRestriction`）的，申请人取得的行政许可在全国范围内有效（输出）成立；任一条件明确否定时否定；任一条件未定时未定。"
     scopeNote := "只核第41条“法律、行政法规设定的行政许可，其适用范围没有地域限制的，申请人取得的行政许可在全国范围内有效”。地方性法规、省级政府规章设定的行政许可以及有地域限制的许可不在本模型范围；全国范围内有效的具体表现（异地使用、备案等）不在本模型范围。"
     externalFacts := [
       "该行政许可由法律、行政法规设定的事实",
       "该行政许可的适用范围没有地域限制的事实"
     ] },
   fun a b =>
     a.and b⟩

-- `establishedByLawOrAdminReg`：行政许可由法律、行政法规设定
-- `noTerritorialRestriction`：该行政许可的适用范围没有地域限制

theorem art41_iff (a : FactStatus) (b : FactStatus) :
    art41NationalEffect.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art41_negated_iff (a : FactStatus) (b : FactStatus) :
    art41NationalEffect.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art41_undetermined_iff (a : FactStatus) (b : FactStatus) :
    art41NationalEffect.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art41_boundaries :
    art41NationalEffect.expected .established .established = .established ∧
      art41NationalEffect.expected .negated .established = .negated ∧
      art41NationalEffect.expected .undetermined .established = .undetermined ∧
      art41NationalEffect.expected .established .negated = .negated := by
  decide

theorem art41_unknown_boundaries :
    art41NationalEffect.expected .undetermined .established = .undetermined ∧
      art41NationalEffect.expected .undetermined .undetermined = .undetermined ∧
      art41NationalEffect.expected .established .negated = .negated ∧
      art41NationalEffect.expected .negated .undetermined = .negated := by
  decide
/-- 第42条第1款：一般行政许可决定的二十日、三十日期限 -/
@[legal_model] def art42GeneralTimeLimit :
    LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 42 "1"
       "除可以当场作出行政许可决定的外，行政机关应当自受理行政许可申请之日起二十日内作出行政许可决定。二十日内不能作出决定的，经本行政机关负责人批准，可以延长十日，并应当将延长期限的理由告知申请人。但是，法律、法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "除可以当场作出行政许可决定的外，作出决定的期限为自受理之日起二十个计期工作日；经本行政机关负责人批准延长十日（`extensionApproved` 为肯定）的，为三十个计期工作日。`decisionDays` 是已经依法核定的计期工作日数（先排除不计入的工作日，再扣除适用且未重复扣除的法定不计入期间），超过相应期限的，违反成立；未超过的，违反否定；天数未提供（`none`）或者延长情况未定时按各阈值格给出未定或相应结果。批准延长与告知理由相区分：批准已明确而告知理由材料缺失的，不得据此把 `extensionApproved` 填为否定，告知义务另行审查。"
     scopeNote := "只核第42条第1款一般行政许可决定期限：二十个计期工作日，经本行政机关负责人批准延长十日的为三十个计期工作日。`decisionDays` 的计期口径由适用者按第82条先行核算（排除不计入的工作日，扣除适用且未重复扣除的法定不计入期间，如第45条所需时间），本模型不实现节假日日历；未核定的填 `none`。`extensionApproved` 只记录是否已经依法批准延长：批准已明确而告知理由材料缺失的，不等同于明确未延长，理由告知义务另行审查。法律、法规另有规定依照其规定的除外情形不在本模型范围（作为外部事实的判断前提由适用者另行核实）；统一办理、联合办理、集中办理的期限另设模型；第45条不计算在内的时间另设义务模型；期限起算和期间计算的具体规则不在本模型范围。"
     externalFacts := [
       "自受理行政许可申请之日起至作出行政许可决定已经依法核定的计期工作日数：已先排除不计入的工作日，并已扣除适用且未重复扣除的法定不计入期间（如第45条所需时间）；未核定的填 none",
       "经本行政机关负责人批准延长十日的事实（已经依法批准延长为肯定，未批准延长为否定，批准与否待核为未定；告知延长期限理由的材料缺失不影响已批准延长的认定，不得据此填否定）"
     ] },
   fun value flag =>
     match value with
     | none => .undetermined
     | some n =>
       match flag with
       | .established => FactStatus.ofBool (30 < n)
       | .negated => FactStatus.ofBool (20 < n)
       | .undetermined =>
           if 30 < n then .established
           else if 20 < n then .undetermined
           else .negated⟩

-- `decisionDays`：自受理行政许可申请之日起至作出行政许可决定已经依法核定的计期工作日数
-- `extensionApproved`：经本行政机关负责人批准延长十日（只记录是否已经依法批准延长，不把告知理由材料缺失等同于未批准延长）

theorem art42_general_boundaries :
    art42GeneralTimeLimit.expected none .established = .undetermined ∧
      art42GeneralTimeLimit.expected (some 20) .negated = .negated ∧
      art42GeneralTimeLimit.expected (some 21) .negated = .established ∧
      art42GeneralTimeLimit.expected (some 20) .established = .negated ∧
      art42GeneralTimeLimit.expected (some 31) .established = .established := by
  decide

theorem art42_general_unknown_boundaries :
    art42GeneralTimeLimit.expected (some 31) .undetermined = .established ∧
      art42GeneralTimeLimit.expected (some 21) .undetermined = .undetermined ∧
      art42GeneralTimeLimit.expected (some 20) .undetermined = .negated ∧
      art42GeneralTimeLimit.expected (some 30) .established = .negated := by
  decide

theorem art42_general_spec_none (flag : FactStatus) :
    art42GeneralTimeLimit.expected none flag = .undetermined := by
  cases flag <;> rfl

theorem art42_general_spec_established (n : Nat) :
    art42GeneralTimeLimit.expected (some n) .established = FactStatus.ofBool (30 < n) := by
  rfl

theorem art42_general_spec_negated (n : Nat) :
    art42GeneralTimeLimit.expected (some n) .negated = FactStatus.ofBool (20 < n) := by
  rfl

theorem art42_general_spec_undetermined (n : Nat) :
    art42GeneralTimeLimit.expected (some n) .undetermined =
      if 30 < n then .established else if 20 < n then .undetermined else .negated := by
  rfl

theorem art42_general_undetermined_over (n : Nat) (h : 30 < n) :
    art42GeneralTimeLimit.expected (some n) .undetermined = .established := by
  rw [art42_general_spec_undetermined]
  exact ite_eq_left h

theorem art42_general_undetermined_interval (n : Nat) (h1 : 20 < n) (h2 : ¬ 30 < n) :
    art42GeneralTimeLimit.expected (some n) .undetermined = .undetermined := by
  rw [art42_general_spec_undetermined, ite_eq_right h2, ite_eq_left h1]

theorem art42_general_undetermined_short (n : Nat) (h : ¬ 20 < n) :
    art42GeneralTimeLimit.expected (some n) .undetermined = .negated := by
  rw [art42_general_spec_undetermined,
    ite_eq_right (fun h30 => h (Nat.lt_of_le_of_lt (by decide : 20 ≤ 30) h30)), ite_eq_right h]
/-- 第42条第2款：统一办理、联合办理、集中办理的四十五日、六十日期限 -/
@[legal_model] def art42JointTimeLimit :
    LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 42 "2"
       "依照本法第二十六条的规定，行政许可采取统一办理或者联合办理、集中办理的，办理的时间不得超过四十五日；四十五日内不能办结的，经本级人民政府负责人批准，可以延长十五日，并应当将延长期限的理由告知申请人。"
     methods := [.literal]
     conclusion := "依照本法第26条采取统一办理或者联合办理、集中办理方式的，办理时间不得超过四十五个计期工作日；经本级人民政府负责人批准延长十五日（`extensionApprovedByGovernmentHead` 为肯定）的，为六十个计期工作日。`processingDays` 是已经依法核定的计期工作日数（先排除不计入的工作日，再扣除适用且未重复扣除的法定不计入期间），超过相应期限的，违反成立；未超过的，违反否定；天数未提供（`none`）或者延长情况未定时按各阈值格给出未定或相应结果。批准延长与告知理由相区分：批准已明确而告知理由材料缺失的，不得据此把 `extensionApprovedByGovernmentHead` 填为否定，告知义务另行审查。"
     scopeNote := "只核第42条第2款统一办理、联合办理、集中办理的办理期限：不超过四十五个计期工作日，经本级人民政府负责人批准延长十五日的为六十个计期工作日。`processingDays` 的计期口径由适用者按第82条先行核算（排除不计入的工作日，扣除适用且未重复扣除的法定不计入期间），本模型不实现节假日日历；未核定的填 `none`。`extensionApprovedByGovernmentHead` 只记录是否已经依法批准延长，批准已明确而告知理由材料缺失的，不等同于明确未延长，理由告知义务另行审查。统一办理、联合办理、集中办理的具体组织方式（第26条）不在本模型范围；一般期限另设模型；期限起算和期间计算的具体规则不在本模型范围。"
     externalFacts := [
       "统一办理、联合办理或者集中办理行政许可自受理之日起至办结已经依法核定的计期工作日数：已先排除不计入的工作日，并已扣除适用且未重复扣除的法定不计入期间；未核定的填 none",
       "经本级人民政府负责人批准延长十五日的事实（已经依法批准延长为肯定，未批准延长为否定，批准与否待核为未定；告知延长期限理由的材料缺失不影响已批准延长的认定，不得据此填否定）"
     ] },
   fun value flag =>
     match value with
     | none => .undetermined
     | some n =>
       match flag with
       | .established => FactStatus.ofBool (60 < n)
       | .negated => FactStatus.ofBool (45 < n)
       | .undetermined =>
           if 60 < n then .established
           else if 45 < n then .undetermined
           else .negated⟩

-- `processingDays`：统一办理、联合办理或者集中办理行政许可自受理之日起至办结已经依法核定的计期工作日数
-- `extensionApprovedByGovernmentHead`：经本级人民政府负责人批准延长十五日（只记录是否已经依法批准延长，不把告知理由材料缺失等同于未批准延长）

theorem art42_joint_boundaries :
    art42JointTimeLimit.expected none .established = .undetermined ∧
      art42JointTimeLimit.expected (some 45) .negated = .negated ∧
      art42JointTimeLimit.expected (some 46) .negated = .established ∧
      art42JointTimeLimit.expected (some 45) .established = .negated ∧
      art42JointTimeLimit.expected (some 61) .established = .established := by
  decide

theorem art42_joint_unknown_boundaries :
    art42JointTimeLimit.expected (some 46) .undetermined = .undetermined ∧
      art42JointTimeLimit.expected (some 45) .undetermined = .negated ∧
      art42JointTimeLimit.expected (some 61) .undetermined = .established ∧
      art42JointTimeLimit.expected (some 60) .established = .negated := by
  decide

theorem art42_joint_spec_none (flag : FactStatus) :
    art42JointTimeLimit.expected none flag = .undetermined := by
  cases flag <;> rfl

theorem art42_joint_spec_established (n : Nat) :
    art42JointTimeLimit.expected (some n) .established = FactStatus.ofBool (60 < n) := by
  rfl

theorem art42_joint_spec_negated (n : Nat) :
    art42JointTimeLimit.expected (some n) .negated = FactStatus.ofBool (45 < n) := by
  rfl

theorem art42_joint_spec_undetermined (n : Nat) :
    art42JointTimeLimit.expected (some n) .undetermined =
      if 60 < n then .established else if 45 < n then .undetermined else .negated := by
  rfl

theorem art42_joint_undetermined_over (n : Nat) (h : 60 < n) :
    art42JointTimeLimit.expected (some n) .undetermined = .established := by
  rw [art42_joint_spec_undetermined]
  exact ite_eq_left h

theorem art42_joint_undetermined_interval (n : Nat) (h1 : 45 < n) (h2 : ¬ 60 < n) :
    art42JointTimeLimit.expected (some n) .undetermined = .undetermined := by
  rw [art42_joint_spec_undetermined, ite_eq_right h2, ite_eq_left h1]

theorem art42_joint_undetermined_short (n : Nat) (h : ¬ 45 < n) :
    art42JointTimeLimit.expected (some n) .undetermined = .negated := by
  rw [art42_joint_spec_undetermined,
    ite_eq_right (fun h60 => h (Nat.lt_of_le_of_lt (by decide : 45 ≤ 60) h60)), ite_eq_right h]
/-- 第43条：下级行政机关二十日内审查完毕 -/
@[legal_model] def art43LowerReviewLimit :
    LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 43 "1"
       "依法应当先经下级行政机关审查后报上级行政机关决定的行政许可，下级行政机关应当自其受理行政许可申请之日起二十日内审查完毕。但是，法律、法规另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "依法应当先经下级行政机关审查后报上级行政机关决定的行政许可，下级行政机关自受理之日起审查完毕的期限为二十个计期工作日：`reviewDays` 是已经依法核定的计期工作日数（先排除不计入的工作日，再扣除适用且未重复扣除的法定不计入期间），超过二十日的，违反成立；未超过的，违反否定；天数未提供（`none`）时未定。"
     scopeNote := "只核第43条下级行政机关自受理之日起二十个计期工作日审查完毕的期限。`reviewDays` 的计期口径由适用者按第82条先行核算（排除不计入的工作日，扣除适用且未重复扣除的法定不计入期间），本模型不实现节假日日历；未核定的填 `none`。法律、法规另有规定的除外情形不在本模型范围；报送上级行政机关的程序（第35条）和上级决定期限不在本模型范围；期限起算和期间计算的具体规则不在本模型范围。"
     externalFacts := [
       "下级行政机关自受理行政许可申请之日起至审查完毕已经依法核定的计期工作日数：已先排除不计入的工作日，并已扣除适用且未重复扣除的法定不计入期间；未核定的填 none"
     ] },
   fun value =>
     match value with
     | none => .undetermined
     | some n => FactStatus.ofBool (20 < n)⟩

-- `reviewDays`：下级行政机关自受理行政许可申请之日起至审查完毕已经依法核定的计期工作日数

theorem art43_none :
    art43LowerReviewLimit.expected none = .undetermined := by
  decide

theorem art43_boundaries :
    art43LowerReviewLimit.expected (some 20) = .negated ∧
      art43LowerReviewLimit.expected (some 21) = .established ∧
      art43LowerReviewLimit.expected (some 0) = .negated ∧
      art43LowerReviewLimit.expected none = .undetermined := by
  decide

theorem art43_spec_none :
    art43LowerReviewLimit.expected none = .undetermined := by
  rfl

theorem art43_spec_some (n : Nat) :
    art43LowerReviewLimit.expected (some n) = FactStatus.ofBool (20 < n) := by
  rfl

theorem art43_over (n : Nat) (h : 20 < n) :
    art43LowerReviewLimit.expected (some n) = .established := by
  rw [art43_spec_some, decide_eq_true h]
  rfl

theorem art43_not_over (n : Nat) (h : ¬ 20 < n) :
    art43LowerReviewLimit.expected (some n) = .negated := by
  rw [art43_spec_some, decide_eq_false h]
  rfl
/-- 第44条：作出准予决定后十日内颁发、送达许可证件 -/
@[legal_model] def art44Delivery :
    LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 44 "1"
       "行政机关作出准予行政许可的决定，应当自作出决定之日起十日内向申请人颁发、送达行政许可证件，或者加贴标签、加盖检验、检测、检疫印章。"
     methods := [.literal]
     conclusion := "行政机关作出准予行政许可的决定（`approvalDecisionMade`）后，应当自作出决定之日起十个计期工作日内向申请人颁发、送达行政许可证件，或者加贴标签、加盖检验、检测、检疫印章：`deliveryDays` 是已经依法核定的计期工作日数（先排除不计入的工作日，再扣除适用且未重复扣除的法定不计入期间），超过十日的，违反成立；未超过十日或者未作出准予决定的，违反否定；未作出准予决定未定或者天数未提供（`none`）时的结果按模型格确定。"
     scopeNote := "只核第44条自作出准予行政许可决定之日起十个计期工作日内颁发、送达行政许可证件或者加贴标签、加盖检验、检测、检疫印章的期限。`deliveryDays` 的计期口径由适用者按第82条先行核算（排除不计入的工作日，扣除适用且未重复扣除的法定不计入期间），本模型不实现节假日日历；未核定的填 `none`。颁发、送达的方式和凭证不在本模型范围；期限起算和期间计算的具体规则不在本模型范围。"
     externalFacts := [
       "行政机关作出准予行政许可决定的事实",
       "自作出决定之日起至颁发、送达行政许可证件或者加贴标签、加盖印章已经依法核定的计期工作日数：已先排除不计入的工作日，并已扣除适用且未重复扣除的法定不计入期间；未核定的填 none"
     ] },
   fun flag value =>
     match value with
     | none => .undetermined
     | some n => flag.and (FactStatus.ofBool (10 < n))⟩

-- `approvalDecisionMade`：行政机关作出准予行政许可的决定
-- `deliveryDays`：自作出决定之日起至颁发、送达行政许可证件或者加贴标签、加盖印章已经依法核定的计期工作日数

theorem art44_none :
    art44Delivery.expected .established none = .undetermined ∧
      art44Delivery.expected .negated none = .undetermined ∧
      art44Delivery.expected .undetermined none = .undetermined := by
  decide

theorem art44_boundaries :
    art44Delivery.expected .established (some 10) = .negated ∧
      art44Delivery.expected .established (some 11) = .established ∧
      art44Delivery.expected .negated (some 11) = .negated ∧
      art44Delivery.expected .undetermined (some 11) = .undetermined := by
  decide

theorem art44_unknown_boundaries :
    art44Delivery.expected .undetermined (some 10) = .negated ∧
      art44Delivery.expected .established (some 0) = .negated ∧
      art44Delivery.expected .negated (some 0) = .negated := by
  decide

theorem art44_spec_none (flag : FactStatus) :
    art44Delivery.expected flag none = .undetermined := by
  cases flag <;> rfl

theorem art44_spec_some (flag : FactStatus) (n : Nat) :
    art44Delivery.expected flag (some n) = flag.and (FactStatus.ofBool (10 < n)) := by
  cases flag <;> rfl

theorem art44_over (n : Nat) (h : 10 < n) :
    art44Delivery.expected .established (some n) = .established := by
  rw [art44_spec_some, decide_eq_true h]
  rfl

theorem art44_not_over (n : Nat) (h : ¬ 10 < n) :
    art44Delivery.expected .established (some n) = .negated := by
  rw [art44_spec_some, decide_eq_false h]
  rfl
/-- 第45条：不计入期限的所需时间的书面告知义务 -/
@[legal_model] structure Art45NoticeOutcome where
  /-- 依法需要听证、招标、拍卖、检验、检测、检疫、鉴定和专家评审时将所需时间书面告知申请人的义务成立 -/
  dutyApplies : FactStatus
  /-- 未将所需时间书面告知申请人 -/
  violated : FactStatus

@[legal_model] def art45ExcludedTimeNotice :
    LegalModel (FactStatus → FactStatus → Art45NoticeOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 45 "1"
       "行政机关作出行政许可决定，依法需要听证、招标、拍卖、检验、检测、检疫、鉴定和专家评审的，所需时间不计算在本节规定的期限内。行政机关应当将所需时间书面告知申请人。"
     methods := [.literal]
     conclusion := "作出行政许可决定依法需要听证、招标、拍卖、检验、检测、检疫、鉴定和专家评审（`excludedProcedureRequired`）时，将所需时间书面告知申请人（`noticeInWritingGiven`）的义务（`dutyApplies`）成立；义务成立而未书面告知的，违反（`violated`）成立；义务成立而告知情况未定时未定。"
     scopeNote := "只核第45条后句“行政机关应当将所需时间书面告知申请人”，前句所需时间不计算在本节规定期限内的规则作为期限模型的适用前提，未单独建模；听证、招标、拍卖、检验、检测、检疫、鉴定和专家评审各自的程序规则不在本模型范围。"
     externalFacts := [
       "作出行政许可决定依法需要听证、招标、拍卖、检验、检测、检疫、鉴定或者专家评审的事实",
       "行政机关将所需时间书面告知申请人的事实"
     ] },
   fun excludedProcedureRequired noticeInWritingGiven =>
     { dutyApplies := excludedProcedureRequired
       violated := excludedProcedureRequired.and noticeInWritingGiven.not }⟩

-- `excludedProcedureRequired`：作出行政许可决定依法需要听证、招标、拍卖、检验、检测、检疫、鉴定和专家评审
-- `noticeInWritingGiven`：将所需时间书面告知申请人

theorem art45_duty_iff (a b : FactStatus) :
    (art45ExcludedTimeNotice.expected a b).dutyApplies = .established ↔ a = .established := by
  cases a <;> cases b <;> decide

theorem art45_duty_negated_iff (a b : FactStatus) :
    (art45ExcludedTimeNotice.expected a b).dutyApplies = .negated ↔ a = .negated := by
  cases a <;> cases b <;> decide

theorem art45_duty_undetermined_iff (a b : FactStatus) :
    (art45ExcludedTimeNotice.expected a b).dutyApplies = .undetermined ↔ a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art45_violation_iff (a b : FactStatus) :
    (art45ExcludedTimeNotice.expected a b).violated = .established ↔ a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art45_violation_negated_iff (a b : FactStatus) :
    (art45ExcludedTimeNotice.expected a b).violated = .negated ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art45_violation_undetermined_iff (a b : FactStatus) :
    (art45ExcludedTimeNotice.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art45_boundaries :
    (art45ExcludedTimeNotice.expected .established .negated).violated = .established ∧
      (art45ExcludedTimeNotice.expected .established .established).violated = .negated ∧
      (art45ExcludedTimeNotice.expected .negated .negated).violated = .negated ∧
      (art45ExcludedTimeNotice.expected .established .negated).dutyApplies = .established := by
  decide

theorem art45_unknown_boundaries :
    (art45ExcludedTimeNotice.expected .established .undetermined).violated = .undetermined ∧
      (art45ExcludedTimeNotice.expected .undetermined .negated).violated = .undetermined ∧
      (art45ExcludedTimeNotice.expected .undetermined .established).violated = .negated ∧
      (art45ExcludedTimeNotice.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

end CnLaw.Semantics.Administrative.Licensing.DecisionAndTimeLimits
