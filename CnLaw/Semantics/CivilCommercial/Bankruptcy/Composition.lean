import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Bankruptcy.GeneralAndAcceptance

/-!
# 《中华人民共和国企业破产法》第九章和解（未覆盖条款，10条）

- 官方法源：《中华人民共和国企业破产法》（2006年8月27日通过，2007年6月1日起施行，`cn_03_020`）。
- 覆盖范围：第九章 和解（第97、98、99、100、101、102、103、104、105、106条，共 10 条；
  严格跳过主分支已覆盖的第95条以及在途开放PR涵盖的第96条）。
- 精确整数分与比例运算：
  - 第97条和解协议通过双重多数（出席有表决权债权人严格过半 `present < 2 * yes` 且代表债权额占无财产担保债权总额三分之二以上 `2 * totalUnsecuredFen ≤ 3 * yesFen`）；
  - 第103条和解协议无效后同等比例不予返还、第104条终止执行后达到同一比例方可继续分配均采用精确整数分交叉相乘比较，杜绝浮点误差。
-/

namespace CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.Composition

open CnLaw CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

/-- 第97条和解协议债权人会议表决通过事实输入（精确整数与整数分交叉相乘）。 -/
@[legal_model] structure Art97Facts where
  presentVotingCreditors : Nat
  yesVotingCreditors : Nat
  yesClaimAmountFen : Nat
  totalUnsecuredClaimAmountFen : Nat

/-- 第97条：出席会议有表决权债权人过半数同意，且所代表债权额占无财产担保债权总额三分之二以上，通过和解协议。 -/
@[legal_model] def art97Model : LegalModel (Art97Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 97, "1"⟩,
      "债权人会议通过和解协议的决议，由出席会议的有表决权的债权人过半数同意，并且其所代表的债权额占无财产担保债权总额的三分之二以上。"⟩)
    "通过和解协议须同时满足出席有表决权债权人人数严格过半（`present < 2 * yes`）且同意债权额占无财产担保债权总额三分之二以上（`2 * totalUnsecuredFen ≤ 3 * yesFen`）；零分母或同意数越界保留未决。"
    "与重整组内表决不同，此处债权额分母为全部无财产担保债权总额。"
    (fun f =>
      if f.presentVotingCreditors = 0 ∨ f.totalUnsecuredClaimAmountFen = 0 ∨
         f.presentVotingCreditors < f.yesVotingCreditors ∨
         f.totalUnsecuredClaimAmountFen < f.yesClaimAmountFen then
        .undetermined
      else
        FactStatus.ofBool (decide (
          f.presentVotingCreditors < 2 * f.yesVotingCreditors ∧
          2 * f.totalUnsecuredClaimAmountFen ≤ 3 * f.yesClaimAmountFen)))
    (externalFacts := ["出席有表决权债权人数、同意人数、同意债权额（分）及无财产担保债权总额（分）。"])

/-- 第97条全称成立与否定充要定理。 -/
theorem art97_composition_resolution_threshold_iff (f : Art97Facts) :
    (art97Model.expected f = .established ↔
      0 < f.presentVotingCreditors ∧
      f.yesVotingCreditors ≤ f.presentVotingCreditors ∧
      0 < f.totalUnsecuredClaimAmountFen ∧
      f.yesClaimAmountFen ≤ f.totalUnsecuredClaimAmountFen ∧
      f.presentVotingCreditors < 2 * f.yesVotingCreditors ∧
      2 * f.totalUnsecuredClaimAmountFen ≤ 3 * f.yesClaimAmountFen) ∧
    (art97Model.expected f = .negated ↔
      0 < f.presentVotingCreditors ∧
      f.yesVotingCreditors ≤ f.presentVotingCreditors ∧
      0 < f.totalUnsecuredClaimAmountFen ∧
      f.yesClaimAmountFen ≤ f.totalUnsecuredClaimAmountFen ∧
      (2 * f.yesVotingCreditors ≤ f.presentVotingCreditors ∨
       3 * f.yesClaimAmountFen < 2 * f.totalUnsecuredClaimAmountFen)) := by
  constructor
  · simp only [art97Model, LegalModel.literal]
    by_cases hbad :
        f.presentVotingCreditors = 0 ∨ f.totalUnsecuredClaimAmountFen = 0 ∨
        f.presentVotingCreditors < f.yesVotingCreditors ∨
        f.totalUnsecuredClaimAmountFen < f.yesClaimAmountFen
    · simp [hbad]; omega
    · by_cases hpass :
          f.presentVotingCreditors < 2 * f.yesVotingCreditors ∧
          2 * f.totalUnsecuredClaimAmountFen ≤ 3 * f.yesClaimAmountFen <;>
        simp [hbad, hpass, FactStatus.ofBool] <;> omega
  · simp only [art97Model, LegalModel.literal]
    by_cases hbad :
        f.presentVotingCreditors = 0 ∨ f.totalUnsecuredClaimAmountFen = 0 ∨
        f.presentVotingCreditors < f.yesVotingCreditors ∨
        f.totalUnsecuredClaimAmountFen < f.yesClaimAmountFen
    · simp [hbad]; omega
    · by_cases hpass :
          f.presentVotingCreditors < 2 * f.yesVotingCreditors ∧
          2 * f.totalUnsecuredClaimAmountFen ≤ 3 * f.yesClaimAmountFen <;>
        simp [hbad, hpass, FactStatus.ofBool] <;> omega

/-- 第97条精确人数过半与三分之二一分钱边界见证。 -/
theorem art97_double_majority_one_fen_boundaries :
    let base : Art97Facts :=
      { presentVotingCreditors := 6
        yesVotingCreditors := 4
        yesClaimAmountFen := 2000000
        totalUnsecuredClaimAmountFen := 3000000 }
    art97Model.expected base = .established ∧
    art97Model.expected { base with yesVotingCreditors := 3 } = .negated ∧
    art97Model.expected { base with yesClaimAmountFen := 1999999 } = .negated := by
  decide

/-- 第98条和解协议裁定认可、终止程序、移交及报告事实输入。 -/
@[legal_model] structure Art98Facts where
  meetingAdoptedComposition : FactStatus
  courtRuledRecognition : FactStatus
  courtAnnouncedTermination : FactStatus
  adminHandedOverToDebtor : FactStatus
  adminSubmittedDutyReportToCourt : FactStatus

/-- 第98条双轨输出：触发裁定认可终止公告及管理人移交报告义务、全套衔接是否完备。 -/
@[legal_model] structure Art98Result where
  handoverAndReportDutyTriggered : FactStatus
  recognitionAndTransitionComplete : FactStatus
  deriving DecidableEq, Repr

/-- 第98条：债权人会议通过和解协议后，法院裁定认可、终止和解程序并公告，管理人移交财产营业事务并提交履职报告。 -/
@[legal_model] def art98Model : LegalModel (Art98Facts → Art98Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 98, "1"⟩,
      "债权人会议通过和解协议的，由人民法院裁定认可，终止和解程序，并予以公告。管理人应当向债务人移交财产和营业事务，并向人民法院提交执行职务的报告。"⟩)
    "和解协议经债权人会议通过并获法院裁定认可后，产生终止和解程序公告以及管理人移交财产营业事务与提交履职报告的法定义务。"
    "各项衔接动作齐备方构成程序完备。"
    (fun f =>
      let recognized := f.meetingAdoptedComposition.and f.courtRuledRecognition
      { handoverAndReportDutyTriggered := recognized
        recognitionAndTransitionComplete := FactStatus.all [
          recognized,
          f.courtAnnouncedTermination,
          f.adminHandedOverToDebtor,
          f.adminSubmittedDutyReportToCourt
        ] })
    (externalFacts := ["会议是否通过、法院是否裁定认可并公告、管理人是否完成移交及提交履职报告。"])

/-- 第98条全称双轨成立与否定充要定理。 -/
theorem art98_composition_recognition_and_handover_iff (f : Art98Facts) :
    ((art98Model.expected f).handoverAndReportDutyTriggered = .established ↔
      f.meetingAdoptedComposition = .established ∧ f.courtRuledRecognition = .established) ∧
    ((art98Model.expected f).handoverAndReportDutyTriggered = .negated ↔
      f.meetingAdoptedComposition = .negated ∨ f.courtRuledRecognition = .negated) ∧
    ((art98Model.expected f).recognitionAndTransitionComplete = .established ↔
      f.meetingAdoptedComposition = .established ∧
      f.courtRuledRecognition = .established ∧
      f.courtAnnouncedTermination = .established ∧
      f.adminHandedOverToDebtor = .established ∧
      f.adminSubmittedDutyReportToCourt = .established) ∧
    ((art98Model.expected f).recognitionAndTransitionComplete = .negated ↔
      f.meetingAdoptedComposition = .negated ∨
      f.courtRuledRecognition = .negated ∨
      f.courtAnnouncedTermination = .negated ∨
      f.adminHandedOverToDebtor = .negated ∨
      f.adminSubmittedDutyReportToCourt = .negated) := by
  simp only [art98Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_assoc, or_assoc, and_self]

/-- 第99条和解失败终止并宣告破产事实输入。 -/
@[legal_model] structure Art99Facts where
  meetingAdoptedComposition : FactStatus
  courtRecognizedComposition : FactStatus

/-- 第99条：和解协议草案表决未通过或已通过但未获法院认可的，应裁定终止和解程序并宣告债务人破产。 -/
@[legal_model] def art99Model : LegalModel (Art99Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 99, "1"⟩,
      "和解协议草案经债权人会议表决未获得通过，或者已经债权人会议通过的和解协议未获得人民法院认可的，人民法院应当裁定终止和解程序，并宣告债务人破产。"⟩)
    "凡和解协议草案未获债权人会议通过，或虽通过但未获法院认可的，人民法院应当裁定终止和解程序并宣告债务人破产。"
    "两项失败条件任一成立即触发转破产清算。"
    (fun f =>
      f.meetingAdoptedComposition.not.or
        (f.meetingAdoptedComposition.and f.courtRecognizedComposition.not))
    (externalFacts := ["和解草案是否获会议通过、已通过协议是否获法院认可。"])

/-- 第99条全称成立与否定充要定理。 -/
theorem art99_failed_composition_termination_iff (f : Art99Facts) :
    (art99Model.expected f = .established ↔
      f.meetingAdoptedComposition = .negated ∨
      (f.meetingAdoptedComposition = .established ∧ f.courtRecognizedComposition = .negated)) ∧
    (art99Model.expected f = .negated ↔
      f.meetingAdoptedComposition = .established ∧ f.courtRecognizedComposition = .established) := by
  rcases f with ⟨m, c⟩
  cases m <;> cases c <;> decide

/-- 第100条和解协议约束力、和解债权人界定与未申报债权人行权规则事实输入。 -/
@[legal_model] structure Art100Facts where
  compositionRecognizedByCourt : FactStatus
  heldUnsecuredClaimAtAcceptance : FactStatus
  creditorLawfullyFiledClaim : FactStatus
  compositionExecutionCompleted : FactStatus

/-- 第100条四轨输出：属法定和解债权人、受和解协议约束、未申报者在执行期间不得行权、未申报者在执行完毕后可按协议条件行权。 -/
@[legal_model] structure Art100Result where
  isCompositionCreditor : FactStatus
  boundByComposition : FactStatus
  unfiledBarredDuringExecution : FactStatus
  unfiledCanClaimAfterCompletion : FactStatus
  deriving DecidableEq, Repr

/-- 第100条：法院认可的和解协议约束债务人与全体和解债权人（受理时无财产担保债权人）；未申报者执行期不得行权、执行完毕后按协议清偿条件行权。 -/
@[legal_model] def art100Model : LegalModel (Art100Facts → Art100Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 100, "1"⟩, "经人民法院裁定认可的和解协议，对债务人和全体和解债权人均有约束力。"⟩)
    "受理破产申请时享有无财产担保债权者为和解债权人，受经法院裁定认可的和解协议约束；未依法申报的和解债权人在执行期间不得行权，执行完毕后可按和解协议清偿条件行使权利。"
    "严格限定于无财产担保之“和解债权人”，区别于有特定财产担保权人。"
    (fun f =>
      let bound := f.compositionRecognizedByCourt.and f.heldUnsecuredClaimAtAcceptance
      { isCompositionCreditor := f.heldUnsecuredClaimAtAcceptance
        boundByComposition := bound
        unfiledBarredDuringExecution := FactStatus.all [
          bound, f.creditorLawfullyFiledClaim.not, f.compositionExecutionCompleted.not
        ]
        unfiledCanClaimAfterCompletion := FactStatus.all [
          bound, f.creditorLawfullyFiledClaim.not, f.compositionExecutionCompleted
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 100, "2"⟩, "和解债权人是指人民法院受理破产申请时对债务人享有无财产担保债权的人。"⟩)
        "第100条第2款和解债权人法定定义",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 100, "3"⟩,
        "和解债权人未依照本法规定申报债权的，在和解协议执行期间不得行使权利；在和解协议执行完毕后，可以按照和解协议规定的清偿条件行使权利。"⟩)
        "第100条第3款未申报和解债权人行权边界"
    ])
    (externalFacts := ["和解协议是否获法院认可、是否受理时享有无财产担保债权、是否依法申报、协议是否执行完毕。"])

/-- 第100条全称四轨成立与否定充要定理。 -/
theorem art100_composition_binding_and_unfiled_claims_iff (f : Art100Facts) :
    (art100Model.expected f).isCompositionCreditor = f.heldUnsecuredClaimAtAcceptance ∧
    ((art100Model.expected f).boundByComposition = .established ↔
      f.compositionRecognizedByCourt = .established ∧
      f.heldUnsecuredClaimAtAcceptance = .established) ∧
    ((art100Model.expected f).boundByComposition = .negated ↔
      f.compositionRecognizedByCourt = .negated ∨
      f.heldUnsecuredClaimAtAcceptance = .negated) ∧
    ((art100Model.expected f).unfiledBarredDuringExecution = .established ↔
      f.compositionRecognizedByCourt = .established ∧
      f.heldUnsecuredClaimAtAcceptance = .established ∧
      f.creditorLawfullyFiledClaim = .negated ∧
      f.compositionExecutionCompleted = .negated) ∧
    ((art100Model.expected f).unfiledBarredDuringExecution = .negated ↔
      f.compositionRecognizedByCourt = .negated ∨
      f.heldUnsecuredClaimAtAcceptance = .negated ∨
      f.creditorLawfullyFiledClaim = .established ∨
      f.compositionExecutionCompleted = .established) ∧
    ((art100Model.expected f).unfiledCanClaimAfterCompletion = .established ↔
      f.compositionRecognizedByCourt = .established ∧
      f.heldUnsecuredClaimAtAcceptance = .established ∧
      f.creditorLawfullyFiledClaim = .negated ∧
      f.compositionExecutionCompleted = .established) ∧
    ((art100Model.expected f).unfiledCanClaimAfterCompletion = .negated ↔
      f.compositionRecognizedByCourt = .negated ∨
      f.heldUnsecuredClaimAtAcceptance = .negated ∨
      f.creditorLawfullyFiledClaim = .established ∨
      f.compositionExecutionCompleted = .negated) := by
  simp only [art100Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_assoc, or_assoc, and_self]

/-- 第101条和解债权人对保证人及连带债务人权利不受影响事实输入。 -/
@[legal_model] structure Art101Facts where
  isCompositionCreditor : FactStatus
  hasGuarantorOrJointDebtor : FactStatus

/-- 第101条：和解债权人对债务人的保证人和其他连带债务人所享有的权利，不受和解协议的影响。 -/
@[legal_model] def art101Model : LegalModel (Art101Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 101, "1"⟩, "和解债权人对债务人的保证人和其他连带债务人所享有的权利，不受和解协议的影响。"⟩)
    "和解协议生效及债务减免均不影响和解债权人对保证人和其他连带债务人所享有的原有求偿权利。"
    "保证人及连带债务人另享有的民法典独立抗辩不在此限。"
    (fun f => f.isCompositionCreditor.and f.hasGuarantorOrJointDebtor)
    (externalFacts := ["是否和解债权人、是否存在保证人或其他连带债务人。"])

/-- 第101条全称成立与否定充要定理。 -/
theorem art101_guarantor_rights_unaffected_iff (f : Art101Facts) :
    (art101Model.expected f = .established ↔
      f.isCompositionCreditor = .established ∧ f.hasGuarantorOrJointDebtor = .established) ∧
    (art101Model.expected f = .negated ↔
      f.isCompositionCreditor = .negated ∨ f.hasGuarantorOrJointDebtor = .negated) := by
  simp only [art101Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第102条债务人按和解协议清偿义务事实输入。 -/
@[legal_model] structure Art102Facts where
  compositionRecognizedByCourt : FactStatus
  debtorPaidPerAgreementTerms : FactStatus

/-- 第102条双轨输出：负有按和解协议清偿义务、债务人清偿行为是否符合协议约定。 -/
@[legal_model] structure Art102Result where
  paymentDutyActive : FactStatus
  paymentCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第102条：债务人应当按照和解协议规定的条件清偿债务。 -/
@[legal_model] def art102Model : LegalModel (Art102Facts → Art102Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 102, "1"⟩, "债务人应当按照和解协议规定的条件清偿债务。"⟩)
    "和解协议经裁定认可后，债务人负有严格按照协议规定条件清偿债务之义务。"
    "不能执行或不执行时的终止后果见第104条。"
    (fun f =>
      { paymentDutyActive := f.compositionRecognizedByCourt
        paymentCompliant := f.compositionRecognizedByCourt.and f.debtorPaidPerAgreementTerms })
    (externalFacts := ["和解协议是否获认可、债务人是否按协议规定条件清偿。"])

/-- 第102条全称双轨成立与否定充要定理。 -/
theorem art102_debtor_composition_payment_iff (f : Art102Facts) :
    ((art102Model.expected f).paymentDutyActive = .established ↔
      f.compositionRecognizedByCourt = .established) ∧
    ((art102Model.expected f).paymentDutyActive = .negated ↔
      f.compositionRecognizedByCourt = .negated) ∧
    ((art102Model.expected f).paymentCompliant = .established ↔
      f.compositionRecognizedByCourt = .established ∧ f.debtorPaidPerAgreementTerms = .established) ∧
    ((art102Model.expected f).paymentCompliant = .negated ↔
      f.compositionRecognizedByCourt = .negated ∨ f.debtorPaidPerAgreementTerms = .negated) := by
  simp only [art102Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第103条欺诈违法成立和解协议无效及同等比例内不予返还事实输入（精确整数分交叉相乘）。 -/
@[legal_model] structure Art103Facts where
  formedByDebtorFraud : FactStatus
  formedByDebtorOtherIllegalAct : FactStatus
  creditorOriginalClaimFen : Nat
  creditorReceivedUnderCompositionFen : Nat
  otherCreditorOriginalClaimFen : Nat
  otherCreditorReceivedFen : Nat

/-- 第103条双轨输出：法院应裁定和解协议无效并宣告破产、该债权人所受清偿是否落入其他债权人同等比例内从而不予返还。 -/
@[legal_model] structure Art103Result where
  mustRuleInvalidAndDeclareBankruptcy : FactStatus
  receivedWithinEqualRatioNoReturn : FactStatus
  deriving DecidableEq, Repr

/-- 第103条：因债务人欺诈或其他违法行为成立的和解协议应裁定无效并宣告破产；已受清偿在其他债权人同等比例范围内不予返还。 -/
@[legal_model] def art103Model : LegalModel (Art103Facts → Art103Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 103, "1"⟩, "因债务人的欺诈或者其他违法行为而成立的和解协议，人民法院应当裁定无效，并宣告债务人破产。"⟩)
    "债务人欺诈或其他违法行为促成和解协议的，法院应裁定无效并宣告破产；已受清偿债权人的受偿比例不超过其他债权人受偿比例（`received * otherOrig ≤ otherReceived * orig`）的部分不予返还。"
    "采用精确整数分交叉相乘判定比例关系；任一原债权额为零时比例保留未决。"
    (fun f =>
      let invalid := f.formedByDebtorFraud.or f.formedByDebtorOtherIllegalAct
      let noReturn : FactStatus :=
        if f.creditorOriginalClaimFen = 0 ∨ f.otherCreditorOriginalClaimFen = 0 then
          .undetermined
        else
          invalid.and (FactStatus.ofBool (decide (
            f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
              f.otherCreditorReceivedFen * f.creditorOriginalClaimFen)))
      { mustRuleInvalidAndDeclareBankruptcy := invalid
        receivedWithinEqualRatioNoReturn := noReturn })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 103, "2"⟩,
        "有前款规定情形的，和解债权人因执行和解协议所受的清偿，在其他债权人所受清偿同等比例的范围内，不予返还。"⟩)
        "第103条第2款同等比例内不予返还"
    ])
    (externalFacts := ["是否存在欺诈或其他违法行为、本债权人与其他债权人原债权额及已受清偿额（分）。"])

/-- 第103条全称双轨与同等比例精确充要定理。 -/
theorem art103_void_composition_and_equal_ratio_iff (f : Art103Facts) :
    ((art103Model.expected f).mustRuleInvalidAndDeclareBankruptcy = .established ↔
      f.formedByDebtorFraud = .established ∨ f.formedByDebtorOtherIllegalAct = .established) ∧
    ((art103Model.expected f).mustRuleInvalidAndDeclareBankruptcy = .negated ↔
      f.formedByDebtorFraud = .negated ∧ f.formedByDebtorOtherIllegalAct = .negated) ∧
    ((art103Model.expected f).receivedWithinEqualRatioNoReturn = .established ↔
      0 < f.creditorOriginalClaimFen ∧
      0 < f.otherCreditorOriginalClaimFen ∧
      (f.formedByDebtorFraud = .established ∨ f.formedByDebtorOtherIllegalAct = .established) ∧
      f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
        f.otherCreditorReceivedFen * f.creditorOriginalClaimFen) ∧
    ((art103Model.expected f).receivedWithinEqualRatioNoReturn = .negated ↔
      0 < f.creditorOriginalClaimFen ∧
      0 < f.otherCreditorOriginalClaimFen ∧
      ((f.formedByDebtorFraud = .negated ∧ f.formedByDebtorOtherIllegalAct = .negated) ∨
       f.otherCreditorReceivedFen * f.creditorOriginalClaimFen <
         f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [art103Model, LegalModel.literal, factOr_eq_established_iff]
  · simp only [art103Model, LegalModel.literal, factOr_eq_negated_iff]
  · simp only [art103Model, LegalModel.literal]
    by_cases hz : f.creditorOriginalClaimFen = 0 ∨ f.otherCreditorOriginalClaimFen = 0
    · simp [hz]; omega
    · have hp1 : 0 < f.creditorOriginalClaimFen := by omega
      have hp2 : 0 < f.otherCreditorOriginalClaimFen := by omega
      by_cases hr :
          f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
            f.otherCreditorReceivedFen * f.creditorOriginalClaimFen
      · simp [hz, hr, hp1, hp2, FactStatus.ofBool, FactStatus.and_eq_established_iff,
          factOr_eq_established_iff]
      · simp [hz, hr, FactStatus.ofBool, FactStatus.and_eq_established_iff]
  · simp only [art103Model, LegalModel.literal]
    by_cases hz : f.creditorOriginalClaimFen = 0 ∨ f.otherCreditorOriginalClaimFen = 0
    · simp [hz]; omega
    · have hp1 : 0 < f.creditorOriginalClaimFen := by omega
      have hp2 : 0 < f.otherCreditorOriginalClaimFen := by omega
      by_cases hr :
          f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
            f.otherCreditorReceivedFen * f.creditorOriginalClaimFen
      · have hnotlt : ¬ f.otherCreditorReceivedFen * f.creditorOriginalClaimFen <
            f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen := by omega
        simp [hz, hr, hp1, hp2, hnotlt, FactStatus.ofBool, factAnd_eq_negated_iff,
          factOr_eq_negated_iff]
      · have hlt : f.otherCreditorReceivedFen * f.creditorOriginalClaimFen <
            f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen := by omega
        simp [hz, hr, hp1, hp2, hlt, FactStatus.ofBool, factAnd_eq_negated_iff]

/-- 第104条不能执行或不执行和解协议终止、承诺失效、同比例继续分配及担保继续有效事实输入。 -/
@[legal_model] structure Art104Facts where
  debtorUnableOrFailsToExecute : FactStatus
  requestedByCompositionCreditor : FactStatus
  creditorOriginalClaimFen : Nat
  creditorReceivedUnderCompositionFen : Nat
  otherCreditorOriginalClaimFen : Nat
  otherCreditorReceivedFen : Nat
  hasSecurityForCompositionExecution : FactStatus

/-- 第104条四轨输出：终止执行并宣告破产、债权调整承诺失效且已受清偿有效、其他债权人达同比例从而可继续受配、和解执行担保继续有效。 -/
@[legal_model] structure Art104Result where
  mustTerminateExecutionAndDeclareBankruptcy : FactStatus
  adjustmentPromiseVoidAndPriorPaymentValid : FactStatus
  canResumeDistributionAfterCatchUp : FactStatus
  executionSecurityRemainsValid : FactStatus
  deriving DecidableEq, Repr

/-- 第104条：债务人不能执行或不执行和解协议，经和解债权人请求终止执行并宣告破产；调整承诺失效，已受清偿有效，未受清偿作破产债权；须待其他债权人达同一比例方可继续分配；执行担保继续有效。 -/
@[legal_model] def art104Model : LegalModel (Art104Facts → Art104Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 104, "1"⟩,
      "债务人不能执行或者不执行和解协议的，人民法院经和解债权人请求，应当裁定终止和解协议的执行，并宣告债务人破产。"⟩)
    "债务人不能或不执行和解协议且经和解债权人请求的，法院应裁定终止执行并宣告破产；和解债权人调整承诺失效但已受清偿有效，须待其他债权人清偿比例追平（`received * otherOrig ≤ otherReceived * orig`）后方可继续参与分配；为执行和解协议提供的担保继续有效。"
    "精确整数分交叉相乘判定追平比例；任一原债权额为零时继续分配条件保留未决。"
    (fun f =>
      let terminated := f.debtorUnableOrFailsToExecute.and f.requestedByCompositionCreditor
      let caughtUp : FactStatus :=
        if f.creditorOriginalClaimFen = 0 ∨ f.otherCreditorOriginalClaimFen = 0 then
          .undetermined
        else
          terminated.and (FactStatus.ofBool (decide (
            f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
              f.otherCreditorReceivedFen * f.creditorOriginalClaimFen)))
      { mustTerminateExecutionAndDeclareBankruptcy := terminated
        adjustmentPromiseVoidAndPriorPaymentValid := terminated
        canResumeDistributionAfterCatchUp := caughtUp
        executionSecurityRemainsValid := terminated.and f.hasSecurityForCompositionExecution })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 104, "2"⟩,
        "人民法院裁定终止和解协议执行的，和解债权人在和解协议中作出的债权调整的承诺失去效力。和解债权人因执行和解协议所受的清偿仍然有效，和解债权未受清偿的部分作为破产债权。"⟩)
        "第104条第2款调整承诺失效与未偿作破产债权",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 104, "3"⟩,
        "前款规定的债权人，只有在其他债权人同自己所受的清偿达到同一比例时，才能继续接受分配。"⟩)
        "第104条第3款同比例追平后继续分配",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 104, "4"⟩,
        "有本条第一款规定情形的，为和解协议的执行提供的担保继续有效。"⟩)
        "第104条第4款和解执行担保继续有效"
    ])
    (externalFacts := ["不能/不执行事实、和解债权人请求、各方原债权额与已受清偿额（分）及是否存在和解执行担保。"])

/-- 第104条全称四轨与追平比例精确充要定理。 -/
theorem art104_composition_termination_and_catchup_iff (f : Art104Facts) :
    ((art104Model.expected f).mustTerminateExecutionAndDeclareBankruptcy = .established ↔
      f.debtorUnableOrFailsToExecute = .established ∧
      f.requestedByCompositionCreditor = .established) ∧
    ((art104Model.expected f).mustTerminateExecutionAndDeclareBankruptcy = .negated ↔
      f.debtorUnableOrFailsToExecute = .negated ∨
      f.requestedByCompositionCreditor = .negated) ∧
    ((art104Model.expected f).adjustmentPromiseVoidAndPriorPaymentValid =
      (art104Model.expected f).mustTerminateExecutionAndDeclareBankruptcy) ∧
    ((art104Model.expected f).canResumeDistributionAfterCatchUp = .established ↔
      0 < f.creditorOriginalClaimFen ∧
      0 < f.otherCreditorOriginalClaimFen ∧
      f.debtorUnableOrFailsToExecute = .established ∧
      f.requestedByCompositionCreditor = .established ∧
      f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
        f.otherCreditorReceivedFen * f.creditorOriginalClaimFen) ∧
    ((art104Model.expected f).canResumeDistributionAfterCatchUp = .negated ↔
      0 < f.creditorOriginalClaimFen ∧
      0 < f.otherCreditorOriginalClaimFen ∧
      (f.debtorUnableOrFailsToExecute = .negated ∨
       f.requestedByCompositionCreditor = .negated ∨
       f.otherCreditorReceivedFen * f.creditorOriginalClaimFen <
         f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen)) ∧
    ((art104Model.expected f).executionSecurityRemainsValid = .established ↔
      f.debtorUnableOrFailsToExecute = .established ∧
      f.requestedByCompositionCreditor = .established ∧
      f.hasSecurityForCompositionExecution = .established) ∧
    ((art104Model.expected f).executionSecurityRemainsValid = .negated ↔
      f.debtorUnableOrFailsToExecute = .negated ∨
      f.requestedByCompositionCreditor = .negated ∨
      f.hasSecurityForCompositionExecution = .negated) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [art104Model, LegalModel.literal, FactStatus.and_eq_established_iff]
  · simp only [art104Model, LegalModel.literal, factAnd_eq_negated_iff]
  · simp only [art104Model, LegalModel.literal]
    by_cases hz : f.creditorOriginalClaimFen = 0 ∨ f.otherCreditorOriginalClaimFen = 0
    · simp [hz]; omega
    · have hp1 : 0 < f.creditorOriginalClaimFen := by omega
      have hp2 : 0 < f.otherCreditorOriginalClaimFen := by omega
      by_cases hr :
          f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
            f.otherCreditorReceivedFen * f.creditorOriginalClaimFen
      · simp [hz, hr, hp1, hp2, FactStatus.ofBool, FactStatus.and_eq_established_iff]
      · simp [hz, hr, FactStatus.ofBool, FactStatus.and_eq_established_iff]
  · simp only [art104Model, LegalModel.literal]
    by_cases hz : f.creditorOriginalClaimFen = 0 ∨ f.otherCreditorOriginalClaimFen = 0
    · simp [hz]; omega
    · have hp1 : 0 < f.creditorOriginalClaimFen := by omega
      have hp2 : 0 < f.otherCreditorOriginalClaimFen := by omega
      by_cases hr :
          f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen ≤
            f.otherCreditorReceivedFen * f.creditorOriginalClaimFen
      · have hnotlt : ¬ f.otherCreditorReceivedFen * f.creditorOriginalClaimFen <
            f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen := by omega
        simp [hz, hr, hp1, hp2, hnotlt, FactStatus.ofBool, factAnd_eq_negated_iff]
      · have hlt : f.otherCreditorReceivedFen * f.creditorOriginalClaimFen <
            f.creditorReceivedUnderCompositionFen * f.otherCreditorOriginalClaimFen := by omega
        simp [hz, hr, hp1, hp2, hlt, FactStatus.ofBool, factAnd_eq_negated_iff]
  · simp only [art104Model, LegalModel.literal, FactStatus.and_eq_established_iff, and_assoc]
  · simp only [art104Model, LegalModel.literal, factAnd_eq_negated_iff, or_assoc]

/-- 第104条同比例追平一分钱精确边界见证。 -/
theorem art104_catchup_ratio_one_fen_witness :
    let base : Art104Facts :=
      { debtorUnableOrFailsToExecute := .established
        requestedByCompositionCreditor := .established
        creditorOriginalClaimFen := 100000
        creditorReceivedUnderCompositionFen := 30000
        otherCreditorOriginalClaimFen := 200000
        otherCreditorReceivedFen := 60000
        hasSecurityForCompositionExecution := .established }
    (art104Model.expected base).canResumeDistributionAfterCatchUp = .established ∧
    (art104Model.expected { base with otherCreditorReceivedFen := 59999 }).canResumeDistributionAfterCatchUp = .negated ∧
    (art104Model.expected base).executionSecurityRemainsValid = .established := by
  decide

/-- 第105条受理后自行达成全体债权人和解协议事实输入。 -/
@[legal_model] structure Art105Facts where
  afterBankruptcyAcceptance : FactStatus
  reachedVoluntaryAgreementWithAllCreditors : FactStatus
  requestedCourtRecognitionAndTermination : FactStatus

/-- 第105条：受理破产申请后债务人与全体债权人自行达成协议的，可请求法院裁定认可并终结破产程序。 -/
@[legal_model] def art105Model : LegalModel (Art105Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 105, "1"⟩,
      "人民法院受理破产申请后，债务人与全体债权人就债权债务的处理自行达成协议的，可以请求人民法院裁定认可，并终结破产程序。"⟩)
    "受理破产申请后，债务人与全体债权人（无一例外）自行达成处理协议并提出请求的，具备请求法院裁定认可并终结破产程序之法定要件。"
    "须全体债权人一致同意，区别于第97条表决多数决和解。"
    (fun f => FactStatus.all [
      f.afterBankruptcyAcceptance,
      f.reachedVoluntaryAgreementWithAllCreditors,
      f.requestedCourtRecognitionAndTermination
    ])
    (externalFacts := ["是否在受理后、是否与全体债权人自行达成协议、是否向法院提出认可终结请求。"])

/-- 第105条全称成立与否定充要定理。 -/
theorem art105_unanimous_private_settlement_iff (f : Art105Facts) :
    (art105Model.expected f = .established ↔
      f.afterBankruptcyAcceptance = .established ∧
      f.reachedVoluntaryAgreementWithAllCreditors = .established ∧
      f.requestedCourtRecognitionAndTermination = .established) ∧
    (art105Model.expected f = .negated ↔
      f.afterBankruptcyAcceptance = .negated ∨
      f.reachedVoluntaryAgreementWithAllCreditors = .negated ∨
      f.requestedCourtRecognitionAndTermination = .negated) := by
  simp only [art105Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第106条和解协议减免债务执行完毕免责事实输入。 -/
@[legal_model] structure Art106Facts where
  debtReducedOrExemptedByComposition : FactStatus
  compositionExecutionCompleted : FactStatus

/-- 第106条：按照和解协议减免的债务，自和解协议执行完毕时起，债务人不再承担清偿责任。 -/
@[legal_model] def art106Model : LegalModel (Art106Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 106, "1"⟩, "按照和解协议减免的债务，自和解协议执行完毕时起，债务人不再承担清偿责任。"⟩)
    "依和解协议减免部分的债务，仅自和解协议执行完毕时起债务人免除清偿责任。"
    "协议执行完毕前或不属于减免部分的债务不发生免责。"
    (fun f => f.debtReducedOrExemptedByComposition.and f.compositionExecutionCompleted)
    (externalFacts := ["债务是否属和解协议减免部分、和解协议是否已执行完毕。"])

/-- 第106条全称成立与否定充要定理。 -/
theorem art106_composition_discharge_iff (f : Art106Facts) :
    (art106Model.expected f = .established ↔
      f.debtReducedOrExemptedByComposition = .established ∧
      f.compositionExecutionCompleted = .established) ∧
    (art106Model.expected f = .negated ↔
      f.debtReducedOrExemptedByComposition = .negated ∨
      f.compositionExecutionCompleted = .negated) := by
  simp only [art106Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

end CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.Composition
