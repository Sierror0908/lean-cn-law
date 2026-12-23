import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《民法典》第40至45条 · 宣告失踪、财产代管与撤销

依据 2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》（corpus/civil_code_general.md）。
把失踪申请、法院指定、代管赔偿、变更代管人与撤销宣告分开核对。失踪人重新出现后即可主张移交和报告，法院撤销还需要申请。
年数是依第41条等核定的完整法定年数。仅核对起算依据，不代算日历，不在两种战时依据之间设先后。其他失踪条件、宣告死亡与特别程序另核。
每个输出只回答对应条款中的一个问题。事实尚待查明时用 .undetermined，不能以 .negated 代替。
-/

namespace CnLaw.Semantics.CivilCommercial.MissingPersonCustody

open CnLaw CnLaw.Organization

/-- 第40条。自然人下落不明满二年时利害关系人可以申请宣告失踪。核对申请资格，期间起算依第41条另核，未确认起算点时暂缓录入年数。 -/
@[legal_model] structure AbsenceApplicationFacts where
  /-- 申请人是利害关系人。 -/
  interested : FactStatus
  /-- 该自然人下落不明。 -/
  missing : FactStatus
  /-- 按核定起算点已届满的法定年数。 -/
  fullYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art40AbsenceApplication :
    LegalModel (AbsenceApplicationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 40 "1"
       "自然人下落不明满二年的，利害关系人可以向人民法院申请宣告该自然人为失踪人。"
     methods := [.literal]
     conclusion := "自然人下落不明满二年时利害关系人可以申请宣告失踪。"
     scopeNote := "核对申请资格，期间起算依第41条另核，未确认起算点时暂缓录入年数。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 41 "1"
       "自然人下落不明的时间自其失去音讯之日起计算。战争期间下落不明的，下落不明的时间自战争结束之日或者有关机关确定的下落不明之日起计算。",
        .relatedProvision, "核对申请资格，期间起算依第41条另核，未确认起算点时暂缓录入年数。"⟩]
     externalFacts := ["申请人是利害关系人", "该自然人下落不明", "按核定起算点已届满的法定年数"] },
   fun f =>
     (f.interested.and f.missing).and (FactStatus.ofBool (decide (2 ≤ f.fullYears)))⟩

theorem art40_absence_application_established_iff (f : AbsenceApplicationFacts) :
    art40AbsenceApplication.expected f = .established ↔
      (f.interested = .established ∧ f.missing = .established) ∧ 2 ≤ f.fullYears := by
  unfold art40AbsenceApplication
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
      decide_eq_true_eq]

theorem art40_absence_application_negated_iff (f : AbsenceApplicationFacts) :
    art40AbsenceApplication.expected f = .negated ↔
      (f.interested = .negated ∨ f.missing = .negated) ∨ ¬ 2 ≤ f.fullYears := by
  unfold art40AbsenceApplication
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
      decide_eq_false_iff_not]

example :
    art40AbsenceApplication.expected ⟨.established, .established, 1⟩ = .negated ∧
    art40AbsenceApplication.expected ⟨.established, .established, 2⟩ = .established ∧
    art40AbsenceApplication.expected ⟨.established, .established, 3⟩ = .established ∧
    art40AbsenceApplication.expected ⟨.undetermined, .established, 2⟩ = .undetermined ∧
    art40AbsenceApplication.expected ⟨.negated, .undetermined, 3⟩ = .negated := by
  decide

/-- 第41条。非战时核对失去音讯日，战时核对战争结束日或有关机关确定的下落不明日。核对指定候选日的依据，两种战时依据的具体选用另核。 -/
@[legal_model] structure AbsenceStartFacts where
  /-- 战争期间下落不明。 -/
  wartime : FactStatus
  /-- 所填起日为失去音讯日。 -/
  lastContact : FactStatus
  /-- 所填起日为战争结束日。 -/
  endOfWar : FactStatus
  /-- 所填起日为有关机关确定的下落不明日。 -/
  officialDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41AbsenceStart :
    LegalModel (AbsenceStartFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 41 "1"
       "自然人下落不明的时间自其失去音讯之日起计算。战争期间下落不明的，下落不明的时间自战争结束之日或者有关机关确定的下落不明之日起计算。"
     methods := [.literal]
     conclusion := "非战时核对失去音讯日，战时核对战争结束日或有关机关确定的下落不明日。"
     scopeNote := "核对指定候选日的依据，两种战时依据的具体选用另核。"
     externalFacts := ["战争期间下落不明", "所填起日为失去音讯日", "所填起日为战争结束日", "所填起日为有关机关确定的下落不明日"] },
   fun f =>
     (f.wartime.not.and f.lastContact).or (f.wartime.and (f.endOfWar.or f.officialDate))⟩

theorem art41_absence_start_established_iff (f : AbsenceStartFacts) :
    art41AbsenceStart.expected f = .established ↔
      (f.wartime = .negated ∧ f.lastContact = .established) ∨ (f.wartime = .established ∧
      (f.endOfWar = .established ∨ f.officialDate = .established)) := by
  unfold art41AbsenceStart
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.not_eq_established_iff]

theorem art41_absence_start_negated_iff (f : AbsenceStartFacts) :
    art41AbsenceStart.expected f = .negated ↔
      (f.wartime = .established ∨ f.lastContact = .negated) ∧ (f.wartime = .negated ∨
      (f.endOfWar = .negated ∧ f.officialDate = .negated)) := by
  unfold art41AbsenceStart
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_negated_iff]

example :
    art41AbsenceStart.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art41AbsenceStart.expected ⟨.negated, .undetermined, .established, .established⟩ = .undetermined ∧
    art41AbsenceStart.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art41AbsenceStart.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art41AbsenceStart.expected ⟨.established, .negated, .established, .undetermined⟩ = .established := by
  decide

/-- 第42条第2款。代管有争议、无人选或法定范围内的人无代管能力，任一事由可触发法院指定。第一款人选包含其他愿意担任代管人的人，不作亲属内部排序。 -/
@[legal_model] structure CourtCustodianFacts where
  /-- 代管有争议。 -/
  dispute : FactStatus
  /-- 不存在第42条第一款所列的人。 -/
  noCandidate : FactStatus
  /-- 该款所列的人无代管能力。 -/
  lackCapacity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42CourtCustodian :
    LegalModel (CourtCustodianFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 42 "2"
       "代管有争议，没有前款规定的人，或者前款规定的人无代管能力的，由人民法院指定的人代管。"
     methods := [.literal]
     conclusion := "代管有争议、无人选或法定范围内的人无代管能力，任一事由可触发法院指定。"
     scopeNote := "第一款人选包含其他愿意担任代管人的人，不作亲属内部排序。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 42 "1"
       "失踪人的财产由其配偶、成年子女、父母或者其他愿意担任财产代管人的人代管。",
        .relatedProvision, "第一款人选包含其他愿意担任代管人的人，不作亲属内部排序。"⟩]
     externalFacts := ["代管有争议", "不存在第42条第一款所列的人", "该款所列的人无代管能力"] },
   fun f =>
     (f.dispute.or f.noCandidate).or f.lackCapacity⟩

theorem art42_court_custodian_established_iff (f : CourtCustodianFacts) :
    art42CourtCustodian.expected f = .established ↔
      (f.dispute = .established ∨ f.noCandidate = .established) ∨ f.lackCapacity =
      .established := by
  unfold art42CourtCustodian
  simp only [FactStatus.or_eq_established_iff]

theorem art42_court_custodian_negated_iff (f : CourtCustodianFacts) :
    art42CourtCustodian.expected f = .negated ↔
      (f.dispute = .negated ∧ f.noCandidate = .negated) ∧ f.lackCapacity = .negated := by
  unfold art42CourtCustodian
  simp only [FactStatus.or_eq_negated_iff]

example :
    art42CourtCustodian.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art42CourtCustodian.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art42CourtCustodian.expected ⟨.undetermined, .established, .negated⟩ = .established ∧
    art42CourtCustodian.expected ⟨.negated, .negated, .established⟩ = .established := by
  decide

/-- 第43条第2款。代管人应从失踪人财产中支付所欠税款、债务和应付的其他费用。只核指定款项的支付来源，不核财产不足时的顺序。 -/
@[legal_model] structure CustodyPaymentFacts where
  /-- 该人是财产代管人。 -/
  custodian : FactStatus
  /-- 失踪人所欠税款。 -/
  owedTax : FactStatus
  /-- 失踪人所欠债务。 -/
  debt : FactStatus
  /-- 失踪人应付的其他费用。 -/
  otherDue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43CustodyPayment :
    LegalModel (CustodyPaymentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 43 "2"
       "失踪人所欠税款、债务和应付的其他费用，由财产代管人从失踪人的财产中支付。"
     methods := [.literal]
     conclusion := "代管人应从失踪人财产中支付所欠税款、债务和应付的其他费用。"
     scopeNote := "只核指定款项的支付来源，不核财产不足时的顺序。"
     externalFacts := ["该人是财产代管人", "失踪人所欠税款", "失踪人所欠债务", "失踪人应付的其他费用"] },
   fun f =>
     f.custodian.and ((f.owedTax.or f.debt).or f.otherDue)⟩

theorem art43_custody_payment_established_iff (f : CustodyPaymentFacts) :
    art43CustodyPayment.expected f = .established ↔
      f.custodian = .established ∧ ((f.owedTax = .established ∨ f.debt = .established) ∨
      f.otherDue = .established) := by
  unfold art43CustodyPayment
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art43_custody_payment_negated_iff (f : CustodyPaymentFacts) :
    art43CustodyPayment.expected f = .negated ↔
      f.custodian = .negated ∨ ((f.owedTax = .negated ∧ f.debt = .negated) ∧ f.otherDue =
      .negated) := by
  unfold art43CustodyPayment
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art43CustodyPayment.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art43CustodyPayment.expected ⟨.established, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art43CustodyPayment.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art43CustodyPayment.expected ⟨.negated, .established, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第43条第3款。代管人因故意或者重大过失造成失踪人财产损失时承担赔偿责任。因果关系须指向同一过错行为，普通过失不单独触发本款。 -/
@[legal_model] structure CustodyLossFacts where
  /-- 该人是财产代管人。 -/
  custodian : FactStatus
  /-- 该行为出于故意。 -/
  intent : FactStatus
  /-- 该行为存在重大过失。 -/
  grossNegligence : FactStatus
  /-- 失踪人发生财产损失。 -/
  propertyLoss : FactStatus
  /-- 该损失由所核过错行为造成。 -/
  caused : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43CustodyLoss :
    LegalModel (CustodyLossFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 43 "3"
       "财产代管人因故意或者重大过失造成失踪人财产损失的，应当承担赔偿责任。"
     methods := [.literal]
     conclusion := "代管人因故意或者重大过失造成失踪人财产损失时承担赔偿责任。"
     scopeNote := "因果关系须指向同一过错行为，普通过失不单独触发本款。"
     externalFacts := ["该人是财产代管人", "该行为出于故意", "该行为存在重大过失", "失踪人发生财产损失", "该损失由所核过错行为造成"] },
   fun f =>
     ((f.custodian.and (f.intent.or f.grossNegligence)).and f.propertyLoss).and f.caused⟩

theorem art43_custody_loss_established_iff (f : CustodyLossFacts) :
    art43CustodyLoss.expected f = .established ↔
      ((f.custodian = .established ∧ (f.intent = .established ∨ f.grossNegligence =
      .established)) ∧ f.propertyLoss = .established) ∧ f.caused = .established := by
  unfold art43CustodyLoss
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art43_custody_loss_negated_iff (f : CustodyLossFacts) :
    art43CustodyLoss.expected f = .negated ↔
      ((f.custodian = .negated ∨ (f.intent = .negated ∧ f.grossNegligence = .negated)) ∨
      f.propertyLoss = .negated) ∨ f.caused = .negated := by
  unfold art43CustodyLoss
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art43CustodyLoss.expected ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art43CustodyLoss.expected ⟨.established, .negated, .established, .established, .negated⟩ = .negated ∧
    art43CustodyLoss.expected ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art43CustodyLoss.expected ⟨.established, .negated, .established, .established, .undetermined⟩ = .undetermined ∧
    art43CustodyLoss.expected ⟨.established, .undetermined, .established, .established, .established⟩ = .established := by
  decide

/-- 第44条。利害关系人可因不履职、侵害财产权益或丧失代管能力申请变更代管人。法院实际变更与提出申请分开核对。 -/
@[legal_model] structure InterestedReplacementFacts where
  /-- 申请人是失踪人的利害关系人。 -/
  interested : FactStatus
  /-- 代管人不履行代管职责。 -/
  defaulted : FactStatus
  /-- 代管人侵害失踪人财产权益。 -/
  infringed : FactStatus
  /-- 代管人丧失代管能力。 -/
  unable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44InterestedReplacement :
    LegalModel (InterestedReplacementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 44 "1"
       "财产代管人不履行代管职责、侵害失踪人财产权益或者丧失代管能力的，失踪人的利害关系人可以向人民法院申请变更财产代管人。"
     methods := [.literal]
     conclusion := "利害关系人可因不履职、侵害财产权益或丧失代管能力申请变更代管人。"
     scopeNote := "法院实际变更与提出申请分开核对。"
     externalFacts := ["申请人是失踪人的利害关系人", "代管人不履行代管职责", "代管人侵害失踪人财产权益", "代管人丧失代管能力"] },
   fun f =>
     f.interested.and ((f.defaulted.or f.infringed).or f.unable)⟩

theorem art44_interested_replacement_established_iff (f : InterestedReplacementFacts) :
    art44InterestedReplacement.expected f = .established ↔
      f.interested = .established ∧ ((f.defaulted = .established ∨ f.infringed =
      .established) ∨ f.unable = .established) := by
  unfold art44InterestedReplacement
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art44_interested_replacement_negated_iff (f : InterestedReplacementFacts) :
    art44InterestedReplacement.expected f = .negated ↔
      f.interested = .negated ∨ ((f.defaulted = .negated ∧ f.infringed = .negated) ∧
      f.unable = .negated) := by
  unfold art44InterestedReplacement
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art44InterestedReplacement.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art44InterestedReplacement.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art44InterestedReplacement.expected ⟨.established, .negated, .negated, .undetermined⟩ = .undetermined ∧
    art44InterestedReplacement.expected ⟨.negated, .established, .established, .undetermined⟩ = .negated := by
  decide

/-- 第44条第2款。代管人有正当理由可自行申请变更。无需将本人申请与利害关系人的三种事由叠加。 -/
@[legal_model] structure CustodianReplacementFacts where
  /-- 申请人是代管人。 -/
  applicantIsCustodian : FactStatus
  /-- 代管人有正当理由。 -/
  goodReason : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44CustodianReplacement :
    LegalModel (CustodianReplacementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 44 "2"
       "财产代管人有正当理由的，可以向人民法院申请变更财产代管人。"
     methods := [.literal]
     conclusion := "代管人有正当理由可自行申请变更。"
     scopeNote := "无需将本人申请与利害关系人的三种事由叠加。"
     externalFacts := ["申请人是代管人", "代管人有正当理由"] },
   fun f =>
     f.applicantIsCustodian.and f.goodReason⟩

theorem art44_custodian_replacement_established_iff (f : CustodianReplacementFacts) :
    art44CustodianReplacement.expected f = .established ↔
      f.applicantIsCustodian = .established ∧ f.goodReason = .established := by
  unfold art44CustodianReplacement
  simp only [FactStatus.and_eq_established_iff]

theorem art44_custodian_replacement_negated_iff (f : CustodianReplacementFacts) :
    art44CustodianReplacement.expected f = .negated ↔
      f.applicantIsCustodian = .negated ∨ f.goodReason = .negated := by
  unfold art44CustodianReplacement
  simp only [FactStatus.and_eq_negated_iff]

example :
    art44CustodianReplacement.expected ⟨.established, .established⟩ = .established ∧
    art44CustodianReplacement.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art44CustodianReplacement.expected ⟨.negated, .established⟩ = .negated := by
  decide

/-- 第44条第3款。法院变更后新代管人可请求原代管人及时移交财产并报告代管情况。只提出变更申请尚未发生本款效果。 -/
@[legal_model] structure SuccessorAccountFacts where
  /-- 法院已变更代管人。 -/
  courtChanged : FactStatus
  /-- 请求人是该次变更后的代管人。 -/
  successor : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44SuccessorAccount :
    LegalModel (SuccessorAccountFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 44 "3"
       "人民法院变更财产代管人的，变更后的财产代管人有权请求原财产代管人及时移交有关财产并报告财产代管情况。"
     methods := [.literal]
     conclusion := "法院变更后新代管人可请求原代管人及时移交财产并报告代管情况。"
     scopeNote := "只提出变更申请尚未发生本款效果。"
     externalFacts := ["法院已变更代管人", "请求人是该次变更后的代管人"] },
   fun f =>
     f.courtChanged.and f.successor⟩

theorem art44_successor_account_established_iff (f : SuccessorAccountFacts) :
    art44SuccessorAccount.expected f = .established ↔
      f.courtChanged = .established ∧ f.successor = .established := by
  unfold art44SuccessorAccount
  simp only [FactStatus.and_eq_established_iff]

theorem art44_successor_account_negated_iff (f : SuccessorAccountFacts) :
    art44SuccessorAccount.expected f = .negated ↔
      f.courtChanged = .negated ∨ f.successor = .negated := by
  unfold art44SuccessorAccount
  simp only [FactStatus.and_eq_negated_iff]

example :
    art44SuccessorAccount.expected ⟨.established, .established⟩ = .established ∧
    art44SuccessorAccount.expected ⟨.negated, .established⟩ = .negated ∧
    art44SuccessorAccount.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-- 第45条。重新出现且本人或利害关系人申请时法院应撤销宣告。以存在失踪宣告为前提，不核法院是否已执行。 -/
@[legal_model] structure RevokeAbsenceFacts where
  /-- 被宣告失踪的人重新出现。 -/
  returned : FactStatus
  /-- 本人已申请撤销。 -/
  selfApplied : FactStatus
  /-- 利害关系人已申请撤销。 -/
  interestedApplied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45RevokeAbsence :
    LegalModel (RevokeAbsenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 45 "1"
       "失踪人重新出现，经本人或者利害关系人申请，人民法院应当撤销失踪宣告。"
     methods := [.literal]
     conclusion := "重新出现且本人或利害关系人申请时法院应撤销宣告。"
     scopeNote := "以存在失踪宣告为前提，不核法院是否已执行。"
     externalFacts := ["被宣告失踪的人重新出现", "本人已申请撤销", "利害关系人已申请撤销"] },
   fun f =>
     f.returned.and (f.selfApplied.or f.interestedApplied)⟩

theorem art45_revoke_absence_established_iff (f : RevokeAbsenceFacts) :
    art45RevokeAbsence.expected f = .established ↔
      f.returned = .established ∧ (f.selfApplied = .established ∨ f.interestedApplied =
      .established) := by
  unfold art45RevokeAbsence
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art45_revoke_absence_negated_iff (f : RevokeAbsenceFacts) :
    art45RevokeAbsence.expected f = .negated ↔
      f.returned = .negated ∨ (f.selfApplied = .negated ∧ f.interestedApplied = .negated) := by
  unfold art45RevokeAbsence
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art45RevokeAbsence.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art45RevokeAbsence.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art45RevokeAbsence.expected ⟨.established, .negated, .established⟩ = .established ∧
    art45RevokeAbsence.expected ⟨.established, .established, .undetermined⟩ = .established ∧
    art45RevokeAbsence.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-- 第45条第2款。重新出现的本人有权请求代管人及时移交财产并报告。此项权利不附加已申请撤销或已取得撤销裁判的条件。 -/
@[legal_model] structure ReturnAccountFacts where
  /-- 失踪人已重新出现。 -/
  returned : FactStatus
  /-- 请求人系重新出现的本人。 -/
  claimantIsReturnee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45ReturnAccount :
    LegalModel (ReturnAccountFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 45 "2"
       "失踪人重新出现，有权请求财产代管人及时移交有关财产并报告财产代管情况。"
     methods := [.literal]
     conclusion := "重新出现的本人有权请求代管人及时移交财产并报告。"
     scopeNote := "此项权利不附加已申请撤销或已取得撤销裁判的条件。"
     externalFacts := ["失踪人已重新出现", "请求人系重新出现的本人"] },
   fun f =>
     f.returned.and f.claimantIsReturnee⟩

theorem art45_return_account_established_iff (f : ReturnAccountFacts) :
    art45ReturnAccount.expected f = .established ↔
      f.returned = .established ∧ f.claimantIsReturnee = .established := by
  unfold art45ReturnAccount
  simp only [FactStatus.and_eq_established_iff]

theorem art45_return_account_negated_iff (f : ReturnAccountFacts) :
    art45ReturnAccount.expected f = .negated ↔
      f.returned = .negated ∨ f.claimantIsReturnee = .negated := by
  unfold art45ReturnAccount
  simp only [FactStatus.and_eq_negated_iff]

example :
    art45ReturnAccount.expected ⟨.established, .established⟩ = .established ∧
    art45ReturnAccount.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art45ReturnAccount.expected ⟨.negated, .established⟩ = .negated := by
  decide

-- 分开检查各模型的主引条款和辅助条款，避免数值逻辑正确但引文错位。
example :
    [art40AbsenceApplication.reading,
     art41AbsenceStart.reading,
     art42CourtCustodian.reading,
     art43CustodyPayment.reading,
     art43CustodyLoss.reading,
     art44InterestedReplacement.reading,
     art44CustodianReplacement.reading,
     art44SuccessorAccount.reading,
     art45RevokeAbsence.reading,
     art45ReturnAccount.reading].map
      (fun r => ((r.source.provision.article.base, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article.base, s.source.provision.paragraph)))) =
      [((40, "1"), [(41, "1")]),
       ((41, "1"), []),
       ((42, "2"), [(42, "1")]),
       ((43, "2"), []),
       ((43, "3"), []),
       ((44, "1"), []),
       ((44, "2"), []),
       ((44, "3"), []),
       ((45, "1"), []),
       ((45, "2"), [])] := rfl

/-! ## 原文词项与法律概念

词表与判断函数共享同一版次、条款和辅助引文。词项仅表示列出的概念，
次序不表示法律优先级，未列举的情形不能据此推定为排除。每一词表单独检验原文与解码。 -/

/-- 第40条，要件和申请行为。 -/
@[legal_model, legal_non_action] inductive AbsenceRequest where
  | missing | duration | applicant | application
  deriving DecidableEq, Repr

@[legal_model] def art40AbsenceRequestTerms : LegalModel (List AbsenceRequest) :=
  ⟨{ art40AbsenceApplication.reading with
     conclusion := "区分要件和申请行为。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.missing, .duration, .applicant, .application]⟩

@[legal_model] def art40AbsenceRequestTermsMap :
    LegalModel.EnumerationMapping art40AbsenceRequestTerms :=
  { entries :=
      [("自然人下落不明", [.missing]),
       ("满二年", [.duration]),
       ("利害关系人", [.applicant]),
       ("向人民法院申请宣告该自然人为失踪人", [.application])] }

example :
    art40AbsenceRequestTermsMap.decode "自然人下落不明" = some [.missing] ∧
    art40AbsenceRequestTermsMap.decode "满二年" = some [.duration] ∧
    art40AbsenceRequestTermsMap.decode "利害关系人" = some [.applicant] ∧
    art40AbsenceRequestTermsMap.decode "向人民法院申请宣告该自然人为失踪人" = some [.application] := by
  decide

/-- 第41条，起算依据。 -/
@[legal_model, legal_non_action] inductive StartBasis where
  | lastContact | warEnd | official
  deriving DecidableEq, Repr

@[legal_model] def art41StartBasisTerms : LegalModel (List StartBasis) :=
  ⟨{ art41AbsenceStart.reading with
     conclusion := "区分起算依据。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.lastContact, .warEnd, .official]⟩

@[legal_model] def art41StartBasisTermsMap :
    LegalModel.EnumerationMapping art41StartBasisTerms :=
  { entries :=
      [("失去音讯之日", [.lastContact]),
       ("战争结束之日", [.warEnd]),
       ("有关机关确定的下落不明之日", [.official])] }

example :
    art41StartBasisTermsMap.decode "失去音讯之日" = some [.lastContact] ∧
    art41StartBasisTermsMap.decode "战争结束之日" = some [.warEnd] ∧
    art41StartBasisTermsMap.decode "有关机关确定的下落不明之日" = some [.official] := by
  decide

/-- 第42条第2款，指定代管人的事由。 -/
@[legal_model, legal_non_action] inductive AppointmentGround where
  | dispute | missingCandidate | incapacity
  deriving DecidableEq, Repr

@[legal_model] def art42AppointmentGroundTerms : LegalModel (List AppointmentGround) :=
  ⟨{ art42CourtCustodian.reading with
     conclusion := "区分指定代管人的事由。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.dispute, .missingCandidate, .incapacity]⟩

@[legal_model] def art42AppointmentGroundTermsMap :
    LegalModel.EnumerationMapping art42AppointmentGroundTerms :=
  { entries :=
      [("代管有争议", [.dispute]),
       ("没有前款规定的人", [.missingCandidate]),
       ("前款规定的人无代管能力", [.incapacity])] }

example :
    art42AppointmentGroundTermsMap.decode "代管有争议" = some [.dispute] ∧
    art42AppointmentGroundTermsMap.decode "没有前款规定的人" = some [.missingCandidate] ∧
    art42AppointmentGroundTermsMap.decode "前款规定的人无代管能力" = some [.incapacity] := by
  decide

/-- 第43条第2款，支付项目。 -/
@[legal_model, legal_non_action] inductive PaymentItem where
  | tax | debt | other
  deriving DecidableEq, Repr

@[legal_model] def art43PaymentItemTerms : LegalModel (List PaymentItem) :=
  ⟨{ art43CustodyPayment.reading with
     conclusion := "区分支付项目。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.tax, .debt, .other]⟩

@[legal_model] def art43PaymentItemTermsMap :
    LegalModel.EnumerationMapping art43PaymentItemTerms :=
  { entries :=
      [("所欠税款", [.tax]),
       ("债务", [.debt]),
       ("应付的其他费用", [.other])] }

example :
    art43PaymentItemTermsMap.decode "所欠税款" = some [.tax] ∧
    art43PaymentItemTermsMap.decode "债务" = some [.debt] ∧
    art43PaymentItemTermsMap.decode "应付的其他费用" = some [.other] := by
  decide

/-- 第43条第3款，代管赔偿责任中的过错类型。 -/
@[legal_model, legal_non_action] inductive FaultKind where
  | intent | grossNegligence
  deriving DecidableEq, Repr

@[legal_model] def art43FaultKindTerms : LegalModel (List FaultKind) :=
  ⟨{ art43CustodyLoss.reading with
     conclusion := "区分代管赔偿责任中的过错类型。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.intent, .grossNegligence]⟩

@[legal_model] def art43FaultKindTermsMap :
    LegalModel.EnumerationMapping art43FaultKindTerms :=
  { entries :=
      [("故意", [.intent]),
       ("重大过失", [.grossNegligence])] }

example :
    art43FaultKindTermsMap.decode "故意" = some [.intent] ∧
    art43FaultKindTermsMap.decode "重大过失" = some [.grossNegligence] := by
  decide

/-- 第44条，利害关系人申请变更的事由。 -/
@[legal_model, legal_non_action] inductive ReplacementGround where
  | breach | infringement | incapacity
  deriving DecidableEq, Repr

@[legal_model] def art44ReplacementGroundTerms : LegalModel (List ReplacementGround) :=
  ⟨{ art44InterestedReplacement.reading with
     conclusion := "区分利害关系人申请变更的事由。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.breach, .infringement, .incapacity]⟩

@[legal_model] def art44ReplacementGroundTermsMap :
    LegalModel.EnumerationMapping art44ReplacementGroundTerms :=
  { entries :=
      [("不履行代管职责", [.breach]),
       ("侵害失踪人财产权益", [.infringement]),
       ("丧失代管能力", [.incapacity])] }

example :
    art44ReplacementGroundTermsMap.decode "不履行代管职责" = some [.breach] ∧
    art44ReplacementGroundTermsMap.decode "侵害失踪人财产权益" = some [.infringement] ∧
    art44ReplacementGroundTermsMap.decode "丧失代管能力" = some [.incapacity] := by
  decide

/-- 第44条第2款，代管人申请变更的要件和程序。 -/
@[legal_model, legal_non_action] inductive VoluntaryChange where
  | applicant | application
  deriving DecidableEq, Repr

@[legal_model] def art44VoluntaryChangeTerms : LegalModel (List VoluntaryChange) :=
  ⟨{ art44CustodianReplacement.reading with
     conclusion := "区分代管人申请变更的要件和程序。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.applicant, .application]⟩

@[legal_model] def art44VoluntaryChangeTermsMap :
    LegalModel.EnumerationMapping art44VoluntaryChangeTerms :=
  { entries :=
      [("财产代管人有正当理由", [.applicant]),
       ("向人民法院申请变更财产代管人", [.application])] }

example :
    art44VoluntaryChangeTermsMap.decode "财产代管人有正当理由" = some [.applicant] ∧
    art44VoluntaryChangeTermsMap.decode "向人民法院申请变更财产代管人" = some [.application] := by
  decide

/-- 第44条第3款，新代管人可请求的事项。 -/
@[legal_model, legal_non_action] inductive HandoverRequest where
  | transfer | account
  deriving DecidableEq, Repr

@[legal_model] def art44HandoverRequestTerms : LegalModel (List HandoverRequest) :=
  ⟨{ art44SuccessorAccount.reading with
     conclusion := "区分新代管人可请求的事项。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.transfer, .account]⟩

@[legal_model] def art44HandoverRequestTermsMap :
    LegalModel.EnumerationMapping art44HandoverRequestTerms :=
  { entries :=
      [("及时移交有关财产", [.transfer]),
       ("报告财产代管情况", [.account])] }

example :
    art44HandoverRequestTermsMap.decode "及时移交有关财产" = some [.transfer] ∧
    art44HandoverRequestTermsMap.decode "报告财产代管情况" = some [.account] := by
  decide

/-- 第45条，撤销申请人。 -/
@[legal_model, legal_non_action] inductive RevocationApplicant where
  | selfApplicant | interested
  deriving DecidableEq, Repr

@[legal_model] def art45RevocationApplicantTerms : LegalModel (List RevocationApplicant) :=
  ⟨{ art45RevokeAbsence.reading with
     conclusion := "区分撤销申请人。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.selfApplicant, .interested]⟩

@[legal_model] def art45RevocationApplicantTermsMap :
    LegalModel.EnumerationMapping art45RevocationApplicantTerms :=
  { entries :=
      [("本人", [.selfApplicant]),
       ("利害关系人", [.interested])] }

example :
    art45RevocationApplicantTermsMap.decode "本人" = some [.selfApplicant] ∧
    art45RevocationApplicantTermsMap.decode "利害关系人" = some [.interested] := by
  decide

/-- 第45条第2款，重新出现者可请求的事项。 -/
@[legal_model, legal_non_action] inductive ReturnRequest where
  | transfer | account
  deriving DecidableEq, Repr

@[legal_model] def art45ReturnRequestTerms : LegalModel (List ReturnRequest) :=
  ⟨{ art45ReturnAccount.reading with
     conclusion := "区分重新出现者可请求的事项。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.transfer, .account]⟩

@[legal_model] def art45ReturnRequestTermsMap :
    LegalModel.EnumerationMapping art45ReturnRequestTerms :=
  { entries :=
      [("及时移交有关财产", [.transfer]),
       ("报告财产代管情况", [.account])] }

example :
    art45ReturnRequestTermsMap.decode "及时移交有关财产" = some [.transfer] ∧
    art45ReturnRequestTermsMap.decode "报告财产代管情况" = some [.account] := by
  decide

end CnLaw.Semantics.CivilCommercial.MissingPersonCustody
