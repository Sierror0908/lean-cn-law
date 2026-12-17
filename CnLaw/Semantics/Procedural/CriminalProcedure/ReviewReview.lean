import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑事诉讼法》第一百一十七条申诉控告与检察审查衔接

2018 年 10 月 26 日施行的现行文本（`cn_09_001`），官方来源国家法律法规数据库
https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块核验第一百一十七条两款。第一款规定申诉控告主体与第（一）至（五）项列举
行为，五项行为已按官方文本逐项登记并映射。第二款包含三句，依次规定受理机关及时
处理义务、对处理不服的申诉层级，以及人民检察院审查与通知纠正；三句均锚定第二款
完整原文，并在各模型结论中注明所取语句。公安机关办理案件经同级人民检察院审查后
对检察审查决定的再次救济是否适用上级申诉，仅以并列候选解释记录，全部标为
`unverified`，不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。
-/
namespace CnLaw.Semantics.CriminalProcedureReview

open CnLaw CnLaw.Organization

/-- 第一百一十七条申诉控告、处理与检察审查所需输入。`handled` 指原机关已作出处理；
`replyOverdue` 指原机关未在规定时间内作出答复；`policeCaseReviewed` 指公安机关办理的
案件已经同级人民检察院审查并作出决定。 -/
@[legal_model] structure ReviewFacts where
  qualifiedActor : FactStatus
  listedAct : FactStatus
  received : FactStatus
  handled : FactStatus
  replyOverdue : FactStatus
  dissatisfied : FactStatus
  acceptedByProcuratorate : FactStatus
  wellFounded : FactStatus
  originalProcuratorate : Bool
  directlyAccepted : Bool
  policeCaseReviewed : Bool

/-! ## 第一款：申诉或者控告的提出 -/

/-- 第一款：当事人、辩护人、诉讼代理人、利害关系人对法定列举行为有权提出申诉或者控告。 -/
@[legal_model] def complaintRight (f : ReviewFacts) : FactStatus :=
  f.qualifiedActor.and f.listedAct

@[legal_source] def article117p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_001", "2018-10-26", ArticleId.ordinary 117, "1"⟩
  quotation := "当事人和辩护人、诉讼代理人、利害关系人对于司法机关及其工作人员有下列行为之一的，有权向该机关申诉或者控告： （一）采取强制措施法定期限届满，不予以释放、解除或者变更的； （二）应当退还取保候审保证金不退还的； （三）对与案件无关的财物采取查封、扣押、冻结措施的； （四）应当解除查封、扣押、冻结不解除的； （五）贪污、挪用、私分、调换、违反规定使用查封、扣押、冻结的财物的。"

@[legal_model] def complaintRightModel : LegalModel (ReviewFacts → FactStatus) :=
  ⟨{ source := article117p1
     methods := [.literal]
     conclusion := "享有申诉控告权须同时具备两项条件：属于当事人、辩护人、诉讼代理人或利害关系人，且针对的是本款第（一）至（五）项列举的司法机关及其工作人员行为之一。"
     scopeNote := "本款五项行为已在下方 listedMisconducts 模型中逐项列明；本模型对具体行为是否落入列举范围以外部事实表示，不扩张至五项之外。"
     externalFacts := ["主体是否属于法定四类人员及所指行为是否属于第（一）至（五）项列举范围。"] },
   complaintRight⟩

/-- 第一百一十七条第一款第（一）至（五）项列明的司法机关及其工作人员行为。 -/
@[legal_model, legal_non_action] inductive ListedMisconduct where
  | detentionExpiredNotReleased
  | bailDepositNotReturned
  | unrelatedPropertySeized
  | seizureNotReleased
  | misappropriatedSeizedProperty
  deriving DecidableEq, Repr

@[legal_model] def listedMisconducts : LegalModel (List ListedMisconduct) :=
  ⟨{ source := article117p1, methods := [.literal]
     conclusion := "第一百一十七条第一款以第（一）至（五）项完整列明五类可申诉控告行为：强制措施期限届满不放人不变更、不退还取保候审保证金、违法查封扣押冻结无关财物、应解除不解除、以及侵占挪用或违规使用查封扣押冻结财物。"
     scopeNote := "仅登记本款五项明列行为；本模型不把列举外行为自动纳入，也不将各项构成要件细化为个案判断。" },
   [.detentionExpiredNotReleased, .bailDepositNotReturned, .unrelatedPropertySeized,
    .seizureNotReleased, .misappropriatedSeizedProperty]⟩

@[legal_model] def listedMisconductsMapping :
    LegalModel.EnumerationMapping listedMisconducts where
  entries := [
    ("采取强制措施法定期限届满，不予以释放、解除或者变更的", [.detentionExpiredNotReleased]),
    ("应当退还取保候审保证金不退还的", [.bailDepositNotReturned]),
    ("对与案件无关的财物采取查封、扣押、冻结措施的", [.unrelatedPropertySeized]),
    ("应当解除查封、扣押、冻结不解除的", [.seizureNotReleased]),
    ("贪污、挪用、私分、调换、违反规定使用查封、扣押、冻结的财物的",
      [.misappropriatedSeizedProperty])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 防误报；不作为缺陷入库；待法学复核。五项明列行为与官方条文第（一）至（五）项顺序一致。 -/
theorem listedMisconducts_exact :
    listedMisconducts.expected = [.detentionExpiredNotReleased, .bailDepositNotReturned,
      .unrelatedPropertySeized, .seizureNotReleased,
      .misappropriatedSeizedProperty] := by
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem complaintRight_iff (f : ReviewFacts) :
    complaintRightModel.expected f = .established ↔
      f.qualifiedActor = .established ∧ f.listedAct = .established := by
  simp [complaintRightModel, complaintRight, FactStatus.and_eq_established_iff]

/-! ## 第二款：受理机关及时处理义务 -/

/-- 第二款第一句：受理申诉或者控告的机关应当及时处理。 -/
@[legal_model] def handlingObligation (f : ReviewFacts) : FactStatus :=
  f.received

@[legal_source] def article117p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_001", "2018-10-26", ArticleId.ordinary 117, "2"⟩
  quotation := "受理申诉或者控告的机关应当及时处理。对处理不服的，可以向同级人民检察院申诉；人民检察院直接受理的案件，可以向上一级人民检察院申诉。人民检察院对申诉应当及时进行审查，情况属实的，通知有关机关予以纠正。"

@[legal_model] def handlingModel : LegalModel (ReviewFacts → FactStatus) :=
  ⟨{ source := article117p2
     methods := [.literal]
     conclusion := "第二款第一句：申诉或者控告一经受理，受理机关即负有及时处理义务。"
     scopeNote := "仅取第二款第一句；只判断处理义务是否触发，不判断处理是否实际发生、是否及时或其结果正确与否。"
     externalFacts := ["申诉或者控告是否已经由有权机关受理以及实际处理时点。"] },
   handlingObligation⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem handlingObligation_iff (f : ReviewFacts) :
    handlingModel.expected f = .established ↔ f.received = .established := by
  simp [handlingModel, handlingObligation]

/-! ## 第二款第二句：对处理不服与逾期未答复的申诉层级 -/

/-- 对处理不服的触发状态：法定主体、列举行为、已有处理且不服。 -/
@[legal_model] def dissatisfactionTrigger (f : ReviewFacts) : FactStatus :=
  (complaintRight f).and (f.handled.and f.dissatisfied)

/-- 原机关未在规定时间内作出答复的触发状态；依《人民检察院刑事诉讼规则》第五百
五十五条第一款与第二款第二句“对处理不服”并列，不因 `handled = .negated` 而被否定。 -/
@[legal_model] def overdueTrigger (f : ReviewFacts) : FactStatus :=
  (complaintRight f).and f.replyOverdue

/-- 同级人民检察院申诉触发状态：对处理不服，或者原机关逾期未答复。 -/
@[legal_model] def appealTrigger (f : ReviewFacts) : FactStatus :=
  (dissatisfactionTrigger f).or (overdueTrigger f)

/-- 申诉层级结果：同级人民检察院与上一级人民检察院两个分支分别记录。 -/
@[legal_model] structure AppealRoutes where
  sameLevel : FactStatus
  upperLevel : FactStatus

/-- 对原机关处理不服的第一层申诉：同级人民检察院申诉；人民检察院直接受理的案件
另可向上一级人民检察院申诉。同级路径并涵盖原机关逾期未答复情形；上一级路径依
第二款第二句以“对处理不服”为要件。 -/
@[legal_model] def firstAppealRoutes (f : ReviewFacts) : AppealRoutes where
  sameLevel := appealTrigger f
  upperLevel := if f.originalProcuratorate && f.directlyAccepted then
      dissatisfactionTrigger f
    else .negated

@[legal_model] def firstAppealModel : LegalModel (ReviewFacts → AppealRoutes) :=
  ⟨{ source := article117p2
     methods := [.literal, .systematic]
     supporting := [⟨article117p1, .relatedProvision, "申诉主体与行为范围沿用第一款。"⟩]
     conclusion := "第二款第二句：对原机关处理不服的，可以向同级人民检察院申诉；人民检察院直接受理的案件，可以向上一级人民检察院申诉。依《人民检察院刑事诉讼规则》第五百五十五条第一款，原机关未在规定时间内作出答复的同级申诉路径并列成立。"
     scopeNote := "模型分别输出同级与上级两条路径；同级路径以“对处理不服”或“逾期未答复”为触发事由，上级路径以“对处理不服”为要件；对人民检察院直接受理案件是否仍保留同级路径，以及同级路径在检察院自身为原机关时如何理解，文本存在解释空间，不在此处擅自排他。"
     externalFacts := ["原处理机关是否为人民检察院、案件是否属于人民检察院直接受理、是否对处理不服，以及原机关是否在规定时间内作出答复。"] },
   firstAppealRoutes⟩

/-- 对人民检察院就公安机关案件作出的审查决定再次不服时的申诉路径：
将第二款第二句再次适用于检察审查决定时，同级人民检察院指向已作审查决定的同一检察院；
仅当案件同时属于直接受理时，上一级路径成立。 -/
@[legal_model] def reviewDecisionRoutes (f : ReviewFacts) : AppealRoutes :=
  if f.policeCaseReviewed then
    { sameLevel := appealTrigger f
      upperLevel := if f.directlyAccepted then dissatisfactionTrigger f else .negated }
  else
    { sameLevel := .negated
      upperLevel := .negated }

@[legal_model] def reviewDecisionModel : LegalModel (ReviewFacts → AppealRoutes) :=
  ⟨{ source := article117p2
     methods := [.literal, .systematic]
     supporting := [⟨article117p1, .relatedProvision, "申诉主体与行为范围沿用第一款。"⟩]
     conclusion := "第二款第二句：对公安机关案件经同级人民检察院审查后的决定再次适用时，同级申诉指向已作出该审查决定的检察院；直接受理要件不满足时，上一级检察院申诉路径不成立。"
     scopeNote := "只记录按第二款第二句文义再次适用所得路径，不判断该路径是否构成有效独立复审，也不排除其他配套规定另设救济。"
     externalFacts := ["案件是否原由公安机关办理并经同级人民检察院审查，以及是否属于人民检察院直接受理、是否对处理不服或原机关逾期未答复。"] },
   reviewDecisionRoutes⟩

/-- 防误报；不作为缺陷入库；待法学复核。第一层申诉中，同级路径与触发条件一致，
上一级路径仅在原机关为人民检察院、属直接受理案件且对处理不服时成立。 -/
theorem firstAppeal_routes_spec (f : ReviewFacts) :
    (firstAppealModel.expected f).sameLevel = appealTrigger f ∧
      ((firstAppealModel.expected f).upperLevel = .established ↔
        f.originalProcuratorate = true ∧ f.directlyAccepted = true ∧
          dissatisfactionTrigger f = .established) := by
  constructor
  · rfl
  · cases h1 : f.originalProcuratorate <;> cases h2 : f.directlyAccepted <;>
      simp [firstAppealModel, firstAppealRoutes, h1, h2]

/-- 防误报；不作为缺陷入库；待法学复核。原机关未在规定时间内作出答复时，即使
`handled = .negated`（尚未作出处理），同级人民检察院申诉路径仍依《人民检察院刑事
诉讼规则》第五百五十五条第一款成立，不被本函数否定。 -/
theorem overdue_reply_route_spec (f : ReviewFacts)
    (hc : complaintRight f = .established)
    (ho : f.replyOverdue = .established) :
    (firstAppealModel.expected f).sameLevel = .established := by
  change (dissatisfactionTrigger f).or (overdueTrigger f) = .established
  have hov : overdueTrigger f = .established := by
    simp [overdueTrigger, FactStatus.and_eq_established_iff, hc, ho]
  rw [hov]
  cases dissatisfactionTrigger f <;> rfl

/-- 防误报；不作为缺陷入库；待法学复核。关键文本衔接：公安机关案件经同级检察院
审查后，若将“对处理不服”再次适用于检察审查决定，且案件不属直接受理，则只有指向
原审查检察院的同级路径，上一级路径不成立，形成自我审查。 -/
theorem police_review_decision_routes (f : ReviewFacts)
    (hp : f.policeCaseReviewed = true) (hd : f.directlyAccepted = false)
    (hb : appealTrigger f = .established) :
    (reviewDecisionModel.expected f).sameLevel = .established ∧
      (reviewDecisionModel.expected f).upperLevel = .negated := by
  simp [reviewDecisionModel, reviewDecisionRoutes, hp, hd, hb]

/-! ## 第二款第三句：人民检察院审查与通知纠正 -/

/-- 第二款第三句审查结果：受理申诉后及时审查义务，以及情况属实时通知有关机关纠正。 -/
@[legal_model] structure ProcuratorateReviewResult where
  reviewObligation : FactStatus
  correctionNoticeDuty : FactStatus

@[legal_model] def procuratorateReview (f : ReviewFacts) : ProcuratorateReviewResult where
  reviewObligation := f.acceptedByProcuratorate
  correctionNoticeDuty := f.acceptedByProcuratorate.and f.wellFounded

@[legal_model] def procuratorateReviewModel :
    LegalModel (ReviewFacts → ProcuratorateReviewResult) :=
  ⟨{ source := article117p2
     methods := [.literal]
     conclusion := "第二款第三句：人民检察院受理申诉后负有及时审查义务；经审查情况属实的，应当通知有关机关予以纠正。"
     scopeNote := "仅取第二款第三句；只判断审查与通知纠正义务是否触发，不判断“及时”的具体期限、审查结论或有关机关是否已经纠正。"
     externalFacts := ["人民检察院是否受理申诉、审查是否认定情况属实以及实际审查与通知时点。"] },
   procuratorateReview⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem procuratorateReview_iff (f : ReviewFacts) :
    ((procuratorateReviewModel.expected f).reviewObligation = .established ↔
        f.acceptedByProcuratorate = .established) ∧
      ((procuratorateReviewModel.expected f).correctionNoticeDuty = .established ↔
        f.acceptedByProcuratorate = .established ∧ f.wellFounded = .established) := by
  constructor <;> simp [procuratorateReviewModel, procuratorateReview,
    FactStatus.and_eq_established_iff]

/-! ## 对检察审查决定是否可向上一级申诉：并列候选解释，均未核验 -/

/-- `broad = false` 严格按第二款第二句“人民检察院直接受理的案件”文义，仅在直接受理时
允许向上一级人民检察院申诉；`broad = true` 将该表述扩张涵盖经同级检察院审查的
公安案件，从而允许独立上级申诉。两者均标 `unverified`，不进入现行规则集。 -/
@[legal_auxiliary "检察审查决定上级申诉路径的未核验候选解释"]
def upperReviewCandidate (broad : Bool) : Interpretation.Candidate ReviewFacts where
  id := if broad then "criminalProcedure.review.broadDirectAcceptance"
    else "criminalProcedure.review.literalDirectAcceptance"
  provisionId := "cn_09_001:117"
  methods := if broad then [.systematic, .purposive] else [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国刑事诉讼法》第一百一十七条"
    scopeNote := "比较将“人民检察院直接受理的案件”作严格文义抑或广义扩张解释；配套解释或另设复审程序尚待核查。" }
  status := .unverified
  applies := fun (_ : ReviewFacts) => True
  holds := fun (f : ReviewFacts) =>
    if broad then f.directlyAccepted = true ∨ f.policeCaseReviewed = true
    else f.directlyAccepted = true

/-- 防误报；不作为缺陷入库；待法学复核。两种上级申诉解释均未核验；对公安机关案件
经同级检察院审查且非直接受理的情形，严格文义不提供上级路径而扩张解释提供，二者
在相同事实上分歧。本定理同时展示按文义再次适用第二款第二句产生同级自我审查的结果。 -/
theorem review_candidates_unverified_and_disagree :
    let w : ReviewFacts :=
      { qualifiedActor := .established, listedAct := .established, received := .established
        handled := .established, replyOverdue := .negated, dissatisfied := .established
        acceptedByProcuratorate := .established, wellFounded := .established
        originalProcuratorate := false, directlyAccepted := false, policeCaseReviewed := true }
    (upperReviewCandidate false).isCurrent = false ∧
    (upperReviewCandidate true).isCurrent = false ∧
    (reviewDecisionModel.expected w).sameLevel = .established ∧
    (reviewDecisionModel.expected w).upperLevel = .negated ∧
    Interpretation.DisagreeOn (fun (_ : ReviewFacts) => True)
      (fun (f : ReviewFacts) => f.directlyAccepted = true)
      (fun (f : ReviewFacts) => f.directlyAccepted = true ∨ f.policeCaseReviewed = true) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · refine ⟨({ qualifiedActor := .established, listedAct := .established,
               received := .established, handled := .established, replyOverdue := .negated,
               dissatisfied := .established, acceptedByProcuratorate := .established,
               wellFounded := .established, originalProcuratorate := false,
               directlyAccepted := false, policeCaseReviewed := true } : ReviewFacts),
      trivial, Or.inr ⟨?_, ?_⟩⟩
    · exact Or.inr rfl
    · intro h
      exact absurd h (by decide)

end CnLaw.Semantics.CriminalProcedureReview
