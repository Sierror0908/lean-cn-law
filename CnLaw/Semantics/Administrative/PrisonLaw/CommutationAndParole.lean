import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance

/-!
# 《中华人民共和国监狱法》减刑、假释（第49–57条）

2026 年 4 月 30 日十四届全国人大常委会第二十二次会议修订，自 2026 年 11 月 1 日起施行
（全国目录 `cn_04_022`，官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/监狱法`）。

## 已建模条款与阅读导航
1. **第49条（可以减刑与六项重大立功应当减刑）**：
   区分无期/有期徒刑一般悔改立功“可以减刑”与六项重大立功（其中第（二）项检举须经查证属实）“应当减刑”，排除死缓直接适用。
2. **第50条（监狱5个工作日公示评审与省级评审委员会/负责人集体讨论）**：
   刻画5个工作日公示期（含本数）、异议复核、监狱负责人集体讨论及按第51–53条须报省级机关审核时的两级程序。
3. **第51条（有期/无期减刑两级法院管辖与1+1自然月裁定期限）**：
   有期徒刑减刑提请中级人民法院；无期徒刑减为有期徒刑须经省级监狱管理机关审核同意后提请高级人民法院；法院裁定期限为1个自然月、案情复杂或情况特殊可延长1个自然月（使用 `TimePeriod.Ymd.addMonthsClamped?`）。
4. **第52条（死缓期满减刑程序）**：
   死刑缓期二年执行期满且符合法定条件的，须经省级监狱管理机关审核同意后提请高级人民法院裁定。
5. **第53–54条（假释两级管辖、1+1自然月裁定期限、按期假释及撤销假释1个月裁定与公安送监）**：
   分别核定被判处或减为有期徒刑（中院）与被判处或减为无期徒刑（省级审核+高院）假释管辖，及假释考验期内违规尚未构成新罪的撤销假释1个自然月裁定期限。
6. **第55–57条（裁定说理义务、不得减刑假释与撤回/重审/检察纠正/转请机制、及时公正办理原则）**：
   对调整减刑幅度或不予减刑假释强制要求裁定书说明理由，并分五款刻画第56条全部救济与纠错通道。

## 共用计算口径与模型边界
- 全部事实前提使用三态 `FactStatus`，未知或无效公历日期严格失败关闭为 `.undetermined`。
- 全部自然月期限使用 `CnLaw.TimePeriod.Ymd.addMonthsClamped?`，零固定天数近似。
-/

namespace CnLaw.Semantics.Administrative.PrisonLaw.CommutationAndParole

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态布尔转换肯定充要引理"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三态布尔转换否定充要引理"]
private theorem ofBool_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide


@[legal_auxiliary "精确自然月期限比较助手（排除起算日对应日规则，无效或倒置日期失败关闭）"]
private def withinMonths (startDate actionDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid then .undetermined
  else if actionDate.lt startDate then .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some deadline => FactStatus.ofBool (actionDate.le deadline)

@[legal_auxiliary "精确自然月成立充要引理"]
private theorem withinMonths_established_iff (s a : Ymd) (n : Nat) :
    withinMonths s a n = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ d, s.addMonthsClamped? n = some d ∧ a.le d = true := by
  unfold withinMonths
  cases hs : s.valid <;> cases ha : a.valid <;> cases hlt : a.lt s
  all_goals try simp
  cases hm : s.addMonthsClamped? n <;> simp [ofBool_established_iff]

@[legal_auxiliary "精确自然月否定充要引理"]
private theorem withinMonths_negated_iff (s a : Ymd) (n : Nat) :
    withinMonths s a n = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ d, s.addMonthsClamped? n = some d ∧ a.le d = false := by
  unfold withinMonths
  cases hs : s.valid <;> cases ha : a.valid <;> cases hlt : a.lt s
  all_goals try simp
  cases hm : s.addMonthsClamped? n <;> simp [ofBool_negated_iff]

/-! ## 第49条：可以减刑与六项重大立功应当减刑 -/

/-- 第49条明列的六项重大立功表现。 -/
@[legal_model, legal_non_action] inductive MajorMeritGround where
  | preventMajorCrime
  | reportMajorCrimeVerified
  | inventionOrMajorTechInnovation
  | riskLifeToSaveOthers
  | outstandingDisasterOrAccidentRelief
  | otherMajorContribution
  deriving DecidableEq, Repr

@[legal_model] def art49MajorMerits : LegalModel (List MajorMeritGround) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 49) "1"
    "被判处无期徒刑、有期徒刑的罪犯，在服刑期间确有悔改或者立功表现，符合法律规定的减刑条件的，根据监狱考核的结果，可以减刑；有下列重大立功表现之一的，应当减刑：（一）阻止他人重大犯罪活动的；（二）检举监狱内外重大犯罪活动，经查证属实的；（三）有发明创造或者重大技术革新的；（四）在日常生产、生活中舍己救人的；（五）在抗御自然灾害或者排除重大事故中，有突出表现的；（六）对国家和社会有其他重大贡献的。").literalModel
    "无期或有期徒刑罪犯确有悔改或立功且符合法定减刑条件的，根据考核结果可以减刑；具备六项重大立功表现之一的应当减刑，其中检举重大犯罪活动须经查证属实。"
    "死刑缓期二年执行减刑另依第52条；具体间隔期与幅度由刑法及减刑假释司法解释另核。"
    [.preventMajorCrime, .reportMajorCrimeVerified, .inventionOrMajorTechInnovation,
     .riskLifeToSaveOthers, .outstandingDisasterOrAccidentRelief, .otherMajorContribution]

@[legal_model] def art49MajorMeritsMap : EnumerationMapping art49MajorMerits :=
  art49MajorMerits.mapAtoms
    [("阻止他人重大犯罪活动的", .preventMajorCrime),
     ("检举监狱内外重大犯罪活动，经查证属实的", .reportMajorCrimeVerified),
     ("有发明创造或者重大技术革新的", .inventionOrMajorTechInnovation),
     ("在日常生产、生活中舍己救人的", .riskLifeToSaveOthers),
     ("在抗御自然灾害或者排除重大事故中，有突出表现的", .outstandingDisasterOrAccidentRelief),
     ("对国家和社会有其他重大贡献的", .otherMajorContribution)]

/-- 第49条减刑核查输入。 -/
@[legal_model] structure Art49CommutationFacts where
  sentenceKind : Option PrisonSentenceKind
  genuineRemorse : FactStatus
  meritoriousService : FactStatus
  meetsStatutoryConditions : FactStatus
  supportedByAssessment : FactStatus
  majorMerit : Option MajorMeritGround
  majorMeritFactOccurred : FactStatus
  reportVerifiedTrue : FactStatus
  deriving DecidableEq, Repr

/-- 第49条双输出：`(可以减刑, 应当减刑)`。 -/
@[legal_model] structure Art49CommutationResult where
  mayCommute : FactStatus
  mustCommute : FactStatus
  deriving DecidableEq, Repr

/-- 第49条：分列“可以减刑”与“应当减刑”（第2项检举须经查证属实；死缓排除在本条之外）。 -/
@[legal_model] def art49CommutationModel :
    LegalModel (Art49CommutationFacts → Art49CommutationResult) :=
  art49MajorMerits.withExpected
    (fun f =>
      let sentenceOk : FactStatus :=
        match f.sentenceKind with
        | none => .undetermined
        | some .deathSentenceTwoYearReprieve => .negated
        | some .lifeImprisonment | some .fixedTermImprisonment => .established
      let majorOk : FactStatus :=
        match f.majorMerit with
        | none => f.majorMeritFactOccurred.and .undetermined
        | some .reportMajorCrimeVerified => f.majorMeritFactOccurred.and f.reportVerifiedTrue
        | some _ => f.majorMeritFactOccurred
      { mayCommute := FactStatus.all
          [sentenceOk, f.genuineRemorse.or f.meritoriousService,
           f.meetsStatutoryConditions, f.supportedByAssessment]
        mustCommute := sentenceOk.and majorOk })

theorem art49_commutation_iff (f : Art49CommutationFacts) :
    ((art49CommutationModel.expected f).mayCommute = .established ↔
      (f.sentenceKind = some .lifeImprisonment ∨ f.sentenceKind = some .fixedTermImprisonment) ∧
      (f.genuineRemorse = .established ∨ f.meritoriousService = .established) ∧
      f.meetsStatutoryConditions = .established ∧
      f.supportedByAssessment = .established) ∧
    ((art49CommutationModel.expected f).mayCommute = .negated ↔
      f.sentenceKind = some .deathSentenceTwoYearReprieve ∨
      (f.genuineRemorse = .negated ∧ f.meritoriousService = .negated) ∨
      f.meetsStatutoryConditions = .negated ∨
      f.supportedByAssessment = .negated) ∧
    ((art49CommutationModel.expected f).mustCommute = .established ↔
      (f.sentenceKind = some .lifeImprisonment ∨ f.sentenceKind = some .fixedTermImprisonment) ∧
      f.majorMeritFactOccurred = .established ∧
      ((f.majorMerit = some .reportMajorCrimeVerified ∧ f.reportVerifiedTrue = .established) ∨
       (f.majorMerit.isSome = true ∧ f.majorMerit ≠ some .reportMajorCrimeVerified))) ∧
    ((art49CommutationModel.expected f).mustCommute = .negated ↔
      f.sentenceKind = some .deathSentenceTwoYearReprieve ∨
      f.majorMeritFactOccurred = .negated ∨
      (f.majorMerit = some .reportMajorCrimeVerified ∧ f.reportVerifiedTrue = .negated)) := by
  rcases f with ⟨sk, rem, mer, cond, ass, mm, occ, ver⟩
  cases sk with
  | none =>
    cases mm with
    | none =>
      simp [art49CommutationModel, LegalModel.withExpected, FactStatus.all,
        FactStatus.and_eq_established_iff, and_negated_iff,
        or_established_iff, FactStatus.or_eq_negated_iff]
    | some g =>
      cases g <;>
        simp [art49CommutationModel, LegalModel.withExpected, FactStatus.all,
          FactStatus.and_eq_established_iff, and_negated_iff,
          or_established_iff, FactStatus.or_eq_negated_iff]
  | some s =>
    cases s <;> cases mm with
    | none =>
      simp [art49CommutationModel, LegalModel.withExpected, FactStatus.all,
        FactStatus.and_eq_established_iff, and_negated_iff,
        or_established_iff, FactStatus.or_eq_negated_iff]
    | some g =>
      cases g <;>
        simp [art49CommutationModel, LegalModel.withExpected, FactStatus.all,
          FactStatus.and_eq_established_iff, and_negated_iff,
          or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第50条：监狱减刑假释5个工作日公示评审与省级机关审核程序 -/

/-- 第50条核查输入。 -/
@[legal_model] structure Art50ReviewProcedureFacts where
  prisonCommitteeApproved : FactStatus
  publicityWorkdays : Option Nat
  prisonerObjected : FactStatus
  objectionReviewedAndRejected : FactStatus
  prisonLeadershipCollectiveDecision : FactStatus
  requiresProvincialApproval : FactStatus
  provincialCommitteeReviewed : FactStatus
  isDifficultComplexOrMajor : FactStatus
  provincialLeadershipCollectiveDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第50条双输出：`(第1款监狱提请程序合规, 第2款省级机关审核程序合规)`。 -/
@[legal_model] structure Art50ReviewProcedureResult where
  prisonProposalValid : FactStatus
  provincialReviewValid : FactStatus
  deriving DecidableEq, Repr

/-- 第50条：监狱提请须经评审、5个工作日公示（含本数）、异议复核不成立或无异议、负责人集体讨论；需报省级审核时须经省级评审，疑难复杂重大须省级负责人集体讨论。 -/
@[legal_model] def art50ReviewProcedureModel :
    LegalModel (Art50ReviewProcedureFacts → Art50ReviewProcedureResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 50) "1"
    "监狱提出减刑、假释建议，应当经监狱减刑假释评审委员会评审。评审后同意对罪犯提请减刑、假释的，应当在监狱内进行公示。公示期为五个工作日。公示期内，罪犯对公示内容提出异议的，监狱减刑假释评审委员会应当进行复核。公示无异议或者经复核异议不成立的，经监狱负责人集体讨论决定提出减刑、假释建议。").literalModel
    "监狱提请减刑假释须经评审、不少于5个工作日公示、异议复核无异议或不成立及负责人集体讨论；需报省级机关审核同意的须经省级评审委员会审核，疑难复杂重大由省级负责人集体讨论。"
    "公示满5个工作日合限、不足5个工作日不合限；不需报省级审核时第2款审核要求自动不触发。"
    (fun f =>
      let pubOk : FactStatus :=
        match f.publicityWorkdays with | none => .undetermined | some d => .ofBool (decide (5 ≤ d))
      let provStep := f.provincialCommitteeReviewed.and
        (f.isDifficultComplexOrMajor.not.or f.provincialLeadershipCollectiveDecision)
      { prisonProposalValid := FactStatus.all
          [f.prisonCommitteeApproved, pubOk,
           f.prisonerObjected.not.or f.objectionReviewedAndRejected,
           f.prisonLeadershipCollectiveDecision]
        provincialReviewValid := f.requiresProvincialApproval.not.or provStep })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 50) "2"
      "依照本法第五十一条、第五十二条、第五十三条规定需要报经省、自治区、直辖市监狱管理机关审核同意的，应当经监狱管理机关减刑假释评审委员会审核，疑难、复杂、重大的，由监狱管理机关负责人集体讨论决定。")
      "第50条第2款规定省级监狱管理机关审核及疑难复杂重大集体讨论程序。"])

theorem art50_review_procedure_iff (f : Art50ReviewProcedureFacts) :
    ((art50ReviewProcedureModel.expected f).prisonProposalValid = .established ↔
      f.prisonCommitteeApproved = .established ∧
      (∃ d, f.publicityWorkdays = some d ∧ 5 ≤ d) ∧
      (f.prisonerObjected = .negated ∨ f.objectionReviewedAndRejected = .established) ∧
      f.prisonLeadershipCollectiveDecision = .established) ∧
    ((art50ReviewProcedureModel.expected f).prisonProposalValid = .negated ↔
      f.prisonCommitteeApproved = .negated ∨
      (∃ d, f.publicityWorkdays = some d ∧ d < 5) ∨
      (f.prisonerObjected = .established ∧ f.objectionReviewedAndRejected = .negated) ∨
      f.prisonLeadershipCollectiveDecision = .negated) ∧
    ((art50ReviewProcedureModel.expected f).provincialReviewValid = .established ↔
      f.requiresProvincialApproval = .negated ∨
      (f.provincialCommitteeReviewed = .established ∧
       (f.isDifficultComplexOrMajor = .negated ∨ f.provincialLeadershipCollectiveDecision = .established))) ∧
    ((art50ReviewProcedureModel.expected f).provincialReviewValid = .negated ↔
      f.requiresProvincialApproval = .established ∧
      (f.provincialCommitteeReviewed = .negated ∨
       (f.isDifficultComplexOrMajor = .established ∧ f.provincialLeadershipCollectiveDecision = .negated))) := by
  rcases f with ⟨pca, pub, obj, rej, lead, req, prev, diff, plead⟩
  cases pub <;>
    simp [art50ReviewProcedureModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff,
      or_established_iff, FactStatus.or_eq_negated_iff,
      not_established_iff, not_negated_iff, ofBool_established_iff, ofBool_negated_iff]

/-! ## 第51条：有期/无期减刑两级法院管辖与一个月加一个月裁定期限 -/

/-- 第51、52、53条明列的两级裁定法院层级。 -/
@[legal_model, legal_non_action] inductive RulingCourtTier where
  | intermediatePeoplesCourt
  | highPeoplesCourt
  deriving DecidableEq, Repr

@[legal_model] def art51CourtTiers : LegalModel (List RulingCourtTier) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 51) "1"
    "有期徒刑减刑建议由监狱提请所在地中级人民法院裁定；无期徒刑减为有期徒刑的，由监狱提出减刑建议，报经省、自治区、直辖市监狱管理机关审核同意后，提请高级人民法院裁定。减刑建议书应当抄送人民检察院。人民检察院可以向人民法院提出书面意见。").literalModel
    "有期徒刑减刑由监狱提请中级人民法院裁定；无期徒刑减为有期徒刑须经省级监狱管理机关审核同意后提请高级人民法院裁定；建议书抄送人民检察院。"
    "两级法院管辖与省级前置审核严格一一对应；无期减为有期时，省级审核同意与高院管辖分别判定并合取，省级不同意时独立于院级信息即为否定。"
    [.intermediatePeoplesCourt, .highPeoplesCourt]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 51) "2"
      "人民法院应当自收到减刑建议书之日起一个月以内作出裁定；案情复杂或者情况特殊的，可以延长一个月。裁定书的副本应当抄送同级人民检察院。")
      "第51条第2款规定减刑裁定一个月加一个月期限及裁定副本抄送同级检察院。"])

@[legal_model] def art51CourtTiersMap : EnumerationMapping art51CourtTiers :=
  art51CourtTiers.mapAtoms
    [("中级人民法院", .intermediatePeoplesCourt), ("高级人民法院", .highPeoplesCourt)]

/-- 第51条核查输入。 -/
@[legal_model] structure Art51CommutationJurisdictionFacts where
  isLifeToFixedTerm : FactStatus
  provincialAdminApproved : FactStatus
  courtTier : Option RulingCourtTier
  proposalCopiedToProcuratorate : FactStatus
  receiptDate : Ymd
  rulingDate : Ymd
  complexOrSpecial : FactStatus
  rulingCopySentToProcuratorate : FactStatus
  deriving DecidableEq, Repr

/-- 第51条双输出：`(第1款管辖与省级审核及抄送合规, 第2款法院1+1自然月裁定及副本抄送合规)`。 -/
@[legal_model] structure Art51CommutationJurisdictionResult where
  submissionAndJurisdictionValid : FactStatus
  rulingAndCopyValid : FactStatus
  deriving DecidableEq, Repr

/-- 第51条：有期减刑直报中院（不引入省级审批），无期减有期将省级审核同意与高院管辖分别判定并合取；法院自收件起1个自然月（案情复杂特殊可延1个自然月，合计2个自然月）内裁定并抄送同级检察院。 -/
@[legal_model] def art51CommutationJurisdictionModel :
    LegalModel (Art51CommutationJurisdictionFacts → Art51CommutationJurisdictionResult) :=
  art51CourtTiers.withExpected
    (fun f =>
      let tierAndProv : FactStatus :=
        match f.isLifeToFixedTerm with
        | .negated =>
          match f.courtTier with
          | some .intermediatePeoplesCourt => .established
          | some .highPeoplesCourt => .negated
          | none => .undetermined
        | .established =>
          let courtOk : FactStatus :=
            match f.courtTier with
            | some .highPeoplesCourt => .established
            | some .intermediatePeoplesCourt => .negated
            | none => .undetermined
          f.provincialAdminApproved.and courtOk
        | .undetermined => .undetermined
      let m1 := withinMonths f.receiptDate f.rulingDate 1
      let m2 := withinMonths f.receiptDate f.rulingDate 2
      let timely := m1.or (f.complexOrSpecial.and m2)
      { submissionAndJurisdictionValid := tierAndProv.and f.proposalCopiedToProcuratorate
        rulingAndCopyValid := timely.and f.rulingCopySentToProcuratorate })

theorem art51_commutation_jurisdiction_iff (f : Art51CommutationJurisdictionFacts) :
    ((art51CommutationJurisdictionModel.expected f).submissionAndJurisdictionValid = .established ↔
      f.proposalCopiedToProcuratorate = .established ∧
      ((f.isLifeToFixedTerm = .negated ∧ f.courtTier = some .intermediatePeoplesCourt) ∨
       (f.isLifeToFixedTerm = .established ∧ f.courtTier = some .highPeoplesCourt ∧
        f.provincialAdminApproved = .established))) ∧
    ((art51CommutationJurisdictionModel.expected f).submissionAndJurisdictionValid = .negated ↔
      f.proposalCopiedToProcuratorate = .negated ∨
      (f.isLifeToFixedTerm = .negated ∧ f.courtTier = some .highPeoplesCourt) ∨
      (f.isLifeToFixedTerm = .established ∧ f.courtTier = some .intermediatePeoplesCourt) ∨
      (f.isLifeToFixedTerm = .established ∧ f.provincialAdminApproved = .negated)) ∧
    ((art51CommutationJurisdictionModel.expected f).rulingAndCopyValid = .established ↔
      f.rulingCopySentToProcuratorate = .established ∧
      f.receiptDate.valid = true ∧ f.rulingDate.valid = true ∧
      f.rulingDate.lt f.receiptDate = false ∧
      ((∃ d1, f.receiptDate.addMonthsClamped? 1 = some d1 ∧ f.rulingDate.le d1 = true) ∨
       (f.complexOrSpecial = .established ∧
        ∃ d2, f.receiptDate.addMonthsClamped? 2 = some d2 ∧ f.rulingDate.le d2 = true))) ∧
    ((art51CommutationJurisdictionModel.expected f).rulingAndCopyValid = .negated ↔
      f.rulingCopySentToProcuratorate = .negated ∨
      (f.receiptDate.valid = true ∧ f.rulingDate.valid = true ∧
       f.rulingDate.lt f.receiptDate = false ∧
       (∃ d1, f.receiptDate.addMonthsClamped? 1 = some d1 ∧ f.rulingDate.le d1 = false) ∧
       (f.complexOrSpecial = .negated ∨
        ∃ d2, f.receiptDate.addMonthsClamped? 2 = some d2 ∧ f.rulingDate.le d2 = false))) := by
  rcases f with ⟨lf, prov, ct, pcop, rd, rld, cpx, rcop⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases lf <;> cases ct with
    | none => simp [art51CommutationJurisdictionModel, LegalModel.withExpected, FactStatus.and_eq_established_iff]
    | some t => cases t <;> simp [art51CommutationJurisdictionModel, LegalModel.withExpected,
        FactStatus.and_eq_established_iff, and_comm]
  · cases lf <;> cases ct with
    | none => simp [art51CommutationJurisdictionModel, LegalModel.withExpected, and_negated_iff, or_comm]
    | some t => cases t <;> simp [art51CommutationJurisdictionModel, LegalModel.withExpected,
        and_negated_iff, or_comm]
  · simp [art51CommutationJurisdictionModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff, or_established_iff, withinMonths_established_iff]
    cases rd.valid <;> cases rld.valid <;> cases rld.lt rd <;> simp [and_comm]
  · simp [art51CommutationJurisdictionModel, LegalModel.withExpected,
      and_negated_iff, FactStatus.or_eq_negated_iff, withinMonths_negated_iff]
    cases rd.valid <;> cases rld.valid <;> cases rld.lt rd <;> simp [or_comm]

/-- 第51条第1款省级审核不同意独立于院级信息为否及普通有期路径对照定理：
无期减为有期且省级审核已否定时，无论 `courtTier` 为 `none`、中院还是高院，第一分量均直接为 `.negated`；
高院且省级同意时为 `.established`；审核待核且院级缺失时保持 `.undetermined`；
普通有期减刑直报中院且已抄送时，不额外引入省级审批（对任意 `prov` 均为 `.established`）。 -/
theorem art51_provincial_denial_and_fixed_term_contrasts
    (ct : Option RulingCourtTier) (prov : FactStatus) (rd rld : Ymd) (cpx rcop : FactStatus) :
    (art51CommutationJurisdictionModel.expected
      ⟨.established, .negated, ct, .established, rd, rld, cpx, rcop⟩).submissionAndJurisdictionValid = .negated ∧
    (art51CommutationJurisdictionModel.expected
      ⟨.established, .established, some .highPeoplesCourt, .established, rd, rld, cpx, rcop⟩).submissionAndJurisdictionValid = .established ∧
    (art51CommutationJurisdictionModel.expected
      ⟨.established, .undetermined, none, .established, rd, rld, cpx, rcop⟩).submissionAndJurisdictionValid = .undetermined ∧
    (art51CommutationJurisdictionModel.expected
      ⟨.negated, prov, some .intermediatePeoplesCourt, .established, rd, rld, cpx, rcop⟩).submissionAndJurisdictionValid = .established := by
  refine ⟨?_, rfl, rfl, rfl⟩
  cases ct with
  | none => rfl
  | some t => cases t <;> rfl

/-! ## 第52条：死刑缓期二年执行期满减刑程序 -/

/-- 第52条核查输入。 -/
@[legal_model] structure Art52DeathReprieveCommutationFacts where
  sentenceKind : Option PrisonSentenceKind
  twoYearReprieveExpired : FactStatus
  meetsStatutoryCommutationConditions : FactStatus
  provincialAdminApproved : FactStatus
  courtTier : Option RulingCourtTier
  deriving DecidableEq, Repr

/-- 第52条：死缓期满且符合法定条件时，须报经省级监狱管理机关审核同意后提请高级人民法院裁定。 -/
@[legal_model] def art52DeathReprieveCommutationModel :
    LegalModel (Art52DeathReprieveCommutationFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 52) "1"
    "被判处死刑缓期二年执行的罪犯，在死刑缓期执行期间，符合法律规定的减为无期徒刑、有期徒刑条件的，死刑缓期执行期满时，所在监狱应当及时提出减刑建议，报经省、自治区、直辖市监狱管理机关审核同意后，提请高级人民法院裁定。").literalModel
    "死刑缓期二年执行期满且符合法定条件的，必须经省级监狱管理机关审核同意并提请高级人民法院裁定；非死缓刑种或报送中级人民法院恒否定。"
    "死缓考验期内故意犯罪核准执行死刑等情形由刑法及刑诉法另核。"
    (fun f =>
      let skOk : FactStatus :=
        match f.sentenceKind with
        | none => .undetermined
        | some .deathSentenceTwoYearReprieve => .established
        | some .lifeImprisonment | some .fixedTermImprisonment => .negated
      let ctOk : FactStatus :=
        match f.courtTier with
        | none => .undetermined
        | some .highPeoplesCourt => .established
        | some .intermediatePeoplesCourt => .negated
      FactStatus.all
        [skOk, f.twoYearReprieveExpired, f.meetsStatutoryCommutationConditions,
         f.provincialAdminApproved, ctOk])

theorem art52_death_reprieve_commutation_iff (f : Art52DeathReprieveCommutationFacts) :
    (art52DeathReprieveCommutationModel.expected f = .established ↔
      f.sentenceKind = some .deathSentenceTwoYearReprieve ∧
      f.twoYearReprieveExpired = .established ∧
      f.meetsStatutoryCommutationConditions = .established ∧
      f.provincialAdminApproved = .established ∧
      f.courtTier = some .highPeoplesCourt) ∧
    (art52DeathReprieveCommutationModel.expected f = .negated ↔
      f.sentenceKind = some .lifeImprisonment ∨
      f.sentenceKind = some .fixedTermImprisonment ∨
      f.twoYearReprieveExpired = .negated ∨
      f.meetsStatutoryCommutationConditions = .negated ∨
      f.provincialAdminApproved = .negated ∨
      f.courtTier = some .intermediatePeoplesCourt) := by
  rcases f with ⟨sk, exp, cond, prov, ct⟩
  cases sk with
  | none =>
    cases ct with
    | none => simp [art52DeathReprieveCommutationModel, LawSource.SourceText.literalModel,
        LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]
    | some t => cases t <;> simp [art52DeathReprieveCommutationModel, LawSource.SourceText.literalModel,
        LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]
  | some s =>
    cases s <;> cases ct with
    | none => simp [art52DeathReprieveCommutationModel, LawSource.SourceText.literalModel,
        LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]
    | some t => cases t <;> simp [art52DeathReprieveCommutationModel, LawSource.SourceText.literalModel,
        LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第53条：假释两级法院管辖与一个月加一个月裁定期限 -/

/-- 第53条假释对象的刑种归类（有期含减为有期，无期含减为无期）。 -/
@[legal_model, legal_non_action] inductive ParoleTrackKind where
  | fixedTermOrCommutedToFixedTerm
  | lifeOrCommutedToLife
  deriving DecidableEq, Repr

@[legal_model] def art53ParoleTracks : LegalModel (List ParoleTrackKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 53) "1"
    "被判处有期徒刑和被减为有期徒刑的罪犯，符合法律规定的假释条件的，由监狱提请所在地中级人民法院裁定；被判处无期徒刑和被减为无期徒刑的罪犯，符合法律规定的假释条件的，由监狱提出假释建议，报经省、自治区、直辖市监狱管理机关审核同意后，提请高级人民法院裁定。假释建议书应当抄送人民检察院。人民检察院可以向人民法院提出书面意见。").literalModel
    "有期（含减为有期）假释由监狱提请中级人民法院裁定；无期（含减为无期）假释须经省级监狱管理机关审核同意后提请高级人民法院裁定；建议书抄送检察院。"
    "法院裁定期限与第51条第2款同为1个自然月（特殊可延1个自然月）。"
    [.fixedTermOrCommutedToFixedTerm, .lifeOrCommutedToLife]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 53) "2"
      "人民法院应当自收到假释建议书之日起一个月以内作出裁定；案情复杂或者情况特殊的，可以延长一个月。裁定书的副本应当抄送同级人民检察院。")
      "第53条第2款规定假释裁定一个月加一个月期限及裁定副本抄送同级检察院。"])

@[legal_model] def art53ParoleTracksMap : EnumerationMapping art53ParoleTracks :=
  art53ParoleTracks.mapAtoms
    [("被判处有期徒刑和被减为有期徒刑的罪犯", .fixedTermOrCommutedToFixedTerm),
     ("被判处无期徒刑和被减为无期徒刑的罪犯", .lifeOrCommutedToLife)]

/-- 第53条核查输入。 -/
@[legal_model] structure Art53ParoleJurisdictionFacts where
  paroleTrack : Option ParoleTrackKind
  meetsStatutoryParoleConditions : FactStatus
  provincialAdminApproved : FactStatus
  courtTier : Option RulingCourtTier
  proposalCopiedToProcuratorate : FactStatus
  receiptDate : Ymd
  rulingDate : Ymd
  complexOrSpecial : FactStatus
  rulingCopySentToProcuratorate : FactStatus
  deriving DecidableEq, Repr

/-- 第53条双输出：`(第1款假释提请与管辖合规, 第2款假释1+1自然月裁定及副本抄送合规)`。 -/
@[legal_model] structure Art53ParoleJurisdictionResult where
  submissionAndJurisdictionValid : FactStatus
  rulingAndCopyValid : FactStatus
  deriving DecidableEq, Repr

/-- 第53条：核查假释两级法院管辖、省级审核（无期假释将省级审核与高院条件分别判定并合取，有期假释不额外引入省级审批）、检察抄送与1+1自然月裁定期限。 -/
@[legal_model] def art53ParoleJurisdictionModel :
    LegalModel (Art53ParoleJurisdictionFacts → Art53ParoleJurisdictionResult) :=
  art53ParoleTracks.withExpected
    (fun f =>
      let trackAndTier : FactStatus :=
        match f.paroleTrack with
        | some .fixedTermOrCommutedToFixedTerm =>
          match f.courtTier with
          | some .intermediatePeoplesCourt => .established
          | some .highPeoplesCourt => .negated
          | none => .undetermined
        | some .lifeOrCommutedToLife =>
          let courtOk : FactStatus :=
            match f.courtTier with
            | some .highPeoplesCourt => .established
            | some .intermediatePeoplesCourt => .negated
            | none => .undetermined
          f.provincialAdminApproved.and courtOk
        | none => .undetermined
      let m1 := withinMonths f.receiptDate f.rulingDate 1
      let m2 := withinMonths f.receiptDate f.rulingDate 2
      let timely := m1.or (f.complexOrSpecial.and m2)
      { submissionAndJurisdictionValid := FactStatus.all
          [trackAndTier, f.meetsStatutoryParoleConditions, f.proposalCopiedToProcuratorate]
        rulingAndCopyValid := timely.and f.rulingCopySentToProcuratorate })

theorem art53_parole_jurisdiction_iff (f : Art53ParoleJurisdictionFacts) :
    ((art53ParoleJurisdictionModel.expected f).submissionAndJurisdictionValid = .established ↔
      f.meetsStatutoryParoleConditions = .established ∧
      f.proposalCopiedToProcuratorate = .established ∧
      ((f.paroleTrack = some .fixedTermOrCommutedToFixedTerm ∧ f.courtTier = some .intermediatePeoplesCourt) ∨
       (f.paroleTrack = some .lifeOrCommutedToLife ∧ f.courtTier = some .highPeoplesCourt ∧
        f.provincialAdminApproved = .established))) ∧
    ((art53ParoleJurisdictionModel.expected f).submissionAndJurisdictionValid = .negated ↔
      f.meetsStatutoryParoleConditions = .negated ∨
      f.proposalCopiedToProcuratorate = .negated ∨
      (f.paroleTrack = some .fixedTermOrCommutedToFixedTerm ∧ f.courtTier = some .highPeoplesCourt) ∨
      (f.paroleTrack = some .lifeOrCommutedToLife ∧ f.courtTier = some .intermediatePeoplesCourt) ∨
      (f.paroleTrack = some .lifeOrCommutedToLife ∧ f.provincialAdminApproved = .negated)) ∧
    ((art53ParoleJurisdictionModel.expected f).rulingAndCopyValid = .established ↔
      f.rulingCopySentToProcuratorate = .established ∧
      f.receiptDate.valid = true ∧ f.rulingDate.valid = true ∧
      f.rulingDate.lt f.receiptDate = false ∧
      ((∃ d1, f.receiptDate.addMonthsClamped? 1 = some d1 ∧ f.rulingDate.le d1 = true) ∨
       (f.complexOrSpecial = .established ∧
        ∃ d2, f.receiptDate.addMonthsClamped? 2 = some d2 ∧ f.rulingDate.le d2 = true))) ∧
    ((art53ParoleJurisdictionModel.expected f).rulingAndCopyValid = .negated ↔
      f.rulingCopySentToProcuratorate = .negated ∨
      (f.receiptDate.valid = true ∧ f.rulingDate.valid = true ∧
       f.rulingDate.lt f.receiptDate = false ∧
       (∃ d1, f.receiptDate.addMonthsClamped? 1 = some d1 ∧ f.rulingDate.le d1 = false) ∧
       (f.complexOrSpecial = .negated ∨
        ∃ d2, f.receiptDate.addMonthsClamped? 2 = some d2 ∧ f.rulingDate.le d2 = false))) := by
  rcases f with ⟨pt, cond, prov, ct, pcop, rd, rld, cpx, rcop⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases pt with
    | none => cases ct <;> simp [art53ParoleJurisdictionModel, LegalModel.withExpected, FactStatus.all, FactStatus.and_eq_established_iff]
    | some p => cases p <;> cases ct with
      | none => simp [art53ParoleJurisdictionModel, LegalModel.withExpected, FactStatus.all, FactStatus.and_eq_established_iff]
      | some t => cases t <;> simp [art53ParoleJurisdictionModel, LegalModel.withExpected, FactStatus.all, FactStatus.and_eq_established_iff, and_comm, and_left_comm]
  · cases pt with
    | none => cases ct <;> simp [art53ParoleJurisdictionModel, LegalModel.withExpected, FactStatus.all, and_negated_iff]
    | some p => cases p <;> cases ct with
      | none => simp [art53ParoleJurisdictionModel, LegalModel.withExpected, FactStatus.all, and_negated_iff, or_comm, or_left_comm]
      | some t => cases t <;> simp [art53ParoleJurisdictionModel, LegalModel.withExpected, FactStatus.all, and_negated_iff, or_comm, or_left_comm]
  · simp [art53ParoleJurisdictionModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff, or_established_iff, withinMonths_established_iff]
    cases rd.valid <;> cases rld.valid <;> cases rld.lt rd <;> simp [and_comm]
  · simp [art53ParoleJurisdictionModel, LegalModel.withExpected,
      and_negated_iff, FactStatus.or_eq_negated_iff, withinMonths_negated_iff]
    cases rd.valid <;> cases rld.valid <;> cases rld.lt rd <;> simp [or_comm]

/-! ## 第54条：按期假释、社区矫正与违规未构罪之撤销假释一个月裁定及公安送监 -/

/-- 第54条核查输入。 -/
@[legal_model] structure Art54ParoleExecutionFacts where
  courtGrantedParole : FactStatus
  inParoleProbationPeriod : FactStatus
  violatedSupervisionRules : FactStatus
  constitutesNewCrime : FactStatus
  revocationReceiptDate : Ymd
  revocationRulingDate : Ymd
  courtRevokedParole : FactStatus
  deriving DecidableEq, Repr

/-- 第54条四输出：`(按期假释发证, 社区矫正机构提请撤销假释, 法院1个自然月内裁定合限, 公安送交监狱收监)`。 -/
@[legal_model] structure Art54ParoleExecutionResult where
  releaseAndCertRequired : FactStatus
  revocationProposalRequired : FactStatus
  revocationRulingTimely : FactStatus
  policeDeliveryToPrisonRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第54条：假释裁定后按期假释发证；考验期内违规但尚未构成新罪的，由社区矫正机构提请撤销，法院1个自然月内裁定，裁定撤销后由公安机关送交监狱收监。 -/
@[legal_model] def art54ParoleExecutionModel :
    LegalModel (Art54ParoleExecutionFacts → Art54ParoleExecutionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 54) "2"
    "对被假释的罪犯，依法实行社区矫正，由社区矫正机构负责执行。被假释的罪犯，在假释考验期限内有违反法律、行政法规或者国务院有关部门关于假释的监督管理规定的行为，尚未构成新的犯罪的，社区矫正机构应当向人民法院提出撤销假释的建议，人民法院应当自收到撤销假释建议书之日起一个月以内作出裁定。人民法院裁定撤销假释的，由公安机关将罪犯送交监狱收监。").literalModel
    "法院裁定假释后监狱须按期假释并发给假释证明书；考验期内违规尚未构成新罪时社区矫正机构提请撤销假释，法院自收件起1个自然月内裁定，撤销后由公安机关送监收监。"
    "考验期内构成新罪的依刑法、刑诉法并罚撤销程序另核，不落入本款“尚未构成新的犯罪”分支。"
    (fun f =>
      let propReq := FactStatus.all [f.inParoleProbationPeriod, f.violatedSupervisionRules, f.constitutesNewCrime.not]
      let tim := withinMonths f.revocationReceiptDate f.revocationRulingDate 1
      { releaseAndCertRequired := f.courtGrantedParole
        revocationProposalRequired := propReq
        revocationRulingTimely := propReq.and tim
        policeDeliveryToPrisonRequired := f.courtRevokedParole })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 54) "1" "人民法院裁定假释的，监狱应当按期假释并发给假释证明书。")
      "第54条第1款规定按期假释与发给假释证明书。"])

theorem art54_parole_execution_iff (f : Art54ParoleExecutionFacts) :
    ((art54ParoleExecutionModel.expected f).releaseAndCertRequired = .established ↔
      f.courtGrantedParole = .established) ∧
    ((art54ParoleExecutionModel.expected f).releaseAndCertRequired = .negated ↔
      f.courtGrantedParole = .negated) ∧
    ((art54ParoleExecutionModel.expected f).revocationProposalRequired = .established ↔
      f.inParoleProbationPeriod = .established ∧
      f.violatedSupervisionRules = .established ∧
      f.constitutesNewCrime = .negated) ∧
    ((art54ParoleExecutionModel.expected f).revocationProposalRequired = .negated ↔
      f.inParoleProbationPeriod = .negated ∨
      f.violatedSupervisionRules = .negated ∨
      f.constitutesNewCrime = .established) ∧
    ((art54ParoleExecutionModel.expected f).revocationRulingTimely = .established ↔
      f.inParoleProbationPeriod = .established ∧
      f.violatedSupervisionRules = .established ∧
      f.constitutesNewCrime = .negated ∧
      f.revocationReceiptDate.valid = true ∧ f.revocationRulingDate.valid = true ∧
      f.revocationRulingDate.lt f.revocationReceiptDate = false ∧
      ∃ d, f.revocationReceiptDate.addMonthsClamped? 1 = some d ∧ f.revocationRulingDate.le d = true) ∧
    ((art54ParoleExecutionModel.expected f).revocationRulingTimely = .negated ↔
      f.inParoleProbationPeriod = .negated ∨
      f.violatedSupervisionRules = .negated ∨
      f.constitutesNewCrime = .established ∨
      (f.revocationReceiptDate.valid = true ∧ f.revocationRulingDate.valid = true ∧
       f.revocationRulingDate.lt f.revocationReceiptDate = false ∧
       ∃ d, f.revocationReceiptDate.addMonthsClamped? 1 = some d ∧ f.revocationRulingDate.le d = false)) ∧
    ((art54ParoleExecutionModel.expected f).policeDeliveryToPrisonRequired = .established ↔
      f.courtRevokedParole = .established) ∧
    ((art54ParoleExecutionModel.expected f).policeDeliveryToPrisonRequired = .negated ↔
      f.courtRevokedParole = .negated) := by
  rcases f with ⟨gp, inp, viol, nc, rd, rld, rev⟩
  refine ⟨by rfl, by rfl, ?_, ?_, ?_, ?_, by rfl, by rfl⟩
  · simp [art54ParoleExecutionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, not_established_iff]
  · simp [art54ParoleExecutionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, and_negated_iff, not_negated_iff]
  · simp [art54ParoleExecutionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, not_established_iff,
      withinMonths_established_iff, and_assoc]
  · simp [art54ParoleExecutionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, and_negated_iff, not_negated_iff, withinMonths_negated_iff, or_assoc]

/-! ## 第55条：减刑假释裁定及调整幅度或不予批准之书面说理义务 -/

/-- 第55条核查输入。 -/
@[legal_model] structure Art55ReasonedRulingFacts where
  rulingIssued : FactStatus
  adjustedCommutationExtent : FactStatus
  deniedCommutationOrParole : FactStatus
  reasonsStatedInRuling : FactStatus
  deriving DecidableEq, Repr

/-- 第55条双输出：`(触发在裁定书中说明理由的义务, 裁定说理合规)`。 -/
@[legal_model] structure Art55ReasonedRulingResult where
  writtenReasonsRequired : FactStatus
  rulingCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第55条：法院对提请减刑幅度作出调整或不予减刑假释的，必须在裁定书中说明理由。 -/
@[legal_model] def art55ReasonedRulingModel :
    LegalModel (Art55ReasonedRulingFacts → Art55ReasonedRulingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 55) "1"
    "人民法院审理减刑、假释案件，应当作出是否予以减刑、假释的裁定。对监狱提请减刑幅度作出调整或者不予减刑、假释的，应当在裁定书中说明理由。").literalModel
    "法院审理减刑假释案件须作出裁定；调整减刑幅度或不予减刑假释的必须在裁定书中说明理由。"
    "完全采纳监狱提请的，不触发本条强制说理义务。"
    (fun f =>
      let needReason := f.adjustedCommutationExtent.or f.deniedCommutationOrParole
      { writtenReasonsRequired := needReason
        rulingCompliant := f.rulingIssued.and (needReason.not.or f.reasonsStatedInRuling) })

theorem art55_reasoned_ruling_iff (f : Art55ReasonedRulingFacts) :
    ((art55ReasonedRulingModel.expected f).writtenReasonsRequired = .established ↔
      f.adjustedCommutationExtent = .established ∨ f.deniedCommutationOrParole = .established) ∧
    ((art55ReasonedRulingModel.expected f).writtenReasonsRequired = .negated ↔
      f.adjustedCommutationExtent = .negated ∧ f.deniedCommutationOrParole = .negated) ∧
    ((art55ReasonedRulingModel.expected f).rulingCompliant = .established ↔
      f.rulingIssued = .established ∧
      ((f.adjustedCommutationExtent = .negated ∧ f.deniedCommutationOrParole = .negated) ∨
       f.reasonsStatedInRuling = .established)) ∧
    ((art55ReasonedRulingModel.expected f).rulingCompliant = .negated ↔
      f.rulingIssued = .negated ∨
      ((f.adjustedCommutationExtent = .established ∨ f.deniedCommutationOrParole = .established) ∧
       f.reasonsStatedInRuling = .negated)) := by
  rcases f with ⟨iss, adj, den, rsn⟩
  simp [art55ReasonedRulingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff,
    not_established_iff, not_negated_iff]

/-! ## 第56条：不得减刑假释与撤回、重审、检察纠正及监狱转请纠错五重机制 -/

/-- 第56条核查输入。 -/
@[legal_model] structure Art56CorrectionFacts where
  meetsStatutoryConditions : FactStatus
  beforeCourtRuling : FactStatus
  prisonFoundProposalError : FactStatus
  writtenWithdrawalPermittedByCourt : FactStatus
  notifiedProcuratorateTimely : FactStatus
  courtFoundEffectiveRulingErroneous : FactStatus
  procuratorateIssuedWrittenCorrection : FactStatus
  prisonFoundEffectiveRulingErroneous : FactStatus
  deriving DecidableEq, Repr

/-- 第56条四输出：`(第1款禁止减刑假释, 第2款撤回建议合规, 第3/4款法院应当重审裁定, 第5款监狱应当转请检法处理)`。 -/
@[legal_model] structure Art56CorrectionResult where
  commutationOrParoleProhibited : FactStatus
  withdrawalCompliant : FactStatus
  courtRetrialRequired : FactStatus
  prisonReferralRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第56条：完整刻画五款实体禁令、裁定前撤回程序、生效裁定法院自纠、检察院书面纠正触发重审及监狱转请处理。 -/
@[legal_model] def art56CorrectionModel :
    LegalModel (Art56CorrectionFacts → Art56CorrectionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 56) "1" "对不符合法律规定的减刑、假释条件的罪犯，不得减刑、假释。").literalModel
    "不符合法定条件严禁减刑假释；裁定前发现建议有错须书面申请经法院准许撤回并及时通报检察院；法院发现生效裁定确有错误或收到检察院书面纠正意见的应当重审裁定；监狱认为生效裁定有错的应当转请检法处理。"
    "四项机制分别对应五款独立触发要件。"
    (fun f =>
      { commutationOrParoleProhibited := f.meetsStatutoryConditions.not
        withdrawalCompliant := FactStatus.all
          [f.beforeCourtRuling, f.prisonFoundProposalError,
           f.writtenWithdrawalPermittedByCourt, f.notifiedProcuratorateTimely]
        courtRetrialRequired := f.courtFoundEffectiveRulingErroneous.or f.procuratorateIssuedWrittenCorrection
        prisonReferralRequired := f.prisonFoundEffectiveRulingErroneous })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 56) "2"
         "人民法院作出减刑、假释裁定前，监狱发现减刑、假释建议有错误的，应当提出书面撤回申请，经人民法院准许的，撤回减刑、假释建议，并及时通报人民检察院。")
         "第56条第2款规定裁定前撤回建议并通报检察院。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 56) "3"
         "人民法院发现已经生效的减刑、假释裁定确有错误的，应当重新审理并作出裁定。")
         "第56条第3款规定法院自纠重审。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 56) "4"
         "人民检察院认为人民法院减刑、假释裁定不当的，应当依照《中华人民共和国刑事诉讼法》规定的期间向人民法院提出书面纠正意见。对于人民检察院提出书面纠正意见的案件，人民法院应当重新审理并作出裁定。")
         "第56条第4款规定检察院书面纠正意见触发法院重审。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 56) "5"
         "监狱在刑罚执行中，认为已经生效的减刑、假释裁定有错误的，应当转请人民检察院或者人民法院处理。")
         "第56条第5款规定监狱转请检法处理。"])

theorem art56_correction_iff (f : Art56CorrectionFacts) :
    ((art56CorrectionModel.expected f).commutationOrParoleProhibited = .established ↔
      f.meetsStatutoryConditions = .negated) ∧
    ((art56CorrectionModel.expected f).commutationOrParoleProhibited = .negated ↔
      f.meetsStatutoryConditions = .established) ∧
    ((art56CorrectionModel.expected f).withdrawalCompliant = .established ↔
      f.beforeCourtRuling = .established ∧
      f.prisonFoundProposalError = .established ∧
      f.writtenWithdrawalPermittedByCourt = .established ∧
      f.notifiedProcuratorateTimely = .established) ∧
    ((art56CorrectionModel.expected f).withdrawalCompliant = .negated ↔
      f.beforeCourtRuling = .negated ∨
      f.prisonFoundProposalError = .negated ∨
      f.writtenWithdrawalPermittedByCourt = .negated ∨
      f.notifiedProcuratorateTimely = .negated) ∧
    ((art56CorrectionModel.expected f).courtRetrialRequired = .established ↔
      f.courtFoundEffectiveRulingErroneous = .established ∨
      f.procuratorateIssuedWrittenCorrection = .established) ∧
    ((art56CorrectionModel.expected f).courtRetrialRequired = .negated ↔
      f.courtFoundEffectiveRulingErroneous = .negated ∧
      f.procuratorateIssuedWrittenCorrection = .negated) ∧
    ((art56CorrectionModel.expected f).prisonReferralRequired = .established ↔
      f.prisonFoundEffectiveRulingErroneous = .established) ∧
    ((art56CorrectionModel.expected f).prisonReferralRequired = .negated ↔
      f.prisonFoundEffectiveRulingErroneous = .negated) := by
  rcases f with ⟨c, b, e, w, n, cf, pc, pf⟩
  simp [art56CorrectionModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff,
    not_established_iff, not_negated_iff]

/-! ## 第57条：三机关依法及时公正办理减刑假释案件原则 -/

/-- 第57条核查输入。 -/
@[legal_model] structure Art57TimelyImpartialFacts where
  isPrisonCourtOrProcuratorate : FactStatus
  handledLawfully : FactStatus
  handledTimely : FactStatus
  handledImpartially : FactStatus
  deriving DecidableEq, Repr

/-- 第57条：监狱、人民法院、人民检察院应当依法、及时、公正办理罪犯减刑、假释案件。 -/
@[legal_model] def art57TimelyImpartialModel : LegalModel (Art57TimelyImpartialFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 57) "1"
    "监狱、人民法院、人民检察院应当依法及时公正办理罪犯减刑、假释案件，充分发挥减刑、假释在刑罚执行中的作用。").literalModel
    "监狱、法院、检察院办理减刑假释案件须同时满足依法、及时、公正三项基本要求。"
    "统领性办案标准，具体期限和管辖见第49–56条。"
    (fun f => FactStatus.all
      [f.isPrisonCourtOrProcuratorate, f.handledLawfully, f.handledTimely, f.handledImpartially])

theorem art57_timely_impartial_iff (f : Art57TimelyImpartialFacts) :
    (art57TimelyImpartialModel.expected f = .established ↔
      f.isPrisonCourtOrProcuratorate = .established ∧
      f.handledLawfully = .established ∧
      f.handledTimely = .established ∧
      f.handledImpartially = .established) ∧
    (art57TimelyImpartialModel.expected f = .negated ↔
      f.isPrisonCourtOrProcuratorate = .negated ∨
      f.handledLawfully = .negated ∨
      f.handledTimely = .negated ∨
      f.handledImpartially = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art57TimelyImpartialModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, and_negated_iff]

end CnLaw.Semantics.Administrative.PrisonLaw.CommutationAndParole
