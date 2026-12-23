import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第一编第六章（前段）：强制措施（第 66、70、72、76–78、80–90 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第一编第六章强制措施中未覆盖且无在途开放 PR 冲突的 17 条（第 66、70、72、76、77、78、80–90 条；
严格排除主分支已覆盖的第 79、91 条以及在途取保候审/监视居住专题的第 67–69、71、73–75 条）
进行纯内核三态建模与全称双向性质证明。

## 阅读导航
- 第 66、70、72 条：三类非羁押强制措施、保证人两项法定义务及违约罚款/刑责分层、保证金综合考量要素与专户存管。
- 第 76–78 条：指定居所监视居住精确刑期折抵（管制 1:1、拘役/有期徒刑 2:1）、被监视居住人六项法定义务及情节严重转捕/先拘、电子监控与侦查期通信监控限定。
- 第 80–84 条：逮捕批准/决定/执行三权分离、逮捕一般五项社会危险性/径行逮捕双路径/违规转捕规则、公安七项先行拘留情形、异地拘捕通知配合义务、公民四项立即扭送权。
- 第 85–90 条：出示拘留证、24 小时送押、24 小时通知家属及“无法通知或危害国安/恐暴有碍侦查”严格例外、24 小时内讯问及立即释放、提请批捕文书与卷证移送、检察批捕三项应当讯问情形及辩护律师要求必听取、检察长与检委会决定权分工、批捕立即执行与不批捕说明理由。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.CoerciveMeasuresPartA

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第六十六条、第七十条与第七十二条：三类强制措施、保证人义务与保证金 -/

/-- 第六十六条明列的三类强制措施。 -/
@[legal_model, legal_non_action] inductive Art66CoerciveMeasure where
  | compulsorySummons
  | bailPendingTrial
  | residentialSurveillance
  deriving DecidableEq, Repr

/-- 第六十六条：拘传、取保候审、监视居住三类强制措施明列模型。 -/
@[legal_model] def art66CoerciveMeasuresModel : LegalModel (List Art66CoerciveMeasure) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 66) "1"
      "人民法院、人民检察院和公安机关根据案件情况，对犯罪嫌疑人、被告人可以拘传、取保候审或者监视居住。")
    "明确列举公检法可根据案件情况对犯罪嫌疑人、被告人适用的三类非羁押强制措施。"
    "各项措施具体适用门槛依本章对应条款另行核验。"
    [.compulsorySummons, .bailPendingTrial, .residentialSurveillance]

/-- 第六十六条三类强制措施词项映射。 -/
@[legal_model] def art66CoerciveMeasuresMapping :
    LegalModel.EnumerationMapping art66CoerciveMeasuresModel :=
  art66CoerciveMeasuresModel.mapAtoms
    [("拘传", .compulsorySummons),
     ("取保候审", .bailPendingTrial),
     ("监视居住", .residentialSurveillance)]

/-- 第六十六条：公检法对犯罪嫌疑人、被告人采取拘传、取保候审或监视居住的主体与对象前提。 -/
@[legal_model] def art66MeasureEligibilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 66) "1"
      "人民法院、人民检察院和公安机关根据案件情况，对犯罪嫌疑人、被告人可以拘传、取保候审或者监视居住。")
    "须同时具备公检法决定主体、对象为犯罪嫌疑人或被告人、且结合案件情况必要三项前提。"
    "不替代具体措施的法定特别条件。"
    (fun isJudicialOrPoliceOrgan isSuspectOrDefendant warrantedByCase =>
      isJudicialOrPoliceOrgan.and (isSuspectOrDefendant.and warrantedByCase))
    (externalFacts := ["是否人民法院/人民检察院/公安机关、对象是否犯罪嫌疑人或被告人、是否根据案件情况具备采取必要。"])

/-- 第六十六条：采取三类强制措施基础前提全称充要条件。 -/
theorem art66_measure_eligibility_iff (org subj warranted : FactStatus) :
    (art66MeasureEligibilityModel.expected org subj warranted = .established ↔
      org = .established ∧ subj = .established ∧ warranted = .established) ∧
    (art66MeasureEligibilityModel.expected org subj warranted = .negated ↔
      org = .negated ∨ subj = .negated ∨ warranted = .negated) := by
  simp [art66MeasureEligibilityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第七十条第一款明列的保证人两项法定义务。 -/
@[legal_model, legal_non_action] inductive Art70GuarantorDuty where
  | superviseComplianceWithArt71
  | promptlyReportViolations
  deriving DecidableEq, Repr

/-- 第七十条第一款：保证人两项义务明列模型。 -/
@[legal_model] def art70GuarantorDutiesModel : LegalModel (List Art70GuarantorDuty) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 70) "1" "保证人应当履行以下义务：")
    "明确列明保证人监督遵守第七十一条规定以及发现可能或已经违反时及时报告执行机关两项义务。"
    "两项义务均以对应项原文支撑。"
    [.superviseComplianceWithArt71, .promptlyReportViolations]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 70) "1.1" "（一）监督被保证人遵守本法第七十一条的规定；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 70) "1.2" "（二）发现被保证人可能发生或者已经发生违反本法第七十一条规定的行为的，应当及时向执行机关报告。") "第二项"])

/-- 第七十条第一款保证人义务词项映射。 -/
@[legal_model] def art70GuarantorDutiesMapping :
    LegalModel.EnumerationMapping art70GuarantorDutiesModel :=
  art70GuarantorDutiesModel.mapAtoms
    [("监督被保证人遵守本法第七十一条的规定", .superviseComplianceWithArt71),
     ("发现被保证人可能发生或者已经发生违反本法第七十一条规定的行为的，应当及时向执行机关报告",
      .promptlyReportViolations)]

/-- 第七十条第一、二款：保证人失职追责。返回（应对保证人处以罚款，应依法追究保证人刑事责任）。 -/
@[legal_model] def art70GuarantorLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 70) "2"
      "被保证人有违反本法第七十一条规定的行为，保证人未履行保证义务的，对保证人处以罚款，构成犯罪的，依法追究刑事责任。")
    "被保证人违反第七十一条且保证人未履行保证义务二者同时成立时，对保证人处以罚款；若进一步构成犯罪的，依法追究刑事责任。"
    "罚款与刑责分别输出，防止仅因被保证人违约而对已尽责保证人施加处罚。"
    (fun baileeViolatedArt71 guarantorBreachedDuty constitutesCrime =>
      let fineDue := baileeViolatedArt71.and guarantorBreachedDuty
      (fineDue, fineDue.and constitutesCrime))
    (externalFacts := ["被保证人是否违反第七十一条规定、保证人是否未履行保证义务、是否构成犯罪。"])

/-- 第七十条：保证人罚款与刑事追责双输出全称充要条件。 -/
theorem art70_guarantor_liability_iff (viol breach crime : FactStatus) :
    ((art70GuarantorLiabilityModel.expected viol breach crime).1 = .established ↔
      viol = .established ∧ breach = .established) ∧
    ((art70GuarantorLiabilityModel.expected viol breach crime).1 = .negated ↔
      viol = .negated ∨ breach = .negated) ∧
    ((art70GuarantorLiabilityModel.expected viol breach crime).2 = .established ↔
      viol = .established ∧ breach = .established ∧ crime = .established) ∧
    ((art70GuarantorLiabilityModel.expected viol breach crime).2 = .negated ↔
      viol = .negated ∨ breach = .negated ∨ crime = .negated) := by
  simp [art70GuarantorLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第七十二条第一、二款：保证金数额综合确定与专门账户存管。返回（数额确定合规，存管程序合规）。 -/
@[legal_model] def art72BailDepositModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 72) "1"
      "取保候审的决定机关应当综合考虑保证诉讼活动正常进行的需要，被取保候审人的社会危险性，案件的性质、情节，可能判处刑罚的轻重，被取保候审人的经济状况等情况，确定保证金的数额。")
    "决定机关须综合考量诉讼需要、社会危险性、案件性质情节、可能刑罚轻重及经济状况确定保证金数额；提供人须存入执行机关指定银行的专门账户。"
    "两项输出分别核验数额综合裁量要件与指定银行专户存管要件。"
    (fun decidedByDecidingOrgan weighedAllStatutoryFactors depositedInDesignatedBankAccount
         isDedicatedAccount =>
      (decidedByDecidingOrgan.and weighedAllStatutoryFactors,
       depositedInDesignatedBankAccount.and isDedicatedAccount))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 72) "2" "提供保证金的人应当将保证金存入执行机关指定银行的专门账户。")
        "第七十二条第二款：保证金存入执行机关指定银行专门账户。"])
    (externalFacts := ["是否由取保候审决定机关确定、是否综合考量法定五类因素、是否存入执行机关指定银行、是否存入专门账户。"])

/-- 第七十二条：保证金确定与专户存管双输出全称充要条件。 -/
theorem art72_bail_deposit_iff (organ factors bank dedicated : FactStatus) :
    ((art72BailDepositModel.expected organ factors bank dedicated).1 = .established ↔
      organ = .established ∧ factors = .established) ∧
    ((art72BailDepositModel.expected organ factors bank dedicated).1 = .negated ↔
      organ = .negated ∨ factors = .negated) ∧
    ((art72BailDepositModel.expected organ factors bank dedicated).2 = .established ↔
      bank = .established ∧ dedicated = .established) ∧
    ((art72BailDepositModel.expected organ factors bank dedicated).2 = .negated ↔
      bank = .negated ∨ dedicated = .negated) := by
  simp [art72BailDepositModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第七十六条至第七十八条：指定居所监视居住折抵刑期、被监视居住人义务与监控 -/

/-- 第七十六条明列的三类可折抵刑种。 -/
@[legal_model, legal_non_action] inductive Art76SentenceKind where
  | publicSurveillance
  | criminalDetention
  | fixedTermImprisonment
  deriving DecidableEq, Repr

/-- 第七十六条：三类折抵刑种明列模型。 -/
@[legal_model] def art76SentenceKindsModel : LegalModel (List Art76SentenceKind) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 76) "1"
      "指定居所监视居住的期限应当折抵刑期。被判处管制的，监视居住一日折抵刑期一日；被判处拘役、有期徒刑的，监视居住二日折抵刑期一日。")
    "明列适用指定居所监视居住折抵规则的管制、拘役、有期徒刑三类主刑。"
    "普通住处监视居住不适用本条折抵规则。"
    [.publicSurveillance, .criminalDetention, .fixedTermImprisonment]

/-- 第七十六条三类刑种词项映射。 -/
@[legal_model] def art76SentenceKindsMapping :
    LegalModel.EnumerationMapping art76SentenceKindsModel :=
  art76SentenceKindsModel.mapAtoms
    [("管制", .publicSurveillance),
     ("拘役", .criminalDetention),
     ("有期徒刑", .fixedTermImprisonment)]

/-- 第七十六条：指定居所监视居住精确折抵刑期日数计算。非指定居所返回 `some 0`，未知日数返回 `none`。 -/
@[legal_model] def art76SurveillanceCreditModel :
    LegalModel (Bool → Art76SentenceKind → Option Nat → Option Nat) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 76) "1"
      "指定居所监视居住的期限应当折抵刑期。被判处管制的，监视居住一日折抵刑期一日；被判处拘役、有期徒刑的，监视居住二日折抵刑期一日。")
    "仅指定居所监视居住折抵刑期：管制按一日折抵一日（`d`），拘役、有期徒刑按二日折抵一日（`d / 2`）；非指定居所监视居住折抵 0 日；时长未知保持 `none`。"
    "以精确自然数除法建模 2:1 折抵，余 1 日不自动进位。"
    (fun isDesignatedResidence kind days =>
      if !isDesignatedResidence then some 0
      else match days with
        | none => none
        | some d =>
          match kind with
          | .publicSurveillance => some d
          | .criminalDetention | .fixedTermImprisonment => some (d / 2))
    (externalFacts := ["是否属指定居所监视居住、所判处主刑类别、指定居所监视居住实际日数（未知传 none）。"])

/-- 第七十六条：指定居所监视居住刑期折抵全称精确公式。 -/
theorem art76_surveillance_credit_spec (desig : Bool) (kind : Art76SentenceKind)
    (days : Option Nat) :
    (desig = false → art76SurveillanceCreditModel.expected desig kind days = some 0) ∧
    (desig = true → days = none → art76SurveillanceCreditModel.expected desig kind days = none) ∧
    (∀ d, desig = true → days = some d → kind = .publicSurveillance →
      art76SurveillanceCreditModel.expected desig kind days = some d) ∧
    (∀ d, desig = true → days = some d →
      (kind = .criminalDetention ∨ kind = .fixedTermImprisonment) →
      art76SurveillanceCreditModel.expected desig kind days = some (d / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [art76SurveillanceCreditModel, LegalModel.literal, h]
  · intro h1 h2; simp [art76SurveillanceCreditModel, LegalModel.literal, h1, h2]
  · intro d h1 h2 h3; simp [art76SurveillanceCreditModel, LegalModel.literal, h1, h2, h3]
  · intro d h1 h2 h3
    rcases h3 with rfl | rfl <;>
      simp [art76SurveillanceCreditModel, LegalModel.literal, h1, h2]

/-- 第七十七条第一款明列的被监视居住人六项义务。 -/
@[legal_model, legal_non_action] inductive Art77SurveillanceDuty where
  | noLeaveWithoutApproval
  | noMeetOrCommunicateWithoutApproval
  | appearPromptlyOnSummons
  | noInterfereWithWitnesses
  | noDestroyForgeOrCollude
  | surrenderTravelIdDriverDocs
  deriving DecidableEq, Repr

/-- 第七十七条第一款：被监视居住人六项义务明列模型。 -/
@[legal_model] def art77SurveillanceDutiesModel : LegalModel (List Art77SurveillanceDuty) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "1" "被监视居住的犯罪嫌疑人、被告人应当遵守以下规定：")
    "完整列明被监视居住人须遵守的六项法定行为义务。"
    "六项义务均以对应子项原文支撑。"
    [.noLeaveWithoutApproval, .noMeetOrCommunicateWithoutApproval, .appearPromptlyOnSummons,
     .noInterfereWithWitnesses, .noDestroyForgeOrCollude, .surrenderTravelIdDriverDocs]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "1.1" "（一）未经执行机关批准不得离开执行监视居住的处所；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "1.2" "（二）未经执行机关批准不得会见他人或者通信；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "1.3" "（三）在传讯的时候及时到案；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "1.4" "（四）不得以任何形式干扰证人作证；") "第四项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "1.5" "（五）不得毁灭、伪造证据或者串供；") "第五项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "1.6" "（六）将护照等出入境证件、身份证件、驾驶证件交执行机关保存。") "第六项"])

/-- 第七十七条第一款六项义务词项映射。 -/
@[legal_model] def art77SurveillanceDutiesMapping :
    LegalModel.EnumerationMapping art77SurveillanceDutiesModel :=
  art77SurveillanceDutiesModel.mapAtoms
    [("未经执行机关批准不得离开执行监视居住的处所", .noLeaveWithoutApproval),
     ("未经执行机关批准不得会见他人或者通信", .noMeetOrCommunicateWithoutApproval),
     ("在传讯的时候及时到案", .appearPromptlyOnSummons),
     ("不得以任何形式干扰证人作证", .noInterfereWithWitnesses),
     ("不得毁灭、伪造证据或者串供", .noDestroyForgeOrCollude),
     ("将护照等出入境证件、身份证件、驾驶证件交执行机关保存", .surrenderTravelIdDriverDocs)]

/-- 第七十七条第一、二款：违反监视居住规定转捕及先行拘留。返回（可以予以逮捕，可以先行拘留）。 -/
@[legal_model] def art77SurveillanceBreachModel :
    LegalModel ((Art77SurveillanceDuty → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 77) "2"
      "被监视居住的犯罪嫌疑人、被告人违反前款规定，情节严重的，可以予以逮捕；需要予以逮捕的，可以对犯罪嫌疑人、被告人先行拘留。")
    "违反第一款六项义务之一且情节严重的，可以予以逮捕；在需要予以逮捕的前提下，可以对犯罪嫌疑人、被告人先行拘留。"
    "两项输出区分转捕资格与先行拘留资格，防止未达情节严重即直接转捕。"
    (fun dutyViolated seriousCircumstances arrestNeeded =>
      let anyViol := anyOf (art77SurveillanceDutiesModel.expected.map dutyViolated)
      let mayArrest := anyViol.and seriousCircumstances
      (mayArrest, mayArrest.and arrestNeeded))
    (externalFacts := ["六项法定义务各自是否被违反、是否情节严重、是否需要予以逮捕。"])

/-- 第七十七条：违反监视居住转捕与先行拘留双输出全称充要条件。 -/
theorem art77_surveillance_breach_iff (v : Art77SurveillanceDuty → FactStatus)
    (serious needArrest : FactStatus) :
    ((art77SurveillanceBreachModel.expected v serious needArrest).1 = .established ↔
      (v .noLeaveWithoutApproval = .established ∨
       v .noMeetOrCommunicateWithoutApproval = .established ∨
       v .appearPromptlyOnSummons = .established ∨
       v .noInterfereWithWitnesses = .established ∨
       v .noDestroyForgeOrCollude = .established ∨
       v .surrenderTravelIdDriverDocs = .established) ∧
      serious = .established) ∧
    ((art77SurveillanceBreachModel.expected v serious needArrest).1 = .negated ↔
      (v .noLeaveWithoutApproval = .negated ∧
       v .noMeetOrCommunicateWithoutApproval = .negated ∧
       v .appearPromptlyOnSummons = .negated ∧
       v .noInterfereWithWitnesses = .negated ∧
       v .noDestroyForgeOrCollude = .negated ∧
       v .surrenderTravelIdDriverDocs = .negated) ∨
      serious = .negated) ∧
    ((art77SurveillanceBreachModel.expected v serious needArrest).2 = .established ↔
      ((v .noLeaveWithoutApproval = .established ∨
        v .noMeetOrCommunicateWithoutApproval = .established ∨
        v .appearPromptlyOnSummons = .established ∨
        v .noInterfereWithWitnesses = .established ∨
        v .noDestroyForgeOrCollude = .established ∨
        v .surrenderTravelIdDriverDocs = .established) ∧
       serious = .established) ∧
      needArrest = .established) ∧
    ((art77SurveillanceBreachModel.expected v serious needArrest).2 = .negated ↔
      ((v .noLeaveWithoutApproval = .negated ∧
        v .noMeetOrCommunicateWithoutApproval = .negated ∧
        v .appearPromptlyOnSummons = .negated ∧
        v .noInterfereWithWitnesses = .negated ∧
        v .noDestroyForgeOrCollude = .negated ∧
        v .surrenderTravelIdDriverDocs = .negated) ∨
       serious = .negated) ∨
      needArrest = .negated) := by
  simp [art77SurveillanceBreachModel, art77SurveillanceDutiesModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第七十八条：监视居住监督方法及侦查期间通信监控限定。返回（可采取电子监控/不定期检查，可对通信进行监控）。 -/
@[legal_model] def art78SurveillanceMonitoringModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 78) "1"
      "执行机关对被监视居住的犯罪嫌疑人、被告人，可以采取电子监控、不定期检查等监视方法对其遵守监视居住规定的情况进行监督；在侦查期间，可以对被监视居住的犯罪嫌疑人的通信进行监控。")
    "执行机关对被监视居住人可采取电子监控、不定期检查等监督方法；而通信监控明确限定在侦查期间且对象为被监视居住的犯罪嫌疑人。"
    "两项输出凸显通信监控在审查起诉与审判阶段不享有本条直接授权。"
    (fun isExecutingOrgan isUnderSurveillance inInvestigationStage =>
      let base := isExecutingOrgan.and isUnderSurveillance
      (base, base.and inInvestigationStage))
    (externalFacts := ["是否执行机关、对象是否被监视居住、是否处于侦查期间。"])

/-- 第七十八条：一般监视监督与侦查期通信监控双输出全称充要条件。 -/
theorem art78_surveillance_monitoring_iff (exec surv inv : FactStatus) :
    ((art78SurveillanceMonitoringModel.expected exec surv inv).1 = .established ↔
      exec = .established ∧ surv = .established) ∧
    ((art78SurveillanceMonitoringModel.expected exec surv inv).1 = .negated ↔
      exec = .negated ∨ surv = .negated) ∧
    ((art78SurveillanceMonitoringModel.expected exec surv inv).2 = .established ↔
      exec = .established ∧ surv = .established ∧ inv = .established) ∧
    ((art78SurveillanceMonitoringModel.expected exec surv inv).2 = .negated ↔
      exec = .negated ∨ surv = .negated ∨ inv = .negated) := by
  simp [art78SurveillanceMonitoringModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-! ## 第八十条至第八十四条：逮捕权分工、逮捕条件、拘留情形、异地执行与公民扭送 -/

/-- 第八十条：逮捕必须经检察院批准或法院决定，并由公安机关执行。 -/
@[legal_model] def art80ArrestAuthorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 80) "1"
      "逮捕犯罪嫌疑人、被告人，必须经过人民检察院批准或者人民法院决定，由公安机关执行。")
    "合法逮捕须同时具备人民检察院批准或人民法院决定任一前置授权，以及由公安机关执行。"
    "检察院批准与法院决定呈析取关系，与公安机关执行呈合取关系。"
    (fun procuratorateApproved courtDecided executedByPolice =>
      (procuratorateApproved.or courtDecided).and executedByPolice)
    (externalFacts := ["是否经人民检察院批准、是否经人民法院决定、是否由公安机关执行。"])

/-- 第八十条：逮捕批准决定与执行权限全称充要条件。 -/
theorem art80_arrest_authority_iff (proc court police : FactStatus) :
    (art80ArrestAuthorityModel.expected proc court police = .established ↔
      (proc = .established ∨ court = .established) ∧ police = .established) ∧
    (art80ArrestAuthorityModel.expected proc court police = .negated ↔
      (proc = .negated ∧ court = .negated) ∨ police = .negated) := by
  simp [art80ArrestAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第八十一条第一款明列的五项社会危险性情形。 -/
@[legal_model, legal_non_action] inductive Art81SocialDanger where
  | mayCommitNewCrime
  | realDangerToSecurityOrOrder
  | mayTamperEvidenceOrCollude
  | mayRetaliateVictimOrReporter
  | attemptsSuicideOrFlight
  deriving DecidableEq, Repr

/-- 第八十一条第一款：五项社会危险性情形明列模型。 -/
@[legal_model] def art81SocialDangersModel : LegalModel (List Art81SocialDanger) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "1"
      "对有证据证明有犯罪事实，可能判处徒刑以上刑罚的犯罪嫌疑人、被告人，采取取保候审尚不足以防止发生下列社会危险性的，应当予以逮捕：")
    "完整列明逮捕一般条件中五项社会危险性情形。"
    "五项情形均以对应项原文支撑。"
    [.mayCommitNewCrime, .realDangerToSecurityOrOrder, .mayTamperEvidenceOrCollude,
     .mayRetaliateVictimOrReporter, .attemptsSuicideOrFlight]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "1.1" "（一）可能实施新的犯罪的；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "1.2" "（二）有危害国家安全、公共安全或者社会秩序的现实危险的；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "1.3" "（三）可能毁灭、伪造证据，干扰证人作证或者串供的；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "1.4" "（四）可能对被害人、举报人、控告人实施打击报复的；") "第四项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "1.5" "（五）企图自杀或者逃跑的。") "第五项"])

/-- 第八十一条第一款五项社会危险性词项映射。 -/
@[legal_model] def art81SocialDangersMapping :
    LegalModel.EnumerationMapping art81SocialDangersModel :=
  art81SocialDangersModel.mapAtoms
    [("可能实施新的犯罪的", .mayCommitNewCrime),
     ("有危害国家安全、公共安全或者社会秩序的现实危险的", .realDangerToSecurityOrOrder),
     ("可能毁灭、伪造证据，干扰证人作证或者串供的", .mayTamperEvidenceOrCollude),
     ("可能对被害人、举报人、控告人实施打击报复的", .mayRetaliateVictimOrReporter),
     ("企图自杀或者逃跑的", .attemptsSuicideOrFlight)]

/-- 第八十一条：逮捕三类路径（一般逮捕、径行逮捕、违规转捕）输入。 -/
@[legal_model] structure Art81ArrestFacts where
  evidenceOfCrimeFact : FactStatus
  possibleImprisonmentOrAbove : FactStatus
  bailInsufficient : FactStatus
  dangerStatus : Art81SocialDanger → FactStatus
  possibleTenYearsOrAbove : FactStatus
  priorIntentionalCrimeOrUnknownIdentity : FactStatus
  violatedBailOrSurveillanceSeriously : FactStatus

/-- 第八十一条第一至四款：返回（一般条件应当逮捕，径行条件应当逮捕，违反取保/监视居住情节严重可以逮捕）。 -/
@[legal_model] def art81ArrestConditionsModel :
    LegalModel (Art81ArrestFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "1"
      "对有证据证明有犯罪事实，可能判处徒刑以上刑罚的犯罪嫌疑人、被告人，采取取保候审尚不足以防止发生下列社会危险性的，应当予以逮捕：")
    "第一款确立一般应当逮捕条件（犯罪事实证据、徒刑以上可能、取保不足以防险、五项社会危险性之一）；第三款确立两类径行应当逮捕条件；第四款确立违反取保候审或监视居住情节严重的可以逮捕条件。"
    "第二款规定评估社会危险性时须考量案件性质情节与认罪认罚等情况，三路结论严格分立输出。"
    (fun f =>
      let generalMandatory :=
        f.evidenceOfCrimeFact.and
          (f.possibleImprisonmentOrAbove.and
            (f.bailInsufficient.and (anyOf (art81SocialDangersModel.expected.map f.dangerStatus))))
      let strictMandatory :=
        f.evidenceOfCrimeFact.and
          (f.possibleTenYearsOrAbove.or
            (f.possibleImprisonmentOrAbove.and f.priorIntentionalCrimeOrUnknownIdentity))
      (generalMandatory, strictMandatory, f.violatedBailOrSurveillanceSeriously))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "2"
          "批准或者决定逮捕，应当将犯罪嫌疑人、被告人涉嫌犯罪的性质、情节，认罪认罚等情况，作为是否可能发生社会危险性的考虑因素。")
        "第八十一条第二款：社会危险性评估考量因素。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "3"
          "对有证据证明有犯罪事实，可能判处十年有期徒刑以上刑罚的，或者有证据证明有犯罪事实，可能判处徒刑以上刑罚，曾经故意犯罪或者身份不明的，应当予以逮捕。")
        "第八十一条第三款：径行应当逮捕双路径。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 81) "4"
          "被取保候审、监视居住的犯罪嫌疑人、被告人违反取保候审、监视居住规定，情节严重的，可以予以逮捕。")
        "第八十一条第四款：违反取保候审、监视居住情节严重可以逮捕。"])
    (externalFacts := ["有证据证明有犯罪事实、可能判处徒刑以上或十年以上刑罚、取保是否不足以防止危险、五项社会危险性、曾经故意犯罪或身份不明、违反取保/监视居住且情节严重。"])

/-- 第八十一条：一般逮捕、径行逮捕与违规转捕三输出全称充要条件。 -/
theorem art81_arrest_conditions_iff (f : Art81ArrestFacts) :
    ((art81ArrestConditionsModel.expected f).1 = .established ↔
      f.evidenceOfCrimeFact = .established ∧
      f.possibleImprisonmentOrAbove = .established ∧
      f.bailInsufficient = .established ∧
      (f.dangerStatus .mayCommitNewCrime = .established ∨
       f.dangerStatus .realDangerToSecurityOrOrder = .established ∨
       f.dangerStatus .mayTamperEvidenceOrCollude = .established ∨
       f.dangerStatus .mayRetaliateVictimOrReporter = .established ∨
       f.dangerStatus .attemptsSuicideOrFlight = .established)) ∧
    ((art81ArrestConditionsModel.expected f).1 = .negated ↔
      f.evidenceOfCrimeFact = .negated ∨
      f.possibleImprisonmentOrAbove = .negated ∨
      f.bailInsufficient = .negated ∨
      (f.dangerStatus .mayCommitNewCrime = .negated ∧
       f.dangerStatus .realDangerToSecurityOrOrder = .negated ∧
       f.dangerStatus .mayTamperEvidenceOrCollude = .negated ∧
       f.dangerStatus .mayRetaliateVictimOrReporter = .negated ∧
       f.dangerStatus .attemptsSuicideOrFlight = .negated)) ∧
    ((art81ArrestConditionsModel.expected f).2.1 = .established ↔
      f.evidenceOfCrimeFact = .established ∧
      (f.possibleTenYearsOrAbove = .established ∨
       (f.possibleImprisonmentOrAbove = .established ∧
        f.priorIntentionalCrimeOrUnknownIdentity = .established))) ∧
    ((art81ArrestConditionsModel.expected f).2.1 = .negated ↔
      f.evidenceOfCrimeFact = .negated ∨
      (f.possibleTenYearsOrAbove = .negated ∧
       (f.possibleImprisonmentOrAbove = .negated ∨
        f.priorIntentionalCrimeOrUnknownIdentity = .negated))) ∧
    ((art81ArrestConditionsModel.expected f).2.2 = .established ↔
      f.violatedBailOrSurveillanceSeriously = .established) ∧
    ((art81ArrestConditionsModel.expected f).2.2 = .negated ↔
      f.violatedBailOrSurveillanceSeriously = .negated) := by
  simp [art81ArrestConditionsModel, art81SocialDangersModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第八十二条明列的公安机关先行拘留七项法定情形。 -/
@[legal_model, legal_non_action] inductive Art82DetentionGround where
  | preparingCommittingOrCaughtImmediately
  | identifiedByVictimOrEyewitness
  | evidenceFoundOnBodyOrResidence
  | attemptsSuicideFlightOrAtLarge
  | mayTamperEvidenceOrCollude
  | falseNameAddressOrUnknownIdentity
  | majorSuspectItinerantRepeatedOrJoint
  deriving DecidableEq, Repr

/-- 第八十二条：七项先行拘留情形明列模型。 -/
@[legal_model] def art82DetentionGroundsModel : LegalModel (List Art82DetentionGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1" "公安机关对于现行犯或者重大嫌疑分子，如果有下列情形之一的，可以先行拘留：")
    "完整列明公安机关对现行犯或重大嫌疑分子可以先行拘留的七项情形。"
    "七项情形均以对应子项原文支撑。"
    [.preparingCommittingOrCaughtImmediately, .identifiedByVictimOrEyewitness,
     .evidenceFoundOnBodyOrResidence, .attemptsSuicideFlightOrAtLarge,
     .mayTamperEvidenceOrCollude, .falseNameAddressOrUnknownIdentity,
     .majorSuspectItinerantRepeatedOrJoint]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1.1" "（一）正在预备犯罪、实行犯罪或者在犯罪后即时被发觉的；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1.2" "（二）被害人或者在场亲眼看见的人指认他犯罪的；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1.3" "（三）在身边或者住处发现有犯罪证据的；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1.4" "（四）犯罪后企图自杀、逃跑或者在逃的；") "第四项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1.5" "（五）有毁灭、伪造证据或者串供可能的；") "第五项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1.6" "（六）不讲真实姓名、住址，身份不明的；") "第六项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1.7" "（七）有流窜作案、多次作案、结伙作案重大嫌疑的。") "第七项"])

/-- 第八十二条七项拘留情形词项映射。 -/
@[legal_model] def art82DetentionGroundsMapping :
    LegalModel.EnumerationMapping art82DetentionGroundsModel :=
  art82DetentionGroundsModel.mapAtoms
    [("正在预备犯罪、实行犯罪或者在犯罪后即时被发觉的", .preparingCommittingOrCaughtImmediately),
     ("被害人或者在场亲眼看见的人指认他犯罪的", .identifiedByVictimOrEyewitness),
     ("在身边或者住处发现有犯罪证据的", .evidenceFoundOnBodyOrResidence),
     ("犯罪后企图自杀、逃跑或者在逃的", .attemptsSuicideFlightOrAtLarge),
     ("有毁灭、伪造证据或者串供可能的", .mayTamperEvidenceOrCollude),
     ("不讲真实姓名、住址，身份不明的", .falseNameAddressOrUnknownIdentity),
     ("有流窜作案、多次作案、结伙作案重大嫌疑的", .majorSuspectItinerantRepeatedOrJoint)]

/-- 第八十二条：公安机关先行拘留合法条件判定。 -/
@[legal_model] def art82DetentionModel :
    LegalModel (FactStatus → FactStatus → (Art82DetentionGround → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 82) "1" "公安机关对于现行犯或者重大嫌疑分子，如果有下列情形之一的，可以先行拘留：")
    "公安机关须针对现行犯或者重大嫌疑分子，且存在七项法定情形之一，方可以先行拘留。"
    "现行犯/重大嫌疑分子身份与七项情形析取呈合取关系。"
    (fun isPolice isInFlagranteOrMajorSuspect groundStatus =>
      isPolice.and
        (isInFlagranteOrMajorSuspect.and
          (anyOf (art82DetentionGroundsModel.expected.map groundStatus))))
    (externalFacts := ["是否公安机关、对象是否现行犯或重大嫌疑分子、七项拘留情形各自状态。"])

/-- 第八十二条：先行拘留条件全称充要条件。 -/
theorem art82_detention_iff (police subj : FactStatus) (g : Art82DetentionGround → FactStatus) :
    (art82DetentionModel.expected police subj g = .established ↔
      police = .established ∧ subj = .established ∧
      (g .preparingCommittingOrCaughtImmediately = .established ∨
       g .identifiedByVictimOrEyewitness = .established ∨
       g .evidenceFoundOnBodyOrResidence = .established ∨
       g .attemptsSuicideFlightOrAtLarge = .established ∨
       g .mayTamperEvidenceOrCollude = .established ∨
       g .falseNameAddressOrUnknownIdentity = .established ∨
       g .majorSuspectItinerantRepeatedOrJoint = .established)) ∧
    (art82DetentionModel.expected police subj g = .negated ↔
      police = .negated ∨ subj = .negated ∨
      (g .preparingCommittingOrCaughtImmediately = .negated ∧
       g .identifiedByVictimOrEyewitness = .negated ∧
       g .evidenceFoundOnBodyOrResidence = .negated ∧
       g .attemptsSuicideFlightOrAtLarge = .negated ∧
       g .mayTamperEvidenceOrCollude = .negated ∧
       g .falseNameAddressOrUnknownIdentity = .negated ∧
       g .majorSuspectItinerantRepeatedOrJoint = .negated)) := by
  simp [art82DetentionModel, art82DetentionGroundsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第八十三条：异地执行拘留、逮捕时的通知与配合义务。返回（应当通知所在地公安机关，所在地公安机关应当配合）。 -/
@[legal_model] def art83OutOfJurisdictionExecutionModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 83) "1"
      "公安机关在异地执行拘留、逮捕的时候，应当通知被拘留、逮捕人所在地的公安机关，被拘留、逮捕人所在地的公安机关应当予以配合。")
    "公安机关在异地执行拘留或逮捕的，应当通知所在地公安机关；所在地公安机关接到通知后应当予以配合。"
    "两项输出区分异地通知义务与所在地配合义务。"
    (fun executingOutOfArea notifiedLocalPolice =>
      (executingOutOfArea, executingOutOfArea.and notifiedLocalPolice))
    (externalFacts := ["公安机关是否在异地执行拘留或逮捕、是否已通知被拘留/逮捕人所在地公安机关。"])

/-- 第八十三条：异地拘捕通知与配合双输出全称充要条件。 -/
theorem art83_out_of_jurisdiction_execution_iff (outArea notif : FactStatus) :
    ((art83OutOfJurisdictionExecutionModel.expected outArea notif).1 = .established ↔
      outArea = .established) ∧
    ((art83OutOfJurisdictionExecutionModel.expected outArea notif).1 = .negated ↔
      outArea = .negated) ∧
    ((art83OutOfJurisdictionExecutionModel.expected outArea notif).2 = .established ↔
      outArea = .established ∧ notif = .established) ∧
    ((art83OutOfJurisdictionExecutionModel.expected outArea notif).2 = .negated ↔
      outArea = .negated ∨ notif = .negated) := by
  simp [art83OutOfJurisdictionExecutionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第八十四条明列的任何公民可立即扭送的四项情形。 -/
@[legal_model, legal_non_action] inductive Art84CitizenDeliveryGround where
  | committingOrCaughtImmediately
  | wantedOnRecord
  | escapedFromPrison
  | beingPursued
  deriving DecidableEq, Repr

/-- 第八十四条：四项公民扭送情形明列模型。 -/
@[legal_model] def art84CitizenDeliveryGroundsModel : LegalModel (List Art84CitizenDeliveryGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 84) "1" "对于有下列情形的人，任何公民都可以立即扭送公安机关、人民检察院或者人民法院处理：")
    "完整列明任何公民可立即扭送至公检法的四项法定情形。"
    "四项情形均以对应项原文支撑。"
    [.committingOrCaughtImmediately, .wantedOnRecord, .escapedFromPrison, .beingPursued]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 84) "1.1" "（一）正在实行犯罪或者在犯罪后即时被发觉的；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 84) "1.2" "（二）通缉在案的；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 84) "1.3" "（三）越狱逃跑的；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 84) "1.4" "（四）正在被追捕的。") "第四项"])

/-- 第八十四条四项扭送情形词项映射。 -/
@[legal_model] def art84CitizenDeliveryGroundsMapping :
    LegalModel.EnumerationMapping art84CitizenDeliveryGroundsModel :=
  art84CitizenDeliveryGroundsModel.mapAtoms
    [("正在实行犯罪或者在犯罪后即时被发觉的", .committingOrCaughtImmediately),
     ("通缉在案的", .wantedOnRecord),
     ("越狱逃跑的", .escapedFromPrison),
     ("正在被追捕的", .beingPursued)]

/-- 第八十四条：任何公民立即扭送至公检法处理的法定权限。 -/
@[legal_model] def art84CitizenDeliveryModel :
    LegalModel ((Art84CitizenDeliveryGround → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 84) "1" "对于有下列情形的人，任何公民都可以立即扭送公安机关、人民检察院或者人民法院处理：")
    "四项法定情形满足任一项，任何公民即可立即扭送公安机关、人民检察院或人民法院处理。"
    "四项情形呈析取关系，任一成立即具扭送权限。"
    (fun groundStatus => anyOf (art84CitizenDeliveryGroundsModel.expected.map groundStatus))
    (externalFacts := ["四项法定扭送情形各自是否成立。"])

/-- 第八十四条：公民立即扭送权限全称充要条件。 -/
theorem art84_citizen_delivery_iff (g : Art84CitizenDeliveryGround → FactStatus) :
    (art84CitizenDeliveryModel.expected g = .established ↔
      g .committingOrCaughtImmediately = .established ∨
      g .wantedOnRecord = .established ∨
      g .escapedFromPrison = .established ∨
      g .beingPursued = .established) ∧
    (art84CitizenDeliveryModel.expected g = .negated ↔
      g .committingOrCaughtImmediately = .negated ∧
      g .wantedOnRecord = .negated ∧
      g .escapedFromPrison = .negated ∧
      g .beingPursued = .negated) := by
  simp [art84CitizenDeliveryModel, art84CitizenDeliveryGroundsModel, LegalModel.literal, anyOf,
    or_est_iff, or_neg_iff]

/-! ## 第八十五条至第九十条：拘留程序保障与审查批捕程序 -/

/-- 第八十五条：拘留出示拘留证、24 小时送押与 24 小时通知家属例外输入。 -/
@[legal_model] structure Art85DetentionNoticeFacts where
  showedDetentionWarrant : FactStatus
  deliveryToDetentionHouseHours : Option Nat
  unableToNotifyFamily : FactStatus
  suspectedNatSecOrTerrorism : FactStatus
  noticeMayHinderInvestigation : FactStatus
  noticeToFamilyHours : Option Nat
  hinderingDisappeared : FactStatus

/-- 第八十五条第一、二款：返回（出示拘留证且 24 小时内送看守所合限，24 小时内通知家属合限或落入法定例外，有碍侦查消失后应当立即通知家属）。 -/
@[legal_model] def art85DetentionProcedureModel :
    LegalModel (Art85DetentionNoticeFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 85) "1" "公安机关拘留人的时候，必须出示拘留证。")
    "第一款要求出示拘留证；第二款要求至迟 24 小时送看守所羁押，并原则上在 24 小时内通知家属，仅在无法通知或者涉嫌危害国家安全/恐怖活动犯罪且通知可能有碍侦查时除外；有碍侦查消失后应当立即通知。"
    "普通刑事案件不得以可能有碍侦查规避 24 小时通知家属义务。"
    (fun f =>
      let warrantAndDeliveryOk :=
        f.showedDetentionWarrant.and (withinLimit 24 f.deliveryToDetentionHouseHours)
      let noticeException :=
        f.unableToNotifyFamily.or
          (f.suspectedNatSecOrTerrorism.and f.noticeMayHinderInvestigation)
      let familyNoticeOk := (withinLimit 24 f.noticeToFamilyHours).or noticeException
      let immediatePostHinderDuty :=
        f.suspectedNatSecOrTerrorism.and f.hinderingDisappeared
      (warrantAndDeliveryOk, familyNoticeOk, immediatePostHinderDuty))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 85) "2"
          "拘留后，应当立即将被拘留人送看守所羁押，至迟不得超过二十四小时。除无法通知或者涉嫌危害国家安全犯罪、恐怖活动犯罪通知可能有碍侦查的情形以外，应当在拘留后二十四小时以内，通知被拘留人的家属。有碍侦查的情形消失以后，应当立即通知被拘留人的家属。")
        "第八十五条第二款：24 小时送押、24 小时通知家属及严格例外。"])
    (externalFacts := ["是否出示拘留证、送看守所小时数、是否无法通知家属、是否涉嫌危害国安/恐暴犯罪、通知是否有碍侦查、通知家属小时数、有碍侦查情形是否已消失。"])

/-- 第八十五条：拘留证与 24 小时送押、通知家属及例外、有碍消失即通知三输出全称充要条件。 -/
theorem art85_detention_procedure_iff (f : Art85DetentionNoticeFacts) :
    ((art85DetentionProcedureModel.expected f).1 = .established ↔
      f.showedDetentionWarrant = .established ∧
      ∃ h, f.deliveryToDetentionHouseHours = some h ∧ h ≤ 24) ∧
    ((art85DetentionProcedureModel.expected f).1 = .negated ↔
      f.showedDetentionWarrant = .negated ∨
      ∃ h, f.deliveryToDetentionHouseHours = some h ∧ 24 < h) ∧
    ((art85DetentionProcedureModel.expected f).2.1 = .established ↔
      (∃ h, f.noticeToFamilyHours = some h ∧ h ≤ 24) ∨
      f.unableToNotifyFamily = .established ∨
      (f.suspectedNatSecOrTerrorism = .established ∧
       f.noticeMayHinderInvestigation = .established)) ∧
    ((art85DetentionProcedureModel.expected f).2.1 = .negated ↔
      (∃ h, f.noticeToFamilyHours = some h ∧ 24 < h) ∧
      f.unableToNotifyFamily = .negated ∧
      (f.suspectedNatSecOrTerrorism = .negated ∨
       f.noticeMayHinderInvestigation = .negated)) ∧
    ((art85DetentionProcedureModel.expected f).2.2 = .established ↔
      f.suspectedNatSecOrTerrorism = .established ∧ f.hinderingDisappeared = .established) ∧
    ((art85DetentionProcedureModel.expected f).2.2 = .negated ↔
      f.suspectedNatSecOrTerrorism = .negated ∨ f.hinderingDisappeared = .negated) := by
  simp [art85DetentionProcedureModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, withinLimit_est_iff, withinLimit_neg_iff]

/-- 第八十六条：拘留后 24 小时内讯问及不应拘留时立即释放。返回（24 小时内讯问合限，必须立即释放并发给释放证明）。 -/
@[legal_model] def art86PostDetentionInterrogationModel :
    LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 86) "1"
      "公安机关对被拘留的人，应当在拘留后的二十四小时以内进行讯问。在发现不应当拘留的时候，必须立即释放，发给释放证明。")
    "被拘留人须在拘留后 24 小时以内接受讯问；一经发现不应当拘留的，必须立即释放并发给释放证明。"
    "两项输出独立核验，发现不应拘留时不因尚在 24 小时内而延迟释放。"
    (fun interrogationHours foundUnwarranted =>
      (withinLimit 24 interrogationHours, foundUnwarranted))
    (externalFacts := ["拘留后至首次讯问计入小时数（未知传 none）、是否发现不应当拘留。"])

/-- 第八十六条：24 小时内讯问与立即释放双输出全称充要条件。 -/
theorem art86_post_detention_interrogation_iff (hrs : Option Nat) (unwar : FactStatus) :
    ((art86PostDetentionInterrogationModel.expected hrs unwar).1 = .established ↔
      ∃ h, hrs = some h ∧ h ≤ 24) ∧
    ((art86PostDetentionInterrogationModel.expected hrs unwar).1 = .negated ↔
      ∃ h, hrs = some h ∧ 24 < h) ∧
    ((art86PostDetentionInterrogationModel.expected hrs unwar).2 = .established ↔
      unwar = .established) ∧
    ((art86PostDetentionInterrogationModel.expected hrs unwar).2 = .negated ↔
      unwar = .negated) := by
  simp [art86PostDetentionInterrogationModel, LegalModel.literal,
    withinLimit_est_iff, withinLimit_neg_iff]

/-- 第八十七条：提请批准逮捕文书与材料移送及重大案件检察提前介入。返回（提请批捕程序齐备，检察院可派员参加重大案件讨论）。 -/
@[legal_model] def art87ArrestRequestTransferModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 87) "1"
      "公安机关要求逮捕犯罪嫌疑人的时候，应当写出提请批准逮捕书，连同案卷材料、证据，一并移送同级人民检察院审查批准。必要的时候，人民检察院可以派人参加公安机关对于重大案件的讨论。")
    "公安机关提请批捕须写出提请批准逮捕书、附齐案卷材料与证据并移送同级人民检察院；必要时检察院可派人参加公安机关重大案件讨论。"
    "第一输出要求文书、卷证与同级检察院三要件合取，第二输出刻画重大案件必要时的参与权。"
    (fun wroteRequest attachedFilesAndEvidence sentToSameLevelProc isMajorCase necessary =>
      (wroteRequest.and (attachedFilesAndEvidence.and sentToSameLevelProc),
       isMajorCase.and necessary))
    (externalFacts := ["是否写出提请批准逮捕书、是否连同案卷材料和证据一并移送、是否移送同级检察院、是否属重大案件、是否必要。"])

/-- 第八十七条：提请批捕移送齐备与重大案件讨论参与双输出全称充要条件。 -/
theorem art87_arrest_request_transfer_iff (req files proc major nec : FactStatus) :
    ((art87ArrestRequestTransferModel.expected req files proc major nec).1 = .established ↔
      req = .established ∧ files = .established ∧ proc = .established) ∧
    ((art87ArrestRequestTransferModel.expected req files proc major nec).1 = .negated ↔
      req = .negated ∨ files = .negated ∨ proc = .negated) ∧
    ((art87ArrestRequestTransferModel.expected req files proc major nec).2 = .established ↔
      major = .established ∧ nec = .established) ∧
    ((art87ArrestRequestTransferModel.expected req files proc major nec).2 = .negated ↔
      major = .negated ∨ nec = .negated) := by
  simp [art87ArrestRequestTransferModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第八十八条第一款明列的检察院审查批捕应当讯问犯罪嫌疑人的三项情形。 -/
@[legal_model, legal_non_action] inductive Art88MandatoryInterrogationGround where
  | doubtOnArrestConditions
  | suspectRequestsFaceToFaceStatement
  | possibleMajorIllegalInvestigation
  deriving DecidableEq, Repr

/-- 第八十八条第一款：三项应当讯问犯罪嫌疑人情形明列模型。 -/
@[legal_model] def art88MandatoryGroundsModel :
    LegalModel (List Art88MandatoryInterrogationGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 88) "1" "人民检察院审查批准逮捕，可以讯问犯罪嫌疑人；有下列情形之一的，应当讯问犯罪嫌疑人：")
    "完整列明人民检察院审查批准逮捕时必须讯问犯罪嫌疑人的三项法定情形。"
    "三项情形均以对应子项原文支撑。"
    [.doubtOnArrestConditions, .suspectRequestsFaceToFaceStatement, .possibleMajorIllegalInvestigation]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 88) "1.1" "（一）对是否符合逮捕条件有疑问的；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 88) "1.2" "（二）犯罪嫌疑人要求向检察人员当面陈述的；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 88) "1.3" "（三）侦查活动可能有重大违法行为的。") "第三项"])

/-- 第八十八条第一款三项情形词项映射。 -/
@[legal_model] def art88MandatoryGroundsMapping :
    LegalModel.EnumerationMapping art88MandatoryGroundsModel :=
  art88MandatoryGroundsModel.mapAtoms
    [("对是否符合逮捕条件有疑问的", .doubtOnArrestConditions),
     ("犯罪嫌疑人要求向检察人员当面陈述的", .suspectRequestsFaceToFaceStatement),
     ("侦查活动可能有重大违法行为的", .possibleMajorIllegalInvestigation)]

/-- 第八十八条第一、二款：返回（应当讯问犯罪嫌疑人，应当听取辩护律师意见）。 -/
@[legal_model] def art88ArrestReviewHearingModel :
    LegalModel ((Art88MandatoryInterrogationGround → FactStatus) → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 88) "1" "人民检察院审查批准逮捕，可以讯问犯罪嫌疑人；有下列情形之一的，应当讯问犯罪嫌疑人：")
    "三项法定情形之一成立时检察院必须讯问犯罪嫌疑人；辩护律师提出要求时检察院必须听取其意见。"
    "两项强制听取义务分别独立输出。"
    (fun groundStatus defenseLawyerRequested =>
      (anyOf (art88MandatoryGroundsModel.expected.map groundStatus),
       defenseLawyerRequested))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 88) "2"
          "人民检察院审查批准逮捕，可以询问证人等诉讼参与人，听取辩护律师的意见；辩护律师提出要求的，应当听取辩护律师的意见。")
        "第八十八条第二款：辩护律师提出要求时应当听取意见。"])
    (externalFacts := ["三项应当讯问情形各自是否成立、辩护律师是否提出听取意见要求。"])

/-- 第八十八条：批捕审查应当讯问与应当听取辩护律师意见双输出全称充要条件。 -/
theorem art88_arrest_review_hearing_iff (g : Art88MandatoryInterrogationGround → FactStatus)
    (lawyerReq : FactStatus) :
    ((art88ArrestReviewHearingModel.expected g lawyerReq).1 = .established ↔
      g .doubtOnArrestConditions = .established ∨
      g .suspectRequestsFaceToFaceStatement = .established ∨
      g .possibleMajorIllegalInvestigation = .established) ∧
    ((art88ArrestReviewHearingModel.expected g lawyerReq).1 = .negated ↔
      g .doubtOnArrestConditions = .negated ∧
      g .suspectRequestsFaceToFaceStatement = .negated ∧
      g .possibleMajorIllegalInvestigation = .negated) ∧
    ((art88ArrestReviewHearingModel.expected g lawyerReq).2 = .established ↔
      lawyerReq = .established) ∧
    ((art88ArrestReviewHearingModel.expected g lawyerReq).2 = .negated ↔
      lawyerReq = .negated) := by
  simp [art88ArrestReviewHearingModel, art88MandatoryGroundsModel, LegalModel.literal, anyOf,
    or_est_iff, or_neg_iff]

/-- 第八十九条：审查批捕决定权归属。返回（可由检察长直接决定，应当提交检察委员会讨论决定）。 -/
@[legal_model] def art89ArrestApprovalAuthorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 89) "1" "人民检察院审查批准逮捕犯罪嫌疑人由检察长决定。重大案件应当提交检察委员会讨论决定。")
    "一般案件审查批准逮捕由检察长决定；重大案件必须提交检察委员会讨论决定，不得仅由检察长单独径行决定。"
    "重大案件与非重大案件严格分流，防止重大案件绕过检察委员会。"
    (fun isMajorCase decidedByChiefProcurator decidedByProcuratorialCommittee =>
      (isMajorCase.not.and decidedByChiefProcurator,
       isMajorCase.and decidedByProcuratorialCommittee))
    (externalFacts := ["是否属重大案件、是否由检察长决定、是否经检察委员会讨论决定。"])

/-- 第八十九条：一般案件检察长决定与重大案件检委会决定双输出全称充要条件。 -/
theorem art89_arrest_approval_authority_iff (major chief comm : FactStatus) :
    ((art89ArrestApprovalAuthorityModel.expected major chief comm).1 = .established ↔
      major = .negated ∧ chief = .established) ∧
    ((art89ArrestApprovalAuthorityModel.expected major chief comm).1 = .negated ↔
      major = .established ∨ chief = .negated) ∧
    ((art89ArrestApprovalAuthorityModel.expected major chief comm).2 = .established ↔
      major = .established ∧ comm = .established) ∧
    ((art89ArrestApprovalAuthorityModel.expected major chief comm).2 = .negated ↔
      major = .negated ∨ comm = .negated) := by
  simp [art89ArrestApprovalAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第九十条：批捕与不批捕决定的后续法定义务。返回（公安须立即执行并及时通知检察院，检察院须说明不批捕理由，须同时通知公安补充侦查）。 -/
@[legal_model] def art90ArrestDecisionFollowupModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 90) "1"
      "人民检察院对于公安机关提请批准逮捕的案件进行审查后，应当根据情况分别作出批准逮捕或者不批准逮捕的决定。对于批准逮捕的决定，公安机关应当立即执行，并且将执行情况及时通知人民检察院。对于不批准逮捕的，人民检察院应当说明理由，需要补充侦查的，应当同时通知公安机关。")
    "批准逮捕时公安机关应当立即执行并将执行情况及时通知检察院；不批准逮捕时检察院应当说明理由，需要补充侦查的应当同时通知公安机关。"
    "三项输出分别刻画批捕执行通知义务、不批捕释明理由义务与同步通知补充侦查义务。"
    (fun arrestApproved needsSupplementaryInvestigation =>
      (arrestApproved,
       arrestApproved.not,
       arrestApproved.not.and needsSupplementaryInvestigation))
    (externalFacts := ["检察院是否作出批准逮捕决定（否定表示作出不批准逮捕决定）、是否需要补充侦查。"])

/-- 第九十条：批捕立即执行、不批捕说明理由与补充侦查通知三输出全称充要条件。 -/
theorem art90_arrest_decision_followup_iff (approved supp : FactStatus) :
    ((art90ArrestDecisionFollowupModel.expected approved supp).1 = .established ↔
      approved = .established) ∧
    ((art90ArrestDecisionFollowupModel.expected approved supp).1 = .negated ↔
      approved = .negated) ∧
    ((art90ArrestDecisionFollowupModel.expected approved supp).2.1 = .established ↔
      approved = .negated) ∧
    ((art90ArrestDecisionFollowupModel.expected approved supp).2.1 = .negated ↔
      approved = .established) ∧
    ((art90ArrestDecisionFollowupModel.expected approved supp).2.2 = .established ↔
      approved = .negated ∧ supp = .established) ∧
    ((art90ArrestDecisionFollowupModel.expected approved supp).2.2 = .negated ↔
      approved = .established ∨ supp = .negated) := by
  simp [art90ArrestDecisionFollowupModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 边界与三态未决验证例 -/

example :
    art76SurveillanceCreditModel.expected true .publicSurveillance (some 15) = some 15 ∧
    art76SurveillanceCreditModel.expected true .fixedTermImprisonment (some 15) = some 7 ∧
    art76SurveillanceCreditModel.expected false .publicSurveillance (some 15) = some 0 ∧
    art76SurveillanceCreditModel.expected true .criminalDetention none = none := by decide

example :
    -- 普通案件（非危害国安/恐暴）即使“有碍侦查”亦不得超过 24 小时不通知家属
    (art85DetentionProcedureModel.expected
      ⟨.established, some 12, .negated, .negated, .established, some 30, .negated⟩).2.1 = .negated ∧
    -- 危害国安/恐暴案件且通知有碍侦查时落入法定例外
    (art85DetentionProcedureModel.expected
      ⟨.established, some 12, .negated, .established, .established, some 30, .negated⟩).2.1 = .established := by
  decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.CoerciveMeasuresPartA
