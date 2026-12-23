import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第一编第二、三章：管辖与回避（第 19–32 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第一编第二章管辖（第 19–28 条）与第三章回避（第 29–32 条）共 14 条进行纯内核三态建模与全称双向验证。

## 阅读导航
- 第 19 条：立案管辖（公安一般侦查及例外、检察院两类直接立案侦查路径、法院直接受理自诉案件）。
- 第 20–23 条：四级人民法院第一审级别管辖（基层、中级、高级、最高）。
- 第 24–28 条：级别管辖变通与报请移送、犯罪地与居住地地域管辖、最初受理与主要犯罪地移送、指定管辖及专门法院另行规定。
- 第 29–32 条：法定回避四项事由、违规接受请客送礼或会见触发追责与回避、回避决定机关配对、侦查不停止规则、一次复议上限及书记员/翻译/鉴定人/辩护人/诉讼代理人延伸适用。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.JurisdictionAndRecusal

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第十九条：立案管辖分工 -/

/-- 第十九条：公检法立案与侦查管辖输入。 -/
@[legal_model] structure Art19FilingFacts where
  isCriminalCase : FactStatus
  lawProvidesOtherwise : FactStatus
  foundInLitigationSupervision : FactStatus
  judicialStaffAbuseRightsCrime : FactStatus
  policeJurisdictionStateStaffMajorCrime : FactStatus
  needsDirectProcuratorateHandling : FactStatus
  provincialOrAboveProcuratorateDecided : FactStatus
  isPrivateProsecutionCase : FactStatus

/-- 第十九条第一、二、三款：返回（公安侦查，检察院监督发现直接侦查，检察院省级决定直接侦查，法院直接受理自诉）。 -/
@[legal_model] def art19FilingJurisdictionModel :
    LegalModel (Art19FilingFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 19) "1"
      "刑事案件的侦查由公安机关进行，法律另有规定的除外。")
    "第一款确立公安机关一般侦查管辖及法律另有规定例外；第二款确立检察院两类并列直接立案侦查路径（其二须经省级以上检察院决定）；第三款确立自诉案件由法院直接受理。"
    "四路输出独立核算，不得将检察院两类直接侦查条件混为一谈或省去省级以上决定要件。"
    (fun f =>
      (f.isCriminalCase.and f.lawProvidesOtherwise.not,
       f.foundInLitigationSupervision.and f.judicialStaffAbuseRightsCrime,
       f.policeJurisdictionStateStaffMajorCrime.and
         (f.needsDirectProcuratorateHandling.and f.provincialOrAboveProcuratorateDecided),
       f.isPrivateProsecutionCase))
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 19) "2"
          "人民检察院在对诉讼活动实行法律监督中发现的司法工作人员利用职权实施的非法拘禁、刑讯逼供、非法搜查等侵犯公民权利、损害司法公正的犯罪，可以由人民检察院立案侦查。对于公安机关管辖的国家机关工作人员利用职权实施的重大犯罪案件，需要由人民检察院直接受理的时候，经省级以上人民检察院决定，可以由人民检察院立案侦查。")
        "第十九条第二款：检察院两类直接立案侦查路径。",
       .related
        (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 19) "3" "自诉案件，由人民法院直接受理。")
        "第十九条第三款：法院直接受理自诉案件。"])
    (externalFacts := ["是否刑事案件、是否法律另有规定、是否系诉讼监督中发现司法工作人员侵权犯罪、是否属国家机关工作人员重大犯罪且需检察院直接受理并经省级以上检察院决定、是否自诉案件。"])

/-- 第十九条：立案管辖四路输出全称成立与否定充要条件。 -/
theorem art19_filing_jurisdiction_iff (f : Art19FilingFacts) :
    ((art19FilingJurisdictionModel.expected f).1 = .established ↔
      f.isCriminalCase = .established ∧ f.lawProvidesOtherwise = .negated) ∧
    ((art19FilingJurisdictionModel.expected f).1 = .negated ↔
      f.isCriminalCase = .negated ∨ f.lawProvidesOtherwise = .established) ∧
    ((art19FilingJurisdictionModel.expected f).2.1 = .established ↔
      f.foundInLitigationSupervision = .established ∧
      f.judicialStaffAbuseRightsCrime = .established) ∧
    ((art19FilingJurisdictionModel.expected f).2.1 = .negated ↔
      f.foundInLitigationSupervision = .negated ∨
      f.judicialStaffAbuseRightsCrime = .negated) ∧
    ((art19FilingJurisdictionModel.expected f).2.2.1 = .established ↔
      f.policeJurisdictionStateStaffMajorCrime = .established ∧
      f.needsDirectProcuratorateHandling = .established ∧
      f.provincialOrAboveProcuratorateDecided = .established) ∧
    ((art19FilingJurisdictionModel.expected f).2.2.1 = .negated ↔
      f.policeJurisdictionStateStaffMajorCrime = .negated ∨
      f.needsDirectProcuratorateHandling = .negated ∨
      f.provincialOrAboveProcuratorateDecided = .negated) ∧
    ((art19FilingJurisdictionModel.expected f).2.2.2 = .established ↔
      f.isPrivateProsecutionCase = .established) ∧
    ((art19FilingJurisdictionModel.expected f).2.2.2 = .negated ↔
      f.isPrivateProsecutionCase = .negated) := by
  simp [art19FilingJurisdictionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第二十条：基层人民法院一审管辖 -/

/-- 第二十条：基层人民法院管辖第一审普通刑事案件，上级法院管辖的除外。 -/
@[legal_model] def art20BasicCourtJurisdictionModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 20) "1"
      "基层人民法院管辖第一审普通刑事案件，但是依照本法由上级人民法院管辖的除外。")
    "基层人民法院原则上管辖第一审普通刑事案件，但依法由中级、高级或最高人民法院管辖的案件除外。"
    "限普通刑事案件第一审级别管辖判断，专门法院案件另依第二十八条处理。"
    (fun isFirstInstanceOrdinary assignedToHigherByLaw =>
      isFirstInstanceOrdinary.and assignedToHigherByLaw.not)
    (externalFacts := ["是否属第一审普通刑事案件、是否依照本法归上级人民法院管辖。"])

/-- 第二十条：基层法院一审管辖全称充要条件。 -/
theorem art20_basic_court_jurisdiction_iff (ord higher : FactStatus) :
    (art20BasicCourtJurisdictionModel.expected ord higher = .established ↔
      ord = .established ∧ higher = .negated) ∧
    (art20BasicCourtJurisdictionModel.expected ord higher = .negated ↔
      ord = .negated ∨ higher = .established) := by
  simp [art20BasicCourtJurisdictionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第二十一条：中级人民法院一审管辖 -/

/-- 第二十一条明列的中级人民法院第一审管辖案件类别。 -/
@[legal_model, legal_non_action] inductive Art21CaseKind where
  | nationalSecurityOrTerrorism
  | possibleLifeOrDeathPenalty
  deriving DecidableEq, Repr

/-- 第二十一条：中级人民法院一审管辖两类案件明列模型。 -/
@[legal_model] def art21CaseKindsModel : LegalModel (List Art21CaseKind) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 21) "1" "中级人民法院管辖下列第一审刑事案件：")
    "中级人民法院管辖危害国家安全、恐怖活动案件以及可能判处无期徒刑、死刑的案件两类第一审刑事案件。"
    "两项案件类别均以对应项原文支撑，满足任一项即落入中级法院管辖范围。"
    [.nationalSecurityOrTerrorism, .possibleLifeOrDeathPenalty]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 21) "1.1" "（一）危害国家安全、恐怖活动案件；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 21) "1.2" "（二）可能判处无期徒刑、死刑的案件。") "第二项"])

/-- 第二十一条案件类别词项映射。 -/
@[legal_model] def art21CaseKindsMapping :
    LegalModel.EnumerationMapping art21CaseKindsModel :=
  art21CaseKindsModel.mapAtoms
    [("危害国家安全、恐怖活动案件", .nationalSecurityOrTerrorism),
     ("可能判处无期徒刑、死刑的案件", .possibleLifeOrDeathPenalty)]

/-- 第二十一条：中级人民法院第一审管辖判定规则。 -/
@[legal_model] def art21IntermediateCourtModel :
    LegalModel (FactStatus → (Art21CaseKind → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 21) "1" "中级人民法院管辖下列第一审刑事案件：")
    "属于第一审刑事案件且落入第（一）项或第（二）项任一类别的，由中级人民法院管辖。"
    "可能判处无期徒刑、死刑由外部依法评估输入，不替代实体量刑判断。"
    (fun isFirstInstance kindStatus =>
      isFirstInstance.and (anyOf (art21CaseKindsModel.expected.map kindStatus)))
    (externalFacts := ["是否第一审刑事案件、是否属危害国家安全/恐怖活动案件或可能判处无期徒刑/死刑案件。"])

/-- 第二十一条：中级法院一审管辖全称充要条件。 -/
theorem art21_intermediate_court_iff (first : FactStatus) (k : Art21CaseKind → FactStatus) :
    (art21IntermediateCourtModel.expected first k = .established ↔
      first = .established ∧
      (k .nationalSecurityOrTerrorism = .established ∨
       k .possibleLifeOrDeathPenalty = .established)) ∧
    (art21IntermediateCourtModel.expected first k = .negated ↔
      first = .negated ∨
      (k .nationalSecurityOrTerrorism = .negated ∧
       k .possibleLifeOrDeathPenalty = .negated)) := by
  simp [art21IntermediateCourtModel, art21CaseKindsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-! ## 第二十二条与第二十三条：高级与最高人民法院一审管辖 -/

/-- 第二十二条：高级人民法院管辖全省（自治区、直辖市）性的重大第一审刑事案件。 -/
@[legal_model] def art22HighCourtModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 22) "1"
      "高级人民法院管辖的第一审刑事案件，是全省（自治区、直辖市）性的重大刑事案件。")
    "高级人民法院第一审管辖以第一审刑事案件及全省（自治区、直辖市）性重大案件双要件共同成立为前提。"
    "是否达到全省性重大程度属外部事实与司法评价输入。"
    (fun isFirstInstance isProvincialMajor => isFirstInstance.and isProvincialMajor)
    (externalFacts := ["是否第一审刑事案件、是否属全省（自治区、直辖市）性重大刑事案件。"])

/-- 第二十二条：高级法院一审管辖全称充要条件。 -/
theorem art22_high_court_iff (first provMajor : FactStatus) :
    (art22HighCourtModel.expected first provMajor = .established ↔
      first = .established ∧ provMajor = .established) ∧
    (art22HighCourtModel.expected first provMajor = .negated ↔
      first = .negated ∨ provMajor = .negated) := by
  simp [art22HighCourtModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十三条：最高人民法院管辖全国性的重大第一审刑事案件。 -/
@[legal_model] def art23SupremeCourtModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 23) "1"
      "最高人民法院管辖的第一审刑事案件，是全国性的重大刑事案件。")
    "最高人民法院第一审管辖须同时满足第一审刑事案件及全国性重大案件两项条件。"
    "是否属全国性重大刑事案件由外部事实评价输入。"
    (fun isFirstInstance isNationwideMajor => isFirstInstance.and isNationwideMajor)
    (externalFacts := ["是否第一审刑事案件、是否属全国性重大刑事案件。"])

/-- 第二十三条：最高法院一审管辖全称充要条件。 -/
theorem art23_supreme_court_iff (first natMajor : FactStatus) :
    (art23SupremeCourtModel.expected first natMajor = .established ↔
      first = .established ∧ natMajor = .established) ∧
    (art23SupremeCourtModel.expected first natMajor = .negated ↔
      first = .negated ∨ natMajor = .negated) := by
  simp [art23SupremeCourtModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第二十四条：级别管辖变通与请求移送 -/

/-- 第二十四条：返回（上级法院可提审下级一审案件，下级法院可请求移送上一级审判）。 -/
@[legal_model] def art24UpwardTransferModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 24) "1"
      "上级人民法院在必要的时候，可以审判下级人民法院管辖的第一审刑事案件；下级人民法院认为案情重大、复杂需要由上级人民法院审判的第一审刑事案件，可以请求移送上一级人民法院审判。")
    "上级法院在必要时可直接审判下级法院管辖的一审案件；下级法院认为案情重大复杂且需上级审判的，可请求移送上一级法院。"
    "两项机制分别输出，不混淆上级提审与下级报请移送的触发要件。"
    (fun isLowerFirstInstance higherFindsNecessary majorAndComplex needsHigherTrial =>
      (isLowerFirstInstance.and higherFindsNecessary,
       isLowerFirstInstance.and (majorAndComplex.and needsHigherTrial)))
    (externalFacts := ["是否属下级法院管辖的一审案件、上级是否认为必要、下级是否认为案情重大复杂、是否需要上级审判。"])

/-- 第二十四条：上级提审与下级报请移送双输出全称充要条件。 -/
theorem art24_upward_transfer_iff (lower nec mc needH : FactStatus) :
    ((art24UpwardTransferModel.expected lower nec mc needH).1 = .established ↔
      lower = .established ∧ nec = .established) ∧
    ((art24UpwardTransferModel.expected lower nec mc needH).1 = .negated ↔
      lower = .negated ∨ nec = .negated) ∧
    ((art24UpwardTransferModel.expected lower nec mc needH).2 = .established ↔
      lower = .established ∧ mc = .established ∧ needH = .established) ∧
    ((art24UpwardTransferModel.expected lower nec mc needH).2 = .negated ↔
      lower = .negated ∨ mc = .negated ∨ needH = .negated) := by
  simp [art24UpwardTransferModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第二十五条至第二十八条：地域管辖、优先受理、指定管辖与专门法院 -/

/-- 第二十五条：返回（犯罪地法院一般管辖，被告人居住地法院更为适宜时的补充管辖）。 -/
@[legal_model] def art25TerritorialModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 25) "1"
      "刑事案件由犯罪地的人民法院管辖。如果由被告人居住地的人民法院审判更为适宜的，可以由被告人居住地的人民法院管辖。")
    "犯罪地人民法院享有原则性地域管辖权；被告人居住地人民法院仅在审判更为适宜时可以管辖。"
    "两项输出区分原则管辖与适宜性补充管辖。"
    (fun isCrimePlaceCourt isResidenceCourt moreSuitable =>
      (isCrimePlaceCourt, isResidenceCourt.and moreSuitable))
    (externalFacts := ["是否犯罪地法院、是否被告人居住地法院、由居住地审判是否更为适宜。"])

/-- 第二十五条：犯罪地与居住地地域管辖双输出全称充要条件。 -/
theorem art25_territorial_iff (crime res suit : FactStatus) :
    ((art25TerritorialModel.expected crime res suit).1 = .established ↔ crime = .established) ∧
    ((art25TerritorialModel.expected crime res suit).1 = .negated ↔ crime = .negated) ∧
    ((art25TerritorialModel.expected crime res suit).2 = .established ↔
      res = .established ∧ suit = .established) ∧
    ((art25TerritorialModel.expected crime res suit).2 = .negated ↔
      res = .negated ∨ suit = .negated) := by
  simp [art25TerritorialModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十六条：同级法院竞合管辖。返回（由最初受理法院审判，必要时移送主要犯罪地法院审判）。 -/
@[legal_model] def art26ConcurrentJurisdictionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 26) "1"
      "几个同级人民法院都有权管辖的案件，由最初受理的人民法院审判。在必要的时候，可以移送主要犯罪地的人民法院审判。")
    "多个同级法院均有管辖权时由最初受理法院审判；必要时可移送主要犯罪地法院审判。"
    "最初受理原则与必要时移送主要犯罪地规则分项输出。"
    (fun multipleEqualCompetent isFirstAccepted necessaryToTransfer isPrincipalCrimePlace =>
      (multipleEqualCompetent.and isFirstAccepted,
       multipleEqualCompetent.and (necessaryToTransfer.and isPrincipalCrimePlace)))
    (externalFacts := ["是否属数个同级法院均有管辖权、是否最初受理法院、是否必要移送、受移送法院是否主要犯罪地法院。"])

/-- 第二十六条：最初受理与主要犯罪地移送双输出全称充要条件。 -/
theorem art26_concurrent_jurisdiction_iff (multi first nec princ : FactStatus) :
    ((art26ConcurrentJurisdictionModel.expected multi first nec princ).1 = .established ↔
      multi = .established ∧ first = .established) ∧
    ((art26ConcurrentJurisdictionModel.expected multi first nec princ).1 = .negated ↔
      multi = .negated ∨ first = .negated) ∧
    ((art26ConcurrentJurisdictionModel.expected multi first nec princ).2 = .established ↔
      multi = .established ∧ nec = .established ∧ princ = .established) ∧
    ((art26ConcurrentJurisdictionModel.expected multi first nec princ).2 = .negated ↔
      multi = .negated ∨ nec = .negated ∨ princ = .negated) := by
  simp [art26ConcurrentJurisdictionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十七条：上级法院指定管辖。返回（可指定下级审判管辖不明案件，可指定下级移送其他法院审判）。 -/
@[legal_model] def art27DesignatedJurisdictionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 27) "1"
      "上级人民法院可以指定下级人民法院审判管辖不明的案件，也可以指定下级人民法院将案件移送其他人民法院审判。")
    "上级人民法院既可针对管辖不明案件指定下级法院审判，也可指定下级法院将案件移送其他法院审判。"
    "两项指定权均以上级法院作出指定为共同前提，彼此独立触发。"
    (fun isHigherCourt jurisdictionUnclear transferOtherCourtTarget =>
      (isHigherCourt.and jurisdictionUnclear,
       isHigherCourt.and transferOtherCourtTarget))
    (externalFacts := ["指定主体是否上级法院、是否属管辖不明案件、是否具备移送其他法院审判的指定对象。"])

/-- 第二十七条：指定管辖双路径全称充要条件。 -/
theorem art27_designated_jurisdiction_iff (higher unclear target : FactStatus) :
    ((art27DesignatedJurisdictionModel.expected higher unclear target).1 = .established ↔
      higher = .established ∧ unclear = .established) ∧
    ((art27DesignatedJurisdictionModel.expected higher unclear target).1 = .negated ↔
      higher = .negated ∨ unclear = .negated) ∧
    ((art27DesignatedJurisdictionModel.expected higher unclear target).2 = .established ↔
      higher = .established ∧ target = .established) ∧
    ((art27DesignatedJurisdictionModel.expected higher unclear target).2 = .negated ↔
      higher = .negated ∨ target = .negated) := by
  simp [art27DesignatedJurisdictionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十八条：专门人民法院案件管辖另行规定。返回（受另行规定支配，适用普通法院默认管辖）。 -/
@[legal_model] def art28SpecializedCourtModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 28) "1" "专门人民法院案件的管辖另行规定。")
    "属于专门人民法院案件的，其管辖适用另行规定而非普通级别地域默认规则；非专门法院案件方适用普通默认管辖。"
    "第一输出要求同时核验属专门法院案件与存在另行规定；第二输出刻画排除普通默认规则的边界。"
    (fun isSpecializedCourtCase hasSeparateRule =>
      (isSpecializedCourtCase.and hasSeparateRule,
       isSpecializedCourtCase.not))
    (externalFacts := ["是否属专门人民法院案件、是否已有具体另行管辖规定。"])

/-- 第二十八条：专门人民法院管辖双输出全称充要条件。 -/
theorem art28_specialized_court_iff (spec sepRule : FactStatus) :
    ((art28SpecializedCourtModel.expected spec sepRule).1 = .established ↔
      spec = .established ∧ sepRule = .established) ∧
    ((art28SpecializedCourtModel.expected spec sepRule).1 = .negated ↔
      spec = .negated ∨ sepRule = .negated) ∧
    ((art28SpecializedCourtModel.expected spec sepRule).2 = .established ↔
      spec = .negated) ∧
    ((art28SpecializedCourtModel.expected spec sepRule).2 = .negated ↔
      spec = .established) := by
  simp [art28SpecializedCourtModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第二十九条至第三十二条：回避事由、违规禁令、决定程序与延伸适用 -/

/-- 第二十九条第（一）至（四）项明列的法定回避情形。 -/
@[legal_model, legal_non_action] inductive Art29RecusalGround where
  | partyOrCloseRelative
  | selfOrRelativeHasInterest
  | servedAsWitnessAppraiserDefenderOrAgent
  | otherRelationAffectingFairness
  deriving DecidableEq, Repr

/-- 第二十九条：四项法定回避情形明列模型。 -/
@[legal_model] def art29RecusalGroundsModel : LegalModel (List Art29RecusalGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 29) "1"
      "审判人员、检察人员、侦查人员有下列情形之一的，应当自行回避，当事人及其法定代理人也有权要求他们回避：")
    "第二十九条第（一）至（四）项完整列明四类法定回避事由，满足其一即产生自行回避义务与申请回避权。"
    "四项事由均以对应子项原文支撑，是否可能影响公正处理属外部事实评价。"
    [.partyOrCloseRelative, .selfOrRelativeHasInterest,
     .servedAsWitnessAppraiserDefenderOrAgent, .otherRelationAffectingFairness]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 29) "1.1" "（一）是本案的当事人或者是当事人的近亲属的；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 29) "1.2" "（二）本人或者他的近亲属和本案有利害关系的；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 29) "1.3" "（三）担任过本案的证人、鉴定人、辩护人、诉讼代理人的；") "第三项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 29) "1.4" "（四）与本案当事人有其他关系，可能影响公正处理案件的。") "第四项"])

/-- 第二十九条四项回避事由词项映射。 -/
@[legal_model] def art29RecusalGroundsMapping :
    LegalModel.EnumerationMapping art29RecusalGroundsModel :=
  art29RecusalGroundsModel.mapAtoms
    [("是本案的当事人或者是当事人的近亲属的", .partyOrCloseRelative),
     ("本人或者他的近亲属和本案有利害关系的", .selfOrRelativeHasInterest),
     ("担任过本案的证人、鉴定人、辩护人、诉讼代理人的", .servedAsWitnessAppraiserDefenderOrAgent),
     ("与本案当事人有其他关系，可能影响公正处理案件的", .otherRelationAffectingFairness)]

/-- 第二十九条：返回（办案人员应当自行回避，当事人及其法定代理人有权要求回避）。 -/
@[legal_model] def art29RecusalModel :
    LegalModel (FactStatus → (Art29RecusalGround → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 29) "1"
      "审判人员、检察人员、侦查人员有下列情形之一的，应当自行回避，当事人及其法定代理人也有权要求他们回避：")
    "审判、检察、侦查人员存在四项法定情形之一的，应当自行回避；当事人及其法定代理人亦有权要求其回避。"
    "两输出分别区分自行回避义务与请求回避主体资格。"
    (fun isCoveredOfficer groundStatus isPartyOrStatutoryAgent =>
      let duty := isCoveredOfficer.and (anyOf (art29RecusalGroundsModel.expected.map groundStatus))
      (duty, duty.and isPartyOrStatutoryAgent))
    (externalFacts := ["是否属审判/检察/侦查人员（含第三十二条延伸主体）、四项回避事由状态、请求人是否属当事人或其法定代理人。"])

/-- 第二十九条：自行回避与申请回避双输出全称充要条件。 -/
theorem art29_recusal_iff (officer : FactStatus) (g : Art29RecusalGround → FactStatus)
    (requester : FactStatus) :
    ((art29RecusalModel.expected officer g requester).1 = .established ↔
      officer = .established ∧
      (g .partyOrCloseRelative = .established ∨
       g .selfOrRelativeHasInterest = .established ∨
       g .servedAsWitnessAppraiserDefenderOrAgent = .established ∨
       g .otherRelationAffectingFairness = .established)) ∧
    ((art29RecusalModel.expected officer g requester).1 = .negated ↔
      officer = .negated ∨
      (g .partyOrCloseRelative = .negated ∧
       g .selfOrRelativeHasInterest = .negated ∧
       g .servedAsWitnessAppraiserDefenderOrAgent = .negated ∧
       g .otherRelationAffectingFairness = .negated)) ∧
    ((art29RecusalModel.expected officer g requester).2 = .established ↔
      (officer = .established ∧
       (g .partyOrCloseRelative = .established ∨
        g .selfOrRelativeHasInterest = .established ∨
        g .servedAsWitnessAppraiserDefenderOrAgent = .established ∨
        g .otherRelationAffectingFairness = .established)) ∧
      requester = .established) ∧
    ((art29RecusalModel.expected officer g requester).2 = .negated ↔
      (officer = .negated ∨
       (g .partyOrCloseRelative = .negated ∧
        g .selfOrRelativeHasInterest = .negated ∧
        g .servedAsWitnessAppraiserDefenderOrAgent = .negated ∧
        g .otherRelationAffectingFairness = .negated)) ∨
      requester = .negated) := by
  simp [art29RecusalModel, art29RecusalGroundsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第三十条第一、二款：禁止接受请客送礼或违规会见。返回（构成违纪违法应依法追责，当事人及其法定代理人有权要求回避）。 -/
@[legal_model] def art30ImproperContactRecusalModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 30) "1"
      "审判人员、检察人员、侦查人员不得接受当事人及其委托的人的请客送礼，不得违反规定会见当事人及其委托的人。")
    "办案人员接受当事人及其委托的人请客送礼，或者违反规定会见当事人及其委托的人，任一行为成立即依法追究法律责任，并赋予当事人及其法定代理人回避请求权。"
    "两项禁止行为按析取触发，与第二款追责及回避请求权直接联动。"
    (fun isCoveredOfficer acceptedBanquetOrGift unauthorizedMeeting isPartyOrStatutoryAgent =>
      let breach := isCoveredOfficer.and (acceptedBanquetOrGift.or unauthorizedMeeting)
      (breach, breach.and isPartyOrStatutoryAgent))
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 30) "2"
          "审判人员、检察人员、侦查人员违反前款规定的，应当依法追究法律责任。当事人及其法定代理人有权要求他们回避。")
        "第三十条第二款：违反前款禁令的法律责任与申请回避权。"])
    (externalFacts := ["是否属审判/检察/侦查人员、是否接受请客送礼、是否违反规定会见、申请人是否属当事人或其法定代理人。"])

/-- 第三十条：违规接触追责与回避请求双输出全称充要条件。 -/
theorem art30_improper_contact_recusal_iff (officer gift meet req : FactStatus) :
    ((art30ImproperContactRecusalModel.expected officer gift meet req).1 = .established ↔
      officer = .established ∧ (gift = .established ∨ meet = .established)) ∧
    ((art30ImproperContactRecusalModel.expected officer gift meet req).1 = .negated ↔
      officer = .negated ∨ (gift = .negated ∧ meet = .negated)) ∧
    ((art30ImproperContactRecusalModel.expected officer gift meet req).2 = .established ↔
      (officer = .established ∧ (gift = .established ∨ meet = .established)) ∧
      req = .established) ∧
    ((art30ImproperContactRecusalModel.expected officer gift meet req).2 = .negated ↔
      (officer = .negated ∨ (gift = .negated ∧ meet = .negated)) ∨
      req = .negated) := by
  simp [art30ImproperContactRecusalModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第三十一条第一款被申请回避的主体类别。 -/
@[legal_model, legal_non_action] inductive Art31RecusalSubject where
  | judge
  | prosecutor
  | investigator
  | courtPresident
  | chiefProcuratorOrPoliceChief
  deriving DecidableEq, Repr

/-- 第三十一条第一款：五类被申请回避主体明列模型。 -/
@[legal_model] def art31RecusalSubjectsModel : LegalModel (List Art31RecusalSubject) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 31) "1"
      "审判人员、检察人员、侦查人员的回避，应当分别由院长、检察长、公安机关负责人决定；院长的回避，由本院审判委员会决定；检察长和公安机关负责人的回避，由同级人民检察院检察委员会决定。")
    "第三十一条第一款按被回避人员身份区分五类情形并配对相应决定权主体。"
    "仅限本款明列五类被回避主体，书记员等延伸人员的决定主体另依实务及司法解释适用。"
    [.judge, .prosecutor, .investigator, .courtPresident, .chiefProcuratorOrPoliceChief]

/-- 第三十一条第一款被回避主体词项映射。 -/
@[legal_model] def art31RecusalSubjectsMapping :
    LegalModel.EnumerationMapping art31RecusalSubjectsModel :=
  art31RecusalSubjectsModel.mapAtoms
    [("审判人员", .judge),
     ("检察人员", .prosecutor),
     ("侦查人员", .investigator),
     ("院长", .courtPresident),
     ("检察长和公安机关负责人", .chiefProcuratorOrPoliceChief)]

/-- 第三十一条第一款回避决定机关或负责人。 -/
@[legal_model, legal_non_action] inductive Art31DecisionMaker where
  | courtPresident
  | chiefProcurator
  | policeChief
  | adjudicationCommittee
  | procuratorialCommittee
  deriving DecidableEq, Repr

/-- 第三十一条第一款：五类回避决定主体明列模型。 -/
@[legal_model] def art31DecisionMakersModel : LegalModel (List Art31DecisionMaker) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 31) "1"
      "审判人员、检察人员、侦查人员的回避，应当分别由院长、检察长、公安机关负责人决定；院长的回避，由本院审判委员会决定；检察长和公安机关负责人的回避，由同级人民检察院检察委员会决定。")
    "明列院长、检察长、公安机关负责人、本院审判委员会与同级人民检察院检察委员会五类法定回避决定主体。"
    "各类决定主体与被回避主体严格一一对应。"
    [.courtPresident, .chiefProcurator, .policeChief, .adjudicationCommittee, .procuratorialCommittee]

/-- 第三十一条第一款回避决定主体词项映射。 -/
@[legal_model] def art31DecisionMakersMapping :
    LegalModel.EnumerationMapping art31DecisionMakersModel :=
  art31DecisionMakersModel.mapAtoms
    [("院长", .courtPresident),
     ("检察长", .chiefProcurator),
     ("公安机关负责人", .policeChief),
     ("本院审判委员会", .adjudicationCommittee),
     ("同级人民检察院检察委员会", .procuratorialCommittee)]

/-- 第三十一条第一款：法定回避决定主体配对函数。 -/
@[legal_auxiliary "依第三十一条第一款原文返回被申请回避主体的唯一法定决定主体"]
def art31RequiredMaker : Art31RecusalSubject → Art31DecisionMaker
  | .judge => .courtPresident
  | .prosecutor => .chiefProcurator
  | .investigator => .policeChief
  | .courtPresident => .adjudicationCommittee
  | .chiefProcuratorOrPoliceChief => .procuratorialCommittee

/-- 第三十一条第一、二、三款：返回（决定主体适格，侦查人员决定前不得停止侦查，驳回后可申请一次复议）。 -/
@[legal_model] def art31RecusalProcedureModel :
    LegalModel (Art31RecusalSubject → Art31DecisionMaker → FactStatus → FactStatus → FactStatus →
      Option Nat → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 31) "1"
      "审判人员、检察人员、侦查人员的回避，应当分别由院长、检察长、公安机关负责人决定；院长的回避，由本院审判委员会决定；检察长和公安机关负责人的回避，由同级人民检察院检察委员会决定。")
    "第一款限定五类回避决定主体配对；第二款规定对侦查人员回避作出决定前侦查人员不得停止侦查；第三款限定对驳回决定申请复议以一次为限（此前已复议次数须为 0）。"
    "三项输出分别独立检验决定权限、侦查不停止义务与复议次数上限。"
    (fun subj maker decisionPending rejected isEligibleApplicant priorReconsiderations =>
      (FactStatus.ofBool (decide (maker = art31RequiredMaker subj)),
       (FactStatus.ofBool (decide (subj = .investigator))).and decisionPending,
       rejected.and (isEligibleApplicant.and (exactCount 0 priorReconsiderations))))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 31) "2" "对侦查人员的回避作出决定前，侦查人员不能停止对案件的侦查。")
        "第三十一条第二款：侦查人员回避决定作出前不得停止侦查。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 31) "3" "对驳回申请回避的决定，当事人及其法定代理人可以申请复议一次。")
        "第三十一条第三款：对驳回申请回避决定的一次复议权。"])
    (externalFacts := ["回避决定是否尚未作出、回避申请是否被驳回、申请人是否适格、此前已申请复议次数（未知传 none）。"])

/-- 第三十一条：决定权限、侦查不停止与一次复议上限三输出全称充要条件。 -/
theorem art31_recusal_procedure_iff (subj : Art31RecusalSubject) (maker : Art31DecisionMaker)
    (pending rejected eligible : FactStatus) (prior : Option Nat) :
    ((art31RecusalProcedureModel.expected subj maker pending rejected eligible prior).1 = .established ↔
      maker = art31RequiredMaker subj) ∧
    ((art31RecusalProcedureModel.expected subj maker pending rejected eligible prior).1 = .negated ↔
      maker ≠ art31RequiredMaker subj) ∧
    ((art31RecusalProcedureModel.expected subj maker pending rejected eligible prior).2.1 = .established ↔
      subj = .investigator ∧ pending = .established) ∧
    ((art31RecusalProcedureModel.expected subj maker pending rejected eligible prior).2.1 = .negated ↔
      subj ≠ .investigator ∨ pending = .negated) ∧
    ((art31RecusalProcedureModel.expected subj maker pending rejected eligible prior).2.2 = .established ↔
      rejected = .established ∧ eligible = .established ∧ prior = some 0) ∧
    ((art31RecusalProcedureModel.expected subj maker pending rejected eligible prior).2.2 = .negated ↔
      rejected = .negated ∨ eligible = .negated ∨ ∃ n, prior = some n ∧ n ≠ 0) := by
  simp [art31RecusalProcedureModel, LegalModel.literal, and_est_iff, and_neg_iff,
    ofBool_est_iff, ofBool_neg_iff, exactCount_est_iff, exactCount_neg_iff]

/-- 第三十二条第一款明列延伸适用回避规定的三类辅助诉讼人员。 -/
@[legal_model, legal_non_action] inductive Art32ExtendedRole where
  | clerk
  | interpreter
  | appraiser
  deriving DecidableEq, Repr

/-- 第三十二条第一款：三类延伸适用回避人员明列模型。 -/
@[legal_model] def art32ExtendedRolesModel : LegalModel (List Art32ExtendedRole) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 32) "1" "本章关于回避的规定适用于书记员、翻译人员和鉴定人。")
    "第三章关于回避的全部规定延伸适用于书记员、翻译人员和鉴定人三类人员。"
    "限本款明列三类人员，不自行扩张至普通证人。"
    [.clerk, .interpreter, .appraiser]

/-- 第三十二条第一款三类延伸人员词项映射。 -/
@[legal_model] def art32ExtendedRolesMapping :
    LegalModel.EnumerationMapping art32ExtendedRolesModel :=
  art32ExtendedRolesModel.mapAtoms
    [("书记员", .clerk),
     ("翻译人员", .interpreter),
     ("鉴定人", .appraiser)]

/-- 第三十二条第一、二款：返回（延伸适用回避规定，辩护人或诉讼代理人有权要求回避并申请复议）。 -/
@[legal_model] def art32RecusalExtensionModel :
    LegalModel ((Art32ExtendedRole → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 32) "1" "本章关于回避的规定适用于书记员、翻译人员和鉴定人。")
    "书记员、翻译人员和鉴定人任一身份成立即适用本章回避规定；辩护人或诉讼代理人任一身份成立即可依法要求回避并申请复议。"
    "第一输出刻画被回避主体延伸，第二输出刻画第二款回避请求与复议主体延伸。"
    (fun roleStatus isDefender isLitigationAgent =>
      (anyOf (art32ExtendedRolesModel.expected.map roleStatus),
       isDefender.or isLitigationAgent))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 32) "2" "辩护人、诉讼代理人可以依照本章的规定要求回避、申请复议。")
        "第三十二条第二款：辩护人与诉讼代理人的回避请求权与复议申请权。"])
    (externalFacts := ["人员是否属书记员/翻译人员/鉴定人、申请人是否属辩护人或诉讼代理人。"])

/-- 第三十二条：回避主体延伸与辩护人/诉讼代理人权利双输出全称充要条件。 -/
theorem art32_recusal_extension_iff (r : Art32ExtendedRole → FactStatus)
    (defender agent : FactStatus) :
    ((art32RecusalExtensionModel.expected r defender agent).1 = .established ↔
      r .clerk = .established ∨ r .interpreter = .established ∨ r .appraiser = .established) ∧
    ((art32RecusalExtensionModel.expected r defender agent).1 = .negated ↔
      r .clerk = .negated ∧ r .interpreter = .negated ∧ r .appraiser = .negated) ∧
    ((art32RecusalExtensionModel.expected r defender agent).2 = .established ↔
      defender = .established ∨ agent = .established) ∧
    ((art32RecusalExtensionModel.expected r defender agent).2 = .negated ↔
      defender = .negated ∧ agent = .negated) := by
  simp [art32RecusalExtensionModel, art32ExtendedRolesModel, LegalModel.literal, anyOf,
    or_est_iff, or_neg_iff]

/-! ## 边界与三态未决验证例 -/

example :
    (art31RecusalProcedureModel.expected .chiefProcuratorOrPoliceChief .procuratorialCommittee
      .negated .established .established (some 0)) = (.established, .negated, .established) ∧
    (art31RecusalProcedureModel.expected .investigator .policeChief
      .established .established .established (some 1)) = (.established, .established, .negated) ∧
    (art31RecusalProcedureModel.expected .courtPresident .courtPresident
      .established .established .established none) = (.negated, .negated, .undetermined) := by
  decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.JurisdictionAndRecusal
