import CnLaw.Semantics.Economic.PostalLaw.Editions

/-!
# 《中华人民共和国邮政法》第一章 总则与第二章 邮政设施（第 1–13 条）

版本：2015-04-24 第二次修正，同日施行（`cn_05_006`）。
涵盖条文：第 1、2、3、4、5、6、7、8、9（第 1–2 款）、10、11、12、13 条。
说明：第 9 条第 3 款营业场所设置/撤销程序已由既有模块 `PostalServices.Access` 独立建模，
本文件互补刻画第 9 条第 1–2 款与第 1–8、10–13 条，不改动既有模块。

## 阅读导航
- 第 1–2 条：立法目的枚举与邮政普遍服务的国家保障、企业义务及四要件定义；
- 第 3 条：公民通信自由与通信秘密的闭环例外（仅限国家安全或追查刑事犯罪、三类法定机关、法定程序）及邮件汇款检查扣留禁令；
- 第 4–7 条：三级邮政监管体制与五项监管原则、信件专营、服务质量与安全保障义务、四机关安全协作；
- 第 8–13 条：城乡规划与五类同步配套建设区域、五类大型公共场所设点要求、信报箱验收与逾期代履行费用承担、邮件处理场所国安海关设计要求、征收前先妥善安排的硬性前置禁令与设施维护保护。
-/

namespace CnLaw.Semantics.Economic.PostalLaw.GeneralAndFacilities
open CnLaw CnLaw.Organization CnLaw.Semantics.Economic.PostalLaw

/-! ## 第一章 总则（第 1–7 条） -/

/-- 第 1 条明列的七项立法目的。 -/
@[legal_model, legal_non_action] inductive LegislativeGoal where
  | universalService
  | marketSupervision
  | communicationInfoSecurity
  | correspondenceFreedomPrivacy
  | userRights
  | healthyDevelopment
  | socialEconomicNeeds
  deriving DecidableEq, Repr

@[legal_model] def legislativeGoals : LegalModel (List LegislativeGoal) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 1) "1"
        "为了保障邮政普遍服务，加强对邮政市场的监督管理，维护邮政通信与信息安全，保护通信自由和通信秘密，保护用户合法权益，促进邮政业健康发展，适应经济社会发展和人民生活需要，制定本法。"
     methods := [.literal]
     conclusion := "第1条并列确立邮政普遍服务保障、市场监管、通信信息安全、通信自由与秘密、用户权益、行业健康发展及经济社会生活需要七项立法目的。"
     scopeNote := "仅作第1条明列目的之结构化刻画，不直接由此推导出具体执法授权或处罚额度。" },
   [.universalService, .marketSupervision, .communicationInfoSecurity,
    .correspondenceFreedomPrivacy, .userRights, .healthyDevelopment, .socialEconomicNeeds]⟩

@[legal_model] def legislativeGoalTerms : LegalModel.EnumerationMapping legislativeGoals :=
  { entries := [
      ("保障邮政普遍服务", [.universalService]),
      ("加强对邮政市场的监督管理", [.marketSupervision]),
      ("维护邮政通信与信息安全", [.communicationInfoSecurity]),
      ("保护通信自由和通信秘密", [.correspondenceFreedomPrivacy]),
      ("保护用户合法权益", [.userRights]),
      ("促进邮政业健康发展", [.healthyDevelopment]),
      ("适应经济社会发展和人民生活需要", [.socialEconomicNeeds])] }

theorem legislativeGoals_complete (g : LegislativeGoal) :
    g ∈ legislativeGoals.expected := by
  cases g <;> decide

/-- 第 2 条邮政普遍服务定义与义务主体核验输入。 -/
@[legal_model] structure UniversalServiceInput where
  /-- 属于国家规定的业务范围。 -/
  prescribedScope : FactStatus
  /-- 符合国家规定的服务标准。 -/
  serviceStandard : FactStatus
  /-- 采用合理的资费标准。 -/
  reasonableTariff : FactStatus
  /-- 面向中华人民共和国境内所有用户持续提供。 -/
  continuousAllPrcUsers : FactStatus
  /-- 提供主体为邮政企业。 -/
  isPostalEnterprise : FactStatus

/-- 第 2 条：邮政普遍服务的法定四要件界定与邮政企业法定义务触发。 -/
@[legal_model] def universalServiceRule :
    LegalModel (UniversalServiceInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 2) "4"
        "本法所称邮政普遍服务，是指按照国家规定的业务范围、服务标准，以合理的资费标准，为中华人民共和国境内所有用户持续提供的邮政服务。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 2) "1"
         "国家保障中华人民共和国境内的邮政普遍服务。", .relatedProvision, "国家保障范围限于中华人民共和国境内。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 2) "2"
         "邮政企业按照国家规定承担提供邮政普遍服务的义务。", .relatedProvision, "承担主体法定为邮政企业。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 2) "3"
         "国务院和地方各级人民政府及其有关部门应当采取措施，支持邮政企业提供邮政普遍服务。", .relatedProvision, "政府支持义务另行核验。"⟩]
     conclusion := "第一分量核验是否同时具备国家规定业务范围、服务标准、合理资费及境内全用户持续提供四要件；第二分量核验是否由邮政企业依第2款承担法定普遍服务义务。"
     scopeNote := "仅核验第2条法定界定与主体归属，具体单件重量上限由第15条第1款确定。"
     externalFacts := ["国家规定业务范围、服务标准、合理资费标准、境内持续覆盖及邮政企业身份。"] },
   fun x =>
     let qualifies := FactStatus.all [x.prescribedScope, x.serviceStandard,
       x.reasonableTariff, x.continuousAllPrcUsers]
     (qualifies, x.isPostalEnterprise.and qualifies)⟩

theorem universalService_iff (x : UniversalServiceInput) :
    (universalServiceRule.expected x).1 = .established ↔
      x.prescribedScope = .established ∧ x.serviceStandard = .established ∧
      x.reasonableTariff = .established ∧ x.continuousAllPrcUsers = .established := by
  simp [universalServiceRule, FactStatus.all, fs_and_established]

theorem universalService_duty_requires_postal (x : UniversalServiceInput) :
    (universalServiceRule.expected x).2 = .established ↔
      x.isPostalEnterprise = .established ∧ (universalServiceRule.expected x).1 = .established := by
  simp [universalServiceRule, fs_and_established]

/-- 第 3 条通信检查与邮件汇款检查扣留核验输入。
不将国家安全、刑事侦查机关名单与一般行政监管混同。 -/
@[legal_model] structure CorrespondenceCheckInput where
  /-- 是否出于国家安全需要。 -/
  nationalSecurityNeed : FactStatus
  /-- 是否出于追查刑事犯罪需要。 -/
  criminalInvestigationNeed : FactStatus
  /-- 检查机关是否为公安机关。 -/
  byPublicSecurity : FactStatus
  /-- 检查机关是否为国家安全机关。 -/
  byStateSecurity : FactStatus
  /-- 检查机关是否为检察机关。 -/
  byProcuratorate : FactStatus
  /-- 是否依照法律规定的程序实施。 -/
  statutoryProcedure : FactStatus
  /-- 针对邮件、汇款检查或扣留时，是否存在法律另有规定之依据。 -/
  otherStatutoryBasis : FactStatus

/-- 第 3 条第 1–2 款：通信检查的闭环法定例外与邮件/汇款检查扣留之一般禁令。 -/
@[legal_model] def correspondenceProtection :
    LegalModel (CorrespondenceCheckInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 3) "1"
        "公民的通信自由和通信秘密受法律保护。除因国家安全或者追查刑事犯罪的需要，由公安机关、国家安全机关或者检察机关依照法律规定的程序对通信进行检查外，任何组织或者个人不得以任何理由侵犯公民的通信自由和通信秘密。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 3) "2"
         "除法律另有规定外，任何组织或者个人不得检查、扣留邮件、汇款。", .relatedProvision, "邮件、汇款检查扣留以法律明文另有规定为限。"⟩]
     conclusion := "第一分量核验通信检查是否同时满足法定事由（国家安全或追查刑事犯罪）、法定三类机关之一及法定程序；第二分量核验邮件/汇款检查或扣留是否具备第1款例外或第2款法律另有规定依据。"
     scopeNote := "严格依2015年修正文本刻画三类检查机关；2018年监察体制改革后监察机关之权限由《监察法》等另行核定，不擅自改写本条原文。"
     externalFacts := ["检查事由、实施机关身份、法定程序遵守情况及其他法律授权依据。"] },
   fun x =>
     let validCause := x.nationalSecurityNeed.or x.criminalInvestigationNeed
     let validOrgan := x.byPublicSecurity.or (x.byStateSecurity.or x.byProcuratorate)
     let commLawful := validCause.and (validOrgan.and x.statutoryProcedure)
     (commLawful, commLawful.or x.otherStatutoryBasis)⟩

theorem correspondence_inspection_iff (x : CorrespondenceCheckInput) :
    (correspondenceProtection.expected x).1 = .established ↔
      (x.nationalSecurityNeed = .established ∨ x.criminalInvestigationNeed = .established) ∧
      (x.byPublicSecurity = .established ∨ x.byStateSecurity = .established ∨
        x.byProcuratorate = .established) ∧
      x.statutoryProcedure = .established := by
  simp [correspondenceProtection, fs_and_established, fs_or_established]

theorem correspondence_blocks_unlisted_organ (c1 c2 proc other : FactStatus) :
    (correspondenceProtection.expected
      ⟨c1, c2, .negated, .negated, .negated, proc, other⟩).1 ≠ .established := by
  intro h
  rw [correspondence_inspection_iff] at h
  simp at h

theorem correspondence_requires_procedure (x : CorrespondenceCheckInput)
    (h : x.statutoryProcedure = .negated) :
    (correspondenceProtection.expected x).1 = .negated := by
  simp [correspondenceProtection, h, fs_and_negated]

theorem correspondence_mail_detention_iff (x : CorrespondenceCheckInput) :
    (correspondenceProtection.expected x).2 = .established ↔
      (correspondenceProtection.expected x).1 = .established ∨
      x.otherStatutoryBasis = .established := by
  simp [correspondenceProtection, fs_or_established]

/-- 第 4 条第 4 款邮政市场监管的五项法定原则。 -/
@[legal_model, legal_non_action] inductive SupervisionPrinciple where
  | openness
  | fairness
  | impartiality
  | encourageCompetition
  | promoteDevelopment
  deriving DecidableEq, Repr

@[legal_model] def supervisionPrinciples : LegalModel (List SupervisionPrinciple) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 4) "4"
        "国务院邮政管理部门和省、自治区、直辖市邮政管理机构以及省级以下邮政管理机构（以下统称邮政管理部门）对邮政市场实施监督管理，应当遵循公开、公平、公正以及鼓励竞争、促进发展的原则。"
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 4) "1"
         "国务院邮政管理部门负责对全国的邮政普遍服务和邮政市场实施监督管理。", .relatedProvision, "全国监管层级。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 4) "2"
         "省、自治区、直辖市邮政管理机构负责对本行政区域的邮政普遍服务和邮政市场实施监督管理。", .relatedProvision, "省级监管层级。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 4) "3"
         "按照国务院规定设立的省级以下邮政管理机构负责对本辖区的邮政普遍服务和邮政市场实施监督管理。", .relatedProvision, "省级以下监管层级须依国务院规定设立。"⟩]
     conclusion := "第4条确立全国、省级、依国务院规定设立的省级以下三级邮政管理部门体系，并明列五项市场监管原则。"
     scopeNote := "仅核对三级管辖层级与法定原则，不由此推定某项具体行政许可或强制措施已获授权。" },
   [.openness, .fairness, .impartiality, .encourageCompetition, .promoteDevelopment]⟩

@[legal_model] def supervisionPrincipleTerms : LegalModel.EnumerationMapping supervisionPrinciples :=
  { entries := [
      ("公开", [.openness]),
      ("公平", [.fairness]),
      ("公正", [.impartiality]),
      ("鼓励竞争", [.encourageCompetition]),
      ("促进发展", [.promoteDevelopment])] }

/-- 第 4 条第 1–3 款三级监管管辖匹配核验。 -/
@[legal_model] structure RegulatoryCompetenceInput where
  /-- 监管事项范围：全国、本省级行政区域或本辖区（对应1、2、3级）。 -/
  nationalScope : FactStatus
  provincialScope : FactStatus
  subProvincialScope : FactStatus
  /-- 实施机构层级与省级以下设立合法性。 -/
  isNationalDept : FactStatus
  isProvincialAgency : FactStatus
  isSubProvincialAgency : FactStatus
  subProvincialEstablishedByStateCouncilRule : FactStatus

@[legal_model] def regulatoryCompetence : LegalModel (RegulatoryCompetenceInput → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 4) "1"
        "国务院邮政管理部门负责对全国的邮政普遍服务和邮政市场实施监督管理。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 4) "2"
         "省、自治区、直辖市邮政管理机构负责对本行政区域的邮政普遍服务和邮政市场实施监督管理。", .relatedProvision, "省级行政区域管辖。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 4) "3"
         "按照国务院规定设立的省级以下邮政管理机构负责对本辖区的邮政普遍服务和邮政市场实施监督管理。", .relatedProvision, "省级以下机构须按国务院规定设立。"⟩]
     conclusion := "国务院邮政管理部门管辖全国；省级机构管辖本行政区域；省级以下机构须按国务院规定设立方能管辖本辖区。"
     scopeNote := "仅核验一般地域管辖层级；具体许可或审定职权另受第42、53条等专条限制。"
     externalFacts := ["事项地域层级、实施机构层级及省级以下机构是否按国务院规定设立。"] },
   fun x =>
     (x.isNationalDept.and x.nationalScope).or
       ((x.isProvincialAgency.and x.provincialScope).or
         (x.isSubProvincialAgency.and
           (x.subProvincialEstablishedByStateCouncilRule.and x.subProvincialScope)))⟩

theorem subProvincial_requires_state_council_establishment (x : RegulatoryCompetenceInput)
    (h1 : x.isNationalDept = .negated) (h2 : x.isProvincialAgency = .negated)
    (h3 : x.subProvincialEstablishedByStateCouncilRule = .negated) :
    regulatoryCompetence.expected x = .negated := by
  simp [regulatoryCompetence, h1, h2, h3, fs_or_negated, fs_and_negated]

/-- 第 5 条：国务院规定范围内信件寄递业务的邮政企业专营。 -/
@[legal_model] def letterMonopolyRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 5) "1"
        "国务院规定范围内的信件寄递业务，由邮政企业专营。"
     methods := [.literal]
     conclusion := "属于信件寄递业务且落入国务院规定专营范围时，非邮政企业经营构成违反专营；邮政企业经营则符合专营主体要求。"
     scopeNote := "返回主体是否违反第5条专营保留（established 表示非邮政企业侵入专营范围）。国务院具体专营范围须另依配套规定核定。"
     externalFacts := ["是否属于信件寄递业务、是否在国务院规定专营范围内、经营者是否为邮政企业。"] },
   fun isLetterDelivery inReservedScope isPostalEnterprise =>
     isLetterDelivery.and (inReservedScope.and isPostalEnterprise.not)⟩

theorem letterMonopoly_breach_iff (l r p : FactStatus) :
    letterMonopolyRule.expected l r p = .established ↔
      l = .established ∧ r = .established ∧ p = .negated := by
  simp [letterMonopolyRule, fs_and_established, fs_not_established]

/-- 第 6 条：邮政企业服务质量管理与安全保障义务（经第 59 条亦准用于快递企业）。 -/
@[legal_model] def qualityAndSafetyObligation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 6) "1"
        "邮政企业应当加强服务质量管理，完善安全保障措施，为用户提供迅速、准确、安全、方便的服务。"
     methods := [.literal]
     conclusion := "邮政企业须同时履行加强服务质量管理与完善安全保障措施两项核心义务。"
     scopeNote := "对邮政企业以外主体，仅在经第59条转致适用于快递企业时另核；本条本身不直接设定定额罚款。"
     externalFacts := ["是否属于受约束企业主体、服务质量管理落实情况及安全保障措施完善情况。"] },
   fun coveredEnterprise qualityManaged safetyMeasures =>
     if coveredEnterprise = .established then qualityManaged.and safetyMeasures
     else .undetermined⟩

theorem qualityAndSafety_iff (e q s : FactStatus) :
    qualityAndSafetyObligation.expected e q s = .established ↔
      e = .established ∧ q = .established ∧ s = .established := by
  simp [qualityAndSafetyObligation, fs_guarded_established, fs_and_established]

/-- 第 7 条：邮政管理部门、公安机关、国家安全机关和海关四部门安全协作义务。 -/
@[legal_model] structure SecurityCoordinationInput where
  postalRegulatorCooperated : FactStatus
  publicSecurityCooperated : FactStatus
  stateSecurityCooperated : FactStatus
  customsCooperated : FactStatus
  mechanismEstablished : FactStatus

@[legal_model] def fourOrganSecurityCoordination : LegalModel (SecurityCoordinationInput → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 7) "1"
        "邮政管理部门、公安机关、国家安全机关和海关应当相互配合，建立健全安全保障机制，加强对邮政通信与信息安全的监督管理，确保邮政通信与信息安全。"
     methods := [.literal]
     conclusion := "四类机关相互配合并建立健全安全保障机制均须满足，缺任一机关配合或机制缺位均不构成完整履行。"
     scopeNote := "仅核验四机关协同与机制建设，不赋予任一机关超越第3条、第61条法定边界的单方开拆信件权。"
     externalFacts := ["四机关实际配合情况及安全保障机制建立健全事实。"] },
   fun x => FactStatus.all [x.postalRegulatorCooperated, x.publicSecurityCooperated,
     x.stateSecurityCooperated, x.customsCooperated, x.mechanismEstablished]⟩

theorem fourOrganCoordination_iff (x : SecurityCoordinationInput) :
    fourOrganSecurityCoordination.expected x = .established ↔
      x.postalRegulatorCooperated = .established ∧ x.publicSecurityCooperated = .established ∧
      x.stateSecurityCooperated = .established ∧ x.customsCooperated = .established ∧
      x.mechanismEstablished = .established := by
  simp [fourOrganSecurityCoordination, FactStatus.all, fs_and_established]

/-! ## 第二章 邮政设施（第 8–13 条） -/

/-- 第 8 条第 3 款要求同步建设配套邮政普遍服务设施的五类建设/改建区域。 -/
@[legal_model, legal_non_action] inductive ConstructionZone where
  | urbanNewArea
  | independentMiningIndustrialArea
  | developmentZone
  | residentialArea
  | oldUrbanRedevelopment
  deriving DecidableEq, Repr

@[legal_model] def simultaneousFacilityZones : LegalModel (List ConstructionZone) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 8) "3"
        "建设城市新区、独立工矿区、开发区、住宅区或者对旧城区进行改建，应当同时建设配套的提供邮政普遍服务的邮政设施。"
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 8) "1"
         "邮政设施的布局和建设应当满足保障邮政普遍服务的需要。", .relatedProvision, "布局建设总要求。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 8) "2"
         "地方各级人民政府应当将邮政设施的布局和建设纳入城乡规划，对提供邮政普遍服务的邮政设施的建设给予支持，重点扶持农村边远地区邮政设施的建设。", .relatedProvision, "纳入城乡规划与农村边远扶持。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 8) "4"
         "提供邮政普遍服务的邮政设施等组成的邮政网络是国家重要的通信基础设施。", .relatedProvision, "通信基础设施法律定位。"⟩]
     conclusion := "五类新建或改建区域均触发同时建设配套提供邮政普遍服务邮政设施的法定义务。"
     scopeNote := "仅限五类明列建设/改建区域；配套设施是否实际符合国家标准由第9条第1款另核。" },
   [.urbanNewArea, .independentMiningIndustrialArea, .developmentZone,
    .residentialArea, .oldUrbanRedevelopment]⟩

@[legal_model] def simultaneousFacilityZoneTerms :
    LegalModel.EnumerationMapping simultaneousFacilityZones :=
  { entries := [
      ("城市新区", [.urbanNewArea]),
      ("独立工矿区", [.independentMiningIndustrialArea]),
      ("开发区", [.developmentZone]),
      ("住宅区", [.residentialArea]),
      ("旧城区进行改建", [.oldUrbanRedevelopment])] }

@[legal_model] def facilityPlanningCheck :
    LegalModel (Option ConstructionZone → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := simultaneousFacilityZones.reading.source
     methods := [.literal, .systematic]
     supporting := simultaneousFacilityZones.reading.supporting
     conclusion := "纳入城乡规划且对所列五类区域同步建设配套普遍服务设施，方满足第8条核心建设义务。"
     scopeNote := "区域类型不明时，同步配套判断保持未定。"
     externalFacts := ["项目所属区域类别、是否纳入城乡规划、是否同步建设配套普遍服务设施、是否满足普遍服务布局需要。"] },
   fun zone inPlanning meetsNeed builtSimultaneously =>
     match zone with
     | none => .undetermined
     | some _ => inPlanning.and (meetsNeed.and builtSimultaneously)⟩

theorem facilityPlanning_iff (z : ConstructionZone) (p m b : FactStatus) :
    facilityPlanningCheck.expected (some z) p m b = .established ↔
      p = .established ∧ m = .established ∧ b = .established := by
  simp [facilityPlanningCheck, fs_and_established]

/-- 第 9 条第 2 款应当设置提供邮政普遍服务营业场所的五类较大公共场所。 -/
@[legal_model, legal_non_action] inductive MandatoryOutletVenue where
  | station
  | airport
  | port
  | university
  | hotel
  deriving DecidableEq, Repr

@[legal_model] def mandatoryOutletVenues : LegalModel (List MandatoryOutletVenue) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 9) "2"
        "较大的车站、机场、港口、高等院校和宾馆应当设置提供邮政普遍服务的邮政营业场所。"
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 9) "1"
         "邮政设施应当按照国家规定的标准设置。", .relatedProvision, "设置须符合国家规定标准。"⟩]
     conclusion := "较大的车站、机场、港口、高等院校和宾馆五类场所须设置提供邮政普遍服务的邮政营业场所，且须符合国家标准。"
     scopeNote := "“较大”属开放性规模判断，须由外部事实核定，不以固定面积或客流数字擅自封闭。第9条第3款撤点审批另见 PostalServices.Access。" },
   [.station, .airport, .port, .university, .hotel]⟩

@[legal_model] def mandatoryOutletVenueTerms :
    LegalModel.EnumerationMapping mandatoryOutletVenues :=
  { entries := [
      ("车站", [.station]),
      ("机场", [.airport]),
      ("港口", [.port]),
      ("高等院校", [.university]),
      ("宾馆", [.hotel])] }

@[legal_model] def publicVenueOutletDuty :
    LegalModel (Option MandatoryOutletVenue → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := mandatoryOutletVenues.reading.source
     methods := [.literal, .systematic]
     supporting := mandatoryOutletVenues.reading.supporting
     conclusion := "属于五类场所且经核定达到“较大”规模时，须按国家规定标准设置提供邮政普遍服务的营业场所。"
     scopeNote := "场所不属于五类或规模未核定时保持未定；不取代第9条第3款告知与审批检查。"
     externalFacts := ["场所类别、是否达到较大规模、是否已设普遍服务营业场所、是否符合国家标准。"] },
   fun venue isLarge hasUniversalOutlet meetsNationalStd =>
     match venue with
     | none => .undetermined
     | some _ => if isLarge = .established then hasUniversalOutlet.and meetsNationalStd
                 else .undetermined⟩

theorem publicVenueOutlet_iff (v : MandatoryOutletVenue) (o s : FactStatus) :
    publicVenueOutletDuty.expected (some v) .established o s = .established ↔
      o = .established ∧ s = .established := by
  simp [publicVenueOutletDuty, fs_and_established]

/-- 第 10 条第 2 款城镇居民楼信报箱验收与逾期代履行费用承担核验输入。 -/
@[legal_model] structure LetterboxEnforcementInput where
  isUrbanResidentialBuilding : FactStatus
  installedToStandard : FactStatus
  passedStandardAcceptance : FactStatus
  rectificationOrdered : FactStatus
  deadlineExpiredUncured : FactStatus

/-- 第 10 条：接收邮件场所义务与城镇居民楼信报箱两阶段代履行规则。
输出 `(合规验收, 触发代履行并由建设单位承担费用)`。 -/
@[legal_model] def letterboxEnforcement :
    LegalModel (LetterboxEnforcementInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 10) "2"
        "建设城镇居民楼应当设置接收邮件的信报箱，并按照国家规定的标准验收。建设单位未按照国家规定的标准设置信报箱的，由邮政管理部门责令限期改正；逾期未改正的，由邮政管理部门指定其他单位设置信报箱，所需费用由该居民楼的建设单位承担。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 10) "1"
         "机关、企业事业单位应当设置接收邮件的场所。农村地区应当逐步设置村邮站或者其他接收邮件的场所。", .relatedProvision, "一般单位及农村接收场所另行核验。"⟩]
     conclusion := "城镇居民楼须按国家标准设置并验收信报箱；仅在未按标准设置、经邮政管理部门责令限期改正且逾期未改正时，方可指定其他单位代为设置并由建设单位承担费用。"
     scopeNote := "第10条仅规定限期改正与逾期代履行费用承担，不自行创设罚款；非城镇居民楼情形保持未定。"
     externalFacts := ["城镇居民楼属性、按国标设置与验收事实、责令限期改正及逾期未改正事实。"] },
   fun x =>
     if x.isUrbanResidentialBuilding = .established then
       (x.installedToStandard.and x.passedStandardAcceptance,
        x.installedToStandard.not.and (x.rectificationOrdered.and x.deadlineExpiredUncured))
     else (.undetermined, .undetermined)⟩

theorem letterbox_substitute_requires_order_and_expiry (x : LetterboxEnforcementInput) :
    (letterboxEnforcement.expected x).2 = .established ↔
      x.isUrbanResidentialBuilding = .established ∧ x.installedToStandard = .negated ∧
      x.rectificationOrdered = .established ∧ x.deadlineExpiredUncured = .established := by
  simp [letterboxEnforcement, pair_snd_ite, fs_guarded_established,
    fs_and_established, fs_not_established]

theorem letterbox_no_substitute_before_order (a e : FactStatus) :
    (letterboxEnforcement.expected ⟨.established, .negated, a, .negated, e⟩).2 = .negated := by
  simp [letterboxEnforcement, fs_and_negated]

/-- 第 11 条：邮件处理场所设计与建设须同时满足国家安全机关和海关履职要求（第 59 条亦准用于快件处理场所）。 -/
@[legal_model] def processingFacilityDesignCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 11) "1"
        "邮件处理场所的设计和建设，应当符合国家安全机关和海关依法履行职责的要求。"
     methods := [.literal]
     conclusion := "邮件（或经第59条准用的快件）处理场所的设计和建设，须同时符合国家安全机关和海关依法履职两项要求。"
     scopeNote := "缺少任一机关要求即不合格；具体技术验收标准须依国家安全机关和海关规定另核。"
     externalFacts := ["是否属邮件/快件处理场所、是否符合国安机关履职要求、是否符合海关履职要求。"] },
   fun isProcessingFacility meetsStateSecurity meetsCustoms =>
     if isProcessingFacility = .established then meetsStateSecurity.and meetsCustoms
     else .undetermined⟩

theorem processingFacility_iff (p s c : FactStatus) :
    processingFacilityDesignCheck.expected p s c = .established ↔
      p = .established ∧ s = .established ∧ c = .established := by
  simp [processingFacilityDesignCheck, fs_guarded_established, fs_and_established]

/-- 第 12 条：征收邮政营业场所或邮件处理场所的“先妥善安排、后征收”前置禁令及过渡保障义务。 -/
@[legal_model] structure ExpropriationInput where
  /-- 征收对象为邮政营业场所或邮件处理场所。 -/
  isProtectedPostalFacility : FactStatus
  /-- 城乡规划主管部门已根据保障邮政普遍服务要求作出重新设置妥善安排。 -/
  resettlementArranged : FactStatus
  /-- 实际重新设置是否已完成。 -/
  resettlementCompleted : FactStatus
  /-- 重新设置前邮政企业是否采取措施保证普遍服务正常进行。 -/
  continuityMeasuresTaken : FactStatus

/-- 输出 `(是否允许实施征收, 重新设置前过渡服务保障是否合规)`。 -/
@[legal_model] def expropriationGuard :
    LegalModel (ExpropriationInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 12) "1"
        "征收邮政营业场所或者邮件处理场所的，城乡规划主管部门应当根据保障邮政普遍服务的要求，对邮政营业场所或者邮件处理场所的重新设置作出妥善安排；未作出妥善安排前，不得征收。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 12) "2"
         "邮政营业场所或者邮件处理场所重新设置前，邮政企业应当采取措施，保证邮政普遍服务的正常进行。", .relatedProvision, "重新设置前过渡期服务保障义务。"⟩]
     conclusion := "未由城乡规划主管部门作出重新设置妥善安排前，禁止实施征收；重新设置完成前，邮政企业须采取保障措施维持普遍服务。"
     scopeNote := "仅判断法定前置条件与过渡保障，不评定拆迁补偿金额是否充分；机构改革后城乡规划职能转由自然资源主管部门承接须外部核定。"
     externalFacts := ["征收对象属性、重新设置妥善安排是否已作出、是否已完成重设、企业过渡措施是否到位。"] },
   fun x =>
     if x.isProtectedPostalFacility = .established then
       (x.resettlementArranged,
        x.resettlementCompleted.or x.continuityMeasuresTaken)
     else (.undetermined, .undetermined)⟩

theorem expropriation_barred_without_resettlement (c m : FactStatus) :
    (expropriationGuard.expected ⟨.established, .negated, c, m⟩).1 = .negated := rfl

theorem expropriation_continuity_required_before_completion (a m : FactStatus) :
    (expropriationGuard.expected ⟨.established, a, .negated, m⟩).2 = .established ↔
      m = .established := by
  simp [expropriationGuard, fs_or_established]

/-- 第 13 条：邮政企业经常性维护义务与任何单位个人不得损毁或影响正常使用禁令。 -/
@[legal_model] def facilityMaintenanceAndIntegrity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 13) "1"
        "邮政企业应当对其设置的邮政设施进行经常性维护，保证邮政设施的正常使用。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 13) "2"
         "任何单位和个人不得损毁邮政设施或者影响邮政设施的正常使用。", .relatedProvision, "普遍禁止损毁或妨碍正常使用，衔接第80条第1项治安处罚。"⟩]
     conclusion := "第一分量核验邮政企业对其设置设施是否尽到经常性维护；第二分量核验是否存在损毁邮政设施或影响其正常使用的禁止行为。"
     scopeNote := "第二分量仅判定是否触犯第13条第2款禁令，具体治安处罚或刑事责任另由第80、82条核定。"
     externalFacts := ["邮政企业经常性维护事实、损毁设施事实、影响设施正常使用事实。"] },
   fun maintained damaged impaired =>
     (maintained, damaged.or impaired)⟩

theorem facility_interference_iff (m d i : FactStatus) :
    (facilityMaintenanceAndIntegrity.expected m d i).2 = .established ↔
      d = .established ∨ i = .established := by
  simp [facilityMaintenanceAndIntegrity, fs_or_established]

/-! ## 三态否定与完整刻画补充定理 -/

theorem universalService_negated_iff (x : UniversalServiceInput) :
    ((universalServiceRule.expected x).1 = .negated ↔
      x.prescribedScope = .negated ∨
      x.serviceStandard = .negated ∨
      x.reasonableTariff = .negated ∨
      x.continuousAllPrcUsers = .negated) ∧
    ((universalServiceRule.expected x).2 = .negated ↔
      x.isPostalEnterprise = .negated ∨
      x.prescribedScope = .negated ∨
      x.serviceStandard = .negated ∨
      x.reasonableTariff = .negated ∨
      x.continuousAllPrcUsers = .negated) := by
  simp [universalServiceRule, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem correspondence_protection_negated_iff (x : CorrespondenceCheckInput) :
    ((correspondenceProtection.expected x).1 = .negated ↔
      (x.nationalSecurityNeed = .negated ∧ x.criminalInvestigationNeed = .negated) ∨
      (x.byPublicSecurity = .negated ∧ x.byStateSecurity = .negated ∧
       x.byProcuratorate = .negated) ∨
      x.statutoryProcedure = .negated) ∧
    ((correspondenceProtection.expected x).2 = .negated ↔
      ((x.nationalSecurityNeed = .negated ∧ x.criminalInvestigationNeed = .negated) ∨
       (x.byPublicSecurity = .negated ∧ x.byStateSecurity = .negated ∧
        x.byProcuratorate = .negated) ∨
       x.statutoryProcedure = .negated) ∧
      x.otherStatutoryBasis = .negated) := by
  simp [correspondenceProtection, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem regulatoryCompetence_tristate_iff (x : RegulatoryCompetenceInput) :
    (regulatoryCompetence.expected x = .established ↔
      (x.isNationalDept = .established ∧ x.nationalScope = .established) ∨
      (x.isProvincialAgency = .established ∧ x.provincialScope = .established) ∨
      (x.isSubProvincialAgency = .established ∧
       x.subProvincialEstablishedByStateCouncilRule = .established ∧
       x.subProvincialScope = .established)) ∧
    (regulatoryCompetence.expected x = .negated ↔
      (x.isNationalDept = .negated ∨ x.nationalScope = .negated) ∧
      (x.isProvincialAgency = .negated ∨ x.provincialScope = .negated) ∧
      (x.isSubProvincialAgency = .negated ∨
       x.subProvincialEstablishedByStateCouncilRule = .negated ∨
       x.subProvincialScope = .negated)) := by
  simp [regulatoryCompetence, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem letterMonopoly_breach_negated_iff (l r p : FactStatus) :
    letterMonopolyRule.expected l r p = .negated ↔
      l = .negated ∨ r = .negated ∨ p = .established := by
  simp [letterMonopolyRule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem qualityAndSafety_negated_iff (e q s : FactStatus) :
    qualityAndSafetyObligation.expected e q s = .negated ↔
      e = .established ∧ (q = .negated ∨ s = .negated) := by
  cases e <;>
    simp [qualityAndSafetyObligation, FactStatus.and_eq_negated_iff]

theorem fourOrganCoordination_negated_iff (x : SecurityCoordinationInput) :
    fourOrganSecurityCoordination.expected x = .negated ↔
      x.postalRegulatorCooperated = .negated ∨
      x.publicSecurityCooperated = .negated ∨
      x.stateSecurityCooperated = .negated ∨
      x.customsCooperated = .negated ∨
      x.mechanismEstablished = .negated := by
  simp [fourOrganSecurityCoordination, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem facilityPlanning_tristate_iff (z : Option ConstructionZone) (p m b : FactStatus) :
    (facilityPlanningCheck.expected z p m b = .established ↔
      z.isSome = true ∧ p = .established ∧ m = .established ∧ b = .established) ∧
    (facilityPlanningCheck.expected z p m b = .negated ↔
      z.isSome = true ∧ (p = .negated ∨ m = .negated ∨ b = .negated)) := by
  cases z <;>
    simp [facilityPlanningCheck, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem publicVenueOutlet_tristate_iff (v : Option MandatoryOutletVenue)
    (lg o s : FactStatus) :
    (publicVenueOutletDuty.expected v lg o s = .established ↔
      v.isSome = true ∧ lg = .established ∧ o = .established ∧ s = .established) ∧
    (publicVenueOutletDuty.expected v lg o s = .negated ↔
      v.isSome = true ∧ lg = .established ∧ (o = .negated ∨ s = .negated)) := by
  cases v <;> cases lg <;>
    simp [publicVenueOutletDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem letterboxEnforcement_tristate_iff (x : LetterboxEnforcementInput) :
    ((letterboxEnforcement.expected x).1 = .established ↔
      x.isUrbanResidentialBuilding = .established ∧
      x.installedToStandard = .established ∧
      x.passedStandardAcceptance = .established) ∧
    ((letterboxEnforcement.expected x).1 = .negated ↔
      x.isUrbanResidentialBuilding = .established ∧
      (x.installedToStandard = .negated ∨ x.passedStandardAcceptance = .negated)) ∧
    ((letterboxEnforcement.expected x).2 = .negated ↔
      x.isUrbanResidentialBuilding = .established ∧
      (x.installedToStandard = .established ∨
       x.rectificationOrdered = .negated ∨
       x.deadlineExpiredUncured = .negated)) := by
  cases h : x.isUrbanResidentialBuilding <;>
    simp [letterboxEnforcement, h, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem processingFacility_negated_iff (p s c : FactStatus) :
    processingFacilityDesignCheck.expected p s c = .negated ↔
      p = .established ∧ (s = .negated ∨ c = .negated) := by
  cases p <;>
    simp [processingFacilityDesignCheck, FactStatus.and_eq_negated_iff]

theorem expropriationGuard_tristate_iff (x : ExpropriationInput) :
    ((expropriationGuard.expected x).1 = .established ↔
      x.isProtectedPostalFacility = .established ∧ x.resettlementArranged = .established) ∧
    ((expropriationGuard.expected x).1 = .negated ↔
      x.isProtectedPostalFacility = .established ∧ x.resettlementArranged = .negated) ∧
    ((expropriationGuard.expected x).2 = .established ↔
      x.isProtectedPostalFacility = .established ∧
      (x.resettlementCompleted = .established ∨ x.continuityMeasuresTaken = .established)) ∧
    ((expropriationGuard.expected x).2 = .negated ↔
      x.isProtectedPostalFacility = .established ∧
      x.resettlementCompleted = .negated ∧ x.continuityMeasuresTaken = .negated) := by
  cases h : x.isProtectedPostalFacility <;>
    simp [expropriationGuard, h, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem facility_maintenance_tristate_iff (m d i : FactStatus) :
    (facilityMaintenanceAndIntegrity.expected m d i).1 = m ∧
    ((facilityMaintenanceAndIntegrity.expected m d i).2 = .negated ↔
      d = .negated ∧ i = .negated) := by
  simp [facilityMaintenanceAndIntegrity, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Economic.PostalLaw.GeneralAndFacilities
