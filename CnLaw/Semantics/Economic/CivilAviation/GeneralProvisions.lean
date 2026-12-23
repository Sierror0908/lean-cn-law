import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第一章：总则（第 1–10 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第一章总则全部 10 条（第 1–10 条）进行纯内核三态建模与全称双向性质证明，涵盖立法目的、领空范围与完全排他主权、
民用航空事业根本原则、统一监督管理与地区授权监管、发展规划编制、四大投资领域及外商投资叠加准入、
国家支持保障、生态环境保护与温室气体减排、安全生产主体责任与双重预防机制以及突出贡献表彰奖励。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.GeneralProvisions

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第一条至第三条：立法目的、领空主权与根本原则 -/

/-- 第一条明列的四项立法目的。 -/
@[legal_model, legal_non_action] inductive Art1LegislativePurpose where
  | safeguardAirspaceSovereigntyAndAviationRights
  | ensureSafeAndOrderlyAviationActivities
  | protectLegitimateRightsOfParties
  | promoteHighQualityAviationDevelopment
  deriving DecidableEq, Repr

/-- 第一条：立法目的范围模型。 -/
@[legal_model] def art1LegislativePurposesModel : LegalModel (List Art1LegislativePurpose) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 1, "1"⟩
      "为了维护国家的领空主权和民用航空权利，保障民用航空活动安全、有序进行，保护民用航空活动当事人各方的合法权益，促进民用航空事业高质量发展，制定本法。")
    "完整列明本法维护领空主权与民用航空权利、保障安全有序、保护各方合法权益及促进高质量发展四项立法目的。"
    "用于总则立法宗旨对齐校验，不替代具体行为规范要件。"
    [.safeguardAirspaceSovereigntyAndAviationRights, .ensureSafeAndOrderlyAviationActivities,
     .protectLegitimateRightsOfParties, .promoteHighQualityAviationDevelopment]

/-- 第一条四项立法目的词项映射。 -/
@[legal_model] def art1LegislativePurposesMapping :
    LegalModel.EnumerationMapping art1LegislativePurposesModel :=
  art1LegislativePurposesModel.mapAtoms
    [("维护国家的领空主权和民用航空权利", .safeguardAirspaceSovereigntyAndAviationRights),
     ("保障民用航空活动安全、有序进行", .ensureSafeAndOrderlyAviationActivities),
     ("保护民用航空活动当事人各方的合法权益", .protectLegitimateRightsOfParties),
     ("促进民用航空事业高质量发展", .promoteHighQualityAviationDevelopment)]

/-- 第一条：民用航空治理举措与四项立法目的全量对齐判断。 -/
@[legal_model] def art1PurposeAlignmentModel :
    LegalModel ((Art1LegislativePurpose → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 1, "1"⟩
      "为了维护国家的领空主权和民用航空权利，保障民用航空活动安全、有序进行，保护民用航空活动当事人各方的合法权益，促进民用航空事业高质量发展，制定本法。")
    "判断民用航空治理与执法活动是否同时契合本条四项法定立法目的。"
    "四项立法目的采用强克莱尼合取，任一项未核定则结果保持未决。"
    (fun aligned => allOf (art1LegislativePurposesModel.expected.map aligned))
    (externalFacts := ["举措是否分别契合第一条四项立法目的。"])

/-- 第一条：立法目的四要件全称充要条件。 -/
theorem art1_purpose_alignment_iff (a : Art1LegislativePurpose → FactStatus) :
    (art1PurposeAlignmentModel.expected a = .established ↔
      a .safeguardAirspaceSovereigntyAndAviationRights = .established ∧
      a .ensureSafeAndOrderlyAviationActivities = .established ∧
      a .protectLegitimateRightsOfParties = .established ∧
      a .promoteHighQualityAviationDevelopment = .established) ∧
    (art1PurposeAlignmentModel.expected a = .negated ↔
      a .safeguardAirspaceSovereigntyAndAviationRights = .negated ∨
      a .ensureSafeAndOrderlyAviationActivities = .negated ∨
      a .protectLegitimateRightsOfParties = .negated ∨
      a .promoteHighQualityAviationDevelopment = .negated) := by
  simp [art1PurposeAlignmentModel, art1LegislativePurposesModel, LegalModel.literal, allOf,
    and_est_iff, and_neg_iff]

/-- 第二条：空域所属底域类别。 -/
@[legal_model, legal_non_action] inductive Art2AirspaceBaseDomain where
  | landTerritory
  | territorialWaters
  deriving DecidableEq, Repr

/-- 第二条：中华人民共和国领空界定范围模型。 -/
@[legal_model] def art2AirspaceBaseDomainsModel : LegalModel (List Art2AirspaceBaseDomain) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 2, "1"⟩
      "中华人民共和国的领陆和领水之上的空域为中华人民共和国领空。中华人民共和国对领空享有完全的、排他的主权。")
    "领陆之上与领水之上的空域构成中华人民共和国领空，国家对其享有完全的、排他的主权。"
    "不涵盖公海或他国领土上空；内水与领海均属领水范畴，具体边界依相关海洋法核定。"
    [.landTerritory, .territorialWaters]

/-- 第二条领空底域词项映射。 -/
@[legal_model] def art2AirspaceBaseDomainsMapping :
    LegalModel.EnumerationMapping art2AirspaceBaseDomainsModel :=
  art2AirspaceBaseDomainsModel.mapAtoms
    [("领陆", .landTerritory), ("领水", .territorialWaters)]

/-- 第二条：判定目标空域是否属于中华人民共和国领空并受完全排他主权支配。
返回（属于中国领空，中国享有完全且排他的主权）。 -/
@[legal_model] def art2AirspaceSovereigntyModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 2, "1"⟩
      "中华人民共和国的领陆和领水之上的空域为中华人民共和国领空。中华人民共和国对领空享有完全的、排他的主权。")
    "位于中华人民共和国领陆之上或者领水之上的空域即为中华人民共和国领空，国家对其享有完全的、排他的主权。"
    "两项输出同步反映领空界定与完全排他主权归属。"
    (fun aboveLandTerritory aboveTerritorialWaters =>
      let isPrcAirspace := aboveLandTerritory.or aboveTerritorialWaters
      (isPrcAirspace, isPrcAirspace))
    (externalFacts := ["目标空域是否位于中华人民共和国领陆之上、是否位于中华人民共和国领水之上。"])

/-- 第二条：领空界定与完全排他主权全称充要条件。 -/
theorem art2_airspace_sovereignty_iff (land waters : FactStatus) :
    ((art2AirspaceSovereigntyModel.expected land waters).1 = .established ↔
      land = .established ∨ waters = .established) ∧
    ((art2AirspaceSovereigntyModel.expected land waters).1 = .negated ↔
      land = .negated ∧ waters = .negated) ∧
    ((art2AirspaceSovereigntyModel.expected land waters).2 =
      (art2AirspaceSovereigntyModel.expected land waters).1) := by
  simp [art2AirspaceSovereigntyModel, LegalModel.literal, or_est_iff, or_neg_iff]

/-- 第三条：民用航空事业根本原则遵循判定。 -/
@[legal_model] def art3GuidingPrinciplesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 3, "1"⟩
      "民用航空事业坚持中国共产党的领导，坚持以人民为中心，坚持安全第一，统筹发展和安全，为全面建设社会主义现代化国家提供有力支撑。")
    "民用航空事业须同时坚持中国共产党的领导、以人民为中心、安全第一及统筹发展和安全四项根本原则。"
    "四项原则并列合取，缺失任一项即构成原则偏离。"
    (fun partyLeadership peopleCentered safetyFirst coordinateDevAndSafety =>
      partyLeadership.and (peopleCentered.and (safetyFirst.and coordinateDevAndSafety)))
    (externalFacts := ["是否坚持中国共产党领导、以人民为中心、安全第一、统筹发展和安全。"])

/-- 第三条：四项根本原则全称充要条件。 -/
theorem art3_guiding_principles_iff (p1 p2 p3 p4 : FactStatus) :
    (art3GuidingPrinciplesModel.expected p1 p2 p3 p4 = .established ↔
      p1 = .established ∧ p2 = .established ∧ p3 = .established ∧ p4 = .established) ∧
    (art3GuidingPrinciplesModel.expected p1 p2 p3 p4 = .negated ↔
      p1 = .negated ∨ p2 = .negated ∨ p3 = .negated ∨ p4 = .negated) := by
  simp [art3GuidingPrinciplesModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第四条至第六条：监管体制、发展规划与投资准入 -/

/-- 第四条第一、二款：国务院民用航空主管部门职权与地区民用航空管理机构授权监管。
输入：（是否系国务院民航主管部门行使统一监管，拟发布规定决定是否符合上位法且在权限内，
是否系国务院民航主管部门设立的地区管理机构，是否获得民航主管部门授权，是否在辖区内实施监管）。
返回（全国统一监管适格，规章决定发布适格，地区授权监管适格）。 -/
@[legal_model] def art4SupervisionAuthorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 4, "1"⟩
      "国务院民用航空主管部门对全国民用航空活动实施统一监督管理；根据法律、行政法规和国务院的决定、命令，在本部门的权限内，发布有关民用航空活动的规定、决定。")
    "全国民用航空活动由国务院民用航空主管部门统一监管并在法定权限内发布规定决定；地区民用航空管理机构仅在获授权且于该地区范围内实施监管。"
    "三项输出分别锁定全国统一监管、权限内规章决定发布与地区授权监管合法性。"
    (fun isNationalAuthority withinLawAndCompetence isRegionalAgency hasNationalAuth inAssignedRegion =>
      (isNationalAuthority,
       isNationalAuthority.and withinLawAndCompetence,
       isRegionalAgency.and (hasNationalAuth.and inAssignedRegion)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 4, "2"⟩
        "国务院民用航空主管部门设立的地区民用航空管理机构依照国务院民用航空主管部门的授权，监督管理各该地区的民用航空活动。")
        "第二款：地区民用航空管理机构依授权监管本地区活动。"])
    (externalFacts := ["主体是否国务院民航主管部门、规定决定是否符合法律行政法规和国务院决定命令且在本部门权限内、是否设立的地区民航管理机构、是否获授权、是否在所辖地区内。"])

/-- 第四条：全国统一监管、规章决定发布与地区授权监管三输出全称充要条件。 -/
theorem art4_supervision_authority_iff (nat comp reg auth region : FactStatus) :
    ((art4SupervisionAuthorityModel.expected nat comp reg auth region).1 = .established ↔
      nat = .established) ∧
    ((art4SupervisionAuthorityModel.expected nat comp reg auth region).1 = .negated ↔
      nat = .negated) ∧
    ((art4SupervisionAuthorityModel.expected nat comp reg auth region).2.1 = .established ↔
      nat = .established ∧ comp = .established) ∧
    ((art4SupervisionAuthorityModel.expected nat comp reg auth region).2.1 = .negated ↔
      nat = .negated ∨ comp = .negated) ∧
    ((art4SupervisionAuthorityModel.expected nat comp reg auth region).2.2 = .established ↔
      reg = .established ∧ auth = .established ∧ region = .established) ∧
    ((art4SupervisionAuthorityModel.expected nat comp reg auth region).2.2 = .negated ↔
      reg = .negated ∨ auth = .negated ∨ region = .negated) := by
  simp [art4SupervisionAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第五条：民用航空发展规划编制合规判定。 -/
@[legal_model] def art5DevelopmentPlanModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 5, "1"⟩
      "国务院民用航空主管部门会同国务院有关部门依据国民经济和社会发展规划、综合交通运输规划，编制民用航空发展规划。")
    "民用航空发展规划须由国务院民用航空主管部门会同国务院有关部门，依据国民经济和社会发展规划及综合交通运输规划共同编制。"
    "单独编制或脱离两项上位规划依据均不符合本条程序与依据要求。"
    (fun ledByCaac joinedByStateCouncilDepts basedOnNatEconPlan basedOnTransportPlan =>
      ledByCaac.and (joinedByStateCouncilDepts.and (basedOnNatEconPlan.and basedOnTransportPlan)))
    (externalFacts := ["是否由国务院民航主管部门牵头、是否会同国务院有关部门、是否依据国民经济和社会发展规划、是否依据综合交通运输规划。"])

/-- 第五条：发展规划编制主体与上位规划依据全称充要条件。 -/
theorem art5_development_plan_iff (caac depts econ trans : FactStatus) :
    (art5DevelopmentPlanModel.expected caac depts econ trans = .established ↔
      caac = .established ∧ depts = .established ∧ econ = .established ∧ trans = .established) ∧
    (art5DevelopmentPlanModel.expected caac depts econ trans = .negated ↔
      caac = .negated ∨ depts = .negated ∨ econ = .negated ∨ trans = .negated) := by
  simp [art5DevelopmentPlanModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第六条第一款明列的四大民用航空投资领域。 -/
@[legal_model, legal_non_action] inductive Art6InvestmentSector where
  | publicAirTransport
  | generalAviation
  | civilAirport
  | airTrafficManagement
  deriving DecidableEq, Repr

/-- 第六条第一款：民用航空投资领域范围模型。 -/
@[legal_model] def art6InvestmentSectorsModel : LegalModel (List Art6InvestmentSector) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 6, "1"⟩
      "投资公共航空运输、通用航空、民用机场、空中交通管理等领域，应当符合法律、行政法规和国务院民用航空主管部门有关规定。")
    "明列公共航空运输、通用航空、民用机场与空中交通管理四类核心投资领域。"
    "条文使用“等领域”表明系开放列举，此处精确核验四类核心领域及外商投资叠加准入。"
    [.publicAirTransport, .generalAviation, .civilAirport, .airTrafficManagement]

/-- 第六条第一款投资领域词项映射。 -/
@[legal_model] def art6InvestmentSectorsMapping :
    LegalModel.EnumerationMapping art6InvestmentSectorsModel :=
  art6InvestmentSectorsModel.mapAtoms
    [("公共航空运输", .publicAirTransport),
     ("通用航空", .generalAviation),
     ("民用机场", .civilAirport),
     ("空中交通管理", .airTrafficManagement)]

/-- 第六条第一、二款：民用航空投资合规判定（区分一般投资与外商投资叠加准入）。 -/
@[legal_model] def art6InvestmentComplianceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 6, "1"⟩
      "投资公共航空运输、通用航空、民用机场、空中交通管理等领域，应当符合法律、行政法规和国务院民用航空主管部门有关规定。")
    "凡投资民用航空领域须符合法律、行政法规和民航主管部门规定；若属外商投资，还须额外符合外商投资法律、行政法规和国家有关规定。"
    "非外商投资不触发第二款额外要件；外商投资两款要求须同时满足。"
    (fun compliesLawAndAdminReg compliesCaacRules isForeignInvestment compliesForeignInvRules =>
      let generalOk := compliesLawAndAdminReg.and compliesCaacRules
      let foreignExtraOk := isForeignInvestment.not.or compliesForeignInvRules
      generalOk.and foreignExtraOk)
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 6, "2"⟩
        "外商投资民用航空业的，还应当符合关于外商投资的法律、行政法规和国家有关规定。")
        "第二款：外商投资民用航空业的叠加准入条件。"])
    (externalFacts := ["是否符合法律和行政法规、是否符合国务院民航主管部门规定、是否属于外商投资民用航空业、是否符合外商投资相关法规及国家规定。"])

/-- 第六条：一般投资与外商投资叠加准入全称充要条件。 -/
theorem art6_investment_compliance_iff (law caac foreign finv : FactStatus) :
    (art6InvestmentComplianceModel.expected law caac foreign finv = .established ↔
      law = .established ∧ caac = .established ∧
      (foreign = .negated ∨ finv = .established)) ∧
    (art6InvestmentComplianceModel.expected law caac foreign finv = .negated ↔
      law = .negated ∨ caac = .negated ∨
      (foreign = .established ∧ finv = .negated)) := by
  simp [art6InvestmentComplianceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-! ## 第七条至第十条：国家保障、生态减排、安全生产双重预防与表彰奖励 -/

/-- 第七条：国家支持民用航空高质量发展五项职责履行判定。 -/
@[legal_model] def art7StateSupportModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 7, "1"⟩
      "国家加强民用航空基础设施建设，鼓励和支持民用航空科学技术研究，发展民用航空教育事业，加大民用航空专业人才培养力度，提升民用航空安全保障水平和服务质量，推动民用航空事业高质量发展。")
    "国家统筹推进基础设施建设、科技研究、教育发展、专业人才培养及安全保障与服务质量提升五项支持举措。"
    "用于检验国家配套支持体系五项法定维度的完整性。"
    (fun infra sciTech education talent safetyAndService =>
      infra.and (sciTech.and (education.and (talent.and safetyAndService))))
    (externalFacts := ["是否分别落实基础设施建设、科技研究、教育事业、专业人才培养、安全保障与服务质量提升五项任务。"])

/-- 第七条：国家支持保障五要件全称充要条件。 -/
theorem art7_state_support_iff (i s e t q : FactStatus) :
    (art7StateSupportModel.expected i s e t q = .established ↔
      i = .established ∧ s = .established ∧ e = .established ∧ t = .established ∧ q = .established) ∧
    (art7StateSupportModel.expected i s e t q = .negated ↔
      i = .negated ∨ s = .negated ∨ e = .negated ∨ t = .negated ∨ q = .negated) := by
  simp [art7StateSupportModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第八条：民用航空活动生态环境保护与双控减排义务。 -/
@[legal_model] def art8EcoProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 8, "1"⟩
      "从事民用航空活动应当遵守生态环境保护的法律、法规和国家有关规定，控制并减少污染物和温室气体排放。")
    "从事民用航空活动须遵守生态环保法规规定，并同时控制减少污染物排放与温室气体排放。"
    "未从事民用航空活动时不触发本条义务。"
    (fun engagedInCivilAviation compliesEcoLaws controlsPollutants controlsGhg =>
      engagedInCivilAviation.not.or (compliesEcoLaws.and (controlsPollutants.and controlsGhg)))
    (externalFacts := ["是否从事民用航空活动、是否遵守生态环保法律法规和国家规定、是否控制减少污染物排放、是否控制减少温室气体排放。"])

/-- 第八条：生态环保与污染物及温室气体双减排全称充要条件。 -/
theorem art8_eco_protection_iff (eng law pol ghg : FactStatus) :
    (art8EcoProtectionModel.expected eng law pol ghg = .established ↔
      eng = .negated ∨ (law = .established ∧ pol = .established ∧ ghg = .established)) ∧
    (art8EcoProtectionModel.expected eng law pol ghg = .negated ↔
      eng = .established ∧ (law = .negated ∨ pol = .negated ∨ ghg = .negated)) := by
  simp [art8EcoProtectionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九条：民用航空生产经营单位安全生产主体责任输入事实。 -/
@[legal_model] structure Art9WorkSafetyFacts where
  isAviationProductionOrBusinessEntity : FactStatus
  safetyRulesEstablished : FactStatus
  safetyInvestmentGuaranteed : FactStatus
  safetyConditionsImproved : FactStatus
  riskGradingControlImplemented : FactStatus
  hazardInvestigationGovernanceImplemented : FactStatus

/-- 第九条：民用航空生产经营单位安全生产主体责任与双重预防机制合规判定。
返回（双重预防机制齐备，全条安全生产主体责任合规）。 -/
@[legal_model] def art9WorkSafetyModel :
    LegalModel (Art9WorkSafetyFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 9, "1"⟩
      "从事民用航空生产经营活动的单位应当落实安全生产主体责任，建立健全安全生产规章制度，保证安全投入，改善安全生产条件，构建实施民用航空安全风险分级管控和隐患排查治理双重预防机制，提高民用航空活动安全生产水平。")
    "从事民用航空生产经营活动的单位必须同步落实规章制度、安全投入、条件改善以及风险分级管控与隐患排查治理双重预防机制。"
    "第一输出单独检验双重预防机制两翼，第二输出检验主体责任整体合规。"
    (fun f =>
      let dualPrevention :=
        f.riskGradingControlImplemented.and f.hazardInvestigationGovernanceImplemented
      let allDuties :=
        f.safetyRulesEstablished.and
          (f.safetyInvestmentGuaranteed.and (f.safetyConditionsImproved.and dualPrevention))
      (dualPrevention, f.isAviationProductionOrBusinessEntity.not.or allDuties))
    (externalFacts := ["是否从事民用航空生产经营活动、是否建章立制、保证安全投入、改善条件、实施风险分级管控与隐患排查治理。"])

/-- 第九条：安全生产主体责任与双重预防机制双输出全称充要条件。 -/
theorem art9_work_safety_iff (f : Art9WorkSafetyFacts) :
    ((art9WorkSafetyModel.expected f).1 = .established ↔
      f.riskGradingControlImplemented = .established ∧
      f.hazardInvestigationGovernanceImplemented = .established) ∧
    ((art9WorkSafetyModel.expected f).1 = .negated ↔
      f.riskGradingControlImplemented = .negated ∨
      f.hazardInvestigationGovernanceImplemented = .negated) ∧
    ((art9WorkSafetyModel.expected f).2 = .established ↔
      f.isAviationProductionOrBusinessEntity = .negated ∨
      (f.safetyRulesEstablished = .established ∧
       f.safetyInvestmentGuaranteed = .established ∧
       f.safetyConditionsImproved = .established ∧
       f.riskGradingControlImplemented = .established ∧
       f.hazardInvestigationGovernanceImplemented = .established)) ∧
    ((art9WorkSafetyModel.expected f).2 = .negated ↔
      f.isAviationProductionOrBusinessEntity = .established ∧
      (f.safetyRulesEstablished = .negated ∨
       f.safetyInvestmentGuaranteed = .negated ∨
       f.safetyConditionsImproved = .negated ∨
       f.riskGradingControlImplemented = .negated ∨
       f.hazardInvestigationGovernanceImplemented = .negated)) := by
  simp [art9WorkSafetyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第十条：民用航空突出贡献表彰奖励资格判定。 -/
@[legal_model] def art10CommendationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 10, "1"⟩
      "对在民用航空事业发展、民用航空安全等工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。")
    "在民用航空事业发展、民用航空安全等工作中做出突出贡献的单位或个人，符合国家有关规定条件的，给予表彰、奖励。"
    "两项工作领域任一突出贡献结合国家规定条件即可触发表彰奖励资格。"
    (fun contributionInDev contributionInSafetyOrOther meetsNationalRules =>
      (contributionInDev.or contributionInSafetyOrOther).and meetsNationalRules)
    (externalFacts := ["是否在民用航空事业发展中做出突出贡献、是否在民用航空安全等工作中做出突出贡献、是否符合国家有关表彰奖励规定。"])

/-- 第十条：表彰奖励资格全称充要条件。 -/
theorem art10_commendation_iff (dev safe rules : FactStatus) :
    (art10CommendationModel.expected dev safe rules = .established ↔
      (dev = .established ∨ safe = .established) ∧ rules = .established) ∧
    (art10CommendationModel.expected dev safe rules = .negated ↔
      (dev = .negated ∧ safe = .negated) ∨ rules = .negated) := by
  simp [art10CommendationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.GeneralProvisions
