import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国立法法》总则与国家立法权（第1至10条、第14至16条）

对应 2023 年第二次修正文本（2023-03-13 修正，2023-03-15 施行，语料 `corpus/legislation_law.md`）。
本模块按条建模第一章总则（适用范围与分级适用、立法基本原则与规范质量要件）及第二章第一节
尚未登记的立法权限条文（全国人大与常委会立法权分工、闭会期间部分补充修改边界、授权立法终止、
禁止转授以及改革试点暂时调整或停止适用法律规定）。第11至13条已由同法律专题
`CnLaw.Semantics.Constitutional.Legislation.CompetenceReview` 覆盖，本模块不重复登记。

所有待证事实均采用三态 `FactStatus`（已核定成立 / 已核定否定 / 事实未决），不将未查明事实塌缩为否定。
-/
namespace CnLaw.Semantics.Constitutional.LegislationLaw.GeneralAndAuthority

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.OrganizationAuthority

/-! ## 第1条：立法目的与宪法依据 -/

/-- 第1条规定的立法目的与宪法依据要件。 -/
@[legal_model] structure LegislativePurposeFacts where
  constitutionalBasis : FactStatus
  standardizeActivity : FactStatus
  improveQuality : FactStatus
  safeguardDemocracy : FactStatus
  ruleOfLawGoal : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：规范立法活动、健全国家立法制度并以宪法为制定依据。 -/
@[legal_model] def legislativePurpose : LegalModel (LegislativePurposeFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 1) "1"
       "为了规范立法活动，健全国家立法制度，提高立法质量，完善中国特色社会主义法律体系，发挥立法的引领和推动作用，保障和发展社会主义民主，全面推进依法治国，建设社会主义法治国家，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "立法活动须具备宪法依据并契合规范立法、提升质量、保障民主与法治建设目标。"
     scopeNote := "仅刻画总则目的与宪法依据的规范核对框架，不代替具体合宪性审查结论。"
     externalFacts := ["待审查立法活动是否具有宪法依据及各项立法目的要素的核定结果。"] },
   fun f => FactStatus.all [f.constitutionalBasis, f.standardizeActivity, f.improveQuality,
     f.safeguardDemocracy, f.ruleOfLawGoal]⟩

theorem art1_purpose_requires_constitutional_basis (f : LegislativePurposeFacts) :
    legislativePurpose.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.standardizeActivity = .established ∧
      f.improveQuality = .established ∧
      f.safeguardDemocracy = .established ∧
      f.ruleOfLawGoal = .established := by
  simp only [legislativePurpose, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-! ## 第2条：本法适用范围与规章分级适用 -/

/-- 第2条区分直接适用本法与依照有关规定执行的规范性文件类别。 -/
@[legal_model, legal_non_action] inductive NormScopeCategory where
  | nationalLaw
  | administrativeRegulation
  | localRegulation
  | autonomousOrSeparateRegulation
  | departmentalRule
  | localGovernmentRule
  deriving DecidableEq, Repr

@[legal_model] def normScopeCategories : LegalModel (List NormScopeCategory) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 2) "1"
       "法律、行政法规、地方性法规、自治条例和单行条例的制定、修改和废止，适用本法。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 2) "2"
       "国务院部门规章和地方政府规章的制定、修改和废止，依照本法的有关规定执行。",
       .relatedProvision, "第二款补充国务院部门规章与地方政府规章两类。"⟩]
     conclusion := "第2条将六类规范性文件分为第一款直接适用与第二款依照有关规定执行两个层级。"
     scopeNote := "军事法规、军事规章、监察法规及司法解释另见附则第117至119条。" },
   [.nationalLaw, .administrativeRegulation, .localRegulation,
    .autonomousOrSeparateRegulation, .departmentalRule, .localGovernmentRule]⟩

@[legal_model] def normScopeCategoryTerms : LegalModel.EnumerationMapping normScopeCategories :=
  { entries := [
      ("法律", [.nationalLaw]),
      ("行政法规", [.administrativeRegulation]),
      ("地方性法规", [.localRegulation]),
      ("自治条例和单行条例", [.autonomousOrSeparateRegulation]),
      ("国务院部门规章", [.departmentalRule]),
      ("地方政府规章", [.localGovernmentRule])
    ] }

/-- 第2条的立法行为类别（制定、修改、废止）。 -/
@[legal_model, legal_non_action] inductive NormLifecycleStage where
  | enactment
  | amendment
  | repeal
  deriving DecidableEq, Repr

@[legal_model] def normLifecycleStages : LegalModel (List NormLifecycleStage) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 2) "1"
       "法律、行政法规、地方性法规、自治条例和单行条例的制定、修改和废止，适用本法。"
     methods := [.literal]
     conclusion := "本法覆盖规范性文件的制定、修改和废止三个环节。"
     scopeNote := "不包括未经法定程序的一般内部工作文件。" },
   [.enactment, .amendment, .repeal]⟩

@[legal_model] def normLifecycleStageTerms : LegalModel.EnumerationMapping normLifecycleStages :=
  { entries := [("制定", [.enactment]), ("修改", [.amendment]), ("废止", [.repeal])] }

/-- 第2条适用模式判定：第一款直接适用本法（`true`），第二款依照有关规定执行（`false`）。 -/
@[legal_model] def directApplicationTier : LegalModel (NormScopeCategory → NormLifecycleStage → Bool) :=
  ⟨{ source := normScopeCategories.reading.source
     methods := [.literal, .systematic]
     supporting := normScopeCategories.reading.supporting
     conclusion := "法律、行政法规、地方性法规、自治条例和单行条例直接适用本法；部门规章与地方政府规章依照有关规定执行。"
     scopeNote := "反映第一款与第二款的分级适用结构；规章具体规则另见第四章第二节及第五章。" },
   fun cat _ => match cat with
     | .nationalLaw | .administrativeRegulation | .localRegulation
     | .autonomousOrSeparateRegulation => true
     | .departmentalRule | .localGovernmentRule => false⟩

theorem art2_rules_use_relevant_provisions_tier (stage : NormLifecycleStage) :
    directApplicationTier.expected .nationalLaw stage = true ∧
    directApplicationTier.expected .administrativeRegulation stage = true ∧
    directApplicationTier.expected .localRegulation stage = true ∧
    directApplicationTier.expected .autonomousOrSeparateRegulation stage = true ∧
    directApplicationTier.expected .departmentalRule stage = false ∧
    directApplicationTier.expected .localGovernmentRule stage = false := by
  cases stage <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 第3至9条：立法指导思想、宪法符合性、全过程人民民主、科学立法与改革法治统一 -/

/-- 第3条：坚持党的领导与指导思想、法治体系建设要件。 -/
@[legal_model] structure PartyGuidanceFacts where
  partyLeadership : FactStatus
  guidingIdeology : FactStatus
  socialistRuleOfLawSystem : FactStatus
  modernizationOnRuleOfLawTrack : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def partyGuidancePrinciple : LegalModel (PartyGuidanceFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 3) "1"
       "立法应当坚持中国共产党的领导，坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导，推进中国特色社会主义法治体系建设，保障在法治轨道上全面建设社会主义现代化国家。"
     methods := [.literal]
     conclusion := "第3条要求立法坚持党的领导、遵循法定指导思想并服务法治体系和现代化建设。"
     scopeNote := "属总则性指导原则，具体审查标准须结合立法实践另行核定。"
     externalFacts := ["各项指导原则要素的核定状态。"] },
   fun f => FactStatus.all [f.partyLeadership, f.guidingIdeology,
     f.socialistRuleOfLawSystem, f.modernizationOnRuleOfLawTrack]⟩

theorem art3_guidance_conjunction (f : PartyGuidanceFacts) :
    partyGuidancePrinciple.expected f = .established ↔
      f.partyLeadership = .established ∧ f.guidingIdeology = .established ∧
      f.socialistRuleOfLawSystem = .established ∧ f.modernizationOnRuleOfLawTrack = .established := by
  simp only [partyGuidancePrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- 第4条：经济建设中心、改革开放与新发展理念要件。 -/
@[legal_model] structure DevelopmentPrincipleFacts where
  economicConstructionCenter : FactStatus
  reformAndOpeningUp : FactStatus
  newDevelopmentPhilosophy : FactStatus
  chineseModernization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def developmentPrinciple : LegalModel (DevelopmentPrincipleFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 4) "1"
       "立法应当坚持以经济建设为中心，坚持改革开放，贯彻新发展理念，保障以中国式现代化全面推进中华民族伟大复兴。"
     methods := [.literal]
     conclusion := "第4条将经济建设、改革开放、新发展理念与中国式现代化列为立法发展原则。"
     scopeNote := "2023年修法由原第3条拆分形成独立条文（沿革见 LegislativePrinciples）。"
     externalFacts := ["立法项目与四项发展导向要素的契合评估。"] },
   fun f => FactStatus.all [f.economicConstructionCenter, f.reformAndOpeningUp,
     f.newDevelopmentPhilosophy, f.chineseModernization]⟩

theorem art4_development_principle_conjunction (f : DevelopmentPrincipleFacts) :
    developmentPrinciple.expected f = .established ↔
      f.economicConstructionCenter = .established ∧ f.reformAndOpeningUp = .established ∧
      f.newDevelopmentPhilosophy = .established ∧ f.chineseModernization = .established := by
  simp only [developmentPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- 第5条：合宪性、法定权限程序、整体利益与法制统一要件。 -/
@[legal_model] structure ConstitutionalLegalityFacts where
  conformsToConstitutionTextPrinciplesSpirit : FactStatus
  withinStatutoryCompetence : FactStatus
  followsStatutoryProcedure : FactStatus
  nationalOverallInterest : FactStatus
  preservesLegalSystemUnity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def constitutionalLegalityPrinciple :
    LegalModel (ConstitutionalLegalityFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 5) "1"
       "立法应当符合宪法的规定、原则和精神，依照法定的权限和程序，从国家整体利益出发，维护社会主义法制的统一、尊严、权威。"
     methods := [.literal]
     conclusion := "第5条要求同时满足宪法符合性（规定、原则和精神）、法定权限、法定程序、国家整体利益及法制统一。"
     scopeNote := "任一要件被否定即不符合第5条；具体撤销与备案审查见第五章。"
     externalFacts := ["合宪性审查、权限审查、程序审查及整体利益评估结论。"] },
   fun f => FactStatus.all [f.conformsToConstitutionTextPrinciplesSpirit,
     f.withinStatutoryCompetence, f.followsStatutoryProcedure,
     f.nationalOverallInterest, f.preservesLegalSystemUnity]⟩

theorem art5_legality_fails_on_competence_or_procedure_defect
    (c p n u : FactStatus) :
    constitutionalLegalityPrinciple.expected ⟨c, .negated, p, n, u⟩ = .negated ∧
    constitutionalLegalityPrinciple.expected ⟨c, p, .negated, n, u⟩ = .negated := by
  cases c <;> cases p <;> cases n <;> cases u <;> decide

/-- 第6条：全过程人民民主、人权保障、立法公开与公众参与要件。 -/
@[legal_model] structure DemocraticLegislationFacts where
  wholeProcessPeoplesDemocracy : FactStatus
  respectsHumanRights : FactStatus
  promotesFairnessAndJustice : FactStatus
  reflectsPeoplesWill : FactStatus
  legislativeOpenness : FactStatus
  multiChannelParticipation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def democraticLegislationPrinciple :
    LegalModel (DemocraticLegislationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 6) "1"
       "立法应当坚持和发展全过程人民民主，尊重和保障人权，保障和促进社会公平正义。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 6) "2"
       "立法应当体现人民的意志，发扬社会主义民主，坚持立法公开，保障人民通过多种途径参与立法活动。",
       .relatedProvision, "第二款明定人民意志、立法公开与多途径参与要件。"⟩]
     conclusion := "第6条将全过程人民民主、人权与公平正义保障及立法公开、多途径参与结合为民主立法准则。"
     scopeNote := "具体公开征求意见与听证、论证程序另见第39、40、74条。"
     externalFacts := ["民主立法及公开参与各项要件的核定状态。"] },
   fun f => FactStatus.all [f.wholeProcessPeoplesDemocracy, f.respectsHumanRights,
     f.promotesFairnessAndJustice, f.reflectsPeoplesWill,
     f.legislativeOpenness, f.multiChannelParticipation]⟩

theorem art6_democracy_requires_openness_and_participation (f : DemocraticLegislationFacts) :
    democraticLegislationPrinciple.expected f = .established →
      f.legislativeOpenness = .established ∧ f.multiChannelParticipation = .established := by
  intro h
  simp only [democraticLegislationPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- 第7条：科学立法与规范明确可执行要件。 -/
@[legal_model] structure ScientificLegislationFacts where
  groundedInReality : FactStatus
  fitsDevelopmentAndReform : FactStatus
  rationalRightsAndDuties : FactStatus
  rationalPowersAndResponsibilities : FactStatus
  clearAndSpecific : FactStatus
  targetedAndExecutable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def scientificLegislationPrinciple :
    LegalModel (ScientificLegislationFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 7) "1"
       "立法应当从实际出发，适应经济社会发展和全面深化改革的要求，科学合理地规定公民、法人和其他组织的权利与义务、国家机关的权力与责任。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 7) "2"
       "法律规范应当明确、具体，具有针对性和可执行性。",
       .relatedProvision, "第二款设定法律规范明确、具体、有针对性与可执行的质量标准。"⟩]
     conclusion := "第7条要求权利义务与权力责任配置科学合理，且法律规范明确、具体、具有针对性和可执行性。"
     scopeNote := "本条不直接宣告模糊规范无效，但为立法评估与审查提供质量基准。"
     externalFacts := ["规范明确性、可执行性及权责配置合理性的实务评估。"] },
   fun f => FactStatus.all [f.groundedInReality, f.fitsDevelopmentAndReform,
     f.rationalRightsAndDuties, f.rationalPowersAndResponsibilities,
     f.clearAndSpecific, f.targetedAndExecutable]⟩

theorem art7_norm_quality_requires_executability (f : ScientificLegislationFacts) :
    scientificLegislationPrinciple.expected f = .established →
      f.clearAndSpecific = .established ∧ f.targetedAndExecutable = .established := by
  intro h
  simp only [scientificLegislationPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- 第8条：社会主义核心价值观、德法结合与中华民族共同体意识要件。 -/
@[legal_model] structure CoreValuesFacts where
  socialistCoreValues : FactStatus
  lawAndVirtueCombined : FactStatus
  chineseNationalCommunity : FactStatus
  spiritualCivilization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def coreValuesPrinciple : LegalModel (CoreValuesFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 8) "1"
       "立法应当倡导和弘扬社会主义核心价值观，坚持依法治国和以德治国相结合，铸牢中华民族共同体意识，推动社会主义精神文明建设。"
     methods := [.literal]
     conclusion := "第8条将核心价值观、依法治国与以德治国结合、中华民族共同体意识及精神文明建设确立为立法价值导向。"
     scopeNote := "属价值指引条款，不替代法律责任的法定构成要件。"
     externalFacts := ["立法内容与四项价值导向要素的一致性核定。"] },
   fun f => FactStatus.all [f.socialistCoreValues, f.lawAndVirtueCombined,
     f.chineseNationalCommunity, f.spiritualCivilization]⟩

theorem art8_core_values_conjunction (f : CoreValuesFacts) :
    coreValuesPrinciple.expected f = .established ↔
      f.socialistCoreValues = .established ∧ f.lawAndVirtueCombined = .established ∧
      f.chineseNationalCommunity = .established ∧ f.spiritualCivilization = .established := by
  simp only [coreValuesPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- 第9条：在法治下推进改革与在改革中完善法治相统一要件。 -/
@[legal_model] structure ReformRuleOfLawFacts where
  adaptsToReformNeeds : FactStatus
  reformUnderRuleOfLaw : FactStatus
  improveLawThroughReform : FactStatus
  guidesAndSafeguardsReform : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def reformRuleOfLawPrinciple : LegalModel (ReformRuleOfLawFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 9) "1"
       "立法应当适应改革需要，坚持在法治下推进改革和在改革中完善法治相统一，引导、推动、规范、保障相关改革，发挥法治在国家治理体系和治理能力现代化中的重要作用。"
     methods := [.literal]
     conclusion := "第9条要求改革与法治双向统一；具体改革授权暂停或调整法律适用须另符合第16条。"
     scopeNote := "总则原则不单独授予突破现行法律的权力，改革试点授权见第16条与第79条。"
     externalFacts := ["立法与改革需求的衔接核定状态。"] },
   fun f => FactStatus.all [f.adaptsToReformNeeds, f.reformUnderRuleOfLaw,
     f.improveLawThroughReform, f.guidesAndSafeguardsReform]⟩

theorem art9_reform_unity_requires_both_axes (f : ReformRuleOfLawFacts) :
    reformRuleOfLawPrinciple.expected f = .established →
      f.reformUnderRuleOfLaw = .established ∧ f.improveLawThroughReform = .established := by
  intro h
  simp only [reformRuleOfLawPrinciple, FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-! ## 第10条：全国人大及其常委会国家立法权分工与授权 -/

/-- 第10条第1款：行使国家立法权的两个中央机关。 -/
@[legal_model] def nationalLegislativeOrgans : LegalModel (List OrgId) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 10) "1"
       "全国人民代表大会和全国人民代表大会常务委员会根据宪法规定行使国家立法权。"
     methods := [.literal]
     conclusion := "国家立法权由全国人民代表大会和全国人民代表大会常务委员会行使。"
     scopeNote := "复用宪法具名中央机关身份，具体分工见本条第2至4款。" },
   [npcOrgId, npcscOrgId]⟩

@[legal_model] def nationalLegislativeOrganTerms :
    LegalModel.EnumerationMapping nationalLegislativeOrgans :=
  { entries := [
      ("全国人民代表大会", [npcOrgId]),
      ("全国人民代表大会常务委员会", [npcscOrgId])
    ] }

@[legal_model, legal_organization_use] def nationalLegislativeOrganRefs :
    OrganizationReferences nationalLegislativeOrganTerms :=
  ⟨fun id => some (.organization id)⟩

/-- 第10条第2至4款：国家立法权四类立法事项类型。 -/
@[legal_model, legal_non_action] inductive NationalLawSubject where
  | criminalBasicLaw
  | civilBasicLaw
  | stateOrganBasicLaw
  | otherBasicLaw
  | nonBasicLaw
  | recessPartialAmendmentToNpcLaw
  | npcDelegatedLaw
  deriving DecidableEq, Repr

@[legal_model] def nationalLawSubjects : LegalModel (List NationalLawSubject) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 10) "2"
       "全国人民代表大会制定和修改刑事、民事、国家机构的和其他的基本法律。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "3"
         "全国人民代表大会常务委员会制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触。",
         .relatedProvision, "第3款规定其他法律及闭会期间部分补充修改。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "4"
         "全国人民代表大会可以授权全国人民代表大会常务委员会制定相关法律。",
         .relatedProvision, "第4款规定全国人大授权常委会制定相关法律。"⟩]
     conclusion := "第10条区分四类基本法律、其他法律、闭会期间对全国人大法律的部分补充修改以及授权常委会制定的相关法律。"
     scopeNote := "具体某部法律是否属于基本法律需结合宪法与立法实践认定。" },
   [.criminalBasicLaw, .civilBasicLaw, .stateOrganBasicLaw, .otherBasicLaw,
    .nonBasicLaw, .recessPartialAmendmentToNpcLaw, .npcDelegatedLaw]⟩

@[legal_model] def nationalLawSubjectTerms : LegalModel.EnumerationMapping nationalLawSubjects :=
  { entries := [
      ("刑事", [.criminalBasicLaw]),
      ("民事", [.civilBasicLaw]),
      ("国家机构的", [.stateOrganBasicLaw]),
      ("其他的基本法律", [.otherBasicLaw]),
      ("其他法律", [.nonBasicLaw]),
      ("部分补充和修改", [.recessPartialAmendmentToNpcLaw]),
      ("相关法律", [.npcDelegatedLaw])
    ] }

/-- 第10条权限核验输入。 -/
@[legal_model] structure Art10CompetenceInput where
  actor : OrgId
  subject : NationalLawSubject
  npcInRecess : FactStatus
  consistentWithBasicPrinciples : FactStatus
  npcDelegationGranted : FactStatus
  deriving DecidableEq, Repr

/-- 第10条：全国人大与常委会立法权限判定。 -/
@[legal_model] def art10Competence : LegalModel (Art10CompetenceInput → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 10) "3"
       "全国人民代表大会常务委员会制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "2"
         "全国人民代表大会制定和修改刑事、民事、国家机构的和其他的基本法律。",
         .relatedProvision, "第2款确定全国人大对基本法律的制定和修改权。"⟩,
       ⟨legislationFamily.source .amended2023 (.ordinary 10) "4"
         "全国人民代表大会可以授权全国人民代表大会常务委员会制定相关法律。",
         .relatedProvision, "第4款确定全国人大向常委会的专门立法授权。"⟩]
     conclusion := "全国人大可制定修改四类基本法律；常委会可制定修改其他法律，闭会期间对全国人大法律作部分补充修改不得抵触基本原则，并可依全国人大授权制定相关法律。"
     scopeNote := "仅核对第10条所列两机关权限边界；其余机关不享有国家立法权。"
     externalFacts := ["是否处于全国人大闭会期间、是否抵触原法律基本原则、是否已获全国人大授权。"] },
   fun i =>
     if i.actor == npcOrgId then
       match i.subject with
       | .criminalBasicLaw | .civilBasicLaw | .stateOrganBasicLaw | .otherBasicLaw => .established
       | .nonBasicLaw | .recessPartialAmendmentToNpcLaw | .npcDelegatedLaw => .negated
     else if i.actor == npcscOrgId then
       match i.subject with
       | .criminalBasicLaw | .civilBasicLaw | .stateOrganBasicLaw | .otherBasicLaw => .negated
       | .nonBasicLaw => .established
       | .recessPartialAmendmentToNpcLaw => i.npcInRecess.and i.consistentWithBasicPrinciples
       | .npcDelegatedLaw => i.npcDelegationGranted
     else .negated⟩

theorem art10_npcsc_recess_amendment_iff (recess consistent deleg : FactStatus) :
    art10Competence.expected ⟨npcscOrgId, .recessPartialAmendmentToNpcLaw, recess, consistent, deleg⟩ =
      .established ↔ recess = .established ∧ consistent = .established := by
  simp [art10Competence, npcOrgId, npcscOrgId, FactStatus.and_eq_established_iff]

theorem art10_npcsc_cannot_enact_basic_law_without_delegation (recess consistent deleg : FactStatus) :
    art10Competence.expected ⟨npcscOrgId, .criminalBasicLaw, recess, consistent, deleg⟩ = .negated ∧
    art10Competence.expected ⟨npcscOrgId, .civilBasicLaw, recess, consistent, deleg⟩ = .negated := by
  exact ⟨rfl, rfl⟩

/-! ## 第14条：授权立法事项条件成熟后制定法律与授权终止 -/

/-- 第14条：实践检验成熟触发及时立法，法律制定后相应授权自动终止。 -/
@[legal_model] structure DelegationLifecycleState where
  testedByPractice : FactStatus
  conditionsMature : FactStatus
  nationalLawEnacted : FactStatus
  deriving DecidableEq, Repr

/-- 第14条返回 `(应当及时制定法律, 相应立法事项的授权已终止)`。 -/
@[legal_model] def delegationMaturityAndTermination :
    LegalModel (DelegationLifecycleState → FactStatus × FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 14) "1"
       "授权立法事项，经过实践检验，制定法律的条件成熟时，由全国人民代表大会及其常务委员会及时制定法律。法律制定后，相应立法事项的授权终止。"
     methods := [.literal]
     conclusion := "须同时经过实践检验且条件成熟才触发及时制定法律；一旦法律制定，相应授权即终止。"
     scopeNote := "仅判断授权终止的法定条件；法律制定后原行政法规的废止或修改另按程序办理。"
     externalFacts := ["是否经过实践检验、制定法律条件是否成熟、相应法律是否已经制定。"] },
   fun s => (s.testedByPractice.and s.conditionsMature, s.nationalLawEnacted)⟩

theorem art14_enacted_law_terminates_delegation (tested mature : FactStatus) :
    (delegationMaturityAndTermination.expected ⟨tested, mature, .established⟩).2 = .established ∧
    ((delegationMaturityAndTermination.expected ⟨tested, mature, .negated⟩).1 = .established ↔
      tested = .established ∧ mature = .established) := by
  simp [delegationMaturityAndTermination, FactStatus.and_eq_established_iff]

/-! ## 第15条：被授权机关严格依决定行权与禁止转授 -/

/-- 第15条：严格按授权决定行使权力，且绝对禁止将授予权力转授给其他机关。 -/
@[legal_model] structure DelegatedExerciseFacts where
  strictlyWithinDecision : FactStatus
  subdelegatedToOtherOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def delegatedPowerCompliance : LegalModel (DelegatedExerciseFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 15) "1"
       "被授权机关应当严格按照授权决定行使被授予的权力。"
     methods := [.literal, .systematic]
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 15) "2"
       "被授权机关不得将被授予的权力转授给其他机关。",
       .relatedProvision, "第2款设定绝对禁止转授红线。"⟩]
     conclusion := "被授权机关行权合法须同时满足严格遵守授权决定且未将权力转授其他机关。"
     scopeNote := "越权或转授的撤销后果另见第108条第7项。"
     externalFacts := ["是否严格在授权决定范围内行使权力、是否存在转授行为。"] },
   fun f => f.strictlyWithinDecision.and f.subdelegatedToOtherOrgan.not⟩

theorem art15_subdelegation_invalidates_exercise (strict : FactStatus) :
    delegatedPowerCompliance.expected ⟨strict, .established⟩ = .negated := by
  cases strict <;> rfl

theorem art15_compliance_iff (strict subdeleg : FactStatus) :
    delegatedPowerCompliance.expected ⟨strict, subdeleg⟩ = .established ↔
      strict = .established ∧ subdeleg = .negated := by
  cases strict <;> cases subdeleg <;> decide

/-! ## 第16条：改革试点暂时调整或者暂时停止适用法律部分规定 -/

/-- 第16条第2款：改革试点后续三类法定处置路径。 -/
@[legal_model, legal_non_action] inductive ReformPilotFollowUp where
  | amendRelevantLaw
  | extendAuthorizationPeriod
  | restoreStatutoryProvision
  deriving DecidableEq, Repr

@[legal_model] def reformPilotFollowUps : LegalModel (List ReformPilotFollowUp) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 16) "2"
       "暂时调整或者暂时停止适用法律的部分规定的事项，实践证明可行的，由全国人民代表大会及其常务委员会及时修改有关法律；修改法律的条件尚不成熟的，可以延长授权的期限，或者恢复施行有关法律规定。"
     methods := [.literal]
     conclusion := "试点后续分为实践可行时及时修法，以及修法条件尚不成熟时延长授权期限或恢复施行原规定。"
     scopeNote := "不替代具体试点授权决定的期限与地域范围审查。" },
   [.amendRelevantLaw, .extendAuthorizationPeriod, .restoreStatutoryProvision]⟩

@[legal_model] def reformPilotFollowUpTerms :
    LegalModel.EnumerationMapping reformPilotFollowUps :=
  { entries := [
      ("及时修改有关法律", [.amendRelevantLaw]),
      ("延长授权的期限", [.extendAuthorizationPeriod]),
      ("恢复施行有关法律规定", [.restoreStatutoryProvision])
    ] }

/-- 第16条第1款：改革试点授权决定的合法要件。 -/
@[legal_model] structure ReformPilotDecisionFacts where
  issuer : OrgId
  reformDevelopmentNeed : FactStatus
  specificMatterSpecified : FactStatus
  periodAndScopeSpecified : FactStatus
  partialProvisionsOnly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def reformPilotAuthorization :
    LegalModel (ReformPilotDecisionFacts → FactStatus) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 16) "1"
       "全国人民代表大会及其常务委员会可以根据改革发展的需要，决定就特定事项授权在规定期限和范围内暂时调整或者暂时停止适用法律的部分规定。"
     methods := [.literal]
     conclusion := "仅全国人大或其常委会可基于改革发展需要，就特定事项在规定期限与范围内授权暂时调整或停用法律部分规定。"
     scopeNote := "国务院对行政法规的同类授权见第79条；本条不得用于无期限或全法停止适用。"
     externalFacts := ["授权机关身份、改革发展需要、特定事项界定、期限范围及仅涉部分规定的核定状态。"] },
   fun f =>
     let actorOk := FactStatus.ofBool (f.issuer == npcOrgId || f.issuer == npcscOrgId)
     FactStatus.all [actorOk, f.reformDevelopmentNeed, f.specificMatterSpecified,
       f.periodAndScopeSpecified, f.partialProvisionsOnly]⟩

/-- 第16条第2款：按实践证明是否可行及修法条件是否成熟判断可选后续路径。 -/
@[legal_model] def reformPilotFollowUpAllowed :
    LegalModel (FactStatus → FactStatus → ReformPilotFollowUp → FactStatus) :=
  ⟨{ source := reformPilotFollowUps.reading.source
     methods := [.literal]
     conclusion := "实践证明可行时触发及时修改有关法律；修法条件尚不成熟时可延长授权期限或恢复施行原法律规定。"
     scopeNote := "延长授权期限与恢复施行均以修改法律条件尚不成熟为前提。"
     externalFacts := ["试点事项是否经实践证明可行、修改法律条件是否成熟。"] },
   fun provenFeasible amendMature action => match action with
     | .amendRelevantLaw => provenFeasible
     | .extendAuthorizationPeriod | .restoreStatutoryProvision => amendMature.not⟩

theorem art16_pilot_requires_npc_or_npcsc (f : ReformPilotDecisionFacts)
    (h : f.issuer ≠ npcOrgId ∧ f.issuer ≠ npcscOrgId) :
    reformPilotAuthorization.expected f = .negated := by
  have hb : (f.issuer == npcOrgId || f.issuer == npcscOrgId) = false := by
    simp [beq_eq_false_iff_ne, h.1, h.2]
  simp [reformPilotAuthorization, hb, FactStatus.ofBool, FactStatus.all, FactStatus.and]

theorem art16_followup_tracks_maturity (feasible : FactStatus) :
    reformPilotFollowUpAllowed.expected .established .established .amendRelevantLaw = .established ∧
    reformPilotFollowUpAllowed.expected feasible .negated .extendAuthorizationPeriod = .established ∧
    reformPilotFollowUpAllowed.expected feasible .negated .restoreStatutoryProvision = .established ∧
    reformPilotFollowUpAllowed.expected feasible .established .extendAuthorizationPeriod = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : art10Competence.expected ⟨npcOrgId, .criminalBasicLaw, .undetermined, .undetermined, .undetermined⟩ = .established := by decide
example : art10Competence.expected ⟨stateCouncilOrgId, .nonBasicLaw, .established, .established, .established⟩ = .negated := by decide

/-! ## NormVerify 逐条类型化对照投影（第1至16条）

本节在既有三态实体规则与定理之上，补充第1至16条（含第11至13条与 `CompetenceReview` 互补的
逐条结构化对照）的 `LegalModel`、`EnumerationMapping` 与 `@[norm_projection]`，
复用 `CnLaw.Kernel.LegalModel.Builders` 失败关闭组合子与 `NormSemanticsPilot.legislation2023`
（`CnLawNational.N.Constitutional.S035`）逐条对齐。对于上游抽取遗漏的原文分句（第1条的
「发挥立法的引领和推动作用」「根据宪法」以及第11条引文截断的第1至11项），仅作原文忠实映射，
不构造虚假结构化投影。
-/

/-- 第1至16条 NormVerify 逐条结构化法源要素枚举（按《立法法》总则与国家立法权限定作用域）。 -/
@[legal_model, legal_non_action] inductive GeneralAuthorityNormClause where
  | art1EnactThisLaw
  | art1StandardizeActivity
  | art1ImproveSystem
  | art1ImproveQuality
  | art1ImproveLegalSystem
  | art1SafeguardDemocracy
  | art1PromoteRuleOfLaw
  | art1BuildRuleOfLawCountry
  | art1GuidingAndPromotingRole
  | art1ConstitutionalBasis
  | art2DirectApplyTail
  | art2RelevantProvisionsTail
  | art3PartyLeadership
  | art3GuidingIdeology
  | art3RuleOfLawSystem
  | art3ModernizationGuarantee
  | art4EconomicCenter
  | art4ReformAndOpeningUp
  | art4NewDevelopmentPhilosophy
  | art4ChineseModernization
  | art5ConstitutionalConformity
  | art5StatutoryAuthorityAndProcedure
  | art5NationalOverallInterest
  | art5LegalSystemUnity
  | art6WholeProcessDemocracy
  | art6HumanRights
  | art6FairnessAndJustice
  | art6PeoplesWill
  | art6SocialistDemocracy
  | art6LegislativeOpenness
  | art6MultiChannelParticipation
  | art7GroundedInReality
  | art7DevelopmentAndReformFit
  | art7RationalRightsPowers
  | art7ClearAndSpecific
  | art7TargetedAndExecutable
  | art8CoreValues
  | art8LawAndVirtueCombined
  | art8ChineseNationalCommunity
  | art8SpiritualCivilization
  | art9AdaptReformNeeds
  | art9ReformRuleOfLawUnity
  | art9GuidePromoteStandardizeSafeguard
  | art9GovernanceModernizationRole
  | art10NationalLegislativePower
  | art10BasicLawCriminal
  | art10BasicLawCivil
  | art10BasicLawStateOrgansAndOther
  | art10NpcscNonBasicLaws
  | art10NpcscRecessPartialAmendment
  | art10NpcscNoBasicPrincipleConflict
  | art10NpcDelegateToNpcsc
  | art11IntroExclusiveLaw
  | art11StateSovereignty
  | art11StateOrgansOrganization
  | art11AutonomySystems
  | art11CrimeAndPenalty
  | art11PoliticalRightsAndLiberty
  | art11BasicTaxSystem
  | art11NonStatePropertyExpropriation
  | art11BasicCivilSystem
  | art11BasicEconomicFiscalFinanceTrade
  | art11LitigationAndArbitration
  | art11OtherMandatoryNpcLaws
  | art12UnenactedArt11Condition
  | art12DelegateStateCouncilAdminReg
  | art12AbsoluteExclusions
  | art13DelegationDecisionElements
  | art13FiveYearMaximum
  | art13DecisionOtherwiseException
  | art13SixMonthPreExpiryReport
  | art13ExtensionRequestByNpcsc
  | art14MaturityCondition
  | art14TimelyLawEnactment
  | art14AfterLawEnacted
  | art14DelegationTerminates
  | art15StrictComplianceDuty
  | art15SubdelegationProhibition
  | art16ReformPilotAuthorization
  | art16ProvenFeasibleCondition
  | art16TimelyLawAmendment
  | art16UnmatureAmendmentCondition
  | art16ExtendOrRestore
  deriving DecidableEq, Repr

/-! ### 第1条 NormVerify 对照（区分已抽取要素与上游漏抽要素） -/

@[legal_model] def art1PurposeExtracted : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal legislativePurpose.reading.source
    "第1条结构化抽取覆盖的立法目的与制定本法核心要素。"
    "不含上游 `S035` 结构字段漏抽的「发挥立法的引领和推动作用」与「根据宪法」两项。"
    [.art1EnactThisLaw, .art1StandardizeActivity, .art1ImproveSystem, .art1ImproveQuality,
     .art1ImproveLegalSystem, .art1SafeguardDemocracy, .art1PromoteRuleOfLaw,
     .art1BuildRuleOfLawCountry]

@[legal_model] def art1PurposeExtractedMapping :
    LegalModel.EnumerationMapping art1PurposeExtracted :=
  art1PurposeExtracted.mapAtoms [
    ("制定本法", .art1EnactThisLaw),
    ("为了规范立法活动", .art1StandardizeActivity),
    ("健全国家立法制度", .art1ImproveSystem),
    ("提高立法质量", .art1ImproveQuality),
    ("完善中国特色社会主义法律体系", .art1ImproveLegalSystem),
    ("保障和发展社会主义民主", .art1SafeguardDemocracy),
    ("全面推进依法治国", .art1PromoteRuleOfLaw),
    ("建设社会主义法治国家", .art1BuildRuleOfLawCountry)
  ]

@[norm_projection] def art1PurposeExtractedProjection :
    LegalModel.EnumerationProjection art1PurposeExtracted :=
  art1PurposeExtractedMapping.statement .purpose "国家" (decode := fun text => do
    let rest ← text.dropPrefix? "制定本法以"
    let head ← art1PurposeExtractedMapping.decode "制定本法"
    let parts := rest.toString.splitOn "、"
    guard (parts.length == 7)
    let decodePart : String → Option (List GeneralAuthorityNormClause)
      | "规范立法活动" => art1PurposeExtractedMapping.decode "为了规范立法活动"
      | "完善法律体系" => art1PurposeExtractedMapping.decode "完善中国特色社会主义法律体系"
      | "保障社会主义民主" => art1PurposeExtractedMapping.decode "保障和发展社会主义民主"
      | "推进依法治国" => art1PurposeExtractedMapping.decode "全面推进依法治国"
      | s => art1PurposeExtractedMapping.decode s
    let tail ← parts.mapM decodePart
    return head ++ tail.flatten)

/-- 第1条原文中上游 `S035` 结构字段漏抽的两项法定要素：仅作法源词项映射，不伪造结构化投影。 -/
@[legal_model] def art1PurposeUnextracted : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal legislativePurpose.reading.source
    "第1条原文明确列明「发挥立法的引领和推动作用」与「根据宪法」，因上游 `S035` 抽取遗漏，单列待核。"
    "不计入已通过结构化投影，避免掩盖上游抽取缺口。"
    [.art1GuidingAndPromotingRole, .art1ConstitutionalBasis]

@[legal_model] def art1PurposeUnextractedMapping :
    LegalModel.EnumerationMapping art1PurposeUnextracted :=
  art1PurposeUnextracted.mapAtoms [
    ("发挥立法的引领和推动作用", .art1GuidingAndPromotingRole),
    ("根据宪法", .art1ConstitutionalBasis)
  ]

/-! ### 第2条 NormVerify 对照（第1款直接适用与第2款依照有关规定执行） -/

@[legal_model] def art2P1Categories : LegalModel (List NormScopeCategory) :=
  LegalModel.literal normScopeCategories.reading.source
    "第2条第1款直接适用本法的四类规范性文件。"
    "对应 `S035` 第2条第1款主体与范围字段。"
    [.nationalLaw, .administrativeRegulation, .localRegulation, .autonomousOrSeparateRegulation]

@[legal_model] def art2P1CategoriesMapping : LegalModel.EnumerationMapping art2P1Categories :=
  art2P1Categories.mapAtoms [
    ("法律", .nationalLaw),
    ("行政法规", .administrativeRegulation),
    ("地方性法规", .localRegulation),
    ("自治条例和单行条例", .autonomousOrSeparateRegulation)
  ]

@[norm_projection] def art2P1CategoriesProjection :
    LegalModel.EnumerationProjection art2P1Categories :=
  art2P1CategoriesMapping.subject .purpose "其制定、修改和废止适用本法"
    (decode := art2P1CategoriesMapping.decodeSplit "、")
    (territorialScope := some "法律、行政法规、地方性法规、自治条例和单行条例")

@[legal_model] def art2P1DirectTail : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal normScopeCategories.reading.source
    "第2条第1款关于制定、修改和废止直接适用本法的规范效果。"
    "与主体列表配合覆盖第1款全部原文。"
    [.art2DirectApplyTail]

@[legal_model] def art2P1DirectTailMapping : LegalModel.EnumerationMapping art2P1DirectTail :=
  art2P1DirectTail.mapSingle "的制定、修改和废止，适用本法"

@[norm_projection] def art2P1DirectTailProjection :
    LegalModel.EnumerationProjection art2P1DirectTail :=
  art2P1DirectTailMapping.statement .purpose "法律、行政法规、地方性法规、自治条例和单行条例"
    (decode := art2P1DirectTailMapping.decodeExact "其制定、修改和废止适用本法" "的制定、修改和废止，适用本法")
    (territorialScope := some "法律、行政法规、地方性法规、自治条例和单行条例")

@[legal_model] def art2P2Categories : LegalModel (List NormScopeCategory) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 2) "2"
      "国务院部门规章和地方政府规章的制定、修改和废止，依照本法的有关规定执行。")
    "第2条第2款依照本法有关规定执行的两类规章。"
    "对应 `S035` 第2条第2款主体与范围字段。"
    [.departmentalRule, .localGovernmentRule]

@[legal_model] def art2P2CategoriesMapping : LegalModel.EnumerationMapping art2P2Categories :=
  art2P2Categories.mapAtoms [
    ("国务院部门规章", .departmentalRule),
    ("地方政府规章", .localGovernmentRule)
  ]

@[norm_projection] def art2P2CategoriesProjection :
    LegalModel.EnumerationProjection art2P2Categories :=
  art2P2CategoriesMapping.subject .purpose "其制定、修改和废止依照本法的有关规定执行"
    (decode := art2P2CategoriesMapping.decodeSplit "和")
    (territorialScope := some "国务院部门规章和地方政府规章")

@[legal_model] def art2P2RelevantTail : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal art2P2Categories.reading.source
    "第2条第2款关于规章的制定、修改和废止依照本法有关规定执行的规范效果。"
    "与规章主体配合覆盖第2款全部原文。"
    [.art2RelevantProvisionsTail]

@[legal_model] def art2P2RelevantTailMapping : LegalModel.EnumerationMapping art2P2RelevantTail :=
  art2P2RelevantTail.mapSingle "和地方政府规章的制定、修改和废止，依照本法的有关规定执行"

@[norm_projection] def art2P2RelevantTailProjection :
    LegalModel.EnumerationProjection art2P2RelevantTail :=
  art2P2RelevantTailMapping.statement .purpose "国务院部门规章和地方政府规章"
    (decode := art2P2RelevantTailMapping.decodeExact
      "其制定、修改和废止依照本法的有关规定执行"
      "和地方政府规章的制定、修改和废止，依照本法的有关规定执行")
    (territorialScope := some "国务院部门规章和地方政府规章")

/-! ### 第3至9条 NormVerify 对照（立法指导思想与基本原则） -/

@[legal_model] def art3GuidanceClauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal partyGuidancePrinciple.reading.source
    "第3条四项立法指导思想与法治建设分句的逐句结构化对照。"
    "对应 `S035` 第3条第1款 `purpose` 规范记录。"
    [.art3PartyLeadership, .art3GuidingIdeology, .art3RuleOfLawSystem, .art3ModernizationGuarantee]

@[legal_model] def art3GuidanceClausesMapping :
    LegalModel.EnumerationMapping art3GuidanceClauses :=
  art3GuidanceClauses.mapAtoms [
    ("立法应当坚持中国共产党的领导", .art3PartyLeadership),
    ("坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导", .art3GuidingIdeology),
    ("推进中国特色社会主义法治体系建设", .art3RuleOfLawSystem),
    ("保障在法治轨道上全面建设社会主义现代化国家", .art3ModernizationGuarantee)
  ]

@[norm_projection] def art3GuidanceClausesProjection :
    LegalModel.EnumerationProjection art3GuidanceClauses :=
  art3GuidanceClausesMapping.statement .purpose "立法"
    (decode := art3GuidanceClausesMapping.decodeHeadTail "，" "立法")

@[legal_model] def art4DevelopmentClauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal developmentPrinciple.reading.source
    "第4条四项立法发展原则分句的逐句结构化对照。"
    "对应 `S035` 第4条第1款 `purpose` 规范记录。"
    [.art4EconomicCenter, .art4ReformAndOpeningUp, .art4NewDevelopmentPhilosophy,
     .art4ChineseModernization]

@[legal_model] def art4DevelopmentClausesMapping :
    LegalModel.EnumerationMapping art4DevelopmentClauses :=
  art4DevelopmentClauses.mapAtoms [
    ("立法应当坚持以经济建设为中心", .art4EconomicCenter),
    ("坚持改革开放", .art4ReformAndOpeningUp),
    ("贯彻新发展理念", .art4NewDevelopmentPhilosophy),
    ("保障以中国式现代化全面推进中华民族伟大复兴", .art4ChineseModernization)
  ]

@[norm_projection] def art4DevelopmentClausesProjection :
    LegalModel.EnumerationProjection art4DevelopmentClauses :=
  art4DevelopmentClausesMapping.statement .purpose "立法"
    (decode := art4DevelopmentClausesMapping.decodeHeadTail "，" "立法")

@[legal_model] def art5LegalityClauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal constitutionalLegalityPrinciple.reading.source
    "第5条四项合宪性与法制统一原则分句的逐句结构化对照。"
    "对应 `S035` 第5条第1款 `purpose` 规范记录。"
    [.art5ConstitutionalConformity, .art5StatutoryAuthorityAndProcedure,
     .art5NationalOverallInterest, .art5LegalSystemUnity]

@[legal_model] def art5LegalityClausesMapping :
    LegalModel.EnumerationMapping art5LegalityClauses :=
  art5LegalityClauses.mapAtoms [
    ("立法应当符合宪法的规定、原则和精神", .art5ConstitutionalConformity),
    ("依照法定的权限和程序", .art5StatutoryAuthorityAndProcedure),
    ("从国家整体利益出发", .art5NationalOverallInterest),
    ("维护社会主义法制的统一、尊严、权威", .art5LegalSystemUnity)
  ]

@[norm_projection] def art5LegalityClausesProjection :
    LegalModel.EnumerationProjection art5LegalityClauses :=
  art5LegalityClausesMapping.statement .purpose "立法"
    (decode := art5LegalityClausesMapping.decodeHeadTail "，" "立法")

@[legal_model] def art6P1Clauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal democraticLegislationPrinciple.reading.source
    "第6条第1款三项民主立法与人权公平正义原则分句。"
    "对应 `S035` 第6条第1款 `purpose` 规范记录。"
    [.art6WholeProcessDemocracy, .art6HumanRights, .art6FairnessAndJustice]

@[legal_model] def art6P1ClausesMapping : LegalModel.EnumerationMapping art6P1Clauses :=
  art6P1Clauses.mapAtoms [
    ("立法应当坚持和发展全过程人民民主", .art6WholeProcessDemocracy),
    ("尊重和保障人权", .art6HumanRights),
    ("保障和促进社会公平正义", .art6FairnessAndJustice)
  ]

@[norm_projection] def art6P1ClausesProjection :
    LegalModel.EnumerationProjection art6P1Clauses :=
  art6P1ClausesMapping.statement .purpose "立法"
    (decode := art6P1ClausesMapping.decodeHeadTail "，" "立法")

@[legal_model] def art6P2Clauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 6) "2"
      "立法应当体现人民的意志，发扬社会主义民主，坚持立法公开，保障人民通过多种途径参与立法活动。")
    "第6条第2款四项人民意志、立法公开与多途径参与原则分句。"
    "对应 `S035` 第6条第2款 `purpose` 规范记录。"
    [.art6PeoplesWill, .art6SocialistDemocracy, .art6LegislativeOpenness,
     .art6MultiChannelParticipation]

@[legal_model] def art6P2ClausesMapping : LegalModel.EnumerationMapping art6P2Clauses :=
  art6P2Clauses.mapAtoms [
    ("立法应当体现人民的意志", .art6PeoplesWill),
    ("发扬社会主义民主", .art6SocialistDemocracy),
    ("坚持立法公开", .art6LegislativeOpenness),
    ("保障人民通过多种途径参与立法活动", .art6MultiChannelParticipation)
  ]

@[norm_projection] def art6P2ClausesProjection :
    LegalModel.EnumerationProjection art6P2Clauses :=
  art6P2ClausesMapping.statement .purpose "立法"
    (decode := art6P2ClausesMapping.decodeHeadTail "，" "立法")

@[legal_model] def art7P1Clauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal scientificLegislationPrinciple.reading.source
    "第7条第1款三项科学立法与权责配置原则分句。"
    "对应 `S035` 第7条第1款 `purpose` 规范记录。"
    [.art7GroundedInReality, .art7DevelopmentAndReformFit, .art7RationalRightsPowers]

@[legal_model] def art7P1ClausesMapping : LegalModel.EnumerationMapping art7P1Clauses :=
  art7P1Clauses.mapAtoms [
    ("立法应当从实际出发", .art7GroundedInReality),
    ("适应经济社会发展和全面深化改革的要求", .art7DevelopmentAndReformFit),
    ("科学合理地规定公民、法人和其他组织的权利与义务、国家机关的权力与责任", .art7RationalRightsPowers)
  ]

@[norm_projection] def art7P1ClausesProjection :
    LegalModel.EnumerationProjection art7P1Clauses :=
  art7P1ClausesMapping.statement .purpose "立法"
    (decode := art7P1ClausesMapping.decodeHeadTail "，" "立法")

@[legal_model] def art7P2Clauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 7) "2"
      "法律规范应当明确、具体，具有针对性和可执行性。")
    "第7条第2款两项法律规范质量要求分句。"
    "对应 `S035` 第7条第2款 `purpose` 规范记录。"
    [.art7ClearAndSpecific, .art7TargetedAndExecutable]

@[legal_model] def art7P2ClausesMapping : LegalModel.EnumerationMapping art7P2Clauses :=
  art7P2Clauses.mapAtoms [
    ("法律规范应当明确、具体", .art7ClearAndSpecific),
    ("具有针对性和可执行性", .art7TargetedAndExecutable)
  ]

@[norm_projection] def art7P2ClausesProjection :
    LegalModel.EnumerationProjection art7P2Clauses :=
  art7P2ClausesMapping.statement .purpose "法律规范"
    (decode := art7P2ClausesMapping.decodeHeadTail "，" "法律规范")

@[legal_model] def art8CoreValuesClauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal coreValuesPrinciple.reading.source
    "第8条四项价值导向与精神文明原则分句。"
    "对应 `S035` 第8条第1款 `purpose` 规范记录。"
    [.art8CoreValues, .art8LawAndVirtueCombined, .art8ChineseNationalCommunity,
     .art8SpiritualCivilization]

@[legal_model] def art8CoreValuesClausesMapping :
    LegalModel.EnumerationMapping art8CoreValuesClauses :=
  art8CoreValuesClauses.mapAtoms [
    ("立法应当倡导和弘扬社会主义核心价值观", .art8CoreValues),
    ("坚持依法治国和以德治国相结合", .art8LawAndVirtueCombined),
    ("铸牢中华民族共同体意识", .art8ChineseNationalCommunity),
    ("推动社会主义精神文明建设", .art8SpiritualCivilization)
  ]

@[norm_projection] def art8CoreValuesClausesProjection :
    LegalModel.EnumerationProjection art8CoreValuesClauses :=
  art8CoreValuesClausesMapping.statement .purpose "立法"
    (decode := art8CoreValuesClausesMapping.decodeHeadTail "，" "立法")

@[legal_model] def art9ReformClauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal reformRuleOfLawPrinciple.reading.source
    "第9条四项改革与法治相统一原则分句。"
    "对应 `S035` 第9条第1款 `purpose` 规范记录。"
    [.art9AdaptReformNeeds, .art9ReformRuleOfLawUnity,
     .art9GuidePromoteStandardizeSafeguard, .art9GovernanceModernizationRole]

@[legal_model] def art9ReformClausesMapping : LegalModel.EnumerationMapping art9ReformClauses :=
  art9ReformClauses.mapAtoms [
    ("立法应当适应改革需要", .art9AdaptReformNeeds),
    ("坚持在法治下推进改革和在改革中完善法治相统一", .art9ReformRuleOfLawUnity),
    ("引导、推动、规范、保障相关改革", .art9GuidePromoteStandardizeSafeguard),
    ("发挥法治在国家治理体系和治理能力现代化中的重要作用", .art9GovernanceModernizationRole)
  ]

@[norm_projection] def art9ReformClausesProjection :
    LegalModel.EnumerationProjection art9ReformClauses :=
  art9ReformClausesMapping.statement .purpose "立法"
    (decode := art9ReformClausesMapping.decodeHeadTail "，" "立法")

/-! ### 第10条 NormVerify 对照（第1至4款国家立法权分工与授权） -/

@[norm_projection] def nationalLegislativeOrgansProjection :
    LegalModel.EnumerationProjection nationalLegislativeOrgans :=
  nationalLegislativeOrganTerms.subject .authority "根据宪法规定行使国家立法权"
    (decode := nationalLegislativeOrganTerms.decodeSplit "和")

@[legal_model] def art10P1Power : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal nationalLegislativeOrgans.reading.source
    "第10条第1款全国人大及其常委会依宪法行使国家立法权。"
    "覆盖连接词「和」及行为事项全句。"
    [.art10NationalLegislativePower]

@[legal_model] def art10P1PowerMapping : LegalModel.EnumerationMapping art10P1Power :=
  art10P1Power.mapSingle "全国人民代表大会和全国人民代表大会常务委员会根据宪法规定行使国家立法权"

@[norm_projection] def art10P1PowerProjection :
    LegalModel.EnumerationProjection art10P1Power :=
  art10P1PowerMapping.statement .authority "全国人民代表大会和全国人民代表大会常务委员会"
    (decode := art10P1PowerMapping.decodeWrapped "全国人民代表大会和全国人民代表大会常务委员会" "")

@[legal_model] def art10P2BasicLaws : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal nationalLawSubjects.reading.source
    "第10条第2款全国人民代表大会制定和修改刑事、民事、国家机构和其他基本法律。"
    "对应 `S035` 第10条第2款 `power` 规范记录。"
    [.art10BasicLawCriminal, .art10BasicLawCivil, .art10BasicLawStateOrgansAndOther]

@[legal_model] def art10P2BasicLawsMapping : LegalModel.EnumerationMapping art10P2BasicLaws :=
  art10P2BasicLaws.mapAtoms [
    ("全国人民代表大会制定和修改刑事", .art10BasicLawCriminal),
    ("民事", .art10BasicLawCivil),
    ("国家机构的和其他的基本法律", .art10BasicLawStateOrgansAndOther)
  ]

@[norm_projection] def art10P2BasicLawsProjection :
    LegalModel.EnumerationProjection art10P2BasicLaws :=
  art10P2BasicLawsMapping.statement .authority "全国人民代表大会"
    (decode := art10P2BasicLawsMapping.decodeHeadTail "、" "全国人民代表大会")

@[legal_model] def art10P3NpcscLaws : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal art10Competence.reading.source
    "第10条第3款全国人大常委会制定修改其他法律、闭会期间部分补充修改及其不抵触基本原则限制。"
    "对应 `S035` 第10条第3款 `power` 规范记录及条件、例外字段。"
    [.art10NpcscNonBasicLaws, .art10NpcscRecessPartialAmendment, .art10NpcscNoBasicPrincipleConflict]

@[legal_model] def art10P3NpcscLawsMapping : LegalModel.EnumerationMapping art10P3NpcscLaws :=
  art10P3NpcscLaws.mapAtoms [
    ("全国人民代表大会常务委员会制定和修改除应当由全国人民代表大会制定的法律以外的其他法律", .art10NpcscNonBasicLaws),
    ("在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改", .art10NpcscRecessPartialAmendment),
    ("但是不得同该法律的基本原则相抵触", .art10NpcscNoBasicPrincipleConflict)
  ]

@[norm_projection] def art10P3NpcscLawsProjection :
    LegalModel.EnumerationProjection art10P3NpcscLaws :=
  art10P3NpcscLawsMapping.statement .authority "全国人民代表大会常务委员会"
    (prerequisites := ["在全国人民代表大会闭会期间"])
    (exceptions := ["不得同该法律的基本原则相抵触"])
    (decode := fun text => do
      let main ← art10P3NpcscLawsMapping.decodeHeadTail "；" "全国人民代表大会常务委员会" "" text
      let limit ← art10P3NpcscLawsMapping.decode "但是不得同该法律的基本原则相抵触"
      return main ++ limit)

@[legal_model] def art10P4Delegation : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 10) "4"
      "全国人民代表大会可以授权全国人民代表大会常务委员会制定相关法律。")
    "第10条第4款全国人大授权常委会制定相关法律。"
    "对应 `S035` 第10条第4款 `power` 规范记录。"
    [.art10NpcDelegateToNpcsc]

@[legal_model] def art10P4DelegationMapping : LegalModel.EnumerationMapping art10P4Delegation :=
  art10P4Delegation.mapSingle "全国人民代表大会可以授权全国人民代表大会常务委员会制定相关法律"

@[norm_projection] def art10P4DelegationProjection :
    LegalModel.EnumerationProjection art10P4Delegation :=
  art10P4DelegationMapping.statement .authority "全国人民代表大会"
    (decode := art10P4DelegationMapping.decodeWrapped "全国人民代表大会" "")

/-! ### 第11条 NormVerify 对照（法律保留十一种事项；上游 `S035` 引文截断至统领句） -/

/-- 说明：第11条区分三层机制：（1）上游 `S035` `sourceQuote` 截断至统领句，`art11ExclusiveLawListMapping`
通过 `mapSingle` 将全部枚举值锚定到统领句（单跑 `Mapping.decode` 仅凭统领句即可返回完整列表，不能从首段文字独立读出犯罪和刑罚等具体事项）；
（2）`art11ExclusiveLawListProjection.decode` 实际核对上游 `S035` 的完整 `what` 行为字段（含全部11项分号拼接全文，仅传统领句返回 `none`）；
（3）下方 `art11Item1`–`art11Item11` 对11项正文分别建立独立原文映射而不构造虚假投影。 -/
@[legal_model] def art11ExclusiveLawList : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1" "下列事项只能制定法律：")
    "第11条十一种只能制定法律的事项清单与统领句（对应 `S035` 第11条第1款 `what` 字段）。"
    "上游 `S035` 记录 `sourceQuote` 截断至统领句，但完整 `what` 行为字段经下方投影 `decode` 参与全项比对；各项正文另于下方 1.1–1.11 独立原文映射。"
    [.art11IntroExclusiveLaw, .art11StateSovereignty, .art11StateOrgansOrganization,
     .art11AutonomySystems, .art11CrimeAndPenalty, .art11PoliticalRightsAndLiberty,
     .art11BasicTaxSystem, .art11NonStatePropertyExpropriation, .art11BasicCivilSystem,
     .art11BasicEconomicFiscalFinanceTrade, .art11LitigationAndArbitration,
     .art11OtherMandatoryNpcLaws]

@[legal_model] def art11ExclusiveLawListMapping :
    LegalModel.EnumerationMapping art11ExclusiveLawList :=
  art11ExclusiveLawList.mapSingle "下列事项只能制定法律："

@[norm_projection] def art11ExclusiveLawListProjection :
    LegalModel.EnumerationProjection art11ExclusiveLawList :=
  art11ExclusiveLawListMapping.statement .authority "全国人民代表大会及其常务委员会"
    (territorialScope := some "下列事项只能制定法律")
    (decode := fun text => do
      let rest ← text.dropPrefix? "下列事项只能制定法律："
      let parts := rest.toString.splitOn "；"
      guard (parts == [
        "国家主权的事项",
        "各级人民代表大会、人民政府、监察委员会、人民法院和人民检察院的产生、组织和职权",
        "民族区域自治制度、特别行政区制度、基层群众自治制度",
        "犯罪和刑罚",
        "对公民政治权利的剥夺、限制人身自由的强制措施和处罚",
        "税种的设立、税率的确定和税收征收管理等税收基本制度",
        "对非国有财产的征收、征用",
        "民事基本制度",
        "基本经济制度以及财政、海关、金融和外贸的基本制度",
        "诉讼制度和仲裁基本制度",
        "必须由全国人民代表大会及其常务委员会制定法律的其他事项"
      ])
      art11ExclusiveLawListMapping.decode "下列事项只能制定法律：")

/-- 第11条第1至11项逐项原文忠实映射（上游 `S035` 引文未收录项正文，故不加虚假投影）。 -/
@[legal_model] def art11Item1 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.1" "（一）国家主权的事项；")
    "第11条第1项国家主权事项法律保留。" "仅作法源词项映射。" [.art11StateSovereignty]
@[legal_model] def art11Item1Mapping : LegalModel.EnumerationMapping art11Item1 :=
  art11Item1.mapSingle "国家主权的事项"

@[legal_model] def art11Item2 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.2"
      "（二）各级人民代表大会、人民政府、监察委员会、人民法院和人民检察院的产生、组织和职权；")
    "第11条第2项国家机关产生、组织和职权法律保留。" "仅作法源词项映射。" [.art11StateOrgansOrganization]
@[legal_model] def art11Item2Mapping : LegalModel.EnumerationMapping art11Item2 :=
  art11Item2.mapSingle "各级人民代表大会、人民政府、监察委员会、人民法院和人民检察院的产生、组织和职权"

@[legal_model] def art11Item3 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.3"
      "（三）民族区域自治制度、特别行政区制度、基层群众自治制度；")
    "第11条第3项三项基本自治与特别行政区制度法律保留。" "仅作法源词项映射。" [.art11AutonomySystems]
@[legal_model] def art11Item3Mapping : LegalModel.EnumerationMapping art11Item3 :=
  art11Item3.mapSingle "民族区域自治制度、特别行政区制度、基层群众自治制度"

@[legal_model] def art11Item4 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.4" "（四）犯罪和刑罚；")
    "第11条第4项犯罪和刑罚绝对法律保留。" "仅作法源词项映射。" [.art11CrimeAndPenalty]
@[legal_model] def art11Item4Mapping : LegalModel.EnumerationMapping art11Item4 :=
  art11Item4.mapSingle "犯罪和刑罚"

@[legal_model] def art11Item5 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.5"
      "（五）对公民政治权利的剥夺、限制人身自由的强制措施和处罚；")
    "第11条第5项政治权利剥夺及人身自由强制措施与处罚绝对法律保留。" "仅作法源词项映射。" [.art11PoliticalRightsAndLiberty]
@[legal_model] def art11Item5Mapping : LegalModel.EnumerationMapping art11Item5 :=
  art11Item5.mapSingle "对公民政治权利的剥夺、限制人身自由的强制措施和处罚"

@[legal_model] def art11Item6 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.6"
      "（六）税种的设立、税率的确定和税收征收管理等税收基本制度；")
    "第11条第6项税收基本制度法律保留。" "仅作法源词项映射。" [.art11BasicTaxSystem]
@[legal_model] def art11Item6Mapping : LegalModel.EnumerationMapping art11Item6 :=
  art11Item6.mapSingle "税种的设立、税率的确定和税收征收管理等税收基本制度"

@[legal_model] def art11Item7 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.7" "（七）对非国有财产的征收、征用；")
    "第11条第7项非国有财产征收征用法律保留。" "仅作法源词项映射。" [.art11NonStatePropertyExpropriation]
@[legal_model] def art11Item7Mapping : LegalModel.EnumerationMapping art11Item7 :=
  art11Item7.mapSingle "对非国有财产的征收、征用"

@[legal_model] def art11Item8 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.8" "（八）民事基本制度；")
    "第11条第8项民事基本制度法律保留。" "仅作法源词项映射。" [.art11BasicCivilSystem]
@[legal_model] def art11Item8Mapping : LegalModel.EnumerationMapping art11Item8 :=
  art11Item8.mapSingle "民事基本制度"

@[legal_model] def art11Item9 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.9"
      "（九）基本经济制度以及财政、海关、金融和外贸的基本制度；")
    "第11条第9项基本经济、财政、海关、金融与外贸基本制度法律保留。" "仅作法源词项映射。"
    [.art11BasicEconomicFiscalFinanceTrade]
@[legal_model] def art11Item9Mapping : LegalModel.EnumerationMapping art11Item9 :=
  art11Item9.mapSingle "基本经济制度以及财政、海关、金融和外贸的基本制度"

@[legal_model] def art11Item10 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.10" "（十）诉讼制度和仲裁基本制度；")
    "第11条第10项诉讼制度与仲裁基本制度法律保留。" "仅作法源词项映射。" [.art11LitigationAndArbitration]
@[legal_model] def art11Item10Mapping : LegalModel.EnumerationMapping art11Item10 :=
  art11Item10.mapSingle "诉讼制度和仲裁基本制度"

@[legal_model] def art11Item11 : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 11) "1.11"
      "（十一）必须由全国人民代表大会及其常务委员会制定法律的其他事项。")
    "第11条第11项兜底法律保留事项。" "仅作法源词项映射。" [.art11OtherMandatoryNpcLaws]
@[legal_model] def art11Item11Mapping : LegalModel.EnumerationMapping art11Item11 :=
  art11Item11.mapSingle "必须由全国人民代表大会及其常务委员会制定法律的其他事项"

/-! ### 第12至16条 NormVerify 对照（授权立法范围、期限、终止、禁止转授与改革试点） -/

@[legal_model] def art12DelegationClauses : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 12) "1"
      "本法第十一条规定的事项尚未制定法律的，全国人民代表大会及其常务委员会有权作出决定，授权国务院可以根据实际需要，对其中的部分事项先制定行政法规，但是有关犯罪和刑罚、对公民政治权利的剥夺和限制人身自由的强制措施和处罚、司法制度等事项除外。")
    "第12条相对法律保留授权条件、授权国务院先制定行政法规职权及绝对保留排除条款。"
    "与 `CompetenceReview.delegation` 实体三态模型互补，对应 `S035` 第12条第1款。"
    [.art12UnenactedArt11Condition, .art12DelegateStateCouncilAdminReg, .art12AbsoluteExclusions]

@[legal_model] def art12DelegationClausesMapping :
    LegalModel.EnumerationMapping art12DelegationClauses :=
  art12DelegationClauses.mapAtoms [
    ("本法第十一条规定的事项尚未制定法律的", .art12UnenactedArt11Condition),
    ("全国人民代表大会及其常务委员会有权作出决定，授权国务院可以根据实际需要，对其中的部分事项先制定行政法规", .art12DelegateStateCouncilAdminReg),
    ("但是有关犯罪和刑罚、对公民政治权利的剥夺和限制人身自由的强制措施和处罚、司法制度等事项除外", .art12AbsoluteExclusions)
  ]

@[norm_projection] def art12DelegationClausesProjection :
    LegalModel.EnumerationProjection art12DelegationClauses :=
  art12DelegationClausesMapping.statement .authority "全国人民代表大会及其常务委员会"
    (prerequisites := ["本法第十一条规定的事项尚未制定法律的"])
    (exceptions := ["有关犯罪和刑罚、对公民政治权利的剥夺和限制人身自由的强制措施和处罚、司法制度等事项除外"])
    (decode := fun text => do
      let cond ← art12DelegationClausesMapping.decode "本法第十一条规定的事项尚未制定法律的"
      let body ← art12DelegationClausesMapping.decodeWrapped "全国人民代表大会及其常务委员会" "" text
      let exc ← art12DelegationClausesMapping.decode
        "但是有关犯罪和刑罚、对公民政治权利的剥夺和限制人身自由的强制措施和处罚、司法制度等事项除外"
      return cond ++ body ++ exc)

@[legal_model] def art13P1Elements : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 13) "1"
      "授权决定应当明确授权的目的、事项、范围、期限以及被授权机关实施授权决定应当遵循的原则等。")
    "第13条第1款授权决定应当明确的五类核心要素与原则。"
    "对应 `S035` 第13条第1款 `duty` 规范记录。"
    [.art13DelegationDecisionElements]

@[legal_model] def art13P1ElementsMapping : LegalModel.EnumerationMapping art13P1Elements :=
  art13P1Elements.mapSingle "授权决定应当明确授权的目的、事项、范围、期限以及被授权机关实施授权决定应当遵循的原则等"

@[norm_projection] def art13P1ElementsProjection :
    LegalModel.EnumerationProjection art13P1Elements :=
  art13P1ElementsMapping.statement .duty "授权决定"
    (decode := art13P1ElementsMapping.decodeWrapped "授权决定" "")

@[legal_model] def art13P2TermLimit : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 13) "2"
      "授权的期限不得超过五年，但是授权决定另有规定的除外。")
    "第13条第2款五年授权期限上限与授权决定另有规定例外。"
    "与 `CompetenceReview.termDates` 公历五年上限模型互补，对应 `S035` 第13条第2款。"
    [.art13FiveYearMaximum, .art13DecisionOtherwiseException]

@[legal_model] def art13P2TermLimitMapping : LegalModel.EnumerationMapping art13P2TermLimit :=
  art13P2TermLimit.mapAtoms [
    ("授权的期限不得超过五年", .art13FiveYearMaximum),
    ("但是授权决定另有规定的除外", .art13DecisionOtherwiseException)
  ]

@[norm_projection] def art13P2TermLimitProjection :
    LegalModel.EnumerationProjection art13P2TermLimit :=
  art13P2TermLimitMapping.statement .duty "授权机关"
    (exceptions := ["授权决定另有规定的除外"])
    (quantityConstraint := some "五年")
    (decode := fun text => do
      let main ← art13P2TermLimitMapping.decode text
      let exc ← art13P2TermLimitMapping.decode "但是授权决定另有规定的除外"
      return main ++ exc)

@[legal_model] def art13P3Report : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 13) "3"
      "被授权机关应当在授权期限届满的六个月以前，向授权机关报告授权决定实施的情况，并提出是否需要制定有关法律的意见；")
    "第13条第3款前句授权届满前六个月报告与立法意见义务。"
    "对应 `S035` 第13条第3款第1条 `duty` 规范记录。"
    [.art13SixMonthPreExpiryReport]

@[legal_model] def art13P3ReportMapping : LegalModel.EnumerationMapping art13P3Report :=
  art13P3Report.mapSingle
    "被授权机关应当在授权期限届满的六个月以前，向授权机关报告授权决定实施的情况，并提出是否需要制定有关法律的意见"

@[norm_projection] def art13P3ReportProjection :
    LegalModel.EnumerationProjection art13P3Report :=
  art13P3ReportMapping.statement .duty "被授权机关"
    (proceduralTiming := some "授权期限届满的六个月以前")
    (quantityConstraint := some "六个月")
    (decode := art13P3ReportMapping.decodeWrapped "被授权机关" "")

@[legal_model] def art13P3Extension : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 13) "3"
      "需要继续授权的，可以提出相关意见，由全国人民代表大会及其常务委员会决定。")
    "第13条第3款后句继续授权意见提出与决定程序。"
    "对应 `S035` 第13条第3款第2条 `permission` 规范记录。"
    [.art13ExtensionRequestByNpcsc]

@[legal_model] def art13P3ExtensionMapping : LegalModel.EnumerationMapping art13P3Extension :=
  art13P3Extension.mapSingle "需要继续授权的，可以提出相关意见，由全国人民代表大会及其常务委员会决定"

@[norm_projection] def art13P3ExtensionProjection :
    LegalModel.EnumerationProjection art13P3Extension :=
  art13P3ExtensionMapping.statement .permission "被授权机关"
    (prerequisites := ["需要继续授权"])
    (decode := art13P3ExtensionMapping.decode)

@[legal_model] def art14EnactDuty : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 14) "1"
      "授权立法事项，经过实践检验，制定法律的条件成熟时，由全国人民代表大会及其常务委员会及时制定法律。")
    "第14条前句授权事项实践检验成熟时由全国人大及其常委会及时制定法律。"
    "对应 `S035` 第14条第1款第1条 `duty` 规范记录。"
    [.art14MaturityCondition, .art14TimelyLawEnactment]

@[legal_model] def art14EnactDutyMapping : LegalModel.EnumerationMapping art14EnactDuty :=
  art14EnactDuty.mapAtoms [
    ("授权立法事项，经过实践检验，制定法律的条件成熟时", .art14MaturityCondition),
    ("由全国人民代表大会及其常务委员会及时制定法律", .art14TimelyLawEnactment)
  ]

@[norm_projection] def art14EnactDutyProjection :
    LegalModel.EnumerationProjection art14EnactDuty :=
  art14EnactDutyMapping.statement .duty "全国人民代表大会及其常务委员会"
    (prerequisites := ["授权立法事项经过实践检验，制定法律的条件成熟"])
    (decode := fun text => do
      let cond ← art14EnactDutyMapping.decode "授权立法事项，经过实践检验，制定法律的条件成熟时"
      let act ← art14EnactDutyMapping.decodeWrapped "由全国人民代表大会及其常务委员会" "" text
      return cond ++ act)

@[legal_model] def art14TerminationEffect : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 14) "1"
      "法律制定后，相应立法事项的授权终止。")
    "第14条后句法律制定后相应立法事项授权终止的法律效果。"
    "对应 `S035` 第14条第1款第2条 `effect` 规范记录。"
    [.art14AfterLawEnacted, .art14DelegationTerminates]

@[legal_model] def art14TerminationEffectMapping :
    LegalModel.EnumerationMapping art14TerminationEffect :=
  art14TerminationEffect.mapAtoms [
    ("法律制定后", .art14AfterLawEnacted),
    ("相应立法事项的授权终止", .art14DelegationTerminates)
  ]

@[norm_projection] def art14TerminationEffectProjection :
    LegalModel.EnumerationProjection art14TerminationEffect :=
  art14TerminationEffectMapping.statement .effect "授权"
    (prerequisites := ["法律制定后"])
    (proceduralTiming := some "法律制定后")
    (decode := fun text => do
      let cond ← art14TerminationEffectMapping.decode "法律制定后"
      let eff ← art14TerminationEffectMapping.decode text
      return cond ++ eff)

@[legal_model] def art15P1Compliance : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal delegatedPowerCompliance.reading.source
    "第15条第1款被授权机关严格按照授权决定行使权力义务。"
    "对应 `S035` 第15条第1款 `duty` 规范记录。"
    [.art15StrictComplianceDuty]

@[legal_model] def art15P1ComplianceMapping : LegalModel.EnumerationMapping art15P1Compliance :=
  art15P1Compliance.mapSingle "被授权机关应当严格按照授权决定行使被授予的权力"

@[norm_projection] def art15P1ComplianceProjection :
    LegalModel.EnumerationProjection art15P1Compliance :=
  art15P1ComplianceMapping.statement .duty "被授权机关"
    (decode := art15P1ComplianceMapping.decodeWrapped "被授权机关应当" "")

@[legal_model] def art15P2NoSubdelegation : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 15) "2"
      "被授权机关不得将被授予的权力转授给其他机关。")
    "第15条第2款被授权机关绝对禁止转授红线。"
    "对应 `S035` 第15条第2款 `prohibition` 规范记录。"
    [.art15SubdelegationProhibition]

@[legal_model] def art15P2NoSubdelegationMapping :
    LegalModel.EnumerationMapping art15P2NoSubdelegation :=
  art15P2NoSubdelegation.mapSingle "被授权机关不得将被授予的权力转授给其他机关"

@[norm_projection] def art15P2NoSubdelegationProjection :
    LegalModel.EnumerationProjection art15P2NoSubdelegation :=
  art15P2NoSubdelegationMapping.statement .prohibition "被授权机关"
    (decode := art15P2NoSubdelegationMapping.decodeWrapped "被授权机关" "")

@[legal_model] def art16P1Pilot : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal reformPilotAuthorization.reading.source
    "第16条第1款改革试点暂时调整或者暂时停止适用法律部分规定授权。"
    "对应 `S035` 第16条第1款 `power` 规范记录。"
    [.art16ReformPilotAuthorization]

@[legal_model] def art16P1PilotMapping : LegalModel.EnumerationMapping art16P1Pilot :=
  art16P1Pilot.mapSingle
    "全国人民代表大会及其常务委员会可以根据改革发展的需要，决定就特定事项授权在规定期限和范围内暂时调整或者暂时停止适用法律的部分规定"

@[norm_projection] def art16P1PilotProjection :
    LegalModel.EnumerationProjection art16P1Pilot :=
  art16P1PilotMapping.statement .authority "全国人民代表大会及其常务委员会"
    (prerequisites := ["根据改革发展的需要"])
    (decode := art16P1PilotMapping.decodeWrapped "全国人民代表大会及其常务委员会可以根据改革发展的需要，" "")

@[legal_model] def art16P2AmendDuty : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 16) "2"
      "暂时调整或者暂时停止适用法律的部分规定的事项，实践证明可行的，由全国人民代表大会及其常务委员会及时修改有关法律；")
    "第16条第2款前句实践证明可行时及时修改有关法律。"
    "对应 `S035` 第16条第2款第1条 `duty` 规范记录。"
    [.art16ProvenFeasibleCondition, .art16TimelyLawAmendment]

@[legal_model] def art16P2AmendDutyMapping : LegalModel.EnumerationMapping art16P2AmendDuty :=
  art16P2AmendDuty.mapAtoms [
    ("暂时调整或者暂时停止适用法律的部分规定的事项，实践证明可行的", .art16ProvenFeasibleCondition),
    ("由全国人民代表大会及其常务委员会及时修改有关法律", .art16TimelyLawAmendment)
  ]

@[norm_projection] def art16P2AmendDutyProjection :
    LegalModel.EnumerationProjection art16P2AmendDuty :=
  art16P2AmendDutyMapping.statement .duty "全国人民代表大会及其常务委员会"
    (prerequisites := ["暂时调整或者暂时停止适用法律的部分规定的事项，实践证明可行"])
    (decode := fun text => do
      let cond ← art16P2AmendDutyMapping.decode "暂时调整或者暂时停止适用法律的部分规定的事项，实践证明可行的"
      let act ← art16P2AmendDutyMapping.decodeWrapped "由全国人民代表大会及其常务委员会" "" text
      return cond ++ act)

@[legal_model] def art16P2ExtendOrRestore : LegalModel (List GeneralAuthorityNormClause) :=
  LegalModel.literal
    (legislationFamily.source .amended2023 (.ordinary 16) "2"
      "修改法律的条件尚不成熟的，可以延长授权的期限，或者恢复施行有关法律规定。")
    "第16条第2款后句修法条件尚不成熟时延长授权期限或者恢复施行有关法律规定。"
    "对应 `S035` 第16条第2款第2条 `permission` 规范记录。"
    [.art16UnmatureAmendmentCondition, .art16ExtendOrRestore]

@[legal_model] def art16P2ExtendOrRestoreMapping :
    LegalModel.EnumerationMapping art16P2ExtendOrRestore :=
  art16P2ExtendOrRestore.mapAtoms [
    ("修改法律的条件尚不成熟的", .art16UnmatureAmendmentCondition),
    ("可以延长授权的期限，或者恢复施行有关法律规定", .art16ExtendOrRestore)
  ]

@[norm_projection] def art16P2ExtendOrRestoreProjection :
    LegalModel.EnumerationProjection art16P2ExtendOrRestore :=
  art16P2ExtendOrRestoreMapping.statement .permission "全国人民代表大会及其常务委员会"
    (prerequisites := ["修改法律的条件尚不成熟"])
    (decode := fun text => do
      let cond ← art16P2ExtendOrRestoreMapping.decode "修改法律的条件尚不成熟的"
      let act ← art16P2ExtendOrRestoreMapping.decodeWrapped "可以" "" text
      return cond ++ act)

end CnLaw.Semantics.Constitutional.LegislationLaw.GeneralAndAuthority
