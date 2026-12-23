import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国反有组织犯罪法》总则、境外黑社会适用与预防治理（第1–18、20–21条未覆盖条款）

2021-12-24 通过，2022-05-01 施行（全国目录 `cn_08_003`）。
原文逐字核对自全国人大公布的有效文本与仓库固定镜像 `法律/反有组织犯罪法`；版别键与既有
`AntiOrganizedCrime/Emergency.lean`、`Prevention.lean` 保持一致（`"2021-12-24"`）。

本模块为第一章总则与第二章预防和治理中既有 `Prevention.lean`（第2条第1–2款、第11条第2款、第15条第2款、第19条）之外的全部 20 条
（第1、2(3)、3至10、11(1)、12至14、15(1)、16至18、20、21条）逐条提供独立主法源 `@[legal_model]` 模型与公开定理。
-/

namespace CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeGovernanceAndPrevention
open CnLaw Organization Shared.ActionVocabulary

@[legal_auxiliary "三值判断的适用域保护，主体或前提未核实时保持未决"]
def inScope (domain result : FactStatus) : FactStatus :=
  match domain with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值析取成立的等价展开，供证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第一章 总则与境外黑社会组织适用（第1至10条） -/

@[legal_model] structure GeneralGovernanceFact where
  preventPunishAndProtect : FactStatus
  overallSecurityAndSystem : FactStatus
  combinedWorkPrinciples : FactStatus
  conductedLawfully : FactStatus
  respectHumanRights : FactStatus
  protectLawfulRights : FactStatus

@[legal_model] def art1Purpose : LegalModel (GeneralGovernanceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 1, "1"⟩,
        "为了预防和惩治有组织犯罪，加强和规范反有组织犯罪工作，维护国家安全、社会秩序、经济秩序，保护公民和组织的合法权益，根据宪法，制定本法。"⟩
     methods := [.literal]
     conclusion := "第1条确立预防惩治有组织犯罪、维护国家安全与社会经济秩序及保护公民组织合法权益的立法目的。"
     scopeNote := "仅评价措施目的与本条法定目标的一致性。"
     externalFacts := ["措施与预防惩治有组织犯罪及保护合法权益目的的关联事实。"] },
   fun f => f.preventPunishAndProtect⟩

@[legal_model] structure OverseasTriadJurisdictionFact where
  isOverseasTriad : FactStatus
  recruitsMembersInPrc : FactStatus
  commitsCrimeInPrc : FactStatus
  commitsCrimeAbroadAgainstPrcState : FactStatus
  commitsCrimeAbroadAgainstPrcCitizen : FactStatus

@[legal_model] def overseasTriadApplies : LegalModel (OverseasTriadJurisdictionFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 2, "3"⟩,
        "境外的黑社会组织到中华人民共和国境内发展组织成员、实施犯罪，以及在境外对中华人民共和国国家或者公民犯罪的，适用本法。"⟩
     methods := [.literal]
     conclusion := "境外黑社会组织到我国境内发展成员或实施犯罪，或在境外对我国国家或公民犯罪，满足任一连结点即适用本法。"
     scopeNote := "不替代第2条第1、2款对境内黑社会性质组织与恶势力组织的认定；非境外黑社会组织时返回未决。"
     externalFacts := ["境外黑社会组织属性、境内发展成员、境内实施犯罪、境外对我国国家犯罪、境外对我国公民犯罪。"] },
   fun f => inScope f.isOverseasTriad
     (f.recruitsMembersInPrc.or (f.commitsCrimeInPrc.or
       (f.commitsCrimeAbroadAgainstPrcState.or f.commitsCrimeAbroadAgainstPrcCitizen)))⟩

@[legal_model] def art3PreventionSystem : LegalModel (GeneralGovernanceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 3, "1"⟩,
        "反有组织犯罪工作应当坚持总体国家安全观，综合运用法律、经济、科技、文化、教育等手段，建立健全反有组织犯罪工作机制和有组织犯罪预防治理体系。"⟩
     methods := [.literal]
     conclusion := "第3条确立总体国家安全观及综合运用多维手段建立健全预防治理体系。"
     scopeNote := "制度建设符合性评价。"
     externalFacts := ["总体国家安全观与综合预防治理体系建立健全事实。"] },
   fun f => f.overallSecurityAndSystem⟩

@[legal_model] def art4WorkPrinciples : LegalModel (GeneralGovernanceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 4, "1"⟩,
        "反有组织犯罪工作应当坚持专门工作与群众路线相结合，坚持专项治理与系统治理相结合，坚持与反腐败相结合，坚持与加强基层组织建设相结合，惩防并举、标本兼治。"⟩
     methods := [.literal]
     conclusion := "第4条确立四结合与惩防并举、标本兼治工作原则。"
     scopeNote := "治理机制原则符合性评价。"
     externalFacts := ["四结合及惩防并举方针落实事实。"] },
   fun f => f.combinedWorkPrinciples⟩

@[legal_model] def art5LegalityAndRights : LegalModel (GeneralGovernanceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 5, "1"⟩,
        "反有组织犯罪工作应当依法进行，尊重和保障人权，维护公民和组织的合法权益。"⟩
     methods := [.literal]
     conclusion := "依法进行、尊重和保障人权、维护公民和组织合法权益三项底线并列必具。"
     scopeNote := "任一约束遭否定即不满足本条底线。"
     externalFacts := ["依法进行、尊重和保障人权、维护公民和组织合法权益事实。"] },
   fun f => FactStatus.all [f.conductedLawfully, f.respectHumanRights, f.protectLawfulRights]⟩

theorem art1_purpose_iff (g : GeneralGovernanceFact) :
    art1Purpose.expected g = g.preventPunishAndProtect := rfl

theorem art2p3_overseas_triad_iff (o : OverseasTriadJurisdictionFact) :
    overseasTriadApplies.expected o = .established ↔
      o.isOverseasTriad = .established ∧
      (o.recruitsMembersInPrc = .established ∨ o.commitsCrimeInPrc = .established ∨
       o.commitsCrimeAbroadAgainstPrcState = .established ∨
       o.commitsCrimeAbroadAgainstPrcCitizen = .established) := by
  simp only [overseasTriadApplies, inScope]
  cases o.isOverseasTriad <;> simp [either]

theorem art3_prevention_system_iff (g : GeneralGovernanceFact) :
    art3PreventionSystem.expected g = g.overallSecurityAndSystem := rfl

theorem art4_work_principles_iff (g : GeneralGovernanceFact) :
    art4WorkPrinciples.expected g = g.combinedWorkPrinciples := rfl

theorem art5_legality_rights_iff (g : GeneralGovernanceFact) :
    art5LegalityAndRights.expected g = .established ↔
      g.conductedLawfully = .established ∧ g.respectHumanRights = .established ∧
      g.protectLawfulRights = .established := by
  simp [art5LegalityAndRights, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] structure MultiOrganAndSocialDutyFact where
  organsCooperateAndCheck : FactStatus
  grassrootsMobilized : FactStatus
  assistsAndCooperates : FactStatus
  assistedProtected : FactStatus
  reportedOrOutstandingContribution : FactStatus
  commendedAndRewarded : FactStatus
  govOrganizedAndAssessed : FactStatus
  committeeAssisted : FactStatus
  deptPublicityDone : FactStatus
  judicialCasePublicityDone : FactStatus
  mediaTargetedPublicityDone : FactStatus

@[legal_model] def art6OrganCooperation : LegalModel (MultiOrganAndSocialDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 6, "1"⟩,
        "监察机关、人民法院、人民检察院、公安机关、司法行政机关以及其他有关国家机关，应当根据分工，互相配合，互相制约，依法做好反有组织犯罪工作。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 6, "2"⟩,
        "有关部门应当动员、依靠村民委员会、居民委员会、企业事业单位、社会组织，共同开展反有组织犯罪工作。"⟩,
        .relatedProvision, "第6条第2款规定动员依靠基层与社会力量。"⟩]
     conclusion := "五机关及其他有关国家机关须依法分工配合制约，并动员依靠基层和社会组织共同开展工作。"
     scopeNote := "不替代各机关法定侦查检察审判职责。"
     externalFacts := ["机关分工配合制约事实与基层社会组织动员事实。"] },
   fun f => f.organsCooperateAndCheck.and f.grassrootsMobilized⟩

@[legal_model] def art7AssistanceAndProtection : LegalModel (MultiOrganAndSocialDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 7, "1"⟩,
        "任何单位和个人都有协助、配合有关部门开展反有组织犯罪工作的义务。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 7, "2"⟩,
        "国家依法对协助、配合反有组织犯罪工作的单位和个人给予保护。"⟩,
        .relatedProvision, "第7条第2款规定依法给予保护。"⟩]
     conclusion := "单位和个人履行协助配合义务同时对应获得国家依法保护。"
     scopeNote := "具体人身保护措施另见第61、62条。"
     externalFacts := ["协助配合义务履行及国家依法保护落实事实。"] },
   fun f => f.assistsAndCooperates.and f.assistedProtected⟩

@[legal_model] def art8ReportingReward : LegalModel (MultiOrganAndSocialDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 8, "2"⟩,
        "对举报有组织犯罪或者在反有组织犯罪工作中作出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 8, "1"⟩,
        "国家鼓励单位和个人举报有组织犯罪。"⟩,
        .relatedProvision, "第8条第1款鼓励举报有组织犯罪。"⟩]
     conclusion := "举报有组织犯罪或在反有组织犯罪工作中作出突出贡献的单位和个人，依规定给予表彰奖励。"
     scopeNote := "未核实举报或突出贡献事实时返回未决。"
     externalFacts := ["举报或突出贡献事实及依法表彰奖励事实。"] },
   fun f => inScope f.reportedOrOutstandingContribution f.commendedAndRewarded⟩

@[legal_model] def art9GovAssessmentAndGrassroots : LegalModel (MultiOrganAndSocialDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 9, "1"⟩,
        "各级人民政府和有关部门应当依法组织开展有组织犯罪预防和治理工作，将有组织犯罪预防和治理工作纳入考评体系。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 9, "2"⟩,
        "村民委员会、居民委员会应当协助人民政府以及有关部门开展有组织犯罪预防和治理工作。"⟩,
        .relatedProvision, "第9条第2款规定村居委会协助义务。"⟩]
     conclusion := "各级政府及部门须将预防治理纳入考评体系，村居委会依法予以协助。"
     scopeNote := "双项职责并列核对。"
     externalFacts := ["政府组织开展并纳入考评体系事实、村居委会协助事实。"] },
   fun f => f.govOrganizedAndAssessed.and f.committeeAssisted⟩

@[legal_model] def art10ThreeTierPublicity : LegalModel (MultiOrganAndSocialDutyFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 10, "1"⟩,
        "承担有组织犯罪预防和治理职责的部门应当开展反有组织犯罪宣传教育，增强公民的反有组织犯罪意识和能力。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 10, "2"⟩,
         "监察机关、人民法院、人民检察院、公安机关、司法行政机关应当通过普法宣传、以案释法等方式，开展反有组织犯罪宣传教育。"⟩,
         .relatedProvision, "第10条第2款五机关普法与以案释法义务。"⟩,
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 10, "3"⟩,
         "新闻、广播、电视、文化、互联网信息服务等单位，应当有针对性地面向社会开展反有组织犯罪宣传教育。"⟩,
         .relatedProvision, "第10条第3款传媒互联网针对性宣传义务。"⟩]
     conclusion := "职责部门宣传、五机关以案释法及传媒互联网针对性宣传三层义务共同构成第10条宣传教育体系。"
     scopeNote := "仅核对宣传教育职责履行状态。"
     externalFacts := ["三类主体宣传教育落实事实。"] },
   fun f => FactStatus.all [f.deptPublicityDone, f.judicialCasePublicityDone, f.mediaTargetedPublicityDone]⟩

theorem art6_organ_cooperation_iff (f : MultiOrganAndSocialDutyFact) :
    art6OrganCooperation.expected f = .established ↔
      f.organsCooperateAndCheck = .established ∧ f.grassrootsMobilized = .established := by
  simp [art6OrganCooperation, FactStatus.and_eq_established_iff]

theorem art7_assistance_protection_iff (f : MultiOrganAndSocialDutyFact) :
    art7AssistanceAndProtection.expected f = .established ↔
      f.assistsAndCooperates = .established ∧ f.assistedProtected = .established := by
  simp [art7AssistanceAndProtection, FactStatus.and_eq_established_iff]

theorem art8_reporting_reward_iff (f : MultiOrganAndSocialDutyFact) :
    art8ReportingReward.expected f = .established ↔
      f.reportedOrOutstandingContribution = .established ∧ f.commendedAndRewarded = .established := by
  simp only [art8ReportingReward, inScope]; cases f.reportedOrOutstandingContribution <;> simp

theorem art9_gov_assessment_iff (f : MultiOrganAndSocialDutyFact) :
    art9GovAssessmentAndGrassroots.expected f = .established ↔
      f.govOrganizedAndAssessed = .established ∧ f.committeeAssisted = .established := by
  simp [art9GovAssessmentAndGrassroots, FactStatus.and_eq_established_iff]

theorem art10_publicity_iff (f : MultiOrganAndSocialDutyFact) :
    art10ThreeTierPublicity.expected f = .established ↔
      f.deptPublicityDone = .established ∧ f.judicialCasePublicityDone = .established ∧
      f.mediaTargetedPublicityDone = .established := by
  simp [art10ThreeTierPublicity, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第二章 预防和治理（第11(1)、12–15(1)、16–18、20–21条） -/

@[legal_model] structure PreventionMechanismFact where
  campusMechanismAndEducation : FactStatus
  isVillageOrNeighborhoodCandidate : FactStatus
  vettedJointlyByCivilSupPolice : FactStatus
  hasOrganizedCrimeCriminalRecord : FactStatus
  handledTimelyPerRules : FactStatus
  organizedCrimeClueFound : FactStatus
  clueReportedTimelyToPolice : FactStatus
  industryMechanismAndMonitoring : FactStatus
  caseHandlingOrganFoundIndustryGap : FactStatus
  writtenSuggestionIssued : FactStatus
  regulatorHandledAndWrittenFeedback : FactStatus
  policeJointlyDesignatedPriority : FactStatus

@[legal_model] def art11p1CampusMechanism : LegalModel (PreventionMechanismFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 11, "1"⟩,
        "教育行政部门、学校应当会同有关部门建立防范有组织犯罪侵害校园工作机制，加强反有组织犯罪宣传教育，增强学生防范有组织犯罪的意识，教育引导学生自觉抵制有组织犯罪，防范有组织犯罪的侵害。"⟩
     methods := [.literal]
     conclusion := "教育行政部门与学校须会同有关部门建立校园防范工作机制并加强学生反有组织犯罪教育。"
     scopeNote := "第11条第2款发现校园侵害发展成员的制止报告义务见既有 Prevention.lean。"
     externalFacts := ["校园防范机制与学生宣传教育落实事实。"] },
   fun f => f.campusMechanismAndEducation⟩

@[legal_model] def art12GrassrootsVetting :
    LegalModel (PreventionMechanismFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 12, "1"⟩,
        "民政部门应当会同监察机关、公安机关等有关部门，对村民委员会、居民委员会成员候选人资格进行审查，发现因实施有组织犯罪受过刑事处罚的，应当依照有关规定及时作出处理；发现有组织犯罪线索的，应当及时向公安机关报告。"⟩
     methods := [.literal]
     conclusion := "民政部门会同监察、公安等部门联审村居委会候选人：发现有组织犯罪刑事处罚前科须依法及时处理，发现线索须及时向公安机关报告。"
     scopeNote := "未核实候选人身份、联审实施或对应发现事实时返回未决。"
     externalFacts := ["村居委会候选人身份、联合审查实施、有组织犯罪前科及及时处理、线索及向公安报告事实。"] },
   fun f =>
     (inScope (FactStatus.all [f.isVillageOrNeighborhoodCandidate, f.vettedJointlyByCivilSupPolice,
        f.hasOrganizedCrimeCriminalRecord]) f.handledTimelyPerRules,
      inScope (FactStatus.all [f.isVillageOrNeighborhoodCandidate, f.vettedJointlyByCivilSupPolice,
        f.organizedCrimeClueFound]) f.clueReportedTimelyToPolice)⟩

@[legal_model] def art13IndustryMonitoring : LegalModel (PreventionMechanismFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 13, "1"⟩,
        "市场监管、金融监管、自然资源、交通运输等行业主管部门应当会同公安机关，建立健全行业有组织犯罪预防和治理长效机制，对相关行业领域内有组织犯罪情况进行监测分析，对有组织犯罪易发的行业领域加强监督管理。"⟩
     methods := [.literal]
     conclusion := "行业主管部门须会同公安机关建立行业长效预防治理机制、开展监测分析并加强易发领域监管。"
     scopeNote := "市场监管、金融监管、自然资源、交通运输为示例列举（含“等”）。"
     externalFacts := ["行业主管部门会同公安建立长效机制、监测分析及加强易发领域监管事实。"] },
   fun f => f.industryMechanismAndMonitoring⟩

@[legal_model] def art14WrittenSuggestionsFeedback : LegalModel (PreventionMechanismFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 14, "1"⟩,
        "监察机关、人民法院、人民检察院、公安机关在办理案件中发现行业主管部门有组织犯罪预防和治理工作存在问题的，可以书面向相关行业主管部门提出意见建议。相关行业主管部门应当及时处理并书面反馈。"⟩
     methods := [.literal]
     conclusion := "办案机关发现行业预防治理问题并书面提出意见建议后，相关行业主管部门必须及时处理并书面反馈。"
     scopeNote := "意见建议与反馈均须书面形式，口头反馈不满足本条要求。"
     externalFacts := ["办案发现行业预防治理问题、书面提出意见建议、主管部门及时处理并书面反馈。"] },
   fun f => inScope (f.caseHandlingOrganFoundIndustryGap.and f.writtenSuggestionIssued)
     f.regulatorHandledAndWrittenFeedback⟩

@[legal_model] def art15p1PriorityDesignation : LegalModel (PreventionMechanismFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 15, "1"⟩,
        "公安机关可以会同有关部门根据本地有组织犯罪情况，确定预防和治理的重点区域、行业领域或者场所。"⟩
     methods := [.literal]
     conclusion := "公安机关可以会同有关部门结合本地情况确定重点区域、行业领域或场所。"
     scopeNote := "确定后的管理单位义务见第15条第2款（Prevention.lean）。"
     externalFacts := ["公安机关会同有关部门依本地情况确定重点管理对象事实。"] },
   fun f => f.policeJointlyDesignatedPriority⟩

theorem art11p1_campus_mechanism_iff (f : PreventionMechanismFact) :
    art11p1CampusMechanism.expected f = f.campusMechanismAndEducation := rfl

theorem art12_grassroots_vetting_iff (f : PreventionMechanismFact) :
    (art12GrassrootsVetting.expected f).1 = .established ↔
      f.isVillageOrNeighborhoodCandidate = .established ∧
      f.vettedJointlyByCivilSupPolice = .established ∧
      f.hasOrganizedCrimeCriminalRecord = .established ∧
      f.handledTimelyPerRules = .established := by
  simp only [art12GrassrootsVetting, inScope]
  cases f.isVillageOrNeighborhoodCandidate <;> cases f.vettedJointlyByCivilSupPolice <;>
    cases f.hasOrganizedCrimeCriminalRecord <;> simp [FactStatus.all, FactStatus.and]

theorem art13_industry_monitoring_iff (f : PreventionMechanismFact) :
    art13IndustryMonitoring.expected f = f.industryMechanismAndMonitoring := rfl

theorem art14_written_suggestions_iff (f : PreventionMechanismFact) :
    art14WrittenSuggestionsFeedback.expected f = .established ↔
      f.caseHandlingOrganFoundIndustryGap = .established ∧
      f.writtenSuggestionIssued = .established ∧
      f.regulatorHandledAndWrittenFeedback = .established := by
  simp only [art14WrittenSuggestionsFeedback, inScope]
  cases f.caseHandlingOrganFoundIndustryGap <;> cases f.writtenSuggestionIssued <;> simp [FactStatus.and]

theorem art15p1_priority_designation_iff (f : PreventionMechanismFact) :
    art15p1PriorityDesignation.expected f = f.policeJointlyDesignatedPriority := rfl

/-- 第16条第2款：主管部门对网络宣扬诱导有组织犯罪内容的五类处置指令。 -/
@[legal_model, legal_action] inductive OnlineDisposalOrder where
  | stopTransmission
  | eliminateContent
  | delistApp
  | shutWebsite
  | stopService
  deriving DecidableEq

@[legal_model] def onlineDisposalOrders : LegalModel (List OnlineDisposalOrder) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 16, "2"⟩,
        "网信、电信、公安等主管部门对含有宣扬、诱导有组织犯罪内容的信息，应当按照职责分工，及时责令有关单位停止传输、采取消除等处置措施，或者下架相关应用、关闭相关网站、关停相关服务。有关单位应当立即执行，并保存相关记录，协助调查。对互联网上来源于境外的上述信息，电信主管部门应当采取技术措施，及时阻断传播。"⟩
     methods := [.literal]
     conclusion := "第16条第2款列明停止传输、消除、下架应用、关闭网站、关停服务五类责令处置措施，并单设电信主管部门对境外来源信息的技术阻断义务。"
     scopeNote := "拒不执行处置命令或拒不提供技术支持的法律责任见第72条。" },
   [.stopTransmission, .eliminateContent, .delistApp, .shutWebsite, .stopService]⟩

@[legal_model] def onlineDisposalOrdersMapping :
    LegalModel.EnumerationMapping onlineDisposalOrders :=
  { entries := [
      ("停止传输", [.stopTransmission]),
      ("消除", [.eliminateContent]),
      ("下架相关应用", [.delistApp]),
      ("关闭相关网站", [.shutWebsite]),
      ("关停相关服务", [.stopService])] }

@[legal_model] def onlineDisposalOrderConcepts : LegalModel (OnlineDisposalOrder → List Action) :=
  ⟨{ source := onlineDisposalOrders.reading.source
     methods := [.literal]
     conclusion := "五类网络处置命令均属限制传播或采取处置措施行为。"
     scopeNote := "具体职责分工依网信、电信、公安三部门法定职权核定。" },
   fun
   | .stopTransmission => [.constrain]
   | .eliminateContent => [.takeMeasure]
   | .delistApp => [.constrain]
   | .shutWebsite => [.constrain]
   | .stopService => [.constrain]⟩

@[legal_model] structure OnlineContentGovernanceFact where
  isTelecomOrIsp : FactStatus
  proactiveMeasuresTaken : FactStatus
  prohibitedContentFound : FactStatus
  stoppedEliminatedSavedReported : FactStatus
  techSupportToPolice : FactStatus
  order : OnlineDisposalOrder
  authorityOrderedDisposal : FactStatus
  unitExecutedSavedAssisted : FactStatus
  fromOverseasInternet : FactStatus
  telecomBlockedPromptly : FactStatus

@[legal_model] def onlineOrganizedCrimeGovernance :
    LegalModel (OnlineContentGovernanceFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 16, "1"⟩,
        "电信业务经营者、互联网服务提供者应当依法履行网络信息安全管理义务，采取安全技术防范措施，防止含有宣扬、诱导有组织犯罪内容的信息传播；发现含有宣扬、诱导有组织犯罪内容的信息的，应当立即停止传输，采取消除等处置措施，保存相关记录，并向公安机关或者有关部门报告，依法为公安机关侦查有组织犯罪提供技术支持和协助。"⟩
     methods := [.literal]
     supporting := [⟨onlineDisposalOrders.reading.source, .relatedProvision,
        "第16条第2款主管部门责令处置、单位立即执行与境外来源信息阻断。"⟩]
     conclusion := "依次核对：电信/互联网服务者主动防范与发现后处置报告协助义务、对主管部门五类责令措施的立即执行留存协助、电信主管部门对境外来源信息及时技术阻断。"
     scopeNote := "非境外来源信息不触发第三项电信主管部门境外阻断义务。"
     externalFacts := ["电信/ISP身份、主动防范、发现违法内容、立即处置留存报告与技术协助、责令措施落实、信息源自境外及电信阻断事实。"] },
   fun f =>
     let providerDuty := inScope f.isTelecomOrIsp
       (FactStatus.all [f.proactiveMeasuresTaken, f.techSupportToPolice,
         inScope f.prohibitedContentFound f.stoppedEliminatedSavedReported])
     let orderExec := inScope (FactStatus.all [.ofBool (decide (f.order ∈ onlineDisposalOrders.expected)),
       f.authorityOrderedDisposal]) f.unitExecutedSavedAssisted
     let overseasBlock := inScope (f.prohibitedContentFound.and f.fromOverseasInternet) f.telecomBlockedPromptly
     (providerDuty, orderExec, overseasBlock)⟩

theorem art16_online_governance_iff (f : OnlineContentGovernanceFact) :
    ((onlineOrganizedCrimeGovernance.expected f).2.1 = .established ↔
      f.authorityOrderedDisposal = .established ∧ f.unitExecutedSavedAssisted = .established) ∧
    ((onlineOrganizedCrimeGovernance.expected f).2.2 = .established ↔
      f.prohibitedContentFound = .established ∧ f.fromOverseasInternet = .established ∧
      f.telecomBlockedPromptly = .established) := by
  have hmem : FactStatus.ofBool (decide (f.order ∈ onlineDisposalOrders.expected)) = .established := by
    cases f.order <;> decide
  refine ⟨?_, ?_⟩
  · simp only [onlineOrganizedCrimeGovernance, hmem, FactStatus.all, FactStatus.established_and,
      FactStatus.and_established, inScope]
    cases f.authorityOrderedDisposal <;> simp
  · simp only [onlineOrganizedCrimeGovernance, inScope]
    cases f.prohibitedContentFound <;> cases f.fromOverseasInternet <;> simp [FactStatus.and]

@[legal_model] def amlSuspiciousTransactionReport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 17, "1"⟩,
        "国务院反洗钱行政主管部门、国务院其他有关部门、机构应当督促金融机构和特定非金融机构履行反洗钱义务。发现与有组织犯罪有关的可疑交易活动的，有关主管部门可以依法进行调查，经调查不能排除洗钱嫌疑的，应当及时向公安机关报案。"⟩
     methods := [.literal]
     conclusion := "发现与有组织犯罪有关的可疑交易活动并经依法调查不能排除洗钱嫌疑的，有关主管部门应当及时向公安机关报案。"
     scopeNote := "经调查已排除洗钱嫌疑时不触发强制报案义务。"
     externalFacts := ["发现与有组织犯罪有关可疑交易、经依法调查不能排除洗钱嫌疑、及时向公安机关报案。"] },
   fun suspiciousFound cannotExcludeLaundering reportedTimelyToPolice =>
     inScope (suspiciousFound.and cannotExcludeLaundering) reportedTimelyToPolice⟩

@[legal_model] def correctionsAndResettlement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 18, "1"⟩,
        "监狱、看守所、社区矫正机构对有组织犯罪的罪犯，应当采取有针对性的监管、教育、矫正措施。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 18, "2"⟩,
        "有组织犯罪的罪犯刑满释放后，司法行政机关应当会同有关部门落实安置帮教等必要措施，促进其顺利融入社会。"⟩,
        .relatedProvision, "第18条第2款规定刑满释放后的安置帮教措施。"⟩]
     conclusion := "第一项核对服刑矫正期间的针对性监管教育矫正；第二项核对刑满释放后司法行政机关会同有关部门落实安置帮教。"
     scopeNote := "适用于全部有组织犯罪罪犯。"
     externalFacts := ["有组织犯罪罪犯身份、针对性监管教育矫正落实、刑满释放事实、安置帮教落实。"] },
   fun isOrganizedCrimeConvict targetedMeasuresTaken releasedAfterTerm resettlementDone =>
     (inScope isOrganizedCrimeConvict targetedMeasuresTaken,
      inScope (isOrganizedCrimeConvict.and releasedAfterTerm) resettlementDone)⟩

@[legal_model, legal_non_action] inductive Art20ScrutinySubject where
  | mafiaOrganizerOrLeader
  | evilForceRingleader
  deriving DecidableEq

@[legal_model] def art20ScrutinySubjects : LegalModel (List Art20ScrutinySubject) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 20, "1"⟩,
        "曾被判处刑罚的黑社会性质组织的组织者、领导者或者恶势力组织的首要分子开办企业或者在企业中担任高级管理人员的，相关行业主管部门应当依法审查，对其经营活动加强监督管理。"⟩
     methods := [.literal]
     conclusion := "第20条将曾被判处刑罚的黑社会性质组织组织者/领导者与恶势力组织首要分子并列纳入企业开办及高管任职审查监管范围。"
     scopeNote := "对比第19条（仅限黑社会性质组织组织者、领导者）：第20条涵盖恶势力组织首要分子。" },
   [.mafiaOrganizerOrLeader, .evilForceRingleader]⟩

@[legal_model] def art20ScrutinySubjectsMapping :
    LegalModel.EnumerationMapping art20ScrutinySubjects :=
  { entries := [
      ("黑社会性质组织的组织者、领导者", [.mafiaOrganizerOrLeader]),
      ("恶势力组织的首要分子", [.evilForceRingleader])] }

@[legal_model] def enterpriseScrutinyDuty :
    LegalModel (Art20ScrutinySubject → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art20ScrutinySubjects.reading.source
     methods := [.literal]
     conclusion := "属于两类曾被判处刑罚的组织核心人员且开办企业或担任企业高级管理人员的，相关行业主管部门应当依法审查并加强经营活动监管。"
     scopeNote := "本条为依法审查与加强监管义务，并非绝对禁止开办企业。"
     externalFacts := ["主体类别、曾被判处刑罚、开办企业或任企业高管、行业主管部门依法审查、加强经营监管。"] },
   fun subj previouslySentenced foundsOrSeniorExec reviewedLawfully supervisionStrengthened =>
     inScope (FactStatus.all [.ofBool (decide (subj ∈ art20ScrutinySubjects.expected)),
       previouslySentenced, foundsOrSeniorExec])
       (reviewedLawfully.and supervisionStrengthened)⟩

@[legal_model, legal_action] inductive BorderControlMeasure where
  | denyEntry
  | refuseEntryDocument
  | cancelEntryDocument
  deriving DecidableEq

@[legal_model] def borderControlMeasures : LegalModel (List BorderControlMeasure) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 21, "2"⟩,
        "出入境证件签发机关、移民管理机构对境外的黑社会组织的人员，有权决定不准其入境、不予签发入境证件或者宣布其入境证件作废。"⟩
     methods := [.literal]
     conclusion := "出入境证件签发机关与移民管理机构对境外黑社会组织人员可行使不准入境、不予签发入境证件、宣布入境证件作废三项决定权。"
     scopeNote := "配合第1款边防海警严密防范与第3款发现入境及时通知公安并依法扣留处理。" },
   [.denyEntry, .refuseEntryDocument, .cancelEntryDocument]⟩

@[legal_model] def borderControlMeasuresMapping :
    LegalModel.EnumerationMapping borderControlMeasures :=
  { entries := [
      ("不准其入境", [.denyEntry]),
      ("不予签发入境证件", [.refuseEntryDocument]),
      ("宣布其入境证件作废", [.cancelEntryDocument])] }

@[legal_model] def borderControlMeasureConcepts : LegalModel (BorderControlMeasure → List Action) :=
  ⟨{ source := borderControlMeasures.reading.source
     methods := [.literal]
     conclusion := "三项出入境决定分别对应限制入境与撤销证件等决定行为。"
     scopeNote := "仅作抽象动作映射，行使主体限于出入境证件签发机关与移民管理机构。" },
   fun
   | .denyEntry => [.decide, .constrain]
   | .refuseEntryDocument => [.decide, .constrain]
   | .cancelEntryDocument => [.decide, .revoke]⟩

@[legal_model] def overseasTriadBorderControl :
    LegalModel (FactStatus → BorderControlMeasure → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := borderControlMeasures.reading.source
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 21, "1"⟩,
         "移民管理、海关、海警等部门应当会同公安机关严密防范境外的黑社会组织入境渗透、发展、实施违法犯罪活动。"⟩,
         .relatedProvision, "第21条第1款移民海关海警会同公安严密防范职责。"⟩,
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 21, "3"⟩,
         "移民管理、海关、海警等部门发现境外的黑社会组织的人员入境的，应当及时通知公安机关。发现相关人员涉嫌违反我国法律或者发现涉嫌有组织犯罪物品的，应当依法扣留并及时处理。"⟩,
         .relatedProvision, "第21条第3款发现入境及时通知公安及涉嫌违法/犯罪物品依法扣留处理。"⟩]
     conclusion := "依次核对：对境外黑社会组织人员采取三类出入境决定之权限、发现其入境后及时通知公安机关、发现涉嫌违反我国法律或涉有组织犯罪物品时依法扣留并及时处理。"
     scopeNote := "未核实境外黑社会组织人员身份时返回未决。"
     externalFacts := ["境外黑社会组织人员身份、拟采取决定类别、发现入境、已及时通知公安、涉嫌违法或发现涉罪物品、已依法扣留并及时处理。"] },
   fun isOverseasTriadMember measure discoveredEntry notifiedPolice suspectedViolationOrItem detainedAndHandled =>
     (inScope isOverseasTriadMember (.ofBool (decide (measure ∈ borderControlMeasures.expected))),
      inScope (isOverseasTriadMember.and discoveredEntry) notifiedPolice,
      inScope (isOverseasTriadMember.and suspectedViolationOrItem) detainedAndHandled)⟩

theorem art17_aml_report_iff (a b c : FactStatus) :
    amlSuspiciousTransactionReport.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [amlSuspiciousTransactionReport, inScope]
  cases a <;> cases b <;> simp [FactStatus.and]

theorem art18_corrections_resettlement_iff (a b c d : FactStatus) :
    (correctionsAndResettlement.expected a b c d).2 = .established ↔
      a = .established ∧ c = .established ∧ d = .established := by
  simp only [correctionsAndResettlement, inScope]
  cases a <;> cases c <;> simp [FactStatus.and]

theorem art20_enterprise_scrutiny_iff (s : Art20ScrutinySubject) (a b c d : FactStatus) :
    enterpriseScrutinyDuty.expected s a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  have hs : FactStatus.ofBool (decide (s ∈ art20ScrutinySubjects.expected)) = .established := by
    cases s <;> decide
  simp only [enterpriseScrutinyDuty, hs, FactStatus.all, FactStatus.established_and,
    FactStatus.and_established, inScope]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art21_border_control_iff (m : BorderControlMeasure) (a b c d : FactStatus) :
    (overseasTriadBorderControl.expected a m b c d d).1 = .established ↔ a = .established := by
  have hm : FactStatus.ofBool (decide (m ∈ borderControlMeasures.expected)) = .established := by
    cases m <;> decide
  simp only [overseasTriadBorderControl, hm, inScope]
  cases a <;> simp

-- 回归检验：核对第1–18、20–21条全部20个主法源定位无错位
example :
    [art1Purpose.reading.source, overseasTriadApplies.reading.source,
     art3PreventionSystem.reading.source, art4WorkPrinciples.reading.source,
     art5LegalityAndRights.reading.source, art6OrganCooperation.reading.source,
     art7AssistanceAndProtection.reading.source, art8ReportingReward.reading.source,
     art9GovAssessmentAndGrassroots.reading.source, art10ThreeTierPublicity.reading.source,
     art11p1CampusMechanism.reading.source, art12GrassrootsVetting.reading.source,
     art13IndustryMonitoring.reading.source, art14WrittenSuggestionsFeedback.reading.source,
     art15p1PriorityDesignation.reading.source, onlineOrganizedCrimeGovernance.reading.source,
     amlSuspiciousTransactionReport.reading.source, correctionsAndResettlement.reading.source,
     art20ScrutinySubjects.reading.source, borderControlMeasures.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(1, "1"), (2, "3"), (3, "1"), (4, "1"), (5, "1"), (6, "1"), (7, "1"), (8, "2"),
     (9, "1"), (10, "1"), (11, "1"), (12, "1"), (13, "1"), (14, "1"), (15, "1"),
     (16, "1"), (17, "1"), (18, "1"), (20, "1"), (21, "2")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art2p3_overseas_triad_negated_iff (o : OverseasTriadJurisdictionFact) :
    (overseasTriadApplies.expected o = .negated ↔
      o.isOverseasTriad = .established ∧
      o.recruitsMembersInPrc = .negated ∧
      o.commitsCrimeInPrc = .negated ∧
      o.commitsCrimeAbroadAgainstPrcState = .negated ∧
      o.commitsCrimeAbroadAgainstPrcCitizen = .negated) ∧
    (o.isOverseasTriad ≠ .established → overseasTriadApplies.expected o = .undetermined) := by
  constructor
  · cases h : o.isOverseasTriad <;>
      simp [overseasTriadApplies, inScope, h, FactStatus.or_eq_negated_iff]
  · intro hne
    cases h : o.isOverseasTriad
    · exact absurd h hne
    · simp [overseasTriadApplies, inScope, h]
    · simp [overseasTriadApplies, inScope, h]

theorem art5_legality_rights_negated_iff (g : GeneralGovernanceFact) :
    art5LegalityAndRights.expected g = .negated ↔
      g.conductedLawfully = .negated ∨
      g.respectHumanRights = .negated ∨
      g.protectLawfulRights = .negated := by
  simp [art5LegalityAndRights, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art6_organ_cooperation_negated_iff (f : MultiOrganAndSocialDutyFact) :
    art6OrganCooperation.expected f = .negated ↔
      f.organsCooperateAndCheck = .negated ∨ f.grassrootsMobilized = .negated := by
  simp [art6OrganCooperation, FactStatus.and_eq_negated_iff]

theorem art7_assistance_protection_negated_iff (f : MultiOrganAndSocialDutyFact) :
    art7AssistanceAndProtection.expected f = .negated ↔
      f.assistsAndCooperates = .negated ∨ f.assistedProtected = .negated := by
  simp [art7AssistanceAndProtection, FactStatus.and_eq_negated_iff]

theorem art8_reporting_reward_negated_iff (f : MultiOrganAndSocialDutyFact) :
    (art8ReportingReward.expected f = .negated ↔
      f.reportedOrOutstandingContribution = .established ∧ f.commendedAndRewarded = .negated) ∧
    (f.reportedOrOutstandingContribution ≠ .established →
      art8ReportingReward.expected f = .undetermined) := by
  constructor
  · cases h : f.reportedOrOutstandingContribution <;> simp [art8ReportingReward, inScope, h]
  · intro hne
    cases h : f.reportedOrOutstandingContribution
    · exact absurd h hne
    · simp [art8ReportingReward, inScope, h]
    · simp [art8ReportingReward, inScope, h]

theorem art9_gov_assessment_negated_iff (f : MultiOrganAndSocialDutyFact) :
    art9GovAssessmentAndGrassroots.expected f = .negated ↔
      f.govOrganizedAndAssessed = .negated ∨ f.committeeAssisted = .negated := by
  simp [art9GovAssessmentAndGrassroots, FactStatus.and_eq_negated_iff]

theorem art10_publicity_negated_iff (f : MultiOrganAndSocialDutyFact) :
    art10ThreeTierPublicity.expected f = .negated ↔
      f.deptPublicityDone = .negated ∨
      f.judicialCasePublicityDone = .negated ∨
      f.mediaTargetedPublicityDone = .negated := by
  simp [art10ThreeTierPublicity, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art12_grassroots_vetting_tristate_iff (f : PreventionMechanismFact) :
    ((art12GrassrootsVetting.expected f).1 = .negated ↔
      f.isVillageOrNeighborhoodCandidate = .established ∧
      f.vettedJointlyByCivilSupPolice = .established ∧
      f.hasOrganizedCrimeCriminalRecord = .established ∧
      f.handledTimelyPerRules = .negated) ∧
    ((art12GrassrootsVetting.expected f).2 = .established ↔
      f.isVillageOrNeighborhoodCandidate = .established ∧
      f.vettedJointlyByCivilSupPolice = .established ∧
      f.organizedCrimeClueFound = .established ∧
      f.clueReportedTimelyToPolice = .established) ∧
    ((art12GrassrootsVetting.expected f).2 = .negated ↔
      f.isVillageOrNeighborhoodCandidate = .established ∧
      f.vettedJointlyByCivilSupPolice = .established ∧
      f.organizedCrimeClueFound = .established ∧
      f.clueReportedTimelyToPolice = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h1 : f.isVillageOrNeighborhoodCandidate <;>
    cases h2 : f.vettedJointlyByCivilSupPolice <;>
    cases h3 : f.hasOrganizedCrimeCriminalRecord <;>
      simp [art12GrassrootsVetting, inScope, h1, h2, h3, FactStatus.all, FactStatus.and]
  · cases h1 : f.isVillageOrNeighborhoodCandidate <;>
    cases h2 : f.vettedJointlyByCivilSupPolice <;>
    cases h3 : f.organizedCrimeClueFound <;>
      simp [art12GrassrootsVetting, inScope, h1, h2, h3, FactStatus.all, FactStatus.and]
  · cases h1 : f.isVillageOrNeighborhoodCandidate <;>
    cases h2 : f.vettedJointlyByCivilSupPolice <;>
    cases h3 : f.organizedCrimeClueFound <;>
      simp [art12GrassrootsVetting, inScope, h1, h2, h3, FactStatus.all, FactStatus.and]

theorem art14_written_suggestions_negated_iff (f : PreventionMechanismFact) :
    (art14WrittenSuggestionsFeedback.expected f = .negated ↔
      f.caseHandlingOrganFoundIndustryGap = .established ∧
      f.writtenSuggestionIssued = .established ∧
      f.regulatorHandledAndWrittenFeedback = .negated) ∧
    (f.caseHandlingOrganFoundIndustryGap ≠ .established ∨
     f.writtenSuggestionIssued ≠ .established →
      art14WrittenSuggestionsFeedback.expected f = .undetermined) := by
  constructor
  · cases h1 : f.caseHandlingOrganFoundIndustryGap <;>
    cases h2 : f.writtenSuggestionIssued <;>
      simp [art14WrittenSuggestionsFeedback, inScope, h1, h2, FactStatus.and]
  · intro hne
    cases h1 : f.caseHandlingOrganFoundIndustryGap <;>
    cases h2 : f.writtenSuggestionIssued <;>
      simp [art14WrittenSuggestionsFeedback, inScope, h1, h2, FactStatus.and] at hne ⊢

theorem art16_online_governance_tristate_iff (f : OnlineContentGovernanceFact) :
    ((onlineOrganizedCrimeGovernance.expected f).1 = .established ↔
      f.isTelecomOrIsp = .established ∧ f.proactiveMeasuresTaken = .established ∧
      f.techSupportToPolice = .established ∧ f.prohibitedContentFound = .established ∧
      f.stoppedEliminatedSavedReported = .established) ∧
    ((onlineOrganizedCrimeGovernance.expected f).1 = .negated ↔
      f.isTelecomOrIsp = .established ∧
      (f.proactiveMeasuresTaken = .negated ∨ f.techSupportToPolice = .negated ∨
       (f.prohibitedContentFound = .established ∧ f.stoppedEliminatedSavedReported = .negated))) ∧
    ((onlineOrganizedCrimeGovernance.expected f).2.1 = .negated ↔
      f.authorityOrderedDisposal = .established ∧ f.unitExecutedSavedAssisted = .negated) ∧
    ((onlineOrganizedCrimeGovernance.expected f).2.2 = .negated ↔
      f.prohibitedContentFound = .established ∧ f.fromOverseasInternet = .established ∧
      f.telecomBlockedPromptly = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hi : f.isTelecomOrIsp <;> cases hp : f.prohibitedContentFound <;>
      simp [onlineOrganizedCrimeGovernance, inScope, hi, hp, FactStatus.all,
        FactStatus.and_eq_established_iff]
  · cases hi : f.isTelecomOrIsp <;> cases hp : f.prohibitedContentFound <;>
      simp [onlineOrganizedCrimeGovernance, inScope, hi, hp, FactStatus.all,
        FactStatus.and_eq_negated_iff]
  · have ho : FactStatus.ofBool (decide (f.order ∈ onlineDisposalOrders.expected)) = .established := by
      cases f.order <;> decide
    cases ha : f.authorityOrderedDisposal <;>
      simp [onlineOrganizedCrimeGovernance, inScope, ho, ha, FactStatus.all, FactStatus.and]
  · cases h1 : f.prohibitedContentFound <;> cases h2 : f.fromOverseasInternet <;>
      simp [onlineOrganizedCrimeGovernance, inScope, h1, h2, FactStatus.and]

theorem art17_aml_report_negated_iff (a b c : FactStatus) :
    (amlSuspiciousTransactionReport.expected a b c = .negated ↔
      a = .established ∧ b = .established ∧ c = .negated) ∧
    (a ≠ .established ∨ b ≠ .established →
      amlSuspiciousTransactionReport.expected a b c = .undetermined) := by
  constructor
  · cases a <;> cases b <;> simp [amlSuspiciousTransactionReport, inScope, FactStatus.and]
  · intro hne
    cases a <;> cases b <;> simp [amlSuspiciousTransactionReport, inScope, FactStatus.and] at hne ⊢

theorem art18_corrections_resettlement_tristate_iff (a b c d : FactStatus) :
    ((correctionsAndResettlement.expected a b c d).1 = .established ↔
      a = .established ∧ b = .established) ∧
    ((correctionsAndResettlement.expected a b c d).1 = .negated ↔
      a = .established ∧ b = .negated) ∧
    ((correctionsAndResettlement.expected a b c d).2 = .negated ↔
      a = .established ∧ c = .established ∧ d = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> simp [correctionsAndResettlement, inScope]
  · cases a <;> simp [correctionsAndResettlement, inScope]
  · cases a <;> cases c <;> simp [correctionsAndResettlement, inScope, FactStatus.and]

theorem art20_enterprise_scrutiny_negated_iff (s : Art20ScrutinySubject) (a b c d : FactStatus) :
    (enterpriseScrutinyDuty.expected s a b c d = .negated ↔
      a = .established ∧ b = .established ∧ (c = .negated ∨ d = .negated)) ∧
    (a ≠ .established ∨ b ≠ .established →
      enterpriseScrutinyDuty.expected s a b c d = .undetermined) := by
  have hs : FactStatus.ofBool (decide (s ∈ art20ScrutinySubjects.expected)) = .established := by
    cases s <;> decide
  constructor
  · have hIn : ∀ d r : FactStatus, inScope d r = .negated ↔ d = .established ∧ r = .negated := by
      intro d r; cases d <;> simp [inScope]
    simp [enterpriseScrutinyDuty, hIn, hs, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc]
  · intro hne
    cases a <;> cases b <;>
      simp [enterpriseScrutinyDuty, inScope, hs, FactStatus.all, FactStatus.and] at hne ⊢

theorem art21_border_control_tristate_iff (a : FactStatus) (m : BorderControlMeasure)
    (disc notif susp det : FactStatus) :
    (a ≠ .established →
      overseasTriadBorderControl.expected a m disc notif susp det =
        (.undetermined, .undetermined, .undetermined)) ∧
    ((overseasTriadBorderControl.expected a m disc notif susp det).1 ≠ .negated) ∧
    ((overseasTriadBorderControl.expected a m disc notif susp det).2.1 = .established ↔
      a = .established ∧ disc = .established ∧ notif = .established) ∧
    ((overseasTriadBorderControl.expected a m disc notif susp det).2.1 = .negated ↔
      a = .established ∧ disc = .established ∧ notif = .negated) ∧
    ((overseasTriadBorderControl.expected a m disc notif susp det).2.2 = .established ↔
      a = .established ∧ susp = .established ∧ det = .established) ∧
    ((overseasTriadBorderControl.expected a m disc notif susp det).2.2 = .negated ↔
      a = .established ∧ susp = .established ∧ det = .negated) := by
  have hm : FactStatus.ofBool (decide (m ∈ borderControlMeasures.expected)) = .established := by
    cases m <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases a
    · exact absurd rfl hne
    · cases disc <;> cases susp <;> simp [overseasTriadBorderControl, inScope, FactStatus.and]
    · cases disc <;> cases susp <;> simp [overseasTriadBorderControl, inScope, FactStatus.and]
  · cases a <;> simp [overseasTriadBorderControl, inScope, hm]
  · cases a <;> cases disc <;> simp [overseasTriadBorderControl, inScope, FactStatus.and]
  · cases a <;> cases disc <;> simp [overseasTriadBorderControl, inScope, FactStatus.and]
  · cases a <;> cases susp <;> simp [overseasTriadBorderControl, inScope, FactStatus.and]
  · cases a <;> cases susp <;> simp [overseasTriadBorderControl, inScope, FactStatus.and]

end CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeGovernanceAndPrevention
