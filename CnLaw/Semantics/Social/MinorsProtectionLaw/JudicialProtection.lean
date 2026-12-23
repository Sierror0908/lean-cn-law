import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国未成年人保护法》第七章 司法保护（第 100–116 条）

本模块形式化《中华人民共和国未成年人保护法》（2024-04-26 第二次修正版）第七章司法保护全部
17 个条文（第 100–116 条），涵盖：
- 公安、检察、法院、司法行政四机关总体司法保护职责（第 100 条）、专门机构/人员、专门培训、应当有女性工作人员及适配考核（第 101 条）；
- 适龄可理解沟通与听取意见（第 102 条）、涉案未成年人身份信息绝对不披露与查找失踪拐卖例外（第 103 条）；
- 法律援助与司法救助及熟悉未成年人身心特点的律师指派与培训（第 104 条）；
- 检察监督（第 105 条）、督促支持起诉与公益诉讼权（第 106 条）；
- 继承权与受遗赠权保护及离婚抚养满 8 周岁真实意愿尊重边界（第 107 条）；
- 人身安全保护令、撤销监护资格及撤销后继续负担抚养费义务（第 108 条）、涉未成年人家事案件社会调查（第 109 条）；
- 讯问/询问合适成年人到场及被害人证人一般不出庭与隐私心理保护（第 110 条）；
- 性侵害/暴力伤害未成年被害人及家庭多部门综合保护（第 111 条）、同步录音录像一次询问及女性被害人/证人须由女性工作人员询问（第 112 条）；
- 教育感化挽救方针与依法处罚后升学就业反歧视（第 113 条）；
- 司法保护建议及被建议单位“一个月内”书面回复的精确公历月期限计算（第 114 条，基于 `CnLaw.Kernel.TimePeriod`）；
- 司法机关涉未成年人法治宣传教育（第 115 条）与社会组织/社工参与司法保护六类工作（第 116 条）。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.JudicialProtection

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 第 100–104 条：四机关专门机构女性人员配置、身份保密与法律援助 -/

/-- 第 100 条：公安机关、人民检察院、人民法院和司法行政部门依法履职保障未成年人合法权益。 -/
@[legal_model] def judicialFourOrganDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 100) "1"
       "公安机关、人民检察院、人民法院和司法行政部门应当依法履行职责，保障未成年人合法权益。"
     methods := [.literal]
     conclusion := "公安、检察院、法院、司法行政四类机关均为本章司法保护的核心法定主体。"
     scopeNote := "各机关具体程序规则分见第 101 至 115 条。"
     externalFacts := ["是否属于四机关之一及依法履职保障权益事实。"] },
   fun isFourJudicialOrgan fulfillsProtectionDuty =>
     checked isFourJudicialOrgan fulfillsProtectionDuty⟩

theorem art100_four_organ_duty_iff (o f : FactStatus) :
    (judicialFourOrganDuty.expected o f = .established ↔
      o = .established ∧ f = .established) ∧
    (judicialFourOrganDuty.expected o f = .negated ↔
      o = .established ∧ f = .negated) := by
  cases o <;> cases f <;> decide

/-- 第 101 条专门机构人员与考核配置输入。 -/
@[legal_model] structure SpecializedJudicialUnitInput where
  isFourJudicialOrgan : FactStatus
  designatedSpecializedUnitOrStaff : FactStatus
  trainedAndFamiliarWithMinors : FactStatus
  includesFemaleStaff : FactStatus
  adaptedEvaluationStandard : FactStatus

/-- 第 101 条：四机关须设专门机构或专人、经专门培训熟悉身心特点、配备女性工作人员并实行适配评价考核标准。 -/
@[legal_model] def specializedOrganTrainingAndFemaleStaff :
    LegalModel (SpecializedJudicialUnitInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 101) "1"
       "公安机关、人民检察院、人民法院和司法行政部门应当确定专门机构或者指定专门人员，负责办理涉及未成年人案件。办理涉及未成年人案件的人员应当经过专门培训，熟悉未成年人身心特点。专门机构或者专门人员中，应当有女性工作人员。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 101) "2"
         "公安机关、人民检察院、人民法院和司法行政部门应当对上述机构和人员实行与未成年人保护工作相适应的评价考核标准。",
        .relatedProvision, "第 2 款要求实行与未成年人保护工作相适应的评价考核标准。"⟩]
     methods := [.literal]
     conclusion := "四项配置要件缺一不可，其中“应当有女性工作人员”为强制性人员结构要求。"
     scopeNote := "办理性侵害或暴力伤害案件询问女性未成年被害人/证人时的性别要求另见第 112 条。"
     externalFacts := ["四机关身份、专门机构/人员设置、培训背景、女性人员配置及考核标准。"] },
   fun x =>
     checked x.isFourJudicialOrgan
       (x.designatedSpecializedUnitOrStaff.and
         (x.trainedAndFamiliarWithMinors.and
           (x.includesFemaleStaff.and x.adaptedEvaluationStandard)))⟩

theorem art101_specialized_unit_female_requirement_iff (x : SpecializedJudicialUnitInput)
    (ho : x.isFourJudicialOrgan = .established) :
    (specializedOrganTrainingAndFemaleStaff.expected x = .established ↔
      x.designatedSpecializedUnitOrStaff = .established ∧
      x.trainedAndFamiliarWithMinors = .established ∧
      x.includesFemaleStaff = .established ∧
      x.adaptedEvaluationStandard = .established) ∧
    (specializedOrganTrainingAndFemaleStaff.expected x = .negated ↔
      x.designatedSpecializedUnitOrStaff = .negated ∨
      x.trainedAndFamiliarWithMinors = .negated ∨
      x.includesFemaleStaff = .negated ∨
      x.adaptedEvaluationStandard = .negated) := by
  simp [specializedOrganTrainingAndFemaleStaff, ho, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 102 条：办案考虑未成年人身心特点与成长需要、使用可理解语言表达方式并听取意见。 -/
@[legal_model] def childFriendlyCommunicationAndHearing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 102) "1"
       "公安机关、人民检察院、人民法院和司法行政部门办理涉及未成年人案件，应当考虑未成年人身心特点和健康成长的需要，使用未成年人能够理解的语言和表达方式，听取未成年人的意见。"
     methods := [.literal]
     conclusion := "办案须同时兼顾身心特点、使用未成年人可理解语言并听取其意见。"
     scopeNote := "适用于四机关办理的一切涉未成年人案件。"
     externalFacts := ["涉未成年人案件办理场景及三项程序履职事实。"] },
   fun handlingMinorCase considersTraits usesComprehensibleLanguage hearsOpinion =>
     checked handlingMinorCase
       (considersTraits.and (usesComprehensibleLanguage.and hearsOpinion))⟩

theorem art102_child_friendly_hearing_iff (h c u o : FactStatus) :
    (childFriendlyCommunicationAndHearing.expected h c u o = .established ↔
      h = .established ∧ c = .established ∧ u = .established ∧ o = .established) ∧
    (childFriendlyCommunicationAndHearing.expected h c u o = .negated ↔
      h = .established ∧ (c = .negated ∨ u = .negated ∨ o = .negated)) := by
  cases h <;> cases c <;> cases u <;> cases o <;> decide

/-- 第 103 条：涉案未成年人姓名、影像、住所、就读学校及其他可识别身份信息禁止披露（查找失踪、被拐卖未成年人等情形除外）。 -/
@[legal_model] def caseIdentityNonDisclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 103) "1"
       "公安机关、人民检察院、人民法院、司法行政部门以及其他组织和个人不得披露有关案件中未成年人的姓名、影像、住所、就读学校以及其他可能识别出其身份的信息，但查找失踪、被拐卖未成年人等情形除外。"
     methods := [.literal]
     conclusion := "不论司法机关还是其他组织个人，凡披露涉案未成年人任何可识别身份信息且不属查找失踪、被拐卖未成年人等法定例外情形，即构成违反。"
     scopeNote := "不仅禁止直接公开姓名，亦禁止通过影像、住所、就读学校等间接识别其身份。"
     externalFacts := ["是否涉及案件中未成年人、是否披露可识别身份信息及是否属查找失踪拐卖等例外。"] },
   fun involvesCaseMinor disclosedIdentifyingInfo missingOrTraffickedException =>
     checked involvesCaseMinor
       (disclosedIdentifyingInfo.and missingOrTraffickedException.not)⟩

theorem art103_identity_nondisclosure_iff (m d e : FactStatus) :
    (caseIdentityNonDisclosure.expected m d e = .established ↔
      m = .established ∧ d = .established ∧ e = .negated) ∧
    (caseIdentityNonDisclosure.expected m d e = .negated ↔
      m = .established ∧ (d = .negated ∨ e = .established)) := by
  cases m <;> cases d <;> cases e <;> decide

/-- 第 104 条：法律援助/司法救助帮助义务、指派熟悉未成年人身心特点的律师与律协培训义务。 -/
@[legal_model] def legalAidAndJudicialAssistance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 104) "2"
       "法律援助机构应当指派熟悉未成年人身心特点的律师为未成年人提供法律援助服务。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 104) "1"
         "对需要法律援助或者司法救助的未成年人，法律援助机构或者公安机关、人民检察院、人民法院和司法行政部门应当给予帮助，依法为其提供法律援助或者司法救助。",
        .relatedProvision, "第 1 款确立四机关及法援机构的法律援助与司法救助提供义务。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 104) "3"
         "法律援助机构和律师协会应当对办理未成年人法律援助案件的律师进行指导和培训。",
        .relatedProvision, "第 3 款确立法律援助机构和律师协会对承办律师的指导培训职责。"⟩]
     methods := [.literal]
     conclusion := "对需要法援或司法救助的未成年人须依法提供帮助，其中法援机构指派的律师须熟悉未成年人身心特点，且法援机构与律协负指导培训职责。"
     scopeNote := "法律援助具体经济困难豁免情形另见《法律援助法》。"
     externalFacts := ["未成年人法援/救助需求、实际提供帮助、指派律师资质及律协培训事实。"] },
   fun minorNeedsAidOrRelief providedHelp assignedFamiliarLawyer trainedLawyers =>
     (checked minorNeedsAidOrRelief (providedHelp.and assignedFamiliarLawyer), trainedLawyers)⟩

theorem art104_legal_aid_assignment_iff (n p a t : FactStatus) (hn : n = .established) :
    legalAidAndJudicialAssistance.expected n p a t = (.established, .established) ↔
      p = .established ∧ a = .established ∧ t = .established := by
  simp [legalAidAndJudicialAssistance, hn, checked, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第 105–109 条：检察监督与公益诉讼、离婚 8 岁意愿边界、撤销监护仍付抚养费与社会调查 -/

/-- 第 105 条：人民检察院通过行使检察权依法监督涉及未成年人的诉讼活动。 -/
@[legal_model] def procuratorialLitigationSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 105) "1"
       "人民检察院通过行使检察权，对涉及未成年人的诉讼活动等依法进行监督。"
     methods := [.literal]
     conclusion := "涉未成年人诉讼活动均纳入人民检察院依法行使检察监督权的范围。"
     scopeNote := "具体民事、行政与刑事诉讼监督程序分见各诉讼法。"
     externalFacts := ["是否属于涉未成年人诉讼活动及人民检察院主体身份。"] },
   fun isProcuratorate involvesMinorLitigation =>
     isProcuratorate.and involvesMinorLitigation⟩

theorem art105_procuratorial_supervision_iff (p l : FactStatus) :
    (procuratorialLitigationSupervision.expected p l = .established ↔
      p = .established ∧ l = .established) ∧
    (procuratorialLitigationSupervision.expected p l = .negated ↔
      p = .negated ∨ l = .negated) := by
  cases p <;> cases l <;> decide

/-- 第 106 条：前项为相关组织个人未代为起诉时检察院督促支持起诉权；后项为涉及公共利益时检察院提起公益诉讼权。 -/
@[legal_model] def procuratorialSupportAndPublicInterestLitigation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 106) "1"
       "未成年人合法权益受到侵犯，相关组织和个人未代为提起诉讼的，人民检察院可以督促、支持其提起诉讼；涉及公共利益的，人民检察院有权提起公益诉讼。"
     methods := [.literal]
     conclusion := "督促支持起诉以权益受损且相关组织个人未代为起诉为前提；公益诉讼权独立触发于涉及公共利益情形。"
     scopeNote := "两项检察权可并存或分别适用，不以私人未起诉作为公益诉讼的绝对前置。"
     externalFacts := ["未成年人权益受损、相关组织个人是否已代为起诉以及是否涉及公共利益。"] },
   fun rightsInfringed othersAlreadySued involvesPublicInterest =>
     (rightsInfringed.and othersAlreadySued.not,
      rightsInfringed.and involvesPublicInterest)⟩

theorem art106_procuratorial_standing_iff (r s p : FactStatus) :
    procuratorialSupportAndPublicInterestLitigation.expected r s p = (.established, .established) ↔
      r = .established ∧ s = .negated ∧ p = .established := by
  cases r <;> cases s <;> cases p <;> decide

/-- 第 107 条：前项为继承案件保护继承权与受遗赠权；后项为离婚案件涉及抚养问题时对“已满八周岁”未成年子女真实意愿的法定尊重边界（`8 ≤ age < 18`）。 -/
@[legal_model] def inheritanceAndDivorceCustodyAge8 :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 107) "2"
       "人民法院审理离婚案件，涉及未成年子女抚养问题的，应当尊重已满八周岁未成年子女的真实意愿，根据双方具体情况，按照最有利于未成年子女的原则依法处理。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 107) "1"
         "人民法院审理继承案件，应当依法保护未成年人的继承权和受遗赠权。",
        .relatedProvision, "第 1 款要求继承案件依法保护未成年人继承权和受遗赠权。"⟩]
     methods := [.literal]
     conclusion := "离婚抚养案件中，子女年满 8 周岁且未满 18 周岁（`8 ≤ age < 18`）即强制触发尊重其真实意愿的法定要求；7 周岁及以下不触发该刚性门槛，18 周岁及以上非未成年人。"
     scopeNote := "尊重真实意愿须与双方具体情况及最有利于未成年子女原则综合依法处理，并非绝对单一决定因素。"
     externalFacts := ["继承案件场景、离婚抚养案件场景及未成年子女准确周岁。"] },
   fun isInheritanceCase isDivorceCustodyCase childAge =>
     let mustRespectWish := match childAge with
       | none => .undetermined
       | some n =>
         if n < 18 then checked isDivorceCustodyCase (FactStatus.ofBool (decide (8 ≤ n)))
         else .undetermined
     (isInheritanceCase, mustRespectWish)⟩

theorem art107_age8_divorce_wishes_boundary (inh : FactStatus) :
    (inheritanceAndDivorceCustodyAge8.expected inh .established (some 7)).2 = .negated ∧
    (inheritanceAndDivorceCustodyAge8.expected inh .established (some 8)).2 = .established ∧
    (inheritanceAndDivorceCustodyAge8.expected inh .established (some 17)).2 = .established ∧
    (inheritanceAndDivorceCustodyAge8.expected inh .established (some 18)).2 = .undetermined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 第 108 条：前项为依申请作出人身安全保护令或撤销监护资格的条件；后项证明被撤销监护资格者仍依法继续负担抚养费用。 -/
@[legal_model] def protectionOrderRevocationAndContinuedSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 108) "1"
       "未成年人的父母或者其他监护人不依法履行监护职责或者严重侵犯被监护的未成年人合法权益的，人民法院可以根据有关人员或者单位的申请，依法作出人身安全保护令或者撤销监护人资格。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 108) "2"
         "被撤销监护人资格的父母或者其他监护人应当依法继续负担抚养费用。",
        .relatedProvision, "第 2 款规定被撤销监护资格者不免除继续负担抚养费用义务。"⟩]
     methods := [.literal]
     conclusion := "失职或严重侵权叠加有关人员或单位申请，法院可发人身安全保护令或撤销监护资格；监护资格一经撤销，原监护人继续负担抚养费用的义务立即且无条件延续。"
     scopeNote := "监护资格撤销后另行指定监护人或由民政部门长期监护见《民法典》第 36 条及本法第 94 条第 4 项。"
     externalFacts := ["监护失职或严重侵权事实、有关人员单位申请及法院撤销监护资格裁决。"] },
   fun guardianFailsDuty guardianSeriousInfringement applicationFiled guardianshipRevoked =>
     (applicationFiled.and (guardianFailsDuty.or guardianSeriousInfringement),
      guardianshipRevoked)⟩

theorem art108_revocation_retains_support_duty (f i a : FactStatus) :
    (protectionOrderRevocationAndContinuedSupport.expected f i a .established).2 = .established ∧
    ((protectionOrderRevocationAndContinuedSupport.expected f i .established .negated).1 = .established ↔
      f = .established ∨ i = .established) ∧
    ((protectionOrderRevocationAndContinuedSupport.expected f i .established .negated).1 = .negated ↔
      f = .negated ∧ i = .negated) := by
  simp [protectionOrderRevocationAndContinuedSupport, FactStatus.established_and,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 109 条：法院审理离婚、抚养、收养、监护、探望等涉未成年人案件，可自行或委托社会组织开展社会调查。 -/
@[legal_model] def familyCaseSocialInvestigation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 109) "1"
       "人民法院审理离婚、抚养、收养、监护、探望等案件涉及未成年人的，可以自行或者委托社会组织对未成年人的相关情况进行社会调查。"
     methods := [.literal]
     conclusion := "属离婚、抚养、收养、监护、探望等家事案件且涉及未成年人时，法院取得自行或委托社会组织开展社会调查的权限。"
     scopeNote := "本条使用“可以”，属裁量性调查权而非每案必经程序。"
     externalFacts := ["是否属涉未成年人家事案件及法院审理场景。"] },
   fun isFamilyCase involvingMinor => isFamilyCase.and involvingMinor⟩

theorem art109_social_investigation_power_iff (f m : FactStatus) :
    (familyCaseSocialInvestigation.expected f m = .established ↔
      f = .established ∧ m = .established) ∧
    (familyCaseSocialInvestigation.expected f m = .negated ↔
      f = .negated ∨ m = .negated) := by
  cases f <;> cases m <;> decide

/-! ## 第 110–113 条：合适成年人到场、一般不出庭、性侵女性询问与复归反歧视 -/

/-- 第 110 条讯问/询问合适成年人及开庭不出庭保护输入。 -/
@[legal_model] structure AppropriateAdultTestimonyInput where
  questioningOrInterrogatingMinor : FactStatus
  notifiedAppropriateAdult : FactStatus
  appropriateMannerPlaceAndPrivacy : FactStatus
  trialMinorVictimOrWitness : FactStatus
  appearanceStrictlyNecessary : FactStatus
  appliedPrivacyTechAndPsychIntervention : FactStatus

/-- 第 110 条：前项核验讯问/询问时通知合适成年人到场与适当方式场所隐私保障；后项核验开庭时“一般不出庭，必须出庭则须同步采取隐私技术手段与心理干预”。 -/
@[legal_model] def appropriateAdultAndNoCourtroomTestimony :
    LegalModel (AppropriateAdultTestimonyInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 110) "1"
       "公安机关、人民检察院、人民法院讯问未成年犯罪嫌疑人、被告人，询问未成年被害人、证人，应当依法通知其法定代理人或者其成年亲属、所在学校的代表等合适成年人到场，并采取适当方式，在适当场所进行，保障未成年人的名誉权、隐私权和其他合法权益。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 110) "2"
         "人民法院开庭审理涉及未成年人案件，未成年被害人、证人一般不出庭作证；必须出庭的，应当采取保护其隐私的技术手段和心理干预等保护措施。",
        .relatedProvision, "第 2 款确立未成年被害人、证人一般不出庭作证及必须出庭时的双重保护措施。"⟩]
     methods := [.literal]
     conclusion := "讯问与询问须通知合适成年人并保障适当场所与隐私；庭审中未成年被害人/证人不出庭为原则，确须出庭时必须具备隐私技术保护与心理干预。"
     scopeNote := "仅核验程序保障义务满足与否，不替代证据排除规则裁定。"
     externalFacts := ["讯问询问场景、通知合适成年人、开庭出庭必要性及技术与心理保护措施。"] },
   fun x =>
     let qOk := checked x.questioningOrInterrogatingMinor
       (x.notifiedAppropriateAdult.and x.appropriateMannerPlaceAndPrivacy)
     let trialOk := checked x.trialMinorVictimOrWitness
       (x.appearanceStrictlyNecessary.not.or x.appliedPrivacyTechAndPsychIntervention)
     (qOk, trialOk)⟩

theorem art110_appropriate_adult_and_testimony_safeguard_iff (x : AppropriateAdultTestimonyInput)
    (ht : x.trialMinorVictimOrWitness = .established)
    (hn : x.appearanceStrictlyNecessary = .established) :
    ((appropriateAdultAndNoCourtroomTestimony.expected x).2 = .established ↔
      x.appliedPrivacyTechAndPsychIntervention = .established) ∧
    ((appropriateAdultAndNoCourtroomTestimony.expected x).2 = .negated ↔
      x.appliedPrivacyTechAndPsychIntervention = .negated) := by
  simp [appropriateAdultAndNoCourtroomTestimony, ht, hn, checked, FactStatus.not,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 111 条：公检法协同其他部门对性侵害或暴力伤害未成年被害人及家庭实施心理干预、经济救助、法律援助、转学安置等综合保护。 -/
@[legal_model] def victimComprehensiveProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 111) "1"
       "公安机关、人民检察院、人民法院应当与其他有关政府部门、人民团体、社会组织互相配合，对遭受性侵害或者暴力伤害的未成年被害人及其家庭实施必要的心理干预、经济救助、法律援助、转学安置等保护措施。"
     methods := [.literal]
     conclusion := "针对遭受性侵害或暴力伤害的未成年被害人及其家庭，公检法须联动政府与社会力量落实必要综合保护措施。"
     scopeNote := "具体四类保护措施按被害人及家庭实际需要实施。"
     externalFacts := ["未成年被害人遭受性侵害或暴力伤害事实及综合保护协同落实情况。"] },
   fun sexualAssaultOrViolenceVictim multiAgencyCooperated implementedNecessaryMeasures =>
     checked sexualAssaultOrViolenceVictim
       (multiAgencyCooperated.and implementedNecessaryMeasures)⟩

theorem art111_victim_multi_agency_protection_iff (v c m : FactStatus) :
    (victimComprehensiveProtection.expected v c m = .established ↔
      v = .established ∧ c = .established ∧ m = .established) ∧
    (victimComprehensiveProtection.expected v c m = .negated ↔
      v = .established ∧ (c = .negated ∨ m = .negated)) := by
  cases v <;> cases c <;> cases m <;> decide

/-- 第 112 条性侵害或暴力伤害案件询问规范输入。 -/
@[legal_model] structure SexualViolenceInterviewInput where
  sexualOrViolenceMinorCase : FactStatus
  syncAudioVideoAndSingleSessionEffort : FactStatus
  victimOrWitnessIsFemale : FactStatus
  conductedByFemaleStaff : FactStatus

/-- 第 112 条：办理性侵害或暴力伤害案件询问未成年被害人/证人须同步录音录像并尽量一次完成；被害人/证人为女性的，必须由女性工作人员进行。 -/
@[legal_model] def oneTimeAudioVideoAndFemaleInterviewer :
    LegalModel (SexualViolenceInterviewInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 112) "1"
       "公安机关、人民检察院、人民法院办理未成年人遭受性侵害或者暴力伤害案件，在询问未成年被害人、证人时，应当采取同步录音录像等措施，尽量一次完成；未成年被害人、证人是女性的，应当由女性工作人员进行。"
     methods := [.literal]
     conclusion := "同步录音录像与尽量一次完成适用于全部性侵害或暴力伤害案件的未成年被害人/证人；若对象为女性，则强制叠加由女性工作人员询问的程序要件。"
     scopeNote := "仅判定询问程序合规状态，女性工作人员配置基建见第 101 条。"
     externalFacts := ["案件类型、同步录音录像与一次询问落实、被害人/证人性别及询问人员性别。"] },
   fun x =>
     checked x.sexualOrViolenceMinorCase
       (x.syncAudioVideoAndSingleSessionEffort.and
         (x.victimOrWitnessIsFemale.not.or x.conductedByFemaleStaff))⟩

theorem art112_female_interviewer_mandatory_iff (x : SexualViolenceInterviewInput)
    (hc : x.sexualOrViolenceMinorCase = .established)
    (hf : x.victimOrWitnessIsFemale = .established) :
    (oneTimeAudioVideoAndFemaleInterviewer.expected x = .established ↔
      x.syncAudioVideoAndSingleSessionEffort = .established ∧
      x.conductedByFemaleStaff = .established) ∧
    (oneTimeAudioVideoAndFemaleInterviewer.expected x = .negated ↔
      x.syncAudioVideoAndSingleSessionEffort = .negated ∨
      x.conductedByFemaleStaff = .negated) := by
  simp [oneTimeAudioVideoAndFemaleInterviewer, hc, hf, checked, FactStatus.not,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 113 条：前项为教育感化挽救、教育为主惩罚为辅方针；后项为对违法犯罪未成年人依法处罚后在升学、就业等方面禁止歧视。 -/
@[legal_model] def juvenileRehabilitationAndNoPostPenaltyDiscrimination :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 113) "2"
       "对违法犯罪的未成年人依法处罚后，在升学、就业等方面不得歧视。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 113) "1"
         "对违法犯罪的未成年人，实行教育、感化、挽救的方针，坚持教育为主、惩罚为辅的原则。",
        .relatedProvision, "第 1 款确立教育、感化、挽救方针与教育为主、惩罚为辅原则。"⟩]
     methods := [.literal]
     conclusion := "涉案未成年人经依法处罚后，升学或就业方面任何基于既往违法犯罪记录的歧视对待均构成本条第 2 款违禁。"
     scopeNote := "未成年人犯罪记录封存制度另见《刑事诉讼法》第 286 条。"
     externalFacts := ["是否属依法处罚后的违法犯罪未成年人、方针落实及升学就业歧视事实。"] },
   fun minorLawfullyPunished educationPrimaryFollowed discriminatedInSchoolingOrJob =>
     (checked minorLawfullyPunished educationPrimaryFollowed,
      checked minorLawfullyPunished discriminatedInSchoolingOrJob)⟩

theorem art113_anti_discrimination_after_penalty_iff (m e d : FactStatus) (hm : m = .established) :
    ((juvenileRehabilitationAndNoPostPenaltyDiscrimination.expected m e d).2 = .established ↔
      d = .established) ∧
    ((juvenileRehabilitationAndNoPostPenaltyDiscrimination.expected m e d).2 = .negated ↔
      d = .negated) := by
  simp [juvenileRehabilitationAndNoPostPenaltyDiscrimination, hm, checked]

/-! ## 第 114–116 条：司法建议一个月公历回复期限、法治宣传与社工司法参与 -/

/-- 第 114 条：公检法司发现有关单位未尽保护职责应提出建议，被建议单位须自收到建议日起“一个月内”作出书面回复（采用 `TimePeriod.Ymd.addMonthsClamped?` 精确公历月，拒绝 30 日硬编码近似）。 -/
@[legal_model] def judicialRecommendationOneMonthReply :
    LegalModel (FactStatus → Ymd → Ymd → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 114) "1"
       "公安机关、人民检察院、人民法院和司法行政部门发现有关单位未尽到未成年人教育、管理、救助、看护等保护职责的，应当向该单位提出建议。被建议单位应当在一个月内作出书面回复。"
     methods := [.literal, .systematic]
     conclusion := "前项表示四机关发现有关单位未尽保护职责即触发提出建议义务；后项采用精确公历月对应日（月末无对应日时截断至次月最后一日）判定被建议单位书面回复是否在一个月法定期限内。"
     scopeNote := "严格按《民法典》第 201–202 条自然月对应日规则通过 `Ymd.addMonthsClamped?` 计算，不以固定 30 日替代；日期无效或回复早于收件日时保持未决。"
     assumptions := ["不计起算日当日，以收到建议日 `received` 经 `addMonthsClamped? 1` 所得对应日作为一个月届满日（遇节假日顺延由个案日历另核）。"]
     externalFacts := ["发现单位失职事实、收到建议公历日期、书面回复公历日期及是否采用书面形式。"] },
   fun unitBreachedDuty receivedDate replyDate isWritten =>
     let replyTimely :=
       if !receivedDate.valid || !replyDate.valid || replyDate.lt receivedDate then
         .undetermined
       else
         match receivedDate.addMonthsClamped? 1 with
         | none => .undetermined
         | some deadline =>
           isWritten.and (FactStatus.ofBool (replyDate.le deadline))
     (unitBreachedDuty, replyTimely)⟩

/-- 第 114 条精确公历月边界定理：验证平年与闰年 1 月 31 日起算一个月届满日（2024-02-29 vs 2025-02-28）及超期 1 日与非书面回复的判定。 -/
theorem art114_one_month_calendar_deadline :
    (judicialRecommendationOneMonthReply.expected .established ⟨2024, 1, 31⟩ ⟨2024, 2, 29⟩ .established).2 = .established ∧
    (judicialRecommendationOneMonthReply.expected .established ⟨2024, 1, 31⟩ ⟨2024, 3, 1⟩ .established).2 = .negated ∧
    (judicialRecommendationOneMonthReply.expected .established ⟨2025, 1, 31⟩ ⟨2025, 2, 28⟩ .established).2 = .established ∧
    (judicialRecommendationOneMonthReply.expected .established ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ .established).2 = .negated ∧
    (judicialRecommendationOneMonthReply.expected .established ⟨2025, 3, 15⟩ ⟨2025, 4, 15⟩ .negated).2 = .negated := by
  decide

/-- 第 115 条：公检法司四机关结合实际与涉未成年人案件特点开展未成年人法治宣传教育工作。 -/
@[legal_model] def judicialLegalPublicityDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 115) "1"
       "公安机关、人民检察院、人民法院和司法行政部门应当结合实际，根据涉及未成年人案件的特点，开展未成年人法治宣传教育工作。"
     methods := [.literal]
     conclusion := "四机关负有结合办案实际和案件特点开展针对性法治宣传教育的持续义务。"
     scopeNote := "宣传教育须遵守第 103 条涉案未成年人身份保密红线。"
     externalFacts := ["四机关身份、是否结合案件特点及法治宣传教育开展事实。"] },
   fun isFourJudicialOrgan tailoredToCaseTraits conductsLegalPublicity =>
     checked isFourJudicialOrgan (tailoredToCaseTraits.and conductsLegalPublicity)⟩

theorem art115_legal_publicity_iff (o t p : FactStatus) :
    (judicialLegalPublicityDuty.expected o t p = .established ↔
      o = .established ∧ t = .established ∧ p = .established) ∧
    (judicialLegalPublicityDuty.expected o t p = .negated ↔
      o = .established ∧ (t = .negated ∨ p = .negated)) := by
  cases o <;> cases t <;> cases p <;> decide

/-- 第 116 条：国家鼓励和支持社会组织、社会工作者参与司法保护六类工作（心理干预、法律援助、社会调查、社会观护、教育矫治、社区矫正等）。 -/
@[legal_model] def socialParticipationInJudicialWork :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 116) "1"
       "国家鼓励和支持社会组织、社会工作者参与涉及未成年人案件中未成年人的心理干预、法律援助、社会调查、社会观护、教育矫治、社区矫正等工作。"
     methods := [.literal]
     conclusion := "社会组织或社会工作者参与六类涉未成年人司法辅助工作，均属国家鼓励与支持范围。"
     scopeNote := "社会力量参与仍须接受相关司法机关依法指导与保密约束。"
     externalFacts := ["社会组织或社工资质及所参与司法辅助工作类别。"] },
   fun isSocialOrgOrWorker participatesInJudicialSupport =>
     isSocialOrgOrWorker.and participatesInJudicialSupport⟩

theorem art116_social_judicial_support_iff (s p : FactStatus) :
    (socialParticipationInJudicialWork.expected s p = .established ↔
      s = .established ∧ p = .established) ∧
    (socialParticipationInJudicialWork.expected s p = .negated ↔
      s = .negated ∨ p = .negated) := by
  cases s <;> cases p <;> decide

end CnLaw.Semantics.Social.MinorsProtectionLaw.JudicialProtection
