import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.Charity.Fundraising

/-!
# 《中华人民共和国慈善法》慈善服务与应急慈善全章语义模型

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用
`CnLaw.Semantics.CharityFundraising.family`，覆盖第七章慈善服务全章（第 62–69 条）
与第八章应急慈善未覆盖条款（第 70–72、74 条；第 73 条 10 日应急补办备案已由
`Charity.Governance` 建模）。

核心建模与证明亮点：
1. **慈善服务三类提供模式与人格尊严隐私保护**（第 62–63 条）：区分自办、招募志愿者、
   委托有专长组织提供三种方式，并明确人格尊严与隐私保护同时覆盖受益人与志愿者两类主体；
2. **专门技能标准培训、招募告知、实名登记与免费如实出具证明**（第 64–66 条）：
   精确刻画医疗康复/教育培训等专门技能服务触发国家/行业标准与强制培训义务，以及志愿者申请时
   慈善组织无偿、如实出具志愿服务记录证明的强制义务；
3. **适配安排、服从管理及高危服务事前强制意外险**（第 67–69 条）：
   证明慈善组织在安排志愿者参与可能发生人身危险的慈善服务前，必须先行购买人身意外伤害保险；
4. **重大突发事件政府协调机制、五日应急公开频率与基层物流协助**（第 70–72、74 条）：
   精确刻画第 72 条应急处置与救援阶段至少每五日公开一次款物接收情况（`d ≤ 5` 合规，
   `d ≥ 6` 超期）及及时分配使用与及时公开分配使用情况义务，以及县级以上与乡/村/居两级便利协助分工。
-/

namespace CnLaw.Semantics.Social.CharityLaw.ServicesAndEmergency

open CnLaw CnLaw.Organization
open CnLaw.Semantics.CharityFundraising

@[legal_auxiliary "三值逻辑否定等价引理"]
private theorem factStatus_not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取成立等价引理"]
private theorem factStatus_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为否等价引理"]
private theorem factStatus_not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取为否等价引理"]
private theorem factStatus_or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第七章 慈善服务（第 62–69 条） -/

@[legal_model, legal_non_action] inductive ServiceDeliveryMode where
  | selfProvided
  | recruitedVolunteers
  | entrustedSpecialistOrg
  deriving DecidableEq, Repr

@[legal_model] def serviceDeliveryModes : LegalModel (List ServiceDeliveryMode) :=
  ⟨{ source := ⟨.fromFamily family .v2023 62 "2",
        "慈善组织开展慈善服务，可以自己提供或者招募志愿者提供，也可以委托有服务专长的其他组织提供。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 62 "1",
         "本法所称慈善服务，是指慈善组织和其他组织以及个人基于慈善目的，向社会或者他人提供的志愿无偿服务以及其他非营利服务。"⟩,
        .relatedProvision, "第1款慈善服务定义。"⟩]
     methods := [.literal]
     conclusion := "慈善组织开展慈善服务可选择自行提供、招募志愿者提供或委托有服务专长的其他组织提供三种模式。"
     scopeNote := "委托第三方提供须以受托组织具备服务专长为前提。" },
   [.selfProvided, .recruitedVolunteers, .entrustedSpecialistOrg]⟩

@[legal_model] def serviceDeliveryModeTerms :
    LegalModel.EnumerationMapping serviceDeliveryModes where
  entries := [
    ("自己提供", [.selfProvided]),
    ("招募志愿者提供", [.recruitedVolunteers]),
    ("委托有服务专长的其他组织提供", [.entrustedSpecialistOrg])]

@[legal_model] def charityServiceQualification :
    LegalModel (FactStatus → FactStatus → FactStatus → ServiceDeliveryMode → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 62 "1",
        "本法所称慈善服务，是指慈善组织和其他组织以及个人基于慈善目的，向社会或者他人提供的志愿无偿服务以及其他非营利服务。"⟩
     supporting := [⟨serviceDeliveryModes.reading.source, .relatedProvision, "第2款三种提供模式。"⟩]
     methods := [.literal]
     conclusion := "基于慈善目的、向社会或他人提供且属于志愿无偿或其他非营利服务的，构成第62条慈善服务。"
     scopeNote := "营利性服务不属于慈善服务。"
     externalFacts := ["是否基于慈善目的、是否面向社会或他人、是否志愿无偿或其他非营利。"] },
   fun charitablePurpose toSocietyOrOthers unpaidOrNonprofit mode =>
     if serviceDeliveryModes.expected.contains mode then
       FactStatus.all [charitablePurpose, toSocietyOrOthers, unpaidOrNonprofit]
     else .negated⟩

theorem charity_service_def_iff (p s n : FactStatus) (m : ServiceDeliveryMode) :
    (charityServiceQualification.expected p s n m = .established ↔
      p = .established ∧ s = .established ∧ n = .established) ∧
    (charityServiceQualification.expected p s n m = .negated ↔
      p = .negated ∨ s = .negated ∨ n = .negated) := by
  cases m <;> constructor <;> simp [charityServiceQualification, serviceDeliveryModes,
    FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 63 条受益人与志愿者双重人格尊严和隐私保护。 -/
@[legal_model] structure ServiceDignityPrivacyInput where
  respectsBeneficiaryDignity : FactStatus
  respectsVolunteerDignity : FactStatus
  infringesBeneficiaryPrivacy : FactStatus
  infringesVolunteerPrivacy : FactStatus

@[legal_model] def serviceDignityAndPrivacy : LegalModel (ServiceDignityPrivacyInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 63 "1",
        "开展慈善服务，应当尊重受益人、志愿者的人格尊严，不得侵害受益人、志愿者的隐私。"⟩
     methods := [.literal]
     conclusion := "开展慈善服务须同时尊重受益人与志愿者双方人格尊严，且不得侵害任何一方隐私。"
     scopeNote := "泄露志愿者或受益人隐私亦触发第110条第1款第（九）项处罚。"
     externalFacts := ["对受益人及志愿者人格尊严的尊重状态、是否侵害任何一方隐私。"] },
   fun x => FactStatus.all [x.respectsBeneficiaryDignity, x.respectsVolunteerDignity,
     x.infringesBeneficiaryPrivacy.not, x.infringesVolunteerPrivacy.not]⟩

theorem service_dignity_privacy_iff (x : ServiceDignityPrivacyInput) :
    (serviceDignityAndPrivacy.expected x = .established ↔
      x.respectsBeneficiaryDignity = .established ∧
      x.respectsVolunteerDignity = .established ∧
      x.infringesBeneficiaryPrivacy = .negated ∧
      x.infringesVolunteerPrivacy = .negated) ∧
    (serviceDignityAndPrivacy.expected x = .negated ↔
      x.respectsBeneficiaryDignity = .negated ∨
      x.respectsVolunteerDignity = .negated ∨
      x.infringesBeneficiaryPrivacy = .established ∨
      x.infringesVolunteerPrivacy = .established) := by
  constructor <;> simp [serviceDignityAndPrivacy, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

/-- 第 64 条专门技能慈善服务的国家/行业标准及志愿者前置培训义务。 -/
@[legal_model] structure SpecializedSkillServiceInput where
  requiresSpecializedSkill : FactStatus
  followsNationalOrIndustryStandards : FactStatus
  recruitsVolunteers : FactStatus
  trainedVolunteers : FactStatus

@[legal_model] def specializedSkillServiceCompliance :
    LegalModel (SpecializedSkillServiceInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 64 "1",
        "开展医疗康复、教育培训等慈善服务，需要专门技能的，应当执行国家或者行业组织制定的标准和规程。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 64 "2",
         "慈善组织招募志愿者参与慈善服务，需要专门技能的，应当对志愿者开展相关培训。"⟩,
        .relatedProvision, "第2款专门技能志愿者培训义务。"⟩]
     methods := [.literal]
     conclusion := "需要专门技能时，分别核验是否执行国家/行业标准规程、以及招募志愿者时是否已开展相关培训；无需专门技能时不触发上述强制要求。"
     scopeNote := "医疗康复、教育培训为例示而非封闭列举。"
     externalFacts := ["服务是否需要专门技能、标准规程执行情况、是否招募志愿者及培训实施情况。"] },
   fun x =>
     let stdOk := match x.requiresSpecializedSkill with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.followsNationalOrIndustryStandards
     let trainOk := match x.requiresSpecializedSkill.and x.recruitsVolunteers with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.trainedVolunteers
     (stdOk, trainOk)⟩

theorem specialized_skill_triggers_standards_and_training (std tr : FactStatus) :
    specializedSkillServiceCompliance.expected ⟨.established, std, .established, tr⟩ = (std, tr) ∧
    specializedSkillServiceCompliance.expected ⟨.negated, std, .established, tr⟩ = (.established, .established) := by
  cases std <;> cases tr <;> decide

theorem specialized_skill_complete_iff (x : SpecializedSkillServiceInput) :
    ((specializedSkillServiceCompliance.expected x).1 = .established ↔
      x.requiresSpecializedSkill = .negated ∨
      (x.requiresSpecializedSkill = .established ∧ x.followsNationalOrIndustryStandards = .established)) ∧
    ((specializedSkillServiceCompliance.expected x).1 = .negated ↔
      x.requiresSpecializedSkill = .established ∧ x.followsNationalOrIndustryStandards = .negated) ∧
    ((specializedSkillServiceCompliance.expected x).2 = .established ↔
      x.requiresSpecializedSkill = .negated ∨ x.recruitsVolunteers = .negated ∨
      (x.requiresSpecializedSkill = .established ∧ x.recruitsVolunteers = .established ∧
       x.trainedVolunteers = .established)) ∧
    ((specializedSkillServiceCompliance.expected x).2 = .negated ↔
      x.requiresSpecializedSkill = .established ∧ x.recruitsVolunteers = .established ∧
      x.trainedVolunteers = .negated) := by
  rcases x with ⟨req, std, rec, tr⟩
  cases req <;> cases std <;> cases rec <;> cases tr <;> decide

/-- 第 65 条志愿者招募信息全量公示与风险告知义务（服务协议按需签订）。 -/
@[legal_model] structure VolunteerRecruitmentInput where
  disclosedAllServiceInfo : FactStatus
  informedPotentialRisks : FactStatus
  needsWrittenAgreement : FactStatus
  signedAgreementWithTerms : FactStatus

@[legal_model] def volunteerRecruitmentCompliance :
    LegalModel (VolunteerRecruitmentInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 65 "1",
        "慈善组织招募志愿者参与慈善服务，应当公示与慈善服务有关的全部信息，告知服务过程中可能发生的风险。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 65 "2",
         "慈善组织根据需要可以与志愿者签订协议，明确双方权利义务，约定服务的内容、方式和时间等。"⟩,
        .relatedProvision, "第2款任意性书面服务协议。"⟩]
     methods := [.literal]
     conclusion := "依次输出招募阶段强制义务（全量公示信息+告知可能风险）是否履行、以及第2款自愿协议是否订立完备。"
     scopeNote := "未签订书面协议本身不违反第1款强制招募公示义务。"
     externalFacts := ["全部服务信息公示、风险告知、是否需要并已签订服务协议。"] },
   fun x =>
     (x.disclosedAllServiceInfo.and x.informedPotentialRisks,
      x.needsWrittenAgreement.and x.signedAgreementWithTerms)⟩

theorem volunteer_recruitment_mandatory_iff (x : VolunteerRecruitmentInput) :
    ((volunteerRecruitmentCompliance.expected x).1 = .established ↔
      x.disclosedAllServiceInfo = .established ∧ x.informedPotentialRisks = .established) ∧
    ((volunteerRecruitmentCompliance.expected x).1 = .negated ↔
      x.disclosedAllServiceInfo = .negated ∨ x.informedPotentialRisks = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.disclosedAllServiceInfo x.informedPotentialRisks,
   FactStatus.and_eq_negated_iff x.disclosedAllServiceInfo x.informedPotentialRisks⟩

theorem volunteer_recruitment_complete_iff (x : VolunteerRecruitmentInput) :
    ((volunteerRecruitmentCompliance.expected x).1 = .established ↔
      x.disclosedAllServiceInfo = .established ∧ x.informedPotentialRisks = .established) ∧
    ((volunteerRecruitmentCompliance.expected x).1 = .negated ↔
      x.disclosedAllServiceInfo = .negated ∨ x.informedPotentialRisks = .negated) ∧
    ((volunteerRecruitmentCompliance.expected x).2 = .established ↔
      x.needsWrittenAgreement = .established ∧ x.signedAgreementWithTerms = .established) ∧
    ((volunteerRecruitmentCompliance.expected x).2 = .negated ↔
      x.needsWrittenAgreement = .negated ∨ x.signedAgreementWithTerms = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
   FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-- 第 66 条志愿者实名登记、服务记录与应要求无偿如实出具服务记录证明。 -/
@[legal_model] structure VolunteerRecordInput where
  realNameRegistered : FactStatus
  recordedTimeContentEvaluation : FactStatus
  volunteerRequestedCertificate : FactStatus
  issuedFreeAndTruthfulCertificate : FactStatus

@[legal_model] def volunteerRecordCompliance : LegalModel (VolunteerRecordInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 66 "1",
        "慈善组织应当对志愿者实名登记，记录志愿者的服务时间、内容、评价等信息。根据志愿者的要求，慈善组织应当无偿、如实出具志愿服务记录证明。"⟩
     methods := [.literal]
     conclusion := "慈善组织须对志愿者实名登记并完整记录服务时间、内容、评价；志愿者要求出具证明时，必须无偿、如实出具（不得收费或拒开）。"
     scopeNote := "不依法出具志愿服务记录证明对应第115条行政责任。"
     externalFacts := ["实名登记、服务信息记录、志愿者是否提出证明请求、是否无偿如实出具。"] },
   fun x =>
     let base := x.realNameRegistered.and x.recordedTimeContentEvaluation
     let cert := match x.volunteerRequestedCertificate with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.issuedFreeAndTruthfulCertificate
     base.and cert⟩

theorem volunteer_certificate_triggered_by_request (c : FactStatus) :
    volunteerRecordCompliance.expected ⟨.established, .established, .established, c⟩ = c ∧
    volunteerRecordCompliance.expected ⟨.established, .established, .negated, c⟩ = .established := by
  cases c <;> decide

theorem volunteer_record_complete_iff (x : VolunteerRecordInput) :
    (volunteerRecordCompliance.expected x = .established ↔
      x.realNameRegistered = .established ∧ x.recordedTimeContentEvaluation = .established ∧
      (x.volunteerRequestedCertificate = .negated ∨
       (x.volunteerRequestedCertificate = .established ∧ x.issuedFreeAndTruthfulCertificate = .established))) ∧
    (volunteerRecordCompliance.expected x = .negated ↔
      x.realNameRegistered = .negated ∨ x.recordedTimeContentEvaluation = .negated ∨
      (x.volunteerRequestedCertificate = .established ∧ x.issuedFreeAndTruthfulCertificate = .negated)) := by
  rcases x with ⟨rn, rec, req, iss⟩
  cases rn <;> cases rec <;> cases req <;> cases iss <;> decide

/-- 第 67 条与第 68 条：慈善组织按年龄/文化/技能/身体适配安排与志愿者服从管理培训双向义务。 -/
@[legal_model] structure VolunteerAssignmentInput where
  fitsAge : FactStatus
  fitsEducation : FactStatus
  fitsSkill : FactStatus
  fitsPhysicalCondition : FactStatus
  volunteerFollowsManagement : FactStatus
  volunteerTakesNecessaryTraining : FactStatus

@[legal_model] def volunteerFitnessAndDiscipline :
    LegalModel (VolunteerAssignmentInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 67 "1",
        "慈善组织安排志愿者参与慈善服务，应当与志愿者的年龄、文化程度、技能和身体状况相适应。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 68 "1",
         "志愿者接受慈善组织安排参与慈善服务的，应当服从管理，接受必要的培训。"⟩,
        .relatedProvision, "第68条志愿者服从管理与培训义务。"⟩]
     methods := [.literal]
     conclusion := "依次核验慈善组织的四维适配安排义务（第67条）与志愿者的服从管理及培训义务（第68条）。"
     scopeNote := "双方义务独立判断，一方违约不自动免除另一方法定义务。"
     externalFacts := ["年龄、文化程度、技能、身体状况适配性，以及志愿者服从管理和接受培训情况。"] },
   fun x =>
     (FactStatus.all [x.fitsAge, x.fitsEducation, x.fitsSkill, x.fitsPhysicalCondition],
      x.volunteerFollowsManagement.and x.volunteerTakesNecessaryTraining)⟩

theorem art68_volunteer_management_and_training_iff (x : VolunteerAssignmentInput) :
    ((volunteerFitnessAndDiscipline.expected x).2 = .established ↔
      x.volunteerFollowsManagement = .established ∧ x.volunteerTakesNecessaryTraining = .established) ∧
    ((volunteerFitnessAndDiscipline.expected x).2 = .negated ↔
      x.volunteerFollowsManagement = .negated ∨ x.volunteerTakesNecessaryTraining = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.volunteerFollowsManagement x.volunteerTakesNecessaryTraining,
   FactStatus.and_eq_negated_iff x.volunteerFollowsManagement x.volunteerTakesNecessaryTraining⟩

theorem volunteer_fitness_and_discipline_iff (x : VolunteerAssignmentInput) :
    ((volunteerFitnessAndDiscipline.expected x).1 = .established ↔
      x.fitsAge = .established ∧ x.fitsEducation = .established ∧
      x.fitsSkill = .established ∧ x.fitsPhysicalCondition = .established) ∧
    ((volunteerFitnessAndDiscipline.expected x).1 = .negated ↔
      x.fitsAge = .negated ∨ x.fitsEducation = .negated ∨
      x.fitsSkill = .negated ∨ x.fitsPhysicalCondition = .negated) ∧
    ((volunteerFitnessAndDiscipline.expected x).2 = .established ↔
      x.volunteerFollowsManagement = .established ∧ x.volunteerTakesNecessaryTraining = .established) ∧
    ((volunteerFitnessAndDiscipline.expected x).2 = .negated ↔
      x.volunteerFollowsManagement = .negated ∨ x.volunteerTakesNecessaryTraining = .negated) := by
  simp [volunteerFitnessAndDiscipline, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 69 条必要条件保障及高危服务事前强制人身意外伤害保险。 -/
@[legal_model] structure VolunteerProtectionInput where
  providesNecessaryConditionsAndRights : FactStatus
  potentialPersonalDanger : FactStatus
  boughtAccidentInsuranceBeforeService : FactStatus

@[legal_model] def volunteerSafetyProtection : LegalModel (VolunteerProtectionInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 69 "2",
        "慈善组织安排志愿者参与可能发生人身危险的慈善服务前，应当为志愿者购买相应的人身意外伤害保险。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 69 "1",
         "慈善组织应当为志愿者参与慈善服务提供必要条件，保障志愿者的合法权益。"⟩,
        .relatedProvision, "第1款必要条件与权益保障。"⟩]
     methods := [.literal]
     conclusion := "慈善组织须提供必要条件保障权益；若服务可能发生人身危险，必须于安排参与前购买相应人身意外伤害保险。"
     scopeNote := "事后补买保险不满足“安排参与前”的前置投保要件。"
     externalFacts := ["必要条件保障状态、服务是否存在人身危险可能、是否在安排前已购相应人身意外伤害保险。"] },
   fun x =>
     let ins := match x.potentialPersonalDanger with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.boughtAccidentInsuranceBeforeService
     x.providesNecessaryConditionsAndRights.and ins⟩

theorem hazardous_service_requires_prior_insurance (ins : FactStatus) :
    volunteerSafetyProtection.expected ⟨.established, .established, ins⟩ = ins ∧
    volunteerSafetyProtection.expected ⟨.established, .negated, ins⟩ = .established := by
  cases ins <;> decide

theorem volunteer_safety_protection_complete_iff (x : VolunteerProtectionInput) :
    (volunteerSafetyProtection.expected x = .established ↔
      x.providesNecessaryConditionsAndRights = .established ∧
      (x.potentialPersonalDanger = .negated ∨
       (x.potentialPersonalDanger = .established ∧ x.boughtAccidentInsuranceBeforeService = .established))) ∧
    (volunteerSafetyProtection.expected x = .negated ↔
      x.providesNecessaryConditionsAndRights = .negated ∨
      (x.potentialPersonalDanger = .established ∧ x.boughtAccidentInsuranceBeforeService = .negated)) := by
  rcases x with ⟨prov, dang, ins⟩
  cases prov <;> cases dang <;> cases ins <;> decide

/-! ## 第八章 应急慈善（第 70–72、74 条；第 73 条已由 Charity.Governance 建模） -/

/-- 第 70 条与第 71 条：重大突发事件政府协调机制建立义务及社会力量有序引导。 -/
@[legal_model] structure EmergencyCoordinationInput where
  majorEmergencyNeedsRapidRelief : FactStatus
  govEstablishesCoordMechanism : FactStatus
  designatesDedicatedOrganAndStaff : FactStatus
  providesDemandInfoAndGuidesOrderly : FactStatus
  charityParticipatesUnderGovGuidance : FactStatus

@[legal_model] def emergencyCoordinationMechanism :
    LegalModel (EmergencyCoordinationInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 70 "1",
        "发生重大突发事件需要迅速开展救助时，履行统一领导职责或者组织处置突发事件的人民政府应当依法建立协调机制，明确专门机构、人员，提供需求信息，及时有序引导慈善组织、志愿者等社会力量开展募捐和救助活动。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 71 "1",
         "国家鼓励慈善组织、慈善行业组织建立应急机制，加强信息共享、协商合作，提高慈善组织运行和慈善资源使用的效率。"⟩,
        .relatedProvision, "第71条第1款鼓励建立应急机制。"⟩,
       ⟨⟨.fromFamily family .v2023 71 "2",
         "在发生重大突发事件时，鼓励慈善组织、志愿者等在有关人民政府的协调引导下依法开展或者参与慈善活动。"⟩,
        .relatedProvision, "第71条第2款鼓励在政府协调引导下依法参与。"⟩]
     methods := [.literal]
     conclusion := "依次核验政府应急协调机制四项法定要素是否履行、以及慈善力量是否在协调引导下依法参与。"
     scopeNote := "仅在发生重大突发事件且需要迅速开展救助时触发第70条政府协调义务。"
     externalFacts := ["是否发生需迅速救助的重大突发事件、协调机制/专门机构人员/需求信息引导情况及慈善力量参与情况。"] },
   fun x =>
     let govDuty := x.majorEmergencyNeedsRapidRelief.and
       (FactStatus.all [x.govEstablishesCoordMechanism, x.designatesDedicatedOrganAndStaff,
         x.providesDemandInfoAndGuidesOrderly])
     (govDuty, x.majorEmergencyNeedsRapidRelief.and x.charityParticipatesUnderGovGuidance)⟩

theorem art71_charity_guided_participation_iff (x : EmergencyCoordinationInput) :
    ((emergencyCoordinationMechanism.expected x).2 = .established ↔
      x.majorEmergencyNeedsRapidRelief = .established ∧
      x.charityParticipatesUnderGovGuidance = .established) ∧
    ((emergencyCoordinationMechanism.expected x).2 = .negated ↔
      x.majorEmergencyNeedsRapidRelief = .negated ∨
      x.charityParticipatesUnderGovGuidance = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.majorEmergencyNeedsRapidRelief x.charityParticipatesUnderGovGuidance,
   FactStatus.and_eq_negated_iff x.majorEmergencyNeedsRapidRelief x.charityParticipatesUnderGovGuidance⟩

theorem emergency_coord_iff (x : EmergencyCoordinationInput) :
    ((emergencyCoordinationMechanism.expected x).1 = .established ↔
      x.majorEmergencyNeedsRapidRelief = .established ∧
      x.govEstablishesCoordMechanism = .established ∧
      x.designatesDedicatedOrganAndStaff = .established ∧
      x.providesDemandInfoAndGuidesOrderly = .established) ∧
    ((emergencyCoordinationMechanism.expected x).1 = .negated ↔
      x.majorEmergencyNeedsRapidRelief = .negated ∨
      x.govEstablishesCoordMechanism = .negated ∨
      x.designatesDedicatedOrganAndStaff = .negated ∨
      x.providesDemandInfoAndGuidesOrderly = .negated) := by
  constructor <;> simp [emergencyCoordinationMechanism, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 72 条应急公开募捐的及时分配使用及应急处置与救援阶段至少每五日公开一次接收情况。 -/
@[legal_model] structure EmergencyDisclosureInput where
  isEmergencyPublicFundraising : FactStatus
  timelyAllocatedOrUsed : FactStatus
  inEmergencyResponseAndRescueStage : FactStatus
  daysSinceLastReceiptDisclosure : Option Nat
  timelyDisclosedAllocationAndUse : FactStatus

@[legal_model] def emergencyPublicDisclosure :
    LegalModel (EmergencyDisclosureInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 72 "1",
        "为应对重大突发事件开展公开募捐的，应当及时分配或者使用募得款物，在应急处置与救援阶段至少每五日公开一次募得款物的接收情况，及时公开分配、使用情况。"⟩
     methods := [.literal]
     conclusion := "应对重大突发事件公开募捐须及时分配使用款物、及时公开分配使用情况；且在应急处置与救援阶段，接收情况公开间隔不得超过 5 日（d ≤ 5 合规，d ≥ 6 超期）。"
     scopeNote := "不及时分配使用应急募得款物的处罚见第111条第（六）项；非应急处置与救援阶段转适用第79条常态公开频率。"
     externalFacts := ["是否应对重大突发事件公开募捐、是否及时分配使用、是否处于应急处置与救援阶段、距上次公开接收情况计入日数、是否及时公开分配使用情况。"] },
   fun x =>
     match x.isEmergencyPublicFundraising with
     | .negated => .established
     | .undetermined => .undetermined
     | .established =>
       let cadenceOk := match x.inEmergencyResponseAndRescueStage with
         | .negated => .established
         | .undetermined => .undetermined
         | .established => match x.daysSinceLastReceiptDisclosure with
           | none => .undetermined
           | some d => .ofBool (decide (d ≤ 5))
       FactStatus.all [x.timelyAllocatedOrUsed, cadenceOk, x.timelyDisclosedAllocationAndUse]⟩

/-- 第 72 条五日公开间隔精确边界定理：处于应急处置与救援阶段时，间隔 `d ≤ 5` 合规、`d = 6` 及以上超期，间隔未知保持待定。 -/
theorem art72_five_day_disclosure_iff (d : Nat) :
    (emergencyPublicDisclosure.expected ⟨.established, .established, .established, some d, .established⟩ = .established ↔
      d ≤ 5) ∧
    (emergencyPublicDisclosure.expected ⟨.established, .established, .established, some d, .established⟩ = .negated ↔
      5 < d) ∧
    (emergencyPublicDisclosure.expected ⟨.established, .established, .established, none, .established⟩ = .undetermined) ∧
    (emergencyPublicDisclosure.expected ⟨.established, .established, .negated, some 10, .established⟩ = .established) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · by_cases h : d ≤ 5 <;> simp [emergencyPublicDisclosure, h, FactStatus.all, FactStatus.ofBool] <;> decide
  · by_cases h : d ≤ 5
    · have hnot : ¬ 5 < d := by omega
      simp [emergencyPublicDisclosure, h, hnot, FactStatus.all, FactStatus.ofBool]; decide
    · have hgt : 5 < d := by omega
      simp [emergencyPublicDisclosure, h, hgt, FactStatus.all, FactStatus.ofBool]; decide

theorem art72_emergency_disclosure_complete_iff (x : EmergencyDisclosureInput) :
    (emergencyPublicDisclosure.expected x = .established ↔
      x.isEmergencyPublicFundraising = .negated ∨
      (x.isEmergencyPublicFundraising = .established ∧
       x.timelyAllocatedOrUsed = .established ∧
       x.timelyDisclosedAllocationAndUse = .established ∧
       (x.inEmergencyResponseAndRescueStage = .negated ∨
        (x.inEmergencyResponseAndRescueStage = .established ∧
         ∃ d, x.daysSinceLastReceiptDisclosure = some d ∧ d ≤ 5)))) ∧
    (emergencyPublicDisclosure.expected x = .negated ↔
      x.isEmergencyPublicFundraising = .established ∧
      (x.timelyAllocatedOrUsed = .negated ∨
       x.timelyDisclosedAllocationAndUse = .negated ∨
       (x.inEmergencyResponseAndRescueStage = .established ∧
        ∃ d, x.daysSinceLastReceiptDisclosure = some d ∧ 5 < d))) := by
  rcases x with ⟨em, alloc, stage, days, disc⟩
  cases days with
  | none =>
    cases em <;> cases alloc <;> cases stage <;> cases disc <;>
      simp [emergencyPublicDisclosure, FactStatus.all, FactStatus.and]
  | some d =>
    by_cases h : d ≤ 5
    · have hnot : ¬ 5 < d := by omega
      cases em <;> cases alloc <;> cases stage <;> cases disc <;>
        simp [emergencyPublicDisclosure, h, hnot, FactStatus.all, FactStatus.and, FactStatus.ofBool]
    · have hgt : 5 < d := by omega
      cases em <;> cases alloc <;> cases stage <;> cases disc <;>
        simp [emergencyPublicDisclosure, h, hgt, FactStatus.all, FactStatus.and, FactStatus.ofBool]

/-- 第 74 条捐赠款物分配送达两级政府与基层组织协助义务。 -/
@[legal_model] structure LogisticsFacilitationInput where
  countyPlusProvidesFacilitation : FactStatus
  grassrootsProvidesFeasibleHelp : FactStatus

@[legal_model] def emergencyLogisticsFacilitation :
    LegalModel (LogisticsFacilitationInput → FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 74 "1",
        "县级以上人民政府及其有关部门应当为捐赠款物分配送达提供便利条件。乡级人民政府、街道办事处和村民委员会、居民委员会，应当为捐赠款物分配送达、信息统计等提供力所能及的帮助。"⟩
     methods := [.literal]
     conclusion := "分别核验县级以上政府及有关部门提供分配送达便利条件义务，以及乡级政府、街道办事处、村委会、居委会提供力所能及帮助的基层协作义务。"
     scopeNote := "两级职责边界有别：前者为便利条件保障，后者限力所能及范围且涵盖信息统计协助。"
     externalFacts := ["县级以上部门便利条件提供状态、基层组织力所能及帮助提供状态。"] },
   fun x => (x.countyPlusProvidesFacilitation, x.grassrootsProvidesFeasibleHelp)⟩

theorem logistics_two_tier_iff (c g : FactStatus) :
    emergencyLogisticsFacilitation.expected ⟨c, g⟩ = (c, g) := rfl

-- 纯内核回归验证
example : emergencyPublicDisclosure.expected ⟨.established, .established, .established, some 5, .established⟩ = .established ∧
    emergencyPublicDisclosure.expected ⟨.established, .established, .established, some 6, .established⟩ = .negated ∧
    volunteerSafetyProtection.expected ⟨.established, .established, .negated⟩ = .negated := by decide

end CnLaw.Semantics.Social.CharityLaw.ServicesAndEmergency
