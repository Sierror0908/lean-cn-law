import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions

/-!
# 《中华人民共和国未成年人保护法》第二章 家庭保护（第 15–20、23–24 条）

本模块形式化《中华人民共和国未成年人保护法》（2024-04-26 第二次修正版）第二章家庭保护的
全部 8 个未覆盖条文（第 21 条已由 `CnLaw.Semantics.Social.CareAndAccess.Care` 建模，第 22 条
已由 `CnLaw.Semantics.Social.MinorsProtection.Safeguards` 建模，本模块严守零冲突隔离边界，
不重复修改既有模块）：
- 家庭教育学习与共同生活成年家庭成员协助义务（第 15 条）；
- 父母或其他监护人的十项监护职责（第 16 条）与十一类禁止行为（第 17 条）；
- 居家、交通（儿童安全座椅）与户外安全防护（第 18 条）；
- 涉及未成年人权益决定前的意见听取（第 19 条）与受侵害发现后的保护及严重情形立即报告（第 20 条）；
- 委托照护的书面告知、每周至少联系交流一次与异常通知干预（第 23 条）；
- 父母离婚时禁止抢夺藏匿未成年子女、听取意见及依法探望与法院中止探望例外（第 24 条）。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.FamilyProtection

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 第 15 条：家庭环境营造与共同生活成年家庭成员协助 -/

/-- 第 15 条两款义务输入。 -/
@[legal_model] structure FamilyEnvironmentInput where
  isGuardian : FactStatus
  learnsFamilyEducation : FactStatus
  acceptsGuidance : FactStatus
  createsGoodEnvironment : FactStatus
  isCohabitingAdultMember : FactStatus
  assistsUpbringingEducationProtection : FactStatus

/-- 第 15 条：分别核验监护人三项家庭环境义务与共同生活其他成年家庭成员的协助义务。 -/
@[legal_model] def familyEnvironmentAndAdultAssistance :
    LegalModel (FamilyEnvironmentInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 15) "1"
       "未成年人的父母或者其他监护人应当学习家庭教育知识，接受家庭教育指导，创造良好、和睦、文明的家庭环境。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 15) "2"
         "共同生活的其他成年家庭成员应当协助未成年人的父母或者其他监护人抚养、教育和保护未成年人。",
        .relatedProvision, "第 2 款将协助义务主体严格限定为共同生活的其他成年家庭成员。"⟩]
     methods := [.literal]
     conclusion := "监护人须履行学习、接受指导与营造环境三项职责；协助义务仅针对共同生活的成年家庭成员，不及于非共同生活亲属或未成年同胞。"
     scopeNote := "仅判定两款各自履职状态，不直接变更法定监护人资格。"
     externalFacts := ["监护人身份、共同生活及成年事实与实际履职表现。"] },
   fun x =>
     (checked x.isGuardian
        (x.learnsFamilyEducation.and (x.acceptsGuidance.and x.createsGoodEnvironment)),
      checked x.isCohabitingAdultMember x.assistsUpbringingEducationProtection)⟩

theorem art15_cohabiting_adult_duty_iff (x : FamilyEnvironmentInput) :
    ((familyEnvironmentAndAdultAssistance.expected x).2 = .established ↔
      x.isCohabitingAdultMember = .established ∧
      x.assistsUpbringingEducationProtection = .established) ∧
    ((familyEnvironmentAndAdultAssistance.expected x).2 = .negated ↔
      x.isCohabitingAdultMember = .established ∧
      x.assistsUpbringingEducationProtection = .negated) := by
  cases h : x.isCohabitingAdultMember <;>
    simp [familyEnvironmentAndAdultAssistance, checked, h]

/-! ## 第 16 条：父母或其他监护人的十项法定监护职责 -/

/-- 第 16 条（一）至（十）项监护职责履行状态。 -/
@[legal_model] structure GuardianDutiesInput where
  isGuardian : FactStatus
  lifeHealthSafety : FactStatus
  physicalMentalEmotionalCare : FactStatus
  moralLawFrugalityEducation : FactStatus
  safetyEducation : FactStatus
  compulsoryEducationGuaranteed : FactStatus
  restRecreationExercise : FactStatus
  propertyManagement : FactStatus
  civilAgency : FactStatus
  preventMisbehaviorReasonableDiscipline : FactStatus
  otherStatutoryDuties : FactStatus

/-- 第 16 条：十项监护职责的逐项合取核验。 -/
@[legal_model] def guardianTenDuties : LegalModel (GuardianDutiesInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1"
       "未成年人的父母或者其他监护人应当履行下列监护职责："
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.1"
         "（一）为未成年人提供生活、健康、安全等方面的保障；", .relatedProvision, "第一项生活健康安全保障。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.2"
         "（二）关注未成年人的生理、心理状况和情感需求；", .relatedProvision, "第二项身心与情感需求。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.3"
         "（三）教育和引导未成年人遵纪守法、勤俭节约，养成良好的思想品德和行为习惯；", .relatedProvision, "第三项品德与习惯引导。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.4"
         "（四）对未成年人进行安全教育，提高未成年人的自我保护意识和能力；", .relatedProvision, "第四项安全教育。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.5"
         "（五）尊重未成年人受教育的权利，保障适龄未成年人依法接受并完成义务教育；", .relatedProvision, "第五项义务教育保障。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.6"
         "（六）保障未成年人休息、娱乐和体育锻炼的时间，引导未成年人进行有益身心健康的活动；", .relatedProvision, "第六项休息娱乐锻炼。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.7"
         "（七）妥善管理和保护未成年人的财产；", .relatedProvision, "第七项财产管理保护。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.8"
         "（八）依法代理未成年人实施民事法律行为；", .relatedProvision, "第八项民事代理。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.9"
         "（九）预防和制止未成年人的不良行为和违法犯罪行为，并进行合理管教；", .relatedProvision, "第九项合理管教。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 16) "1.10"
         "（十）其他应当履行的监护职责。", .relatedProvision, "第十项兜底监护职责。"⟩]
     methods := [.literal]
     conclusion := "监护人须全面履行十项监护职责，任一项确证未履行均构成监护职责缺口。"
     scopeNote := "仅核验职责履行完备性，失职后的劝诫、训诫或撤销监护另见第 108 条与第 118 条。"
     externalFacts := ["监护人身份及十项具体职责的履行事实。"] },
   fun x =>
     checked x.isGuardian
       (x.lifeHealthSafety.and
         (x.physicalMentalEmotionalCare.and
           (x.moralLawFrugalityEducation.and
             (x.safetyEducation.and
               (x.compulsoryEducationGuaranteed.and
                 (x.restRecreationExercise.and
                   (x.propertyManagement.and
                     (x.civilAgency.and
                       (x.preventMisbehaviorReasonableDiscipline.and
                         x.otherStatutoryDuties)))))))))⟩

theorem art16_all_duties_iff (x : GuardianDutiesInput) (hg : x.isGuardian = .established) :
    (guardianTenDuties.expected x = .established ↔
      x.lifeHealthSafety = .established ∧ x.physicalMentalEmotionalCare = .established ∧
      x.moralLawFrugalityEducation = .established ∧ x.safetyEducation = .established ∧
      x.compulsoryEducationGuaranteed = .established ∧ x.restRecreationExercise = .established ∧
      x.propertyManagement = .established ∧ x.civilAgency = .established ∧
      x.preventMisbehaviorReasonableDiscipline = .established ∧ x.otherStatutoryDuties = .established) ∧
    (guardianTenDuties.expected x = .negated ↔
      x.lifeHealthSafety = .negated ∨ x.physicalMentalEmotionalCare = .negated ∨
      x.moralLawFrugalityEducation = .negated ∨ x.safetyEducation = .negated ∨
      x.compulsoryEducationGuaranteed = .negated ∨ x.restRecreationExercise = .negated ∨
      x.propertyManagement = .negated ∨ x.civilAgency = .negated ∨
      x.preventMisbehaviorReasonableDiscipline = .negated ∨ x.otherStatutoryDuties = .negated) := by
  simp [guardianTenDuties, hg, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 17 条：父母或其他监护人的十一类禁止行为 -/

/-- 第 17 条（一）至（十一）项禁止行为事实记录。 -/
@[legal_model] structure GuardianProhibitionsInput where
  isGuardian : FactStatus
  abuseAbandonIllegalAdoptionViolence : FactStatus
  abetOrUseForCrime : FactStatus
  cultSuperstitionTerrorismExtremism : FactStatus
  smokingEcigAlcoholGamblingBeggingBullying : FactStatus
  causeDropoutCompulsoryEd : FactStatus
  allowNetAddictionHarmfulMedia : FactStatus
  allowEntryUnsuitableVenues : FactStatus
  allowOrForceUnauthorizedLabor : FactStatus
  allowOrForceMarriageOrBetrothal : FactStatus
  unlawfulPropertyDisposalOrGain : FactStatus
  otherRightsInfringement : FactStatus

/-- 第 17 条：十一类禁止行为任一成立即构成违法禁止行为触发。 -/
@[legal_model] def guardianElevenProhibitions :
    LegalModel (GuardianProhibitionsInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1"
       "未成年人的父母或者其他监护人不得实施下列行为："
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.1"
         "（一）虐待、遗弃、非法送养未成年人或者对未成年人实施家庭暴力；", .relatedProvision, "第一项虐待遗弃家暴。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.2"
         "（二）放任、教唆或者利用未成年人实施违法犯罪行为；", .relatedProvision, "第二项教唆利用违法犯罪。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.3"
         "（三）放任、唆使未成年人参与邪教、迷信活动或者接受恐怖主义、分裂主义、极端主义等侵害；", .relatedProvision, "第三项邪教极端主义。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.4"
         "（四）放任、唆使未成年人吸烟（含电子烟，下同）、饮酒、赌博、流浪乞讨或者欺凌他人；", .relatedProvision, "第四项吸烟（含电子烟）饮酒等。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.5"
         "（五）放任或者迫使应当接受义务教育的未成年人失学、辍学；", .relatedProvision, "第五项失学辍学。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.6"
         "（六）放任未成年人沉迷网络，接触危害或者可能影响其身心健康的图书、报刊、电影、广播电视节目、音像制品、电子出版物和网络信息等；", .relatedProvision, "第六项沉迷网络与不良信息。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.7"
         "（七）放任未成年人进入营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所；", .relatedProvision, "第七项进入不适宜场所。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.8"
         "（八）允许或者迫使未成年人从事国家规定以外的劳动；", .relatedProvision, "第八项违规劳动。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.9"
         "（九）允许、迫使未成年人结婚或者为未成年人订立婚约；", .relatedProvision, "第九项结婚或订立婚约。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.10"
         "（十）违法处分、侵吞未成年人的财产或者利用未成年人牟取不正当利益；", .relatedProvision, "第十项侵吞财产或牟利。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 17) "1.11"
         "（十一）其他侵犯未成年人身心健康、财产权益或者不依法履行未成年人保护义务的行为。", .relatedProvision, "第十一项兜底禁止行为。"⟩]
     methods := [.literal]
     conclusion := "监护人实施十一项明列及兜底禁止行为之任一，即触发本条禁令违反；其中第四项明示“烟”全法均含电子烟。"
     scopeNote := "第七项“营业性娱乐场所”与第 58 条游艺娱乐场所法定节假日例外的解释张力另见缺陷分析模块。"
     externalFacts := ["监护人身份及各项被禁止行为的客观事实。"] },
   fun x =>
     checked x.isGuardian
       (x.abuseAbandonIllegalAdoptionViolence.or
         (x.abetOrUseForCrime.or
           (x.cultSuperstitionTerrorismExtremism.or
             (x.smokingEcigAlcoholGamblingBeggingBullying.or
               (x.causeDropoutCompulsoryEd.or
                 (x.allowNetAddictionHarmfulMedia.or
                   (x.allowEntryUnsuitableVenues.or
                     (x.allowOrForceUnauthorizedLabor.or
                       (x.allowOrForceMarriageOrBetrothal.or
                         (x.unlawfulPropertyDisposalOrGain.or
                           x.otherRightsInfringement))))))))))⟩

theorem art17_prohibition_triggered_iff (x : GuardianProhibitionsInput) (hg : x.isGuardian = .established) :
    (guardianElevenProhibitions.expected x = .established ↔
      x.abuseAbandonIllegalAdoptionViolence = .established ∨
      x.abetOrUseForCrime = .established ∨
      x.cultSuperstitionTerrorismExtremism = .established ∨
      x.smokingEcigAlcoholGamblingBeggingBullying = .established ∨
      x.causeDropoutCompulsoryEd = .established ∨
      x.allowNetAddictionHarmfulMedia = .established ∨
      x.allowEntryUnsuitableVenues = .established ∨
      x.allowOrForceUnauthorizedLabor = .established ∨
      x.allowOrForceMarriageOrBetrothal = .established ∨
      x.unlawfulPropertyDisposalOrGain = .established ∨
      x.otherRightsInfringement = .established) ∧
    (guardianElevenProhibitions.expected x = .negated ↔
      x.abuseAbandonIllegalAdoptionViolence = .negated ∧
      x.abetOrUseForCrime = .negated ∧
      x.cultSuperstitionTerrorismExtremism = .negated ∧
      x.smokingEcigAlcoholGamblingBeggingBullying = .negated ∧
      x.causeDropoutCompulsoryEd = .negated ∧
      x.allowNetAddictionHarmfulMedia = .negated ∧
      x.allowEntryUnsuitableVenues = .negated ∧
      x.allowOrForceUnauthorizedLabor = .negated ∧
      x.allowOrForceMarriageOrBetrothal = .negated ∧
      x.unlawfulPropertyDisposalOrGain = .negated ∧
      x.otherRightsInfringement = .negated) := by
  simp [guardianElevenProhibitions, hg, checked,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 18 条：居家、交通与户外安全防护 -/

/-- 第 18 条三场景安全防护义务输入。 -/
@[legal_model] structure HomeTrafficOutdoorInput where
  isGuardian : FactStatus
  eliminatesHomeHazards : FactStatus
  trafficSafetyAndChildSeat : FactStatus
  preventsOutdoorDrowningAnimalHarm : FactStatus

/-- 第 18 条：监护人在居家隐患、交通安全（含儿童安全座椅）与户外防溺水防动物伤害三方面均负防护义务。 -/
@[legal_model] def homeTrafficOutdoorSafety : LegalModel (HomeTrafficOutdoorInput → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 18) "1"
       "未成年人的父母或者其他监护人应当为未成年人提供安全的家庭生活环境，及时排除引发触电、烫伤、跌落等伤害的安全隐患；采取配备儿童安全座椅、教育未成年人遵守交通规则等措施，防止未成年人受到交通事故的伤害；提高户外安全保护意识，避免未成年人发生溺水、动物伤害等事故。"
     methods := [.literal]
     conclusion := "居家隐患排查、交通防护措施与户外安全保护三方面须同步落实。"
     scopeNote := "仅判断法定三类安全防护义务履行状态，不替代民事侵权过错比例认定。"
     externalFacts := ["监护人身份及居家、交通、户外三场景实际防护措施。"] },
   fun x =>
     checked x.isGuardian
       (x.eliminatesHomeHazards.and
         (x.trafficSafetyAndChildSeat.and x.preventsOutdoorDrowningAnimalHarm))⟩

theorem art18_three_domain_safety_iff (x : HomeTrafficOutdoorInput) :
    (homeTrafficOutdoorSafety.expected x = .established ↔
      x.isGuardian = .established ∧ x.eliminatesHomeHazards = .established ∧
      x.trafficSafetyAndChildSeat = .established ∧ x.preventsOutdoorDrowningAnimalHarm = .established) ∧
    (homeTrafficOutdoorSafety.expected x = .negated ↔
      x.isGuardian = .established ∧
      (x.eliminatesHomeHazards = .negated ∨ x.trafficSafetyAndChildSeat = .negated ∨
       x.preventsOutdoorDrowningAnimalHarm = .negated)) := by
  cases hg : x.isGuardian
  · simp [homeTrafficOutdoorSafety, checked, hg,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · simp [homeTrafficOutdoorSafety, checked, hg]
  · simp [homeTrafficOutdoorSafety, checked, hg]

/-! ## 第 19 条：涉及权益决定前听取意见 -/

/-- 第 19 条：作出与未成年人权益有关的决定前，须按年龄和智力状况听取意见并充分考虑真实意愿。 -/
@[legal_model] def guardianOpinionHearing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 19) "1"
       "未成年人的父母或者其他监护人应当根据未成年人的年龄和智力发展状况，在作出与未成年人权益有关的决定前，听取未成年人的意见，充分考虑其真实意愿。"
     methods := [.literal]
     conclusion := "监护人在作出涉未成年人权益决定前，须先听取意见并充分考虑其真实意愿，事后告知不能替代事前听取。"
     scopeNote := "与第 107 条第 2 款离婚抚养满 8 周岁刚性门槛不同，本条未设定固定周岁线，而依年龄和智力发展状况个案判断。"
     externalFacts := ["监护人身份、决定是否涉及未成年人权益、是否事前听取及充分考虑真实意愿。"] },
   fun isGuardian affectsRights heardBefore consideredWishes =>
     checked (isGuardian.and affectsRights) (heardBefore.and consideredWishes)⟩

theorem art19_prior_hearing_iff (g a h c : FactStatus) :
    (guardianOpinionHearing.expected g a h c = .established ↔
      g = .established ∧ a = .established ∧ h = .established ∧ c = .established) ∧
    (guardianOpinionHearing.expected g a h c = .negated ↔
      g = .established ∧ a = .established ∧ (h = .negated ∨ c = .negated)) := by
  cases g <;> cases a <;> cases h <;> cases c <;> decide

/-! ## 第 20 条：发现受侵害后的分级处置与报告 -/

/-- 第 20 条：一般侵害触发及时了解与保护措施，情况严重额外触发立即向有关部门报告义务。 -/
@[legal_model] def guardianHarmDiscoveryDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 20) "1"
       "未成年人的父母或者其他监护人发现未成年人身心健康受到侵害、疑似受到侵害或者其他合法权益受到侵犯的，应当及时了解情况并采取保护措施；情况严重的，应当立即向公安、民政、教育等部门报告。"
     methods := [.literal]
     conclusion := "一经发现受侵害、疑似受侵害或其他权益受损即须了解并保护；仅在“情况严重”时叠加立即向公安、民政、教育等部门报告的义务。"
     scopeNote := "本条报告义务主体为监护人，与第 11 条第 2 款国家机关及密切接触单位的强制报告分列；未履行的处置见第 118 条而非第 117 条。"
     externalFacts := ["监护人身份、发现侵害/疑似侵害/侵权事实及是否属于情况严重。"] },
   fun isGuardian discoveredHarm seriousCase =>
     (checked isGuardian discoveredHarm,
      checked isGuardian (discoveredHarm.and seriousCase))⟩

theorem art20_escalated_reporting_iff (g d s : FactStatus) :
    guardianHarmDiscoveryDuty.expected g d s = (.established, .established) ↔
      g = .established ∧ d = .established ∧ s = .established := by
  cases g <;> cases d <;> cases s <;> decide

/-! ## 第 23 条：委托照护后续告知、每周联系与异常干预 -/

/-- 第 23 条委托照护履行情况输入（`weeklyContactsMinor` 与 `weeklyContactsCaregiver` 为本周实际联系交流次数）。 -/
@[legal_model] structure DelegatedCareFollowupInput where
  isDelegatedGuardian : FactStatus
  writtenNoticeSchool : FactStatus
  writtenNoticeCommittee : FactStatus
  communicatesWithSchool : FactStatus
  weeklyContactsMinor : Option Nat
  weeklyContactsCaregiver : Option Nat
  givesEmotionalCare : FactStatus
  receivedAbnormalityNotice : FactStatus
  tookTimelyIntervention : FactStatus

/-- 第 23 条：前项核验第 1 款书面告知、每周至少与未成年人和被委托人各联系交流一次及亲情关爱；后项核验第 2 款异常通知后的及时干预。 -/
@[legal_model] def delegatedCareFollowup :
    LegalModel (DelegatedCareFollowupInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 23) "1"
       "未成年人的父母或者其他监护人应当及时将委托照护情况书面告知未成年人所在学校、幼儿园和实际居住地的居民委员会、村民委员会，加强和未成年人所在学校、幼儿园的沟通；与未成年人、被委托人至少每周联系和交流一次，了解未成年人的生活、学习、心理等情况，并给予未成年人亲情关爱。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 23) "2"
         "未成年人的父母或者其他监护人接到被委托人、居民委员会、村民委员会、学校、幼儿园等关于未成年人心理、行为异常的通知后，应当及时采取干预措施。",
        .relatedProvision, "第 2 款规定接到异常通知后的及时干预义务。"⟩]
     methods := [.literal]
     conclusion := "书面告知须同时覆盖学校/幼儿园与实际居住地居/村委会；每周联系须同时满足与未成年人 ≥ 1 次且与被委托人 ≥ 1 次；接到异常通知须及时干预。"
     scopeNote := "委托照护的触发条件与人选禁因见既有模块第 22 条；联系次数缺失时保持未决。"
     externalFacts := ["委托照护存续状态、书面告知对象、每周联系次数及异常通知与干预事实。"] },
   fun x =>
     let contactMinorOk : FactStatus := match x.weeklyContactsMinor with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (1 ≤ n))
     let contactCarerOk : FactStatus := match x.weeklyContactsCaregiver with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (1 ≤ n))
     let para1Ok :=
       x.writtenNoticeSchool.and
         (x.writtenNoticeCommittee.and
           (x.communicatesWithSchool.and
             (contactMinorOk.and (contactCarerOk.and x.givesEmotionalCare))))
     let para2Breach :=
       x.receivedAbnormalityNotice.and x.tookTimelyIntervention.not
     (checked x.isDelegatedGuardian para1Ok, checked x.isDelegatedGuardian para2Breach)⟩

theorem art23_weekly_contact_and_intervention_iff (m c : Nat) (x : DelegatedCareFollowupInput)
    (hg : x.isDelegatedGuardian = .established)
    (hm : x.weeklyContactsMinor = some m)
    (hc : x.weeklyContactsCaregiver = some c) :
    ((delegatedCareFollowup.expected x).1 = .established ↔
      x.writtenNoticeSchool = .established ∧ x.writtenNoticeCommittee = .established ∧
      x.communicatesWithSchool = .established ∧ 1 ≤ m ∧ 1 ≤ c ∧
      x.givesEmotionalCare = .established) ∧
    ((delegatedCareFollowup.expected x).1 = .negated ↔
      x.writtenNoticeSchool = .negated ∨ x.writtenNoticeCommittee = .negated ∨
      x.communicatesWithSchool = .negated ∨ ¬ (1 ≤ m) ∨ ¬ (1 ≤ c) ∨
      x.givesEmotionalCare = .negated) := by
  by_cases h1 : 1 ≤ m <;> by_cases h2 : 1 ≤ c <;>
    simp [delegatedCareFollowup, hg, hm, hc, checked, h1, h2,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.ofBool]

/-! ## 第 24 条：离婚抚养禁止抢夺藏匿与探望配合例外 -/

/-- 第 24 条父母离婚抚养与探望核验输入。 -/
@[legal_model] structure DivorceCustodyInput where
  parentsDivorcingOrDivorced : FactStatus
  childCanExpressWish : FactStatus
  heardChildOpinion : FactStatus
  snatchedOrHidChild : FactStatus
  lawfulVisitationWithoutDisruption : FactStatus
  visitationSuspendedByCourt : FactStatus

/-- 第 24 条：依次输出（1）未听取有表达能力未成年人意见的违背、（2）禁止抢夺藏匿触发、（3）直接抚养方配合探望义务（法院依法中止探望权除外）。 -/
@[legal_model] def divorceCustodyAndVisitation :
    LegalModel (DivorceCustodyInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 24) "1"
       "未成年人的父母离婚时，应当妥善处理未成年子女的抚养、教育、探望、财产等事宜，听取有表达意愿能力未成年人的意见。不得以抢夺、藏匿未成年子女等方式争夺抚养权。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 24) "2"
         "未成年人的父母离婚后，不直接抚养未成年子女的一方应当依照协议、人民法院判决或者调解确定的时间和方式，在不影响未成年人学习、生活的情况下探望未成年子女，直接抚养的一方应当配合，但被人民法院依法中止探望权的除外。",
        .relatedProvision, "第 2 款明确探望条件及人民法院依法中止探望权的法定例外。"⟩]
     methods := [.literal]
     conclusion := "禁止以抢夺、藏匿争夺抚养权无例外；直接抚养方的探望配合义务以依法探望、不影响学习生活且未被法院依法中止探望权为前提。"
     scopeNote := "仅判断本条三项规则的成立状态，中止探望权的实体审查标准另依《民法典》第 1086 条。"
     externalFacts := ["离婚事实、未成年人表达能力、抢夺藏匿事实、探望合规性及法院中止裁定。"] },
   fun x =>
     let opinionOmitted := checked x.parentsDivorcingOrDivorced
       (x.childCanExpressWish.and x.heardChildOpinion.not)
     let snatchBreach := checked x.parentsDivorcingOrDivorced x.snatchedOrHidChild
     let coopDuty := checked x.parentsDivorcingOrDivorced
       (x.lawfulVisitationWithoutDisruption.and x.visitationSuspendedByCourt.not)
     (opinionOmitted, snatchBreach, coopDuty)⟩

theorem art24_divorce_snatch_and_visitation_iff (x : DivorceCustodyInput)
    (hd : x.parentsDivorcingOrDivorced = .established) :
    (divorceCustodyAndVisitation.expected x).2.1 = x.snatchedOrHidChild ∧
    ((divorceCustodyAndVisitation.expected x).2.2 = .established ↔
      x.lawfulVisitationWithoutDisruption = .established ∧
      x.visitationSuspendedByCourt = .negated) ∧
    ((divorceCustodyAndVisitation.expected x).2.2 = .negated ↔
      x.lawfulVisitationWithoutDisruption = .negated ∨
      x.visitationSuspendedByCourt = .established) := by
  simp [divorceCustodyAndVisitation, hd, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

end CnLaw.Semantics.Social.MinorsProtectionLaw.FamilyProtection
