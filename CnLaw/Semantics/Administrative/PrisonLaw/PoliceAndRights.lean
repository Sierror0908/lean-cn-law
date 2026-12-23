import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国监狱法》监狱人民警察、罪犯权利义务与收监申诉补齐（第19–30、35、38、41–43条）

2026 年 4 月 30 日十四届全国人大常委会第二十二次会议修订，自 2026 年 11 月 1 日起施行
（全国目录 `cn_04_022`，官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/监狱法`）。

## 已建模条款与阅读导航
1. **第19–25条（监狱人民警察编设、九项职责、十四项禁令、警务督察国家赔偿与职业保障）**：
   - 第19条核定监狱长1人、政治委员1人、副监狱长及管理人员的人民警察身份；
   - 第22条明列9项法定职责，第23条明列14项禁止行为（供第117条法律责任直接衔接）；
   - 第24条区分警务督察监督与国家赔偿/补偿义务，第25条分列履职维护、反打击报复与不实举报澄清机制。
2. **第26–30条（罪犯权利保障、患病治疗、守纪教育与劳动义务、权利义务告知、法律援助转交）**：
   - 第26条区分人格尊严/人身安全/合法财产/辩护申诉控告检举等核心权利与其他未被依法剥夺限制的权利；
   - 第28条明确“有劳动能力的罪犯”才负劳动义务，无劳动能力者劳动义务明确否定。
3. **第35、38条（罪犯档案与羁押/未羁押分轨材料、不得携带子女服刑）**：
   - 补齐第三章第一节未建模的2条（其余第31–34、36–37条由主分支既有 `Prison.Intake` 覆盖）。
4. **第41–43条（五个工作日转递与告知延长、提请纠错三个月加三个月日历期、禁止打击报复性评价）**：
   - 第41条使用强 Kleene 三态公式精确刻画 5 个工作日基准与特殊情况延长不超过 5 个工作日（合计 10 个工作日）；
   - 第42条使用 `CnLaw.TimePeriod.Ymd.addMonthsClamped?` 精确计算三个自然月及延长不超过三个自然月（合计六个自然月），并就“自收到之日起”是否计入起算日并列登记两项 `.unverified` 候选解释，证出精确分歧域与 `DisagreeOn` 见证；
   - 补齐第三章第二节未建模的3条（第39–40条由 `Prison.Intake` 覆盖）。

## 共用计算口径与模型边界
- 全部事实输入使用三态 `FactStatus`，未知或无效公历日期严格失败关闭为 `.undetermined`。
- 全部规则均给出全称成立与否定双向充要定理。
-/

namespace CnLaw.Semantics.Administrative.PrisonLaw.PoliceAndRights

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod CnLaw.Interpretation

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


@[legal_auxiliary "精确自然月截止日比较助手（按排除起算日的对应日规则，无效日期失败关闭）"]
private def withinCalendarMonths (startDate actionDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid then .undetermined
  else if actionDate.lt startDate then .undetermined
  else
    match startDate.addMonthsClamped? months with
    | none => .undetermined
    | some deadline => FactStatus.ofBool (actionDate.le deadline)

@[legal_auxiliary "精确自然月成立充要引理"]
private theorem withinCalendarMonths_established_iff (s a : Ymd) (n : Nat) :
    withinCalendarMonths s a n = .established ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ d, s.addMonthsClamped? n = some d ∧ a.le d = true := by
  unfold withinCalendarMonths
  cases hs : s.valid <;> cases ha : a.valid <;> cases hlt : a.lt s
  all_goals try simp
  cases hm : s.addMonthsClamped? n <;> simp [ofBool_established_iff]

@[legal_auxiliary "精确自然月否定充要引理"]
private theorem withinCalendarMonths_negated_iff (s a : Ymd) (n : Nat) :
    withinCalendarMonths s a n = .negated ↔
      s.valid = true ∧ a.valid = true ∧ a.lt s = false ∧
      ∃ d, s.addMonthsClamped? n = some d ∧ a.le d = false := by
  unfold withinCalendarMonths
  cases hs : s.valid <;> cases ha : a.valid <;> cases hlt : a.lt s
  all_goals try simp
  cases hm : s.addMonthsClamped? n <;> simp [ofBool_negated_iff]

@[legal_auxiliary "精确自然月截止日比较助手（按计入起算日口径，供候选解释对照）"]
private def withinCalendarMonthsInclusive (startDate actionDate : Ymd) (months : Nat) : FactStatus :=
  if !startDate.valid || !actionDate.valid then .undetermined
  else if actionDate.lt startDate then .undetermined
  else
    match startDate.addMonthsInclusive? months with
    | none => .undetermined
    | some deadline => FactStatus.ofBool (actionDate.le deadline)

/-! ## 第19条：监狱领导职数、管理人员的人民警察身份与警力配置 -/

/-- 第19条编设与身份核查输入。 -/
@[legal_model] structure Art19StaffingFacts where
  wardenCount : Option Nat
  politicalCommissarCount : Option Nat
  hasNecessaryOrgansAndDeputies : FactStatus
  isPrisonManager : FactStatus
  hasPeoplesPoliceStatus : FactStatus
  staffingMatchesNeed : FactStatus
  deriving DecidableEq, Repr

/-- 第19条三输出：`(领导职数合规, 管理人员人民警察身份合规, 警力合理配置)`。 -/
@[legal_model] structure Art19StaffingResult where
  leadershipConfigValid : FactStatus
  managerPoliceStatusValid : FactStatus
  policeQuantityReasonable : FactStatus
  deriving DecidableEq, Repr

/-- 第19条：监狱设监狱长、政治委员各一人及副监狱长、工作机构，管理人员均为人民警察。 -/
@[legal_model] def art19StaffingModel : LegalModel (Art19StaffingFacts → Art19StaffingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 19) "1"
    "监狱设监狱长、政治委员各一人，副监狱长若干人，并根据实际需要设置必要的工作机构，配备其他监狱管理人员。").literalModel
    "监狱长与政治委员须各设1人（0人或2人以上均不符），监狱管理人员均具有人民警察身份，国家按需要合理确定警察数量。"
    "副监狱长“若干人”及工作机构必要性由外部事实核定。"
    (fun f =>
      let wOk : FactStatus := match f.wardenCount with | none => .undetermined | some n => .ofBool (n == 1)
      let cOk : FactStatus := match f.politicalCommissarCount with | none => .undetermined | some n => .ofBool (n == 1)
      { leadershipConfigValid := FactStatus.all [wOk, cOk, f.hasNecessaryOrgansAndDeputies]
        managerPoliceStatusValid := f.isPrisonManager.not.or f.hasPeoplesPoliceStatus
        policeQuantityReasonable := f.staffingMatchesNeed })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 19) "2" "监狱的管理人员是人民警察。监狱人民警察是人民警察的重要组成部分。")
         "第19条第2款规定监狱管理人员的人民警察身份。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 19) "3" "国家根据管理监狱、执行刑罚、改造罪犯需要，合理确定监狱人民警察数量。")
         "第19条第3款规定警力合理配置。"])

theorem art19_staffing_iff (f : Art19StaffingFacts) :
    ((art19StaffingModel.expected f).leadershipConfigValid = .established ↔
      f.wardenCount = some 1 ∧ f.politicalCommissarCount = some 1 ∧
      f.hasNecessaryOrgansAndDeputies = .established) ∧
    ((art19StaffingModel.expected f).leadershipConfigValid = .negated ↔
      (∃ n, f.wardenCount = some n ∧ n ≠ 1) ∨
      (∃ m, f.politicalCommissarCount = some m ∧ m ≠ 1) ∨
      f.hasNecessaryOrgansAndDeputies = .negated) ∧
    ((art19StaffingModel.expected f).managerPoliceStatusValid = .established ↔
      f.isPrisonManager = .negated ∨ f.hasPeoplesPoliceStatus = .established) ∧
    ((art19StaffingModel.expected f).managerPoliceStatusValid = .negated ↔
      f.isPrisonManager = .established ∧ f.hasPeoplesPoliceStatus = .negated) ∧
    ((art19StaffingModel.expected f).policeQuantityReasonable = .established ↔
      f.staffingMatchesNeed = .established) ∧
    ((art19StaffingModel.expected f).policeQuantityReasonable = .negated ↔
      f.staffingMatchesNeed = .negated) := by
  rcases f with ⟨wc, pc, dep, mgr, pol, qty⟩
  cases wc <;> cases pc <;>
    simp [art19StaffingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff,
      or_established_iff, FactStatus.or_eq_negated_iff,
      not_established_iff, not_negated_iff, ofBool_established_iff, ofBool_negated_iff]

/-! ## 第20条：监狱人民警察行为准则与依法履职受法律保护 -/

/-- 第20条核查输入。 -/
@[legal_model] structure Art20PoliceStandardFacts where
  loyalAndServePeople : FactStatus
  impartialAndDisciplined : FactStatus
  strictlyObeysConstitutionAndLaw : FactStatus
  isPrisonPolice : FactStatus
  performsExecutionOrReformLawfully : FactStatus
  deriving DecidableEq, Repr

/-- 第20条双输出：`(第1款纪律宪法标准符合, 第2款依法履职活动受法律保护)`。 -/
@[legal_model] structure Art20PoliceStandardResult where
  conductStandardMet : FactStatus
  lawfulActivityProtected : FactStatus
  deriving DecidableEq, Repr

/-- 第20条：分别核查监狱人民警察四项基本要求与依法履职受法律保护要件。 -/
@[legal_model] def art20PoliceStandardModel :
    LegalModel (Art20PoliceStandardFacts → Art20PoliceStandardResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 20) "1"
    "监狱人民警察应当对党忠诚、服务人民、执法公正、纪律严明，严格遵守宪法和法律。").literalModel
    "监狱人民警察须符合四项纪律作风要求并严格遵守宪法和法律；其依法管理监狱、执行刑罚、改造罪犯等活动受法律保护。"
    "违法履职不落入第2款受法律保护范围。"
    (fun f =>
      { conductStandardMet := FactStatus.all
          [f.loyalAndServePeople, f.impartialAndDisciplined, f.strictlyObeysConstitutionAndLaw]
        lawfulActivityProtected := f.isPrisonPolice.and f.performsExecutionOrReformLawfully })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 20) "2"
      "监狱人民警察依法管理监狱、执行刑罚、改造罪犯等活动，受法律保护。")
      "第20条第2款规定依法履职受法律保护。"])

theorem art20_police_standard_iff (f : Art20PoliceStandardFacts) :
    ((art20PoliceStandardModel.expected f).conductStandardMet = .established ↔
      f.loyalAndServePeople = .established ∧
      f.impartialAndDisciplined = .established ∧
      f.strictlyObeysConstitutionAndLaw = .established) ∧
    ((art20PoliceStandardModel.expected f).conductStandardMet = .negated ↔
      f.loyalAndServePeople = .negated ∨
      f.impartialAndDisciplined = .negated ∨
      f.strictlyObeysConstitutionAndLaw = .negated) ∧
    ((art20PoliceStandardModel.expected f).lawfulActivityProtected = .established ↔
      f.isPrisonPolice = .established ∧ f.performsExecutionOrReformLawfully = .established) ∧
    ((art20PoliceStandardModel.expected f).lawfulActivityProtected = .negated ↔
      f.isPrisonPolice = .negated ∨ f.performsExecutionOrReformLawfully = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art20PoliceStandardModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第21条：高素质队伍建设、有计划培训与职业保障 -/

/-- 第21条队伍建设核查输入。 -/
@[legal_model] structure Art21TrainingFacts where
  plannedTrainingConducted : FactStatus
  managementStrengthened : FactStatus
  supervisionStrengthened : FactStatus
  occupationalGuaranteeStrengthened : FactStatus
  deriving DecidableEq, Repr

/-- 第21条：核查监狱人民警察有计划培训与管理、监督、职业保障四项要求。 -/
@[legal_model] def art21TrainingModel : LegalModel (Art21TrainingFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 21) "1"
    "国家推进高素质监狱人民警察队伍建设。对监狱人民警察应当有计划地进行培训。有关部门应当加强对监狱人民警察的管理、监督、培训和职业保障。").literalModel
    "对监狱人民警察应当有计划开展培训，并加强管理、监督、培训和职业保障。"
    "具体培训课时与职业保障标准由配套规章另核。"
    (fun f => FactStatus.all
      [f.plannedTrainingConducted, f.managementStrengthened,
       f.supervisionStrengthened, f.occupationalGuaranteeStrengthened])

theorem art21_training_iff (f : Art21TrainingFacts) :
    (art21TrainingModel.expected f = .established ↔
      f.plannedTrainingConducted = .established ∧
      f.managementStrengthened = .established ∧
      f.supervisionStrengthened = .established ∧
      f.occupationalGuaranteeStrengthened = .established) ∧
    (art21TrainingModel.expected f = .negated ↔
      f.plannedTrainingConducted = .negated ∨
      f.managementStrengthened = .negated ∨
      f.supervisionStrengthened = .negated ∨
      f.occupationalGuaranteeStrengthened = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art21TrainingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第22条：监狱人民警察九项法定职责 -/

/-- 第22条明列的监狱人民警察九项法定职责。 -/
@[legal_model, legal_non_action] inductive PrisonPoliceDuty where
  | admitAndRelease
  | maintainOrderAndSecurity
  | superviseEducateAndManageLivingHealth
  | assessRewardAndPunish
  | proposeOutsideExecutionCommutationParole
  | handleAppealComplaintAccusation
  | preventStopAndInvestigatePrisonCrimes
  | escortPrisoners
  | otherLawPrescribedDuties
  deriving DecidableEq, Repr

@[legal_model] def art22PoliceDuties : LegalModel (List PrisonPoliceDuty) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 22) "1"
    "监狱人民警察依法履行下列职责：（一）收押和释放罪犯；（二）维护监管秩序与安全；（三）对罪犯进行监管和教育改造，管理罪犯的生活和卫生；（四）对罪犯改造表现进行考核、奖惩；（五）提出办理暂予监外执行、减刑、假释建议；（六）处理罪犯申诉、控告、检举；（七）预防、制止和侦查罪犯在监狱内的犯罪活动；（八）押解罪犯；（九）法律规定的其他职责。").literalModel
    "监狱人民警察依法履行九项法定职责；其中第（九）项须另有法律明文规定。"
    "各项职责具体程序与实体条件见后续专章。"
    [.admitAndRelease, .maintainOrderAndSecurity, .superviseEducateAndManageLivingHealth,
     .assessRewardAndPunish, .proposeOutsideExecutionCommutationParole,
     .handleAppealComplaintAccusation, .preventStopAndInvestigatePrisonCrimes,
     .escortPrisoners, .otherLawPrescribedDuties]

@[legal_model] def art22PoliceDutiesMap : EnumerationMapping art22PoliceDuties :=
  art22PoliceDuties.mapAtoms
    [("收押和释放罪犯", .admitAndRelease),
     ("维护监管秩序与安全", .maintainOrderAndSecurity),
     ("对罪犯进行监管和教育改造，管理罪犯的生活和卫生", .superviseEducateAndManageLivingHealth),
     ("对罪犯改造表现进行考核、奖惩", .assessRewardAndPunish),
     ("提出办理暂予监外执行、减刑、假释建议", .proposeOutsideExecutionCommutationParole),
     ("处理罪犯申诉、控告、检举", .handleAppealComplaintAccusation),
     ("预防、制止和侦查罪犯在监狱内的犯罪活动", .preventStopAndInvestigatePrisonCrimes),
     ("押解罪犯", .escortPrisoners),
     ("法律规定的其他职责", .otherLawPrescribedDuties)]

/-- 第22条履职权限核查输入。 -/
@[legal_model] structure Art22DutyFacts where
  isPrisonPolice : FactStatus
  duty : PrisonPoliceDuty
  hasOtherStatutoryBasis : FactStatus
  performedLawfully : FactStatus
  deriving DecidableEq, Repr

/-- 第22条：前八项为本法直接授权职责，第（九）项须另有法律规定依据，且均须依法履行。 -/
@[legal_model] def art22DutyAuthorityModel : LegalModel (Art22DutyFacts → FactStatus) :=
  art22PoliceDuties.withExpected
    (fun f =>
      let dutyBasis : FactStatus :=
        match f.duty with
        | .otherLawPrescribedDuties => f.hasOtherStatutoryBasis
        | _ => .established
      FactStatus.all [f.isPrisonPolice, dutyBasis, f.performedLawfully])

theorem art22_duty_authority_iff (f : Art22DutyFacts) :
    (art22DutyAuthorityModel.expected f = .established ↔
      f.isPrisonPolice = .established ∧
      f.performedLawfully = .established ∧
      (f.duty = .otherLawPrescribedDuties → f.hasOtherStatutoryBasis = .established)) ∧
    (art22DutyAuthorityModel.expected f = .negated ↔
      f.isPrisonPolice = .negated ∨
      f.performedLawfully = .negated ∨
      (f.duty = .otherLawPrescribedDuties ∧ f.hasOtherStatutoryBasis = .negated)) := by
  rcases f with ⟨pol, d, ob, law⟩
  cases d <;>
    simp [art22DutyAuthorityModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff, and_comm, or_comm]

/-! ## 第23条：监狱人民警察十四项禁止行为（直接衔接第117条法律责任） -/

/-- 第23条明列的监狱人民警察十四项禁止行为。 -/
@[legal_model, legal_non_action] inductive PrisonPoliceProhibitedAct where
  | releaseWithoutAuthOrNegligentEscape
  | tortureOrCorporalPunishmentOrAbuse
  | beatOrInstigateOrCondoneBeating
  | insultDignity
  | exploitPrisonerForPrivateGain
  | solicitAcceptOrEmbezzleProperty
  | unlawfullyPassLettersInfoOrItems
  | unlawfullyHandleAssessmentRewardPunishment
  | unlawfullyChangeExecutionVenue
  | unlawfullyProposeOutsideExecCommutationParole
  | unlawfullyUseRestraintsOrWeapons
  | unlawfullyDelegateSupervisionPower
  | leakSecretsOrPrivacyOrPersonalInfo
  | otherRuleViolatingConduct
  deriving DecidableEq, Repr

@[legal_model] def art23ProhibitedActs : LegalModel (List PrisonPoliceProhibitedAct) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 23) "1"
    "监狱人民警察不得有下列行为：（一）私放罪犯或者玩忽职守致使罪犯脱逃；（二）刑讯逼供或者体罚、虐待罪犯；（三）殴打、指使或者纵容他人殴打罪犯；（四）侮辱罪犯的人格尊严；（五）利用罪犯谋取私利；（六）索要、收受、侵占罪犯及其亲友的财物；（七）违反规定为罪犯传递信件、信息或者物品；（八）违反规定办理罪犯的考核、奖惩；（九）违反规定办理变更罪犯执行刑罚的场所；（十）违反规定提出办理暂予监外执行、减刑、假释建议；（十一）违反规定使用警械和武器；（十二）违反规定将监管罪犯的职权交予他人行使；（十三）泄露工作中知悉的国家秘密、商业秘密、个人隐私和个人信息；（十四）其他违反规定的行为。").literalModel
    "监狱人民警察严禁实施第（一）至（十四）项所列行为；触犯任一项即落入第117条第1款处分与刑责衔接范围。"
    "第（七）至（十二）项及第（十四）项以“违反规定”为前提，由外部规范核定。"
    [.releaseWithoutAuthOrNegligentEscape, .tortureOrCorporalPunishmentOrAbuse,
     .beatOrInstigateOrCondoneBeating, .insultDignity, .exploitPrisonerForPrivateGain,
     .solicitAcceptOrEmbezzleProperty, .unlawfullyPassLettersInfoOrItems,
     .unlawfullyHandleAssessmentRewardPunishment, .unlawfullyChangeExecutionVenue,
     .unlawfullyProposeOutsideExecCommutationParole, .unlawfullyUseRestraintsOrWeapons,
     .unlawfullyDelegateSupervisionPower, .leakSecretsOrPrivacyOrPersonalInfo,
     .otherRuleViolatingConduct]

@[legal_model] def art23ProhibitedActsMap : EnumerationMapping art23ProhibitedActs :=
  art23ProhibitedActs.mapAtoms
    [("私放罪犯或者玩忽职守致使罪犯脱逃", .releaseWithoutAuthOrNegligentEscape),
     ("刑讯逼供或者体罚、虐待罪犯", .tortureOrCorporalPunishmentOrAbuse),
     ("殴打、指使或者纵容他人殴打罪犯", .beatOrInstigateOrCondoneBeating),
     ("侮辱罪犯的人格尊严", .insultDignity),
     ("利用罪犯谋取私利", .exploitPrisonerForPrivateGain),
     ("索要、收受、侵占罪犯及其亲友的财物", .solicitAcceptOrEmbezzleProperty),
     ("违反规定为罪犯传递信件、信息或者物品", .unlawfullyPassLettersInfoOrItems),
     ("违反规定办理罪犯的考核、奖惩", .unlawfullyHandleAssessmentRewardPunishment),
     ("违反规定办理变更罪犯执行刑罚的场所", .unlawfullyChangeExecutionVenue),
     ("违反规定提出办理暂予监外执行、减刑、假释建议", .unlawfullyProposeOutsideExecCommutationParole),
     ("违反规定使用警械和武器", .unlawfullyUseRestraintsOrWeapons),
     ("违反规定将监管罪犯的职权交予他人行使", .unlawfullyDelegateSupervisionPower),
     ("泄露工作中知悉的国家秘密、商业秘密、个人隐私和个人信息", .leakSecretsOrPrivacyOrPersonalInfo),
     ("其他违反规定的行为", .otherRuleViolatingConduct)]

/-- 第23条违纪违法核查输入（供第117条直接调用）。 -/
@[legal_model] structure Art23ViolationFacts where
  isPrisonPolice : FactStatus
  act : PrisonPoliceProhibitedAct
  actCommitted : FactStatus
  violatesApplicableRules : FactStatus
  deriving DecidableEq, Repr

/-- 第23条：前六项及第（十三）项为绝对禁止行为，第（七）至（十二）项及第（十四）项须同时核定“违反规定”。 -/
@[legal_model] def art23ViolationModel : LegalModel (Art23ViolationFacts → FactStatus) :=
  art23ProhibitedActs.withExpected
    (fun f =>
      let ruleReq : FactStatus :=
        match f.act with
        | .releaseWithoutAuthOrNegligentEscape
        | .tortureOrCorporalPunishmentOrAbuse
        | .beatOrInstigateOrCondoneBeating
        | .insultDignity
        | .exploitPrisonerForPrivateGain
        | .solicitAcceptOrEmbezzleProperty
        | .leakSecretsOrPrivacyOrPersonalInfo => .established
        | .unlawfullyPassLettersInfoOrItems
        | .unlawfullyHandleAssessmentRewardPunishment
        | .unlawfullyChangeExecutionVenue
        | .unlawfullyProposeOutsideExecCommutationParole
        | .unlawfullyUseRestraintsOrWeapons
        | .unlawfullyDelegateSupervisionPower
        | .otherRuleViolatingConduct => f.violatesApplicableRules
      FactStatus.all [f.isPrisonPolice, f.actCommitted, ruleReq])

theorem art23_violation_iff (f : Art23ViolationFacts) :
    (art23ViolationModel.expected f = .established ↔
      f.isPrisonPolice = .established ∧
      f.actCommitted = .established ∧
      match f.act with
      | .releaseWithoutAuthOrNegligentEscape
      | .tortureOrCorporalPunishmentOrAbuse
      | .beatOrInstigateOrCondoneBeating
      | .insultDignity
      | .exploitPrisonerForPrivateGain
      | .solicitAcceptOrEmbezzleProperty
      | .leakSecretsOrPrivacyOrPersonalInfo => True
      | _ => f.violatesApplicableRules = .established) ∧
    (art23ViolationModel.expected f = .negated ↔
      f.isPrisonPolice = .negated ∨
      f.actCommitted = .negated ∨
      match f.act with
      | .releaseWithoutAuthOrNegligentEscape
      | .tortureOrCorporalPunishmentOrAbuse
      | .beatOrInstigateOrCondoneBeating
      | .insultDignity
      | .exploitPrisonerForPrivateGain
      | .solicitAcceptOrEmbezzleProperty
      | .leakSecretsOrPrivacyOrPersonalInfo => False
      | _ => f.violatesApplicableRules = .negated) := by
  rcases f with ⟨pol, act, com, vr⟩
  cases act <;>
    simp [art23ViolationModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第24条：警务督察制度与履职损害国家赔偿补偿 -/

/-- 第24条核查输入。 -/
@[legal_model] structure Art24InspectionAndCompFacts where
  isJusticeAdminInspection : FactStatus
  targetsPoliceLawOrDiscipline : FactStatus
  occurredInDutyPerformance : FactStatus
  harmedCitizenOrOrgLawfulRights : FactStatus
  meetsStateCompensationOrOtherLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第24条双输出：`(第1款警务督察适用, 第2款监狱应当依法给予赔偿或补偿)`。 -/
@[legal_model] structure Art24InspectionAndCompResult where
  policeInspectionApplicable : FactStatus
  prisonCompensationRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第24条：司法行政部门建立警务督察制度；警察履职损害公民组织合法权益的由监狱依法赔偿补偿。 -/
@[legal_model] def art24InspectionAndCompModel :
    LegalModel (Art24InspectionAndCompFacts → Art24InspectionAndCompResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 24) "1"
    "司法行政部门建立警务督察制度，对监狱人民警察执行法律、法规和遵守纪律的情况进行监督。").literalModel
    "司法行政部门通过警务督察监督警察执法守纪；警察履职造成公民或组织合法权益损害的，监狱依法承担赔偿或补偿责任。"
    "国家赔偿与行政补偿的具体要件及数额依国家赔偿法等法律另核。"
    (fun f =>
      { policeInspectionApplicable := f.isJusticeAdminInspection.and f.targetsPoliceLawOrDiscipline
        prisonCompensationRequired := FactStatus.all
          [f.occurredInDutyPerformance, f.harmedCitizenOrOrgLawfulRights, f.meetsStateCompensationOrOtherLaw] })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 24) "2"
      "监狱人民警察在履行职责过程中，对公民或者组织的合法权益造成损害的，监狱应当依照《中华人民共和国国家赔偿法》和其他有关法律、法规的规定给予赔偿、补偿。")
      "第24条第2款规定监狱赔偿补偿责任。"])

theorem art24_inspection_and_comp_iff (f : Art24InspectionAndCompFacts) :
    ((art24InspectionAndCompModel.expected f).policeInspectionApplicable = .established ↔
      f.isJusticeAdminInspection = .established ∧ f.targetsPoliceLawOrDiscipline = .established) ∧
    ((art24InspectionAndCompModel.expected f).policeInspectionApplicable = .negated ↔
      f.isJusticeAdminInspection = .negated ∨ f.targetsPoliceLawOrDiscipline = .negated) ∧
    ((art24InspectionAndCompModel.expected f).prisonCompensationRequired = .established ↔
      f.occurredInDutyPerformance = .established ∧
      f.harmedCitizenOrOrgLawfulRights = .established ∧
      f.meetsStateCompensationOrOtherLaw = .established) ∧
    ((art24InspectionAndCompModel.expected f).prisonCompensationRequired = .negated ↔
      f.occurredInDutyPerformance = .negated ∨
      f.harmedCitizenOrOrgLawfulRights = .negated ∨
      f.meetsStateCompensationOrOtherLaw = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art24InspectionAndCompModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第25条：监狱人民警察履职维护、反打击报复与不实举报澄清 -/

/-- 第25条核查输入。 -/
@[legal_model] structure Art25ProtectionFacts where
  lawfulDutyPerformance : FactStatus
  targetsPoliceOrCloseRelatives : FactStatus
  retaliationOrHarassmentAct : FactStatus
  sufferedFalseReportOrDefamation : FactStatus
  reputationDamaged : FactStatus
  deriving DecidableEq, Repr

/-- 第25条三输出：`(履职维护, 依法惩治打击报复, 及时澄清消除影响并追责)`。 -/
@[legal_model] structure Art25ProtectionResult where
  dutyMaintenanceRequired : FactStatus
  retaliationPunishable : FactStatus
  clarificationAndAccountabilityRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第25条：分三款独立刻画履职维护、对警察及近亲属违法打击报复惩治、不实举报澄清正名义务。 -/
@[legal_model] def art25ProtectionModel : LegalModel (Art25ProtectionFacts → Art25ProtectionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 25) "1" "监狱及其上级机关对监狱人民警察依法履行职责的行为予以维护。").literalModel
    "监狱及其上级机关维护警察依法履职；针对警察及近亲属的报复陷害等违法犯罪行为依法惩治；因依法履职遭不实举报诬告诽谤致名誉受损的须会同有关部门及时澄清、消除影响并追责。"
    "三款触发要件彼此独立，澄清义务须同时满足“因依法履职”“遭受不实举报/诬告陷害/侮辱诽谤”与“名誉受损”。"
    (fun f =>
      { dutyMaintenanceRequired := f.lawfulDutyPerformance
        retaliationPunishable := f.targetsPoliceOrCloseRelatives.and f.retaliationOrHarassmentAct
        clarificationAndAccountabilityRequired := FactStatus.all
          [f.lawfulDutyPerformance, f.sufferedFalseReportOrDefamation, f.reputationDamaged] })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 25) "2"
         "监狱人民警察的职业尊严和人身安全受法律保护。任何单位和个人不得对监狱人民警察及其近亲属打击报复。对监狱人民警察及其近亲属实施报复陷害、侮辱诽谤、暴力侵害、威胁恐吓、滋事骚扰等违法犯罪行为的，应当依法惩治。")
         "第25条第2款禁止打击报复并规定依法惩治。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 25) "3"
         "监狱人民警察因依法履行职责遭受不实举报、诬告陷害、侮辱诽谤，致使名誉受到损害的，监狱及其上级机关应当会同有关部门及时澄清事实，消除不良影响，并依法追究有关单位和个人责任。")
         "第25条第3款规定及时澄清事实、消除不良影响并追责。"])

theorem art25_protection_iff (f : Art25ProtectionFacts) :
    ((art25ProtectionModel.expected f).dutyMaintenanceRequired = .established ↔
      f.lawfulDutyPerformance = .established) ∧
    ((art25ProtectionModel.expected f).dutyMaintenanceRequired = .negated ↔
      f.lawfulDutyPerformance = .negated) ∧
    ((art25ProtectionModel.expected f).retaliationPunishable = .established ↔
      f.targetsPoliceOrCloseRelatives = .established ∧ f.retaliationOrHarassmentAct = .established) ∧
    ((art25ProtectionModel.expected f).retaliationPunishable = .negated ↔
      f.targetsPoliceOrCloseRelatives = .negated ∨ f.retaliationOrHarassmentAct = .negated) ∧
    ((art25ProtectionModel.expected f).clarificationAndAccountabilityRequired = .established ↔
      f.lawfulDutyPerformance = .established ∧
      f.sufferedFalseReportOrDefamation = .established ∧
      f.reputationDamaged = .established) ∧
    ((art25ProtectionModel.expected f).clarificationAndAccountabilityRequired = .negated ↔
      f.lawfulDutyPerformance = .negated ∨
      f.sufferedFalseReportOrDefamation = .negated ∨
      f.reputationDamaged = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art25ProtectionModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第26条：罪犯服刑期间依法享有的权利不受侵犯 -/

/-- 第26条第2款明列的罪犯受保护权利类别。 -/
@[legal_model, legal_non_action] inductive PrisonerRightKind where
  | humanDignity
  | personalSafety
  | lawfulProperty
  | defenseAppealComplaintAccusation
  | otherNonDeprivedRight
  deriving DecidableEq, Repr

@[legal_model] def art26PrisonerRights : LegalModel (List PrisonerRightKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 26) "2"
    "罪犯的人格尊严不受侵犯，其人身安全、合法财产和辩护、申诉、控告、检举以及其他未被依法剥夺或者限制的权利不受侵犯。").literalModel
    "罪犯人格尊严、人身安全、合法财产、辩护申诉控告检举权无条件受保护，其他权利以未被依法剥夺或限制为保护前提。"
    "第1款概括宣示监狱保障职责，第2款具体分列核心权利与其余未被剥夺限制权利。"
    [.humanDignity, .personalSafety, .lawfulProperty,
     .defenseAppealComplaintAccusation, .otherNonDeprivedRight]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 26) "1" "监狱应当保障罪犯在服刑期间依法享有的权利不受侵犯。")
      "第26条第1款规定监狱的权利保障义务。"])

@[legal_model] def art26PrisonerRightsMap : EnumerationMapping art26PrisonerRights :=
  art26PrisonerRights.mapAtoms
    [("人格尊严", .humanDignity),
     ("人身安全", .personalSafety),
     ("合法财产", .lawfulProperty),
     ("辩护、申诉、控告、检举", .defenseAppealComplaintAccusation),
     ("其他未被依法剥夺或者限制的权利", .otherNonDeprivedRight)]

/-- 第26条权利保护核查输入。 -/
@[legal_model] structure Art26RightFacts where
  isServingSentenceInPrison : FactStatus
  rightKind : PrisonerRightKind
  lawfullyDeprivedOrRestricted : FactStatus
  deriving DecidableEq, Repr

/-- 第26条：前四类核心权利不受“剥夺/限制”削减，第五类权利须未被依法剥夺或限制。 -/
@[legal_model] def art26RightProtectionModel : LegalModel (Art26RightFacts → FactStatus) :=
  art26PrisonerRights.withExpected
    (fun f =>
      match f.rightKind with
      | .otherNonDeprivedRight => f.isServingSentenceInPrison.and f.lawfullyDeprivedOrRestricted.not
      | _ => f.isServingSentenceInPrison)

theorem art26_right_protection_iff (f : Art26RightFacts) :
    (art26RightProtectionModel.expected f = .established ↔
      f.isServingSentenceInPrison = .established ∧
      (f.rightKind = .otherNonDeprivedRight → f.lawfullyDeprivedOrRestricted = .negated)) ∧
    (art26RightProtectionModel.expected f = .negated ↔
      f.isServingSentenceInPrison = .negated ∨
      (f.rightKind = .otherNonDeprivedRight ∧ f.lawfullyDeprivedOrRestricted = .established)) := by
  rcases f with ⟨srv, rk, dep⟩
  cases rk <;>
    simp [art26RightProtectionModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff, and_negated_iff,
      not_established_iff, not_negated_iff]

/-! ## 第27条：生命健康保障与患病治疗义务 -/

/-- 第27条核查输入。 -/
@[legal_model] structure Art27HealthFacts where
  isPrisonerInCustody : FactStatus
  foundIll : FactStatus
  deriving DecidableEq, Repr

/-- 第27条双输出：`(生命健康依法受保障, 应当按规定给予治疗)`。 -/
@[legal_model] structure Art27HealthResult where
  lifeAndHealthProtected : FactStatus
  treatmentRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第27条：在押罪犯生命健康受保障，发现患病的应当按规定给予治疗。 -/
@[legal_model] def art27HealthModel : LegalModel (Art27HealthFacts → Art27HealthResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 27) "1" "监狱依法保障罪犯的生命健康，发现罪犯患病的，应当按照规定给予治疗。").literalModel
    "在押罪犯生命健康受依法保障；发现患病时触发按规定治疗义务。"
    "具体医疗保障目录衔接第79条。"
    (fun f =>
      { lifeAndHealthProtected := f.isPrisonerInCustody
        treatmentRequired := f.isPrisonerInCustody.and f.foundIll })

theorem art27_health_iff (f : Art27HealthFacts) :
    ((art27HealthModel.expected f).lifeAndHealthProtected = .established ↔
      f.isPrisonerInCustody = .established) ∧
    ((art27HealthModel.expected f).lifeAndHealthProtected = .negated ↔
      f.isPrisonerInCustody = .negated) ∧
    ((art27HealthModel.expected f).treatmentRequired = .established ↔
      f.isPrisonerInCustody = .established ∧ f.foundIll = .established) ∧
    ((art27HealthModel.expected f).treatmentRequired = .negated ↔
      f.isPrisonerInCustody = .negated ∨ f.foundIll = .negated) := by
  rcases f with ⟨c, i⟩
  simp [art27HealthModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第28条：罪犯守纪接受教育义务与有劳动能力者劳动义务 -/

/-- 第28条核查输入。 -/
@[legal_model] structure Art28PrisonerDutyFacts where
  isPrisoner : FactStatus
  hasLaborCapacity : FactStatus
  deriving DecidableEq, Repr

/-- 第28条双输出：`(必须守法守纪服从管理接受教育, 应当参加劳动)`。 -/
@[legal_model] structure Art28PrisonerDutyResult where
  disciplineAndEducationRequired : FactStatus
  laborParticipationRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第28条：守纪服管与接受教育适用于全部罪犯；参加劳动仅适用于“有劳动能力的罪犯”。 -/
@[legal_model] def art28PrisonerDutyModel :
    LegalModel (Art28PrisonerDutyFacts → Art28PrisonerDutyResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 28) "1" "罪犯必须严格遵守法律、法规和监规纪律，服从管理，接受教育。").literalModel
    "全体罪犯必须遵守法律法规和监规纪律、服从管理、接受教育；劳动义务仅针对有劳动能力的罪犯，无劳动能力者不负劳动义务。"
    "劳动能力须经外部医学或专业核定，未核定时劳动义务保持未定。"
    (fun f =>
      { disciplineAndEducationRequired := f.isPrisoner
        laborParticipationRequired := f.isPrisoner.and f.hasLaborCapacity })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 28) "2" "有劳动能力的罪犯，应当参加劳动。")
      "第28条第2款将劳动义务限定于有劳动能力的罪犯。"])

theorem art28_prisoner_duty_iff (f : Art28PrisonerDutyFacts) :
    ((art28PrisonerDutyModel.expected f).disciplineAndEducationRequired = .established ↔
      f.isPrisoner = .established) ∧
    ((art28PrisonerDutyModel.expected f).disciplineAndEducationRequired = .negated ↔
      f.isPrisoner = .negated) ∧
    ((art28PrisonerDutyModel.expected f).laborParticipationRequired = .established ↔
      f.isPrisoner = .established ∧ f.hasLaborCapacity = .established) ∧
    ((art28PrisonerDutyModel.expected f).laborParticipationRequired = .negated ↔
      f.isPrisoner = .negated ∨ f.hasLaborCapacity = .negated) := by
  rcases f with ⟨p, c⟩
  simp [art28PrisonerDutyModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第29条：收监后权利义务告知义务 -/

/-- 第29条核查输入。 -/
@[legal_model] structure Art29RightsNoticeFacts where
  admittedToPrison : FactStatus
  informedLawfulRights : FactStatus
  informedMandatoryDuties : FactStatus
  deriving DecidableEq, Repr

/-- 第29条双输出：`(触发告知义务, 告知义务履行完毕)`。 -/
@[legal_model] structure Art29RightsNoticeResult where
  noticeDutyTriggered : FactStatus
  noticeFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第29条：罪犯收监后，监狱应当一并告知其依法享有的权利和必须履行的义务。 -/
@[legal_model] def art29RightsNoticeModel :
    LegalModel (Art29RightsNoticeFacts → Art29RightsNoticeResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 29) "1" "罪犯收监后，监狱应当告知其依法享有的权利和必须履行的义务。").literalModel
    "罪犯收监后触发告知义务，仅告知权利或仅告知义务均不构成完整履行。"
    "具体告知方式（书面/口头及签收）由配套规定另核。"
    (fun f =>
      { noticeDutyTriggered := f.admittedToPrison
        noticeFulfilled := FactStatus.all [f.admittedToPrison, f.informedLawfulRights, f.informedMandatoryDuties] })

theorem art29_rights_notice_iff (f : Art29RightsNoticeFacts) :
    ((art29RightsNoticeModel.expected f).noticeDutyTriggered = .established ↔
      f.admittedToPrison = .established) ∧
    ((art29RightsNoticeModel.expected f).noticeDutyTriggered = .negated ↔
      f.admittedToPrison = .negated) ∧
    ((art29RightsNoticeModel.expected f).noticeFulfilled = .established ↔
      f.admittedToPrison = .established ∧
      f.informedLawfulRights = .established ∧
      f.informedMandatoryDuties = .established) ∧
    ((art29RightsNoticeModel.expected f).noticeFulfilled = .negated ↔
      f.admittedToPrison = .negated ∨
      f.informedLawfulRights = .negated ∨
      f.informedMandatoryDuties = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art29RightsNoticeModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第30条：法律援助申请及时转交义务 -/

/-- 第30条核查输入。 -/
@[legal_model] structure Art30LegalAidFacts where
  isPrisoner : FactStatus
  lawfullySubmittedLegalAidApplication : FactStatus
  forwardedTimelyPerRules : FactStatus
  deriving DecidableEq, Repr

/-- 第30条双输出：`(触发转交义务, 依法及时转交履行)`。 -/
@[legal_model] structure Art30LegalAidResult where
  forwardingRequired : FactStatus
  forwardingCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第30条：罪犯依法提出法律援助申请的，监狱应当按照规定及时转交法律援助机构。 -/
@[legal_model] def art30LegalAidModel : LegalModel (Art30LegalAidFacts → Art30LegalAidResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 30) "1" "罪犯依法提出法律援助申请的，监狱应当按照规定将申请及时转交法律援助机构。").literalModel
    "罪犯依法提出法律援助申请即触发监狱按规定及时转交法律援助机构的义务，监狱无权实体驳回法律援助申请。"
    "具体转交时限参照法律援助法及司法部配套规定另核。"
    (fun f =>
      let req := f.isPrisoner.and f.lawfullySubmittedLegalAidApplication
      { forwardingRequired := req
        forwardingCompliant := req.and f.forwardedTimelyPerRules })

theorem art30_legal_aid_iff (f : Art30LegalAidFacts) :
    ((art30LegalAidModel.expected f).forwardingRequired = .established ↔
      f.isPrisoner = .established ∧ f.lawfullySubmittedLegalAidApplication = .established) ∧
    ((art30LegalAidModel.expected f).forwardingRequired = .negated ↔
      f.isPrisoner = .negated ∨ f.lawfullySubmittedLegalAidApplication = .negated) ∧
    ((art30LegalAidModel.expected f).forwardingCompliant = .established ↔
      f.isPrisoner = .established ∧
      f.lawfullySubmittedLegalAidApplication = .established ∧
      f.forwardedTimelyPerRules = .established) ∧
    ((art30LegalAidModel.expected f).forwardingCompliant = .negated ↔
      f.isPrisoner = .negated ∨
      f.lawfullySubmittedLegalAidApplication = .negated ∨
      f.forwardedTimelyPerRules = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art30LegalAidModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, and_assoc, or_assoc]

/-! ## 第35条：罪犯档案建立与收监前羁押/未羁押分轨送交材料 -/

/-- 第35条核查输入。 -/
@[legal_model] structure Art35DossierFacts where
  dossierEstablishedAndSafeguarded : FactStatus
  detainedInDetentionCentreBeforeAdmission : FactStatus
  detentionPerformanceAndHealthArchiveDelivered : FactStatus
  healthCheckMaterialsDelivered : FactStatus
  deriving DecidableEq, Repr

/-- 第35条三输出：`(第1款档案管理合规, 须送交看守所羁押表现及健康档案, 交付随送材料合规)`。 -/
@[legal_model] structure Art35DossierResult where
  prisonDossierCompliant : FactStatus
  detentionCentreRecordsRequired : FactStatus
  handoverRecordsCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第35条：收监前在看守所羁押者须送交羁押表现、健康档案等；未羁押者须送交健康检查等材料。 -/
@[legal_model] def art35DossierModel : LegalModel (Art35DossierFacts → Art35DossierResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 35) "2"
    "罪犯收监前在看守所羁押的，公安机关送交罪犯时，应当将罪犯在看守所的羁押表现、健康档案等有关材料送交监狱；送交前未被羁押的罪犯，应当将健康检查等有关材料送交监狱。").literalModel
    "监狱须建立并安全保管罪犯档案；送交时依收监前是否曾在看守所羁押分轨核验羁押表现与健康档案或健康检查材料。"
    "是否羁押未核定时，分轨随送材料合规性保持未定；国家安全机关负责送交时依第36条准用本条。"
    (fun f =>
      let handoverOk : FactStatus :=
        match f.detainedInDetentionCentreBeforeAdmission with
        | .established => f.detentionPerformanceAndHealthArchiveDelivered
        | .negated => f.healthCheckMaterialsDelivered
        | .undetermined => .undetermined
      { prisonDossierCompliant := f.dossierEstablishedAndSafeguarded
        detentionCentreRecordsRequired := f.detainedInDetentionCentreBeforeAdmission
        handoverRecordsCompliant := handoverOk })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 35) "1" "监狱应当建立罪犯档案，做好有关材料的收集归档和安全保管工作。")
      "第35条第1款规定监狱建立并安全保管罪犯档案。"])

theorem art35_dossier_iff (f : Art35DossierFacts) :
    ((art35DossierModel.expected f).prisonDossierCompliant = .established ↔
      f.dossierEstablishedAndSafeguarded = .established) ∧
    ((art35DossierModel.expected f).prisonDossierCompliant = .negated ↔
      f.dossierEstablishedAndSafeguarded = .negated) ∧
    ((art35DossierModel.expected f).detentionCentreRecordsRequired = .established ↔
      f.detainedInDetentionCentreBeforeAdmission = .established) ∧
    ((art35DossierModel.expected f).detentionCentreRecordsRequired = .negated ↔
      f.detainedInDetentionCentreBeforeAdmission = .negated) ∧
    ((art35DossierModel.expected f).handoverRecordsCompliant = .established ↔
      (f.detainedInDetentionCentreBeforeAdmission = .established ∧
       f.detentionPerformanceAndHealthArchiveDelivered = .established) ∨
      (f.detainedInDetentionCentreBeforeAdmission = .negated ∧
       f.healthCheckMaterialsDelivered = .established)) ∧
    ((art35DossierModel.expected f).handoverRecordsCompliant = .negated ↔
      (f.detainedInDetentionCentreBeforeAdmission = .established ∧
       f.detentionPerformanceAndHealthArchiveDelivered = .negated) ∨
      (f.detainedInDetentionCentreBeforeAdmission = .negated ∧
       f.healthCheckMaterialsDelivered = .negated)) := by
  rcases f with ⟨a, det, d1, d2⟩
  cases det <;>
    simp [art35DossierModel, LawSource.SourceText.literalModel, LegalModel.literal]

/-! ## 第38条：罪犯不得携带子女在监狱内服刑 -/

/-- 第38条核查输入。 -/
@[legal_model] structure Art38NoChildFacts where
  isPrisoner : FactStatus
  bringsChildIntoPrisonToServe : FactStatus
  deriving DecidableEq, Repr

/-- 第38条：罪犯不得携带子女在监狱内服刑（无例外禁止性规定）。 -/
@[legal_model] def art38NoChildModel : LegalModel (Art38NoChildFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 38) "1" "罪犯不得携带子女在监狱内服刑。").literalModel
    "罪犯携带子女在监狱内服刑绝对禁止，不因子女年龄或监护情况例外放行（怀孕/哺乳期妇女另依暂予监外执行条款处理）。"
    "仅判定禁止行为是否构成，不涉及子女监护安置安排。"
    (fun f => f.isPrisoner.and f.bringsChildIntoPrisonToServe)

theorem art38_no_child_iff (f : Art38NoChildFacts) :
    (art38NoChildModel.expected f = .established ↔
      f.isPrisoner = .established ∧ f.bringsChildIntoPrisonToServe = .established) ∧
    (art38NoChildModel.expected f = .negated ↔
      f.isPrisoner = .negated ∨ f.bringsChildIntoPrisonToServe = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art38NoChildModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第41条：申诉控告检举材料五个工作日转递与告知（含特殊情况延长上限） -/

/-- 第41条核查输入。 -/
@[legal_model] structure Art41ForwardingFacts where
  needsForwardingToOtherOrgan : FactStatus
  withheldByPrison : FactStatus
  forwardElapsedWorkdays : Option Nat
  forwardedToOtherOrgan : FactStatus
  noticeElapsedWorkdays : Option Nat
  specialCircumstanceNeedsExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第41条双输出：`(第1款转递合规且未扣压, 第2款转递后告知罪犯合限)`。 -/
@[legal_model] structure Art41ForwardingResult where
  forwardingCompliant : FactStatus
  prisonerNoticeCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第41条：五个工作日以内转递不得扣压；转递后五个工作日以内告知，特殊情况延长不超过五个工作日（合计≤10个工作日，含本数）。 -/
@[legal_model] def art41ForwardingModel :
    LegalModel (Art41ForwardingFacts → Art41ForwardingResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 41) "1"
    "监狱收到罪犯的申诉、控告、检举材料后，需要转送其他机关处理的，应当在五个工作日以内转递，不得扣压。").literalModel
    "需转送其他机关的材料须在5个工作日以内（含第5个工作日）转递且不得扣压；转递后须在5个工作日以内告知罪犯，有特殊情况需要延长的延长时间不超过5个工作日（即至迟第10个工作日，含本数）。"
    "6至10个工作日内若特殊情况未核定则保持 `.undetermined`；5个工作日以内即使特殊情况未核定仍直接成立，超过10个工作日即使特殊情况未核定仍直接否定。"
    (fun f =>
      let fwdTimely : FactStatus :=
        match f.forwardElapsedWorkdays with
        | none => .undetermined
        | some d => .ofBool (decide (d ≤ 5))
      let noticeBase : FactStatus :=
        match f.noticeElapsedWorkdays with
        | none => .undetermined
        | some d => .ofBool (decide (d ≤ 5))
      let noticeExt : FactStatus :=
        match f.noticeElapsedWorkdays with
        | none => .undetermined
        | some d => .ofBool (decide (d ≤ 10))
      let noticeTimely := noticeBase.or (f.specialCircumstanceNeedsExtension.and noticeExt)
      { forwardingCompliant := FactStatus.all
          [f.needsForwardingToOtherOrgan, f.withheldByPrison.not, fwdTimely]
        prisonerNoticeCompliant := f.forwardedToOtherOrgan.and noticeTimely })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 41) "2"
      "监狱转递申诉、控告、检举材料后，应当在五个工作日以内告知罪犯。有特殊情况需要延长的，延长时间不超过五个工作日。")
      "第41条第2款规定转递后五个工作日告知及特殊情况延长上限五个工作日。"])

theorem art41_forwarding_iff (f : Art41ForwardingFacts) :
    ((art41ForwardingModel.expected f).forwardingCompliant = .established ↔
      f.needsForwardingToOtherOrgan = .established ∧
      f.withheldByPrison = .negated ∧
      ∃ d, f.forwardElapsedWorkdays = some d ∧ d ≤ 5) ∧
    ((art41ForwardingModel.expected f).forwardingCompliant = .negated ↔
      f.needsForwardingToOtherOrgan = .negated ∨
      f.withheldByPrison = .established ∨
      ∃ d, f.forwardElapsedWorkdays = some d ∧ 5 < d) ∧
    ((art41ForwardingModel.expected f).prisonerNoticeCompliant = .established ↔
      f.forwardedToOtherOrgan = .established ∧
      ∃ d, f.noticeElapsedWorkdays = some d ∧
        (d ≤ 5 ∨ (f.specialCircumstanceNeedsExtension = .established ∧ d ≤ 10))) ∧
    ((art41ForwardingModel.expected f).prisonerNoticeCompliant = .negated ↔
      f.forwardedToOtherOrgan = .negated ∨
      ∃ d, f.noticeElapsedWorkdays = some d ∧
        (10 < d ∨ (5 < d ∧ f.specialCircumstanceNeedsExtension = .negated))) := by
  rcases f with ⟨need, wh, fd, fwded, nd, ext⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases fd with
    | none =>
      simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
        FactStatus.and_eq_established_iff]
    | some d =>
      simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
        FactStatus.and_eq_established_iff, not_established_iff, ofBool_established_iff]
  · cases fd with
    | none =>
      simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
        and_negated_iff, not_negated_iff]
    | some d =>
      simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
        and_negated_iff, not_negated_iff, ofBool_negated_iff]
  · cases nd with
    | none =>
      cases ext <;>
        simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff,
          or_established_iff]
    | some d =>
      simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff,
        or_established_iff, ofBool_established_iff]
  · cases nd with
    | none =>
      cases ext <;>
        simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, and_negated_iff,
          FactStatus.or_eq_negated_iff]
    | some d =>
      by_cases h5 : d ≤ 5
      · have h10 : d ≤ 10 := by omega
        have hn5 : ¬ (5 < d) := by omega
        have hn10 : ¬ (10 < d) := by omega
        simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, h5, h10, hn5, hn10,
          and_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.ofBool]
      · by_cases h10 : d ≤ 10
        · have hg5 : 5 < d := by omega
          have hn10 : ¬ (10 < d) := by omega
          cases ext <;>
            simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, h5, h10, hg5, hn10,
              and_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.ofBool]
        · have hg10 : 10 < d := by omega
          cases ext <;>
            simp [art41ForwardingModel, LawSource.SourceText.literalModel, LegalModel.literal, h5, h10, hg10,
              and_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.ofBool]

/-! ## 第42条：判决裁定决定可能错误之提请处理与三个月加三个月日历期 -/

/-- 第42条核查输入（使用精确公历 `Ymd`，禁止固定90/180天近似）。 -/
@[legal_model] structure Art42ErrorReferralFacts where
  believesDecisionMayBeErroneous : FactStatus
  referredToProcuratorateOrSentencingCourt : FactStatus
  receiptDate : Ymd
  noticeDate : Ymd
  complexOrSpecialNeedsExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第42条双输出：`(触发提请处理义务, 检法在三个月或延长后六个月内通知监狱合限)`。 -/
@[legal_model] structure Art42ErrorReferralResult where
  referralRequired : FactStatus
  organNoticeTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第42条：收到提请处理意见书之日起三个月以内通知监狱；案情复杂或情况特殊需要延长的，延长时间不超过三个月（合计六个月，用精确公历月计算）。 -/
@[legal_model] def art42ErrorReferralModel :
    LegalModel (Art42ErrorReferralFacts → Art42ErrorReferralResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 42) "1"
    "监狱在执行刑罚过程中，认为判决、裁定、决定可能有错误的，应当提请人民检察院或者作出生效裁判的人民法院处理，人民检察院或者作出生效裁判的人民法院应当自收到监狱提请处理意见书之日起三个月以内将处理结果通知监狱。案情复杂或者情况特殊需要延长的，延长时间不超过三个月。").literalModel
    "监狱认为判决裁定决定可能有错误时须提请检察院或原生效裁判法院处理；检法自收到意见书之日起3个自然月以内通知，案情复杂或情况特殊延长不超过3个自然月（合计6个自然月）。"
    "主模型按刑事诉讼法期间通则排除起算日（`addMonthsClamped?`）；计入起算日读法另列为待复核候选解释。"
    (fun f =>
      let m3 := withinCalendarMonths f.receiptDate f.noticeDate 3
      let m6 := withinCalendarMonths f.receiptDate f.noticeDate 6
      let timely := m3.or (f.complexOrSpecialNeedsExtension.and m6)
      { referralRequired := f.believesDecisionMayBeErroneous
        organNoticeTimely := f.referredToProcuratorateOrSentencingCourt.and timely })
    (assumptions := ["主模型按《刑事诉讼法》期间开始的日不算在期间以内的规则使用 `Ymd.addMonthsClamped?`，法定节假日顺延由外部核定。"])
    (externalFacts := ["是否可能错误、是否提请有权机关、收件日与通知日、是否案情复杂或情况特殊需要延长。"])

theorem art42_error_referral_iff (f : Art42ErrorReferralFacts) :
    ((art42ErrorReferralModel.expected f).referralRequired = .established ↔
      f.believesDecisionMayBeErroneous = .established) ∧
    ((art42ErrorReferralModel.expected f).referralRequired = .negated ↔
      f.believesDecisionMayBeErroneous = .negated) ∧
    ((art42ErrorReferralModel.expected f).organNoticeTimely = .established ↔
      f.referredToProcuratorateOrSentencingCourt = .established ∧
      f.receiptDate.valid = true ∧ f.noticeDate.valid = true ∧
      f.noticeDate.lt f.receiptDate = false ∧
      ((∃ d3, f.receiptDate.addMonthsClamped? 3 = some d3 ∧ f.noticeDate.le d3 = true) ∨
       (f.complexOrSpecialNeedsExtension = .established ∧
        ∃ d6, f.receiptDate.addMonthsClamped? 6 = some d6 ∧ f.noticeDate.le d6 = true))) ∧
    ((art42ErrorReferralModel.expected f).organNoticeTimely = .negated ↔
      f.referredToProcuratorateOrSentencingCourt = .negated ∨
      (f.receiptDate.valid = true ∧ f.noticeDate.valid = true ∧
       f.noticeDate.lt f.receiptDate = false ∧
       (∃ d3, f.receiptDate.addMonthsClamped? 3 = some d3 ∧ f.noticeDate.le d3 = false) ∧
       (f.complexOrSpecialNeedsExtension = .negated ∨
        ∃ d6, f.receiptDate.addMonthsClamped? 6 = some d6 ∧ f.noticeDate.le d6 = false))) := by
  rcases f with ⟨err, ref, rd, nd, ext⟩
  refine ⟨by rfl, by rfl, ?_, ?_⟩
  · simp [art42ErrorReferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, or_established_iff, withinCalendarMonths_established_iff]
    cases rd.valid <;> cases nd.valid <;> cases nd.lt rd <;> simp
  · simp [art42ErrorReferralModel, LawSource.SourceText.literalModel, LegalModel.literal,
      and_negated_iff, FactStatus.or_eq_negated_iff, withinCalendarMonths_negated_iff]
    cases rd.valid <;> cases nd.valid <;> cases nd.lt rd <;> simp

/-- 第42条“自收到之日起三个月以内”起算日口径对照：候选解释1（排除起算日，对应日届满）。 -/
@[legal_model] def art42StartDayExcludedCandidate : Candidate (Ymd × Ymd) where
  id := "prison_art42_start_day_excluded"
  provisionId := "cn_04_022#art42"
  methods := [.systematic]
  basis := { kind := .statutoryText, sourceTitle := "监狱法第42条结合刑诉法期间排除起算日通则", effectiveDate := some 20261101 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => withinCalendarMonths p.1 p.2 3 = .established

/-- 第42条“自收到之日起三个月以内”起算日口径对照：候选解释2（计入起算日，对应日前一日届满）。 -/
@[legal_model] def art42StartDayIncludedCandidate : Candidate (Ymd × Ymd) where
  id := "prison_art42_start_day_included"
  provisionId := "cn_04_022#art42"
  methods := [.literal]
  basis := { kind := .statutoryText, sourceTitle := "监狱法第42条“自……之日起”含起算日字面读法", effectiveDate := some 20261101 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => withinCalendarMonthsInclusive p.1 p.2 3 = .established

/-- 第42条起算日双候选解释绑定入口。 -/
@[legal_model] def art42StartDayCandidatesModel : LegalModel (Candidate (Ymd × Ymd) × Candidate (Ymd × Ymd)) :=
  art42ErrorReferralModel.withExpected (art42StartDayExcludedCandidate, art42StartDayIncludedCandidate)
    (conclusion := "并列登记排除起算日与计入起算日两项待复核候选解释，供法学复核核定。")
    (scopeNote := "仅比较三个自然月期间起算日口径，不构成现行定论。")

/-- 第42条两项起算日读法的全称精确分歧域刻画及具体公历日见证。 -/
theorem art42_start_day_disagree_domain_iff (rd nd : Ymd)
    (hrv : rd.valid = true) (hnv : nd.valid = true) (hlt : nd.lt rd = false) :
    (art42StartDayExcludedCandidate.holds (rd, nd) ∧ ¬ art42StartDayIncludedCandidate.holds (rd, nd)) ↔
      (∃ dEx dIn, rd.addMonthsClamped? 3 = some dEx ∧ rd.addMonthsInclusive? 3 = some dIn ∧
        nd.le dEx = true ∧ nd.le dIn = false) := by
  have hInNe : rd.addMonthsInclusive? 3 ≠ none := by
    unfold Ymd.addMonthsInclusive?
    simp [hrv]
    split <;> simp
  simp only [art42StartDayExcludedCandidate, art42StartDayIncludedCandidate,
    withinCalendarMonths, withinCalendarMonthsInclusive, hrv, hnv, hlt]
  cases hEx : rd.addMonthsClamped? 3 <;> cases hIn : rd.addMonthsInclusive? 3
  · exact absurd hIn hInNe
  · simp [ofBool_established_iff]
  · exact absurd hIn hInNe
  · simp [ofBool_established_iff]

theorem art42_start_day_disagreeOn :
    DisagreeOn (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false)
      art42StartDayExcludedCandidate.holds art42StartDayIncludedCandidate.holds := by
  refine ⟨({ year := 2026, month := 11, day := 10 }, { year := 2027, month := 2, day := 10 }), ?_, ?_⟩
  · decide
  · left
    simp only [art42StartDayExcludedCandidate, art42StartDayIncludedCandidate]
    constructor <;> decide

/-! ## 第43条：禁止以依法申诉控告检举认定不服管教或无悔改表现 -/

/-- 第43条明列的三类不得作出不利认定的机关。 -/
@[legal_model, legal_non_action] inductive Art43RestrictedOrgan where
  | prison
  | peoplesCourt
  | peoplesProcuratorate
  deriving DecidableEq, Repr

@[legal_model] def art43RestrictedOrgans : LegalModel (List Art43RestrictedOrgan) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 43) "1"
    "监狱、人民法院、人民检察院不得将罪犯依法提出申诉、控告、检举，作为认定罪犯不服从管教、没有悔改表现的依据。").literalModel
    "监狱、人民法院、人民检察院均不得将罪犯依法提出的申诉、控告、检举作为认定其不服从管教或没有悔改表现的依据。"
    "限于“依法提出”的情形；诬告陷害等违法行为另依法处理。"
    [.prison, .peoplesCourt, .peoplesProcuratorate]

@[legal_model] def art43RestrictedOrgansMap : EnumerationMapping art43RestrictedOrgans :=
  art43RestrictedOrgans.mapAtoms
    [("监狱", .prison), ("人民法院", .peoplesCourt), ("人民检察院", .peoplesProcuratorate)]

@[legal_model, legal_organization_use] def art43RestrictedOrgansOrgRefs :
    OrganizationReferences art43RestrictedOrgansMap :=
  art43RestrictedOrgansMap.orgRefs fun
    | .peoplesCourt => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .peoplesProcuratorate => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | _ => none

/-- 第43条核查输入。 -/
@[legal_model] structure Art43NonRetaliationFacts where
  organ : Option Art43RestrictedOrgan
  lawfullySubmittedAppealComplaintOrAccusation : FactStatus
  usedAsBasisForDisobedienceOrNoRemorse : FactStatus
  deriving DecidableEq, Repr

/-- 第43条：任一受限机关将依法申诉控告检举作为不服管教或无悔改依据的，一律构成违法禁止。 -/
@[legal_model] def art43NonRetaliationModel : LegalModel (Art43NonRetaliationFacts → FactStatus) :=
  art43RestrictedOrgans.withExpected
    (fun f =>
      let organOk : FactStatus := match f.organ with | none => .undetermined | some _ => .established
      FactStatus.all
        [organOk, f.lawfullySubmittedAppealComplaintOrAccusation, f.usedAsBasisForDisobedienceOrNoRemorse])

theorem art43_non_retaliation_iff (f : Art43NonRetaliationFacts) :
    (art43NonRetaliationModel.expected f = .established ↔
      f.organ.isSome = true ∧
      f.lawfullySubmittedAppealComplaintOrAccusation = .established ∧
      f.usedAsBasisForDisobedienceOrNoRemorse = .established) ∧
    (art43NonRetaliationModel.expected f = .negated ↔
      f.lawfullySubmittedAppealComplaintOrAccusation = .negated ∨
      f.usedAsBasisForDisobedienceOrNoRemorse = .negated) := by
  rcases f with ⟨org, law, used⟩
  cases org with
  | none =>
    cases law <;> cases used <;> decide
  | some o =>
    cases o <;> cases law <;> cases used <;> decide

end CnLaw.Semantics.Administrative.PrisonLaw.PoliceAndRights
