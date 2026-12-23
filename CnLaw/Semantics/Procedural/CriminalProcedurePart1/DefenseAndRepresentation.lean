import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第一编第四章：辩护与代理（第 33–38、40–49 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第一编第四章辩护与代理中尚未登记的全部 16 条（第 33–38 条与第 40–49 条；严格排除主分支已覆盖的第 39 条）
进行纯内核三态建模与全称双向性质证明。

## 阅读导航
- 第 33 条：委托辩护人数 1–2 人闭区间上限、三类适格人员、绝对禁止情形（服刑/被剥夺限制人身自由）与相对禁止情形（开除公职/吊销执业证书但监护人近亲属除外）。
- 第 34–36 条：委托辩护时间节点与侦查期仅限律师限制、三日告知义务、在押代委托、法律援助申请及两类强制通知指派、值班律师兜底帮助。
- 第 37–38、40–45 条：辩护职责、侦查期辩护律师四项权利、审查起诉起阅卷权（律师直接享有 vs 其他辩护人须许可）、申请调取无罪罪轻证据、三类强制告知证据、律师双层取证许可与同意规则、妨害作证异地/另机关管辖及律所律协通知、审判中拒绝及另行委托辩护人。
- 第 46–49 条：公诉/自诉委托诉讼代理人时间节点及三日告知、参照第三十三条适用、执业保密权与三类重大犯罪强制告知例外、阻碍执业向同级或上一级检察院申诉控告与纠正机制。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.DefenseAndRepresentation

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第三十三条：辩护人人数上限、资格类别与绝对/相对禁止 -/

/-- 第三十三条第一款第（一）至（三）项明列的可被委托为辩护人的三类人员。 -/
@[legal_model, legal_non_action] inductive Art33DefenderCategory where
  | lawyer
  | recommendedByGroupOrUnit
  | guardianOrRelativeFriend
  deriving DecidableEq, Repr

/-- 第三十三条第一款：三类可受托担任辩护人的人员明列模型。 -/
@[legal_model] def art33DefenderCategoriesModel : LegalModel (List Art33DefenderCategory) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 33) "1"
      "犯罪嫌疑人、被告人除自己行使辩护权以外，还可以委托一至二人作为辩护人。下列的人可以被委托为辩护人：")
    "犯罪嫌疑人、被告人可委托一至二人担任辩护人，候选范围限律师、人民团体或所在单位推荐的人、监护人或亲友三类。"
    "三项类别均以对应项原文支撑，是否受第二、三款禁止情形排除另由资格模型联合核验。"
    [.lawyer, .recommendedByGroupOrUnit, .guardianOrRelativeFriend]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 33) "1.1" "（一）律师；") "第一项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 33) "1.2" "（二）人民团体或者犯罪嫌疑人、被告人所在单位推荐的人；") "第二项",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 33) "1.3" "（三）犯罪嫌疑人、被告人的监护人、亲友。") "第三项"])

/-- 第三十三条第一款三类辩护人词项映射。 -/
@[legal_model] def art33DefenderCategoriesMapping :
    LegalModel.EnumerationMapping art33DefenderCategoriesModel :=
  art33DefenderCategoriesModel.mapAtoms
    [("律师", .lawyer),
     ("人民团体或者犯罪嫌疑人、被告人所在单位推荐的人", .recommendedByGroupOrUnit),
     ("犯罪嫌疑人、被告人的监护人、亲友", .guardianOrRelativeFriend)]

/-- 第三十三条：委托辩护人数与受托人适格条件输入。 -/
@[legal_model] structure Art33EligibilityFacts where
  entrustedCount : Option Nat
  categoryStatus : Art33DefenderCategory → FactStatus
  servingPenaltyOrLibertyRestricted : FactStatus
  dismissedOrLicenseRevoked : FactStatus
  isGuardianOrCloseRelative : FactStatus

/-- 第三十三条第一、二、三款：返回（委托人数合限 1–2 人，个体无禁业障碍且类别适格）。 -/
@[legal_model] def art33DefenderEligibilityModel :
    LegalModel (Art33EligibilityFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 33) "1"
      "犯罪嫌疑人、被告人除自己行使辩护权以外，还可以委托一至二人作为辩护人。下列的人可以被委托为辩护人：")
    "第一款限定委托辩护人总数为 1 至 2 人且须落入三类人员之一；第二款规定正在服刑或被剥夺限制人身自由者绝对禁止担任；第三款规定被开除公职或吊销律师/公证员执业证书者禁止担任，但系监护人或近亲属的除外。"
    "第二款绝对禁止不得因监护人/近亲属身份豁免；第三款相对禁止仅在监护人或近亲属身份成立时豁免。"
    (fun f =>
      let countOk := inRangeLimit 1 2 f.entrustedCount
      let inCat := anyOf (art33DefenderCategoriesModel.expected.map f.categoryStatus)
      let noAbsBar := f.servingPenaltyOrLibertyRestricted.not
      let noRelBar := (f.dismissedOrLicenseRevoked.and f.isGuardianOrCloseRelative.not).not
      (countOk, inCat.and (noAbsBar.and noRelBar)))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 33) "2" "正在被执行刑罚或者依法被剥夺、限制人身自由的人，不得担任辩护人。")
        "第三十三条第二款：绝对禁止担任辩护人的情形。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 33) "3"
          "被开除公职和被吊销律师、公证员执业证书的人，不得担任辩护人，但系犯罪嫌疑人、被告人的监护人、近亲属的除外。")
        "第三十三条第三款：相对禁止担任辩护人及监护人、近亲属例外。"])
    (externalFacts := ["委托辩护人数、是否属三类人员、是否服刑或被剥夺限制人身自由、是否被开除公职或吊销律师/公证员执业证书、是否系监护人或近亲属。"])

/-- 第三十三条：辩护人数闭区间与绝对/相对禁止资格双输出全称充要条件。 -/
theorem art33_defender_eligibility_iff (f : Art33EligibilityFacts) :
    ((art33DefenderEligibilityModel.expected f).1 = .established ↔
      ∃ n, f.entrustedCount = some n ∧ 1 ≤ n ∧ n ≤ 2) ∧
    ((art33DefenderEligibilityModel.expected f).1 = .negated ↔
      ∃ n, f.entrustedCount = some n ∧ (n < 1 ∨ 2 < n)) ∧
    ((art33DefenderEligibilityModel.expected f).2 = .established ↔
      (f.categoryStatus .lawyer = .established ∨
       f.categoryStatus .recommendedByGroupOrUnit = .established ∨
       f.categoryStatus .guardianOrRelativeFriend = .established) ∧
      f.servingPenaltyOrLibertyRestricted = .negated ∧
      (f.dismissedOrLicenseRevoked = .negated ∨ f.isGuardianOrCloseRelative = .established)) ∧
    ((art33DefenderEligibilityModel.expected f).2 = .negated ↔
      (f.categoryStatus .lawyer = .negated ∧
       f.categoryStatus .recommendedByGroupOrUnit = .negated ∧
       f.categoryStatus .guardianOrRelativeFriend = .negated) ∨
      f.servingPenaltyOrLibertyRestricted = .established ∨
      (f.dismissedOrLicenseRevoked = .established ∧ f.isGuardianOrCloseRelative = .negated)) := by
  simp [art33DefenderEligibilityModel, art33DefenderCategoriesModel, LegalModel.literal, anyOf,
    inRangeLimit_est_iff, inRangeLimit_neg_iff, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第三十四条：委托辩护时间节点、侦查期律师限制与三日告知义务 -/

/-- 第三十四条：委托辩护时间节点、侦查期主体限制及告知期限输入。 -/
@[legal_model] structure Art34EntrustmentFacts where
  isDefendant : FactStatus
  afterFirstInterrogationOrCoercive : FactStatus
  inInvestigationStage : FactStatus
  chosenIsLawyer : FactStatus
  inCustody : FactStatus
  guardianOrCloseRelativeEntrusting : FactStatus
  procuratorateNoticeDays : Option Nat
  courtNoticeDays : Option Nat

/-- 第三十四条第一至四款：返回（有权委托且合侦查期律师限定，可由监护人近亲属代委托，检察院三日告知合限，法院三日告知合限）。 -/
@[legal_model] def art34EntrustmentModel :
    LegalModel (Art34EntrustmentFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 34) "1"
      "犯罪嫌疑人自被侦查机关第一次讯问或者采取强制措施之日起，有权委托辩护人；在侦查期间，只能委托律师作为辩护人。被告人有权随时委托辩护人。")
    "犯罪嫌疑人自第一次讯问或采取强制措施之日起有权委托辩护人，侦查期间仅限委托律师；被告人可随时委托；在押人员可由监护人、近亲属代为委托；检察院收案及法院受理后三日内须告知委托辩护权。"
    "四路输出分别校验委托资格与侦查期律师限定、在押代委托、检察院三日告知与法院三日告知；第四款受托后及时告知办案机关为受托后独立后续义务。"
    (fun f =>
      let timingOk := f.isDefendant.or f.afterFirstInterrogationOrCoercive
      let lawyerConstraintOk := f.inInvestigationStage.not.or f.chosenIsLawyer
      (timingOk.and lawyerConstraintOk,
       f.inCustody.and f.guardianOrCloseRelativeEntrusting,
       withinLimit 3 f.procuratorateNoticeDays,
       withinLimit 3 f.courtNoticeDays))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 34) "2"
          "侦查机关在第一次讯问犯罪嫌疑人或者对犯罪嫌疑人采取强制措施的时候，应当告知犯罪嫌疑人有权委托辩护人。人民检察院自收到移送审查起诉的案件材料之日起三日以内，应当告知犯罪嫌疑人有权委托辩护人。人民法院自受理案件之日起三日以内，应当告知被告人有权委托辩护人。犯罪嫌疑人、被告人在押期间要求委托辩护人的，人民法院、人民检察院和公安机关应当及时转达其要求。")
        "第三十四条第二款：侦查机关当场告知及检察院、法院三日内告知与转达义务。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 34) "3"
          "犯罪嫌疑人、被告人在押的，也可以由其监护人、近亲属代为委托辩护人。")
        "第三十四条第三款：在押期间监护人、近亲属代为委托。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 34) "4"
          "辩护人接受犯罪嫌疑人、被告人委托后，应当及时告知办理案件的机关。")
        "第三十四条第四款：辩护人受托后及时告知办案机关。"])
    (externalFacts := ["是否被告人、是否已经第一次讯问或采取强制措施、是否处于侦查期间、受托人是否律师、是否在押及是否由监护人近亲属代为委托、检察院与法院实际告知日数。"])

/-- 第三十四条：委托时机、侦查期律师限定、代委托与三日告知四输出全称充要条件。 -/
theorem art34_entrustment_iff (f : Art34EntrustmentFacts) :
    ((art34EntrustmentModel.expected f).1 = .established ↔
      (f.isDefendant = .established ∨ f.afterFirstInterrogationOrCoercive = .established) ∧
      (f.inInvestigationStage = .negated ∨ f.chosenIsLawyer = .established)) ∧
    ((art34EntrustmentModel.expected f).1 = .negated ↔
      (f.isDefendant = .negated ∧ f.afterFirstInterrogationOrCoercive = .negated) ∨
      (f.inInvestigationStage = .established ∧ f.chosenIsLawyer = .negated)) ∧
    ((art34EntrustmentModel.expected f).2.1 = .established ↔
      f.inCustody = .established ∧ f.guardianOrCloseRelativeEntrusting = .established) ∧
    ((art34EntrustmentModel.expected f).2.1 = .negated ↔
      f.inCustody = .negated ∨ f.guardianOrCloseRelativeEntrusting = .negated) ∧
    ((art34EntrustmentModel.expected f).2.2.1 = .established ↔
      ∃ d, f.procuratorateNoticeDays = some d ∧ d ≤ 3) ∧
    ((art34EntrustmentModel.expected f).2.2.1 = .negated ↔
      ∃ d, f.procuratorateNoticeDays = some d ∧ 3 < d) ∧
    ((art34EntrustmentModel.expected f).2.2.2 = .established ↔
      ∃ d, f.courtNoticeDays = some d ∧ d ≤ 3) ∧
    ((art34EntrustmentModel.expected f).2.2.2 = .negated ↔
      ∃ d, f.courtNoticeDays = some d ∧ 3 < d) := by
  simp [art34EntrustmentModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, withinLimit_est_iff, withinLimit_neg_iff]

/-! ## 第三十五条与第三十六条：法律援助辩护与值班律师帮助 -/

/-- 第三十五条：申请式与两类强制通知式法律援助输入。 -/
@[legal_model] structure Art35LegalAidFacts where
  hasEntrustedDefender : FactStatus
  economicDifficultyOrOtherReason : FactStatus
  applicantSubmittedAndEligible : FactStatus
  isBlindDeafMute : FactStatus
  isPartiallyImpairedMentalPatient : FactStatus
  possibleLifeOrDeathPenalty : FactStatus

/-- 第三十五条第一、二、三款：返回（法律援助机构因申请应当指派律师，办案机关因盲聋哑/精神病人或可能无期死刑应当通知指派律师）。 -/
@[legal_model] def art35LegalAidModel :
    LegalModel (Art35LegalAidFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 35) "1"
      "犯罪嫌疑人、被告人因经济困难或者其他原因没有委托辩护人的，本人及其近亲属可以向法律援助机构提出申请。对符合法律援助条件的，法律援助机构应当指派律师为其提供辩护。")
    "未委托辩护人时，因经济困难或其他原因申请且符合条件的，法律援助机构应当指派律师；属盲聋哑人、尚未完全丧失辨认控制能力的精神病人或可能判处无期徒刑、死刑的，公检法应当主动通知法律援助机构指派律师。"
    "两项输出均以未委托辩护人为共同前提，并区分依申请指派与依职权强制通知指派。"
    (fun f =>
      let noDef := f.hasEntrustedDefender.not
      (noDef.and (f.economicDifficultyOrOtherReason.and f.applicantSubmittedAndEligible),
       noDef.and (f.isBlindDeafMute.or
         (f.isPartiallyImpairedMentalPatient.or f.possibleLifeOrDeathPenalty))))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 35) "2"
          "犯罪嫌疑人、被告人是盲、聋、哑人，或者是尚未完全丧失辨认或者控制自己行为能力的精神病人，没有委托辩护人的，人民法院、人民检察院和公安机关应当通知法律援助机构指派律师为其提供辩护。")
        "第三十五条第二款：盲聋哑人及限制行为能力精神病人强制通知指派。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 35) "3"
          "犯罪嫌疑人、被告人可能被判处无期徒刑、死刑，没有委托辩护人的，人民法院、人民检察院和公安机关应当通知法律援助机构指派律师为其提供辩护。")
        "第三十五条第三款：可能判处无期徒刑、死刑强制通知指派。"])
    (externalFacts := ["是否已委托辩护人、是否因经济困难或其他原因申请且符合援助条件、是否盲聋哑/特定精神病人/可能判处无期或死刑。"])

/-- 第三十五条：依申请指派与强制通知指派双输出全称充要条件。 -/
theorem art35_legal_aid_iff (f : Art35LegalAidFacts) :
    ((art35LegalAidModel.expected f).1 = .established ↔
      f.hasEntrustedDefender = .negated ∧
      f.economicDifficultyOrOtherReason = .established ∧
      f.applicantSubmittedAndEligible = .established) ∧
    ((art35LegalAidModel.expected f).1 = .negated ↔
      f.hasEntrustedDefender = .established ∨
      f.economicDifficultyOrOtherReason = .negated ∨
      f.applicantSubmittedAndEligible = .negated) ∧
    ((art35LegalAidModel.expected f).2 = .established ↔
      f.hasEntrustedDefender = .negated ∧
      (f.isBlindDeafMute = .established ∨
       f.isPartiallyImpairedMentalPatient = .established ∨
       f.possibleLifeOrDeathPenalty = .established)) ∧
    ((art35LegalAidModel.expected f).2 = .negated ↔
      f.hasEntrustedDefender = .established ∨
      (f.isBlindDeafMute = .negated ∧
       f.isPartiallyImpairedMentalPatient = .negated ∧
       f.possibleLifeOrDeathPenalty = .negated)) := by
  simp [art35LegalAidModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十六条第一、二款：值班律师帮助触发条件及约见告知便利义务。 -/
@[legal_model] def art36DutyLawyerModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 36) "1"
      "法律援助机构可以在人民法院、看守所等场所派驻值班律师。犯罪嫌疑人、被告人没有委托辩护人，法律援助机构没有指派律师为其提供辩护的，由值班律师为犯罪嫌疑人、被告人提供法律咨询、程序选择建议、申请变更强制措施、对案件处理提出意见等法律帮助。")
    "犯罪嫌疑人、被告人既未委托辩护人且法律援助机构亦未指派辩护律师时，由值班律师提供法律帮助；法院、检察院、看守所应当告知其有权约见值班律师并提供便利。"
    "两项未有辩护人前提呈合取关系，第二款告知与便利义务适用于全体犯罪嫌疑人、被告人。"
    (fun isSuspectOrDefendant hasEntrustedDefender hasAssignedLegalAid =>
      (isSuspectOrDefendant.and (hasEntrustedDefender.not.and hasAssignedLegalAid.not),
       isSuspectOrDefendant))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 36) "2"
          "人民法院、人民检察院、看守所应当告知犯罪嫌疑人、被告人有权约见值班律师，并为犯罪嫌疑人、被告人约见值班律师提供便利。")
        "第三十六条第二款：告知约见值班律师权利及提供便利的义务。"])
    (externalFacts := ["是否犯罪嫌疑人或被告人、是否已委托辩护人、法律援助机构是否已指派辩护律师。"])

/-- 第三十六条：值班律师帮助与告知便利双输出全称充要条件。 -/
theorem art36_duty_lawyer_iff (subj entrusted assigned : FactStatus) :
    ((art36DutyLawyerModel.expected subj entrusted assigned).1 = .established ↔
      subj = .established ∧ entrusted = .negated ∧ assigned = .negated) ∧
    ((art36DutyLawyerModel.expected subj entrusted assigned).1 = .negated ↔
      subj = .negated ∨ entrusted = .established ∨ assigned = .established) ∧
    ((art36DutyLawyerModel.expected subj entrusted assigned).2 = .established ↔
      subj = .established) ∧
    ((art36DutyLawyerModel.expected subj entrusted assigned).2 = .negated ↔
      subj = .negated) := by
  simp [art36DutyLawyerModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-! ## 第三十七条、第三十八条与第四十条至第四十五条：辩护人职责、侦查权能、阅卷取证与妨害禁令 -/

/-- 第三十七条：辩护人根据事实和法律履行辩护及维权职责。 -/
@[legal_model] def art37DefenderDutyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 37) "1"
      "辩护人的责任是根据事实和法律，提出犯罪嫌疑人、被告人无罪、罪轻或者减轻、免除其刑事责任的材料和意见，维护犯罪嫌疑人、被告人的诉讼权利和其他合法权益。")
    "辩护人履行职责须同时以事实和法律为根据、提出有利材料和意见，并维护犯罪嫌疑人、被告人的诉讼权利与其他合法权益。"
    "三项维度呈合取关系，用于评估辩护履职的法定完整性。"
    (fun basedOnFactsAndLaw presentsFavorableMaterials safeguardsRightsAndInterests =>
      basedOnFactsAndLaw.and (presentsFavorableMaterials.and safeguardsRightsAndInterests))
    (externalFacts := ["是否根据事实和法律、是否提出无罪罪轻或减轻免除刑责材料意见、是否维护诉讼权利及其他合法权益。"])

/-- 第三十七条：辩护人法定职责全称充要条件。 -/
theorem art37_defender_duty_iff (fl fav rights : FactStatus) :
    (art37DefenderDutyModel.expected fl fav rights = .established ↔
      fl = .established ∧ fav = .established ∧ rights = .established) ∧
    (art37DefenderDutyModel.expected fl fav rights = .negated ↔
      fl = .negated ∨ fav = .negated ∨ rights = .negated) := by
  simp [art37DefenderDutyModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第三十八条明列的侦查期间辩护律师四类法定权能。 -/
@[legal_model, legal_non_action] inductive Art38InvestigationPower where
  | provideLegalHelp
  | representComplaintOrAccusation
  | applyChangeCoerciveMeasure
  | inquireChargesAndGiveOpinion
  deriving DecidableEq, Repr

/-- 第三十八条：侦查期间辩护律师四项权能明列模型。 -/
@[legal_model] def art38PowersModel : LegalModel (List Art38InvestigationPower) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 38) "1"
      "辩护律师在侦查期间可以为犯罪嫌疑人提供法律帮助；代理申诉、控告；申请变更强制措施；向侦查机关了解犯罪嫌疑人涉嫌的罪名和案件有关情况，提出意见。")
    "明确列出侦查期间辩护律师可独立行使的四项法定权利。"
    "仅限辩护律师于侦查期间行使。"
    [.provideLegalHelp, .representComplaintOrAccusation,
     .applyChangeCoerciveMeasure, .inquireChargesAndGiveOpinion]

/-- 第三十八条四项侦查期权能词项映射。 -/
@[legal_model] def art38PowersMapping :
    LegalModel.EnumerationMapping art38PowersModel :=
  art38PowersModel.mapAtoms
    [("为犯罪嫌疑人提供法律帮助", .provideLegalHelp),
     ("代理申诉、控告", .representComplaintOrAccusation),
     ("申请变更强制措施", .applyChangeCoerciveMeasure),
     ("向侦查机关了解犯罪嫌疑人涉嫌的罪名和案件有关情况，提出意见", .inquireChargesAndGiveOpinion)]

/-- 第三十八条：辩护律师在侦查期间行使任一列举权能的资格判定。 -/
@[legal_model] def art38InvestigationDefenseModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 38) "1"
      "辩护律师在侦查期间可以为犯罪嫌疑人提供法律帮助；代理申诉、控告；申请变更强制措施；向侦查机关了解犯罪嫌疑人涉嫌的罪名和案件有关情况，提出意见。")
    "须同时具备辩护律师身份且案件处于侦查期间，方享有本条四项侦查期专门权利。"
    "非律师辩护人依第三十四条在侦查期间不得受托，不落入本条授权范围。"
    (fun isDefenseLawyer inInvestigationStage => isDefenseLawyer.and inInvestigationStage)
    (externalFacts := ["是否具有辩护律师身份、案件是否处于侦查期间。"])

/-- 第三十八条：侦查期辩护律师权能资格全称充要条件。 -/
theorem art38_investigation_defense_iff (lawyer inv : FactStatus) :
    (art38InvestigationDefenseModel.expected lawyer inv = .established ↔
      lawyer = .established ∧ inv = .established) ∧
    (art38InvestigationDefenseModel.expected lawyer inv = .negated ↔
      lawyer = .negated ∨ inv = .negated) := by
  simp [art38InvestigationDefenseModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十条：案卷材料查阅、摘抄、复制权。区分辩护律师直接享有与其他辩护人须经许可。 -/
@[legal_model] def art40CaseFileAccessModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 40) "1"
      "辩护律师自人民检察院对案件审查起诉之日起，可以查阅、摘抄、复制本案的案卷材料。其他辩护人经人民法院、人民检察院许可，也可以查阅、摘抄、复制上述材料。")
    "自人民检察院审查起诉之日起，辩护律师可直接查阅、摘抄、复制本案案卷材料；其他辩护人须经人民法院或人民检察院许可方可享有同等阅卷权。"
    "严格区分辩护律师直接阅卷路径与其他辩护人经许可阅卷路径，防止取消其他辩护人的许可门槛。"
    (fun fromReviewForProsecution isDefenseLawyer isOtherDefender permittedByCourtOrProc =>
      fromReviewForProsecution.and
        (isDefenseLawyer.or (isOtherDefender.and permittedByCourtOrProc)))
    (externalFacts := ["是否已进入人民检察院审查起诉及后续阶段、是否辩护律师、是否其他辩护人、是否获法院或检察院许可。"])

/-- 第四十条：辩护律师与其他辩护人阅卷权全称充要条件。 -/
theorem art40_case_file_access_iff (stage lawyer other perm : FactStatus) :
    (art40CaseFileAccessModel.expected stage lawyer other perm = .established ↔
      stage = .established ∧
      (lawyer = .established ∨ (other = .established ∧ perm = .established))) ∧
    (art40CaseFileAccessModel.expected stage lawyer other perm = .negated ↔
      stage = .negated ∨
      (lawyer = .negated ∧ (other = .negated ∨ perm = .negated))) := by
  simp [art40CaseFileAccessModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第四十一条：辩护人申请检察院、法院调取未提交的无罪或者罪轻证据材料。 -/
@[legal_model] def art41RequestExculpatoryEvidenceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 41) "1"
      "辩护人认为在侦查、审查起诉期间公安机关、人民检察院收集的证明犯罪嫌疑人、被告人无罪或者罪轻的证据材料未提交的，有权申请人民检察院、人民法院调取。")
    "辩护人申请调取未提交证据须同时具备辩护人身份、材料系侦查或审查起诉期间由公安或检察机关收集、内容证明无罪或罪轻，以及尚未提交四项要件。"
    "仅核验申请权触发条件，不替代检察院或法院审查后作出调取决定的个案判断。"
    (fun isDefender collectedInInvOrReview exculpatoryOrMitigating unsubmitted =>
      isDefender.and (collectedInInvOrReview.and (exculpatoryOrMitigating.and unsubmitted)))
    (externalFacts := ["是否辩护人、证据是否系侦查/审查起诉期间由公安或检察机关收集、是否证明无罪或罪轻、是否未提交。"])

/-- 第四十一条：申请调取未提交无罪罪轻证据全称充要条件。 -/
theorem art41_request_exculpatory_iff (defRole coll exculp unsub : FactStatus) :
    (art41RequestExculpatoryEvidenceModel.expected defRole coll exculp unsub = .established ↔
      defRole = .established ∧ coll = .established ∧
      exculp = .established ∧ unsub = .established) ∧
    (art41RequestExculpatoryEvidenceModel.expected defRole coll exculp unsub = .negated ↔
      defRole = .negated ∨ coll = .negated ∨
      exculp = .negated ∨ unsub = .negated) := by
  simp [art41RequestExculpatoryEvidenceModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十二条明列的辩护人应当及时告知的三类无罪证据。 -/
@[legal_model, legal_non_action] inductive Art42DisclosureCategory where
  | alibiNotAtScene
  | belowCriminalResponsibilityAge
  | mentallyIllExemptFromLiability
  deriving DecidableEq, Repr

/-- 第四十二条：三类强制告知证据类别明列模型。 -/
@[legal_model] def art42DisclosureCategoriesModel : LegalModel (List Art42DisclosureCategory) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 42) "1"
      "辩护人收集的有关犯罪嫌疑人不在犯罪现场、未达到刑事责任年龄、属于依法不负刑事责任的精神病人的证据，应当及时告知公安机关、人民检察院。")
    "第四十二条完整列举三类辩护人收集后负有及时告知义务的特定无罪证据。"
    "仅限本条明列三类证据，不自动扩张至其他一般辩护证据。"
    [.alibiNotAtScene, .belowCriminalResponsibilityAge, .mentallyIllExemptFromLiability]

/-- 第四十二条三类强制告知证据词项映射。 -/
@[legal_model] def art42DisclosureCategoriesMapping :
    LegalModel.EnumerationMapping art42DisclosureCategoriesModel :=
  art42DisclosureCategoriesModel.mapAtoms
    [("不在犯罪现场", .alibiNotAtScene),
     ("未达到刑事责任年龄", .belowCriminalResponsibilityAge),
     ("属于依法不负刑事责任的精神病人", .mentallyIllExemptFromLiability)]

/-- 第四十二条：辩护人收集三类特定证据后负有及时告知公安机关、检察院义务。 -/
@[legal_model] def art42MandatoryDisclosureModel :
    LegalModel (FactStatus → (Art42DisclosureCategory → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 42) "1"
      "辩护人收集的有关犯罪嫌疑人不在犯罪现场、未达到刑事责任年龄、属于依法不负刑事责任的精神病人的证据，应当及时告知公安机关、人民检察院。")
    "辩护人收集到三类法定无罪证据之一的，应当及时告知公安机关、人民检察院。"
    "三类证据任一成立即触发告知义务。"
    (fun collectedByDefender catStatus =>
      collectedByDefender.and (anyOf (art42DisclosureCategoriesModel.expected.map catStatus)))
    (externalFacts := ["是否系辩护人收集的证据、是否涉及不在犯罪现场/未达刑责年龄/依法不负刑责的精神病人三类之一。"])

/-- 第四十二条：强制告知三类证据义务全称充要条件。 -/
theorem art42_mandatory_disclosure_iff (coll : FactStatus)
    (c : Art42DisclosureCategory → FactStatus) :
    (art42MandatoryDisclosureModel.expected coll c = .established ↔
      coll = .established ∧
      (c .alibiNotAtScene = .established ∨
       c .belowCriminalResponsibilityAge = .established ∨
       c .mentallyIllExemptFromLiability = .established)) ∧
    (art42MandatoryDisclosureModel.expected coll c = .negated ↔
      coll = .negated ∨
      (c .alibiNotAtScene = .negated ∧
       c .belowCriminalResponsibilityAge = .negated ∧
       c .mentallyIllExemptFromLiability = .negated)) := by
  simp [art42MandatoryDisclosureModel, art42DisclosureCategoriesModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff]

/-- 第四十三条第一、二款：辩护律师双层取证权限。返回（向一般证人/单位个人取证合法，向被害人一方取证合法）。 -/
@[legal_model] def art43LawyerEvidenceCollectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 43) "1"
      "辩护律师经证人或者其他有关单位和个人同意，可以向他们收集与本案有关的材料，也可以申请人民检察院、人民法院收集、调取证据，或者申请人民法院通知证人出庭作证。")
    "向一般证人或其他有关单位个人收集与本案有关材料，须经其同意；向被害人或其近亲属、被害人提供的证人收集材料，须同时经检察院或法院许可并且经被取证方同意。"
    "两款分立输出，凸显第二款对被害人一方增设的官方许可前置门槛。"
    (fun isDefenseLawyer witnessOrUnitConsent procOrCourtPerm victimSideConsent relevantToCase =>
      (isDefenseLawyer.and (witnessOrUnitConsent.and relevantToCase),
       isDefenseLawyer.and (procOrCourtPerm.and (victimSideConsent.and relevantToCase))))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 43) "2"
          "辩护律师经人民检察院或者人民法院许可，并且经被害人或者其近亲属、被害人提供的证人同意，可以向他们收集与本案有关的材料。")
        "第四十三条第二款：向被害人及其近亲属、被害人提供证人取证的双重许可同意要件。"])
    (externalFacts := ["是否辩护律师、一般证人/单位个人是否同意、检察院或法院是否许可、被害人一方是否同意、材料是否与本案有关。"])

/-- 第四十三条：律师一般取证与被害人一方双要件取证全称充要条件。 -/
theorem art43_lawyer_evidence_collection_iff (lawyer wCons perm vCons rel : FactStatus) :
    ((art43LawyerEvidenceCollectionModel.expected lawyer wCons perm vCons rel).1 = .established ↔
      lawyer = .established ∧ wCons = .established ∧ rel = .established) ∧
    ((art43LawyerEvidenceCollectionModel.expected lawyer wCons perm vCons rel).1 = .negated ↔
      lawyer = .negated ∨ wCons = .negated ∨ rel = .negated) ∧
    ((art43LawyerEvidenceCollectionModel.expected lawyer wCons perm vCons rel).2 = .established ↔
      lawyer = .established ∧ perm = .established ∧
      vCons = .established ∧ rel = .established) ∧
    ((art43LawyerEvidenceCollectionModel.expected lawyer wCons perm vCons rel).2 = .negated ↔
      lawyer = .negated ∨ perm = .negated ∨
      vCons = .negated ∨ rel = .negated) := by
  simp [art43LawyerEvidenceCollectionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十四条第一、二款：禁止干扰诉讼行为、异机关管辖与律师协会通知三输出模型。 -/
@[legal_model] def art44ObstructionProhibitionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 44) "1"
      "辩护人或者其他任何人，不得帮助犯罪嫌疑人、被告人隐匿、毁灭、伪造证据或者串供，不得威胁、引诱证人作伪证以及进行其他干扰司法机关诉讼活动的行为。")
    "任一干扰诉讼行为成立即触发依法追责；辩护人涉嫌犯罪的须由办理其所承办案件以外的侦查机关办理；辩护人为律师的还须及时通知所在律所或所属律协。"
    "三项输出严格分离一般追责、异侦查机关办理强制隔离与律师执业机构通知义务。"
    (fun aidedEvidenceOrCollusion threatenedWitnessOrInterfered isDefenderSuspectedCrime
         isDifferentInvestigatingOrgan isLawyer =>
      let violated := aidedEvidenceOrCollusion.or threatenedWitnessOrInterfered
      (violated,
       violated.and (isDefenderSuspectedCrime.and isDifferentInvestigatingOrgan),
       violated.and (isDefenderSuspectedCrime.and isLawyer)))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 44) "2"
          "违反前款规定的，应当依法追究法律责任，辩护人涉嫌犯罪的，应当由办理辩护人所承办案件的侦查机关以外的侦查机关办理。辩护人是律师的，应当及时通知其所在的律师事务所或者所属的律师协会。")
        "第四十四条第二款：异侦查机关管辖与通知律所或律协义务。"])
    (externalFacts := ["是否帮助隐匿毁灭伪造证据或串供、是否威胁引诱作伪证或其他干扰行为、是否辩护人涉嫌犯罪、是否由原案以外侦查机关办理、是否律师。"])

/-- 第四十四条：干扰追责、异机关办理合规与通知律所律协三输出全称充要条件。 -/
theorem art44_obstruction_prohibition_iff (aid threat defCrime diffOrg lawyer : FactStatus) :
    ((art44ObstructionProhibitionModel.expected aid threat defCrime diffOrg lawyer).1 = .established ↔
      aid = .established ∨ threat = .established) ∧
    ((art44ObstructionProhibitionModel.expected aid threat defCrime diffOrg lawyer).1 = .negated ↔
      aid = .negated ∧ threat = .negated) ∧
    ((art44ObstructionProhibitionModel.expected aid threat defCrime diffOrg lawyer).2.1 = .established ↔
      (aid = .established ∨ threat = .established) ∧
      defCrime = .established ∧ diffOrg = .established) ∧
    ((art44ObstructionProhibitionModel.expected aid threat defCrime diffOrg lawyer).2.1 = .negated ↔
      (aid = .negated ∧ threat = .negated) ∨
      defCrime = .negated ∨ diffOrg = .negated) ∧
    ((art44ObstructionProhibitionModel.expected aid threat defCrime diffOrg lawyer).2.2 = .established ↔
      (aid = .established ∨ threat = .established) ∧
      defCrime = .established ∧ lawyer = .established) ∧
    ((art44ObstructionProhibitionModel.expected aid threat defCrime diffOrg lawyer).2.2 = .negated ↔
      (aid = .negated ∧ threat = .negated) ∨
      defCrime = .negated ∨ lawyer = .negated) := by
  simp [art44ObstructionProhibitionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第四十五条：审判过程中被告人可拒绝辩护人继续辩护并可另行委托。 -/
@[legal_model] def art45RefuseDefenderModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 45) "1"
      "在审判过程中，被告人可以拒绝辩护人继续为他辩护，也可以另行委托辩护人辩护。")
    "审判过程中被告人同时享有拒绝原辩护人继续辩护权与另行委托辩护人权。"
    "两项权利共享审判阶段与被告人主体前提，具体拒绝次数限制见司法解释而不擅自写入本法正文。"
    (fun duringTrial isDefendant =>
      let ok := duringTrial.and isDefendant
      (ok, ok))
    (externalFacts := ["案件是否处于审判过程中、行使主体是否被告人。"])

/-- 第四十五条：拒绝辩护人与另行委托双输出全称充要条件。 -/
theorem art45_refuse_defender_iff (trial defSubj : FactStatus) :
    ((art45RefuseDefenderModel.expected trial defSubj).1 = .established ↔
      trial = .established ∧ defSubj = .established) ∧
    ((art45RefuseDefenderModel.expected trial defSubj).1 = .negated ↔
      trial = .negated ∨ defSubj = .negated) ∧
    ((art45RefuseDefenderModel.expected trial defSubj).2 = .established ↔
      trial = .established ∧ defSubj = .established) ∧
    ((art45RefuseDefenderModel.expected trial defSubj).2 = .negated ↔
      trial = .negated ∨ defSubj = .negated) := by
  simp [art45RefuseDefenderModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第四十六条至第四十九条：诉讼代理人、保密权与强制告知例外及权利救济 -/

/-- 第四十六条第一、二款：诉讼代理人委托节点及三日告知义务。返回（公诉方有权委托，自诉方有权随时委托，检察院三日告知合限，法院三日告知合限）。 -/
@[legal_model] def art46LitigationAgentModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 46) "1"
      "公诉案件的被害人及其法定代理人或者近亲属，附带民事诉讼的当事人及其法定代理人，自案件移送审查起诉之日起，有权委托诉讼代理人。自诉案件的自诉人及其法定代理人，附带民事诉讼的当事人及其法定代理人，有权随时委托诉讼代理人。")
    "公诉案件被害人方与附带民事当事人方自移送审查起诉之日起有权委托诉讼代理人，自诉案件相关方有权随时委托；检察院收案及法院受理自诉后三日以内均应当履行告知义务。"
    "四项输出分别核验公诉委托、自诉委托、检察院三日告知与法院三日告知。"
    (fun isPublicSideParty transferredForReview isPrivateSideParty procDays courtDays =>
      (isPublicSideParty.and transferredForReview,
       isPrivateSideParty,
       withinLimit 3 procDays,
       withinLimit 3 courtDays))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 46) "2"
          "人民检察院自收到移送审查起诉的案件材料之日起三日以内，应当告知被害人及其法定代理人或者其近亲属、附带民事诉讼的当事人及其法定代理人有权委托诉讼代理人。人民法院自受理自诉案件之日起三日以内，应当告知自诉人及其法定代理人、附带民事诉讼的当事人及其法定代理人有权委托诉讼代理人。")
        "第四十六条第二款：检察院与法院三日内告知委托诉讼代理权义务。"])
    (externalFacts := ["是否属公诉方适格主体、案件是否已移送审查起诉、是否属自诉方适格主体、检察院与法院实际告知日数。"])

/-- 第四十六条：诉讼代理人委托时机与三日告知四输出全称充要条件。 -/
theorem art46_litigation_agent_iff (pubParty trans privParty : FactStatus)
    (pDays cDays : Option Nat) :
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).1 = .established ↔
      pubParty = .established ∧ trans = .established) ∧
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).1 = .negated ↔
      pubParty = .negated ∨ trans = .negated) ∧
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).2.1 = .established ↔
      privParty = .established) ∧
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).2.1 = .negated ↔
      privParty = .negated) ∧
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).2.2.1 = .established ↔
      ∃ d, pDays = some d ∧ d ≤ 3) ∧
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).2.2.1 = .negated ↔
      ∃ d, pDays = some d ∧ 3 < d) ∧
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).2.2.2 = .established ↔
      ∃ d, cDays = some d ∧ d ≤ 3) ∧
    ((art46LitigationAgentModel.expected pubParty trans privParty pDays cDays).2.2.2 = .negated ↔
      ∃ d, cDays = some d ∧ 3 < d) := by
  simp [art46LitigationAgentModel, LegalModel.literal, and_est_iff, and_neg_iff,
    withinLimit_est_iff, withinLimit_neg_iff]

/-- 第四十七条：委托诉讼代理人参照本法第三十三条的规定执行。 -/
@[legal_model] def art47AgentCrossRefModel :
    LegalModel (Art33EligibilityFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 47) "1" "委托诉讼代理人，参照本法第三十三条的规定执行。")
    "委托诉讼代理人的人数上限（1–2 人）、三类可委托人员范围、绝对禁业与相对禁业豁免规则均直接参照本法第三十三条执行。"
    "直接复用第三十三条完整资格判定模型，确保跨条转致语义完全一致。"
    art33DefenderEligibilityModel.expected
    (supporting := [art33DefenderEligibilityModel.asRelatedSupport "第四十七条明文转致参照第三十三条。"])

/-- 第四十七条：诉讼代理人参照第三十三条人数与资格全称等价定理。 -/
theorem art47_agent_cross_ref_iff (f : Art33EligibilityFacts) :
    art47AgentCrossRefModel.expected f = art33DefenderEligibilityModel.expected f := rfl

/-- 第四十八条：执业保密权与重大犯罪强制告知例外输入。 -/
@[legal_model] structure Art48ConfidentialityFacts where
  isDefenseLawyer : FactStatus
  learnedInPractice : FactStatus
  preparingOrCommitting : FactStatus
  endangersNatSecPublicOrSeriousPersonalSafety : FactStatus

/-- 第四十八条：返回（辩护律师享有执业保密权，负有及时告知司法机关义务）。 -/
@[legal_model] def art48ConfidentialityAndReportModel :
    LegalModel (Art48ConfidentialityFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 48) "1"
      "辩护律师对在执业活动中知悉的委托人的有关情况和信息，有权予以保密。但是，辩护律师在执业活动中知悉委托人或者其他人，准备或者正在实施危害国家安全、公共安全以及严重危害他人人身安全的犯罪的，应当及时告知司法机关。")
    "辩护律师在执业活动中知悉的信息原则上有权保密；但知悉委托人或其他人准备或正在实施危害国家安全、公共安全或严重危害他人人身安全犯罪的，保密权被但书排除并转为及时告知司法机关义务。"
    "两项输出由但书条件严格分流，但书事实未查明时保密权与告知义务同步保留未定。"
    (fun f =>
      let base := f.isDefenseLawyer.and f.learnedInPractice
      let exceptionTrig := f.preparingOrCommitting.and f.endangersNatSecPublicOrSeriousPersonalSafety
      (base.and exceptionTrig.not, base.and exceptionTrig))
    (externalFacts := ["是否辩护律师、是否执业活动中知悉、是否准备或正在实施犯罪、是否属危害国家安全/公共安全/严重危害他人人身安全犯罪。"])

/-- 第四十八条：执业保密权与强制告知例外互斥分流全称充要条件。 -/
theorem art48_confidentiality_and_report_iff (f : Art48ConfidentialityFacts) :
    ((art48ConfidentialityAndReportModel.expected f).1 = .established ↔
      f.isDefenseLawyer = .established ∧ f.learnedInPractice = .established ∧
      (f.preparingOrCommitting = .negated ∨
       f.endangersNatSecPublicOrSeriousPersonalSafety = .negated)) ∧
    ((art48ConfidentialityAndReportModel.expected f).1 = .negated ↔
      f.isDefenseLawyer = .negated ∨ f.learnedInPractice = .negated ∨
      (f.preparingOrCommitting = .established ∧
       f.endangersNatSecPublicOrSeriousPersonalSafety = .established)) ∧
    ((art48ConfidentialityAndReportModel.expected f).2 = .established ↔
      f.isDefenseLawyer = .established ∧ f.learnedInPractice = .established ∧
      f.preparingOrCommitting = .established ∧
      f.endangersNatSecPublicOrSeriousPersonalSafety = .established) ∧
    ((art48ConfidentialityAndReportModel.expected f).2 = .negated ↔
      f.isDefenseLawyer = .negated ∨ f.learnedInPractice = .negated ∨
      f.preparingOrCommitting = .negated ∨
      f.endangersNatSecPublicOrSeriousPersonalSafety = .negated) := by
  simp [art48ConfidentialityAndReportModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第四十九条：执业权利受阻申诉控告与检察机关通知纠正。返回（有权向同级或上一级检察院申诉控告，检察院查实应当通知纠正）。 -/
@[legal_model] def art49ObstructionRemedyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 49) "1"
      "辩护人、诉讼代理人认为公安机关、人民检察院、人民法院及其工作人员阻碍其依法行使诉讼权利的，有权向同级或者上一级人民检察院申诉或者控告。人民检察院对申诉或者控告应当及时进行审查，情况属实的，通知有关机关予以纠正。")
    "辩护人或诉讼代理人认为公检法及其工作人员阻碍其依法行使诉讼权利的，有权向同级或上一级检察院申诉控告；检察院审查后情况属实的，应当通知有关机关纠正。"
    "两项输出区分申诉控告启动权与经审查属实后的通知纠正义务。"
    (fun isDefenderOrAgent obstructionClaimed sameOrHigherProc substantiated =>
      let canComplain := isDefenderOrAgent.and (obstructionClaimed.and sameOrHigherProc)
      (canComplain, canComplain.and substantiated))
    (externalFacts := ["是否辩护人或诉讼代理人、是否主张公检法及其工作人员阻碍依法行使诉讼权利、受理机关是否同级或上一级检察院、经审查情况是否属实。"])

/-- 第四十九条：阻碍诉讼权利申诉控告与通知纠正双输出全称充要条件。 -/
theorem art49_obstruction_remedy_iff (role claim proc sub : FactStatus) :
    ((art49ObstructionRemedyModel.expected role claim proc sub).1 = .established ↔
      role = .established ∧ claim = .established ∧ proc = .established) ∧
    ((art49ObstructionRemedyModel.expected role claim proc sub).1 = .negated ↔
      role = .negated ∨ claim = .negated ∨ proc = .negated) ∧
    ((art49ObstructionRemedyModel.expected role claim proc sub).2 = .established ↔
      role = .established ∧ claim = .established ∧ proc = .established ∧ sub = .established) ∧
    ((art49ObstructionRemedyModel.expected role claim proc sub).2 = .negated ↔
      role = .negated ∨ claim = .negated ∨ proc = .negated ∨ sub = .negated) := by
  simp [art49ObstructionRemedyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-! ## 边界与三态未决验证例 -/

example :
    (art33DefenderEligibilityModel.expected
      ⟨some 2, fun c => if c = .guardianOrRelativeFriend then .established else .negated,
       .negated, .established, .established⟩) = (.established, .established) ∧
    (art33DefenderEligibilityModel.expected
      ⟨some 3, fun c => if c = .lawyer then .established else .negated,
       .established, .negated, .established⟩) = (.negated, .negated) := by decide

example :
    art48ConfidentialityAndReportModel.expected
      ⟨.established, .established, .established, .established⟩ = (.negated, .established) ∧
    art48ConfidentialityAndReportModel.expected
      ⟨.established, .established, .established, .undetermined⟩ = (.undetermined, .undetermined) := by
  decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.DefenseAndRepresentation
