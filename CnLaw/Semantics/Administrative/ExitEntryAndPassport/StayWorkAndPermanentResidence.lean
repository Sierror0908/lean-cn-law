import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.EntryExit.StayAndResidence

/-!
# 《中华人民共和国出境入境管理法》外国人停留、居留、就业与永久居留（第31、35–38、40–49条）

2012年6月30日通过，2013年7月1日施行，现行有效（全国法律骨架 `cn_04_058`）。
官方文本核对自国家法律法规数据库与固定镜像 `lexifina/china-law@8cfb75cf/法律/出境入境管理法`。

本模块补齐第四章中 `EntryExit.StayAndResidence`（第29、30、32、33、34、39条）之外的全部15个条文：
1. 第31条居留证件不予签发五项情形与第2款“停留变居留”特批（须**设区的市级以上**公安机关出入境管理机构批准，
   严格高于第29/30/32/33/35条的县级以上层级），并显性刻画与第30条第1款、第34条第1款之间的规范衔接边界；
2. 第35条普通签证及停留居留证件换补发、第36条五类不予办理决定的最终决定效力、
   第37条事由相符与届满前离境义务（并联核第29条第3款累计延长封顶后的必然离境衔接）；
3. 第38条年满16周岁随身携带护照/证件查验与居留证件定期交验、第40条境内出生外国婴儿60日登记与死亡申报注销；
4. 第41–43条在华工作双证（工作许可 + 工作类居留证件）义务、禁止非法聘用、指导目录与留学生勤工助学制度及三类非法就业界定；
5. 第44条限居限办公与限期迁离及禁入限制区域、第45条聘用/招收单位报告与公众举报义务、第46条难民甄别与难民身份证件；
6. 第47–49条永久居留资格公安部审批、凭永久居留证件居留工作（区别于第41条双证架构）及公安部五项取消事由。
-/

namespace CnLaw.Semantics.Administrative.ExitEntryAndPassport.StayWorkAndPermanentResidence
open CnLaw CnLaw.Organization
open CnLaw.Semantics.EntryExit.StayAndResidence

@[legal_auxiliary "三值前提未确证时保留未定，避免越域推出肯定或否定结论"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

@[legal_auxiliary "对可缺失数值应用布尔测试，缺失时保持未定"]
private def test? {α : Type} (x : Option α) (p : α → Bool) : FactStatus :=
  match x with
  | none => .undetermined
  | some v => .ofBool (p v)

@[legal_auxiliary "三值前提门控展开辅助定理，不含独立法律判断"]
private theorem whenConfirmed_iff (c r : FactStatus) :
    whenConfirmed c r = .established ↔ c = .established ∧ r = .established := by
  cases c <;> cases r <;> decide

@[legal_auxiliary "三值逻辑合取展开辅助定理，不含独立法律判断"]
private theorem both_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取展开辅助定理，不含独立法律判断"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定展开辅助定理，不含独立法律判断"]
private theorem not_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值布尔提升还原辅助定理，不含独立法律判断"]
private theorem ofBool_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 第31条：居留证件拒发与停留变居留（设区的市级以上批准） -/

/-- 第31条居留证件拒发及第2款停留变居留特批输入。 -/
@[legal_model] structure ResidenceRefusalInput where
  /-- （一）所持签证类别属于不应办理外国人居留证件的。 -/
  visaNotForResidence : FactStatus
  /-- （二）在申请过程中弄虚作假的。 -/
  fraudInApplication : FactStatus
  /-- （三）不能按照规定提供相关证明材料的。 -/
  missingRequiredProof : FactStatus
  /-- （四）违反中国有关法律、行政法规，不适合在中国境内居留的。 -/
  violatedLawUnsuitable : FactStatus
  /-- （五）签发机关认为不宜签发外国人居留证件的其他情形。 -/
  otherUnsuitableByIssuer : FactStatus
  /-- 第2款：符合国家规定的专门人才、投资者或者出于人道等原因确需由停留变更为居留。 -/
  qualifiedStayToResidenceNeed : FactStatus
  /-- 第2款：经设区的市级以上地方人民政府公安机关出入境管理机构批准（县级机关无权特批）。 -/
  approvedByPrefecturePlusExitEntry : FactStatus

@[legal_model] structure ResidenceRefusalOutcome where
  refusedUnderPara1 : FactStatus
  stayToResidenceConversionApproved : FactStatus
  /-- 第2款特批可豁免第1款第1项（所持签证属不应办理居留证件），但不能豁免第2至5项实质拒发事由。 -/
  finalResidenceBarred : FactStatus

@[legal_model] def art31ResidenceRefusal :
    LegalModel (ResidenceRefusalInput → ResidenceRefusalOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 31, "1"⟩,
        "外国人有下列情形之一的，不予签发外国人居留证件：\n（一）所持签证类别属于不应办理外国人居留证件的；\n（二）在申请过程中弄虚作假的；\n（三）不能按照规定提供相关证明材料的；\n（四）违反中国有关法律、行政法规，不适合在中国境内居留的；\n（五）签发机关认为不宜签发外国人居留证件的其他情形。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 31, "2"⟩,
         "符合国家规定的专门人才、投资者或者出于人道等原因确需由停留变更为居留的外国人，经设区的市级以上地方人民政府公安机关出入境管理机构批准可以办理外国人居留证件。"⟩,
        .relatedProvision, "第31条第2款确立停留变居留的专门人才/投资者/人道特批通道及设区的市级以上审批层级。"⟩
     ]
     conclusion := "第31条第1款五项任一成立即不予签发居留证件；第2款专门人才、投资者或人道原因经设区的市级以上公安出入境管理机构批准，可突破第1项“签证类别不应办理居留证件”之限制由停留变更为居留，但不豁免造假、缺证、违法不适宜等第2至5项阻却事由。"
     scopeNote := "本条规范对象严格限于“外国人居留证件”，不直接替代外国人停留证件的拒发条件（后者另见《外国人入境出境管理条例》第21条）。"
     externalFacts := ["五项拒发事实、是否属专门人才/投资者/人道原因确需停留变居留、批准机关是否达到设区的市级以上。"] },
   fun r =>
     let otherFour := (r.fraudInApplication.or r.missingRequiredProof).or
       (r.violatedLawUnsuitable.or r.otherUnsuitableByIssuer)
     let para1 := r.visaNotForResidence.or otherFour
     let conv := r.qualifiedStayToResidenceNeed.and r.approvedByPrefecturePlusExitEntry
     let effectiveItem1 := r.visaNotForResidence.and conv.not
     { refusedUnderPara1 := para1
       stayToResidenceConversionApproved := conv
       finalResidenceBarred := effectiveItem1.or otherFour }⟩

/-- 停留变居留特批可解除第1项签证类别障碍，但无法覆盖第2至5项拒发事由（如申请弄虚作假）；
且若无设区的市级以上批准，仅凭专门人才或人道需求不足以解除第1项障碍。 -/
theorem art31Conversion_scope_and_limits (r : ResidenceRefusalInput)
    (h1 : r.visaNotForResidence = .established)
    (h2 : r.fraudInApplication = .negated)
    (h3 : r.missingRequiredProof = .negated)
    (h4 : r.violatedLawUnsuitable = .negated)
    (h5 : r.otherUnsuitableByIssuer = .negated) :
    ((art31ResidenceRefusal.expected { r with
        qualifiedStayToResidenceNeed := .established,
        approvedByPrefecturePlusExitEntry := .established }).finalResidenceBarred = .negated) ∧
    ((art31ResidenceRefusal.expected { r with
        qualifiedStayToResidenceNeed := .established,
        approvedByPrefecturePlusExitEntry := .negated }).finalResidenceBarred = .established) ∧
    ((art31ResidenceRefusal.expected { r with
        fraudInApplication := .established,
        qualifiedStayToResidenceNeed := .established,
        approvedByPrefecturePlusExitEntry := .established }).finalResidenceBarred = .established) := by
  simp [art31ResidenceRefusal, h1, h2, h3, h4, h5, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 规范衔接刻画（第30条第1款、第34条第1款 × 第31条）：
按期依第30条第1款向县级以上机构申请居留证件仅满足程序申请义务，若存在第31条拒发事由仍不予签发；
同时第34条第1款触发的是“停留证件”办理义务，本法第31条字面对象为“居留证件”，不产生同物义务与禁止矛盾。 -/
theorem art30_art31_filing_does_not_override_refusal (r : ResidenceRefusalInput)
    (hf : r.fraudInApplication = .established) :
    initialFiling.expected .established (some 15) .established = .established ∧
    (art31ResidenceRefusal.expected r).finalResidenceBarred = .established := by
  constructor
  · decide
  · simp only [art31ResidenceRefusal, hf, FactStatus.or]
    cases (r.visaNotForResidence.and (r.qualifiedStayToResidenceNeed.and r.approvedByPrefecturePlusExitEntry).not) <;> rfl

/-! ## 第35–38条：换补发、最终决定、事由相符与随身查验 -/

/-- 第35条：入境后普通签证及停留居留证件换发、补发申请条件。 -/
@[legal_model] structure DocumentReissueInput where
  foreignerAfterEntry : FactStatus
  damagedLostOrStolen : FactStatus
  otherStateApprovedReason : FactStatus
  appliedToLocalCountyPlusExitEntry : FactStatus

@[legal_model] def art35DocumentReissue : LegalModel (DocumentReissueInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 35, "1"⟩,
        "外国人入境后，所持的普通签证、停留居留证件损毁、遗失、被盗抢或者有符合国家规定的事由需要换发、补发的，应当按照规定向停留居留地县级以上地方人民政府公安机关出入境管理机构提出申请。"⟩
     methods := [.literal]
     conclusion := "外国人入境后普通签证或停留居留证件损毁、遗失、被盗抢或具国家规定换补事由时，应当向停留居留地县级以上地方公安出入境管理机构申请换发或补发。"
     scopeNote := "仅限普通签证及停留居留证件；外交、礼遇、公务签证不落入本条“普通签证”范围。"
     externalFacts := ["外国人入境后状态、证件损毁/遗失/被盗抢或其他国家规定事由、受理机关层级与地点。"] },
   fun r =>
     whenConfirmed (r.foreignerAfterEntry.and (r.damagedLostOrStolen.or r.otherStateApprovedReason))
       r.appliedToLocalCountyPlusExitEntry⟩

theorem art35DocumentReissue_iff (r : DocumentReissueInput) :
    (art35DocumentReissue.expected r = .established ↔
      r.foreignerAfterEntry = .established ∧
      (r.damagedLostOrStolen = .established ∨ r.otherStateApprovedReason = .established) ∧
      r.appliedToLocalCountyPlusExitEntry = .established) ∧
    (art35DocumentReissue.expected r = .negated ↔
      r.foreignerAfterEntry = .established ∧
      (r.damagedLostOrStolen = .established ∨ r.otherStateApprovedReason = .established) ∧
      r.appliedToLocalCountyPlusExitEntry = .negated) := by
  have whenConfirmed_neg_iff : ∀ c r : FactStatus,
      whenConfirmed c r = .negated ↔ c = .established ∧ r = .negated :=
    fun c r => by cases c <;> cases r <;> decide
  simp [art35DocumentReissue, whenConfirmed_iff, whenConfirmed_neg_iff, both_iff, either_iff, and_assoc]

/-- 第36条：公安机关出入境管理机构作出的五类不予办理决定为最终决定。 -/
@[legal_model, legal_non_action] inductive FinalAdminRefusalKind where
  | ordinaryVisaExtension
  | ordinaryVisaRenewal
  | ordinaryVisaReissuance
  | stayOrResidencePermit
  | residenceExtension
  deriving DecidableEq, Repr

@[legal_model] def art36FinalRefusalKinds : LegalModel (List FinalAdminRefusalKind) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 36, "1"⟩,
        "公安机关出入境管理机构作出的不予办理普通签证延期、换发、补发，不予办理外国人停留居留证件、不予延长居留期限的决定为最终决定。"⟩
     methods := [.literal]
     conclusion := "公安机关出入境管理机构作出的不予普通签证延期、换发、补发，不予停留居留证件以及不予延长居留期限五类决定具有法定最终效力。"
     scopeNote := "仅限本条明列五类不予办理决定；区别于第64条复议终局（强制措施）与第81条第2款公安部驱逐出境终局，亦显著区别于《护照法》第6条普通护照拒发可复议可诉讼。"
     externalFacts := ["决定机关是否为公安机关出入境管理机构及决定事项是否属本条五类之一。"] },
   [.ordinaryVisaExtension, .ordinaryVisaRenewal, .ordinaryVisaReissuance,
    .stayOrResidencePermit, .residenceExtension]⟩

@[legal_model] def art36FinalRefusalTerms : LegalModel.EnumerationMapping art36FinalRefusalKinds where
  entries := [
    ("不予办理普通签证延期", [.ordinaryVisaExtension]),
    ("换发", [.ordinaryVisaRenewal]),
    ("补发", [.ordinaryVisaReissuance]),
    ("不予办理外国人停留居留证件", [.stayOrResidencePermit]),
    ("不予延长居留期限", [.residenceExtension])
  ]

@[legal_model] def art36IsFinalDecision :
    LegalModel (FactStatus → Option FinalAdminRefusalKind → FactStatus) :=
  ⟨{ source := art36FinalRefusalKinds.reading.source
     methods := [.literal]
     conclusion := "由公安机关出入境管理机构作出且属于本条五类不予办理决定之一的，构成最终决定。"
     scopeNote := "未核定决定类别时保留未决，不自动扩大终局决定范围。"
     externalFacts := ["作出机关身份与决定所属类别。"] },
   fun byPoliceExitEntry kind =>
     match kind with
     | none => .undetermined
     | some _ => byPoliceExitEntry⟩

theorem art36IsFinalDecision_iff (org : FactStatus) (k : FinalAdminRefusalKind) :
    (art36IsFinalDecision.expected org (some k) = .established ↔ org = .established) ∧
    (art36IsFinalDecision.expected org (some k) = .negated ↔ org = .negated) := by
  simp [art36IsFinalDecision]

/-- 第37条：在华停留居留外国人不得从事与事由不符活动且须在届满前离境。 -/
@[legal_model] structure StayConductInput where
  foreignerStayingOrResiding : FactStatus
  activityMatchesPurpose : FactStatus
  departedBeforeExpiry : FactStatus

@[legal_model] def art37StayConduct : LegalModel (StayConductInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 37, "1"⟩,
        "外国人在中国境内停留居留，不得从事与停留居留事由不相符的活动，并应当在规定的停留居留期限届满前离境。"⟩
     methods := [.literal]
     conclusion := "外国人在华停留居留须同时遵守不从事与事由不符的活动，以及在规定期限届满前离境两项义务。"
     scopeNote := "违反事由相符的后果见第81条限期出境及第43/80条非法就业；逾期滞留构成非法居留见第78条。"
     externalFacts := ["在华停留居留身份、活动与许可事由一致性及是否在期限届满前离境。"] },
   fun r =>
     whenConfirmed r.foreignerStayingOrResiding (r.activityMatchesPurpose.and r.departedBeforeExpiry)⟩

theorem art37StayConduct_iff (r : StayConductInput) :
    (art37StayConduct.expected r = .established ↔
      r.foreignerStayingOrResiding = .established ∧
      r.activityMatchesPurpose = .established ∧
      r.departedBeforeExpiry = .established) ∧
    (art37StayConduct.expected r = .negated ↔
      r.foreignerStayingOrResiding = .established ∧
      (r.activityMatchesPurpose = .negated ∨ r.departedBeforeExpiry = .negated)) := by
  by_cases h : r.foreignerStayingOrResiding = .established
  · simp [art37StayConduct, whenConfirmed, h, both_iff, FactStatus.and_eq_negated_iff]
  · simp [art37StayConduct, whenConfirmed, h]

/-- 规范衔接刻画（第29条第3款 × 第37条）：
当外国人签证累计延长期限已达原注明期限时，第29条第3款禁止任何大于0日的再延长；
此时未离境者直接触发第37条违反，两条款首尾衔接而非冲突。 -/
theorem art37_art29_cap_reached_forces_departure (orig extra : Nat) (hPos : 1 ≤ extra) :
    extensionTotal.expected (some orig) orig extra = .negated ∧
    art37StayConduct.expected ⟨.established, .established, .negated⟩ = .negated := by
  constructor
  · have hlt : ¬ (orig + extra ≤ orig) := by omega
    change FactStatus.ofBool (decide (orig + extra ≤ orig)) = .negated
    simp [hlt, FactStatus.ofBool]
  · decide

/-- 第38条：年满16周岁随身携带证件接受查验，以及居留外国人按规定时间到县级以上公安机关交验居留证件。 -/
@[legal_model] structure CarryAndInspectInput where
  foreignerStayingOrResiding : FactStatus
  /-- 已满周岁数；未核定为 none。 -/
  ageYears : Option Nat
  carryingRequiredDoc : FactStatus
  acceptedPoliceInspection : FactStatus
  isResidingInChina : FactStatus
  presentedResidencePermitOnTimeToCountyPlusPolice : FactStatus

@[legal_model] structure CarryAndInspectOutcome where
  carryDutyApplies : FactStatus
  carryAndInspectCompliant : FactStatus
  periodicResidenceCheckCompliant : FactStatus

@[legal_model] def art38CarryAndInspect :
    LegalModel (CarryAndInspectInput → CarryAndInspectOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 38, "1"⟩,
        "年满十六周岁的外国人在中国境内停留居留，应当随身携带本人的护照或者其他国际旅行证件，或者外国人停留居留证件，接受公安机关的查验。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 38, "2"⟩,
         "在中国境内居留的外国人，应当在规定的时间内到居留地县级以上地方人民政府公安机关交验外国人居留证件。"⟩,
        .relatedProvision, "第38条第2款规定在华居留外国人的定期交验居留证件义务。"⟩
     ]
     conclusion := "年满16周岁（含16周岁）的在华停留居留外国人负有随身携带护照/国际旅行证件或停留居留证件并接受公安机关查验的义务；未满16周岁不适用第1款随身携带义务；在华居留外国人另负按期向居留地县级以上公安机关交验居留证件义务。"
     scopeNote := "16周岁边界与第61条不适用拘留审查、第78条第2款监护人责任及《护照法》第7条有效期分界保持一致，均以满16周岁当日为分界。"
     externalFacts := ["在华停留居留身份、实际周岁数、随身持证与配合查验情况、定期交验事实。"] },
   fun r =>
     let ageGate := test? r.ageYears (fun a => decide (16 ≤ a))
     let dutyApplies := r.foreignerStayingOrResiding.and ageGate
     { carryDutyApplies := dutyApplies
       carryAndInspectCompliant := whenConfirmed dutyApplies
         (r.carryingRequiredDoc.and r.acceptedPoliceInspection)
       periodicResidenceCheckCompliant :=
         whenConfirmed r.isResidingInChina r.presentedResidencePermitOnTimeToCountyPlusPolice }⟩

/-- 15周岁不触发第38条第1款随身携带义务，16周岁整触发，年龄缺失保留未决。 -/
theorem art38CarryDuty_age16_boundary (r : CarryAndInspectInput)
    (hf : r.foreignerStayingOrResiding = .established) :
    (art38CarryAndInspect.expected { r with ageYears := some 15 }).carryDutyApplies = .negated ∧
    (art38CarryAndInspect.expected { r with ageYears := some 16 }).carryDutyApplies = .established ∧
    (art38CarryAndInspect.expected { r with ageYears := none }).carryDutyApplies = .undetermined := by
  simp [art38CarryAndInspect, hf, test?, FactStatus.ofBool, FactStatus.and]

/-! ## 第40–46条：出生死亡登记、工作双证、非法就业、限居与难民 -/

/-- 第40条：境内出生外国婴儿60日登记与外国人境内死亡申报注销。 -/
@[legal_model] structure BirthAndDeathRegInput where
  foreignInfantBornInChina : FactStatus
  filedByParentOrAgent : FactStatus
  hasBirthCertificate : FactStatus
  filedAtParentsCountyPlusExitEntry : FactStatus
  daysSinceBirth : Option Nat
  foreignerDiedInChina : FactStatus
  declaredByFamilyGuardianOrAgent : FactStatus
  hasDeathCertificate : FactStatus
  declaredToCountyPlusExitEntry : FactStatus

@[legal_model] structure BirthAndDeathRegOutcome where
  birthRegistrationCompliant : FactStatus
  deathCancellationCompliant : FactStatus

@[legal_model] def art40BirthAndDeathReg :
    LegalModel (BirthAndDeathRegInput → BirthAndDeathRegOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 40, "1"⟩,
        "在中国境内出生的外国婴儿，其父母或者代理人应当在婴儿出生六十日内，持该婴儿的出生证明到父母停留居留地县级以上地方人民政府公安机关出入境管理机构为其办理停留或者居留登记。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 40, "2"⟩,
         "外国人在中国境内死亡的，其家属、监护人或者代理人，应当按照规定，持该外国人的死亡证明向县级以上地方人民政府公安机关出入境管理机构申报，注销外国人停留居留证件。"⟩,
        .relatedProvision, "第40条第2款规定外国人境内死亡申报注销停留居留证件义务。"⟩
     ]
     conclusion := "境内出生外国婴儿须由父母或代理人在出生60日内（含第60日）持出生证明到父母停留居留地县级以上公安出入境管理机构登记；境内死亡须由家属、监护人或代理人持死亡证明向县级以上公安出入境管理机构申报注销。"
     scopeNote := "第40条第2款未在法律正文写明死亡申报具体日数，留待配套规定核定；第1款60日含第60日。"
     externalFacts := ["出生/死亡事实、申报主体身份、证明文件、受理机构与出生起计日数。"] },
   fun r =>
     { birthRegistrationCompliant := whenConfirmed r.foreignInfantBornInChina
         (FactStatus.all
           [r.filedByParentOrAgent, r.hasBirthCertificate, r.filedAtParentsCountyPlusExitEntry,
            test? r.daysSinceBirth (fun d => decide (d ≤ 60))])
       deathCancellationCompliant := whenConfirmed r.foreignerDiedInChina
         (FactStatus.all
           [r.declaredByFamilyGuardianOrAgent, r.hasDeathCertificate, r.declaredToCountyPlusExitEntry]) }⟩

/-- 新生儿登记第60日符合，第61日超时，缺日数未决。 -/
theorem art40BirthReg_60day_boundary (r : BirthAndDeathRegInput)
    (h1 : r.foreignInfantBornInChina = .established)
    (h2 : r.filedByParentOrAgent = .established)
    (h3 : r.hasBirthCertificate = .established)
    (h4 : r.filedAtParentsCountyPlusExitEntry = .established) :
    (art40BirthAndDeathReg.expected { r with daysSinceBirth := some 60 }).birthRegistrationCompliant = .established ∧
    (art40BirthAndDeathReg.expected { r with daysSinceBirth := some 61 }).birthRegistrationCompliant = .negated ∧
    (art40BirthAndDeathReg.expected { r with daysSinceBirth := none }).birthRegistrationCompliant = .undetermined := by
  simp [art40BirthAndDeathReg, whenConfirmed, h1, h2, h3, h4, test?, FactStatus.all,
    FactStatus.ofBool, FactStatus.and]

/-- 第41条：在华工作双证要求与禁止非法聘用。 -/
@[legal_model] structure ForeignerWorkPermitInput where
  foreignerWorkingInChina : FactStatus
  holdsWorkPermit : FactStatus
  holdsWorkResidencePermit : FactStatus
  holdsPermanentResidencePermit : FactStatus

@[legal_model] structure ForeignerWorkPermitOutcome where
  dualPermitSatisfied : FactStatus
  employerHiringLawful : FactStatus

@[legal_model] def art41WorkDualPermit :
    LegalModel (ForeignerWorkPermitInput → ForeignerWorkPermitOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 41, "1"⟩,
        "外国人在中国境内工作，应当按照规定取得工作许可和工作类居留证件。任何单位和个人不得聘用未取得工作许可和工作类居留证件的外国人。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 41, "2"⟩,
         "外国人在中国境内工作管理办法由国务院规定。"⟩,
        .relatedProvision, "第41条第2款转致国务院制定工作管理办法。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 48, "1"⟩,
         "取得永久居留资格的外国人，凭永久居留证件在中国境内居留和工作，凭本人的护照和永久居留证件出境入境。"⟩,
        .relatedProvision, "第48条明文允许取得永久居留资格的外国人凭永久居留证件在华工作。"⟩
     ]
     conclusion := "一般外国人在华工作及任何单位/个人聘用外国人，均须同时具备工作许可与工作类居留证件两证齐备；仅持其中一证仍不满足第41条双证要件；取得永久居留资格者依第48条凭永久居留证件在华工作。"
     scopeNote := "留学生勤工助学按第42条第2款与第43条第3项特别制度另核。"
     externalFacts := ["外国人工作事实、工作许可、工作类居留证件及永久居留证件持有状态。"] },
   fun r =>
     let dual := r.holdsWorkPermit.and r.holdsWorkResidencePermit
     let allowed := dual.or r.holdsPermanentResidencePermit
     { dualPermitSatisfied := whenConfirmed r.foreignerWorkingInChina dual
       employerHiringLawful := whenConfirmed r.foreignerWorkingInChina allowed }⟩

/-- 仅持工作许可或仅持工作类居留证件（且无永久居留资格）均不满足第41条双证要求。 -/
theorem art41WorkDualPermit_requires_both :
    (art41WorkDualPermit.expected ⟨.established, .established, .negated, .negated⟩).dualPermitSatisfied = .negated ∧
    (art41WorkDualPermit.expected ⟨.established, .negated, .established, .negated⟩).dualPermitSatisfied = .negated ∧
    (art41WorkDualPermit.expected ⟨.established, .established, .established, .negated⟩).dualPermitSatisfied = .established ∧
    (art41WorkDualPermit.expected ⟨.established, .negated, .negated, .established⟩).employerHiringLawful = .established := by
  decide

/-- 第41条全分量全称刻画：对任意工作事实与三项证件三态，完整锁定双证要件与用人单位聘用合法性（含第48条永久居留例外）。 -/
theorem art41WorkDualPermit_spec (r : ForeignerWorkPermitInput) :
    ((art41WorkDualPermit.expected r).dualPermitSatisfied = .established ↔
      r.foreignerWorkingInChina = .established ∧
      r.holdsWorkPermit = .established ∧ r.holdsWorkResidencePermit = .established) ∧
    ((art41WorkDualPermit.expected r).dualPermitSatisfied = .negated ↔
      r.foreignerWorkingInChina = .established ∧
      (r.holdsWorkPermit = .negated ∨ r.holdsWorkResidencePermit = .negated)) ∧
    ((art41WorkDualPermit.expected r).employerHiringLawful = .established ↔
      r.foreignerWorkingInChina = .established ∧
      ((r.holdsWorkPermit = .established ∧ r.holdsWorkResidencePermit = .established) ∨
        r.holdsPermanentResidencePermit = .established)) ∧
    ((art41WorkDualPermit.expected r).employerHiringLawful = .negated ↔
      r.foreignerWorkingInChina = .established ∧
      (r.holdsWorkPermit = .negated ∨ r.holdsWorkResidencePermit = .negated) ∧
      r.holdsPermanentResidencePermit = .negated) := by
  have whenConfirmed_neg_iff : ∀ c r : FactStatus,
      whenConfirmed c r = .negated ↔ c = .established ∧ r = .negated :=
    fun c r => by cases c <;> cases r <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art41WorkDualPermit, whenConfirmed_iff, both_iff]
  · simp [art41WorkDualPermit, whenConfirmed_neg_iff, FactStatus.and_eq_negated_iff]
  · simp [art41WorkDualPermit, whenConfirmed_iff, either_iff, both_iff]
  · simp [art41WorkDualPermit, whenConfirmed_neg_iff,
      FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

/-- 第42条：工作指导目录与外国留学生勤工助学管理制度制定权限。 -/
@[legal_model] structure WorkGuidanceSystemInput where
  hrssAndForeignExpertsJointCatalogue : FactStatus
  periodicAdjustmentConducted : FactStatus
  moeJointWorkStudyRulesSet : FactStatus
  scopeAndTimeLimitsPrescribed : FactStatus

@[legal_model] structure WorkGuidanceSystemOutcome where
  guidanceCatalogueCompliant : FactStatus
  workStudyRegimeCompliant : FactStatus

@[legal_model] def art42WorkGuidanceSystem :
    LegalModel (WorkGuidanceSystemInput → WorkGuidanceSystemOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 42, "1"⟩,
        "国务院人力资源社会保障主管部门、外国专家主管部门会同国务院有关部门根据经济社会发展需要和人力资源供求状况制定并定期调整外国人在中国境内工作指导目录。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 42, "2"⟩,
         "国务院教育主管部门会同国务院有关部门建立外国留学生勤工助学管理制度，对外国留学生勤工助学的岗位范围和时限作出规定。"⟩,
        .relatedProvision, "第42条第2款确立国务院教育主管部门会同有关部门规定勤工助学岗位范围和时限之职责。"⟩
     ]
     conclusion := "工作指导目录由人社与外国专家主管部门会同制定并定期调整；留学生勤工助学制度由教育主管部门会同建立并须涵盖岗位范围与时限两要素。"
     scopeNote := "仅核制度建设与法定要素完备性，具体目录与时限以现行部门规章为准。"
     externalFacts := ["联合制定主体、定期调整状态及岗位范围与时限是否明文规定。"] },
   fun r =>
     { guidanceCatalogueCompliant := r.hrssAndForeignExpertsJointCatalogue.and r.periodicAdjustmentConducted
       workStudyRegimeCompliant := r.moeJointWorkStudyRulesSet.and r.scopeAndTimeLimitsPrescribed }⟩

theorem art42WorkGuidanceSystem_spec (r : WorkGuidanceSystemInput) :
    ((art42WorkGuidanceSystem.expected r).guidanceCatalogueCompliant = .established ↔
      r.hrssAndForeignExpertsJointCatalogue = .established ∧ r.periodicAdjustmentConducted = .established) ∧
    ((art42WorkGuidanceSystem.expected r).guidanceCatalogueCompliant = .negated ↔
      r.hrssAndForeignExpertsJointCatalogue = .negated ∨ r.periodicAdjustmentConducted = .negated) ∧
    ((art42WorkGuidanceSystem.expected r).workStudyRegimeCompliant = .established ↔
      r.moeJointWorkStudyRulesSet = .established ∧ r.scopeAndTimeLimitsPrescribed = .established) ∧
    ((art42WorkGuidanceSystem.expected r).workStudyRegimeCompliant = .negated ↔
      r.moeJointWorkStudyRulesSet = .negated ∨ r.scopeAndTimeLimitsPrescribed = .negated) := by
  simp [art42WorkGuidanceSystem, both_iff, FactStatus.and_eq_negated_iff]

/-- 第43条：非法就业的三类法定情形。 -/
@[legal_model] structure IllegalEmploymentInput where
  isForeignerWorkingInChina : FactStatus
  withoutRequiredDualPermits : FactStatus
  exceedsWorkPermitScope : FactStatus
  foreignStudentExceedsWorkStudyScopeOrTime : FactStatus

@[legal_model] def art43IllegalEmployment : LegalModel (IllegalEmploymentInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 43, "1"⟩,
        "外国人有下列行为之一的，属于非法就业：\n（一）未按照规定取得工作许可和工作类居留证件在中国境内工作的；\n（二）超出工作许可限定范围在中国境内工作的；\n（三）外国留学生违反勤工助学管理规定，超出规定的岗位范围或者时限在中国境内工作的。"⟩
     methods := [.literal]
     conclusion := "外国人在华工作具有未依法取得双证、超出工作许可限定范围或留学生超出勤工助学规定岗位范围/时限三类行为之一的，构成非法就业。"
     scopeNote := "相应罚则见第80条，遣送出境依据见第62条第1款第3项；持永久居留证件工作者依第48条不构成第1项非法就业。"
     externalFacts := ["在华工作事实、双证取得情况、工作许可范围及留学生勤工助学岗位范围与时限。"] },
   fun r =>
     whenConfirmed r.isForeignerWorkingInChina
       (r.withoutRequiredDualPermits.or
         (r.exceedsWorkPermitScope.or r.foreignStudentExceedsWorkStudyScopeOrTime))⟩

theorem art43IllegalEmployment_iff (r : IllegalEmploymentInput) :
    (art43IllegalEmployment.expected r = .established ↔
      r.isForeignerWorkingInChina = .established ∧
      (r.withoutRequiredDualPermits = .established ∨
       r.exceedsWorkPermitScope = .established ∨
       r.foreignStudentExceedsWorkStudyScopeOrTime = .established)) ∧
    (art43IllegalEmployment.expected r = .negated ↔
      r.isForeignerWorkingInChina = .established ∧
      r.withoutRequiredDualPermits = .negated ∧
      r.exceedsWorkPermitScope = .negated ∧
      r.foreignStudentExceedsWorkStudyScopeOrTime = .negated) := by
  by_cases h : r.isForeignerWorkingInChina = .established
  · simp [art43IllegalEmployment, whenConfirmed, h,
      either_iff, FactStatus.or_eq_negated_iff]
  · simp [art43IllegalEmployment, whenConfirmed, h]

/-- 第44条：限制设立居住或办公场所、限期迁离与未经批准禁止进入限制区域。 -/
@[legal_model] structure RestrictedZoneInput where
  securityNeed : FactStatus
  orderedByPoliceOrStateSecurity : FactStatus
  alreadyEstablishedInRestrictedPlace : FactStatus
  enteringRestrictedZone : FactStatus
  entryApproved : FactStatus

@[legal_model] structure RestrictedZoneOutcome where
  locationRestrictionAuthorized : FactStatus
  relocationOrderAuthorized : FactStatus
  zoneEntryLawful : FactStatus

@[legal_model] def art44RestrictedZone : LegalModel (RestrictedZoneInput → RestrictedZoneOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 44, "1"⟩,
        "根据维护国家安全、公共安全的需要，公安机关、国家安全机关可以限制外国人、外国机构在某些地区设立居住或者办公场所；对已经设立的，可以限期迁离。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 44, "2"⟩,
         "未经批准，外国人不得进入限制外国人进入的区域。"⟩,
        .relatedProvision, "第44条第2款规定外国人未经批准不得进入限制区域之绝对禁令。"⟩
     ]
     conclusion := "公安机关或国家安全机关基于维护国家安全、公共安全需要，可限制外国人及外国机构在特定地区设立居所或办公场所，并对已设立者责令限期迁离；未经批准，外国人不得进入限制进入区域。"
     scopeNote := "违反本条的处罚与强制迁离规则见第77条。"
     externalFacts := ["安全需要、决定机关类别、是否已设立场所、是否进入限制区域及是否获批。"] },
   fun r =>
     let auth := r.securityNeed.and r.orderedByPoliceOrStateSecurity
     { locationRestrictionAuthorized := auth
       relocationOrderAuthorized := auth.and r.alreadyEstablishedInRestrictedPlace
       zoneEntryLawful := r.enteringRestrictedZone.not.or r.entryApproved }⟩

theorem art44RestrictedZone_spec (r : RestrictedZoneInput) :
    ((art44RestrictedZone.expected r).relocationOrderAuthorized = .established ↔
      r.securityNeed = .established ∧ r.orderedByPoliceOrStateSecurity = .established ∧
      r.alreadyEstablishedInRestrictedPlace = .established) ∧
    ((art44RestrictedZone.expected r).zoneEntryLawful = .established ↔
      r.enteringRestrictedZone = .negated ∨ r.entryApproved = .established) := by
  simp [art44RestrictedZone, both_iff, either_iff, not_iff, and_assoc]

/-- 第45条：聘用/招收单位报告义务与公民、法人或其他组织及时举报义务。 -/
@[legal_model] structure ReportingDutiesInput where
  employsForeignerOrAdmitsForeignStudent : FactStatus
  unitReportedToLocalPolice : FactStatus
  discoveredIllegalEntryStayOrWork : FactStatus
  publicReportedTimelyToLocalPolice : FactStatus

@[legal_model] structure ReportingDutiesOutcome where
  unitReportingCompliant : FactStatus
  publicReportingCompliant : FactStatus

@[legal_model] def art45ReportingDuties :
    LegalModel (ReportingDutiesInput → ReportingDutiesOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 45, "1"⟩,
        "聘用外国人工作或者招收外国留学生的单位，应当按照规定向所在地公安机关报告有关信息。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 45, "2"⟩,
         "公民、法人或者其他组织发现外国人有非法入境、非法居留、非法就业情形的，应当及时向所在地公安机关报告。"⟩,
        .relatedProvision, "第45条第2款规定发现“三非”外国人时的及时报告义务。"⟩
     ]
     conclusion := "聘用外国人或招收外国留学生的单位须按规定向所在地公安机关报告信息；任何公民、法人或其他组织发现外国人非法入境、居留或就业的，应及时向所在地公安机关报告。"
     scopeNote := "仅核报告义务触发与履行，本法第七章未对一般公众未举报另设行政罚款。"
     externalFacts := ["聘用/招收主体身份、发现三非情形事实及向所在地公安机关报告情况。"] },
   fun r =>
     { unitReportingCompliant := whenConfirmed r.employsForeignerOrAdmitsForeignStudent r.unitReportedToLocalPolice
       publicReportingCompliant := whenConfirmed r.discoveredIllegalEntryStayOrWork r.publicReportedTimelyToLocalPolice }⟩

theorem art45ReportingDuties_spec (r : ReportingDutiesInput) :
    ((art45ReportingDuties.expected r).unitReportingCompliant = .established ↔
      r.employsForeignerOrAdmitsForeignStudent = .established ∧ r.unitReportedToLocalPolice = .established) ∧
    ((art45ReportingDuties.expected r).unitReportingCompliant = .negated ↔
      r.employsForeignerOrAdmitsForeignStudent = .established ∧ r.unitReportedToLocalPolice = .negated) ∧
    ((art45ReportingDuties.expected r).publicReportingCompliant = .established ↔
      r.discoveredIllegalEntryStayOrWork = .established ∧ r.publicReportedTimelyToLocalPolice = .established) ∧
    ((art45ReportingDuties.expected r).publicReportingCompliant = .negated ↔
      r.discoveredIllegalEntryStayOrWork = .established ∧ r.publicReportedTimelyToLocalPolice = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : r.employsForeignerOrAdmitsForeignStudent = .established <;>
      simp [art45ReportingDuties, whenConfirmed, h]
  · by_cases h : r.employsForeignerOrAdmitsForeignStudent = .established <;>
      simp [art45ReportingDuties, whenConfirmed, h]
  · by_cases h : r.discoveredIllegalEntryStayOrWork = .established <;>
      simp [art45ReportingDuties, whenConfirmed, h]
  · by_cases h : r.discoveredIllegalEntryStayOrWork = .established <;>
      simp [art45ReportingDuties, whenConfirmed, h]

/-- 第46条：难民地位申请人甄别期间停留与被认定难民停留居留规则。 -/
@[legal_model] structure RefugeeStatusInput where
  applyingForRefugeeStatus : FactStatus
  inScreeningPeriod : FactStatus
  holdsPoliceTemporaryId : FactStatus
  recognizedAsRefugee : FactStatus
  holdsPoliceRefugeeId : FactStatus

@[legal_model] structure RefugeeStatusOutcome where
  mayStayDuringScreening : FactStatus
  mayStayOrResideAsRefugee : FactStatus

@[legal_model] def art46RefugeeStay : LegalModel (RefugeeStatusInput → RefugeeStatusOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 46, "1"⟩,
        "申请难民地位的外国人，在难民地位甄别期间，可以凭公安机关签发的临时身份证明在中国境内停留；被认定为难民的外国人，可以凭公安机关签发的难民身份证件在中国境内停留居留。"⟩
     methods := [.literal]
     conclusion := "难民地位申请人在甄别期间凭公安机关签发的临时身份证明可在华停留；被认定为难民后凭公安机关签发的难民身份证件可在华停留居留。"
     scopeNote := "仅核两阶段持证合法停留/居留权限，不替代难民地位实质甄别标准。"
     externalFacts := ["申请与甄别状态、难民认定结论以及公安机关签发临时身份证明或难民身份证件的持证情况。"] },
   fun r =>
     { mayStayDuringScreening := FactStatus.all
         [r.applyingForRefugeeStatus, r.inScreeningPeriod, r.holdsPoliceTemporaryId]
       mayStayOrResideAsRefugee := r.recognizedAsRefugee.and r.holdsPoliceRefugeeId }⟩

theorem art46RefugeeStay_spec (r : RefugeeStatusInput) :
    ((art46RefugeeStay.expected r).mayStayDuringScreening = .established ↔
      r.applyingForRefugeeStatus = .established ∧ r.inScreeningPeriod = .established ∧
      r.holdsPoliceTemporaryId = .established) ∧
    ((art46RefugeeStay.expected r).mayStayDuringScreening = .negated ↔
      r.applyingForRefugeeStatus = .negated ∨ r.inScreeningPeriod = .negated ∨
      r.holdsPoliceTemporaryId = .negated) ∧
    ((art46RefugeeStay.expected r).mayStayOrResideAsRefugee = .established ↔
      r.recognizedAsRefugee = .established ∧ r.holdsPoliceRefugeeId = .established) ∧
    ((art46RefugeeStay.expected r).mayStayOrResideAsRefugee = .negated ↔
      r.recognizedAsRefugee = .negated ∨ r.holdsPoliceRefugeeId = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art46RefugeeStay, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff,
    neg_eq_symm, both_iff, FactStatus.and_eq_negated_iff]

/-! ## 第二节 永久居留（第47–49条） -/

/-- 第47条：永久居留资格取得（实质条件 + 本人申请 + 公安部批准）。 -/
@[legal_model] structure PermanentResidenceGrantInput where
  outstandingContribution : FactStatus
  meetsOtherStatutoryCriteria : FactStatus
  personalApplicationFiled : FactStatus
  approvedByMps : FactStatus

@[legal_model] def art47PermanentResidenceGrant :
    LegalModel (PermanentResidenceGrantInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 47, "1"⟩,
        "对中国经济社会发展作出突出贡献或者符合其他在中国境内永久居留条件的外国人，经本人申请和公安部批准，取得永久居留资格。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 47, "2"⟩,
         "外国人在中国境内永久居留的审批管理办法由公安部、外交部会同国务院有关部门规定。"⟩,
        .relatedProvision, "第47条第2款规定永久居留审批管理办法的部委联合制定权限。"⟩
     ]
     conclusion := "取得永久居留资格须同时满足突出贡献或其他永久居留条件之一、经本人申请，并获公安部批准（地方公安机关无最终批准权）。"
     scopeNote := "仅核本条三项法定要件，具体投资额、任职年限或家庭团聚门槛依第2款配套办法核定。"
     externalFacts := ["突出贡献或其他法定条件、本人申请及公安部批准决定。"] },
   fun r => FactStatus.all
     [r.outstandingContribution.or r.meetsOtherStatutoryCriteria,
      r.personalApplicationFiled, r.approvedByMps]⟩

theorem art47PermanentResidenceGrant_iff (r : PermanentResidenceGrantInput) :
    (art47PermanentResidenceGrant.expected r = .established ↔
      (r.outstandingContribution = .established ∨ r.meetsOtherStatutoryCriteria = .established) ∧
      r.personalApplicationFiled = .established ∧
      r.approvedByMps = .established) ∧
    (art47PermanentResidenceGrant.expected r = .negated ↔
      (r.outstandingContribution = .negated ∧ r.meetsOtherStatutoryCriteria = .negated) ∨
      r.personalApplicationFiled = .negated ∨
      r.approvedByMps = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art47PermanentResidenceGrant, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff,
    neg_eq_symm, either_iff, FactStatus.or_eq_negated_iff]

/-- 第48条：永久居留外国人的境内居留工作权与出入境持证规则。 -/
@[legal_model] structure PermanentResidentRightsInput where
  hasPermanentResidenceQual : FactStatus
  holdsPermanentResidenceCard : FactStatus
  holdsOwnPassport : FactStatus

@[legal_model] structure PermanentResidentRightsOutcome where
  mayResideAndWorkInChina : FactStatus
  mayExitAndEnterChina : FactStatus

@[legal_model] def art48PermanentResidentRights :
    LegalModel (PermanentResidentRightsInput → PermanentResidentRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 48, "1"⟩,
        "取得永久居留资格的外国人，凭永久居留证件在中国境内居留和工作，凭本人的护照和永久居留证件出境入境。"⟩
     methods := [.literal]
     conclusion := "取得永久居留资格的外国人凭永久居留证件即可在华居留和工作；出境入境须同时凭本人护照与永久居留证件（免办签证亦与第22条第2项呼应）。"
     scopeNote := "境内居留工作不要求另持护照，但口岸出境入境须双证（护照+永久居留证件）齐备。"
     externalFacts := ["永久居留资格有效状态、永久居留证件与本人护照持有状态。"] },
   fun r =>
     let base := r.hasPermanentResidenceQual.and r.holdsPermanentResidenceCard
     { mayResideAndWorkInChina := base
       mayExitAndEnterChina := base.and r.holdsOwnPassport }⟩

theorem art48PermanentResidentRights_spec (r : PermanentResidentRightsInput) :
    ((art48PermanentResidentRights.expected r).mayResideAndWorkInChina = .established ↔
      r.hasPermanentResidenceQual = .established ∧ r.holdsPermanentResidenceCard = .established) ∧
    ((art48PermanentResidentRights.expected r).mayResideAndWorkInChina = .negated ↔
      r.hasPermanentResidenceQual = .negated ∨ r.holdsPermanentResidenceCard = .negated) ∧
    ((art48PermanentResidentRights.expected r).mayExitAndEnterChina = .established ↔
      r.hasPermanentResidenceQual = .established ∧ r.holdsPermanentResidenceCard = .established ∧
      r.holdsOwnPassport = .established) ∧
    ((art48PermanentResidentRights.expected r).mayExitAndEnterChina = .negated ↔
      r.hasPermanentResidenceQual = .negated ∨ r.holdsPermanentResidenceCard = .negated ∨
      r.holdsOwnPassport = .negated) := by
  simp [art48PermanentResidentRights, both_iff, FactStatus.and_eq_negated_iff, and_assoc, or_assoc]

/-- 第49条：公安部决定取消外国人永久居留资格的五项情形。 -/
@[legal_model] structure PermanentResidenceRevokeInput where
  decidedByMps : FactStatus
  harmedNationalSecurityOrInterests : FactStatus
  sentencedToExpulsion : FactStatus
  obtainedByFraud : FactStatus
  failedMinimumStayInChina : FactStatus
  otherUnsuitable : FactStatus

@[legal_model] def art49PermanentResidenceRevoke :
    LegalModel (PermanentResidenceRevokeInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 49, "1"⟩,
        "外国人有下列情形之一的，由公安部决定取消其在中国境内永久居留资格：\n（一）对中国国家安全和利益造成危害的；\n（二）被处驱逐出境的；\n（三）弄虚作假骗取在中国境内永久居留资格的；\n（四）在中国境内居留未达到规定时限的；\n（五）不适宜在中国境内永久居留的其他情形。"⟩
     methods := [.literal]
     conclusion := "取消永久居留资格专属公安部决定，且须具备危害国家安全利益、被处驱逐出境、弄虚作假骗取、在华居留未达规定时限或其他不适宜情形五项之一。"
     scopeNote := "第4项“规定时限”由第47条第2款配套审批管理办法具体规定，本模型保留为外部核定事实。"
     externalFacts := ["决定机关是否为公安部以及五项法定取消事由的事实核定。"] },
   fun r =>
     r.decidedByMps.and
       ((r.harmedNationalSecurityOrInterests.or r.sentencedToExpulsion).or
        (r.obtainedByFraud.or (r.failedMinimumStayInChina.or r.otherUnsuitable)))⟩

theorem art49PermanentResidenceRevoke_iff (r : PermanentResidenceRevokeInput) :
    (art49PermanentResidenceRevoke.expected r = .established ↔
      r.decidedByMps = .established ∧
      (r.harmedNationalSecurityOrInterests = .established ∨
       r.sentencedToExpulsion = .established ∨
       r.obtainedByFraud = .established ∨
       r.failedMinimumStayInChina = .established ∨
       r.otherUnsuitable = .established)) ∧
    (art49PermanentResidenceRevoke.expected r = .negated ↔
      r.decidedByMps = .negated ∨
      (r.harmedNationalSecurityOrInterests = .negated ∧
       r.sentencedToExpulsion = .negated ∧
       r.obtainedByFraud = .negated ∧
       r.failedMinimumStayInChina = .negated ∧
       r.otherUnsuitable = .negated)) := by
  simp [art49PermanentResidenceRevoke, both_iff, FactStatus.and_eq_negated_iff,
    either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

-- 回归检验：核对第31、35–38、40–49条全部15条法源定位。
example :
    [art31ResidenceRefusal.reading.source, art35DocumentReissue.reading.source,
     art36FinalRefusalKinds.reading.source, art37StayConduct.reading.source,
     art38CarryAndInspect.reading.source, art40BirthAndDeathReg.reading.source,
     art41WorkDualPermit.reading.source, art42WorkGuidanceSystem.reading.source,
     art43IllegalEmployment.reading.source, art44RestrictedZone.reading.source,
     art45ReportingDuties.reading.source, art46RefugeeStay.reading.source,
     art47PermanentResidenceGrant.reading.source, art48PermanentResidentRights.reading.source,
     art49PermanentResidenceRevoke.reading.source].map (fun s => s.provision.article) =
    [ArticleId.ordinary 31, ArticleId.ordinary 35, ArticleId.ordinary 36, ArticleId.ordinary 37,
     ArticleId.ordinary 38, ArticleId.ordinary 40, ArticleId.ordinary 41, ArticleId.ordinary 42,
     ArticleId.ordinary 43, ArticleId.ordinary 44, ArticleId.ordinary 45, ArticleId.ordinary 46,
     ArticleId.ordinary 47, ArticleId.ordinary 48, ArticleId.ordinary 49] := by
  decide

end CnLaw.Semantics.Administrative.ExitEntryAndPassport.StayWorkAndPermanentResidence
