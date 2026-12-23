import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国精神卫生法》第三章第42、43条（2018-04-27修正施行）
2012-10-26通过，原法2013-05-01施行。现行修正文本见内蒙古自治区卫生健康委员会：
https://wjw.nmg.gov.cn/ztlm/dqzt/fzjs/flfg/gjflfg/202606/t20260602_2911179.html

先查手术禁令，再查列举措施的告知与同意、紧急批准及实验性临床医疗禁令。
以精神障碍患者为对象。各判断可同时成立，程序事实不解除禁止；不输出施治许可。
事实三值分别为已证实、已否定、未核定。第30条第2款住院依据由外部核定。
-/

namespace CnLaw.Semantics.MentalHealth.Treatment
open CnLaw CnLaw.Organization

/-- 同一次措施可同时是手术和实验性临床医疗，目的和关联性也分别核实。 -/
@[legal_model] structure Measure where
  surgery : FactStatus
  /-- 手术是否以治疗精神障碍为目的。 -/
  psychiatricPurpose : FactStatus
  /-- 是否导致人体器官丧失功能。 -/
  organFunctionLoss : FactStatus
  experimental : FactStatus
  /-- 实验性临床医疗与治疗该患者精神障碍的关联。 -/
  related : FactStatus

@[legal_source] def art42 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", 42, "1"⟩
  quotation := "禁止对依照本法第三十条第二款规定实施住院治疗的精神障碍患者实施以治疗精神障碍为目的的外科手术。"

/-- admission 指实际依第30条第2款住院治疗，不能仅凭诊断替代。 -/
@[legal_model] def surgeryBan (m : Measure) (admission : FactStatus) : FactStatus :=
  .all [admission, m.surgery, m.psychiatricPurpose]

@[legal_model] def surgeryRule : LegalModel (Measure → FactStatus → FactStatus) :=
  ⟨{ source := art42
     methods := [.literal]
     conclusion := "特定住院依据、外科手术及其治疗目的须同时成立，不以器官功能丧失为要件。"
     scopeNote := "仅判第42条禁止；不推定其他住院患者可接受手术。"
     externalFacts := ["第30条第2款住院事实、措施性质及目的。"] }, surgeryBan⟩

/-- 无论器官功能后果如何，三项事实恰好刻画该项禁令成立。 -/
theorem surgeryBan_iff (m : Measure) (a : FactStatus) :
    surgeryRule.expected m a = .established ↔
      a = .established ∧ m.surgery = .established ∧ m.psychiatricPurpose = .established := by
  simp [surgeryRule, surgeryBan, FactStatus.all_eq_established_iff]

@[legal_source] def art43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", 43, "1"⟩
  quotation := "医疗机构对精神障碍患者实施下列治疗措施，应当向患者或者其监护人告知医疗风险、替代医疗方案等情况，并取得患者的书面同意；无法取得患者意见的，应当取得其监护人的书面同意，并经本医疗机构伦理委员会批准：\n（一）导致人体器官丧失功能的外科手术；\n（二）与精神障碍治疗有关的实验性临床医疗。"

/-- 第43条第1款两项任一成立即进入程序审查。 -/
@[legal_model] def listed (m : Measure) : FactStatus :=
  (m.surgery.and m.organFunctionLoss).or (m.experimental.and m.related)

/-- 医疗机构的程序事实。告知指已告知医疗风险、替代医疗方案等情况。 -/
@[legal_model] structure Record where
  informedPatient : FactStatus
  informedGuardian : FactStatus
  /-- 能否取得意见与是否同意分开。已知拒绝也属于能够取得意见。 -/
  opinionAvailable : FactStatus
  patientWritten : FactStatus
  guardianWritten : FactStatus
  /-- 本医疗机构伦理委员会批准。 -/
  ethics : FactStatus
  /-- 本医疗机构负责人批准。 -/
  headApproval : FactStatus

/-- 单查第一款的书面同意路径；意见可得性未核定时不代选路径。 -/
@[legal_model] def consent (r : Record) : FactStatus :=
  match r.opinionAvailable with
  | .established => r.patientWritten
  | .negated => r.guardianWritten.and r.ethics
  | .undetermined => .undetermined

/-- 第一款列举范围及其程序事实均获证实才返回成立。 -/
@[legal_model] def ordinary (m : Measure) (r : Record) : FactStatus :=
  .all [listed m, r.informedPatient.or r.informedGuardian, consent r]

@[legal_model] def ordinaryRule : LegalModel (Measure → Record → FactStatus) :=
  ⟨{ source := art43p1
     methods := [.literal]
     conclusion := "两项措施择一，告知对象择一。仅无法取得意见时转查监护人书面同意与本机构伦理批准。"
     scopeNote := "医疗机构对精神障碍患者实施措施。仅核第一款，未命中列举和程序欠缺可用 listed 区分。"
     assumptions := ["意见可得性未核定时保留路径未定。"]
     externalFacts := ["措施性质、关联性、告知内容及对象、意见可得性、监护资格、书面同意和批准。"] },
   ordinary⟩

/-- 两项可单独查询的第一款判断共用同一解释。 -/
@[legal_model] def ordinaryParts :=
  LegalModel.mk ordinaryRule.reading (listed, consent)

@[legal_auxiliary "将三值析取的成立条件展开为命题析取"]
private theorem either_iff (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-- 即使是实验性手术，也逐项判断两条入口。 -/
theorem listed_iff (m : Measure) :
    listed m = .established ↔
      (m.surgery = .established ∧ m.organFunctionLoss = .established) ∨
      (m.experimental = .established ∧ m.related = .established) := by
  simp only [listed, either_iff, FactStatus.and_eq_established_iff]

/-- 告知与书面同意不可互代；两条同意路径由意见可得性分流。 -/
theorem ordinary_iff (m : Measure) (r : Record) :
    ordinaryRule.expected m r = .established ↔
      listed m = .established ∧
      (r.informedPatient = .established ∨ r.informedGuardian = .established) ∧
      ((r.opinionAvailable = .established ∧ r.patientWritten = .established) ∨
       (r.opinionAvailable = .negated ∧ r.guardianWritten = .established ∧
        r.ethics = .established)) := by
  cases h : r.opinionAvailable <;>
    simp [ordinaryRule, ordinary, consent, h, FactStatus.all_eq_established_iff,
      either_iff, FactStatus.and_eq_established_iff]

@[legal_source] def art43p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", 43, "2"⟩
  quotation := "实施前款第一项治疗措施，因情况紧急查找不到监护人的，应当取得本医疗机构负责人和伦理委员会批准。"

/-- missingDueToUrgency 是含因果联系的完整事实，单纯失联不足。 -/
@[legal_model] def urgentDuty (m : Measure) (missingDueToUrgency : FactStatus) : FactStatus :=
  .all [m.surgery, m.organFunctionLoss, missingDueToUrgency]

/-- 第二款触发且两项批准齐备。单独保留触发判断，避免把缺批准判为无义务。 -/
@[legal_model] def urgent (m : Measure) (missingDueToUrgency : FactStatus)
    (r : Record) : FactStatus :=
  .all [urgentDuty m missingDueToUrgency, r.headApproval, r.ethics]

@[legal_model] def urgentRule : LegalModel (Measure → FactStatus → Record → FactStatus) :=
  ⟨{ source := art43p2
     methods := [.literal, .systematic]
     supporting := [⟨art43p1, .relatedProvision, "同版前款第一项限定手术范围。"⟩]
     conclusion := "仅第一项手术因紧急查找不到监护人时触发本款，负责人和伦理委员会均须批准。"
     scopeNote := "不另加无法取得患者意见的触发条件，不推断双批准免除何种第一款义务。"
     externalFacts := ["紧急与无法查找到监护人的因果关系、手术后果及本机构两项批准。"] },
   urgent⟩

/-- 使第二款义务的触发条件可以单独溯源。 -/
@[legal_model] def urgentTrigger := LegalModel.mk urgentRule.reading urgentDuty

/-- 不能从紧急或已批准倒推手术属于第一项。 -/
theorem urgentDuty_iff (m : Measure) (u : FactStatus) :
    urgentDuty m u = .established ↔ m.surgery = .established ∧
      m.organFunctionLoss = .established ∧ u = .established := by
  simp [urgentDuty, FactStatus.all_eq_established_iff]

/-- 对所有意见可得状态，第二款的两项批准缺一不可。 -/
theorem urgent_iff (m : Measure) (u : FactStatus) (r : Record) :
    urgentRule.expected m u r = .established ↔ urgentDuty m u = .established ∧
      r.headApproval = .established ∧ r.ethics = .established := by
  simp [urgentRule, urgent, FactStatus.all_eq_established_iff]

@[legal_source] def art43p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_059", "2018-04-27", 43, "3"⟩
  quotation := "禁止对精神障碍患者实施与治疗其精神障碍无关的实验性临床医疗。"

@[legal_model] def experimentBan (m : Measure) : FactStatus :=
  m.experimental.and m.related.not

@[legal_model] def experimentRule : LegalModel (Measure → FactStatus) :=
  ⟨{ source := art43p3
     methods := [.literal]
     conclusion := "须为实验性临床医疗且与治疗该患者精神障碍无关，关联性未知不能径认无关。"
     scopeNote := "不以住院依据或程序批准为条件，不推导一般研究许可。"
     externalFacts := ["措施的实验性质和个案治疗关联性。"] }, experimentBan⟩

/-- 无关和未核定在三值逻辑下有不同后果。 -/
theorem experimentBan_iff (m : Measure) :
    experimentRule.expected m = .established ↔
      m.experimental = .established ∧ m.related = .negated := by
  cases h : m.related <;>
    simp [experimentRule, experimentBan, FactStatus.and_eq_established_iff, h, FactStatus.not]

/-- 合成边界：即使取得双批准，第42条所禁手术仍受禁止。 -/
theorem approvals_do_not_lift_ban :
    let m : Measure := ⟨.established, .established, .established, .negated, .negated⟩
    let r : Record := ⟨.negated, .negated, .negated, .negated, .negated, .established, .established⟩
    urgentRule.expected m .established r = .established ∧
    surgeryRule.expected m .established = .established ∧
    surgeryRule.expected m .negated = .negated ∧
    urgent m .established { r with ethics := .negated } = .negated ∧
    urgent m .established { r with headApproval := .negated } = .negated ∧
    urgentDuty m .undetermined = .undetermined := by decide

/-- 合成对照：单纯相关实验不触发第二款；拒绝、无法取意见和缺证不可混同。 -/
theorem consent_boundaries :
    let m : Measure := ⟨.negated, .negated, .negated, .established, .established⟩
    let r : Record := ⟨.negated, .established, .negated, .negated, .established, .established, .negated⟩
    ordinary m r = .established ∧ urgentDuty m .established = .negated ∧
    ordinary m { r with opinionAvailable := .established, patientWritten := .established, guardianWritten := .negated, ethics := .negated } = .established ∧
    ordinary m { r with opinionAvailable := .established } = .negated ∧
    ordinary m { r with opinionAvailable := .undetermined } = .undetermined ∧
    ordinary m { r with informedGuardian := .negated } = .negated ∧
    ordinary m { r with ethics := .negated } = .negated ∧
    experimentBan m = .negated ∧
    experimentBan { m with related := .negated } = .established ∧
    experimentBan { m with related := .undetermined } = .undetermined := by decide

/-! ## 逐条原文机器对照投影（NormVerify） -/

/-- 第42条与第43条的结构化规范条款类型。 -/
@[legal_model, legal_non_action] inductive TreatmentNormClause where
  | art42p1SurgeryBan
  | art43p1DutyIntro
  | art43p1Item1OrganLossSurgery
  | art43p1Item2RelatedExperiment
  | art43p2EmergencyApproval
  | art43p3UnrelatedExperimentBan
  deriving DecidableEq

@[legal_model] def art42p1Model : LegalModel (List TreatmentNormClause) :=
  art42.literalModel
    "禁止对依第30条第2款住院治疗的精神障碍患者实施以治疗精神障碍为目的的外科手术。"
    "仅核对第42条第1款。"
    [.art42p1SurgeryBan]

@[legal_model] def art42p1Mapping : LegalModel.EnumerationMapping art42p1Model :=
  art42p1Model.mapSingleExplicit "禁止对依照本法第三十条第二款规定实施住院治疗的精神障碍患者实施以治疗精神障碍为目的的外科手术" [.art42p1SurgeryBan]

@[norm_projection] def art42p1Projection : LegalModel.EnumerationProjection art42p1Model :=
  art42p1Mapping.statement .prohibition "任何组织和个人"
    (decode := art42p1Mapping.decodeExact
      "对依照本法第三十条第二款规定实施住院治疗的精神障碍患者实施以治疗精神障碍为目的的外科手术"
      "禁止对依照本法第三十条第二款规定实施住院治疗的精神障碍患者实施以治疗精神障碍为目的的外科手术")
    (prerequisites := ["患者系依照本法第三十条第二款规定实施住院治疗的精神障碍患者"])

@[legal_model] def art43p1IntroModel : LegalModel (List TreatmentNormClause) :=
  (art43p1.atPosition 43 "1"
    "医疗机构对精神障碍患者实施下列治疗措施，应当向患者或者其监护人告知医疗风险、替代医疗方案等情况，并取得患者的书面同意；无法取得患者意见的，应当取得其监护人的书面同意，并经本医疗机构伦理委员会批准：").literalModel
    "医疗机构实施第43条第1款所列治疗措施应当履行告知、书面同意及必要时伦理委员会批准程序。"
    "仅核对第43条第1款统领句。"
    [.art43p1DutyIntro]

@[legal_model] def art43p1IntroMapping : LegalModel.EnumerationMapping art43p1IntroModel :=
  art43p1IntroModel.mapSingleExplicit "医疗机构对精神障碍患者实施下列治疗措施，应当向患者或者其监护人告知医疗风险、替代医疗方案等情况，并取得患者的书面同意；无法取得患者意见的，应当取得其监护人的书面同意，并经本医疗机构伦理委员会批准"
  [.art43p1DutyIntro]

@[norm_projection] def art43p1IntroProjection : LegalModel.EnumerationProjection art43p1IntroModel :=
  art43p1IntroMapping.statement .duty "医疗机构"
    (decode := art43p1IntroMapping.decodeExact
      "向患者或者其监护人告知医疗风险、替代医疗方案等情况，并取得患者的书面同意；无法取得患者意见的，应当取得其监护人的书面同意，并经本医疗机构伦理委员会批准"
      "医疗机构对精神障碍患者实施下列治疗措施，应当向患者或者其监护人告知医疗风险、替代医疗方案等情况，并取得患者的书面同意；无法取得患者意见的，应当取得其监护人的书面同意，并经本医疗机构伦理委员会批准")
    (prerequisites := ["对精神障碍患者实施导致人体器官丧失功能的外科手术或与精神障碍治疗有关的实验性临床医疗"])

@[legal_model] def art43p1ItemsModel : LegalModel (List TreatmentNormClause) :=
  LegalModel.literal art43p1
    "第43条第1款列明两类适用严格告知同意与批准程序的特殊治疗措施。"
    "逐项覆盖第43条第1款第1项至第2项全部实质原文。"
    [.art43p1Item1OrganLossSurgery, .art43p1Item2RelatedExperiment]
    (supporting := [
      .related (art43p1.atPosition 43 "1.1" "（一）导致人体器官丧失功能的外科手术；") "第43条第1款第1项",
      .related (art43p1.atPosition 43 "1.2" "（二）与精神障碍治疗有关的实验性临床医疗。") "第43条第1款第2项"])

@[legal_model] def art43p1ItemsMapping : LegalModel.EnumerationMapping art43p1ItemsModel :=
  art43p1ItemsModel.mapAtoms [
    ("导致人体器官丧失功能的外科手术", .art43p1Item1OrganLossSurgery),
    ("与精神障碍治疗有关的实验性临床医疗", .art43p1Item2RelatedExperiment)]

@[legal_model] def art43p2Model : LegalModel (List TreatmentNormClause) :=
  art43p2.literalModel
    "实施第43条第1款第1项手术因情况紧急查找不到监护人的，应当取得本医疗机构负责人和伦理委员会批准。"
    "仅核对第43条第2款。"
    [.art43p2EmergencyApproval]

@[legal_model] def art43p2Mapping : LegalModel.EnumerationMapping art43p2Model :=
  art43p2Model.mapSingleExplicit "实施前款第一项治疗措施，因情况紧急查找不到监护人的，应当取得本医疗机构负责人和伦理委员会批准" [.art43p2EmergencyApproval]

@[norm_projection] def art43p2Projection : LegalModel.EnumerationProjection art43p2Model :=
  art43p2Mapping.statement .duty "医疗机构"
    (decode := art43p2Mapping.decodeExact
      "取得本医疗机构负责人和伦理委员会批准"
      "实施前款第一项治疗措施，因情况紧急查找不到监护人的，应当取得本医疗机构负责人和伦理委员会批准")
    (prerequisites := ["实施导致人体器官丧失功能的外科手术", "因情况紧急查找不到监护人"])
    (proceduralTiming := some "情况紧急")

@[legal_model] def art43p3Model : LegalModel (List TreatmentNormClause) :=
  art43p3.literalModel
    "禁止对精神障碍患者实施与治疗其精神障碍无关的实验性临床医疗。"
    "仅核对第43条第3款。"
    [.art43p3UnrelatedExperimentBan]

@[legal_model] def art43p3Mapping : LegalModel.EnumerationMapping art43p3Model :=
  art43p3Model.mapSingleExplicit "禁止对精神障碍患者实施与治疗其精神障碍无关的实验性临床医疗" [.art43p3UnrelatedExperimentBan]

@[norm_projection] def art43p3Projection : LegalModel.EnumerationProjection art43p3Model :=
  art43p3Mapping.statement .prohibition "任何组织和个人"
    (decode := art43p3Mapping.decodeExact
      "对精神障碍患者实施与治疗其精神障碍无关的实验性临床医疗"
      "禁止对精神障碍患者实施与治疗其精神障碍无关的实验性临床医疗")

end CnLaw.Semantics.MentalHealth.Treatment
