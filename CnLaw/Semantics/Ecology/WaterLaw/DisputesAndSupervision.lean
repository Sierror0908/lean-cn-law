import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国水法（2016-07-02 修正）——水事纠纷处理与执法监督检查（第56至63条）

法源与版本：采用 2016 年 7 月 2 日修正施行文本（全国法律目录 `cn_07_007`）。
本模块覆盖第六章全部 8 条：
- 第56条：不同行政区域间水事纠纷的协商、上一级政府裁决强制执行及解决前交界线两侧禁建与现状冻结；
- 第57条：单位与个人间水事纠纷的协商、可选调解或直接民事诉讼（非调解前置）及解决前禁止单方改变现状；
- 第58条：县级以上人民政府或其授权部门处理水事纠纷采取临时处置措施的权限及服从义务；
- 第59条：县级以上水行政主管部门与流域管理机构的违法查处职责及执法人员忠于职守秉公执法义务；
- 第60条：水政监督检查四项法定措施枚举与合法履职前提；
- 第61、62条：被检查对象配合与不得拒绝阻碍义务、水政监督检查人员出示执法证件程序义务；
- 第63条：县级以上人民政府或上级水行政主管部门对下级/本级违法或失职监督检查责令限期改正义务。

共同口径：采用 `FactStatus` 三值逻辑；未查明或存在冲突时保持 `.undetermined`。
-/

namespace CnLaw.Semantics.Ecology.WaterLaw.DisputesAndSupervision
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第56至58条：跨行政区域水事纠纷、单位个人水事纠纷与临时处置措施 -/

@[legal_model] structure Art56InterRegionalDisputeFacts where
  interRegionalDispute : FactStatus
  negotiationFailed : FactStatus
  superiorGovRulingIssued : FactStatus
  disputeUnresolved : FactStatus
  agreementOrCommonSuperiorApproval : FactStatus
  inBoundaryZoneBuildingWorks : FactStatus
  unilateralStatusQuoChange : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回：(触发上一级政府裁决及强制执行义务, 解决前交界禁建或单方改现状违法)。 -/
@[legal_model] def art56InterRegionalDispute :
    LegalModel (Art56InterRegionalDisputeFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 56) "1"
        "不同行政区域之间发生水事纠纷的，应当协商处理；协商不成的，由上一级人民政府裁决，有关各方必须遵照执行。在水事纠纷解决前，未经各方达成协议或者共同的上一级人民政府批准，在行政区域交界线两侧一定范围内，任何一方不得修建排水、阻水、取水和截（蓄）水工程，不得单方面改变水的现状。"
     methods := [.literal]
     conclusion := "不同行政区域间水事纠纷协商不成时由上一级政府裁决且各方必须执行；纠纷解决前未经各方协议或共同上一级政府批准，不得在交界线两侧一定范围修建涉水工程或单方改变水现状。"
     scopeNote := "拒不执行裁决与违法单方改变水现状衔接第75条第（三）、（四）项行政处分。"
     externalFacts := ["是否跨行政区域水事纠纷、协商结果、裁决情况、纠纷未决状态、协议或上级批准及涉工程/改变现状行为。"] },
   fun f =>
     let rulingBinding := (f.interRegionalDispute.and f.negotiationFailed).and
       f.superiorGovRulingIssued
     let freezeViolation := ((f.interRegionalDispute.and f.disputeUnresolved).and
       f.agreementOrCommonSuperiorApproval.not).and
       (f.inBoundaryZoneBuildingWorks.or f.unilateralStatusQuoChange)
     (rulingBinding, freezeViolation)⟩

theorem art56_freeze_violation_iff (f : Art56InterRegionalDisputeFacts) :
    (art56InterRegionalDispute.expected f).2 = .established ↔
      f.interRegionalDispute = .established ∧
      f.disputeUnresolved = .established ∧
      f.agreementOrCommonSuperiorApproval = .negated ∧
      (f.inBoundaryZoneBuildingWorks = .established ∨ f.unilateralStatusQuoChange = .established) := by
  simp only [art56InterRegionalDispute, FactStatus.and_eq_established_iff, not_est, or_est, and_assoc]

/-- 第56条双分量全称等式：独立锁定上一级政府裁决强制执行约束与纠纷解决前交界禁建/改现状违法。 -/
theorem art56_inter_regional_dispute_eq (f : Art56InterRegionalDisputeFacts) :
    art56InterRegionalDispute.expected f =
      ((f.interRegionalDispute.and f.negotiationFailed).and f.superiorGovRulingIssued,
       ((f.interRegionalDispute.and f.disputeUnresolved).and
         f.agreementOrCommonSuperiorApproval.not).and
         (f.inBoundaryZoneBuildingWorks.or f.unilateralStatusQuoChange)) := rfl

@[legal_model] structure Art57PrivateDisputeFacts where
  unitOrIndividualDispute : FactStatus
  unwillingOrFailedNegotiation : FactStatus
  mediationFailed : FactStatus
  disputeUnresolved : FactStatus
  unilateralStatusQuoChange : FactStatus
  deriving DecidableEq, Repr

/-- 依次返回：(可申请行政调解, 可直接或调解不成后提起民事诉讼, 第2款单方改变现状违法)。 -/
@[legal_model] def art57PrivateDispute :
    LegalModel (Art57PrivateDisputeFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 57) "1"
        "单位之间、个人之间、单位与个人之间发生的水事纠纷，应当协商解决；当事人不愿协商或者协商不成的，可以申请县级以上地方人民政府或者其授权的部门调解，也可以直接向人民法院提起民事诉讼。县级以上地方人民政府或者其授权的部门调解不成的，当事人可以向人民法院提起民事诉讼。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 57) "2"
                       "在水事纠纷解决前，当事人不得单方面改变现状。",
                     .relatedProvision, "第57条第2款禁止当事人在纠纷解决前单方面改变现状。"⟩]
     conclusion := "单位或个人水事纠纷不愿协商或协商不成时，可申请政府或授权部门调解，亦可直接提起民事诉讼（行政调解非起诉前置）；纠纷解决前严禁单方面改变现状。"
     scopeNote := "第57条第2款之单方改现状禁令在第七章无独立罚款条款，详见 LiabilityAndSupplementary 衔接核验。"
     externalFacts := ["纠纷主体类型、协商及调解结果、纠纷是否解决、是否存在单方改变现状行为。"] },
   fun f =>
     let mayMediate := f.unitOrIndividualDispute.and f.unwillingOrFailedNegotiation
     let maySue := f.unitOrIndividualDispute.and
       (f.unwillingOrFailedNegotiation.or f.mediationFailed)
     let freezeViolation := (f.unitOrIndividualDispute.and f.disputeUnresolved).and
       f.unilateralStatusQuoChange
     (mayMediate, maySue, freezeViolation)⟩

/-- 行政调解并非民事诉讼前置条件：即使未申请调解（mediationFailed 为 negated），不愿协商即可直接起诉。 -/
theorem art57_direct_suit_without_mediation :
    (art57PrivateDispute.expected ⟨.established, .established, .negated, .established, .negated⟩).2.1 =
      .established := by
  decide

/-- 第57条三分量全称等式：同时锁定可申请行政调解、可直接或调解不成起诉及第2款纠纷解决前禁止单方改变现状违法。 -/
theorem art57_private_dispute_eq (f : Art57PrivateDisputeFacts) :
    art57PrivateDispute.expected f =
      (f.unitOrIndividualDispute.and f.unwillingOrFailedNegotiation,
       f.unitOrIndividualDispute.and (f.unwillingOrFailedNegotiation.or f.mediationFailed),
       (f.unitOrIndividualDispute.and f.disputeUnresolved).and f.unilateralStatusQuoChange) := rfl

@[legal_model] def art58TemporaryMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 58) "1"
        "县级以上人民政府或者其授权的部门在处理水事纠纷时，有权采取临时处置措施，有关各方或者当事人必须服从。"
     methods := [.literal]
     conclusion := "县级以上人民政府或其授权部门处理水事纠纷时有权采取临时处置措施，有关各方或当事人负必须服从义务。"
     scopeNote := "须以处于处理水事纠纷过程且主体具备县级以上政府或其授权资格为前提。"
     externalFacts := ["机关资格（县级以上政府或授权部门）、是否处于处理水事纠纷中、是否采取临时处置措施。"] },
   fun competentOrgan handlingDispute measureIssued =>
     FactStatus.all [competentOrgan, handlingDispute, measureIssued]⟩

theorem art58_obedience_duty_iff (o d m : FactStatus) :
    art58TemporaryMeasures.expected o d m = .established ↔
      o = .established ∧ d = .established ∧ m = .established := by
  simp [art58TemporaryMeasures, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第59至63条：水政监督检查职责、四项措施、配合义务、亮证与上级纠错 -/

@[legal_model] def art59SupervisionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 59) "1"
        "县级以上人民政府水行政主管部门和流域管理机构应当对违反本法的行为加强监督检查并依法进行查处。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 59) "2"
                       "水政监督检查人员应当忠于职守，秉公执法。",
                     .relatedProvision, "第59条第2款规定执法人员忠于职守、秉公执法义务。"⟩]
     conclusion := "县级以上水行政主管部门和流域管理机构发现违反水法行为时，负依法查处职责；执法人员须忠于职守秉公执法。"
     scopeNote := "发现违法行为不予查处且造成严重后果的衔接第64条。"
     externalFacts := ["主体是否为县级以上水行政部门或流域机构、是否存在违反本法行为、是否依法查处且秉公执法。"] },
   fun competentOrgan violationDetected lawfullyHandled =>
     (competentOrgan.and violationDetected).not.or lawfullyHandled⟩

theorem art59_supervision_iff (o v h : FactStatus) :
    art59SupervisionDuty.expected o v h = .established ↔
      (o = .negated ∨ v = .negated) ∨ h = .established := by
  have hneg : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  simp only [art59SupervisionDuty, or_est, not_est, hneg]

/-- 第60条明列的四项水政监督检查措施。 -/
@[legal_model, legal_non_action] inductive InspectionPower where
  | demandDocuments
  | requireExplanation
  | enterProductionPremises
  | orderStopAndComply
  deriving DecidableEq, Repr

@[legal_model] def art60InspectionPowers : LegalModel (List InspectionPower) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 60) "1"
        "县级以上人民政府水行政主管部门、流域管理机构及其水政监督检查人员履行本法规定的监督检查职责时，有权采取下列措施："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 60) "1.1"
          "（一）要求被检查单位提供有关文件、证照、资料；", .relatedProvision, "第60条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 60) "1.2"
          "（二）要求被检查单位就执行本法的有关问题作出说明；", .relatedProvision, "第60条第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 60) "1.3"
          "（三）进入被检查单位的生产场所进行调查；", .relatedProvision, "第60条第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 60) "1.4"
          "（四）责令被检查单位停止违反本法的行为，履行法定义务。", .relatedProvision, "第60条第（四）项。"⟩]
     conclusion := "水政监督检查主体在履行本法监督检查职责时享有调阅资料、要求说明、进入生产场所调查、责令停止违法履行义务四项法定措施权。"
     scopeNote := "进入场所限于「生产场所」，不含与生产无关的私人住宅；行使时并须遵守第62条亮证要求。"
     externalFacts := ["主体资格、是否履行本法监督检查职责及所拟采取的具体措施。"] },
   [.demandDocuments, .requireExplanation, .enterProductionPremises, .orderStopAndComply]⟩

@[legal_model] def art60InspectionPowerTerms :
    LegalModel.EnumerationMapping art60InspectionPowers :=
  { entries := [("要求被检查单位提供有关文件、证照、资料", [.demandDocuments]),
                ("要求被检查单位就执行本法的有关问题作出说明", [.requireExplanation]),
                ("进入被检查单位的生产场所进行调查", [.enterProductionPremises]),
                ("责令被检查单位停止违反本法的行为，履行法定义务", [.orderStopAndComply])] }

@[legal_model] def art60PowerAuthorized :
    LegalModel (FactStatus → FactStatus → Option InspectionPower → FactStatus) :=
  ⟨{ source := art60InspectionPowers.reading.source
     supporting := art60InspectionPowers.reading.supporting
     methods := [.literal]
     conclusion := "仅当具备法定执法主体资格且正在履行本法监督检查职责时，所列四项措施获本条授权；措施不在所列或未查明时保持未定。"
     scopeNote := "不包含强制拆除等须另依第65、67条启动的行政强制措施。"
     externalFacts := ["执法主体资格、是否履行本法监督检查职责、拟采措施类别。"] },
   fun competentInspector performingStatutoryDuty power =>
     match power with
     | some _ => competentInspector.and performingStatutoryDuty
     | none => .undetermined⟩

theorem art60_power_authorized_iff (c d : FactStatus) (p : InspectionPower) :
    art60PowerAuthorized.expected c d (some p) = .established ↔
      c = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff c d

/-- 第60条全称三态等式：四类明列措施精确等于主体资格与履职状态合取，措施未明（`none`）恒返回 `.undetermined`。 -/
theorem art60_power_authorized_eq (c d : FactStatus) (p : InspectionPower) :
    art60PowerAuthorized.expected c d (some p) = c.and d ∧
    art60PowerAuthorized.expected c d none = .undetermined :=
  ⟨rfl, rfl⟩

@[legal_model] def art61CooperationViolation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 61) "1"
        "有关单位或者个人对水政监督检查人员的监督检查工作应当给予配合，不得拒绝或者阻碍水政监督检查人员依法执行职务。"
     methods := [.literal]
     conclusion := "拒绝或阻碍水政监督检查人员依法执行职务的，违反第61条配合义务。"
     scopeNote := "须以监督检查人员「依法执行职务」为前提。"
     externalFacts := ["执法人员是否依法执行职务、被检查方是否拒绝或阻碍。"] },
   fun lawfulExecution refuses obstructs => lawfulExecution.and (refuses.or obstructs)⟩

theorem art61_cooperation_violation_iff (l r o : FactStatus) :
    art61CooperationViolation.expected l r o = .established ↔
      l = .established ∧ (r = .established ∨ o = .established) := by
  simp only [art61CooperationViolation, FactStatus.and_eq_established_iff, or_est]

@[legal_model] def art62CredentialDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 62) "1"
        "水政监督检查人员在履行监督检查职责时，应当向被检查单位或者个人出示执法证件。"
     methods := [.literal]
     conclusion := "水政监督检查人员履行监督检查职责时必须向被检查单位或个人出示执法证件。"
     scopeNote := "未出示执法证件直接影响程序合法性。"
     externalFacts := ["是否履行监督检查职责、是否向被检查单位或个人出示执法证件。"] },
   fun performingInspection showedCredentials => performingInspection.not.or showedCredentials⟩

theorem art62_credential_duty_iff (p s : FactStatus) :
    art62CredentialDuty.expected p s = .established ↔ p = .negated ∨ s = .established := by
  simp only [art62CredentialDuty, or_est, not_est]

@[legal_model] def art63SuperiorCorrectionOrder :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 63) "1"
        "县级以上人民政府或者上级水行政主管部门发现本级或者下级水行政主管部门在监督检查工作中有违法或者失职行为的，应当责令其限期改正。"
     methods := [.literal]
     conclusion := "县级以上人民政府或上级水行政主管部门发现监督检查中有违法或失职行为的，负责令限期改正义务。"
     scopeNote := "不替代第64条构成犯罪或应予行政处分的追责程序。"
     externalFacts := ["监督主体资格、是否发现违法监督检查行为、是否发现失职行为。"] },
   fun competentSupervisor illegalConduct derelictionOfDuty =>
     competentSupervisor.and (illegalConduct.or derelictionOfDuty)⟩

theorem art63_correction_order_iff (s i d : FactStatus) :
    art63SuperiorCorrectionOrder.expected s i d = .established ↔
      s = .established ∧ (i = .established ∨ d = .established) := by
  simp only [art63SuperiorCorrectionOrder, FactStatus.and_eq_established_iff, or_est]

/-! ## 匿名回归核验 -/

example :
    art62CredentialDuty.expected .established .negated = .negated ∧
    art62CredentialDuty.expected .established .established = .established ∧
    art61CooperationViolation.expected .negated .established .negated = .negated := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art58_obedience_duty_negated_iff (o d m : FactStatus) :
    art58TemporaryMeasures.expected o d m = .negated ↔
      o = .negated ∨ d = .negated ∨ m = .negated := by
  simp [art58TemporaryMeasures, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art59_supervision_negated_iff (o v h : FactStatus) :
    art59SupervisionDuty.expected o v h = .negated ↔
      o = .established ∧ v = .established ∧ h = .negated := by
  simp [art59SupervisionDuty, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, and_assoc]

theorem art61_cooperation_violation_negated_iff (l r o : FactStatus) :
    art61CooperationViolation.expected l r o = .negated ↔
      l = .negated ∨ (r = .negated ∧ o = .negated) := by
  simp [art61CooperationViolation, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art62_credential_duty_negated_iff (p s : FactStatus) :
    art62CredentialDuty.expected p s = .negated ↔ p = .established ∧ s = .negated := by
  simp [art62CredentialDuty, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art63_correction_order_negated_iff (s i d : FactStatus) :
    art63SuperiorCorrectionOrder.expected s i d = .negated ↔
      s = .negated ∨ (i = .negated ∧ d = .negated) := by
  simp [art63SuperiorCorrectionOrder, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Ecology.WaterLaw.DisputesAndSupervision
