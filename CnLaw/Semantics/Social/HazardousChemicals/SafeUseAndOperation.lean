import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第四章 使用安全（不含第 48 条）与第五章 经营安全（第 46–47、49–63 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，严格避开主分支已覆盖的第 48 条，对第四章其余 6 条（第 46–47、49–52 条）
与第五章全部 11 条（第 53–63 条）共 17 条进行纯内核三态建模、精确工作日/公历日验算及全称双向性质证明。

## 关键边界与候选解释分歧
- 第 49–50、54–55、59 条：安全使用许可与经营许可的 20 个工作日、剧毒化学品购买许可的 3 个工作日，均直接调用 `TimePeriod.computePeriodEnd`（`.workingDays`）失败关闭计算；第 55 条精准划分设区市级应急管理部门（剧毒/易制爆或有储存设施构成重大危险源）与县级应急管理部门（其他）管辖。
- 第 53 条：经营许可原则与两项明确豁免（生产企业厂区范围内销售自产危化品；取得港口经营许可的港口经营人在港区内从事仓储经营）。
- 第 58、60 条：剧毒与易制爆购买三层资质体系及个人禁止购买/销售的两项例外（剧毒农药；含易制爆的食品添加剂、药品、兽药、消毒剂等生活用品）。
- 第 61 条第 2 款与第 62 条“销售、购买/转让后三日内”备案期限：以 `CnLaw.Interpretation.Candidate`（状态 `.unverified`）并列呈现“排除交易当日（`excludeStartDay`）”与“包含交易当日（`includeStartDay`）”两项非重言候选解释，证出二者精确分歧域及 2026 年施行后日期与 2028 年闰年边界见证。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.SafeUseAndOperation

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第四章 使用安全（第 46–47、49–52 条；严格互斥第 48 条） -/

/-- 第四十六条：县级以上政府有关部门按职责分工对企业、学校、科研机构、医疗、检测检验等单位使用危化品实施监管。 -/
@[legal_model] def art46UseSupervisionModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 46, "1"⟩
      "县级以上人民政府有关部门应当依照职责分工，加强对企业、学校、科研机构、医疗机构、检测机构、检验机构等单位使用危险化学品的监督管理。")
    "县级以上政府有关部门须按法定职责分工覆盖对企业、学校、科研医疗及检测检验等各类使用单位的监督管理。"
    "两要素合取核验职责分工明确与监管覆盖落实。"
    (fun statutoryDivisionFollowed userEntitiesSupervised =>
      statutoryDivisionFollowed.and userEntitiesSupervised)
    (externalFacts := ["有关部门是否依照职责分工履职、是否对企业学校科研医疗检测检验等使用单位实施监督管理。"])

/-- 第四十六条：使用环节多主体监督管理全称充要条件。 -/
theorem art46_use_supervision_iff (div sup : FactStatus) :
    (art46UseSupervisionModel.expected div sup = .established ↔
      div = .established ∧ sup = .established) ∧
    (art46UseSupervisionModel.expected div sup = .negated ↔
      div = .negated ∨ sup = .negated) := by
  simp [art46UseSupervisionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十七条：使用单位使用条件（含工艺）达标及依种类特性用量方式建立健全安全规章和操作规程。 -/
@[legal_model] def art47UseConditionsAndSopModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 47, "1"⟩
      "使用危险化学品的单位的使用条件（包括工艺）应当符合法律、行政法规的规定和国家标准、行业标准的要求，并根据所使用的危险化学品的种类、危险特性以及使用量和使用方式，建立健全使用危险化学品的安全管理规章制度和安全操作规程，保证危险化学品的安全使用。")
    "使用单位须同时满足使用条件（含工艺）合法合标及根据种类、特性、使用量与使用方式建立健全安全规章和操作规程。"
    "本条亦为第 49 条安全使用许可的前置要件之一。"
    (fun conditionsAndProcessMeetStd rulesAndSopEstablished =>
      conditionsAndProcessMeetStd.and rulesAndSopEstablished)
    (externalFacts := ["使用条件及工艺是否符合法律法规及国标行标、是否按种类特性用量方式建立安全管理规章制度与操作规程。"])

/-- 第四十七条：使用条件与安全规章操作规程全称充要条件。 -/
theorem art47_use_conditions_and_sop_iff (cond sop : FactStatus) :
    (art47UseConditionsAndSopModel.expected cond sop = .established ↔
      cond = .established ∧ sop = .established) ∧
    (art47UseConditionsAndSopModel.expected cond sop = .negated ↔
      cond = .negated ∨ sop = .negated) := by
  simp [art47UseConditionsAndSopModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十九条：化工企业申请安全使用许可证的六项叠加条件（第 47 条要件 + 本条五项列举）。 -/
@[legal_model] structure SafeUsePermitConditions where
  meetsArt47 : FactStatus
  qualifiedTechAndExaminedStaff : FactStatus
  safetyOrgAndFullTimeManagers : FactStatus
  emergencyPlanAndEquipment : FactStatus
  lawfulSafetyEvaluationDone : FactStatus
  otherStatutoryConditionsMet : FactStatus

/-- 第四十九条：六项条件全部成立方可满足安全使用许可法定条件，任一否定即不符合，未核项保留 `.undetermined`。 -/
@[legal_model] def art49SafeUsePermitConditionsModel :
    LegalModel (SafeUsePermitConditions → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 49, "1"⟩ "申请危险化学品安全使用许可证的化工企业，除应当符合本法第四十七条的规定外，还应当具备下列条件：")
    "申请安全使用许可证的化工企业须在符合第 47 条基础上，同时具备适配专业技术人员与考核合格从业人员、安全管理机构与专职管理人员、符合规定的应急预案与器材物资、依法安全评价及法律法规规定的其他条件。"
    "本条仅刻画申请许可的实质条件；应否取证范围由既有专题第 48 条独立规制。"
    (fun f =>
      f.meetsArt47.and
        (f.qualifiedTechAndExaminedStaff.and
          (f.safetyOrgAndFullTimeManagers.and
            (f.emergencyPlanAndEquipment.and
              (f.lawfulSafetyEvaluationDone.and f.otherStatutoryConditionsMet)))))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 49, "1.1"⟩ "（一）有与所使用的危险化学品相适应的专业技术人员，从业人员经考核合格；")
        "第一款第一项：专业技术人员与从业人员考核合格。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 49, "1.2"⟩ "（二）有安全生产管理机构和专职安全生产管理人员；")
        "第一款第二项：安全管理机构与专职安全管理人员。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 49, "1.3"⟩ "（三）有符合国家规定的危险化学品事故应急预案和必要的应急救援器材、装备、设备和物资；")
        "第一款第三项：应急预案与必要应急救援器材装备物资。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 49, "1.4"⟩ "（四）依法进行了安全评价；")
        "第一款第四项：依法进行安全评价。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 49, "1.5"⟩ "（五）法律、法规规定的其他条件。")
        "第一款第五项：法律法规规定的其他条件。"])
    (externalFacts := ["是否符合第 47 条、专业技术人员与从业人员考核、安全管理机构与专职人员、应急预案及器材、安全评价及其他法定条件。"])

/-- 第四十九条：安全使用许可六项法定条件全称充要条件。 -/
theorem art49_safe_use_permit_conditions_iff (f : SafeUsePermitConditions) :
    (art49SafeUsePermitConditionsModel.expected f = .established ↔
      f.meetsArt47 = .established ∧ f.qualifiedTechAndExaminedStaff = .established ∧
      f.safetyOrgAndFullTimeManagers = .established ∧ f.emergencyPlanAndEquipment = .established ∧
      f.lawfulSafetyEvaluationDone = .established ∧ f.otherStatutoryConditionsMet = .established) ∧
    (art49SafeUsePermitConditionsModel.expected f = .negated ↔
      f.meetsArt47 = .negated ∨ f.qualifiedTechAndExaminedStaff = .negated ∨
      f.safetyOrgAndFullTimeManagers = .negated ∨ f.emergencyPlanAndEquipment = .negated ∨
      f.lawfulSafetyEvaluationDone = .negated ∨ f.otherStatutoryConditionsMet = .negated) := by
  simp [art49SafeUsePermitConditionsModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第五十条：安全使用许可证向设区市级应急管理部门申请、20 个工作日精确审查、不予批准书面说明理由及颁证公开。 -/
@[legal_model] def art50SafeUsePermitProcedureModel :
    LegalModel (FactStatus → DaySchedule → Ymd → Ymd → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 50, "1"⟩
      "申请危险化学品安全使用许可证的化工企业，应当向所在地设区的市级人民政府应急管理部门提出申请，并提交其符合本法第四十九条规定条件的证明材料。设区的市级人民政府应急管理部门应当依法进行审查，自收到证明材料之日起二十个工作日内作出批准或者不予批准的决定。予以批准的，颁发危险化学品安全使用许可证；不予批准的，书面通知申请人并说明理由。")
    "设区市级应急管理部门收到第 49 条证明材料后须在 20 个工作日内作出批准或不予批准决定；批准的颁证并及时向社会公开，不予批准的须书面通知并说明理由。"
    "两项输出分别核验（1）20 个工作日精确审查及理由通知合规；（2）颁证公开义务合规。"
    (fun submittedToMunicipalEm sched receiptDay decisionDay approved writtenReasonIfDenied disclosedIfApproved =>
      let procOk := submittedToMunicipalEm.and
        ((withinExactWorkingDays 20 sched receiptDay decisionDay).and
          (approved.or writtenReasonIfDenied))
      let pubOk := approved.not.or disclosedIfApproved
      (procOk, pubOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 50, "2"⟩
        "设区的市级人民政府应急管理部门应当将其颁发危险化学品安全使用许可证的情况依照有关法律、行政法规的规定及时向社会公开。")
        "第二款：安全使用许可证颁发情况及时向社会公开。"])
    (externalFacts := ["是否向所在地设区市级应急管理部门提交证明材料、工作日历、收件日、决定日、是否批准、不予批准是否书面通知并说明理由、批准后是否及时公开。"])

/-- 第五十条：安全使用许可 20 个工作日精确审查与颁证公开双输出全称充要条件。 -/
theorem art50_safe_use_permit_procedure_iff
    (sub : FactStatus) (sched : DaySchedule) (r d : Ymd) (app reas disc : FactStatus) :
    ((art50SafeUsePermitProcedureModel.expected sub sched r d app reas disc).1 = .established ↔
      sub = .established ∧
      r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
      (∃ due, computePeriodEnd r (.workingDays 20) .excludeStartDay .noRollover sched = .determined due ∧
         d.le due = true) ∧
      (app = .established ∨ reas = .established)) ∧
    ((art50SafeUsePermitProcedureModel.expected sub sched r d app reas disc).1 = .negated ↔
      sub = .negated ∨
      (r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
       ∃ due, computePeriodEnd r (.workingDays 20) .excludeStartDay .noRollover sched = .determined due ∧
         d.le due = false) ∨
      (app = .negated ∧ reas = .negated)) ∧
    ((art50SafeUsePermitProcedureModel.expected sub sched r d app reas disc).2 = .established ↔
      app = .negated ∨ disc = .established) ∧
    ((art50SafeUsePermitProcedureModel.expected sub sched r d app reas disc).2 = .negated ↔
      app = .established ∧ disc = .negated) := by
  simp [art50SafeUsePermitProcedureModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    withinExactWorkingDays_est_iff, withinExactWorkingDays_neg_iff, and_assoc]

/-- 第五十一条：使用单位向从业人员提供说明书标签并培训告知，个人须了解危险特性防护且不得违法使用储存处置。 -/
@[legal_model] def art51UserSdsAndIndividualDutyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 51, "1"⟩
      "使用危险化学品的单位应当将其作业场所使用的化学品安全技术说明书和化学品安全标签提供给从业人员，并加强培训教育，告知从业人员正确使用的方法和在紧急情况下应当采取的措施。")
    "使用单位须向从业人员提供作业场所的化学品安全技术说明书与安全标签并培训告知正确使用与应急措施；使用危化品的个人须了解危险特性与防护措施且不得违法使用储存处置。"
    "两项输出分别核验单位对从业人员告知培训义务与个人安全使用义务。"
    (fun sdsLabelProvidedToStaff trainedAndInformed individualInformedAndLawful illegalIndividualAct =>
      (sdsLabelProvidedToStaff.and trainedAndInformed,
       individualInformedAndLawful.and illegalIndividualAct.not))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 51, "2"⟩
        "使用危险化学品的个人，应当了解危险化学品的危险特性、正确使用方法和防护措施，不得违法使用、储存、处置危险化学品。")
        "第二款：个人使用危险化学品的认知与不得违法使用储存处置义务。"])
    (externalFacts := ["单位是否向从业人员提供说明书与标签、是否培训告知使用方法与应急措施、个人是否了解危险特性防护、个人是否实施违法使用储存处置。"])

/-- 第五十一条：使用单位告知培训与个人合规双输出全称充要条件。 -/
theorem art51_user_sds_and_individual_duty_iff (sds tr ind ill : FactStatus) :
    ((art51UserSdsAndIndividualDutyModel.expected sds tr ind ill).1 = .established ↔
      sds = .established ∧ tr = .established) ∧
    ((art51UserSdsAndIndividualDutyModel.expected sds tr ind ill).1 = .negated ↔
      sds = .negated ∨ tr = .negated) ∧
    ((art51UserSdsAndIndividualDutyModel.expected sds tr ind ill).2 = .established ↔
      ind = .established ∧ ill = .negated) ∧
    ((art51UserSdsAndIndividualDutyModel.expected sds tr ind ill).2 = .negated ↔
      ind = .negated ∨ ill = .established) := by
  simp [art51UserSdsAndIndividualDutyModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第五十二条：法定转致——第 37、38、40 条第 1 款、第 45 条适用于一切使用单位；第 34、35、36、39 条仅适用于“使用危险化学品从事生产的企业”。 -/
@[legal_model] def art52UseCrossApplicationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 52, "1"⟩
      "本法第三十七条、第三十八条、第四十条第一款、第四十五条关于生产、储存危险化学品的单位的规定，适用于使用危险化学品的单位；第三十四条、第三十五条、第三十六条、第三十九条关于生产、储存危险化学品的企业的规定，适用于使用危险化学品从事生产的企业。")
    "一般使用单位（含学校、科研、医疗、检测等）准用第 37、38、40 条第 1 款、第 45 条；使用危化品从事生产的企业另行叠加准用第 34、35、36、39 条（风险分级管控、过程安全管理、自控预警互联与三年安全评价）。"
    "严格区分“使用单位”与“使用危化品从事生产的企业”两层转致范围；两项输出分别核验一般使用单位准用合规与生产型使用企业叠加准用合规。"
    (fun isUseUnit isProductionUserEnterprise meetsArts37_38_40p1_45 meetsArts34_35_36_39 =>
      (isUseUnit.not.or meetsArts37_38_40p1_45,
       isProductionUserEnterprise.not.or meetsArts34_35_36_39))
    (externalFacts := ["是否属于使用危险化学品的单位、是否属于使用危险化学品从事生产的企业、是否符合相应转致条款义务。"])

/-- 第五十二条：两层主体法定转致精准区分全称充要条件。 -/
theorem art52_use_cross_application_iff (u pe m1 m2 : FactStatus) :
    ((art52UseCrossApplicationModel.expected u pe m1 m2).1 = .established ↔
      u = .negated ∨ m1 = .established) ∧
    ((art52UseCrossApplicationModel.expected u pe m1 m2).1 = .negated ↔
      u = .established ∧ m1 = .negated) ∧
    ((art52UseCrossApplicationModel.expected u pe m1 m2).2 = .established ↔
      pe = .negated ∨ m2 = .established) ∧
    ((art52UseCrossApplicationModel.expected u pe m1 m2).2 = .negated ↔
      pe = .established ∧ m2 = .negated) := by
  simp [art52UseCrossApplicationModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第五章 经营安全（第 53–63 条） -/

/-- 第五十三条：经营许可（含仓储经营）、两项法定豁免及禁止向无证企业采购危险化学品。 -/
@[legal_model] structure OperationPermitFacts where
  engagesOperationOrWarehouse : FactStatus
  holdsOperationPermit : FactStatus
  isLawfulProducerSellingOwnInPlant : FactStatus
  isPortPermitHolderWarehousingInPort : FactStatus
  procuredFromUnlicensedSupplier : FactStatus

/-- 第五十三条：依法设立的生产企业在厂区范围内销售自产危化品、取得港口经营许可的港口经营人在港区内从事危化品仓储经营，
免领危险化学品经营许可证；经营企业不得向无证生产/经营企业采购。 -/
@[legal_model] def art53OperationPermitAndExemptionsModel :
    LegalModel (OperationPermitFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 53, "1"⟩
      "国家对危险化学品经营（包括仓储经营，下同）实行许可制度。未经许可，任何单位和个人不得经营危险化学品。危险化学品经营企业不得向未经许可从事危险化学品生产、经营活动的企业采购危险化学品。")
    "从事危险化学品经营（含仓储经营）须取得经营许可，但两类法定豁免主体除外；经营企业禁止向未经许可的生产或经营企业采购危险化学品。"
    "三输出分别刻画（1）是否负有取得危险化学品经营许可义务；（2）经营资质合规性；（3）采购合规性。"
    (fun f =>
      let exempt := f.isLawfulProducerSellingOwnInPlant.or f.isPortPermitHolderWarehousingInPort
      let permitRequired := f.engagesOperationOrWarehouse.and exempt.not
      let opLawful := permitRequired.not.or f.holdsOperationPermit
      let procLawful := f.procuredFromUnlicensedSupplier.not
      (permitRequired, opLawful, procLawful))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 53, "2"⟩
        "依法设立的危险化学品生产企业在其厂区范围内销售本企业生产的危险化学品，不需要取得危险化学品经营许可。")
        "第二款：生产企业厂区范围内销售自产危化品豁免经营许可。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 53, "3"⟩
        "依照《中华人民共和国港口法》的规定取得港口经营许可证的港口经营人，在港区内从事危险化学品仓储经营，不需要取得危险化学品经营许可。")
        "第三款：持港口经营许可证的港口经营人在港区内从事危化品仓储经营豁免经营许可。"])
    (externalFacts := ["是否从事危险化学品经营或仓储经营、是否持经营许可证、是否属生产企业厂区销售自产、是否属持证港口经营人港区仓储经营、是否向无证企业采购。"])

/-- 第五十三条：经营许可义务、两项豁免及采购禁令三输出全称充要条件。 -/
theorem art53_operation_permit_and_exemptions_iff (f : OperationPermitFacts) :
    let r := art53OperationPermitAndExemptionsModel.expected f
    (r.1 = .established ↔
      f.engagesOperationOrWarehouse = .established ∧
      f.isLawfulProducerSellingOwnInPlant = .negated ∧
      f.isPortPermitHolderWarehousingInPort = .negated) ∧
    (r.1 = .negated ↔
      f.engagesOperationOrWarehouse = .negated ∨
      f.isLawfulProducerSellingOwnInPlant = .established ∨
      f.isPortPermitHolderWarehousingInPort = .established) ∧
    (r.2.1 = .established ↔ r.1 = .negated ∨ f.holdsOperationPermit = .established) ∧
    (r.2.1 = .negated ↔ r.1 = .established ∧ f.holdsOperationPermit = .negated) ∧
    (r.2.2 = .established ↔ f.procuredFromUnlicensedSupplier = .negated) ∧
    (r.2.2 = .negated ↔ f.procuredFromUnlicensedSupplier = .established) := by
  simp [art53OperationPermitAndExemptionsModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十四条：危险化学品经营企业六项法定准入条件（含储存设施条件触发项）。 -/
@[legal_model] structure OperationConditionsFacts where
  compliantPremises : FactStatus
  storesHazchem : FactStatus
  compliantStorageFacilities : FactStatus
  staffTrainedAndPassed : FactStatus
  soundSafetyRules : FactStatus
  fullTimeMgrAndEmExamPassed : FactStatus
  emergencyPlanAndGear : FactStatus
  otherStatutoryMet : FactStatus

/-- 第五十四条：有储存危化品的经营企业叠加要求储存设施符合国标行标；六项条件全部成立方符合经营准入条件。 -/
@[legal_model] def art54OperationConditionsModel :
    LegalModel (OperationConditionsFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 54, "1"⟩ "从事危险化学品经营的企业应当具备下列条件：")
    "危险化学品经营企业须具备合标经营场所（储存的须叠合标储存设施）、培训考核合格从业人员、健全安全规章、专职安全管理人员且主要负责人与管理人员经应急管理部门考核合格、应急预案器材物资及其他法定条件。"
    "全量编码第一款六项条件及储存设施的条件触发分支。"
    (fun f =>
      f.compliantPremises.and
        ((f.storesHazchem.not.or f.compliantStorageFacilities).and
          (f.staffTrainedAndPassed.and
            (f.soundSafetyRules.and
              (f.fullTimeMgrAndEmExamPassed.and
                (f.emergencyPlanAndGear.and f.otherStatutoryMet))))))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 54, "1.1"⟩
        "（一）有符合国家标准、行业标准的经营场所，储存危险化学品的，还应当有符合国家标准、行业标准的储存设施；")
        "第一款第一项：经营场所与储存设施标准。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 54, "1.2"⟩ "（二）从业人员经过专业技术培训并经考核合格；")
        "第一款第二项：从业人员专业技术培训考核合格。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 54, "1.3"⟩ "（三）有健全的安全管理规章制度；")
        "第一款第三项：健全安全管理规章制度。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 54, "1.4"⟩
        "（四）有专职安全生产管理人员，主要负责人和安全生产管理人员具备与本企业危险化学品经营活动相适应的安全生产知识和管理能力，经应急管理部门考核合格；")
        "第一款第四项：专职安全管理人员及主要负责人与管理人员应急考核合格。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 54, "1.5"⟩ "（五）有符合国家规定的危险化学品事故应急预案和必要的应急救援器材、装备、设备和物资；")
        "第一款第五项：应急预案与必要应急救援器材装备物资。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 54, "1.6"⟩ "（六）法律、法规规定的其他条件。")
        "第一款第六项：法律法规规定的其他条件。"])
    (externalFacts := ["经营场所是否合标、是否储存及储存设施是否合标、从业人员培训考核、安全规章、专职人员与管理层考核、应急预案器材及其他法定条件。"])

/-- 第五十四条：危险化学品经营六项准入条件全称充要条件。 -/
theorem art54_operation_conditions_iff (f : OperationConditionsFacts) :
    (art54OperationConditionsModel.expected f = .established ↔
      f.compliantPremises = .established ∧
      (f.storesHazchem = .negated ∨ f.compliantStorageFacilities = .established) ∧
      f.staffTrainedAndPassed = .established ∧
      f.soundSafetyRules = .established ∧
      f.fullTimeMgrAndEmExamPassed = .established ∧
      f.emergencyPlanAndGear = .established ∧
      f.otherStatutoryMet = .established) ∧
    (art54OperationConditionsModel.expected f = .negated ↔
      f.compliantPremises = .negated ∨
      (f.storesHazchem = .established ∧ f.compliantStorageFacilities = .negated) ∨
      f.staffTrainedAndPassed = .negated ∨
      f.soundSafetyRules = .negated ∨
      f.fullTimeMgrAndEmExamPassed = .negated ∨
      f.emergencyPlanAndGear = .negated ∨
      f.otherStatutoryMet = .negated) := by
  simp [art54OperationConditionsModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十五条：经营许可市县两级管辖划分、现场核查与 20 个工作日精确审查、公开及市场监管前置登记（先证后照）。 -/
@[legal_model] structure OperationApprovalFacts where
  isToxicOrPrecursor : FactStatus
  hasMajorHazardStorage : FactStatus
  appliedToMunicipalEm : FactStatus
  appliedToCountyEm : FactStatus
  onsiteCheckDone : FactStatus
  sched : DaySchedule
  receiptDay : Ymd
  decisionDay : Ymd
  approved : FactStatus
  writtenReasonIfDenied : FactStatus
  disclosedToPublic : FactStatus
  registeredWithSamrAfterPermit : FactStatus
  needsOtherDeptPermit : FactStatus
  holdsOtherDeptPermit : FactStatus

/-- 第五十五条：经营剧毒/易制爆或有储存设施且构成重大危险源须报设区市级应急管理部门，其余报县级应急管理部门；
审查须现场核查并在 20 个工作日内决定；获证并办结市场监管登记（含需其他部门许可的叠加持证）后方可开展经营。 -/
@[legal_model] def art55OperationApprovalAndSamrModel :
    LegalModel (OperationApprovalFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 55, "1"⟩
      "从事剧毒化学品、易制爆危险化学品经营的企业，应当向所在地设区的市级人民政府应急管理部门提出申请。从事其他危险化学品经营的企业，应当向所在地县级人民政府应急管理部门提出申请；有储存设施且储存数量构成重大危险源的，应当向所在地设区的市级人民政府应急管理部门提出申请。申请人应当提交其符合本法第五十四条规定条件的证明材料。设区的市级人民政府应急管理部门或者县级人民政府应急管理部门应当依法进行审查，并按照规定对申请人的经营场所、储存设施进行现场核查。自收到证明材料之日起二十个工作日内作出批准或者不予批准的决定。予以批准的，颁发危险化学品经营许可证；不予批准的，书面通知申请人并说明理由。")
    "精准划分设区市级与县级应急管理部门审批管辖，叠加现场核查与 20 个工作日精确审查期限，批准后及时公开且须持证办理市场监管登记（先证后照）后方可从事经营。"
    "三输出分别核验（1）市县管辖正确性；（2）现场核查、20 个工作日精确审查、不批说明理由及批准公开合规；（3）先证后照开展经营适格性。"
    (fun f =>
      let requiresMunicipal := f.isToxicOrPrecursor.or f.hasMajorHazardStorage
      let jurisOk :=
        (requiresMunicipal.and f.appliedToMunicipalEm).or
          (requiresMunicipal.not.and f.appliedToCountyEm)
      let reviewOk := f.onsiteCheckDone.and
        ((withinExactWorkingDays 20 f.sched f.receiptDay f.decisionDay).and
          ((f.approved.or f.writtenReasonIfDenied).and
            (f.approved.not.or f.disclosedToPublic)))
      let launchOk := f.approved.and
        (f.registeredWithSamrAfterPermit.and
          (f.needsOtherDeptPermit.not.or f.holdsOtherDeptPermit))
      (jurisOk, reviewOk, launchOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 55, "2"⟩
        "设区的市级人民政府应急管理部门和县级人民政府应急管理部门应当将其颁发危险化学品经营许可证的情况依照有关法律、行政法规的规定及时向社会公开。")
        "第二款：经营许可证颁发情况及时向社会公开。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 55, "3"⟩
        "申请人持危险化学品经营许可证向市场监督管理部门办理登记手续后，方可从事危险化学品经营活动。法律、行政法规或者国务院规定经营危险化学品还需要经其他有关部门许可的，申请人向市场监督管理部门办理登记手续时应当持相应的许可证件。")
        "第三款：持经营许可证及其他必需许可证件办理市场监管登记后方可经营。"])
    (externalFacts := ["是否经营剧毒/易制爆、是否有构成重大危险源的储存设施、申请受理层级、现场核查、工作日历与收件/决定日、审批结果及公开、市场监管登记与其他部门前置许可。"])

/-- 第五十五条：经营许可市县管辖、20 工作日核查审查与先证后照三输出全称充要条件。 -/
theorem art55_operation_approval_and_samr_iff (f : OperationApprovalFacts) :
    let r := art55OperationApprovalAndSamrModel.expected f
    (r.1 = .established ↔
      ((f.isToxicOrPrecursor = .established ∨ f.hasMajorHazardStorage = .established) ∧
       f.appliedToMunicipalEm = .established) ∨
      (f.isToxicOrPrecursor = .negated ∧ f.hasMajorHazardStorage = .negated ∧
       f.appliedToCountyEm = .established)) ∧
    (r.1 = .negated ↔
      ((f.isToxicOrPrecursor = .negated ∧ f.hasMajorHazardStorage = .negated) ∨
       f.appliedToMunicipalEm = .negated) ∧
      ((f.isToxicOrPrecursor = .established ∨ f.hasMajorHazardStorage = .established) ∨
       f.appliedToCountyEm = .negated)) ∧
    (r.2.1 = .established ↔
      f.onsiteCheckDone = .established ∧
      f.receiptDay.valid = true ∧ f.decisionDay.valid = true ∧ f.decisionDay.lt f.receiptDay = false ∧
      (∃ due, computePeriodEnd f.receiptDay (.workingDays 20) .excludeStartDay .noRollover f.sched = .determined due ∧
         f.decisionDay.le due = true) ∧
      (f.approved = .established ∨ f.writtenReasonIfDenied = .established) ∧
      (f.approved = .negated ∨ f.disclosedToPublic = .established)) ∧
    (r.2.1 = .negated ↔
      f.onsiteCheckDone = .negated ∨
      (f.receiptDay.valid = true ∧ f.decisionDay.valid = true ∧ f.decisionDay.lt f.receiptDay = false ∧
       ∃ due, computePeriodEnd f.receiptDay (.workingDays 20) .excludeStartDay .noRollover f.sched = .determined due ∧
         f.decisionDay.le due = false) ∨
      (f.approved = .negated ∧ f.writtenReasonIfDenied = .negated) ∨
      (f.approved = .established ∧ f.disclosedToPublic = .negated)) ∧
    (r.2.2 = .established ↔
      f.approved = .established ∧ f.registeredWithSamrAfterPermit = .established ∧
      (f.needsOtherDeptPermit = .negated ∨ f.holdsOtherDeptPermit = .established)) ∧
    (r.2.2 = .negated ↔
      f.approved = .negated ∨ f.registeredWithSamrAfterPermit = .negated ∨
      (f.needsOtherDeptPermit = .established ∧ f.holdsOtherDeptPermit = .negated)) := by
  simp [art55OperationApprovalAndSamrModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    withinExactWorkingDays_est_iff, withinExactWorkingDays_neg_iff, and_assoc, or_assoc]

/-- 第五十六条：经营企业储存危化品须遵守第三章储存规定，且危险化学品商店内只能存放民用小包装危险化学品。 -/
@[legal_model] def art56StoreStorageLimitModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 56, "1"⟩
      "危险化学品经营企业储存危险化学品的，应当遵守本法第三章关于储存危险化学品的规定。危险化学品商店内只能存放民用小包装的危险化学品。")
    "经营企业储存危化品须遵守第三章储存规则；危险化学品商店内仅允许存放民用小包装危化品。"
    "两项输出分别核验储存章合规与商店民用小包装限定。"
    (fun storesHazchem compliesCh3Storage isRetailShop onlyCivilSmallPackages =>
      (storesHazchem.not.or compliesCh3Storage,
       isRetailShop.not.or onlyCivilSmallPackages))
    (externalFacts := ["经营企业是否储存危化品、是否遵守第三章储存规定、是否属危化品商店、店内是否仅存放民用小包装危化品。"])

/-- 第五十六条：经营储存合规与商店民用小包装限定双输出全称充要条件。 -/
theorem art56_store_storage_limit_iff (st ch3 shop pkg : FactStatus) :
    ((art56StoreStorageLimitModel.expected st ch3 shop pkg).1 = .established ↔
      st = .negated ∨ ch3 = .established) ∧
    ((art56StoreStorageLimitModel.expected st ch3 shop pkg).1 = .negated ↔
      st = .established ∧ ch3 = .negated) ∧
    ((art56StoreStorageLimitModel.expected st ch3 shop pkg).2 = .established ↔
      shop = .negated ∨ pkg = .established) ∧
    ((art56StoreStorageLimitModel.expected st ch3 shop pkg).2 = .negated ↔
      shop = .established ∧ pkg = .negated) := by
  simp [art56StoreStorageLimitModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十七条：销售提供合标安全技术说明书、禁止经营无说明书标签危化品、不得擅自更改及购买方索取权。 -/
@[legal_model] def art57SalesSdsLabelAndBuyerRightModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 57, "1"⟩
      "危险化学品生产企业、经营企业在销售危险化学品时，应当向购买单位或者个人提供符合法律、行政法规规定和国家标准、行业标准要求的化学品安全技术说明书，不得经营没有化学品安全技术说明书或者化学品安全标签的危险化学品，不得擅自更改化学品安全技术说明书或者化学品安全标签。")
    "销售时须向购买单位或个人提供合标说明书，禁止经营无说明书或无标签危化品，禁止擅自更改说明书或标签；购买方享有索取说明书权利。"
    "输出二元组分别核验（1）销售方说明书标签全链条合规；（2）购买方提出索取时的应得供给触发。"
    (fun sdsProvidedToBuyer hasSdsAndLabel alteredUnauthorized buyerRequestedSds =>
      (sdsProvidedToBuyer.and (hasSdsAndLabel.and alteredUnauthorized.not),
       buyerRequestedSds))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 57, "2"⟩
        "任何单位和个人购买危险化学品时，有权向危险化学品生产企业、经营企业索取有关危险化学品的安全技术说明书，了解其危险特性、防护措施和使用方法。")
        "第二款：购买单位和个人索取化学品安全技术说明书的法定权利。"])
    (externalFacts := ["是否提供合标安全技术说明书、产品是否同时具备说明书和标签、是否擅自更改、购买方是否索取说明书。"])

/-- 第五十七条：销售说明书标签合规与购买方索取权双输出全称充要条件。 -/
theorem art57_sales_sds_label_and_buyer_right_iff (prov has alt req : FactStatus) :
    ((art57SalesSdsLabelAndBuyerRightModel.expected prov has alt req).1 = .established ↔
      prov = .established ∧ has = .established ∧ alt = .negated) ∧
    ((art57SalesSdsLabelAndBuyerRightModel.expected prov has alt req).1 = .negated ↔
      prov = .negated ∨ has = .negated ∨ alt = .established) ∧
    ((art57SalesSdsLabelAndBuyerRightModel.expected prov has alt req).2 = .established ↔
      req = .established) ∧
    ((art57SalesSdsLabelAndBuyerRightModel.expected prov has alt req).2 = .negated ↔
      req = .negated) := by
  simp [art57SalesSdsLabelAndBuyerRightModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第五十八条：购买剧毒化学品与易制爆危险化学品的品类区分。 -/
@[legal_model, legal_non_action] inductive ControlledChemKind where
  | highlyToxic
  | explosivePrecursor
  deriving DecidableEq, Repr

/-- 第五十八条第一款明列的两类重点管控危化品类别。 -/
@[legal_model] def art58ControlledChemKindsModel : LegalModel (List ControlledChemKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 58, "1"⟩
      "依法取得危险化学品安全生产许可证、危险化学品安全使用许可证或者危险化学品经营许可证的企业，凭相应的许可证件购买剧毒化学品、易制爆危险化学品。民用爆炸物品、烟花爆竹、武器装备科研生产企业凭相应许可证购买易制爆危险化学品。")
    "明列剧毒化学品与易制爆危险化学品两类重点管控品类。"
    "锚定第 58 条第 1 款两类受控化学品枚举。"
    [.highlyToxic, .explosivePrecursor]

/-- 第五十八条重点管控危化品类别逐字词项映射。 -/
@[legal_model] def art58ControlledChemKindsMapping :
    LegalModel.EnumerationMapping art58ControlledChemKindsModel :=
  art58ControlledChemKindsModel.mapAtoms
    [("剧毒化学品", .highlyToxic),
     ("易制爆危险化学品", .explosivePrecursor)]

/-- 第五十八条：剧毒化学品与易制爆危险化学品购买主体资质与个人禁购例外规则。 -/
@[legal_model] structure PurchaseQualificationFacts where
  kind : ControlledChemKind
  isIndividual : FactStatus
  /-- 个人购买剧毒时：是否属于剧毒化学品的农药；个人购买易制爆时：是否属于含易制爆的食品添加剂、药品、兽药、消毒剂等生活用品。 -/
  inIndividualCarveOut : FactStatus
  holdsThreeHazchemPermits : FactStatus
  holdsCivilExplosiveFireworksDefensePermit : FactStatus
  holdsPoliceToxicPurchasePermit : FactStatus
  holdsUnitLawfulUseStatement : FactStatus

/-- 第五十八条：
- 单位购买剧毒化学品：须持三类危化品许可证（安全生产/安全使用/经营）或公安机关剧毒化学品购买许可证；
- 单位购买易制爆危险化学品：须持三类危化品许可证、民爆/烟花爆竹/武器装备科研生产许可证或本单位合法用途说明；
- 个人原则不得购买剧毒或易制爆危化品，但剧毒农药（对剧毒）及含易制爆生活用品（对易制爆）除外。 -/
@[legal_model] def art58PurchaseQualificationModel :
    LegalModel (PurchaseQualificationFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 58, "1"⟩
      "依法取得危险化学品安全生产许可证、危险化学品安全使用许可证或者危险化学品经营许可证的企业，凭相应的许可证件购买剧毒化学品、易制爆危险化学品。民用爆炸物品、烟花爆竹、武器装备科研生产企业凭相应许可证购买易制爆危险化学品。")
    "精确区分剧毒化学品与易制爆危险化学品的单位购买凭证（含民爆/烟花爆竹/武器装备许可仅适用于易制爆、本单位合法用途说明仅适用于易制爆）以及个人禁购的两类专门例外。"
    "保留全部主体身份与凭证三态，避免将未知凭证混同为无证。"
    (fun f =>
      let unitQualified :=
        match f.kind with
        | .highlyToxic => f.holdsThreeHazchemPermits.or f.holdsPoliceToxicPurchasePermit
        | .explosivePrecursor =>
          f.holdsThreeHazchemPermits.or
            (f.holdsCivilExplosiveFireworksDefensePermit.or f.holdsUnitLawfulUseStatement)
      (f.isIndividual.not.and unitQualified).or (f.isIndividual.and f.inIndividualCarveOut))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 58, "2"⟩
        "前款规定以外的单位购买剧毒化学品的，应当向所在地县级人民政府公安机关申请取得剧毒化学品购买许可证；购买易制爆危险化学品的，应当持本单位出具的合法用途说明。")
        "第二款：其他单位凭县级公安购买许可证购剧毒、凭本单位合法用途说明购易制爆。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 58, "3"⟩
        "个人不得购买剧毒化学品（属于剧毒化学品的农药除外）和易制爆危险化学品（含有易制爆危险化学品的食品添加剂、药品、兽药、消毒剂等生活用品除外）。")
        "第三款：个人禁止购买剧毒及易制爆危化品与两类法定例外。"])
    (externalFacts := ["化学品类别（剧毒或易制爆）、购买人是否个人、是否落入个人例外、是否持三类危化品许可/民爆烟花军工许可/公安购买许可/合法用途说明。"])

/-- 第五十八条：剧毒化学品与易制爆危险化学品购买资质全称充要条件（区分品类不混同）。 -/
theorem art58_purchase_qualification_iff (f : PurchaseQualificationFacts) :
    (art58PurchaseQualificationModel.expected f = .established ↔
      (f.isIndividual = .negated ∧
       match f.kind with
       | .highlyToxic =>
         f.holdsThreeHazchemPermits = .established ∨ f.holdsPoliceToxicPurchasePermit = .established
       | .explosivePrecursor =>
         f.holdsThreeHazchemPermits = .established ∨
         f.holdsCivilExplosiveFireworksDefensePermit = .established ∨
         f.holdsUnitLawfulUseStatement = .established) ∨
      (f.isIndividual = .established ∧ f.inIndividualCarveOut = .established)) ∧
    (art58PurchaseQualificationModel.expected f = .negated ↔
      (f.isIndividual = .established ∨
       match f.kind with
       | .highlyToxic =>
         f.holdsThreeHazchemPermits = .negated ∧ f.holdsPoliceToxicPurchasePermit = .negated
       | .explosivePrecursor =>
         f.holdsThreeHazchemPermits = .negated ∧
         f.holdsCivilExplosiveFireworksDefensePermit = .negated ∧
         f.holdsUnitLawfulUseStatement = .negated) ∧
      (f.isIndividual = .negated ∨ f.inIndividualCarveOut = .negated)) := by
  cases h : f.kind <;>
    simp [art58PurchaseQualificationModel, LegalModel.literal, h,
      and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十九条：剧毒化学品购买许可证四项申请材料及县级公安机关 3 个工作日精确审查与书面说理。 -/
@[legal_model] structure ToxicPurchasePermitAppFacts where
  licenseOrEntityCertCopy : FactStatus
  varietyAndQtyStatement : FactStatus
  purposeStatement : FactStatus
  handlerIdProof : FactStatus
  sched : DaySchedule
  receiptDay : Ymd
  decisionDay : Ymd
  approved : FactStatus
  writtenReasonIfDenied : FactStatus

/-- 第五十九条：四项申请材料齐备为申请完整要件；县级公安机关须自收到材料之日起 3 个工作日内决定，不予批准须书面通知并说明理由。 -/
@[legal_model] def art59ToxicPurchasePermitProcedureModel :
    LegalModel (ToxicPurchasePermitAppFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 59, "2"⟩
      "县级人民政府公安机关应当自收到前款规定的材料之日起三个工作日内，作出批准或者不予批准的决定。予以批准的，颁发剧毒化学品购买许可证；不予批准的，书面通知申请人并说明理由。")
    "申请剧毒化学品购买许可证须向县级公安机关提交营业执照/法人证书复印件、品种数量说明、用途说明与经办人身份证明四项材料；公安机关须在 3 个工作日内精确决定，不予批准须书面通知并说明理由。"
    "3 个工作日直接调用 `withinExactWorkingDays 3`（底层 `TimePeriod.computePeriodEnd`），缺失节假日信息或日期异常保留 `.undetermined`。"
    (fun f =>
      let docsOk := f.licenseOrEntityCertCopy.and
        (f.varietyAndQtyStatement.and (f.purposeStatement.and f.handlerIdProof))
      let reviewOk := (withinExactWorkingDays 3 f.sched f.receiptDay f.decisionDay).and
        (f.approved.or f.writtenReasonIfDenied)
      (docsOk, reviewOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 59, "1"⟩ "申请取得剧毒化学品购买许可证，申请人应当向所在地县级人民政府公安机关提交下列材料：")
        "第一款：向所在地县级公安机关申请。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 59, "1.1"⟩ "（一）营业执照或者法人证书（登记证书）的复印件；")
        "第一款第一项：营业执照或法人证书复印件。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 59, "1.2"⟩ "（二）拟购买的剧毒化学品品种、数量的说明；")
        "第一款第二项：拟购品种数量说明。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 59, "1.3"⟩ "（三）购买剧毒化学品用途的说明；")
        "第一款第三项：用途说明。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 59, "1.4"⟩ "（四）经办人的身份证明。")
        "第一款第四项：经办人身份证明。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 59, "3"⟩ "剧毒化学品购买许可管理按照国务院公安部门的规定执行。")
        "第三款：按国务院公安部门规定执行。"])
    (externalFacts := ["四项法定申请材料提交情况、工作日历表、收到材料日、决定日、是否批准及不予批准是否书面通知说明理由。"])

/-- 第五十九条：剧毒化学品购买许可材料完备与 3 个工作日审查双输出全称充要条件。 -/
theorem art59_toxic_purchase_permit_procedure_iff (f : ToxicPurchasePermitAppFacts) :
    ((art59ToxicPurchasePermitProcedureModel.expected f).1 = .established ↔
      f.licenseOrEntityCertCopy = .established ∧ f.varietyAndQtyStatement = .established ∧
      f.purposeStatement = .established ∧ f.handlerIdProof = .established) ∧
    ((art59ToxicPurchasePermitProcedureModel.expected f).1 = .negated ↔
      f.licenseOrEntityCertCopy = .negated ∨ f.varietyAndQtyStatement = .negated ∨
      f.purposeStatement = .negated ∨ f.handlerIdProof = .negated) ∧
    ((art59ToxicPurchasePermitProcedureModel.expected f).2 = .established ↔
      f.receiptDay.valid = true ∧ f.decisionDay.valid = true ∧ f.decisionDay.lt f.receiptDay = false ∧
      (∃ due, computePeriodEnd f.receiptDay (.workingDays 3) .excludeStartDay .noRollover f.sched = .determined due ∧
         f.decisionDay.le due = true) ∧
      (f.approved = .established ∨ f.writtenReasonIfDenied = .established)) ∧
    ((art59ToxicPurchasePermitProcedureModel.expected f).2 = .negated ↔
      (f.receiptDay.valid = true ∧ f.decisionDay.valid = true ∧ f.decisionDay.lt f.receiptDay = false ∧
       ∃ due, computePeriodEnd f.receiptDay (.workingDays 3) .excludeStartDay .noRollover f.sched = .determined due ∧
         f.decisionDay.le due = false) ∨
      (f.approved = .negated ∧ f.writtenReasonIfDenied = .negated)) := by
  simp [art59ToxicPurchasePermitProcedureModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, withinExactWorkingDays_est_iff, withinExactWorkingDays_neg_iff, and_assoc]

/-- 第六十条：生产企业、经营企业销售剧毒与易制爆危化品查验凭证、按购买许可证载明品种数量销售及禁止向个人销售（附两项例外）。 -/
@[legal_model] structure ControlledSaleFacts where
  buyerIsIndividual : FactStatus
  inIndividualCarveOut : FactStatus
  sellerVerifiedArt58Credential : FactStatus
  buyerHoldsArt58Credential : FactStatus
  usesToxicPurchasePermit : FactStatus
  matchesPermitVarietyAndQty : FactStatus

/-- 第六十条：单位购买须查验并确认第 58 条凭证，持剧毒购买许可证的还须严守载明品种与数量；个人销售仅限两项法定例外。 -/
@[legal_model] def art60ControlledSaleVerificationModel :
    LegalModel (ControlledSaleFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 60, "1"⟩
      "危险化学品生产企业、经营企业销售剧毒化学品、易制爆危险化学品，应当查验本法第五十八条第一款、第二款规定的相关许可证件或者证明文件，不得向不具有相关许可证件或者证明文件的单位销售剧毒化学品、易制爆危险化学品。对持剧毒化学品购买许可证购买剧毒化学品的，应当按照许可证载明的品种、数量销售。")
    "销售剧毒或易制爆危化品向单位销售须查验并确认其具有第 58 条相关凭证且对持剧毒购买许可证者严守载明品种数量；向个人销售原则禁止，仅限剧毒农药及含易制爆生活用品例外。"
    "严格将单位查验/限额路径与个人禁售例外路径互斥组合。"
    (fun f =>
      let unitSaleOk := f.sellerVerifiedArt58Credential.and
        (f.buyerHoldsArt58Credential.and
          (f.usesToxicPurchasePermit.not.or f.matchesPermitVarietyAndQty))
      (f.buyerIsIndividual.not.and unitSaleOk).or (f.buyerIsIndividual.and f.inIndividualCarveOut))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 60, "2"⟩
        "禁止向个人销售剧毒化学品（属于剧毒化学品的农药除外）和易制爆危险化学品（含有易制爆危险化学品的食品添加剂、药品、兽药、消毒剂等生活用品除外）。")
        "第二款：禁止向个人销售剧毒及易制爆危化品（含两项法定例外）。"])
    (externalFacts := ["购买方是否个人、是否属个人例外、销售方是否查验第 58 条凭证、买方是否实有凭证、是否持剧毒购买许可证及是否符合载明品种数量。"])

/-- 第六十条：剧毒与易制爆合规销售全称充要条件。 -/
theorem art60_controlled_sale_verification_iff (f : ControlledSaleFacts) :
    (art60ControlledSaleVerificationModel.expected f = .established ↔
      (f.buyerIsIndividual = .negated ∧
       f.sellerVerifiedArt58Credential = .established ∧
       f.buyerHoldsArt58Credential = .established ∧
       (f.usesToxicPurchasePermit = .negated ∨ f.matchesPermitVarietyAndQty = .established)) ∨
      (f.buyerIsIndividual = .established ∧ f.inIndividualCarveOut = .established)) ∧
    (art60ControlledSaleVerificationModel.expected f = .negated ↔
      (f.buyerIsIndividual = .established ∨
       f.sellerVerifiedArt58Credential = .negated ∨
       f.buyerHoldsArt58Credential = .negated ∨
       (f.usesToxicPurchasePermit = .established ∧ f.matchesPermitVarietyAndQty = .negated)) ∧
      (f.buyerIsIndividual = .negated ∨ f.inIndividualCarveOut = .negated)) := by
  simp [art60ControlledSaleVerificationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六十一条与第六十二条“……后三日内”精确公历期限计算（区分排除交易日 vs 包含交易日）。 -/
@[legal_auxiliary "三日内公历备案期限判定，直接调用 TimePeriod.Ymd.addDays?"]
def withinThreeDaysByRule (rule : StartRule) (eventDay filingDay : Ymd) : FactStatus :=
  if !eventDay.valid || !filingDay.valid || filingDay.lt eventDay then
    .undetermined
  else
    let delta := match rule with
      | .excludeStartDay => 3
      | .includeStartDay => 2
    match eventDay.addDays? delta with
    | none => .undetermined
    | some due => FactStatus.ofBool (filingDay.le due)

/-- 第六十一条：销售如实记录与材料至少保存精确公历三年，及销售/购买双方三日内向县级公安机关备案并录入计算机系统。 -/
@[legal_model] structure SalesRecordAndFilingFacts where
  truthfulSaleRecordComplete : FactStatus
  saleDay : Ymd
  recordDiscardDay : Ymd
  filingDay : Ymd
  enteredComputerSystem : FactStatus

/-- 第六十一条：默认主模型采用行政/民事通用期间规则（排除起算当日 `excludeStartDay`，三日截止为 `saleDay + 3`）；
起算日是否包含交易当日的分歧另以 `art61ThreeDayExcludeStartCandidate` 与 `art61ThreeDayIncludeStartCandidate` 双候选显式刻画。 -/
@[legal_model] def art61SalesRecordAndThreeDayFilingModel :
    LegalModel (SalesRecordAndFilingFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 61, "1"⟩
      "危险化学品生产企业、经营企业销售剧毒化学品、易制爆危险化学品，应当如实记录购买单位的名称、地址，经办人的姓名、身份证号码以及所购买的剧毒化学品、易制爆危险化学品的品种、数量、用途。销售记录以及经办人的身份证明复印件、相关许可证件复印件或者证明文件的保存期限不得少于三年。")
    "销售剧毒/易制爆危化品须如实记录买方及经办人与品量用途并将记录及复印件保存不少于精确公历三年；销售企业与购买单位须在销售购买后三日内向县级公安机关备案并录入计算机系统。"
    "两项输出分别核验（1）第一款如实记录与三年精确公历保存合规；（2）第二款三日内公安备案及录入系统合规。"
    (fun f =>
      let recOk := f.truthfulSaleRecordComplete.and (retainedAtLeastYears 3 f.saleDay f.recordDiscardDay)
      let fileOk := (withinThreeDaysByRule .excludeStartDay f.saleDay f.filingDay).and f.enteredComputerSystem
      (recOk, fileOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 61, "2"⟩
        "剧毒化学品、易制爆危险化学品的销售企业、购买单位应当在销售、购买后三日内，将所销售、购买的剧毒化学品、易制爆危险化学品的品种、数量以及流向信息报所在地县级人民政府公安机关备案，并录入计算机系统。")
        "第二款：销售购买后三日内向县级公安机关备案并录入计算机系统。"])
    (externalFacts := ["是否如实记录全部法定要素、销售日期、记录销毁日期、向县级公安备案日期、是否录入计算机系统。"])

/-- 第六十一条：销售记录精确公历三年保存与三日内备案录机双输出全称充要条件。 -/
theorem art61_sales_record_and_three_day_filing_iff (f : SalesRecordAndFilingFacts) :
    let r := art61SalesRecordAndThreeDayFilingModel.expected f
    (r.1 = .established ↔
      f.truthfulSaleRecordComplete = .established ∧
      f.saleDay.valid = true ∧ f.recordDiscardDay.valid = true ∧
      f.recordDiscardDay.lt f.saleDay = false ∧
      ∃ minEnd, f.saleDay.addYearsClamped? 3 = some minEnd ∧
        minEnd.le f.recordDiscardDay = true) ∧
    (r.1 = .negated ↔
      f.truthfulSaleRecordComplete = .negated ∨
      (f.saleDay.valid = true ∧ f.recordDiscardDay.valid = true ∧
       f.recordDiscardDay.lt f.saleDay = false ∧
       ∃ minEnd, f.saleDay.addYearsClamped? 3 = some minEnd ∧
         minEnd.le f.recordDiscardDay = false)) ∧
    (r.2 = .established ↔
      f.saleDay.valid = true ∧ f.filingDay.valid = true ∧ f.filingDay.lt f.saleDay = false ∧
      (∃ due, f.saleDay.addDays? 3 = some due ∧ f.filingDay.le due = true) ∧
      f.enteredComputerSystem = .established) ∧
    (r.2 = .negated ↔
      (f.saleDay.valid = true ∧ f.filingDay.valid = true ∧ f.filingDay.lt f.saleDay = false ∧
       ∃ due, f.saleDay.addDays? 3 = some due ∧ f.filingDay.le due = false) ∨
      f.enteredComputerSystem = .negated) := by
  unfold art61SalesRecordAndThreeDayFilingModel LegalModel.literal withinThreeDaysByRule
  dsimp only
  simp only [and_est_iff, and_neg_iff, retainedAtLeastYears_est_iff, retainedAtLeastYears_neg_iff]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · constructor
    · intro ⟨h1, h2⟩
      by_cases hs : f.saleDay.valid = true
      · by_cases hf : f.filingDay.valid = true
        · by_cases hlt : f.filingDay.lt f.saleDay = true
          · simp [hs, hf, hlt] at h1
          · simp only [hs, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h1
            cases hadd : f.saleDay.addDays? 3 with
            | none => simp [hadd] at h1
            | some due =>
              rw [hadd] at h1
              rw [ofBool_est_iff] at h1
              exact ⟨hs, hf, Bool.eq_false_iff.mpr hlt, ⟨due, rfl, h1⟩, h2⟩
        · simp [hs, hf] at h1
      · simp [hs] at h1
    · intro ⟨hs, hf, hlt, ⟨due, hadd, hle⟩, h2⟩
      refine ⟨?_, h2⟩
      simp [hs, hf, hlt, hadd, ofBool_est_iff, hle]
  · constructor
    · intro h
      rcases h with h1 | h2
      · left
        by_cases hs : f.saleDay.valid = true
        · by_cases hf : f.filingDay.valid = true
          · by_cases hlt : f.filingDay.lt f.saleDay = true
            · simp [hs, hf, hlt] at h1
            · simp only [hs, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h1
              cases hadd : f.saleDay.addDays? 3 with
              | none => simp [hadd] at h1
              | some due =>
                rw [hadd] at h1
                rw [ofBool_neg_iff] at h1
                exact ⟨hs, hf, Bool.eq_false_iff.mpr hlt, due, rfl, h1⟩
          · simp [hs, hf] at h1
        · simp [hs] at h1
      · exact Or.inr h2
    · intro h
      rcases h with ⟨hs, hf, hlt, due, hadd, hle⟩ | h2
      · left
        simp [hs, hf, hlt, hadd, ofBool_neg_iff, hle]
      · exact Or.inr h2

/-- 第六十一条第 2 款：按指定起算规则核验销售、购买后三日内备案是否按期完成（绑定法源以供双候选解释引用）。 -/
@[legal_model] def art61ThreeDayFilingRuleModel :
    LegalModel (StartRule → Ymd → Ymd → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 61, "2"⟩
      "剧毒化学品、易制爆危险化学品的销售企业、购买单位应当在销售、购买后三日内，将所销售、购买的剧毒化学品、易制爆危险化学品的品种、数量以及流向信息报所在地县级人民政府公安机关备案，并录入计算机系统。")
    "在给定起算规则（排除交易当日或包含交易当日）下，以精确公历日期判定三日内公安备案是否按期完成。"
    "非法日期或日期倒置一律失败关闭返回 `.undetermined`。"
    withinThreeDaysByRule
    (externalFacts := ["起算日规则、销售或购买日期、向县级公安机关备案日期。"])

/-- 第六十一条第 2 款：任意起算规则与公历日期对下的全称成立与否定充要条件（同步锁定 `.undetermined` 失败关闭域）。 -/
theorem art61_three_day_filing_rule_iff (rule : StartRule) (eventDay filingDay : Ymd) :
    let delta := match rule with | .excludeStartDay => 3 | .includeStartDay => 2
    (art61ThreeDayFilingRuleModel.expected rule eventDay filingDay = .established ↔
      eventDay.valid = true ∧ filingDay.valid = true ∧ filingDay.lt eventDay = false ∧
      ∃ due, eventDay.addDays? delta = some due ∧ filingDay.le due = true) ∧
    (art61ThreeDayFilingRuleModel.expected rule eventDay filingDay = .negated ↔
      eventDay.valid = true ∧ filingDay.valid = true ∧ filingDay.lt eventDay = false ∧
      ∃ due, eventDay.addDays? delta = some due ∧ filingDay.le due = false) := by
  unfold art61ThreeDayFilingRuleModel LegalModel.literal withinThreeDaysByRule
  dsimp only
  cases rule <;> dsimp only
  · constructor
    · by_cases he : eventDay.valid = true
      · by_cases hf : filingDay.valid = true
        · by_cases hlt : filingDay.lt eventDay = true
          · simp [he, hf, hlt]
          · simp only [he, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              true_and]
            cases hadd : eventDay.addDays? 3 with
            | none => simp
            | some due => simp [ofBool_est_iff]
        · simp [he, hf]
      · simp [he]
    · by_cases he : eventDay.valid = true
      · by_cases hf : filingDay.valid = true
        · by_cases hlt : filingDay.lt eventDay = true
          · simp [he, hf, hlt]
          · simp only [he, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              true_and]
            cases hadd : eventDay.addDays? 3 with
            | none => simp
            | some due => simp [ofBool_neg_iff]
        · simp [he, hf]
      · simp [he]
  · constructor
    · by_cases he : eventDay.valid = true
      · by_cases hf : filingDay.valid = true
        · by_cases hlt : filingDay.lt eventDay = true
          · simp [he, hf, hlt]
          · simp only [he, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              true_and]
            cases hadd : eventDay.addDays? 2 with
            | none => simp
            | some due => simp [ofBool_est_iff]
        · simp [he, hf]
      · simp [he]
    · by_cases he : eventDay.valid = true
      · by_cases hf : filingDay.valid = true
        · by_cases hlt : filingDay.lt eventDay = true
          · simp [he, hf, hlt]
          · simp only [he, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              true_and]
            cases hadd : eventDay.addDays? 2 with
            | none => simp
            | some due => simp [ofBool_neg_iff]
        · simp [he, hf]
      · simp [he]

/-- 第六十一条第 2 款“销售、购买后三日内”双候选解释（均标 `.unverified` 留交法学复核）：
- `art61ThreeDayExcludeStartCandidate`：排除销售/购买当日，截止至 `saleDay + 3`；
- `art61ThreeDayIncludeStartCandidate`：字面包含销售/购买当日，截止至 `saleDay + 2`。 -/
@[legal_auxiliary "第六十一条第二款三日内公安备案起算日未核验候选解释（排除交易当日）"]
def art61ThreeDayExcludeStartCandidate : Candidate (Ymd × Ymd) where
  id := "hc_art61_p2_three_days_exclude_start"
  provisionId := "cn_06_030#61#2"
  methods := [.systematic]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国危险化学品安全法（第六十一条第二款）"
      effectiveDate := some 20260501
      scopeNote := "参照一般法定日计算排除起算当日，自次日起算三日（到期为 eventDay + 3），待配套公安规章核定。" }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => art61ThreeDayFilingRuleModel.expected .excludeStartDay p.1 p.2 = .established

@[legal_auxiliary "第六十一条第二款三日内公安备案起算日未核验候选解释（包含交易当日）"]
def art61ThreeDayIncludeStartCandidate : Candidate (Ymd × Ymd) where
  id := "hc_art61_p2_three_days_include_start"
  provisionId := "cn_06_030#61#2"
  methods := [.literal]
  basis :=
    { kind := .statutoryText
      sourceTitle := "中华人民共和国危险化学品安全法（第六十一条第二款）"
      effectiveDate := some 20260501
      scopeNote := "字面起算包含销售/购买当日在内共三日（到期为 eventDay + 2），待配套公安规章核定。" }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false
  holds := fun p => art61ThreeDayFilingRuleModel.expected .includeStartDay p.1 p.2 = .established

/-- 第六十一条第 2 款双候选解释精确分歧域：在任意有效顺时日期对上，排除起算日与包含起算日恰好在
`filingDay` 落于 `eventDay + 2` 之后且不晚于 `eventDay + 3`（即第 3 顺延日）时产生分歧，并附闰年与施行后具体见证。 -/
theorem art61_three_day_candidates_disagreement_iff (eventDay filingDay : Ymd)
    (he : eventDay.valid = true) (hf : filingDay.valid = true)
    (hle : filingDay.lt eventDay = false) :
    (art61ThreeDayFilingRuleModel.expected .excludeStartDay eventDay filingDay = .established ∧
     art61ThreeDayFilingRuleModel.expected .includeStartDay eventDay filingDay ≠ .established) ↔
    ((∃ d3, eventDay.addDays? 3 = some d3 ∧ filingDay.le d3 = true) ∧
     ¬ (∃ d2, eventDay.addDays? 2 = some d2 ∧ filingDay.le d2 = true)) := by
  unfold art61ThreeDayFilingRuleModel LegalModel.literal withinThreeDaysByRule
  dsimp only
  simp only [he, hf, hle, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro ⟨h3, h2⟩
    constructor
    · cases ha3 : eventDay.addDays? 3 with
      | none => simp [ha3] at h3
      | some d3 =>
        rw [ha3] at h3
        rw [ofBool_est_iff] at h3
        exact ⟨d3, rfl, h3⟩
    · intro ⟨d2, ha2, hle2⟩
      apply h2
      simp [ha2, ofBool_est_iff, hle2]
  · intro ⟨⟨d3, ha3, hle3⟩, hnot2⟩
    constructor
    · simp [ha3, ofBool_est_iff, hle3]
    · intro h2
      cases ha2 : eventDay.addDays? 2 with
      | none => simp [ha2] at h2
      | some d2 =>
        rw [ha2] at h2
        rw [ofBool_est_iff] at h2
        exact hnot2 ⟨d2, ha2, h2⟩

/-- 第六十一条第 2 款双候选解释非重言分歧见证（含 2026-05-01 施行首日与 2028 闰年 2 月跨月边界）。 -/
theorem art61_three_day_candidates_disagree_witness :
    art61ThreeDayExcludeStartCandidate.status = .unverified ∧
    art61ThreeDayIncludeStartCandidate.status = .unverified ∧
    DisagreeOn
      (fun p : Ymd × Ymd => p.1.valid = true ∧ p.2.valid = true ∧ p.2.lt p.1 = false)
      art61ThreeDayExcludeStartCandidate.holds
      art61ThreeDayIncludeStartCandidate.holds ∧
    art61ThreeDayFilingRuleModel.expected .excludeStartDay ⟨2028, 2, 27⟩ ⟨2028, 3, 1⟩ = .established ∧
    art61ThreeDayFilingRuleModel.expected .includeStartDay ⟨2028, 2, 27⟩ ⟨2028, 3, 1⟩ = .negated := by
  refine ⟨rfl, rfl,
    ⟨(⟨2026, 5, 1⟩, ⟨2026, 5, 4⟩), by decide,
      Or.inl ⟨by simp [art61ThreeDayExcludeStartCandidate]; decide,
              by simp [art61ThreeDayIncludeStartCandidate]; decide⟩⟩,
    by decide, by decide⟩

/-- 第六十二条：使用剧毒/易制爆单位严禁出借；原则禁止转让，仅因转产停产搬迁关闭确需转让时
可向具备第 58 条凭证的单位转让，且须在转让后三日内报县级公安机关备案。 -/
@[legal_model] structure ControlledTransferFacts where
  isLending : FactStatus
  isTransfer : FactStatus
  dueToClosureOrRelocation : FactStatus
  transfereeHasArt58UnitCredential : FactStatus
  transferDay : Ymd
  filingDay : Ymd

/-- 第六十二条：出借绝对禁止；转让须同时满足转产/停产/搬迁/关闭确需转让、受让方为具第 58 条凭证的单位，
且转让后三日内向县级公安机关备案（默认遵循 `excludeStartDay`）。 -/
@[legal_model] def art62LendingAndTransferModel :
    LegalModel (ControlledTransferFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 62, "1"⟩
      "使用剧毒化学品、易制爆危险化学品的单位不得出借、转让其购买的剧毒化学品、易制爆危险化学品；因转产、停产、搬迁、关闭等确需转让的，应当向具有本法第五十八条第一款、第二款规定的相关许可证件或者证明文件的单位转让，并在转让后三日内将所转让的剧毒化学品、易制爆危险化学品品种、数量以及流向信息报所在地县级人民政府公安机关备案。")
    "使用单位严禁出借剧毒或易制爆危化品；转让仅限转产停产搬迁关闭等确需情形且受让方须为具第 58 条第 1、2 款凭证的单位，并在转让后三日内向县级公安机关备案。"
    "两项输出分别核验（1）未出借且转让实体条件合法；（2）转让后三日内公安备案合规。"
    (fun f =>
      let transferSubstantiveOk := f.isLending.not.and
        (f.isTransfer.not.or (f.dueToClosureOrRelocation.and f.transfereeHasArt58UnitCredential))
      let transferFilingOk := f.isTransfer.not.or
        (withinThreeDaysByRule .excludeStartDay f.transferDay f.filingDay)
      (transferSubstantiveOk, transferFilingOk))
    (externalFacts := ["是否出借、是否转让、是否因转产停产搬迁关闭确需转让、受让方是否具备第 58 条第 1/2 款凭证、转让日与公安备案日。"])

/-- 第六十二条：禁止出借与限条件转让及三日备案双输出全称充要条件。 -/
theorem art62_lending_and_transfer_iff (f : ControlledTransferFacts) :
    ((art62LendingAndTransferModel.expected f).1 = .established ↔
      f.isLending = .negated ∧
      (f.isTransfer = .negated ∨
       (f.dueToClosureOrRelocation = .established ∧ f.transfereeHasArt58UnitCredential = .established))) ∧
    ((art62LendingAndTransferModel.expected f).1 = .negated ↔
      f.isLending = .established ∨
      (f.isTransfer = .established ∧
       (f.dueToClosureOrRelocation = .negated ∨ f.transfereeHasArt58UnitCredential = .negated))) ∧
    ((art62LendingAndTransferModel.expected f).2 = .established ↔
      f.isTransfer = .negated ∨
      (f.transferDay.valid = true ∧ f.filingDay.valid = true ∧ f.filingDay.lt f.transferDay = false ∧
       ∃ due, f.transferDay.addDays? 3 = some due ∧ f.filingDay.le due = true)) ∧
    ((art62LendingAndTransferModel.expected f).2 = .negated ↔
      f.isTransfer = .established ∧
      (f.transferDay.valid = true ∧ f.filingDay.valid = true ∧ f.filingDay.lt f.transferDay = false ∧
       ∃ due, f.transferDay.addDays? 3 = some due ∧ f.filingDay.le due = false)) := by
  unfold art62LendingAndTransferModel LegalModel.literal withinThreeDaysByRule
  dsimp only
  simp only [and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · constructor
    · intro h
      rcases h with h1 | h2
      · exact Or.inl h1
      · right
        by_cases ht : f.transferDay.valid = true
        · by_cases hf : f.filingDay.valid = true
          · by_cases hlt : f.filingDay.lt f.transferDay = true
            · simp [ht, hf, hlt] at h2
            · simp only [ht, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h2
              cases hadd : f.transferDay.addDays? 3 with
              | none => simp [hadd] at h2
              | some due =>
                rw [hadd] at h2
                rw [ofBool_est_iff] at h2
                exact ⟨ht, hf, Bool.eq_false_iff.mpr hlt, due, rfl, h2⟩
          · simp [ht, hf] at h2
        · simp [ht] at h2
    · intro h
      rcases h with h1 | ⟨ht, hf, hlt, due, hadd, hle⟩
      · exact Or.inl h1
      · right
        simp [ht, hf, hlt, hadd, ofBool_est_iff, hle]
  · constructor
    · intro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases ht : f.transferDay.valid = true
      · by_cases hf : f.filingDay.valid = true
        · by_cases hlt : f.filingDay.lt f.transferDay = true
          · simp [ht, hf, hlt] at h2
          · simp only [ht, hf, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h2
            cases hadd : f.transferDay.addDays? 3 with
            | none => simp [hadd] at h2
            | some due =>
              rw [hadd] at h2
              rw [ofBool_neg_iff] at h2
              exact ⟨ht, hf, Bool.eq_false_iff.mpr hlt, due, rfl, h2⟩
        · simp [ht, hf] at h2
      · simp [ht] at h2
    · intro ⟨h1, ht, hf, hlt, due, hadd, hle⟩
      refine ⟨h1, ?_⟩
      simp [ht, hf, hlt, hadd, ofBool_neg_iff, hle]

/-- 第六十三条：禁止在互联网上销售、购买剧毒化学品、易制爆危险化学品。 -/
@[legal_model] def art63OnlineControlledTradeBanModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 63, "1"⟩ "禁止在互联网上销售、购买剧毒化学品、易制爆危险化学品。")
    "在互联网上销售或者购买剧毒化学品、易制爆危险化学品的，均触犯本条禁止性规范。"
    "显性分列（1）互联网销售违规与（2）互联网购买违规两项输出，以衔接第 107 条第 4 款仅明文处罚“互联网上销售”的跨条对照。"
    (fun isToxicOrPrecursor isOnline isSale isPurchase =>
      (isToxicOrPrecursor.and (isOnline.and isSale),
       isToxicOrPrecursor.and (isOnline.and isPurchase)))
    (externalFacts := ["是否属剧毒或易制爆危化品、交易是否通过互联网进行、行为是销售还是购买。"])

/-- 第六十三条：互联网销售违规与互联网购买违规双输出全称充要条件。 -/
theorem art63_online_controlled_trade_ban_iff (tp onl sale pur : FactStatus) :
    ((art63OnlineControlledTradeBanModel.expected tp onl sale pur).1 = .established ↔
      tp = .established ∧ onl = .established ∧ sale = .established) ∧
    ((art63OnlineControlledTradeBanModel.expected tp onl sale pur).1 = .negated ↔
      tp = .negated ∨ onl = .negated ∨ sale = .negated) ∧
    ((art63OnlineControlledTradeBanModel.expected tp onl sale pur).2 = .established ↔
      tp = .established ∧ onl = .established ∧ pur = .established) ∧
    ((art63OnlineControlledTradeBanModel.expected tp onl sale pur).2 = .negated ↔
      tp = .negated ∨ onl = .negated ∨ pur = .negated) := by
  simp [art63OnlineControlledTradeBanModel, LegalModel.literal, and_est_iff, and_neg_iff]

end CnLaw.Semantics.Social.HazardousChemicals.SafeUseAndOperation
