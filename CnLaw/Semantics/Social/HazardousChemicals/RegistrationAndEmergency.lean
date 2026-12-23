import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第七章 危险化学品登记与第八章 事故应急救援（第 85–97 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，对第七章全部 5 条（第 85–89 条）与第八章全部 8 条（第 90–97 条）共 13 条
进行纯内核三态建模与全称双向性质证明。

## 规则覆盖与关键边界
- 第 85–89 条：危化品登记制度；生产企业与进口企业向登记机构登记的六项法定内容、同企业同品种不重复登记例外及新危险特性/内容变更及时变更登记；研发/试产试销低量低释放低暴露危化品免予登记；登记机构向工信、公安、自然资源、生态、交通、农业农村、卫健、海关、市场监管、能源、军事机关等十一类单位数据共享；新化学物质环境管理登记环保法转致。
- 第 90–97 条：县级以上地方政府多部门应急预案报批公布、监管部门预案专章及解放军/武警依中央军委命令参加救援；危化品单位应急预案队伍演练备案公布及生产经营规模较小可不建队但须指定兼职人员例外；县级以上政府化工园区专业救援力量建设与园内单位联合建队；事故单位主要负责人立即救援、向五部门报告、通知受影响方及道路水路事故叠加报交通运输部门；直接危及人身安全紧急情况下现场带班人员/班组长/调度人员立即下达停产撤人命令权；地方政府立即组织五部门救援与四项处置措施；有关单位技术指导协助；环境污染生态破坏信息由履行统一领导职责的人民政府统一发布。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.RegistrationAndEmergency

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第七章 危险化学品登记（第 85–89 条） -/

/-- 第八十五条：国家危险化学品登记制度的技术与信息支撑目标。 -/
@[legal_model] def art85RegistrationSystemModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 85, "1"⟩ "国家实行危险化学品登记制度，为危险化学品安全管理以及危险化学品事故预防和应急救援提供技术、信息支持。")
    "危险化学品登记制度的运行须同时服务于安全管理与事故预防应急救援两项技术信息支撑职能。"
    "两项目标合取核验登记制度功能完整性。"
    (fun supportsSafetyMgmt supportsPreventionAndRescue =>
      supportsSafetyMgmt.and supportsPreventionAndRescue)
    (externalFacts := ["登记系统是否服务于危化品安全管理、是否提供事故预防和应急救援技术信息支持。"])

/-- 第八十五条：危险化学品登记制度支撑目标全称充要条件。 -/
theorem art85_registration_system_iff (sm pr : FactStatus) :
    (art85RegistrationSystemModel.expected sm pr = .established ↔
      sm = .established ∧ pr = .established) ∧
    (art85RegistrationSystemModel.expected sm pr = .negated ↔
      sm = .negated ∨ pr = .negated) := by
  simp [art85RegistrationSystemModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第八十六条：生产企业、进口企业登记义务（含六项内容）、同企业同品种不重复登记例外及新特性/内容变更及时变更登记。 -/
@[legal_model] structure ChemicalRegistrationFacts where
  isProducerOrImporter : FactStatus
  alreadyRegisteredSameEnterpriseAndVariety : FactStatus
  exemptUnderArt87 : FactStatus
  registeredWithAllSixItems : FactStatus
  newHazardOrContentChanged : FactStatus
  timelyAmendedRegistration : FactStatus

/-- 第八十六条：输出三元组核验（1）是否负有初次登记义务（排除同企业同品种已登记与第 87 条免登情形）；
（2）初次登记及六项法定内容完备合规；（3）发现新危险特性或登记内容变更时及时办理变更登记合规。 -/
@[legal_model] def art86RegistrationDutyAndAmendmentModel :
    LegalModel (ChemicalRegistrationFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "1"⟩
      "危险化学品生产企业、进口企业应当向国务院应急管理部门负责危险化学品登记的机构（以下简称危险化学品登记机构）办理危险化学品登记。")
    "生产企业与进口企业须向登记机构办理含六项内容的登记；同一企业生产或进口的同一品种不重复登记；发现新危险特性或其他登记内容变更的须及时办理变更手续。"
    "联动排除同企业同品种已登记与第 87 条低量低释放低暴露免登情形，确保初次登记义务与变更义务清晰解耦。"
    (fun f =>
      let initialRequired := f.isProducerOrImporter.and
        (f.alreadyRegisteredSameEnterpriseAndVariety.not.and f.exemptUnderArt87.not)
      let initialOk := initialRequired.not.or f.registeredWithAllSixItems
      let amendOk := (f.isProducerOrImporter.and f.newHazardOrContentChanged).not.or
        f.timelyAmendedRegistration
      (initialRequired, initialOk, amendOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "2"⟩ "危险化学品登记包括下列内容：")
        "第二款：登记六项内容总起。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "2.1"⟩ "（一）分类和标签信息；")
        "第二款第一项：分类和标签信息。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "2.2"⟩ "（二）物理、化学性质；")
        "第二款第二项：物理化学性质。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "2.3"⟩ "（三）主要用途；")
        "第二款第三项：主要用途。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "2.4"⟩ "（四）危险特性；")
        "第二款第四项：危险特性。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "2.5"⟩ "（五）储存、使用、运输的安全要求；")
        "第二款第五项：储存使用运输安全要求。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "2.6"⟩ "（六）出现危险情况的应急处置措施。")
        "第二款第六项：应急处置措施。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "3"⟩
        "对同一企业生产、进口的同一品种的危险化学品，不进行重复登记。危险化学品生产企业、进口企业发现其生产、进口的危险化学品有新的危险特性或者其他登记内容发生变更的，应当及时向危险化学品登记机构办理登记内容变更手续。")
        "第三款：同企业同品种不重复登记与发现新危险特性/变更及时办理变更手续。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 86, "4"⟩ "危险化学品登记的具体办法由国务院应急管理部门制定。")
        "第四款：具体办法制定权限。"])
    (externalFacts := ["是否生产企业或进口企业、是否同企业同品种已登记、是否符合第 87 条免登、是否完备登记六项内容、是否发现新危险特性或登记内容变更、是否及时变更登记。"])

/-- 第八十六条：初次登记义务、六项内容完备及变更登记三输出全称充要条件。 -/
theorem art86_registration_duty_and_amendment_iff (f : ChemicalRegistrationFacts) :
    let r := art86RegistrationDutyAndAmendmentModel.expected f
    (r.1 = .established ↔
      f.isProducerOrImporter = .established ∧
      f.alreadyRegisteredSameEnterpriseAndVariety = .negated ∧
      f.exemptUnderArt87 = .negated) ∧
    (r.1 = .negated ↔
      f.isProducerOrImporter = .negated ∨
      f.alreadyRegisteredSameEnterpriseAndVariety = .established ∨
      f.exemptUnderArt87 = .established) ∧
    (r.2.1 = .established ↔ r.1 = .negated ∨ f.registeredWithAllSixItems = .established) ∧
    (r.2.1 = .negated ↔ r.1 = .established ∧ f.registeredWithAllSixItems = .negated) ∧
    (r.2.2 = .established ↔
      f.isProducerOrImporter = .negated ∨ f.newHazardOrContentChanged = .negated ∨
      f.timelyAmendedRegistration = .established) ∧
    (r.2.2 = .negated ↔
      f.isProducerOrImporter = .established ∧ f.newHazardOrContentChanged = .established ∧
      f.timelyAmendedRegistration = .negated) := by
  simp [art86RegistrationDutyAndAmendmentModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第八十七条：研究开发、试产试销过程中的低量低释放、低暴露危化品等免予登记条件。 -/
@[legal_model] def art87RegistrationExemptionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 87, "1"⟩
      "国家对研究开发、试产试销过程中的低量低释放、低暴露的危险化学品等免予登记。免予登记的具体办法由国务院应急管理部门会同工业和信息化、公安、生态环境、农业农村、卫生健康、海关等部门制定。")
    "处于研究开发或试产试销过程、满足低量低释放低暴露特征并符合多部门免予登记具体办法的危险化学品，免予办理危险化学品登记。"
    "三要件合取界定免予登记适格性。"
    (fun inRdOrTrialStage lowVolumeReleaseExposure meetsExemptionRules =>
      inRdOrTrialStage.and (lowVolumeReleaseExposure.and meetsExemptionRules))
    (externalFacts := ["是否处于研发或试产试销过程、是否属低量低释放低暴露、是否符合国家免予登记具体办法。"])

/-- 第八十七条：低量低释放低暴露免予登记三要件全称充要条件。 -/
theorem art87_registration_exemption_iff (rd low rul : FactStatus) :
    (art87RegistrationExemptionModel.expected rd low rul = .established ↔
      rd = .established ∧ low = .established ∧ rul = .established) ∧
    (art87RegistrationExemptionModel.expected rd low rul = .negated ↔
      rd = .negated ∨ low = .negated ∨ rul = .negated) := by
  simp [art87RegistrationExemptionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第八十八条：危险化学品登记机构与工信、公安、自然资源、生态、交通、农业农村、卫健、海关、市场监管、能源、军事机关共享数据。 -/
@[legal_model] def art88RegistrationDataSharingModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 88, "1"⟩
      "危险化学品登记机构应当将危险化学品登记信息数据与工业和信息化、公安、自然资源、生态环境、交通运输、农业农村、卫生健康、海关、市场监督管理、能源、军事机关等单位共享。")
    "危险化学品登记机构须面向十类行政部门及军事机关等单位共享危化品登记信息数据。"
    "两要素合取核验面向行政部门及军事机关的双向数据共享。"
    (fun sharedWithCivilDepts sharedWithMilitaryOrgans =>
      sharedWithCivilDepts.and sharedWithMilitaryOrgans)
    (externalFacts := ["登记信息数据是否与工信公安自然资源生态交通农业农村卫健海关市场监管能源等部门共享、是否与军事机关共享。"])

/-- 第八十八条：登记数据跨部门与军地共享全称充要条件。 -/
theorem art88_registration_data_sharing_iff (civ mil : FactStatus) :
    (art88RegistrationDataSharingModel.expected civ mil = .established ↔
      civ = .established ∧ mil = .established) ∧
    (art88RegistrationDataSharingModel.expected civ mil = .negated ↔
      civ = .negated ∨ mil = .negated) := by
  simp [art88RegistrationDataSharingModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第八十九条：新化学物质环境管理登记转致生态环境保护有关法律法规规章。 -/
@[legal_model] def art89NewChemicalEnvRegModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 89, "1"⟩ "新化学物质环境管理登记，依照有关生态环境保护的法律、行政法规、规章的规定执行。")
    "涉及新化学物质环境管理登记的，须依照有关生态环境保护法律、行政法规、规章的规定执行。"
    "非新化学物质环境管理登记不触发该项专门合规要求。"
    (fun isNewChemicalEnvReg compliesEcoEnvRegRules =>
      isNewChemicalEnvReg.not.or compliesEcoEnvRegRules)
    (externalFacts := ["是否涉及新化学物质环境管理登记、是否遵守生态环境保护有关法律法规规章。"])

/-- 第八十九条：新化学物质环境管理登记转致合规全称充要条件。 -/
theorem art89_new_chemical_env_reg_iff (nc eco : FactStatus) :
    (art89NewChemicalEnvRegModel.expected nc eco = .established ↔
      nc = .negated ∨ eco = .established) ∧
    (art89NewChemicalEnvRegModel.expected nc eco = .negated ↔
      nc = .established ∧ eco = .negated) := by
  simp [art89NewChemicalEnvRegModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第八章 事故应急救援（第 90–97 条） -/

/-- 第九十条：县级以上地方政府应急预案制定报批公布、监管部门预案涵盖危化品应急处置及解放军/武警依中央军委命令参援。 -/
@[legal_model] def art90GovtEmergencyPlanAndMilitaryRescueModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 90, "1"⟩
      "县级以上地方人民政府应急管理部门应当会同工业和信息化、公安、生态环境、交通运输、卫生健康、市场监督管理等部门，根据本地区实际情况，制定危险化学品事故应急预案，报本级人民政府批准，并依法向社会公布。")
    "县级以上地方应急管理部门须会同多部门制定危化品事故应急预案并报本级政府批准公布，各监管部门预案须包含危化品应急处置内容；解放军和武警部队按中央军委命令依法参加救援。"
    "两项输出分别核验（1）地方与部门应急预案完备公布；（2）军警救援遵循中央军委命令程序。"
    (fun localPlanApprovedAndPublic deptPlanIncludesHazchem militaryParticipating hasCmcOrder =>
      (localPlanApprovedAndPublic.and deptPlanIncludesHazchem,
       militaryParticipating.not.or hasCmcOrder))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 90, "2"⟩ "负有危险化学品安全监督管理职责的部门在制定本部门应急预案时应当包含危险化学品事故应急处置的内容。")
        "第二款：各监管部门本部门预案包含危化品事故应急处置内容。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 90, "3"⟩ "中国人民解放军、中国人民武装警察部队按照中央军事委员会的命令，依法参加危险化学品事故应急救援工作。")
        "第三款：解放军与武警部队按照中央军委命令依法参加应急救援。"])
    (externalFacts := ["地方预案是否多部门会同制定报批公布、监管部门预案是否包含危化品处置内容、军警是否参与救援及是否依中央军委命令。"])

/-- 第九十条：政府应急预案与军警依令救援双输出全称充要条件。 -/
theorem art90_govt_emergency_plan_and_military_rescue_iff (lp dp mp cmc : FactStatus) :
    ((art90GovtEmergencyPlanAndMilitaryRescueModel.expected lp dp mp cmc).1 = .established ↔
      lp = .established ∧ dp = .established) ∧
    ((art90GovtEmergencyPlanAndMilitaryRescueModel.expected lp dp mp cmc).1 = .negated ↔
      lp = .negated ∨ dp = .negated) ∧
    ((art90GovtEmergencyPlanAndMilitaryRescueModel.expected lp dp mp cmc).2 = .established ↔
      mp = .negated ∨ cmc = .established) ∧
    ((art90GovtEmergencyPlanAndMilitaryRescueModel.expected lp dp mp cmc).2 = .negated ↔
      mp = .established ∧ cmc = .negated) := by
  simp [art90GovtEmergencyPlanAndMilitaryRescueModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九十一条：危化品单位应急预案、器材演练、建队（小规模可不建队但须指定兼职救援人员）及报县级以上应急管理部门备案公布。 -/
@[legal_model] structure UnitEmergencyPrepFacts where
  planGearAndDrillsReady : FactStatus
  smallScaleOperation : FactStatus
  builtFullOrPartTimeTeam : FactStatus
  designatedPartTimeRescueStaff : FactStatus
  filedWithEmAndDisclosed : FactStatus

/-- 第九十一条：生产经营规模较小的单位可以不建立应急救援队伍，但必须指定兼职应急救援人员；一般规模单位须依法建立专职或兼职救援队伍。 -/
@[legal_model] def art91UnitEmergencyPrepModel :
    LegalModel (UnitEmergencyPrepFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 91, "1"⟩
      "危险化学品单位应当做好应急准备工作，健全应急管理制度，制定本单位危险化学品事故应急预案，依法建立专职或者兼职应急救援队伍，配备必要的应急救援器材、装备、设备和物资，并定期组织应急救援演练，提高从业人员的应急处置能力。生产经营规模较小的，可以不建立应急救援队伍，但应当指定兼职的应急救援人员，并可以与邻近的应急救援队伍签订应急救援协议。")
    "危险化学品单位须制订预案配足器材定期演练，并依法建队（规模较小可不建队但须指定兼职救援人员），同时将预案报县级以上应急管理部门备案并依法公布。"
    "两项输出分别核验（1）预案器材演练及按规模分层建队/兼职人员配置合规；（2）预案备案与依法公布合规。"
    (fun f =>
      let teamOk := f.builtFullOrPartTimeTeam.or
        (f.smallScaleOperation.and f.designatedPartTimeRescueStaff)
      (f.planGearAndDrillsReady.and teamOk, f.filedWithEmAndDisclosed))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 91, "2"⟩
        "危险化学品单位应当将其危险化学品事故应急预案按照国家有关规定报送县级以上人民政府应急管理部门备案，并依法向社会公布。")
        "第二款：应急预案报县级以上应急管理部门备案并向社会公布。"])
    (externalFacts := ["是否完备制度预案器材演练、是否生产经营规模较小、是否建立专兼职救援队伍、是否指定兼职救援人员、是否报县级以上应急管理部门备案并公布。"])

/-- 第九十一条：单位应急准备与小规模兼职例外及备案公布双输出全称充要条件。 -/
theorem art91_unit_emergency_prep_iff (f : UnitEmergencyPrepFacts) :
    ((art91UnitEmergencyPrepModel.expected f).1 = .established ↔
      f.planGearAndDrillsReady = .established ∧
      (f.builtFullOrPartTimeTeam = .established ∨
       (f.smallScaleOperation = .established ∧ f.designatedPartTimeRescueStaff = .established))) ∧
    ((art91UnitEmergencyPrepModel.expected f).1 = .negated ↔
      f.planGearAndDrillsReady = .negated ∨
      (f.builtFullOrPartTimeTeam = .negated ∧
       (f.smallScaleOperation = .negated ∨ f.designatedPartTimeRescueStaff = .negated))) ∧
    ((art91UnitEmergencyPrepModel.expected f).2 = .established ↔
      f.filedWithEmAndDisclosed = .established) ∧
    ((art91UnitEmergencyPrepModel.expected f).2 = .negated ↔
      f.filedWithEmAndDisclosed = .negated) := by
  simp [art91UnitEmergencyPrepModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第九十二条：化工园区专业应急救援力量建设、配备器材定期训练及园内危化品单位联合建队许可。 -/
@[legal_model] def art92ParkRescueForceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 92, "1"⟩
      "县级以上地方人民政府根据生产安全事故应急工作的实际需要，加强化工园区危险化学品专业应急救援力量建设，可以依托有条件的生产经营单位、社会组织共同建立危险化学品专业应急救援队伍，配备必要的应急救援器材、装备、设备和物资，并定期组织训练。")
    "县级以上地方政府须加强化工园区专业应急救援力量建设并配足器材定期训练；化工园区内危化品单位有权联合建立应急救援队伍。"
    "两项输出分别核验（1）园区专业救援队伍装备训练合规；（2）园内单位联合建队合法适格性。"
    (fun parkForceBuilt equippedAndTrained unitsInsidePark =>
      (parkForceBuilt.and equippedAndTrained, unitsInsidePark))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 92, "2"⟩ "化工园区内的危险化学品单位，可以联合建立应急救援队伍。")
        "第二款：化工园区内的危险化学品单位可以联合建立应急救援队伍。"])
    (externalFacts := ["是否加强化工园区专业救援力量建设、是否配齐器材并定期训练、联合建队主体是否位于化工园区内。"])

/-- 第九十二条：化工园区专业救援建设与园内联合建队双输出全称充要条件。 -/
theorem art92_park_rescue_force_iff (pf eq uip : FactStatus) :
    ((art92ParkRescueForceModel.expected pf eq uip).1 = .established ↔
      pf = .established ∧ eq = .established) ∧
    ((art92ParkRescueForceModel.expected pf eq uip).1 = .negated ↔
      pf = .negated ∨ eq = .negated) ∧
    ((art92ParkRescueForceModel.expected pf eq uip).2 = .established ↔ uip = .established) ∧
    ((art92ParkRescueForceModel.expected pf eq uip).2 = .negated ↔ uip = .negated) := by
  simp [art92ParkRescueForceModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第九十三条：发生危化品事故时主要负责人立即组织救援、向当地五部门报告、及时通知受影响单位人员，
以及道路/水路运输事故驾船押人员叠加向事故发生地交通运输主管部门报告。 -/
@[legal_model] structure AccidentReportFacts where
  accidentOccurred : FactStatus
  leaderOrganizedImmediateRescue : FactStatus
  reportedToFiveLocalDepts : FactStatus
  notifiedAffectedParties : FactStatus
  isRoadOrWaterwayTransportAccident : FactStatus
  crewReportedToLocalTransportDept : FactStatus

/-- 第九十三条：输出二元组核验（1）事故单位主要负责人立即救援、五部门报告与受影响方通知合规；
（2）道路/水路运输事故向事故发生地交通运输主管部门叠加报告合规。 -/
@[legal_model] def art93AccidentImmediateReportModel :
    LegalModel (AccidentReportFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 93, "1"⟩
      "发生危险化学品事故，事故单位主要负责人应当立即按照本单位危险化学品事故应急预案组织救援，并向当地应急管理、生态环境、公安、卫生健康、市场监督管理部门报告，及时通知可能受影响的单位和人员；道路运输、水路运输过程中发生危险化学品事故的，驾驶人员、船员或者押运人员还应当向事故发生地交通运输主管部门报告。")
    "发生危险化学品事故时，主要负责人须立即按预案救援、向当地应急/生态/公安/卫健/市场监管五部门报告并及时通知可能受影响的单位和人员；道路或水路运输事故还须由驾船押人员向事故发生地交通运输主管部门报告。"
    "精确拆分一般单位五部门报告义务与道路水路运输事故叠加交通报告义务。"
    (fun f =>
      let unitOk := f.accidentOccurred.not.or
        (f.leaderOrganizedImmediateRescue.and
          (f.reportedToFiveLocalDepts.and f.notifiedAffectedParties))
      let transOk := (f.accidentOccurred.and f.isRoadOrWaterwayTransportAccident).not.or
        f.crewReportedToLocalTransportDept
      (unitOk, transOk))
    (externalFacts := ["是否发生危化品事故、主要负责人是否立即组织救援/向五部门报告/通知受影响方、是否道路或水路运输事故、驾船押人员是否向事故地交通部门报告。"])

/-- 第九十三条：事故立即救援五部门报告与道路水路叠加交通报告双输出全称充要条件。 -/
theorem art93_accident_immediate_report_iff (f : AccidentReportFacts) :
    ((art93AccidentImmediateReportModel.expected f).1 = .established ↔
      f.accidentOccurred = .negated ∨
      (f.leaderOrganizedImmediateRescue = .established ∧
       f.reportedToFiveLocalDepts = .established ∧
       f.notifiedAffectedParties = .established)) ∧
    ((art93AccidentImmediateReportModel.expected f).1 = .negated ↔
      f.accidentOccurred = .established ∧
      (f.leaderOrganizedImmediateRescue = .negated ∨
       f.reportedToFiveLocalDepts = .negated ∨
       f.notifiedAffectedParties = .negated)) ∧
    ((art93AccidentImmediateReportModel.expected f).2 = .established ↔
      f.accidentOccurred = .negated ∨ f.isRoadOrWaterwayTransportAccident = .negated ∨
      f.crewReportedToLocalTransportDept = .established) ∧
    ((art93AccidentImmediateReportModel.expected f).2 = .negated ↔
      f.accidentOccurred = .established ∧ f.isRoadOrWaterwayTransportAccident = .established ∧
      f.crewReportedToLocalTransportDept = .negated) := by
  simp [art93AccidentImmediateReportModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第九十四条：发生直接危及人身安全紧急情况时，在确保安全前提下，现场带班人员、班组长、调度人员
有权立即下达停产撤人命令并指挥撤离。 -/
@[legal_model] def art94EmergencyEvacuationAuthorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 94, "1"⟩
      "危险化学品单位发生直接危及人身安全的紧急情况时，在确保安全的前提下，作业现场带班人员、班组长、调度人员有权立即下达停产撤人命令，指挥有关遇险人员撤离。")
    "同时具备直接危及人身安全的紧急情况、确保安全的前提以及现场带班人员/班组长/调度人员法定身份时，即享有立即下达停产撤人命令并指挥撤离的法定权力。"
    "三要件合取刻画一线应急停产撤人授权边界。"
    (fun directLifeThreat safetyPremiseEnsured isShiftLeaderSupervisorOrDispatcher =>
      directLifeThreat.and (safetyPremiseEnsured.and isShiftLeaderSupervisorOrDispatcher))
    (externalFacts := ["是否发生直接危及人身安全的紧急情况、是否具备确保安全前提、指令人是否属现场带班人员/班组长/调度人员。"])

/-- 第九十四条：一线人员立即停产撤人法定授权全称充要条件。 -/
theorem art94_emergency_evacuation_authority_iff (lt sp id : FactStatus) :
    (art94EmergencyEvacuationAuthorityModel.expected lt sp id = .established ↔
      lt = .established ∧ sp = .established ∧ id = .established) ∧
    (art94EmergencyEvacuationAuthorityModel.expected lt sp id = .negated ↔
      lt = .negated ∨ sp = .negated ∨ id = .negated) := by
  simp [art94EmergencyEvacuationAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第九十五条：事故发生后有关地方人民政府立即组织五部门救援不得拖延推诿，并落实四项法定应急处置措施。 -/
@[legal_model] structure GovtEmergencyResponseFacts where
  accidentOccurred : FactStatus
  immediateFiveDeptNoDelay : FactStatus
  rescueAndEvacuate : FactStatus
  controlHazardAndAssess : FactStatus
  containIsolateDecontaminate : FactStatus
  envMonitorAndRestore : FactStatus

/-- 第九十五条：输出二元组核验（1）地方政府立即组织五部门无拖延推诿救援；（2）第二款四项法定处置措施完备落实。 -/
@[legal_model] def art95GovtRescueAndMeasuresModel :
    LegalModel (GovtEmergencyResponseFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 95, "1"⟩
      "发生危险化学品事故，有关地方人民政府应当立即组织应急管理、生态环境、公安、卫生健康、交通运输等有关部门，按照本地区危险化学品事故应急预案组织实施救援，不得拖延、推诿。")
    "发生危险化学品事故时，有关地方人民政府须立即组织应急/生态/公安/卫健/交通等部门按预案救援且不得拖延推诿，并落实营救转移安置、控制危害源评估、封闭隔离洗消及环境监测治理生态修复四项处置措施。"
    "两项输出分别对应第一款立即组织救援与第二款四项处置措施（衔接第 118 条处分责任）。"
    (fun f =>
      let orgOk := f.accidentOccurred.not.or f.immediateFiveDeptNoDelay
      let measOk := f.accidentOccurred.not.or
        (f.rescueAndEvacuate.and
          (f.controlHazardAndAssess.and
            (f.containIsolateDecontaminate.and f.envMonitorAndRestore)))
      (orgOk, measOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 95, "2"⟩ "有关地方人民政府及其有关部门应当按照下列规定，采取必要的应急处置措施，减少事故损失，防止事故蔓延、扩大：")
        "第二款：四项应急处置措施总起。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 95, "2.1"⟩ "（一）立即组织营救和救治受害人员，转移、疏散、撤离并妥善安置受到威胁的其他人员或者采取其他保护措施；")
        "第二款第一项：营救救治与转移疏散安置。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 95, "2.2"⟩ "（二）迅速控制危害源，测定危险化学品的性质，评估事故的危害区域及危害程度；")
        "第二款第二项：控制危害源与测定评估。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 95, "2.3"⟩ "（三）针对事故对人体、动植物、土壤、水源、水体、大气造成的现实危害和可能产生的危害，迅速采取封闭、隔离、洗消等措施；")
        "第二款第三项：封闭隔离洗消。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 95, "2.4"⟩ "（四）对危险化学品事故造成的环境污染和生态破坏状况进行监测、评估，并采取相应的环境污染治理和生态修复措施。")
        "第二款第四项：环境监测评估与治理生态修复。"])
    (externalFacts := ["是否发生危化品事故、地方政府是否立即组织五部门救援无拖延推诿、四项应急处置措施是否逐项落实。"])

/-- 第九十五条：政府立即组织救援与四项处置措施双输出全称充要条件。 -/
theorem art95_govt_rescue_and_measures_iff (f : GovtEmergencyResponseFacts) :
    ((art95GovtRescueAndMeasuresModel.expected f).1 = .established ↔
      f.accidentOccurred = .negated ∨ f.immediateFiveDeptNoDelay = .established) ∧
    ((art95GovtRescueAndMeasuresModel.expected f).1 = .negated ↔
      f.accidentOccurred = .established ∧ f.immediateFiveDeptNoDelay = .negated) ∧
    ((art95GovtRescueAndMeasuresModel.expected f).2 = .established ↔
      f.accidentOccurred = .negated ∨
      (f.rescueAndEvacuate = .established ∧ f.controlHazardAndAssess = .established ∧
       f.containIsolateDecontaminate = .established ∧ f.envMonitorAndRestore = .established)) ∧
    ((art95GovtRescueAndMeasuresModel.expected f).2 = .negated ↔
      f.accidentOccurred = .established ∧
      (f.rescueAndEvacuate = .negated ∨ f.controlHazardAndAssess = .negated ∨
       f.containIsolateDecontaminate = .negated ∨ f.envMonitorAndRestore = .negated)) := by
  simp [art95GovtRescueAndMeasuresModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九十六条：有关危险化学品单位为事故应急救援提供技术指导和必要协助的法定义务。 -/
@[legal_model] def art96UnitRescueAssistanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 96, "1"⟩ "有关危险化学品单位应当为危险化学品事故应急救援提供技术指导和必要的协助。")
    "涉及事故救援的相关危险化学品单位须同时履行技术指导与必要协助两项配合义务。"
    "非相关单位不触发本条协作义务。"
    (fun isRelevantHazchemUnit providedTechGuidance providedNecessaryAssist =>
      isRelevantHazchemUnit.not.or (providedTechGuidance.and providedNecessaryAssist))
    (externalFacts := ["是否属于有关危险化学品单位、是否提供技术指导、是否提供必要协助。"])

/-- 第九十六条：有关单位技术指导与必要协助全称充要条件。 -/
theorem art96_unit_rescue_assistance_iff (rel tg asst : FactStatus) :
    (art96UnitRescueAssistanceModel.expected rel tg asst = .established ↔
      rel = .negated ∨ (tg = .established ∧ asst = .established)) ∧
    (art96UnitRescueAssistanceModel.expected rel tg asst = .negated ↔
      rel = .established ∧ (tg = .negated ∨ asst = .negated)) := by
  simp [art96UnitRescueAssistanceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第九十七条：危化品事故造成环境污染和生态破坏的，由履行统一领导职责的人民政府统一发布有关信息。 -/
@[legal_model] def art97UnifiedPollutionInfoReleaseModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 97, "1"⟩ "危险化学品事故造成环境污染和生态破坏的，由履行统一领导职责的人民政府统一发布有关信息。")
    "事故造成环境污染和生态破坏时，有关信息须由履行统一领导职责的人民政府统一发布。"
    "未造成环境污染和生态破坏时不触发本条统一发布主体限定。"
    (fun causedPollutionAndEcoDamage releasedByLeadUnifiedGovt =>
      causedPollutionAndEcoDamage.not.or releasedByLeadUnifiedGovt)
    (externalFacts := ["危化品事故是否造成环境污染和生态破坏、有关信息是否由履行统一领导职责的人民政府统一发布。"])

/-- 第九十七条：环境污染生态破坏信息统一发布主体全称充要条件。 -/
theorem art97_unified_pollution_info_release_iff (pe lead : FactStatus) :
    (art97UnifiedPollutionInfoReleaseModel.expected pe lead = .established ↔
      pe = .negated ∨ lead = .established) ∧
    (art97UnifiedPollutionInfoReleaseModel.expected pe lead = .negated ↔
      pe = .established ∧ lead = .negated) := by
  simp [art97UnifiedPollutionInfoReleaseModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

end CnLaw.Semantics.Social.HazardousChemicals.RegistrationAndEmergency
