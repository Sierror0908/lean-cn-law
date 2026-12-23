import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon

/-!
# 《中华人民共和国香港特别行政区基本法》航运、民用航空与教科文体宗教劳工社会服务（第124至149条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日通过，1997 年 7 月 1 日施行（版本键 `1997-07-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第五章第三节航运（第 124 至 127 条）、第四节民用航空（第 128 至 135 条）及
  第六章教育、科学、文化、体育、宗教、劳工和社会服务（第 136 至 149 条），共 26 条。
- **阅读导航**：
  1. 第 124 至 127 条（航运）：航运管理与海员制度、授权以“中国香港”名义船舶登记发证、
     外国军用船只须经中央人民政府特别许可与其他船舶依港法进出港口、私营航运及集装箱码头自由经营；
  2. 第 128 至 135 条（民用航空）：国际区域航空中心、民航管理与飞机登记册及外国国家航空器须中央特别许可、
     日常业务技术与飞行情报区管理、内地—香港往返航班中央磋商安排、涉经停内地国际航线协定中央签订及特区参团、
     不涉往返经停内地之定期航班经中央具体授权由特区谈签协定、特区获授权签发执照指定航司及外国航司非内地航线许可、
     成立前在港注册并以港为主要营业地航司继续经营；
  3. 第 136 至 149 条（教科文体宗教劳工社会服务）：教育政策与社会办学、院校自主与学术及学生求学自由、
     中西医药卫生、科技政策专利与标准规格、文化政策与著作权保护、宗教不干预与财产办学交往、
     专业资格评审保留与新专业承认、体育政策与民间体育团体、八大领域民间团体资助政策保留、
     社会福利政策、志愿团体自定服务方式（不抵触法律）、劳工法律政策、与内地民间/宗教团体三原则（互不隶属、互不干涉、互相尊重）、
     与国际民间/宗教团体交往及冠用“中国香港”名义。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.ShippingAviationAndSocialCulture

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.HongKongBasicLaw

/-! ## 第五章第三节 航运（第 124 至 127 条） -/

/-- 第 124 条：保持原有航运经营管理及海员制度并自行规定职能责任要件。 -/
@[legal_model] structure Art124Facts where
  previousShippingAndSeamenSystemMaintained : FactStatus
  hksarGovDefinesFunctionsAndResponsibilities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124ShippingManagementSystem : LegalModel (Art124Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 124) "1"
      "香港特别行政区保持原在香港实行的航运经营和管理体制，包括有关海员的管理制度。")
    "香港特区保持原有航运经营管理及海员管理体制，并由特区政府自行规定航运具体职能和责任。"
    "涉及船舶登记名义与外国军舰进港另受第125、126条约束。"
    (fun f => f.previousShippingAndSeamenSystemMaintained.and f.hksarGovDefinesFunctionsAndResponsibilities)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 124) "2"
        "香港特别行政区政府自行规定在航运方面的具体职能和责任。")
        "第2款明确特区政府自行规定航运具体职能和责任。"
    ])
    (externalFacts := ["是否保持原有航运与海员管理体制", "是否由特区政府自行规定具体职能责任"])

theorem art124_shipping_system_iff (f : Art124Facts) :
    art124ShippingManagementSystem.expected f = .established ↔
      f.previousShippingAndSeamenSystemMaintained = .established ∧
      f.hksarGovDefinesFunctionsAndResponsibilities = .established := by
  simp [art124ShippingManagementSystem, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 125 条：经中央人民政府授权船舶登记并以“中国香港”名义发证要件。 -/
@[legal_model] structure Art125Facts where
  authorizedByCpg : FactStatus
  registeredUnderHksarLaw : FactStatus
  certificateIssuedInNameOfHongKongChina : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art125ShippingRegister : LegalModel (Art125Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 125) "1"
      "香港特别行政区经中央人民政府授权继续进行船舶登记，并根据香港特别行政区的法律以“中国香港”的名义颁发有关证件。")
    "香港特区船舶登记须具中央人民政府授权、依香港特区法律办理并以“中国香港”名义颁发证件。"
    "三项要件缺一即不满足第125条。"
    (fun f => FactStatus.all [f.authorizedByCpg, f.registeredUnderHksarLaw,
      f.certificateIssuedInNameOfHongKongChina])
    (externalFacts := ["是否经中央人民政府授权", "是否依据香港特区法律登记", "是否以“中国香港”名义发证"])

theorem art125_shipping_register_requires_cpg_auth_and_hk_china_name (f : Art125Facts) :
    art125ShippingRegister.expected f = .established ↔
      f.authorizedByCpg = .established ∧
      f.registeredUnderHksarLaw = .established ∧
      f.certificateIssuedInNameOfHongKongChina = .established := by
  simp [art125ShippingRegister, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 126 条：外国军用船只须经中央人民政府特别许可与其他船舶依港法进出港口要件。 -/
@[legal_model] structure Art126Facts where
  isForeignWarship : FactStatus
  hasCpgSpecialPermission : FactStatus
  compliesWithHksarPortLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126PortAccessAndForeignWarships : LegalModel (Art126Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 126) "1"
      "除外国军用船只进入香港特别行政区须经中央人民政府特别许可外，其他船舶可根据香港特别行政区法律进出其港口。")
    "外国军用船只进入香港特区港口必须取得中央人民政府特别许可；非外国军用船只依香港特区法律进出港口。"
    "与第129条第2款外国国家航空器须中央特别许可形成海空对称。"
    (fun f =>
      let warshipGate := f.isForeignWarship.not.or f.hasCpgSpecialPermission
      let nonWarshipGate := f.isForeignWarship.or f.compliesWithHksarPortLaw
      warshipGate.and nonWarshipGate)
    (externalFacts := ["船只是否为外国军用船只", "是否取得中央人民政府特别许可", "是否符合香港特区进出港口法律"])

theorem art126_foreign_warship_requires_cpg_special_permission (f : Art126Facts)
    (hwar : f.isForeignWarship = .established) :
    art126PortAccessAndForeignWarships.expected f = .established ↔
      f.hasCpgSpecialPermission = .established := by
  simp [art126PortAccessAndForeignWarships, LegalModel.literal, hwar,
    fs_not_established, fs_negated_or, fs_established_or, FactStatus.and_established]

/-- 第 127 条：私营航运及相关企业与私营集装箱码头自由经营要件。 -/
@[legal_model] structure Art127Facts where
  isPrivateShippingOrContainerTerminalBusiness : FactStatus
  allowedToOperateFreely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art127PrivateShippingFreedom : LegalModel (Art127Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 127) "1"
      "香港特别行政区的私营航运及与航运有关的企业和私营集装箱码头，可继续自由经营。")
    "香港特区私营航运、航运相关企业及私营集装箱码头享有继续自由经营保障。"
    "不排除一般海事安全与港口法例监管。"
    (fun f => f.isPrivateShippingOrContainerTerminalBusiness.not.or f.allowedToOperateFreely)
    (externalFacts := ["是否属私营航运及有关企业或私营集装箱码头", "是否可继续自由经营"])

theorem art127_protects_private_shipping_and_terminals (f : Art127Facts)
    (hpriv : f.isPrivateShippingOrContainerTerminalBusiness = .established) :
    art127PrivateShippingFreedom.expected f = .established ↔ f.allowedToOperateFreely = .established := by
  simp [art127PrivateShippingFreedom, LegalModel.literal, hpriv, fs_not_established, fs_negated_or]

/-! ## 第五章第四节 民用航空（第 128 至 135 条） -/

/-- 第 128 条：保持香港国际和区域航空中心地位要件。 -/
@[legal_model] structure Art128Facts where
  providesConditionsAndMeasures : FactStatus
  maintainsIntlAndRegionalAviationCentre : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art128AviationCentreStatus : LegalModel (Art128Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 128) "1"
      "香港特别行政区政府应提供条件和采取措施，以保持香港的国际和区域航空中心的地位。")
    "香港特区政府须提供条件并采取措施以维持国际和区域航空中心地位。"
    "属航空发展基础义务，航权划分见第131至134条。"
    (fun f => f.providesConditionsAndMeasures.and f.maintainsIntlAndRegionalAviationCentre)
    (externalFacts := ["政府是否提供条件和采取措施", "是否旨在保持国际和区域航空中心地位"])

theorem art128_aviation_centre_iff (f : Art128Facts) :
    art128AviationCentreStatus.expected f = .established ↔
      f.providesConditionsAndMeasures = .established ∧
      f.maintainsIntlAndRegionalAviationCentre = .established := by
  simp [art128AviationCentreStatus, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 129 条：民航管理与按中央国籍登记标志设飞机登记册及外国国家航空器须中央特别许可要件。 -/
@[legal_model] structure Art129Facts where
  previousCivilAviationSystemMaintained : FactStatus
  aircraftRegisterFollowsCpgNationalityAndRegMarks : FactStatus
  isForeignStateAircraft : FactStatus
  hasCpgSpecialPermission : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art129AircraftRegisterAndForeignStateAircraft : LegalModel (Art129Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 129) "2"
      "外国国家航空器进入香港特别行政区须经中央人民政府特别许可。")
    "香港特区继续实行原有民航管理制度并按中央国籍登记标志规定设置飞机登记册；外国国家航空器进入香港特区必须取得中央人民政府特别许可。"
    "无中央特别许可之外国国家航空器不得进入香港特区。"
    (fun f => FactStatus.all [f.previousCivilAviationSystemMaintained,
      f.aircraftRegisterFollowsCpgNationalityAndRegMarks,
      f.isForeignStateAircraft.not.or f.hasCpgSpecialPermission])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 129) "1"
        "香港特别行政区继续实行原在香港实行的民用航空管理制度，并按中央人民政府关于飞机国籍标志和登记标志的规定，设置自己的飞机登记册。")
        "第1款规定原有民航管理体制及依中央标志规范设置飞机登记册。"
    ])
    (externalFacts := ["原有民航管理制度与登记册标志合规状态", "航空器是否为外国国家航空器及是否取得中央特别许可"])

theorem art129_foreign_state_aircraft_requires_cpg_special_permission (f : Art129Facts)
    (hfor : f.isForeignStateAircraft = .established)
    (hnoperm : f.hasCpgSpecialPermission = .negated) :
    art129AircraftRegisterAndForeignStateAircraft.expected f = .negated := by
  simp [art129AircraftRegisterAndForeignStateAircraft, LegalModel.literal, hfor, hnoperm,
    fs_not_established, fs_negated_or, FactStatus.all, fs_and_negated, fs_negated_and]

/-- 第 130 条：日常民航业务技术管理、机场管理、飞行情报区空管及国际民航组织区域规划职责要件。 -/
@[legal_model] structure Art130Facts where
  handlesRoutineBusinessAndTechManagement : FactStatus
  managesAirportAndFirAirTrafficServices : FactStatus
  dischargesIcaoRegionalPlanningDuties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art130CivilAviationRoutineManagement : LegalModel (Art130Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 130) "1"
      "香港特别行政区自行负责民用航空的日常业务和技术管理，包括机场管理，在香港特别行政区飞行情报区内提供空中交通服务，和履行国际民用航空组织的区域性航行规划程序所规定的其他职责。")
    "香港特区自行负责民航日常业务技术管理、机场管理、香港飞行情报区空中交通服务及国际民航组织区域航行规划程序职责。"
    "不涉及第131、132条由中央统筹的跨内地航权协定。"
    (fun f => FactStatus.all [f.handlesRoutineBusinessAndTechManagement,
      f.managesAirportAndFirAirTrafficServices, f.dischargesIcaoRegionalPlanningDuties])
    (externalFacts := ["是否自行负责日常业务技术管理", "是否管理机场并提供飞行情报区空管服务", "是否履行国际民航组织区域规划职责"])

theorem art130_routine_management_conjunction (f : Art130Facts) :
    art130CivilAviationRoutineManagement.expected f = .established ↔
      f.handlesRoutineBusinessAndTechManagement = .established ∧
      f.managesAirportAndFirAirTrafficServices = .established ∧
      f.dischargesIcaoRegionalPlanningDuties = .established := by
  simp [art130CivilAviationRoutineManagement, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 131 条：香港特区与中国其他地区之间往返航班中央磋商安排要件。 -/
@[legal_model] structure Art131Facts where
  arrangedByCpgAfterConsultingHksarGov : FactStatus
  airlineIsHkIncorporatedWithPrincipalPlaceInHk : FactStatus
  airlineIsOtherPrcAirline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art131MainlandHkAirServices : LegalModel (Art131Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 131) "1"
      "中央人民政府经同香港特别行政区政府磋商作出安排，为在香港特别行政区注册并以香港为主要营业地的航空公司和中华人民共和国的其他航空公司，提供香港特别行政区和中华人民共和国其他地区之间的往返航班。")
    "内地与香港之间的往返航班由中央人民政府经同香港特区政府磋商作出安排，适用对象为在港注册并以港为主要营业地的航空公司或中国其他航空公司。"
    "外国航空公司原则上不在第131条内地—香港往返航班主体范围内。"
    (fun f => f.arrangedByCpgAfterConsultingHksarGov.and
      (f.airlineIsHkIncorporatedWithPrincipalPlaceInHk.or f.airlineIsOtherPrcAirline))
    (externalFacts := ["是否由中央人民政府经同特区政府磋商作出安排", "航空公司是否在港注册并以港为主要营业地或属中国其他航空公司"])

theorem art131_requires_cpg_consultation_and_eligible_airline (f : Art131Facts)
    (harr : f.arrangedByCpgAfterConsultingHksarGov = .established) :
    art131MainlandHkAirServices.expected f = .established ↔
      f.airlineIsHkIncorporatedWithPrincipalPlaceInHk = .established ∨
      f.airlineIsOtherPrcAirline = .established := by
  simp [art131MainlandHkAirServices, LegalModel.literal, harr,
    FactStatus.established_and, fs_or_eq_established_iff]

/-- 第 132 条：涉及内地经停香港或香港经停内地的国际民航协定由中央签订及特区参团要件。 -/
@[legal_model] structure Art132Facts where
  involvesMainlandAndForeignWithHkStopOrHkAndForeignWithMainlandStop : FactStatus
  concludedByCpg : FactStatus
  considersHkSpecialConditionsAndConsultsHksarGov : FactStatus
  hksarRepsAllowedInPrcDelegation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art132CpgInternationalAirAgreements : LegalModel (Art132Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 132) "1"
      "凡涉及中华人民共和国其他地区同其他国家和地区的往返并经停香港特别行政区的航班，和涉及香港特别行政区同其他国家和地区的往返并经停中华人民共和国其他地区航班的民用航空运输协定，由中央人民政府签订。")
    "凡涉及中国其他地区与外国/地区往返经停香港、或香港与外国/地区往返经停中国其他地区的民航运输协定，须由中央人民政府签订，并须考虑香港特殊情况和经济利益、同特区政府磋商及允许特区代表作为中国政府代表团成员参加商谈。"
    "不涉及往返或经停中国内地的定期国际航班由第133条调整。"
    (fun f => f.involvesMainlandAndForeignWithHkStopOrHkAndForeignWithMainlandStop.not.or
      (FactStatus.all [f.concludedByCpg, f.considersHkSpecialConditionsAndConsultsHksarGov,
        f.hksarRepsAllowedInPrcDelegation]))
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 132) "2"
        "中央人民政府在签订本条第一款所指民用航空运输协定时，应考虑香港特别行政区的特殊情况和经济利益，并同香港特别行政区政府磋商。")
        "第2款规定考虑香港特殊情况经济利益及磋商义务。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 132) "3"
        "中央人民政府在同外国政府商谈有关本条第一款所指航班的安排时，香港特别行政区政府的代表可作为中华人民共和国政府代表团的成员参加。")
        "第3款规定特区政府代表可作为中国政府代表团成员参加商谈。"
    ])
    (externalFacts := ["航线是否涉及内地与香港交叉经停", "是否由中央人民政府签订", "是否考虑香港利益并磋商且允许特区代表参团"])

theorem art132_mainland_touching_asa_must_be_concluded_by_cpg (f : Art132Facts)
    (hin : f.involvesMainlandAndForeignWithHkStopOrHkAndForeignWithMainlandStop = .established)
    (hnocpg : f.concludedByCpg = .negated) :
    art132CpgInternationalAirAgreements.expected f = .negated := by
  simp [art132CpgInternationalAirAgreements, LegalModel.literal, hin, hnocpg,
    fs_not_established, fs_negated_or, FactStatus.all, fs_negated_and]

/-- 第 133 条第 1 款明列的三项特区政府经中央具体授权民航协定/临时协议路径。 -/
@[legal_model, legal_non_action] inductive Art133ArrangementKind where
  | renewOrAmendExisting
  | negotiateNewAgreement
  | provisionalArrangement
  deriving DecidableEq, Repr

@[legal_model] def art133ArrangementKinds : LegalModel (List Art133ArrangementKind) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 133) "1"
      "香港特别行政区政府经中央人民政府具体授权可：\n（一）续签或修改原有的民用航空运输协定和协议；\n（二）谈判签订新的民用航空运输协定，为在香港特别行政区注册并以香港为主要营业地的航空公司提供航线，以及过境和技术停降权利；\n（三）同没有签订民用航空运输协定的外国或地区谈判签订临时协议。")
    "第133条第1款区分三项条件各异的民航协定授权路径：续签/修改原有协定协议、新订协定（限为在港注册并以港为主要营业地航司提供航线及过境/技术停降权）、同尚未签订民航运输协定的外国或地区订立临时协议。"
    "三项路径条件互不替代，特别是第（三）项临时协议以对方尚未签订民航运输协定为排他前提。"
    [.renewOrAmendExisting, .negotiateNewAgreement, .provisionalArrangement]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 133) "2"
        "不涉及往返、经停中国内地而只往返、经停香港的定期航班，均由本条所指的民用航空运输协定或临时协议予以规定。")
        "第2款划定不涉往返经停中国内地的航线边界。"
    ])

@[legal_model] def art133ArrangementKindTerms : LegalModel.EnumerationMapping art133ArrangementKinds :=
  art133ArrangementKinds.mapAtoms [
    ("续签或修改原有的民用航空运输协定和协议", .renewOrAmendExisting),
    ("谈判签订新的民用航空运输协定，为在香港特别行政区注册并以香港为主要营业地的航空公司提供航线，以及过境和技术停降权利", .negotiateNewAgreement),
    ("同没有签订民用航空运输协定的外国或地区谈判签订临时协议", .provisionalArrangement)
  ]

/-- 第 133 条：不涉及往返、经停中国内地的定期航班经中央具体授权由特区政府按三项分路径谈签民航协定要件。 -/
@[legal_model] structure Art133Facts where
  arrangementKind : Art133ArrangementKind
  hasSpecificAuthorizationFromCpg : FactStatus
  operatesToFromOrThroughMainland : FactStatus
  isExistingAgreementRenewalOrAmendment : FactStatus
  forHkRegisteredPrincipalPlaceAirlineOrTransitRights : FactStatus
  counterpartyHasExistingAirAgreement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art133HksarAuthorizedAirAgreements : LegalModel (Art133Facts → FactStatus) :=
  art133ArrangementKinds.withExpected
    (fun f =>
      let pathGate := match f.arrangementKind with
        | .renewOrAmendExisting => f.isExistingAgreementRenewalOrAmendment
        | .negotiateNewAgreement => f.forHkRegisteredPrincipalPlaceAirlineOrTransitRights
        | .provisionalArrangement => f.counterpartyHasExistingAirAgreement.not
      FactStatus.all [f.hasSpecificAuthorizationFromCpg,
        f.operatesToFromOrThroughMainland.not,
        pathGate])
    "香港特区政府仅在获得中央人民政府具体授权、航线不涉及往返或经停中国内地，且满足对应路径专门要件时方可依第133条办理：第（一）项须属原有协定协议的续签或修改；第（二）项须为在港注册并以港为主要营业地航司提供航线及过境/技术停降权；第（三）项临时协议须以对方外国或地区尚未签订民航运输协定为前提。"
    "凡涉及往返或经停中国内地之定期航班不得由第133条单方涵盖，而应归入第131或第132条；若对方已签民航运输协定，不得再走第（三）项临时协议路径。"

theorem art133_mainland_route_excluded_from_hksar_asa (f : Art133Facts)
    (hmain : f.operatesToFromOrThroughMainland = .established) :
    art133HksarAuthorizedAirAgreements.expected f = .negated := by
  simp [art133HksarAuthorizedAirAgreements, LegalModel.withExpected, art133ArrangementKinds,
    LegalModel.literal, hmain, FactStatus.all, fs_not_established, fs_negated_and, fs_and_negated]

/-- 第 133 条第 1 款三路径分立定理（临时协议排除既有协定且保留合法续签）：
（1）第（三）项临时协议在具体授权且不涉内地前提下，对方无协定为 `.established`、对方已有协定为 `.negated`、未明为 `.undetermined`；
（2）第（一）项续签或修改原有协定在具体授权、不涉内地且属既有协定时仍为 `.established`。 -/
theorem art133_provisional_excludes_existing_agreement_and_preserves_renewal (f : Art133Facts)
    (hauth : f.hasSpecificAuthorizationFromCpg = .established)
    (hnomain : f.operatesToFromOrThroughMainland = .negated) :
    (f.arrangementKind = .provisionalArrangement →
      art133HksarAuthorizedAirAgreements.expected f = f.counterpartyHasExistingAirAgreement.not) ∧
    (f.arrangementKind = .renewOrAmendExisting →
      art133HksarAuthorizedAirAgreements.expected f = f.isExistingAgreementRenewalOrAmendment) ∧
    (f.arrangementKind = .negotiateNewAgreement →
      art133HksarAuthorizedAirAgreements.expected f = f.forHkRegisteredPrincipalPlaceAirlineOrTransitRights) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    simp [art133HksarAuthorizedAirAgreements, LegalModel.withExpected, art133ArrangementKinds,
      LegalModel.literal, hauth, hnomain, hk, FactStatus.not, FactStatus.all,
      FactStatus.established_and, FactStatus.and_established]
  · intro hk
    simp [art133HksarAuthorizedAirAgreements, LegalModel.withExpected, art133ArrangementKinds,
      LegalModel.literal, hauth, hnomain, hk, FactStatus.not, FactStatus.all,
      FactStatus.established_and, FactStatus.and_established]
  · intro hk
    simp [art133HksarAuthorizedAirAgreements, LegalModel.withExpected, art133ArrangementKinds,
      LegalModel.literal, hauth, hnomain, hk, FactStatus.not, FactStatus.all,
      FactStatus.established_and, FactStatus.and_established]

/-- 第 134 条：中央授权特区政府实施第 133 条协定、对港航发照指定及对外国航司非内地航线发证要件。 -/
@[legal_model] structure Art134Facts where
  cpgAuthorizedHksarGov : FactStatus
  isForeignAirlinePermit : Bool
  foreignFlightTouchesMainland : FactStatus
  localAirlineRegisteredWithPrincipalPlaceInHk : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art134AviationLicensingAndPermits : LegalModel (Art134Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 134) "1"
      "中央人民政府授权香港特别行政区政府：\n（一）同其他当局商谈并签订有关执行本法第一百三十三条所指民用航空运输协定和临时协议的各项安排；\n（二）对在香港特别行政区注册并以香港为主要营业地的航空公司签发执照；\n（三）依照本法第一百三十三条所指民用航空运输协定和临时协议指定航空公司；\n（四）对外国航空公司除往返、经停中国内地的航班以外的其他航班签发许可证。")
    "在中央人民政府授权下，香港特区政府可向在港注册并以港为主要营业地的航空公司签发执照，并可向外国航空公司签发不涉及往返或经停中国内地的航班许可证。"
    "对外国航空公司往返或经停中国内地的航班，特区政府不得依第134条第4项签发许可证。"
    (fun f =>
      if f.isForeignAirlinePermit then
        f.cpgAuthorizedHksarGov.and f.foreignFlightTouchesMainland.not
      else
        f.cpgAuthorizedHksarGov.and f.localAirlineRegisteredWithPrincipalPlaceInHk)
    (externalFacts := ["是否具备中央人民政府授权", "是否属外国航空公司许可证申请", "外国航司航班是否往返或经停中国内地", "本地航司是否在港注册并以港为主要营业地"])

theorem art134_foreign_airline_mainland_flight_excluded (f : Art134Facts)
    (hfor : f.isForeignAirlinePermit = true)
    (htouch : f.foreignFlightTouchesMainland = .established) :
    art134AviationLicensingAndPermits.expected f = .negated := by
  simp [art134AviationLicensingAndPermits, LegalModel.literal, hfor, htouch,
    fs_not_established, fs_and_negated]

/-- 第 135 条：成立前在港注册并以港为主要营业地的航空公司及民航相关行业继续经营要件。 -/
@[legal_model] structure Art135Facts where
  incorporatedWithPrincipalPlaceInHkBeforeEstablishment : FactStatus
  allowedToContinueOperating : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art135PreEstablishmentAirlinesContinuity : LegalModel (Art135Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 135) "1"
      "香港特别行政区成立前在香港注册并以香港为主要营业地的航空公司和与民用航空有关的行业，可继续经营。")
    "特区成立前在港注册并以港为主要营业地的航空公司和民航相关行业享有继续经营保障。"
    "不豁免持续遵守第129至134条民航安全与执照法律。"
    (fun f => f.incorporatedWithPrincipalPlaceInHkBeforeEstablishment.not.or f.allowedToContinueOperating)
    (externalFacts := ["是否于特区成立前在港注册并以港为主要营业地", "是否准予继续经营"])

theorem art135_grandfathered_airlines_may_continue (f : Art135Facts)
    (hpre : f.incorporatedWithPrincipalPlaceInHkBeforeEstablishment = .established) :
    art135PreEstablishmentAirlinesContinuity.expected f = .established ↔
      f.allowedToContinueOperating = .established := by
  simp [art135PreEstablishmentAirlinesContinuity, LegalModel.literal, hpre,
    fs_not_established, fs_negated_or]

/-! ## 第六章 教育、科学、文化、体育、宗教、劳工和社会服务（第 136 至 149 条） -/

/-- 第 136 条：教育政策自行制定（六项内容）与社会团体及私人依法兴办教育要件。 -/
@[legal_model] structure Art136Facts where
  formulatesEducationPolicyOnPreviousSystemBasis : FactStatus
  coversSystemLanguageFundingExamAwardsAndRecognition : FactStatus
  communityOrgsAndIndividualsMayRunSchoolsPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art136EducationPolicyAndPrivateSchools : LegalModel (Art136Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 136) "1"
      "香港特别行政区政府在原有教育制度的基础上，自行制定有关教育的发展和改进的政策，包括教育体制和管理、教学语言、经费分配、考试制度、学位制度和承认学历等政策。")
    "特区政府在原有教育制度基础上自行制定发展改进政策，同时保障社会团体和私人依法兴办各类教育事业。"
    "不替代对具体学校注册或课程标准的教育条例核查。"
    (fun f => FactStatus.all [f.formulatesEducationPolicyOnPreviousSystemBasis,
      f.coversSystemLanguageFundingExamAwardsAndRecognition,
      f.communityOrgsAndIndividualsMayRunSchoolsPerLaw])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 136) "2"
        "社会团体和私人可依法在香港特别行政区兴办各种教育事业。")
        "第2款保障社会团体和私人依法办学权。"
    ])
    (externalFacts := ["是否在原有制度基础上自行制定教育政策", "是否涵盖六项教育政策领域", "是否允许社会团体和私人依法办学"])

theorem art136_education_conjunction (f : Art136Facts) :
    art136EducationPolicyAndPrivateSchools.expected f = .established ↔
      f.formulatesEducationPolicyOnPreviousSystemBasis = .established ∧
      f.coversSystemLanguageFundingExamAwardsAndRecognition = .established ∧
      f.communityOrgsAndIndividualsMayRunSchoolsPerLaw = .established := by
  simp [art136EducationPolicyAndPrivateSchools, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 137 条：院校自主与学术自由、境外招聘及教材、宗教学校宗教课程与学生择校留学自由要件。 -/
@[legal_model] structure Art137Facts where
  institutionRetainsAutonomyAndAcademicFreedom : FactStatus
  canRecruitStaffAndSelectMaterialsOutsideHk : FactStatus
  isReligiousSchool : FactStatus
  allowedReligiousEducationAndCourses : FactStatus
  studentsFreeToChooseSchoolAndStudyOutsideHk : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art137AcademicAutonomyAndStudentFreedom : LegalModel (Art137Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 137) "1"
      "各类院校均可保留其自主性并享有学术自由，可继续从香港特别行政区以外招聘教职员和选用教材。宗教组织所办的学校可继续提供宗教教育，包括开设宗教课程。")
    "各类院校保留自主性和学术自由并可从区外招聘教职员与选用教材，宗教学校可继续提供宗教教育课程，学生享有择校及区外求学自由。"
    "非宗教学校不触发宗教课程专项检验。"
    (fun f => FactStatus.all [f.institutionRetainsAutonomyAndAcademicFreedom,
      f.canRecruitStaffAndSelectMaterialsOutsideHk,
      f.isReligiousSchool.not.or f.allowedReligiousEducationAndCourses,
      f.studentsFreeToChooseSchoolAndStudyOutsideHk])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 137) "2"
        "学生享有选择院校和在香港特别行政区以外求学的自由。")
        "第2款保障学生择校与赴区外求学自由。"
    ])
    (externalFacts := ["院校自主性与学术自由状态", "区外招聘与选教材状态", "是否属宗教学校及其宗教教育课程状态", "学生择校与区外求学自由状态"])

theorem art137_religious_school_may_offer_religious_courses (f : Art137Facts)
    (hrel : f.isReligiousSchool = .established)
    (hban : f.allowedReligiousEducationAndCourses = .negated) :
    art137AcademicAutonomyAndStudentFreedom.expected f = .negated := by
  simp [art137AcademicAutonomyAndStudentFreedom, LegalModel.literal, hrel, hban,
    fs_not_established, fs_negated_or, FactStatus.all, fs_negated_and, fs_and_negated]

/-- 第 138 条：中西医药和医疗卫生服务政策与社会团体私人依法提供服务要件。 -/
@[legal_model] structure Art138Facts where
  govFormulatesWesternAndChineseMedicinePolicy : FactStatus
  communityOrgsAndIndividualsMayProvideMedicalServicesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art138MedicalAndHealthServices : LegalModel (Art138Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 138) "1"
      "香港特别行政区政府自行制定发展中西医药和促进医疗卫生服务的政策。社会团体和私人可依法提供各种医疗卫生服务。")
    "特区政府自行制定发展中西医药和促进医疗卫生服务的政策，社会团体和私人可依法提供医疗卫生服务。"
    "执业注册与医疗安全仍须遵守香港特区相关医疗法例。"
    (fun f => f.govFormulatesWesternAndChineseMedicinePolicy.and
      f.communityOrgsAndIndividualsMayProvideMedicalServicesPerLaw)
    (externalFacts := ["政府是否自行制定中西医药与医疗卫生政策", "社会团体和私人是否可依法提供医疗卫生服务"])

theorem art138_medical_services_iff (f : Art138Facts) :
    art138MedicalAndHealthServices.expected f = .established ↔
      f.govFormulatesWesternAndChineseMedicinePolicy = .established ∧
      f.communityOrgsAndIndividualsMayProvideMedicalServicesPerLaw = .established := by
  simp [art138MedicalAndHealthServices, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 139 条：科技政策、法律保护科研成果专利发明创造及自行确定科技标准规格要件。 -/
@[legal_model] structure Art139Facts where
  govFormulatesSciTechPolicy : FactStatus
  lawProtectsResearchPatentsAndInventions : FactStatus
  govDeterminesSciTechStandardsAndSpecs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art139ScienceAndTechnology : LegalModel (Art139Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 139) "1"
      "香港特别行政区政府自行制定科学技术政策，以法律保护科学技术的研究成果、专利和发明创造。")
    "特区政府自行制定科技政策、以法律保护科研成果专利发明创造并自行确定适用于香港的各类科技标准和规格。"
    "专利实质审查与侵权救济细则由本地专利法例规定。"
    (fun f => FactStatus.all [f.govFormulatesSciTechPolicy, f.lawProtectsResearchPatentsAndInventions,
      f.govDeterminesSciTechStandardsAndSpecs])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 139) "2"
        "香港特别行政区政府自行确定适用于香港的各类科学、技术标准和规格。")
        "第2款赋予特区政府自行确定香港科技标准规格的权力。"
    ])
    (externalFacts := ["政府是否自行制定科技政策", "是否以法律保护科研成果专利发明创造", "是否自行确定科技标准和规格"])

theorem art139_scitech_conjunction (f : Art139Facts) :
    art139ScienceAndTechnology.expected f = .established ↔
      f.govFormulatesSciTechPolicy = .established ∧
      f.lawProtectsResearchPatentsAndInventions = .established ∧
      f.govDeterminesSciTechStandardsAndSpecs = .established := by
  simp [art139ScienceAndTechnology, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 140 条：文化政策与以法律保护文学艺术创作成果和合法权益要件。 -/
@[legal_model] structure Art140Facts where
  govFormulatesCulturePolicy : FactStatus
  lawProtectsAuthorsLiteraryArtisticRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art140CultureAndCopyrightProtection : LegalModel (Art140Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 140) "1"
      "香港特别行政区政府自行制定文化政策，以法律保护作者在文学艺术创作中所获得的成果和合法权益。")
    "特区政府自行制定文化政策并以法律保护文学艺术创作者的成果和合法权益。"
    "具体著作权保护期限与合理使用由香港版权条例规定。"
    (fun f => f.govFormulatesCulturePolicy.and f.lawProtectsAuthorsLiteraryArtisticRights)
    (externalFacts := ["政府是否自行制定文化政策", "是否以法律保护文学艺术创作者成果与合法权益"])

theorem art140_culture_protection_iff (f : Art140Facts) :
    art140CultureAndCopyrightProtection.expected f = .established ↔
      f.govFormulatesCulturePolicy = .established ∧
      f.lawProtectsAuthorsLiteraryArtisticRights = .established := by
  simp [art140CultureAndCopyrightProtection, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 141 条：不限制宗教自由、不干预宗教组织内部事务、不限制合法宗教活动及宗教组织财产办学对外关系要件。 -/
@[legal_model] structure Art141Facts where
  govRestrictsReligiousFreedomOrInternalAffairs : FactStatus
  religiousActivityContravenesHksarLaw : FactStatus
  govRestrictsReligiousActivity : FactStatus
  propertySubventionsSchoolsAndExternalRelationsProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art141ReligiousOrganizationsAutonomy : LegalModel (Art141Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 141) "1"
      "香港特别行政区政府不限制宗教信仰自由，不干预宗教组织的内部事务，不限制与香港特别行政区法律没有抵触的宗教活动。")
    "特区政府不得限制宗教信仰自由、不得干预宗教组织内部事务、不得限制不抵触香港法律的宗教活动，并须保障宗教组织财产、受资助、原有办学福利医院服务及与他地宗教交往权利。"
    "与香港特区法律相抵触的宗教活动不享有第141条第1款免受限制保护。"
    (fun f =>
      let lawfulActivityProtected :=
        (f.religiousActivityContravenesHksarLaw.not.and f.govRestrictsReligiousActivity).not
      FactStatus.all [f.govRestrictsReligiousFreedomOrInternalAffairs.not,
        lawfulActivityProtected, f.propertySubventionsSchoolsAndExternalRelationsProtected])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 141) "2"
        "宗教组织依法享有财产的取得、使用、处置、继承以及接受资助的权利。财产方面的原有权益仍予保持和保护。")
        "第2款保护宗教组织财产权利、接受资助及原有财产权益。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 141) "3"
        "宗教组织可按原有办法继续兴办宗教院校、其他学校、医院和福利机构以及提供其他社会服务。")
        "第3款保障宗教组织按原有办法继续兴办院校医院福利和社会服务。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 141) "4"
        "香港特别行政区的宗教组织和教徒可与其他地方的宗教组织和教徒保持和发展关系。")
        "第4款保障宗教组织和教徒与其他地方宗教组织教徒保持发展关系。"
    ])
    (externalFacts := ["政府是否限制宗教自由或干预内部事务", "宗教活动是否抵触香港法律及是否遭限制", "宗教组织财产办学与对外关系是否获保护"])

theorem art141_lawful_religious_activity_cannot_be_restricted (f : Art141Facts)
    (hlawful : f.religiousActivityContravenesHksarLaw = .negated)
    (hrest : f.govRestrictsReligiousActivity = .established) :
    art141ReligiousOrganizationsAutonomy.expected f = .negated := by
  simp [art141ReligiousOrganizationsAutonomy, LegalModel.literal, hlawful, hrest,
    fs_not_negated, FactStatus.established_and, fs_not_established, FactStatus.all,
    fs_negated_and, fs_and_negated]

/-- 第 142 条：专业执业资格评审、成立前资格保留、既有专业团体自主颁授及新专业咨询承认要件。 -/
@[legal_model] structure Art142Facts where
  assessmentMethodsBasedOnPreviousSystem : FactStatus
  preEstablishmentQualificationRetainedPerCode : FactStatus
  preEstablishmentBodiesRecognizedToAssessAndConfer : FactStatus
  recognizesNewProfessionOrBody : FactStatus
  newRecognitionConsultedRelevantPartiesAndSocialNeed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art142ProfessionsAndQualifications : LegalModel (Art142Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 142) "1"
      "香港特别行政区政府在保留原有的专业制度的基础上，自行制定有关评审各种专业的执业资格的办法。")
    "特区政府在保留原有专业制度基础上制定评审办法，保留成立前已取得之专业执业资格，继续承认既有专业团体及其自主审核颁授权，并在咨询有关方面后依社会需要承认新专业及专业团体。"
    "承认新专业或新团体须经咨询有关方面并基于社会发展需要。"
    (fun f => FactStatus.all [f.assessmentMethodsBasedOnPreviousSystem,
      f.preEstablishmentQualificationRetainedPerCode,
      f.preEstablishmentBodiesRecognizedToAssessAndConfer,
      f.recognizesNewProfessionOrBody.not.or f.newRecognitionConsultedRelevantPartiesAndSocialNeed])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 142) "2"
        "在香港特别行政区成立前已取得专业和执业资格者，可依据有关规定和专业守则保留原有的资格。")
        "第2款保障成立前已取得的专业和执业资格。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 142) "3"
        "香港特别行政区政府继续承认在特别行政区成立前已承认的专业和专业团体，所承认的专业团体可自行审核和颁授专业资格。")
        "第3款保障既有专业团体承认地位及自主颁授权。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 142) "4"
        "香港特别行政区政府可根据社会发展需要并咨询有关方面的意见，承认新的专业和专业团体。")
        "第4款规定承认新专业团体的社会需要与咨询程序。"
    ])
    (externalFacts := ["评审办法是否基于原有制度", "原有资格与专业团体自主颁授权是否保留", "承认新专业时是否咨询有关方面并具社会需要"])

theorem art142_new_profession_recognition_requires_consultation (f : Art142Facts)
    (hnew : f.recognizesNewProfessionOrBody = .established)
    (hnocons : f.newRecognitionConsultedRelevantPartiesAndSocialNeed = .negated) :
    art142ProfessionsAndQualifications.expected f = .negated := by
  simp [art142ProfessionsAndQualifications, LegalModel.literal, hnew, hnocons,
    fs_not_established, fs_negated_or, FactStatus.all, fs_and_negated, fs_negated_and]

/-- 第 143 条：体育政策与民间体育团体依法继续存在发展要件。 -/
@[legal_model] structure Art143Facts where
  govFormulatesSportsPolicy : FactStatus
  ngoSportsBodiesMayExistAndDevelopPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art143SportsPolicy : LegalModel (Art143Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 143) "1"
      "香港特别行政区政府自行制定体育政策。民间体育团体可依法继续存在和发展。")
    "特区政府自行制定体育政策，民间体育团体可依法继续存在和发展。"
    "国际体育赛事“中国香港”名义另见第149、151条。"
    (fun f => f.govFormulatesSportsPolicy.and f.ngoSportsBodiesMayExistAndDevelopPerLaw)
    (externalFacts := ["政府是否自行制定体育政策", "民间体育团体是否可依法继续存在发展"])

theorem art143_sports_policy_iff (f : Art143Facts) :
    art143SportsPolicy.expected f = .established ↔
      f.govFormulatesSportsPolicy = .established ∧
      f.ngoSportsBodiesMayExistAndDevelopPerLaw = .established := by
  simp [art143SportsPolicy, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 144 条：八大领域民间团体资助政策保持与原资助机构人员续聘要件。 -/
@[legal_model] structure Art144Facts where
  previousNgoSubventionPolicyMaintained : FactStatus
  previousStaffInSubventedBodiesMayRemainEmployedPerPreviousSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art144NgoSubventionContinuity : LegalModel (Art144Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 144) "1"
      "香港特别行政区政府保持原在香港实行的对教育、医疗卫生、文化、艺术、康乐、体育、社会福利、社会工作等方面的民间团体机构的资助政策。原在香港各资助机构任职的人员均可根据原有制度继续受聘。")
    "香港特区政府保持原有对八大领域民间团体机构的资助政策，并保障原在各资助机构任职人员可依原有制度继续受聘。"
    "不冻结资助拨款具体年度数额，仅保障资助政策与原有续聘制度延续。"
    (fun f => f.previousNgoSubventionPolicyMaintained.and
      f.previousStaffInSubventedBodiesMayRemainEmployedPerPreviousSystem)
    (externalFacts := ["八大领域民间团体资助政策是否保持", "原在资助机构任职人员是否可依原有制度续聘"])

theorem art144_subvention_and_staff_continuity_iff (f : Art144Facts) :
    art144NgoSubventionContinuity.expected f = .established ↔
      f.previousNgoSubventionPolicyMaintained = .established ∧
      f.previousStaffInSubventedBodiesMayRemainEmployedPerPreviousSystem = .established := by
  simp [art144NgoSubventionContinuity, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 145 条：在原有社会福利制度基础上按经济条件和社会需要制定发展改进政策要件。 -/
@[legal_model] structure Art145Facts where
  basedOnPreviousSocialWelfareSystem : FactStatus
  considersEconomicConditionsAndSocialNeeds : FactStatus
  formulatedAutonomouslyByHksarGov : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art145SocialWelfarePolicy : LegalModel (Art145Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 145) "1"
      "香港特别行政区政府在原有社会福利制度的基础上，根据经济条件和社会需要，自行制定其发展、改进的政策。")
    "特区政府在原有社会福利制度基础上，结合经济条件和社会需要自行制定发展和改进政策。"
    "体现社会福利制度的渐进调整与财政承受力平衡。"
    (fun f => FactStatus.all [f.basedOnPreviousSocialWelfareSystem,
      f.considersEconomicConditionsAndSocialNeeds, f.formulatedAutonomouslyByHksarGov])
    (externalFacts := ["是否以原有社会福利制度为基础", "是否考虑经济条件与社会需要", "是否由特区政府自行制定"])

theorem art145_social_welfare_policy_conjunction (f : Art145Facts) :
    art145SocialWelfarePolicy.expected f = .established ↔
      f.basedOnPreviousSocialWelfareSystem = .established ∧
      f.considersEconomicConditionsAndSocialNeeds = .established ∧
      f.formulatedAutonomouslyByHksarGov = .established := by
  simp [art145SocialWelfarePolicy, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 146 条：社会服务志愿团体在不抵触法律情况下自定服务方式要件。 -/
@[legal_model] structure Art146Facts where
  isVoluntarySocialServiceOrganization : FactStatus
  serviceFormContravenesLaw : FactStatus
  freeToDecideOwnServiceForm : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art146VoluntaryOrganizationServiceAutonomy : LegalModel (Art146Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 146) "1"
      "香港特别行政区从事社会服务的志愿团体在不抵触法律的情况下可自行决定其服务方式。")
    "志愿团体提供的社会服务只要不抵触香港法律，均可自行决定其服务方式。"
    "抵触法律的服务方式不受第146条自主权保护。"
    (fun f => (f.isVoluntarySocialServiceOrganization.and f.serviceFormContravenesLaw.not).not.or
      f.freeToDecideOwnServiceForm)
    (externalFacts := ["是否为从事社会服务的志愿团体", "其服务方式是否抵触法律", "是否享有自行决定服务方式的自主权"])

theorem art146_lawful_voluntary_service_form_is_autonomous (f : Art146Facts)
    (hvol : f.isVoluntarySocialServiceOrganization = .established)
    (hlaw : f.serviceFormContravenesLaw = .negated) :
    art146VoluntaryOrganizationServiceAutonomy.expected f = .established ↔
      f.freeToDecideOwnServiceForm = .established := by
  simp [art146VoluntaryOrganizationServiceAutonomy, LegalModel.literal, hvol, hlaw,
    fs_not_negated, FactStatus.and, fs_not_established, fs_negated_or]

/-- 第 147 条：香港特别行政区自行制定劳工法律和政策要件。 -/
@[legal_model] structure Art147Facts where
  hksarFormulatesLabourLawsOnOwn : FactStatus
  hksarFormulatesLabourPoliciesOnOwn : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art147LabourLawsAndPolicies : LegalModel (Art147Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 147) "1" "香港特别行政区自行制定有关劳工的法律和政策。")
    "香港特区自行制定有关劳工的法律和政策。"
    "仍须符合第36条劳工福利退休保障及第39条国际劳工公约适用于香港的有关规定。"
    (fun f => f.hksarFormulatesLabourLawsOnOwn.and f.hksarFormulatesLabourPoliciesOnOwn)
    (externalFacts := ["是否由香港特区自行制定劳工法律", "是否由香港特区自行制定劳工政策"])

theorem art147_labour_autonomy_iff (f : Art147Facts) :
    art147LabourLawsAndPolicies.expected f = .established ↔
      f.hksarFormulatesLabourLawsOnOwn = .established ∧
      f.hksarFormulatesLabourPoliciesOnOwn = .established := by
  simp [art147LabourLawsAndPolicies, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 148 条：香港民间团体和宗教组织同内地相应团体组织的三项关系原则（互不隶属、互不干涉、互相尊重）。 -/
@[legal_model] structure Art148Facts where
  nonSubordination : FactStatus
  nonInterference : FactStatus
  mutualRespect : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art148MainlandCounterpartThreePrinciples : LegalModel (Art148Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 148) "1"
      "香港特别行政区的教育、科学、技术、文化、艺术、体育、专业、医疗卫生、劳工、社会福利、社会工作等方面的民间团体和宗教组织同内地相应的团体和组织的关系，应以互不隶属、互不干涉和互相尊重的原则为基础。")
    "香港十一个领域的民间团体及宗教组织与内地相应团体组织的关系，必须同时以互不隶属、互不干涉、互相尊重三项原则为基础。"
    "三项原则缺一即不符合第148条。"
    (fun f => FactStatus.all [f.nonSubordination, f.nonInterference, f.mutualRespect])
    (externalFacts := ["是否坚持互不隶属原则", "是否坚持互不干涉原则", "是否坚持互相尊重原则"])

theorem art148_requires_all_three_principles (f : Art148Facts) :
    art148MainlandCounterpartThreePrinciples.expected f = .established ↔
      f.nonSubordination = .established ∧
      f.nonInterference = .established ∧
      f.mutualRespect = .established := by
  simp [art148MainlandCounterpartThreePrinciples, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 149 条：香港民间团体和宗教组织对外交往及冠用“中国香港”名义要件。 -/
@[legal_model] structure Art149Facts where
  isHkNgoOrReligiousOrgInCoveredFields : FactStatus
  maintainsForeignOrIntlRelations : FactStatus
  usesHongKongChinaNameWhenRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art149InternationalNgoRelations : LegalModel (Art149Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 149) "1"
      "香港特别行政区的教育、科学、技术、文化、艺术、体育、专业、医疗卫生、劳工、社会福利、社会工作等方面的民间团体和宗教组织可同世界各国、各地区及国际的有关团体和组织保持和发展关系，各该团体和组织可根据需要冠用“中国香港”的名义，参与有关活动。")
    "香港相关民间团体和宗教组织可同世界各国各地区及国际有关团体保持发展关系，并根据需要冠用“中国香港”名义参与活动。"
    "政治性组织与外国政治性组织建立联系另受第23条禁止性立法义务规制，不在第149条保护范围内。"
    (fun f => FactStatus.all [f.isHkNgoOrReligiousOrgInCoveredFields,
      f.maintainsForeignOrIntlRelations, f.usesHongKongChinaNameWhenRequired])
    (externalFacts := ["是否属十一领域民间团体或宗教组织", "是否与境外或国际团体保持发展关系", "需要冠名时是否采用“中国香港”名义"])

theorem art149_intl_ngo_relations_conjunction (f : Art149Facts) :
    art149InternationalNgoRelations.expected f = .established ↔
      f.isHkNgoOrReligiousOrgInCoveredFields = .established ∧
      f.maintainsForeignOrIntlRelations = .established ∧
      f.usesHongKongChinaNameWhenRequired = .established := by
  simp [art149InternationalNgoRelations, LegalModel.literal, FactStatus.all_eq_established_iff]

/-! ## 全输出字段三态普遍刻画定理（第 124 至 149 条） -/

theorem art124_to_art149_full_tristate_spec
    (f124 : Art124Facts) (f125 : Art125Facts) (f126 : Art126Facts) (f127 : Art127Facts)
    (f128 : Art128Facts) (f129 : Art129Facts) (f130 : Art130Facts) (f131 : Art131Facts)
    (f132 : Art132Facts) (f133 : Art133Facts) (f134 : Art134Facts) (f135 : Art135Facts)
    (f136 : Art136Facts) (f137 : Art137Facts) (f138 : Art138Facts) (f139 : Art139Facts)
    (f140 : Art140Facts) (f141 : Art141Facts) (f142 : Art142Facts) (f143 : Art143Facts)
    (f144 : Art144Facts) (f145 : Art145Facts) (f146 : Art146Facts) (f147 : Art147Facts)
    (f148 : Art148Facts) (f149 : Art149Facts) :
    (art124ShippingManagementSystem.expected f124 = .negated ↔
      f124.previousShippingAndSeamenSystemMaintained = .negated ∨
      f124.hksarGovDefinesFunctionsAndResponsibilities = .negated) ∧
    (art125ShippingRegister.expected f125 = .negated ↔
      f125.authorizedByCpg = .negated ∨ f125.registeredUnderHksarLaw = .negated ∨
      f125.certificateIssuedInNameOfHongKongChina = .negated) ∧
    (art126PortAccessAndForeignWarships.expected f126 = .established ↔
      (f126.isForeignWarship = .negated ∨ f126.hasCpgSpecialPermission = .established) ∧
      (f126.isForeignWarship = .established ∨ f126.compliesWithHksarPortLaw = .established)) ∧
    (art126PortAccessAndForeignWarships.expected f126 = .negated ↔
      (f126.isForeignWarship = .established ∧ f126.hasCpgSpecialPermission = .negated) ∨
      (f126.isForeignWarship = .negated ∧ f126.compliesWithHksarPortLaw = .negated)) ∧
    (art127PrivateShippingFreedom.expected f127 = .established ↔
      f127.isPrivateShippingOrContainerTerminalBusiness = .negated ∨ f127.allowedToOperateFreely = .established) ∧
    (art127PrivateShippingFreedom.expected f127 = .negated ↔
      f127.isPrivateShippingOrContainerTerminalBusiness = .established ∧ f127.allowedToOperateFreely = .negated) ∧
    (art128AviationCentreStatus.expected f128 = .negated ↔
      f128.providesConditionsAndMeasures = .negated ∨ f128.maintainsIntlAndRegionalAviationCentre = .negated) ∧
    (art129AircraftRegisterAndForeignStateAircraft.expected f129 = .established ↔
      f129.previousCivilAviationSystemMaintained = .established ∧
      f129.aircraftRegisterFollowsCpgNationalityAndRegMarks = .established ∧
      (f129.isForeignStateAircraft = .negated ∨ f129.hasCpgSpecialPermission = .established)) ∧
    (art129AircraftRegisterAndForeignStateAircraft.expected f129 = .negated ↔
      f129.previousCivilAviationSystemMaintained = .negated ∨
      f129.aircraftRegisterFollowsCpgNationalityAndRegMarks = .negated ∨
      (f129.isForeignStateAircraft = .established ∧ f129.hasCpgSpecialPermission = .negated)) ∧
    (art130CivilAviationRoutineManagement.expected f130 = .negated ↔
      f130.handlesRoutineBusinessAndTechManagement = .negated ∨
      f130.managesAirportAndFirAirTrafficServices = .negated ∨
      f130.dischargesIcaoRegionalPlanningDuties = .negated) ∧
    (art131MainlandHkAirServices.expected f131 = .established ↔
      f131.arrangedByCpgAfterConsultingHksarGov = .established ∧
      (f131.airlineIsHkIncorporatedWithPrincipalPlaceInHk = .established ∨
       f131.airlineIsOtherPrcAirline = .established)) ∧
    (art131MainlandHkAirServices.expected f131 = .negated ↔
      f131.arrangedByCpgAfterConsultingHksarGov = .negated ∨
      (f131.airlineIsHkIncorporatedWithPrincipalPlaceInHk = .negated ∧
       f131.airlineIsOtherPrcAirline = .negated)) ∧
    (art132CpgInternationalAirAgreements.expected f132 = .established ↔
      f132.involvesMainlandAndForeignWithHkStopOrHkAndForeignWithMainlandStop = .negated ∨
        (f132.concludedByCpg = .established ∧
         f132.considersHkSpecialConditionsAndConsultsHksarGov = .established ∧
         f132.hksarRepsAllowedInPrcDelegation = .established)) ∧
    (art132CpgInternationalAirAgreements.expected f132 = .negated ↔
      f132.involvesMainlandAndForeignWithHkStopOrHkAndForeignWithMainlandStop = .established ∧
        (f132.concludedByCpg = .negated ∨
         f132.considersHkSpecialConditionsAndConsultsHksarGov = .negated ∨
         f132.hksarRepsAllowedInPrcDelegation = .negated)) ∧
    (art133HksarAuthorizedAirAgreements.expected f133 =
      FactStatus.all [f133.hasSpecificAuthorizationFromCpg,
        f133.operatesToFromOrThroughMainland.not,
        match f133.arrangementKind with
        | .renewOrAmendExisting => f133.isExistingAgreementRenewalOrAmendment
        | .negotiateNewAgreement => f133.forHkRegisteredPrincipalPlaceAirlineOrTransitRights
        | .provisionalArrangement => f133.counterpartyHasExistingAirAgreement.not]) ∧
    (art134AviationLicensingAndPermits.expected f134 =
      if f134.isForeignAirlinePermit then
        f134.cpgAuthorizedHksarGov.and f134.foreignFlightTouchesMainland.not
      else
        f134.cpgAuthorizedHksarGov.and f134.localAirlineRegisteredWithPrincipalPlaceInHk) ∧
    (art135PreEstablishmentAirlinesContinuity.expected f135 = .established ↔
      f135.incorporatedWithPrincipalPlaceInHkBeforeEstablishment = .negated ∨
      f135.allowedToContinueOperating = .established) ∧
    (art135PreEstablishmentAirlinesContinuity.expected f135 = .negated ↔
      f135.incorporatedWithPrincipalPlaceInHkBeforeEstablishment = .established ∧
      f135.allowedToContinueOperating = .negated) ∧
    (art136EducationPolicyAndPrivateSchools.expected f136 = .negated ↔
      f136.formulatesEducationPolicyOnPreviousSystemBasis = .negated ∨
      f136.coversSystemLanguageFundingExamAwardsAndRecognition = .negated ∨
      f136.communityOrgsAndIndividualsMayRunSchoolsPerLaw = .negated) ∧
    (art137AcademicAutonomyAndStudentFreedom.expected f137 = .established ↔
      f137.institutionRetainsAutonomyAndAcademicFreedom = .established ∧
      f137.canRecruitStaffAndSelectMaterialsOutsideHk = .established ∧
      (f137.isReligiousSchool = .negated ∨ f137.allowedReligiousEducationAndCourses = .established) ∧
      f137.studentsFreeToChooseSchoolAndStudyOutsideHk = .established) ∧
    (art137AcademicAutonomyAndStudentFreedom.expected f137 = .negated ↔
      f137.institutionRetainsAutonomyAndAcademicFreedom = .negated ∨
      f137.canRecruitStaffAndSelectMaterialsOutsideHk = .negated ∨
      (f137.isReligiousSchool = .established ∧ f137.allowedReligiousEducationAndCourses = .negated) ∨
      f137.studentsFreeToChooseSchoolAndStudyOutsideHk = .negated) ∧
    (art138MedicalAndHealthServices.expected f138 = .negated ↔
      f138.govFormulatesWesternAndChineseMedicinePolicy = .negated ∨
      f138.communityOrgsAndIndividualsMayProvideMedicalServicesPerLaw = .negated) ∧
    (art139ScienceAndTechnology.expected f139 = .negated ↔
      f139.govFormulatesSciTechPolicy = .negated ∨
      f139.lawProtectsResearchPatentsAndInventions = .negated ∨
      f139.govDeterminesSciTechStandardsAndSpecs = .negated) ∧
    (art140CultureAndCopyrightProtection.expected f140 = .negated ↔
      f140.govFormulatesCulturePolicy = .negated ∨
      f140.lawProtectsAuthorsLiteraryArtisticRights = .negated) ∧
    (art141ReligiousOrganizationsAutonomy.expected f141 = .established ↔
      f141.govRestrictsReligiousFreedomOrInternalAffairs = .negated ∧
      (f141.religiousActivityContravenesHksarLaw = .established ∨ f141.govRestrictsReligiousActivity = .negated) ∧
      f141.propertySubventionsSchoolsAndExternalRelationsProtected = .established) ∧
    (art141ReligiousOrganizationsAutonomy.expected f141 = .negated ↔
      f141.govRestrictsReligiousFreedomOrInternalAffairs = .established ∨
      (f141.religiousActivityContravenesHksarLaw = .negated ∧ f141.govRestrictsReligiousActivity = .established) ∨
      f141.propertySubventionsSchoolsAndExternalRelationsProtected = .negated) ∧
    (art142ProfessionsAndQualifications.expected f142 = .established ↔
      f142.assessmentMethodsBasedOnPreviousSystem = .established ∧
      f142.preEstablishmentQualificationRetainedPerCode = .established ∧
      f142.preEstablishmentBodiesRecognizedToAssessAndConfer = .established ∧
      (f142.recognizesNewProfessionOrBody = .negated ∨
        f142.newRecognitionConsultedRelevantPartiesAndSocialNeed = .established)) ∧
    (art142ProfessionsAndQualifications.expected f142 = .negated ↔
      f142.assessmentMethodsBasedOnPreviousSystem = .negated ∨
      f142.preEstablishmentQualificationRetainedPerCode = .negated ∨
      f142.preEstablishmentBodiesRecognizedToAssessAndConfer = .negated ∨
      (f142.recognizesNewProfessionOrBody = .established ∧
        f142.newRecognitionConsultedRelevantPartiesAndSocialNeed = .negated)) ∧
    (art143SportsPolicy.expected f143 = .negated ↔
      f143.govFormulatesSportsPolicy = .negated ∨ f143.ngoSportsBodiesMayExistAndDevelopPerLaw = .negated) ∧
    (art144NgoSubventionContinuity.expected f144 = .negated ↔
      f144.previousNgoSubventionPolicyMaintained = .negated ∨
      f144.previousStaffInSubventedBodiesMayRemainEmployedPerPreviousSystem = .negated) ∧
    (art145SocialWelfarePolicy.expected f145 = .negated ↔
      f145.basedOnPreviousSocialWelfareSystem = .negated ∨
      f145.considersEconomicConditionsAndSocialNeeds = .negated ∨
      f145.formulatedAutonomouslyByHksarGov = .negated) ∧
    (art146VoluntaryOrganizationServiceAutonomy.expected f146 = .established ↔
      (f146.isVoluntarySocialServiceOrganization = .negated ∨ f146.serviceFormContravenesLaw = .established) ∨
      f146.freeToDecideOwnServiceForm = .established) ∧
    (art146VoluntaryOrganizationServiceAutonomy.expected f146 = .negated ↔
      (f146.isVoluntarySocialServiceOrganization = .established ∧ f146.serviceFormContravenesLaw = .negated) ∧
      f146.freeToDecideOwnServiceForm = .negated) ∧
    (art147LabourLawsAndPolicies.expected f147 = .negated ↔
      f147.hksarFormulatesLabourLawsOnOwn = .negated ∨ f147.hksarFormulatesLabourPoliciesOnOwn = .negated) ∧
    (art148MainlandCounterpartThreePrinciples.expected f148 = .negated ↔
      f148.nonSubordination = .negated ∨ f148.nonInterference = .negated ∨ f148.mutualRespect = .negated) ∧
    (art149InternationalNgoRelations.expected f149 = .negated ↔
      f149.isHkNgoOrReligiousOrgInCoveredFields = .negated ∨
      f149.maintainsForeignOrIntlRelations = .negated ∨
      f149.usesHongKongChinaNameWhenRequired = .negated) := by
  simp [art124ShippingManagementSystem, art125ShippingRegister, art126PortAccessAndForeignWarships,
    art127PrivateShippingFreedom, art128AviationCentreStatus,
    art129AircraftRegisterAndForeignStateAircraft, art130CivilAviationRoutineManagement,
    art131MainlandHkAirServices, art132CpgInternationalAirAgreements, art133HksarAuthorizedAirAgreements,
    art134AviationLicensingAndPermits, art135PreEstablishmentAirlinesContinuity,
    art136EducationPolicyAndPrivateSchools, art137AcademicAutonomyAndStudentFreedom,
    art138MedicalAndHealthServices, art139ScienceAndTechnology, art140CultureAndCopyrightProtection,
    art141ReligiousOrganizationsAutonomy, art142ProfessionsAndQualifications, art143SportsPolicy,
    art144NgoSubventionContinuity, art145SocialWelfarePolicy,
    art146VoluntaryOrganizationServiceAutonomy, art147LabourLawsAndPolicies,
    art148MainlandCounterpartThreePrinciples, art149InternationalNgoRelations,
    LegalModel.literal, LegalModel.withExpected, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.ShippingAviationAndSocialCulture
