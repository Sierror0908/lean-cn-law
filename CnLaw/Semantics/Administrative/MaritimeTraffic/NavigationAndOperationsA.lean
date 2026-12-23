import CnLaw.Semantics.Administrative.MaritimeTraffic.Common

/-!
# 《中华人民共和国海上交通安全法》第四章（航行、停泊、作业）上篇（第33至45条）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第33至45条全部13条实质规则：法定证书标示与最低安全配员、开航前检查与禁止强令冒险、核定航区与富余水深、
AIS/VDR开启与禁止擅自拆封（含法定例外）、航行日志记录、船长独立决定权与权威、涉嫌违法犯罪限制与两名以上在船人员签字、
传染病应急隔离、船长缺位代理与下港前接任、值班与禁入影响值班物品、重点水域瞭望安全航速与桥梁通航尺度禁入、
禁航区/报告区/安全作业区及港外锚地禁令、超限载运拖带与大型海上设施拖航检验证书。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.NavigationAndOperationsA

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

/-! ## 第33条：证书旗帜标示、最低安全配员与海上设施专业人员配备 -/

/-- 第33条：船舶持证标示、最低安全配员与海上设施持证配员要件。 -/
@[legal_model] structure Art33Facts where
  holdsValidNationalityAndStatutoryCerts : FactStatus
  carriesPublishedNauticalPublications : FactStatus
  fliesFlagAndMarksNameIdPortLoadline : FactStatus
  meetsMinimumSafeManningWithValidCrewCerts : FactStatus
  facilityHoldsStatutoryCerts : FactStatus
  facilityEquippedWithSpecializedSafetyStaff : FactStatus
  deriving DecidableEq, Repr

/-- 第33条三输出：`(船舶证书资料旗帜标志合规, 船舶最低安全配员合规, 海上设施停泊作业持证配员合规)`。 -/
@[legal_model] structure Art33Outcome where
  vesselDocsAndMarkingsCompliant : FactStatus
  vesselSafeManningCompliant : FactStatus
  facilityCertAndStaffCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33CertsMarkingsAndManning : LegalModel (Art33Facts → Art33Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 33) "1"
      "船舶航行、停泊、作业，应当持有有效的船舶国籍证书及其他法定证书、文书，配备依照有关规定出版的航海图书资料，悬挂相关国家、地区或者组织的旗帜，标明船名、船舶识别号、船籍港、载重线标志。")
    "第33条三款分别规定船舶持证配图书悬旗标示、船舶满足最低安全配员并配备持合格有效证书船员，以及海上设施持法定证书文书并配备掌握避碰/信号/通信/消防/救生等技能人员。"
    "违反本条相关要求之法律责任见第95条与第96条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 33) "2"
        "船舶应当满足最低安全配员要求，配备持有合格有效证书的船员。") "第33条第2款船舶最低安全配员。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 33) "3"
        "海上设施停泊、作业，应当持有法定证书、文书，并按规定配备掌握避碰、信号、通信、消防、救生等专业技能的人员。")
        "第33条第3款海上设施停泊作业持证与专业人员配备。"
    ])
    (fun f =>
      ⟨fsAnd3 f.holdsValidNationalityAndStatutoryCerts f.carriesPublishedNauticalPublications
         f.fliesFlagAndMarksNameIdPortLoadline,
       f.meetsMinimumSafeManningWithValidCrewCerts,
       f.facilityHoldsStatutoryCerts.and f.facilityEquippedWithSpecializedSafetyStaff⟩)
    (externalFacts := ["船舶证书/图书/旗帜标志、最低安全配员及海上设施证书与专业人员配备事实"])

theorem art33_certs_manning_full_spec (f : Art33Facts) :
    ((art33CertsMarkingsAndManning.expected f).vesselDocsAndMarkingsCompliant = .established ↔
      f.holdsValidNationalityAndStatutoryCerts = .established ∧
      f.carriesPublishedNauticalPublications = .established ∧
      f.fliesFlagAndMarksNameIdPortLoadline = .established) ∧
    ((art33CertsMarkingsAndManning.expected f).vesselDocsAndMarkingsCompliant = .negated ↔
      f.holdsValidNationalityAndStatutoryCerts = .negated ∨
      f.carriesPublishedNauticalPublications = .negated ∨
      f.fliesFlagAndMarksNameIdPortLoadline = .negated) ∧
    ((art33CertsMarkingsAndManning.expected f).vesselSafeManningCompliant = .established ↔
      f.meetsMinimumSafeManningWithValidCrewCerts = .established) ∧
    ((art33CertsMarkingsAndManning.expected f).vesselSafeManningCompliant = .negated ↔
      f.meetsMinimumSafeManningWithValidCrewCerts = .negated) ∧
    ((art33CertsMarkingsAndManning.expected f).facilityCertAndStaffCompliant = .established ↔
      f.facilityHoldsStatutoryCerts = .established ∧
      f.facilityEquippedWithSpecializedSafetyStaff = .established) ∧
    ((art33CertsMarkingsAndManning.expected f).facilityCertAndStaffCompliant = .negated ↔
      f.facilityHoldsStatutoryCerts = .negated ∨
      f.facilityEquippedWithSpecializedSafetyStaff = .negated) := by
  simp [art33CertsMarkingsAndManning, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第34条：开航前四项安全确认与禁止指使强令冒险操作 -/

/-- 第34条：船长开航前检查确认与所有人/经营人/管理人不得强令冒险要件。 -/
@[legal_model] structure Art34Facts where
  crewCompetentConfirmed : FactStatus
  vesselSeaworthyConfirmed : FactStatus
  cargoProperlyStowedConfirmed : FactStatus
  weatherNoticesAndEmergencyChecked : FactStatus
  ownerOperatorOrdersRiskyViolation : FactStatus
  deriving DecidableEq, Repr

/-- 第34条双输出：`(满足安全开航条件, 违反禁止指使强令冒险操作作业禁令)`。 -/
@[legal_model] structure Art34Outcome where
  safeSailingConditionsMet : FactStatus
  coercedRiskyOperationBreached : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34PreSailingAndNoCoercion : LegalModel (Art34Facts → Art34Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 34) "1"
      "船长应当在船舶开航前检查并在开航时确认船员适任、船舶适航、货物适载，并了解气象和海况信息以及海事管理机构发布的航行通告、航行警告及其他警示信息，落实相应的应急措施，不得冒险开航。")
    "第34条要求船长开航前检查并开航时确认船员适任、船舶适航、货物适载并核查气象海况警示与应急措施，同时禁止船舶所有人、经营人或管理人指使强令船员违章冒险操作作业。"
    "冒险开航或违章冒险操作作业之法律责任见第103条第3项。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 34) "2"
      "船舶所有人、经营人或者管理人不得指使、强令船员违章冒险操作、作业。")
      "第34条第2款禁止指使强令船员违章冒险操作作业。"])
    (fun f =>
      ⟨fsAnd4 f.crewCompetentConfirmed f.vesselSeaworthyConfirmed
         f.cargoProperlyStowedConfirmed f.weatherNoticesAndEmergencyChecked,
       f.ownerOperatorOrdersRiskyViolation⟩)
    (externalFacts := ["船员适任、船舶适航、货物适载、气象警示与应急落实情况及是否存在指使强令"])

theorem art34_presailing_full_spec (f : Art34Facts) :
    ((art34PreSailingAndNoCoercion.expected f).safeSailingConditionsMet = .established ↔
      f.crewCompetentConfirmed = .established ∧ f.vesselSeaworthyConfirmed = .established ∧
      f.cargoProperlyStowedConfirmed = .established ∧ f.weatherNoticesAndEmergencyChecked = .established) ∧
    ((art34PreSailingAndNoCoercion.expected f).safeSailingConditionsMet = .negated ↔
      f.crewCompetentConfirmed = .negated ∨ f.vesselSeaworthyConfirmed = .negated ∨
      f.cargoProperlyStowedConfirmed = .negated ∨ f.weatherNoticesAndEmergencyChecked = .negated) ∧
    ((art34PreSailingAndNoCoercion.expected f).coercedRiskyOperationBreached = .established ↔
      f.ownerOperatorOrdersRiskyViolation = .established) ∧
    ((art34PreSailingAndNoCoercion.expected f).coercedRiskyOperationBreached = .negated ↔
      f.ownerOperatorOrdersRiskyViolation = .negated) := by
  simp [art34PreSailingAndNoCoercion, LegalModel.literal, fsAnd4_est, fsAnd4_neg]

/-! ## 第35条：检验证书载明航区与信号标志及富余水深 -/

/-- 第35条：船舶核定航区合规与航行规则、信号标志、富余水深要件。 -/
@[legal_model] structure Art35Facts where
  withinCertifiedNavigationArea : FactStatus
  obeysNavigationRules : FactStatus
  displaysRequiredSignalsAndMarks : FactStatus
  maintainsSufficientUnderKeelClearance : FactStatus
  deriving DecidableEq, Repr

/-- 第35条双输出：`(核定航区合规, 规则信号标志与足够富余水深合规)`。 -/
@[legal_model] structure Art35Outcome where
  navigationAreaCompliant : FactStatus
  signalsMarksAndUkcCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35AreaSignalsAndClearance : LegalModel (Art35Facts → Art35Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 35) "1"
      "船舶应当在其船舶检验证书载明的航区内航行、停泊、作业。")
    "第35条要求船舶在检验证书载明航区内航行停泊作业，并遵守航行规则、显示信号悬挂标志及保持足够富余水深。"
    "违反第1、2款之行政责任分别对应第103条第3项和第2项。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 35) "2"
      "船舶航行、停泊、作业时，应当遵守相关航行规则，按照有关规定显示信号、悬挂标志，保持足够的富余水深。")
      "第35条第2款信号标志与足够富余水深义务。"])
    (fun f =>
      ⟨f.withinCertifiedNavigationArea,
       fsAnd3 f.obeysNavigationRules f.displaysRequiredSignalsAndMarks f.maintainsSufficientUnderKeelClearance⟩)
    (externalFacts := ["实际航区与检验证书核定航区对比、航行规则信号标志及富余水深核查"])

theorem art35_area_signals_full_spec (f : Art35Facts) :
    ((art35AreaSignalsAndClearance.expected f).navigationAreaCompliant = .established ↔
      f.withinCertifiedNavigationArea = .established) ∧
    ((art35AreaSignalsAndClearance.expected f).navigationAreaCompliant = .negated ↔
      f.withinCertifiedNavigationArea = .negated) ∧
    ((art35AreaSignalsAndClearance.expected f).signalsMarksAndUkcCompliant = .established ↔
      f.obeysNavigationRules = .established ∧
      f.displaysRequiredSignalsAndMarks = .established ∧
      f.maintainsSufficientUnderKeelClearance = .established) ∧
    ((art35AreaSignalsAndClearance.expected f).signalsMarksAndUkcCompliant = .negated ↔
      f.obeysNavigationRules = .negated ∨
      f.displaysRequiredSignalsAndMarks = .negated ∨
      f.maintainsSufficientUnderKeelClearance = .negated) := by
  simp [art35AreaSignalsAndClearance, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第36条：AIS/VDR等装置持续开启显示记录与禁止擅自拆封读取（含法定例外） -/

/-- 第36条：航行中安全保安防污装置持续开启与VDR拆封读取但书要件。 -/
@[legal_model] structure Art36Facts where
  isUnderway : FactStatus
  safetySecurityPollutionDevicesOn : FactStatus
  continuouslyDisplaysAndRecords : FactStatus
  unsealsDisassemblesResetsOrReadsVdr : FactStatus
  otherwiseAuthorizedByLawOrAdminReg : FactStatus
  deriving DecidableEq, Repr

/-- 第36条双输出：`(航行中装置开启持续显示记录合规, 构成禁止擅自拆封拆解重置读取VDR违法)`。 -/
@[legal_model] structure Art36Outcome where
  underwayDevicesCompliant : FactStatus
  unauthorizedVdrTamperingOrRead : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36NavDevicesAndVdrProtection : LegalModel (Art36Facts → Art36Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 36) "1"
      "船舶在航行中应当按照有关规定开启船舶的自动识别、航行数据记录、远程识别和跟踪、通信等与航行安全、保安、防治污染相关的装置，并持续进行显示和记录。")
    "第36条第1款要求航行中按规定开启AIS、VDR、LRIT、通信等装置并持续显示记录；第2款禁止拆封、拆解、初始化、再设置VDR或读取其信息，但法律、行政法规另有规定除外（如第84条海事事故调查）。"
    "与第84条海事管理机构事故调查权之跨条对齐定理见 `SearchRescueAndAccident.art36_art84_vdr_authority_alignment`。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 36) "2"
      "任何单位、个人不得拆封、拆解、初始化、再设置航行数据记录装置或者读取其记录的信息，但法律、行政法规另有规定的除外。")
      "第36条第2款禁止擅自拆封拆解重置读取VDR及法律行政法规另有规定之但书。"])
    (fun f =>
      ⟨f.isUnderway.not.or (f.safetySecurityPollutionDevicesOn.and f.continuouslyDisplaysAndRecords),
       f.unsealsDisassemblesResetsOrReadsVdr.and f.otherwiseAuthorizedByLawOrAdminReg.not⟩)
    (externalFacts := ["船舶是否处于航行中、安全/防污装置开启与持续记录事实、是否拆封读取VDR及法定授权依据"])

theorem art36_devices_vdr_full_spec (f : Art36Facts) :
    ((art36NavDevicesAndVdrProtection.expected f).underwayDevicesCompliant = .established ↔
      f.isUnderway = .negated ∨
      (f.safetySecurityPollutionDevicesOn = .established ∧ f.continuouslyDisplaysAndRecords = .established)) ∧
    ((art36NavDevicesAndVdrProtection.expected f).underwayDevicesCompliant = .negated ↔
      f.isUnderway = .established ∧
      (f.safetySecurityPollutionDevicesOn = .negated ∨ f.continuouslyDisplaysAndRecords = .negated)) ∧
    ((art36NavDevicesAndVdrProtection.expected f).unauthorizedVdrTamperingOrRead = .established ↔
      f.unsealsDisassemblesResetsOrReadsVdr = .established ∧
      f.otherwiseAuthorizedByLawOrAdminReg = .negated) ∧
    ((art36NavDevicesAndVdrProtection.expected f).unauthorizedVdrTamperingOrRead = .negated ↔
      f.unsealsDisassemblesResetsOrReadsVdr = .negated ∨
      f.otherwiseAuthorizedByLawOrAdminReg = .established) := by
  simp [art36NavDevicesAndVdrProtection, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第37条：航海日志、轮机日志与无线电记录簿配备、记录及保管 -/

/-- 第37条：航行记录簿配备、全面真实及时记录与妥善保管要件。 -/
@[legal_model] structure Art37Facts where
  equippedRequiredLogbooks : FactStatus
  recordedComprehensivelyTruthfullyTimely : FactStatus
  properlyPreservedLogbooks : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37NavigationLogbooks : LegalModel (Art37Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 37) "1"
      "船舶应当配备航海日志、轮机日志、无线电记录簿等航行记录，按照有关规定全面、真实、及时记录涉及海上交通安全的船舶操作以及船舶航行、停泊、作业中的重要事件，并妥善保管相关记录簿。")
    "航行日志管理须同时满足配备法定记录簿、全面真实及时记录及妥善保管三项要件。"
    "缺任一项即构成航行记录义务瑕疵。"
    (fun f => fsAnd3 f.equippedRequiredLogbooks f.recordedComprehensivelyTruthfullyTimely
      f.properlyPreservedLogbooks)
    (externalFacts := ["航海/轮机/无线电记录簿配备、记录真实完整及时性及保管事实"])

theorem art37_logbooks_full_spec (f : Art37Facts) :
    (art37NavigationLogbooks.expected f = .established ↔
      f.equippedRequiredLogbooks = .established ∧
      f.recordedComprehensivelyTruthfullyTimely = .established ∧
      f.properlyPreservedLogbooks = .established) ∧
    (art37NavigationLogbooks.expected f = .negated ↔
      f.equippedRequiredLogbooks = .negated ∨
      f.recordedComprehensivelyTruthfullyTimely = .negated ∨
      f.properlyPreservedLogbooks = .negated) := by
  simp [art37NavigationLogbooks, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第38条：船长管理指挥权、三项独立决定权与在船人员服从义务 -/

/-- 第38条：船长独立决定权范围及职权命令约束力要件。 -/
@[legal_model] structure Art38Facts where
  concernsLifeSafetyAtSea : FactStatus
  concernsVesselSecurity : FactStatus
  concernsPollutionPrevention : FactStatus
  orderWithinMasterAuthority : FactStatus
  isOnboardPerson : FactStatus
  deriving DecidableEq, Repr

/-- 第38条双输出：`(船长有权独立作出决定, 在船人员须执行船长命令)`。 -/
@[legal_model] structure Art38Outcome where
  masterIndependentDecisionAuthority : FactStatus
  onboardObedienceDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38MasterAuthorityAndObedience : LegalModel (Art38Facts → Art38Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 38) "1"
      "船长负责管理和指挥船舶。在保障海上生命安全、船舶保安和防治船舶污染方面，船长有权独立作出决定。")
    "第38条确认船长在海上生命安全、船舶保安、防治船舶污染三方面拥有独立决定权，且船员、乘客及其他在船人员应当执行船长职权范围内发布的命令。"
    "引航期间船长指挥管理责任不因引航而解除（第31条第3款）。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 38) "2"
      "船长应当采取必要的措施，保护船舶、在船人员、船舶航行文件、货物以及其他财产的安全。船长在其职权范围内发布的命令，船员、乘客及其他在船人员应当执行。")
      "第38条第2款船长保护义务与在船人员执行职权命令义务。"])
    (fun f =>
      ⟨fsOr3 f.concernsLifeSafetyAtSea f.concernsVesselSecurity f.concernsPollutionPrevention,
       f.orderWithinMasterAuthority.and f.isOnboardPerson⟩)
    (externalFacts := ["决策事项归属、命令是否处于船长职权范围及相对人是否在船"])

theorem art38_master_authority_full_spec (f : Art38Facts) :
    ((art38MasterAuthorityAndObedience.expected f).masterIndependentDecisionAuthority = .established ↔
      f.concernsLifeSafetyAtSea = .established ∨
      f.concernsVesselSecurity = .established ∨
      f.concernsPollutionPrevention = .established) ∧
    ((art38MasterAuthorityAndObedience.expected f).masterIndependentDecisionAuthority = .negated ↔
      f.concernsLifeSafetyAtSea = .negated ∧
      f.concernsVesselSecurity = .negated ∧
      f.concernsPollutionPrevention = .negated) ∧
    ((art38MasterAuthorityAndObedience.expected f).onboardObedienceDuty = .established ↔
      f.orderWithinMasterAuthority = .established ∧ f.isOnboardPerson = .established) ∧
    ((art38MasterAuthorityAndObedience.expected f).onboardObedienceDuty = .negated ↔
      f.orderWithinMasterAuthority = .negated ∨ f.isOnboardPerson = .negated) := by
  simp [art38MasterAuthorityAndObedience, LegalModel.literal, fsOr3_est, fsOr3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第39条：在船涉嫌违法犯罪限制措施、案情报告书两名以上见证签字与抵港移送 -/

/-- 第39条：船长在船禁闭限制权力、报告书签字人数门槛（≥2）及中国籍船舶抵港移送要件。 -/
@[legal_model] structure Art39Facts where
  forVesselAndOnboardSafety : FactStatus
  suspectedOnboardIllegalOrCriminalAct : FactStatus
  caseReportPreparedAndSignedByMaster : FactStatus
  onboardWitnessSignatoryCount : Option Nat
  isChineseFlagVessel : FactStatus
  arrivedAtPrcPort : FactStatus
  deriving DecidableEq, Repr

/-- 第39条三输出：`(有权采取禁闭或限制措施并防毁证, 案情报告书制作与签字程序合规, 须及时移送我国有关主管部门)`。 -/
@[legal_model] structure Art39Outcome where
  restraintMeasureAuthorized : FactStatus
  caseReportProcedureCompliant : FactStatus
  prcPortHandoverRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39OnboardRestraintAndHandover : LegalModel (Art39Facts → Art39Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 39) "1"
      "为了保障船舶和在船人员的安全，船长有权在职责范围内对涉嫌在船上进行违法犯罪活动的人员采取禁闭或者其他必要的限制措施，并防止其隐匿、毁灭、伪造证据。")
    "船长为保障船舶和在船人员安全对涉嫌在船违法犯罪人员有权采取禁闭或其他必要限制措施，但须制作案情报告书并由船长和两名以上在船人员签字；中国籍船舶抵达我国港口后须及时移送有关主管部门。"
    "在船见证签字人数以 `Option Nat` 精确校验 `≥ 2`（含2名），缺计数时保持 `.undetermined`。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 39) "2"
      "船长采取前款措施，应当制作案情报告书，由其和两名以上在船人员签字。中国籍船舶抵达我国港口后，应当及时将相关人员移送有关主管部门。")
      "第39条第2款案情报告书、两名以上在船人员签字及中国籍船舶抵港移送义务。"])
    (fun f =>
      let auth := f.forVesselAndOnboardSafety.and f.suspectedOnboardIllegalOrCriminalAct
      let reportOk := f.caseReportPreparedAndSignedByMaster.and (optGeStatus f.onboardWitnessSignatoryCount 2)
      let handover := fsAnd3 auth f.isChineseFlagVessel f.arrivedAtPrcPort
      ⟨auth, reportOk, handover⟩)
    (externalFacts := ["安全目的、涉嫌在船违法犯罪事实、报告书船长签字、见证人数及中国籍船抵港事实"])

theorem art39_onboard_restraint_full_spec (f : Art39Facts) :
    ((art39OnboardRestraintAndHandover.expected f).restraintMeasureAuthorized = .established ↔
      f.forVesselAndOnboardSafety = .established ∧ f.suspectedOnboardIllegalOrCriminalAct = .established) ∧
    ((art39OnboardRestraintAndHandover.expected f).restraintMeasureAuthorized = .negated ↔
      f.forVesselAndOnboardSafety = .negated ∨ f.suspectedOnboardIllegalOrCriminalAct = .negated) ∧
    ((art39OnboardRestraintAndHandover.expected f).caseReportProcedureCompliant = .established ↔
      f.caseReportPreparedAndSignedByMaster = .established ∧
      ∃ n, f.onboardWitnessSignatoryCount = some n ∧ 2 ≤ n) ∧
    ((art39OnboardRestraintAndHandover.expected f).caseReportProcedureCompliant = .negated ↔
      f.caseReportPreparedAndSignedByMaster = .negated ∨
      ∃ n, f.onboardWitnessSignatoryCount = some n ∧ n < 2) ∧
    ((art39OnboardRestraintAndHandover.expected f).prcPortHandoverRequired = .established ↔
      f.forVesselAndOnboardSafety = .established ∧ f.suspectedOnboardIllegalOrCriminalAct = .established ∧
      f.isChineseFlagVessel = .established ∧ f.arrivedAtPrcPort = .established) ∧
    ((art39OnboardRestraintAndHandover.expected f).prcPortHandoverRequired = .negated ↔
      f.forVesselAndOnboardSafety = .negated ∨ f.suspectedOnboardIllegalOrCriminalAct = .negated ∨
      f.isChineseFlagVessel = .negated ∨ f.arrivedAtPrcPort = .negated) := by
  simp [art39OnboardRestraintAndHandover, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optGeStatus_est, optGeStatus_neg,
    and_assoc, or_assoc]

/-- 第39条第2款两名以上在船人员签字门槛精确边界见证（1人否决、2人成立、缺值未定）。 -/
theorem art39_witness_count_boundary_witnesses :
    let mk (w : Option Nat) : Art39Facts :=
      ⟨.established, .established, .established, w, .established, .established⟩
    (art39OnboardRestraintAndHandover.expected (mk (some 1))).caseReportProcedureCompliant = .negated ∧
    (art39OnboardRestraintAndHandover.expected (mk (some 2))).caseReportProcedureCompliant = .established ∧
    (art39OnboardRestraintAndHandover.expected (mk none)).caseReportProcedureCompliant = .undetermined := by
  decide

/-! ## 第40条：在船人员严重传染病应急预案、隔离与及时报告 -/

/-- 第40条：发现患有或疑似患有严重威胁他人健康传染病的应急处置要件。 -/
@[legal_model] structure Art40Facts where
  confirmedSeriousInfectiousDisease : FactStatus
  suspectedSeriousInfectiousDisease : FactStatus
  activatedEmergencyPlan : FactStatus
  tookNecessaryIsolation : FactStatus
  timelyReportedToAuthorities : FactStatus
  deriving DecidableEq, Repr

/-- 第40条双输出：`(触发船长应急隔离报告义务, 三项处置义务全面履行)`。 -/
@[legal_model] structure Art40Outcome where
  emergencyIsolationDutyTriggered : FactStatus
  responseFullyComplied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40InfectiousDiseaseResponse : LegalModel (Art40Facts → Art40Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 40) "1"
      "发现在船人员患有或者疑似患有严重威胁他人健康的传染病的，船长应当立即启动相应的应急预案，在职责范围内对相关人员采取必要的隔离措施，并及时报告有关主管部门。")
    "确诊或疑似严重威胁他人健康的传染病均触发船长立即启动预案、采取必要隔离并及时报告三项义务。"
    "隔离措施须限于船长职责范围与必要限度。"
    (fun f =>
      let trig := f.confirmedSeriousInfectiousDisease.or f.suspectedSeriousInfectiousDisease
      ⟨trig, fsAnd4 trig f.activatedEmergencyPlan f.tookNecessaryIsolation f.timelyReportedToAuthorities⟩)
    (externalFacts := ["在船人员确诊或疑似严重传染病事实及应急预案启动、隔离与报告落实事实"])

theorem art40_infectious_disease_full_spec (f : Art40Facts) :
    ((art40InfectiousDiseaseResponse.expected f).emergencyIsolationDutyTriggered = .established ↔
      f.confirmedSeriousInfectiousDisease = .established ∨
      f.suspectedSeriousInfectiousDisease = .established) ∧
    ((art40InfectiousDiseaseResponse.expected f).emergencyIsolationDutyTriggered = .negated ↔
      f.confirmedSeriousInfectiousDisease = .negated ∧
      f.suspectedSeriousInfectiousDisease = .negated) ∧
    ((art40InfectiousDiseaseResponse.expected f).responseFullyComplied = .established ↔
      (f.confirmedSeriousInfectiousDisease = .established ∨
       f.suspectedSeriousInfectiousDisease = .established) ∧
      f.activatedEmergencyPlan = .established ∧
      f.tookNecessaryIsolation = .established ∧
      f.timelyReportedToAuthorities = .established) ∧
    ((art40InfectiousDiseaseResponse.expected f).responseFullyComplied = .negated ↔
      (f.confirmedSeriousInfectiousDisease = .negated ∧
       f.suspectedSeriousInfectiousDisease = .negated) ∨
      f.activatedEmergencyPlan = .negated ∨
      f.tookNecessaryIsolation = .negated ∨
      f.timelyReportedToAuthorities = .negated) := by
  simp [art40InfectiousDiseaseResponse, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff]

/-! ## 第41条：航行中船长死亡或不能履职之最高职务驾驶员代理与下港开航前接任 -/

/-- 第41条：航行中船长缺位临时代理与下港开航前新船长指派要件。 -/
@[legal_model] structure Art41Facts where
  underway : FactStatus
  masterDiedOrIncapacitated : FactStatus
  highestRankingDeckOfficerActing : FactStatus
  newMasterAppointedBeforeNextPortSailing : FactStatus
  deriving DecidableEq, Repr

/-- 第41条双输出：`(触发最高职务驾驶员代理与下港换任义务, 代理与下港开航前新船长接任双重合规)`。 -/
@[legal_model] structure Art41Outcome where
  successionTriggered : FactStatus
  successionFullyCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41MasterSuccession : LegalModel (Art41Facts → Art41Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 41) "1"
      "船长在航行中死亡或者因故不能履行职责的，应当由驾驶员中职务最高的人代理船长职务；船舶在下一个港口开航前，其所有人、经营人或者管理人应当指派新船长接任。")
    "船长航行中死亡或因故不能履职时，须由驾驶员中职务最高者代理船长职务，且船舶在下一港口开航前须由所有人、经营人或管理人指派新船长接任。"
    "不得跳过下一港口开航前指派新船长的强制时限。"
    (fun f =>
      let trig := f.underway.and f.masterDiedOrIncapacitated
      ⟨trig, fsAnd3 trig f.highestRankingDeckOfficerActing f.newMasterAppointedBeforeNextPortSailing⟩)
    (externalFacts := ["船舶航行状态、船长死亡或不能履职事实、最高职务驾驶员代理及下一港口开航前指派新船长事实"])

theorem art41_master_succession_full_spec (f : Art41Facts) :
    ((art41MasterSuccession.expected f).successionTriggered = .established ↔
      f.underway = .established ∧ f.masterDiedOrIncapacitated = .established) ∧
    ((art41MasterSuccession.expected f).successionTriggered = .negated ↔
      f.underway = .negated ∨ f.masterDiedOrIncapacitated = .negated) ∧
    ((art41MasterSuccession.expected f).successionFullyCompliant = .established ↔
      f.underway = .established ∧ f.masterDiedOrIncapacitated = .established ∧
      f.highestRankingDeckOfficerActing = .established ∧
      f.newMasterAppointedBeforeNextPortSailing = .established) ∧
    ((art41MasterSuccession.expected f).successionFullyCompliant = .negated ↔
      f.underway = .negated ∨ f.masterDiedOrIncapacitated = .negated ∨
      f.highestRankingDeckOfficerActing = .negated ∨
      f.newMasterAppointedBeforeNextPortSailing = .negated) := by
  simp [art41MasterSuccession, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第42条：船员安全值班、不得擅离职守及值班前与值班期间禁入影响值班物品 -/

/-- 第42条：船员安全值班与值班前/值班期间禁入影响安全值班物品要件。 -/
@[legal_model] structure Art42Facts where
  followsWatchRulesProceduresAndOrders : FactStatus
  maintainsSafeWatchWithoutAbandoningPost : FactStatus
  ingestedImpairingSubstanceBeforeWatch : FactStatus
  ingestedImpairingSubstanceDuringWatch : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42CrewWatchkeeping : LegalModel (Art42Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 42) "1"
      "船员应当按照有关航行、值班的规章制度和操作规程以及船长的指令操纵、管理船舶，保持安全值班，不得擅离职守。船员履行在船值班职责前和值班期间，不得摄入可能影响安全值班的食品、药品或者其他物品。")
    "船员值班合规须同时遵守值班规程与船长指令、保持安全值班不擅离职守，且值班前与值班期间均未摄入可能影响安全值班的食品、药品或其他物品。"
    "违反安全值班规则或违规摄入物品之法律责任见第99条。"
    (fun f => fsAnd4 f.followsWatchRulesProceduresAndOrders f.maintainsSafeWatchWithoutAbandoningPost
      f.ingestedImpairingSubstanceBeforeWatch.not f.ingestedImpairingSubstanceDuringWatch.not)
    (externalFacts := ["船员值班遵规守岗事实以及值班前、值班期间酒精/药物等摄入检测事实"])

theorem art42_crew_watchkeeping_full_spec (f : Art42Facts) :
    (art42CrewWatchkeeping.expected f = .established ↔
      f.followsWatchRulesProceduresAndOrders = .established ∧
      f.maintainsSafeWatchWithoutAbandoningPost = .established ∧
      f.ingestedImpairingSubstanceBeforeWatch = .negated ∧
      f.ingestedImpairingSubstanceDuringWatch = .negated) ∧
    (art42CrewWatchkeeping.expected f = .negated ↔
      f.followsWatchRulesProceduresAndOrders = .negated ∨
      f.maintainsSafeWatchWithoutAbandoningPost = .negated ∨
      f.ingestedImpairingSubstanceBeforeWatch = .established ∨
      f.ingestedImpairingSubstanceDuringWatch = .established) := by
  simp [art42CrewWatchkeeping, LegalModel.literal, fsAnd4_est, fsAnd4_neg,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第43条：重点水域加强瞭望与安全航速、穿越航道禁抢越船艏及超桥通航尺度禁入 -/

/-- 第43条：重点水域航行规则、重要渔业水域划定程序、穿越航道与桥梁通航尺度要件。 -/
@[legal_model] structure Art43Facts where
  inSpecialWatchWaterway : FactStatus
  strengthenedLookoutSafeSpeedAndSpecialRules : FactStatus
  impedesChannelTrafficOrCutsAcrossBow : FactStatus
  exceedsBridgeNavigableDimensions : FactStatus
  entersBridgeWaterway : FactStatus
  deriving DecidableEq, Repr

/-- 第43条三输出：`(重点水域瞭望航速特殊规则合规, 构成妨碍航道或抢越船艏违法, 构成超桥梁通航尺度进入桥区水域违法)`。 -/
@[legal_model] structure Art43Outcome where
  specialAreaNavigationCompliant : FactStatus
  channelCrossingOrBowCutBreached : FactStatus
  bridgeDimensionViolation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43SpecialWatersAndBridgeClearance : LegalModel (Art43Facts → Art43Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 43) "1"
      "船舶进出港口、锚地或者通过桥区水域、海峡、狭水道、重要渔业水域、通航船舶密集的区域、船舶定线区、交通管制区，应当加强瞭望、保持安全航速，并遵守前述区域的特殊航行规则。")
    "第43条并行规定重点水域加强瞭望/安全航速/遵守特殊规则、禁止穿越航道妨碍他船或抢越他船船艏，以及严禁超过桥梁通航尺度的船舶进入桥区水域。"
    "违反第1、3款之行政处罚见第103条第1项与第6项；重要渔业水域由国务院渔业渔政主管部门征求国务院交通运输主管部门意见后划定并公布（第2款）。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 43) "2"
        "前款所称重要渔业水域由国务院渔业渔政主管部门征求国务院交通运输主管部门意见后划定并公布。")
        "第43条第2款重要渔业水域划定主体与征求意见程序。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 43) "3"
        "船舶穿越航道不得妨碍航道内船舶的正常航行，不得抢越他船船艏。超过桥梁通航尺度的船舶禁止进入桥区水域。")
        "第43条第3款穿越航道禁令与超过桥梁通航尺度禁入桥区水域。"
    ])
    (fun f =>
      ⟨f.inSpecialWatchWaterway.not.or f.strengthenedLookoutSafeSpeedAndSpecialRules,
       f.impedesChannelTrafficOrCutsAcrossBow,
       f.exceedsBridgeNavigableDimensions.and f.entersBridgeWaterway⟩)
    (externalFacts := ["是否处于九类重点水域、瞭望航速与特殊规则遵守事实、穿越航道行为及船舶尺度与桥梁通航尺度比对"])

theorem art43_special_waters_bridge_full_spec (f : Art43Facts) :
    ((art43SpecialWatersAndBridgeClearance.expected f).specialAreaNavigationCompliant = .established ↔
      f.inSpecialWatchWaterway = .negated ∨ f.strengthenedLookoutSafeSpeedAndSpecialRules = .established) ∧
    ((art43SpecialWatersAndBridgeClearance.expected f).specialAreaNavigationCompliant = .negated ↔
      f.inSpecialWatchWaterway = .established ∧ f.strengthenedLookoutSafeSpeedAndSpecialRules = .negated) ∧
    ((art43SpecialWatersAndBridgeClearance.expected f).channelCrossingOrBowCutBreached = .established ↔
      f.impedesChannelTrafficOrCutsAcrossBow = .established) ∧
    ((art43SpecialWatersAndBridgeClearance.expected f).channelCrossingOrBowCutBreached = .negated ↔
      f.impedesChannelTrafficOrCutsAcrossBow = .negated) ∧
    ((art43SpecialWatersAndBridgeClearance.expected f).bridgeDimensionViolation = .established ↔
      f.exceedsBridgeNavigableDimensions = .established ∧ f.entersBridgeWaterway = .established) ∧
    ((art43SpecialWatersAndBridgeClearance.expected f).bridgeDimensionViolation = .negated ↔
      f.exceedsBridgeNavigableDimensions = .negated ∨ f.entersBridgeWaterway = .negated) := by
  simp [art43SpecialWatersAndBridgeClearance, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第44条：禁航区禁入、船舶报告区动态报告与安全作业区/港外锚地禁止养殖捕捞 -/

/-- 第44条：禁航区、船舶报告区及安全作业区/港外锚地禁止活动要件。 -/
@[legal_model] structure Art44Facts where
  violatesRulesEnteringOrCrossingNoNavZone : FactStatus
  entersOrExitsShipReportingArea : FactStatus
  reportedPositionAndMovementToMsa : FactStatus
  inSafetyOperationZoneOrOffshoreAnchorage : FactStatus
  engagesInAquacultureFishingOrInterferingActivity : FactStatus
  deriving DecidableEq, Repr

/-- 第44条三输出：`(违规进入或穿越禁航区, 进出船舶报告区报告合规, 安全作业区或港外锚地禁行活动违法)`。 -/
@[legal_model] structure Art44Outcome where
  noNavZoneBreached : FactStatus
  reportingAreaCompliant : FactStatus
  prohibitedZoneActivityBreached : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44FunctionalZoneCompliance : LegalModel (Art44Facts → Art44Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 44) "1"
      "船舶不得违反规定进入或者穿越禁航区。")
    "第44条三款依次规定禁止违规进入穿越禁航区、进出船舶报告区向海事管理机构报告船位动态、禁止在安全作业区和港外锚地从事养殖种植捕捞及其他影响交通安全作业活动。"
    "违反第1款见第103条第7项，违反第3款见第100条第4项。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 44) "2"
        "船舶进出船舶报告区，应当向海事管理机构报告船位和动态信息。") "第44条第2款船舶报告区报告义务。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 44) "3"
        "在安全作业区、港外锚地范围内，禁止从事养殖、种植、捕捞以及其他影响海上交通安全的作业或者活动。")
        "第44条第3款安全作业区与港外锚地禁止养殖种植捕捞等活动。"
    ])
    (fun f =>
      ⟨f.violatesRulesEnteringOrCrossingNoNavZone,
       f.entersOrExitsShipReportingArea.not.or f.reportedPositionAndMovementToMsa,
       f.inSafetyOperationZoneOrOffshoreAnchorage.and f.engagesInAquacultureFishingOrInterferingActivity⟩)
    (externalFacts := ["禁航区进出事实、报告区进出与船位动态报告事实、安全作业区/港外锚地内活动事实"])

theorem art44_zone_compliance_full_spec (f : Art44Facts) :
    ((art44FunctionalZoneCompliance.expected f).noNavZoneBreached = .established ↔
      f.violatesRulesEnteringOrCrossingNoNavZone = .established) ∧
    ((art44FunctionalZoneCompliance.expected f).noNavZoneBreached = .negated ↔
      f.violatesRulesEnteringOrCrossingNoNavZone = .negated) ∧
    ((art44FunctionalZoneCompliance.expected f).reportingAreaCompliant = .established ↔
      f.entersOrExitsShipReportingArea = .negated ∨ f.reportedPositionAndMovementToMsa = .established) ∧
    ((art44FunctionalZoneCompliance.expected f).reportingAreaCompliant = .negated ↔
      f.entersOrExitsShipReportingArea = .established ∧ f.reportedPositionAndMovementToMsa = .negated) ∧
    ((art44FunctionalZoneCompliance.expected f).prohibitedZoneActivityBreached = .established ↔
      f.inSafetyOperationZoneOrOffshoreAnchorage = .established ∧
      f.engagesInAquacultureFishingOrInterferingActivity = .established) ∧
    ((art44FunctionalZoneCompliance.expected f).prohibitedZoneActivityBreached = .negated ↔
      f.inSafetyOperationZoneOrOffshoreAnchorage = .negated ∨
      f.engagesInAquacultureFishingOrInterferingActivity = .negated) := by
  simp [art44FunctionalZoneCompliance, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第45条：超限/半潜物体载运拖带特殊保障及大型海上设施拖航检验证书 -/

/-- 第45条：超长超高超宽半潜物体载运拖带及大型海上设施拖航检验证书要件。 -/
@[legal_model] structure Art45Facts where
  carriesOrTowsOversizeOrSemiSubmersible : FactStatus
  tookSpecialSafeguards : FactStatus
  reportedVoyagePlanBeforeDeparture : FactStatus
  displayedSignalsAndMarks : FactStatus
  towsLargeOffshoreFacility : FactStatus
  presentedSurveyOrgTowageCertificate : FactStatus
  deriving DecidableEq, Repr

/-- 第45条双输出：`(一般超限/半潜载运拖带合规, 含大型海上设施拖航检验证书之全流程合规)`。 -/
@[legal_model] structure Art45Outcome where
  generalOversizeTowCompliant : FactStatus
  fullOversizeAndLargeFacilityTowCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45OversizeAndLargeTowage : LegalModel (Art45Facts → Art45Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 45) "1"
      "船舶载运或者拖带超长、超高、超宽、半潜的船舶、海上设施或者其他物体航行，应当采取拖拽部位加强、护航等特殊的安全保障措施，在开航前向海事管理机构报告航行计划，并按有关规定显示信号、悬挂标志；拖带移动式平台、浮船坞等大型海上设施的，还应当依法交验船舶检验机构出具的拖航检验证书。")
    "超限或半潜物体载运拖带须采取特殊保障、开航前报航行计划并按规定显信号挂标志；拖带移动式平台、浮船坞等大型海上设施的还须交验船舶检验机构出具的拖航检验证书。"
    "违反本条义务之法律责任见第103条第8项。"
    (fun f =>
      let generalOk := f.carriesOrTowsOversizeOrSemiSubmersible.not.or
        (fsAnd3 f.tookSpecialSafeguards f.reportedVoyagePlanBeforeDeparture f.displayedSignalsAndMarks)
      let largeCertOk := f.towsLargeOffshoreFacility.not.or f.presentedSurveyOrgTowageCertificate
      ⟨generalOk, generalOk.and largeCertOk⟩)
    (externalFacts := ["是否载运拖带超限/半潜物体、特殊保障/开航前报告/信号标志、是否拖带大型海上设施及拖航检验证书交验事实"])

theorem art45_oversize_towage_full_spec (f : Art45Facts) :
    ((art45OversizeAndLargeTowage.expected f).generalOversizeTowCompliant = .established ↔
      f.carriesOrTowsOversizeOrSemiSubmersible = .negated ∨
      (f.tookSpecialSafeguards = .established ∧ f.reportedVoyagePlanBeforeDeparture = .established ∧
       f.displayedSignalsAndMarks = .established)) ∧
    ((art45OversizeAndLargeTowage.expected f).generalOversizeTowCompliant = .negated ↔
      f.carriesOrTowsOversizeOrSemiSubmersible = .established ∧
      (f.tookSpecialSafeguards = .negated ∨ f.reportedVoyagePlanBeforeDeparture = .negated ∨
       f.displayedSignalsAndMarks = .negated)) ∧
    ((art45OversizeAndLargeTowage.expected f).fullOversizeAndLargeFacilityTowCompliant = .established ↔
      (f.carriesOrTowsOversizeOrSemiSubmersible = .negated ∨
       (f.tookSpecialSafeguards = .established ∧ f.reportedVoyagePlanBeforeDeparture = .established ∧
        f.displayedSignalsAndMarks = .established)) ∧
      (f.towsLargeOffshoreFacility = .negated ∨ f.presentedSurveyOrgTowageCertificate = .established)) ∧
    ((art45OversizeAndLargeTowage.expected f).fullOversizeAndLargeFacilityTowCompliant = .negated ↔
      (f.carriesOrTowsOversizeOrSemiSubmersible = .established ∧
       (f.tookSpecialSafeguards = .negated ∨ f.reportedVoyagePlanBeforeDeparture = .negated ∨
        f.displayedSignalsAndMarks = .negated)) ∨
      (f.towsLargeOffshoreFacility = .established ∧ f.presentedSurveyOrgTowageCertificate = .negated)) := by
  simp [art45OversizeAndLargeTowage, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_established_iff,
    fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.NavigationAndOperationsA
