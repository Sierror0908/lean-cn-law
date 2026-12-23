import CnLaw.Semantics.Administrative.MaritimeTraffic.Common

/-!
# 《中华人民共和国海上交通安全法》第五章（海上客货运输安全）

覆盖《中华人民共和国海上交通安全法》（`cn_04_005`，2021年4月29日修订，2021年9月1日起施行）
第57至65条全部9条实质规则：客船定额与货船禁载客（含抢险/生命救助但书）、客船禁混载危险货物与乘客禁携危险品、
客船安全须知明示与救生介绍、海上渡口三级管理及恶劣天气停渡公告、货物安全装卸积载隔离系固、
危险货物适装证书与应急预案、托运人通知包装禁夹带谎报及未列明危险特性货物专业文件、
载运危险货物进出港三项许可条件与24小时/30日/5工作日时限、港口水域外散装液体危险货物过驳六项许可条件与24小时/5工作日时限。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.PassengerCargoTransport

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint

/-! ## 第57条：客船载客定额、货船载重线/货种及禁载客（含抢险与生命救助但书） -/

/-- 第57条：客船与货船载运限制及抢险/生命救助法定例外要件。 -/
@[legal_model] structure Art57Facts where
  isEmergencyRescueOrLifeSaving : FactStatus
  isPassengerVessel : FactStatus
  withinCertifiedPassengerQuota : FactStatus
  isCargoVessel : FactStatus
  withinCertifiedLoadLineAndCargoType : FactStatus
  carriesPassengersOnCargoVessel : FactStatus
  deriving DecidableEq, Repr

/-- 第57条双输出：`(客船载客定额合规含救助但书, 货船载货及禁载客合规含救助但书)`。 -/
@[legal_model] structure Art57Outcome where
  passengerVesselCompliant : FactStatus
  cargoVesselCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57PassengerAndCargoLimits : LegalModel (Art57Facts → Art57Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 57) "1"
      "除进行抢险或者生命救助外，客船应当按照船舶检验证书核定的载客定额载运乘客，货船载运货物应当符合船舶检验证书核定的载重线和载货种类，不得载运乘客。")
    "除进行抢险或生命救助外，客船须按检验证书核定定额载客，货船须符合核定载重线和载货种类且不得载运乘客。"
    "违反本条之行政处罚见第103条第10项。"
    (fun f =>
      let passOk := f.isPassengerVessel.not.or (f.isEmergencyRescueOrLifeSaving.or f.withinCertifiedPassengerQuota)
      let cargoOk := f.isCargoVessel.not.or
        (f.isEmergencyRescueOrLifeSaving.or (f.withinCertifiedLoadLineAndCargoType.and f.carriesPassengersOnCargoVessel.not))
      ⟨passOk, cargoOk⟩)
    (externalFacts := ["是否正在进行抢险或生命救助、船舶类别、实际载客数与定额、载重线货种及货船载客事实"])

theorem art57_passenger_cargo_limits_full_spec (f : Art57Facts) :
    ((art57PassengerAndCargoLimits.expected f).passengerVesselCompliant = .established ↔
      f.isPassengerVessel = .negated ∨
      f.isEmergencyRescueOrLifeSaving = .established ∨
      f.withinCertifiedPassengerQuota = .established) ∧
    ((art57PassengerAndCargoLimits.expected f).passengerVesselCompliant = .negated ↔
      f.isPassengerVessel = .established ∧
      f.isEmergencyRescueOrLifeSaving = .negated ∧
      f.withinCertifiedPassengerQuota = .negated) ∧
    ((art57PassengerAndCargoLimits.expected f).cargoVesselCompliant = .established ↔
      f.isCargoVessel = .negated ∨
      f.isEmergencyRescueOrLifeSaving = .established ∨
      (f.withinCertifiedLoadLineAndCargoType = .established ∧ f.carriesPassengersOnCargoVessel = .negated)) ∧
    ((art57PassengerAndCargoLimits.expected f).cargoVesselCompliant = .negated ↔
      f.isCargoVessel = .established ∧
      f.isEmergencyRescueOrLifeSaving = .negated ∧
      (f.withinCertifiedLoadLineAndCargoType = .negated ∨ f.carriesPassengersOnCargoVessel = .established)) := by
  simp [art57PassengerAndCargoLimits, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第58条：客船禁载客同时载运危险货物与乘客禁携/夹带危险物品 -/

/-- 第58条：客船客危混载禁令与乘客随身携带或行李夹带危险品禁令要件。 -/
@[legal_model] structure Art58Facts where
  passengerVesselCarriesPassengers : FactStatus
  simultaneouslyCarriesDangerousGoods : FactStatus
  passengerCarriesOrConcealsProhibitedItem : FactStatus
  deriving DecidableEq, Repr

/-- 第58条双输出：`(违反客船载客同时载运危险货物禁令, 违反乘客携带或行李夹带危险品禁令)`。 -/
@[legal_model] structure Art58Outcome where
  vesselMixedDangerousGoodsBreach : FactStatus
  passengerProhibitedItemBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58PassengerDangerousGoodsBan : LegalModel (Art58Facts → Art58Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 58) "1"
      "客船载运乘客不得同时载运危险货物。")
    "第58条第1款绝对禁止客船载运乘客同时载运危险货物；第2款禁止乘客随身携带或在行李中夹带法定危险物品。"
    "客船客危混载行政责任见第103条第10项。"
    (supporting := [.related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 58) "2"
      "乘客不得随身携带或者在行李中夹带法律、行政法规或者国务院交通运输主管部门规定的危险物品。")
      "第58条第2款乘客禁携禁夹带危险物品。"])
    (fun f =>
      ⟨f.passengerVesselCarriesPassengers.and f.simultaneouslyCarriesDangerousGoods,
       f.passengerCarriesOrConcealsProhibitedItem⟩)
    (externalFacts := ["客船是否载客、是否同时载运危险货物及乘客携带/夹带危险品查验事实"])

theorem art58_passenger_dangerous_ban_full_spec (f : Art58Facts) :
    ((art58PassengerDangerousGoodsBan.expected f).vesselMixedDangerousGoodsBreach = .established ↔
      f.passengerVesselCarriesPassengers = .established ∧ f.simultaneouslyCarriesDangerousGoods = .established) ∧
    ((art58PassengerDangerousGoodsBan.expected f).vesselMixedDangerousGoodsBreach = .negated ↔
      f.passengerVesselCarriesPassengers = .negated ∨ f.simultaneouslyCarriesDangerousGoods = .negated) ∧
    ((art58PassengerDangerousGoodsBan.expected f).passengerProhibitedItemBreach = .established ↔
      f.passengerCarriesOrConcealsProhibitedItem = .established) ∧
    ((art58PassengerDangerousGoodsBan.expected f).passengerProhibitedItemBreach = .negated ↔
      f.passengerCarriesOrConcealsProhibitedItem = .negated) := by
  simp [art58PassengerDangerousGoodsBan, LegalModel.literal, fs_and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第59条：客船安全须知明示、安全标志警示、救生介绍及乘客守规 -/

/-- 第59条：客船安全提示告知义务与乘客遵守安全乘船要求要件。 -/
@[legal_model] structure Art59Facts where
  displayedSafetyNoticeConspicuously : FactStatus
  setSafetySignsAndWarnings : FactStatus
  briefedLifesavingAndEmergencyMeasures : FactStatus
  passengerObeysSafeBoardingRules : FactStatus
  deriving DecidableEq, Repr

/-- 第59条双输出：`(客船安全明示标志与救生介绍合规, 乘客遵守安全乘船要求合规)`。 -/
@[legal_model] structure Art59Outcome where
  passengerVesselBriefingCompliant : FactStatus
  passengerConductCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59PassengerSafetyNotice : LegalModel (Art59Facts → Art59Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 59) "1"
      "客船应当在显著位置向乘客明示安全须知，设置安全标志和警示，并向乘客介绍救生用具的使用方法以及在紧急情况下应当采取的应急措施。乘客应当遵守安全乘船要求。")
    "客船须同时履行显著位置明示安全须知、设置安全标志警示以及向乘客介绍救生用具使用与应急措施三项义务；乘客负遵守安全乘船要求义务。"
    "客船未明示安全须知或未设标志警示之行政处罚见第103条第11项。"
    (fun f =>
      ⟨fsAnd3 f.displayedSafetyNoticeConspicuously f.setSafetySignsAndWarnings f.briefedLifesavingAndEmergencyMeasures,
       f.passengerObeysSafeBoardingRules⟩)
    (externalFacts := ["客船显著位置安全须知、标志警示、救生介绍落实事实及乘客乘船守规事实"])

theorem art59_passenger_notice_full_spec (f : Art59Facts) :
    ((art59PassengerSafetyNotice.expected f).passengerVesselBriefingCompliant = .established ↔
      f.displayedSafetyNoticeConspicuously = .established ∧
      f.setSafetySignsAndWarnings = .established ∧
      f.briefedLifesavingAndEmergencyMeasures = .established) ∧
    ((art59PassengerSafetyNotice.expected f).passengerVesselBriefingCompliant = .negated ↔
      f.displayedSafetyNoticeConspicuously = .negated ∨
      f.setSafetySignsAndWarnings = .negated ∨
      f.briefedLifesavingAndEmergencyMeasures = .negated) ∧
    ((art59PassengerSafetyNotice.expected f).passengerConductCompliant = .established ↔
      f.passengerObeysSafeBoardingRules = .established) ∧
    ((art59PassengerSafetyNotice.expected f).passengerConductCompliant = .negated ↔
      f.passengerObeysSafeBoardingRules = .negated) := by
  simp [art59PassengerSafetyNotice, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第60条：海上渡口安全管理责任、渡运线路联合划定与恶劣天气海况停渡公告 -/

/-- 第60条：海上渡口政府责任制、交通运输部门会同海事划定线路、按线渡运与恶劣海况停渡要件。 -/
@[legal_model] structure Art60Facts where
  countyAboveGovSetResponsibilityAndRules : FactStatus
  routeJointlyDesignatedByTransportAndMsa : FactStatus
  ferryOperatesAlongDesignatedRoute : FactStatus
  severeWeatherOrSeaConditions : FactStatus
  suspensionNoticeIssuedByGovOrDesignatedDept : FactStatus
  deriving DecidableEq, Repr

/-- 第60条三输出：`(渡口政府管理责任制合规, 渡船依联合划定线路渡运合规, 恶劣天气海况停渡公告履职合规)`。 -/
@[legal_model] structure Art60Outcome where
  ferryGovernanceCompliant : FactStatus
  ferryRouteOperationCompliant : FactStatus
  severeWeatherSuspensionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60MaritimeFerrySafety : LegalModel (Art60Facts → Art60Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 60) "1"
      "海上渡口所在地的县级以上地方人民政府应当建立健全渡口安全管理责任制，制定海上渡口的安全管理办法，监督、指导海上渡口经营者落实安全主体责任，维护渡运秩序，保障渡运安全。")
    "第60条三款并行规定县级以上地方政府渡口安全管理责任制与办法、地方交通运输主管部门会同海事管理机构划定渡运线路及渡船按线渡运、遇恶劣天气海况发布停止渡运公告。"
    "海上渡口法定定义见第117条第9款；涉军用船舶行动时划定渡运线路还须依第119条第2款事先征求军事机关意见。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 60) "2"
        "海上渡口的渡运线路由渡口所在地的县级以上地方人民政府交通运输主管部门会同海事管理机构划定。渡船应当按照划定的线路安全渡运。")
        "第60条第2款渡运线路联合划定与按线渡运。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 60) "3"
        "遇有恶劣天气、海况，县级以上地方人民政府或者其指定的部门应当发布停止渡运的公告。")
        "第60条第3款恶劣天气海况发布停止渡运公告。"
    ])
    (fun f =>
      ⟨f.countyAboveGovSetResponsibilityAndRules,
       f.routeJointlyDesignatedByTransportAndMsa.and f.ferryOperatesAlongDesignatedRoute,
       f.severeWeatherOrSeaConditions.not.or f.suspensionNoticeIssuedByGovOrDesignatedDept⟩)
    (externalFacts := ["地方政府渡口制度建设、渡运线路联合划定与按线航行、恶劣天气海况及停渡公告事实"])

theorem art60_maritime_ferry_full_spec (f : Art60Facts) :
    ((art60MaritimeFerrySafety.expected f).ferryGovernanceCompliant = .established ↔
      f.countyAboveGovSetResponsibilityAndRules = .established) ∧
    ((art60MaritimeFerrySafety.expected f).ferryGovernanceCompliant = .negated ↔
      f.countyAboveGovSetResponsibilityAndRules = .negated) ∧
    ((art60MaritimeFerrySafety.expected f).ferryRouteOperationCompliant = .established ↔
      f.routeJointlyDesignatedByTransportAndMsa = .established ∧
      f.ferryOperatesAlongDesignatedRoute = .established) ∧
    ((art60MaritimeFerrySafety.expected f).ferryRouteOperationCompliant = .negated ↔
      f.routeJointlyDesignatedByTransportAndMsa = .negated ∨
      f.ferryOperatesAlongDesignatedRoute = .negated) ∧
    ((art60MaritimeFerrySafety.expected f).severeWeatherSuspensionCompliant = .established ↔
      f.severeWeatherOrSeaConditions = .negated ∨
      f.suspensionNoticeIssuedByGovOrDesignatedDept = .established) ∧
    ((art60MaritimeFerrySafety.expected f).severeWeatherSuspensionCompliant = .negated ↔
      f.severeWeatherOrSeaConditions = .established ∧
      f.suspensionNoticeIssuedByGovOrDesignatedDept = .negated) := by
  simp [art60MaritimeFerrySafety, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第61条：船舶载运货物安全装卸、积载、隔离、系固和管理 -/

/-- 第61条：船舶货物装卸、积载、隔离、系固与管理合规要件。 -/
@[legal_model] structure Art61Facts where
  safeLoadingAndUnloading : FactStatus
  safeStowageAndSegregation : FactStatus
  safeSecuringAndManagement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61CargoHandlingSafety : LegalModel (Art61Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 61) "1"
      "船舶载运货物，应当按照有关法律、行政法规、规章以及强制性标准和技术规范的要求安全装卸、积载、隔离、系固和管理。")
    "船舶载运货物合规须全面满足安全装卸、积载隔离以及系固管理三组强制规范要求。"
    "违反本条义务之法律责任见第103条第12项。"
    (fun f => fsAnd3 f.safeLoadingAndUnloading f.safeStowageAndSegregation f.safeSecuringAndManagement)
    (externalFacts := ["货物装卸、积载隔离及系固管理是否符合法规与强制性标准"])

theorem art61_cargo_handling_full_spec (f : Art61Facts) :
    (art61CargoHandlingSafety.expected f = .established ↔
      f.safeLoadingAndUnloading = .established ∧
      f.safeStowageAndSegregation = .established ∧
      f.safeSecuringAndManagement = .established) ∧
    (art61CargoHandlingSafety.expected f = .negated ↔
      f.safeLoadingAndUnloading = .negated ∨
      f.safeStowageAndSegregation = .negated ∨
      f.safeSecuringAndManagement = .negated) := by
  simp [art61CargoHandlingSafety, LegalModel.literal, fsAnd3_est, fsAnd3_neg]

/-! ## 第62条：载运危险货物船舶适装证书、应急处置预案与消防应急设备 -/

/-- 第62条：船舶载运危险货物适装证书、应急预案与消防应急器材要件。 -/
@[legal_model] structure Art62Facts where
  carriesDangerousGoods : FactStatus
  holdsValidFitnessCertForDangerousGoods : FactStatus
  preparedDangerousGoodsEmergencyPlan : FactStatus
  equippedFirefightingAndEmergencyGear : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62DangerousGoodsVesselReadiness : LegalModel (Art62Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 62) "1"
      "船舶载运危险货物，应当持有有效的危险货物适装证书，并根据危险货物的特性和应急措施的要求，编制危险货物应急处置预案，配备相应的消防、应急设备和器材。")
    "船舶载运危险货物时须同时持有有效危险货物适装证书、编制应急处置预案并配备相应消防和应急设备器材。"
    "未按规定编制预案或配备设备器材之行政处罚见第108条第2项。"
    (fun f => f.carriesDangerousGoods.not.or
      (fsAnd3 f.holdsValidFitnessCertForDangerousGoods f.preparedDangerousGoodsEmergencyPlan
        f.equippedFirefightingAndEmergencyGear))
    (externalFacts := ["是否载运危险货物、适装证书有效性、应急处置预案编制及消防应急设备配备事实"])

theorem art62_dg_vessel_readiness_full_spec (f : Art62Facts) :
    (art62DangerousGoodsVesselReadiness.expected f = .established ↔
      f.carriesDangerousGoods = .negated ∨
      (f.holdsValidFitnessCertForDangerousGoods = .established ∧
       f.preparedDangerousGoodsEmergencyPlan = .established ∧
       f.equippedFirefightingAndEmergencyGear = .established)) ∧
    (art62DangerousGoodsVesselReadiness.expected f = .negated ↔
      f.carriesDangerousGoods = .established ∧
      (f.holdsValidFitnessCertForDangerousGoods = .negated ∨
       f.preparedDangerousGoodsEmergencyPlan = .negated ∨
       f.equippedFirefightingAndEmergencyGear = .negated)) := by
  simp [art62DangerousGoodsVesselReadiness, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第63条：托运人危险货物通知包装标示、禁夹带谎报与未列明危险特性货物专业评估文件 -/

/-- 第63条：托运人托运列明危险货物与未列明但具危险特性货物的分层合规要件。 -/
@[legal_model] structure Art63Facts where
  isListedDangerousGoods : FactStatus
  isUnlistedWithDangerousCharacteristics : FactStatus
  notifiedNameHazardAndProtectionToCarrier : FactStatus
  properlyPackagedWithMarksAndLabels : FactStatus
  concealedOrMisdeclaredAsGeneralCargo : FactStatus
  submittedProfessionalHazardAssessmentDoc : FactStatus
  deriving DecidableEq, Repr

/-- 第63条三输出：`(列明危险货物托运合规, 未列明但具危险特性货物专业评估文件提交合规, 违反禁夹带谎报禁令)`。 -/
@[legal_model] structure Art63Outcome where
  listedDgConsignmentCompliant : FactStatus
  unlistedHazardDocCompliant : FactStatus
  concealmentOrMisdeclarationBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63DangerousGoodsShipperDuties : LegalModel (Art63Facts → Art63Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 63) "1"
      "托运人托运危险货物，应当将其正式名称、危险性质以及应当采取的防护措施通知承运人，并按照有关法律、行政法规、规章以及强制性标准和技术规范的要求妥善包装，设置明显的危险品标志和标签。")
    "第63条要求托运人通知正式名称/危险性质/防护措施并妥善包装设明显标志标签，严禁在普通货物中夹带或谎报，并对未列明但具危险特性货物额外要求提交专业机构出具的危险特性与防护文件。"
    "与第117条第8款“危险货物”列明定义之跨条分界证明见 `LegalLiabilityBAndSupplementary.art63_art117_listed_vs_unlisted_dangerous_cargo`；处罚见第109条。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 63) "2"
        "托运人不得在托运的普通货物中夹带危险货物或者将危险货物谎报为普通货物托运。") "第63条第2款禁夹带谎报。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 63) "3"
        "托运人托运的货物为国际海上危险货物运输规则和国家危险货物品名表上未列明但具有危险特性的货物的，托运人还应当提交有关专业机构出具的表明该货物危险特性以及应当采取的防护措施等情况的文件。")
        "第63条第3款未列明但具危险特性货物专业机构文件义务。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 63) "4"
        "货物危险特性的判断标准由国家海事管理机构制定并公布。") "第63条第4款判断标准制定主体。"
    ])
    (fun f =>
      ⟨f.isListedDangerousGoods.not.or
         (fsAnd3 f.notifiedNameHazardAndProtectionToCarrier f.properlyPackagedWithMarksAndLabels
           f.concealedOrMisdeclaredAsGeneralCargo.not),
       f.isUnlistedWithDangerousCharacteristics.not.or f.submittedProfessionalHazardAssessmentDoc,
       f.concealedOrMisdeclaredAsGeneralCargo⟩)
    (externalFacts := ["货物是否列明于国际规则/国家品名表或具危险特性、通知包装标示、夹带谎报及专业文件提交"])

theorem art63_dg_shipper_full_spec (f : Art63Facts) :
    ((art63DangerousGoodsShipperDuties.expected f).listedDgConsignmentCompliant = .established ↔
      f.isListedDangerousGoods = .negated ∨
      (f.notifiedNameHazardAndProtectionToCarrier = .established ∧
       f.properlyPackagedWithMarksAndLabels = .established ∧
       f.concealedOrMisdeclaredAsGeneralCargo = .negated)) ∧
    ((art63DangerousGoodsShipperDuties.expected f).listedDgConsignmentCompliant = .negated ↔
      f.isListedDangerousGoods = .established ∧
      (f.notifiedNameHazardAndProtectionToCarrier = .negated ∨
       f.properlyPackagedWithMarksAndLabels = .negated ∨
       f.concealedOrMisdeclaredAsGeneralCargo = .established)) ∧
    ((art63DangerousGoodsShipperDuties.expected f).unlistedHazardDocCompliant = .established ↔
      f.isUnlistedWithDangerousCharacteristics = .negated ∨
      f.submittedProfessionalHazardAssessmentDoc = .established) ∧
    ((art63DangerousGoodsShipperDuties.expected f).unlistedHazardDocCompliant = .negated ↔
      f.isUnlistedWithDangerousCharacteristics = .established ∧
      f.submittedProfessionalHazardAssessmentDoc = .negated) ∧
    ((art63DangerousGoodsShipperDuties.expected f).concealmentOrMisdeclarationBreach = .established ↔
      f.concealedOrMisdeclaredAsGeneralCargo = .established) ∧
    ((art63DangerousGoodsShipperDuties.expected f).concealmentOrMisdeclarationBreach = .negated ↔
      f.concealedOrMisdeclaredAsGeneralCargo = .negated) := by
  simp [art63DangerousGoodsShipperDuties, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fs_or_eq_established_iff, fs_or_eq_negated_iff, fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第64条：载运危险货物进出港三项许可条件、24小时单次时限与30日/5工作日多次许可 -/

/-- 第64条：载运危险货物进出港三条件、单次24小时决定及定船定线定货种≤30日/5工作日多次许可要件。 -/
@[legal_model] structure Art64Facts where
  cargoMeetsSafeTransportReqs : FactStatus
  loadingMatchesCertsAndDocs : FactStatus
  portTerminalHasDgOperatingQual : FactStatus
  fixedVesselRouteAndCargoType : FactStatus
  multiEntryPermitDays : Option Nat
  singleDecisionHours : Option Nat
  multiDecisionWorkingDays : Option Nat
  permitGranted : FactStatus
  deriving DecidableEq, Repr

/-- 第64条五输出：`(满足三项进出港许可条件, 单次决定满足≤24小时时限, 符合定船定线定货种且期限≤30日之多次许可资格, 多次许可决定满足≤5工作日时限, 予以许可后须通报港口行政管理部门)`。 -/
@[legal_model] structure Art64Outcome where
  permitConditionsMet : FactStatus
  singleDecisionTimely24h : FactStatus
  multiEntryPermitEligible : FactStatus
  multiDecisionTimely5wd : FactStatus
  notifyPortAdminRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64DangerousGoodsPortPermit : LegalModel (Art64Facts → Art64Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 64) "1"
      "船舶载运危险货物进出港口，应当符合下列条件，经海事管理机构许可，并向海事管理机构报告进出港口和停留的时间等事项：")
    "第64条规定载运危险货物进出港口三项许可条件、单次申请自收到申请之时起24小时内决定、定船定线定货种可申办不超过30日多次进出港许可且5个工作日内决定，予以许可的须通报港口行政管理部门。"
    "小时数、期限天数与工作日数均以 `Option Nat` 精确校验，缺值保持 `.undetermined`；未经许可进出港处罚见第108条第1项。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 64) "1.1" "（一）所载运的危险货物符合海上安全运输要求；") "第64条第1款第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 64) "1.2" "（二）船舶的装载符合所持有的证书、文书的要求；") "第64条第1款第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 64) "1.3" "（三）拟靠泊或者进行危险货物装卸作业的港口、码头、泊位具备有关法律、行政法规规定的危险货物作业经营资质。") "第64条第1款第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 64) "2" "海事管理机构应当自收到申请之时起二十四小时内作出许可或者不予许可的决定。") "第64条第2款单次24小时决定时限。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 64) "3"
        "定船舶、定航线并且定货种的船舶可以申请办理一定期限内多次进出港口许可，期限不超过三十日。海事管理机构应当自收到申请之日起五个工作日内作出许可或者不予许可的决定。")
        "第64条第3款多次许可≤30日及5工作日决定时限。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 64) "4" "海事管理机构予以许可的，应当通报港口行政管理部门。")
        "第64条第4款通报港口行政管理部门义务。"
    ])
    (fun f =>
      let conds := fsAnd3 f.cargoMeetsSafeTransportReqs f.loadingMatchesCertsAndDocs f.portTerminalHasDgOperatingQual
      let multiOk := fsAnd3 conds f.fixedVesselRouteAndCargoType (optPosLeStatus f.multiEntryPermitDays 30)
      ⟨conds, optLeStatus f.singleDecisionHours 24, multiOk,
       optLeStatus f.multiDecisionWorkingDays 5, f.permitGranted⟩)
    (externalFacts := ["三项实质条件、定船定线定货种状态、多次许可申请天数、24小时/5工作日决定用时及许可结果"])

theorem art64_dg_port_permit_full_spec (f : Art64Facts) :
    ((art64DangerousGoodsPortPermit.expected f).permitConditionsMet = .established ↔
      f.cargoMeetsSafeTransportReqs = .established ∧
      f.loadingMatchesCertsAndDocs = .established ∧
      f.portTerminalHasDgOperatingQual = .established) ∧
    ((art64DangerousGoodsPortPermit.expected f).permitConditionsMet = .negated ↔
      f.cargoMeetsSafeTransportReqs = .negated ∨
      f.loadingMatchesCertsAndDocs = .negated ∨
      f.portTerminalHasDgOperatingQual = .negated) ∧
    ((art64DangerousGoodsPortPermit.expected f).singleDecisionTimely24h = .established ↔
      ∃ h, f.singleDecisionHours = some h ∧ h ≤ 24) ∧
    ((art64DangerousGoodsPortPermit.expected f).singleDecisionTimely24h = .negated ↔
      ∃ h, f.singleDecisionHours = some h ∧ 24 < h) ∧
    ((art64DangerousGoodsPortPermit.expected f).multiEntryPermitEligible = .established ↔
      f.cargoMeetsSafeTransportReqs = .established ∧
      f.loadingMatchesCertsAndDocs = .established ∧
      f.portTerminalHasDgOperatingQual = .established ∧
      f.fixedVesselRouteAndCargoType = .established ∧
      ∃ d, f.multiEntryPermitDays = some d ∧ 0 < d ∧ d ≤ 30) ∧
    ((art64DangerousGoodsPortPermit.expected f).multiEntryPermitEligible = .negated ↔
      f.cargoMeetsSafeTransportReqs = .negated ∨
      f.loadingMatchesCertsAndDocs = .negated ∨
      f.portTerminalHasDgOperatingQual = .negated ∨
      f.fixedVesselRouteAndCargoType = .negated ∨
      ∃ d, f.multiEntryPermitDays = some d ∧ (d = 0 ∨ 30 < d)) ∧
    ((art64DangerousGoodsPortPermit.expected f).multiDecisionTimely5wd = .established ↔
      ∃ w, f.multiDecisionWorkingDays = some w ∧ w ≤ 5) ∧
    ((art64DangerousGoodsPortPermit.expected f).multiDecisionTimely5wd = .negated ↔
      ∃ w, f.multiDecisionWorkingDays = some w ∧ 5 < w) ∧
    ((art64DangerousGoodsPortPermit.expected f).notifyPortAdminRequired = .established ↔
      f.permitGranted = .established) ∧
    ((art64DangerousGoodsPortPermit.expected f).notifyPortAdminRequired = .negated ↔
      f.permitGranted = .negated) := by
  simp [art64DangerousGoodsPortPermit, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    optLeStatus_est, optLeStatus_neg, optPosLeStatus_est, optPosLeStatus_neg, and_assoc, or_assoc]

/-- 第64条24小时/30日/5工作日边界见证（24h与25h、30日与31日、5工作日与6工作日及缺值未定）。 -/
theorem art64_timing_boundary_witnesses :
    let okCase : Art64Facts :=
      ⟨.established, .established, .established, .established, some 30, some 24, some 5, .established⟩
    let overCase : Art64Facts :=
      ⟨.established, .established, .established, .established, some 31, some 25, some 6, .established⟩
    let noneCase : Art64Facts :=
      ⟨.established, .established, .established, .established, none, none, none, .established⟩
    (art64DangerousGoodsPortPermit.expected okCase).singleDecisionTimely24h = .established ∧
    (art64DangerousGoodsPortPermit.expected okCase).multiEntryPermitEligible = .established ∧
    (art64DangerousGoodsPortPermit.expected okCase).multiDecisionTimely5wd = .established ∧
    (art64DangerousGoodsPortPermit.expected overCase).singleDecisionTimely24h = .negated ∧
    (art64DangerousGoodsPortPermit.expected overCase).multiEntryPermitEligible = .negated ∧
    (art64DangerousGoodsPortPermit.expected overCase).multiDecisionTimely5wd = .negated ∧
    (art64DangerousGoodsPortPermit.expected noneCase).singleDecisionTimely24h = .undetermined ∧
    (art64DangerousGoodsPortPermit.expected noneCase).multiEntryPermitEligible = .undetermined := by
  decide

/-! ## 第65条：危险货物装卸过驳规范及港口水域外散装液体危险货物过驳六项许可与双轨时限 -/

/-- 第65条：危险货物一般作业合规及港口水域外散装液体危险货物过驳六项许可条件与双轨决定时限要件。 -/
@[legal_model] structure Art65Facts where
  hasOpPlanStandardsAndPrevention : FactStatus
  outsidePortBulkLiquidTransfer : FactStatus
  vesselOrFacilitySafetyPollutionMet : FactStatus
  cargoMeetsSafeTransferReqs : FactStatus
  personnelQualifiedForTransfer : FactStatus
  waterAreaSeabedEnvSuitable : FactStatus
  noThreatToResourcesMilitaryOrKeyCivilTargets : FactStatus
  hasTransferPlanSafeguardsAndEmergencyPlan : FactStatus
  singleVoyageDecisionHours : Option Nat
  multiVoyageDecisionWorkingDays : Option Nat
  deriving DecidableEq, Repr

/-- 第65条四输出：`(一般危险货物装卸过驳规范合规, 满足港外散装液体过驳六项实质条件, 单航次24小时决定达标, 特定水域多航次5工作日决定达标)`。 -/
@[legal_model] structure Art65Outcome where
  generalHandlingCompliant : FactStatus
  offPortBulkLiquidPermitConditionsMet : FactStatus
  singleVoyageTimely24h : FactStatus
  multiVoyageTimely5wd : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65BulkLiquidTransferPermit : LegalModel (Art65Facts → Art65Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "2"
      "在港口水域外从事散装液体危险货物过驳作业的，还应当符合下列条件，经海事管理机构许可并核定安全作业区：")
    "第65条规定危险货物运输装卸过驳须编方案守规防事故，港口水域外散装液体危险货物过驳须同时满足六项许可条件并核定安全作业区，单航次24小时内决定、特定水域多航次5个工作日内决定。"
    "未经许可从事散装液体危险货物过驳或违反操作规程之处罚见第108条第1、3项。"
    (supporting := [
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "1"
        "船舶、海上设施从事危险货物运输或者装卸、过驳作业，应当编制作业方案，遵守有关强制性标准和安全作业操作规程，采取必要的预防措施，防止发生安全事故。") "第65条第1款一般安全作业规范。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "2.1" "（一）拟进行过驳作业的船舶或者海上设施符合海上交通安全与防治船舶污染海洋环境的要求；") "第65条第2款第1项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "2.2" "（二）拟过驳的货物符合安全过驳要求；") "第65条第2款第2项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "2.3" "（三）参加过驳作业的人员具备法律、行政法规规定的过驳作业能力；") "第65条第2款第3项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "2.4" "（四）拟作业水域及其底质、周边环境适宜开展过驳作业；") "第65条第2款第4项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "2.5" "（五）过驳作业对海洋资源以及附近的军事目标、重要民用目标不构成威胁；") "第65条第2款第5项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "2.6" "（六）有符合安全要求的过驳作业方案、安全保障措施和应急预案。") "第65条第2款第6项。",
      .related (.inEdition ⟨"cn_04_005", "2021-09-01"⟩ (.ordinary 65) "3"
        "对单航次作业的船舶，海事管理机构应当自收到申请之时起二十四小时内作出许可或者不予许可的决定；对在特定水域多航次作业的船舶，海事管理机构应当自收到申请之日起五个工作日内作出许可或者不予许可的决定。")
        "第65条第3款单航次24小时与多航次5工作日决定时限。"
    ])
    (fun f =>
      let sixConds := fsAnd6 f.vesselOrFacilitySafetyPollutionMet f.cargoMeetsSafeTransferReqs
        f.personnelQualifiedForTransfer f.waterAreaSeabedEnvSuitable
        f.noThreatToResourcesMilitaryOrKeyCivilTargets f.hasTransferPlanSafeguardsAndEmergencyPlan
      ⟨f.hasOpPlanStandardsAndPrevention,
       f.outsidePortBulkLiquidTransfer.and sixConds,
       optLeStatus f.singleVoyageDecisionHours 24,
       optLeStatus f.multiVoyageDecisionWorkingDays 5⟩)
    (externalFacts := ["一般作业规范落实、是否港口水域外散装液体过驳、六项实质条件核查及双轨决定用时"])

theorem art65_bulk_liquid_transfer_full_spec (f : Art65Facts) :
    ((art65BulkLiquidTransferPermit.expected f).generalHandlingCompliant = .established ↔
      f.hasOpPlanStandardsAndPrevention = .established) ∧
    ((art65BulkLiquidTransferPermit.expected f).generalHandlingCompliant = .negated ↔
      f.hasOpPlanStandardsAndPrevention = .negated) ∧
    ((art65BulkLiquidTransferPermit.expected f).offPortBulkLiquidPermitConditionsMet = .established ↔
      f.outsidePortBulkLiquidTransfer = .established ∧
      f.vesselOrFacilitySafetyPollutionMet = .established ∧
      f.cargoMeetsSafeTransferReqs = .established ∧
      f.personnelQualifiedForTransfer = .established ∧
      f.waterAreaSeabedEnvSuitable = .established ∧
      f.noThreatToResourcesMilitaryOrKeyCivilTargets = .established ∧
      f.hasTransferPlanSafeguardsAndEmergencyPlan = .established) ∧
    ((art65BulkLiquidTransferPermit.expected f).offPortBulkLiquidPermitConditionsMet = .negated ↔
      f.outsidePortBulkLiquidTransfer = .negated ∨
      f.vesselOrFacilitySafetyPollutionMet = .negated ∨
      f.cargoMeetsSafeTransferReqs = .negated ∨
      f.personnelQualifiedForTransfer = .negated ∨
      f.waterAreaSeabedEnvSuitable = .negated ∨
      f.noThreatToResourcesMilitaryOrKeyCivilTargets = .negated ∨
      f.hasTransferPlanSafeguardsAndEmergencyPlan = .negated) ∧
    ((art65BulkLiquidTransferPermit.expected f).singleVoyageTimely24h = .established ↔
      ∃ h, f.singleVoyageDecisionHours = some h ∧ h ≤ 24) ∧
    ((art65BulkLiquidTransferPermit.expected f).singleVoyageTimely24h = .negated ↔
      ∃ h, f.singleVoyageDecisionHours = some h ∧ 24 < h) ∧
    ((art65BulkLiquidTransferPermit.expected f).multiVoyageTimely5wd = .established ↔
      ∃ w, f.multiVoyageDecisionWorkingDays = some w ∧ w ≤ 5) ∧
    ((art65BulkLiquidTransferPermit.expected f).multiVoyageTimely5wd = .negated ↔
      ∃ w, f.multiVoyageDecisionWorkingDays = some w ∧ 5 < w) := by
  simp [art65BulkLiquidTransferPermit, LegalModel.literal, fsAnd6_est, fsAnd6_neg,
    fs_and_eq_established_iff, fs_and_eq_negated_iff, optLeStatus_est, optLeStatus_neg]

end CnLaw.Semantics.Administrative.MaritimeTrafficSafetyDisjoint.PassengerCargoTransport
