import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第五章第一、二节：空域管理与飞行管理（第 73–85 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第五章第一节空域管理（第 73–75 条）及第二节飞行管理（第 76–85 条）全部 13 条进行纯内核三态建模与全称双向性质证明：
- 第 73–75 条：国家统一管理空域与国家空中交通管理机构职责、空域划分兼顾民用航空/国防安全/低空经济发展需要/公众利益四原则、国务院与中央军委制定空域管理具体办法；
- 第 76–78 条：一个划定管制空域唯一空管单位负责（`exactCount 1`）、管制空域飞行须经空管许可、从事飞行必携八类文件（区分普遍必携 4 项与无线电/载客/载货/任务 4 项条件必携）及未携带文件禁飞权；
- 第 79–81 条：指定航路/高度遵守与偏离许可、机场飞行程序与运行标准、国内统一飞行规则（目视 VFR + 安全距离 / 仪表 IFR）、机组飞行/值勤/休息时间与酒精/麻醉剂/药物损及工作能力禁飞令；
- 第 82–85 条：空中禁区（特别批准例外）与空中限制区（遵守限制条件例外）区分、禁飞城市上空三项例外、飞行中禁止投掷物品两项例外、未经批准不得飞入飞出中国领空及有关部门必要制止措施权。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AirspaceAndFlightControl

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第七十三条至第七十五条：空域统一管理、低空经济统筹与办法制定权 -/

/-- 第七十三条：国家统一管理空域与国家空中交通管理机构依法履职合规判定。 -/
@[legal_model] def art73UnifiedAirspaceManagementModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 73, "1"⟩
      "国家对空域实行统一管理。国家空中交通管理机构依照法律、行政法规和国家有关规定管理全国空域资源。")
    "全国空域实行国家统一管理，由国家空中交通管理机构依法依规管理全国空域资源。"
    "两项主体与依法管理要件并列合取。"
    (fun managedByNationalAtmOrg compliesLawAdminRegNationalRules =>
      managedByNationalAtmOrg.and compliesLawAdminRegNationalRules)
    (externalFacts := ["是否由国家空中交通管理机构管理全国空域资源、是否依照法律行政法规和国家有关规定实施。"])

/-- 第七十三条：空域统一管理全称充要条件。 -/
theorem art73_unified_airspace_management_iff (org law : FactStatus) :
    (art73UnifiedAirspaceManagementModel.expected org law = .established ↔
      org = .established ∧ law = .established) ∧
    (art73UnifiedAirspaceManagementModel.expected org law = .negated ↔
      org = .negated ∨ law = .negated) := by
  simp [art73UnifiedAirspaceManagementModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第七十四条明列的划分空域应当兼顾的四项法定利益与需求。 -/
@[legal_model, legal_non_action] inductive Art74AirspaceBalancingFactor where
  | civilAviation
  | nationalDefenseSecurity
  | lowAltitudeEconomyNeeds
  | publicInterest
  deriving DecidableEq, Repr

/-- 第七十四条：空域划分四项兼顾要素范围模型。 -/
@[legal_model] def art74BalancingFactorsModel : LegalModel (List Art74AirspaceBalancingFactor) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 74, "1"⟩
      "划分空域，应当兼顾民用航空和国防安全、低空经济发展需要以及公众利益，使空域得到合理、安全、充分、有效利用。")
    "2025 年修订明确将“低空经济发展需要”纳入空域划分四项法定兼顾要素。"
    "四项要素并列兼顾，确保空域合理、安全、充分、有效利用。"
    [.civilAviation, .nationalDefenseSecurity, .lowAltitudeEconomyNeeds, .publicInterest]

/-- 第七十四条四项空域兼顾要素词项映射。 -/
@[legal_model] def art74BalancingFactorsMapping :
    LegalModel.EnumerationMapping art74BalancingFactorsModel :=
  art74BalancingFactorsModel.mapAtoms
    [("民用航空", .civilAviation), ("国防安全", .nationalDefenseSecurity),
     ("低空经济发展需要", .lowAltitudeEconomyNeeds), ("公众利益", .publicInterest)]

/-- 第七十四条：空域划分四兼顾合规判定。 -/
@[legal_model] def art74AirspaceDivisionModel :
    LegalModel ((Art74AirspaceBalancingFactor → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 74, "1"⟩
      "划分空域，应当兼顾民用航空和国防安全、低空经济发展需要以及公众利益，使空域得到合理、安全、充分、有效利用。")
    "划分空域须同时兼顾民用航空、国防安全、低空经济发展需要及公众利益四项法定维度。"
    "缺任一兼顾维度即否定合规。"
    (fun balanced => allOf (art74BalancingFactorsModel.expected.map balanced))
    (externalFacts := ["划分空域方案是否分别兼顾民用航空、国防安全、低空经济发展需要及公众利益。"])

/-- 第七十四条：空域划分四兼顾全称充要条件。 -/
theorem art74_airspace_division_iff (b : Art74AirspaceBalancingFactor → FactStatus) :
    (art74AirspaceDivisionModel.expected b = .established ↔
      b .civilAviation = .established ∧ b .nationalDefenseSecurity = .established ∧
      b .lowAltitudeEconomyNeeds = .established ∧ b .publicInterest = .established) ∧
    (art74AirspaceDivisionModel.expected b = .negated ↔
      b .civilAviation = .negated ∨ b .nationalDefenseSecurity = .negated ∨
      b .lowAltitudeEconomyNeeds = .negated ∨ b .publicInterest = .negated) := by
  simp [art74AirspaceDivisionModel, art74BalancingFactorsModel, LegalModel.literal, allOf,
    and_est_iff, and_neg_iff]

/-- 第七十五条：空域管理具体办法由国务院、中央军事委员会共同制定。 -/
@[legal_model] def art75AirspaceMeasuresAuthorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 75, "1"⟩ "空域管理的具体办法，由国务院、中央军事委员会制定。")
    "空域管理具体办法须由国务院和中央军事委员会共同制定。"
    "缺国务院或中央军委任一方均不符合法定联合制定主体要求。"
    (fun enactedByStateCouncil enactedByCmc => enactedByStateCouncil.and enactedByCmc)
    (externalFacts := ["办法是否由国务院制定、是否由中央军事委员会共同制定。"])

/-- 第七十五条：国务院与中央军委共同制定空域管理办法全称充要条件。 -/
theorem art75_airspace_measures_authority_iff (sc cmc : FactStatus) :
    (art75AirspaceMeasuresAuthorityModel.expected sc cmc = .established ↔
      sc = .established ∧ cmc = .established) ∧
    (art75AirspaceMeasuresAuthorityModel.expected sc cmc = .negated ↔
      sc = .negated ∨ cmc = .negated) := by
  simp [art75AirspaceMeasuresAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第七十六条至第八十一条：管制空域单一空管、八类随身文件、航路高度与飞行规则 -/

/-- 第七十六条：一个划定管制空域内由且仅由一个空中交通管制单位负责管制。 -/
@[legal_model] def art76SingleAtcUnitModel : LegalModel (Option Nat → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 76, "1"⟩
      "在一个划定的管制空域内，由一个空中交通管制单位负责该空域内的航空器的空中交通管制。")
    "同一划定管制空域内负责空中交通管制的单位数量必须严格等于 1（0 个构成管制真空，2 个以上构成多头冲突）。"
    "单位数量未知（`none`）保留 `.undetermined`。"
    (fun atcUnitCount => exactCount 1 atcUnitCount)
    (externalFacts := ["该划定管制空域内负责空中交通管制的单位数量。"])

/-- 第七十六条：单一空管单位精确等于 1 全称充要条件。 -/
theorem art76_single_atc_unit_iff (n : Option Nat) :
    (art76SingleAtcUnitModel.expected n = .established ↔ n = some 1) ∧
    (art76SingleAtcUnitModel.expected n = .negated ↔ ∃ k, n = some k ∧ k ≠ 1) := by
  simp [art76SingleAtcUnitModel, LegalModel.literal, exactCount_est_iff, exactCount_neg_iff]

/-- 第七十七条：民用航空器在管制空域内飞行须取得空管单位许可。 -/
@[legal_model] def art77ControlledAirspaceClearanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 77, "1"⟩ "民用航空器在管制空域内进行飞行活动，应当按照有关规定取得空中交通管制单位的许可。")
    "在管制空域内开展飞行活动，必须按规定取得空中交通管制单位的许可。"
    "非管制空域内飞行不触发本条管制许可要求。"
    (fun flyingInControlledAirspace atcClearanceObtained =>
      flyingInControlledAirspace.not.or atcClearanceObtained)
    (externalFacts := ["飞行活动是否位于管制空域内、是否按规定取得空中交通管制单位许可。"])

/-- 第七十七条：管制空域飞行许可全称充要条件。 -/
theorem art77_controlled_airspace_clearance_iff (ctrl clr : FactStatus) :
    (art77ControlledAirspaceClearanceModel.expected ctrl clr = .established ↔
      ctrl = .negated ∨ clr = .established) ∧
    (art77ControlledAirspaceClearanceModel.expected ctrl clr = .negated ↔
      ctrl = .established ∧ clr = .negated) := by
  simp [art77ControlledAirspaceClearanceModel, LegalModel.literal,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第七十八条第一款明列的从事飞行民用航空器必携八类文件。 -/
@[legal_model, legal_non_action] inductive Art78OnboardDocument where
  | nationalityRegCert
  | airworthinessCert
  | crewLicensesTrainingAndMedicalCerts
  | journeyLogbook
  | radioStationLicense
  | passengerManifest
  | cargoManifestAndDeclarations
  | otherMissionRequiredDocs
  deriving DecidableEq, Repr

/-- 第七十八条第一款：八类随身携带文件范围模型。 -/
@[legal_model] def art78DocumentsModel : LegalModel (List Art78OnboardDocument) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 78, "1"⟩
      "从事飞行的民用航空器，应当携带下列文件：\n\n（一）民用航空器国籍登记证书；\n\n（二）民用航空器适航证书；\n\n（三）机组人员的相应执照、训练合格证书和体格检查合格证书；\n\n（四）民用航空器航行记录簿；\n\n（五）装有无线电设备的民用航空器，其无线电台执照；\n\n（六）载有旅客的民用航空器，其所载旅客姓名及其出发地点和目的地点的清单；\n\n（七）载有货物的民用航空器，其所载货物的舱单和明细的申报单；\n\n（八）根据飞行任务应当携带的其他文件。")
    "列明八类机载法定文件，其中第（五）至（七）项分别以装有无线电设备、载有旅客、载有货物为条件触发。"
    "未按规定携带时，民航主管部门或其授权地区民航管理机构可以禁止起飞。"
    [.nationalityRegCert, .airworthinessCert, .crewLicensesTrainingAndMedicalCerts,
     .journeyLogbook, .radioStationLicense, .passengerManifest,
     .cargoManifestAndDeclarations, .otherMissionRequiredDocs]

/-- 第七十八条第一款八类机载文件词项映射。 -/
@[legal_model] def art78DocumentsMapping :
    LegalModel.EnumerationMapping art78DocumentsModel :=
  art78DocumentsModel.mapAtoms
    [("民用航空器国籍登记证书", .nationalityRegCert),
     ("民用航空器适航证书", .airworthinessCert),
     ("机组人员的相应执照、训练合格证书和体格检查合格证书", .crewLicensesTrainingAndMedicalCerts),
     ("民用航空器航行记录簿", .journeyLogbook),
     ("装有无线电设备的民用航空器，其无线电台执照", .radioStationLicense),
     ("载有旅客的民用航空器，其所载旅客姓名及其出发地点和目的地点的清单", .passengerManifest),
     ("载有货物的民用航空器，其所载货物的舱单和明细的申报单", .cargoManifestAndDeclarations),
     ("根据飞行任务应当携带的其他文件", .otherMissionRequiredDocs)]

/-- 第七十八条：机载文件携带状态与触发条件事实。 -/
@[legal_model] structure Art78FlightDocFacts where
  hasRadioEquipment : FactStatus
  carriesPassengers : FactStatus
  carriesCargo : FactStatus
  hasOtherMissionDocReq : FactStatus
  carried : Art78OnboardDocument → FactStatus

/-- 第七十八条第一、二款：返回（全部应携文件均已携带合规，民航主管部门或其授权地区管理机构有权禁止起飞）。 -/
@[legal_model] def art78OnboardDocumentsModel :
    LegalModel (Art78FlightDocFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 78, "1"⟩
      "从事飞行的民用航空器，应当携带下列文件：\n\n（一）民用航空器国籍登记证书；\n\n（二）民用航空器适航证书；\n\n（三）机组人员的相应执照、训练合格证书和体格检查合格证书；\n\n（四）民用航空器航行记录簿；\n\n（五）装有无线电设备的民用航空器，其无线电台执照；\n\n（六）载有旅客的民用航空器，其所载旅客姓名及其出发地点和目的地点的清单；\n\n（七）载有货物的民用航空器，其所载货物的舱单和明细的申报单；\n\n（八）根据飞行任务应当携带的其他文件。")
    "前四类文件为普遍必携；第五、六、七、八类分别在装有无线电设备、载有旅客、载有货物或飞行任务需要时必携；任一应携文件缺失即触发第二款禁止起飞权。"
    "两项输出互为精确逻辑对偶（合规 vs 可禁止起飞）。"
    (fun f =>
      let coreOk :=
        (f.carried .nationalityRegCert).and
          ((f.carried .airworthinessCert).and
            ((f.carried .crewLicensesTrainingAndMedicalCerts).and (f.carried .journeyLogbook)))
      let condOk :=
        (f.hasRadioEquipment.not.or (f.carried .radioStationLicense)).and
          ((f.carriesPassengers.not.or (f.carried .passengerManifest)).and
            ((f.carriesCargo.not.or (f.carried .cargoManifestAndDeclarations)).and
              (f.hasOtherMissionDocReq.not.or (f.carried .otherMissionRequiredDocs))))
      let allDocsOk := coreOk.and condOk
      (allDocsOk, allDocsOk.not))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 78, "2"⟩
        "民用航空器未按规定携带前款所列文件的，国务院民用航空主管部门或者其授权的地区民用航空管理机构可以禁止该民用航空器起飞。")
        "第二款：未按规定携带文件时有权禁止起飞。"])
    (externalFacts := ["是否装有无线电设备、载客、载货、任务要求其他文件，及八类文件实际携带情况。"])

/-- 第七十八条：八类机载文件条件携带与禁飞权双输出全称充要条件。 -/
theorem art78_onboard_documents_iff (f : Art78FlightDocFacts) :
    let okCond :=
      f.carried .nationalityRegCert = .established ∧
      f.carried .airworthinessCert = .established ∧
      f.carried .crewLicensesTrainingAndMedicalCerts = .established ∧
      f.carried .journeyLogbook = .established ∧
      (f.hasRadioEquipment = .negated ∨ f.carried .radioStationLicense = .established) ∧
      (f.carriesPassengers = .negated ∨ f.carried .passengerManifest = .established) ∧
      (f.carriesCargo = .negated ∨ f.carried .cargoManifestAndDeclarations = .established) ∧
      (f.hasOtherMissionDocReq = .negated ∨ f.carried .otherMissionRequiredDocs = .established)
    let failCond :=
      f.carried .nationalityRegCert = .negated ∨
      f.carried .airworthinessCert = .negated ∨
      f.carried .crewLicensesTrainingAndMedicalCerts = .negated ∨
      f.carried .journeyLogbook = .negated ∨
      (f.hasRadioEquipment = .established ∧ f.carried .radioStationLicense = .negated) ∨
      (f.carriesPassengers = .established ∧ f.carried .passengerManifest = .negated) ∨
      (f.carriesCargo = .established ∧ f.carried .cargoManifestAndDeclarations = .negated) ∨
      (f.hasOtherMissionDocReq = .established ∧ f.carried .otherMissionRequiredDocs = .negated)
    ((art78OnboardDocumentsModel.expected f).1 = .established ↔ okCond) ∧
    ((art78OnboardDocumentsModel.expected f).1 = .negated ↔ failCond) ∧
    ((art78OnboardDocumentsModel.expected f).2 = .established ↔ failCond) ∧
    ((art78OnboardDocumentsModel.expected f).2 = .negated ↔ okCond) := by
  simp [art78OnboardDocumentsModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第七十九条第一、二款：指定航路与高度遵守、确需偏离许可及机场飞行程序运行标准遵守。 -/
@[legal_model] def art79RouteAltitudeAndAirportProcModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 79, "1"⟩
      "民用航空器应当按照空中交通管制单位指定的航路和飞行高度飞行，因故确需偏离指定的航路或者改变飞行高度飞行的，应当取得空中交通管制单位的许可。")
    "民用航空器须按指定航路和飞行高度飞行（因故偏离须取得空管许可），并遵守国务院民航主管部门规定的机场飞行程序和运行标准。"
    "按指定航路高度飞行或经许可偏离满足第一款，并须叠加第二款机场飞行程序及运行标准。"
    (fun followsAssignedRouteAndAlt deviationNecessaryAndPermitted followsAirportFlightProc meetsOperatingStds =>
      (followsAssignedRouteAndAlt.or deviationNecessaryAndPermitted).and
        (followsAirportFlightProc.and meetsOperatingStds))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 79, "2"⟩ "民用航空器应当遵守国务院民用航空主管部门规定的机场飞行程序和运行标准。")
        "第二款：遵守机场飞行程序和运行标准。"])
    (externalFacts := ["是否按指定航路高度飞行、偏离是否确需且取得空管许可、是否遵守机场飞行程序、是否符合运行标准。"])

/-- 第七十九条：航路高度与机场运行标准全称充要条件。 -/
theorem art79_route_altitude_and_airport_proc_iff (fol dev proc std : FactStatus) :
    (art79RouteAltitudeAndAirportProcModel.expected fol dev proc std = .established ↔
      (fol = .established ∨ dev = .established) ∧ proc = .established ∧ std = .established) ∧
    (art79RouteAltitudeAndAirportProcModel.expected fol dev proc std = .negated ↔
      (fol = .negated ∧ dev = .negated) ∨ proc = .negated ∨ std = .negated) := by
  simp [art79RouteAltitudeAndAirportProcModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第八十条第二、三款明列的两种飞行规则模式。 -/
@[legal_model, legal_non_action] inductive Art80FlightRuleMode where
  | visualFlightRules
  | instrumentFlightRules
  deriving DecidableEq, Repr

/-- 第八十条：目视与仪表飞行模式范围模型。 -/
@[legal_model] def art80FlightModesModel : LegalModel (List Art80FlightRuleMode) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 80, "2-3"⟩
      "进行目视飞行的民用航空器，应当遵守目视飞行规则，并与其他航空器、地面障碍物体保持安全距离。\n\n进行仪表飞行的民用航空器，应当遵守仪表飞行规则。")
    "区分目视飞行（VFR，须叠加保持与其他航空器及地面障碍物安全距离）与仪表飞行（IFR）两类飞行模式。"
    "境内飞行统一飞行规则由国务院、中央军事委员会制定。"
    [.visualFlightRules, .instrumentFlightRules]

/-- 第八十条飞行模式词项映射。 -/
@[legal_model] def art80FlightModesMapping :
    LegalModel.EnumerationMapping art80FlightModesModel :=
  art80FlightModesModel.mapAtoms
    [("目视飞行", .visualFlightRules), ("仪表飞行", .instrumentFlightRules)]

/-- 第八十条第一至四款：境内统一飞行规则与 VFR/IFR 分流合规判定。 -/
@[legal_model] def art80FlightRulesModel :
    LegalModel (Art80FlightRuleMode → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 80, "1"⟩ "在中华人民共和国境内飞行的民用航空器，必须遵守统一的飞行规则。")
    "在境内飞行的民用航空器必须遵守统一飞行规则；目视飞行须守 VFR 并与其他航空器及地面障碍物保持安全距离；仪表飞行须守 IFR。"
    "非在中华人民共和国境内飞行时不触发本条境内统一规则。"
    (fun mode flyingInPrc compliesModeRules maintainsVisualSeparation rulesSetByScAndCmc =>
      let modeCompliance :=
        match mode with
        | .visualFlightRules => compliesModeRules.and maintainsVisualSeparation
        | .instrumentFlightRules => compliesModeRules
      (flyingInPrc.not.or modeCompliance).and rulesSetByScAndCmc)
    (supporting :=
      [.related art80FlightModesModel.reading.source "第二款：目视飞行规则与安全距离要求。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 80, "3"⟩ "进行仪表飞行的民用航空器，应当遵守仪表飞行规则。")
        "第三款：仪表飞行须遵守仪表飞行规则。",
       .related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 80, "4"⟩ "飞行规则由国务院、中央军事委员会制定。")
        "第四款：飞行规则由国务院、中央军事委员会制定。"])
    (externalFacts := ["飞行模式、是否在中国境内飞行、是否遵守相应 VFR/IFR 规则、目视飞行是否保持安全距离、所适用规则是否由国务院与中央军委制定。"])

/-- 第八十条：境内统一飞行规则与 VFR/IFR 分流全称充要条件。 -/
theorem art80_flight_rules_iff (m : Art80FlightRuleMode) (prc r sep sc : FactStatus) :
    (art80FlightRulesModel.expected m prc r sep sc = .established ↔
      (prc = .negated ∨
        (match m with
         | .visualFlightRules => r = .established ∧ sep = .established
         | .instrumentFlightRules => r = .established)) ∧ sc = .established) ∧
    (art80FlightRulesModel.expected m prc r sep sc = .negated ↔
      (prc = .established ∧
        (match m with
         | .visualFlightRules => r = .negated ∨ sep = .negated
         | .instrumentFlightRules => r = .negated)) ∨ sc = .negated) := by
  cases m <;>
    simp [art80FlightRulesModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十一条第一、二款：机组飞行/值勤/休息时间合规与酒精麻醉剂药物损及能力禁飞令。
返回（时间管理合规，不触犯第二款受损禁飞令，整体允许执行飞行任务）。 -/
@[legal_model] def art81CrewDutyAndImpairmentModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 81, "1"⟩
      "民用航空器机组人员的飞行时间、值勤时间、休息时间应当符合国务院民用航空主管部门的规定。")
    "机组人员飞行、值勤、休息时间须均符合民航主管部门规定；且受酒精类饮料、麻醉剂或其他药物影响并损及工作能力的，不得执行飞行任务。"
    "第二款“损及工作能力”为与受酒精/药物影响并列的双触发要件，两项均成立即禁止执飞。"
    (fun flightTimeOk dutyTimeOk restTimeOk affectedByAlcoholOrDrugs workCapacityImpaired =>
      let timeOk := flightTimeOk.and (dutyTimeOk.and restTimeOk)
      let notImpairedBarred := (affectedByAlcoholOrDrugs.and workCapacityImpaired).not
      (timeOk, notImpairedBarred, timeOk.and notImpairedBarred))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 81, "2"⟩
        "民用航空器机组人员受到酒精类饮料、麻醉剂或者其他药物的影响，损及工作能力的，不得执行飞行任务。")
        "第二款：受酒精、麻醉剂或其他药物影响损及工作能力的不得执飞。"])
    (externalFacts := ["飞行/值勤/休息时间是否符合规定、是否受酒精类饮料/麻醉剂/其他药物影响、是否损及工作能力。"])

/-- 第八十一条：机组时间规范与受损禁飞令三输出全称充要条件。 -/
theorem art81_crew_duty_and_impairment_iff (ft dt rt aff imp : FactStatus) :
    ((art81CrewDutyAndImpairmentModel.expected ft dt rt aff imp).1 = .established ↔
      ft = .established ∧ dt = .established ∧ rt = .established) ∧
    ((art81CrewDutyAndImpairmentModel.expected ft dt rt aff imp).1 = .negated ↔
      ft = .negated ∨ dt = .negated ∨ rt = .negated) ∧
    ((art81CrewDutyAndImpairmentModel.expected ft dt rt aff imp).2.1 = .established ↔
      aff = .negated ∨ imp = .negated) ∧
    ((art81CrewDutyAndImpairmentModel.expected ft dt rt aff imp).2.1 = .negated ↔
      aff = .established ∧ imp = .established) ∧
    ((art81CrewDutyAndImpairmentModel.expected ft dt rt aff imp).2.2 = .established ↔
      ft = .established ∧ dt = .established ∧ rt = .established ∧
      (aff = .negated ∨ imp = .negated)) ∧
    ((art81CrewDutyAndImpairmentModel.expected ft dt rt aff imp).2.2 = .negated ↔
      ft = .negated ∨ dt = .negated ∨ rt = .negated ∨
      (aff = .established ∧ imp = .established)) := by
  simp [art81CrewDutyAndImpairmentModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-! ## 第八十二条至第八十五条：禁区限制区、禁飞城市上空、禁抛物与领空出入境制止 -/

/-- 第八十二条明列的两类特殊限制空域。 -/
@[legal_model, legal_non_action] inductive Art82SpecialAirspaceZone where
  | prohibitedArea
  | restrictedArea
  deriving DecidableEq, Repr

/-- 第八十二条：空中禁区与空中限制区范围模型。 -/
@[legal_model] def art82ZonesModel : LegalModel (List Art82SpecialAirspaceZone) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 82, "1"⟩
      "民用航空器除按照国家有关规定经特别批准外，不得飞入空中禁区；除遵守规定的限制条件外，不得飞入空中限制区。")
    "严格区分空中禁区（仅经国家特别批准方可飞入）与空中限制区（遵守规定限制条件方可飞入）。"
    "两类空域均按国家有关规定划定。"
    [.prohibitedArea, .restrictedArea]

/-- 第八十二条两类空域词项映射。 -/
@[legal_model] def art82ZonesMapping :
    LegalModel.EnumerationMapping art82ZonesModel :=
  art82ZonesModel.mapAtoms
    [("空中禁区", .prohibitedArea), ("空中限制区", .restrictedArea)]

/-- 第八十二条第一、二款：飞入空中禁区或空中限制区合法性判定。 -/
@[legal_model] def art82SpecialAirspaceEntryModel :
    LegalModel (Art82SpecialAirspaceZone → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 82, "1"⟩
      "民用航空器除按照国家有关规定经特别批准外，不得飞入空中禁区；除遵守规定的限制条件外，不得飞入空中限制区。")
    "空中禁区须经国家规定特别批准方可飞入，仅遵守一般限制条件不足以进入禁区；空中限制区遵守规定限制条件即可进入。"
    "区域按国家规定划定为前提；未实际飞入时不触发禁令。"
    (fun zone enteringZone hasSpecialApproval compliesRestrictionConditions =>
      let entryAllowed :=
        match zone with
        | .prohibitedArea => hasSpecialApproval
        | .restrictedArea => compliesRestrictionConditions
      enteringZone.not.or entryAllowed)
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 82, "2"⟩ "前款规定的空中禁区和空中限制区，按照国家有关规定划定。")
        "第二款：空中禁区和空中限制区按国家有关规定划定。"])
    (externalFacts := ["空域类别（禁区或限制区）、是否拟飞入该空域、是否经特别批准、是否遵守规定限制条件。"])

/-- 第八十二条：空中禁区与空中限制区进入条件全称充要条件。 -/
theorem art82_special_airspace_entry_iff (z : Art82SpecialAirspaceZone)
    (ent app cond : FactStatus) :
    (art82SpecialAirspaceEntryModel.expected z ent app cond = .established ↔
      ent = .negated ∨
      (match z with | .prohibitedArea => app = .established | .restrictedArea => cond = .established)) ∧
    (art82SpecialAirspaceEntryModel.expected z ent app cond = .negated ↔
      ent = .established ∧
      (match z with | .prohibitedArea => app = .negated | .restrictedArea => cond = .negated)) := by
  cases z <;>
    simp [art82SpecialAirspaceEntryModel, LegalModel.literal,
      or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十三条明列的允许飞越城市上空的三项法定例外。 -/
@[legal_model, legal_non_action] inductive Art83CityOverflightException where
  | necessaryForTakeoffLandingOrRoute
  | safeEmergencyExitAltitude
  | approvedByNationalProcedure
  deriving DecidableEq, Repr

/-- 第八十三条：飞越城市上空三项例外范围模型。 -/
@[legal_model] def art83ExceptionsModel : LegalModel (List Art83CityOverflightException) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 83, "1"⟩
      "民用航空器不得飞越城市上空；但是，有下列情形之一的除外：\n\n（一）起飞、降落或者指定的航路所必需；\n\n（二）飞行高度足以使该航空器在发生紧急情况时离开城市上空，而不致危及地面上的人员、财产安全；\n\n（三）按照国家规定的程序获得批准。")
    "列明原则禁止飞越城市上空的三项法定例外情形。"
    "三项例外居其一即合法；均不成立且飞越城市上空即违法。"
    [.necessaryForTakeoffLandingOrRoute, .safeEmergencyExitAltitude, .approvedByNationalProcedure]

/-- 第八十三条三项例外词项映射。 -/
@[legal_model] def art83ExceptionsMapping :
    LegalModel.EnumerationMapping art83ExceptionsModel :=
  art83ExceptionsModel.mapAtoms
    [("起飞、降落或者指定的航路所必需", .necessaryForTakeoffLandingOrRoute),
     ("飞行高度足以使该航空器在发生紧急情况时离开城市上空，而不致危及地面上的人员、财产安全", .safeEmergencyExitAltitude),
     ("按照国家规定的程序获得批准", .approvedByNationalProcedure)]

/-- 第八十三条：飞越城市上空合法性判定。 -/
@[legal_model] def art83CityOverflightModel :
    LegalModel (FactStatus → (Art83CityOverflightException → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 83, "1"⟩
      "民用航空器不得飞越城市上空；但是，有下列情形之一的除外：\n\n（一）起飞、降落或者指定的航路所必需；\n\n（二）飞行高度足以使该航空器在发生紧急情况时离开城市上空，而不致危及地面上的人员、财产安全；\n\n（三）按照国家规定的程序获得批准。")
    "民用航空器飞越城市上空须具备三项例外之一，否则违反禁令。"
    "未飞越城市上空不触发本条禁令。"
    (fun flyingOverCity exceptionHolds =>
      flyingOverCity.not.or (anyOf (art83ExceptionsModel.expected.map exceptionHolds)))
    (externalFacts := ["是否飞越城市上空、是否分别具备三项法定例外情形。"])

/-- 第八十三条：飞越城市上空禁令与三项例外全称充要条件。 -/
theorem art83_city_overflight_iff (over : FactStatus)
    (e : Art83CityOverflightException → FactStatus) :
    (art83CityOverflightModel.expected over e = .established ↔
      over = .negated ∨
      e .necessaryForTakeoffLandingOrRoute = .established ∨
      e .safeEmergencyExitAltitude = .established ∨
      e .approvedByNationalProcedure = .established) ∧
    (art83CityOverflightModel.expected over e = .negated ↔
      over = .established ∧
      e .necessaryForTakeoffLandingOrRoute = .negated ∧
      e .safeEmergencyExitAltitude = .negated ∧
      e .approvedByNationalProcedure = .negated) := by
  simp [art83CityOverflightModel, art83ExceptionsModel, LegalModel.literal, anyOf,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第八十四条明列的飞行中允许投掷物品的两项法定例外。 -/
@[legal_model, legal_non_action] inductive Art84ObjectDroppingException where
  | necessaryForFlightSafety
  | necessaryForRescueOrPublicInterestMission
  deriving DecidableEq, Repr

/-- 第八十四条：飞行中投掷物品两项例外范围模型。 -/
@[legal_model] def art84ExceptionsModel : LegalModel (List Art84ObjectDroppingException) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 84, "1"⟩
      "飞行中，民用航空器不得投掷物品；但是，有下列情形之一的除外：\n\n（一）飞行安全所必需；\n\n（二）执行救助任务或者符合社会公共利益的其他飞行任务所必需。")
    "列明飞行中禁止投掷物品的两项法定例外：飞行安全所必需，或执行救助任务及符合社会公共利益的其他飞行任务所必需。"
    "商业宣传抛撒等非公共利益投掷被明确排除。"
    [.necessaryForFlightSafety, .necessaryForRescueOrPublicInterestMission]

/-- 第八十四条两项例外词项映射。 -/
@[legal_model] def art84ExceptionsMapping :
    LegalModel.EnumerationMapping art84ExceptionsModel :=
  art84ExceptionsModel.mapAtoms
    [("飞行安全所必需", .necessaryForFlightSafety),
     ("执行救助任务或者符合社会公共利益的其他飞行任务所必需", .necessaryForRescueOrPublicInterestMission)]

/-- 第八十四条：飞行中投掷物品合法性判定。 -/
@[legal_model] def art84ObjectDroppingModel :
    LegalModel (FactStatus → FactStatus → (Art84ObjectDroppingException → FactStatus) → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 84, "1"⟩
      "飞行中，民用航空器不得投掷物品；但是，有下列情形之一的除外：\n\n（一）飞行安全所必需；\n\n（二）执行救助任务或者符合社会公共利益的其他飞行任务所必需。")
    "飞行中投掷物品须满足两项例外之一，否则构成违法。"
    "未处于飞行中或未投掷物品不触发本条。"
    (fun inFlight droppingObjects exceptionHolds =>
      (inFlight.and droppingObjects).not.or
        (anyOf (art84ExceptionsModel.expected.map exceptionHolds)))
    (externalFacts := ["是否处于飞行中、是否投掷物品、是否满足飞行安全必需或救助/社会公共利益任务必需。"])

/-- 第八十四条：飞行中禁抛物与两项例外全称充要条件。 -/
theorem art84_object_dropping_iff (fl drop : FactStatus)
    (e : Art84ObjectDroppingException → FactStatus) :
    (art84ObjectDroppingModel.expected fl drop e = .established ↔
      (fl = .negated ∨ drop = .negated) ∨
      e .necessaryForFlightSafety = .established ∨
      e .necessaryForRescueOrPublicInterestMission = .established) ∧
    (art84ObjectDroppingModel.expected fl drop e = .negated ↔
      fl = .established ∧ drop = .established ∧
      e .necessaryForFlightSafety = .negated ∧
      e .necessaryForRescueOrPublicInterestMission = .negated) := by
  simp [art84ObjectDroppingModel, art84ExceptionsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第八十五条第一、二款：飞入或飞出中国领空审批与有关部门采取必要制止措施权。
返回（进出领空行为合法，有关部门有权采取必要措施予以制止）。 -/
@[legal_model] def art85AirspaceBorderControlModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 85, "1"⟩ "民用航空器未经批准不得飞入或者飞出中华人民共和国领空。")
    "民用航空器进出中华人民共和国领空必须经批准；对未经批准正在飞入或飞出领空的，有关部门有权根据具体情况采取必要措施予以制止。"
    "两项输出互为精确逻辑对偶。"
    (fun enteringOrExitingPrcAirspace approved =>
      let lawful := enteringOrExitingPrcAirspace.not.or approved
      (lawful, enteringOrExitingPrcAirspace.and approved.not))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 85, "2"⟩
        "对未经批准正在飞入或者飞出中华人民共和国领空的民用航空器，有关部门有权根据具体情况采取必要措施，予以制止。")
        "第二款：有关部门对未经批准进出领空航空器的必要制止权。"])
    (externalFacts := ["是否正在飞入或飞出中华人民共和国领空、是否获得批准。"])

/-- 第八十五条：领空进出审批与必要制止权双输出全称充要条件。 -/
theorem art85_airspace_border_control_iff (io app : FactStatus) :
    ((art85AirspaceBorderControlModel.expected io app).1 = .established ↔
      io = .negated ∨ app = .established) ∧
    ((art85AirspaceBorderControlModel.expected io app).1 = .negated ↔
      io = .established ∧ app = .negated) ∧
    ((art85AirspaceBorderControlModel.expected io app).2 = .established ↔
      io = .established ∧ app = .negated) ∧
    ((art85AirspaceBorderControlModel.expected io app).2 = .negated ↔
      io = .negated ∨ app = .established) := by
  simp [art85AirspaceBorderControlModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.AirspaceAndFlightControl
