import CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-!
# 《中华人民共和国民用航空法》第三章：航空人员与机组（第 36–49、51 条；不含主分支既有第 50 条）

本模块基于 2025 年 12 月 27 日修订通过、2026 年 7 月 1 日施行的《中华人民共和国民用航空法》（`cn_05_024`），
对第三章第一节一般规定（第 36–41 条）及第二节机组（第 42–49 条、第 51 条，严格避开主分支已覆盖的第 50 条）
共 15 条进行纯内核三态建模与全称双向性质证明：
- 第 36–39 条：航空人员十类划分（空勤四类 + 地面六类）、乘务员训练合格证书与其他航空人员执照双轨准入及空勤+空管员体格检查合格证书前置门槛、飞行随身携证接受查验、定期/不定期考核与劳动保护健康管理；
- 第 40–41 条：驾驶员/维修人员/飞行签派员训练机构许可及按训练大纲施训、飞行模拟训练设备鉴定合格证；
- 第 42–49、51 条：机组构成与机长独立驾驶资格、机长操作与职权命令服从、飞行前必检与拒绝起飞权、飞行中管束/请求旅客协助及特殊情况处置、机组人员调整建议权、遇险处置与严格撤离顺序（旅客先离→未经许可机组不得擅离→机长最后离机）、事故报告、遇险报告与合理援助，以及单人驾驶员航空器适用机长规定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AviationPersonnelAndCrew

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Economic.CivilAviation.Part1Common

/-! ## 第三十六条至第四十一条：航空人员分类、持证体检、持续考核与训练机构设备 -/

/-- 第三十六条明列的全部十类航空人员（空勤四类 + 地面六类）。 -/
@[legal_model, legal_non_action] inductive Art36PersonnelRole where
  | pilot
  | flightEngineer
  | cabinAttendant
  | aviationSecurityOfficer
  | maintenancePersonnel
  | airTrafficController
  | flightDispatcher
  | aviationTelecomPersonnel
  | aeronauticalInfoPersonnel
  | aviationWeatherPersonnel
  deriving DecidableEq, Repr

/-- 第三十六条：十类航空人员范围模型。 -/
@[legal_model] def art36PersonnelRolesModel : LegalModel (List Art36PersonnelRole) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 36, "1"⟩
      "本法所称航空人员，是指下列从事民用航空活动的空勤人员和地面人员：\n\n（一）空勤人员，包括驾驶员、飞行机械员、乘务员、航空安全员；\n\n（二）地面人员，包括民用航空器维修人员、空中交通管制员、飞行签派员、航空电信人员、航空情报员、航空气象人员。")
    "完整列明四类空勤人员（驾驶员、飞行机械员、乘务员、航空安全员）及六类地面人员。"
    "作为第三十七、三十八条双轨发证与体检门槛的类型化基础。"
    [.pilot, .flightEngineer, .cabinAttendant, .aviationSecurityOfficer,
     .maintenancePersonnel, .airTrafficController, .flightDispatcher,
     .aviationTelecomPersonnel, .aeronauticalInfoPersonnel, .aviationWeatherPersonnel]

/-- 第三十六条十类航空人员词项映射。 -/
@[legal_model] def art36PersonnelRolesMapping :
    LegalModel.EnumerationMapping art36PersonnelRolesModel :=
  art36PersonnelRolesModel.mapAtoms
    [("驾驶员", .pilot), ("飞行机械员", .flightEngineer),
     ("乘务员", .cabinAttendant), ("航空安全员", .aviationSecurityOfficer),
     ("民用航空器维修人员", .maintenancePersonnel), ("空中交通管制员", .airTrafficController),
     ("飞行签派员", .flightDispatcher), ("航空电信人员", .aviationTelecomPersonnel),
     ("航空情报员", .aeronauticalInfoPersonnel), ("航空气象人员", .aviationWeatherPersonnel)]

/-- 第三十六条：判定角色是否属于空勤人员（`true` 为空勤，`false` 为地面人员）。 -/
@[legal_model] def art36IsFlightCrewModel : LegalModel (Art36PersonnelRole → Bool) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 36, "1"⟩
      "本法所称航空人员，是指下列从事民用航空活动的空勤人员和地面人员：\n\n（一）空勤人员，包括驾驶员、飞行机械员、乘务员、航空安全员；\n\n（二）地面人员，包括民用航空器维修人员、空中交通管制员、飞行签派员、航空电信人员、航空情报员、航空气象人员。")
    "精确区分空勤人员（驾驶员、飞行机械员、乘务员、航空安全员）与六类地面人员。"
    "全十类构成互斥完备划分。"
    (fun role =>
      match role with
      | .pilot | .flightEngineer | .cabinAttendant | .aviationSecurityOfficer => true
      | _ => false)

/-- 第三十六条：空勤人员四类与地面人员六类精确划分性质。 -/
theorem art36_is_flight_crew_iff (r : Art36PersonnelRole) :
    (art36IsFlightCrewModel.expected r = true ↔
      r = .pilot ∨ r = .flightEngineer ∨ r = .cabinAttendant ∨ r = .aviationSecurityOfficer) ∧
    (art36IsFlightCrewModel.expected r = false ↔
      r = .maintenancePersonnel ∨ r = .airTrafficController ∨ r = .flightDispatcher ∨
      r = .aviationTelecomPersonnel ∨ r = .aeronauticalInfoPersonnel ∨ r = .aviationWeatherPersonnel) := by
  cases r <;> decide

/-- 第三十七条第一、二款：航空人员双轨资格准入与空勤人员/空管员发证前体格检查前置程序事实。
显性区分当前持证状态（`medicalCheckByQualifiedUnit`、`holdsCaacMedicalCert` 等，仅用于评估当前持证组合）
与历史发证前事实（`medicalCertObtainedBeforeLicense`，仅用于评估第 37 条第 2 款发证前体检前置程序，不受当前证件状态变动回溯改写）。 -/
@[legal_model] structure Art37QualificationFacts where
  role : Art36PersonnelRole
  specializedTrainingCompleted : FactStatus
  examPassed : FactStatus
  holdsEnterpriseTrainingCert : FactStatus
  holdsCaacLicense : FactStatus
  /-- 当前体检状态：当前是否已接受符合国务院民用航空主管部门要求的体格检查单位的检查（仅用于当前持证组合）。 -/
  medicalCheckByQualifiedUnit : FactStatus
  /-- 当前持证状态：当前是否持有国务院民用航空主管部门颁发的体格检查合格证书（仅用于当前持证组合，不改写既往发证前程序结论）。 -/
  holdsCaacMedicalCert : FactStatus
  /-- 第 37 条第 2 款历史发证前事实：在取得执照或者训练合格证书前是否已接受符合民航主管部门要求的体检单位检查并取得体检合格证书
  （`.established` = 按时先于取证完成；`.negated` = 事后补办或发证前未取得；`.undetermined` = 历史顺序或取证前事实待核）。 -/
  medicalCertObtainedBeforeLicense : FactStatus

/-- 第三十七条输出：分别刻画是否属五类须体检人员、当前持证组合状态，以及第 37 条第 2 款发证前体检前置程序历史合规状态。
注意：将当前持证组合与发证前历史程序彻底解耦，当前体检合格证书状态变更不会回溯改写发证前历史程序结论，且不据此推断已发执照或训练合格证书的效力。 -/
@[legal_model] structure Art37Outcome where
  needsMedical : Bool
  currentCertificatesHeld : FactStatus
  preLicensingMedicalProcedureCompliant : FactStatus

/-- 第三十七条：分别评估（1）是否须持体检合格证；（2）当前训练考核与持证组合状态；
（3）第 2 款发证前体检前置程序历史合规状态（直接依据发证前历史事实字段核验，不混入当前持证状态，显性区分按时完成、事后补办与顺序待核，不推断已发执照效力）。 -/
@[legal_model] def art37PersonnelQualificationModel :
    LegalModel (Art37QualificationFacts → Art37Outcome) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 37, "1"⟩
      "乘务员应当接受专门训练，取得公共航空运输企业颁发的训练合格证书，其他航空人员应当接受专门训练，经考核合格，取得国务院民用航空主管部门颁发的执照，方可履行相应的工作职责。")
    "乘务员须接受专门训练并取得公共航空运输企业颁发的训练合格证书；其余九类航空人员须专门训练、考核合格并取得民航主管部门执照；四类空勤人员与空中交通管制员在取得执照或训练合格证书前，还须经符合要求的体检单位检查并取得民航主管部门体检合格证书。"
    "将当前持证组合（`currentCertificatesHeld`）与第 2 款发证前历史前置程序（`preLicensingMedicalProcedureCompliant`）严格解耦：前者依据当前训练、考核、执照/训练合格证与当前体检持证状态判定，后者直接依据发证前历史事实字段 `medicalCertObtainedBeforeLicense` 判定，不受当前体检合格证状态（待核、失效或未持有）回溯改写，且不推断已发执照的效力。"
    (fun f =>
      let needsMedical :=
        art36IsFlightCrewModel.expected f.role || (f.role == .airTrafficController)
      let certTrack :=
        match f.role with
        | .cabinAttendant =>
          f.specializedTrainingCompleted.and f.holdsEnterpriseTrainingCert
        | _ =>
          f.specializedTrainingCompleted.and (f.examPassed.and f.holdsCaacLicense)
      let medicalCurrentTrack :=
        if needsMedical then f.medicalCheckByQualifiedUnit.and f.holdsCaacMedicalCert
        else .established
      let preLicensingMedical :=
        if needsMedical then f.medicalCertObtainedBeforeLicense
        else .established
      { needsMedical := needsMedical
        currentCertificatesHeld := certTrack.and medicalCurrentTrack
        preLicensingMedicalProcedureCompliant := preLicensingMedical })
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 37, "2"⟩
        "空勤人员和空中交通管制员在取得执照或者训练合格证书前，还应当接受符合国务院民用航空主管部门要求的体格检查单位的检查，并取得国务院民用航空主管部门颁发的体格检查合格证书。")
        "第二款：空勤人员与空中交通管制员取证前须经合格体检并取得体检合格证书。"])
    (externalFacts := ["航空人员角色、当前专门训练/考核/企业训练合格证或民航执照/当前体检单位检查与体检合格证状态，以及历史发证前是否已在取得执照或训练合格证书前完成合规体检并取得体检合格证书。"])

/-- 第三十七条：双轨当前持证组合、五类发证前历史前置程序全称充要条件，以及历史程序结论对任意当前持证状态变更的严格不变性。 -/
theorem art37_personnel_qualification_iff (f : Art37QualificationFacts) :
    let r := art37PersonnelQualificationModel.expected f
    (r.needsMedical = true ↔
      f.role = .pilot ∨ f.role = .flightEngineer ∨ f.role = .cabinAttendant ∨
      f.role = .aviationSecurityOfficer ∨ f.role = .airTrafficController) ∧
    (r.currentCertificatesHeld = .established ↔
      f.specializedTrainingCompleted = .established ∧
      (match f.role with
       | .cabinAttendant =>
         f.holdsEnterpriseTrainingCert = .established ∧
         f.medicalCheckByQualifiedUnit = .established ∧ f.holdsCaacMedicalCert = .established
       | .pilot | .flightEngineer | .aviationSecurityOfficer | .airTrafficController =>
         f.examPassed = .established ∧ f.holdsCaacLicense = .established ∧
         f.medicalCheckByQualifiedUnit = .established ∧ f.holdsCaacMedicalCert = .established
       | _ =>
         f.examPassed = .established ∧ f.holdsCaacLicense = .established)) ∧
    (r.currentCertificatesHeld = .negated ↔
      f.specializedTrainingCompleted = .negated ∨
      (match f.role with
       | .cabinAttendant =>
         f.holdsEnterpriseTrainingCert = .negated ∨
         f.medicalCheckByQualifiedUnit = .negated ∨ f.holdsCaacMedicalCert = .negated
       | .pilot | .flightEngineer | .aviationSecurityOfficer | .airTrafficController =>
         f.examPassed = .negated ∨ f.holdsCaacLicense = .negated ∨
         f.medicalCheckByQualifiedUnit = .negated ∨ f.holdsCaacMedicalCert = .negated
       | _ =>
         f.examPassed = .negated ∨ f.holdsCaacLicense = .negated)) ∧
    (r.preLicensingMedicalProcedureCompliant = .established ↔
      match f.role with
      | .pilot | .flightEngineer | .cabinAttendant | .aviationSecurityOfficer | .airTrafficController =>
        f.medicalCertObtainedBeforeLicense = .established
      | _ => True) ∧
    (r.preLicensingMedicalProcedureCompliant = .negated ↔
      match f.role with
      | .pilot | .flightEngineer | .cabinAttendant | .aviationSecurityOfficer | .airTrafficController =>
        f.medicalCertObtainedBeforeLicense = .negated
      | _ => False) ∧
    (∀ (tr ex ec lic curCheck curMed : FactStatus),
      (art37PersonnelQualificationModel.expected
        { f with specializedTrainingCompleted := tr, examPassed := ex,
                 holdsEnterpriseTrainingCert := ec, holdsCaacLicense := lic,
                 medicalCheckByQualifiedUnit := curCheck,
                 holdsCaacMedicalCert := curMed }).preLicensingMedicalProcedureCompliant =
      r.preLicensingMedicalProcedureCompliant) := by
  cases h : f.role <;>
    simp [art37PersonnelQualificationModel, art36IsFlightCrewModel, LegalModel.literal, h,
      and_est_iff, and_neg_iff, and_assoc, or_assoc]

/-- 第三十七条第 2 款发证前体检先后顺序回归与当前/历史解耦定理：
1. 按时取证且当前双证齐全：两项输出均成立；
2. 仅将当前持体检合格证改为待核（`.undetermined`）或已不持有（`.negated`），既往发证前档案不变：
   `currentCertificatesHeld` 分别转为 `.undetermined`/`.negated`，而 `preLicensingMedicalProcedureCompliant` 保持 `.established` 不被回溯改写；
3. 事后补办（`.negated`）与历史次序未知（`.undetermined`）完整保留；
4. 同步验证乘务员迟办与非体检地面人员分流。 -/
theorem art37_pre_licensing_medical_order_regression :
    let pilotOnTime : Art37QualificationFacts :=
      ⟨.pilot, .established, .established, .negated, .established,
       .established, .established, .established⟩
    let pilotCurrentMedUnknown : Art37QualificationFacts :=
      { pilotOnTime with holdsCaacMedicalCert := .undetermined }
    let pilotCurrentMedLost : Art37QualificationFacts :=
      { pilotOnTime with holdsCaacMedicalCert := .negated }
    let pilotCurrentBothLost : Art37QualificationFacts :=
      { pilotOnTime with medicalCheckByQualifiedUnit := .negated, holdsCaacMedicalCert := .negated }
    let pilotLate : Art37QualificationFacts :=
      { pilotOnTime with medicalCertObtainedBeforeLicense := .negated }
    let pilotOrderUnknown : Art37QualificationFacts :=
      { pilotOnTime with medicalCertObtainedBeforeLicense := .undetermined }
    let cabinLate : Art37QualificationFacts :=
      ⟨.cabinAttendant, .established, .negated, .established, .negated,
       .established, .established, .negated⟩
    let maintainerNoMedicalReq : Art37QualificationFacts :=
      ⟨.maintenancePersonnel, .established, .established, .negated, .established,
       .negated, .negated, .negated⟩
    (art37PersonnelQualificationModel.expected pilotOnTime).currentCertificatesHeld = .established ∧
    (art37PersonnelQualificationModel.expected pilotOnTime).preLicensingMedicalProcedureCompliant = .established ∧
    (art37PersonnelQualificationModel.expected pilotCurrentMedUnknown).currentCertificatesHeld = .undetermined ∧
    (art37PersonnelQualificationModel.expected pilotCurrentMedUnknown).preLicensingMedicalProcedureCompliant = .established ∧
    (art37PersonnelQualificationModel.expected pilotCurrentMedLost).currentCertificatesHeld = .negated ∧
    (art37PersonnelQualificationModel.expected pilotCurrentMedLost).preLicensingMedicalProcedureCompliant = .established ∧
    (art37PersonnelQualificationModel.expected pilotCurrentBothLost).currentCertificatesHeld = .negated ∧
    (art37PersonnelQualificationModel.expected pilotCurrentBothLost).preLicensingMedicalProcedureCompliant = .established ∧
    (art37PersonnelQualificationModel.expected pilotLate).currentCertificatesHeld = .established ∧
    (art37PersonnelQualificationModel.expected pilotLate).preLicensingMedicalProcedureCompliant = .negated ∧
    (art37PersonnelQualificationModel.expected pilotOrderUnknown).currentCertificatesHeld = .established ∧
    (art37PersonnelQualificationModel.expected pilotOrderUnknown).preLicensingMedicalProcedureCompliant = .undetermined ∧
    (art37PersonnelQualificationModel.expected cabinLate).currentCertificatesHeld = .established ∧
    (art37PersonnelQualificationModel.expected cabinLate).preLicensingMedicalProcedureCompliant = .negated ∧
    (art37PersonnelQualificationModel.expected maintainerNoMedicalReq).needsMedical = false ∧
    (art37PersonnelQualificationModel.expected maintainerNoMedicalReq).currentCertificatesHeld = .established ∧
    (art37PersonnelQualificationModel.expected maintainerNoMedicalReq).preLicensingMedicalProcedureCompliant = .established := by
  decide

/-- 第三十八条明列的四类从事飞行活动时负有随身携证义务的空勤人员。 -/
@[legal_model, legal_non_action] inductive Art38FlightCarryRole where
  | pilot
  | flightEngineer
  | aviationSecurityOfficer
  | cabinAttendant
  deriving DecidableEq, Repr

/-- 第三十八条：飞行活动随身携证主体范围模型。 -/
@[legal_model] def art38CarryRolesModel : LegalModel (List Art38FlightCarryRole) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 38, "1"⟩
      "从事飞行活动时，驾驶员、飞行机械员和航空安全员应当携带执照和体格检查合格证书，乘务员应当携带训练合格证书和体格检查合格证书，并接受国务院民用航空主管部门的查验。")
    "列明飞行中须随身携证并接受查验的四类空勤人员及其对应携证组合。"
    "前三类携执照加体检合格证，乘务员携训练合格证加体检合格证。"
    [.pilot, .flightEngineer, .aviationSecurityOfficer, .cabinAttendant]

/-- 第三十八条四类空勤携证主体词项映射。 -/
@[legal_model] def art38CarryRolesMapping :
    LegalModel.EnumerationMapping art38CarryRolesModel :=
  art38CarryRolesModel.mapAtoms
    [("驾驶员", .pilot), ("飞行机械员", .flightEngineer),
     ("航空安全员", .aviationSecurityOfficer), ("乘务员", .cabinAttendant)]

/-- 第三十八条：飞行活动随身携带证件与接受查验合规判定。 -/
@[legal_model] def art38CarryCertificatesModel :
    LegalModel (Art38FlightCarryRole → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 38, "1"⟩
      "从事飞行活动时，驾驶员、飞行机械员和航空安全员应当携带执照和体格检查合格证书，乘务员应当携带训练合格证书和体格检查合格证书，并接受国务院民用航空主管部门的查验。")
    "从事飞行活动时，须按角色携带法定证件组并接受国务院民用航空主管部门查验。"
    "非从事飞行活动时不触发本条随身携带义务。"
    (fun role engagedInFlight carriesLicense carriesTrainingCert carriesMedicalCert acceptsInspection =>
      let docsOk :=
        match role with
        | .cabinAttendant => carriesTrainingCert.and carriesMedicalCert
        | _ => carriesLicense.and carriesMedicalCert
      engagedInFlight.not.or (docsOk.and acceptsInspection))
    (externalFacts := ["空勤角色、是否从事飞行活动、是否携带执照、是否携带训练合格证书、是否携带体检合格证书、是否接受查验。"])

/-- 第三十八条：飞行随身携证与接受查验全称充要条件。 -/
theorem art38_carry_certificates_iff (r : Art38FlightCarryRole)
    (fly lic trn med insp : FactStatus) :
    (art38CarryCertificatesModel.expected r fly lic trn med insp = .established ↔
      fly = .negated ∨
      ((match r with | .cabinAttendant => trn = .established | _ => lic = .established) ∧
       med = .established ∧ insp = .established)) ∧
    (art38CarryCertificatesModel.expected r fly lic trn med insp = .negated ↔
      fly = .established ∧
      ((match r with | .cabinAttendant => trn = .negated | _ => lic = .negated) ∨
       med = .negated ∨ insp = .negated)) := by
  cases r <;>
    simp [art38CarryCertificatesModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第三十九条第一、二款：航空人员继续履职考核合规与所属单位劳动保护健康管理保障义务。
返回（可继续履行相应工作职责，所属单位劳动保护与健康管理合规）。 -/
@[legal_model] def art39RecurrentCheckAndWelfareModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 39, "1"⟩
      "航空人员应当按照国务院民用航空主管部门的规定接受训练以及定期或者不定期的检查、考核，检查、考核合格后方可继续履行相应的工作职责。")
    "航空人员须按规定接受训练及定期/不定期检查考核并合格方可继续履职；所属单位须建立完善劳动保护与健康管理制度以保障身心状态。"
    "两项输出区分航空人员继续履职资格与所属单位制度保障义务。"
    (fun completedRequiredTraining passedChecksAndAssessments laborProtectionSystem healthMgmtSystem =>
      (completedRequiredTraining.and passedChecksAndAssessments,
       laborProtectionSystem.and healthMgmtSystem))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 39, "2"⟩
        "航空人员所属单位应当按照规定建立完善的航空人员劳动保护、健康管理制度，为航空人员保持良好的身体和心理状态提供保障。")
        "第二款：所属单位劳动保护与健康管理制度义务。"])
    (externalFacts := ["是否按规定接受训练、定期或不定期检查考核是否合格、所属单位是否建立完善劳动保护制度、是否建立完善健康管理制度。"])

/-- 第三十九条：继续履职考核与所属单位保障双输出全称充要条件。 -/
theorem art39_recurrent_check_and_welfare_iff (trn pass lab hlth : FactStatus) :
    ((art39RecurrentCheckAndWelfareModel.expected trn pass lab hlth).1 = .established ↔
      trn = .established ∧ pass = .established) ∧
    ((art39RecurrentCheckAndWelfareModel.expected trn pass lab hlth).1 = .negated ↔
      trn = .negated ∨ pass = .negated) ∧
    ((art39RecurrentCheckAndWelfareModel.expected trn pass lab hlth).2 = .established ↔
      lab = .established ∧ hlth = .established) ∧
    ((art39RecurrentCheckAndWelfareModel.expected trn pass lab hlth).2 = .negated ↔
      lab = .negated ∨ hlth = .negated) := by
  simp [art39RecurrentCheckAndWelfareModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十条明列的三类受许可训练机构管辖的航空人员培训对象。 -/
@[legal_model, legal_non_action] inductive Art40TrainedPersonnelKind where
  | pilot
  | maintenancePersonnel
  | flightDispatcher
  deriving DecidableEq, Repr

/-- 第四十条：训练机构许可对象范围模型。 -/
@[legal_model] def art40TrainedKindsModel : LegalModel (List Art40TrainedPersonnelKind) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 40, "1"⟩
      "为民用航空器驾驶员、维修人员、飞行签派员提供执照及资格训练的机构，应当按照国务院民用航空主管部门的规定申请取得相应许可证书，并在许可的范围内按照训练大纲实施训练。")
    "列明为驾驶员、维修人员、飞行签派员提供执照及资格训练的机构须持证并在许可范围内按训练大纲施训。"
    "精确限定于此三类航空人员的执照及资格训练机构。"
    [.pilot, .maintenancePersonnel, .flightDispatcher]

/-- 第四十条三类培训对象词项映射。 -/
@[legal_model] def art40TrainedKindsMapping :
    LegalModel.EnumerationMapping art40TrainedKindsModel :=
  art40TrainedKindsModel.mapAtoms
    [("民用航空器驾驶员", .pilot), ("维修人员", .maintenancePersonnel), ("飞行签派员", .flightDispatcher)]

/-- 第四十条：航空人员训练机构许可与按大纲施训合规判定。 -/
@[legal_model] def art40TrainingOrganizationModel :
    LegalModel ((Art40TrainedPersonnelKind → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 40, "1"⟩
      "为民用航空器驾驶员、维修人员、飞行签派员提供执照及资格训练的机构，应当按照国务院民用航空主管部门的规定申请取得相应许可证书，并在许可的范围内按照训练大纲实施训练。")
    "为三类对象任一提供执照及资格训练的机构，必须取得相应许可证书、在许可范围内开展且按训练大纲实施。"
    "三项合规要件强克莱尼合取，缺一即违规。"
    (fun trainsKind holdsLicense withinScope followsSyllabus =>
      let inScope := anyOf (art40TrainedKindsModel.expected.map trainsKind)
      inScope.not.or (holdsLicense.and (withinScope.and followsSyllabus)))
    (externalFacts := ["是否为驾驶员/维修人员/飞行签派员提供执照及资格训练、是否取得相应许可证书、是否在许可范围内、是否按训练大纲实施。"])

/-- 第四十条：训练机构许可与按大纲施训全称充要条件。 -/
theorem art40_training_organization_iff (k : Art40TrainedPersonnelKind → FactStatus)
    (lic scope syl : FactStatus) :
    (art40TrainingOrganizationModel.expected k lic scope syl = .established ↔
      (k .pilot = .negated ∧ k .maintenancePersonnel = .negated ∧ k .flightDispatcher = .negated) ∨
      (lic = .established ∧ scope = .established ∧ syl = .established)) ∧
    (art40TrainingOrganizationModel.expected k lic scope syl = .negated ↔
      (k .pilot = .established ∨ k .maintenancePersonnel = .established ∨ k .flightDispatcher = .established) ∧
      (lic = .negated ∨ scope = .negated ∨ syl = .negated)) := by
  simp [art40TrainingOrganizationModel, art40TrainedKindsModel, LegalModel.literal, anyOf,
    and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第四十一条：飞行模拟训练设备鉴定与投入使用准入判定。 -/
@[legal_model] def art41FlightSimulatorModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 41, "1"⟩
      "用于满足民用航空器驾驶员训练、考试或者检查要求的飞行模拟训练设备，应当通过国务院民用航空主管部门的鉴定，取得飞行模拟训练设备合格证书，方可投入使用。")
    "用于满足驾驶员训练、考试或检查要求的飞行模拟训练设备，须经国务院民航主管部门鉴定并取得合格证书方可投入使用。"
    "非用于驾驶员训练考试检查要求的设备不触发本条准入门槛。"
    (fun usedForPilotReq passedCaacQualification holdsSimulatorCert =>
      usedForPilotReq.not.or (passedCaacQualification.and holdsSimulatorCert))
    (externalFacts := ["是否用于满足驾驶员训练/考试/检查要求、是否通过民航主管部门鉴定、是否取得飞行模拟训练设备合格证书。"])

/-- 第四十一条：飞行模拟训练设备鉴定准入全称充要条件。 -/
theorem art41_flight_simulator_iff (used qual cert : FactStatus) :
    (art41FlightSimulatorModel.expected used qual cert = .established ↔
      used = .negated ∨ (qual = .established ∧ cert = .established)) ∧
    (art41FlightSimulatorModel.expected used qual cert = .negated ↔
      used = .established ∧ (qual = .negated ∨ cert = .negated)) := by
  simp [art41FlightSimulatorModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第四十二条至第四十九条、第五十一条：机组与机长职权（不含第 50 条） -/

/-- 第四十二条第一、二款：机组构成、机长独立驾驶资格与人员数额合规判定。 -/
@[legal_model] def art42CrewCompositionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 42, "1"⟩
      "民用航空器机组由机长和其他空勤人员组成。机长应当由具有独立驾驶该型号民用航空器的技术和经验的驾驶员担任。")
    "机长须由具备独立驾驶该型号民用航空器技术与经验的驾驶员担任，且机组组成和人员数额须符合民航主管部门规定。"
    "四要件合取，缺一即不符合法定机组构成要求。"
    (fun captainIsPilot hasTypeIndependentSkill hasTypeIndependentExperience crewCompositionAndCountCompliant =>
      captainIsPilot.and
        (hasTypeIndependentSkill.and (hasTypeIndependentExperience.and crewCompositionAndCountCompliant)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 42, "2"⟩ "机组的组成和人员数额，应当符合国务院民用航空主管部门的规定。")
        "第二款：机组组成和人员数额须符合民航主管部门规定。"])
    (externalFacts := ["机长是否驾驶员、是否具有独立驾驶该型号技术、是否具有相应经验、机组组成及人数是否符合规定。"])

/-- 第四十二条：机组构成与机长适格全称充要条件。 -/
theorem art42_crew_composition_iff (pil skill exp comp : FactStatus) :
    (art42CrewCompositionModel.expected pil skill exp comp = .established ↔
      pil = .established ∧ skill = .established ∧ exp = .established ∧ comp = .established) ∧
    (art42CrewCompositionModel.expected pil skill exp comp = .negated ↔
      pil = .negated ∨ skill = .negated ∨ exp = .negated ∨ comp = .negated) := by
  simp [art42CrewCompositionModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十三条第一、二款：机长操作安全责任与机上人员服从职权命令义务。
返回（机长安全履职合规，机上人员负有执行机长命令的法定义务）。 -/
@[legal_model] def art43CaptainAuthorityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 43, "1"⟩
      "民用航空器的操作由机长负责，机长应当严格履行职责，保护民用航空器及其所载人员和财产的安全。")
    "机长负责航空器操作并保护航空器及所载人财安全；机长在其职权范围内发布的命令，航空器所载人员都应当执行。"
    "超出机长职权范围发布的命令不触发第二款强制服从义务。"
    (fun captainStrictlyPerformsDuty protectsAircraftPersonsProperty orderWithinAuthority personOnboard =>
      (captainStrictlyPerformsDuty.and protectsAircraftPersonsProperty,
       orderWithinAuthority.and personOnboard))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 43, "2"⟩ "机长在其职权范围内发布的命令，民用航空器所载人员都应当执行。")
        "第二款：机长职权范围内命令的普遍执行义务。"])
    (externalFacts := ["机长是否严格履行职责、是否保护航空器及人财安全、命令是否在机长职权范围内、相对人是否系航空器所载人员。"])

/-- 第四十三条：机长职责与所载人员服从命令双输出全称充要条件。 -/
theorem art43_captain_authority_iff (duty prot auth onb : FactStatus) :
    ((art43CaptainAuthorityModel.expected duty prot auth onb).1 = .established ↔
      duty = .established ∧ prot = .established) ∧
    ((art43CaptainAuthorityModel.expected duty prot auth onb).1 = .negated ↔
      duty = .negated ∨ prot = .negated) ∧
    ((art43CaptainAuthorityModel.expected duty prot auth onb).2 = .established ↔
      auth = .established ∧ onb = .established) ∧
    ((art43CaptainAuthorityModel.expected duty prot auth onb).2 = .negated ↔
      auth = .negated ∨ onb = .negated) := by
  simp [art43CaptainAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十四条第一、二款：飞行前必检放行禁令与机长拒绝起飞权。
返回（满足起飞前必检放行条件，机长有权拒绝起飞）。 -/
@[legal_model] def art44PreflightCheckAndRefusalModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 44, "1"⟩ "飞行前，机长应当对民用航空器实施必要的检查；未经检查，不得起飞。")
    "飞行前未经机长实施必要检查不得起飞；机长发现航空器、机场或气象等条件不符合规定且不能保证飞行安全的，有权拒绝起飞。"
    "两项输出区分起飞前置必检与安全不符合条件时的拒绝起飞权。"
    (fun preflightChecked conditionsNonCompliant cannotGuaranteeSafety =>
      (preflightChecked, conditionsNonCompliant.and cannotGuaranteeSafety))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 44, "2"⟩
        "机长发现民用航空器、机场、气象条件等不符合规定，不能保证飞行安全的，有权拒绝起飞。")
        "第二款：条件不符且不能保证飞行安全时，机长有权拒绝起飞。"])
    (externalFacts := ["飞行前机长是否实施必要检查、航空器/机场/气象等条件是否不符合规定、是否不能保证飞行安全。"])

/-- 第四十四条：起飞前必检与拒绝起飞权双输出全称充要条件。 -/
theorem art44_preflight_check_and_refusal_iff (chk nonc unsafeCond : FactStatus) :
    ((art44PreflightCheckAndRefusalModel.expected chk nonc unsafeCond).1 = .established ↔
      chk = .established) ∧
    ((art44PreflightCheckAndRefusalModel.expected chk nonc unsafeCond).1 = .negated ↔
      chk = .negated) ∧
    ((art44PreflightCheckAndRefusalModel.expected chk nonc unsafeCond).2 = .established ↔
      nonc = .established ∧ unsafeCond = .established) ∧
    ((art44PreflightCheckAndRefusalModel.expected chk nonc unsafeCond).2 = .negated ↔
      nonc = .negated ∨ unsafeCond = .negated) := by
  simp [art44PreflightCheckAndRefusalModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十五条第一、二款：飞行中安全管束与旅客协助授权、特殊情况对航空器作出处置权。
返回（有权采取含必要管束的合理措施，有权请求或授权旅客协助，有权对航空器作出处置）。 -/
@[legal_model] def art45InFlightPowersModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 45, "1"⟩
      "飞行中，对于任何破坏民用航空器、扰乱民用航空器内秩序、危害民用航空器所载人员或者财产安全以及其他危及飞行安全的行为，在保证安全的前提下，机长有权采取包括必要的管束措施在内的合理措施，必要时可以请求或者授权旅客提供协助。")
    "飞行中遇危及飞行安全等行为，在保证安全前提下机长有权采取合理措施（含必要管束），必要时可请求或授权旅客协助；遇特殊情况为保安全有权对航空器作出处置。"
    "三项输出严格以“飞行中”与“保证安全”为前置要件。"
    (fun inFlight disruptiveOrEndangeringAct safetyEnsured passengerAssistNeeded
         specialCircumstance forAircraftAndOccupantSafety =>
      let restraintPower := inFlight.and (disruptiveOrEndangeringAct.and safetyEnsured)
      let passengerAssistPower := restraintPower.and passengerAssistNeeded
      let aircraftDisposalPower :=
        inFlight.and (specialCircumstance.and forAircraftAndOccupantSafety)
      (restraintPower, passengerAssistPower, aircraftDisposalPower))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 45, "2"⟩
        "飞行中，遇到特殊情况时，为保证民用航空器及其所载人员的安全，机长有权对民用航空器作出处置。")
        "第二款：飞行中遇特殊情况为保安全对航空器作出处置的职权。"])
    (externalFacts := ["是否处于飞行中、是否存在危及飞行安全等行为、是否保证安全前提、是否必要请求旅客协助、是否遇特殊情况、是否为保证航空器及所载人员安全。"])

/-- 第四十五条：飞行中管束、旅客协助与特殊情况处置三输出全称充要条件。 -/
theorem art45_in_flight_powers_iff (fl act safe need spec prot : FactStatus) :
    ((art45InFlightPowersModel.expected fl act safe need spec prot).1 = .established ↔
      fl = .established ∧ act = .established ∧ safe = .established) ∧
    ((art45InFlightPowersModel.expected fl act safe need spec prot).1 = .negated ↔
      fl = .negated ∨ act = .negated ∨ safe = .negated) ∧
    ((art45InFlightPowersModel.expected fl act safe need spec prot).2.1 = .established ↔
      fl = .established ∧ act = .established ∧ safe = .established ∧ need = .established) ∧
    ((art45InFlightPowersModel.expected fl act safe need spec prot).2.1 = .negated ↔
      fl = .negated ∨ act = .negated ∨ safe = .negated ∨ need = .negated) ∧
    ((art45InFlightPowersModel.expected fl act safe need spec prot).2.2 = .established ↔
      fl = .established ∧ spec = .established ∧ prot = .established) ∧
    ((art45InFlightPowersModel.expected fl act safe need spec prot).2.2 = .negated ↔
      fl = .negated ∨ spec = .negated ∨ prot = .negated) := by
  simp [art45InFlightPowersModel, LegalModel.literal, and_est_iff, and_neg_iff,
    and_assoc, or_assoc]

/-- 第四十六条：机长发现机组人员不适宜执行飞行任务时提出调整的权利。 -/
@[legal_model] def art46CrewAdjustmentModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 46, "1"⟩
      "机长发现机组人员不适宜执行飞行任务的，为保证飞行安全，有权提出调整。")
    "机长发现机组人员不适宜执行飞行任务且系为保证飞行安全的，有权提出调整。"
    "两项要件同时成立即触发机长调整建议权。"
    (fun crewMemberUnfit forFlightSafety => crewMemberUnfit.and forFlightSafety)
    (externalFacts := ["机长是否发现机组人员不适宜执行飞行任务、提出调整是否出于保证飞行安全目的。"])

/-- 第四十六条：机组人员调整权全称充要条件。 -/
theorem art46_crew_adjustment_iff (unfit safe : FactStatus) :
    (art46CrewAdjustmentModel.expected unfit safe = .established ↔
      unfit = .established ∧ safe = .established) ∧
    (art46CrewAdjustmentModel.expected unfit safe = .negated ↔
      unfit = .negated ∨ safe = .negated) := by
  simp [art46CrewAdjustmentModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四十七条：遇险处置权与紧急撤离严格顺位（旅客先离→未经机长允许机组不得擅离→机长最后离机）。
输入：（航空器遇险，须紧急撤离，首先组织旅客安全离开，机组离开是否经机长允许，机长是否最后离开）。
返回（机长享有采取一切必要措施并指挥抢救权，紧急撤离全顺位合规）。 -/
@[legal_model] def art47DistressEvacuationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 47, "1"⟩
      "民用航空器遇险时，机长有权采取一切必要措施，并指挥机组人员和民用航空器上其他人员采取抢救措施。在必须撤离遇险民用航空器的紧急情况下，机长应当采取措施，首先组织旅客安全离开民用航空器；未经机长允许，机组人员不得擅自离开民用航空器；机长应当最后离开民用航空器。")
    "航空器遇险时，机长有权采取一切必要措施并指挥抢救；必须撤离的紧急情况下，须同时遵守旅客优先撤离、机组未经允许不得擅离、机长最后离机三项严格顺位义务。"
    "三项紧急撤离义务任一违背即导致第二输出否定。"
    (fun inDistress evacuationRequired passengersEvacuatedFirst crewLeftOnlyWithPermission captainLeavesLast =>
      let evacCompliance :=
        (inDistress.and evacuationRequired).not.or
          (passengersEvacuatedFirst.and (crewLeftOnlyWithPermission.and captainLeavesLast))
      (inDistress, evacCompliance))
    (externalFacts := ["民用航空器是否遇险、是否处于必须撤离的紧急情况、是否首先组织旅客安全离开、机组是否未经允许擅离、机长是否最后离开。"])

/-- 第四十七条：遇险指挥权与紧急撤离三项顺位全称充要条件。 -/
theorem art47_distress_evacuation_iff (dist req pax perm last : FactStatus) :
    ((art47DistressEvacuationModel.expected dist req pax perm last).1 = .established ↔
      dist = .established) ∧
    ((art47DistressEvacuationModel.expected dist req pax perm last).1 = .negated ↔
      dist = .negated) ∧
    ((art47DistressEvacuationModel.expected dist req pax perm last).2 = .established ↔
      (dist = .negated ∨ req = .negated) ∨
      (pax = .established ∧ perm = .established ∧ last = .established)) ∧
    ((art47DistressEvacuationModel.expected dist req pax perm last).2 = .negated ↔
      dist = .established ∧ req = .established ∧
      (pax = .negated ∨ perm = .negated ∨ last = .negated)) := by
  simp [art47DistressEvacuationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第四十八条：事故及时如实报告义务（直接报告或通过空管单位向国务院民航主管部门报告）。 -/
@[legal_model] def art48AccidentReportModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 48, "1"⟩
      "民用航空器发生事故，机长应当直接或者通过空中交通管制单位，将事故情况及时、如实报告国务院民用航空主管部门。")
    "民用航空器发生事故时，机长须直接或通过空中交通管制单位向国务院民用航空主管部门及时、如实报告。"
    "报告渠道（直接或经空管）二择其一，及时性与如实性须同时满足。"
    (fun accidentOccurred reportedDirectlyToCaac reportedViaAtcToCaac timely truthful =>
      accidentOccurred.not.or
        ((reportedDirectlyToCaac.or reportedViaAtcToCaac).and (timely.and truthful)))
    (externalFacts := ["是否发生事故、是否直接向民航主管部门报告、是否通过空管单位报告、是否及时、是否如实。"])

/-- 第四十八条：事故双通道及时如实报告全称充要条件。 -/
theorem art48_accident_report_iff (acc dir atc tim tru : FactStatus) :
    (art48AccidentReportModel.expected acc dir atc tim tru = .established ↔
      acc = .negated ∨ ((dir = .established ∨ atc = .established) ∧ tim = .established ∧ tru = .established)) ∧
    (art48AccidentReportModel.expected acc dir atc tim tru = .negated ↔
      acc = .established ∧ ((dir = .negated ∧ atc = .negated) ∨ tim = .negated ∨ tru = .negated)) := by
  simp [art48AccidentReportModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第四十九条：收到遇险信号或发现遇险船舶/航空器时的报告与合理援助义务。 -/
@[legal_model] def art49DistressAidModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 49, "1"⟩
      "机长收到船舶或者其他航空器的遇险信号，或者发现遇险的船舶、航空器及其人员，应当将遇险情况及时报告就近的空中交通管制单位并给予可能的合理的援助。")
    "机长收到遇险信号或发现遇险船舶/航空器及其人员时，须及时报告就近空中交通管制单位并给予可能的合理援助。"
    "触发事由二择其一，报告与援助两项义务并列合取。"
    (fun receivedDistressSignal discoveredDistressedCraftOrPersons timelyReportedNearestAtc gavePossibleReasonableAid =>
      (receivedDistressSignal.or discoveredDistressedCraftOrPersons).not.or
        (timelyReportedNearestAtc.and gavePossibleReasonableAid))
    (externalFacts := ["是否收到船舶或其他航空器遇险信号、是否发现遇险船舶航空器及其人员、是否及时报告就近空管单位、是否给予可能合理的援助。"])

/-- 第四十九条：遇险报告与合理援助全称充要条件。 -/
theorem art49_distress_aid_iff (sig disc rep aid : FactStatus) :
    (art49DistressAidModel.expected sig disc rep aid = .established ↔
      (sig = .negated ∧ disc = .negated) ∨ (rep = .established ∧ aid = .established)) ∧
    (art49DistressAidModel.expected sig disc rep aid = .negated ↔
      (sig = .established ∨ disc = .established) ∧ (rep = .negated ∨ aid = .negated)) := by
  simp [art49DistressAidModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第五十一条：单人驾驶员航空器直接适用本节关于机长的全部规定（注：第 50 条由主分支既有模块覆盖，本批次严格互斥不重复建模）。 -/
@[legal_model] def art51SinglePilotCaptainRulesModel :
    LegalModel (Option Nat → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_05_024", "2026-07-01", .ordinary 51, "1"⟩
      "只有一名驾驶员，不需配备其他空勤人员的民用航空器，本节对机长的规定，适用于该驾驶员。")
    "当民用航空器恰有 1 名驾驶员且不需配备其他空勤人员时，第三章第二节关于机长的规定直接适用于该驾驶员。"
    "严格要求驾驶员人数精确等于 1 且无需配备其他空勤人员，人数未知保留未决。"
    (fun pilotCount noOtherCrewNeeded =>
      (exactCount 1 pilotCount).and noOtherCrewNeeded)
    (externalFacts := ["航空器配备驾驶员人数（未知传 none）、是否不需配备其他空勤人员。"])

/-- 第五十一条：单人驾驶员适用机长规定全称充要条件。 -/
theorem art51_single_pilot_captain_rules_iff (n : Option Nat) (noOther : FactStatus) :
    (art51SinglePilotCaptainRulesModel.expected n noOther = .established ↔
      n = some 1 ∧ noOther = .established) ∧
    (art51SinglePilotCaptainRulesModel.expected n noOther = .negated ↔
      (∃ k, n = some k ∧ k ≠ 1) ∨ noOther = .negated) := by
  simp [art51SinglePilotCaptainRulesModel, LegalModel.literal, and_est_iff, and_neg_iff,
    exactCount_est_iff, exactCount_neg_iff]

end CnLaw.Semantics.Economic.CivilAviation.AviationPersonnelAndCrew
