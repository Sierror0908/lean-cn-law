import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.EntryExit.DetentionAndRepatriation

/-!
# 《中华人民共和国出境入境管理法》交通运输工具边防检查与调查辅助措施（第50–57、65–69条）

2012年6月30日通过，2013年7月1日施行，现行有效（全国法律骨架 `cn_04_058`）。
官方文本核对自国家法律法规数据库与固定镜像 `lexifina/china-law@8cfb75cf/法律/出境入境管理法`。

本模块覆盖第五章全部8条（第50–57条）及第六章中 `EntryExit.DetentionAndRepatriation`（第58–64条）
之外的全部5条（第65–69条），共13个条文：
1. 第五章（交通运输工具出境入境边防检查）：
   - 第50条：最先抵达/最后离开口岸检查、指定地点例外、检后出境前与入境后检前未经许可禁止上下人员装卸货；
   - 第51条：提前报告抵离时间与停留地点、如实申报员工/旅客/货物/物品；
   - 第52条：配合边检、立即报告违规并协助调查，及入境交通运输工具负责人强制载离不准入境人员义务；
   - 第53条：边检机关三类监护情形（检后出境前/入境后检前、外国船舶内河航行、其他必要情形）；
   - 第54条：上下外国船舶登轮证件与中外/外外船舶搭靠手续；
   - 第55条：外国船舶航空器按规定航线行驶、禁入非开放口岸及不可抗力/紧急情况立即报告接受监护例外；
   - 第56条：交通运输工具五项不准出境入境与责令返回，及情形消失后强制立即放行；
   - 第57条：出境入境业务代理单位与代理人员双层备案义务；
2. 第六章其余条文（调查、通知、人身检查、作废收缴、扣押与真伪认定）：
   - 第65条：不准出境/入境决定及时通知边检，情形消失时及时撤销并通知边检；
   - 第66条：必要时人身检查须由**两名与受检查人同性别**边防检查人员实施（严格程序护栏）；
   - 第67条：证件宣布作废、四类法定无效事由及公安机关注销/收缴权限（含被他人冒用证件）；
   - 第68条：裁量性扣押（用于非法出入境的交通工具与办案证据）与强制性扣押（违禁品、涉密文件资料、违法工具）之严格二分；
   - 第69条：出境入境证件真伪三机关认定权限（签发机关、边检机关、公安机关出入境管理机构）；
3. 衔接第60、61、62、63条：对照《外国人入境出境管理条例》第29条第3款，以纯内核定理显性记录
   第61条身份不明限制活动范围60日上限架空与第63条遣送前羁押无明文期限节点（与第65条情形消失即撤销
   形成程序保障反差），定性留待法学复核。
-/

namespace CnLaw.Semantics.Administrative.ExitEntryAndPassport.TransportAndInvestigation
open CnLaw CnLaw.Organization
open CnLaw.Semantics.EntryExit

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

/-! ## 第五章 交通运输工具出境入境边防检查（第50–57条） -/

/-- 第50条：交通运输工具边防检查口岸定位与管制窗口内上下人员装卸货禁令。 -/
@[legal_model] structure TransportInspectionInput where
  isInbound : FactStatus
  checkedAtFirstArrivalPort : FactStatus
  checkedAtLastDeparturePort : FactStatus
  specialCaseDesignatedLocation : FactStatus
  inSealedWindow : FactStatus
  embarkedDisembarkedOrLoadedUnloaded : FactStatus
  permittedByBorderInspection : FactStatus

@[legal_model] structure TransportInspectionOutcome where
  inspectionPlaceLawful : FactStatus
  sealedWindowCompliant : FactStatus

@[legal_model] def art50TransportInspection :
    LegalModel (TransportInspectionInput → TransportInspectionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 50, "1"⟩,
        "出境入境交通运输工具离开、抵达口岸时，应当接受边防检查。对交通运输工具的入境边防检查，在其最先抵达的口岸进行；对交通运输工具的出境边防检查，在其最后离开的口岸进行。特殊情况下，可以在有关主管机关指定的地点进行。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 50, "2"⟩,
         "出境的交通运输工具自出境检查后至出境前，入境的交通运输工具自入境后至入境检查前，未经出入境边防检查机关按照规定程序许可，不得上下人员、装卸货物或者物品。"⟩,
        .relatedProvision, "第50条第2款规定检后出境前与入境后检前管制窗口内禁止擅自上下人员装卸货。"⟩
     ]
     conclusion := "入境检查应在最先抵达口岸、出境检查应在最后离开口岸，特殊情况可在有关主管机关指定地点进行；在出境检后至出境前或入境后至入境检前窗口内，未经边检依程序许可不得上下人员或装卸货物物品。"
     scopeNote := "违反第2款的罚款责任见第83条第1款第3项。"
     externalFacts := ["入境或出境方向、检查地点是否属首抵/末离口岸或特批地点、是否处于管制窗口、是否上下人员装卸及是否获许可。"] },
   fun r =>
     let regularPlace := match r.isInbound with
       | .established => r.checkedAtFirstArrivalPort
       | .negated => r.checkedAtLastDeparturePort
       | .undetermined => .undetermined
     let placeOk := regularPlace.or r.specialCaseDesignatedLocation
     let windowOk := (r.inSealedWindow.and r.embarkedDisembarkedOrLoadedUnloaded).not.or
       r.permittedByBorderInspection
     { inspectionPlaceLawful := placeOk
       sealedWindowCompliant := windowOk }⟩

theorem art50TransportInspection_spec (r : TransportInspectionInput) :
    ((art50TransportInspection.expected { r with isInbound := .established }).inspectionPlaceLawful = .established ↔
      r.checkedAtFirstArrivalPort = .established ∨ r.specialCaseDesignatedLocation = .established) ∧
    ((art50TransportInspection.expected { r with isInbound := .negated }).inspectionPlaceLawful = .established ↔
      r.checkedAtLastDeparturePort = .established ∨ r.specialCaseDesignatedLocation = .established) ∧
    ((art50TransportInspection.expected r).sealedWindowCompliant = .established ↔
      (r.inSealedWindow = .negated ∨ r.embarkedDisembarkedOrLoadedUnloaded = .negated) ∨
      r.permittedByBorderInspection = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art50TransportInspection, either_iff]
  · simp [art50TransportInspection, either_iff]
  · simp only [art50TransportInspection]
    cases r.inSealedWindow <;> cases r.embarkedDisembarkedOrLoadedUnloaded <;>
      cases r.permittedByBorderInspection <;> decide

/-- 第51条：交通运输工具负责人或业务代理单位的提前预报与如实申报义务。 -/
@[legal_model] structure TransportAdvanceReportInput where
  isHeadOrAgencyUnit : FactStatus
  reportedTimeAndBerthInAdvance : FactStatus
  truthfullyDeclaredCrewPassengersCargo : FactStatus

@[legal_model] def art51TransportAdvanceReport :
    LegalModel (TransportAdvanceReportInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 51, "1"⟩,
        "交通运输工具负责人或者交通运输工具出境入境业务代理单位应当按照规定提前向出入境边防检查机关报告入境、出境的交通运输工具抵达、离开口岸的时间和停留地点，如实申报员工、旅客、货物或者物品等信息。"⟩
     methods := [.literal]
     conclusion := "交通运输工具负责人或业务代理单位负有提前报告抵离时间与停留地点并如实申报员工、旅客、货物或物品信息的双重义务。"
     scopeNote := "未如实申报的罚款责任见第83条第1款第2项。"
     externalFacts := ["申报主体身份、提前报告事实与员工旅客货物物品申报真实性。"] },
   fun r => whenConfirmed r.isHeadOrAgencyUnit
     (r.reportedTimeAndBerthInAdvance.and r.truthfullyDeclaredCrewPassengersCargo)⟩

theorem art51TransportAdvanceReport_iff (r : TransportAdvanceReportInput) :
    (art51TransportAdvanceReport.expected r = .established ↔
      r.isHeadOrAgencyUnit = .established ∧
      r.reportedTimeAndBerthInAdvance = .established ∧
      r.truthfullyDeclaredCrewPassengersCargo = .established) ∧
    (art51TransportAdvanceReport.expected r = .negated ↔
      r.isHeadOrAgencyUnit = .established ∧
      (r.reportedTimeAndBerthInAdvance = .negated ∨
       r.truthfullyDeclaredCrewPassengersCargo = .negated)) := by
  by_cases h : r.isHeadOrAgencyUnit = .established
  · simp [art51TransportAdvanceReport, whenConfirmed, h, both_iff, FactStatus.and_eq_negated_iff]
  · simp [art51TransportAdvanceReport, whenConfirmed, h]

/-- 第52条：配合边检、发现违规立即报告协助调查与载运不准入境人员之强制载离义务。 -/
@[legal_model] structure TransportCooperationInput where
  cooperatedWithBorderInspection : FactStatus
  violationDiscovered : FactStatus
  reportedImmediatelyAndAssisted : FactStatus
  inboundCarriedInadmissiblePerson : FactStatus
  headTransportedPersonAway : FactStatus

@[legal_model] structure TransportCooperationOutcome where
  cooperationCompliant : FactStatus
  removalDutyCompliant : FactStatus

@[legal_model] def art52TransportCooperation :
    LegalModel (TransportCooperationInput → TransportCooperationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 52, "1"⟩,
        "交通运输工具负责人、交通运输工具出境入境业务代理单位应当配合出境入境边防检查，发现违反本法规定行为的，应当立即报告并协助调查处理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 52, "2"⟩,
         "入境交通运输工具载运不准入境人员的，交通运输工具负责人应当负责载离。"⟩,
        .relatedProvision, "第52条第2款规定入境交通运输工具负责人对不准入境人员的强制载离义务。"⟩
     ]
     conclusion := "交通运输工具负责人与业务代理单位须配合边检，发现违法须立即报告并协助调查；入境交通工具载运不准入境人员时，负责人负有载离义务。"
     scopeNote := "载运不准入境人员的按人罚款及合理预防抗辩见第83条第2款。"
     externalFacts := ["配合边检情况、是否发现违法及报告协助情况、是否载运不准入境人员及是否负责载离。"] },
   fun r =>
     { cooperationCompliant := r.cooperatedWithBorderInspection.and
         (r.violationDiscovered.not.or r.reportedImmediatelyAndAssisted)
       removalDutyCompliant := r.inboundCarriedInadmissiblePerson.not.or r.headTransportedPersonAway }⟩

theorem art52TransportCooperation_spec (r : TransportCooperationInput) :
    ((art52TransportCooperation.expected r).cooperationCompliant = .established ↔
      r.cooperatedWithBorderInspection = .established ∧
      (r.violationDiscovered = .negated ∨ r.reportedImmediatelyAndAssisted = .established)) ∧
    ((art52TransportCooperation.expected r).removalDutyCompliant = .established ↔
      r.inboundCarriedInadmissiblePerson = .negated ∨ r.headTransportedPersonAway = .established) := by
  simp [art52TransportCooperation, both_iff, either_iff, not_iff]

/-- 第53条：边检机关对出境入境交通运输工具实施监护的三类情形。 -/
@[legal_model] structure TransportSupervisionInput where
  inPreDepartureOrPreArrivalCheckWindow : FactStatus
  foreignVesselInChineseInlandRivers : FactStatus
  otherNecessaryCircumstance : FactStatus

@[legal_model] def art53TransportSupervision : LegalModel (TransportSupervisionInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 53, "1"⟩,
        "出入境边防检查机关按照规定对处于下列情形之一的出境入境交通运输工具进行监护：\n（一）出境的交通运输工具在出境边防检查开始后至出境前、入境的交通运输工具在入境后至入境边防检查完成前；\n（二）外国船舶在中国内河航行期间；\n（三）有必要进行监护的其他情形。"⟩
     methods := [.literal]
     conclusion := "出境检始至出境前或入境后至入境检毕、外国船舶中国内河航行期间、或其他有必要监护情形三项之一成立即触发边检监护。"
     scopeNote := "注意第53条第1项为“出境边防检查开始后”至出境前，与第50条第2款“出境检查后”在时间起点表述上有细微差别，均按各自条文精确建模。"
     externalFacts := ["交通运输工具所处检查阶段、是否外国船舶在内河航行及其他监护必要性。"] },
   fun r => r.inPreDepartureOrPreArrivalCheckWindow.or
     (r.foreignVesselInChineseInlandRivers.or r.otherNecessaryCircumstance)⟩

theorem art53TransportSupervision_iff (r : TransportSupervisionInput) :
    (art53TransportSupervision.expected r = .established ↔
      r.inPreDepartureOrPreArrivalCheckWindow = .established ∨
      r.foreignVesselInChineseInlandRivers = .established ∨
      r.otherNecessaryCircumstance = .established) ∧
    (art53TransportSupervision.expected r = .negated ↔
      r.inPreDepartureOrPreArrivalCheckWindow = .negated ∧
      r.foreignVesselInChineseInlandRivers = .negated ∧
      r.otherNecessaryCircumstance = .negated) := by
  simp [art53TransportSupervision, either_iff, FactStatus.or_eq_negated_iff]

/-- 第54条：上下外国船舶登轮证件与船舶搭靠手续义务。 -/
@[legal_model] structure VesselBoardingAndBerthingInput where
  boardingForeignVesselForWorkOrVisit : FactStatus
  holdsBoardingPermitFromBorderInspection : FactStatus
  chineseForeignOrForeignForeignBerthing : FactStatus
  appliedByCaptainOrAgencyToBorderInspection : FactStatus

@[legal_model] structure VesselBoardingAndBerthingOutcome where
  boardingCompliant : FactStatus
  berthingCompliant : FactStatus

@[legal_model] def art54VesselBoardingAndBerthing :
    LegalModel (VesselBoardingAndBerthingInput → VesselBoardingAndBerthingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 54, "1"⟩,
        "因装卸物品、维修作业、参观访问等事由需要上下外国船舶的人员，应当向出入境边防检查机关申请办理登轮证件。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 54, "2"⟩,
         "中国船舶与外国船舶或者外国船舶之间需要搭靠作业的，应当由船长或者交通运输工具出境入境业务代理单位向出入境边防检查机关申请办理船舶搭靠手续。"⟩,
        .relatedProvision, "第54条第2款规定中外或外外船舶搭靠作业须由船长或代理单位向边检申请搭靠手续。"⟩
     ]
     conclusion := "因装卸、维修、参观等上下外国船舶须向边检办理登轮证件；中国船舶与外国船舶或外国船舶之间搭靠作业须由船长或代理单位向边检办理搭靠手续。"
     scopeNote := "未办登轮证罚则见第82条第1款第3项；未经批准擅自搭靠罚则见第84条第1项。"
     externalFacts := ["上下外国船舶事由及登轮证件、船舶搭靠作业及申请主体与手续办理情况。"] },
   fun r =>
     { boardingCompliant := r.boardingForeignVesselForWorkOrVisit.not.or r.holdsBoardingPermitFromBorderInspection
       berthingCompliant := r.chineseForeignOrForeignForeignBerthing.not.or r.appliedByCaptainOrAgencyToBorderInspection }⟩

theorem art54VesselBoardingAndBerthing_spec (r : VesselBoardingAndBerthingInput) :
    ((art54VesselBoardingAndBerthing.expected r).boardingCompliant = .established ↔
      r.boardingForeignVesselForWorkOrVisit = .negated ∨
      r.holdsBoardingPermitFromBorderInspection = .established) ∧
    ((art54VesselBoardingAndBerthing.expected r).berthingCompliant = .established ↔
      r.chineseForeignOrForeignForeignBerthing = .negated ∨
      r.appliedByCaptainOrAgencyToBorderInspection = .established) := by
  simp [art54VesselBoardingAndBerthing, either_iff, not_iff]

/-- 第55条：外国船舶航空器按规定航线行驶与禁入非开放口岸（含不可抗力/紧急情况立即报告例外）。 -/
@[legal_model] structure RouteAndNonOpenPortInput where
  isForeignVesselOrAircraftInChina : FactStatus
  followsPrescribedRoute : FactStatus
  enteredNonOpenPortArea : FactStatus
  unforeseenEmergencyOrForceMajeure : FactStatus
  reportedImmediatelyToNearestBorderOrPolice : FactStatus
  acceptedSupervisionAndControl : FactStatus

@[legal_model] structure RouteAndNonOpenPortOutcome where
  routeCompliant : FactStatus
  nonOpenPortCompliant : FactStatus

@[legal_model] def art55RouteAndNonOpenPort :
    LegalModel (RouteAndNonOpenPortInput → RouteAndNonOpenPortOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 55, "2"⟩,
        "出境入境的船舶、航空器不得驶入对外开放口岸以外地区。因不可预见的紧急情况或者不可抗力驶入的，应当立即向就近的出入境边防检查机关或者当地公安机关报告，并接受监护和管理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 55, "1"⟩,
         "外国船舶、航空器在中国境内应当按照规定的路线、航线行驶。"⟩,
        .relatedProvision, "第55条第1款规定外国船舶、航空器在中国境内按规定路线航线行驶义务。"⟩
     ]
     conclusion := "外国船舶航空器在境内须按规定路线航线行驶；出入境船舶航空器不得驶入对外开放口岸以外地区，仅当因不可预见的紧急情况或不可抗力驶入且同时立即向就近边检或当地公安报告并接受监护管理时合法免责。"
     scopeNote := "违反本条的罚则见第84条第2、3项。"
     externalFacts := ["是否外国船舶航空器、路线遵循情况、是否驶入非开放口岸地区、不可抗力/紧急事由及报告与接受监护情况。"] },
   fun r =>
     let emergencyExcused := FactStatus.all
       [r.unforeseenEmergencyOrForceMajeure, r.reportedImmediatelyToNearestBorderOrPolice,
        r.acceptedSupervisionAndControl]
     { routeCompliant := whenConfirmed r.isForeignVesselOrAircraftInChina r.followsPrescribedRoute
       nonOpenPortCompliant := r.enteredNonOpenPortArea.not.or emergencyExcused }⟩

/-- 紧急情况驶入非开放口岸地区，仅在同时具备紧急/不可抗力事由、立即向就近边检或当地公安报告及接受监护管理时方属合规。 -/
theorem art55NonOpenPort_emergency_iff (r : RouteAndNonOpenPortInput)
    (he : r.enteredNonOpenPortArea = .established) :
    ((art55RouteAndNonOpenPort.expected r).nonOpenPortCompliant = .established ↔
      r.unforeseenEmergencyOrForceMajeure = .established ∧
      r.reportedImmediatelyToNearestBorderOrPolice = .established ∧
      r.acceptedSupervisionAndControl = .established) ∧
    ((art55RouteAndNonOpenPort.expected r).nonOpenPortCompliant = .negated ↔
      r.unforeseenEmergencyOrForceMajeure = .negated ∨
      r.reportedImmediatelyToNearestBorderOrPolice = .negated ∨
      r.acceptedSupervisionAndControl = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art55RouteAndNonOpenPort, either_iff, FactStatus.or_eq_negated_iff,
    not_iff, FactStatus.not_eq_negated_iff, he,
    FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第56条：交通运输工具五项不准出境入境、责令返回与情形消失后立即放行。 -/
@[legal_model] structure TransportBanInput where
  unauthorizedCrossingWithoutClearance : FactStatus
  unauthorizedPortChange : FactStatus
  suspectedCarryingBarredPersons : FactStatus
  suspectedCarryingDangerousItems : FactStatus
  otherRefusalOfBorderControl : FactStatus
  alreadyDepartedPort : FactStatus

@[legal_model] structure TransportBanOutcome where
  crossingBarred : FactStatus
  mayOrderReturn : FactStatus
  mustReleaseImmediately : FactStatus

@[legal_model] def art56TransportBanAndRelease :
    LegalModel (TransportBanInput → TransportBanOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 56, "1"⟩,
        "交通运输工具有下列情形之一的，不准出境入境；已经驶离口岸的，可以责令返回：\n（一）离开、抵达口岸时，未经查验准许擅自出境入境的；\n（二）未经批准擅自改变出境入境口岸的；\n（三）涉嫌载有不准出境入境人员，需要查验核实的；\n（四）涉嫌载有危害国家安全、利益和社会公共秩序的物品，需要查验核实的；\n（五）拒绝接受出入境边防检查机关管理的其他情形。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 56, "2"⟩,
         "前款所列情形消失后，出入境边防检查机关对有关交通运输工具应当立即放行。"⟩,
        .relatedProvision, "第56条第2款确立前款全部五项情形消失后的强制立即放行义务。"⟩
     ]
     conclusion := "五项情形之一成立时交通运输工具不准出境入境，已驶离口岸的可以责令返回；五项情形全部消除时边检机关必须立即放行。"
     scopeNote := "仅在五项情形均明确否定（消除）时确认立即放行义务触发；存在未核定情形时放行义务保持未决。"
     externalFacts := ["五项禁止事由状态及交通运输工具是否已驶离口岸。"] },
   fun r =>
     let anyGround := (r.unauthorizedCrossingWithoutClearance.or r.unauthorizedPortChange).or
       (r.suspectedCarryingBarredPersons.or
         (r.suspectedCarryingDangerousItems.or r.otherRefusalOfBorderControl))
     { crossingBarred := anyGround
       mayOrderReturn := anyGround.and r.alreadyDepartedPort
       mustReleaseImmediately := anyGround.not }⟩

/-- 五项情形全部消除时立即放行与禁止出入境严格互补。 -/
theorem art56Release_complement (r : TransportBanInput) :
    ((art56TransportBanAndRelease.expected r).mustReleaseImmediately = .established ↔
      r.unauthorizedCrossingWithoutClearance = .negated ∧
      r.unauthorizedPortChange = .negated ∧
      r.suspectedCarryingBarredPersons = .negated ∧
      r.suspectedCarryingDangerousItems = .negated ∧
      r.otherRefusalOfBorderControl = .negated) := by
  simp [art56TransportBanAndRelease, not_iff, FactStatus.or_eq_negated_iff, and_assoc]

/-- 第57条：出境入境业务代理单位与代理人员向边检机关的双层备案义务。 -/
@[legal_model] structure TransportAgencyFilingInput where
  isTransportExitEntryAgencyUnit : FactStatus
  unitFiledWithBorderInspection : FactStatus
  isAgencyStaff : FactStatus
  unitFiledStaffWithBorderInspection : FactStatus

@[legal_model] structure TransportAgencyFilingOutcome where
  unitFilingCompliant : FactStatus
  staffFilingCompliant : FactStatus

@[legal_model] def art57TransportAgencyFiling :
    LegalModel (TransportAgencyFilingInput → TransportAgencyFilingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 57, "1"⟩,
        "从事交通运输工具出境入境业务代理的单位，应当向出入境边防检查机关备案。从事业务代理的人员，由所在单位向出入境边防检查机关办理备案手续。"⟩
     methods := [.literal]
     conclusion := "代理单位须自行向边检机关备案，代理人员由所在单位向边检机关办理备案手续。"
     scopeNote := "两层备案主体分离：人员备案义务由所在单位承担。"
     externalFacts := ["代理单位与代理人员身份及向边检机关备案完成事实。"] },
   fun r =>
     { unitFilingCompliant := whenConfirmed r.isTransportExitEntryAgencyUnit r.unitFiledWithBorderInspection
       staffFilingCompliant := whenConfirmed r.isAgencyStaff r.unitFiledStaffWithBorderInspection }⟩

theorem art57TransportAgencyFiling_spec (r : TransportAgencyFilingInput) :
    ((art57TransportAgencyFiling.expected r).unitFilingCompliant = .established ↔
      r.isTransportExitEntryAgencyUnit = .established ∧ r.unitFiledWithBorderInspection = .established) ∧
    ((art57TransportAgencyFiling.expected r).unitFilingCompliant = .negated ↔
      r.isTransportExitEntryAgencyUnit = .established ∧ r.unitFiledWithBorderInspection = .negated) ∧
    ((art57TransportAgencyFiling.expected r).staffFilingCompliant = .established ↔
      r.isAgencyStaff = .established ∧ r.unitFiledStaffWithBorderInspection = .established) ∧
    ((art57TransportAgencyFiling.expected r).staffFilingCompliant = .negated ↔
      r.isAgencyStaff = .established ∧ r.unitFiledStaffWithBorderInspection = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : r.isTransportExitEntryAgencyUnit = .established <;>
      simp [art57TransportAgencyFiling, whenConfirmed, h]
  · by_cases h : r.isTransportExitEntryAgencyUnit = .established <;>
      simp [art57TransportAgencyFiling, whenConfirmed, h]
  · by_cases h : r.isAgencyStaff = .established <;>
      simp [art57TransportAgencyFiling, whenConfirmed, h]
  · by_cases h : r.isAgencyStaff = .established <;>
      simp [art57TransportAgencyFiling, whenConfirmed, h]

/-! ## 第六章 其余调查辅助条款（第65–69条）及第61/63条衔接证明 -/

/-- 第65条：不准出境/入境决定的及时通知与情形消失后及时撤销通知边检义务。 -/
@[legal_model] structure BanNoticeInput where
  exitOrEntryBanDecided : FactStatus
  notifiedBorderInspectionTimely : FactStatus
  banGroundsDisappeared : FactStatus
  decisionRevokedTimely : FactStatus
  revocationNotifiedToBorderInspection : FactStatus

@[legal_model] structure BanNoticeOutcome where
  banNoticeCompliant : FactStatus
  revocationAndNoticeCompliant : FactStatus

@[legal_model] def art65BanNoticeAndRevocation :
    LegalModel (BanNoticeInput → BanNoticeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 65, "1"⟩,
        "对依法决定不准出境或者不准入境的人员，决定机关应当按照规定及时通知出入境边防检查机关；不准出境、入境情形消失的，决定机关应当及时撤销不准出境、入境决定，并通知出入境边防检查机关。"⟩
     methods := [.literal]
     conclusion := "决定机关作出不准出境或入境决定后须及时通知边检；情形消失时须同时及时撤销决定并通知边检。"
     scopeNote := "本条对不准出入境决定设定了“情形消失即撤销”闭环，但第63条遣送前羁押却未设对应定期复查或期限上限（见下方对照定理）。"
     externalFacts := ["不准出入境决定状态、情形是否消失、撤销决定及通知边检的及时性。"] },
   fun r =>
     { banNoticeCompliant := whenConfirmed r.exitOrEntryBanDecided r.notifiedBorderInspectionTimely
       revocationAndNoticeCompliant := whenConfirmed (r.exitOrEntryBanDecided.and r.banGroundsDisappeared)
         (r.decisionRevokedTimely.and r.revocationNotifiedToBorderInspection) }⟩

theorem art65BanNotice_revocation_requires_both (r : BanNoticeInput)
    (hd : r.exitOrEntryBanDecided = .established)
    (hg : r.banGroundsDisappeared = .established) :
    ((art65BanNoticeAndRevocation.expected r).revocationAndNoticeCompliant = .established ↔
      r.decisionRevokedTimely = .established ∧ r.revocationNotifiedToBorderInspection = .established) ∧
    ((art65BanNoticeAndRevocation.expected r).revocationAndNoticeCompliant = .negated ↔
      r.decisionRevokedTimely = .negated ∨ r.revocationNotifiedToBorderInspection = .negated) := by
  have whenConfirmed_neg_iff : ∀ c r : FactStatus,
      whenConfirmed c r = .negated ↔ c = .established ∧ r = .negated :=
    fun c r => by cases c <;> cases r <;> decide
  simp [art65BanNoticeAndRevocation, whenConfirmed_iff, whenConfirmed_neg_iff,
    both_iff, FactStatus.and_eq_negated_iff, hd, hg]

/-- 第66条：必要时人身检查及其“两名同性别边检人员”程序护栏。 -/
@[legal_model] structure BodySearchInput where
  securityOrOrderNecessity : FactStatus
  conductedByBorderInspection : FactStatus
  /-- 实施人身检查的边防检查人员人数（法定要求两名）。 -/
  officerCount : Option Nat
  /-- 全部实施检查人员是否与受检查人同性别。 -/
  allOfficersSameGenderAsSubject : FactStatus

@[legal_model] def art66BodySearchLawful : LegalModel (BodySearchInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 66, "1"⟩,
        "根据维护国家安全和出境入境管理秩序的需要，必要时，出入境边防检查机关可以对出境入境的人员进行人身检查。人身检查应当由两名与受检查人同性别的边防检查人员进行。"⟩
     methods := [.literal]
     conclusion := "边检人身检查须同时满足维护国家安全/管理秩序之必要性、由边防检查机关实施、不少于法定两名（原文写明“两名”）边防检查人员且全部与受检查人同性别四项护栏。"
     scopeNote := "模型按“至少两名（`2 ≤ n`）”校验人数下限；若严格解释为“恰为两名”，1名检查人员在两种口径下均必然不合法。"
     assumptions := ["人数护栏以 `2 ≤ officerCount` 刻画最低两名人员在场要求；单人检查恒为不合法。"]
     externalFacts := ["必要性、实施机关、在场边检人员人数及与受检查人性别是否一致。"] },
   fun r => FactStatus.all
     [r.securityOrOrderNecessity, r.conductedByBorderInspection,
      test? r.officerCount (fun n => decide (2 ≤ n)),
      r.allOfficersSameGenderAsSubject]⟩

/-- 单名检查人员（1人）或非同性别检查人员均必然导致第66条人身检查程序不合法。 -/
theorem art66BodySearch_safeguards (r : BodySearchInput)
    (h1 : r.securityOrOrderNecessity = .established)
    (h2 : r.conductedByBorderInspection = .established) :
    art66BodySearchLawful.expected { r with officerCount := some 1, allOfficersSameGenderAsSubject := .established } = .negated ∧
    art66BodySearchLawful.expected { r with officerCount := some 2, allOfficersSameGenderAsSubject := .negated } = .negated ∧
    art66BodySearchLawful.expected { r with officerCount := some 2, allOfficersSameGenderAsSubject := .established } = .established := by
  simp [art66BodySearchLawful, h1, h2, test?, FactStatus.all, FactStatus.ofBool, FactStatus.and]

/-- 第67条：出境入境证件宣布作废、法定无效与公安机关注销/收缴。 -/
@[legal_model] structure DocInvalidationInput where
  damagedLostOrStolen : FactStatus
  ineligibleDiscoveredPostIssuance : FactStatus
  otherCancellationGround : FactStatus
  forged : FactStatus
  altered : FactStatus
  obtainedByFraud : FactStatus
  declaredInvalidByIssuer : FactStatus
  impersonatedByAnother : FactStatus

@[legal_model] structure DocInvalidationOutcome where
  issuerMustDeclareInvalid : FactStatus
  documentIsInvalid : FactStatus
  policeMayCancelOrConfiscate : FactStatus

@[legal_model] def art67DocInvalidation :
    LegalModel (DocInvalidationInput → DocInvalidationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 67, "1"⟩,
        "签证、外国人停留居留证件等出境入境证件发生损毁、遗失、被盗抢或者签发后发现持证人不符合签发条件等情形的，由签发机关宣布该出境入境证件作废。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 67, "2"⟩,
         "伪造、变造、骗取或者被证件签发机关宣布作废的出境入境证件无效。"⟩,
        .relatedProvision, "第67条第2款列明四类无效出境入境证件。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 67, "3"⟩,
         "公安机关可以对前款规定的或被他人冒用的出境入境证件予以注销或者收缴。"⟩,
        .relatedProvision, "第67条第3款授权公安机关对无效证件或被他人冒用证件予以注销或收缴。"⟩
     ]
     conclusion := "证件损毁、遗失、被盗抢或签发后发现持证人不符条件等，由签发机关宣布作废；伪造、变造、骗取或已被宣布作废的证件无效；公安机关对无效证件及被他人冒用的有效证件均可注销或收缴。"
     scopeNote := "区别于《护照法》第16条：本条第1款增列了“签发后发现持证人不符合签发条件”，第3款明确公安机关可收缴“被他人冒用”之证件。"
     externalFacts := ["证件状态、签发机关是否宣布作废及是否被他人冒用。"] },
   fun r =>
     let mustDeclare := r.damagedLostOrStolen.or
       (r.ineligibleDiscoveredPostIssuance.or r.otherCancellationGround)
     let invalid := (r.forged.or r.altered).or (r.obtainedByFraud.or r.declaredInvalidByIssuer)
     { issuerMustDeclareInvalid := mustDeclare
       documentIsInvalid := invalid
       policeMayCancelOrConfiscate := invalid.or r.impersonatedByAnother }⟩

/-- 证件本身合法有效但被他人冒用时，虽不落入第2款无效，公安机关仍可依第3款注销或收缴。 -/
theorem art67Impersonated_confiscable_even_if_valid :
    let r : DocInvalidationInput :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .established⟩
    (art67DocInvalidation.expected r).documentIsInvalid = .negated ∧
    (art67DocInvalidation.expected r).policeMayCancelOrConfiscate = .established := by
  decide

/-- 第68条：公安机关裁量性扣押与强制性扣押之严格二分。 -/
@[legal_model] structure SeizureInput where
  transportUsedForIllegalCrossing : FactStatus
  itemNeededAsCaseEvidence : FactStatus
  contraband : FactStatus
  stateSecretFilesOrMaterials : FactStatus
  toolsForViolatingExitEntryLaw : FactStatus

@[legal_model] structure SeizureOutcome where
  discretionarySeizureAuthorized : FactStatus
  mandatorySeizureRequired : FactStatus

@[legal_model] def art68PoliceSeizure : LegalModel (SeizureInput → SeizureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 68, "1"⟩,
        "对用于组织、运送、协助他人非法出境入境的交通运输工具，以及需要作为办案证据的物品，公安机关可以扣押。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 68, "2"⟩,
         "对查获的违禁物品，涉及国家秘密的文件、资料以及用于实施违反出境入境管理活动的工具等，公安机关应当予以扣押，并依照相关法律、行政法规规定处理。"⟩,
        .relatedProvision, "第68条第2款对违禁物品、涉密文件资料及违法工具确立强制扣押义务。"⟩
     ]
     conclusion := "第1款对非法出入境交通工具及办案证据赋予公安机关“可以扣押”的裁量权；第2款对违禁物品、涉密文件资料与违法工具确立“应当予以扣押”的强制义务。"
     scopeNote := "区分裁量扣押与强制扣押，不自动推定扣押期限（另依《行政强制法》核查）。"
     externalFacts := ["涉案交通工具用途、证据属性及违禁/涉密/违法工具属性。"] },
   fun r =>
     { discretionarySeizureAuthorized := r.transportUsedForIllegalCrossing.or r.itemNeededAsCaseEvidence
       mandatorySeizureRequired := r.contraband.or
         (r.stateSecretFilesOrMaterials.or r.toolsForViolatingExitEntryLaw) }⟩

theorem art68PoliceSeizure_distinction (r : SeizureInput) :
    ((art68PoliceSeizure.expected r).discretionarySeizureAuthorized = .established ↔
      r.transportUsedForIllegalCrossing = .established ∨ r.itemNeededAsCaseEvidence = .established) ∧
    ((art68PoliceSeizure.expected r).discretionarySeizureAuthorized = .negated ↔
      r.transportUsedForIllegalCrossing = .negated ∧ r.itemNeededAsCaseEvidence = .negated) ∧
    ((art68PoliceSeizure.expected r).mandatorySeizureRequired = .established ↔
      r.contraband = .established ∨ r.stateSecretFilesOrMaterials = .established ∨
      r.toolsForViolatingExitEntryLaw = .established) ∧
    ((art68PoliceSeizure.expected r).mandatorySeizureRequired = .negated ↔
      r.contraband = .negated ∧ r.stateSecretFilesOrMaterials = .negated ∧
      r.toolsForViolatingExitEntryLaw = .negated) := by
  simp [art68PoliceSeizure, either_iff, FactStatus.or_eq_negated_iff]

/-- 第69条：出境入境证件真伪认定的三类法定机关。 -/
@[legal_model, legal_non_action] inductive DocAuthenticityOrgan where
  | issuingOrgan
  | borderInspectionOrgan
  | policeExitEntryAdmin
  deriving DecidableEq, Repr

@[legal_model] def art69AuthenticityOrgans : LegalModel (List DocAuthenticityOrgan) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 69, "1"⟩,
        "出境入境证件的真伪由签发机关、出入境边防检查机关或者公安机关出入境管理机构认定。"⟩
     methods := [.literal]
     conclusion := "出境入境证件真伪由签发机关、出入境边防检查机关或公安机关出入境管理机构三类法定机关之一认定。"
     scopeNote := "仅核真伪认定主体资质，不替代具体鉴定程序。"
     externalFacts := ["作出真伪认定的机关类别。"] },
   [.issuingOrgan, .borderInspectionOrgan, .policeExitEntryAdmin]⟩

@[legal_model] def art69AuthenticityOrganTerms :
    LegalModel.EnumerationMapping art69AuthenticityOrgans where
  entries := [
    ("签发机关", [.issuingOrgan]),
    ("出入境边防检查机关", [.borderInspectionOrgan]),
    ("公安机关出入境管理机构", [.policeExitEntryAdmin])
  ]

@[legal_model] def art69CanAuthenticate : LegalModel (Option DocAuthenticityOrgan → FactStatus) :=
  ⟨{ source := art69AuthenticityOrgans.reading.source
     methods := [.literal]
     conclusion := "属于第69条所列三类机关之一的，具备出境入境证件真伪认定权；机关身份不明则保留未决。"
     scopeNote := "非此三类机关（如一般基层派出所或非公安行政机关）不因本条取得认定权。"
     externalFacts := ["实施认定机关是否属于三类法定机关之一。"] },
   fun org => match org with | some _ => .established | none => .undetermined⟩

theorem art69CanAuthenticate_all (o : DocAuthenticityOrgan) :
    art69CanAuthenticate.expected (some o) = .established ∧
    art69CanAuthenticate.expected none = .undetermined := by
  cases o <;> decide

/-! ## 反隐藏冲突补充证明：第61条身份不明限制期限架空 & 第63条遣送前羁押无期限对照 -/

/-- 第61条第2款（限制活动范围60日上限）对身份不明者的同构架空反例：
无论实际限制日数 `days` 多大（如 90 日、365 日），只要国籍身份未查清（`daysSinceIdentityAscertained = none`），
第61条字面起算规则永不触发越界判定（`withinLimit = .undetermined`），与第60条拘留审查上限架空完全同构。 -/
theorem art61_unidentified_restriction_defeats_60day_cap (days : Nat) :
    let r : RestrictionRecord :=
      { foreigner := .established, seriousIllness := .established,
        pregnantOrNursing := .negated, underSixteenOrOverSeventy := .negated,
        otherUnsuitable := .negated, acceptedReview := .established,
        leftRestrictedArea := .negated, leaveApproved := .negated,
        identityKnownAtStart := .negated,
        daysSinceRestriction := days,
        daysSinceIdentityAscertained := none }
    (art61p2Model.expected r).limitDays = 60 ∧
    (art61p2Model.expected r).countedDays = none ∧
    (art61p2Model.expected r).withinLimit = .undetermined := by
  simp [art61p2Model, restrictionDuties]

/-- 第63条遣送前羁押（台账待复核线索 `2ab6e49cd826`）跨任意羁押日数 `days` 无字面上限：
与《外国人入境出境管理条例》第29条第3款交叉核对后确认，行政法规同样仅重申凭法律文书羁押于拘留所或遣返场所，
未规定最长期限或定期复查节点；与第65条“情形消失即撤销”及第56条第2款“情形消失即放行”形成制度反差。
本定理仅证成法条字面结果，立法定性（解释空白或待补配套程序）留交法学复核。 -/
theorem art63_pre_repatriation_custody_unbounded_for_all_days (days : Nat) :
    let r : CustodyRecord :=
      { detainedForReview := .negated,
        repatriationDecided := .established,
        cannotExecuteImmediately := .established,
        inDetentionCenter := .negated,
        inRepatriationFacility := .established,
        daysHeld := days,
        reviewConducted := .negated }
    (art63TermsModel.expected r).placeDuty = .established ∧
    (art63TermsModel.expected r).maxDaysStated = none ∧
    (art63TermsModel.expected r).reviewIntervalDaysStated = none := by
  simp [art63TermsModel, custodyTerms, custodyPlaceDuty, custodyTrigger,
    FactStatus.and, FactStatus.or]

-- 回归检验：核对第50–57、65–69条全部13条法源定位。
example :
    [art50TransportInspection.reading.source, art51TransportAdvanceReport.reading.source,
     art52TransportCooperation.reading.source, art53TransportSupervision.reading.source,
     art54VesselBoardingAndBerthing.reading.source, art55RouteAndNonOpenPort.reading.source,
     art56TransportBanAndRelease.reading.source, art57TransportAgencyFiling.reading.source,
     art65BanNoticeAndRevocation.reading.source, art66BodySearchLawful.reading.source,
     art67DocInvalidation.reading.source, art68PoliceSeizure.reading.source,
     art69AuthenticityOrgans.reading.source].map (fun s => s.provision.article) =
    [ArticleId.ordinary 50, ArticleId.ordinary 51, ArticleId.ordinary 52, ArticleId.ordinary 53,
     ArticleId.ordinary 54, ArticleId.ordinary 55, ArticleId.ordinary 56, ArticleId.ordinary 57,
     ArticleId.ordinary 65, ArticleId.ordinary 66, ArticleId.ordinary 67, ArticleId.ordinary 68,
     ArticleId.ordinary 69] := by
  decide

end CnLaw.Semantics.Administrative.ExitEntryAndPassport.TransportAndInvestigation
