import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国海关法》第二章 进出境运输工具监管

版本：`cn_04_010`（2021-04-29 第六次修正并施行，全国人大常委会公报 2021 年第 4 号；
仓库镜像 `法律/海关法`）。

## 模块范围与阅读导航
本模块对《海关法》第二章第 14 条至第 22 条全部 9 条建立完整多要件形式化模型：
1. **进出设关地申报、擅自驶离禁令与口岸间转港禁止改驶境外（第 14 条）**；
2. **进出境衔接阶段指定路线行进与海关补充指定顺序（第 15 条）**；
3. **船舶、火车、航空器五类动态事项事先通知海关义务（第 16 条）**（与第八章第 86 条第 2 项
   罚则清单的法定事项缺口对照见 `SupervisionAndLiability.lean`）；
4. **装卸上下监管、实际装卸交接单据递交与随行人员携带物品申报查验（第 17 条）**；
5. **运输工具检查到场开启义务、走私嫌疑升级开拆搬移义务及随车船执勤便利（第 18 条）**；
6. **进境境外与出境境内运输工具未办手续并缴税前不得转让或移作他用（第 19 条）**；
7. **船舶航空器兼营境内客货运输与运输工具改营境内运输的差异要件（第 20 条）**；
8. **沿海运输船、渔船与海上作业特种船未经同意禁止载运、换取、买卖、转让进出境货品（第 21 条）**；
9. **不可抗力迫降停泊或抛掷起卸货品的立即报告附近海关义务（第 22 条）**。

## 共同计算口径与边界
- 所有事实要件均以 `CnLaw.Organization.FactStatus` 三值逻辑表达，未核实事实保留 `.undetermined`。
- 第 16 条、第 20 条第 1 款与第 22 条分别按原文严格限定运输工具类别（船舶、火车、航空器或仅船舶、
  航空器），不随意扩张至第一百条所列全部车辆与驮畜。
-/

namespace CnLaw.Semantics.Administrative.CustomsLaw.Conveyances

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑中否定成立的等价条件，不承载具体法条判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑中析取成立的等价条件，不承载具体法条判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第十四条至第十六条：进出境申报、驶离禁令、路线指定与事先通知 -/

/-- 第 14 条运输工具进出设关地、停留及港际行驶输入。 -/
@[legal_model] structure PortMovementInput where
  arrivingOrDepartingCustomsPort : FactStatus
  truthfullyDeclared : FactStatus
  presentedDocuments : FactStatus
  acceptedSupervisionAndInspection : FactStatus
  stayingAtCustomsPort : FactStatus
  customsConsentedDeparture : FactStatus
  movingBetweenCustomsPorts : FactStatus
  meetsSupervisionRequirements : FactStatus
  completedCustomsFormalities : FactStatus

/-- 第 14 条三款依次输出：
1. 到达或驶离设关地时的三项义务合规状态（如实申报、交验单证、接受监管检查）；
2. 停留设关地时擅自驶离禁令是否阻断驶离（成立表示禁止驶离）；
3. 设关地间行驶时（a）符合监管要求并办理手续状态与（b）未办结海关手续禁止改驶境外（成立表示禁止改驶境外）。 -/
@[legal_model] def portMovementRule :
    LegalModel (PortMovementInput → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_010", "2021-04-29"⟩ 14 "1"
       "进出境运输工具到达或者驶离设立海关的地点时，运输工具负责人应当向海关如实申报，交验单证，并接受海关监管和检查。"
     supporting :=
       [⟨.inEdition ⟨"cn_04_010", "2021-04-29"⟩ 14 "2"
          "停留在设立海关的地点的进出境运输工具，未经海关同意，不得擅自驶离。",
          .relatedProvision, "第14条第2款规定停留期间未经海关同意不得擅自驶离。"⟩,
        ⟨.inEdition ⟨"cn_04_010", "2021-04-29"⟩ 14 "3"
          "进出境运输工具从一个设立海关的地点驶往另一个设立海关的地点的，应当符合海关监管要求，办理海关手续，未办结海关手续的，不得改驶境外。",
          .relatedProvision, "第14条第3款规定设关地间行驶及未办结手续不得改驶境外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "进出设关地须同时履行如实申报、交验单证与接受监管检查三项义务；停留期间未经海关同意禁止驶离；设关地间行驶须符合监管并办手续，未办结手续前禁止改驶境外。"
     scopeNote := "第14条第3款原文仅明禁改驶境外，第86条第7项另将擅自改驶境内未设关地点纳入处罚范围，详见法律责任模块对照。"
     externalFacts := ["运输工具所处港际阶段、申报交验与接受检查事实、海关是否同意驶离、是否符合监管要求并办结海关手续。"] },
   fun i =>
     let entryExitCompliant :=
       i.arrivingOrDepartingCustomsPort.not.or
         (i.truthfullyDeclared.and (i.presentedDocuments.and i.acceptedSupervisionAndInspection))
     let departureBarred := i.stayingAtCustomsPort.and i.customsConsentedDeparture.not
     let interPortCompliant :=
       i.movingBetweenCustomsPorts.not.or
         (i.meetsSupervisionRequirements.and i.completedCustomsFormalities)
     let divertAbroadBarred :=
       i.movingBetweenCustomsPorts.and i.completedCustomsFormalities.not
     (entryExitCompliant, departureBarred, interPortCompliant, divertAbroadBarred)⟩

theorem art14_portMovement_iff (i : PortMovementInput) :
    ((portMovementRule.expected i).2.1 = .established ↔
      i.stayingAtCustomsPort = .established ∧ i.customsConsentedDeparture = .negated) ∧
    ((portMovementRule.expected i).2.2.2 = .established ↔
      i.movingBetweenCustomsPorts = .established ∧ i.completedCustomsFormalities = .negated) := by
  simp [portMovementRule, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 对第 14 条全部四个输出分量补充全称三态刻画（包含第 1 款进出设关地义务与第 3 款设关地间监管合规）。 -/
theorem art14_portMovement_all_projections_iff (i : PortMovementInput) :
    ((portMovementRule.expected i).1 = .established ↔
      i.arrivingOrDepartingCustomsPort = .negated ∨
        (i.truthfullyDeclared = .established ∧ i.presentedDocuments = .established ∧
          i.acceptedSupervisionAndInspection = .established)) ∧
    ((portMovementRule.expected i).2.2.1 = .established ↔
      i.movingBetweenCustomsPorts = .negated ∨
        (i.meetsSupervisionRequirements = .established ∧ i.completedCustomsFormalities = .established)) ∧
    ((portMovementRule.expected i).2.2.2 = .negated ↔
      i.movingBetweenCustomsPorts = .negated ∨ i.completedCustomsFormalities = .established) := by
  cases i with
  | mk a d p acc st con mv req comp =>
    dsimp only [portMovementRule]
    refine ⟨?_, ?_, ?_⟩
    · cases a <;> cases d <;> cases p <;> cases acc <;> decide
    · cases mv <;> cases req <;> cases comp <;> decide
    · cases mv <;> cases comp <;> decide

/-- 第 15 条指定行进路线的两个法定过渡阶段。 -/
@[legal_model, legal_non_action] inductive TransitRouteStage where
  | inboundBeforeDeclaration
  | outboundAfterFormalities
  deriving DecidableEq, Repr

@[legal_model] def transitRouteStages : LegalModel (List TransitRouteStage) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 15 "1"
       "进境运输工具在进境以后向海关申报以前，出境运输工具在办结海关手续以后出境以前，应当按照交通主管机关规定的路线行进；交通主管机关没有规定的，由海关指定。"
     methods := [.literal]
     conclusion := "第15条约束进境后申报前、出境办结手续后出境前两段行进区间。"
     scopeNote := "仅限上述两段尚未完全脱离监管衔接的行进阶段。" },
   [.inboundBeforeDeclaration, .outboundAfterFormalities]⟩

@[legal_model] def transitRouteStageTerms :
    LegalModel.EnumerationMapping transitRouteStages where
  entries :=
    [("进境以后向海关申报以前", [.inboundBeforeDeclaration]),
     ("办结海关手续以后出境以前", [.outboundAfterFormalities])]

/-- 第 15 条：交通主管机关已规定路线时按其路线行进；仅当交通主管机关没有规定时，方适用海关指定路线。 -/
@[legal_model] def designatedRouteRule :
    LegalModel (TransitRouteStage → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ transitRouteStages.reading with
     conclusion := "路线遵从顺序具有严格顺位：存在交通主管机关规定路线时必须遵从该路线，不存在时方由海关指定并遵从海关路线。"
     scopeNote := "不推断两套路线并存时的冲突规则，交通主管机关是否已规定须独立核实。"
     externalFacts := ["所处过渡阶段、交通主管机关是否已规定路线、是否按交通主管机关路线行进、是否按海关指定路线行进。"] },
   fun _stage transportPrescribed followsTransportRoute followsCustomsRoute =>
     match transportPrescribed with
     | .established => followsTransportRoute
     | .negated => followsCustomsRoute
     | .undetermined => .undetermined⟩

theorem art15_route_subsidiarity (st : TransitRouteStage) (ft fc : FactStatus) :
    designatedRouteRule.expected st .established ft fc = ft ∧
    designatedRouteRule.expected st .negated ft fc = fc ∧
    designatedRouteRule.expected st .undetermined ft fc = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第 16 条须事先通知海关的五项动态事项。 -/
@[legal_model, legal_non_action] inductive PriorNoticeItem where
  | arrivalTime
  | departureTime
  | stayLocation
  | locationChangeDuringStay
  | cargoLoadingUnloadingTime
  deriving DecidableEq, Repr

@[legal_model] def priorNoticeItems : LegalModel (List PriorNoticeItem) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 16 "1"
       "进出境船舶、火车、航空器到达和驶离时间、停留地点、停留期间更换地点以及装卸货物、物品时间，运输工具负责人或者有关交通运输部门应当事先通知海关。"
     methods := [.literal]
     conclusion := "第16条明确列举到达时间、驶离时间、停留地点、停留期间更换地点以及装卸货物物品时间共五项须事先通知事项。"
     scopeNote := "适用对象限定为进出境船舶、火车、航空器；义务主体为运输工具负责人或者有关交通运输部门。" },
   [.arrivalTime, .departureTime, .stayLocation, .locationChangeDuringStay,
    .cargoLoadingUnloadingTime]⟩

@[legal_model] def priorNoticeItemTerms :
    LegalModel.EnumerationMapping priorNoticeItems where
  entries :=
    [("到达", [.arrivalTime]),
     ("驶离时间", [.departureTime]),
     ("停留地点", [.stayLocation]),
     ("停留期间更换地点", [.locationChangeDuringStay]),
     ("装卸货物、物品时间", [.cargoLoadingUnloadingTime])]

/-- 第 16 条：对船舶、火车、航空器，上述五项事项均须由运输工具负责人或有关交通运输部门事先通知海关。 -/
@[legal_model] def priorNoticeRule :
    LegalModel (PriorNoticeItem → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ priorNoticeItems.reading with
     conclusion := "只要属于进出境船舶、火车或航空器且发生五项事项之一，负责人或有关交通运输部门中任一方事先通知海关即履行义务。"
     scopeNote := "陆路汽车与驮畜不直接落入本条字面列举范围。"
     externalFacts := ["事项类别、运输工具是否属进出境船舶火车或航空器、运输工具负责人是否事先通知、有关交通运输部门是否事先通知。"] },
   fun _item isVesselTrainOrAircraft personInChargeNotified transportDeptNotified =>
     isVesselTrainOrAircraft.not.or (personInChargeNotified.or transportDeptNotified)⟩

theorem art16_priorNotice_iff (item : PriorNoticeItem) (p d : FactStatus) :
    priorNoticeRule.expected item .established p d = .established ↔
      p = .established ∨ d = .established := by
  simp [priorNoticeRule, FactStatus.not, or_eq_established_iff]

/-! ## 第十七条至第二十二条：装卸检查、转让禁令、境内营运、特种船舶与不可抗力报告 -/

/-- 第 17 条装卸、旅客上下与人员携带物品监管输入。 -/
@[legal_model] structure LoadingAndPersonnelInput where
  loadingOrBoarding : FactStatus
  acceptedSupervision : FactStatus
  loadingFinished : FactStatus
  submittedAccurateHandoverRecords : FactStatus
  personCarryingArticles : FactStatus
  personDeclaredTruthfully : FactStatus
  personAcceptedInspection : FactStatus

/-- 第 17 条三款依次输出：（1）装卸或上下旅客接受监管合规、（2）装卸完毕递交反映实际装卸情况
的交接单据和记录合规、（3）上下运输工具人员携带物品的如实申报与接受检查合规。 -/
@[legal_model] def loadingAndPersonnelRule :
    LegalModel (LoadingAndPersonnelInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 17 "1"
       "运输工具装卸进出境货物、物品或者上下进出境旅客，应当接受海关监管。"
     supporting :=
       [⟨portMovementRule.reading.source.atPosition 17 "2"
          "货物、物品装卸完毕，运输工具负责人应当向海关递交反映实际装卸情况的交接单据和记录。",
          .relatedProvision, "第17条第2款规定装卸完毕递交实际交接单据和记录义务。"⟩,
        ⟨portMovementRule.reading.source.atPosition 17 "3"
          "上下进出境运输工具的人员携带物品的，应当向海关如实申报，并接受海关检查。",
          .relatedProvision, "第17条第3款规定上下人员携带物品的申报与受检义务。"⟩]
     methods := [.literal]
     conclusion := "装卸货品或上下旅客须接受海关监管；装卸完毕须递交真实交接单据记录；上下人员携带物品须同时如实申报并接受检查。"
     scopeNote := "仅限本条三款程序义务，不含走私定性。"
     externalFacts := ["是否装卸或上下旅客、是否接受监管、是否装卸完毕并递交真实记录、上下人员是否携带物品及申报受检情况。"] },
   fun i =>
     (i.loadingOrBoarding.not.or i.acceptedSupervision,
      i.loadingFinished.not.or i.submittedAccurateHandoverRecords,
      i.personCarryingArticles.not.or
        (i.personDeclaredTruthfully.and i.personAcceptedInspection))⟩

theorem art17_loadingAndPersonnel_iff (i : LoadingAndPersonnelInput) :
    (i.loadingFinished = .established →
      ((loadingAndPersonnelRule.expected i).2.1 = .established ↔
        i.submittedAccurateHandoverRecords = .established)) ∧
    (i.personCarryingArticles = .established →
      ((loadingAndPersonnelRule.expected i).2.2 = .established ↔
        i.personDeclaredTruthfully = .established ∧ i.personAcceptedInspection = .established)) := by
  constructor
  · intro h
    simp [loadingAndPersonnelRule, h, FactStatus.not, or_eq_established_iff]
  · intro h
    simp [loadingAndPersonnelRule, h, FactStatus.not, or_eq_established_iff,
      FactStatus.and_eq_established_iff]

/-- 第 18 条运输工具检查与随运输工具执勤输入。 -/
@[legal_model] structure ConveyanceInspectionInput where
  customsInspecting : FactStatus
  personInChargePresent : FactStatus
  openedCabinsRoomsDoors : FactStatus
  smugglingSuspicion : FactStatus
  dismantledConcealmentAreasAndMovedCargo : FactStatus
  customsDispatchedEscortForWorkNeed : FactStatus
  personInChargeProvidedFacilities : FactStatus

/-- 第 18 条两款依次输出：（1）常规检查到场与开启义务合规、（2）存在走私嫌疑时的升级开拆搬移
义务合规、（3）海关因工作需要派员随运输工具执勤时提供便利义务合规。 -/
@[legal_model] def conveyanceInspectionRule :
    LegalModel (ConveyanceInspectionInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 18 "1"
       "海关检查进出境运输工具时，运输工具负责人应当到场，并根据海关的要求开启舱室、房间、车门；有走私嫌疑的，并应当开拆可能藏匿走私货物、物品的部位，搬移货物、物料。"
     supporting :=
       [⟨portMovementRule.reading.source.atPosition 18 "2"
          "海关根据工作需要，可以派员随运输工具执行职务，运输工具负责人应当提供方便。",
          .relatedProvision, "第18条第2款规定随运输工具执勤与负责人提供方便义务。"⟩]
     methods := [.literal]
     conclusion := "常规检查要求负责人到场并依要求开启舱室房间车门；仅在存在走私嫌疑时升级触发开拆可能藏匿部位与搬移货物物料义务；派员随行执勤触发提供方便义务。"
     scopeNote := "有走私嫌疑时的开拆与搬移义务叠加于到场开启之上，不替代第6条扣留审批。"
     externalFacts := ["海关是否正在检查运输工具、负责人是否到场开启、是否存在走私嫌疑并开拆搬移、海关是否因工作需要派员随行及是否提供方便。"] },
   fun i =>
     let baseDuty :=
       i.customsInspecting.not.or (i.personInChargePresent.and i.openedCabinsRoomsDoors)
     let escalatedDuty :=
       (i.customsInspecting.and i.smugglingSuspicion).not.or
         i.dismantledConcealmentAreasAndMovedCargo
     let escortDuty :=
       i.customsDispatchedEscortForWorkNeed.not.or i.personInChargeProvidedFacilities
     (baseDuty, escalatedDuty, escortDuty)⟩

/-- 第 18 条走私嫌疑分级义务定理：无走私嫌疑时，负责人无须履行开拆藏匿部位及搬移物料义务；
存在走私嫌疑时，未开拆搬移即违反升级义务。 -/
theorem art18_smuggling_escalation_boundary (p o d e f : FactStatus) :
    (conveyanceInspectionRule.expected ⟨.established, p, o, .negated, d, e, f⟩).2.1 = .established ∧
    (conveyanceInspectionRule.expected ⟨.established, p, o, .established, .negated, e, f⟩).2.1 = .negated := by
  exact ⟨rfl, rfl⟩

/-- 第 19 条运输工具未办手续并缴税前禁止转让或移作他用。 -/
@[legal_model] structure ConveyanceTransferBarInput where
  isInboundForeignOrOutboundDomestic : FactStatus
  formalitiesCompleted : FactStatus
  tariffPaid : FactStatus

/-- 第 19 条：进境的境外运输工具或出境的境内运输工具，只要“办结海关手续”与“缴纳关税”两项中
任一项未完成，即禁止转让或者移作他用（成立表示禁令生效）。 -/
@[legal_model] def conveyanceTransferBarRule :
    LegalModel (ConveyanceTransferBarInput → FactStatus) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 19 "1"
       "进境的境外运输工具和出境的境内运输工具，未向海关办理手续并缴纳关税，不得转让或者移作他用。"
     methods := [.literal]
     conclusion := "进境境外运输工具或出境境内运输工具，须同时向海关办理手续并缴纳关税方可解除转让或移作他用禁令。"
     scopeNote := "仅判定第19条禁止转让或移作他用条件，不评价相关民事转让合同效力。"
     externalFacts := ["是否属于进境的境外运输工具或出境的境内运输工具、是否已向海关办理手续、是否已缴纳关税。"] },
   fun i =>
     i.isInboundForeignOrOutboundDomestic.and (i.formalitiesCompleted.and i.tariffPaid).not⟩

/-- 第 19 条双要件合取不可缺一定理：仅办理手续而未缴税，或仅缴税而未办手续，均仍受转让与移作他用禁令约束。 -/
theorem art19_transferBar_requires_both :
    conveyanceTransferBarRule.expected ⟨.established, .established, .negated⟩ = .established ∧
    conveyanceTransferBarRule.expected ⟨.established, .negated, .established⟩ = .established ∧
    conveyanceTransferBarRule.expected ⟨.established, .established, .established⟩ = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第 19 条转让及移作他用禁令对任意输入的全称三态充要刻画。 -/
theorem art19_transferBar_tri_state_iff (i : ConveyanceTransferBarInput) :
    (conveyanceTransferBarRule.expected i = .established ↔
      i.isInboundForeignOrOutboundDomestic = .established ∧
      (i.formalitiesCompleted = .negated ∨ i.tariffPaid = .negated)) ∧
    (conveyanceTransferBarRule.expected i = .negated ↔
      i.isInboundForeignOrOutboundDomestic = .negated ∨
      (i.formalitiesCompleted = .established ∧ i.tariffPaid = .established)) := by
  cases i with
  | mk sub f t =>
    cases sub <;> cases f <;> cases t <;> decide

/-- 第 20 条兼营与改营境内运输输入。 -/
@[legal_model] structure DomesticTransportInput where
  isInboundOutboundShipOrAircraft : FactStatus
  concurrentDomesticTransport : FactStatus
  meetsSupervisionRequirements : FactStatus
  isAnyInboundOutboundConveyance : FactStatus
  convertedToDomesticTransport : FactStatus
  handledCustomsFormalities : FactStatus

/-- 第 20 条两款依次输出：（1）进出境船舶和航空器兼营境内客货运输合规性、（2）进出境运输工具
改营境内运输向海关办理手续合规性。 -/
@[legal_model] def domesticTransportRule :
    LegalModel (DomesticTransportInput → FactStatus × FactStatus) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 20 "1"
       "进出境船舶和航空器兼营境内客、货运输，应当符合海关监管要求。"
     supporting :=
       [⟨portMovementRule.reading.source.atPosition 20 "2"
          "进出境运输工具改营境内运输，需向海关办理手续。",
          .relatedProvision, "第20条第2款规定所有进出境运输工具改营境内运输须办理海关手续。"⟩]
     methods := [.literal]
     conclusion := "兼营境内客货运输按第1款限于进出境船舶和航空器并须符合监管要求；改营境内运输按第2款涵盖全部进出境运输工具并须向海关办理手续。"
     scopeNote := "违反本条两款的行政处罚依据见第86条第8项。"
     externalFacts := ["运输工具类型、是否兼营或改营境内运输、是否符合海关监管要求、是否已向海关办理手续。"] },
   fun i =>
     ((i.isInboundOutboundShipOrAircraft.and i.concurrentDomesticTransport).not.or
        i.meetsSupervisionRequirements,
      (i.isAnyInboundOutboundConveyance.and i.convertedToDomesticTransport).not.or
        i.handledCustomsFormalities)⟩

theorem art20_domesticTransport_iff (i : DomesticTransportInput) :
    (i.isInboundOutboundShipOrAircraft = .established → i.concurrentDomesticTransport = .established →
      ((domesticTransportRule.expected i).1 = .established ↔
        i.meetsSupervisionRequirements = .established)) ∧
    (i.isAnyInboundOutboundConveyance = .established → i.convertedToDomesticTransport = .established →
      ((domesticTransportRule.expected i).2 = .established ↔
        i.handledCustomsFormalities = .established)) := by
  constructor
  · intro h1 h2
    simp [domesticTransportRule, h1, h2, FactStatus.and, FactStatus.not, or_eq_established_iff]
  · intro h1 h2
    simp [domesticTransportRule, h1, h2, FactStatus.and, FactStatus.not, or_eq_established_iff]

/-- 第 21 条受限的三大类船舶。 -/
@[legal_model, legal_non_action] inductive RestrictedMarineVessel where
  | coastalTransportVessel
  | fishingVessel
  | specialMarineOperationVessel
  deriving DecidableEq, Repr

@[legal_model] def restrictedMarineVessels : LegalModel (List RestrictedMarineVessel) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 21 "1"
       "沿海运输船舶、渔船和从事海上作业的特种船舶，未经海关同意，不得载运或者换取、买卖、转让进出境货物、物品。"
     methods := [.literal]
     conclusion := "第21条适用主体明确限定为沿海运输船舶、渔船与从事海上作业的特种船舶三类。"
     scopeNote := "仅限本条明列船舶，不直接替代第83条第2款海上准走私定性。" },
   [.coastalTransportVessel, .fishingVessel, .specialMarineOperationVessel]⟩

@[legal_model] def restrictedMarineVesselTerms :
    LegalModel.EnumerationMapping restrictedMarineVessels where
  entries :=
    [("沿海运输船舶", [.coastalTransportVessel]),
     ("渔船", [.fishingVessel]),
     ("从事海上作业的特种船舶", [.specialMarineOperationVessel])]

/-- 第 21 条禁止的四类涉进出境货品行为。 -/
@[legal_model, legal_action] inductive VesselProhibitedDealing where
  | carry
  | barter
  | buyOrSell
  | transfer
  deriving DecidableEq, Repr

@[legal_model] def vesselProhibitedDealings : LegalModel (List VesselProhibitedDealing) :=
  ⟨restrictedMarineVessels.reading, [.carry, .barter, .buyOrSell, .transfer]⟩

@[legal_model] def vesselProhibitedDealingTerms :
    LegalModel.EnumerationMapping vesselProhibitedDealings where
  entries :=
    [("载运", [.carry]),
     ("换取", [.barter]),
     ("买卖", [.buyOrSell]),
     ("转让", [.transfer])]

@[legal_model] def vesselProhibitedDealingActions :
    LegalModel (VesselProhibitedDealing → List Shared.ActionVocabulary.Action) :=
  ⟨vesselProhibitedDealings.reading, fun
    | .carry => [.dispatch]
    | .barter => [.change]
    | .buyOrSell | .transfer => [.convey]⟩

/-- 第 21 条：上述三类船舶未经海关同意从事四类行为之一且对象为进出境货物或物品的，禁令成立。 -/
@[legal_model] def restrictedVesselProhibitionRule :
    LegalModel (RestrictedMarineVessel → VesselProhibitedDealing → FactStatus → FactStatus → FactStatus) :=
  ⟨{ restrictedMarineVessels.reading with
     conclusion := "凡属沿海运输船舶、渔船或海上作业特种船舶，在未经海关同意情况下对进出境货物或物品实施载运、换取、买卖或转让的，均触发第21条禁令。"
     scopeNote := "若存在逃避监管偷逃税款或逃避禁限管理，另按第82、83条判断走私或准走私责任。"
     externalFacts := ["船舶类别、实施行为类别、海关是否同意、涉案对象是否为进出境货物或物品。"] },
   fun _vessel _dealing customsConsented isInboundOutboundGoodsOrArticles =>
     customsConsented.not.and isInboundOutboundGoodsOrArticles⟩

theorem art21_restrictedVesselProhibition_iff
    (v : RestrictedMarineVessel) (d : VesselProhibitedDealing) (c g : FactStatus) :
    restrictedVesselProhibitionRule.expected v d c g = .established ↔
      c = .negated ∧ g = .established := by
  simp [restrictedVesselProhibitionRule, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第 22 条不可抗力紧急避险立即报告输入。 -/
@[legal_model] structure ForceMajeureEmergencyInput where
  isInboundOutboundShipOrAircraft : FactStatus
  causedByForceMajeure : FactStatus
  forcedNonCustomsBerthOrLand : FactStatus
  forcedJettisonOrUnload : FactStatus
  immediatelyReportedNearbyCustoms : FactStatus

/-- 第 22 条：输出 `(reportDutyTriggered, dutyFulfilled)`。
当进出境船舶或航空器因不可抗力被迫在未设关地停泊降落，或者抛掷起卸货物物品时，立即报告附近海关义务成立。 -/
@[legal_model] def forceMajeureReportRule :
    LegalModel (ForceMajeureEmergencyInput → FactStatus × FactStatus) :=
  ⟨{ source := portMovementRule.reading.source.atPosition 22 "1"
       "进出境船舶和航空器，由于不可抗力的原因，被迫在未设立海关的地点停泊、降落或者抛掷、起卸货物、物品，运输工具负责人应当立即报告附近海关。"
     methods := [.literal]
     conclusion := "进出境船舶或航空器因不可抗力被迫在非设关地停泊降落或抛掷起卸货品时，运输工具负责人负立即报告附近海关义务。"
     scopeNote := "无正当理由不报告的行政处罚见第86条第9项；非不可抗力私自经非设关地进出境另受第8条与第86条第1项规制。"
     externalFacts := ["是否为进出境船舶或航空器、是否因不可抗力、是否发生被迫非设关地停泊降落或抛掷起卸、是否立即报告附近海关。"] },
   fun i =>
     let triggered :=
       i.isInboundOutboundShipOrAircraft.and
         (i.causedByForceMajeure.and
           (i.forcedNonCustomsBerthOrLand.or i.forcedJettisonOrUnload))
     (triggered, triggered.not.or i.immediatelyReportedNearbyCustoms)⟩

theorem art22_forceMajeureReport_iff (i : ForceMajeureEmergencyInput) :
    (forceMajeureReportRule.expected i).1 = .established ↔
      i.isInboundOutboundShipOrAircraft = .established ∧
      i.causedByForceMajeure = .established ∧
      (i.forcedNonCustomsBerthOrLand = .established ∨ i.forcedJettisonOrUnload = .established) := by
  simp [forceMajeureReportRule, FactStatus.and_eq_established_iff, or_eq_established_iff]

-- 条款定位回归检验
example :
    [portMovementRule.reading.source, transitRouteStages.reading.source,
     priorNoticeItems.reading.source, loadingAndPersonnelRule.reading.source,
     conveyanceInspectionRule.reading.source, conveyanceTransferBarRule.reading.source,
     domesticTransportRule.reading.source, restrictedMarineVessels.reading.source,
     forceMajeureReportRule.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(14, "1"), (15, "1"), (16, "1"), (17, "1"), (18, "1"), (19, "1"), (20, "1"), (21, "1"),
     (22, "1")] := by rfl

/-! ## 三态否定与完整刻画补充定理 -/

theorem art14_portMovement_negated_iff (i : PortMovementInput) :
    ((portMovementRule.expected i).1 = .negated ↔
      i.arrivingOrDepartingCustomsPort = .established ∧
      (i.truthfullyDeclared = .negated ∨
       i.presentedDocuments = .negated ∨
       i.acceptedSupervisionAndInspection = .negated)) ∧
    ((portMovementRule.expected i).2.1 = .negated ↔
      i.stayingAtCustomsPort = .negated ∨ i.customsConsentedDeparture = .established) ∧
    ((portMovementRule.expected i).2.2.1 = .negated ↔
      i.movingBetweenCustomsPorts = .established ∧
      (i.meetsSupervisionRequirements = .negated ∨ i.completedCustomsFormalities = .negated)) := by
  simp [portMovementRule, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art16_priorNotice_tristate_iff (item : PriorNoticeItem) (v p d : FactStatus) :
    (priorNoticeRule.expected item v p d = .established ↔
      v = .negated ∨ p = .established ∨ d = .established) ∧
    (priorNoticeRule.expected item v p d = .negated ↔
      v = .established ∧ p = .negated ∧ d = .negated) := by
  simp [priorNoticeRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art17_loadingAndPersonnel_tristate_iff (i : LoadingAndPersonnelInput) :
    ((loadingAndPersonnelRule.expected i).1 = .established ↔
      i.loadingOrBoarding = .negated ∨ i.acceptedSupervision = .established) ∧
    ((loadingAndPersonnelRule.expected i).1 = .negated ↔
      i.loadingOrBoarding = .established ∧ i.acceptedSupervision = .negated) ∧
    ((loadingAndPersonnelRule.expected i).2.1 = .established ↔
      i.loadingFinished = .negated ∨ i.submittedAccurateHandoverRecords = .established) ∧
    ((loadingAndPersonnelRule.expected i).2.1 = .negated ↔
      i.loadingFinished = .established ∧ i.submittedAccurateHandoverRecords = .negated) ∧
    ((loadingAndPersonnelRule.expected i).2.2 = .established ↔
      i.personCarryingArticles = .negated ∨
      (i.personDeclaredTruthfully = .established ∧ i.personAcceptedInspection = .established)) ∧
    ((loadingAndPersonnelRule.expected i).2.2 = .negated ↔
      i.personCarryingArticles = .established ∧
      (i.personDeclaredTruthfully = .negated ∨ i.personAcceptedInspection = .negated)) := by
  simp [loadingAndPersonnelRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art18_conveyanceInspection_tristate_iff (i : ConveyanceInspectionInput) :
    ((conveyanceInspectionRule.expected i).1 = .established ↔
      i.customsInspecting = .negated ∨
      (i.personInChargePresent = .established ∧ i.openedCabinsRoomsDoors = .established)) ∧
    ((conveyanceInspectionRule.expected i).1 = .negated ↔
      i.customsInspecting = .established ∧
      (i.personInChargePresent = .negated ∨ i.openedCabinsRoomsDoors = .negated)) ∧
    ((conveyanceInspectionRule.expected i).2.1 = .established ↔
      (i.customsInspecting = .negated ∨ i.smugglingSuspicion = .negated) ∨
      i.dismantledConcealmentAreasAndMovedCargo = .established) ∧
    ((conveyanceInspectionRule.expected i).2.1 = .negated ↔
      i.customsInspecting = .established ∧ i.smugglingSuspicion = .established ∧
      i.dismantledConcealmentAreasAndMovedCargo = .negated) ∧
    ((conveyanceInspectionRule.expected i).2.2 = .established ↔
      i.customsDispatchedEscortForWorkNeed = .negated ∨
      i.personInChargeProvidedFacilities = .established) ∧
    ((conveyanceInspectionRule.expected i).2.2 = .negated ↔
      i.customsDispatchedEscortForWorkNeed = .established ∧
      i.personInChargeProvidedFacilities = .negated) := by
  simp [conveyanceInspectionRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc]

theorem art20_domesticTransport_tristate_iff (i : DomesticTransportInput) :
    ((domesticTransportRule.expected i).1 = .established ↔
      (i.isInboundOutboundShipOrAircraft = .negated ∨ i.concurrentDomesticTransport = .negated) ∨
      i.meetsSupervisionRequirements = .established) ∧
    ((domesticTransportRule.expected i).1 = .negated ↔
      i.isInboundOutboundShipOrAircraft = .established ∧
      i.concurrentDomesticTransport = .established ∧
      i.meetsSupervisionRequirements = .negated) ∧
    ((domesticTransportRule.expected i).2 = .established ↔
      (i.isAnyInboundOutboundConveyance = .negated ∨ i.convertedToDomesticTransport = .negated) ∨
      i.handledCustomsFormalities = .established) ∧
    ((domesticTransportRule.expected i).2 = .negated ↔
      i.isAnyInboundOutboundConveyance = .established ∧
      i.convertedToDomesticTransport = .established ∧
      i.handledCustomsFormalities = .negated) := by
  simp [domesticTransportRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc]

theorem art21_restrictedVesselProhibition_negated_iff
    (v : RestrictedMarineVessel) (d : VesselProhibitedDealing) (c g : FactStatus) :
    restrictedVesselProhibitionRule.expected v d c g = .negated ↔
      c = .established ∨ g = .negated := by
  simp [restrictedVesselProhibitionRule, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art22_forceMajeureReport_tristate_iff (i : ForceMajeureEmergencyInput) :
    ((forceMajeureReportRule.expected i).1 = .negated ↔
      i.isInboundOutboundShipOrAircraft = .negated ∨
      i.causedByForceMajeure = .negated ∨
      (i.forcedNonCustomsBerthOrLand = .negated ∧ i.forcedJettisonOrUnload = .negated)) ∧
    ((forceMajeureReportRule.expected i).2 = .established ↔
      (i.isInboundOutboundShipOrAircraft = .negated ∨
       i.causedByForceMajeure = .negated ∨
       (i.forcedNonCustomsBerthOrLand = .negated ∧ i.forcedJettisonOrUnload = .negated)) ∨
      i.immediatelyReportedNearbyCustoms = .established) ∧
    ((forceMajeureReportRule.expected i).2 = .negated ↔
      i.isInboundOutboundShipOrAircraft = .established ∧
      i.causedByForceMajeure = .established ∧
      (i.forcedNonCustomsBerthOrLand = .established ∨ i.forcedJettisonOrUnload = .established) ∧
      i.immediatelyReportedNearbyCustoms = .negated) := by
  simp [forceMajeureReportRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc]

end CnLaw.Semantics.Administrative.CustomsLaw.Conveyances
