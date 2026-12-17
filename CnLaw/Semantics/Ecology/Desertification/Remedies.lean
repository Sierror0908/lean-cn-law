import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国防沙治沙法》（2018-10-26 修正施行）资金监管与封禁保护区责任

法源与版本：采用 2018 年 10 月 26 日修正施行文本（全国骨架 `cn_07_012` /
`CnLawNational.S.Ecology.S012`）。公开来源为国家法律法规数据库
<https://flk.npc.gov.cn/> 及生态环境部公开页面，核对日期 2026-12-15。
另注意到该法存在 2026 年修正文本（2026-11-06 施行）；本模块不引用、不伪造其条文，
2018 骨架与 2026 修正的版本差异留待另行核对。

建模范围：
- 第15条第1款、第16条第2/3款、第17条第1款、第20条、第21条：监测报告、
  林木采伐审批、固沙植物保护、开垦审批、环境影响评价等衔接义务；
- 第22条：封禁保护区禁止破坏植被、禁止安置移民、未经同意不得建设；
- 第37条：禁止截留、挪用防沙治沙资金与审计监督；
- 第38–40、42条：破坏植被、严重沙化、营利性治沙加重沙化、擅自进入
  他人治理范围的行政责任与刑事责任要件；
- 第43条：五项行政处分情形及责任对象、责任方式；
- 第44条：截留、挪用防沙治沙资金的责任对象、行政处分与刑事责任。

共同口径：事实状态沿用 `FactStatus`，未查明保留 `undetermined`，不当作否定；
金额以整数分计；第40条面积以分子和正分母表示公顷，按比例精确计算。第41条
已由 `Treatment.lean` 覆盖，本模块不重复其模型。所有定理仅用于防误报与待法学
复核，不作为缺陷入库；候选解释均标 `unverified`，不认定为 `legislativeDefect`。
-/
namespace CnLaw.Semantics.Desertification
open CnLaw CnLaw.Organization

/-! ## 第15条第1款：发现沙化及时报告与政府责成治理 -/

@[legal_model] structure Art15Facts where
  /-- 在土地沙化监测过程中发现土地发生沙化或沙化程度加重。 -/
  discovered : FactStatus
  /-- 已及时报告本级人民政府。 -/
  reportedTimely : FactStatus
  /-- 收到报告的人民政府已收到该报告。 -/
  receivedReport : FactStatus
  /-- 收到报告的人民政府已责成有关行政主管部门制止并采取有效措施治理。 -/
  directedMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15FailureToReport (f : Art15Facts) : FactStatus :=
  f.discovered.and f.reportedTimely.not

@[legal_model] def art15FailureToDirect (f : Art15Facts) : FactStatus :=
  f.receivedReport.and f.directedMeasures.not

@[legal_model] def art15Breach (f : Art15Facts) : FactStatus :=
  (art15FailureToReport f).or (art15FailureToDirect f)

@[legal_source] def art15p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 15, "1"⟩
  quotation := "县级以上地方人民政府林业草原或者其他有关行政主管部门，在土地沙化监测过程中，发现土地发生沙化或者沙化程度加重的，应当及时报告本级人民政府。收到报告的人民政府应当责成有关行政主管部门制止导致土地沙化的行为，并采取有效措施进行治理。"

@[legal_model] def art15Model :
    LegalModel (Art15Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art15p1, methods := [.literal]
     conclusion := "发现沙化或程度加重应及时报告同级政府；收到报告的政府应责成有关部门制止并治理。未及时报告或不责成采取措施均为本款违反。"
     scopeNote := "仅判断第15条第1款的两项衔接义务；第15条第2款气象监测、预报与应急措施不在本模型内。"
     assumptions := ["报告是否及时、政府是否责成并采取措施均作为外部核定事实。"]
     externalFacts := ["监测发现事实、报告时间、政府收到报告及责成措施情况。"] },
   fun f => (art15FailureToReport f, art15FailureToDirect f, art15Breach f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。未及时报告或不责成措施均为违反的充分条件。 -/
theorem art15_breach_iff (f : Art15Facts) :
    art15Breach f = .established ↔
      (f.discovered = .established ∧ f.reportedTimely = .negated) ∨
      (f.receivedReport = .established ∧ f.directedMeasures = .negated) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  unfold art15Breach art15FailureToReport art15FailureToDirect
  rw [hor, FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  rw [hnot, hnot]

/-! ## 第16条第2、3款：防风固沙林网、林带采伐审批限制 -/

@[legal_model] structure Art16Facts where
  /-- 拟批准采伐防风固沙林网、林带。 -/
  proposedFelling : FactStatus
  /-- 属于抚育更新性质的采伐。 -/
  tendingRenewal : FactStatus
  /-- 采伐前已在附近预先形成接替林网和林带。 -/
  successorPrepared : FactStatus
  /-- 属于林木更新困难地区已有的防风固沙林网、林带。 -/
  difficultRegenerationArea : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16ApprovalAllowed (f : Art16Facts) : FactStatus :=
  (f.tendingRenewal.and f.successorPrepared).and f.difficultRegenerationArea.not

@[legal_model] def art16ApprovalViolation (f : Art16Facts) : FactStatus :=
  f.proposedFelling.and (art16ApprovalAllowed f).not

@[legal_source] def art16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 16, "2"⟩
  quotation := "除了抚育更新性质的采伐外，不得批准对防风固沙林网、林带进行采伐。在对防风固沙林网、林带进行抚育更新性质的采伐之前，必须在其附近预先形成接替林网和林带。"

@[legal_source] def art16p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 16, "3"⟩
  quotation := "对林木更新困难地区已有的防风固沙林网、林带，不得批准采伐。"

@[legal_model] def art16Model : LegalModel (Art16Facts → FactStatus × FactStatus) :=
  ⟨{ source := art16p2, methods := [.literal, .systematic]
     supporting := [⟨art16p3, .relatedProvision, "同版第16条第3款对更新困难地区林网、林带作绝对不批准限制。"⟩]
     conclusion := "仅抚育更新采伐可获批准，且采伐前须已有接替林网林带；更新困难地区已有林网林带一律不得批准采伐。"
     scopeNote := "不判断实际是否提出申请、审批机关权限或抚育更新技术标准，只检验法定批准条件是否具备。"
     assumptions := ["第3款限制独立适用于已有林木更新困难地区林网、林带。"]
     externalFacts := ["拟采伐对象、采伐性质、预先形成接替林网情况与地区更新困难属性。"] },
   fun f => (art16ApprovalAllowed f, art16ApprovalViolation f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。批准限于抚育更新、预先接替且非更新困难地区。 -/
theorem art16_allowed_iff (f : Art16Facts) :
    art16ApprovalAllowed f = .established ↔
      f.tendingRenewal = .established ∧ f.successorPrepared = .established ∧
      f.difficultRegenerationArea = .negated := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  unfold art16ApprovalAllowed
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, hnot]
  simp only [and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。非抚育更新、无预先接替或更新困难地区均不得批准。 -/
theorem art16_violation_iff (f : Art16Facts) :
    art16ApprovalViolation f = .established ↔
      f.proposedFelling = .established ∧
      (f.tendingRenewal = .negated ∨ f.successorPrepared = .negated ∨
        f.difficultRegenerationArea = .established) := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have hnotneg : ∀ a : FactStatus, a.not = .negated ↔ a = .established := by
    intro a; cases a <;> decide
  have handneg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  unfold art16ApprovalViolation art16ApprovalAllowed
  rw [FactStatus.and_eq_established_iff, hnot, handneg, handneg, hnotneg]
  simp only [or_assoc]

/-! ## 第17条第1款：禁止在沙化土地砍挖固沙植物 -/

@[legal_model] structure Art17Facts where
  onDesertifiedLand : FactStatus
  cutShrubs : FactStatus
  digMedicinalHerbs : FactStatus
  otherSandFixationPlants : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Prohibited (f : Art17Facts) : FactStatus :=
  f.onDesertifiedLand.and
    ((f.cutShrubs.or f.digMedicinalHerbs).or f.otherSandFixationPlants)

@[legal_source] def art17p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 17, "1"⟩
  quotation := "禁止在沙化土地上砍挖灌木、药材及其他固沙植物。"

@[legal_model] def art17Model : LegalModel (Art17Facts → FactStatus) :=
  ⟨{ source := art17p1, methods := [.literal]
     conclusion := "在沙化土地上砍挖灌木、药材或其他固沙植物任一行为均触及禁止性规定。"
     scopeNote := "仅判断第17条第1款禁止行为；第2款植被管护制度与第3款承包合同植被保护责任不在本模型内。"
     externalFacts := ["是否位于沙化土地及具体砍挖对象类别。"] }, art17Prohibited⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art17_prohibited_iff (f : Art17Facts) :
    art17Prohibited f = .established ↔
      f.onDesertifiedLand = .established ∧
      (f.cutShrubs = .established ∨ f.digMedicinalHerbs = .established ∨
        f.otherSandFixationPlants = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  unfold art17Prohibited
  rw [FactStatus.and_eq_established_iff, hor, hor]
  simp only [or_assoc]

/-! ## 第20条：禁止批准开垦与已开垦退耕还林还草 -/

@[legal_model] structure Art20Facts where
  approvalOfReclamation : FactStatus
  desertEdge : FactStatus
  forestLand : FactStatus
  grassland : FactStatus
  alreadyReclaimed : FactStatus
  adverseEcologicalEffect : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20ProhibitedZone (f : Art20Facts) : FactStatus :=
  (f.desertEdge.or f.forestLand).or f.grassland

@[legal_model] def art20ReclamationApprovalViolation (f : Art20Facts) : FactStatus :=
  f.approvalOfReclamation.and (art20ProhibitedZone f)

@[legal_model] def art20ReturnFarmlandTrigger (f : Art20Facts) : FactStatus :=
  f.alreadyReclaimed.and f.adverseEcologicalEffect

@[legal_source] def art20 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 20, "1"⟩
  quotation := "沙化土地所在地区的县级以上地方人民政府，不得批准在沙漠边缘地带和林地、草原开垦耕地；已经开垦并对生态产生不良影响的，应当有计划地组织退耕还林还草。"

@[legal_model] def art20Model :
    LegalModel (Art20Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art20, methods := [.literal]
     conclusion := "批准在沙漠边缘地带、林地或草原开垦耕地即违反禁止；已开垦且对生态产生不良影响触发有组织退耕还林还草义务。"
     scopeNote := "仅检验法定禁止区域与退耕义务触发；不决定实际退耕计划、期限或补偿。"
     externalFacts := ["批准事实、地理位置类别、已开垦及生态不良影响事实。"] },
   fun f =>
     (art20ProhibitedZone f, art20ReclamationApprovalViolation f,
      art20ReturnFarmlandTrigger f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art20_reclamation_violation_iff (f : Art20Facts) :
    art20ReclamationApprovalViolation f = .established ↔
      f.approvalOfReclamation = .established ∧
      (f.desertEdge = .established ∨ f.forestLand = .established ∨
        f.grassland = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  unfold art20ReclamationApprovalViolation art20ProhibitedZone
  rw [FactStatus.and_eq_established_iff, hor, hor]
  simp only [or_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art20_return_trigger_iff (f : Art20Facts) :
    art20ReturnFarmlandTrigger f = .established ↔
      f.alreadyReclaimed = .established ∧ f.adverseEcologicalEffect = .established := by
  unfold art20ReturnFarmlandTrigger
  rw [FactStatus.and_eq_established_iff]

/-! ## 第21条：沙化土地开发建设活动环境影响评价义务 -/

@[legal_model] structure Art21Facts where
  inDesertifiedArea : FactStatus
  developmentActivity : FactStatus
  priorEia : FactStatus
  reportSubmitted : FactStatus
  includesDesertificationContent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Applies (f : Art21Facts) : FactStatus :=
  f.inDesertifiedArea.and f.developmentActivity

@[legal_model] def art21Breach (f : Art21Facts) : FactStatus :=
  (art21Applies f).and
    ((f.priorEia.and f.reportSubmitted).and f.includesDesertificationContent).not

@[legal_source] def art21 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 21, "1"⟩
  quotation := "在沙化土地范围内从事开发建设活动的，必须事先就该项目可能对当地及相关地区生态产生的影响进行环境影响评价，依法提交环境影响报告；环境影响报告应当包括有关防沙治沙的内容。"

@[legal_model] def art21Model : LegalModel (Art21Facts → FactStatus × FactStatus) :=
  ⟨{ source := art21, methods := [.literal]
     conclusion := "沙化土地范围内开发建设须事先环评、依法提交报告且报告含防沙治沙内容；三项任一确定欠缺即触发违反。"
     scopeNote := "仅检验列明环评义务，不判断评价结论正确性、审批程序或其他环保许可。"
     assumptions := ["事先性、提交与报告内容均以外部核定状态输入。"]
     externalFacts := ["是否位于沙化土地、是否属开发建设活动及三项环评义务履行事实。"] },
   fun f => (art21Applies f, art21Breach f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art21_breach_iff (f : Art21Facts) :
    art21Breach f = .established ↔
      f.inDesertifiedArea = .established ∧ f.developmentActivity = .established ∧
      (f.priorEia = .negated ∨ f.reportSubmitted = .negated ∨
        f.includesDesertificationContent = .negated) := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have handneg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  unfold art21Breach art21Applies
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, hnot,
    handneg, handneg]
  simp only [or_assoc, and_assoc]

/-! ## 第22条：沙化土地封禁保护区三项禁止 -/

@[legal_model] structure Art22Facts where
  /-- 位于沙化土地封禁保护区范围内。 -/
  inClosedArea : FactStatus
  /-- 从事破坏植被的活动。 -/
  destructiveVegetationActivity : FactStatus
  /-- 在封禁保护区范围内安置移民。 -/
  resettledMigrants : FactStatus
  /-- 在封禁保护区范围内进行修建铁路、公路等建设活动。 -/
  constructionActivity : FactStatus
  /-- 已经国务院或者国务院指定的部门同意。 -/
  stateCouncilOrDesignatedConsent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22VegetationViolation (f : Art22Facts) : FactStatus :=
  f.inClosedArea.and f.destructiveVegetationActivity

@[legal_model] def art22ResettlementViolation (f : Art22Facts) : FactStatus :=
  f.inClosedArea.and f.resettledMigrants

@[legal_model] def art22ConstructionViolation (f : Art22Facts) : FactStatus :=
  (f.inClosedArea.and f.constructionActivity).and
    f.stateCouncilOrDesignatedConsent.not

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 22, "1"⟩
  quotation := "在沙化土地封禁保护区范围内，禁止一切破坏植被的活动。"

@[legal_source] def art22p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 22, "2"⟩
  quotation := "禁止在沙化土地封禁保护区范围内安置移民。对沙化土地封禁保护区范围内的农牧民，县级以上地方人民政府应当有计划地组织迁出，并妥善安置。沙化土地封禁保护区范围内尚未迁出的农牧民的生产生活，由沙化土地封禁保护区主管部门妥善安排。"

@[legal_source] def art22p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 22, "3"⟩
  quotation := "未经国务院或者国务院指定的部门同意，不得在沙化土地封禁保护区范围内进行修建铁路、公路等建设活动。"

@[legal_model] def art22VegetationModel : LegalModel (Art22Facts → FactStatus) :=
  ⟨{ source := art22p1, methods := [.literal]
     conclusion := "封禁保护区内任何破坏植被活动均被禁止。"
     scopeNote := "仅第22条第1款；不涵盖第38条行政责任以外的其他生态法规责任。"
     externalFacts := ["是否位于封禁保护区及是否属破坏植被活动。"] },
   art22VegetationViolation⟩

@[legal_model] def art22ResettlementModel : LegalModel (Art22Facts → FactStatus) :=
  ⟨{ source := art22p2, methods := [.literal]
     conclusion := "封禁保护区内安置移民被禁止。"
     scopeNote := "仅建模第22条第2款第一句禁止；同款组织迁出、妥善安置及未迁出农牧民生产生活安排等积极义务未形式化。"
     externalFacts := ["是否位于封禁保护区及是否安置移民。"] },
   art22ResettlementViolation⟩

@[legal_model] def art22ConstructionModel : LegalModel (Art22Facts → FactStatus) :=
  ⟨{ source := art22p3, methods := [.literal]
     conclusion := "封禁保护区内修建铁路、公路等建设活动须经国务院或国务院指定部门同意，未经同意即违反。"
     scopeNote := "同意未查明保留待定；不判断具体建设类型清单外延，也不把未经同意扩张为任何建设均被禁止。"
     externalFacts := ["是否位于封禁保护区、是否属铁路公路等建设活动及是否取得法定同意。"] },
   art22ConstructionViolation⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art22_vegetation_iff (f : Art22Facts) :
    art22VegetationViolation f = .established ↔
      f.inClosedArea = .established ∧ f.destructiveVegetationActivity = .established := by
  unfold art22VegetationViolation
  rw [FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art22_resettlement_iff (f : Art22Facts) :
    art22ResettlementViolation f = .established ↔
      f.inClosedArea = .established ∧ f.resettledMigrants = .established := by
  unfold art22ResettlementViolation
  rw [FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art22_construction_iff (f : Art22Facts) :
    art22ConstructionViolation f = .established ↔
      f.inClosedArea = .established ∧ f.constructionActivity = .established ∧
      f.stateCouncilOrDesignatedConsent = .negated := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  unfold art22ConstructionViolation
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, hnot]
  simp only [and_assoc]

/-! ## 第37条：防沙治沙资金禁止截留挪用与审计监督 -/

@[legal_model] structure Art37FundsFacts where
  /-- 截留防沙治沙资金。 -/
  intercepted : FactStatus
  /-- 挪用防沙治沙资金。 -/
  misappropriated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37Diversion (f : Art37FundsFacts) : FactStatus :=
  f.intercepted.or f.misappropriated

@[legal_source] def art37p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 37, "1"⟩
  quotation := "任何单位和个人不得截留、挪用防沙治沙资金。"

@[legal_source] def art37p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 37, "2"⟩
  quotation := "县级以上人民政府审计机关，应当依法对防沙治沙资金使用情况实施审计监督。"

@[legal_model] def art37FundsModel : LegalModel (Art37FundsFacts → FactStatus) :=
  ⟨{ source := art37p1, methods := [.literal]
     conclusion := "禁止截留、挪用防沙治沙资金；义务主体为任何单位和个人，不因主体公私属性而排除。"
     scopeNote := "仅判断第37条第1款义务违反状态，不直接决定第44条责任方式或其他法律责任。"
     externalFacts := ["是否存在截留或挪用防沙治沙资金事实。"] },
   art37Diversion⟩

@[legal_model] structure Art37AuditFacts where
  /-- 县级以上人民政府审计机关。 -/
  countyOrAboveAuditOrgan : FactStatus
  /-- 存在属于审计监督范围的防沙治沙资金使用情况。 -/
  fundsUseInAuditScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37AuditDuty (f : Art37AuditFacts) : FactStatus :=
  f.countyOrAboveAuditOrgan.and f.fundsUseInAuditScope

@[legal_model] def art37AuditModel : LegalModel (Art37AuditFacts → FactStatus) :=
  ⟨{ source := art37p2, methods := [.literal]
     conclusion := "县级以上审计机关对防沙治沙资金使用情况负依法审计监督职责。"
     scopeNote := "仅判断法定审计监督义务触发条件，不判断是否已实际审计、审计结论或审计处理。"
     externalFacts := ["机关是否为县级以上审计机关及资金使用是否属审计范围。"] },
   art37AuditDuty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art37_diversion_iff (f : Art37FundsFacts) :
    art37Diversion f = .established ↔
      f.intercepted = .established ∨ f.misappropriated = .established := by
  unfold art37Diversion
  cases f.intercepted <;> cases f.misappropriated <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art37_audit_duty_iff (f : Art37AuditFacts) :
    art37AuditDuty f = .established ↔
      f.countyOrAboveAuditOrgan = .established ∧ f.fundsUseInAuditScope = .established := by
  unfold art37AuditDuty
  rw [FactStatus.and_eq_established_iff]

/-! ## 第38条：封禁保护区破坏植被的行政与刑事责任 -/

@[legal_model] structure Art38Facts where
  area : Art22Facts
  competentForestryGrasslandDepartment : FactStatus
  illegalGains : FactStatus
  crimeEstablished : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38StopOrder (f : Art38Facts) : FactStatus :=
  (art22VegetationViolation f.area).and f.competentForestryGrasslandDepartment

@[legal_model] def art38Confiscation (f : Art38Facts) : FactStatus :=
  ((art22VegetationViolation f.area).and f.competentForestryGrasslandDepartment).and
    f.illegalGains

@[legal_model] def art38Criminal (f : Art38Facts) : FactStatus :=
  (art22VegetationViolation f.area).and f.crimeEstablished

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 38, "1"⟩
  quotation := "违反本法第二十二条第一款规定，在沙化土地封禁保护区范围内从事破坏植被活动的，由县级以上地方人民政府林业草原行政主管部门责令停止违法行为；有违法所得的，没收其违法所得；构成犯罪的，依法追究刑事责任。"

@[legal_model] def art38Model :
    LegalModel (Art38Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art38, methods := [.literal, .systematic]
     supporting := [⟨art22p1, .relatedProvision, "第38条以违反第22条第1款破坏植被禁止为责任前提。"⟩]
     conclusion := "违反第22条第1款时，林业草原行政主管部门责令停止；有违法所得则没收；构成犯罪追究刑责。"
     scopeNote := "仅检验第22条第1款破坏植被情形的责任触发，不涵盖其他条款或他法；不判断违法所得计算与刑事责任具体罪名。"
     externalFacts := ["第22条第1款违反事实、部门资格、违法所得及犯罪构成认定。"] },
   fun f => (art38StopOrder f, art38Confiscation f, art38Criminal f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art38_stop_iff (f : Art38Facts) :
    art38StopOrder f = .established ↔
      art22VegetationViolation f.area = .established ∧
      f.competentForestryGrasslandDepartment = .established := by
  unfold art38StopOrder
  rw [FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art38_confiscation_iff (f : Art38Facts) :
    art38Confiscation f = .established ↔
      art22VegetationViolation f.area = .established ∧
      f.competentForestryGrasslandDepartment = .established ∧
      f.illegalGains = .established := by
  unfold art38Confiscation
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  simp only [and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art38_criminal_iff (f : Art38Facts) :
    art38Criminal f = .established ↔
      art22VegetationViolation f.area = .established ∧
      f.crimeEstablished = .established := by
  unfold art38Criminal
  rw [FactStatus.and_eq_established_iff]

/-! ## 第39条：未采取防沙治沙措施致严重沙化的责任 -/

@[legal_model] structure Art39Facts where
  /-- 国有土地使用权人。 -/
  stateLandUseRightHolder : FactStatus
  /-- 农民集体所有土地承包经营权人。 -/
  collectiveLandContractor : FactStatus
  failedTreatmentMeasures : FactStatus
  seriousDesertification : FactStatus
  stateOwnedLand : FactStatus
  competentForestryGrasslandDepartment : FactStatus
  countyOrAboveGovernment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39LiabilityBasis (f : Art39Facts) : FactStatus :=
  ((f.stateLandUseRightHolder.or f.collectiveLandContractor).and
    f.failedTreatmentMeasures).and f.seriousDesertification

@[legal_model] def art39OrderTreatment (f : Art39Facts) : FactStatus :=
  (art39LiabilityBasis f).and f.competentForestryGrasslandDepartment

/-- 收回国有土地使用权以“可以”规定，此处仅表示法定授权要件具备，不推断必须收回。 -/
@[legal_model] def art39RecoveryAuthorization (f : Art39Facts) : FactStatus :=
  ((art39LiabilityBasis f).and f.stateOwnedLand).and f.countyOrAboveGovernment

@[legal_source] def art39 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 39, "1"⟩
  quotation := "违反本法第二十五条第一款规定，国有土地使用权人和农民集体所有土地承包经营权人未采取防沙治沙措施，造成土地严重沙化的，由县级以上地方人民政府林业草原行政主管部门责令限期治理；造成国有土地严重沙化的，县级以上人民政府可以收回国有土地使用权。"

@[legal_model] def art39Model :
    LegalModel (Art39Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art39, methods := [.literal]
     conclusion := "国有土地使用权人或集体土地承包经营权人未采取措施造成严重沙化，由林业草原部门责令限期治理；国有土地严重沙化时县级以上政府具备收回使用权授权。"
     scopeNote := "仅检验第39条责任与收回授权要件；第25条第1款具体防沙治沙措施义务不在所给条文范围，未另行建模。收回为裁量授权，不推断必须收回。"
     externalFacts := ["主体类别、未采取措施、严重沙化因果关系、土地所有权属性及机关资格。"] },
   fun f => (art39LiabilityBasis f, art39OrderTreatment f,
      art39RecoveryAuthorization f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art39_basis_iff (f : Art39Facts) :
    art39LiabilityBasis f = .established ↔
      (f.stateLandUseRightHolder = .established ∨
        f.collectiveLandContractor = .established) ∧
      f.failedTreatmentMeasures = .established ∧
      f.seriousDesertification = .established := by
  have hor : ∀ a b : FactStatus,
      (a.or b = .established ↔ a = .established ∨ b = .established) := by
    intro a b; cases a <;> cases b <;> decide
  unfold art39LiabilityBasis
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, hor]
  simp only [and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art39_order_treatment_iff (f : Art39Facts) :
    art39OrderTreatment f = .established ↔
      art39LiabilityBasis f = .established ∧
      f.competentForestryGrasslandDepartment = .established := by
  unfold art39OrderTreatment
  rw [FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art39_recovery_authorization_iff (f : Art39Facts) :
    art39RecoveryAuthorization f = .established ↔
      art39LiabilityBasis f = .established ∧ f.stateOwnedLand = .established ∧
      f.countyOrAboveGovernment = .established := by
  unfold art39RecoveryAuthorization
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  simp only [and_assoc]

/-! ## 第40条：营利性治沙造成沙化加重的责令停止与每公顷罚款 -/

@[legal_model] structure Art40Facts where
  forProfitTreatment : FactStatus
  violatesLaw : FactStatus
  worsensDesertification : FactStatus
  competentReceivingDepartment : FactStatus
  /-- 面积公顷数的分子。 -/
  areaHectaresNumerator : Nat
  /-- 面积公顷数的正分母，调用定理时须证明大于零。 -/
  areaHectaresDenominator : Nat
  /-- 拟处罚款总额，单位：分。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art40Basis (f : Art40Facts) : FactStatus :=
  FactStatus.all [f.forProfitTreatment, f.violatesLaw, f.worsensDesertification]

@[legal_model] def art40StopOrder (f : Art40Facts) : FactStatus :=
  (art40Basis f).and f.competentReceivingDepartment

/-- 5000元=500000分，50000元=5000000分；按每公顷比例以交叉相乘精确检查。 -/
@[legal_model] def art40FineRange (f : Art40Facts) : FactStatus :=
  FactStatus.ofBool (decide (0 < f.areaHectaresDenominator ∧
    500000 * f.areaHectaresNumerator ≤ f.fineFen * f.areaHectaresDenominator ∧
    f.fineFen * f.areaHectaresDenominator ≤ 5000000 * f.areaHectaresNumerator))

@[legal_model] def art40FineAuthorization (f : Art40Facts) : FactStatus :=
  ((art40Basis f).and f.competentReceivingDepartment).and (art40FineRange f)

@[legal_source] def art40 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 40, "1"⟩
  quotation := "违反本法规定，进行营利性治沙活动，造成土地沙化加重的，由县级以上地方人民政府负责受理营利性治沙申请的行政主管部门责令停止违法行为，可以并处每公顷五千元以上五万元以下的罚款。"

@[legal_model] def art40Model :
    LegalModel (Art40Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art40, methods := [.literal]
     conclusion := "违反本法规定进行营利性治沙造成沙化加重，由受理申请的部门责令停止；可并处罚款为每公顷5000元以上5万元以下，两端均含。罚款为裁量而非必须。"
     scopeNote := "仅检验第40条触发与每公顷罚款区间；不判断面积测量、实际裁量、其他法律处罚或第41条治理费用倍数罚款。"
     assumptions := ["金额单位换算为分：1元=100分。面积以公顷的精确分子/正分母表示，按比例交叉相乘，不指定舍入方法。"]
     externalFacts := ["营利性治沙、违反本法、沙化加重、部门资格、面积与拟罚金额。"] },
   fun f =>
     (art40Basis f, art40StopOrder f, art40FineRange f, art40FineAuthorization f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art40_basis_iff (f : Art40Facts) :
    art40Basis f = .established ↔
      f.forProfitTreatment = .established ∧ f.violatesLaw = .established ∧
      f.worsensDesertification = .established := by
  unfold art40Basis
  simp [FactStatus.all_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。面积为正分母公顷数，区间两端均含。 -/
theorem art40_fine_range_iff (f : Art40Facts) (hd : 0 < f.areaHectaresDenominator) :
    art40FineRange f = .established ↔
      500000 * f.areaHectaresNumerator ≤ f.fineFen * f.areaHectaresDenominator ∧
      f.fineFen * f.areaHectaresDenominator ≤ 5000000 * f.areaHectaresNumerator := by
  unfold art40FineRange
  by_cases h : 500000 * f.areaHectaresNumerator ≤
        f.fineFen * f.areaHectaresDenominator ∧
      f.fineFen * f.areaHectaresDenominator ≤
        5000000 * f.areaHectaresNumerator
  · simp [FactStatus.ofBool, h, hd]
  · simp [FactStatus.ofBool, h, hd]

/-- 防误报；不作为缺陷入库；待法学复核。一公顷时5000元与5万元端点及越界值。 -/
theorem art40_fine_endpoints :
    art40FineRange ⟨.established, .established, .established, .established,
        1, 1, 500000⟩ = .established ∧
    art40FineRange ⟨.established, .established, .established, .established,
        1, 1, 499999⟩ = .negated ∧
    art40FineRange ⟨.established, .established, .established, .established,
        1, 1, 5000000⟩ = .established ∧
    art40FineRange ⟨.established, .established, .established, .established,
        1, 1, 5000001⟩ = .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。零面积不是实际治沙面积，只显示算术边界。 -/
theorem art40_zero_area_boundary (fine : Nat) :
    art40FineRange ⟨.established, .established, .established, .established,
        0, 1, fine⟩ = .established ↔ fine = 0 := by
  unfold art40FineRange
  by_cases h : fine = 0
  · subst fine
    simp [FactStatus.ofBool]
  · simp [FactStatus.ofBool, h]

/-! ## 第42条：擅自进入他人治理范围的责任 -/

@[legal_model] structure Art42Facts where
  inOthersTreatmentArea : FactStatus
  consentObtained : FactStatus
  treatmentActivity : FactStatus
  developmentOrUseActivity : FactStatus
  competentReceivingDepartment : FactStatus
  lossToOperator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42Violation (f : Art42Facts) : FactStatus :=
  (f.inOthersTreatmentArea.and f.consentObtained.not).and
    (f.treatmentActivity.or f.developmentOrUseActivity)

@[legal_model] def art42StopOrder (f : Art42Facts) : FactStatus :=
  (art42Violation f).and f.competentReceivingDepartment

@[legal_model] def art42Compensation (f : Art42Facts) : FactStatus :=
  (art42Violation f).and f.lossToOperator

@[legal_source] def art42 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 42, "1"⟩
  quotation := "违反本法第二十八条第二款规定，未经治理者同意，擅自在他人的治理范围内从事治理或者开发利用活动的，由县级以上地方人民政府负责受理营利性治沙申请的行政主管部门责令停止违法行为；给治理者造成损失的，应当赔偿损失。"

@[legal_model] def art42Model :
    LegalModel (Art42Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art42, methods := [.literal]
     conclusion := "未经治理者同意，在他人的治理范围内从事治理或开发利用活动，由受理营利性治沙申请的部门责令停止；造成损失应赔偿。"
     scopeNote := "仅第42条要件与效果；第28条第2款原文未在所给条文范围，不另行引用。不计算损失金额或赔偿范围。"
     externalFacts := ["他人治理范围、同意状态、活动类别、部门资格及损失事实。"] },
   fun f => (art42Violation f, art42StopOrder f, art42Compensation f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art42_violation_iff (f : Art42Facts) :
    art42Violation f = .established ↔
      f.inOthersTreatmentArea = .established ∧ f.consentObtained = .negated ∧
      (f.treatmentActivity = .established ∨ f.developmentOrUseActivity = .established) := by
  have hnot : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  unfold art42Violation
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff, hnot, hor]
  simp only [and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art42_stop_iff (f : Art42Facts) :
    art42StopOrder f = .established ↔
      art42Violation f = .established ∧
      f.competentReceivingDepartment = .established := by
  unfold art42StopOrder
  rw [FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art42_compensation_iff (f : Art42Facts) :
    art42Compensation f = .established ↔
      art42Violation f = .established ∧ f.lossToOperator = .established := by
  unfold art42Compensation
  rw [FactStatus.and_eq_established_iff]

/-! ## 第43条：五项行政处分情形与责任渠道 -/

@[legal_model] structure Art43Facts where
  art15 : Art15Facts
  art16 : Art16Facts
  art20 : Art20Facts
  art22 : Art22Facts
  /-- 属于直接负责的主管人员或其他直接责任人员。 -/
  isResponsiblePerson : FactStatus
  /-- 依法属于可以给予行政处分的人员对象；由外部法律定性，不能仅由雇佣属性推定。 -/
  administrativeSanctionSubject : FactStatus
  /-- 所在单位依法有权给予行政处分。 -/
  employerSanctionPower : FactStatus
  /-- 监察机关依法具有处分管辖。 -/
  supervisoryOrganJurisdiction : FactStatus
  /-- 上级行政主管部门依法具有处分管辖。 -/
  superiorDepartmentJurisdiction : FactStatus
  /-- 其他法律是否提供责任渠道，仅供候选解释对照，不属于第43条字面渠道。 -/
  otherLawRemedyBasis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art43Grounds where
  failureToReportOrDirect : FactStatus
  unlawfulFellingApproval : FactStatus
  unlawfulReclamationApproval : FactStatus
  unlawfulResettlement : FactStatus
  unlawfulConstruction : FactStatus
  anyGround : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43Grounds (f : Art43Facts) : Art43Grounds :=
  let g1 := art15Breach f.art15
  let g2 := art16ApprovalViolation f.art16
  let g3 := art20ReclamationApprovalViolation f.art20
  let g4 := art22ResettlementViolation f.art22
  let g5 := art22ConstructionViolation f.art22
  ⟨g1, g2, g3, g4, g5, (((g1.or g2).or g3).or g4).or g5⟩

@[legal_source] def art43 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 43, "1"⟩
  quotation := "违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员，由所在单位、监察机关或者上级行政主管部门依法给予行政处分： （一）违反本法第十五条第一款规定，发现土地发生沙化或者沙化程度加重不及时报告的，或者收到报告后不责成有关行政主管部门采取措施的； （二）违反本法第十六条第二款、第三款规定，批准采伐防风固沙林网、林带的； （三）违反本法第二十条规定，批准在沙漠边缘地带和林地、草原开垦耕地的； （四）违反本法第二十二条第二款规定，在沙化土地封禁保护区范围内安置移民的； （五）违反本法第二十二条第三款规定，未经批准在沙化土地封禁保护区范围内进行修建铁路、公路等建设活动的。"

@[legal_model] def art43GroundsModel : LegalModel (Art43Facts → Art43Grounds) :=
  ⟨{ source := art43, methods := [.literal, .systematic]
     supporting := [⟨art15p1, .relatedProvision, "第43条第（一）项援引第15条第1款。"⟩,
        ⟨art16p2, .relatedProvision, "第43条第（二）项援引第16条第2款。"⟩,
        ⟨art16p3, .relatedProvision, "第43条第（二）项援引第16条第3款。"⟩,
        ⟨art20, .relatedProvision, "第43条第（三）项援引第20条。"⟩,
        ⟨art22p2, .relatedProvision, "第43条第（四）项援引第22条第2款。"⟩,
        ⟨art22p3, .relatedProvision, "第43条第（五）项援引第22条第3款。"⟩]
     conclusion := "第43条五项情形分别对应第15条第1款不及时报告或不责成、第16条第2/3款违法批准采伐、第20条违法批准开垦、第22条第2款安置移民、第22条第3款未经批准建设；任一项成立即进入本条第1款责任条款。"
     scopeNote := "逐项按被援引条款要件判断；不把五项之外情形补入，也不把其他法律处罚当作本条明列情形。"
     externalFacts := ["各被援引条款的事实状态。"] }, art43Grounds⟩

@[legal_model] structure Art43ExpressRemedies where
  administrativeSanction : FactStatus
  /-- 本条字面未规定的对单位罚款渠道以 negated 表示“未列明”，不是事实否定。 -/
  unitFine : FactStatus
  /-- 本条字面未规定的责令停止建设渠道。 -/
  stopConstruction : FactStatus
  /-- 本条字面未规定的拆除或恢复原状渠道。 -/
  demolitionOrRestoration : FactStatus
  /-- 本条字面未规定的没收违法所得渠道。 -/
  confiscation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43Remedies (f : Art43Facts) : Art43ExpressRemedies :=
  let grounds := (art43Grounds f).anyGround
  let authority :=
    (f.employerSanctionPower.or f.supervisoryOrganJurisdiction).or
      f.superiorDepartmentJurisdiction
  let admin :=
    (((grounds.and f.isResponsiblePerson).and f.administrativeSanctionSubject).and
      authority)
  ⟨admin, .negated, .negated, .negated, .negated⟩

@[legal_model] def art43ResponsibilityModel :
    LegalModel (Art43Facts → Art43ExpressRemedies) :=
  ⟨{ source := art43, methods := [.literal]
     conclusion := "第43条字面责任方式为对直接负责的主管人员和其他直接责任人员由所在单位、监察机关或者上级行政主管部门依法给予行政处分；本条未另列对单位罚款、责令停止建设、拆除恢复或没收违法所得。"
     scopeNote := "仅刻画第43条条文明列渠道。administrativeSanctionSubject及三条处分权路径均为需要外部核定的法律资格事实；unitFine等字段negated仅表示本条文未列该渠道，不表示其他法律、行政法规或刑法不能补充。"
     assumptions := ["同一违法行为、同一责任人员与同一处分权路径。"]
     externalFacts := ["五项情形成立状态、责任人员身份、行政处分对象资格、所在单位/监察机关/上级主管部门处分权限及其他法律是否提供责任渠道。"] },
   art43Remedies⟩

/-- 防误报；不作为缺陷入库；待法学复核。第43条第（一）项与第15条第1款一致。 -/
theorem art43_ground1_iff (f : Art43Facts) :
    (art43Grounds f).failureToReportOrDirect = .established ↔
      (f.art15.discovered = .established ∧ f.art15.reportedTimely = .negated) ∨
      (f.art15.receivedReport = .established ∧ f.art15.directedMeasures = .negated) := by
  change art15Breach f.art15 = .established ↔ _
  exact art15_breach_iff f.art15

/-- 防误报；不作为缺陷入库；待法学复核。第43条第（二）项与第16条第2/3款一致。 -/
theorem art43_ground2_iff (f : Art43Facts) :
    (art43Grounds f).unlawfulFellingApproval = .established ↔
      f.art16.proposedFelling = .established ∧
      (f.art16.tendingRenewal = .negated ∨ f.art16.successorPrepared = .negated ∨
        f.art16.difficultRegenerationArea = .established) := by
  change art16ApprovalViolation f.art16 = .established ↔ _
  exact art16_violation_iff f.art16

/-- 防误报；不作为缺陷入库；待法学复核。第43条第（三）项与第20条一致。 -/
theorem art43_ground3_iff (f : Art43Facts) :
    (art43Grounds f).unlawfulReclamationApproval = .established ↔
      f.art20.approvalOfReclamation = .established ∧
      (f.art20.desertEdge = .established ∨ f.art20.forestLand = .established ∨
        f.art20.grassland = .established) := by
  change art20ReclamationApprovalViolation f.art20 = .established ↔ _
  exact art20_reclamation_violation_iff f.art20

/-- 防误报；不作为缺陷入库；待法学复核。第43条第（四）项与第22条第2款安置移民禁止一致。 -/
theorem art43_ground4_iff (f : Art43Facts) :
    (art43Grounds f).unlawfulResettlement = .established ↔
      f.art22.inClosedArea = .established ∧ f.art22.resettledMigrants = .established := by
  change art22ResettlementViolation f.art22 = .established ↔ _
  exact art22_resettlement_iff f.art22

/-- 防误报；不作为缺陷入库；待法学复核。第43条第（五）项与第22条第3款未经同意建设一致。 -/
theorem art43_ground5_iff (f : Art43Facts) :
    (art43Grounds f).unlawfulConstruction = .established ↔
      f.art22.inClosedArea = .established ∧ f.art22.constructionActivity = .established ∧
      f.art22.stateCouncilOrDesignatedConsent = .negated := by
  change art22ConstructionViolation f.art22 = .established ↔ _
  exact art22_construction_iff f.art22

/-- 防误报；不作为缺陷入库；待法学复核。任一情形成立即触发第43条责任入口。 -/
theorem art43_any_ground_iff (f : Art43Facts) :
    (art43Grounds f).anyGround = .established ↔
      (art43Grounds f).failureToReportOrDirect = .established ∨
      (art43Grounds f).unlawfulFellingApproval = .established ∨
      (art43Grounds f).unlawfulReclamationApproval = .established ∨
      (art43Grounds f).unlawfulResettlement = .established ∨
      (art43Grounds f).unlawfulConstruction = .established := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp only [art43Grounds, hor]
  simp only [or_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。行政处分须同时具备情形、人员、对象资格与处分权路径。 -/
theorem art43_admin_sanction_iff (f : Art43Facts) :
    (art43Remedies f).administrativeSanction = .established ↔
      (art43Grounds f).anyGround = .established ∧
      f.isResponsiblePerson = .established ∧
      f.administrativeSanctionSubject = .established ∧
      (f.employerSanctionPower = .established ∨
        f.supervisoryOrganJurisdiction = .established ∨
        f.superiorDepartmentJurisdiction = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  unfold art43Remedies
  dsimp only
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_established_iff, hor, hor]
  simp only [and_assoc, or_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。第43条字面未列单位罚款等渠道，不等于其他法律空白。 -/
theorem art43_express_scope (f : Art43Facts) :
    (art43Remedies f).unitFine = .negated ∧
    (art43Remedies f).stopConstruction = .negated ∧
    (art43Remedies f).demolitionOrRestoration = .negated ∧
    (art43Remedies f).confiscation = .negated := by
  simp [art43Remedies]

/-- 防误报；不作为缺陷入库；待法学复核。合成场景：私营单位未经批准在封禁保护区修路且未破坏植被，
其人员非行政处分对象、三条处分权路径均否定时，第43条字面行政处分与四项法定渠道均未触发，
第38条破坏植被责任亦未触发；不判断其他法律能否补充，不认定为缺陷。 -/
theorem art43_private_construction_literal_gap (f : Art43Facts)
    (harea : f.art22.inClosedArea = .established)
    (hconstruction : f.art22.constructionActivity = .established)
    (hnoconsent : f.art22.stateCouncilOrDesignatedConsent = .negated)
    (hnoveg : f.art22.destructiveVegetationActivity = .negated)
    (hperson : f.isResponsiblePerson = .established)
    (hsubject : f.administrativeSanctionSubject = .negated)
    (hemployer : f.employerSanctionPower = .negated)
    (hsuper : f.supervisoryOrganJurisdiction = .negated)
    (hdept : f.superiorDepartmentJurisdiction = .negated) :
    let grounds := art43Grounds f
    let remedies := art43Remedies f
    let s38 : Art38Facts := ⟨f.art22, .established, .negated, .negated⟩
    grounds.unlawfulConstruction = .established ∧
    grounds.anyGround = .established ∧
    art22VegetationViolation f.art22 = .negated ∧
    art38StopOrder s38 = .negated ∧
    remedies.administrativeSanction = .negated ∧
    remedies.unitFine = .negated ∧
    remedies.stopConstruction = .negated ∧
    remedies.demolitionOrRestoration = .negated ∧
    remedies.confiscation = .negated := by
  have hg5 : (art43Grounds f).unlawfulConstruction = .established :=
    (art43_ground5_iff f).mpr ⟨harea, hconstruction, hnoconsent⟩
  have hany : (art43Grounds f).anyGround = .established :=
    (art43_any_ground_iff f).mpr (Or.inr (Or.inr (Or.inr (Or.inr hg5))))
  have hveg : art22VegetationViolation f.art22 = .negated := by
    unfold art22VegetationViolation
    rw [hnoveg]
    cases f.art22.inClosedArea <;> rfl
  let s38 : Art38Facts := ⟨f.art22, .established, .negated, .negated⟩
  have hstop38 : art38StopOrder s38 = .negated := by
    unfold art38StopOrder
    rw [hveg]
    rfl
  have hpath : ((f.employerSanctionPower.or f.supervisoryOrganJurisdiction).or
      f.superiorDepartmentJurisdiction) = .negated := by
    simp [hemployer, hsuper, hdept, FactStatus.or]
  have hadmin : (art43Remedies f).administrativeSanction = .negated := by
    unfold art43Remedies
    simp [hany, hperson, hsubject, hpath, FactStatus.and]
  have hscope := art43_express_scope f
  exact ⟨hg5, hany, hveg, hstop38, hadmin, hscope.1, hscope.2.1, hscope.2.2.1,
    hscope.2.2.2⟩

/-- 未采纳候选解释：仅按第43条字面行政处分渠道判断是否存在可执行责任。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "第43条字面责任渠道候选解释，unverified 未进入现行规则集"]
def art43LiteralReading : Interpretation.Candidate Art43Facts where
  id := "desertification-art43-literal-channels"
  provisionId := "cn_07_012#art43"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国防沙治沙法》第43条（2018-10-26修正文本）"
             scopeNote := "仅核对第43条字面列明渠道，不确定其他法律是否存在补充责任。" }
  status := .unverified
  applies := fun f => (art43Grounds f).unlawfulConstruction = .established
  holds := fun f => (art43Remedies f).administrativeSanction = .established

/-- 未采纳候选解释：其他法律可能补充责任的外部边界假设。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "第43条其他法律补充边界候选解释，unverified 未进入现行规则集"]
def art43OtherLawReading : Interpretation.Candidate Art43Facts where
  id := "desertification-art43-other-law-boundary"
  provisionId := "cn_07_012#art43"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "其他法律补充责任的待核假设（行政处罚法、刑法、其他生态法规）"
             scopeNote := "仅把其他法律是否提供责任渠道作为外部待核事实，不主张任何具体条文已可适用。" }
  status := .unverified
  applies := fun f => (art43Grounds f).unlawfulConstruction = .established
  holds := fun f => (art43Remedies f).administrativeSanction = .established ∨
    f.otherLawRemedyBasis = .established

/-- 防误报；不作为缺陷入库；待法学复核。两候选解释均未进入现行集，并在其他法律补充事实不同时分歧。 -/
theorem art43_candidates_unverified_and_disagree :
    art43LiteralReading.isCurrent = false ∧
    art43OtherLawReading.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : Art43Facts => (art43Grounds f).unlawfulConstruction = .established)
      art43LiteralReading.holds art43OtherLawReading.holds := by
  let f : Art43Facts :=
    { art15 := ⟨.negated, .established, .negated, .established⟩
      art16 := ⟨.negated, .established, .established, .negated⟩
      art20 := ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩
      art22 := ⟨.established, .negated, .negated, .established, .negated⟩
      isResponsiblePerson := .established
      administrativeSanctionSubject := .negated
      employerSanctionPower := .negated
      supervisoryOrganJurisdiction := .negated
      superiorDepartmentJurisdiction := .negated
      otherLawRemedyBasis := .established }
  have hliteral : art43LiteralReading.isCurrent = false := by decide
  have hother : art43OtherLawReading.isCurrent = false := by decide
  have hg5 : (art43Grounds f).unlawfulConstruction = .established := by
    rw [art43_ground5_iff]
    exact ⟨by decide, by decide, by decide⟩
  have hany : (art43Grounds f).anyGround = .established :=
    (art43_any_ground_iff f).mpr (Or.inr (Or.inr (Or.inr (Or.inr hg5))))
  have hadmin : (art43Remedies f).administrativeSanction = .negated := by
    unfold art43Remedies
    simp [hany, f, FactStatus.and, FactStatus.or]
  have hnotlit : ¬ art43LiteralReading.holds f := by
    unfold art43LiteralReading
    dsimp only
    rw [hadmin]
    decide
  have hoth : art43OtherLawReading.holds f := by
    unfold art43OtherLawReading
    dsimp only
    exact Or.inr rfl
  refine ⟨hliteral, hother, ⟨f, hg5, Or.inr ⟨hoth, hnotlit⟩⟩⟩

/-! ## 第44条：截留、挪用防沙治沙资金的责任渠道 -/

@[legal_model] structure Art44Facts where
  funds : Art37FundsFacts
  /-- 属于直接负责的主管人员或其他直接责任人员。 -/
  isResponsiblePerson : FactStatus
  /-- 依法属于可以给予行政处分的人员对象；由外部法律定性。 -/
  administrativeSanctionSubject : FactStatus
  /-- 监察机关依法具有处分管辖。 -/
  supervisoryOrganPath : FactStatus
  /-- 上级行政主管部门依法具有处分管辖。 -/
  superiorDepartmentPath : FactStatus
  /-- 构成犯罪。 -/
  crimeEstablished : FactStatus
  /-- 其他法律是否提供责任渠道，仅供候选解释对照，不属于第44条字面渠道。 -/
  otherLawRemedyBasis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44AdministrativeSanction (f : Art44Facts) : FactStatus :=
  ((((art37Diversion f.funds).and f.isResponsiblePerson).and
      f.administrativeSanctionSubject).and
    (f.supervisoryOrganPath.or f.superiorDepartmentPath))

@[legal_model] def art44CriminalLiability (f : Art44Facts) : FactStatus :=
  (art37Diversion f.funds).and f.crimeEstablished

@[legal_model] structure Art44ExpressRemedies where
  administrativeSanction : FactStatus
  criminalLiability : FactStatus
  /-- 本条第1款字面未列对单位罚款，negated 表示未列明而非事实否定。 -/
  unitFine : FactStatus
  /-- 本条第1款字面未列追缴渠道。 -/
  disgorgement : FactStatus
  /-- 本条第1款字面未列责令退还渠道。 -/
  restitutionOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44Remedies (f : Art44Facts) : Art44ExpressRemedies :=
  ⟨art44AdministrativeSanction f, art44CriminalLiability f,
    .negated, .negated, .negated⟩

@[legal_source] def art44 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_012", "2018-10-26", .ordinary 44, "1"⟩
  quotation := "违反本法第三十七条第一款规定，截留、挪用防沙治沙资金的，对直接负责的主管人员和其他直接责任人员，由监察机关或者上级行政主管部门依法给予行政处分；构成犯罪的，依法追究刑事责任。"

@[legal_model] def art44Model : LegalModel (Art44Facts → Art44ExpressRemedies) :=
  ⟨{ source := art44, methods := [.literal, .systematic]
     supporting := [⟨art37p1, .relatedProvision, "第44条以违反第37条第1款为责任前提；第37条第1款义务主体为任何单位和个人。"⟩]
     conclusion := "违反第37条第1款截留、挪用资金，对直接负责的主管人员和其他直接责任人员由监察机关或上级行政主管部门依法给予行政处分；构成犯罪的依法追究刑事责任。"
     scopeNote := "仅刻画第44条字面渠道。直接责任人员身份、行政处分对象资格、监察机关或上级主管部门路径、犯罪构成及其他法律补充均为外部核定事实。unitFine、disgorgement、restitutionOrder 的 negated 仅表示本条文未列该渠道，不表示其他法律不能规定处罚、追缴或退还，也不认定立法缺陷。"
     assumptions := ["同一资金截留、挪用行为与同一责任人员。"]
     externalFacts := ["第37条第1款违反事实、责任人员身份、行政处分对象资格、处分权路径、犯罪构成及其他法律是否提供责任渠道。"] },
   art44Remedies⟩

/-- 防误报；不作为缺陷入库；待法学复核。行政处分须同时具备违反第37条第1款、责任人员、对象资格与处分权路径。 -/
theorem art44_admin_sanction_iff (f : Art44Facts) :
    (art44Remedies f).administrativeSanction = .established ↔
      art37Diversion f.funds = .established ∧
      f.isResponsiblePerson = .established ∧
      f.administrativeSanctionSubject = .established ∧
      (f.supervisoryOrganPath = .established ∨
        f.superiorDepartmentPath = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  unfold art44Remedies art44AdministrativeSanction
  dsimp only
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_established_iff, hor]
  simp only [and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。刑事责任以违反第37条第1款且构成犯罪为条件。 -/
theorem art44_criminal_iff (f : Art44Facts) :
    (art44Remedies f).criminalLiability = .established ↔
      art37Diversion f.funds = .established ∧ f.crimeEstablished = .established := by
  unfold art44Remedies art44CriminalLiability
  rw [FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。第44条字面未列单位罚款、追缴或责令退还。 -/
theorem art44_express_scope (f : Art44Facts) :
    (art44Remedies f).unitFine = .negated ∧
    (art44Remedies f).disgorgement = .negated ∧
    (art44Remedies f).restitutionOrder = .negated := by
  simp [art44Remedies]

/-- 防误报；不作为缺陷入库；待法学复核。合成场景：任何单位或个人截留资金且未构成犯罪，
责任人员非行政处分对象、监察与上级主管路径均否定时，第37条第1款义务仍成立，
但第44条字面两项渠道及三项未列渠道均未触发；不判断其他法律补充，不认定为缺陷。 -/
theorem art44_private_noncrime_literal_gap (f : Art44Facts)
    (hf : art37Diversion f.funds = .established)
    (hperson : f.isResponsiblePerson = .established)
    (hsubject : f.administrativeSanctionSubject = .negated)
    (hsuper : f.supervisoryOrganPath = .negated)
    (hdept : f.superiorDepartmentPath = .negated)
    (hcrime : f.crimeEstablished = .negated) :
    let remedies := art44Remedies f
    art37Diversion f.funds = .established ∧
    remedies.administrativeSanction = .negated ∧
    remedies.criminalLiability = .negated ∧
    remedies.unitFine = .negated ∧
    remedies.disgorgement = .negated ∧
    remedies.restitutionOrder = .negated := by
  have hadmin : (art44Remedies f).administrativeSanction = .negated := by
    unfold art44Remedies art44AdministrativeSanction
    dsimp only
    rw [hf, hperson, hsubject, hsuper, hdept]
    rfl
  have hcrim : (art44Remedies f).criminalLiability = .negated := by
    unfold art44Remedies art44CriminalLiability
    rw [hf, hcrime]
    rfl
  have hscope := art44_express_scope f
  exact ⟨hf, hadmin, hcrim, hscope.1, hscope.2.1, hscope.2.2⟩

/-- 未采纳候选解释：仅按第44条字面行政处分或刑事路径判断可执行责任。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "第44条字面责任渠道候选解释，unverified 未进入现行规则集"]
def art44LiteralReading : Interpretation.Candidate Art44Facts where
  id := "desertification-art44-literal-channels"
  provisionId := "cn_07_012#art44"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国防沙治沙法》第44条（2018-10-26修正文本）"
             scopeNote := "仅核对第44条字面行政处分与刑事路径，不确定其他法律是否补充单位处罚或追缴退还。" }
  status := .unverified
  applies := fun f => art37Diversion f.funds = .established
  holds := fun f =>
    (art44Remedies f).administrativeSanction = .established ∨
      (art44Remedies f).criminalLiability = .established

/-- 未采纳候选解释：其他法律可能补充责任的系统解释边界假设。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "第44条其他法律补充边界候选解释，unverified 未进入现行规则集"]
def art44OtherLawReading : Interpretation.Candidate Art44Facts where
  id := "desertification-art44-other-law-boundary"
  provisionId := "cn_07_012#art44"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "其他法律补充责任的待核假设（行政处罚法、刑法、其他生态法规）"
             scopeNote := "仅把其他法律是否提供责任渠道作为外部待核事实，不主张任何具体条文已可适用。" }
  status := .unverified
  applies := fun f => art37Diversion f.funds = .established
  holds := fun f =>
    (art44Remedies f).administrativeSanction = .established ∨
      (art44Remedies f).criminalLiability = .established ∨
      f.otherLawRemedyBasis = .established

/-- 防误报；不作为缺陷入库；待法学复核。两候选解释均未进入现行集，并在其他法律补充事实不同时分歧。 -/
theorem art44_candidates_unverified_and_disagree :
    art44LiteralReading.isCurrent = false ∧
    art44OtherLawReading.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : Art44Facts => art37Diversion f.funds = .established)
      art44LiteralReading.holds art44OtherLawReading.holds := by
  let f : Art44Facts :=
    { funds := ⟨.established, .negated⟩
      isResponsiblePerson := .established
      administrativeSanctionSubject := .negated
      supervisoryOrganPath := .negated
      superiorDepartmentPath := .negated
      crimeEstablished := .negated
      otherLawRemedyBasis := .established }
  have hliteral : art44LiteralReading.isCurrent = false := by decide
  have hother : art44OtherLawReading.isCurrent = false := by decide
  have hf : art37Diversion f.funds = .established := by
    unfold art37Diversion; rw [show f.funds.intercepted = .established from rfl]
    rfl
  have hboth : (art44Remedies f).administrativeSanction = .negated ∧
      (art44Remedies f).criminalLiability = .negated := by
    constructor
    · unfold art44Remedies art44AdministrativeSanction
      dsimp only
      rw [hf]
      rfl
    · unfold art44Remedies art44CriminalLiability
      rw [hf]
      rfl
  have hnotlit : ¬ art44LiteralReading.holds f := by
    unfold art44LiteralReading
    dsimp only
    rw [hboth.1, hboth.2]
    decide
  have hoth : art44OtherLawReading.holds f := by
    unfold art44OtherLawReading
    dsimp only
    exact Or.inr (Or.inr rfl)
  refine ⟨hliteral, hother, ⟨f, hf, Or.inr ⟨hoth, hnotlit⟩⟩⟩

/-! ## 合成边界对照 -/

example :
    art15Breach ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art15Breach ⟨.established, .established, .negated, .established⟩ = .negated := by
  decide

example :
    art16ApprovalViolation ⟨.established, .established, .established, .established⟩ =
      .established ∧
    art16ApprovalViolation ⟨.established, .established, .negated, .negated⟩ =
      .established ∧
    art16ApprovalViolation ⟨.established, .established, .established, .negated⟩ =
      .negated := by
  decide

example :
    art22ConstructionViolation ⟨.established, .negated, .negated, .established, .negated⟩ =
      .established ∧
    art22ConstructionViolation ⟨.established, .negated, .negated, .established, .undetermined⟩ =
      .undetermined ∧
    art22ConstructionViolation ⟨.established, .negated, .negated, .established, .established⟩ =
      .negated := by
  decide

example :
    art37Diversion ⟨.negated, .negated⟩ = .negated ∧
    art37Diversion ⟨.established, .negated⟩ = .established ∧
    art37Diversion ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Desertification
