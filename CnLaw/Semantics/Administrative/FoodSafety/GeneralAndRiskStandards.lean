import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国食品安全法》总则、风险监测评估与食品安全标准（第1–32条）

2025 年 9 月 12 日第十四届全国人民代表大会常务委员会第十七次会议通过《关于修改〈中华人民共和国食品安全法〉的决定》，
自 2025 年 12 月 1 日起施行（全国目录 `cn_04_052`，官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/食品安全法`）。

## 已建模条款与阅读导航
1. **第一章 总则（第1–13条）**：
   - 第1–4条：立法宗旨、境内六类适用活动及食用农产品四项例外留归规则、四项工作原则、食品生产经营者主体责任；
   - 第5–8条：国务院食安委/食安监管/卫生行政及其他部门分工、县级以上地方政府统一领导与派出机构、分级评议考核责任制、规划预算保障与部门协作；
   - 第9–13条：行业协会自律与消协社会监督、政府宣传与新闻媒体真实公正报道、科研与农药减毒淘汰、社会举报知情建议权及突出贡献表彰奖励。
2. **第二章 食品安全风险监测和评估（第14–23条）**：
   - 第14–16条：国家与省级风险监测计划方案、技术机构数据真实报送与市场价购样、隐患监测通报及进一步调查；
   - 第17–20条：风险评估体系（免费且市场价购样、农兽药评估专家参与）、第18条六项强制评估触发、第19条部委建议直接衔接第18条触发、第20条卫生与农业信息互通；
   - 第21–23条：不安全结论三重强制响应（公告停用、停止生产经营、立即制修订国标）、高风险综合分析警示公布及四原则风险交流。
3. **第三章 食品安全标准（第24–32条）**：
   - 第24–26条：标准宗旨、强制性标准排他规则（除食品安全标准外不得另行制定食品强制性标准）、八项法定标准内容；
   - 第27–28条：国标/农兽药残留/畜禽屠宰三轨制定权限划分、科学评估依据与公开征求意见及审评委员会审查通过；
   - 第29–32条：地方特色食品无国标方得制定地标及国标出台即行废止、严于国标/地标的企业标准本企业适用与备案、省级网站免费查阅下载及跟踪评价与问题立即报告。

## 共用计算口径与模型边界
- 全部事实前提采用三态 `FactStatus`（已核定成立 / 已核定否定 / 事实未决），未查明事实保持 `.undetermined`，绝不静默塌缩为否定。
- 本模块采用行内 `SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩` 锚定全部条款，与主分支既有 `FoodSafety/Control.lean` 及开放 PR 严格保持条款与文件双重互斥。
-/

namespace CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards

open CnLaw CnLaw.Organization CnLaw.LegalModel

@[legal_auxiliary "三态多前提析取组合助手"]
def fsAny : List FactStatus → FactStatus
  | [] => .negated
  | [x] => x
  | x :: xs => x.or (fsAny xs)

@[legal_auxiliary "三态析取肯定充要引理"]
theorem fs_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
theorem fs_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
theorem fs_and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
theorem fs_not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态布尔转换肯定充要引理"]
theorem fs_ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三态布尔转换否定充要引理"]
theorem fs_ofBool_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-! ## 第一章 总则（第1–13条） -/

/-- 第1条立法宗旨核查输入。 -/
@[legal_model] structure Art1PurposeFacts where
  ensuresFoodSafety : FactStatus
  protectsPublicHealth : FactStatus
  protectsLifeSafety : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：保证食品安全、保障公众身体健康和生命安全。 -/
@[legal_model] def art1PurposeModel : LegalModel (Art1PurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 1) "1"
    "为了保证食品安全，保障公众身体健康和生命安全，制定本法。").literalModel
    "本法以保证食品安全、保障公众身体健康和生命安全为三重核心立法宗旨，作为全法解释与适用基准。"
    "三项宗旨前提均以三态事实表示，缺一则整体符合性为否定，未查明则保持未决。"
    (fun f => FactStatus.all [f.ensuresFoodSafety, f.protectsPublicHealth, f.protectsLifeSafety])

theorem art1_purpose_iff (f : Art1PurposeFacts) :
    (art1PurposeModel.expected f = .established ↔
      f.ensuresFoodSafety = .established ∧ f.protectsPublicHealth = .established ∧
      f.protectsLifeSafety = .established) ∧
    (art1PurposeModel.expected f = .negated ↔
      f.ensuresFoodSafety = .negated ∨ f.protectsPublicHealth = .negated ∨
      f.protectsLifeSafety = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art1PurposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第2条第1款明列的六类适用活动。 -/
@[legal_model, legal_non_action] inductive RegulatedActivity where
  | foodProductionOrOperation
  | foodAdditiveProductionOrOperation
  | foodRelatedProductProductionOrOperation
  | useOfAdditivesOrRelatedProducts
  | foodStorageAndTransport
  | safetyManagementOfFoodChain
  deriving DecidableEq, Repr

/-- 第2条适用范围及食用农产品例外核查输入。 -/
@[legal_model] structure Art2ScopeFacts where
  withinPrcTerritory : FactStatus
  item1FoodProdOrOp : FactStatus
  item2AdditiveProdOrOp : FactStatus
  item3RelatedProductProdOrOp : FactStatus
  item4UseOfAdditivesOrRelated : FactStatus
  item5FoodStorageAndTransport : FactStatus
  item6SafetyManagementOfFoodChain : FactStatus
  isEdibleAgriPrimaryProduct : FactStatus
  isEdibleAgriMarketSale : FactStatus
  isEdibleAgriQualityStandardFormulation : FactStatus
  isEdibleAgriSafetyInfoDisclosure : FactStatus
  isAgriInputsCoveredByThisLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第2条双输出：`(受本法一般调整, 食用农产品移交农产品质量安全法调整)`。 -/
@[legal_model] structure Art2ScopeResult where
  governedByFoodSafetyLaw : FactStatus
  governedByAgriQualityLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第2条：境内六类活动适用本法；食用农产品质量安全管理原则上遵守农产品质量安全法，但市场销售、质量安全标准制定、安全信息公布及农业投入品四类情形留归本法调整。 -/
@[legal_model] def art2ScopeModel : LegalModel (Art2ScopeFacts → Art2ScopeResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 2) "2"
    "供食用的源于农业的初级产品（以下称食用农产品）的质量安全管理，遵守《中华人民共和国农产品质量安全法》的规定。但是，食用农产品的市场销售、有关质量安全标准的制定、有关安全信息的公布和本法对农业投入品作出规定的，应当遵守本法的规定。").literalModel
    "境内六类食品及相关活动适用本法；若对象属食用农产品，则仅在市场销售、有关质量安全标准制定、安全信息公布或本法对农业投入品有规定四类留归情形下适用本法，其余环节遵守农产品质量安全法。"
    "第2条第1款六项活动均须位于中国境内；食用农产品四类留归情形与农产品质量安全法一般管辖严格互补。"
    (fun f =>
      let listedActivity := fsAny
        [f.item1FoodProdOrOp, f.item2AdditiveProdOrOp, f.item3RelatedProductProdOrOp,
         f.item4UseOfAdditivesOrRelated, f.item5FoodStorageAndTransport,
         f.item6SafetyManagementOfFoodChain]
      let inGeneralScope := f.withinPrcTerritory.and listedActivity
      let agriCarveIn := fsAny
        [f.isEdibleAgriMarketSale, f.isEdibleAgriQualityStandardFormulation,
         f.isEdibleAgriSafetyInfoDisclosure, f.isAgriInputsCoveredByThisLaw]
      let governedHere := inGeneralScope.and (f.isEdibleAgriPrimaryProduct.not.or agriCarveIn)
      let governedAgri := f.withinPrcTerritory.and (f.isEdibleAgriPrimaryProduct.and agriCarveIn.not)
      { governedByFoodSafetyLaw := governedHere
        governedByAgriQualityLaw := governedAgri })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 2) "1"
        "在中华人民共和国境内从事下列活动，应当遵守本法：\n\n（一）食品生产和加工（以下称食品生产），食品销售和餐饮服务（以下称食品经营）；\n\n（二）食品添加剂的生产经营；\n\n（三）用于食品的包装材料、容器、洗涤剂、消毒剂和用于食品生产经营的工具、设备（以下称食品相关产品）的生产经营；\n\n（四）食品生产经营者使用食品添加剂、食品相关产品；\n\n（五）食品的贮存和运输；\n\n（六）对食品、食品添加剂、食品相关产品的安全管理。")
        "第2条第1款列举境内适用本法的六类活动。"])

theorem art2_scope_iff (f : Art2ScopeFacts) :
    ((art2ScopeModel.expected f).governedByFoodSafetyLaw = .established ↔
      f.withinPrcTerritory = .established ∧
      (f.item1FoodProdOrOp = .established ∨ f.item2AdditiveProdOrOp = .established ∨
       f.item3RelatedProductProdOrOp = .established ∨ f.item4UseOfAdditivesOrRelated = .established ∨
       f.item5FoodStorageAndTransport = .established ∨ f.item6SafetyManagementOfFoodChain = .established) ∧
      (f.isEdibleAgriPrimaryProduct = .negated ∨
       f.isEdibleAgriMarketSale = .established ∨
       f.isEdibleAgriQualityStandardFormulation = .established ∨
       f.isEdibleAgriSafetyInfoDisclosure = .established ∨
       f.isAgriInputsCoveredByThisLaw = .established)) ∧
    ((art2ScopeModel.expected f).governedByFoodSafetyLaw = .negated ↔
      f.withinPrcTerritory = .negated ∨
      (f.item1FoodProdOrOp = .negated ∧ f.item2AdditiveProdOrOp = .negated ∧
       f.item3RelatedProductProdOrOp = .negated ∧ f.item4UseOfAdditivesOrRelated = .negated ∧
       f.item5FoodStorageAndTransport = .negated ∧ f.item6SafetyManagementOfFoodChain = .negated) ∨
      (f.isEdibleAgriPrimaryProduct = .established ∧
       f.isEdibleAgriMarketSale = .negated ∧
       f.isEdibleAgriQualityStandardFormulation = .negated ∧
       f.isEdibleAgriSafetyInfoDisclosure = .negated ∧
       f.isAgriInputsCoveredByThisLaw = .negated)) ∧
    ((art2ScopeModel.expected f).governedByAgriQualityLaw = .established ↔
      f.withinPrcTerritory = .established ∧ f.isEdibleAgriPrimaryProduct = .established ∧
      f.isEdibleAgriMarketSale = .negated ∧ f.isEdibleAgriQualityStandardFormulation = .negated ∧
      f.isEdibleAgriSafetyInfoDisclosure = .negated ∧ f.isAgriInputsCoveredByThisLaw = .negated) ∧
    ((art2ScopeModel.expected f).governedByAgriQualityLaw = .negated ↔
      f.withinPrcTerritory = .negated ∨ f.isEdibleAgriPrimaryProduct = .negated ∨
      f.isEdibleAgriMarketSale = .established ∨
      f.isEdibleAgriQualityStandardFormulation = .established ∨
      f.isEdibleAgriSafetyInfoDisclosure = .established ∨
      f.isAgriInputsCoveredByThisLaw = .established) := by
  rcases f with ⟨t, a1, a2, a3, a4, a5, a6, ag, s, q, d, inp⟩
  simp [art2ScopeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff,
    and_assoc, or_assoc]

@[legal_model] def art2RegulatedActivityListModel : LegalModel (List RegulatedActivity) :=
  art2ScopeModel.withExpected
    [.foodProductionOrOperation, .foodAdditiveProductionOrOperation,
     .foodRelatedProductProductionOrOperation, .useOfAdditivesOrRelatedProducts,
     .foodStorageAndTransport, .safetyManagementOfFoodChain]

@[legal_model] def art2RegulatedActivityMapping : EnumerationMapping art2RegulatedActivityListModel :=
  art2RegulatedActivityListModel.mapAtoms
    [("食品生产和加工（以下称食品生产），食品销售和餐饮服务（以下称食品经营）", .foodProductionOrOperation),
     ("食品添加剂的生产经营", .foodAdditiveProductionOrOperation),
     ("用于食品的包装材料、容器、洗涤剂、消毒剂和用于食品生产经营的工具、设备（以下称食品相关产品）的生产经营", .foodRelatedProductProductionOrOperation),
     ("食品生产经营者使用食品添加剂、食品相关产品", .useOfAdditivesOrRelatedProducts),
     ("食品的贮存和运输", .foodStorageAndTransport),
     ("对食品、食品添加剂、食品相关产品的安全管理", .safetyManagementOfFoodChain)]

/-- 第3条工作原则核查输入。 -/
@[legal_model] structure Art3PrinciplesFacts where
  preventionFirst : FactStatus
  riskManagement : FactStatus
  fullProcessControl : FactStatus
  socialCoGovernance : FactStatus
  scientificStrictSupervision : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：预防为主、风险管理、全程控制、社会共治及科学严格监管制度。 -/
@[legal_model] def art3PrinciplesModel : LegalModel (Art3PrinciplesFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 3) "1"
    "食品安全工作实行预防为主、风险管理、全程控制、社会共治，建立科学、严格的监督管理制度。").literalModel
    "食品安全工作须同时落实预防为主、风险管理、全程控制、社会共治四项原则并建立科学严格的监管制度。"
    "五项制度要求并列核查。"
    (fun f => FactStatus.all
      [f.preventionFirst, f.riskManagement, f.fullProcessControl,
       f.socialCoGovernance, f.scientificStrictSupervision])

theorem art3_principles_iff (f : Art3PrinciplesFacts) :
    (art3PrinciplesModel.expected f = .established ↔
      f.preventionFirst = .established ∧ f.riskManagement = .established ∧
      f.fullProcessControl = .established ∧ f.socialCoGovernance = .established ∧
      f.scientificStrictSupervision = .established) ∧
    (art3PrinciplesModel.expected f = .negated ↔
      f.preventionFirst = .negated ∨ f.riskManagement = .negated ∨
      f.fullProcessControl = .negated ∨ f.socialCoGovernance = .negated ∨
      f.scientificStrictSupervision = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art3PrinciplesModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第4条食品生产经营者主体责任核查输入。 -/
@[legal_model] structure Art4OperatorDutyFacts where
  isFoodProducerOrOperator : FactStatus
  compliesWithLawsAndStandards : FactStatus
  ensuresFoodSafety : FactStatus
  honestSelfDisciplined : FactStatus
  acceptsSocialSupervision : FactStatus
  deriving DecidableEq, Repr

/-- 第4条：食品生产经营者对其生产经营食品的安全负责并依法依标诚实经营。 -/
@[legal_model] def art4OperatorDutyModel : LegalModel (Art4OperatorDutyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 4) "2"
    "食品生产经营者应当依照法律、法规和食品安全标准从事生产经营活动，保证食品安全，诚信自律，对社会和公众负责，接受社会监督，承担社会责任。").literalModel
    "食品生产经营者对其生产经营食品的安全负首要责任，须依法依标生产经营、保证安全、诚信自律并接受社会监督。"
    "先核定主体资格，非食品生产经营者不触发本条义务。"
    (fun f => FactStatus.all
      [f.isFoodProducerOrOperator, f.compliesWithLawsAndStandards,
       f.ensuresFoodSafety, f.honestSelfDisciplined, f.acceptsSocialSupervision])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 4) "1" "食品生产经营者对其生产经营食品的安全负责。")
        "第4条第1款确立生产经营者安全主体责任。"])

theorem art4_operator_duty_iff (f : Art4OperatorDutyFacts) :
    (art4OperatorDutyModel.expected f = .established ↔
      f.isFoodProducerOrOperator = .established ∧ f.compliesWithLawsAndStandards = .established ∧
      f.ensuresFoodSafety = .established ∧ f.honestSelfDisciplined = .established ∧
      f.acceptsSocialSupervision = .established) ∧
    (art4OperatorDutyModel.expected f = .negated ↔
      f.isFoodProducerOrOperator = .negated ∨ f.compliesWithLawsAndStandards = .negated ∨
      f.ensuresFoodSafety = .negated ∨ f.honestSelfDisciplined = .negated ∨
      f.acceptsSocialSupervision = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art4OperatorDutyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第5条中央食品安全机构类别。 -/
@[legal_model, legal_non_action] inductive CentralBody where
  | foodSafetyCommittee
  | foodSafetyAdmin
  | healthAdmin
  | otherCouncilDept
  deriving DecidableEq, Repr

/-- 第5条中央食品安全职权事项。 -/
@[legal_model, legal_non_action] inductive CentralFunction where
  | councilDefinedCommitteeRole
  | superviseProductionAndOperation
  | riskMonitoringAndAssessment
  | jointNationalStandardFormulation
  | otherAssignedFoodSafetyWork
  deriving DecidableEq, Repr

/-- 第5条中央分工核查输入。 -/
@[legal_model] structure Art5CentralDivisionFacts where
  actor : CentralBody
  func : CentralFunction
  jointlyWithFoodSafetyAdmin : FactStatus
  authorizedByLawOrCouncil : FactStatus
  deriving DecidableEq, Repr

/-- 第5条：国务院食品安全委员会、食品安全监管部门、卫生行政部门及其他有关部门职责划分。 -/
@[legal_model] def art5CentralDivisionModel : LegalModel (Art5CentralDivisionFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 5) "3"
    "国务院卫生行政部门依照本法和国务院规定的职责，组织开展食品安全风险监测和风险评估，会同国务院食品安全监督管理部门制定并公布食品安全国家标准。").literalModel
    "中央层面四类机构职责严格对应：食安委履国务院所定职责；食安监管部门主管生产经营监管；卫生行政部门组织风险监测评估并会同食安监管部门制定公布国标；其他部门按法定及国务院分工履职。"
    "卫生行政部门制定并公布食品安全国家标准须会同国务院食品安全监督管理部门，单方行为不合本款授权。"
    (fun f =>
      let matched : FactStatus :=
        match f.actor, f.func with
        | .foodSafetyCommittee, .councilDefinedCommitteeRole => .established
        | .foodSafetyAdmin, .superviseProductionAndOperation => .established
        | .healthAdmin, .riskMonitoringAndAssessment => .established
        | .healthAdmin, .jointNationalStandardFormulation => f.jointlyWithFoodSafetyAdmin
        | .otherCouncilDept, .otherAssignedFoodSafetyWork => .established
        | _, _ => .negated
      matched.and f.authorizedByLawOrCouncil)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 5) "1" "国务院设立食品安全委员会，其职责由国务院规定。")
        "第5条第1款设立国务院食品安全委员会。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 5) "2" "国务院食品安全监督管理部门依照本法和国务院规定的职责，对食品生产经营活动实施监督管理。")
        "第5条第2款规定国务院食安监管部门职责。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 5) "4" "国务院其他有关部门依照本法和国务院规定的职责，承担有关食品安全工作。")
        "第5条第4款规定国务院其他有关部门职责。"])

theorem art5_central_division_iff (f : Art5CentralDivisionFacts) :
    (art5CentralDivisionModel.expected f = .established ↔
      f.authorizedByLawOrCouncil = .established ∧
      ((f.actor = .foodSafetyCommittee ∧ f.func = .councilDefinedCommitteeRole) ∨
       (f.actor = .foodSafetyAdmin ∧ f.func = .superviseProductionAndOperation) ∨
       (f.actor = .healthAdmin ∧ f.func = .riskMonitoringAndAssessment) ∨
       (f.actor = .healthAdmin ∧ f.func = .jointNationalStandardFormulation ∧
        f.jointlyWithFoodSafetyAdmin = .established) ∨
       (f.actor = .otherCouncilDept ∧ f.func = .otherAssignedFoodSafetyWork))) ∧
    (art5CentralDivisionModel.expected f = .negated ↔
      f.authorizedByLawOrCouncil = .negated ∨
      (f.actor = .healthAdmin ∧ f.func = .jointNationalStandardFormulation ∧
       f.jointlyWithFoodSafetyAdmin = .negated) ∨
      ¬ ((f.actor = .foodSafetyCommittee ∧ f.func = .councilDefinedCommitteeRole) ∨
         (f.actor = .foodSafetyAdmin ∧ f.func = .superviseProductionAndOperation) ∨
         (f.actor = .healthAdmin ∧ f.func = .riskMonitoringAndAssessment) ∨
         (f.actor = .healthAdmin ∧ f.func = .jointNationalStandardFormulation) ∨
         (f.actor = .otherCouncilDept ∧ f.func = .otherAssignedFoodSafetyWork))) := by
  rcases f with ⟨actor, func, joint, auth⟩
  cases actor <;> cases func <;> cases joint <;> cases auth <;> decide

@[legal_model] def art5CentralBodyListModel : LegalModel (List CentralBody) :=
  art5CentralDivisionModel.withExpected
    [.foodSafetyCommittee, .foodSafetyAdmin, .healthAdmin, .otherCouncilDept]

@[legal_model] def art5CentralBodyMapping : EnumerationMapping art5CentralBodyListModel :=
  art5CentralBodyListModel.mapAtoms
    [("食品安全委员会", .foodSafetyCommittee),
     ("国务院食品安全监督管理部门", .foodSafetyAdmin),
     ("国务院卫生行政部门", .healthAdmin),
     ("国务院其他有关部门", .otherCouncilDept)]

@[legal_model] def art5CentralFunctionListModel : LegalModel (List CentralFunction) :=
  art5CentralDivisionModel.withExpected
    [.councilDefinedCommitteeRole, .superviseProductionAndOperation,
     .riskMonitoringAndAssessment, .jointNationalStandardFormulation,
     .otherAssignedFoodSafetyWork]

@[legal_model] def art5CentralFunctionMapping : EnumerationMapping art5CentralFunctionListModel :=
  art5CentralFunctionListModel.mapAtoms
    [("其职责由国务院规定", .councilDefinedCommitteeRole),
     ("对食品生产经营活动实施监督管理", .superviseProductionAndOperation),
     ("组织开展食品安全风险监测和风险评估", .riskMonitoringAndAssessment),
     ("会同国务院食品安全监督管理部门制定并公布食品安全国家标准", .jointNationalStandardFormulation),
     ("承担有关食品安全工作", .otherAssignedFoodSafetyWork)]

/-- 第6条地方政府统筹与派出机构核查输入。 -/
@[legal_model] structure Art6LocalGovernanceFacts where
  isCountyOrAboveLocalGovt : FactStatus
  unifiedLeadershipAndEmergencyCoord : FactStatus
  fullProcessAndInfoSharingMechanism : FactStatus
  allocatedLocalDeptDuties : FactStatus
  isCountyFoodSafetyAdmin : FactStatus
  dispatchedInTownshipOrSpecialArea : FactStatus
  deriving DecidableEq, Repr

/-- 第6条双输出：`(地方政府统筹履职合规, 县级食安监管部门设立派出机构适格)`。 -/
@[legal_model] structure Art6LocalGovernanceResult where
  localGovtGovernanceValid : FactStatus
  dispatchedOfficeEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第6条：县级以上地方政府统一领导协调与职责划分，县级食安监管部门可在乡镇或特定区域设派出机构。 -/
@[legal_model] def art6LocalGovernanceModel :
    LegalModel (Art6LocalGovernanceFacts → Art6LocalGovernanceResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 6) "1"
    "县级以上地方人民政府对本行政区域的食品安全监督管理工作负责，统一领导、组织、协调本行政区域的食品安全监督管理工作以及食品安全突发事件应对工作，建立健全食品安全全程监督管理工作机制和信息共享机制。").literalModel
    "县级以上地方政府对本行政区域食安监管负总责，须落实统一领导协调、全程监管与信息共享机制并确定部门职责；县级食安监管部门可在乡镇或特定区域设立派出机构。"
    "第1、2款规制地方政府总责与分工，第3款专授县级食安监管部门派出机构设置权限。"
    (fun f =>
      { localGovtGovernanceValid := FactStatus.all
          [f.isCountyOrAboveLocalGovt, f.unifiedLeadershipAndEmergencyCoord,
           f.fullProcessAndInfoSharingMechanism, f.allocatedLocalDeptDuties]
        dispatchedOfficeEligible := f.isCountyFoodSafetyAdmin.and f.dispatchedInTownshipOrSpecialArea })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 6) "2"
        "县级以上地方人民政府依照本法和国务院的规定，确定本级食品安全监督管理、卫生行政部门和其他有关部门的职责。有关部门在各自职责范围内负责本行政区域的食品安全监督管理工作。")
        "第6条第2款规定确定本级部门职责。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 6) "3"
        "县级人民政府食品安全监督管理部门可以在乡镇或者特定区域设立派出机构。")
        "第6条第3款规定县级食安监管部门派出机构。"])

theorem art6_local_governance_iff (f : Art6LocalGovernanceFacts) :
    ((art6LocalGovernanceModel.expected f).localGovtGovernanceValid = .established ↔
      f.isCountyOrAboveLocalGovt = .established ∧
      f.unifiedLeadershipAndEmergencyCoord = .established ∧
      f.fullProcessAndInfoSharingMechanism = .established ∧
      f.allocatedLocalDeptDuties = .established) ∧
    ((art6LocalGovernanceModel.expected f).localGovtGovernanceValid = .negated ↔
      f.isCountyOrAboveLocalGovt = .negated ∨
      f.unifiedLeadershipAndEmergencyCoord = .negated ∨
      f.fullProcessAndInfoSharingMechanism = .negated ∨
      f.allocatedLocalDeptDuties = .negated) ∧
    ((art6LocalGovernanceModel.expected f).dispatchedOfficeEligible = .established ↔
      f.isCountyFoodSafetyAdmin = .established ∧
      f.dispatchedInTownshipOrSpecialArea = .established) ∧
    ((art6LocalGovernanceModel.expected f).dispatchedOfficeEligible = .negated ↔
      f.isCountyFoodSafetyAdmin = .negated ∨
      f.dispatchedInTownshipOrSpecialArea = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art6LocalGovernanceModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第7条责任制评议考核核查输入。 -/
@[legal_model] structure Art7AccountabilityFacts where
  higherGovtEvaluatesLowerGovt : FactStatus
  countyOrAboveGovtEvaluatesSameLevelDepts : FactStatus
  deriving DecidableEq, Repr

/-- 第7条：县级以上地方政府实行食品安全监管责任制与上下级、本级部门评议考核。 -/
@[legal_model] def art7AccountabilityModel : LegalModel (Art7AccountabilityFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 7) "1"
    "县级以上地方人民政府实行食品安全监督管理责任制。上级人民政府负责对下一级人民政府的食品安全监督管理工作进行评议、考核。县级以上地方人民政府负责对本级食品安全监督管理部门和其他有关部门的食品安全监督管理工作进行评议、考核。").literalModel
    "食品安全监管责任制要求上级政府评议考核下级政府，且县级以上地方政府评议考核本级食安监管及其他有关部门。"
    "两级评议考核义务并列成立方为完整落实。"
    (fun f => f.higherGovtEvaluatesLowerGovt.and f.countyOrAboveGovtEvaluatesSameLevelDepts)

theorem art7_accountability_iff (f : Art7AccountabilityFacts) :
    (art7AccountabilityModel.expected f = .established ↔
      f.higherGovtEvaluatesLowerGovt = .established ∧
      f.countyOrAboveGovtEvaluatesSameLevelDepts = .established) ∧
    (art7AccountabilityModel.expected f = .negated ↔
      f.higherGovtEvaluatesLowerGovt = .negated ∨
      f.countyOrAboveGovtEvaluatesSameLevelDepts = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art7AccountabilityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第8条规划预算保障与部门配合核查输入。 -/
@[legal_model] structure Art8BudgetAndCoordFacts where
  isCountyOrAboveGovt : FactStatus
  includedInEconSocialPlan : FactStatus
  fundedInFiscalBudget : FactStatus
  strengthensCapacityBuilding : FactStatus
  deptsCommunicateAndCooperate : FactStatus
  deptsActWithinDivision : FactStatus
  deriving DecidableEq, Repr

/-- 第8条：规划纳入、财政预算列支、能力建设保障与部门分工配合。 -/
@[legal_model] def art8BudgetAndCoordModel : LegalModel (Art8BudgetAndCoordFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 8) "1"
    "县级以上人民政府应当将食品安全工作纳入本级国民经济和社会发展规划，将食品安全工作经费列入本级政府财政预算，加强食品安全监督管理能力建设，为食品安全工作提供保障。").literalModel
    "县级以上人民政府须将食安工作纳入发展规划并列入本级财政预算、加强能力建设，同时各有关部门须密切配合并按分工依法履职。"
    "涵盖第8条第1款保障义务与第2款部门协作义务。"
    (fun f => FactStatus.all
      [f.isCountyOrAboveGovt, f.includedInEconSocialPlan, f.fundedInFiscalBudget,
       f.strengthensCapacityBuilding, f.deptsCommunicateAndCooperate, f.deptsActWithinDivision])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 8) "2"
        "县级以上人民政府食品安全监督管理部门和其他有关部门应当加强沟通、密切配合，按照各自职责分工，依法行使职权，承担责任。")
        "第8条第2款规定部门沟通配合与按责分工。"])

theorem art8_budget_and_coord_iff (f : Art8BudgetAndCoordFacts) :
    (art8BudgetAndCoordModel.expected f = .established ↔
      f.isCountyOrAboveGovt = .established ∧ f.includedInEconSocialPlan = .established ∧
      f.fundedInFiscalBudget = .established ∧ f.strengthensCapacityBuilding = .established ∧
      f.deptsCommunicateAndCooperate = .established ∧ f.deptsActWithinDivision = .established) ∧
    (art8BudgetAndCoordModel.expected f = .negated ↔
      f.isCountyOrAboveGovt = .negated ∨ f.includedInEconSocialPlan = .negated ∨
      f.fundedInFiscalBudget = .negated ∨ f.strengthensCapacityBuilding = .negated ∨
      f.deptsCommunicateAndCooperate = .negated ∨ f.deptsActWithinDivision = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art8BudgetAndCoordModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第9条行业自律与消费者组织监督核查输入。 -/
@[legal_model] structure Art9AssociationFacts where
  isIndustryAssociation : FactStatus
  establishesNormsAndRewards : FactStatus
  providesInfoTechAndGuidance : FactStatus
  isConsumerOrganization : FactStatus
  violationHarmsConsumerRights : FactStatus
  deriving DecidableEq, Repr

/-- 第9条双输出：`(行业协会自律合规, 消费者组织依法社会监督触发)`。 -/
@[legal_model] structure Art9AssociationResult where
  industrySelfRegulationValid : FactStatus
  consumerSupervisionTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：食品行业协会自律规范服务与消费者协会依法社会监督。 -/
@[legal_model] def art9AssociationModel : LegalModel (Art9AssociationFacts → Art9AssociationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 9) "1"
    "食品行业协会应当加强行业自律，按照章程建立健全行业规范和奖惩机制，提供食品安全信息、技术等服务，引导和督促食品生产经营者依法生产经营，推动行业诚信建设，宣传、普及食品安全知识。").literalModel
    "食品行业协会须按章程建立行业规范与奖惩机制并提供信息技术和引导服务；消费者协会及其他消费者组织对违法损害消费者合法权益行为依法实施社会监督。"
    "两款主体与触发条件相互独立。"
    (fun f =>
      { industrySelfRegulationValid := FactStatus.all
          [f.isIndustryAssociation, f.establishesNormsAndRewards, f.providesInfoTechAndGuidance]
        consumerSupervisionTriggered := f.isConsumerOrganization.and f.violationHarmsConsumerRights })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 9) "2"
        "消费者协会和其他消费者组织对违反本法规定，损害消费者合法权益的行为，依法进行社会监督。")
        "第9条第2款规定消费者组织社会监督。"])

theorem art9_association_iff (f : Art9AssociationFacts) :
    ((art9AssociationModel.expected f).industrySelfRegulationValid = .established ↔
      f.isIndustryAssociation = .established ∧ f.establishesNormsAndRewards = .established ∧
      f.providesInfoTechAndGuidance = .established) ∧
    ((art9AssociationModel.expected f).industrySelfRegulationValid = .negated ↔
      f.isIndustryAssociation = .negated ∨ f.establishesNormsAndRewards = .negated ∨
      f.providesInfoTechAndGuidance = .negated) ∧
    ((art9AssociationModel.expected f).consumerSupervisionTriggered = .established ↔
      f.isConsumerOrganization = .established ∧ f.violationHarmsConsumerRights = .established) ∧
    ((art9AssociationModel.expected f).consumerSupervisionTriggered = .negated ↔
      f.isConsumerOrganization = .negated ∨ f.violationHarmsConsumerRights = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art9AssociationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第10条宣传教育与新闻媒体真实公正报道核查输入。 -/
@[legal_model] structure Art10EducationMediaFacts where
  govtConductsPublicityAndEducation : FactStatus
  encouragesSocialAndOperatorOutreach : FactStatus
  isNewsMedia : FactStatus
  conductsPublicInterestPublicity : FactStatus
  reportIsTruthful : FactStatus
  reportIsFair : FactStatus
  deriving DecidableEq, Repr

/-- 第10条双输出：`(各级政府宣传教育履职, 新闻媒体食安报道合规)`。 -/
@[legal_model] structure Art10EducationMediaResult where
  govtOutreachValid : FactStatus
  mediaReportingValid : FactStatus
  deriving DecidableEq, Repr

/-- 第10条：各级政府宣传教育普及与新闻媒体公益宣传、舆论监督及真实公正报道义务。 -/
@[legal_model] def art10EducationMediaModel :
    LegalModel (Art10EducationMediaFacts → Art10EducationMediaResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 10) "2"
    "新闻媒体应当开展食品安全法律、法规以及食品安全标准和知识的公益宣传，并对食品安全违法行为进行舆论监督。有关食品安全的宣传报道应当真实、公正。").literalModel
    "各级人民政府应加强食安宣传教育并鼓励社会各界普及；新闻媒体开展公益宣传与舆论监督时，其食安报道必须同时满足真实与公正两项硬性标准。"
    "报道失实或失公任一成立即构成第2款不合规。"
    (fun f =>
      { govtOutreachValid := f.govtConductsPublicityAndEducation.and f.encouragesSocialAndOperatorOutreach
        mediaReportingValid := FactStatus.all
          [f.isNewsMedia, f.conductsPublicInterestPublicity, f.reportIsTruthful, f.reportIsFair] })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 10) "1"
        "各级人民政府应当加强食品安全的宣传教育，普及食品安全知识，鼓励社会组织、基层群众性自治组织、食品生产经营者开展食品安全法律、法规以及食品安全标准和知识的普及工作，倡导健康的饮食方式，增强消费者食品安全意识和自我保护能力。")
        "第10条第1款规定各级政府宣传教育义务。"])

theorem art10_education_media_iff (f : Art10EducationMediaFacts) :
    ((art10EducationMediaModel.expected f).govtOutreachValid = .established ↔
      f.govtConductsPublicityAndEducation = .established ∧
      f.encouragesSocialAndOperatorOutreach = .established) ∧
    ((art10EducationMediaModel.expected f).govtOutreachValid = .negated ↔
      f.govtConductsPublicityAndEducation = .negated ∨
      f.encouragesSocialAndOperatorOutreach = .negated) ∧
    ((art10EducationMediaModel.expected f).mediaReportingValid = .established ↔
      f.isNewsMedia = .established ∧ f.conductsPublicInterestPublicity = .established ∧
      f.reportIsTruthful = .established ∧ f.reportIsFair = .established) ∧
    ((art10EducationMediaModel.expected f).mediaReportingValid = .negated ↔
      f.isNewsMedia = .negated ∨ f.conductsPublicInterestPublicity = .negated ∨
      f.reportIsTruthful = .negated ∨ f.reportIsFair = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art10EducationMediaModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第11条科研支持与农药严格管理核查输入。 -/
@[legal_model] structure Art11ResearchPesticideFacts where
  supportsResearchAndTechUpgrade : FactStatus
  strictPesticideManagement : FactStatus
  phasesOutHighlyToxicHighResidue : FactStatus
  encouragesLowToxicityAlternatives : FactStatus
  deriving DecidableEq, Repr

/-- 第11条：鼓励科研与先进管理规范、对农药严格管理并加快淘汰剧毒高毒高残留农药。 -/
@[legal_model] def art11ResearchPesticideModel :
    LegalModel (Art11ResearchPesticideFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 11) "2"
    "国家对农药的使用实行严格的管理制度，加快淘汰剧毒、高毒、高残留农药，推动替代产品的研发和应用，鼓励使用高效低毒低残留农药。").literalModel
    "国家支持食安基础与应用研究及先进技术规范，并对农药实行严格管理、加快淘汰剧毒高毒高残留农药、鼓励高效低毒低残留替代品。"
    "两款政策导向合并核查。"
    (fun f => FactStatus.all
      [f.supportsResearchAndTechUpgrade, f.strictPesticideManagement,
       f.phasesOutHighlyToxicHighResidue, f.encouragesLowToxicityAlternatives])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 11) "1"
        "国家鼓励和支持开展与食品安全有关的基础研究、应用研究，鼓励和支持食品生产经营者为提高食品安全水平采用先进技术和先进管理规范。")
        "第11条第1款鼓励科研与先进技术管理规范。"])

theorem art11_research_pesticide_iff (f : Art11ResearchPesticideFacts) :
    (art11ResearchPesticideModel.expected f = .established ↔
      f.supportsResearchAndTechUpgrade = .established ∧ f.strictPesticideManagement = .established ∧
      f.phasesOutHighlyToxicHighResidue = .established ∧ f.encouragesLowToxicityAlternatives = .established) ∧
    (art11ResearchPesticideModel.expected f = .negated ↔
      f.supportsResearchAndTechUpgrade = .negated ∨ f.strictPesticideManagement = .negated ∨
      f.phasesOutHighlyToxicHighResidue = .negated ∨ f.encouragesLowToxicityAlternatives = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art11ResearchPesticideModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第12条公众举报知情建议权核查输入。 -/
@[legal_model] structure Art12PublicRightsFacts where
  isAnyOrgOrIndividual : FactStatus
  reportsFoodSafetyViolation : FactStatus
  requestsLawfulFoodSafetyInfo : FactStatus
  submitsSupervisionAdvice : FactStatus
  deriving DecidableEq, Repr

/-- 第12条：任何组织或者个人有权举报违法行为、依法了解信息、提出意见建议。 -/
@[legal_model] def art12PublicRightsModel : LegalModel (Art12PublicRightsFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 12) "1"
    "任何组织或者个人有权举报食品安全违法行为，依法向有关部门了解食品安全信息，对食品安全监督管理工作提出意见和建议。").literalModel
    "任何组织或个人行使举报违法、依法了解食安信息、对监管工作提意见建议三项权利之一，均受本条明确保障。"
    "主体无门槛限制，三项权利任一触发即受保护。"
    (fun f => f.isAnyOrgOrIndividual.and (fsAny
      [f.reportsFoodSafetyViolation, f.requestsLawfulFoodSafetyInfo, f.submitsSupervisionAdvice]))

theorem art12_public_rights_iff (f : Art12PublicRightsFacts) :
    (art12PublicRightsModel.expected f = .established ↔
      f.isAnyOrgOrIndividual = .established ∧
      (f.reportsFoodSafetyViolation = .established ∨
       f.requestsLawfulFoodSafetyInfo = .established ∨
       f.submitsSupervisionAdvice = .established)) ∧
    (art12PublicRightsModel.expected f = .negated ↔
      f.isAnyOrgOrIndividual = .negated ∨
      (f.reportsFoodSafetyViolation = .negated ∧
       f.requestsLawfulFoodSafetyInfo = .negated ∧
       f.submitsSupervisionAdvice = .negated)) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art12PublicRightsModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff]

/-- 第13条表彰奖励核查输入。 -/
@[legal_model] structure Art13RewardFacts where
  madeOutstandingContribution : FactStatus
  compliesWithStateProvisions : FactStatus
  deriving DecidableEq, Repr

/-- 第13条：对在食品安全工作中做出突出贡献的单位和个人按国家有关规定表彰奖励。 -/
@[legal_model] def art13RewardModel : LegalModel (Art13RewardFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 13) "1"
    "对在食品安全工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。").literalModel
    "在食品安全工作中做出突出贡献且符合国家有关规定的单位和个人，依法给予表彰、奖励。"
    "具体表彰奖励标准依国家有关规定作为外部事实输入。"
    (fun f => f.madeOutstandingContribution.and f.compliesWithStateProvisions)

theorem art13_reward_iff (f : Art13RewardFacts) :
    (art13RewardModel.expected f = .established ↔
      f.madeOutstandingContribution = .established ∧ f.compliesWithStateProvisions = .established) ∧
    (art13RewardModel.expected f = .negated ↔
      f.madeOutstandingContribution = .negated ∨ f.compliesWithStateProvisions = .negated) := by
  rcases f with ⟨a, b⟩
  simp [art13RewardModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-! ## 第二章 食品安全风险监测和评估（第14–23条） -/

/-- 第14条风险监测计划与省级方案核查输入。 -/
@[legal_model] structure Art14RiskMonitoringFacts where
  monitorsDiseaseContaminationAndHazards : FactStatus
  nationalPlanByHealthJointFoodSafety : FactStatus
  riskInfoReceived : FactStatus
  immediatelyVerifiedAndNotifiedHealth : FactStatus
  adjustmentDeemedNecessary : FactStatus
  nationalPlanTimelyAdjusted : FactStatus
  provincialSchemeJointlyFormulated : FactStatus
  provincialSchemeFiledWithNationalHealth : FactStatus
  deriving DecidableEq, Repr

/-- 第14条三输出：`(国家计划及风险通报合规, 必要时调整国家计划合规, 省级方案制定备案合规)`。 -/
@[legal_model] structure Art14RiskMonitoringResult where
  nationalPlanAndNoticeValid : FactStatus
  planAdjustmentValid : FactStatus
  provincialSchemeValid : FactStatus
  deriving DecidableEq, Repr

/-- 第14条：国家与省级食品安全风险监测制度、核实通报、必要调整与省级备案。 -/
@[legal_model] def art14RiskMonitoringModel :
    LegalModel (Art14RiskMonitoringFacts → Art14RiskMonitoringResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 14) "3"
    "国务院食品安全监督管理部门和其他有关部门获知有关食品安全风险信息后，应当立即核实并向国务院卫生行政部门通报。对有关部门通报的食品安全风险信息以及医疗机构报告的食源性疾病等有关疾病信息，国务院卫生行政部门应当会同国务院有关部门分析研究，认为必要的，及时调整国家食品安全风险监测计划。").literalModel
    "国家对食源性疾病、食品污染及有害因素实行风险监测；获知风险信息须立即核实通报国务院卫生行政部门，分析认为必要时须及时调整国家计划；省级方案须会同制定并报国务院卫生行政部门备案。"
    "未获知新风险信息时不强加通报违约，无需调整时不强加调整违约。"
    (fun f =>
      { nationalPlanAndNoticeValid := FactStatus.all
          [f.monitorsDiseaseContaminationAndHazards, f.nationalPlanByHealthJointFoodSafety,
           f.riskInfoReceived.not.or f.immediatelyVerifiedAndNotifiedHealth]
        planAdjustmentValid := f.adjustmentDeemedNecessary.not.or f.nationalPlanTimelyAdjusted
        provincialSchemeValid :=
          f.provincialSchemeJointlyFormulated.and f.provincialSchemeFiledWithNationalHealth })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 14) "1"
        "国家建立食品安全风险监测制度，对食源性疾病、食品污染以及食品中的有害因素进行监测。")
        "第14条第1款确立三类监测对象。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 14) "2"
        "国务院卫生行政部门会同国务院食品安全监督管理等部门，制定、实施国家食品安全风险监测计划。")
        "第14条第2款规定国家计划联合制定。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 14) "4"
        "省、自治区、直辖市人民政府卫生行政部门会同同级食品安全监督管理等部门，根据国家食品安全风险监测计划，结合本行政区域的具体情况，制定、调整本行政区域的食品安全风险监测方案，报国务院卫生行政部门备案并实施。")
        "第14条第4款规定省级监测方案备案实施。"])

theorem art14_risk_monitoring_iff (f : Art14RiskMonitoringFacts) :
    ((art14RiskMonitoringModel.expected f).nationalPlanAndNoticeValid = .established ↔
      f.monitorsDiseaseContaminationAndHazards = .established ∧
      f.nationalPlanByHealthJointFoodSafety = .established ∧
      (f.riskInfoReceived = .negated ∨ f.immediatelyVerifiedAndNotifiedHealth = .established)) ∧
    ((art14RiskMonitoringModel.expected f).nationalPlanAndNoticeValid = .negated ↔
      f.monitorsDiseaseContaminationAndHazards = .negated ∨
      f.nationalPlanByHealthJointFoodSafety = .negated ∨
      (f.riskInfoReceived = .established ∧ f.immediatelyVerifiedAndNotifiedHealth = .negated)) ∧
    ((art14RiskMonitoringModel.expected f).planAdjustmentValid = .established ↔
      f.adjustmentDeemedNecessary = .negated ∨ f.nationalPlanTimelyAdjusted = .established) ∧
    ((art14RiskMonitoringModel.expected f).planAdjustmentValid = .negated ↔
      f.adjustmentDeemedNecessary = .established ∧ f.nationalPlanTimelyAdjusted = .negated) ∧
    ((art14RiskMonitoringModel.expected f).provincialSchemeValid = .established ↔
      f.provincialSchemeJointlyFormulated = .established ∧
      f.provincialSchemeFiledWithNationalHealth = .established) ∧
    ((art14RiskMonitoringModel.expected f).provincialSchemeValid = .negated ↔
      f.provincialSchemeJointlyFormulated = .negated ∨
      f.provincialSchemeFiledWithNationalHealth = .negated) := by
  rcases f with ⟨a, b, c, d, e, g, h, i⟩
  simp [art14RiskMonitoringModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第15条风险监测技术机构与市场价采样核查输入。 -/
@[legal_model] structure Art15MonitoringAgencyFacts where
  followsPlanAndScheme : FactStatus
  dataAuthenticAndAccurate : FactStatus
  submittedDataAndAnalysis : FactStatus
  collectedSamples : FactStatus
  paidMarketPriceForSamples : FactStatus
  deriving DecidableEq, Repr

/-- 第15条：技术机构须保证监测数据真实准确并按要求报送，采集样品须按市场价格支付费用。 -/
@[legal_model] def art15MonitoringAgencyModel :
    LegalModel (Art15MonitoringAgencyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 15) "2"
    "食品安全风险监测工作人员有权进入相关食用农产品种植养殖、食品生产经营场所采集样品、收集相关数据。采集样品应当按照市场价格支付费用。").literalModel
    "风险监测技术机构须依计划方案监测、确保数据真实准确并报送分析结果；工作人员入场采集样品必须按市场价格支付费用。"
    "未采集样品时免付样本费；已采样品而未按市场价付费即否定。"
    (fun f => FactStatus.all
      [f.followsPlanAndScheme, f.dataAuthenticAndAccurate, f.submittedDataAndAnalysis,
       f.collectedSamples.not.or f.paidMarketPriceForSamples])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 15) "1"
        "承担食品安全风险监测工作的技术机构应当根据食品安全风险监测计划和监测方案开展监测工作，保证监测数据真实、准确，并按照食品安全风险监测计划和监测方案的要求报送监测数据和分析结果。")
        "第15条第1款规定技术机构数据真实准确与报送义务。"])

theorem art15_monitoring_agency_iff (f : Art15MonitoringAgencyFacts) :
    (art15MonitoringAgencyModel.expected f = .established ↔
      f.followsPlanAndScheme = .established ∧ f.dataAuthenticAndAccurate = .established ∧
      f.submittedDataAndAnalysis = .established ∧
      (f.collectedSamples = .negated ∨ f.paidMarketPriceForSamples = .established)) ∧
    (art15MonitoringAgencyModel.expected f = .negated ↔
      f.followsPlanAndScheme = .negated ∨ f.dataAuthenticAndAccurate = .negated ∨
      f.submittedDataAndAnalysis = .negated ∨
      (f.collectedSamples = .established ∧ f.paidMarketPriceForSamples = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art15MonitoringAgencyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第16条风险监测隐患通报与调查核查输入。 -/
@[legal_model] structure Art16HazardAlertFacts where
  monitoringShowsPotentialHazard : FactStatus
  healthNotifiedSameLevelFoodSafety : FactStatus
  healthReportedSameLevelGovt : FactStatus
  healthReportedHigherHealthAdmin : FactStatus
  foodSafetyOrganizedFurtherInvestigation : FactStatus
  deriving DecidableEq, Repr

/-- 第16条：监测表明可能存在隐患时，卫生部门三重通报报告且食安监管部门组织进一步调查。 -/
@[legal_model] def art16HazardAlertModel : LegalModel (Art16HazardAlertFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 16) "1"
    "食品安全风险监测结果表明可能存在食品安全隐患的，县级以上人民政府卫生行政部门应当及时将相关信息通报同级食品安全监督管理等部门，并报告本级人民政府和上级人民政府卫生行政部门。食品安全监督管理等部门应当组织开展进一步调查。").literalModel
    "风险监测显示可能存在食品安全隐患时，县级以上卫生行政部门须及时通报同级食安监管等部门并同时报告本级政府与上级卫生行政部门，食安监管等部门须组织进一步调查。"
    "无潜在隐患时不触发通报调查义务。"
    (fun f => f.monitoringShowsPotentialHazard.not.or (FactStatus.all
      [f.healthNotifiedSameLevelFoodSafety, f.healthReportedSameLevelGovt,
       f.healthReportedHigherHealthAdmin, f.foodSafetyOrganizedFurtherInvestigation]))

theorem art16_hazard_alert_iff (f : Art16HazardAlertFacts) :
    (art16HazardAlertModel.expected f = .established ↔
      f.monitoringShowsPotentialHazard = .negated ∨
      (f.healthNotifiedSameLevelFoodSafety = .established ∧
       f.healthReportedSameLevelGovt = .established ∧
       f.healthReportedHigherHealthAdmin = .established ∧
       f.foodSafetyOrganizedFurtherInvestigation = .established)) ∧
    (art16HazardAlertModel.expected f = .negated ↔
      f.monitoringShowsPotentialHazard = .established ∧
      (f.healthNotifiedSameLevelFoodSafety = .negated ∨
       f.healthReportedSameLevelGovt = .negated ∨
       f.healthReportedHigherHealthAdmin = .negated ∨
       f.foodSafetyOrganizedFurtherInvestigation = .negated)) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art16HazardAlertModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第17条食品安全风险评估制度核查输入。 -/
@[legal_model] structure Art17RiskAssessmentFacts where
  conductedByExpertCommitteeUnderNHC : FactStatus
  resultsPublishedByNHC : FactStatus
  isAgriInputSafetyAssessment : FactStatus
  expertCommitteeParticipated : FactStatus
  chargedFeeToOperator : FactStatus
  collectedSamples : FactStatus
  paidMarketPriceForSamples : FactStatus
  deriving DecidableEq, Repr

/-- 第17条：国务院卫生行政部门组织专家委员会开展并公布风险评估、农兽药评估专家参加、严禁向生产经营者收费且须市场价购样。 -/
@[legal_model] def art17RiskAssessmentModel : LegalModel (Art17RiskAssessmentFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 17) "4"
    "食品安全风险评估不得向生产经营者收取费用，采集样品应当按照市场价格支付费用。").literalModel
    "风险评估由国务院卫生行政部门组织专家委员会实施并公布；涉农药、肥料、兽药、饲料和饲料添加剂等安全性评估须有专家委员会专家参加；不得向生产经营者收费，采集样品须按市场价支付费用。"
    "向生产经营者收费或采样本未按市场价付款均导致程序违法。"
    (fun f => FactStatus.all
      [f.conductedByExpertCommitteeUnderNHC, f.resultsPublishedByNHC,
       f.isAgriInputSafetyAssessment.not.or f.expertCommitteeParticipated,
       f.chargedFeeToOperator.not,
       f.collectedSamples.not.or f.paidMarketPriceForSamples])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 17) "1"
        "国家建立食品安全风险评估制度，运用科学方法，根据食品安全风险监测信息、科学数据以及有关信息，对食品、食品添加剂、食品相关产品中生物性、化学性和物理性危害因素进行风险评估。")
        "第17条第1款界定生物/化学/物理三类危害因素评估。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 17) "2"
        "国务院卫生行政部门负责组织食品安全风险评估工作，成立由医学、农业、食品、营养、生物、环境等方面的专家组成的食品安全风险评估专家委员会进行食品安全风险评估。食品安全风险评估结果由国务院卫生行政部门公布。")
        "第17条第2款规定专家委员会与结果公布主体。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 17) "3"
        "对农药、肥料、兽药、饲料和饲料添加剂等的安全性评估，应当有食品安全风险评估专家委员会的专家参加。")
        "第17条第3款规定农业投入品评估专家参加要求。"])

theorem art17_risk_assessment_iff (f : Art17RiskAssessmentFacts) :
    (art17RiskAssessmentModel.expected f = .established ↔
      f.conductedByExpertCommitteeUnderNHC = .established ∧
      f.resultsPublishedByNHC = .established ∧
      (f.isAgriInputSafetyAssessment = .negated ∨ f.expertCommitteeParticipated = .established) ∧
      f.chargedFeeToOperator = .negated ∧
      (f.collectedSamples = .negated ∨ f.paidMarketPriceForSamples = .established)) ∧
    (art17RiskAssessmentModel.expected f = .negated ↔
      f.conductedByExpertCommitteeUnderNHC = .negated ∨
      f.resultsPublishedByNHC = .negated ∨
      (f.isAgriInputSafetyAssessment = .established ∧ f.expertCommitteeParticipated = .negated) ∨
      f.chargedFeeToOperator = .established ∨
      (f.collectedSamples = .established ∧ f.paidMarketPriceForSamples = .negated)) := by
  rcases f with ⟨a, b, c, d, e, g, h⟩
  simp [art17RiskAssessmentModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第18条六项强制风险评估情形核查输入。 -/
@[legal_model] structure Art18AssessmentTriggerFacts where
  hazardFoundByMonitoringOrReport : FactStatus
  neededForNationalStandardBasis : FactStatus
  neededForSupervisionPriority : FactStatus
  newPotentialHazardDiscovered : FactStatus
  needJudgeWhetherFactorIsHazard : FactStatus
  otherNHCDeemedNecessary : FactStatus
  deriving DecidableEq, Repr

/-- 第18条：六项法定情形具备其一即应当进行食品安全风险评估。 -/
@[legal_model] def art18AssessmentTriggerModel :
    LegalModel (Art18AssessmentTriggerFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 18) "1"
    "有下列情形之一的，应当进行食品安全风险评估：\n\n（一）通过食品安全风险监测或者接到举报发现食品、食品添加剂、食品相关产品可能存在安全隐患的；\n\n（二）为制定或者修订食品安全国家标准提供科学依据需要进行风险评估的；\n\n（三）为确定监督管理的重点领域、重点品种需要进行风险评估的；\n\n（四）发现新的可能危害食品安全因素的；\n\n（五）需要判断某一因素是否构成食品安全隐患的；\n\n（六）国务院卫生行政部门认为需要进行风险评估的其他情形。").literalModel
    "六项法定情形满足任意一项即触发强制性食品安全风险评估义务；仅在六项全部否定时排除本条强制触发。"
    "本模型亦被第19条部委建议触发条款直接调用。"
    (fun f => fsAny
      [f.hazardFoundByMonitoringOrReport, f.neededForNationalStandardBasis,
       f.neededForSupervisionPriority, f.newPotentialHazardDiscovered,
       f.needJudgeWhetherFactorIsHazard, f.otherNHCDeemedNecessary])

theorem art18_assessment_trigger_iff (f : Art18AssessmentTriggerFacts) :
    (art18AssessmentTriggerModel.expected f = .established ↔
      f.hazardFoundByMonitoringOrReport = .established ∨
      f.neededForNationalStandardBasis = .established ∨
      f.neededForSupervisionPriority = .established ∨
      f.newPotentialHazardDiscovered = .established ∨
      f.needJudgeWhetherFactorIsHazard = .established ∨
      f.otherNHCDeemedNecessary = .established) ∧
    (art18AssessmentTriggerModel.expected f = .negated ↔
      f.hazardFoundByMonitoringOrReport = .negated ∧
      f.neededForNationalStandardBasis = .negated ∧
      f.neededForSupervisionPriority = .negated ∧
      f.newPotentialHazardDiscovered = .negated ∧
      f.needJudgeWhetherFactorIsHazard = .negated ∧
      f.otherNHCDeemedNecessary = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  simp [art18AssessmentTriggerModel, LawSource.SourceText.literalModel, LegalModel.literal,
    fsAny, fs_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第19条国务院部委提议风险评估核查输入（直接衔接第18条）。 -/
@[legal_model] structure Art19MinistryProposalFacts where
  ministryFoundNeedForAssessment : FactStatus
  proposedToNHCWithDataAndConclusions : FactStatus
  art18Triggers : Art18AssessmentTriggerFacts
  nhcConductedTimelyAssessment : FactStatus
  nhcNotifiedRelevantMinistries : FactStatus
  deriving DecidableEq, Repr

/-- 第19条双输出：`(部委提议与报送资料合规, 属于第18条情形时卫生行政部门评估通报合规)`。 -/
@[legal_model] structure Art19MinistryProposalResult where
  proposalSubmissionValid : FactStatus
  nhcResponseValid : FactStatus
  deriving DecidableEq, Repr

/-- 第19条：国务院食安监管、农业行政等部门提出风险评估建议并附资料；属于第18条情形的，国务院卫生行政部门应当及时评估并通报结果。 -/
@[legal_model] def art19MinistryProposalModel :
    LegalModel (Art19MinistryProposalFacts → Art19MinistryProposalResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 19) "1"
    "国务院食品安全监督管理、农业行政等部门在监督管理工作中发现需要进行食品安全风险评估的，应当向国务院卫生行政部门提出食品安全风险评估的建议，并提供风险来源、相关检验数据和结论等信息、资料。属于本法第十八条规定情形的，国务院卫生行政部门应当及时进行食品安全风险评估，并向国务院有关部门通报评估结果。").literalModel
    "国务院食安监管、农业行政等部门发现需评估时须向国务院卫生行政部门提出建议并附资料；直接调用第18条触发判断，属于第18条情形的卫生行政部门须及时评估并向国务院有关部门通报。"
    "第二输出直接复用 `art18AssessmentTriggerModel.expected`，保证跨条款实体口径一致。"
    (fun f =>
      let triggersArt18 := art18AssessmentTriggerModel.expected f.art18Triggers
      { proposalSubmissionValid :=
          f.ministryFoundNeedForAssessment.not.or f.proposedToNHCWithDataAndConclusions
        nhcResponseValid :=
          (f.proposedToNHCWithDataAndConclusions.and triggersArt18).not.or
            (f.nhcConductedTimelyAssessment.and f.nhcNotifiedRelevantMinistries) })
    (supporting :=
      [.related art18AssessmentTriggerModel.reading.source "第19条明文转致第18条规定情形。"])

theorem art19_ministry_proposal_iff (f : Art19MinistryProposalFacts) :
    ((art19MinistryProposalModel.expected f).proposalSubmissionValid = .established ↔
      f.ministryFoundNeedForAssessment = .negated ∨
      f.proposedToNHCWithDataAndConclusions = .established) ∧
    ((art19MinistryProposalModel.expected f).proposalSubmissionValid = .negated ↔
      f.ministryFoundNeedForAssessment = .established ∧
      f.proposedToNHCWithDataAndConclusions = .negated) ∧
    ((art19MinistryProposalModel.expected f).nhcResponseValid = .established ↔
      (f.proposedToNHCWithDataAndConclusions = .negated ∨
       art18AssessmentTriggerModel.expected f.art18Triggers = .negated) ∨
      (f.nhcConductedTimelyAssessment = .established ∧
       f.nhcNotifiedRelevantMinistries = .established)) ∧
    ((art19MinistryProposalModel.expected f).nhcResponseValid = .negated ↔
      (f.proposedToNHCWithDataAndConclusions = .established ∧
       art18AssessmentTriggerModel.expected f.art18Triggers = .established) ∧
      (f.nhcConductedTimelyAssessment = .negated ∨
       f.nhcNotifiedRelevantMinistries = .negated)) := by
  rcases f with ⟨a, b, trig, c, d⟩
  simp [art19MinistryProposalModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第20条卫生与农业部门信息互通核查输入。 -/
@[legal_model] structure Art20HealthAgriExchangeFacts where
  isProvincialOrAbove : FactStatus
  exchangedMonitoringInfoTimely : FactStatus
  isStateCouncilLevel : FactStatus
  exchangedAssessmentResultsTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第20条双输出：`(省级以上风险监测信息互通合规, 国务院级风险评估结果互通合规)`。 -/
@[legal_model] structure Art20HealthAgriExchangeResult where
  monitoringExchangeValid : FactStatus
  assessmentExchangeValid : FactStatus
  deriving DecidableEq, Repr

/-- 第20条：省级以上卫生与农业部门互通风监测信息，国务院级互通评估结果。 -/
@[legal_model] def art20HealthAgriExchangeModel :
    LegalModel (Art20HealthAgriExchangeFacts → Art20HealthAgriExchangeResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 20) "1"
    "省级以上人民政府卫生行政、农业行政部门应当及时相互通报食品、食用农产品安全风险监测信息。").literalModel
    "省级以上卫生与农业行政部门须及时相互通报食品与食用农产品风险监测信息；国务院卫生与农业行政部门须及时相互通报风险评估结果。"
    "两款按层级（省级以上 vs 国务院级）分别核查。"
    (fun f =>
      { monitoringExchangeValid := f.isProvincialOrAbove.and f.exchangedMonitoringInfoTimely
        assessmentExchangeValid := f.isStateCouncilLevel.and f.exchangedAssessmentResultsTimely })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 20) "2"
        "国务院卫生行政、农业行政部门应当及时相互通报食品、食用农产品安全风险评估结果等信息。")
        "第20条第2款规定国务院级风险评估结果互通。"])

theorem art20_health_agri_exchange_iff (f : Art20HealthAgriExchangeFacts) :
    ((art20HealthAgriExchangeModel.expected f).monitoringExchangeValid = .established ↔
      f.isProvincialOrAbove = .established ∧ f.exchangedMonitoringInfoTimely = .established) ∧
    ((art20HealthAgriExchangeModel.expected f).monitoringExchangeValid = .negated ↔
      f.isProvincialOrAbove = .negated ∨ f.exchangedMonitoringInfoTimely = .negated) ∧
    ((art20HealthAgriExchangeModel.expected f).assessmentExchangeValid = .established ↔
      f.isStateCouncilLevel = .established ∧ f.exchangedAssessmentResultsTimely = .established) ∧
    ((art20HealthAgriExchangeModel.expected f).assessmentExchangeValid = .negated ↔
      f.isStateCouncilLevel = .negated ∨ f.exchangedAssessmentResultsTimely = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art20HealthAgriExchangeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第21条不安全评估结论强制响应核查输入。 -/
@[legal_model] structure Art21UnsafeConclusionFacts where
  assessmentConcludedUnsafe : FactStatus
  announcedPubliclyToStopUse : FactStatus
  tookMeasuresToStopProductionAndSale : FactStatus
  needsStandardFormulationOrRevision : FactStatus
  immediatelyRevisedNationalStandardJointly : FactStatus
  deriving DecidableEq, Repr

/-- 第21条：经评估得出不安全结论时，立即公告停用、采取措施停止生产经营，并在需要时立即联合制修订国标。 -/
@[legal_model] def art21UnsafeConclusionModel :
    LegalModel (Art21UnsafeConclusionFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 21) "2"
    "经食品安全风险评估，得出食品、食品添加剂、食品相关产品不安全结论的，国务院食品安全监督管理等部门应当依据各自职责立即向社会公告，告知消费者停止食用或者使用，并采取相应措施，确保该食品、食品添加剂、食品相关产品停止生产经营；需要制定、修订相关食品安全国家标准的，国务院卫生行政部门应当会同国务院食品安全监督管理部门立即制定、修订。").literalModel
    "风险评估得出不安全结论即触发立即公告告知消费者停止食用使用、采取措施停止生产经营两项强制处置；若需制修订国标，还须由国务院卫生行政部门会同食安监管部门立即制修订。"
    "未得出不安全结论时不触发本款紧急处置义务。"
    (fun f => f.assessmentConcludedUnsafe.not.or (FactStatus.all
      [f.announcedPubliclyToStopUse, f.tookMeasuresToStopProductionAndSale,
       f.needsStandardFormulationOrRevision.not.or f.immediatelyRevisedNationalStandardJointly]))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 21) "1"
        "食品安全风险评估结果是制定、修订食品安全标准和实施食品安全监督管理的科学依据。")
        "第21条第1款确立评估结果的科学依据地位。"])

theorem art21_unsafe_conclusion_iff (f : Art21UnsafeConclusionFacts) :
    (art21UnsafeConclusionModel.expected f = .established ↔
      f.assessmentConcludedUnsafe = .negated ∨
      (f.announcedPubliclyToStopUse = .established ∧
       f.tookMeasuresToStopProductionAndSale = .established ∧
       (f.needsStandardFormulationOrRevision = .negated ∨
        f.immediatelyRevisedNationalStandardJointly = .established))) ∧
    (art21UnsafeConclusionModel.expected f = .negated ↔
      f.assessmentConcludedUnsafe = .established ∧
      (f.announcedPubliclyToStopUse = .negated ∨
       f.tookMeasuresToStopProductionAndSale = .negated ∨
       (f.needsStandardFormulationOrRevision = .established ∧
        f.immediatelyRevisedNationalStandardJointly = .negated))) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art21UnsafeConclusionModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第22条综合分析与风险警示核查输入。 -/
@[legal_model] structure Art22RiskWarningFacts where
  conductedJointComprehensiveAnalysis : FactStatus
  indicatesHighSafetyRisk : FactStatus
  issuedRiskWarningTimely : FactStatus
  publishedWarningToPublic : FactStatus
  deriving DecidableEq, Repr

/-- 第22条：综合分析表明可能具有较高程度安全风险的食品，国务院食安监管部门及时提出风险警示并向社会公布。 -/
@[legal_model] def art22RiskWarningModel : LegalModel (Art22RiskWarningFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 22) "1"
    "国务院食品安全监督管理部门应当会同国务院有关部门，根据食品安全风险评估结果、食品安全监督管理信息，对食品安全状况进行综合分析。对经综合分析表明可能具有较高程度安全风险的食品，国务院食品安全监督管理部门应当及时提出食品安全风险警示，并向社会公布。").literalModel
    "国务院食安监管部门须会同有关部门开展综合分析；分析显示可能具较高安全风险时，必须及时提出风险警示并向社会公布。"
    "未显示较高风险时不强加风险警示义务。"
    (fun f => f.conductedJointComprehensiveAnalysis.and
      (f.indicatesHighSafetyRisk.not.or
        (f.issuedRiskWarningTimely.and f.publishedWarningToPublic)))

theorem art22_risk_warning_iff (f : Art22RiskWarningFacts) :
    (art22RiskWarningModel.expected f = .established ↔
      f.conductedJointComprehensiveAnalysis = .established ∧
      (f.indicatesHighSafetyRisk = .negated ∨
       (f.issuedRiskWarningTimely = .established ∧ f.publishedWarningToPublic = .established))) ∧
    (art22RiskWarningModel.expected f = .negated ↔
      f.conductedJointComprehensiveAnalysis = .negated ∨
      (f.indicatesHighSafetyRisk = .established ∧
       (f.issuedRiskWarningTimely = .negated ∨ f.publishedWarningToPublic = .negated))) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art22RiskWarningModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第23条风险交流沟通核查输入。 -/
@[legal_model] structure Art23RiskCommunicationFacts where
  scientific : FactStatus
  objective : FactStatus
  timely : FactStatus
  openTransparent : FactStatus
  engagesStakeholders : FactStatus
  deriving DecidableEq, Repr

/-- 第23条：按照科学、客观、及时、公开原则组织多方就风险评估和监管信息交流沟通。 -/
@[legal_model] def art23RiskCommunicationModel :
    LegalModel (Art23RiskCommunicationFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 23) "1"
    "县级以上人民政府食品安全监督管理部门和其他有关部门、食品安全风险评估专家委员会及其技术机构，应当按照科学、客观、及时、公开的原则，组织食品生产经营者、食品检验机构、认证机构、食品行业协会、消费者协会以及新闻媒体等，就食品安全风险评估信息和食品安全监督管理信息进行交流沟通。").literalModel
    "监管部门、评估专家委员会及其技术机构须遵循科学、客观、及时、公开四原则组织相关主体开展风险信息交流沟通。"
    "四原则与多方参与五要件并列。"
    (fun f => FactStatus.all [f.scientific, f.objective, f.timely, f.openTransparent, f.engagesStakeholders])

theorem art23_risk_communication_iff (f : Art23RiskCommunicationFacts) :
    (art23RiskCommunicationModel.expected f = .established ↔
      f.scientific = .established ∧ f.objective = .established ∧ f.timely = .established ∧
      f.openTransparent = .established ∧ f.engagesStakeholders = .established) ∧
    (art23RiskCommunicationModel.expected f = .negated ↔
      f.scientific = .negated ∨ f.objective = .negated ∨ f.timely = .negated ∨
      f.openTransparent = .negated ∨ f.engagesStakeholders = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art23RiskCommunicationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-! ## 第三章 食品安全标准（第24–32条） -/

/-- 第24条标准制定宗旨核查输入。 -/
@[legal_model] structure Art24StandardPurposeFacts where
  aimsAtPublicHealth : FactStatus
  scientificAndReasonable : FactStatus
  safeAndReliable : FactStatus
  deriving DecidableEq, Repr

/-- 第24条：制定食品安全标准应当以保障公众身体健康为宗旨，做到科学合理、安全可靠。 -/
@[legal_model] def art24StandardPurposeModel : LegalModel (Art24StandardPurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 24) "1"
    "制定食品安全标准，应当以保障公众身体健康为宗旨，做到科学合理、安全可靠。").literalModel
    "食品安全标准制定须同时满足保障公众健康宗旨、科学合理与安全可靠三项实质要求。"
    "三项标准原则并列核查。"
    (fun f => FactStatus.all [f.aimsAtPublicHealth, f.scientificAndReasonable, f.safeAndReliable])

theorem art24_standard_purpose_iff (f : Art24StandardPurposeFacts) :
    (art24StandardPurposeModel.expected f = .established ↔
      f.aimsAtPublicHealth = .established ∧ f.scientificAndReasonable = .established ∧
      f.safeAndReliable = .established) ∧
    (art24StandardPurposeModel.expected f = .negated ↔
      f.aimsAtPublicHealth = .negated ∨ f.scientificAndReasonable = .negated ∨
      f.safeAndReliable = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art24StandardPurposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第25条食品安全标准强制排他性核查输入。 -/
@[legal_model] structure Art25MandatoryExclusivityFacts where
  isFoodStandard : FactStatus
  isFoodSafetyStandard : FactStatus
  isMandatory : FactStatus
  deriving DecidableEq, Repr

/-- 第25条双输出：`(该标准依法具强制执行效力, 该强制性标准制定合法——非食品安全标准不得强制)`。 -/
@[legal_model] structure Art25MandatoryExclusivityResult where
  mandatoryEffect : FactStatus
  formulationPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 第25条：食品安全标准是强制执行的标准；除食品安全标准外，不得制定其他食品强制性标准。 -/
@[legal_model] def art25MandatoryExclusivityModel :
    LegalModel (Art25MandatoryExclusivityFacts → Art25MandatoryExclusivityResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 25) "1"
    "食品安全标准是强制执行的标准。除食品安全标准外，不得制定其他食品强制性标准。").literalModel
    "食品安全标准当然强制执行；对食品制定的其他标准若设定为强制性标准，则违反本条排他禁令。"
    "非强制性推荐食品标准不受第2句禁止；食品安全标准不因强制性而被禁止。"
    (fun f =>
      { mandatoryEffect := f.isFoodStandard.and f.isFoodSafetyStandard
        formulationPermitted :=
          f.isFoodStandard.not.or (f.isMandatory.not.or f.isFoodSafetyStandard) })

theorem art25_mandatory_exclusivity_iff (f : Art25MandatoryExclusivityFacts) :
    ((art25MandatoryExclusivityModel.expected f).mandatoryEffect = .established ↔
      f.isFoodStandard = .established ∧ f.isFoodSafetyStandard = .established) ∧
    ((art25MandatoryExclusivityModel.expected f).mandatoryEffect = .negated ↔
      f.isFoodStandard = .negated ∨ f.isFoodSafetyStandard = .negated) ∧
    ((art25MandatoryExclusivityModel.expected f).formulationPermitted = .established ↔
      f.isFoodStandard = .negated ∨ f.isMandatory = .negated ∨
      f.isFoodSafetyStandard = .established) ∧
    ((art25MandatoryExclusivityModel.expected f).formulationPermitted = .negated ↔
      f.isFoodStandard = .established ∧ f.isMandatory = .established ∧
      f.isFoodSafetyStandard = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art25MandatoryExclusivityModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第26条明列的八项食品安全标准内容。 -/
@[legal_model, legal_non_action] inductive StandardContentCategory where
  | contaminantAndHazardLimits
  | additiveVarietyScopeDosage
  | infantAndSpecialGroupNutrition
  | hygieneAndNutritionLabeling
  | productionOperationHygiene
  | safetyRelatedQuality
  | safetyTestingMethodsAndProcedures
  | otherNecessarySafetyContent
  deriving DecidableEq, Repr

/-- 第26条标准内容覆盖核查输入。 -/
@[legal_model] structure Art26StandardContentFacts where
  hasContaminantLimits : FactStatus
  hasAdditiveSpecs : FactStatus
  hasSpecialGroupNutrition : FactStatus
  hasLabelingRequirements : FactStatus
  hasProcessHygiene : FactStatus
  hasSafetyQuality : FactStatus
  hasTestingMethods : FactStatus
  hasOtherRequiredContent : FactStatus
  deriving DecidableEq, Repr

/-- 第26条：食品安全标准体系应当完整覆盖法定八项内容。 -/
@[legal_model] def art26StandardContentModel : LegalModel (Art26StandardContentFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 26) "1"
    "食品安全标准应当包括下列内容：\n\n（一）食品、食品添加剂、食品相关产品中的致病性微生物，农药残留、兽药残留、生物毒素、重金属等污染物质以及其他危害人体健康物质的限量规定；\n\n（二）食品添加剂的品种、使用范围、用量；\n\n（三）专供婴幼儿和其他特定人群的主辅食品的营养成分要求；\n\n（四）对与卫生、营养等食品安全要求有关的标签、标志、说明书的要求；\n\n（五）食品生产经营过程的卫生要求；\n\n（六）与食品安全有关的质量要求；\n\n（七）与食品安全有关的食品检验方法与规程；\n\n（八）其他需要制定为食品安全标准的内容。").literalModel
    "食品安全标准体系须涵盖限量规定、添加剂三要素、特定人群营养、标签标志说明书、过程卫生、安全相关质量、检验方法规程及其他必要内容共八项。"
    "八项内容按并列全量核查。"
    (fun f => FactStatus.all
      [f.hasContaminantLimits, f.hasAdditiveSpecs, f.hasSpecialGroupNutrition,
       f.hasLabelingRequirements, f.hasProcessHygiene, f.hasSafetyQuality,
       f.hasTestingMethods, f.hasOtherRequiredContent])

theorem art26_standard_content_iff (f : Art26StandardContentFacts) :
    (art26StandardContentModel.expected f = .established ↔
      f.hasContaminantLimits = .established ∧ f.hasAdditiveSpecs = .established ∧
      f.hasSpecialGroupNutrition = .established ∧ f.hasLabelingRequirements = .established ∧
      f.hasProcessHygiene = .established ∧ f.hasSafetyQuality = .established ∧
      f.hasTestingMethods = .established ∧ f.hasOtherRequiredContent = .established) ∧
    (art26StandardContentModel.expected f = .negated ↔
      f.hasContaminantLimits = .negated ∨ f.hasAdditiveSpecs = .negated ∨
      f.hasSpecialGroupNutrition = .negated ∨ f.hasLabelingRequirements = .negated ∨
      f.hasProcessHygiene = .negated ∨ f.hasSafetyQuality = .negated ∨
      f.hasTestingMethods = .negated ∨ f.hasOtherRequiredContent = .negated) := by
  rcases f with ⟨a, b, c, d, e, g, h, i⟩
  simp [art26StandardContentModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

@[legal_model] def art26StandardContentListModel : LegalModel (List StandardContentCategory) :=
  art26StandardContentModel.withExpected
    [.contaminantAndHazardLimits, .additiveVarietyScopeDosage,
     .infantAndSpecialGroupNutrition, .hygieneAndNutritionLabeling,
     .productionOperationHygiene, .safetyRelatedQuality,
     .safetyTestingMethodsAndProcedures, .otherNecessarySafetyContent]

@[legal_model] def art26StandardContentMapping : EnumerationMapping art26StandardContentListModel :=
  art26StandardContentListModel.mapAtoms
    [("污染物质以及其他危害人体健康物质的限量规定", .contaminantAndHazardLimits),
     ("食品添加剂的品种、使用范围、用量", .additiveVarietyScopeDosage),
     ("专供婴幼儿和其他特定人群的主辅食品的营养成分要求", .infantAndSpecialGroupNutrition),
     ("对与卫生、营养等食品安全要求有关的标签、标志、说明书的要求", .hygieneAndNutritionLabeling),
     ("食品生产经营过程的卫生要求", .productionOperationHygiene),
     ("与食品安全有关的质量要求", .safetyRelatedQuality),
     ("与食品安全有关的食品检验方法与规程", .safetyTestingMethodsAndProcedures),
     ("其他需要制定为食品安全标准的内容", .otherNecessarySafetyContent)]

/-- 第27条三类食品安全国家标准类别。 -/
@[legal_model, legal_non_action] inductive NationalStandardTrack where
  | generalNationalStandard
  | pesticideVetDrugResidueStandard
  | livestockPoultrySlaughterProcedure
  deriving DecidableEq, Repr

/-- 第27条国家标准制定权限核查输入。 -/
@[legal_model] structure Art27NationalStandardFacts where
  track : NationalStandardTrack
  nhcParticipated : FactStatus
  foodSafetyAdminParticipated : FactStatus
  agricultureAdminParticipated : FactStatus
  standardizationNumberProvided : FactStatus
  deriving DecidableEq, Repr

/-- 第27条：一般国标由卫生+食安监管制定公布且标委编号；农兽药残留由卫生+农业会同食安监管制定；畜禽屠宰检验规程由农业会同卫生制定。 -/
@[legal_model] def art27NationalStandardModel :
    LegalModel (Art27NationalStandardFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 27) "1"
    "食品安全国家标准由国务院卫生行政部门会同国务院食品安全监督管理部门制定、公布，国务院标准化行政部门提供国家标准编号。").literalModel
    "三类国家标准严格分轨授权：一般国标须卫生与食安监管共同制定公布并由标准化部门编号；农兽药残留限量及检验方法须卫生、农业会同食安监管三方共同制定；畜禽屠宰检验规程须农业会同卫生共同制定。"
    "缺任一法定联署部门即判定权限不合法。"
    (fun f =>
      match f.track with
      | .generalNationalStandard =>
        FactStatus.all [f.nhcParticipated, f.foodSafetyAdminParticipated, f.standardizationNumberProvided]
      | .pesticideVetDrugResidueStandard =>
        FactStatus.all [f.nhcParticipated, f.agricultureAdminParticipated, f.foodSafetyAdminParticipated]
      | .livestockPoultrySlaughterProcedure =>
        f.agricultureAdminParticipated.and f.nhcParticipated)
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 27) "2"
        "食品中农药残留、兽药残留的限量规定及其检验方法与规程由国务院卫生行政部门、国务院农业行政部门会同国务院食品安全监督管理部门制定。")
        "第27条第2款规定农兽药残留限量与检验规程制定主体。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 27) "3"
        "屠宰畜、禽的检验规程由国务院农业行政部门会同国务院卫生行政部门制定。")
        "第27条第3款规定畜禽屠宰检验规程制定主体。"])

theorem art27_national_standard_iff (f : Art27NationalStandardFacts) :
    (art27NationalStandardModel.expected f = .established ↔
      (f.track = .generalNationalStandard ∧ f.nhcParticipated = .established ∧
       f.foodSafetyAdminParticipated = .established ∧ f.standardizationNumberProvided = .established) ∨
      (f.track = .pesticideVetDrugResidueStandard ∧ f.nhcParticipated = .established ∧
       f.agricultureAdminParticipated = .established ∧ f.foodSafetyAdminParticipated = .established) ∨
      (f.track = .livestockPoultrySlaughterProcedure ∧ f.agricultureAdminParticipated = .established ∧
       f.nhcParticipated = .established)) ∧
    (art27NationalStandardModel.expected f = .negated ↔
      (f.track = .generalNationalStandard ∧
       (f.nhcParticipated = .negated ∨ f.foodSafetyAdminParticipated = .negated ∨
        f.standardizationNumberProvided = .negated)) ∨
      (f.track = .pesticideVetDrugResidueStandard ∧
       (f.nhcParticipated = .negated ∨ f.agricultureAdminParticipated = .negated ∨
        f.foodSafetyAdminParticipated = .negated)) ∨
      (f.track = .livestockPoultrySlaughterProcedure ∧
       (f.agricultureAdminParticipated = .negated ∨ f.nhcParticipated = .negated))) := by
  rcases f with ⟨tr, n, fs, ag, st⟩
  cases tr <;>
    simp [art27NationalStandardModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

@[legal_model] def art27NationalStandardTrackListModel : LegalModel (List NationalStandardTrack) :=
  art27NationalStandardModel.withExpected
    [.generalNationalStandard, .pesticideVetDrugResidueStandard,
     .livestockPoultrySlaughterProcedure]

@[legal_model] def art27NationalStandardTrackMapping : EnumerationMapping art27NationalStandardTrackListModel :=
  art27NationalStandardTrackListModel.mapAtoms
    [("食品安全国家标准由国务院卫生行政部门会同国务院食品安全监督管理部门制定、公布", .generalNationalStandard),
     ("食品中农药残留、兽药残留的限量规定及其检验方法与规程", .pesticideVetDrugResidueStandard),
     ("屠宰畜、禽的检验规程", .livestockPoultrySlaughterProcedure)]

/-- 第28条国家标准制定程序与审评委员会核查输入。 -/
@[legal_model] structure Art28StandardProcedureFacts where
  basedOnRiskAssessment : FactStatus
  consideredEdibleAgriAssessment : FactStatus
  referencedInternationalStandards : FactStatus
  publishedDraftForPublicComment : FactStatus
  approvedByStandardReviewCommittee : FactStatus
  deriving DecidableEq, Repr

/-- 第28条：依据风险评估、考虑食用农产品评估、参照国际标准、公开征求意见并经审评委员会审查通过。 -/
@[legal_model] def art28StandardProcedureModel :
    LegalModel (Art28StandardProcedureFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 28) "1"
    "制定食品安全国家标准，应当依据食品安全风险评估结果并充分考虑食用农产品安全风险评估结果，参照相关的国际标准和国际食品安全风险评估结果，并将食品安全国家标准草案向社会公布，广泛听取食品生产经营者、消费者、有关部门等方面的意见。").literalModel
    "食品安全国家标准制定须同时完成风险评估依据、食用农产品评估考量、国际标准参照、草案向社会公开征求意见及国家标准审评委员会审查通过五项程序。"
    "缺任一程序环节均构成制定程序瑕疵。"
    (fun f => FactStatus.all
      [f.basedOnRiskAssessment, f.consideredEdibleAgriAssessment,
       f.referencedInternationalStandards, f.publishedDraftForPublicComment,
       f.approvedByStandardReviewCommittee])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 28) "2"
        "食品安全国家标准应当经国务院卫生行政部门组织的食品安全国家标准审评委员会审查通过。食品安全国家标准审评委员会由医学、农业、食品、营养、生物、环境等方面的专家以及国务院有关部门、食品行业协会、消费者协会的代表组成，对食品安全国家标准草案的科学性和实用性等进行审查。")
        "第28条第2款规定国家标准审评委员会审查通过要件。"])

theorem art28_standard_procedure_iff (f : Art28StandardProcedureFacts) :
    (art28StandardProcedureModel.expected f = .established ↔
      f.basedOnRiskAssessment = .established ∧ f.consideredEdibleAgriAssessment = .established ∧
      f.referencedInternationalStandards = .established ∧
      f.publishedDraftForPublicComment = .established ∧
      f.approvedByStandardReviewCommittee = .established) ∧
    (art28StandardProcedureModel.expected f = .negated ↔
      f.basedOnRiskAssessment = .negated ∨ f.consideredEdibleAgriAssessment = .negated ∨
      f.referencedInternationalStandards = .negated ∨
      f.publishedDraftForPublicComment = .negated ∨
      f.approvedByStandardReviewCommittee = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art28StandardProcedureModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第29条食品安全地方标准制定与自动废止核查输入。 -/
@[legal_model] structure Art29LocalStandardFacts where
  isLocalSpecialtyFood : FactStatus
  nationalStandardExists : FactStatus
  formulatedByProvincialHealth : FactStatus
  filedWithNHC : FactStatus
  subsequentNationalStandardEnacted : FactStatus
  deriving DecidableEq, Repr

/-- 第29条双输出：`(地方标准制定备案合法, 地方标准因后续国标制定即行废止)`。 -/
@[legal_model] structure Art29LocalStandardResult where
  localStandardFormulationValid : FactStatus
  localStandardAutoAbolished : FactStatus
  deriving DecidableEq, Repr

/-- 第29条：地方特色食品且无国标时省级卫生部门可制定地标并报国务院卫生部门备案；国标制定后地标即行废止。 -/
@[legal_model] def art29LocalStandardModel :
    LegalModel (Art29LocalStandardFacts → Art29LocalStandardResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 29) "1"
    "对地方特色食品，没有食品安全国家标准的，省、自治区、直辖市人民政府卫生行政部门可以制定并公布食品安全地方标准，报国务院卫生行政部门备案。食品安全国家标准制定后，该地方标准即行废止。").literalModel
    "仅对地方特色食品且不存在食品安全国家标准时，省级卫生行政部门方得制定并公布地方标准并报国务院卫生行政部门备案；后续国标一经制定，该地方标准即行废止。"
    "已有国标时制定地标直接否定；自动废止条件直接由后续国标制定事实决定。"
    (fun f =>
      { localStandardFormulationValid := FactStatus.all
          [f.isLocalSpecialtyFood, f.nationalStandardExists.not,
           f.formulatedByProvincialHealth, f.filedWithNHC]
        localStandardAutoAbolished := f.subsequentNationalStandardEnacted })

theorem art29_local_standard_iff (f : Art29LocalStandardFacts) :
    ((art29LocalStandardModel.expected f).localStandardFormulationValid = .established ↔
      f.isLocalSpecialtyFood = .established ∧ f.nationalStandardExists = .negated ∧
      f.formulatedByProvincialHealth = .established ∧ f.filedWithNHC = .established) ∧
    ((art29LocalStandardModel.expected f).localStandardFormulationValid = .negated ↔
      f.isLocalSpecialtyFood = .negated ∨ f.nationalStandardExists = .established ∨
      f.formulatedByProvincialHealth = .negated ∨ f.filedWithNHC = .negated) ∧
    ((art29LocalStandardModel.expected f).localStandardAutoAbolished = .established ↔
      f.subsequentNationalStandardEnacted = .established) ∧
    ((art29LocalStandardModel.expected f).localStandardAutoAbolished = .negated ↔
      f.subsequentNationalStandardEnacted = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art29LocalStandardModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_not_established_iff,
    fs_and_negated_iff, fs_not_negated_iff]

/-- 第30条企业标准备案核查输入。 -/
@[legal_model] structure Art30EnterpriseStandardFacts where
  isFoodProductionEnterprise : FactStatus
  stricterThanNationalOrLocal : FactStatus
  appliedWithinOwnEnterprise : FactStatus
  filedWithProvincialHealth : FactStatus
  deriving DecidableEq, Repr

/-- 第30条：食品生产企业可制定严于国标或地标的企业标准，仅限本企业适用并报省级卫生行政部门备案。 -/
@[legal_model] def art30EnterpriseStandardModel :
    LegalModel (Art30EnterpriseStandardFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 30) "1"
    "国家鼓励食品生产企业制定严于食品安全国家标准或者地方标准的企业标准，在本企业适用，并报省、自治区、直辖市人民政府卫生行政部门备案。").literalModel
    "企业标准须由食品生产企业制定、严于国标或地标、限于本企业适用，并报省级卫生行政部门备案。"
    "宽松于国标或地标的企业标准不符本条鼓励与备案要件。"
    (fun f => FactStatus.all
      [f.isFoodProductionEnterprise, f.stricterThanNationalOrLocal,
       f.appliedWithinOwnEnterprise, f.filedWithProvincialHealth])

theorem art30_enterprise_standard_iff (f : Art30EnterpriseStandardFacts) :
    (art30EnterpriseStandardModel.expected f = .established ↔
      f.isFoodProductionEnterprise = .established ∧
      f.stricterThanNationalOrLocal = .established ∧
      f.appliedWithinOwnEnterprise = .established ∧
      f.filedWithProvincialHealth = .established) ∧
    (art30EnterpriseStandardModel.expected f = .negated ↔
      f.isFoodProductionEnterprise = .negated ∨
      f.stricterThanNationalOrLocal = .negated ∨
      f.appliedWithinOwnEnterprise = .negated ∨
      f.filedWithProvincialHealth = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art30EnterpriseStandardModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_and_negated_iff]

/-- 第31条标准免费公开与执行指导核查输入。 -/
@[legal_model] structure Art31StandardPublicationFacts where
  publishedOnProvincialOrAboveHealthSite : FactStatus
  freePublicLookupAndDownload : FactStatus
  executionQuestionRaised : FactStatus
  countyOrAboveHealthGuidedTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第31条双输出：`(省级以上网站免费公布查阅下载合规, 县级以上卫生部门及时指导解答合规)`。 -/
@[legal_model] structure Art31StandardPublicationResult where
  freePublicationValid : FactStatus
  executionGuidanceValid : FactStatus
  deriving DecidableEq, Repr

/-- 第31条：省级以上卫生行政部门网站公布国标、地标、企标供公众免费查阅下载，县级以上会同有关部门及时指导解答。 -/
@[legal_model] def art31StandardPublicationModel :
    LegalModel (Art31StandardPublicationFacts → Art31StandardPublicationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 31) "1"
    "省级以上人民政府卫生行政部门应当在其网站上公布制定和备案的食品安全国家标准、地方标准和企业标准，供公众免费查阅、下载。").literalModel
    "省级以上卫生行政部门须在官网公布制定及备案的国标、地标、企标并向公众免费开放查阅下载；遇执行问题时县级以上卫生部门须会同有关部门及时指导解答。"
    "收费查阅下载直接否定第1款合规。"
    (fun f =>
      { freePublicationValid :=
          f.publishedOnProvincialOrAboveHealthSite.and f.freePublicLookupAndDownload
        executionGuidanceValid :=
          f.executionQuestionRaised.not.or f.countyOrAboveHealthGuidedTimely })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 31) "2"
        "对食品安全标准执行过程中的问题，县级以上人民政府卫生行政部门应当会同有关部门及时给予指导、解答。")
        "第31条第2款规定标准执行问题及时指导解答义务。"])

theorem art31_standard_publication_iff (f : Art31StandardPublicationFacts) :
    ((art31StandardPublicationModel.expected f).freePublicationValid = .established ↔
      f.publishedOnProvincialOrAboveHealthSite = .established ∧
      f.freePublicLookupAndDownload = .established) ∧
    ((art31StandardPublicationModel.expected f).freePublicationValid = .negated ↔
      f.publishedOnProvincialOrAboveHealthSite = .negated ∨
      f.freePublicLookupAndDownload = .negated) ∧
    ((art31StandardPublicationModel.expected f).executionGuidanceValid = .established ↔
      f.executionQuestionRaised = .negated ∨ f.countyOrAboveHealthGuidedTimely = .established) ∧
    ((art31StandardPublicationModel.expected f).executionGuidanceValid = .negated ↔
      f.executionQuestionRaised = .established ∧ f.countyOrAboveHealthGuidedTimely = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art31StandardPublicationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_or_established_iff, fs_not_established_iff,
    fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

/-- 第32条标准跟踪评价与执行问题报告核查输入。 -/
@[legal_model] structure Art32StandardEvaluationFacts where
  healthJointlyConductedFollowUpEval : FactStatus
  revisedTimelyPerEvalResult : FactStatus
  foodSafetyAgriCollectedAndNotified : FactStatus
  operatorOrAssocFoundExecIssue : FactStatus
  reportedImmediatelyToHealth : FactStatus
  deriving DecidableEq, Repr

/-- 第32条双输出：`(部门跟踪评价与收集通报合规, 生产经营者/行业协会发现执行问题立即报告合规)`。 -/
@[legal_model] structure Art32StandardEvaluationResult where
  agencyEvaluationValid : FactStatus
  operatorImmediateReportValid : FactStatus
  deriving DecidableEq, Repr

/-- 第32条：省级以上卫生部门会同跟踪评价并及时修订，食安与农业部门收集汇总通报，生产经营者与行业协会发现问题立即报告。 -/
@[legal_model] def art32StandardEvaluationModel :
    LegalModel (Art32StandardEvaluationFacts → Art32StandardEvaluationResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 32) "1"
    "省级以上人民政府卫生行政部门应当会同同级食品安全监督管理、农业行政等部门，分别对食品安全国家标准和地方标准的执行情况进行跟踪评价，并根据评价结果及时修订食品安全标准。").literalModel
    "省级以上卫生行政部门须会同同级食安监管和农业行政部门开展标准跟踪评价并及时修订；食安与农业部门须收集汇总问题通报同级卫生部门；生产经营者及行业协会发现执行问题须立即向卫生部门报告。"
    "未发现执行问题时不触发第3款立即报告义务。"
    (fun f =>
      { agencyEvaluationValid := FactStatus.all
          [f.healthJointlyConductedFollowUpEval, f.revisedTimelyPerEvalResult,
           f.foodSafetyAgriCollectedAndNotified]
        operatorImmediateReportValid :=
          f.operatorOrAssocFoundExecIssue.not.or f.reportedImmediatelyToHealth })
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 32) "2"
        "省级以上人民政府食品安全监督管理、农业行政等部门应当对食品安全标准执行中存在的问题进行收集、汇总，并及时向同级卫生行政部门通报。")
        "第32条第2款规定执行问题收集汇总与通报。",
       .related (LawSource.SourceText.inEdition ⟨"cn_04_052", "2025-12-01"⟩ (.ordinary 32) "3"
        "食品生产经营者、食品行业协会发现食品安全标准在执行中存在问题的，应当立即向卫生行政部门报告。")
        "第32条第3款规定生产经营者与行业协会立即报告义务。"])

theorem art32_standard_evaluation_iff (f : Art32StandardEvaluationFacts) :
    ((art32StandardEvaluationModel.expected f).agencyEvaluationValid = .established ↔
      f.healthJointlyConductedFollowUpEval = .established ∧
      f.revisedTimelyPerEvalResult = .established ∧
      f.foodSafetyAgriCollectedAndNotified = .established) ∧
    ((art32StandardEvaluationModel.expected f).agencyEvaluationValid = .negated ↔
      f.healthJointlyConductedFollowUpEval = .negated ∨
      f.revisedTimelyPerEvalResult = .negated ∨
      f.foodSafetyAgriCollectedAndNotified = .negated) ∧
    ((art32StandardEvaluationModel.expected f).operatorImmediateReportValid = .established ↔
      f.operatorOrAssocFoundExecIssue = .negated ∨ f.reportedImmediatelyToHealth = .established) ∧
    ((art32StandardEvaluationModel.expected f).operatorImmediateReportValid = .negated ↔
      f.operatorOrAssocFoundExecIssue = .established ∧ f.reportedImmediatelyToHealth = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art32StandardEvaluationModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, fs_or_established_iff,
    fs_not_established_iff, fs_and_negated_iff, FactStatus.or_eq_negated_iff, fs_not_negated_iff]

end CnLaw.Semantics.Administrative.FoodSafety.GeneralAndRiskStandards
