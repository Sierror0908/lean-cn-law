import Init

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
/-!
# CnLaw.Semantics.NuclearSafetyScopeDefinitions — 《中华人民共和国核安全法》第2条适用范围与定义、第93条补建定义语义建模（节选）

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`，94 条）第 2 条与第 93 条。
文本来源为仓库骨架 `CnLawNational/N/Administrative/S066/Part001.lean`（`i_1`–`i_4`，第 2 条）
与 `CnLawNational/N/Administrative/S066/Part002.lean`（`i_172`、`i_177`、`i_178`、`i_179`，
第 93 条第 3、8、9、10 款），本模块逐字引文均抄自该骨架，不另行编造。

建模节选与补建说明：本模块补齐第 93 条此前未建模的纵深防御（i_172）、退役（i_177）、
经验反馈（i_178）、托运人（i_179）四项——指向 `CnLaw.Semantics.NuclearSafetyDefinitions`
模块头中「未建模用语的处置」段（该段曾以描述性、非封闭列举、含目的条款等理由暂不建模；
本模块按任务要求以外部认定 Bool 字段逐字拆分条件组合建模，但不改变上述文本性质的
记录，目的条款与非封闭列举均在各定义处明示 excluded 或非封闭，见各节建模约定）；
并建模第 2 条适用范围（i_1）与三项定义（核设施 i_2、核材料 i_3、放射性废物 i_4）。

重叠／不交声明：本模块不主张各定义间不交，不作缺陷断言。核设施、核材料、放射性废物
三定义之间以及与各用语之间的交叉包含文本未明言者一律不臆断；各谓词仅刻画本定义
文本自身的类别层条件组合，析取均为含括析取。

建模约定：各 `Facts` 结构的 Bool 字段均为定义文本条件的外部认定参数（是否满足该条件
由外部认定，模块只刻画条件组合）；数值条件仅见放射性废物（严格大于国家确定的清洁
解控水平，调用方须保证浓度与清洁解控水平同用浓度或比活度的国家口径，模块只作
严格大于比较）。尾部目的条款（如「防止核事故发生，减轻核事故后果」）不设为成员
条件，在各节注释中明示 excluded。
-/

namespace CnLaw.Semantics.NuclearSafetyScopeDefinitions

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

/-! ## 第2条适用范围（第 2 条第 1 款，i_1） -/

/-- 第 2 条第 1 款逐字文本（骨架 i_1）：
「在中华人民共和国领域及管辖的其他海域内，对核设施、核材料及相关放射性废物采取
充分的预防、保护、缓解和监管等安全措施，防止由于技术原因、人为原因或者自然灾害
造成核事故，最大限度减轻核事故情况下的放射性后果的活动，适用本法。」
建模约定：成员条件为地域二项（领域内／管辖的其他海域内）的含括析取与活动对象
三项（核设施／核材料／相关放射性废物）的含括析取之合取；「对……采取充分的
预防、保护、缓解和监管等安全措施」为活动框架，折叠于活动对象三项的外部认定
（对象成立即预设该框架下的活动），不另设字段；「防止……核事故，
最大限度减轻……的放射性后果」为目的条款，excluded，不设为成员条件；「由于技术
原因、人为原因或者自然灾害」为原因列举，亦不设为成员条件。 -/
@[legal_auxiliary "外部事实输入记录：地域与活动对象的事实认定"]
structure ScopeFacts where
  inTerritory : Bool
  inOtherJurisdictionalWaters : Bool
  onNuclearFacility : Bool
  onNuclearMaterial : Bool
  onRadioactiveWaste : Bool
  deriving Repr, DecidableEq

/-- 适用范围的定义刻画：在领域内或管辖的其他海域内，且活动对象为核设施、核材料
或相关放射性废物之一（目的条款与原因列举 excluded，不参与）。 -/
@[legal_model]
def inScope (f : ScopeFacts) : Bool :=
  (f.inTerritory || f.inOtherJurisdictionalWaters)
    && (f.onNuclearFacility || f.onNuclearMaterial || f.onRadioactiveWaste)

/-- 适用范围成立当且仅当地域二项至少一项成立，且活动对象三项至少一项成立。 -/
theorem art2_scope_iff (f : ScopeFacts) :
    inScope f = true ↔
      (f.inTerritory = true ∨ f.inOtherJurisdictionalWaters = true) ∧
      (f.onNuclearFacility = true ∨ f.onNuclearMaterial = true ∨
        f.onRadioactiveWaste = true) := by
  simp only [inScope, Bool.and_eq_true, Bool.or_eq_true, or_assoc]

/-- 地域全假者永不适用：领域内与管辖的其他海域内均假时，无论活动对象如何均不成立。 -/
theorem art2_scope_requires_territoryOrWaters (f : ScopeFacts)
    (h1 : f.inTerritory = false) (h2 : f.inOtherJurisdictionalWaters = false) :
    inScope f = false := by
  simp [inScope, h1, h2]

/-- 活动对象全假者永不适用：核设施、核材料、相关放射性废物三项皆假时不成立。 -/
theorem art2_scope_requires_activityTarget (f : ScopeFacts)
    (h1 : f.onNuclearFacility = false) (h2 : f.onNuclearMaterial = false)
    (h3 : f.onRadioactiveWaste = false) :
    inScope f = false := by
  simp [inScope, h1, h2, h3]

/-- 边界算例：仅在管辖海域＋核材料活动成立；领域内但活动对象三项全假不成立；
二地全假（活动对象为真）不成立；领域内＋核设施活动成立。 -/
theorem art2_scope_boundary_concrete :
    inScope ⟨false, true, false, true, false⟩ = true ∧
    inScope ⟨true, false, false, false, false⟩ = false ∧
    inScope ⟨false, false, true, false, false⟩ = false ∧
    inScope ⟨true, false, true, false, false⟩ = true := by
  decide

/-! ## 核设施（第 2 条第 2 款，i_2） -/

/-- 第 2 条第 2 款逐字文本（骨架 i_2）：
「核设施，是指：（一）核电厂、核热电厂、核供汽供热厂等核动力厂及装置；（二）核动力
厂以外的研究堆、实验堆、临界装置等其他反应堆；（三）核燃料生产、加工、贮存和后处理
设施等核燃料循环设施；（四）放射性废物的处理、贮存、处置设施。」
建模约定：谓词为四个类别 Bool 字段的含括析取；每项内「等」字使子列举非封闭，
类别归属为外部认定，本模块只刻画类别层析取，不得断言子项完备；类别字段名只对应
类别层（如「核动力厂及装置」），不枚举「等」后的子项。 -/
@[legal_auxiliary "外部事实输入记录：核设施四类别归属的事实认定"]
structure NuclearFacilityFacts where
  isNuclearPowerPlantOrDevice : Bool
  isOtherReactor : Bool
  isNuclearFuelCycleFacility : Bool
  isRadioactiveWasteFacility : Bool
  deriving Repr, DecidableEq

/-- 核设施的定义刻画：四类别至少一项成立。 -/
@[legal_model]
def isNuclearFacility (f : NuclearFacilityFacts) : Bool :=
  f.isNuclearPowerPlantOrDevice || f.isOtherReactor ||
    f.isNuclearFuelCycleFacility || f.isRadioactiveWasteFacility

/-- 核设施成立当且仅当四类别至少一项成立；「等」字子项非封闭，不在本谓词枚举。 -/
theorem art2_nuclearFacility_iff (f : NuclearFacilityFacts) :
    isNuclearFacility f = true ↔
      f.isNuclearPowerPlantOrDevice = true ∨ f.isOtherReactor = true ∨
      f.isNuclearFuelCycleFacility = true ∨ f.isRadioactiveWasteFacility = true := by
  simp only [isNuclearFacility, Bool.or_eq_true, or_assoc]

/-- 四类全假者永不构成核设施：类别层无一外部认定成立时不成立。 -/
theorem art2_nuclearFacility_requires_category (f : NuclearFacilityFacts)
    (h1 : f.isNuclearPowerPlantOrDevice = false) (h2 : f.isOtherReactor = false)
    (h3 : f.isNuclearFuelCycleFacility = false)
    (h4 : f.isRadioactiveWasteFacility = false) :
    isNuclearFacility f = false := by
  simp [isNuclearFacility, h1, h2, h3, h4]

/-- 边界算例：仅第四类（放射性废物处理、贮存、处置设施）成立；仅第一类成立；
四类全假不成立。 -/
theorem art2_nuclearFacility_boundary_concrete :
    isNuclearFacility ⟨false, false, false, true⟩ = true ∧
    isNuclearFacility ⟨true, false, false, false⟩ = true ∧
    isNuclearFacility ⟨false, false, false, false⟩ = false := by
  decide

/-! ## 核材料（第 2 条第 3 款，i_3） -/

/-- 第 2 条第 3 款逐字文本（骨架 i_3）：
「核材料，是指：（一）铀－235材料及其制品；（二）铀－233材料及其制品；（三）钚－239
材料及其制品；（四）法律、行政法规规定的其他需要管制的核材料。」
建模约定：谓词为四项 Bool 的含括析取；「及其制品」已含在各该项字段名内，不另设
制品字段；第四项「法律、行政法规规定的其他需要管制的核材料」为外部指引字段，
其归属由法律、行政法规外部认定，本模块只刻画析取位置。 -/
@[legal_auxiliary "外部事实输入记录：核材料项下四类材料的事实认定"]
structure NuclearMaterialFacts where
  isU235MaterialOrProduct : Bool
  isU233MaterialOrProduct : Bool
  isPu239MaterialOrProduct : Bool
  isOtherControlledNuclearMaterial : Bool
  deriving Repr, DecidableEq

/-- 核材料的定义刻画：四项至少一项成立（制品含于各该项字段内）。 -/
@[legal_model]
def isNuclearMaterial (f : NuclearMaterialFacts) : Bool :=
  f.isU235MaterialOrProduct || f.isU233MaterialOrProduct ||
    f.isPu239MaterialOrProduct || f.isOtherControlledNuclearMaterial

/-- 核材料成立当且仅当四项至少一项成立。 -/
theorem art2_nuclearMaterial_iff (f : NuclearMaterialFacts) :
    isNuclearMaterial f = true ↔
      f.isU235MaterialOrProduct = true ∨ f.isU233MaterialOrProduct = true ∨
      f.isPu239MaterialOrProduct = true ∨
      f.isOtherControlledNuclearMaterial = true := by
  simp only [isNuclearMaterial, Bool.or_eq_true, or_assoc]

/-- 四项全假者永不构成核材料。 -/
theorem art2_nuclearMaterial_requires_listedItem (f : NuclearMaterialFacts)
    (h1 : f.isU235MaterialOrProduct = false) (h2 : f.isU233MaterialOrProduct = false)
    (h3 : f.isPu239MaterialOrProduct = false)
    (h4 : f.isOtherControlledNuclearMaterial = false) :
    isNuclearMaterial f = false := by
  simp [isNuclearMaterial, h1, h2, h3, h4]

/-- 边界算例：仅钚－239 材料及其制品成立；仅「其他需要管制」项成立；四项全假不成立。 -/
theorem art2_nuclearMaterial_boundary_concrete :
    isNuclearMaterial ⟨false, false, true, false⟩ = true ∧
    isNuclearMaterial ⟨false, false, false, true⟩ = true ∧
    isNuclearMaterial ⟨false, false, false, false⟩ = false := by
  decide

/-! ## 放射性废物（第 2 条第 4 款，i_4） -/

/-- 第 2 条第 4 款逐字文本（骨架 i_4）：
「放射性废物，是指核设施运行、退役产生的，含有放射性核素或者被放射性核素污染，
其浓度或者比活度大于国家确定的清洁解控水平，预期不再使用的废弃物。」
建模约定：「含有放射性核素或者被放射性核素污染」拆为两 Bool 字段的析取
（`containsRadionuclide`／`contaminatedByRadionuclide`），以保留两个析取支的可区分
性；数值条件：调用方须保证 concentration 与 clearanceLevel 两数值同用浓度或比活度
的国家口径，模块只作严格大于比较（`clearanceLevel < concentration`），同口径之外
的比较无意义亦不在本模块断言范围内。 -/
@[legal_auxiliary "外部事实输入记录：来源、清洁解控水平与预期不再使用的事实认定"]
structure RadioactiveWasteFacts where
  fromOperationOrDecommission : Bool
  containsRadionuclide : Bool
  contaminatedByRadionuclide : Bool
  concentration : Nat
  clearanceLevel : Nat
  expectedNoLongerUsed : Bool
  deriving Repr, DecidableEq

/-- 放射性废物的定义刻画：运行、退役产生，且（含核素或被污染），且浓度／比活度
严格大于清洁解控水平，且预期不再使用。 -/
@[legal_model]
def isRadioactiveWaste (f : RadioactiveWasteFacts) : Bool :=
  f.fromOperationOrDecommission
    && (f.containsRadionuclide || f.contaminatedByRadionuclide)
    && decide (f.clearanceLevel < f.concentration)
    && f.expectedNoLongerUsed

/-- 放射性废物成立当且仅当四项合取：产生来源、含核素或被污染、严格大于清洁解控
水平（Nat 比较写为 `clearanceLevel < concentration`）、预期不再使用。 -/
theorem art2_radioactiveWaste_iff (f : RadioactiveWasteFacts) :
    isRadioactiveWaste f = true ↔
      f.fromOperationOrDecommission = true ∧
      (f.containsRadionuclide = true ∨ f.contaminatedByRadionuclide = true) ∧
      f.clearanceLevel < f.concentration ∧
      f.expectedNoLongerUsed = true := by
  simp only [isRadioactiveWaste, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc]

/-- 数值等于清洁解控水平时不成立：证「大于」的严格性——即使其余三项全备，
concentration = clearanceLevel 时亦不成立。 -/
theorem art2_radioactiveWaste_not_at_clearanceLevel (f : RadioactiveWasteFacts)
    (h : f.concentration = f.clearanceLevel) :
    isRadioactiveWaste f = false := by
  simp [isRadioactiveWaste, h]

/-- 必要条件（数值）：成立必有严格大于清洁解控水平，即 clearanceLevel < concentration；
浓度未严格超过清洁解控水平者永不构成放射性废物。 -/
theorem art2_radioactiveWaste_requires_aboveClearance (f : RadioactiveWasteFacts)
    (h : isRadioactiveWaste f = true) :
    f.clearanceLevel < f.concentration := by
  simp only [isRadioactiveWaste, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h.2.2.1

/-- 边界算例：浓度恰等于清洁解控水平（其余全备）不成立，证严格性下界失效；
浓度为清洁解控水平加一（10 对 11，其余全备）成立；低于水平不成立；
仅被污染支（不含核素）＋严格大于成立；非运行、退役产生不成立。 -/
theorem art2_radioactiveWaste_boundary_concrete :
    isRadioactiveWaste ⟨true, true, false, 10, 10, true⟩ = false ∧
    isRadioactiveWaste ⟨true, true, false, 11, 10, true⟩ = true ∧
    isRadioactiveWaste ⟨true, true, false, 9, 10, true⟩ = false ∧
    isRadioactiveWaste ⟨true, false, true, 11, 10, true⟩ = true ∧
    isRadioactiveWaste ⟨false, true, true, 11, 10, true⟩ = false := by
  decide

/-! ## 纵深防御（第 93 条第 3 款，i_172） -/

/-- 第 93 条第 3 款逐字文本（骨架 i_172）：
「纵深防御，是指通过设定一系列递进并且独立的防护、缓解措施或者实物屏障，防止核
事故发生，减轻核事故后果。」
建模约定：「防护、缓解措施」拆为两 Bool（`protectionMeasure`／`mitigationMeasure`），
与 `physicalBarrier` 并列为尾部析取三支；尾部「防止核事故发生，减轻核事故后果」
为目的条款，excluded，不作已实现之断言、非成员条件。 -/
@[legal_auxiliary "外部事实输入记录：纵深防御手段与目的的事实认定"]
structure DefenseInDepthFacts where
  hasSeriesOfMeasures : Bool
  progressive : Bool
  independent : Bool
  protectionMeasure : Bool
  mitigationMeasure : Bool
  physicalBarrier : Bool
  deriving Repr, DecidableEq

/-- 纵深防御的定义刻画：一系列递进并且独立的，且防护措施、缓解措施或实物屏障
至少其一（目的条款 excluded，不参与）。 -/
@[legal_model]
def isDefenseInDepth (f : DefenseInDepthFacts) : Bool :=
  f.hasSeriesOfMeasures && f.progressive && f.independent
    && (f.protectionMeasure || f.mitigationMeasure || f.physicalBarrier)

/-- 纵深防御成立当且仅当一系列、递进、独立三条件同时成立，且防护、缓解措施或
实物屏障至少一项成立。 -/
theorem art93_defenseInDepth_iff (f : DefenseInDepthFacts) :
    isDefenseInDepth f = true ↔
      f.hasSeriesOfMeasures = true ∧ f.progressive = true ∧
      f.independent = true ∧
      (f.protectionMeasure = true ∨ f.mitigationMeasure = true ∨
        f.physicalBarrier = true) := by
  simp only [isDefenseInDepth, Bool.and_eq_true, Bool.or_eq_true, and_assoc, or_assoc]

/-- 非递进者永不构成纵深防御：「递进」为必要条件，与其余字段无关。 -/
theorem art93_defenseInDepth_requires_progressive (f : DefenseInDepthFacts)
    (h : f.progressive = false) :
    isDefenseInDepth f = false := by
  simp [isDefenseInDepth, h]

/-- 无系列性者永不构成纵深防御：仅有实物屏障等尾部支而无「一系列」亦不成立。 -/
theorem art93_defenseInDepth_requires_series (f : DefenseInDepthFacts)
    (h : f.hasSeriesOfMeasures = false) :
    isDefenseInDepth f = false := by
  simp [isDefenseInDepth, h]

/-- 边界算例：全备成立；非递进（其余全备）不成立；仅有屏障但无系列性不成立；
仅防护措施支（系列、递进、独立齐备）成立。 -/
theorem art93_defenseInDepth_boundary_concrete :
    isDefenseInDepth ⟨true, true, true, true, true, true⟩ = true ∧
    isDefenseInDepth ⟨true, false, true, true, true, true⟩ = false ∧
    isDefenseInDepth ⟨false, true, true, false, false, true⟩ = false ∧
    isDefenseInDepth ⟨true, true, true, true, false, false⟩ = true := by
  decide

/-! ## 退役（第 93 条第 8 款，i_177） -/

/-- 第 93 条第 8 款逐字文本（骨架 i_177）：
「退役，是指采取去污、拆除和清除等措施，使核设施不再使用的场所或者设备的辐射剂量
满足国家相关标准的要求。」
建模约定：「去污、拆除和清除等措施」以四项 Bool 析取刻画，其中 `otherMeasures`
对应「等」字：该析取非封闭（「等」所指措施不在本模块枚举），`otherMeasures` 为真
即证非封闭支可独立满足措施条件；`doseMeetsNationalStandard` 为剂量满足国家相关
标准要求的外部认定 Bool（标准内容由外部认定，模块只作合取刻画）。 -/
@[legal_auxiliary "外部事实输入记录：退役措施、停用与剂量达标的事实认定"]
structure DecommissioningFacts where
  takesDecontamination : Bool
  takesDismantling : Bool
  takesClearance : Bool
  otherMeasures : Bool
  noLongerUsedSiteOrEquipment : Bool
  doseMeetsNationalStandard : Bool
  deriving Repr, DecidableEq

/-- 退役的定义刻画：去污、拆除、清除或其他措施至少一项，且为核设施不再使用的
场所或者设备，且辐射剂量满足国家相关标准要求。 -/
@[legal_model]
def isDecommissioned (f : DecommissioningFacts) : Bool :=
  (f.takesDecontamination || f.takesDismantling || f.takesClearance ||
    f.otherMeasures)
    && f.noLongerUsedSiteOrEquipment && f.doseMeetsNationalStandard

/-- 退役成立当且仅当四措施至少一项、核设施不再使用的场所或者设备、辐射剂量满足
国家相关标准要求三部分同时成立；措施析取因「等」字非封闭。 -/
theorem art93_decommissioning_iff (f : DecommissioningFacts) :
    isDecommissioned f = true ↔
      (f.takesDecontamination = true ∨ f.takesDismantling = true ∨
        f.takesClearance = true ∨ f.otherMeasures = true) ∧
      f.noLongerUsedSiteOrEquipment = true ∧
      f.doseMeetsNationalStandard = true := by
  simp only [isDecommissioned, Bool.and_eq_true, Bool.or_eq_true, or_assoc, and_assoc]

/-- 剂量不满足国家相关标准者永不构成已退役：`doseMeetsNationalStandard` 为假时，
无论措施与场所条件如何均不成立。 -/
theorem art93_decommissioning_requires_doseStandard (f : DecommissioningFacts)
    (h : f.doseMeetsNationalStandard = false) :
    isDecommissioned f = false := by
  simp [isDecommissioned, h]

/-- 无任何措施者不成立：去污、拆除、清除与其他措施四项全假时不成立。 -/
theorem art93_decommissioning_requires_measure (f : DecommissioningFacts)
    (h1 : f.takesDecontamination = false) (h2 : f.takesDismantling = false)
    (h3 : f.takesClearance = false) (h4 : f.otherMeasures = false) :
    isDecommissioned f = false := by
  simp [isDecommissioned, h1, h2, h3, h4]

/-- 边界算例：仅「其他措施」＋场所与剂量条件成立（证「等」非封闭）；
剂量不满足不成立；无任何措施不成立；仅去污＋其余全备成立。 -/
theorem art93_decommissioning_boundary_concrete :
    isDecommissioned ⟨false, false, false, true, true, true⟩ = true ∧
    isDecommissioned ⟨true, true, true, true, true, false⟩ = false ∧
    isDecommissioned ⟨false, false, false, false, true, true⟩ = false ∧
    isDecommissioned ⟨true, false, false, false, true, true⟩ = true := by
  decide

/-! ## 经验反馈（第 93 条第 9 款，i_178） -/

/-- 第 93 条第 9 款逐字文本（骨架 i_178）：
「经验反馈，是指对核设施的事件、质量问题和良好实践等信息进行收集、筛选、评价、
分析、处理和分发，总结推广良好实践经验，防止类似事件和问题重复发生。」
建模约定：信息对象三项（事件、质量问题和良好实践等信息）的「等」使对象列举非
封闭，不设为条件；谓词为活动六步（收集、筛选、评价、分析、处理、分发）的合取——
六步合取是最强读法（解释选择）：原文按活动程序描述该用语，未逐字明言缺一即不
构成，本模块以全步合取刻画条件组合，缺步的规范后果留待有权解释；
尾部「总结推广良好实践经验，防止类似事件和问题重复发生」为目的条款，excluded。 -/
@[legal_auxiliary "外部事实输入记录：经验反馈六步与目的的事实认定"]
structure ExperienceFeedbackFacts where
  collectsInformation : Bool
  screensInformation : Bool
  evaluatesInformation : Bool
  analyzesInformation : Bool
  processesInformation : Bool
  distributesInformation : Bool
  deriving Repr, DecidableEq

/-- 经验反馈的定义刻画：收集、筛选、评价、分析、处理、分发六步同时成立
（对象列举非封闭、目的条款 excluded，均不参与）。 -/
@[legal_model]
def isExperienceFeedback (f : ExperienceFeedbackFacts) : Bool :=
  f.collectsInformation && f.screensInformation && f.evaluatesInformation
    && f.analyzesInformation && f.processesInformation && f.distributesInformation

/-- 经验反馈成立当且仅当六步（收集、筛选、评价、分析、处理、分发）同时成立。 -/
theorem art93_experienceFeedback_iff (f : ExperienceFeedbackFacts) :
    isExperienceFeedback f = true ↔
      f.collectsInformation = true ∧ f.screensInformation = true ∧
      f.evaluatesInformation = true ∧ f.analyzesInformation = true ∧
      f.processesInformation = true ∧ f.distributesInformation = true := by
  simp only [isExperienceFeedback, Bool.and_eq_true, and_assoc]

/-- 缺分发者永不构成经验反馈：「分发」为必要条件——未分发则六步合取不成立。 -/
theorem art93_experienceFeedback_requires_distribution (f : ExperienceFeedbackFacts)
    (h : f.distributesInformation = false) :
    isExperienceFeedback f = false := by
  simp [isExperienceFeedback, h]

/-- 边界算例：六步全备成立；缺分发（其余五步全备）不成立；缺收集不成立。 -/
theorem art93_experienceFeedback_boundary_concrete :
    isExperienceFeedback ⟨true, true, true, true, true, true⟩ = true ∧
    isExperienceFeedback ⟨true, true, true, true, true, false⟩ = false ∧
    isExperienceFeedback ⟨false, true, true, true, true, true⟩ = false := by
  decide

/-! ## 托运人（第 93 条第 10 款，i_179） -/

/-- 第 93 条第 10 款逐字文本（骨架 i_179）：
「托运人，是指在中华人民共和国境内，申请将托运货物提交运输并获得批准的单位。」
建模约定：四条件逐字对应——境内、申请将托运货物提交运输、获得批准、单位——
以合取刻画，各为外部认定 Bool。 -/
@[legal_auxiliary "外部事实输入记录：托运人境内、申请、批准与单位属性的事实认定"]
structure ConsignorFacts where
  inTerritoryPRC : Bool
  appliesToSubmitForTransport : Bool
  approved : Bool
  isUnit : Bool
  deriving Repr, DecidableEq

/-- 托运人的定义刻画：在中华人民共和国境内，申请将托运货物提交运输并获得批准
的单位，四条件合取。 -/
@[legal_model]
def isConsignor (f : ConsignorFacts) : Bool :=
  f.inTerritoryPRC && f.appliesToSubmitForTransport && f.approved && f.isUnit

/-- 托运人成立当且仅当境内、申请提交运输、获得批准、单位四条件同时成立。 -/
theorem art93_consignor_iff (f : ConsignorFacts) :
    isConsignor f = true ↔
      f.inTerritoryPRC = true ∧ f.appliesToSubmitForTransport = true ∧
      f.approved = true ∧ f.isUnit = true := by
  simp only [isConsignor, Bool.and_eq_true, and_assoc]

/-- 未获批准者永不构成托运人：「获得批准」为必要条件。 -/
theorem art93_consignor_requires_approval (f : ConsignorFacts)
    (h : f.approved = false) :
    isConsignor f = false := by
  simp [isConsignor, h]

/-- 边界算例：四条件全备成立；未获批准（其余全备）不成立；境外（境内为假，
其余全备）不成立；非单位（其余全备）不成立。 -/
theorem art93_consignor_boundary_concrete :
    isConsignor ⟨true, true, true, true⟩ = true ∧
    isConsignor ⟨true, true, false, true⟩ = false ∧
    isConsignor ⟨false, true, true, true⟩ = false ∧
    isConsignor ⟨true, true, true, false⟩ = false ∧
    isConsignor ⟨true, false, true, true⟩ = false := by
  decide

/-- Main.lean 演示输出入口（可执行演示入口，可由 Main 接入调用；本专题 PR 不修改 Main.lean）：八组建模在临界字段翻转前后的
成员资格变化——适用范围（仅管辖海域＋核材料成立／对象全假不成立）、核设施（仅
第四类成立）、核材料（仅钚－239 成立／仅其他项成立）、放射性废物（等于清洁解控
水平不成立／加一成立）、纵深防御（非递进不成立）、退役（仅其他措施成立／剂量
不满足不成立）、经验反馈（缺分发不成立）、托运人（未获批准不成立）。 -/
@[legal_auxiliary "可执行演示输出，不承载法律判断"]
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第2条适用范围与定义、第93条补建定义（适用范围／核设施／核材料／放射性废物／纵深防御／退役／经验反馈／托运人）成员资格翻转演示"
  IO.println s!"    - 适用范围 仅管辖海域＋核材料活动={inScope ⟨false, true, false, true, false⟩}; 领域内但对象全假={inScope ⟨true, false, false, false, false⟩}; 二地全假={inScope ⟨false, false, true, false, false⟩}"
  IO.println s!"    - 核设施 仅第四类={isNuclearFacility ⟨false, false, false, true⟩}; 四类全假={isNuclearFacility ⟨false, false, false, false⟩}"
  IO.println s!"    - 核材料 仅钚－239={isNuclearMaterial ⟨false, false, true, false⟩}; 仅其他项={isNuclearMaterial ⟨false, false, false, true⟩}; 四项全假={isNuclearMaterial ⟨false, false, false, false⟩}"
  IO.println s!"    - 放射性废物 浓度等于清洁解控水平={isRadioactiveWaste ⟨true, true, false, 10, 10, true⟩}; 浓度为水平加一={isRadioactiveWaste ⟨true, true, false, 11, 10, true⟩}"
  IO.println s!"    - 纵深防御 全备={isDefenseInDepth ⟨true, true, true, true, true, true⟩}; 非递进={isDefenseInDepth ⟨true, false, true, true, true, true⟩}; 仅屏障无系列性={isDefenseInDepth ⟨false, true, true, false, false, true⟩}"
  IO.println s!"    - 退役 仅其他措施＋其余成立={isDecommissioned ⟨false, false, false, true, true, true⟩}; 剂量不满足={isDecommissioned ⟨true, true, true, true, true, false⟩}; 无任何措施={isDecommissioned ⟨false, false, false, false, true, true⟩}"
  IO.println s!"    - 经验反馈 六步全备={isExperienceFeedback ⟨true, true, true, true, true, true⟩}; 缺分发={isExperienceFeedback ⟨true, true, true, true, true, false⟩}"
  IO.println s!"    - 托运人 全备={isConsignor ⟨true, true, true, true⟩}; 未获批准={isConsignor ⟨true, true, false, true⟩}; 境外={isConsignor ⟨false, true, true, true⟩}"


/-! ## 法源与解释绑定

第 2 条四款与第 93 条第 3、8、9、10 款逐字原文取自仓内骨架
`CnLawNational/N/Administrative/S066/Part001.lean`（i_1–i_4）与 `Part002.lean`（i_172、i_177–i_179）。 -/

@[legal_source] def art2p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 2, "1"⟩, "在中华人民共和国领域及管辖的其他海域内，对核设施、核材料及相关放射性废物采取充分的预防、保护、缓解和监管等安全措施，防止由于技术原因、人为原因或者自然灾害造成核事故，最大限度减轻核事故情况下的放射性后果的活动，适用本法。"⟩
@[legal_source] def art2p2 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 2, "2"⟩, "核设施，是指：\n（一）核电厂、核热电厂、核供汽供热厂等核动力厂及装置；\n（二）核动力厂以外的研究堆、实验堆、临界装置等其他反应堆；\n（三）核燃料生产、加工、贮存和后处理设施等核燃料循环设施；\n（四）放射性废物的处理、贮存、处置设施。"⟩
@[legal_source] def art2p3 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 2, "3"⟩, "核材料，是指：\n（一）铀－235材料及其制品；\n（二）铀－233材料及其制品；\n（三）钚－239材料及其制品；\n（四）法律、行政法规规定的其他需要管制的核材料。"⟩
@[legal_source] def art2p4 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 2, "4"⟩, "放射性废物，是指核设施运行、退役产生的，含有放射性核素或者被放射性核素污染，其浓度或者比活度大于国家确定的清洁解控水平，预期不再使用的废弃物。"⟩
@[legal_source] def art93p3 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "3"⟩, "纵深防御，是指通过设定一系列递进并且独立的防护、缓解措施或者实物屏障，防止核事故发生，减轻核事故后果。"⟩
@[legal_source] def art93p8 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "8"⟩, "退役，是指采取去污、拆除和清除等措施，使核设施不再使用的场所或者设备的辐射剂量满足国家相关标准的要求。"⟩
@[legal_source] def art93p9 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "9"⟩, "经验反馈，是指对核设施的事件、质量问题和良好实践等信息进行收集、筛选、评价、分析、处理和分发，总结推广良好实践经验，防止类似事件和问题重复发生。"⟩
@[legal_source] def art93p10 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "10"⟩, "托运人，是指在中华人民共和国境内，申请将托运货物提交运输并获得批准的单位。"⟩

@[legal_model] def modelArt2p1 : LegalModel (ScopeFacts → Bool) := LegalModel.mk
  { source := art2p1
    methods := [.literal, .systematic]
    conclusion := "适用范围为「领域内或管辖的其他海域」与「核设施、核材料或相关放射性废物之一」的合取；目的条款与原因列举不参与成员资格。"
    scopeNote := "只界定第2条第1款适用范围；不判断具体活动是否安全措施充分。"
    assumptions := ["活动框架折叠于对象字段的外部认定。"]
    externalFacts := ["地域与活动对象。"] } inScope

@[legal_model] def modelArt2p2 : LegalModel (NuclearFacilityFacts → Bool) := LegalModel.mk
  { source := art2p2
    methods := [.literal]
    conclusion := "核设施为四类别的含括析取；每项「等」字子列举非封闭，类别归属由外部认定。"
    scopeNote := "只刻画类别层析取，不断言子项完备。"
    assumptions := ["类别归属为外部事实。"]
    externalFacts := ["是否属核动力厂及装置、其他反应堆、核燃料循环设施、放射性废物设施。"] } isNuclearFacility

@[legal_model] def modelArt2p3 : LegalModel (NuclearMaterialFacts → Bool) := LegalModel.mk
  { source := art2p3
    methods := [.literal, .systematic]
    conclusion := "核材料为铀-235制品、铀-233制品、钚-239制品与法律行政法规规定的其他管制材料的含括析取。"
    scopeNote := "第四项转致其他规范；具体管制清单不在本模型内。"
    assumptions := ["材料归属为外部事实。"]
    externalFacts := ["材料种类与管制清单归属。"] } isNuclearMaterial

@[legal_model] def modelArt2p4 : LegalModel (RadioactiveWasteFacts → Bool) := LegalModel.mk
  { source := art2p4
    methods := [.literal]
    conclusion := "放射性废物须同时满足来源（运行、退役）、放射性核素含量高于清洁解控水平、预期不再使用；等于解控水平不成立。"
    scopeNote := "浓度与比活度须同口径比较；清洁解控水平的具体数值由外部标准给定。"
    assumptions := ["调用方保证浓度与比活度同口径。"]
    externalFacts := ["来源、活度比较结果与预期不再使用。"] } isRadioactiveWaste

@[legal_model] def modelArt93p3 : LegalModel (DefenseInDepthFacts → Bool) := LegalModel.mk
  { source := art93p3
    methods := [.literal, .systematic]
    conclusion := "纵深防御为递进、独立的防护/缓解措施或实物屏障之系列；目的条款不作成员条件。"
    scopeNote := "只界定第93条第3款用语，不判断具体防护设计是否达标。"
    assumptions := ["「系列」要求至少两项措施。"]
    externalFacts := ["措施是否递进、独立、成系列。"] } isDefenseInDepth

@[legal_model] def modelArt93p8 : LegalModel (DecommissioningFacts → Bool) := LegalModel.mk
  { source := art93p8
    methods := [.literal, .systematic]
    conclusion := "退役须采取去污、拆除、清除等措施之一或更多，使场所或设备不再使用，且辐射剂量满足国家相关标准。"
    scopeNote := "措施列举含「等」字，非封闭；剂量标准由外部规范给定。"
    assumptions := ["措施为析取读法、剂量达标为外部认定。"]
    externalFacts := ["措施、停用状态与剂量达标。"] } isDecommissioned

@[legal_model] def modelArt93p9 : LegalModel (ExperienceFeedbackFacts → Bool) := LegalModel.mk
  { source := art93p9
    methods := [.literal]
    conclusion := "经验反馈为收集、筛选、评价、分析、处理、分发六步合取（按最强读法建模，属解释选择）。"
    scopeNote := "六步合取是标注的解释选择；目的条款不作成员条件。"
    assumptions := ["六步均作外部事实认定。"]
    externalFacts := ["各环节是否完成。"] } isExperienceFeedback

@[legal_model] def modelArt93p10 : LegalModel (ConsignorFacts → Bool) := LegalModel.mk
  { source := art93p10
    methods := [.literal]
    conclusion := "托运人为境内、申请将货物提交运输、获得批准、属于单位的合取。"
    scopeNote := "只界定第93条第10款用语；运输章的具体义务不在本模型内。"
    assumptions := ["四要件为外部事实认定。"]
    externalFacts := ["境内、申请、批准与单位属性。"] } isConsignor

/-! ### 第 2 条全四款官方单元映射与 NormVerify 结构化对照（第 93 条由 NuclearSafetyDefinitions 主责投影） -/

/-- 第 2 条全部四款（适用范围、核设施、核材料、放射性废物）规范单元标识。 -/
@[legal_model, legal_non_action]
inductive Art2ScopeUnit where
  | applicabilityScope
  | nuclearFacilityDef
  | nuclearMaterialDef
  | radioactiveWasteDef
  deriving DecidableEq, Repr

@[legal_model] def art2p1UnitModel : LegalModel (List Art2ScopeUnit) :=
  art2p1.literalModel
    "第2条第1款界定本法在中华人民共和国领域及管辖的其他海域内的适用范围与核安全活动对象。"
    "仅核对第2条第1款全文与抽取记录对照。"
    [.applicabilityScope]

@[legal_model] def art2p1UnitMapping : EnumerationMapping art2p1UnitModel :=
  art2p1UnitModel.mapSingleExplicit
    "在中华人民共和国领域及管辖的其他海域内，对核设施、核材料及相关放射性废物采取充分的预防、保护、缓解和监管等安全措施，防止由于技术原因、人为原因或者自然灾害造成核事故，最大限度减轻核事故情况下的放射性后果的活动，适用本法。"
    [.applicabilityScope]

@[norm_projection] def art2p1UnitProjection : EnumerationProjection art2p1UnitModel :=
  art2p1UnitMapping.statement .purpose
    "在中华人民共和国领域及管辖的其他海域内从事核设施、核材料及相关放射性废物安全活动的单位和个人"
    (decode := art2p1UnitMapping.decodeExact
      "对核设施、核材料及相关放射性废物采取充分的预防、保护、缓解和监管等安全措施，防止造成核事故，最大限度减轻放射性后果的活动，适用本法"
      "在中华人民共和国领域及管辖的其他海域内，对核设施、核材料及相关放射性废物采取充分的预防、保护、缓解和监管等安全措施，防止由于技术原因、人为原因或者自然灾害造成核事故，最大限度减轻核事故情况下的放射性后果的活动，适用本法。")
    (territorialScope := some "中华人民共和国领域及管辖的其他海域")

@[legal_model] def art2p2UnitModel : LegalModel (List Art2ScopeUnit) :=
  art2p2.literalModel
    "第2条第2款分四项界定核设施法定范围。"
    "仅核对第2条第2款全文与合并换行抽取记录对照。"
    [.nuclearFacilityDef]

@[legal_model] def art2p2UnitMapping : EnumerationMapping art2p2UnitModel :=
  art2p2UnitModel.mapSingleExplicit
    "核设施，是指：\n（一）核电厂、核热电厂、核供汽供热厂等核动力厂及装置；\n（二）核动力厂以外的研究堆、实验堆、临界装置等其他反应堆；\n（三）核燃料生产、加工、贮存和后处理设施等核燃料循环设施；\n（四）放射性废物的处理、贮存、处置设施。"
    [.nuclearFacilityDef]

@[norm_projection] def art2p2UnitProjection : EnumerationProjection art2p2UnitModel :=
  art2p2UnitMapping.statement .composition "核设施"
    (decode := art2p2UnitMapping.decodeExact
      "是指核电厂、核热电厂、核供汽供热厂等核动力厂及装置；核动力厂以外的研究堆、实验堆、临界装置等其他反应堆；核燃料生产、加工、贮存和后处理设施等核燃料循环设施；放射性废物的处理、贮存、处置设施"
      "核设施，是指：\n（一）核电厂、核热电厂、核供汽供热厂等核动力厂及装置；\n（二）核动力厂以外的研究堆、实验堆、临界装置等其他反应堆；\n（三）核燃料生产、加工、贮存和后处理设施等核燃料循环设施；\n（四）放射性废物的处理、贮存、处置设施。")
    (joinPrintedLines := true)

@[legal_model] def art2p3UnitModel : LegalModel (List Art2ScopeUnit) :=
  art2p3.literalModel
    "第2条第3款分四项界定核材料法定范围。"
    "仅核对第2条第3款全文与合并换行抽取记录对照。"
    [.nuclearMaterialDef]

@[legal_model] def art2p3UnitMapping : EnumerationMapping art2p3UnitModel :=
  art2p3UnitModel.mapSingleExplicit
    "核材料，是指：\n（一）铀－235材料及其制品；\n（二）铀－233材料及其制品；\n（三）钚－239材料及其制品；\n（四）法律、行政法规规定的其他需要管制的核材料。"
    [.nuclearMaterialDef]

@[norm_projection] def art2p3UnitProjection : EnumerationProjection art2p3UnitModel :=
  art2p3UnitMapping.statement .composition "核材料"
    (decode := art2p3UnitMapping.decodeExact
      "是指铀－235材料及其制品；铀－233材料及其制品；钚－239材料及其制品；法律、行政法规规定的其他需要管制的核材料"
      "核材料，是指：\n（一）铀－235材料及其制品；\n（二）铀－233材料及其制品；\n（三）钚－239材料及其制品；\n（四）法律、行政法规规定的其他需要管制的核材料。")
    (joinPrintedLines := true)

@[legal_model] def art2p4UnitModel : LegalModel (List Art2ScopeUnit) :=
  art2p4.literalModel
    "第2条第4款界定放射性废物的产生来源、放射性核素状态、清洁解控水平与废弃属性。"
    "仅核对第2条第4款全文与抽取记录对照。"
    [.radioactiveWasteDef]

@[legal_model] def art2p4UnitMapping : EnumerationMapping art2p4UnitModel :=
  art2p4UnitModel.mapSingleExplicit
    "放射性废物，是指核设施运行、退役产生的，含有放射性核素或者被放射性核素污染，其浓度或者比活度大于国家确定的清洁解控水平，预期不再使用的废弃物。"
    [.radioactiveWasteDef]

@[norm_projection] def art2p4UnitProjection : EnumerationProjection art2p4UnitModel :=
  art2p4UnitMapping.statement .composition "放射性废物"
    (decode := art2p4UnitMapping.decodeWrapped "放射性废物，" "。")

end CnLaw.Semantics.NuclearSafetyScopeDefinitions
