import Init

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
/-!
# CnLaw.Semantics.NuclearSafetyDefinitions — 《中华人民共和国核安全法》第93条用语定义语义建模（节选）

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`，94 条）第 93 条。
文本来源为仓库骨架 `CnLawNational/N/Administrative/S066/Part002.lean` 第 50–59 行
（`i_170`–`i_179`，均属 `s_93`），本模块逐字引文均抄自该骨架，不另行编造。
已逐项核对：`i_170`–`i_179` 共 10 款，骨架类别均为界定用语含义的 definition 条目。

第 93 条全量盘点（10 款 = 第 1 款导语 + 9 个定义用语；按骨架项号）：
- 第 1 款（i_170，导语，非定义用语）：「本法中下列用语的含义：」
- 第 2 款（i_171）：核事故
- 第 3 款（i_172）：纵深防御
- 第 4 款（i_173）：核设施营运单位
- 第 5 款（i_174）：核安全设备
- 第 6 款（i_175）：乏燃料
- 第 7 款（i_176）：停闭
- 第 8 款（i_177）：退役
- 第 9 款（i_178）：经验反馈
- 第 10 款（i_179）：托运人

即全部 9 个定义用语为：核事故、纵深防御、核设施营运单位、核安全设备、乏燃料、
停闭、退役、经验反馈、托运人。

建模节选（4 个用语）与选择理由：仅建模与许可证／罚则条文衔接、且成员资格可由
定义文本的封闭合取／析取条件刻画的用语：
- 核事故：事故与罚则的触发对象；定义给出封闭的来源列举（核燃料、放射性产物、
  放射性废物、运入运出核设施的核材料）与危害类型列举（放射性、毒害性、爆炸性、
  其他危害性，或者一系列事故），可逐字拆为 Bool 析取。
- 核安全设备：许可证核查的设备对象；定义为「在核设施中使用＋执行核安全功能＋
  设备」的合取，三条件均可作外部认定 Bool。
- 乏燃料：核燃料全周期（辐照—卸出—废物处理）衔接对象；定义为「受过辐照＋
  从堆芯永久卸出＋核燃料」的合取，条件封闭。
- 停闭：设施许可证状态转换对象；定义为「已经停止运行＋不再启动」的合取，
  两条件封闭、可逐字拆分。
四词定义文本「是指……」之后均为可枚举或可合取的条件，无目的条款掺入成员资格。

未建模用语的处置：
- 核设施营运单位：已在 `CnLaw.Semantics.NuclearSafetyCore` B 组建模
  （`OperatorFacts`／`isNuclearOperator`，锚 i_173 并衔接第 79、85 条）；本模块
  只作交叉引用，不重复定义。
- 纵深防御（i_172）：描述性机制用语——「通过设定一系列递进并且独立的防护、
  缓解措施或者实物屏障，防止核事故发生，减轻核事故后果」以手段与目的（防止
  发生、减轻后果）界定一种防护体系，不是可供许可证／罚则直接归入的主体或对象
  类别，归纯描述用语，不建模。
- 退役（i_177）：过程—结果描述用语——措施为「去污、拆除和清除等措施」，
  「等」字使列举非封闭，且结果条件「辐射剂量满足国家相关标准的要求」依赖外部
  标准；成员资格不由封闭条件构成，本节选不建模（其与停闭的先后关系文本未明言，
  本模块不臆断）。
- 经验反馈（i_178）：活动程序描述用语——「收集、筛选、评价、分析、处理和分发」
  为信息处理流程，尾部为目的条款（总结推广、防止重复发生），所指为活动而非
  许可证／罚则的归类对象，不建模。
- 托运人（i_179）：条件本身可拆（境内、申请提交运输、获得批准、单位），但
  本节选限 4 个用语，优先保留与设施许可证状态（停闭）、设备准入（核安全设备）、
  燃料全周期（乏燃料）及事故触发（核事故）直接衔接的四词；托运人留待运输章
  后续模块处理（该四项其后已由本专题 `NuclearSafetyScopeDefinitions` 补建，见下文「后续补建」）。

后续补建：上述「不建模」四项（纵深防御、退役、经验反馈、托运人）已由
`CnLaw.Semantics.NuclearSafetyScopeDefinitions` 以外部认定 Bool 条件组合补建；
该模块头注记录其与本节原不建模理由的口径关系（目的条款 excluded、非封闭
列举非封闭处理、经验反馈六步合取为最强读法的解释选择），本节原处置不改。

分类核验：上述 10 款已按骨架逐项积极核对——款号、归属条文 `s_93` 与 definition
类别均与骨架一致，无骨架分类与文本不符的情形（正向核验通过）。

重叠／不交声明：本模块不主张词与词之间的不交关系。定义文本不支持的候选（如
乏燃料与放射性废物、核材料分类之间的排斥）一律不臆断；唯一记录的并存情形是
核事故内部「单次危害性事故」与「一系列事故」两个析取支可同时为真（见
`art93_nuclearAccident_boundary_concrete`）——此为 Bool 析取的含括读法，
文中的「或者」不被读作互斥。本模块未发现定义文本自身的重叠矛盾，
不作任何缺陷断言。

建模约定：各 `Facts` 结构的 Bool 字段均为定义文本条件的外部认定参数
（是否满足该条件由外部认定，模块只刻画条件组合）；析取在 Bool 层为含括
析取；核安全设备中「包括核安全机械设备和核安全电气设备」为说明性列举
（包括），不设为成员资格的必要条件，仅设两个外部子类的标记字段，
其为真本身不产生核安全设备资格（须另满足三合取条件）。
-/

namespace CnLaw.Semantics.NuclearSafetyDefinitions

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

/-! ## 核事故（第 93 条第 2 款，i_171） -/

/-- 第 93 条第 2 款逐字文本（骨架 i_171）：
「核事故，是指核设施内的核燃料、放射性产物、放射性废物或者运入运出核设施的
核材料所发生的放射性、毒害性、爆炸性或者其他危害性事故，或者一系列事故。」
建模约定：四个来源项与四个危害类型项逐字对应；「或者一系列事故」读作与
危害类型并列的一个析取支，与来源条件合取，析取为含括析取。 -/
@[legal_auxiliary "外部事实输入记录：核事故来源与危害类型的事实认定，不承载条文判断"]
structure NuclearAccidentFacts where
  insideFuel : Bool
  insideRadioactiveProduct : Bool
  insideRadioactiveWaste : Bool
  transportedNuclearMaterial : Bool
  radioactiveHarm : Bool
  toxicHarm : Bool
  explosiveHarm : Bool
  otherHarm : Bool
  seriesOfAccidents : Bool
  deriving Repr, DecidableEq

/-- 核事故的定义刻画：来源四项至少一项，且（危害类型至少一项或为一系列事故）。 -/
@[legal_model]
def isNuclearAccident (f : NuclearAccidentFacts) : Bool :=
  (f.insideFuel || f.insideRadioactiveProduct || f.insideRadioactiveWaste ||
      f.transportedNuclearMaterial)
    && (f.radioactiveHarm || f.toxicHarm || f.explosiveHarm || f.otherHarm ||
      f.seriesOfAccidents)

/-- 核事故成立当且仅当来源四项至少一项成立，且（危害类型至少一项或一系列事故成立）。
析取支互不排斥：危害事故与一系列事故可同时成立。 -/
theorem art93_nuclearAccident_iff (f : NuclearAccidentFacts) :
    isNuclearAccident f = true ↔
      (f.insideFuel = true ∨ f.insideRadioactiveProduct = true ∨
        f.insideRadioactiveWaste = true ∨ f.transportedNuclearMaterial = true) ∧
      (f.radioactiveHarm = true ∨ f.toxicHarm = true ∨ f.explosiveHarm = true ∨
        f.otherHarm = true ∨ f.seriesOfAccidents = true) := by
  simp only [isNuclearAccident, Bool.and_eq_true, Bool.or_eq_true, or_assoc]

/-- 无来源者永不构成核事故：来源四项全假时，无论危害类型与系列事故如何，均不成立。 -/
theorem art93_nuclearAccident_requires_source (f : NuclearAccidentFacts)
    (h1 : f.insideFuel = false) (h2 : f.insideRadioactiveProduct = false)
    (h3 : f.insideRadioactiveWaste = false)
    (h4 : f.transportedNuclearMaterial = false) :
    isNuclearAccident f = false := by
  simp [isNuclearAccident, h1, h2, h3, h4]

/-- 边界算例：厂内核燃料放射性危害事故成立；仅为一系列事故（无单次危害类型）成立；
单次危害类型与一系列事故同时成立亦成立（析取含括、重叠见证）；来源全无但危害全备
不成立；无任何危害类型与系列事故不成立；翻转唯一来源（运入运出核材料）为假即不成立。 -/
theorem art93_nuclearAccident_boundary_concrete :
    isNuclearAccident ⟨true, false, false, false, true, false, false, false, false⟩ = true ∧
    isNuclearAccident ⟨false, false, false, true, false, false, false, false, true⟩ = true ∧
    isNuclearAccident ⟨false, true, false, false, false, true, false, false, true⟩ = true ∧
    isNuclearAccident ⟨false, false, false, false, true, true, true, true, true⟩ = false ∧
    isNuclearAccident ⟨true, false, false, false, false, false, false, false, false⟩ = false ∧
    isNuclearAccident ⟨false, false, false, false, false, false, false, false, true⟩ = false := by
  decide

/-! ## 核安全设备（第 93 条第 5 款，i_174） -/

/-- 第 93 条第 5 款逐字文本（骨架 i_174）：
「核安全设备，是指在核设施中使用的执行核安全功能的设备，包括核安全机械设备
和核安全电气设备。」
建模约定：「包括……」为说明性列举，机械／电气子类标记为外部认定字段，
不作为资格必要条件；资格由前三条件合取决定。 -/
@[legal_auxiliary "外部事实输入记录：设备使用场所、功能与子类标记的事实认定"]
structure NuclearSafetyEquipmentFacts where
  usedInNuclearFacility : Bool
  performsNuclearSafetyFunction : Bool
  isEquipment : Bool
  isMechanicalSubtype : Bool
  isElectricalSubtype : Bool
  deriving Repr, DecidableEq

/-- 核安全设备的定义刻画：在核设施中使用、执行核安全功能、且为设备（子类型标记不参与）。 -/
@[legal_model]
def isNuclearSafetyEquipment (f : NuclearSafetyEquipmentFacts) : Bool :=
  f.usedInNuclearFacility && f.performsNuclearSafetyFunction && f.isEquipment

/-- 核安全设备成立当且仅当在核设施中使用、执行核安全功能且为设备三条件同时成立。 -/
theorem art93_nuclearSafetyEquipment_iff (f : NuclearSafetyEquipmentFacts) :
    isNuclearSafetyEquipment f = true ↔
      f.usedInNuclearFacility = true ∧ f.performsNuclearSafetyFunction = true ∧
      f.isEquipment = true := by
  simp only [isNuclearSafetyEquipment, Bool.and_eq_true, and_assoc]

/-- 不执行核安全功能者永不构成核安全设备——与机械／电气子类标记无关。 -/
theorem art93_equipment_requires_safety_function (f : NuclearSafetyEquipmentFacts)
    (h : f.performsNuclearSafetyFunction = false) :
    isNuclearSafetyEquipment f = false := by
  simp [isNuclearSafetyEquipment, h]

/-- 边界算例：三条件成立时资格成立（子类标记全假亦成立，证「包括」非必要条件）；
翻转任一核心字段（在用地点为假、核安全功能为假、设备为假）即不成立；
仅有子类标记（机械为真、电气为真）而核心条件不备亦不成立。 -/
theorem art93_nuclearSafetyEquipment_boundary_concrete :
    isNuclearSafetyEquipment ⟨true, true, true, false, false⟩ = true ∧
    isNuclearSafetyEquipment ⟨true, true, true, true, true⟩ = true ∧
    isNuclearSafetyEquipment ⟨false, true, true, true, false⟩ = false ∧
    isNuclearSafetyEquipment ⟨true, false, true, false, true⟩ = false ∧
    isNuclearSafetyEquipment ⟨true, true, false, true, true⟩ = false ∧
    isNuclearSafetyEquipment ⟨false, false, false, true, true⟩ = false := by
  decide

/-! ## 乏燃料（第 93 条第 6 款，i_175） -/

/-- 第 93 条第 6 款逐字文本（骨架 i_175）：
「乏燃料，是指在反应堆堆芯内受过辐照并从堆芯永久卸出的核燃料。」
三个条件逐字对应：核燃料、在反应堆堆芯内受过辐照、从堆芯永久卸出。 -/
@[legal_auxiliary "外部事实输入记录：核燃料、辐照与卸出的事实认定"]
structure SpentFuelFacts where
  isNuclearFuel : Bool
  irradiatedInReactorCore : Bool
  permanentlyUnloadedFromCore : Bool
  deriving Repr, DecidableEq

/-- 乏燃料的定义刻画：核燃料，且在堆芯内受过辐照，且从堆芯永久卸出。 -/
@[legal_model]
def isSpentFuel (f : SpentFuelFacts) : Bool :=
  f.isNuclearFuel && f.irradiatedInReactorCore && f.permanentlyUnloadedFromCore

/-- 乏燃料成立当且仅当核燃料、堆芯内受过辐照、从堆芯永久卸出三条件同时成立。 -/
theorem art93_spentFuel_iff (f : SpentFuelFacts) :
    isSpentFuel f = true ↔
      f.isNuclearFuel = true ∧ f.irradiatedInReactorCore = true ∧
      f.permanentlyUnloadedFromCore = true := by
  simp only [isSpentFuel, Bool.and_eq_true, and_assoc]

/-- 边界算例：三条件全备成立；翻转任一字段——非核燃料、未在堆芯内受过辐照、
未从堆芯永久卸出——即不成立（单字段翻转证伪）。 -/
theorem art93_spentFuel_boundary_concrete :
    isSpentFuel ⟨true, true, true⟩ = true ∧
    isSpentFuel ⟨false, true, true⟩ = false ∧
    isSpentFuel ⟨true, false, true⟩ = false ∧
    isSpentFuel ⟨true, true, false⟩ = false := by
  decide

/-! ## 停闭（第 93 条第 7 款，i_176） -/

/-- 第 93 条第 7 款逐字文本（骨架 i_176）：
「停闭，是指核设施已经停止运行，并且不再启动。」
两个条件逐字对应：已经停止运行、不再启动（后者以「不再启动」为真值字段）。 -/
@[legal_auxiliary "外部事实输入记录：停止运行与不再启动的事实认定"]
structure ShutdownFacts where
  alreadyStoppedOperation : Bool
  noLongerStarts : Bool
  deriving Repr, DecidableEq

/-- 停闭的定义刻画：已经停止运行，并且不再启动。 -/
@[legal_model]
def isShutdown (f : ShutdownFacts) : Bool :=
  f.alreadyStoppedOperation && f.noLongerStarts

/-- 停闭成立当且仅当已经停止运行且不再启动两条件同时成立。 -/
theorem art93_shutdown_iff (f : ShutdownFacts) :
    isShutdown f = true ↔
      f.alreadyStoppedOperation = true ∧ f.noLongerStarts = true := by
  simp [isShutdown]

/-- 边界算例：两条件全备成立；仅翻转其一——已经停止运行但仍将启动，
或尚未停止运行但不再启动——均不成立。 -/
theorem art93_shutdown_boundary_concrete :
    isShutdown ⟨true, true⟩ = true ∧
    isShutdown ⟨true, false⟩ = false ∧
    isShutdown ⟨false, true⟩ = false ∧
    isShutdown ⟨false, false⟩ = false := by
  decide

/-- Main.lean 演示输出入口（可执行演示入口，可由 Main 接入调用；本专题 PR 不修改 Main.lean）：四个建模用语在临界字段翻转前后的
成员资格变化——核事故（来源全无／一系列事故／危害与系列并存）、核安全设备
（子类标记不产生资格）、乏燃料（永久卸出翻转）、停闭（不再启动翻转）。 -/
@[legal_auxiliary "可执行演示输出，不承载法律判断"]
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第93条定义用语（核事故／核安全设备／乏燃料／停闭）成员资格翻转演示"
  IO.println s!"    - 核事故 厂内核燃料＋放射性危害={isNuclearAccident ⟨true, false, false, false, true, false, false, false, false⟩}; 仅一系列事故（运出核材料）={isNuclearAccident ⟨false, false, false, true, false, false, false, false, true⟩}; 危害与系列并存={isNuclearAccident ⟨false, true, false, false, false, true, false, false, true⟩}; 来源全无但危害全备={isNuclearAccident ⟨false, false, false, false, true, true, true, true, true⟩}"
  IO.println s!"    - 核安全设备 核心三条件成立（子类标记假）={isNuclearSafetyEquipment ⟨true, true, true, false, false⟩}; 仅子类标记为真={isNuclearSafetyEquipment ⟨false, false, false, true, true⟩}; 翻转核安全功能={isNuclearSafetyEquipment ⟨true, false, true, true, true⟩}"
  IO.println s!"    - 乏燃料 三条件全备={isSpentFuel ⟨true, true, true⟩}; 翻转永久卸出={isSpentFuel ⟨true, true, false⟩}; 翻转堆芯内受辐照={isSpentFuel ⟨true, false, true⟩}"
  IO.println s!"    - 停闭 停止运行且不再启动={isShutdown ⟨true, true⟩}; 翻转不再启动={isShutdown ⟨true, false⟩}; 交叉引用: 核设施营运单位见 NuclearSafetyCore 的 isNuclearOperator，本模块不重复定义"


/-! ## 法源与解释绑定

第 93 条各款逐字原文取自仓内骨架 `CnLawNational/N/Administrative/S066/Part002.lean`（i_171–i_176）。
以下 `LegalModel` 只声明「原文—解释方法—模型判断」的关联，不构成立法或解释结论。 -/

@[legal_source] def art93p2 : SourceText where
  provision := ⟨.registered "cn_04_066", "2017-09-01", 93, "2"⟩
  quotation := "核事故，是指核设施内的核燃料、放射性产物、放射性废物或者运入运出核设施的核材料所发生的放射性、毒害性、爆炸性或者其他危害性事故，或者一系列事故。"

@[legal_model] def modelArt93p2 : LegalModel (NuclearAccidentFacts → Bool) := LegalModel.mk
  { source := art93p2
    methods := [.literal, .systematic]
    conclusion := "核事故以来源四项之一与（危害类型四项之一或一系列事故）的合取为构成，析取取含括读法。"
    scopeNote := "仅界定第93条第2款用语，不判断个案事故是否成立，也不主张与放射性废物、核材料等相邻用语的排斥关系。"
    assumptions := ["各来源与危害字段均由外部认定。"]
    externalFacts := ["核燃料、放射性产物、放射性废物、运入运出核材料的事实归属；危害类型与系列性。"] } isNuclearAccident

@[legal_source] def art93p5 : SourceText where
  provision := ⟨.registered "cn_04_066", "2017-09-01", 93, "5"⟩
  quotation := "核安全设备，是指在核设施中使用的执行核安全功能的设备，包括核安全机械设备和核安全电气设备。"

@[legal_model] def modelArt93p5 : LegalModel (NuclearSafetyEquipmentFacts → Bool) := LegalModel.mk
  { source := art93p5
    methods := [.literal, .systematic]
    conclusion := "核安全设备为「在核设施中使用、执行核安全功能、属于设备」三要件合取；机械/电气子类为说明性列举，不构成必要要件。"
    scopeNote := "仅界定第93条第5款用语，不判断具体设备准入或检定结论。"
    assumptions := ["「包括」按说明性列举读法，子类标记不参与资格判定。"]
    externalFacts := ["使用场所、功能与设备属性的事实认定。"] } isNuclearSafetyEquipment

@[legal_source] def art93p6 : SourceText where
  provision := ⟨.registered "cn_04_066", "2017-09-01", 93, "6"⟩
  quotation := "乏燃料，是指在反应堆堆芯内受过辐照并从堆芯永久卸出的核燃料。"

@[legal_model] def modelArt93p6 : LegalModel (SpentFuelFacts → Bool) := LegalModel.mk
  { source := art93p6
    methods := [.literal]
    conclusion := "乏燃料为核燃料、堆芯内受过辐照、从堆芯永久卸出三要件合取。"
    scopeNote := "仅界定第93条第6款用语，不判断燃料循环环节的许可或处置义务。"
    assumptions := ["三要件均作外部事实认定。"]
    externalFacts := ["燃料属性、辐照位置与卸出状态。"] } isSpentFuel

@[legal_source] def art93p7 : SourceText where
  provision := ⟨.registered "cn_04_066", "2017-09-01", 93, "7"⟩
  quotation := "停闭，是指核设施已经停止运行，并且不再启动。"

@[legal_model] def modelArt93p7 : LegalModel (ShutdownFacts → Bool) := LegalModel.mk
  { source := art93p7
    methods := [.literal]
    conclusion := "停闭为「已经停止运行」与「不再启动」两要件合取。"
    scopeNote := "仅界定第93条第7款用语；与退役的先后关系原文未明言，不臆断。"
    assumptions := ["「不再启动」作外部事实认定。"]
    externalFacts := ["停止运行状态与是否再启动。"] } isShutdown

/-! ### 第 93 条全十款官方定义单元映射与 NormVerify 结构化对照 -/

/-- 第 93 条全部 10 款（第 1 款导语及第 2–10 款九项法定用语定义）规范单元标识。 -/
@[legal_model, legal_non_action]
inductive Art93DefUnit where
  | intro
  | nuclearAccident
  | defenseInDepth
  | nuclearOperator
  | nuclearSafetyEquipment
  | spentFuel
  | shutdown
  | decommissioning
  | experienceFeedback
  | consignor
  deriving DecidableEq, Repr

@[legal_model] def art93p1UnitModel : LegalModel (List Art93DefUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "1"⟩, "本法中下列用语的含义："⟩
    "第93条第1款为本法九项法定用语定义的统领导语。"
    "仅核对第93条第1款导语与抽取记录对照。"
    [.intro]

@[legal_model] def art93p1UnitMapping : EnumerationMapping art93p1UnitModel :=
  art93p1UnitModel.mapSingleExplicit "本法中下列用语的含义：" [.intro]

@[norm_projection] def art93p1UnitProjection : EnumerationProjection art93p1UnitModel :=
  art93p1UnitMapping.statement .composition "本法"
    (decode := art93p1UnitMapping.decodeExact "界定本法中下列用语的含义" "本法中下列用语的含义：")

@[legal_model] def art93p2UnitModel : LegalModel (List Art93DefUnit) :=
  art93p2.literalModel
    "第93条第2款界定核事故的来源范围与危害类型。"
    "仅核对第93条第2款全文与抽取记录对照。"
    [.nuclearAccident]

@[legal_model] def art93p2UnitMapping : EnumerationMapping art93p2UnitModel :=
  art93p2UnitModel.mapSingleExplicit
    "核事故，是指核设施内的核燃料、放射性产物、放射性废物或者运入运出核设施的核材料所发生的放射性、毒害性、爆炸性或者其他危害性事故，或者一系列事故。"
    [.nuclearAccident]

@[norm_projection] def art93p2UnitProjection : EnumerationProjection art93p2UnitModel :=
  art93p2UnitMapping.statement .composition "核事故"
    (decode := art93p2UnitMapping.decodeWrapped "核事故，" "。")

@[legal_model] def art93p3UnitModel : LegalModel (List Art93DefUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "3"⟩,
     "纵深防御，是指通过设定一系列递进并且独立的防护、缓解措施或者实物屏障，防止核事故发生，减轻核事故后果。"⟩
    "第93条第3款界定纵深防御的措施序列与目的。"
    "仅核对第93条第3款全文与抽取记录对照。"
    [.defenseInDepth]

@[legal_model] def art93p3UnitMapping : EnumerationMapping art93p3UnitModel :=
  art93p3UnitModel.mapSingleExplicit
    "纵深防御，是指通过设定一系列递进并且独立的防护、缓解措施或者实物屏障，防止核事故发生，减轻核事故后果。"
    [.defenseInDepth]

@[norm_projection] def art93p3UnitProjection : EnumerationProjection art93p3UnitModel :=
  art93p3UnitMapping.statement .composition "纵深防御"
    (decode := art93p3UnitMapping.decodeWrapped "纵深防御，" "。")

@[legal_model] def art93p4UnitModel : LegalModel (List Art93DefUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "4"⟩,
     "核设施营运单位，是指在中华人民共和国境内，申请或者持有核设施安全许可证，可以经营和运行核设施的单位。"⟩
    "第93条第4款界定核设施营运单位的地域、许可与经营运行要件。"
    "仅核对第93条第4款全文与抽取记录对照。"
    [.nuclearOperator]

@[legal_model] def art93p4UnitMapping : EnumerationMapping art93p4UnitModel :=
  art93p4UnitModel.mapSingleExplicit
    "核设施营运单位，是指在中华人民共和国境内，申请或者持有核设施安全许可证，可以经营和运行核设施的单位。"
    [.nuclearOperator]

@[norm_projection] def art93p4UnitProjection : EnumerationProjection art93p4UnitModel :=
  art93p4UnitMapping.statement .composition "核设施营运单位"
    (decode := art93p4UnitMapping.decodeWrapped "核设施营运单位，" "。")

@[legal_model] def art93p5UnitModel : LegalModel (List Art93DefUnit) :=
  art93p5.literalModel
    "第93条第5款界定核安全设备的使用场所、功能与子类列举。"
    "仅核对第93条第5款全文与抽取记录对照。"
    [.nuclearSafetyEquipment]

@[legal_model] def art93p5UnitMapping : EnumerationMapping art93p5UnitModel :=
  art93p5UnitModel.mapSingleExplicit
    "核安全设备，是指在核设施中使用的执行核安全功能的设备，包括核安全机械设备和核安全电气设备。"
    [.nuclearSafetyEquipment]

@[norm_projection] def art93p5UnitProjection : EnumerationProjection art93p5UnitModel :=
  art93p5UnitMapping.statement .composition "核安全设备"
    (decode := art93p5UnitMapping.decodeWrapped "核安全设备，" "。")

@[legal_model] def art93p6UnitModel : LegalModel (List Art93DefUnit) :=
  art93p6.literalModel
    "第93条第6款界定乏燃料的辐照与永久卸出要件。"
    "仅核对第93条第6款全文与抽取记录对照。"
    [.spentFuel]

@[legal_model] def art93p6UnitMapping : EnumerationMapping art93p6UnitModel :=
  art93p6UnitModel.mapSingleExplicit "乏燃料，是指在反应堆堆芯内受过辐照并从堆芯永久卸出的核燃料。" [.spentFuel]

@[norm_projection] def art93p6UnitProjection : EnumerationProjection art93p6UnitModel :=
  art93p6UnitMapping.statement .composition "乏燃料"
    (decode := art93p6UnitMapping.decodeWrapped "乏燃料，" "。")

@[legal_model] def art93p7UnitModel : LegalModel (List Art93DefUnit) :=
  art93p7.literalModel
    "第93条第7款界定停闭的停止运行且不再启动要件。"
    "仅核对第93条第7款全文与抽取记录对照。"
    [.shutdown]

@[legal_model] def art93p7UnitMapping : EnumerationMapping art93p7UnitModel :=
  art93p7UnitModel.mapSingleExplicit "停闭，是指核设施已经停止运行，并且不再启动。" [.shutdown]

@[norm_projection] def art93p7UnitProjection : EnumerationProjection art93p7UnitModel :=
  art93p7UnitMapping.statement .composition "停闭"
    (decode := art93p7UnitMapping.decodeWrapped "停闭，" "。")

@[legal_model] def art93p8UnitModel : LegalModel (List Art93DefUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "8"⟩,
     "退役，是指采取去污、拆除和清除等措施，使核设施不再使用的场所或者设备的辐射剂量满足国家相关标准的要求。"⟩
    "第93条第8款界定退役的措施与辐射剂量达标要求。"
    "仅核对第93条第8款全文与抽取记录对照。"
    [.decommissioning]

@[legal_model] def art93p8UnitMapping : EnumerationMapping art93p8UnitModel :=
  art93p8UnitModel.mapSingleExplicit
    "退役，是指采取去污、拆除和清除等措施，使核设施不再使用的场所或者设备的辐射剂量满足国家相关标准的要求。"
    [.decommissioning]

@[norm_projection] def art93p8UnitProjection : EnumerationProjection art93p8UnitModel :=
  art93p8UnitMapping.statement .composition "退役"
    (decode := art93p8UnitMapping.decodeWrapped "退役，" "。")

@[legal_model] def art93p9UnitModel : LegalModel (List Art93DefUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "9"⟩,
     "经验反馈，是指对核设施的事件、质量问题和良好实践等信息进行收集、筛选、评价、分析、处理和分发，总结推广良好实践经验，防止类似事件和问题重复发生。"⟩
    "第93条第9款界定经验反馈的信息处理流程与目的。"
    "仅核对第93条第9款全文与抽取记录对照。"
    [.experienceFeedback]

@[legal_model] def art93p9UnitMapping : EnumerationMapping art93p9UnitModel :=
  art93p9UnitModel.mapSingleExplicit
    "经验反馈，是指对核设施的事件、质量问题和良好实践等信息进行收集、筛选、评价、分析、处理和分发，总结推广良好实践经验，防止类似事件和问题重复发生。"
    [.experienceFeedback]

@[norm_projection] def art93p9UnitProjection : EnumerationProjection art93p9UnitModel :=
  art93p9UnitMapping.statement .composition "经验反馈"
    (decode := art93p9UnitMapping.decodeWrapped "经验反馈，" "。")

@[legal_model] def art93p10UnitModel : LegalModel (List Art93DefUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 93, "10"⟩,
     "托运人，是指在中华人民共和国境内，申请将托运货物提交运输并获得批准的单位。"⟩
    "第93条第10款界定托运人的境内、申请与获批单位要件。"
    "仅核对第93条第10款全文与抽取记录对照。"
    [.consignor]

@[legal_model] def art93p10UnitMapping : EnumerationMapping art93p10UnitModel :=
  art93p10UnitModel.mapSingleExplicit "托运人，是指在中华人民共和国境内，申请将托运货物提交运输并获得批准的单位。" [.consignor]

@[norm_projection] def art93p10UnitProjection : EnumerationProjection art93p10UnitModel :=
  art93p10UnitMapping.statement .composition "托运人"
    (decode := art93p10UnitMapping.decodeWrapped "托运人，" "。")

end CnLaw.Semantics.NuclearSafetyDefinitions
