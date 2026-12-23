import Init

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary
/-!
# CnLaw.Semantics.NuclearSafetyWasteExemption — 《中华人民共和国核安全法》第四十三条放射性废物许可与豁免

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`）。文本来源为仓库骨架
CnLawNational/N/Administrative/S066/Part001.lean，本模块逐字引文抄自该骨架，不另行编造；
建模约定与本仓库 CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean 一致，全部事实参数均由外部认定。

## 逐字文本（骨架核对）

第四十三条第 1 款（骨架 `s_43`，i_83）：
「国家建立放射性废物管理许可制度。」

第四十三条第 2 款（骨架 i_84）：
「专门从事放射性废物处理、贮存、处置的单位，应当向国务院核安全监督管理部门申请许可。」

第四十三条第 3 款（骨架 i_85）：
「核设施营运单位利用与核设施配套建设的处理、贮存设施，处理、贮存本单位产生的放射性废物的，无需申请许可。」

对照条文（仅作边界说明，本模块不建模）：第二十二条第 2 款（骨架 `s_22`，i_43）：
「核设施营运单位进行核设施选址、建造、运行、退役等活动，应当向国务院核安全监督管理部门申请许可。」
此为核设施安全许可（选址、建造、运行、退役），与第四十三条放射性废物管理许可是两个不同的
许可制度，不得混同：本模块的 `requiresWasteLicence` 只对应第四十三条第 2 款，
不对应第二十二条。

## 跨法对照：生态环境法典第 642、1203 条（2026-08-15 施行）

《生态环境法典》第 1242 条（仓内骨架 `CnLawNational/N/Ecology/S001/Part017.lean` i_2072）
已于 2026-08-15 施行并同时废止《中华人民共和国放射性污染防治法》。与第 43 条放射性废物
许可/豁免直接相关的现行法典条款（骨架 `CnLawNational/N/Ecology/S001/`）：

- 第 642 条第 1 款（i_1074）：「设立专门从事放射性废物贮存、处理、处置的单位，应当经
  国务院生态环境主管部门审查批准，取得许可证；仅贮存、处理本单位产生的放射性废物的，
  无需取得许可证。具体办法由国务院制定。」
- 第 642 条第 2、3 款（i_1075、i_1076）：禁止无许可证或者不按照许可证要求专门从事
  贮存、处理、处置放射性废物；禁止将放射性废物提供或者委托给无许可证的单位和个人。
- 第 1203 条第 1、2 款（i_2021、i_2022）：未经许可或未按照许可证规定从事贮存、处理和
  处置放射性废物活动的，由省级以上人民政府生态环境主管部门没收违法所得、并处罚款等。

与《核安全法》第 43 条的差异（仅列比对与待复核处，**不作冲突定性、不主张立法缺陷**）：

1. **主体范围**：第 43 条第 2 款的许可义务主体是「专门从事放射性废物处理、贮存、处置的
   单位」，第 3 款豁免主体限「核设施营运单位」；法典第 642 条的许可义务主体是「设立
   专门从事……的单位」，豁免表述为「仅贮存、处理本单位产生的放射性废物的」（未限定
   核设施营运单位），文字上主体范围更宽。
2. **活动动词**：两法豁免均只列「贮存、处理」而不含「处置」；法典第 642 条的许可义务
   同样列「贮存、处理、处置」，与第 43 条第 2 款一致。
3. **主管机关**：第 43 条为「国务院核安全监督管理部门」；法典第 642 条为「国务院生态
   环境主管部门」，第 1203 条执法主体为「省级以上人民政府生态环境主管部门」。两法
   主管机关不同，何者适用于核设施配套建设的废物处理、贮存设施，须结合两部法律的
   适用范围与特别规定复核；本模块只建模第 43 条，不判定跨法适用顺序。

## 建模边界、假设与分类

- 正向边界核验（positive boundary verification）：本模块以封闭的活动枚举
  `processing`（处理）/ `storage`（贮存）/ `disposal`（处置）复刻第四十三条第 2、3 款的
  活动动词集合，并逐项证明豁免的合取条件与活动范围。`WasteFacts` 按构造预设
  `activity` 落在第四十三条范围内；非专门单位时第 2 款不课许可（见
  `requiresWasteLicence` 的 docstring）。
- 解释性边界注记（interpretive boundary note）：「处置」不在第 3 款豁免动词
  （处理、贮存）内，是文本动词集合的事实比较（第 2 款为处理、贮存、处置三动词，
  第 3 款为处理、贮存二动词）。该不对称是否构成体系缺口，属于法学复核事项，
  列为 interpretiveGap 候选；本模块不作已确认缺陷（confirmed defect）主张。
- 重叠情形假设：单位既属「专门从事」又属核设施营运单位且满足第 3 款条件时，
  本模块将第 3 款建模为具体豁免、覆盖一般许可要求（exemption overrides），即
  豁免成立时 `needsLicenceAfterExemption` 为假。理由与风险见
  `needsLicenceAfterExemption` 的 docstring；该重叠口径的最终正当性待法学复核。
- 张力候选的边界注记（仅注记，不建模）：第四十三条第 3 款豁免的只是
  第四十三条项下的申请许可义务，其他义务不受影响。第四十四条第 1 款
  （骨架 `s_44`，i_86）逐字文本：
  「核设施营运单位应当对其产生的放射性固体废物和不能经净化排放的放射性废液进行处理，
  使其转变为稳定的、标准化的固体废物后，及时送交放射性废物处置单位处置。」
  其中「及时送交放射性废物处置单位处置」的交付处置义务，与第四十八条第 1 款
  （骨架 `s_48`，i_95）「核设施营运单位应当按照国家规定缴纳乏燃料处理处置费用，
  列入生产成本。」同属许可豁免之外的独立义务（本模块不建模第四十四条及之后条文）；
  获豁免单位在处理自产废物之外，仍受这些义务约束。此点仅作边界声明，
  不在本模块参数、定义或定理中表达。
-/

namespace CnLaw.Semantics.NuclearSafetyWasteExemption

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

/-- 第四十三条的活动动词枚举：第 2 款三动词处理、贮存、处置。 -/
@[legal_model, legal_action]
inductive WasteActivity where
  | processing
  | storage
  | disposal
  deriving Repr, DecidableEq

/-- 外部认定的事实参数：是否专门从事放射性废物处理、贮存、处置；是否为核设施营运单位；
是否利用与核设施配套建设的处理、贮存设施；处理、贮存的是否为本单位产生的放射性废物；
以及活动类别。`isNuclearOperator` 的认定标准对应核安全法对「核设施营运单位」的定义
（见 CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean 对第 93 条第 4 款的处理），本模块不重定义。 -/
@[legal_auxiliary "外部事实输入记录：专门从事、营运单位、配套设施与本单位废物的事实认定"]
structure WasteFacts where
  specializedOperator : Bool
  isNuclearOperator : Bool
  usesAuxiliaryFacilities : Bool
  ownUnitWaste : Bool
  activity : WasteActivity
  deriving Repr, DecidableEq

/-- 第四十三条第 2 款的许可要求：专门从事放射性废物处理、贮存、处置的单位应当申请许可。
按 `WasteFacts` 的构造约定，`activity` 预设已落在第四十三条范围内
（处理、贮存、处置三者之一），故第 2 款要求恰由 `specializedOperator` 刻画，
不随活动三选一而变化；非专门单位时第 2 款不课许可。 -/
@[legal_model]
def requiresWasteLicence (f : WasteFacts) : Bool :=
  f.specializedOperator

/-- 第四十三条第 3 款豁免：核设施营运单位利用与核设施配套建设的处理、贮存设施，
处理、贮存本单位产生的放射性废物的，无需申请许可。合取四条件：
营运单位身份、利用配套处理/贮存设施、本单位产生、活动为处理或贮存。
第 3 款动词集合只有处理、贮存，处置不在其内（文本事实比较，见文件头边界注记）。 -/
@[legal_model]
def art43Exempt (f : WasteFacts) : Bool :=
  f.isNuclearOperator && f.usesAuxiliaryFacilities && f.ownUnitWaste &&
    (match f.activity with
     | .processing => true
     | .storage => true
     | .disposal => false)

/-- 豁免后的净许可义务：第 2 款要求且未获第 3 款豁免。
重叠情形假设：同一单位既满足第 2 款（专门从事）又满足第 3 款四条件时，
文本上「无需申请许可」被建模为具体豁免覆盖一般许可要求，故豁免成立即净义务为假
（`art43_exempt_concrete` 的专门处置对照项以外的重叠算例见证该假设）。
该假设是本模块的解释口径而非条文复述，其正当性待法学复核；
此处仅按第 3 款的规范强度（specific exemption）建模。 -/
@[legal_model]
def needsLicenceAfterExemption (f : WasteFacts) : Bool :=
  requiresWasteLicence f && !art43Exempt f

/-- 处理活动下，豁免当且仅当营运单位、配套设施、本单位废物三条件同时成立。 -/
theorem art43_exempt_processing_iff (f : WasteFacts)
    (h : f.activity = WasteActivity.processing) :
    art43Exempt f = true ↔
      f.isNuclearOperator = true ∧ f.usesAuxiliaryFacilities = true ∧ f.ownUnitWaste = true := by
  simp [art43Exempt, h, and_assoc]

/-- 贮存活动下，豁免当且仅当营运单位、配套设施、本单位废物三条件同时成立。 -/
theorem art43_exempt_storage_iff (f : WasteFacts)
    (h : f.activity = WasteActivity.storage) :
    art43Exempt f = true ↔
      f.isNuclearOperator = true ∧ f.usesAuxiliaryFacilities = true ∧ f.ownUnitWaste = true := by
  simp [art43Exempt, h, and_assoc]

/-- 处置活动永不获第 3 款豁免（全称命题）：第 3 款动词集合不含处置，
与营运单位身份、配套设施、本单位废物三条件是否成立无关。 -/
theorem art43_disposal_not_exempt (f : WasteFacts)
    (h : f.activity = WasteActivity.disposal) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 豁免以本单位产生为必要条件：非本单位产生的放射性废物不获豁免。 -/
theorem art43_exempt_requires_own_waste (f : WasteFacts)
    (h : f.ownUnitWaste = false) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 豁免以利用配套处理、贮存设施为必要条件。 -/
theorem art43_exempt_requires_auxiliary (f : WasteFacts)
    (h : f.usesAuxiliaryFacilities = false) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 豁免以核设施营运单位身份为必要条件。 -/
theorem art43_exempt_requires_operator (f : WasteFacts)
    (h : f.isNuclearOperator = false) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 专门从事放射性废物处理、贮存、处置者，第 2 款许可要求成立。 -/
theorem art43_specialized_needs_licence (f : WasteFacts)
    (h : f.specializedOperator = true) :
    requiresWasteLicence f = true := by
  simp [requiresWasteLicence, h]

/-- 净许可义务当且仅当第 2 款要求成立且第 3 款豁免不成立。 -/
theorem art43_needs_licence_after_exemption_iff (f : WasteFacts) :
    needsLicenceAfterExemption f = true ↔
      requiresWasteLicence f = true ∧ art43Exempt f = false := by
  simp [needsLicenceAfterExemption]

/-- 具体算例（决定性判定）：
- 重叠见证：专门从事 = true、营运单位、配套设施、本单位废物齐备、活动为处理时，
  豁免成立且净义务为假（豁免覆盖一般许可要求的解释口径，见 `needsLicenceAfterExemption`）；
- 同一事实组改为处置：豁免不成立、净义务为真；
- 非本单位废物（`ownUnitWaste = false`）：豁免不成立；
- 专门处置者（`specializedOperator = true`）：第 2 款许可要求成立。 -/
theorem art43_exempt_concrete :
    art43Exempt ⟨true, true, true, true, WasteActivity.processing⟩ = true ∧
    needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.processing⟩ = false ∧
    art43Exempt ⟨true, true, true, true, WasteActivity.disposal⟩ = false ∧
    needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.disposal⟩ = true ∧
    art43Exempt ⟨true, true, true, false, WasteActivity.processing⟩ = false ∧
    requiresWasteLicence ⟨true, false, false, false, WasteActivity.disposal⟩ = true := by
  decide

/-- 处置落在豁免动词集合之外（显式见证，不主张许可与豁免谓词的外延包含关系）：
事实组 `⟨true, true, true, true, WasteActivity.disposal⟩`（专门从事、营运单位、配套设施、
本单位废物、活动为处置）落在第 2 款范围内——许可要求为真；但处置不在第 3 款动词内，
豁免为假。同组事实改为处理时豁免为真（对照项）。此仅为两款动词集合的文本比较事实，
**不**证明「豁免范围窄于许可范围」的集合包含关系（本模型中 `art43Exempt` 不以
`specializedOperator` 为要件，故存在豁免为真而第 2 款许可要求为假的事实组）；
该不对称待法学复核（interpretiveGap 候选），本模块不作缺陷主张、不入缺陷登记；
防误报：本定理只作动词集合的文本比较，不主张规则自身冲突或算术倒挂。 -/
theorem art43_disposal_outside_exemption_verbs :
    requiresWasteLicence ⟨true, true, true, true, WasteActivity.disposal⟩ = true ∧
    art43Exempt ⟨true, true, true, true, WasteActivity.disposal⟩ = false ∧
    art43Exempt ⟨true, true, true, true, WasteActivity.processing⟩ = true := by
  decide

/-- Main.lean 演示输出入口（可执行演示入口，可由 Main 接入调用；本专题 PR 不修改 Main.lean）：第四十三条第 2 款许可要求、
第 3 款豁免（含处置对照）与豁免后净义务。 -/
@[legal_auxiliary "可执行演示输出，不承载法律判断"]
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第43条放射性废物处理/贮存/处置许可与营运单位配套设施豁免"
  IO.println s!"    - 专门处理者(营运单位/配套设施/本单位废物): 第2款许可要求={requiresWasteLicence ⟨true, true, true, true, WasteActivity.processing⟩} / 第3款豁免={art43Exempt ⟨true, true, true, true, WasteActivity.processing⟩} / 豁免后净义务={needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.processing⟩}"
  IO.println s!"    - 同组事实改为处置: 第2款许可要求={requiresWasteLicence ⟨true, true, true, true, WasteActivity.disposal⟩} / 第3款豁免={art43Exempt ⟨true, true, true, true, WasteActivity.disposal⟩} / 豁免后净义务={needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.disposal⟩}"
  IO.println s!"    - 非本单位废物的处理: 第3款豁免={art43Exempt ⟨true, true, true, false, WasteActivity.processing⟩}; 非专门单位的贮存: 第2款许可要求={requiresWasteLicence ⟨false, true, true, true, WasteActivity.storage⟩} / 第3款豁免={art43Exempt ⟨false, true, true, true, WasteActivity.storage⟩}"


/-! ## 法源与解释绑定

第 43 条三款逐字原文取自仓内骨架 `CnLawNational/N/Administrative/S066/Part001.lean`（i_83–i_85）。 -/

@[legal_source] def art43p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 43, "1"⟩, "国家建立放射性废物管理许可制度。"⟩
@[legal_source] def art43p2 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 43, "2"⟩, "专门从事放射性废物处理、贮存、处置的单位，应当向国务院核安全监督管理部门申请许可。"⟩
@[legal_source] def art43p3 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 43, "3"⟩, "核设施营运单位利用与核设施配套建设的处理、贮存设施，处理、贮存本单位产生的放射性废物的，无需申请许可。"⟩

@[legal_model] def modelArt43p2 : LegalModel (WasteFacts → Bool) := LegalModel.mk
  { source := art43p2
    methods := [.literal, .systematic]
    supporting := [⟨art43p1, .relatedProvision, "第1款确立放射性废物管理许可制度"⟩]
    conclusion := "第43条第2款对「专门从事放射性废物处理、贮存、处置」的单位课予向国务院核安全监督管理部门申请许可的义务；非专门单位不因本款负许可义务。"
    scopeNote := "仅第43条第2款；与第22条核设施安全许可是不同制度，不混同；第642条等跨法规范另行复核。"
    assumptions := ["活动类别由外部事实认定落在处理/贮存/处置三者之内。"]
    externalFacts := ["单位是否专门从事废物处理、贮存、处置。"] } requiresWasteLicence

@[legal_model] def modelArt43p3 : LegalModel (WasteFacts → Bool) := LegalModel.mk
  { source := art43p3
    methods := [.literal, .systematic]
    conclusion := "第43条第3款豁免须同时具备：核设施营运单位、利用与核设施配套建设的设施、处理或贮存本单位产生的废物；活动为处置时不适用本款。"
    scopeNote := "仅第43条第3款的申请许可豁免；第44条送交处置、第48条费用等许可外义务不受影响。是否构成体系缺口待法学复核。"
    assumptions := ["「处理、贮存」按条文动词集合读，「等」不扩及处置。"]
    externalFacts := ["营运单位身份、配套设施使用、废物来源、活动类别。"] } art43Exempt

@[legal_model] def modelArt43Net : LegalModel (WasteFacts → Bool) := LegalModel.mk
  { source := art43p2
    methods := [.literal, .systematic]
    supporting := [⟨art43p3, .relatedProvision, "同条第3款的具体豁免"⟩]
    conclusion := "净许可义务为第2款要求且未获第3款豁免；豁免成立时覆盖一般许可要求（解释口径，待法学复核）。"
    scopeNote := "仅组合同条两款；重叠情形下「豁免覆盖一般要求」是标注的解释选择，不是条文原话。"
    assumptions := ["第3款为具体豁免，优先于第2款的一般要求。"]
    externalFacts := ["同第2、3款事实。"] } needsLicenceAfterExemption

/-! ### 第 43 条活动动词的枚举绑定（处理 / 贮存 / 处置） -/

@[legal_model] def wasteActivities : List WasteActivity :=
  [.processing, .storage, .disposal]

@[legal_model] def wasteActivityBinding : LegalModel (List WasteActivity) :=
  ⟨{ source := art43p2
     methods := [.literal, .systematic]
     supporting := [⟨art43p3, .relatedProvision, "第3款豁免只列处理、贮存"⟩]
     conclusion := "第43条第2款的活动动词为处理、贮存、处置；第3款豁免只及处理、贮存，处置不在其内。"
     scopeNote := "只绑定本条两款的活动动词集合；不对跨法（如生态环境法典第642条）的主体范围作等同。"
     assumptions := ["活动类别由外部事实认定。"]
     externalFacts := ["单位从事的是处理、贮存还是处置。"] }, wasteActivities⟩

@[legal_model] def wasteActivityMapping :
    LegalModel.EnumerationMapping wasteActivityBinding :=
  { entries := [("处理", [.processing]),
                ("贮存", [.storage]),
                ("处置", [.disposal])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 本条语境下的动作词义成分：只标抽象概念，不赋予主体权限。 -/
@[legal_model] def wasteActivityActionConcepts :
    LegalModel (WasteActivity → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  LegalModel.mk wasteActivityBinding.reading
    (fun
      | .processing => [.takeMeasure]
      | .storage => [.manage]
      | .disposal => [.takeMeasure])

/-! ### 第 43 条全三款官方单元映射与 NormVerify 结构化对照 -/

/-- 第 43 条全部三款规范单元标识（许可制度、专门单位申请许可义务、营运单位配套设施豁免）。 -/
@[legal_model, legal_non_action]
inductive Art43Unit where
  | permitSystem
  | specializedPermitDuty
  | operatorExemption
  deriving DecidableEq, Repr

@[legal_model] def art43p1UnitModel : LegalModel (List Art43Unit) :=
  art43p1.literalModel
    "第43条第1款确立国家放射性废物管理许可制度。"
    "仅核对第43条第1款全文与抽取记录对照。"
    [.permitSystem]

@[legal_model] def art43p1UnitMapping : EnumerationMapping art43p1UnitModel :=
  art43p1UnitModel.mapSingleExplicit "国家建立放射性废物管理许可制度。" [.permitSystem]

@[norm_projection] def art43p1UnitProjection : EnumerationProjection art43p1UnitModel :=
  art43p1UnitMapping.statement .other "国家"
    (decode := art43p1UnitMapping.decodeWrapped "国家" "。")

@[legal_model] def art43p2UnitModel : LegalModel (List Art43Unit) :=
  art43p2.literalModel
    "第43条第2款规定专门从事放射性废物处理、贮存、处置的单位应当向国务院核安全监督管理部门申请许可。"
    "仅核对第43条第2款全文与抽取记录对照。"
    [.specializedPermitDuty]

@[legal_model] def art43p2UnitMapping : EnumerationMapping art43p2UnitModel :=
  art43p2UnitModel.mapSingleExplicit "专门从事放射性废物处理、贮存、处置的单位，应当向国务院核安全监督管理部门申请许可。" [.specializedPermitDuty]

@[norm_projection] def art43p2UnitProjection : EnumerationProjection art43p2UnitModel :=
  art43p2UnitMapping.statement .duty "专门从事放射性废物处理、贮存、处置的单位"
    (decode := art43p2UnitMapping.decodeWrapped "专门从事放射性废物处理、贮存、处置的单位，应当" "。")

@[legal_model] def art43p3UnitModel : LegalModel (List Art43Unit) :=
  art43p3.literalModel
    "第43条第3款规定核设施营运单位利用配套处理、贮存设施处理、贮存本单位放射性废物的无需申请许可。"
    "仅核对第43条第3款全文与抽取记录对照。"
    [.operatorExemption]

@[legal_model] def art43p3UnitMapping : EnumerationMapping art43p3UnitModel :=
  art43p3UnitModel.mapSingleExplicit "核设施营运单位利用与核设施配套建设的处理、贮存设施，处理、贮存本单位产生的放射性废物的，无需申请许可。" [.operatorExemption]

@[norm_projection] def art43p3UnitProjection : EnumerationProjection art43p3UnitModel :=
  art43p3UnitMapping.statement .exemption "核设施营运单位"
    (decode := art43p3UnitMapping.decodeWrapped "核设施营运单位" "。")
    (prerequisites := ["利用与核设施配套建设的处理、贮存设施", "处理、贮存本单位产生的放射性废物"])

end CnLaw.Semantics.NuclearSafetyWasteExemption
