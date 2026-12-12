import Init

/-!
# CnLaw.Semantics.BankruptcyCrossBorder — 《企业破产法》第 5 条涉外破产域外效力与承认执行要件语义建模

版本与口径：本模块依据《中华人民共和国企业破产法》（2006 年 8 月 27 日第十届全国人民代表大会常务委员会
第二十三次会议通过，2007 年 6 月 1 日起施行）总则第五条（语料 `corpus/enterprise_bankruptcy_law.md`
第 19–21 行），对我国破产程序的域外效力、外国法院破产判决与裁定承认和执行的条约或互惠前提、
四项否决事由以及境内财产执行守恒进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 5 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；债务人境外财产数额与外国破产裁判涉及的
境内财产数额均以 `Option Nat` 承载（`none` 表示尚未查明或尚未核定，不静默归零）。

1. **我国破产程序的域外效力与破产财产总额守恒**（第 5 条第 1 款）：“依照本法开始的破产程序，对债务人在中华人民共和国领域外的财产发生效力。”
   经证明依本法开始破产程序当且仅当对债务人境外财产发生效力（`art5_para1_extraterritorial_iff`）；
   未依本法开始或境外财产尚未查明（`none`）时，总有效破产财产保持 `none`（`art5_para1_uncommenced_no_estate`、
   `art5_para1_unknown_foreign_preserves_none`）；依本法开始且查明境外财产时，总有效破产财产恒等于境内财产与境外财产之和
   （`art5_para1_total_estate_conserved`）。

2. **外国破产判决与裁定的承认执行前提及四项否决事由**（第 5 条第 2 款）：“对外国法院作出的发生法律效力的破产案件的判决、裁定，涉及债务人在中华人民共和国领域内的财产，申请或者请求人民法院承认和执行的，人民法院依照中华人民共和国缔结或者参加的国际条约，或者按照互惠原则进行审查，认为不违反中华人民共和国法律的基本原则，不损害国家主权、安全和社会公共利益，不损害中华人民共和国领域内债权人的合法权益的，裁定承认和执行。”
   经证明四项否决事由（违反基本原则、损害国家主权与安全、损害社会公共利益、损害境内债权人合法权益）
   的触发项数与未触发项数之和恒等于 4，且无否决事由当且仅当触发项数为 0（`art5_para2_veto_partition_conserved`、
   `art5_para2_no_veto_iff_count_zero`）；缺少任一程序前提、无国际条约亦无互惠原则或触发任一否决事由的，
   均不裁定承认和执行（`art5_para2_procedural_missing_unrecognized`、`art5_para2_no_treaty_no_reciprocity_refused`、
   `art5_para2_each_veto_refuses`、`art5_para2_recognized_iff`）。

3. **境内财产执行与留存守恒**（第 5 条第 2 款）：涉及的境内财产尚未核定（`none`）时，可执行数额保持 `none`
   （`art5_para2_unknown_domestic_property_preserves_none`）；境内财产核定为具体数额时，纳入外国破产执行的财产数额
   与境内留存财产数额之和恒等于核定的境内财产总额（`art5_para2_domestic_property_conserved`）。

4. **具体算例**（第 5 条）：其一，债务人境内财产 5,000,000 元（500,000,000 分）、境外财产 2,000,000 元（200,000,000 分），
   依本法开始破产程序时总有效破产财产为 700,000,000 分，未依本法开始或境外财产未查明（`none`）时均为 `none`
   （`art5_para1_concrete`）；其二，外国生效破产裁定涉及境内财产 3,000,000 元（300,000,000 分），
   依国际条约或互惠原则审查且无四项否决事由时裁定承认和执行并纳入执行 300,000,000 分、留存 0 分；
   无条约无互惠、任一否决事由触发或未发生法律效力时均不予承认和执行，境内留存仍为 300,000,000 分
   （`art5_para2_concrete`）。

建模边界：本模块不建模外国破产程序的事实审查细则、互惠关系认定的司法政策演变及具体司法协助文书送达程序，
亦不建模平行破产程序协调与跨境管理人履职衔接——上述事实与程序事项由受理人民法院依法审查认定。
本模块与既有 `Bankruptcy/Basic.lean`、`Procedure.lean`、`ReorganizationPlan.lean`、`Compromise.lean`、
`Contracts.lean`、`Setoff.lean`、`Meeting.lean` 等国内破产规则模块条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.BankruptcyCrossBorder

/-! ## 一、我国破产程序的域外效力（第 5 条第 1 款） -/

/-- 第 5 条第 1 款：我国破产程序涉外财产状态——是否依照本法开始破产程序、
债务人在中华人民共和国领域内的财产数额（单位：分）以及在中华人民共和国领域外的已查明财产数额（单位：分，`none` 表示尚未查明）。 -/
structure DomesticBankruptcyEstate where
  commencedUnderLaw : Bool
  domesticPropertyFen : Nat
  foreignPropertyFen : Option Nat
  deriving Repr, DecidableEq

/-- 《企业破产法》第 5 条第 1 款：“依照本法开始的破产程序，对债务人在中华人民共和国领域外的财产发生效力。”
判定破产程序是否对债务人境外财产发生效力。 -/
def extraterritorialEffectApplies (e : DomesticBankruptcyEstate) : Bool :=
  e.commencedUnderLaw

/-- 第 5 条第 1 款：计算破产程序效力所及的总财产数额（单位：分）。
未依本法开始或境外财产尚未查明时返回 `none`，不静默归零。 -/
def totalEffectiveEstateFen (e : DomesticBankruptcyEstate) : Option Nat :=
  if !e.commencedUnderLaw then
    none
  else
    e.foreignPropertyFen.map (fun f => e.domesticPropertyFen + f)

/-- 第 5 条第 1 款：对债务人境外财产发生效力，当且仅当破产程序依照本法开始。 -/
theorem art5_para1_extraterritorial_iff (e : DomesticBankruptcyEstate) :
    extraterritorialEffectApplies e = true ↔ e.commencedUnderLaw = true := by
  rfl

/-- 第 5 条第 1 款：未依照本法开始破产程序时，总有效破产财产返回 `none`。 -/
theorem art5_para1_uncommenced_no_estate (e : DomesticBankruptcyEstate)
    (h : e.commencedUnderLaw = false) :
    totalEffectiveEstateFen e = none := by
  simp [totalEffectiveEstateFen, h]

/-- 第 5 条第 1 款：境外财产尚未查明（`none`）时，总有效破产财产保持 `none`。 -/
theorem art5_para1_unknown_foreign_preserves_none (e : DomesticBankruptcyEstate)
    (h : e.foreignPropertyFen = none) :
    totalEffectiveEstateFen e = none := by
  cases hc : e.commencedUnderLaw <;> simp [totalEffectiveEstateFen, hc, h]

/-- 第 5 条第 1 款守恒定理：依本法开始破产程序且查明境外财产时，总有效破产财产等于境内财产与境外财产之和。 -/
theorem art5_para1_total_estate_conserved (e : DomesticBankruptcyEstate) (f : Nat)
    (hc : e.commencedUnderLaw = true) (hf : e.foreignPropertyFen = some f) :
    totalEffectiveEstateFen e = some (e.domesticPropertyFen + f) := by
  simp [totalEffectiveEstateFen, hc, hf]

/-! ## 二、外国法院破产判决、裁定的承认和执行（第 5 条第 2 款） -/

/-- 第 5 条第 2 款：“人民法院依照中华人民共和国缔结或者参加的国际条约，或者按照互惠原则进行审查”
人民法院审查外国破产裁判的法定依据。 -/
inductive ReviewBasis where
  | internationalTreaty
  | reciprocity
  | neither
  deriving Repr, DecidableEq

/-- 第 5 条第 2 款：四项法定否决事由状态——是否违反中华人民共和国法律的基本原则、
是否损害国家主权和安全、是否损害社会公共利益、是否损害中华人民共和国领域内债权人的合法权益。 -/
structure VetoAssessment where
  violatesBasicPrinciples : Bool
  harmsSovereigntySecurity : Bool
  harmsPublicInterest : Bool
  harmsDomesticCreditors : Bool
  deriving Repr, DecidableEq

/-- 第 5 条第 2 款：申请或者请求人民法院承认和执行外国破产判决、裁定的案件输入。 -/
structure ForeignRulingCase where
  rulingLegallyEffective : Bool
  involvesDomesticProperty : Bool
  applicationOrRequestFiled : Bool
  reviewBasis : ReviewBasis
  veto : VetoAssessment
  involvedDomesticPropertyFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 5 条第 2 款：外国破产判决、裁定承认和执行审查结论。 -/
inductive RecognitionOutcome where
  | unrecognizedProceduralMissing
  | refusedNoTreatyOrReciprocity
  | refusedByVetoGround
  | recognizedAndEnforced
  deriving Repr, DecidableEq

/-- 两态转计数辅助函数。 -/
def flagCount (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 5 条第 2 款：统计四项否决事由中已触发的项数。 -/
def triggeredVetoCount (v : VetoAssessment) : Nat :=
  flagCount v.violatesBasicPrinciples +
  flagCount v.harmsSovereigntySecurity +
  flagCount v.harmsPublicInterest +
  flagCount v.harmsDomesticCreditors

/-- 第 5 条第 2 款：统计四项否决事由中未触发的项数。 -/
def clearVetoCount (v : VetoAssessment) : Nat :=
  flagCount (!v.violatesBasicPrinciples) +
  flagCount (!v.harmsSovereigntySecurity) +
  flagCount (!v.harmsPublicInterest) +
  flagCount (!v.harmsDomesticCreditors)

/-- 第 5 条第 2 款：判定是否存在国际条约或者互惠原则审查依据。 -/
def hasTreatyOrReciprocity (b : ReviewBasis) : Bool :=
  match b with
  | .internationalTreaty => true
  | .reciprocity => true
  | .neither => false

/-- 第 5 条第 2 款：判定是否同时满足四项否决事由均未触发的要求。 -/
def noVetoGrounds (v : VetoAssessment) : Bool :=
  !v.violatesBasicPrinciples &&
  !v.harmsSovereigntySecurity &&
  !v.harmsPublicInterest &&
  !v.harmsDomesticCreditors

/-- 第 5 条第 2 款：判定程序前提（外国法院生效破产判决裁定、涉及境内财产、已提出申请或者请求）是否齐备。 -/
def proceduralPrerequisitesMet (c : ForeignRulingCase) : Bool :=
  c.rulingLegallyEffective && c.involvesDomesticProperty && c.applicationOrRequestFiled

/-- 《企业破产法》第 5 条第 2 款：“对外国法院作出的发生法律效力的破产案件的判决、裁定，涉及债务人在中华人民共和国领域内的财产，申请或者请求人民法院承认和执行的，人民法院依照中华人民共和国缔结或者参加的国际条约，或者按照互惠原则进行审查，认为不违反中华人民共和国法律的基本原则，不损害国家主权、安全和社会公共利益，不损害中华人民共和国领域内债权人的合法权益的，裁定承认和执行。”
审查并输出承认和执行结论。 -/
def evalForeignRuling (c : ForeignRulingCase) : RecognitionOutcome :=
  if !proceduralPrerequisitesMet c then
    .unrecognizedProceduralMissing
  else if !hasTreatyOrReciprocity c.reviewBasis then
    .refusedNoTreatyOrReciprocity
  else if !noVetoGrounds c.veto then
    .refusedByVetoGround
  else
    .recognizedAndEnforced

/-- 第 5 条第 2 款：纳入外国破产程序承认和执行的境内财产数额（单位：分）。
境内财产数额尚未核定（`none`）时保持 `none`；未裁定承认和执行时为 `some 0`（不纳入外国执行）。 -/
def enforcedDomesticPropertyFen (c : ForeignRulingCase) : Option Nat :=
  match c.involvedDomesticPropertyFen with
  | none => none
  | some p =>
      match evalForeignRuling c with
      | .recognizedAndEnforced => some p
      | _ => some 0

/-- 第 5 条第 2 款：不纳入外国破产程序、留存于境内的财产数额（单位：分）。 -/
def retainedDomesticPropertyFen (c : ForeignRulingCase) : Option Nat :=
  match c.involvedDomesticPropertyFen with
  | none => none
  | some p =>
      match evalForeignRuling c with
      | .recognizedAndEnforced => some 0
      | _ => some p

/-- 第 5 条第 2 款守恒定理：四项否决事由中已触发项数与未触发项数之和恒等于 4。 -/
theorem art5_para2_veto_partition_conserved (v : VetoAssessment) :
    triggeredVetoCount v + clearVetoCount v = 4 := by
  cases v with
  | mk b1 b2 b3 b4 =>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- 第 5 条第 2 款：四项否决事由均未触发，当且仅当已触发项数为 0。 -/
theorem art5_para2_no_veto_iff_count_zero (v : VetoAssessment) :
    noVetoGrounds v = true ↔ triggeredVetoCount v = 0 := by
  cases v with
  | mk b1 b2 b3 b4 =>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [noVetoGrounds, triggeredVetoCount, flagCount]

/-- 第 5 条第 2 款：程序前提不齐备（非生效裁判、未涉及境内财产或未提出申请请求）时，不予进入承认和执行。 -/
theorem art5_para2_procedural_missing_unrecognized (c : ForeignRulingCase)
    (h : proceduralPrerequisitesMet c = false) :
    evalForeignRuling c = .unrecognizedProceduralMissing := by
  simp [evalForeignRuling, h]

/-- 第 5 条第 2 款：既无国际条约又无互惠原则时，裁定不予承认和执行。 -/
theorem art5_para2_no_treaty_no_reciprocity_refused (c : ForeignRulingCase)
    (hp : proceduralPrerequisitesMet c = true)
    (hb : c.reviewBasis = .neither) :
    evalForeignRuling c = .refusedNoTreatyOrReciprocity := by
  simp [evalForeignRuling, hp, hb, hasTreatyOrReciprocity]

/-- 第 5 条第 2 款：存在我国缔结或参加的国际条约即满足审查依据前提。 -/
theorem art5_para2_treaty_satisfies_basis :
    hasTreatyOrReciprocity .internationalTreaty = true := by
  rfl

/-- 第 5 条第 2 款：存在互惠原则即满足审查依据前提。 -/
theorem art5_para2_reciprocity_satisfies_basis :
    hasTreatyOrReciprocity .reciprocity = true := by
  rfl

/-- 第 5 条第 2 款：四项否决事由中任一项触发，均单独导致不予承认和执行。 -/
theorem art5_para2_each_veto_refuses (c : ForeignRulingCase)
    (hp : proceduralPrerequisitesMet c = true)
    (hb : hasTreatyOrReciprocity c.reviewBasis = true)
    (hv : c.veto.violatesBasicPrinciples = true ∨
          c.veto.harmsSovereigntySecurity = true ∨
          c.veto.harmsPublicInterest = true ∨
          c.veto.harmsDomesticCreditors = true) :
    evalForeignRuling c = .refusedByVetoGround := by
  rcases hv with h1 | h2 | h3 | h4
  · simp [evalForeignRuling, hp, hb, noVetoGrounds, h1]
  · simp [evalForeignRuling, hp, hb, noVetoGrounds, h2]
  · simp [evalForeignRuling, hp, hb, noVetoGrounds, h3]
  · simp [evalForeignRuling, hp, hb, noVetoGrounds, h4]

/-- 第 5 条第 2 款充要定理：裁定承认和执行，当且仅当程序前提齐备、存在国际条约或互惠原则且四项否决事由均未触发。 -/
theorem art5_para2_recognized_iff (c : ForeignRulingCase) :
    evalForeignRuling c = .recognizedAndEnforced ↔
      proceduralPrerequisitesMet c = true ∧
      hasTreatyOrReciprocity c.reviewBasis = true ∧
      noVetoGrounds c.veto = true := by
  unfold evalForeignRuling
  cases hp : proceduralPrerequisitesMet c <;>
  cases hb : hasTreatyOrReciprocity c.reviewBasis <;>
  cases hv : noVetoGrounds c.veto <;> simp

/-- 第 5 条第 2 款：境内财产数额尚未核定（`none`）时，纳入执行数额与境内留存数额均保持 `none`。 -/
theorem art5_para2_unknown_domestic_property_preserves_none (c : ForeignRulingCase)
    (h : c.involvedDomesticPropertyFen = none) :
    enforcedDomesticPropertyFen c = none ∧ retainedDomesticPropertyFen c = none := by
  simp [enforcedDomesticPropertyFen, retainedDomesticPropertyFen, h]

/-- 第 5 条第 2 款守恒定理：涉及的境内财产核定为 `some p` 时，纳入外国破产执行的数额与境内留存数额之和恒等于 `p`。 -/
theorem art5_para2_domestic_property_conserved (c : ForeignRulingCase) (p : Nat)
    (h : c.involvedDomesticPropertyFen = some p) :
    ∃ e r, enforcedDomesticPropertyFen c = some e ∧
           retainedDomesticPropertyFen c = some r ∧
           e + r = p := by
  cases ho : evalForeignRuling c
  · exact ⟨0, p, by simp [enforcedDomesticPropertyFen, h, ho],
      by simp [retainedDomesticPropertyFen, h, ho], by omega⟩
  · exact ⟨0, p, by simp [enforcedDomesticPropertyFen, h, ho],
      by simp [retainedDomesticPropertyFen, h, ho], by omega⟩
  · exact ⟨0, p, by simp [enforcedDomesticPropertyFen, h, ho],
      by simp [retainedDomesticPropertyFen, h, ho], by omega⟩
  · exact ⟨p, 0, by simp [enforcedDomesticPropertyFen, h, ho],
      by simp [retainedDomesticPropertyFen, h, ho], by omega⟩

/-! ## 三、具体算例（第 5 条） -/

/-- 第 5 条第 1 款具体算例：境内财产 5,000,000 元（500,000,000 分）、境外财产 2,000,000 元（200,000,000 分），
依本法开始破产程序时总有效破产财产为 700,000,000 分；未依本法开始或境外财产未查明（`none`）时均返回 `none`。 -/
theorem art5_para1_concrete :
    let commenced : DomesticBankruptcyEstate :=
      { commencedUnderLaw := true
      , domesticPropertyFen := 500000000
      , foreignPropertyFen := some 200000000
      }
    let uncommenced : DomesticBankruptcyEstate := { commenced with commencedUnderLaw := false }
    let unknownForeign : DomesticBankruptcyEstate := { commenced with foreignPropertyFen := none }
    extraterritorialEffectApplies commenced = true ∧
    totalEffectiveEstateFen commenced = some 700000000 ∧
    extraterritorialEffectApplies uncommenced = false ∧
    totalEffectiveEstateFen uncommenced = none ∧
    totalEffectiveEstateFen unknownForeign = none := by
  decide

/-- 第 5 条第 2 款具体算例：外国生效破产裁定涉及境内财产 3,000,000 元（300,000,000 分），
核验条约与互惠两条承认路径、无条约无互惠拒绝、四项否决事由逐一触发拒绝、未生效裁判不予受理及境内财产 `none` 保留。 -/
theorem art5_para2_concrete :
    let cleanVeto : VetoAssessment :=
      { violatesBasicPrinciples := false
      , harmsSovereigntySecurity := false
      , harmsPublicInterest := false
      , harmsDomesticCreditors := false
      }
    let treatyCase : ForeignRulingCase :=
      { rulingLegallyEffective := true
      , involvesDomesticProperty := true
      , applicationOrRequestFiled := true
      , reviewBasis := .internationalTreaty
      , veto := cleanVeto
      , involvedDomesticPropertyFen := some 300000000
      }
    let reciprocityCase : ForeignRulingCase := { treatyCase with reviewBasis := .reciprocity }
    let noBasisCase : ForeignRulingCase := { treatyCase with reviewBasis := .neither }
    let vetoCreditorCase : ForeignRulingCase :=
      { treatyCase with veto := { cleanVeto with harmsDomesticCreditors := true } }
    let vetoPrincipleCase : ForeignRulingCase :=
      { treatyCase with veto := { cleanVeto with violatesBasicPrinciples := true } }
    let notEffectiveCase : ForeignRulingCase := { treatyCase with rulingLegallyEffective := false }
    let unknownPropCase : ForeignRulingCase := { treatyCase with involvedDomesticPropertyFen := none }
    evalForeignRuling treatyCase = .recognizedAndEnforced ∧
    enforcedDomesticPropertyFen treatyCase = some 300000000 ∧
    retainedDomesticPropertyFen treatyCase = some 0 ∧
    evalForeignRuling reciprocityCase = .recognizedAndEnforced ∧
    evalForeignRuling noBasisCase = .refusedNoTreatyOrReciprocity ∧
    retainedDomesticPropertyFen noBasisCase = some 300000000 ∧
    evalForeignRuling vetoCreditorCase = .refusedByVetoGround ∧
    evalForeignRuling vetoPrincipleCase = .refusedByVetoGround ∧
    evalForeignRuling notEffectiveCase = .unrecognizedProceduralMissing ∧
    enforcedDomesticPropertyFen unknownPropCase = none := by
  decide

/-- Main.lean 演示输出入口：展示第 5 条我国破产程序域外效力与外国破产裁判承认执行核验算例。 -/
def demoOutput : IO Unit := do
  let estate : DomesticBankruptcyEstate :=
    { commencedUnderLaw := true
    , domesticPropertyFen := 500000000
    , foreignPropertyFen := some 200000000
    }
  let cleanVeto : VetoAssessment :=
    { violatesBasicPrinciples := false
    , harmsSovereigntySecurity := false
    , harmsPublicInterest := false
    , harmsDomesticCreditors := false
    }
  let treatyCase : ForeignRulingCase :=
    { rulingLegallyEffective := true
    , involvesDomesticProperty := true
    , applicationOrRequestFiled := true
    , reviewBasis := .internationalTreaty
    , veto := cleanVeto
    , involvedDomesticPropertyFen := some 300000000
    }
  let vetoCase : ForeignRulingCase :=
    { treatyCase with veto := { cleanVeto with harmsDomesticCreditors := true } }
  IO.println ""
  IO.println "《企业破产法》第5条涉外破产域外效力与承认执行要件"
  IO.println s!"    - 我国破产程序域外效力(境内500万元/境外200万元): 域外效力={repr (extraterritorialEffectApplies estate)} 合计(分)={repr (totalEffectiveEstateFen estate)}"
  IO.println s!"    - 外国破产裁判(国际条约/无否决事由): 结论={repr (evalForeignRuling treatyCase)} 执行(分)={repr (enforcedDomesticPropertyFen treatyCase)}"
  IO.println s!"    - 外国破产裁判(损害境内债权人权益): 结论={repr (evalForeignRuling vetoCase)} 境内留存(分)={repr (retainedDomesticPropertyFen vetoCase)}"

end CnLaw.Semantics.BankruptcyCrossBorder
