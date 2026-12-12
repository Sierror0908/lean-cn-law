import Init

/-!
# CnLaw.Semantics.EstateAdministrator — 《民法典》第 1145–1149 条遗产管理人顺位、职责、过错责任与报酬语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）继承编
第四章第一千一百四十五条至第一千一百四十九条（语料 `corpus/civil_code_succession.md` 第 137–157 行），
对遗产管理人的四级法定顺位、争议时法院指定申请权、六项法定职责清单、故意或重大过失民事责任标准
以及依法或依约定获得报酬的遗产守恒关系进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字
第 1145 条至第 1149 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；依法或依约定确定的报酬数额以 `Option Nat`
承载（`none` 表示尚未依法或依约定确定报酬，不静默归零）。

1. **遗产管理人四级法定顺位与法院指定申请权**（第 1145 条、第 1146 条）：“继承开始后，遗嘱执行人为遗产管理人；
   没有遗嘱执行人的，继承人应当及时推选遗产管理人；继承人未推选的，由继承人共同担任遗产管理人；
   没有继承人或者继承人均放弃继承的，由被继承人生前住所地的民政部门或者村民委员会担任遗产管理人。”
   “对遗产管理人的确定有争议的，利害关系人可以向人民法院申请指定遗产管理人。”
   经证明有遗嘱执行人时优先由其担任，无遗嘱执行人且存在未放弃继承的继承人时先由继承人推选、未推选的由继承人共同担任，
   无继承人或继承人均放弃继承时由民政部门或者村民委员会担任（`art1145_executor_first`、`art1145_heirs_elected_second`、
   `art1145_joint_heirs_third`、`art1145_public_agency_fourth`、`art1145_roles_exhaustive`）；
   对确定有争议当且仅当利害关系人可申请法院指定（`art1146_dispute_enables_court_application`）。

2. **遗产管理人六项法定职责清单**（第 1147 条）：“遗产管理人应当履行下列职责：”（一）“清理遗产并制作遗产清单”；
   （二）“向继承人报告遗产情况”；（三）“采取必要措施防止遗产毁损、灭失”；（四）“处理被继承人的债权债务”；
   （五）“按照遗嘱或者依照法律规定分割遗产”；（六）“实施与管理遗产有关的其他必要行为”。
   经证明六项法定职责编号覆盖 1 至 6 且彼此互斥（`art1147_six_duties_conserved`、`art1147_duty_item_injective`）。

3. **故意或重大过失责任标准**（第 1148 条）：“遗产管理人应当依法履行职责，因故意或者重大过失造成继承人、受遗赠人、债权人损害的，应当承担民事责任。”
   经证明仅当存在故意或者重大过失且造成受保护主体损害时，遗产管理人方承担民事责任；一般过失或未造成损害的，
   均不构成本条赔偿责任（`art1148_intent_with_harm_liable`、`art1148_gross_negligence_with_harm_liable`、
   `art1148_ordinary_negligence_not_liable`、`art1148_no_harm_not_liable`、`art1148_liability_iff`）。

4. **报酬 `Option Nat` 与遗产总额守恒**（第 1149 条）：“遗产管理人可以依照法律规定或者按照约定获得报酬。”
   尚未确定报酬（`none`）时保持 `none` 而不静默归零（`art1149_unspecified_fee_preserved_none`）；
   报酬不超过遗产总额时原样保留（`art1149_fee_within_estate_preserved`），且实际支付报酬与支付后剩余遗产之和
   恒等于遗产总额（`art1149_remuneration_fen_conserved`）。

5. **具体算例**（第 1145–1149 条）：逐一核验四级顺位与争议申请法院指定，以及以 1,000,000 元（100,000,000 分）
   遗产为例，核验故意/重大过失致损担责、一般过失免责、约定报酬 20,000 元（2,000,000 分）后剩余 98,000,000 分
   与未约定报酬（`none`）保持 `none` 的全部情形（`art1145_art1146_cascade_concrete`、
   `art1148_art1149_liability_and_fee_concrete`）。

建模边界：本模块不建模民政部门与村民委员会之间的城乡管辖分工、人民法院指定遗产管理人的具体裁量标准、
故意与重大过失的个案事实认定及损害赔偿数额计算，亦不建模遗产管理人报酬的合理费率裁量——上述裁量事实由审理者认定。
本模块与既有 `Succession/Basic.lean`（第 1125–1128 条法定继承顺位与份额核算）、`EstateDebts.lean`、
`LegacyAcceptance.lean`、`WillFormalityRequirements.lean` 以及同批 `EstatePartitionFirst`、`ReservedShareHeirs`、
`TestamentaryBequestDiscretion` 条文不重叠、分工互补；与既有 `PerformanceDeposit.lean` 亦无重叠
（该模块仅在提存通知对象中提及遗产管理人这一主体称谓，不涉及第 1145–1149 条遗产管理人制度）。
-/

namespace CnLaw.Semantics.EstateAdministrator

/-! ## 一、遗产管理人四级法定顺位与争议法院指定（第 1145 条、第 1146 条） -/

/-- 第 1145 条：遗产管理人的四级法定顺位主体。 -/
inductive AdministratorRole where
  | willExecutor
  | electedByHeirs
  | jointHeirs
  | civilAffairsOrVillageCommittee
  deriving Repr, DecidableEq

/-- 第 1145 条：四级法定顺位对应的顺位序号（1 至 4）。 -/
def rolePriorityRank (r : AdministratorRole) : Nat :=
  match r with
  | .willExecutor => 1
  | .electedByHeirs => 2
  | .jointHeirs => 3
  | .civilAffairsOrVillageCommittee => 4

/-- 第 1145–1146 条：遗产管理人确定输入——是否有遗嘱执行人、是否存在未放弃继承的继承人、
继承人是否已推选遗产管理人，以及对遗产管理人的确定是否存在争议。 -/
structure AdministratorSelectionInput where
  hasWillExecutor : Bool
  hasAcceptingHeirs : Bool
  heirsElectedAdministrator : Bool
  hasSelectionDispute : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 1145 条：“继承开始后，遗嘱执行人为遗产管理人；没有遗嘱执行人的，继承人应当及时推选遗产管理人；
继承人未推选的，由继承人共同担任遗产管理人；没有继承人或者继承人均放弃继承的，由被继承人生前住所地的民政部门或者村民委员会担任遗产管理人。” -/
def determineStatutoryAdministrator (i : AdministratorSelectionInput) : AdministratorRole :=
  if i.hasWillExecutor then
    .willExecutor
  else if !i.hasAcceptingHeirs then
    .civilAffairsOrVillageCommittee
  else if i.heirsElectedAdministrator then
    .electedByHeirs
  else
    .jointHeirs

/-- 《民法典》第 1146 条：“对遗产管理人的确定有争议的，利害关系人可以向人民法院申请指定遗产管理人。” -/
def canApplyCourtDesignation (i : AdministratorSelectionInput) : Bool :=
  i.hasSelectionDispute

/-- 第 1145 条第一顺位：存在遗嘱执行人时，由遗嘱执行人担任遗产管理人。 -/
theorem art1145_executor_first (i : AdministratorSelectionInput)
    (hExec : i.hasWillExecutor = true) :
    determineStatutoryAdministrator i = .willExecutor := by
  simp [determineStatutoryAdministrator, hExec]

/-- 第 1145 条第二顺位：没有遗嘱执行人、存在未放弃继承的继承人且继承人已推选的，由推选人担任遗产管理人。 -/
theorem art1145_heirs_elected_second (i : AdministratorSelectionInput)
    (hNoExec : i.hasWillExecutor = false) (hHeirs : i.hasAcceptingHeirs = true)
    (hElected : i.heirsElectedAdministrator = true) :
    determineStatutoryAdministrator i = .electedByHeirs := by
  simp [determineStatutoryAdministrator, hNoExec, hHeirs, hElected]

/-- 第 1145 条第三顺位：没有遗嘱执行人、存在未放弃继承的继承人但继承人未推选的，由继承人共同担任遗产管理人。 -/
theorem art1145_joint_heirs_third (i : AdministratorSelectionInput)
    (hNoExec : i.hasWillExecutor = false) (hHeirs : i.hasAcceptingHeirs = true)
    (hNotElected : i.heirsElectedAdministrator = false) :
    determineStatutoryAdministrator i = .jointHeirs := by
  simp [determineStatutoryAdministrator, hNoExec, hHeirs, hNotElected]

/-- 第 1145 条第四顺位：没有遗嘱执行人，且没有继承人或者继承人均放弃继承的，
由被继承人生前住所地的民政部门或者村民委员会担任遗产管理人。 -/
theorem art1145_public_agency_fourth (i : AdministratorSelectionInput)
    (hNoExec : i.hasWillExecutor = false) (hNoHeirs : i.hasAcceptingHeirs = false) :
    determineStatutoryAdministrator i = .civilAffairsOrVillageCommittee := by
  simp [determineStatutoryAdministrator, hNoExec, hNoHeirs]

/-- 第 1145 条四级顺位穷尽性：任意情形下均唯一落入四级顺位之一。 -/
theorem art1145_roles_exhaustive (i : AdministratorSelectionInput) :
    (determineStatutoryAdministrator i = .willExecutor ∧ i.hasWillExecutor = true) ∨
    (determineStatutoryAdministrator i = .electedByHeirs ∧
      i.hasWillExecutor = false ∧ i.hasAcceptingHeirs = true ∧ i.heirsElectedAdministrator = true) ∨
    (determineStatutoryAdministrator i = .jointHeirs ∧
      i.hasWillExecutor = false ∧ i.hasAcceptingHeirs = true ∧ i.heirsElectedAdministrator = false) ∨
    (determineStatutoryAdministrator i = .civilAffairsOrVillageCommittee ∧
      i.hasWillExecutor = false ∧ i.hasAcceptingHeirs = false) := by
  obtain ⟨exec, heirs, elec, disp⟩ := i
  cases exec <;> cases heirs <;> cases elec <;> simp [determineStatutoryAdministrator]

/-- 第 1146 条全称充要条件：利害关系人可以向人民法院申请指定遗产管理人，当且仅当对遗产管理人的确定有争议。 -/
theorem art1146_dispute_enables_court_application (i : AdministratorSelectionInput) :
    canApplyCourtDesignation i = true ↔ i.hasSelectionDispute = true := by
  rfl

/-! ## 二、遗产管理人六项法定职责清单（第 1147 条） -/

/-- 第 1147 条：“遗产管理人应当履行下列职责：”
（一）“清理遗产并制作遗产清单”；（二）“向继承人报告遗产情况”；
（三）“采取必要措施防止遗产毁损、灭失”；（四）“处理被继承人的债权债务”；
（五）“按照遗嘱或者依照法律规定分割遗产”；（六）“实施与管理遗产有关的其他必要行为”。 -/
inductive AdministratorDuty where
  | inventoryAndList
  | reportToHeirs
  | preserveEstate
  | handleClaimsAndDebts
  | distributeEstate
  | otherNecessaryActs
  deriving Repr, DecidableEq

/-- 第 1147 条：六项法定职责对应的法定项号（1 至 6）。 -/
def dutyItemNumber (d : AdministratorDuty) : Nat :=
  match d with
  | .inventoryAndList => 1
  | .reportToHeirs => 2
  | .preserveEstate => 3
  | .handleClaimsAndDebts => 4
  | .distributeEstate => 5
  | .otherNecessaryActs => 6

/-- 第 1147 条：六项法定职责的完整列表。 -/
def allAdministratorDuties : List AdministratorDuty :=
  [ .inventoryAndList
  , .reportToHeirs
  , .preserveEstate
  , .handleClaimsAndDebts
  , .distributeEstate
  , .otherNecessaryActs
  ]

/-- 第 1147 条：六项法定职责编号覆盖 1 至 6 且总数为 6。 -/
theorem art1147_six_duties_conserved :
    allAdministratorDuties.length = 6 ∧
    allAdministratorDuties.map dutyItemNumber = [1, 2, 3, 4, 5, 6] := by
  decide

/-- 第 1147 条：六项法定职责彼此互斥，不同职责对应不同法定项号。 -/
theorem art1147_duty_item_injective (d1 d2 : AdministratorDuty)
    (h : dutyItemNumber d1 = dutyItemNumber d2) : d1 = d2 := by
  cases d1 <;> cases d2 <;> simp [dutyItemNumber] at h ⊢

/-! ## 三、故意或重大过失民事责任标准（第 1148 条） -/

/-- 第 1148 条：遗产管理人履行职责时的主观过错程度。 -/
inductive FaultDegree where
  | noFault
  | ordinaryNegligence
  | grossNegligence
  | intent
  deriving Repr, DecidableEq

/-- 第 1148 条：判断主观过错是否达到故意或者重大过失的法定标准。 -/
def isQualifyingFault (f : FaultDegree) : Bool :=
  match f with
  | .intent => true
  | .grossNegligence => true
  | .ordinaryNegligence => false
  | .noFault => false

/-- 第 1148 条：遗产管理人民事责任案件输入——过错程度与是否造成继承人、受遗赠人、债权人损害。 -/
structure AdministratorLiabilityCase where
  fault : FaultDegree
  causedHarmToProtectedParty : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第 1148 条：“遗产管理人应当依法履行职责，因故意或者重大过失造成继承人、受遗赠人、债权人损害的，应当承担民事责任。” -/
def isAdministratorLiable (c : AdministratorLiabilityCase) : Bool :=
  isQualifyingFault c.fault && c.causedHarmToProtectedParty

/-- 第 1148 条：因故意造成继承人、受遗赠人或债权人损害的，应当承担民事责任。 -/
theorem art1148_intent_with_harm_liable :
    isAdministratorLiable { fault := .intent, causedHarmToProtectedParty := true } = true := by
  rfl

/-- 第 1148 条：因重大过失造成继承人、受遗赠人或债权人损害的，应当承担民事责任。 -/
theorem art1148_gross_negligence_with_harm_liable :
    isAdministratorLiable { fault := .grossNegligence, causedHarmToProtectedParty := true } = true := by
  rfl

/-- 第 1148 条：仅为一般过失的，不构成本条规定的民事责任。 -/
theorem art1148_ordinary_negligence_not_liable (harm : Bool) :
    isAdministratorLiable { fault := .ordinaryNegligence, causedHarmToProtectedParty := harm } = false := by
  simp [isAdministratorLiable, isQualifyingFault]

/-- 第 1148 条：未造成继承人、受遗赠人或债权人损害的，不承担本条民事责任。 -/
theorem art1148_no_harm_not_liable (f : FaultDegree) :
    isAdministratorLiable { fault := f, causedHarmToProtectedParty := false } = false := by
  simp [isAdministratorLiable]

/-- 第 1148 条全称充要条件：遗产管理人承担本条民事责任，当且仅当存在故意或者重大过失且造成受保护主体损害。 -/
theorem art1148_liability_iff (c : AdministratorLiabilityCase) :
    isAdministratorLiable c = true ↔
      (c.fault = .intent ∨ c.fault = .grossNegligence) ∧ c.causedHarmToProtectedParty = true := by
  obtain ⟨f, h⟩ := c
  cases f <;> cases h <;> simp [isAdministratorLiable, isQualifyingFault]

/-! ## 四、报酬请求权与遗产总额守恒（第 1149 条） -/

/-- 第 1149 条：遗产管理人报酬核算输入——遗产总额（单位：分）及依照法律规定或者按照约定确定的报酬数额
（单位：分，`none` 表示尚未依法或依约定确定报酬）。 -/
structure AdministratorRemunerationCase where
  estateGrossFen : Nat
  agreedOrStatutoryFeeFen : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1149 条：“遗产管理人可以依照法律规定或者按照约定获得报酬。”
以遗产总额为限确定有效报酬数额（`Option Nat` 承载；未确定时保持 `none`，不静默归零）。 -/
def payableRemunerationOptFen (c : AdministratorRemunerationCase) : Option Nat :=
  match c.agreedOrStatutoryFeeFen with
  | none => none
  | some fee => some (Nat.min fee c.estateGrossFen)

/-- 第 1149 条：已确定的实际支付报酬数额（单位：分；未确定时实付为 0）。 -/
def payableRemunerationFen (c : AdministratorRemunerationCase) : Nat :=
  match payableRemunerationOptFen c with
  | some amt => amt
  | none => 0

/-- 第 1149 条：支付遗产管理人报酬后的剩余遗产总额（单位：分）。 -/
def estateAfterRemunerationFen (c : AdministratorRemunerationCase) : Nat :=
  c.estateGrossFen - payableRemunerationFen c

/-- 第 1149 条：尚未依法或依约定确定报酬（`none`）时，有效报酬数额保持 `none`，不静默归零。 -/
theorem art1149_unspecified_fee_preserved_none (c : AdministratorRemunerationCase)
    (h : c.agreedOrStatutoryFeeFen = none) :
    payableRemunerationOptFen c = none := by
  simp [payableRemunerationOptFen, h]

/-- 第 1149 条：依法或依约定确定的报酬不超过遗产总额时，有效报酬数额原样保留。 -/
theorem art1149_fee_within_estate_preserved (c : AdministratorRemunerationCase) (fee : Nat)
    (hFee : c.agreedOrStatutoryFeeFen = some fee) (hLe : fee ≤ c.estateGrossFen) :
    payableRemunerationOptFen c = some fee := by
  simp [payableRemunerationOptFen, hFee, Nat.min_eq_left hLe]

/-- 第 1149 条遗产总额守恒定理：实际支付的遗产管理人报酬与支付后剩余遗产之和，恒等于原遗产总额。 -/
theorem art1149_remuneration_fen_conserved (c : AdministratorRemunerationCase) :
    payableRemunerationFen c + estateAfterRemunerationFen c = c.estateGrossFen := by
  have hLe : payableRemunerationFen c ≤ c.estateGrossFen := by
    unfold payableRemunerationFen payableRemunerationOptFen
    cases h : c.agreedOrStatutoryFeeFen with
    | none => simp
    | some fee =>
      simp
      exact Nat.min_le_right fee c.estateGrossFen
  unfold estateAfterRemunerationFen
  omega

/-! ## 五、具体算例核验（第 1145–1149 条） -/

/-- 第 1145–1146 条具体算例：逐一核验遗嘱执行人、继承人推选、继承人共同担任、
民政部门或村民委员会四级顺位及争议时申请法院指定。 -/
theorem art1145_art1146_cascade_concrete :
    let s1 : AdministratorSelectionInput :=
      { hasWillExecutor := true, hasAcceptingHeirs := true, heirsElectedAdministrator := false, hasSelectionDispute := false }
    let s2 : AdministratorSelectionInput :=
      { hasWillExecutor := false, hasAcceptingHeirs := true, heirsElectedAdministrator := true, hasSelectionDispute := false }
    let s3 : AdministratorSelectionInput :=
      { hasWillExecutor := false, hasAcceptingHeirs := true, heirsElectedAdministrator := false, hasSelectionDispute := true }
    let s4 : AdministratorSelectionInput :=
      { hasWillExecutor := false, hasAcceptingHeirs := false, heirsElectedAdministrator := true, hasSelectionDispute := false }
    determineStatutoryAdministrator s1 = .willExecutor ∧
    rolePriorityRank (determineStatutoryAdministrator s1) = 1 ∧
    canApplyCourtDesignation s1 = false ∧
    determineStatutoryAdministrator s2 = .electedByHeirs ∧
    rolePriorityRank (determineStatutoryAdministrator s2) = 2 ∧
    determineStatutoryAdministrator s3 = .jointHeirs ∧
    rolePriorityRank (determineStatutoryAdministrator s3) = 3 ∧
    canApplyCourtDesignation s3 = true ∧
    determineStatutoryAdministrator s4 = .civilAffairsOrVillageCommittee ∧
    rolePriorityRank (determineStatutoryAdministrator s4) = 4 := by
  decide

/-- 第 1148–1149 条具体算例：核验故意与重大过失致损担责、一般过失不担责、未致损不担责，
以及 1,000,000 元（100,000,000 分）遗产约定报酬 20,000 元（2,000,000 分）与未约定报酬（`none`）的核算结果。 -/
theorem art1148_art1149_liability_and_fee_concrete :
    let remAgreed : AdministratorRemunerationCase :=
      { estateGrossFen := 100000000, agreedOrStatutoryFeeFen := some 2000000 }
    let remNone : AdministratorRemunerationCase :=
      { estateGrossFen := 100000000, agreedOrStatutoryFeeFen := none }
    isAdministratorLiable { fault := .intent, causedHarmToProtectedParty := true } = true ∧
    isAdministratorLiable { fault := .grossNegligence, causedHarmToProtectedParty := true } = true ∧
    isAdministratorLiable { fault := .ordinaryNegligence, causedHarmToProtectedParty := true } = false ∧
    isAdministratorLiable { fault := .intent, causedHarmToProtectedParty := false } = false ∧
    payableRemunerationOptFen remAgreed = some 2000000 ∧
    estateAfterRemunerationFen remAgreed = 98000000 ∧
    payableRemunerationOptFen remNone = none ∧
    estateAfterRemunerationFen remNone = 100000000 := by
  decide

/-- Main.lean 演示输出入口：展示第 1145–1149 条遗产管理人顺位、职责、责任标准与报酬核算算例。 -/
def demoOutput : IO Unit := do
  let s1 : AdministratorSelectionInput :=
    { hasWillExecutor := true, hasAcceptingHeirs := true, heirsElectedAdministrator := false, hasSelectionDispute := false }
  let s4 : AdministratorSelectionInput :=
    { hasWillExecutor := false, hasAcceptingHeirs := false, heirsElectedAdministrator := false, hasSelectionDispute := false }
  let remAgreed : AdministratorRemunerationCase :=
    { estateGrossFen := 100000000, agreedOrStatutoryFeeFen := some 2000000 }
  IO.println ""
  IO.println "《民法典》第1145–1149条遗产管理人顺位、职责、过错责任与报酬"
  IO.println s!"    - 遗嘱执行人优先 / 无继承人兜底: {repr (determineStatutoryAdministrator s1)} / {repr (determineStatutoryAdministrator s4)}"
  IO.println s!"    - 第1147条法定职责项数: {allAdministratorDuties.length}"
  IO.println s!"    - 重大过失致损 / 一般过失致损担责: {repr (isAdministratorLiable { fault := .grossNegligence, causedHarmToProtectedParty := true })} / {repr (isAdministratorLiable { fault := .ordinaryNegligence, causedHarmToProtectedParty := true })}"
  IO.println s!"    - 遗产1000000元约定报酬20000元: 报酬(分)={payableRemunerationFen remAgreed} 剩余(分)={estateAfterRemunerationFen remAgreed}"

end CnLaw.Semantics.EstateAdministrator
