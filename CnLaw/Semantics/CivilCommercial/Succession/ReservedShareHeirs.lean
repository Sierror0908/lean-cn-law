import Init

/-!
# CnLaw.Semantics.ReservedShareHeirs — 《民法典》第 1141 条遗嘱必留份要件与份额守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）继承编
第一千一百四十一条（语料 `corpus/civil_code_succession.md` 第 117 行），对遗嘱必留份的
主体与双重困难要件、必要遗产份额与可处分遗产的数额守恒，以及遗嘱实际保留份额的合规判定进行
Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 1141 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；遗嘱实际保留份额以 `Option Nat`
承载（`none` 表示遗嘱未为该人单列保留份额，与显式保留 `some 0` 严格区分，不静默归零）。

1. **主体与双重困难累积要件**（第 1141 条）：“遗嘱应当为缺乏劳动能力又没有生活来源的继承人保留必要的遗产份额。”
   必留份受益资格以属于法定继承人且同时满足“缺乏劳动能力”与“没有生活来源”三项要件为前提
   （`art1141_beneficiary_iff`）；非继承人、具有劳动能力或者有生活来源者，均不享有必留份资格
   （`art1141_non_heir_excluded`、`art1141_work_capacity_excludes`、`art1141_livelihood_source_excludes`），
   且受益资格两态穷尽（`art1141_beneficiary_exhaustive`）。

2. **必要份额与可处分遗产守恒**（第 1141 条）：对任意案件输入，法定应保留的必要遗产份额
   （不超过净遗产总额）与遗嘱可自由处分的剩余遗产份额之和，恒等于净遗产总额
   （`art1141_estate_fen_conserved`、`art1141_reserved_le_net_estate`）；
   非必留份受益人对应的法定保留份额恒为 0，净遗产全额归入可处分范围
   （`art1141_non_beneficiary_zero_reserve`）；必留份受益人且必要份额未超过净遗产时，
   法定应保留份额即等于经核定的必要份额（`art1141_beneficiary_within_estate_exact`）。

3. **遗嘱实际保留份额核验与未单列分支**（第 1141 条）：以 `Option Nat` 区分遗嘱未单列保留份额（`none`）
   与明示保留具体数额（`some actual`）。对必留份受益人且必要份额大于 0 的情形，遗嘱未单列保留份额时
   判定为未保留（`art1141_omitted_reservation_none_branch`），且与明示保留 0 分在结果类型上严格区分
   （`art1141_none_distinct_from_some_zero`）；实际保留达到必要份额时合规
   （`art1141_sufficient_reservation_compliant`）；不足必要份额时，实际保留份额与法定补足差额之和
   恒等于法定必要份额（`art1141_insufficient_reservation_supplement_conserved`）。

4. **具体算例**（第 1141 条）：以净遗产 1,000,000 元（100,000,000 分）、经核定必要遗产份额
   300,000 元（30,000,000 分）为例，继承人同时缺乏劳动能力又没有生活来源时，法定保留 30,000,000 分、
   遗嘱可处分 70,000,000 分；仅具其一或非继承人时，法定保留均为 0 分（`art1141_dual_condition_concrete`）。
   在 30,000,000 分法定标准两侧，遗嘱实际保留 30,000,000 分即合规，保留 29,999,999 分（仅差 1 分）
   即判定不足并须补足 1 分，未单列保留（`none`）判定为未保留并须补足 30,000,000 分
   （`art1141_reserve_amount_boundary_concrete`）。

建模边界：本模块不建模“缺乏劳动能力”与“没有生活来源”的个案事实认定（含年龄、伤残等级、最低生活保障
核定），不建模“必要的遗产份额”具体数额的个案裁量标准，亦不建模遗嘱生效时点与立遗嘱时点继承人状况
变化及多名必留份受益人之间的内部比例分配——上述裁量事实由审理者认定。与既有 `Succession/Basic.lean`
（第 1125–1128、1142、1155 条法定继承分配、丧失继承权、代位继承、遗嘱冲突与胎儿保留份）互补；
既有 `WillFormalityRequirements.lean`（第 1134–1140 条六类遗嘱形式要件与见证人资格）明确将第 1141 条
必留份留作未建模范围，本模块正填补该项缺口；与 `EstateDebts.lean`（第 1153、1159、1161–1163 条
清偿税款债务时的必要遗产保留）分工互补，本模块专责第 1141 条遗嘱处分阶段的必留份核验。
-/

namespace CnLaw.Semantics.ReservedShareHeirs

/-! ## 一、必留份受益资格构成要件（第 1141 条） -/

/-- 第 1141 条：“遗嘱应当为缺乏劳动能力又没有生活来源的继承人保留必要的遗产份额。”
三项主体与事实输入：是否属于法定继承人、是否“缺乏劳动能力”、是否“没有生活来源”。 -/
structure HeirEligibility where
  isHeir : Bool
  lacksWorkCapacity : Bool
  lacksLivelihoodSource : Bool
  deriving Repr, DecidableEq

/-- 第 1141 条：判定某人是否属于“缺乏劳动能力又没有生活来源的继承人”。
须同时具备法定继承人身份、缺乏劳动能力与没有生活来源三项要件。 -/
def isReservedShareBeneficiary (h : HeirEligibility) : Bool :=
  h.isHeir && h.lacksWorkCapacity && h.lacksLivelihoodSource

/-- 第 1141 条全称充要条件：享有必留份资格，当且仅当同时属于继承人、缺乏劳动能力且没有生活来源。 -/
theorem art1141_beneficiary_iff (h : HeirEligibility) :
    isReservedShareBeneficiary h = true ↔
      h.isHeir = true ∧ h.lacksWorkCapacity = true ∧ h.lacksLivelihoodSource = true := by
  obtain ⟨ih, lw, ll⟩ := h
  cases ih <;> cases lw <;> cases ll <;> simp [isReservedShareBeneficiary]

/-- 第 1141 条：非继承人（即便缺乏劳动能力又没有生活来源）不享有遗嘱必留份资格。 -/
theorem art1141_non_heir_excluded (lw ll : Bool) :
    isReservedShareBeneficiary
      { isHeir := false, lacksWorkCapacity := lw, lacksLivelihoodSource := ll } = false := by
  simp [isReservedShareBeneficiary]

/-- 第 1141 条：具有劳动能力的继承人（即便没有生活来源）不适用必留份强制保留。 -/
theorem art1141_work_capacity_excludes (ih ll : Bool) :
    isReservedShareBeneficiary
      { isHeir := ih, lacksWorkCapacity := false, lacksLivelihoodSource := ll } = false := by
  simp [isReservedShareBeneficiary]

/-- 第 1141 条：有生活来源的继承人（即便缺乏劳动能力）不适用必留份强制保留。 -/
theorem art1141_livelihood_source_excludes (ih lw : Bool) :
    isReservedShareBeneficiary
      { isHeir := ih, lacksWorkCapacity := lw, lacksLivelihoodSource := false } = false := by
  simp [isReservedShareBeneficiary]

/-- 第 1141 条两态穷尽性：任意主体要么三项要件齐备而享有必留份资格，要么至少欠缺一项而不享有资格。 -/
theorem art1141_beneficiary_exhaustive (h : HeirEligibility) :
    (isReservedShareBeneficiary h = true ∧
      h.isHeir = true ∧ h.lacksWorkCapacity = true ∧ h.lacksLivelihoodSource = true) ∨
    (isReservedShareBeneficiary h = false ∧
      (h.isHeir = false ∨ h.lacksWorkCapacity = false ∨ h.lacksLivelihoodSource = false)) := by
  obtain ⟨ih, lw, ll⟩ := h
  cases ih <;> cases lw <;> cases ll <;> simp [isReservedShareBeneficiary]

/-! ## 二、必要遗产份额与可处分遗产守恒（第 1141 条） -/

/-- 第 1141 条：遗嘱必留份案件输入——候选继承人资格、净遗产总额（单位：分）、
经核定的“必要的遗产份额”（单位：分）及遗嘱实际保留份额（单位：分，`none` 表示遗嘱未单列保留）。 -/
structure WillReserveCase where
  heir : HeirEligibility
  netEstateFen : Nat
  requiredNecessaryShareFen : Nat
  actualReservedFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1141 条：依法应为该人保留的必要遗产份额（单位：分）。
符合必留份受益资格时，以净遗产总额为限保留经核定的必要份额；不符合资格时为 0。 -/
def effectiveReservedShareFen (c : WillReserveCase) : Nat :=
  if isReservedShareBeneficiary c.heir then
    min c.requiredNecessaryShareFen c.netEstateFen
  else
    0

/-- 第 1141 条：扣除法定必留份后，遗嘱可自由处分的遗产份额（单位：分）。 -/
def disposableEstateFen (c : WillReserveCase) : Nat :=
  c.netEstateFen - effectiveReservedShareFen c

/-- 第 1141 条守恒定理：法定应保留份额与遗嘱可处分遗产份额之和恒等于净遗产总额（单位：分）。 -/
theorem art1141_estate_fen_conserved (c : WillReserveCase) :
    effectiveReservedShareFen c + disposableEstateFen c = c.netEstateFen := by
  unfold disposableEstateFen
  unfold effectiveReservedShareFen
  split
  · have hle : min c.requiredNecessaryShareFen c.netEstateFen ≤ c.netEstateFen :=
      Nat.min_le_right _ _
    omega
  · omega

/-- 第 1141 条：法定应保留份额永不超过被继承人净遗产总额。 -/
theorem art1141_reserved_le_net_estate (c : WillReserveCase) :
    effectiveReservedShareFen c ≤ c.netEstateFen := by
  unfold effectiveReservedShareFen
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- 第 1141 条：不符合必留份受益资格时，法定保留份额为 0，净遗产全额可由遗嘱处分。 -/
theorem art1141_non_beneficiary_zero_reserve (c : WillReserveCase)
    (h : isReservedShareBeneficiary c.heir = false) :
    effectiveReservedShareFen c = 0 ∧ disposableEstateFen c = c.netEstateFen := by
  simp [effectiveReservedShareFen, disposableEstateFen, h]

/-- 第 1141 条：符合必留份受益资格且核定必要份额未超净遗产时，法定应保留份额等于核定必要份额。 -/
theorem art1141_beneficiary_within_estate_exact (c : WillReserveCase)
    (hBen : isReservedShareBeneficiary c.heir = true)
    (hLe : c.requiredNecessaryShareFen ≤ c.netEstateFen) :
    effectiveReservedShareFen c = c.requiredNecessaryShareFen := by
  simp [effectiveReservedShareFen, hBen, Nat.min_eq_left hLe]

/-! ## 三、遗嘱实际保留份额核验与补足差额（第 1141 条） -/

/-- 第 1141 条：遗嘱必留份合规判定结果。 -/
inductive WillComplianceStatus where
  /-- 非必留份受益人，遗嘱无须为其保留必留份 -/
  | notRequired
  /-- 遗嘱实际保留份额已达到法定必要遗产份额 -/
  | compliant
  /-- 属必留份受益人且必要份额大于 0，但遗嘱未单列保留份额（`none`） -/
  | omittedReservation
  /-- 属必留份受益人，遗嘱虽明示保留份额但不足法定必要份额，附需补足差额（单位：分） -/
  | insufficientReservation (shortfallFen : Nat)
  deriving Repr, DecidableEq

/-- 第 1141 条：核验遗嘱实际保留份额（`Option Nat`）是否满足“保留必要的遗产份额”义务。 -/
def assessWillCompliance (c : WillReserveCase) : WillComplianceStatus :=
  if !isReservedShareBeneficiary c.heir then
    .notRequired
  else
    let req := effectiveReservedShareFen c
    match c.actualReservedFen with
    | none =>
      if req = 0 then .compliant else .omittedReservation
    | some actual =>
      if req ≤ actual then .compliant
      else .insufficientReservation (req - actual)

/-- 第 1141 条：遗嘱未保留或保留不足时依法应补足的必要份额差额（单位：分）。 -/
def mandatorySupplementFen (c : WillReserveCase) : Nat :=
  if !isReservedShareBeneficiary c.heir then
    0
  else
    let req := effectiveReservedShareFen c
    match c.actualReservedFen with
    | none => req
    | some actual => req - actual

/-- 第 1141 条：非必留份受益人对应的遗嘱合规状态恒为无须保留。 -/
theorem art1141_non_beneficiary_not_required (c : WillReserveCase)
    (h : isReservedShareBeneficiary c.heir = false) :
    assessWillCompliance c = .notRequired := by
  simp [assessWillCompliance, h]

/-- 第 1141 条未单列分支：必留份受益人且必要份额大于 0，遗嘱未单列保留份额（`none`）时判定为未保留。 -/
theorem art1141_omitted_reservation_none_branch (c : WillReserveCase)
    (hBen : isReservedShareBeneficiary c.heir = true)
    (hPos : 0 < effectiveReservedShareFen c)
    (hNone : c.actualReservedFen = none) :
    assessWillCompliance c = .omittedReservation := by
  have hNe : effectiveReservedShareFen c ≠ 0 := by omega
  simp [assessWillCompliance, hBen, hNone, hNe]

/-- 第 1141 条：未单列保留份额（`none`）与明示保留 0 分（`some 0`）在合规判定结果上严格区分，不静默归零。 -/
theorem art1141_none_distinct_from_some_zero (c : WillReserveCase)
    (hBen : isReservedShareBeneficiary c.heir = true)
    (hPos : 0 < effectiveReservedShareFen c) :
    assessWillCompliance { c with actualReservedFen := none } ≠
      assessWillCompliance { c with actualReservedFen := some 0 } := by
  have hNe : effectiveReservedShareFen c ≠ 0 := by omega
  simp [assessWillCompliance, effectiveReservedShareFen, hBen] at hNe ⊢
  simp [hNe]

/-- 第 1141 条：遗嘱实际保留份额达到法定必要份额的，遗嘱关于必留份的安排合规。 -/
theorem art1141_sufficient_reservation_compliant (c : WillReserveCase) (actual : Nat)
    (hBen : isReservedShareBeneficiary c.heir = true)
    (hAct : c.actualReservedFen = some actual)
    (hSuff : effectiveReservedShareFen c ≤ actual) :
    assessWillCompliance c = .compliant := by
  simp [assessWillCompliance, hBen, hAct, hSuff]

/-- 第 1141 条补足守恒：遗嘱实际保留份额不足法定必要份额时，判定为保留不足，
且实际保留份额与法定补足差额之和恒等于法定必要份额。 -/
theorem art1141_insufficient_reservation_supplement_conserved (c : WillReserveCase) (actual : Nat)
    (hBen : isReservedShareBeneficiary c.heir = true)
    (hAct : c.actualReservedFen = some actual)
    (hShort : actual < effectiveReservedShareFen c) :
    assessWillCompliance c = .insufficientReservation (effectiveReservedShareFen c - actual) ∧
    actual + mandatorySupplementFen c = effectiveReservedShareFen c := by
  have hNotLe : ¬ (effectiveReservedShareFen c ≤ actual) := by omega
  constructor
  · simp [assessWillCompliance, hBen, hAct, hNotLe]
  · simp [mandatorySupplementFen, hBen, hAct]
    omega

/-! ## 四、具体算例核验（第 1141 条） -/

/-- 第 1141 条具体算例（一）：以净遗产 1,000,000 元（100,000,000 分）、核定必要份额 300,000 元
（30,000,000 分）为例，核验继承人同时缺乏劳动能力与没有生活来源、仅具其一及非继承人四种情形。 -/
theorem art1141_dual_condition_concrete :
    let qualified : WillReserveCase :=
      { heir := { isHeir := true, lacksWorkCapacity := true, lacksLivelihoodSource := true }
      , netEstateFen := 100000000
      , requiredNecessaryShareFen := 30000000
      , actualReservedFen := some 30000000
      }
    let onlyNoWork : WillReserveCase :=
      { qualified with heir := { isHeir := true, lacksWorkCapacity := true, lacksLivelihoodSource := false } }
    let onlyNoLivelihood : WillReserveCase :=
      { qualified with heir := { isHeir := true, lacksWorkCapacity := false, lacksLivelihoodSource := true } }
    let nonHeir : WillReserveCase :=
      { qualified with heir := { isHeir := false, lacksWorkCapacity := true, lacksLivelihoodSource := true } }
    effectiveReservedShareFen qualified = 30000000 ∧
    disposableEstateFen qualified = 70000000 ∧
    effectiveReservedShareFen onlyNoWork = 0 ∧
    disposableEstateFen onlyNoWork = 100000000 ∧
    effectiveReservedShareFen onlyNoLivelihood = 0 ∧
    effectiveReservedShareFen nonHeir = 0 ∧
    assessWillCompliance nonHeir = .notRequired := by
  decide

/-- 第 1141 条具体算例（二）：在 300,000 元（30,000,000 分）法定必要份额两侧，
实际保留 30,000,000 分即合规，保留 29,999,999 分（少 1 分）即判定不足并须补足 1 分，
明示保留 0 分与未单列保留（`none`）分别判定为保留不足与未保留。 -/
theorem art1141_reserve_amount_boundary_concrete :
    let base : WillReserveCase :=
      { heir := { isHeir := true, lacksWorkCapacity := true, lacksLivelihoodSource := true }
      , netEstateFen := 100000000
      , requiredNecessaryShareFen := 30000000
      , actualReservedFen := some 30000000
      }
    let oneFenShort : WillReserveCase := { base with actualReservedFen := some 29999999 }
    let explicitZero : WillReserveCase := { base with actualReservedFen := some 0 }
    let omitted : WillReserveCase := { base with actualReservedFen := none }
    assessWillCompliance base = .compliant ∧
    mandatorySupplementFen base = 0 ∧
    assessWillCompliance oneFenShort = .insufficientReservation 1 ∧
    mandatorySupplementFen oneFenShort = 1 ∧
    assessWillCompliance explicitZero = .insufficientReservation 30000000 ∧
    assessWillCompliance omitted = .omittedReservation ∧
    mandatorySupplementFen omitted = 30000000 := by
  decide

/-- Main.lean 演示输出入口：展示第 1141 条遗嘱必留份双重要件、份额守恒与合规判定算例。 -/
def demoOutput : IO Unit := do
  let qualified : WillReserveCase :=
    { heir := { isHeir := true, lacksWorkCapacity := true, lacksLivelihoodSource := true }
    , netEstateFen := 100000000
    , requiredNecessaryShareFen := 30000000
    , actualReservedFen := some 30000000
    }
  let oneFenShort : WillReserveCase := { qualified with actualReservedFen := some 29999999 }
  let omitted : WillReserveCase := { qualified with actualReservedFen := none }
  IO.println ""
  IO.println "《民法典》第1141条遗嘱必留份构成要件与份额守恒"
  IO.println s!"    - 净遗产1000000元/必要份额300000元: 法定保留(分)={effectiveReservedShareFen qualified} 可处分(分)={disposableEstateFen qualified}"
  IO.println s!"    - 实际保留300000元 / 299999.99元 / 未单列(none): {repr (assessWillCompliance qualified)} / {repr (assessWillCompliance oneFenShort)} / {repr (assessWillCompliance omitted)}"

end CnLaw.Semantics.ReservedShareHeirs
