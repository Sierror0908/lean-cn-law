import Init

/-!
# CnLaw.Semantics.SelfDealingAgency — 《民法典》第 168 条自己代理与双方代理效力布尔悬崖语义建模、同意/追认守恒证明与漏洞证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）总则编代理节
第一百六十八条（语料 `corpus/civil_code_general.md` 第 615–617 行），对自己代理与双方代理的禁止规则、
被代理人同意或者追认的例外以及行为效力的布尔悬崖进行 Lean 4 正面核验。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；交易对价以
`Option Nat` 承载（`none` 表示未记载或无法证明），不静默归零。本条不涉期间计算，无起算与末日规则；
期间的日历调整（第 200–204 条）由 `CivilTimeLimits.lean` 参数化为 `Calendar` 输入，与本模块无重叠。

语料卷册更正（三处声明之一）：第四批菜单将该条标注为 `civil_code_contracts`，但第 168 条属总则编代理节，
实际收录于 `corpus/civil_code_general.md` 第 615–617 行；本模块按语料实际归属逐字引用并声明。

1. **自己代理的禁止与例外**（第 168 条第 1 款）：“代理人不得以被代理人的名义与自己实施民事法律行为，
   但是被代理人同意或者追认的除外。” 证明未经被代理人同意或追认的自己代理行为不生效
   （`art168_self_prohibited_without_approval`），且经同意或追认即生效的充要条件为已获批准
   （`art168_self_consent_exception_iff`）。

2. **双方代理的禁止与例外**（第 168 条第 2 款）：“代理人不得以被代理人的名义与自己同时代理的其他人
   实施民事法律行为，但是被代理的双方同意或者追认的除外。” 证明须双方均经同意或追认方生效，仅一方
   同意或追认的仍不生效（`art168_dual_both_required_iff`、`art168_dual_one_sided_ineffective`）。

3. **同意与追认等值**（第 168 条两款但书）：同意与追认在取消禁止上完全等值——任一单独即足使行为生效，
   二者并存不产生额外效果（`art168_consent_ratification_equivalent`、`art168_consent_alone_sufficient`、
   `art168_ratification_alone_sufficient`）。

4. **追认日的 `Option Nat` 兜底**（第 168 条但书）：追认日表示为 `Option Nat`，`none`（尚未追认）不构成
   批准，`some d`（第 d 日追认）即构成批准（`art168_ratification_none_not_approval`、
   `art168_ratification_some_is_approval`）。

5. **效力与对价的独立性**（算例）：以 500,000 分（5,000 元）交易为例，同一案件效力仅由代理形态与
   批准状态决定，与交易对价是否记载及数额无关（`art168_consideration_independent`、
   `art168_consideration_independence_concrete`）。

6. **效力二态穷尽、互斥与批准数守恒**（守恒/一致性）：任一案件的终局效力恰为生效或不生效二者之一且
   互斥（`art168_effect_trichotomy`、`art168_effect_mutex`）；行为生效当且仅当已获批准的当事方数恰好等于
   法定必需方数（自己代理 1 方、双方代理 2 方）（`art168_effect_iff_approval_count_conserved`）。

建模边界：本模块不建模被代理人同意或追认的意思表示形式与到达时点、双方代理中各方被代理人的认定、
交易对价与合同履行的事实核算、以及经同意或追认后行为的撤销事由（第 147–151 条撤销权簇另行核验）。
本模块与同批 `unauthorized-agency-triple`（第 171 条无权代理的三十日催告期、追认前善意撤销与赔偿上限）
分工互补——本模块处理第 168 条自己代理与双方代理的禁止及例外，不处理无权代理；与既有
`Contracts/Termination.lean`（第 563–566 条合同解除权行使期限与解除后果）条文不重叠——本模块的效力
判定是代理行为本身的生效要件，并非合同解除权。
-/

namespace CnLaw.Semantics.SelfDealingAgency

/-! ## 一、代理形态与批准状态（第 168 条两款） -/

/-- 第 168 条两款：代理形态——自己代理（代理人以被代理人名义与自己实施民事法律行为）与双方代理
（代理人以被代理人名义与自己同时代理的其他人实施民事法律行为）。 -/
inductive AgencyShape where
  | selfDealing
  | dualAgency
  deriving Repr, DecidableEq

/-- 第 168 条两款但书：被代理人的批准状态——事先同意，或载明追认日的事后追认（`none` 表示尚未追认）。 -/
structure PrincipalApproval where
  consent : Bool
  ratificationDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 168 条两款但书：“被代理人同意或者追认”——同意或追认任一即构成批准。 -/
def approved (p : PrincipalApproval) : Bool :=
  p.consent || p.ratificationDay.isSome

/-- 第 168 条两款但书的计数口径：一方批准计 1，未批准计 0。 -/
def approvalCount (p : PrincipalApproval) : Nat :=
  if approved p then 1 else 0

/-- 第 168 条第 2 款：双方代理的对方被代理人批准状态；`none` 表示该方未获批准或未查明。 -/
def counterpartyApproved (other : Option PrincipalApproval) : Bool :=
  match other with
  | some p => approved p
  | none => false

/-- 第 168 条第 2 款的对方批准计数：`some p` 按 p 是否批准计 1 或 0，`none` 计 0。 -/
def counterpartyApprovalCount (other : Option PrincipalApproval) : Nat :=
  match other with
  | some p => approvalCount p
  | none => 0

/-- 第 168 条两款：法定必需批准的当事方数——自己代理 1 方，双方代理 2 方。 -/
def requiredApprovals (shape : AgencyShape) : Nat :=
  match shape with
  | .selfDealing => 1
  | .dualAgency => 2

/-- 第 168 条两款：已获批准的当事方数——自己代理仅计被代理人，双方代理计双方。 -/
def presentApprovalCount (shape : AgencyShape) (principal : PrincipalApproval)
    (other : Option PrincipalApproval) : Nat :=
  match shape with
  | .selfDealing => approvalCount principal
  | .dualAgency => approvalCount principal + counterpartyApprovalCount other

/-- 第 168 条两款：法定批准要件是否齐备——自己代理须被代理人批准，双方代理须双方批准。 -/
def approvalsSufficient (shape : AgencyShape) (principal : PrincipalApproval)
    (other : Option PrincipalApproval) : Bool :=
  match shape with
  | .selfDealing => approved principal
  | .dualAgency => approved principal && counterpartyApproved other

/-- 第 168 条两款：代理行为的终局效力——批准要件齐备则生效，否则不生效。 -/
inductive TransactionEffect where
  | effective
  | ineffective
  deriving Repr, DecidableEq

/-- 第 168 条两款：批准要件齐备则生效，否则不生效的布尔悬崖。 -/
def effectOf (shape : AgencyShape) (principal : PrincipalApproval)
    (other : Option PrincipalApproval) : TransactionEffect :=
  if approvalsSufficient shape principal other then .effective else .ineffective

/-- 第 168 条两款案件输入：代理形态、被代理人批准状态、双方代理时的对方被代理人批准状态、
交易对价（分，可缺省）。 -/
structure SelfDealingCase where
  shape : AgencyShape
  principal : PrincipalApproval
  otherPrincipal : Option PrincipalApproval
  consideration : Option Nat
  deriving Repr, DecidableEq

/-- 第 168 条两款：由案件输入判定终局效力。 -/
def resolveEffect (c : SelfDealingCase) : TransactionEffect :=
  effectOf c.shape c.principal c.otherPrincipal

/-- 演示用：自己代理案件（被代理人批准状态 p，交易对价 consideration）。 -/
def selfCase (p : PrincipalApproval) (consideration : Option Nat) : SelfDealingCase :=
  { shape := .selfDealing, principal := p, otherPrincipal := none, consideration := consideration }

/-- 演示用：双方代理案件（双方批准状态 a、b，交易对价 consideration）。 -/
def dualCase (a b : PrincipalApproval) (consideration : Option Nat) : SelfDealingCase :=
  { shape := .dualAgency, principal := a, otherPrincipal := some b, consideration := consideration }

/-! ## 二、自己代理的例外悬崖（第 168 条第 1 款） -/

/-- 第 168 条第 1 款：自己代理中，行为生效当且仅当被代理人已同意或追认。 -/
theorem art168_self_consent_exception_iff (p : PrincipalApproval) (consideration : Option Nat) :
    resolveEffect (selfCase p consideration) = .effective ↔ approved p = true := by
  obtain ⟨c, d⟩ := p
  cases c <;> cases d <;> cases consideration <;>
    simp [selfCase, resolveEffect, effectOf, approvalsSufficient, approved]

/-- 第 168 条第 1 款：未经被代理人同意或追认的自己代理行为不生效。 -/
theorem art168_self_prohibited_without_approval (consideration : Option Nat) :
    resolveEffect (selfCase { consent := false, ratificationDay := none } consideration) = .ineffective := by
  simp [selfCase, resolveEffect, effectOf, approvalsSufficient, approved]

/-! ## 三、双方代理的例外悬崖（第 168 条第 2 款） -/

/-- 第 168 条第 2 款：双方代理中，行为生效当且仅当被代理的双方均已同意或追认。 -/
theorem art168_dual_both_required_iff (a b : PrincipalApproval) (consideration : Option Nat) :
    resolveEffect (dualCase a b consideration) = .effective ↔
      approved a = true ∧ approved b = true := by
  obtain ⟨ac, ad⟩ := a
  obtain ⟨bc, bd⟩ := b
  cases ac <;> cases ad <;> cases bc <;> cases bd <;>
    cases consideration <;>
    simp [dualCase, resolveEffect, effectOf, approvalsSufficient, approved, counterpartyApproved]

/-- 第 168 条第 2 款：仅一方同意或追认的双方代理行为不生效。 -/
theorem art168_dual_one_sided_ineffective (a b : PrincipalApproval) (consideration : Option Nat)
    (h : approved b = false) :
    resolveEffect (dualCase a b consideration) = .ineffective := by
  obtain ⟨ac, ad⟩ := a
  obtain ⟨bc, bd⟩ := b
  cases ac <;> cases ad <;> cases bc <;> cases bd <;>
    simp [dualCase, resolveEffect, effectOf, approvalsSufficient, approved, counterpartyApproved] at h ⊢

/-! ## 四、同意、追认等值与 `Option Nat` 兜底（第 168 条两款但书） -/

/-- 第 168 条两款但书：事先同意与事后追认在效力上完全等值——二者各自独立即使行为生效。 -/
theorem art168_consent_ratification_equivalent (consideration : Option Nat) (d : Nat) :
    resolveEffect (selfCase { consent := true, ratificationDay := none } consideration) =
      resolveEffect (selfCase { consent := false, ratificationDay := some d } consideration) := by
  simp [selfCase, resolveEffect, effectOf, approvalsSufficient, approved]

/-- 第 168 条两款但书：单独的事先同意即使行为生效（自己代理）。 -/
theorem art168_consent_alone_sufficient (consideration : Option Nat) :
    resolveEffect (selfCase { consent := true, ratificationDay := none } consideration) = .effective := by
  simp [selfCase, resolveEffect, effectOf, approvalsSufficient, approved]

/-- 第 168 条两款但书：单独的事后追认即使行为生效（自己代理），追认日次不影响结论。 -/
theorem art168_ratification_alone_sufficient (d : Nat) (consideration : Option Nat) :
    resolveEffect (selfCase { consent := false, ratificationDay := some d } consideration) = .effective := by
  simp [selfCase, resolveEffect, effectOf, approvalsSufficient, approved]

/-- 第 168 条两款但书：尚未追认（`ratificationDay = none`）且未同意的，不构成批准。 -/
theorem art168_ratification_none_not_approval :
    approved { consent := false, ratificationDay := none } = false := by
  simp [approved]

/-- 第 168 条两款但书：已追认（`ratificationDay = some d`）且无需同意的，构成批准。 -/
theorem art168_ratification_some_is_approval (d : Nat) :
    approved { consent := false, ratificationDay := some d } = true := by
  simp [approved]

/-! ## 五、效力与对价的独立性（第 168 条两款） -/

/-- 第 168 条两款：效力仅由代理形态与批准状态决定，与交易对价是否记载及数额无关。 -/
theorem art168_consideration_independent (c : SelfDealingCase) (x : Option Nat) :
    resolveEffect c = resolveEffect { c with consideration := x } := by
  obtain ⟨shape, principal, other, consideration⟩ := c
  obtain ⟨pc, pd⟩ := principal
  cases shape with
  | selfDealing =>
    cases pc <;> cases pd <;> cases other <;>
      simp [resolveEffect, effectOf, approvalsSufficient, approved]
  | dualAgency =>
    cases pc <;> cases pd <;> cases other with
    | none =>
      simp [resolveEffect, effectOf, approvalsSufficient, counterpartyApproved, approved]
    | some p =>
      obtain ⟨qc, qd⟩ := p
      cases qc <;> cases qd <;>
        simp [resolveEffect, effectOf, approvalsSufficient, counterpartyApproved, approved]

/-- 第 168 条两款对价独立性算例锚：同一 500,000 分交易，对价记载与否、缺失与否均不改变效力判定。 -/
theorem art168_consideration_independence_concrete :
    resolveEffect (selfCase { consent := true, ratificationDay := none } (some 500000)) = .effective ∧
    resolveEffect (selfCase { consent := true, ratificationDay := none } none) = .effective ∧
    resolveEffect (selfCase { consent := false, ratificationDay := none } (some 500000)) = .ineffective ∧
    resolveEffect (selfCase { consent := false, ratificationDay := none } none) = .ineffective := by
  decide

/-! ## 六、效力穷尽、互斥与批准数守恒（第 168 条两款） -/

/-- 第 168 条两款：任一案件的终局效力必为生效或不生效二者之一。 -/
theorem art168_effect_trichotomy (c : SelfDealingCase) :
    resolveEffect c = .effective ∨ resolveEffect c = .ineffective := by
  cases h : resolveEffect c <;> simp

/-- 第 168 条两款：生效与不生效互斥，任一案件不可能同时兼具两种效力。 -/
theorem art168_effect_mutex (c : SelfDealingCase) :
    resolveEffect c ≠ .effective ∨ resolveEffect c ≠ .ineffective := by
  cases h : resolveEffect c <;> simp

/-- 第 168 条两款：行为生效当且仅当已获批准的当事方数恰好等于法定必需方数（自己代理 1 方、双方代理 2 方）。 -/
theorem art168_effect_iff_approval_count_conserved (c : SelfDealingCase) :
    resolveEffect c = .effective ↔
      presentApprovalCount c.shape c.principal c.otherPrincipal = requiredApprovals c.shape := by
  obtain ⟨shape, principal, other, _⟩ := c
  obtain ⟨pc, pd⟩ := principal
  cases shape with
  | selfDealing =>
    cases pc <;> cases pd <;> cases other <;>
      simp [resolveEffect, effectOf, approvalsSufficient, approved, approvalCount,
            presentApprovalCount, requiredApprovals]
  | dualAgency =>
    cases pc <;> cases pd <;> cases other with
    | none =>
      simp [resolveEffect, effectOf, approvalsSufficient, approved, approvalCount,
            presentApprovalCount, requiredApprovals, counterpartyApproved, counterpartyApprovalCount]
    | some p =>
      obtain ⟨qc, qd⟩ := p
      cases qc <;> cases qd <;>
        simp [resolveEffect, effectOf, approvalsSufficient, approved, approvalCount,
              presentApprovalCount, requiredApprovals, counterpartyApproved, counterpartyApprovalCount]

/-! ## 七、两维四象限悬崖锚（第 168 条两款） -/

/-- 第 168 条第 1 款象限锚：自己代理中，经同意生效、未同意不生效（同一 500,000 分交易）。 -/
theorem art168_self_dealing_quadrant_cliffs_concrete :
    resolveEffect (selfCase { consent := true, ratificationDay := none } (some 500000)) = .effective ∧
    resolveEffect (selfCase { consent := false, ratificationDay := none } (some 500000)) = .ineffective := by
  decide

/-- 第 168 条第 2 款象限锚：双方代理中，双方均同意生效；仅一方同意或双方均未同意均不生效。 -/
theorem art168_dual_agency_quadrant_cliffs_concrete :
    resolveEffect (dualCase { consent := true, ratificationDay := none }
      { consent := true, ratificationDay := none } (some 500000)) = .effective ∧
    resolveEffect (dualCase { consent := true, ratificationDay := none }
      { consent := false, ratificationDay := none } (some 500000)) = .ineffective ∧
    resolveEffect (dualCase { consent := false, ratificationDay := none }
      { consent := true, ratificationDay := none } (some 500000)) = .ineffective ∧
    resolveEffect (dualCase { consent := false, ratificationDay := none }
      { consent := false, ratificationDay := none } (some 500000)) = .ineffective := by
  decide

/-- 第 168 条第 1 款追认悬崖锚：自己代理中，第 30 日追认使 500,000 分交易生效，未追认则不生效。 -/
theorem art168_ratification_suffices_concrete :
    resolveEffect (selfCase { consent := false, ratificationDay := some 30 } (some 500000)) = .effective ∧
    resolveEffect (selfCase { consent := false, ratificationDay := none } (some 500000)) = .ineffective := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 168 条两维四象限悬崖锚点算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第168条自己代理与双方代理：同意/追认除外的效力布尔悬崖"
  IO.println s!"    - 第1款自己代理(对价50万分; 同意 vs 未同意): {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.selfCase { consent := true, ratificationDay := none } (some 500000)))} / {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.selfCase { consent := false, ratificationDay := none } (some 500000)))}"
  IO.println s!"    - 第2款双方代理(双方同意 vs 仅一方 vs 双方均未): {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.dualCase { consent := true, ratificationDay := none } { consent := true, ratificationDay := none } (some 500000)))} / {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.dualCase { consent := true, ratificationDay := none } { consent := false, ratificationDay := none } (some 500000)))} / {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.dualCase { consent := false, ratificationDay := none } { consent := false, ratificationDay := none } (some 500000)))}"
  IO.println s!"    - 同意/追认等值(同意 vs 第30日追认; 未批准): {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.selfCase { consent := true, ratificationDay := none } none))} / {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.selfCase { consent := false, ratificationDay := some 30 } none))} / {repr (CnLaw.Semantics.SelfDealingAgency.approved { consent := false, ratificationDay := none })}"
  IO.println s!"    - 对价独立性(对价50万分 vs 缺省): {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.selfCase { consent := true, ratificationDay := none } (some 500000)))} / {repr (CnLaw.Semantics.SelfDealingAgency.resolveEffect (CnLaw.Semantics.SelfDealingAgency.selfCase { consent := true, ratificationDay := none } none))}"

end CnLaw.Semantics.SelfDealingAgency
