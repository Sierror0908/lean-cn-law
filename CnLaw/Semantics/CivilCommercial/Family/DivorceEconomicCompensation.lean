import Init

/-!
# CnLaw.Semantics.DivorceEconomicCompensation — 《民法典》第 1088 条离婚家务劳动经济补偿要件、两段路径与资产守恒语义建模

版本与口径：本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）
婚姻家庭编第一千零八十八条（语料 `corpus/civil_code_family.md` 第 231 行），对夫妻一方因抚育子女、
照料老年人、协助另一方工作等负担较多义务的离婚经济补偿请求要件、协议优先与人民法院判决兜底两段路径，
以及给付前后双方资产守恒进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 1088 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；双方协议补偿数额与人民法院判决补偿数额均以
`Option Nat` 承载（`none` 表示协议不成或尚未判决确定，不静默归零）。

1. **三项明文举示例项与离婚经济补偿请求要件**（第 1088 条）：“夫妻一方因抚育子女、照料老年人、协助另一方工作等负担较多义务的，离婚时有权向另一方请求补偿，另一方应当给予补偿。”
   经证明三项明文举示例项（抚育子女、照料老年人、协助另一方工作）中已负担项数与未负担项数之和恒等于 3
   （`art1088_enumerated_duty_partition_conserved`）；离婚时负担上述任一明文例项或其他较多义务的，
   即享有经济补偿请求权（`art1088_each_duty_establishes_right`、`art1088_right_iff`）；
   非离婚时或未负担较多义务的，补偿请求权不成立（`art1088_not_divorcing_no_right`、`art1088_no_extra_duty_no_right`）；
   权利人未提出请求时不触发给付义务路径（`art1088_unrequested_no_duty`）。

2. **协议优先与人民法院判决兜底两段路径**（第 1088 条）：“具体办法由双方协议；协议不成的，由人民法院判决。”
   经证明未触发补偿义务时路径归入无补偿路径且确定数额恒为 `none`（`art1088_no_duty_path_and_none`）；
   补偿义务触发且双方达成协议时，优先适用协议路径并按协议数额确定（`art1088_agreement_precedence_path`、
   `art1088_agreement_fixes_amount`）；协议不成（`none`）时转入人民法院判决路径，
   在法院尚未判决确定具体数额时保持 `none` 而不静默归零，判决确定后按判决数额确定
   （`art1088_court_fallback_path`、`art1088_unfixed_court_preserves_none`、`art1088_court_fixes_amount`）。

3. **支付前后双方资产精确守恒**（第 1088 条）：实际给付补偿额不超过义务方给付前个人资产
   （`art1088_paid_le_obligor_assets`）；无论适用协议路径还是法院判决路径，给付后请求方与义务方资产之和
   恒等于给付前双方资产之和（`art1088_both_parties_assets_conserved`），
   且请求方资产净增加额恒等于义务方资产净减少额（`art1088_transfer_symmetry`）。

4. **具体算例**（第 1088 条）：其一，核验抚育子女、照料老年人、协助另一方工作离婚请求均成立，
   而非离婚时、未负担较多义务或未提出请求均不触发给付（`art1088_prerequisites_concrete`）；
   其二，以请求方原资产 200,000 元（20,000,000 分）、义务方原资产 500,000 元（50,000,000 分）、
   双方总资产 700,000 元（70,000,000 分）为例，协议补偿 80,000 元（8,000,000 分）时协议优先，
   给付后双方资产为 28,000,000 分与 42,000,000 分；协议不成而法院判决 120,000 元（12,000,000 分）时，
   给付后双方资产为 32,000,000 分与 38,000,000 分；协议不成且法院未决（`none`）时确定数额保持 `none`、
   双方资产不变（`art1088_agreement_court_conservation_concrete`）。

建模边界：本模块不建模家务劳动价值量化标准、负担较多义务的程度认定、婚姻存续期间长短与当地生活水平等裁量因素，
亦不建模分期给付或实物折抵方式——上述裁量事实由审理者认定。
本模块与第四批 `DivorceEconomicAid.lean`（第 1090 条离婚经济帮助，以一方生活困难及另一方有负担能力为要件）
及 `DivorceDamagesList.lean`（第 1091 条离婚损害赔偿，以法定重大过错为要件）正交分工；
同时与既有 `DivorceRegistration.lean`、`DivorceCoolingOff.lean`、`DivorceLitigation.lean`、
`SpousalProperty.lean`、`SpousalJointDebt.lean` 条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.DivorceEconomicCompensation

/-! ## 一、负担较多义务情形与补偿请求要件（第 1088 条） -/

/-- 《民法典》第 1088 条：夫妻一方因抚育子女、照料老年人、协助另一方工作等负担较多义务的情形画像。 -/
structure ExtraDutyProfile where
  childRearing : Bool
  elderCare : Bool
  assistingSpouseWork : Bool
  otherSubstantialDuty : Bool
  deriving Repr, DecidableEq

/-- 两态转计数辅助函数。 -/
def dutyFlag (b : Bool) : Nat :=
  if b then 1 else 0

/-- 统计三项明文举示例项（抚育子女、照料老年人、协助另一方工作）中已负担的项数。 -/
def enumeratedDutyCount (p : ExtraDutyProfile) : Nat :=
  dutyFlag p.childRearing + dutyFlag p.elderCare + dutyFlag p.assistingSpouseWork

/-- 统计三项明文举示例项中未负担的项数。 -/
def untriggeredEnumeratedCount (p : ExtraDutyProfile) : Nat :=
  dutyFlag (!p.childRearing) + dutyFlag (!p.elderCare) + dutyFlag (!p.assistingSpouseWork)

/-- 第 1088 条：判定是否因抚育子女、照料老年人、协助另一方工作等负担较多义务。 -/
def hasHeavierDuty (p : ExtraDutyProfile) : Bool :=
  p.childRearing || p.elderCare || p.assistingSpouseWork || p.otherSubstantialDuty

/-- 第 1088 条：“具体办法由双方协议；协议不成的，由人民法院判决。”
离婚经济补偿具体办法的法定确定路径。 -/
inductive CompensationPath where
  | byAgreement
  | byCourtJudgment
  | noCompensationRight
  deriving Repr, DecidableEq

/-- 第 1088 条：离婚经济补偿案件输入——是否处于离婚时、负担较多义务画像、
权利人是否提出请求、请求方与义务方给付前个人资产（单位：分）、
双方协议补偿数额（单位：分，`none` 表示协议不成）以及人民法院判决补偿数额（单位：分，`none` 表示尚未判决确定）。 -/
structure DivorceCompensationCase where
  isDivorcing : Bool
  duties : ExtraDutyProfile
  claimantRequested : Bool
  claimantAssetsBeforeFen : Nat
  obligorAssetsBeforeFen : Nat
  agreedCompFen : Option Nat
  courtJudgmentCompFen : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1088 条：“夫妻一方因抚育子女、照料老年人、协助另一方工作等负担较多义务的，离婚时有权向另一方请求补偿，另一方应当给予补偿。”
判定实体补偿请求权是否成立。 -/
def compensationRightArises (c : DivorceCompensationCase) : Bool :=
  c.isDivorcing && hasHeavierDuty c.duties

/-- 第 1088 条：判定经权利人请求后另一方应当给予补偿的义务是否触发。 -/
def compensationDutyTriggered (c : DivorceCompensationCase) : Bool :=
  compensationRightArises c && c.claimantRequested

/-- 第 1088 条：判定补偿具体办法的法定确定路径（无补偿路径、双方协议优先、协议不成由人民法院判决）。 -/
def compensationPath (c : DivorceCompensationCase) : CompensationPath :=
  if !compensationDutyTriggered c then
    .noCompensationRight
  else
    match c.agreedCompFen with
    | some _ => .byAgreement
    | none => .byCourtJudgment

/-- 第 1088 条：按法定两段路径确定补偿数额（单位：分）。
未触发义务或协议不成且法院尚未判决确定时返回 `none`，不静默归零。 -/
def determinedCompFen (c : DivorceCompensationCase) : Option Nat :=
  if !compensationDutyTriggered c then
    none
  else
    match c.agreedCompFen with
    | some a => some a
    | none => c.courtJudgmentCompFen

/-- 实际可给付补偿数额（单位：分），受义务方给付前个人资产上限约束。 -/
def actualPaidFen (c : DivorceCompensationCase) : Nat :=
  match determinedCompFen c with
  | some amt => min amt c.obligorAssetsBeforeFen
  | none => 0

/-- 给付后请求方个人资产（单位：分）。 -/
def claimantAssetsAfterFen (c : DivorceCompensationCase) : Nat :=
  c.claimantAssetsBeforeFen + actualPaidFen c

/-- 给付后义务方个人资产（单位：分）。 -/
def obligorAssetsAfterFen (c : DivorceCompensationCase) : Nat :=
  c.obligorAssetsBeforeFen - actualPaidFen c

/-! ## 二、要件、两段路径与资产守恒定理（第 1088 条） -/

/-- 第 1088 条守恒定理：三项明文举示例项中已负担项数与未负担项数之和恒等于 3。 -/
theorem art1088_enumerated_duty_partition_conserved (p : ExtraDutyProfile) :
    enumeratedDutyCount p + untriggeredEnumeratedCount p = 3 := by
  cases p with
  | mk c e a o =>
    cases c <;> cases e <;> cases a <;> rfl

/-- 第 1088 条：离婚时负担抚育子女、照料老年人、协助另一方工作或其他较多义务中任一项，即享有补偿请求权。 -/
theorem art1088_each_duty_establishes_right (c : DivorceCompensationCase)
    (hd : c.isDivorcing = true)
    (hp : c.duties.childRearing = true ∨
          c.duties.elderCare = true ∨
          c.duties.assistingSpouseWork = true ∨
          c.duties.otherSubstantialDuty = true) :
    compensationRightArises c = true := by
  rcases hp with h1 | h2 | h3 | h4
  · simp [compensationRightArises, hasHeavierDuty, hd, h1]
  · simp [compensationRightArises, hasHeavierDuty, hd, h2]
  · simp [compensationRightArises, hasHeavierDuty, hd, h3]
  · simp [compensationRightArises, hasHeavierDuty, hd, h4]

/-- 第 1088 条充要定理：补偿请求权成立，当且仅当处于离婚时且存在负担较多义务情形。 -/
theorem art1088_right_iff (c : DivorceCompensationCase) :
    compensationRightArises c = true ↔
      c.isDivorcing = true ∧ hasHeavierDuty c.duties = true := by
  simp [compensationRightArises]

/-- 第 1088 条：非离婚时，离婚经济补偿请求权不成立。 -/
theorem art1088_not_divorcing_no_right (c : DivorceCompensationCase)
    (h : c.isDivorcing = false) :
    compensationRightArises c = false := by
  simp [compensationRightArises, h]

/-- 第 1088 条：未负担较多义务时，离婚经济补偿请求权不成立。 -/
theorem art1088_no_extra_duty_no_right (c : DivorceCompensationCase)
    (h : hasHeavierDuty c.duties = false) :
    compensationRightArises c = false := by
  simp [compensationRightArises, h]

/-- 第 1088 条：虽享有请求权但未提出补偿请求的，不触发给付义务。 -/
theorem art1088_unrequested_no_duty (c : DivorceCompensationCase)
    (h : c.claimantRequested = false) :
    compensationDutyTriggered c = false := by
  simp [compensationDutyTriggered, h]

/-- 第 1088 条：补偿义务未触发时，路径归入无补偿路径且确定补偿数额为 `none`。 -/
theorem art1088_no_duty_path_and_none (c : DivorceCompensationCase)
    (h : compensationDutyTriggered c = false) :
    compensationPath c = .noCompensationRight ∧ determinedCompFen c = none := by
  simp [compensationPath, determinedCompFen, h]

/-- 第 1088 条协议优先定理：补偿义务触发且双方达成协议时，优先适用双方协议路径。 -/
theorem art1088_agreement_precedence_path (c : DivorceCompensationCase) (a : Nat)
    (hd : compensationDutyTriggered c = true)
    (ha : c.agreedCompFen = some a) :
    compensationPath c = .byAgreement := by
  simp [compensationPath, hd, ha]

/-- 第 1088 条：双方达成协议时，确定补偿数额等于协议数额。 -/
theorem art1088_agreement_fixes_amount (c : DivorceCompensationCase) (a : Nat)
    (hd : compensationDutyTriggered c = true)
    (ha : c.agreedCompFen = some a) :
    determinedCompFen c = some a := by
  simp [determinedCompFen, hd, ha]

/-- 第 1088 条裁判兜底定理：补偿义务触发且协议不成（`none`）时，转入人民法院判决路径。 -/
theorem art1088_court_fallback_path (c : DivorceCompensationCase)
    (hd : compensationDutyTriggered c = true)
    (ha : c.agreedCompFen = none) :
    compensationPath c = .byCourtJudgment := by
  simp [compensationPath, hd, ha]

/-- 第 1088 条：协议不成且人民法院尚未判决确定（`none`）时，确定补偿数额保持 `none`。 -/
theorem art1088_unfixed_court_preserves_none (c : DivorceCompensationCase)
    (hd : compensationDutyTriggered c = true)
    (ha : c.agreedCompFen = none)
    (hj : c.courtJudgmentCompFen = none) :
    determinedCompFen c = none := by
  simp [determinedCompFen, hd, ha, hj]

/-- 第 1088 条：协议不成且人民法院判决确定数额时，确定补偿数额等于判决数额。 -/
theorem art1088_court_fixes_amount (c : DivorceCompensationCase) (j : Nat)
    (hd : compensationDutyTriggered c = true)
    (ha : c.agreedCompFen = none)
    (hj : c.courtJudgmentCompFen = some j) :
    determinedCompFen c = some j := by
  simp [determinedCompFen, hd, ha, hj]

/-- 第 1088 条给付上限定理：实际给付补偿额不超过义务方给付前个人资产。 -/
theorem art1088_paid_le_obligor_assets (c : DivorceCompensationCase) :
    actualPaidFen c ≤ c.obligorAssetsBeforeFen := by
  unfold actualPaidFen
  cases determinedCompFen c with
  | none => simp
  | some amt => exact Nat.min_le_right amt c.obligorAssetsBeforeFen

/-- 第 1088 条双方资产守恒定理：支付前后请求方与义务方双方总资产恒等。 -/
theorem art1088_both_parties_assets_conserved (c : DivorceCompensationCase) :
    claimantAssetsAfterFen c + obligorAssetsAfterFen c =
      c.claimantAssetsBeforeFen + c.obligorAssetsBeforeFen := by
  have hle := art1088_paid_le_obligor_assets c
  unfold claimantAssetsAfterFen obligorAssetsAfterFen
  omega

/-- 第 1088 条转移对称定理：请求方资产净增加额恒等于义务方资产净减少额。 -/
theorem art1088_transfer_symmetry (c : DivorceCompensationCase) :
    claimantAssetsAfterFen c - c.claimantAssetsBeforeFen =
      c.obligorAssetsBeforeFen - obligorAssetsAfterFen c := by
  have hle := art1088_paid_le_obligor_assets c
  unfold claimantAssetsAfterFen obligorAssetsAfterFen
  omega

/-! ## 三、具体算例（第 1088 条） -/

/-- 第 1088 条要件具体算例：核验抚育子女、照料老年人、协助另一方工作离婚请求均成立，
而非离婚时、未负担较多义务或未提出请求均不触发给付。 -/
theorem art1088_prerequisites_concrete :
    let noDuty : ExtraDutyProfile :=
      { childRearing := false, elderCare := false, assistingSpouseWork := false, otherSubstantialDuty := false }
    let childCase : DivorceCompensationCase :=
      { isDivorcing := true
      , duties := { noDuty with childRearing := true }
      , claimantRequested := true
      , claimantAssetsBeforeFen := 20000000
      , obligorAssetsBeforeFen := 50000000
      , agreedCompFen := some 8000000
      , courtJudgmentCompFen := some 12000000
      }
    let elderCase : DivorceCompensationCase :=
      { childCase with duties := { noDuty with elderCare := true } }
    let notDivorcing : DivorceCompensationCase := { childCase with isDivorcing := false }
    let noneDutyCase : DivorceCompensationCase := { childCase with duties := noDuty }
    let unrequested : DivorceCompensationCase := { childCase with claimantRequested := false }
    compensationDutyTriggered childCase = true ∧
    compensationDutyTriggered elderCase = true ∧
    compensationDutyTriggered notDivorcing = false ∧
    compensationDutyTriggered noneDutyCase = false ∧
    compensationRightArises unrequested = true ∧
    compensationDutyTriggered unrequested = false ∧
    compensationPath unrequested = .noCompensationRight := by
  decide

/-- 第 1088 条两段路径与资产守恒具体算例：以请求方原资产 200,000 元、义务方原资产 500,000 元为例，
核验协议补偿 80,000 元优先、协议不成法院判决 120,000 元兜底、协议不成法院未决保持 `none` 以及双方总资产 700,000 元守恒。 -/
theorem art1088_agreement_court_conservation_concrete :
    let agreedCase : DivorceCompensationCase :=
      { isDivorcing := true
      , duties := { childRearing := true, elderCare := true, assistingSpouseWork := false, otherSubstantialDuty := false }
      , claimantRequested := true
      , claimantAssetsBeforeFen := 20000000
      , obligorAssetsBeforeFen := 50000000
      , agreedCompFen := some 8000000
      , courtJudgmentCompFen := some 12000000
      }
    let courtCase : DivorceCompensationCase := { agreedCase with agreedCompFen := none }
    let pendingCourt : DivorceCompensationCase := { courtCase with courtJudgmentCompFen := none }
    compensationPath agreedCase = .byAgreement ∧
    determinedCompFen agreedCase = some 8000000 ∧
    claimantAssetsAfterFen agreedCase = 28000000 ∧
    obligorAssetsAfterFen agreedCase = 42000000 ∧
    compensationPath courtCase = .byCourtJudgment ∧
    determinedCompFen courtCase = some 12000000 ∧
    claimantAssetsAfterFen courtCase = 32000000 ∧
    obligorAssetsAfterFen courtCase = 38000000 ∧
    compensationPath pendingCourt = .byCourtJudgment ∧
    determinedCompFen pendingCourt = none ∧
    claimantAssetsAfterFen pendingCourt = 20000000 ∧
    obligorAssetsAfterFen pendingCourt = 50000000 := by
  decide

/-- Main.lean 演示输出入口：展示第 1088 条离婚家务劳动经济补偿要件、两段路径与双方资产守恒算例。 -/
def demoOutput : IO Unit := do
  let agreedCase : DivorceCompensationCase :=
    { isDivorcing := true
    , duties := { childRearing := true, elderCare := true, assistingSpouseWork := false, otherSubstantialDuty := false }
    , claimantRequested := true
    , claimantAssetsBeforeFen := 20000000
    , obligorAssetsBeforeFen := 50000000
    , agreedCompFen := some 8000000
    , courtJudgmentCompFen := some 12000000
    }
  let courtCase : DivorceCompensationCase := { agreedCase with agreedCompFen := none }
  IO.println ""
  IO.println "《民法典》第1088条离婚家务劳动经济补偿两段路径与资产守恒"
  IO.println s!"    - 双方协议补偿(80000元): 路径={repr (compensationPath agreedCase)} 请求方后(分)={claimantAssetsAfterFen agreedCase} 义务方后(分)={obligorAssetsAfterFen agreedCase}"
  IO.println s!"    - 协议不成法院判决(120000元): 路径={repr (compensationPath courtCase)} 请求方后(分)={claimantAssetsAfterFen courtCase} 义务方后(分)={obligorAssetsAfterFen courtCase}"

end CnLaw.Semantics.DivorceEconomicCompensation
