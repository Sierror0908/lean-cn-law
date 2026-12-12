import Init

/-!
# CnLaw.Semantics.DivorceEconomicAid — 《民法典》第 1090 条离婚经济帮助构成要件、协议优先与财产守恒语义建模

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）婚姻家庭编
第一千零九十条（语料 `corpus/civil_code_family.md` 第 235 行），对离婚经济帮助的双重前提要件、
协议优先与法院判决补充路径以及帮扶数额的财产守恒关系进行 Lean 4 正面核验。语料汉字条号在本模块
注释中以阿拉伯数字第 1090 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；双方协议数额与法院判决数额均以
`Option Nat` 承载（`none` 表示协议不成或尚未判决确定，不静默归零）。

1. **离婚经济帮助的双重前提要件**（第 1090 条）：“离婚时，如果一方生活困难，有负担能力的另一方应当给予适当帮助。”
   经证明经济帮助义务成立，当且仅当处于离婚时、请求方生活困难且另一方有负担能力三项要件同时具备
   （`art1090_duty_iff`、`art1090_dual_prerequisites_sufficient`）；非离婚时、请求方未陷于生活困难或者另一方无负担能力的，
   经济帮助义务均不成立（`art1090_not_divorcing_no_duty`、`art1090_no_hardship_no_duty`、
   `art1090_no_capacity_no_duty`、`art1090_duty_exhaustive`）。

2. **协议优先与人民法院判决补充路径**（第 1090 条）：“具体办法由双方协议；协议不成的，由人民法院判决。”
   经证明帮助义务不成立时，路径归入无帮助义务且有效帮扶数额恒为 `none`（`art1090_no_duty_path`、
   `art1090_no_duty_yields_none`）；帮助义务成立且双方达成协议时，优先适用协议路径并按协议数额确定
   （`art1090_agreement_precedence_path`、`art1090_agreement_fixes_amount`）；协议不成时转入人民法院判决路径，
   在法院尚未判决确定具体数额时保持 `none` 而不静默归零（`art1090_court_fallback_path`、
   `art1090_unfixed_judgment_preserved_none`、`art1090_court_fixes_amount`）。

3. **帮扶数额与可支配财产守恒**（第 1090 条）：无论采用协议路径还是法院判决路径，实际给付的经济帮助数额
   恒不超过义务方可供支配财产总额，且实际给付数额与义务方剩余可支配财产之和恒等于义务方原可支配财产总额
   （`art1090_aid_le_disposable`、`art1090_fen_conserved`）。

4. **具体算例**（第 1090 条）：以有负担能力一方可支配财产 100,000 元（10,000,000 分）为例，离婚时请求方生活困难且
   另一方有负担能力，双方协议帮助 20,000 元（2,000,000 分）时，适用协议路径、给付 2,000,000 分、剩余 8,000,000 分；
   若请求方无生活困难或另一方无负担能力，则无帮助义务且剩余仍为 10,000,000 分；协议不成而法院判决 30,000 元（3,000,000 分）
   时，适用法院判决路径、给付 3,000,000 分、剩余 7,000,000 分；协议不成且法院尚未判决确定（`none`）时，有效数额保持 `none`
   （`art1090_prerequisites_concrete`、`art1090_agreement_vs_court_concrete`）。

建模边界：本模块不建模生活困难的个案认定标准、负担能力的财产与收入评估规则、适当帮助的具体数额裁量及一次性给付或分期给付方式，
亦不建模房屋居住权等非金钱帮助形式——上述裁量事实由审理者认定。本模块与同批 `DivorceDamagesList`（第 1091 条离婚损害赔偿，
属过错责任）分工明确：第 1090 条不以对方过错为要件，属于无过错离婚经济帮助；同时与既有 `DivorceRegistration.lean`
（第 1076–1078 条登记离婚）、`DivorceCoolingOff.lean`（第 1077 条离婚冷静期）、`DivorceLitigation.lean`
（第 1079–1082 条诉讼离婚）、`SpousalProperty.lean`（第 1062、1063、1065 条夫妻财产）、`SpousalJointDebt.lean`
（第 1064 条夫妻共同债务）及同批 `HiddenCommonPropertyPenalty`（第 1092 条）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.DivorceEconomicAid

/-! ## 一、离婚经济帮助要件与确定路径（第 1090 条） -/

/-- 第 1090 条：“具体办法由双方协议；协议不成的，由人民法院判决。”
经济帮助具体办法的法定确定路径。 -/
inductive AidDeterminationPath where
  | byAgreement
  | byCourtJudgment
  | noAidDuty
  deriving Repr, DecidableEq

/-- 第 1090 条：离婚经济帮助案件输入——是否处于离婚时、请求方是否生活困难、
另一方是否有负担能力、义务方可支配财产总额（单位：分）、双方协议帮扶数额（单位：分，`none` 表示协议不成）
以及人民法院判决帮扶数额（单位：分，`none` 表示尚未判决确定）。 -/
structure DivorceEconomicAidCase where
  isDivorcing : Bool
  claimantInHardship : Bool
  otherHasCapacity : Bool
  obligorDisposableFen : Nat
  agreedAidFen : Option Nat
  courtJudgmentAidFen : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1090 条：“离婚时，如果一方生活困难，有负担能力的另一方应当给予适当帮助。”
判定经济帮助法定义务是否成立。 -/
def aidDutyArises (c : DivorceEconomicAidCase) : Bool :=
  c.isDivorcing && c.claimantInHardship && c.otherHasCapacity

/-- 第 1090 条：判定经济帮助具体办法的确定路径（无帮助义务、双方协议优先、协议不成由人民法院判决）。 -/
def determinationPath (c : DivorceEconomicAidCase) : AidDeterminationPath :=
  if !aidDutyArises c then
    .noAidDuty
  else
    match c.agreedAidFen with
    | some _ => .byAgreement
    | none => .byCourtJudgment

/-- 第 1090 条：确定有效的经济帮助数额（单位：分，`Option Nat` 承载；以义务方可支配财产总额为限，
义务不成立或协议不成且法院尚未判决确定时返回 `none`，不静默归零）。 -/
def effectiveAidFen (c : DivorceEconomicAidCase) : Option Nat :=
  if !aidDutyArises c then
    none
  else
    match c.agreedAidFen with
    | some amt => some (Nat.min amt c.obligorDisposableFen)
    | none =>
      match c.courtJudgmentAidFen with
      | some amt => some (Nat.min amt c.obligorDisposableFen)
      | none => none

/-- 第 1090 条：已确定的实际给付经济帮助数额（单位：分；未确定时实付为 0）。 -/
def aidFen (c : DivorceEconomicAidCase) : Nat :=
  match effectiveAidFen c with
  | some amt => amt
  | none => 0

/-- 第 1090 条：扣除已确定经济帮助数额后义务方剩余可支配财产（单位：分）。 -/
def remainingDisposableFen (c : DivorceEconomicAidCase) : Nat :=
  c.obligorDisposableFen - aidFen c

/-! ## 二、双重前提要件与全称充要定理（第 1090 条） -/

/-- 第 1090 条全称充要条件：离婚经济帮助义务成立，当且仅当处于离婚时、一方生活困难且另一方有负担能力。 -/
theorem art1090_duty_iff (c : DivorceEconomicAidCase) :
    aidDutyArises c = true ↔
      c.isDivorcing = true ∧ c.claimantInHardship = true ∧ c.otherHasCapacity = true := by
  obtain ⟨d, h, cap, disp, ag, ct⟩ := c
  cases d <;> cases h <;> cases cap <;> simp [aidDutyArises]

/-- 第 1090 条：非处于离婚时，不产生本条离婚经济帮助义务。 -/
theorem art1090_not_divorcing_no_duty (h cap : Bool) (disp : Nat) (ag ct : Option Nat) :
    aidDutyArises
      { isDivorcing := false
      , claimantInHardship := h
      , otherHasCapacity := cap
      , obligorDisposableFen := disp
      , agreedAidFen := ag
      , courtJudgmentAidFen := ct
      } = false := by
  simp [aidDutyArises]

/-- 第 1090 条：请求方未陷于生活困难时，另一方不负离婚经济帮助义务。 -/
theorem art1090_no_hardship_no_duty (d cap : Bool) (disp : Nat) (ag ct : Option Nat) :
    aidDutyArises
      { isDivorcing := d
      , claimantInHardship := false
      , otherHasCapacity := cap
      , obligorDisposableFen := disp
      , agreedAidFen := ag
      , courtJudgmentAidFen := ct
      } = false := by
  simp [aidDutyArises]

/-- 第 1090 条：另一方不具有负担能力时，不负离婚经济帮助义务。 -/
theorem art1090_no_capacity_no_duty (d h : Bool) (disp : Nat) (ag ct : Option Nat) :
    aidDutyArises
      { isDivorcing := d
      , claimantInHardship := h
      , otherHasCapacity := false
      , obligorDisposableFen := disp
      , agreedAidFen := ag
      , courtJudgmentAidFen := ct
      } = false := by
  simp [aidDutyArises]

/-- 第 1090 条：离婚时请求方生活困难且另一方有负担能力的，经济帮助义务必然成立。 -/
theorem art1090_dual_prerequisites_sufficient (disp : Nat) (ag ct : Option Nat) :
    aidDutyArises
      { isDivorcing := true
      , claimantInHardship := true
      , otherHasCapacity := true
      , obligorDisposableFen := disp
      , agreedAidFen := ag
      , courtJudgmentAidFen := ct
      } = true := by
  rfl

/-- 第 1090 条两态穷尽性：任意案件中，要么三项构成要件齐备而帮助义务成立，
要么至少欠缺一项要件而帮助义务不成立。 -/
theorem art1090_duty_exhaustive (c : DivorceEconomicAidCase) :
    (aidDutyArises c = true ∧
      c.isDivorcing = true ∧ c.claimantInHardship = true ∧ c.otherHasCapacity = true) ∨
    (aidDutyArises c = false ∧
      (c.isDivorcing = false ∨ c.claimantInHardship = false ∨ c.otherHasCapacity = false)) := by
  obtain ⟨d, h, cap, disp, ag, ct⟩ := c
  cases d <;> cases h <;> cases cap <;> simp [aidDutyArises]

/-! ## 三、协议优先、法院判决补充与 `Option Nat` 数额核验（第 1090 条） -/

/-- 第 1090 条：帮助义务不成立时，确定路径恒为无帮助义务。 -/
theorem art1090_no_duty_path (c : DivorceEconomicAidCase) (h : aidDutyArises c = false) :
    determinationPath c = .noAidDuty := by
  simp [determinationPath, h]

/-- 第 1090 条：帮助义务成立且双方达成协议时，优先适用双方协议路径。 -/
theorem art1090_agreement_precedence_path (c : DivorceEconomicAidCase) (amt : Nat)
    (hDuty : aidDutyArises c = true) (hAg : c.agreedAidFen = some amt) :
    determinationPath c = .byAgreement := by
  simp [determinationPath, hDuty, hAg]

/-- 第 1090 条：帮助义务成立但双方协议不成（`none`）时，转入人民法院判决路径。 -/
theorem art1090_court_fallback_path (c : DivorceEconomicAidCase)
    (hDuty : aidDutyArises c = true) (hNoAg : c.agreedAidFen = none) :
    determinationPath c = .byCourtJudgment := by
  simp [determinationPath, hDuty, hNoAg]

/-- 第 1090 条：帮助义务不成立时，有效经济帮助数额恒为 `none`。 -/
theorem art1090_no_duty_yields_none (c : DivorceEconomicAidCase) (h : aidDutyArises c = false) :
    effectiveAidFen c = none := by
  simp [effectiveAidFen, h]

/-- 第 1090 条：双方协议不成且法院尚未判决确定具体数额（`none`）时，有效帮扶数额保持 `none`，不静默归零。 -/
theorem art1090_unfixed_judgment_preserved_none (c : DivorceEconomicAidCase)
    (hNoAg : c.agreedAidFen = none) (hNoCt : c.courtJudgmentAidFen = none) :
    effectiveAidFen c = none := by
  unfold effectiveAidFen
  cases h : aidDutyArises c <;> simp [hNoAg, hNoCt]

/-- 第 1090 条：帮助义务成立且双方协议数额不超过义务方可支配财产的，按协议数额生效（不因法院另行拟定数额而改变）。 -/
theorem art1090_agreement_fixes_amount (c : DivorceEconomicAidCase) (amt : Nat)
    (hDuty : aidDutyArises c = true) (hAg : c.agreedAidFen = some amt)
    (hLe : amt ≤ c.obligorDisposableFen) :
    effectiveAidFen c = some amt := by
  simp [effectiveAidFen, hDuty, hAg, Nat.min_eq_left hLe]

/-- 第 1090 条：帮助义务成立、协议不成且法院判决数额不超过义务方可支配财产的，按法院判决数额生效。 -/
theorem art1090_court_fixes_amount (c : DivorceEconomicAidCase) (amt : Nat)
    (hDuty : aidDutyArises c = true) (hNoAg : c.agreedAidFen = none)
    (hCt : c.courtJudgmentAidFen = some amt) (hLe : amt ≤ c.obligorDisposableFen) :
    effectiveAidFen c = some amt := by
  simp [effectiveAidFen, hDuty, hNoAg, hCt, Nat.min_eq_left hLe]

/-! ## 四、帮扶数额上限与财产守恒（第 1090 条） -/

/-- 第 1090 条：实际给付的经济帮助数额恒不超过义务方可支配财产总额。 -/
theorem art1090_aid_le_disposable (c : DivorceEconomicAidCase) :
    aidFen c ≤ c.obligorDisposableFen := by
  unfold aidFen effectiveAidFen
  cases hDuty : aidDutyArises c
  · simp
  · cases hAg : c.agreedAidFen with
    | some amt =>
      simp
      exact Nat.min_le_right amt c.obligorDisposableFen
    | none =>
      cases hCt : c.courtJudgmentAidFen with
      | none => simp
      | some amt =>
        simp
        exact Nat.min_le_right amt c.obligorDisposableFen

/-- 第 1090 条财产守恒定理：实际给付的经济帮助数额与义务方剩余可支配财产之和，
恒等于义务方原可支配财产总额。 -/
theorem art1090_fen_conserved (c : DivorceEconomicAidCase) :
    aidFen c + remainingDisposableFen c = c.obligorDisposableFen := by
  have hLe := art1090_aid_le_disposable c
  unfold remainingDisposableFen
  omega

/-! ## 五、具体算例核验（第 1090 条） -/

/-- 第 1090 条具体算例（一）：义务方可支配财产 100,000 元（10,000,000 分），协议帮扶 20,000 元（2,000,000 分）；
要件齐备时义务成立、给付 2,000,000 分、剩余 8,000,000 分；欠缺生活困难、负担能力或非离婚时，均无帮助义务且剩余仍为 10,000,000 分。 -/
theorem art1090_prerequisites_concrete :
    let base : DivorceEconomicAidCase :=
      { isDivorcing := true
      , claimantInHardship := true
      , otherHasCapacity := true
      , obligorDisposableFen := 10000000
      , agreedAidFen := some 2000000
      , courtJudgmentAidFen := none
      }
    let noHardship : DivorceEconomicAidCase := { base with claimantInHardship := false }
    let noCapacity : DivorceEconomicAidCase := { base with otherHasCapacity := false }
    let notDivorcing : DivorceEconomicAidCase := { base with isDivorcing := false }
    aidDutyArises base = true ∧
    determinationPath base = .byAgreement ∧
    effectiveAidFen base = some 2000000 ∧
    remainingDisposableFen base = 8000000 ∧
    aidDutyArises noHardship = false ∧
    determinationPath noHardship = .noAidDuty ∧
    effectiveAidFen noHardship = none ∧
    remainingDisposableFen noHardship = 10000000 ∧
    aidDutyArises noCapacity = false ∧
    effectiveAidFen noCapacity = none ∧
    aidDutyArises notDivorcing = false ∧
    effectiveAidFen notDivorcing = none := by
  decide

/-- 第 1090 条具体算例（二）：核验协议优先于法院判决、协议不成转由法院判决（30,000 元即 3,000,000 分）
以及协议不成且法院尚未判决（`none`）时保持 `none` 不静默归零。 -/
theorem art1090_agreement_vs_court_concrete :
    let agreedOverrides : DivorceEconomicAidCase :=
      { isDivorcing := true
      , claimantInHardship := true
      , otherHasCapacity := true
      , obligorDisposableFen := 10000000
      , agreedAidFen := some 2000000
      , courtJudgmentAidFen := some 3000000
      }
    let courtDecides : DivorceEconomicAidCase :=
      { agreedOverrides with agreedAidFen := none }
    let pendingCourt : DivorceEconomicAidCase :=
      { courtDecides with courtJudgmentAidFen := none }
    determinationPath agreedOverrides = .byAgreement ∧
    effectiveAidFen agreedOverrides = some 2000000 ∧
    remainingDisposableFen agreedOverrides = 8000000 ∧
    determinationPath courtDecides = .byCourtJudgment ∧
    effectiveAidFen courtDecides = some 3000000 ∧
    remainingDisposableFen courtDecides = 7000000 ∧
    determinationPath pendingCourt = .byCourtJudgment ∧
    effectiveAidFen pendingCourt = none ∧
    remainingDisposableFen pendingCourt = 10000000 := by
  decide

/-- Main.lean 演示输出入口：展示第 1090 条离婚经济帮助双重前提、协议优先与法院判决路径及财产守恒算例。 -/
def demoOutput : IO Unit := do
  let agreedCase : DivorceEconomicAidCase :=
    { isDivorcing := true
    , claimantInHardship := true
    , otherHasCapacity := true
    , obligorDisposableFen := 10000000
    , agreedAidFen := some 2000000
    , courtJudgmentAidFen := some 3000000
    }
  let courtCase : DivorceEconomicAidCase := { agreedCase with agreedAidFen := none }
  let noCapacity : DivorceEconomicAidCase := { agreedCase with otherHasCapacity := false }
  IO.println ""
  IO.println "《民法典》第1090条离婚经济帮助要件与协议优先规则"
  IO.println s!"    - 协议帮扶(可支配100000元/协议20000元): 路径={repr (determinationPath agreedCase)} 帮扶(分)={aidFen agreedCase} 剩余(分)={remainingDisposableFen agreedCase}"
  IO.println s!"    - 协议不成法院判决(30000元): 路径={repr (determinationPath courtCase)} 帮扶(分)={aidFen courtCase} 剩余(分)={remainingDisposableFen courtCase}"
  IO.println s!"    - 另一方无负担能力: 义务成立={repr (aidDutyArises noCapacity)} 有效数额={repr (effectiveAidFen noCapacity)}"

end CnLaw.Semantics.DivorceEconomicAid
