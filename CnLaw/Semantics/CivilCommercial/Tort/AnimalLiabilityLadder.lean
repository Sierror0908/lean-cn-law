import Init

/-!
# CnLaw.Semantics.AnimalLiabilityLadder — 《民法典》饲养动物致害三层归责体系语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）侵权责任编
第九章第一千二百四十五条、第一千二百四十六条、第一千二百四十七条（语料 `corpus/civil_code_tort.md`
第 255–259 行），对一般饲养动物致害、违反管理规定未采取安全措施致害及禁止饲养的危险动物致害
三层归责体系及其减免事由单调收紧规律进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字
第 1245 条、第 1246 条、第 1247 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；被侵权人总损失与法院酌定减免数额均以
`Option Nat` 承载（`none` 表示尚未核定具体数额，不静默归零）。

1. **三层归责体系与序位守恒**（第 1245 条、第 1246 条、第 1247 条）：《民法典》依据饲养合规程度与
   动物危险程度，区分一般饲养动物致害（第 1245 条）、违反管理规定未采取安全措施致害（第 1246 条）与
   禁止饲养的烈性犬等危险动物致害（第 1247 条）三层归责类型。经证明三层类型编号覆盖 0 至 2 且彼此互斥
   （`art1245_to_1247_three_tiers_conserved`）。

2. **被侵权人过错与举证前提**（第 1245 条、第 1246 条、第 1247 条）：
   - 第 1245 条：“饲养的动物造成他人损害的，动物饲养人或者管理人应当承担侵权责任；但是，能够证明损害是因被侵权人故意或者重大过失造成的，可以不承担或者减轻责任。”
     经证明仅当动物饲养人或管理人能够证明损害系因被侵权人故意或重大过失造成时，方可不承担或减轻责任
     （`art1245_general_proven_intent_or_gross_exempt_or_mitigated`）；不能证明或被侵权人无该等过错的，
     仍应承担全部侵权责任（`art1245_general_unproven_or_no_fault_strict`）。
   - 第 1246 条：“违反管理规定，未对动物采取安全措施造成他人损害的，动物饲养人或者管理人应当承担侵权责任；但是，能够证明损害是因被侵权人故意造成的，可以减轻责任。”
     经证明仅当能够证明被侵权人故意时，方可减轻责任且不得免除（`art1246_safety_violation_proven_intent_mitigated_only`、
     `art1246_mitigated_only_preserves_positive_liability`）；即便能够证明被侵权人具有重大过失，亦不得减免
     （`art1246_safety_violation_gross_negligence_no_relief`）。
   - 第 1247 条：“禁止饲养的烈性犬等危险动物造成他人损害的，动物饲养人或者管理人应当承担侵权责任。”
     经证明无论被侵权人是否存在故意或重大过失，也无论是否举证，饲养人或管理人均无条件承担全部侵权责任
     （`art1247_prohibited_dangerous_unconditional_strict`、`art1247_prohibited_full_loss_payable`）。

3. **三层责任严格单调递增与金额守恒**（第 1245 条至第 1247 条）：在相同被侵权人过错与举证条件下，
   责任严厉程度随归责层级升高单调递增（`art1245_to_1247_tier_monotonicity`）；在能够证明被侵权人故意时，
   三层责任呈严格递增分化（`art1245_to_1247_strict_three_tier_separation_on_proven_intent`）；
   在能够证明被侵权人重大过失时，第 1245 条与第 1246 条发生明显分化（`art1245_to_1246_strict_separation_on_proven_gross`）；
   未完成举证时，三层统一归入全额责任（`art1245_to_1247_unproven_collapses_to_strict`）。
   在总损失与减免额核定后，减免额与饲养人或管理人实际应赔额之和恒等于总损失（`art1245_to_1247_loss_conservation`），
   总损失未核定时保持 `none`（`art1245_to_1247_unspecified_loss_preserved_none`）。

4. **具体算例**（第 1245 条至第 1247 条）：以被侵权人总损失 100,000 元（10,000,000 分）为例：
   - 能够证明被侵权人故意时：第 1245 条一般饲养动物最高可减免至全免（实赔 0 元）；第 1246 条未采取安全措施
     仅可减轻责任不得全免（主张全免时最多减免 9,999,999 分、至少须赔 1 分；酌定减轻 40% 时实赔 60,000 元）；
     第 1247 条禁养烈性犬不得减免，仍须全额赔偿 100,000 元（`art1245_to_1247_three_tiers_intent_concrete`）。
   - 能够证明被侵权人重大过失（酌定减轻 50,000 元）时：第 1245 条实赔 50,000 元，第 1246 条不得减免而须实赔
     100,000 元——仅因未采取安全措施，同一重大过失情形下多赔 50,000 元；若饲养人未能举证被侵权人故意，
     第 1245 条亦须全赔 100,000 元；总损失未核定（`none`）时保持 `none`（`art1245_to_1247_gross_and_none_concrete`）。

建模边界：本模块不建模“违反管理规定”“未对动物采取安全措施”“禁止饲养的烈性犬等危险动物”的行政规范目录
与事实认定，不建模“被侵权人故意”与“重大过失”的司法证明标准及减轻比例的具体自由裁量，亦不建模动物园动物致害
（第 1248 条）、遗弃或逃逸动物致害（第 1249 条）及第三人过错追偿（第 1250 条）——上述裁量事实由审理者认定。
与既有 `LiabilityBoundaries.lean`（第 1176、1198、1217 条）、`MultipleTortfeasors.lean`（第 1168、1170–1172 条）
及 `TrafficCompensationOrder.lean`（第 1213、1217 条）条文不重叠、分工互补；与同批 `HighAltitudeThrowingLayers`
（第 1254 条高空抛物与坠物）分工互补。
-/

namespace CnLaw.Semantics.AnimalLiabilityLadder

/-! ## 一、饲养动物致害三层归责类型与过错要件（第 1245 条、第 1246 条、第 1247 条） -/

/-- 第 1245 条至第 1247 条：饲养动物致害的三层归责类型。 -/
inductive AnimalTier where
  | general
  | safetyViolation
  | prohibitedDangerous
  deriving Repr, DecidableEq

/-- 第 1245 条、第 1246 条：被侵权人过错程度（无过错或一般过失、重大过失、故意）。 -/
inductive VictimFault where
  | none
  | grossNegligence
  | intent
  deriving Repr, DecidableEq

/-- 第 1245 条至第 1247 条：动物饲养人或者管理人的法定责任效果。 -/
inductive LiabilityEffect where
  | exemptOrMitigated
  | mitigatedOnly
  | strictFull
  deriving Repr, DecidableEq

/-- 三层归责类型的法定严格程度序位（0：一般饲养；1：未采取安全措施；2：禁止饲养的危险动物）。 -/
def tierRank (t : AnimalTier) : Nat :=
  match t with
  | .general => 0
  | .safetyViolation => 1
  | .prohibitedDangerous => 2

/-- 法定责任效果的严厉程度序位（0：可不承担或者减轻责任；1：仅可减轻责任；2：无条件承担全部侵权责任）。 -/
def liabilitySeverity (e : LiabilityEffect) : Nat :=
  match e with
  | .exemptOrMitigated => 0
  | .mitigatedOnly => 1
  | .strictFull => 2

/-- 三层归责类型的完整列表。 -/
def allAnimalTiers : List AnimalTier :=
  [.general, .safetyViolation, .prohibitedDangerous]

/-- 第 1245 条至第 1247 条：三层归责类型总数为 3，序位覆盖 0 至 2 且彼此互斥。 -/
theorem art1245_to_1247_three_tiers_conserved :
    allAnimalTiers.length = 3 ∧
    allAnimalTiers.map tierRank = [0, 1, 2] := by
  decide

/-! ## 二、三层归责判定规则与单调性证明（第 1245 条、第 1246 条、第 1247 条） -/

/-- 第 1245 条至第 1247 条：根据归责类型、被侵权人过错程度及饲养人或管理人是否能够证明，
判定动物饲养人或者管理人的法定责任效果。 -/
def evaluateAnimalLiability (tier : AnimalTier) (victimFault : VictimFault) (faultProven : Bool) :
    LiabilityEffect :=
  match tier with
  | .general =>
    if faultProven then
      match victimFault with
      | .intent => .exemptOrMitigated
      | .grossNegligence => .exemptOrMitigated
      | .none => .strictFull
    else
      .strictFull
  | .safetyViolation =>
    if faultProven then
      match victimFault with
      | .intent => .mitigatedOnly
      | .grossNegligence => .strictFull
      | .none => .strictFull
    else
      .strictFull
  | .prohibitedDangerous =>
    .strictFull

/-- 判定法定责任效果是否允许不承担责任（免责）。 -/
def canExempt (e : LiabilityEffect) : Bool :=
  e == .exemptOrMitigated

/-- 判定法定责任效果是否允许减轻责任。 -/
def canMitigate (e : LiabilityEffect) : Bool :=
  e != .strictFull

/-- 第 1245 条：“饲养的动物造成他人损害的，动物饲养人或者管理人应当承担侵权责任；但是，能够证明损害是因被侵权人故意或者重大过失造成的，可以不承担或者减轻责任。”
一般饲养动物致害且能够证明被侵权人故意或重大过失时，可以不承担或者减轻责任。 -/
theorem art1245_general_proven_intent_or_gross_exempt_or_mitigated (vf : VictimFault)
    (h : vf = .intent ∨ vf = .grossNegligence) :
    evaluateAnimalLiability .general vf true = .exemptOrMitigated := by
  rcases h with rfl | rfl <;> rfl

/-- 第 1245 条：一般饲养动物致害，饲养人或者管理人未能证明被侵权人故意或重大过失，
或者被侵权人无该等过错的，应当承担全部侵权责任。 -/
theorem art1245_general_unproven_or_no_fault_strict (vf : VictimFault) (proven : Bool)
    (h : proven = false ∨ vf = .none) :
    evaluateAnimalLiability .general vf proven = .strictFull := by
  rcases h with rfl | rfl
  · rfl
  · cases proven <;> rfl

/-- 第 1246 条：“违反管理规定，未对动物采取安全措施造成他人损害的，动物饲养人或者管理人应当承担侵权责任；但是，能够证明损害是因被侵权人故意造成的，可以减轻责任。”
违反管理规定未采取安全措施且能够证明被侵权人故意的，仅可减轻责任，不得免除责任。 -/
theorem art1246_safety_violation_proven_intent_mitigated_only :
    evaluateAnimalLiability .safetyViolation .intent true = .mitigatedOnly ∧
    canMitigate (evaluateAnimalLiability .safetyViolation .intent true) = true ∧
    canExempt (evaluateAnimalLiability .safetyViolation .intent true) = false := by
  decide

/-- 第 1246 条：违反管理规定未采取安全措施造成他人损害的，即便能够证明被侵权人有重大过失，
动物饲养人或者管理人亦不得免除或者减轻责任。 -/
theorem art1246_safety_violation_gross_negligence_no_relief (proven : Bool) :
    evaluateAnimalLiability .safetyViolation .grossNegligence proven = .strictFull := by
  cases proven <;> rfl

/-- 第 1247 条：“禁止饲养的烈性犬等危险动物造成他人损害的，动物饲养人或者管理人应当承担侵权责任。”
禁止饲养的危险动物致害的，无论被侵权人过错程度与举证状态如何，均无条件承担全部侵权责任，不得免除亦不得减轻。 -/
theorem art1247_prohibited_dangerous_unconditional_strict (vf : VictimFault) (proven : Bool) :
    evaluateAnimalLiability .prohibitedDangerous vf proven = .strictFull ∧
    canExempt (evaluateAnimalLiability .prohibitedDangerous vf proven) = false ∧
    canMitigate (evaluateAnimalLiability .prohibitedDangerous vf proven) = false := by
  cases vf <;> cases proven <;> decide

/-- 第 1245 条至第 1247 条单调性定理：在相同被侵权人过错与举证状态下，
归责层级越高，动物饲养人或者管理人的法定责任严厉程度单调不减。 -/
theorem art1245_to_1247_tier_monotonicity (t1 t2 : AnimalTier) (vf : VictimFault) (proven : Bool)
    (h : tierRank t1 ≤ tierRank t2) :
    liabilitySeverity (evaluateAnimalLiability t1 vf proven) ≤
      liabilitySeverity (evaluateAnimalLiability t2 vf proven) := by
  cases t1 <;> cases t2 <;> cases vf <;> cases proven <;>
    simp [tierRank, evaluateAnimalLiability, liabilitySeverity] at h ⊢

/-- 第 1245 条至第 1247 条三层严格分化定理：在能够证明损害系因被侵权人故意造成时，
一般饲养（可不承担或减轻）、未采取安全措施（仅可减轻）、禁止饲养危险动物（无条件全责）
三层责任严厉程度严格递增。 -/
theorem art1245_to_1247_strict_three_tier_separation_on_proven_intent :
    liabilitySeverity (evaluateAnimalLiability .general .intent true) <
      liabilitySeverity (evaluateAnimalLiability .safetyViolation .intent true) ∧
    liabilitySeverity (evaluateAnimalLiability .safetyViolation .intent true) <
      liabilitySeverity (evaluateAnimalLiability .prohibitedDangerous .intent true) := by
  decide

/-- 第 1245 条与第 1246 条分化定理：在能够证明被侵权人有重大过失时，
一般饲养动物可不承担或减轻责任，而未采取安全措施则与禁止饲养危险动物同样须承担全部侵权责任。 -/
theorem art1245_to_1246_strict_separation_on_proven_gross :
    liabilitySeverity (evaluateAnimalLiability .general .grossNegligence true) <
      liabilitySeverity (evaluateAnimalLiability .safetyViolation .grossNegligence true) ∧
    evaluateAnimalLiability .safetyViolation .grossNegligence true =
      evaluateAnimalLiability .prohibitedDangerous .grossNegligence true := by
  decide

/-- 第 1245 条至第 1247 条举证后果定理：只要饲养人或者管理人未能完成法定免责或减责事由的举证，
三层归责类型统一承担全部侵权责任。 -/
theorem art1245_to_1247_unproven_collapses_to_strict (t : AnimalTier) (vf : VictimFault) :
    evaluateAnimalLiability t vf false = .strictFull := by
  cases t <;> cases vf <;> rfl

/-! ## 三、赔偿数额守恒与未核定数额分支（`Option Nat`，单位：分） -/

/-- 第 1245 条至第 1247 条：饲养动物致害案件赔偿数额核算输入（金额单位：分，`none` 表示尚未核定）。 -/
structure AnimalDamageCase where
  tier : AnimalTier
  victimFault : VictimFault
  faultProven : Bool
  totalLossFen : Option Nat
  mitigatedShareFen : Option Nat
  deriving Repr, DecidableEq

/-- 计算依法实际可予减免的赔偿数额（单位：分）。
- 总损失未核定（`none`）时保持 `none`；
- 属无条件全责时，减免额恒为 `some 0`；
- 属“可以减轻责任”（第 1246 条）时，未核定减免额保持 `none`，核定时在总损失大于 0 情形下
  最多减免至 `loss - 1` 分（保留至少 1 分责任，区别于免除全部责任）；
- 属“可以不承担或者减轻责任”（第 1245 条）时，未核定减免额保持 `none`，核定时最多减免至全部损失。 -/
def effectiveReductionFen (c : AnimalDamageCase) : Option Nat :=
  match c.totalLossFen with
  | none => none
  | some loss =>
    match evaluateAnimalLiability c.tier c.victimFault c.faultProven with
    | .strictFull => some 0
    | .mitigatedOnly =>
      match c.mitigatedShareFen with
      | none => none
      | some r => some (if loss = 0 then 0 else min r (loss - 1))
    | .exemptOrMitigated =>
      match c.mitigatedShareFen with
      | none => none
      | some r => some (min r loss)

/-- 计算动物饲养人或者管理人实际应承担的赔偿数额（单位：分）。 -/
def keeperPayableFen (c : AnimalDamageCase) : Option Nat :=
  match c.totalLossFen, effectiveReductionFen c with
  | some loss, some red => some (loss - red)
  | _, _ => none

/-- 金额守恒定理（第 1245 条至第 1247 条）：只要总损失与实际减免额均已核定，
实际减免额与饲养人或者管理人实际应赔额之和恒等于被侵权人总损失（精确到分）。 -/
theorem art1245_to_1247_loss_conservation (c : AnimalDamageCase) (loss red pay : Nat)
    (hLoss : c.totalLossFen = some loss)
    (hRed : effectiveReductionFen c = some red)
    (hPay : keeperPayableFen c = some pay) :
    red + pay = loss := by
  have hPayEq : pay = loss - red := by
    simp [keeperPayableFen, hLoss, hRed] at hPay
    exact hPay.symm
  have hRedLe : red ≤ loss := by
    simp only [effectiveReductionFen, hLoss] at hRed
    cases hEval : evaluateAnimalLiability c.tier c.victimFault c.faultProven <;>
      simp [hEval] at hRed
    · cases hMit : c.mitigatedShareFen with
      | none => simp [hMit] at hRed
      | some r =>
        simp [hMit] at hRed
        omega
    · cases hMit : c.mitigatedShareFen with
      | none => simp [hMit] at hRed
      | some r =>
        simp [hMit] at hRed
        split at hRed <;> omega
    · omega
  omega

/-- 未核定损失分支定理：总损失尚未核定（`none`）时，减免额与实际应赔额均保持 `none`，不静默归零。 -/
theorem art1245_to_1247_unspecified_loss_preserved_none (c : AnimalDamageCase)
    (h : c.totalLossFen = none) :
    effectiveReductionFen c = none ∧ keeperPayableFen c = none := by
  simp [effectiveReductionFen, keeperPayableFen, h]

/-- 第 1246 条仅减轻不免除定理：违反管理规定未采取安全措施致害，即使能够证明被侵权人故意，
只要总损失大于 0 且已核定减免额，动物饲养人或者管理人实际应赔额仍恒大于 0，不得全免。 -/
theorem art1246_mitigated_only_preserves_positive_liability (loss r : Nat) (hPos : 0 < loss) :
    ∃ pay, keeperPayableFen
      { tier := .safetyViolation
      , victimFault := .intent
      , faultProven := true
      , totalLossFen := some loss
      , mitigatedShareFen := some r
      } = some pay ∧ 0 < pay := by
  refine ⟨loss - min r (loss - 1), ?_, ?_⟩
  · have hNe : loss ≠ 0 := by omega
    simp [keeperPayableFen, effectiveReductionFen, evaluateAnimalLiability, hNe]
  · omega

/-- 第 1247 条全额赔偿定理：禁止饲养的危险动物造成他人损害且总损失已核定时，
无论被侵权人过错、举证状态及主张减免额如何，减免额恒为 0，应赔额恒等于总损失。 -/
theorem art1247_prohibited_full_loss_payable (vf : VictimFault) (proven : Bool)
    (loss : Nat) (mit : Option Nat) :
    effectiveReductionFen
      { tier := .prohibitedDangerous
      , victimFault := vf
      , faultProven := proven
      , totalLossFen := some loss
      , mitigatedShareFen := mit
      } = some 0 ∧
    keeperPayableFen
      { tier := .prohibitedDangerous
      , victimFault := vf
      , faultProven := proven
      , totalLossFen := some loss
      , mitigatedShareFen := mit
      } = some loss := by
  simp [effectiveReductionFen, keeperPayableFen, evaluateAnimalLiability]

/-! ## 四、具体算例核验（第 1245 条、第 1246 条、第 1247 条） -/

/-- 第 1245 条至第 1247 条具体算例（一）：总损失 100,000 元（10,000,000 分）、
能够证明被侵权人故意时，三层归责下实赔金额的严格分化：
- 第 1245 条一般饲养（主张全免 10,000,000 分）：减免 10,000,000 分，实赔 0 分；
- 第 1246 条未采取安全措施（主张全免时最多减 9,999,999 分、至少实赔 1 分；酌定减轻 40% 即 4,000,000 分时实赔 6,000,000 分）；
- 第 1247 条禁止饲养危险动物（主张全免仍无减免）：减免 0 分，全额实赔 10,000,000 分。 -/
theorem art1245_to_1247_three_tiers_intent_concrete :
    keeperPayableFen
      { tier := .general
      , victimFault := .intent
      , faultProven := true
      , totalLossFen := some 10000000
      , mitigatedShareFen := some 10000000
      } = some 0 ∧
    keeperPayableFen
      { tier := .safetyViolation
      , victimFault := .intent
      , faultProven := true
      , totalLossFen := some 10000000
      , mitigatedShareFen := some 10000000
      } = some 1 ∧
    keeperPayableFen
      { tier := .safetyViolation
      , victimFault := .intent
      , faultProven := true
      , totalLossFen := some 10000000
      , mitigatedShareFen := some 4000000
      } = some 6000000 ∧
    keeperPayableFen
      { tier := .prohibitedDangerous
      , victimFault := .intent
      , faultProven := true
      , totalLossFen := some 10000000
      , mitigatedShareFen := some 10000000
      } = some 10000000 := by
  decide

/-- 第 1245 条至第 1247 条具体算例（二）：总损失 100,000 元（10,000,000 分），
被侵权人重大过失（酌定减轻 50,000 元即 5,000,000 分）、举证不能与未核定损失情形对比：
- 第 1245 条能够证明重大过失：实赔 5,000,000 分（50,000 元）；
- 第 1246 条即便能够证明重大过失：不得减免，实赔 10,000,000 分（100,000 元）；
- 第 1245 条未能证明被侵权人故意：不得减免，实赔 10,000,000 分；
- 总损失未核定（`none`）或允许减免情形下减免额未核定（`none`）：保持 `none` 不静默归零。 -/
theorem art1245_to_1247_gross_and_none_concrete :
    keeperPayableFen
      { tier := .general
      , victimFault := .grossNegligence
      , faultProven := true
      , totalLossFen := some 10000000
      , mitigatedShareFen := some 5000000
      } = some 5000000 ∧
    keeperPayableFen
      { tier := .safetyViolation
      , victimFault := .grossNegligence
      , faultProven := true
      , totalLossFen := some 10000000
      , mitigatedShareFen := some 5000000
      } = some 10000000 ∧
    keeperPayableFen
      { tier := .general
      , victimFault := .intent
      , faultProven := false
      , totalLossFen := some 10000000
      , mitigatedShareFen := some 5000000
      } = some 10000000 ∧
    keeperPayableFen
      { tier := .general
      , victimFault := .intent
      , faultProven := true
      , totalLossFen := none
      , mitigatedShareFen := some 5000000
      } = none ∧
    keeperPayableFen
      { tier := .general
      , victimFault := .intent
      , faultProven := true
      , totalLossFen := some 10000000
      , mitigatedShareFen := none
      } = none := by
  decide

/-- Main.lean 演示输出入口：展示第 1245 条至第 1247 条三层归责体系与 100,000 元损失核算算例。 -/
def demoOutput : IO Unit := do
  let generalIntent : AnimalDamageCase :=
    { tier := .general
    , victimFault := .intent
    , faultProven := true
    , totalLossFen := some 10000000
    , mitigatedShareFen := some 10000000
    }
  let violationIntent : AnimalDamageCase :=
    { generalIntent with tier := .safetyViolation, mitigatedShareFen := some 4000000 }
  let prohibitedIntent : AnimalDamageCase :=
    { generalIntent with tier := .prohibitedDangerous }
  let violationGross : AnimalDamageCase :=
    { generalIntent with
      tier := .safetyViolation
      victimFault := .grossNegligence
      mitigatedShareFen := some 5000000
    }
  IO.println ""
  IO.println "《民法典》第1245-1247条饲养动物致害三层归责体系"
  IO.println s!"    - 100000元损失+举证被侵权人故意: 第1245条实赔(分)={repr (keeperPayableFen generalIntent)} / 第1246条(减40%)={repr (keeperPayableFen violationIntent)} / 第1247条={repr (keeperPayableFen prohibitedIntent)}"
  IO.println s!"    - 第1246条未采取安全措施+被侵权人重大过失: 效果={repr (evaluateAnimalLiability .safetyViolation .grossNegligence true)} 实赔(分)={repr (keeperPayableFen violationGross)}"

end CnLaw.Semantics.AnimalLiabilityLadder
