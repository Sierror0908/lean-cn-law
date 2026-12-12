import Init.Omega

/-!
# CnLaw.Semantics.EcologicalTortConcurrent — 《生态环境侵权解释》数人侵权责任分担、总额守恒与内部追偿语义建模

本模块对《最高人民法院关于审理生态环境侵权责任纠纷案件适用法律若干问题的解释》（法释〔2026〕16 号修改决定，
2026 年 7 月 27 日发布，2026 年 8 月 15 日生效；原自 2023 年 9 月 1 日起施行）第五条至第十一条、
第二十三条及第二十四条中数人生态环境侵权的责任形态分流、混合叠加受偿上限、先行损害减免、
帮助行为过错层级与连带责任内部追偿（含惩罚性赔偿禁止追偿）进行形式化建模。
计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；未核定金额以 `Option Nat` 表示，不静默归零。

1. **数人分别侵权与物质相互作用的责任形态分流**（第 5 条、第 6 条、第 7 条、第 9 条）：
   侵权人须为两个以上；每一侵权人行为均足以造成全部损害的（第 5 条）或者分别排放物质相互作用产生污染物的（第 9 条），
   承担连带责任；每一侵权人行为均不足以造成全部损害且侵权人完成举证的（第 6 条），承担按份责任，未完成举证则仍承担连带责任；
   部分足以造成全部损害、部分仅造成部分损害的（第 7 条），前者对全部损害担责并就共同损害部分承担连带责任。
2. **混合叠加受偿总额上限与先行损害减免守恒**（第 7 条第 2 款、第 8 条）：
   混合情形下被侵权人受偿范围以全部损害为限，共同损害部分与独占损害部分之和恒等于全部损害；
   部分侵权人证明其他侵权人已先行造成全部或者部分损害的，免责减免额与剩余责任额之和恒等于总损害，
   已证明先行损害但具体数额未核定时保持 `none`。
3. **提供场地、储存、运输等帮助的过错分化**（第 10 条、第 11 条）：
   故意提供帮助（第 10 条）或者存在重大过失提供便利条件（第 11 条第 2 款）的，承担连带责任；
   一般过失提供便利条件的（第 11 条第 1 款），承担与过错相适应的责任。
4. **连带责任内部追偿与惩罚性赔偿禁止追偿**（第 23 条、第 24 条）：
   补偿性连带责任中，实际承担超过自己份额的侵权人有权向其他侵权人追偿，追偿后各侵权人最终负担精确还原为各自份额；
   但就惩罚性赔偿责任向其他侵权人追偿的，人民法院不予支持，可追偿额恒为 0。
   具体算例：补偿性损害 1,000,000 元（甲份额 600,000 元、乙份额 400,000 元），甲先全赔 1,000,000 元后向乙追偿 400,000 元，
   双方净负担精确归位为 600,000 元与 400,000 元；而对 500,000 元惩罚性赔偿（甲份额 200,000 元），甲即便全付 500,000 元亦不得追偿（追偿额 0 元）。

建模边界：本模块与既有 `Tort/MultipleTortfeasors.lean`（《民法典》一般数人侵权第 1168、1170–1172 条）条文正交、分工互补；
不建模生态环境修复方案选择、污染物种类浓度排放量鉴定以及第 24 条各裁量因素的具体权重赋值——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.EcologicalTortConcurrent

/-! ## 一、数人生态环境侵权形态与责任分流（第 5–7、9–11 条） -/

/-- 提供场地或储存、运输等帮助行为的过错程度（第 10 条、第 11 条）。 -/
inductive AssistanceFault where
  | intentional
  | grossNegligence
  | ordinaryNegligence
  deriving Repr, DecidableEq

/-- 数人生态环境侵权法定情形（第 5–7、9–11 条）：
    - 第 5 条：“两个以上侵权人分别污染环境、破坏生态造成同一损害，每一个侵权人的行为都足以造成全部损害，被侵权人根据民法典第一千一百七十一条的规定请求侵权人承担连带责任的，人民法院应予支持。”
    - 第 6 条：“两个以上侵权人分别污染环境、破坏生态，每一个侵权人的行为都不足以造成全部损害，被侵权人根据民法典第一千一百七十二条的规定请求侵权人承担责任的，人民法院应予支持。”
      “侵权人主张其污染环境、破坏生态行为不足以造成全部损害的，应当承担相应举证责任。”
    - 第 7 条：“两个以上侵权人分别污染环境、破坏生态，部分侵权人的行为足以造成全部损害，部分侵权人的行为只造成部分损害，被侵权人请求足以造成全部损害的侵权人对全部损害承担责任，并与其他侵权人就共同造成的损害部分承担连带责任的，人民法院应予支持。”
    - 第 9 条：“两个以上侵权人分别排放的物质相互作用产生污染物造成他人损害，被侵权人请求侵权人承担连带责任的，人民法院应予支持。”
    - 第 10 条：“为侵权人污染环境、破坏生态提供场地或者储存、运输等帮助，被侵权人根据民法典第一千一百六十九条的规定请求行为人与侵权人承担连带责任的，人民法院应予支持。”
    - 第 11 条：“过失为侵权人污染环境、破坏生态提供场地或者储存、运输等便利条件，被侵权人请求行为人承担与过错相适应责任的，人民法院应予支持。”
      “前款规定的行为人存在重大过失的，依照本解释第十条的规定处理。” -/
inductive ConcurrentPattern where
  | eachSufficient
  | eachInsufficient (provenByTortfeasor : Bool)
  | mixedSufficientAndPartial
  | chemicalInteraction
  | assistance (fault : AssistanceFault)
  deriving Repr, DecidableEq

/-- 数人生态环境侵权对外责任形态。 -/
inductive LiabilityRegime where
  | jointAndSeveral
  | proportionate
  | mixedFullAndPartialJoint
  | faultProportional
  deriving Repr, DecidableEq

/-- 依据侵权人数与法定情形判定对外责任形态（第 5–7、9–11 条）；侵权人数不足 2 人返回 `none`。 -/
def classifyRegime (actorCount : Nat) (p : ConcurrentPattern) : Option LiabilityRegime :=
  if actorCount < 2 then
    none
  else
    some <| match p with
      | .eachSufficient => .jointAndSeveral
      | .eachInsufficient true => .proportionate
      | .eachInsufficient false => .jointAndSeveral
      | .mixedSufficientAndPartial => .mixedFullAndPartialJoint
      | .chemicalInteraction => .jointAndSeveral
      | .assistance .intentional => .jointAndSeveral
      | .assistance .grossNegligence => .jointAndSeveral
      | .assistance .ordinaryNegligence => .faultProportional

/-! ## 二、混合叠加受偿上限与先行损害减免守恒（第 7 条第 2 款、第 8 条） -/

/-- 第 7 条混合情形下共同造成损害部分的连带责任敞口（不超过全部损害）。 -/
def art7OverlapExposureFen (totalHarmFen overlapHarmFen : Nat) : Nat :=
  min totalHarmFen overlapHarmFen

/-- 第 7 条混合情形下仅由足以造成全部损害的侵权人单独承担的独占损害部分。 -/
def art7ExclusiveHarmFen (totalHarmFen overlapHarmFen : Nat) : Nat :=
  totalHarmFen - art7OverlapExposureFen totalHarmFen overlapHarmFen

/-- 第 7 条第 2 款被侵权人受偿总额上限：
    “被侵权人依照前款规定请求足以造成全部损害的侵权人与其他侵权人承担责任的，受偿范围应以侵权行为造成的全部损害为限。” -/
def art7VictimCappedRecoveryFen (totalHarmFen fromFullActorFen fromPartialActorFen : Nat) : Nat :=
  min totalHarmFen (fromFullActorFen + fromPartialActorFen)

/-- 第 8 条先行损害减免后的剩余责任额：
    “两个以上侵权人分别污染环境、破坏生态，部分侵权人能够证明其他侵权人的侵权行为已先行造成全部或者部分损害，并请求在相应范围内不承担责任或者减轻责任的，人民法院应予支持。”
    未完成举证时仍承担全部损害；已证明先行损害但具体数额未核定时保持 `none`。 -/
def art8RemainingLiabilityFen
    (totalHarmFen : Nat) (provenPriorHarm : Bool) (priorHarmFen : Option Nat) : Option Nat :=
  if !provenPriorHarm then
    some totalHarmFen
  else
    match priorHarmFen with
    | none => none
    | some p => some (totalHarmFen - min totalHarmFen p)

/-! ## 三、按份比例核验与连带责任内部追偿（第 23、24 条） -/

/-- 按份责任比例精确整数交叉相乘核验（第 24 条）：`share * totalWeight = weight * totalHarm`。 -/
abbrev proportionalShareExact (shareFen weight totalHarmFen totalWeight : Nat) : Prop :=
  shareFen * totalWeight = weight * totalHarmFen

/-- 第 23 条连带责任内部可追偿额：
    “两个以上侵权人就污染环境、破坏生态造成的损害承担连带责任，实际承担责任超过自己责任份额的侵权人根据民法典第一百七十八条的规定向其他侵权人追偿的，人民法院应予支持。侵权人就惩罚性赔偿责任向其他侵权人追偿的，人民法院不予支持。” -/
def recourseAmountFen (isPunitive : Bool) (actualPaidFen ownShareFen : Nat) : Nat :=
  if isPunitive then 0 else actualPaidFen - ownShareFen

/-! ## 四、公开定理 -/

/-- 侵权人数少于 2 人时不适用数人生态环境侵权规则。 -/
theorem single_actor_not_concurrent (n : Nat) (p : ConcurrentPattern) (h : n < 2) :
    classifyRegime n p = none := by
  simp [classifyRegime, h]

/-- 第 5 条：两个以上侵权人分别行为均足以造成全部损害的，承担连带责任。 -/
theorem art5_each_sufficient_joint (n : Nat) (h : 2 ≤ n) :
    classifyRegime n .eachSufficient = some .jointAndSeveral := by
  have hlt : ¬ n < 2 := by omega
  simp [classifyRegime, hlt]

/-- 第 6 条第 1 款：各侵权人行为均不足以造成全部损害且完成举证的，承担按份责任。 -/
theorem art6_each_insufficient_proven_proportionate (n : Nat) (h : 2 ≤ n) :
    classifyRegime n (.eachInsufficient true) = some .proportionate := by
  have hlt : ¬ n < 2 := by omega
  simp [classifyRegime, hlt]

/-- 第 6 条第 2 款：侵权人未能证明其行为不足以造成全部损害的，仍承担连带责任。 -/
theorem art6_unproven_insufficiency_joint (n : Nat) (h : 2 ≤ n) :
    classifyRegime n (.eachInsufficient false) = some .jointAndSeveral := by
  have hlt : ¬ n < 2 := by omega
  simp [classifyRegime, hlt]

/-- 第 7 条第 1 款：部分足以造成全部损害、部分仅造成部分损害的，适用混合连带责任形态。 -/
theorem art7_mixed_regime (n : Nat) (h : 2 ≤ n) :
    classifyRegime n .mixedSufficientAndPartial = some .mixedFullAndPartialJoint := by
  have hlt : ¬ n < 2 := by omega
  simp [classifyRegime, hlt]

/-- 第 7 条：共同损害部分与独占损害部分之和恒等于侵权造成的全部损害。 -/
theorem art7_overlap_exclusive_conservation (totalHarmFen overlapHarmFen : Nat) :
    art7OverlapExposureFen totalHarmFen overlapHarmFen +
      art7ExclusiveHarmFen totalHarmFen overlapHarmFen = totalHarmFen := by
  simp [art7OverlapExposureFen, art7ExclusiveHarmFen]
  omega

/-- 第 7 条第 2 款：被侵权人向全部侵权人受偿的总额恒不超过全部损害。 -/
theorem art7_recovery_capped_by_total_harm (totalHarmFen fromFull fromPartial : Nat) :
    art7VictimCappedRecoveryFen totalHarmFen fromFull fromPartial ≤ totalHarmFen := by
  simp [art7VictimCappedRecoveryFen]
  omega

/-- 第 8 条：完成先行损害举证且核定先行数额时，有效扣减额与剩余责任额之和恒等于总损害。 -/
theorem art8_proven_prior_harm_conservation (totalHarmFen priorFen : Nat) :
    art8RemainingLiabilityFen totalHarmFen true (some priorFen) =
      some (totalHarmFen - min totalHarmFen priorFen) ∧
    min totalHarmFen priorFen + (totalHarmFen - min totalHarmFen priorFen) = totalHarmFen := by
  constructor
  · rfl
  · omega

/-- 第 8 条：未能证明其他侵权人已先行造成损害的，不予免责或减轻责任。 -/
theorem art8_unproven_no_reduction (totalHarmFen : Nat) (priorFen : Option Nat) :
    art8RemainingLiabilityFen totalHarmFen false priorFen = some totalHarmFen := by
  rfl

/-- 第 8 条：虽主张先行损害但先行数额未核定时，结果保持 `none`，不静默归零。 -/
theorem art8_proven_unspecified_prior_preserves_none (totalHarmFen : Nat) :
    art8RemainingLiabilityFen totalHarmFen true none = none := by
  rfl

/-- 第 9 条：两个以上侵权人分别排放的物质相互作用产生污染物致害的，承担连带责任。 -/
theorem art9_chemical_interaction_joint (n : Nat) (h : 2 ≤ n) :
    classifyRegime n .chemicalInteraction = some .jointAndSeveral := by
  have hlt : ¬ n < 2 := by omega
  simp [classifyRegime, hlt]

/-- 第 10 条、第 11 条：故意或重大过失提供帮助的承担连带责任，一般过失提供便利条件的承担与过错相适应的责任。 -/
theorem art10_11_assistance_fault_ladder (n : Nat) (h : 2 ≤ n) :
    classifyRegime n (.assistance .intentional) = some .jointAndSeveral ∧
    classifyRegime n (.assistance .grossNegligence) = some .jointAndSeveral ∧
    classifyRegime n (.assistance .ordinaryNegligence) = some .faultProportional := by
  have hlt : ¬ n < 2 := by omega
  simp [classifyRegime, hlt]

/-- 第 23 条：侵权人就惩罚性赔偿责任向其他侵权人追偿的，人民法院不予支持（可追偿额恒为 0）。 -/
theorem art23_punitive_recourse_barred (actualPaidFen ownShareFen : Nat) :
    recourseAmountFen true actualPaidFen ownShareFen = 0 := by
  rfl

/-- 第 23 条、第 24 条：补偿性连带责任中，甲超额清偿后向乙追偿，双方最终净负担精确还原为各自份额且总额守恒。 -/
theorem art23_compensatory_recourse_restores_shares
    (total paidA paidB ownA ownB : Nat)
    (hPaid : paidA + paidB = total)
    (hOwn : ownA + ownB = total)
    (hOver : ownA ≤ paidA) :
    let recAmt := recourseAmountFen false paidA ownA
    paidA - recAmt = ownA ∧ paidB + recAmt = ownB ∧ (paidA - recAmt) + (paidB + recAmt) = total := by
  simp [recourseAmountFen]
  omega

/-- 具体算例（第 5–11 条）：核验各数人侵权形态分流、第 7 条 1,000,000 元总损害下 1,200,000 元合计请求封顶于 1,000,000 元、
    以及第 8 条证明先行损害 300,000 元后剩余 700,000 元与未核定 `none` 保留。 -/
theorem art5_to_11_regime_and_art7_8_concrete :
    classifyRegime 2 .eachSufficient = some .jointAndSeveral ∧
    classifyRegime 2 (.eachInsufficient true) = some .proportionate ∧
    classifyRegime 2 (.eachInsufficient false) = some .jointAndSeveral ∧
    classifyRegime 3 .chemicalInteraction = some .jointAndSeveral ∧
    classifyRegime 2 (.assistance .grossNegligence) = some .jointAndSeveral ∧
    classifyRegime 2 (.assistance .ordinaryNegligence) = some .faultProportional ∧
    art7VictimCappedRecoveryFen 100000000 80000000 40000000 = 100000000 ∧
    art7OverlapExposureFen 100000000 40000000 = 40000000 ∧
    art7ExclusiveHarmFen 100000000 40000000 = 60000000 ∧
    art8RemainingLiabilityFen 100000000 true (some 30000000) = some 70000000 ∧
    art8RemainingLiabilityFen 100000000 false (some 30000000) = some 100000000 ∧
    art8RemainingLiabilityFen 100000000 true none = none := by
  decide

/-- 具体算例（第 23、24 条）：补偿性损害 1,000,000 元按 3:2 比例分摊为 600,000 元与 400,000 元，
    甲先付 1,000,000 元可向乙追偿 400,000 元；同案 500,000 元惩罚性赔偿（份额 200,000 元）全付后追偿额恒为 0 元。 -/
theorem art23_recourse_and_punitive_bar_concrete :
    proportionalShareExact 60000000 3 100000000 5 ∧
    proportionalShareExact 40000000 2 100000000 5 ∧
    recourseAmountFen false 100000000 60000000 = 40000000 ∧
    recourseAmountFen true 50000000 20000000 = 0 := by
  decide

/-- 演示输出。 -/
def demoOutput : IO Unit := do
  IO.println "=== 生态环境数人侵权分担与内部追偿（解释第 5–11、23–24 条） ==="
  IO.println s!"补偿性追偿额（分）: {recourseAmountFen false 100000000 60000000}"
  IO.println s!"惩罚性赔偿追偿额（分）: {recourseAmountFen true 50000000 20000000}"

end CnLaw.Semantics.EcologicalTortConcurrent
