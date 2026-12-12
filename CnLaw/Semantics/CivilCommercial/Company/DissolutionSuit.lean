import Init

/-!
# CnLaw.Semantics.CompanyDissolutionSuit — 《公司法》股东请求解散公司之诉语义建模与守恒证明

版本与口径：本模块依据《中华人民共和国公司法》（2023 年 12 月 29 日第十四届全国人民代表大会常务委员会
第七次会议第二次修订，2024 年 7 月 1 日起施行）第二百三十一条（语料 `corpus/company_law.md` 第 1245 行）
及第二百二十九条第一款第五项（第 1237 行），对持有公司百分之十以上表决权的股东提起司法解散公司之诉的
比例校验与实体要件联动进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 231 条简称指代。

计量口径：本模块不涉货币金额；表决权比例严格采用精确整数交叉相乘校验（`10 * heldVotes ≥ totalVotes`
且 `totalVotes > 0`），零浮点截断误差；全部表决权数与起诉股东持有表决权数均以 `Option Nat` 承载
（`none` 表示尚未核定，不静默归零）。

1. **百分之十表决权精确整数校验与守恒**（第 231 条）：“公司经营管理发生严重困难，继续存续会使股东利益受到重大损失，通过其他途径不能解决的，持有公司百分之十以上表决权的股东，可以请求人民法院解散公司。”经证明：
   百分之十表决权要件成立当且仅当公司全部表决权大于零且十倍持股表决权不小于全部表决权
   （`art231_ten_percent_iff`）；全部表决权为零时不成立（`art231_zero_total_votes_false`）；
   持股表决权增加保持满足性（`art231_ten_percent_monotone`）；起诉股东表决权与其余股东表决权之和恒等于
   公司全部表决权（`art231_voting_partition_conserved`）；多名股东联合起诉时合并表决权等于各自所持表决权
   之和（`art231_joint_votes_additive`）。

2. **四项法定要件联立与缺失保留**（第 231 条）：全部表决权或持有表决权为 `none` 时返回 `none` 不作静默归零
   （`art231_missing_total_votes_none`、`art231_missing_held_votes_none`）；全部表决权为零或持股超过全部
   表决权时判定表决权数额无效（`art231_invalid_votes_rejected`）；持股未达到百分之十时诉权不成立
   （`art231_below_ten_percent_barred`）；公司经营管理发生严重困难、继续存续会使股东利益受到重大损失、
   通过其他途径不能解决三项实体要件缺一即不成立（`art231_missing_difficulty_barred`、
   `art231_missing_major_loss_barred`、`art231_other_means_available_barred`）；四项要件齐备当且仅当
   诉权成立（`art231_all_conditions_met_standing`、`art231_standing_iff_all_four`）。

3. **具体算例**（第 231 条）：设公司全部表决权为 1,000,000 票，起诉股东持有 99,999 票（不足 10%）时诉权
   不成立，持有 100,000 票（恰达 10%）且三项实体要件齐备时诉权成立；在非整除情形下，公司全部表决权为 333 票，
   持有 33 票（`330 < 333`）不成立，持有 34 票（`340 ≥ 333`）成立；缺失表决权数额返回 `none`
   （`art231_ten_percent_boundary_concrete`）。在实体要件与联合起诉方面，持 150,000 票但三项实体要件各缺一项
   均不成立；两名股东分别持 60,000 票与 40,000 票各自不足 10%，联合持有 100,000 票恰达 10% 时诉权成立
   （`art231_substantive_and_joint_concrete`）。

建模边界：本模块不建模“经营管理发生严重困难”“股东利益受到重大损失”“通过其他途径不能解决”的个案事实认定
与公司僵局司法解释具体情形，亦不建模第 229 条解散事由公示与第 232–237 条后续清算程序——上述裁量事实由
审理者认定。
-/

namespace CnLaw.Semantics.CompanyDissolutionSuit

/-! ## 一、表决权比例校验与实体要件定义（第 231 条） -/

/-- 百分之十表决权精确整数校验（第 231 条）：以 `totalVotes > 0 ∧ 10 * heldVotes ≥ totalVotes` 避免整数除法误差。 -/
def meetsTenPercentVoting (heldVotes totalVotes : Nat) : Bool :=
  decide (totalVotes > 0 ∧ 10 * heldVotes ≥ totalVotes)

/-- 其余股东所持表决权数（用于表决权总额守恒校验）。 -/
def remainingVotes (totalVotes heldVotes : Nat) : Nat :=
  totalVotes - heldVotes

/-- 多名股东联合起诉时的合计表决权数。 -/
def jointHeldVotes (votes : List Nat) : Nat :=
  votes.foldl (· + ·) 0

/-- 司法解散公司之诉核验输入（第 231 条）：表决权数额均以 `Option Nat` 承载。 -/
structure DissolutionSuitInput where
  /-- 公司全部表决权总数 -/
  totalVotes : Option Nat
  /-- 起诉股东（单独或合计）持有的表决权数 -/
  heldVotes : Option Nat
  /-- 公司经营管理是否发生严重困难 -/
  severeManagementDifficulty : Bool
  /-- 继续存续是否会使股东利益受到重大损失 -/
  majorShareholderLossIfContinued : Bool
  /-- 是否通过其他途径不能解决 -/
  unresolvableByOtherMeans : Bool
  deriving Repr, DecidableEq

/-- 司法解散公司之诉主体资格与要件判定结果（第 231 条）。 -/
inductive DissolutionSuitStanding where
  /-- 符合第 231 条全部法定要件，可以请求人民法院解散公司 -/
  | standingEstablished
  /-- 全部表决权为零或持股超过全部表决权，比例无法核定 -/
  | invalidTotalVotes
  /-- 持有表决权未达到公司百分之十以上 -/
  | insufficientVotingPower
  /-- 经营管理严重困难、重大损失或穷尽其他途径三项实体要件未齐备 -/
  | substantiveConditionNotMet
  deriving Repr, DecidableEq

/-- 第 231 条司法解散之诉核验函数：全部表决权或持股表决权缺失时返回 `none`。 -/
def evalDissolutionSuit (inp : DissolutionSuitInput) : Option DissolutionSuitStanding :=
  match inp.totalVotes, inp.heldVotes with
  | none, _ => none
  | _, none => none
  | some total, some held =>
    if total == 0 || held > total then
      some .invalidTotalVotes
    else if !meetsTenPercentVoting held total then
      some .insufficientVotingPower
    else if !(inp.severeManagementDifficulty &&
              inp.majorShareholderLossIfContinued &&
              inp.unresolvableByOtherMeans) then
      some .substantiveConditionNotMet
    else
      some .standingEstablished

/-! ## 二、比例守恒定理、要件定理与具体算例 -/

/-- 百分之十表决权精确整数充要定理（第 231 条）。 -/
theorem art231_ten_percent_iff (heldVotes totalVotes : Nat) :
    meetsTenPercentVoting heldVotes totalVotes = true ↔
      totalVotes > 0 ∧ 10 * heldVotes ≥ totalVotes := by
  simp [meetsTenPercentVoting]

/-- 总表决权为零时不可能满足百分之十表决权要件（第 231 条）。 -/
theorem art231_zero_total_votes_false (heldVotes : Nat) :
    meetsTenPercentVoting heldVotes 0 = false := by
  simp [meetsTenPercentVoting]

/-- 表决权单调性定理（第 231 条）：持股表决权增加不破坏百分之十要件的满足。 -/
theorem art231_ten_percent_monotone (h1 h2 total : Nat)
    (hle : h1 ≤ h2) (hmet : meetsTenPercentVoting h1 total = true) :
    meetsTenPercentVoting h2 total = true := by
  rw [art231_ten_percent_iff] at hmet ⊢
  omega

/-- 表决权总额守恒定理：起诉股东表决权与其余股东表决权之和恒等于公司全部表决权。 -/
theorem art231_voting_partition_conserved (totalVotes heldVotes : Nat)
    (hle : heldVotes ≤ totalVotes) :
    heldVotes + remainingVotes totalVotes heldVotes = totalVotes := by
  unfold remainingVotes
  omega

/-- 全部表决权缺失保留定理（第 231 条）：`totalVotes = none` 时返回 `none`。 -/
theorem art231_missing_total_votes_none (inp : DissolutionSuitInput)
    (h : inp.totalVotes = none) :
    evalDissolutionSuit inp = none := by
  simp [evalDissolutionSuit, h]

/-- 持有表决权缺失保留定理（第 231 条）：`heldVotes = none` 时返回 `none`。 -/
theorem art231_missing_held_votes_none (inp : DissolutionSuitInput)
    (h : inp.heldVotes = none) :
    evalDissolutionSuit inp = none := by
  cases ht : inp.totalVotes <;> simp [evalDissolutionSuit, ht, h]

/-- 无效表决权数额排除定理：总表决权为零或持股超过总表决权时判定无效。 -/
theorem art231_invalid_votes_rejected (inp : DissolutionSuitInput) (total held : Nat)
    (ht : inp.totalVotes = some total) (hh : inp.heldVotes = some held)
    (hinv : total = 0 ∨ held > total) :
    evalDissolutionSuit inp = some .invalidTotalVotes := by
  rcases hinv with rfl | hgt
  · simp [evalDissolutionSuit, ht, hh]
  · have hcond : (total == 0 || decide (held > total)) = true := by
      simp [hgt]
    simp [evalDissolutionSuit, ht, hh, hgt]

/-- 表决权不足百分之十排除定理（第 231 条）：持股未达百分之十时不得请求解散公司。 -/
theorem art231_below_ten_percent_barred (inp : DissolutionSuitInput) (total held : Nat)
    (ht : inp.totalVotes = some total) (hh : inp.heldVotes = some held)
    (hpos : total > 0) (hle : held ≤ total) (hlt : 10 * held < total) :
    evalDissolutionSuit inp = some .insufficientVotingPower := by
  have hnz : total ≠ 0 := by omega
  have hngt : ¬ held > total := by omega
  have hnot10 : meetsTenPercentVoting held total = false := by
    simp [meetsTenPercentVoting]
    omega
  simp [evalDissolutionSuit, ht, hh, hnz, hngt, hnot10]

/-- 缺乏经营管理严重困难要件排除定理（第 231 条）。 -/
theorem art231_missing_difficulty_barred (inp : DissolutionSuitInput) (total held : Nat)
    (ht : inp.totalVotes = some total) (hh : inp.heldVotes = some held)
    (hpos : total > 0) (hle : held ≤ total) (h10 : 10 * held ≥ total)
    (hdiff : inp.severeManagementDifficulty = false) :
    evalDissolutionSuit inp = some .substantiveConditionNotMet := by
  have hnz : total ≠ 0 := by omega
  have hngt : ¬ held > total := by omega
  have hmet : meetsTenPercentVoting held total = true := by
    simp [meetsTenPercentVoting, hpos, h10]
  simp [evalDissolutionSuit, ht, hh, hnz, hngt, hmet, hdiff]

/-- 缺乏股东利益重大损失要件排除定理（第 231 条）。 -/
theorem art231_missing_major_loss_barred (inp : DissolutionSuitInput) (total held : Nat)
    (ht : inp.totalVotes = some total) (hh : inp.heldVotes = some held)
    (hpos : total > 0) (hle : held ≤ total) (h10 : 10 * held ≥ total)
    (hloss : inp.majorShareholderLossIfContinued = false) :
    evalDissolutionSuit inp = some .substantiveConditionNotMet := by
  have hnz : total ≠ 0 := by omega
  have hngt : ¬ held > total := by omega
  have hmet : meetsTenPercentVoting held total = true := by
    simp [meetsTenPercentVoting, hpos, h10]
  simp [evalDissolutionSuit, ht, hh, hnz, hngt, hmet, hloss]

/-- 尚有其他解决途径排除定理（第 231 条）。 -/
theorem art231_other_means_available_barred (inp : DissolutionSuitInput) (total held : Nat)
    (ht : inp.totalVotes = some total) (hh : inp.heldVotes = some held)
    (hpos : total > 0) (hle : held ≤ total) (h10 : 10 * held ≥ total)
    (hother : inp.unresolvableByOtherMeans = false) :
    evalDissolutionSuit inp = some .substantiveConditionNotMet := by
  have hnz : total ≠ 0 := by omega
  have hngt : ¬ held > total := by omega
  have hmet : meetsTenPercentVoting held total = true := by
    simp [meetsTenPercentVoting, hpos, h10]
  simp [evalDissolutionSuit, ht, hh, hnz, hngt, hmet, hother]

/-- 四项要件齐备诉权成立定理（第 231 条）。 -/
theorem art231_all_conditions_met_standing (inp : DissolutionSuitInput) (total held : Nat)
    (ht : inp.totalVotes = some total) (hh : inp.heldVotes = some held)
    (hpos : total > 0) (hle : held ≤ total) (h10 : 10 * held ≥ total)
    (hdiff : inp.severeManagementDifficulty = true)
    (hloss : inp.majorShareholderLossIfContinued = true)
    (hother : inp.unresolvableByOtherMeans = true) :
    evalDissolutionSuit inp = some .standingEstablished := by
  have hnz : total ≠ 0 := by omega
  have hngt : ¬ held > total := by omega
  have hmet : meetsTenPercentVoting held total = true := by
    simp [meetsTenPercentVoting, hpos, h10]
  simp [evalDissolutionSuit, ht, hh, hnz, hngt, hmet, hdiff, hloss, hother]

/-- 诉权成立充要定理（第 231 条）：诉权成立当且仅当表决权有效、达百分之十且三项实体要件齐备。 -/
theorem art231_standing_iff_all_four (inp : DissolutionSuitInput) :
    evalDissolutionSuit inp = some .standingEstablished ↔
      ∃ total held,
        inp.totalVotes = some total ∧
        inp.heldVotes = some held ∧
        total > 0 ∧
        held ≤ total ∧
        10 * held ≥ total ∧
        inp.severeManagementDifficulty = true ∧
        inp.majorShareholderLossIfContinued = true ∧
        inp.unresolvableByOtherMeans = true := by
  constructor
  · intro h
    cases ht : inp.totalVotes with
    | none => simp [evalDissolutionSuit, ht] at h
    | some total =>
      cases hh : inp.heldVotes with
      | none => simp [evalDissolutionSuit, ht, hh] at h
      | some held =>
        simp [evalDissolutionSuit, ht, hh] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · refine ⟨total, held, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rename_i hinv _ _
                have : ¬(total = 0 ∨ held > total) := by
                  intro hbad
                  rcases hbad with rfl | hgt
                  · simp at hinv
                  · simp [hgt] at hinv
                omega
              · rename_i hinv _ _
                have : ¬(held > total) := by
                  intro hgt
                  simp [hgt] at hinv
                omega
              · rename_i _ h10 _
                simp [meetsTenPercentVoting] at h10
                exact h10.2
              · rename_i _ _ hsub
                cases hd : inp.severeManagementDifficulty <;> simp [hd] at hsub
                rfl
              · rename_i _ _ hsub
                cases hl : inp.majorShareholderLossIfContinued <;> simp [hl] at hsub
                rfl
              · rename_i _ _ hsub
                cases ho : inp.unresolvableByOtherMeans <;> simp [ho] at hsub
                rfl
  · rintro ⟨total, held, ht, hh, hpos, hle, h10, hd, hl, ho⟩
    exact art231_all_conditions_met_standing inp total held ht hh hpos hle h10 hd hl ho

/-- 联合起诉表决权可加性定理：两名股东联合起诉时的合计表决权等于各自所持表决权之和。 -/
theorem art231_joint_votes_additive (a b : Nat) :
    jointHeldVotes [a, b] = a + b := by
  simp [jointHeldVotes]

/-- 具体算例一（第 231 条）：1,000,000 票中 99,999 票不足 10% 被排除、100,000 票恰达 10% 成立；
非整除 333 票中 33 票不足而 34 票达标；缺失表决权数额返回 `none`。 -/
theorem art231_ten_percent_boundary_concrete :
    evalDissolutionSuit
      { totalVotes := some 1_000_000, heldVotes := some 99_999,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = some .insufficientVotingPower ∧
    evalDissolutionSuit
      { totalVotes := some 1_000_000, heldVotes := some 100_000,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = some .standingEstablished ∧
    evalDissolutionSuit
      { totalVotes := some 333, heldVotes := some 33,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = some .insufficientVotingPower ∧
    evalDissolutionSuit
      { totalVotes := some 333, heldVotes := some 34,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = some .standingEstablished ∧
    evalDissolutionSuit
      { totalVotes := none, heldVotes := some 100_000,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = none ∧
    evalDissolutionSuit
      { totalVotes := some 1_000_000, heldVotes := none,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = none := by
  decide

/-- 具体算例二（第 231 条）：三项实体要件各缺一项均不成立；两名股东分别持 60,000 票与 40,000 票
各自不足 10%，联合起诉合计 100,000 票恰达 10% 诉权成立。 -/
theorem art231_substantive_and_joint_concrete :
    evalDissolutionSuit
      { totalVotes := some 1_000_000, heldVotes := some 150_000,
        severeManagementDifficulty := false, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = some .substantiveConditionNotMet ∧
    evalDissolutionSuit
      { totalVotes := some 1_000_000, heldVotes := some 150_000,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := false,
        unresolvableByOtherMeans := true } = some .substantiveConditionNotMet ∧
    evalDissolutionSuit
      { totalVotes := some 1_000_000, heldVotes := some 150_000,
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := false } = some .substantiveConditionNotMet ∧
    meetsTenPercentVoting 60_000 1_000_000 = false ∧
    meetsTenPercentVoting 40_000 1_000_000 = false ∧
    evalDissolutionSuit
      { totalVotes := some 1_000_000,
        heldVotes := some (jointHeldVotes [60_000, 40_000]),
        severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
        unresolvableByOtherMeans := true } = some .standingEstablished := by
  decide

/-- Main.lean 演示输出入口：展示第 231 条司法解散公司之诉表决权与要件判定算例。 -/
def demoOutput : IO Unit := do
  let belowCase : DissolutionSuitInput :=
    { totalVotes := some 1_000_000, heldVotes := some 99_999,
      severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
      unresolvableByOtherMeans := true }
  let exactCase : DissolutionSuitInput :=
    { totalVotes := some 1_000_000, heldVotes := some 100_000,
      severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
      unresolvableByOtherMeans := true }
  let nonDivisiblePass : DissolutionSuitInput :=
    { totalVotes := some 333, heldVotes := some 34,
      severeManagementDifficulty := true, majorShareholderLossIfContinued := true,
      unresolvableByOtherMeans := true }
  IO.println ""
  IO.println "《公司法》第231条股东请求解散公司之诉"
  IO.println s!"    - 1,000,000票中持99,999票: {repr (evalDissolutionSuit belowCase)}"
  IO.println s!"    - 1,000,000票中持100,000票: {repr (evalDissolutionSuit exactCase)}"
  IO.println s!"    - 333票中持34票(交叉相乘340>=333): {repr (evalDissolutionSuit nonDivisiblePass)}"

end CnLaw.Semantics.CompanyDissolutionSuit
