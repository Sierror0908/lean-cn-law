import CnLaw.Kernel.Interpretation

/-!
# CnLaw.Semantics.LaborContract — 《劳动合同法》及《实施条例》语义建模与漏洞证明

本模块对《中华人民共和国劳动合同法》（2012修正）及《劳动合同法实施条例》（2008）中
高度确定性的核心规则进行形式化建模（统一以 **分** 为货币计量单位，`1 元 = 100 分`）：

1. **试用期上限与阶梯跳变**（第19条、第70条）：证明 35 个月 vs 36 个月合同的 2→6 个月跳变；
2. **经济补偿金“双封顶”非单调悬崖**（第47条第1款、第2款）：
   - 对一般工龄（≤ 12年）证明补偿金关于月工资单调不减；
   - **普遍性反例定理**：对任意当地社平工资 `avg > 0` 和任意超过 12 年的工龄，
     月薪恰好跨越 3 倍社平（`3 * avg + 1` 分 vs `3 * avg` 分）必然触发补偿金暴跌；
   - **20年工龄具体算例**：月薪 30,000 元补偿 60 万元（违法解除 2N = 120 万元），
     月薪 30,001 元暴跌至 36 万元（2N = 72 万元），多赚 1 元反亏 24 万元（2N 亏 48 万元）；
   - **修法补丁定理**：解除“双封顶”耦合（保留三倍社平基数封顶、取消十二年截断）后，
     经证明对工资与工龄均全局单调不减，彻底消除断崖；
3. **代通知金与经济补偿的工资基数**（《实施条例》第20条 vs 《劳动合同法》第47条第3款）；
4. **两次固定期限后的续订**（劳动争议解释（二）第10条的次数认定，以及第14条第2款第(三)项句末的两种历史解读）；
5. **试用期工资底线的解释口径与修法补丁**（第20条窄域/宽域字面解读 vs 《实施条例》第15条，“或者”就低/就高歧义、无相同岗位情形与精确向上取整到分保底）。
-/

namespace CnLaw.Semantics.LaborContract

/-- 劳动合同类型（《劳动合同法》第12条、第19条、第70条）。 -/
inductive ContractKind where
  | fixedTerm (months : Nat)  -- 固定期限（月数）
  | openEnded                 -- 无固定期限
  | projectBased              -- 以完成一定工作任务为期限
  | partTime                  -- 非全日制用工
  deriving DecidableEq, Repr

/--
法定最长试用期月数（《劳动合同法》第19条第1款、第3款，第70条）。
- 3个月以上不满1年：≤ 1个月
- 1年以上不满3年：≤ 2个月
- 3年以上固定期限和无固定期限：≤ 6个月
- 不满3个月、以完成一定工作任务为期限、非全日制用工：不得约定试用期（0个月）
-/
def maxProbationMonths : ContractKind → Nat
  | .fixedTerm m =>
      if m < 3 then 0
      else if m < 12 then 1
      else if m < 36 then 2
      else 6
  | .openEnded => 6
  | .projectBased => 0
  | .partTime => 0

/-- 发现1（边界跳变）：35个月固定期限合同最长试用期 2 个月，36个月骤增至 6 个月。 -/
theorem probation_cliff_at_36_months :
    maxProbationMonths (.fixedTerm 35) = 2 ∧
    maxProbationMonths (.fixedTerm 36) = 6 := by
  decide

/-- 试用期工资下限历史辅助函数（单位：分，第一期既有口径，保留向下兼容性）。
仅适用于本单位存在相同岗位且按《实施条例》第15条就低口径（`min`）向下取整到分计算的情形；
当输入均为 5 分（含整元）倍数时，与 `probationWageFloorFen .implArt15Min a (some s) l` 恒等
（见 `probation_wage_legacy_agrees_when_div5`）。
-/
def minProbationWageFen (agreedWageFen samePostMinFen localMinWageFen : Nat) : Nat :=
  let eightyAgreed := (agreedWageFen * 80) / 100
  let eightySamePost := (samePostMinFen * 80) / 100
  max (min eightyAgreed eightySamePost) localMinWageFen

/--
按 80%（`4/5`）**向上取整到“分”**的最小整数下限：
对任意非负金额 `w`（分），恒满足精确法定下限不等式 `w * 80 ≤ ceilEightyPercentFen w * 100`，
且是满足该精确不等式的最小整数分；对所有 5 分（含整元）倍数与 `(w * 80) / 100` 完全相等。
-/
def ceilEightyPercentFen (w : Nat) : Nat :=
  (w * 4 + 4) / 5

/--
试用期工资底线的四种规范与解释口径（《劳动合同法》第20条 vs 《实施条例》第15条）：
- 《劳动合同法》第20条：“不得低于本单位相同岗位最低档工资或者劳动合同约定工资的百分之八十，并不得低于用人单位所在地的最低工资标准。”
  在中文句法上存在两种合文字面解读：宽域解读（“百分之八十”同时修饰两项）与窄域解读（“百分之八十”仅修饰“劳动合同约定工资”，同岗位最低档按 100% 计）；
- 国务院《实施条例》第15条：“不得低于本单位相同岗位最低档工资的80%或者不得低于劳动合同约定工资的80%，并不得低于用人单位所在地的最低工资标准。”
  以行政法规消解了第20条的修饰域歧义（采宽域“双 80%”），相对第20条窄域字面解读将同岗位最低档折算为 80%；
- 同时，两处条文中的“不得低于 A 或者 B”均未明示逻辑连接词取“就低满足其一（`min`）”还是“就高同时不低于二者（`max`）”。
-/
inductive ProbationWageRegime where
  | statuteArt20Min  -- 第20条窄域字面解读（100%同岗 vs 80%约定）+ “或者”取就低（min）
  | statuteArt20Max  -- 第20条窄域字面解读（100%同岗 vs 80%约定）+ “或者”取就高（max）
  | implArt15Min     -- 《实施条例》第15条宽域双80% + “或者”取就低（min）
  | implArt15Max     -- 《实施条例》第15条宽域双80% + “或者”取就高（max）
  deriving DecidableEq, Repr

/--
按指定规范与解释口径计算试用期法定最低工资（单位：分，80% 基准按 `ceilEightyPercentFen` 向上取整到分）。
`samePostMinFen : Option Nat` 显式区分本单位无相同岗位（`none`，仅适用约定工资 80% 与所在地最低工资）
与存在相同岗位（`some s`），避免以 `0` 代指无相同岗位时在 `min` 口径下错误归零塌缩。
-/
def probationWageFloorFen
    (regime : ProbationWageRegime)
    (agreedWageFen : Nat) (samePostMinFen : Option Nat) (localMinWageFen : Nat) : Nat :=
  let eightyAgreed := ceilEightyPercentFen agreedWageFen
  let statutoryFloor :=
    match samePostMinFen with
    | none => eightyAgreed
    | some s =>
      let eightySamePost := ceilEightyPercentFen s
      match regime with
      | .statuteArt20Min => min s eightyAgreed
      | .statuteArt20Max => max s eightyAgreed
      | .implArt15Min    => min eightySamePost eightyAgreed
      | .implArt15Max    => max eightySamePost eightyAgreed
  max statutoryFloor localMinWageFen

/--
**修法建议草案模型（方案 A：双 80% + 就高保底）**：
修订《劳动合同法》第20条并同步对齐《实施条例》第15条，以“亦不得低于”取代歧义连接词“或者”：
试用期工资不得低于劳动合同约定工资的百分之八十，并不得低于用人单位所在地的最低工资标准；
本单位有相同岗位的（`some s`），亦不得低于本单位相同岗位最低档工资的百分之八十。
在定义上与 `probationWageFloorFen .implArt15Max` 一致。
-/
def probationWagePatchedFen
    (agreedWageFen : Nat) (samePostMinFen : Option Nat) (localMinWageFen : Nat) : Nat :=
  probationWageFloorFen .implArt15Max agreedWageFen samePostMinFen localMinWageFen

/-- 边界定理（无相同岗位）：当 `samePostMinFen = none` 时，四种现行法口径与修法补丁一致退化为约定工资 80% 与当地最低工资就高，不发生 `min 0` 归零塌缩。 -/
theorem probation_wage_no_same_post (r : ProbationWageRegime) (a l : Nat) :
    probationWageFloorFen r a none l = max (ceilEightyPercentFen a) l ∧
    probationWagePatchedFen a none l = max (ceilEightyPercentFen a) l := by
  unfold probationWagePatchedFen probationWageFloorFen
  simp

/-- 历史兼容桥接：当约定工资与同岗位最低档均为 5 分（含整元）倍数时，第一期既有 `minProbationWageFen` 与 `.implArt15Min` 完全一致。 -/
theorem probation_wage_legacy_agrees_when_div5
    (a s l : Nat) (ha : a % 5 = 0) (hs : s % 5 = 0) :
    minProbationWageFen a s l = probationWageFloorFen .implArt15Min a (some s) l := by
  unfold minProbationWageFen probationWageFloorFen ceilEightyPercentFen
  dsimp only
  omega

/-- 性质证明（一）：无论采就低还是就高口径，下位《实施条例》第15条宽域双80%底线恒不高于上位法第20条窄域字面解读。 -/
theorem probation_wage_impl_le_statute (a : Nat) (s : Option Nat) (l : Nat) :
    probationWageFloorFen .implArt15Min a s l ≤ probationWageFloorFen .statuteArt20Min a s l ∧
    probationWageFloorFen .implArt15Max a s l ≤ probationWageFloorFen .statuteArt20Max a s l := by
  cases s with
  | none =>
    unfold probationWageFloorFen
    simp
  | some sv =>
    unfold probationWageFloorFen ceilEightyPercentFen
    dsimp only
    omega

/--
**核心边界定理（就低口径下相对第20条窄域解读的严格降格）**：
当存在相同岗位 `some s` 且同岗位最低档的 80% 严格低于 `min s (80% 约定)`（涵盖同岗位主导及中间交叉区间），
且当地最低工资低于该窄域底线时，《实施条例》第15条就低口径**严格低于**第20条窄域就低口径。
-/
theorem probation_wage_hierarchy_downgrade
    (a s l : Nat)
    (hdrop : ceilEightyPercentFen s < min s (ceilEightyPercentFen a))
    (hl : l < min s (ceilEightyPercentFen a)) :
    probationWageFloorFen .implArt15Min a (some s) l <
      probationWageFloorFen .statuteArt20Min a (some s) l := by
  unfold probationWageFloorFen ceilEightyPercentFen at *
  dsimp only at *
  omega

/--
**核心边界定理（就高口径下相对第20条窄域解读的严格降格）**：
当存在相同岗位 `some s` 且 `s ≥ 5` 分、同岗位最低档高于约定工资的 80%（含 `s = a` 与 `a < s`）且高于当地最低工资时，
《实施条例》第15条就高口径（亦即修法方案 A）**严格低于**第20条窄域就高口径。
-/
theorem probation_wage_hierarchy_downgrade_max
    (a s l : Nat)
    (hs : 5 ≤ s)
    (hsa : ceilEightyPercentFen a < s)
    (hl : l < s) :
    probationWageFloorFen .implArt15Max a (some s) l <
      probationWageFloorFen .statuteArt20Max a (some s) l := by
  unfold probationWageFloorFen ceilEightyPercentFen at *
  dsimp only at *
  omega

/-- 全称序关系：无论有无相同岗位，就低口径（`min`）恒不超过对应就高口径（`max`）。 -/
theorem probation_wage_min_le_max (a : Nat) (s : Option Nat) (l : Nat) :
    probationWageFloorFen .implArt15Min a s l ≤ probationWageFloorFen .implArt15Max a s l ∧
    probationWageFloorFen .statuteArt20Min a s l ≤ probationWageFloorFen .statuteArt20Max a s l := by
  cases s with
  | none =>
    unfold probationWageFloorFen
    simp
  | some sv =>
    unfold probationWageFloorFen ceilEightyPercentFen
    dsimp only
    omega

/-- 全称“或者”分裂定理（《实施条例》第15条）：两项 80% 基准不等且较高项高于当地最低工资时，`min` 与 `max` 严格分裂。 -/
theorem probation_wage_or_ambiguity_impl
    (a s l : Nat)
    (hne : ceilEightyPercentFen a ≠ ceilEightyPercentFen s)
    (hl : l < max (ceilEightyPercentFen a) (ceilEightyPercentFen s)) :
    probationWageFloorFen .implArt15Min a (some s) l <
      probationWageFloorFen .implArt15Max a (some s) l := by
  unfold probationWageFloorFen ceilEightyPercentFen at *
  dsimp only at *
  omega

/-- 全称“或者”分裂定理（第20条窄域解读）：同岗位 100% 与约定 80% 不等且较高项高于当地最低工资时，`min` 与 `max` 严格分裂。 -/
theorem probation_wage_or_ambiguity_statute
    (a s l : Nat)
    (hne : s ≠ ceilEightyPercentFen a)
    (hl : l < max s (ceilEightyPercentFen a)) :
    probationWageFloorFen .statuteArt20Min a (some s) l <
      probationWageFloorFen .statuteArt20Max a (some s) l := by
  unfold probationWageFloorFen ceilEightyPercentFen at *
  dsimp only at *
  omega

/--
**具体公众算例定理（第20条窄域解读 vs 实施条例第15条与“或者”歧义）**：
同岗位最低档工资 10,000 元、合同约定转正工资 15,000 元、当地最低工资 2,500 元：
- 下位法就低口径（`implArt15Min`）：8,000 元；
- 第20条窄域就低口径（`statuteArt20Min`）：10,000 元；
- 就高口径（`implArt15Max` / `statuteArt20Max`）：12,000 元。
同一份合同因修饰域与“或者”歧义产生 8,000 / 10,000 / 12,000 元三档分裂（极差 4,000 元/月）。
-/
theorem probation_wage_or_ambiguity_concrete :
    let agreed := 1_500_000          -- 15,000.00 元
    let samePost := some 1_000_000   -- 10,000.00 元
    let localMin := 250_000          -- 2,500.00 元
    probationWageFloorFen .implArt15Min agreed samePost localMin = 800_000 ∧
    probationWageFloorFen .statuteArt20Min agreed samePost localMin = 1_000_000 ∧
    probationWageFloorFen .implArt15Max agreed samePost localMin = 1_200_000 ∧
    probationWageFloorFen .statuteArt20Max agreed samePost localMin = 1_200_000 := by
  decide

/--
修法补丁证明（一：精确无截断下限 + 最小紧致性）：
`probationWagePatchedFen` 严格满足精确法定不等式（`a * 80 ≤ floor * 100`、有相同岗位 `some s` 时 `s * 80 ≤ floor * 100`、
以及 `l ≤ floor`），且是满足上述全部精确法定下限的**最小整数分**（既不违背 80% 法定底线，也不虚高抬升）。
-/
theorem probation_wage_patched_exact_bounds_and_minimal
    (a : Nat) (s : Option Nat) (l : Nat) :
    let floor := probationWagePatchedFen a s l
    a * 80 ≤ floor * 100 ∧
    (∀ sv, s = some sv → sv * 80 ≤ floor * 100) ∧
    l ≤ floor ∧
    (∀ w, a * 80 ≤ w * 100 → (∀ sv, s = some sv → sv * 80 ≤ w * 100) → l ≤ w → floor ≤ w) := by
  cases s with
  | none =>
    unfold probationWagePatchedFen probationWageFloorFen ceilEightyPercentFen
    dsimp only
    refine ⟨by omega, ?_, by omega, ?_⟩
    · intro sv h; cases h
    · intro w ha _ hl; omega
  | some sv =>
    unfold probationWagePatchedFen probationWageFloorFen ceilEightyPercentFen
    dsimp only
    refine ⟨by omega, ?_, by omega, ?_⟩
    · intro sv' h
      cases h
      omega
    · intro w ha hs hl
      have hsv := hs sv rfl
      omega

/-- 修法补丁证明（二）：关于约定工资、同岗位最低档（含由 `none` 增设 `some s`）与当地最低工资均全局单调不减。 -/
theorem probation_wage_patched_monotone
    (a₁ a₂ l₁ l₂ : Nat) (s₁ s₂ : Option Nat)
    (ha : a₁ ≤ a₂) (hl : l₁ ≤ l₂)
    (hs : match s₁, s₂ with
          | none, _ => True
          | some _, none => False
          | some x, some y => x ≤ y) :
    probationWagePatchedFen a₁ s₁ l₁ ≤ probationWagePatchedFen a₂ s₂ l₂ := by
  cases s₁ with
  | none =>
    cases s₂ with
    | none =>
      unfold probationWagePatchedFen probationWageFloorFen ceilEightyPercentFen
      dsimp only
      omega
    | some y =>
      unfold probationWagePatchedFen probationWageFloorFen ceilEightyPercentFen
      dsimp only
      omega
  | some x =>
    cases s₂ with
    | none =>
      cases hs
    | some y =>
      unfold probationWagePatchedFen probationWageFloorFen ceilEightyPercentFen
      dsimp only
      omega

/-- 工作年限结构体（完整年度 + 余下未满一年月数）。 -/
structure Tenure where
  fullYears : Nat
  extraMonths : Nat  -- 0 ≤ extraMonths < 12
  deriving DecidableEq, Repr

/--
将工作年限折算为经济补偿金“半月数”（《劳动合同法》第47条第1款）。
使用“半月”为单位可以精确避免 `0.5` 带来的小数舍入，并将 `extraMonths ≥ 12` 规范换算为 `totalMonths = fullYears * 12 + extraMonths`：
- 每满 1 年 = 2 个半月；
- 余数 6 个月以上不满 1 年按 1 年计算（+2 个半月）；
- 余数不满 6 个月且大于 0 个月支付半个月工资（+1 个半月）；
- 若总月数为 0，按整月口径记为 0（注：实际用工不满 1 个月的零工情形在实务上亦计半个月，此处 `Tenure` 建模针对 `≥ 1` 整月或未用工 `0`）。
-/
def countedHalfMonths (t : Tenure) : Nat :=
  let totalMonths := t.fullYears * 12 + t.extraMonths
  let yrs := totalMonths / 12
  let rem := totalMonths % 12
  if totalMonths == 0 then 0
  else if rem == 0 then yrs * 2
  else if rem ≥ 6 then (yrs + 1) * 2
  else yrs * 2 + 1

/--
现行《劳动合同法》第47条第1款、第2款经济补偿金计算函数（单位：分）。
当 `wageFen > 3 * localAvgWageFen` 时，同时触发：
1. 计算基数封顶于 `3 * localAvgWageFen`；
2. 计付年限封顶于 `12 年`（即 `24 个半月`）。
-/
def severanceFen (t : Tenure) (wageFen localAvgWageFen : Nat) : Nat :=
  let threeTimesAvg := 3 * localAvgWageFen
  let halfMonths := countedHalfMonths t
  if wageFen ≤ threeTimesAvg then
    (halfMonths * wageFen) / 2
  else
    let cappedHalfMonths := min halfMonths 24
    (cappedHalfMonths * threeTimesAvg) / 2

/-- 当折算年限不超过 12 年（`countedHalfMonths t ≤ 24`）时，经济补偿金关于工资单调不减。 -/
theorem severance_monotone_when_tenure_le_12y
    (t : Tenure) (avg w₁ w₂ : Nat)
    (hle : countedHalfMonths t ≤ 24) (hw : w₁ ≤ w₂) :
    severanceFen t w₁ avg ≤ severanceFen t w₂ avg := by
  unfold severanceFen
  dsimp only
  have hmin : min (countedHalfMonths t) 24 = countedHalfMonths t := Nat.min_eq_left hle
  split
  · split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hw)
    · next h1 h2 =>
      rw [hmin]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h1)
  · split
    · next h1 h2 => omega
    · exact Nat.le_refl _

/--
**核心缺陷定理（《劳动合同法》第47条第2款非单调悬崖）**：
对于任意当地职工月平均工资 `avg > 0`，只要劳动者工龄超过 12 年（`countedHalfMonths t ≥ 25`），
其月工资从 `3 * avg` 涨到 `3 * avg + 1`（哪怕只多 1 分钱）时，
法定经济补偿金必定**严格减少**！
-/
theorem severance_non_monotone_cliff
    (t : Tenure) (avg : Nat) (havg : 0 < avg) (ht : 25 ≤ countedHalfMonths t) :
    severanceFen t (3 * avg + 1) avg < severanceFen t (3 * avg) avg := by
  unfold severanceFen
  have h1 : 3 * avg ≤ 3 * avg := Nat.le_refl _
  have h2 : ¬ (3 * avg + 1 ≤ 3 * avg) := by omega
  simp only [h1, ↓reduceIte, h2]
  have hmin : min (countedHalfMonths t) 24 = 24 := Nat.min_eq_right (by omega)
  rw [hmin]
  have hmul : 24 * (3 * avg) + 2 ≤ countedHalfMonths t * (3 * avg) := by
    have hstep : 25 * (3 * avg) ≤ countedHalfMonths t * (3 * avg) :=
      Nat.mul_le_mul_right (3 * avg) ht
    omega
  omega

/-- 违法解除/终止劳动合同赔偿金（《劳动合同法》第87条、实施条例第25条）：经济补偿标准的二倍。 -/
def unlawfulTerminationDamagesFen (t : Tenure) (wageFen localAvgWageFen : Nat) : Nat :=
  2 * severanceFen t wageFen localAvgWageFen

theorem unlawful_damages_eq_two_times_severance (t : Tenure) (w avg : Nat) :
    unlawfulTerminationDamagesFen t w avg = 2 * severanceFen t w avg := rfl

/--
**具体公众算例定理（20年工龄、社平工资 10,000 元）**：
- 月薪 30,000 元（3,000,000 分）：N = 600,000 元，违法解除赔偿金 2N = 1,200,000 元；
- 月薪 30,001 元（3,000,100 分）：N = 360,000 元，违法解除赔偿金 2N = 720,000 元；
多赚 1 元月薪，合法补偿暴跌 240,000 元，违法赔偿暴跌 480,000 元！
-/
theorem severance_cliff_concrete_20y :
    let t : Tenure := { fullYears := 20, extraMonths := 0 }
    let avgFen := 1_000_000        -- 10,000.00 元
    let wageBefore := 3_000_000    -- 30,000.00 元
    let wageAfter := 3_000_100     -- 30,001.00 元
    severanceFen t wageBefore avgFen = 60_000_000 ∧
    severanceFen t wageAfter avgFen = 36_000_000 ∧
    unlawfulTerminationDamagesFen t wageBefore avgFen = 120_000_000 ∧
    unlawfulTerminationDamagesFen t wageAfter avgFen = 72_000_000 := by
  decide

/--
**修法建议草案模型（解除“双封顶”耦合）**：
修改《劳动合同法》第47条第2款，仅保留“月工资高于三倍社平工资时按三倍社平工资作为基数封顶”，
废除对高薪长工龄人群额外施加的“最高不超过十二年”突变截断。
-/
def severancePatchedFen (t : Tenure) (wageFen localAvgWageFen : Nat) : Nat :=
  let cappedBase := min wageFen (3 * localAvgWageFen)
  (countedHalfMonths t * cappedBase) / 2

/-- 修法补丁证明（一）：关于工资单调不减（彻底消灭多赚1元少拿24万的悬崖）。 -/
theorem severance_patched_monotone_wage (t : Tenure) (avg w₁ w₂ : Nat) (hw : w₁ ≤ w₂) :
    severancePatchedFen t w₁ avg ≤ severancePatchedFen t w₂ avg := by
  unfold severancePatchedFen
  have hbase : min w₁ (3 * avg) ≤ min w₂ (3 * avg) := by omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hbase)

/-- 修法补丁证明（二）：关于工龄单调不减（工龄越长，补偿不低于工龄较短者）。 -/
theorem severance_patched_monotone_tenure (t₁ t₂ : Tenure) (w avg : Nat)
    (ht : countedHalfMonths t₁ ≤ countedHalfMonths t₂) :
    severancePatchedFen t₁ w avg ≤ severancePatchedFen t₂ w avg := by
  unfold severancePatchedFen
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ ht)

/--
**修法备选方案 B（保留 36 倍社平总额上限，消除跨越 3 倍线骤降断崖）**：
若立法政策仍希望控制高薪长期员工总封顶成本，应直接设置统一的总额上限 `12 × (3 * avg) = 36 * avg`，
而非仅在 `wage > 3 * avg` 时突然截断年限。该方案同样满足对工资与工龄的全局单调性。
-/
def severancePatchedTotalCapFen (t : Tenure) (wageFen localAvgWageFen : Nat) : Nat :=
  min (severancePatchedFen t wageFen localAvgWageFen) (36 * localAvgWageFen)

theorem severance_total_cap_monotone_wage (t : Tenure) (avg w₁ w₂ : Nat) (hw : w₁ ≤ w₂) :
    severancePatchedTotalCapFen t w₁ avg ≤ severancePatchedTotalCapFen t w₂ avg := by
  unfold severancePatchedTotalCapFen
  have h1 := severance_patched_monotone_wage t avg w₁ w₂ hw
  omega

theorem severance_total_cap_monotone_tenure (t₁ t₂ : Tenure) (w avg : Nat)
    (ht : countedHalfMonths t₁ ≤ countedHalfMonths t₂) :
    severancePatchedTotalCapFen t₁ w avg ≤ severancePatchedTotalCapFen t₂ w avg := by
  unfold severancePatchedTotalCapFen
  have h1 := severance_patched_monotone_tenure t₁ t₂ w avg ht
  omega

/--
代通知金与经济补偿对应不同的给付事由。
- 《劳动合同法实施条例》第20条：代通知金按“该劳动者**上一个月**的工资标准确定”；
- 《劳动合同法》第47条第3款：经济补偿月工资按“解除或者终止前**十二个月的平均工资**”确定。
在上月工资低于此前平均水平的算例中，定理比较这两项给付各自的工资基数。
经济补偿的适用事由和代通知金的适用事由须分别核实。
-/
def noticePayFen (lastMonthWageFen : Nat) : Nat := lastMonthWageFen

def avg12MonthWageFen (last12MonthsTotalFen : Nat) : Nat := last12MonthsTotalFen / 12

theorem notice_pay_base_divergence :
    let lastMonth := 800_000           -- 上一个月工资 8,000 元
    let prev11Total := 11 * 1_600_000  -- 前11个月含奖金均薪 16,000 元
    noticePayFen lastMonth < avg12MonthWageFen (prev11Total + lastMonth) := by
  decide

/-- 一期比较过的候选方案：将代通知金的工资基数取为前十二个月平均工资。 -/
def noticePayPatchedFen (last12MonthsTotalFen : Nat) : Nat :=
  avg12MonthWageFen last12MonthsTotalFen

theorem notice_pay_patched_eq_severance_base (last12MonthsTotalFen : Nat) :
    noticePayPatchedFen last12MonthsTotalFen = avg12MonthWageFen last12MonthsTotalFen :=
  rfl

/--
《劳动合同法》第14条第2款第(三)项句末“续订劳动合同的”的两种历史解读，
供比较同一事实在两种假设下的结果。`employeeUnilateral` 采劳动者单方续订口径，
`mutualConsentOnly` 另要求单位同意。二者均须满足款首和第（三）项的其他条件。
解释（二）第10条明确了次数条件；具体案件的时际适用与续订口径由调用方核实。
-/
inductive Art14SecondTermInterpretation where
  | employeeUnilateral
  | mutualConsentOnly
  deriving DecidableEq, Repr

structure SecondTermCase where
  consecutiveFixedContracts : Nat
  noArt39Or40Exclusion : Bool  -- 第39条（过失性辞退）及第40条第1/2项（医疗期满/不能胜任等无过失性辞退）排除情形均不存在
  employeeRequestsRenewal : Bool
  employerConsentsRenewal : Bool
  deriving DecidableEq, Repr

private def openEndedOnRenewal (interp : Art14SecondTermInterpretation)
    (twoTerms noExclusion employeeWilling employerConsents : Bool) : Bool :=
  twoTerms && noExclusion && employeeWilling &&
  match interp with
  | .employeeUnilateral => true
  | .mutualConsentOnly => employerConsents

/-- 原有的计数入口，假定劳动者未提出订立固定期限合同。 -/
def mustSignOpenEnded (interp : Art14SecondTermInterpretation) (c : SecondTermCase) : Bool :=
  openEndedOnRenewal interp (decide (2 ≤ c.consecutiveFixedContracts))
    c.noArt39Or40Exclusion c.employeeRequestsRenewal c.employerConsentsRenewal

/-- 同一事实在上述两种解释假设下产生不同结果。 -/
theorem art14_interpretation_divergence :
    let caseFact : SecondTermCase :=
      { consecutiveFixedContracts := 2
        noArt39Or40Exclusion := true
        employeeRequestsRenewal := true
        employerConsentsRenewal := false }
    mustSignOpenEnded .employeeUnilateral caseFact = true ∧
    mustSignOpenEnded .mutualConsentOnly caseFact = false := by
  decide

/-- 解释（二）第10条第（三）项。用人单位变换了订约主体后仍须逐项确认的事实。 -/
structure SignatoryChange where
  notForEmployeeReason : Bool
  sameWorkplace : Bool
  samePost : Bool
  employerContinuesManagement : Bool
  deriving DecidableEq, Repr

/-- 四项各自的事实前提。第（一）项取依法核定的累计时长已满的整月数；
第（二）项须有期满后自动续延的约定；第（四）项须已藉该其他行为再次订约，
其是否构成违反诚信原则的规避，由裁判者认定。 -/
inductive Art10Ground where
  | negotiatedExtension (cumulativeWholeMonths : Nat)
  | agreedAutomaticExtension
  | changedSignatory (facts : SignatoryChange)
  | otherRecontracting (badFaithEvasionFound : Bool)
  deriving DecidableEq, Repr

/-- 届满须对应同一事实：分别为协商延长期、约定自动续延期、变换主体或再次订约的合同期限。 -/
structure Art10Event where
  ground : Art10Ground
  termExpired : Bool
  deriving DecidableEq, Repr

def Art10Event.qualifies (event : Art10Event) : Bool :=
  event.termExpired && match event.ground with
    | .negotiatedExtension months => decide (12 ≤ months)
    | .agreedAutomaticExtension => true
    | .changedSignatory f =>
        f.notForEmployeeReason && f.sameWorkplace && f.samePost && f.employerContinuesManagement
    | .otherRecontracting evasion => evasion

/-- 仅传入本次续订所涉连续用工链的事实。普通次数须按第97条第1款起算：
2008-01-01尚存续的施行前合同，自本法施行后续订固定期限合同时开始计次。
普通路径满二次，或第10条适用于本案且至少一个完整情形成立，即满足次数条件。 -/
def twoFixedTermsEstablished (actualConsecutive : Nat) (art10Applies : Bool)
    (events : List Art10Event) : Bool :=
  decide (2 ≤ actualConsecutive) || (art10Applies && events.any Art10Event.qualifies)

inductive RenewalChoice where
  | noRenewal
  | proposesRenewal
  | agreesToRenewal
  | proposesFixedTerm
  deriving DecidableEq, Repr

structure Art14RenewalCase where
  actualConsecutive : Nat
  art10Applies : Bool  -- 法释〔2025〕12号自2025-09-01施行，个案适用由外部确认
  events : List Art10Event
  noArt39Or40Exclusion : Bool
  employeeChoice : RenewalChoice
  employerConsentsRenewal : Bool
  deriving DecidableEq, Repr

/-- 只判断给定口径下第14条第2款第（三）项的义务。劳动者提出订立固定期限合同时，
应选 `proposesFixedTerm`。其他订立无固定期限合同的依据须另行审查。 -/
def mustSignOpenEndedWithArt10 (interp : Art14SecondTermInterpretation) (c : Art14RenewalCase) : Bool :=
  let willing := match c.employeeChoice with
    | .proposesRenewal | .agreesToRenewal => true
    | .noRenewal | .proposesFixedTerm => false
  openEndedOnRenewal interp (twoFixedTermsEstablished c.actualConsecutive c.art10Applies c.events)
    c.noArt39Or40Exclusion willing c.employerConsentsRenewal

theorem art10_negotiated_extension_iff (months : Nat) (expired : Bool) :
    (Art10Event.mk (.negotiatedExtension months) expired).qualifies = true ↔
      12 ≤ months ∧ expired = true := by
  simp [Art10Event.qualifies, and_comm]

theorem art10_automatic_extension (expired : Bool) :
    (Art10Event.mk .agreedAutomaticExtension expired).qualifies = expired := by
  simp [Art10Event.qualifies]

theorem art10_changed_signatory_iff (f : SignatoryChange) (expired : Bool) :
    (Art10Event.mk (.changedSignatory f) expired).qualifies = true ↔
      expired = true ∧ f.notForEmployeeReason = true ∧ f.sameWorkplace = true ∧
      f.samePost = true ∧ f.employerContinuesManagement = true := by
  simp [Art10Event.qualifies, and_assoc]

theorem art10_other_recontracting_iff (evasion expired : Bool) :
    (Art10Event.mk (.otherRecontracting evasion) expired).qualifies = true ↔
      evasion = true ∧ expired = true := by
  simp [Art10Event.qualifies, and_comm]

theorem art10_two_terms_iff (actual : Nat) (applies : Bool) (events : List Art10Event) :
    twoFixedTermsEstablished actual applies events = true ↔
      2 ≤ actual ∨ (applies = true ∧ ∃ e ∈ events, e.qualifies = true) := by
  simp [twoFixedTermsEstablished]

theorem art10_two_terms_false_iff (actual : Nat) (applies : Bool) (events : List Art10Event) :
    twoFixedTermsEstablished actual applies events = false ↔
      actual < 2 ∧ (applies = true → ∀ e ∈ events, e.qualifies = false) := by
  simp [twoFixedTermsEstablished]

theorem art10_joint_renewal_iff (interp : Art14SecondTermInterpretation) (c : Art14RenewalCase) :
    mustSignOpenEndedWithArt10 interp c = true ↔
      twoFixedTermsEstablished c.actualConsecutive c.art10Applies c.events = true ∧
      c.noArt39Or40Exclusion = true ∧
      (c.employeeChoice = .proposesRenewal ∨ c.employeeChoice = .agreesToRenewal) ∧
      (interp = .employeeUnilateral ∨ c.employerConsentsRenewal = true) := by
  cases interp <;> cases h : c.employeeChoice <;>
    simp [mustSignOpenEndedWithArt10, openEndedOnRenewal, h, and_assoc]

theorem art10_fixed_term_request_excluded (interp : Art14SecondTermInterpretation) (c : Art14RenewalCase) :
    mustSignOpenEndedWithArt10 interp { c with employeeChoice := .proposesFixedTerm } = false := by
  simp [mustSignOpenEndedWithArt10, openEndedOnRenewal]

theorem art10_consent_readings (c : Art14RenewalCase) :
    mustSignOpenEndedWithArt10 .mutualConsentOnly c =
      (mustSignOpenEndedWithArt10 .employeeUnilateral c && c.employerConsentsRenewal) := by
  simp [mustSignOpenEndedWithArt10, openEndedOnRenewal]

/-- 第10条不适用时，原有计数入口在其可表达的劳动者选择上逐案一致。 -/
theorem art10_ordinary_count_compatible (interp : Art14SecondTermInterpretation)
    (c : SecondTermCase) (events : List Art10Event) :
    mustSignOpenEndedWithArt10 interp
      ⟨c.consecutiveFixedContracts, false, events, c.noArt39Or40Exclusion,
       if c.employeeRequestsRenewal then .proposesRenewal else .noRenewal, c.employerConsentsRenewal⟩ =
      mustSignOpenEnded interp c := by
  cases h : c.employeeRequestsRenewal <;>
    simp [mustSignOpenEndedWithArt10, twoFixedTermsEstablished, mustSignOpenEnded, h]

/-- 一个已证普通合同。第二行两件事实各缺一个条件，不能拼成一件已届满的足年延长。 -/
theorem art10_extension_boundary_examples :
    twoFixedTermsEstablished 1 true [⟨.negotiatedExtension 12, true⟩] = true ∧
    twoFixedTermsEstablished 1 true
      [⟨.negotiatedExtension 11, true⟩, ⟨.negotiatedExtension 12, false⟩] = false := by decide

theorem art10_renewal_example :
    let c : Art14RenewalCase :=
      { actualConsecutive := 1, art10Applies := true, events := [⟨.negotiatedExtension 12, true⟩],
        noArt39Or40Exclusion := true, employeeChoice := .proposesRenewal, employerConsentsRenewal := false }
    mustSignOpenEndedWithArt10 .employeeUnilateral c = true ∧
    mustSignOpenEndedWithArt10 .mutualConsentOnly c = false ∧
    mustSignOpenEndedWithArt10 .employeeUnilateral { c with employeeChoice := .proposesFixedTerm } = false := by
  decide

/-- The adjudicator has verified the total count, exclusions, request and
whether Interpretation II governs this renewal. Its applicability also
needs to be confirmed for an ordinary second contract without Art. 10 events. -/
structure CurrentRenewalCase where
  facts : Art14RenewalCase
  interpretationApplies : Bool
  deriving DecidableEq, Repr

/-- The nationwide rule as applied in the Supreme People's Court's renewal
example. Interpretations for earlier facts remain available for comparison. -/
def article14CurrentCandidate : Interpretation.Candidate CurrentRenewalCase where
  id := "labor-interp-ii-arts-10-11"
  provisionId := "/cn/law/labor_contract_law/art14/p2/i3"
  methods := [.systematic]
  basis := ⟨.judicialInterpretation, "劳动争议司法解释（二）第10、11条", "法释〔2025〕12号",
    some 20250901, none, "续订请求适用该解释且事实已核实"⟩
  status := .activeAuthoritative
  applies := fun scenario => scenario.interpretationApplies = true
  holds := fun scenario => mustSignOpenEndedWithArt10 .employeeUnilateral scenario.facts = true

/-- The current rule entry. Missing facts, an inactive source or application
of some other temporal rule leaves this authority-specific inquiry open. -/
def mustSignOpenEndedAt (day : Nat) (scenario : Option CurrentRenewalCase) : Option Bool := do
  let c ← scenario
  if article14CurrentCandidate.basis.activeOn day && c.interpretationApplies then
    return mustSignOpenEndedWithArt10 .employeeUnilateral c.facts
  else none

theorem current_renewal_agrees_with_interpretation (day : Nat) (c : CurrentRenewalCase)
    (result : Bool) :
    mustSignOpenEndedAt day (some c) = some result ↔
      Interpretation.ConclusionAt [article14CurrentCandidate] day c (result = true) := by
  cases hdate : article14CurrentCandidate.basis.activeOn day <;>
    cases happ : c.interpretationApplies <;>
    cases hresult : mustSignOpenEndedWithArt10 .employeeUnilateral c.facts <;>
    cases result <;>
    simp [mustSignOpenEndedAt, Interpretation.ConclusionAt, Interpretation.Candidate.eligibleAt,
      Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet,
      article14CurrentCandidate, Interpretation.AuthorityBasis.activeOn, happ, hresult] at *

theorem current_renewal_employer_consent_irrelevant (day : Nat) (c : CurrentRenewalCase) (b : Bool) :
    mustSignOpenEndedAt day (some { c with facts := { c.facts with employerConsentsRenewal := b } }) =
      mustSignOpenEndedAt day (some c) := by
  simp [mustSignOpenEndedAt, mustSignOpenEndedWithArt10, openEndedOnRenewal]

private def confirmedRenewal : CurrentRenewalCase :=
  ⟨⟨1, true, [⟨.negotiatedExtension 12, true⟩], true, .proposesRenewal, false⟩, true⟩

theorem current_renewal_cutover_and_open_questions :
    mustSignOpenEndedAt 20250831 (some confirmedRenewal) = none ∧
    mustSignOpenEndedAt 20250901 (some confirmedRenewal) = some true ∧
    mustSignOpenEndedAt 20250901 (some { confirmedRenewal with interpretationApplies := false }) =
      none ∧
    mustSignOpenEndedAt 20250901 none = none ∧
    mustSignOpenEndedAt 20250901
      (some { confirmedRenewal with facts := { confirmedRenewal.facts with
        employeeChoice := .proposesFixedTerm } }) = some false ∧
    mustSignOpenEndedAt 20250901
      (some { confirmedRenewal with facts := { confirmedRenewal.facts with
        noArt39Or40Exclusion := false } }) = some false := by decide

/-- 未签书面劳动合同双倍工资差额封顶月数（第82条第1款 + 实施条例第6条、第7条：最多11个月）。 -/
def doubleWagePenaltyMonths (monthsWithoutContract : Nat) : Nat :=
  if monthsWithoutContract ≤ 1 then 0
  else min (monthsWithoutContract - 1) 11

theorem double_wage_max_11_months (m : Nat) : doubleWagePenaltyMonths m ≤ 11 := by
  unfold doubleWagePenaltyMonths
  split <;> omega

end CnLaw.Semantics.LaborContract
