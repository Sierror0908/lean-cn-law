import Init

/-!
# CnLaw.Semantics.WorkInjuryDeathLumpSum — 《工伤保险条例》因工死亡丧葬补助金与一次性工亡补助金语义建模与守恒证明

本模块基于仓库已收录的 `corpus/work_injury_regulation_articles_39_41.md`（《工伤保险条例》，中华人民共和国国务院令第 586 号修改决定，2010 年 12 月 20 日公布，2011 年 1 月 1 日起施行，第 9、11、15 行），对第三十九条第一款第（一）项丧葬补助金与第（三）项一次性工亡补助金的法定倍数计算、合并总额守恒及年度统计参数外置规则进行 Lean 4 正面核验。

计量口径：货币金额统一以整数“分”（`Nat`，1 元 = 100 分）计量；因工死亡认定状态以及两项年度统计参数（统筹地区上年度职工月平均工资、上一年度全国城镇居民人均可支配收入）均以 `Option` 外置输入，缺失时返回 `none`，不将年度统计数据硬编码为常量，亦不静默归零。

## 核验内容

1. **丧葬补助金 6 倍计发规则**（第 39 条第 1 款第（一）项）：依据“第三十九条 职工因工死亡，其近亲属按照下列规定从工伤保险基金领取丧葬补助金、供养亲属抚恤金和一次性工亡补助金：”及“(一)丧葬补助金为6个月的统筹地区上年度职工月平均工资；”，经证明丧葬补助金恒等于外置月平均工资（分）乘以 6，并随该参数单调递增且按每增 1 分增 6 分线性增长。
2. **一次性工亡补助金 20 倍计发规则**（第 39 条第 1 款第（三）项）：依据“(三)一次性工亡补助金标准为上一年度全国城镇居民人均可支配收入的20倍。”，经证明一次性工亡补助金恒等于外置上一年度全国城镇居民人均可支配收入（分）乘以 20，并随该参数单调递增且按每增 1 分增 20 分线性增长。
3. **两项一次性给付合并总额守恒与无重复计算**（第 39 条第 1 款第（一）（三）项）：经证明两项合计恒等于丧葬补助金与一次性工亡补助金之和，扣除任一项后精确还原另一项，不存在重复计发或截断损失；任一前置事实或年度统计参数缺失（`none`）均返回 `none`。具体算例：统筹地区上年度职工月平均工资 10,000.00 元（1,000,000 分）、上一年度全国城镇居民人均可支配收入 51,821.00 元（5,182,100 分）时，丧葬补助金为 60,000.00 元（6,000,000 分），一次性工亡补助金为 1,036,420.00 元（103,642,000 分），两项合计 1,096,420.00 元（109,642,000 分）。

建模边界：本模块与既有 `CnLaw/Semantics/Social/WorkInjury/SurvivorPension.lean`（仅建模第 39 条第 1 款第（二）项供养亲属抚恤金地区封顶分摊口径）条文分项不重叠、分工互补；本模块不建模第 39 条第 1 款第（二）项供养亲属抚恤金、第 39 条第 2 款与第 3 款伤残职工停工留薪期内及期满后死亡转待遇、第 41 条下落不明预支 50% 及近亲属内部遗产或抚恤分割，亦不建模因工死亡工伤认定事实——上述事实及年度统计公报数值由外部核定。
-/

namespace CnLaw.Semantics.WorkInjuryDeathLumpSum

/-! ## 一、法定倍数计算与外置参数结构（第 39 条第 1 款第（一）（三）项） -/

/-- 丧葬补助金计算（第 39 条第 1 款第（一）项，单位：分）：“(一)丧葬补助金为6个月的统筹地区上年度职工月平均工资；”。 -/
def funeralGrantFen (localPrevYearMonthlyAvgWageFen : Nat) : Nat :=
  localPrevYearMonthlyAvgWageFen * 6

/-- 一次性工亡补助金计算（第 39 条第 1 款第（三）项，单位：分）：“(三)一次性工亡补助金标准为上一年度全国城镇居民人均可支配收入的20倍。”。 -/
def oneTimeDeathGrantFen (nationalPrevYearUrbanDisposableIncomeFen : Nat) : Nat :=
  nationalPrevYearUrbanDisposableIncomeFen * 20

/-- 因工死亡两项一次性补助金核定输入：因工死亡认定及两项年度统计参数均以外置 `Option` 承载（单位：分）。 -/
structure DeathLumpSumInput where
  /-- 职工因工死亡认定是否成立（`none` 表示尚未认定）。 -/
  workRelatedDeath : Option Bool
  /-- 统筹地区上年度职工月平均工资（分，`none` 表示尚未提供）。 -/
  localPrevYearMonthlyAvgWageFen : Option Nat
  /-- 上一年度全国城镇居民人均可支配收入（分，`none` 表示尚未提供）。 -/
  nationalPrevYearUrbanDisposableIncomeFen : Option Nat
  deriving DecidableEq, Repr

/-- 两项一次性工亡待遇核定明细（单位：分）。 -/
structure DeathLumpSumResult where
  /-- 丧葬补助金（分）。 -/
  funeralFen : Nat
  /-- 一次性工亡补助金（分）。 -/
  oneTimeDeathFen : Nat
  /-- 两项合并总额（分）。 -/
  combinedTotalFen : Nat
  deriving DecidableEq, Repr

/-- 因工死亡两项一次性补助金核定结果：区分依法领取与不适用两种情形。 -/
inductive DeathLumpSumOutcome where
  | entitled (res : DeathLumpSumResult)
  | notApplicable
  deriving DecidableEq, Repr

/-- 单独核定丧葬补助金（第 39 条第 1 款第（一）项）：因工死亡成立且提供月平均工资时返回金额（分），不适用返回 `some 0` 以外的独立判定由总函数承载；此处仅在事实齐备时输出。 -/
def evalFuneralGrantOnly (workRelatedDeath : Option Bool) (monthlyAvgWageFen : Option Nat) : Option Nat :=
  match workRelatedDeath, monthlyAvgWageFen with
  | some true, some w => some (funeralGrantFen w)
  | _, _ => none

/-- 单独核定一次性工亡补助金（第 39 条第 1 款第（三）项）：因工死亡成立且提供全国城镇居民人均可支配收入时返回金额（分）。 -/
def evalOneTimeDeathGrantOnly (workRelatedDeath : Option Bool) (urbanIncomeFen : Option Nat) : Option Nat :=
  match workRelatedDeath, urbanIncomeFen with
  | some true, some y => some (oneTimeDeathGrantFen y)
  | _, _ => none

/-- 综合核定丧葬补助金与一次性工亡补助金（第 39 条第 1 款第（一）（三）项）：前置事实或任一统计参数缺失均返回 `none`，非因工死亡返回 `notApplicable`。 -/
def evalDeathLumpSum (inp : DeathLumpSumInput) : Option DeathLumpSumOutcome :=
  match inp.workRelatedDeath with
  | none => none
  | some false => some .notApplicable
  | some true =>
    match inp.localPrevYearMonthlyAvgWageFen, inp.nationalPrevYearUrbanDisposableIncomeFen with
    | some w, some y =>
      let f := funeralGrantFen w
      let o := oneTimeDeathGrantFen y
      some (.entitled ⟨f, o, f + o⟩)
    | _, _ => none

/-! ## 二、公式精确性、总额守恒与单调性定理（第 39 条第 1 款） -/

/-- 丧葬补助金精确公式定理（第 39 条第 1 款第（一）项）：金额恒等于月平均工资（分）乘以 6。 -/
theorem art39_funeral_exact (w : Nat) :
    funeralGrantFen w = w * 6 := rfl

/-- 一次性工亡补助金精确公式定理（第 39 条第 1 款第（三）项）：金额恒等于全国城镇居民人均可支配收入（分）乘以 20。 -/
theorem art39_one_time_exact (y : Nat) :
    oneTimeDeathGrantFen y = y * 20 := rfl

/-- 两项合计总额守恒定理（第 39 条第 1 款第（一）（三）项）：核定成立时，丧葬补助金与一次性工亡补助金之和恒等于合并总额。 -/
theorem art39_combined_total_conserved (inp : DeathLumpSumInput) (res : DeathLumpSumResult)
    (h : evalDeathLumpSum inp = some (.entitled res)) :
    res.funeralFen + res.oneTimeDeathFen = res.combinedTotalFen := by
  unfold evalDeathLumpSum at h
  cases hw : inp.workRelatedDeath with
  | none => simp [hw] at h
  | some b =>
    cases b with
    | false => simp [hw] at h
    | true =>
      cases hWage : inp.localPrevYearMonthlyAvgWageFen with
      | none => simp [hw, hWage] at h
      | some w =>
        cases hInc : inp.nationalPrevYearUrbanDisposableIncomeFen with
        | none => simp [hw, hWage, hInc] at h
        | some y =>
          simp [hw, hWage, hInc] at h
          subst h
          rfl

/-- 无重复计算与可逆拆解定理（第 39 条第 1 款第（一）（三）项）：合并总额减去任一项精确还原另一项。 -/
theorem art39_no_double_counting (inp : DeathLumpSumInput) (res : DeathLumpSumResult)
    (h : evalDeathLumpSum inp = some (.entitled res)) :
    res.combinedTotalFen - res.funeralFen = res.oneTimeDeathFen ∧
    res.combinedTotalFen - res.oneTimeDeathFen = res.funeralFen := by
  have hsum := art39_combined_total_conserved inp res h
  omega

/-- 丧葬补助金单调性定理（第 39 条第 1 款第（一）项）：统筹地区上年度月平均工资越高，丧葬补助金不少于较低标准。 -/
theorem art39_funeral_monotone (w1 w2 : Nat) (h : w1 ≤ w2) :
    funeralGrantFen w1 ≤ funeralGrantFen w2 := by
  unfold funeralGrantFen
  omega

/-- 一次性工亡补助金单调性定理（第 39 条第 1 款第（三）项）：全国城镇居民人均可支配收入越高，一次性工亡补助金不少于较低标准。 -/
theorem art39_one_time_monotone (y1 y2 : Nat) (h : y1 ≤ y2) :
    oneTimeDeathGrantFen y1 ≤ oneTimeDeathGrantFen y2 := by
  unfold oneTimeDeathGrantFen
  omega

/-- 合并总额联合单调性定理（第 39 条第 1 款第（一）（三）项）：两项年度统计参数同时不减时，合并总额单调不减。 -/
theorem art39_combined_monotone (w1 w2 y1 y2 : Nat) (hw : w1 ≤ w2) (hy : y1 ≤ y2) :
    funeralGrantFen w1 + oneTimeDeathGrantFen y1 ≤
    funeralGrantFen w2 + oneTimeDeathGrantFen y2 := by
  unfold funeralGrantFen oneTimeDeathGrantFen
  omega

/-- 丧葬补助金线性增量定理（第 39 条第 1 款第（一）项）：月平均工资每增加 `d` 分，丧葬补助金精确增加 `6 * d` 分。 -/
theorem art39_funeral_linear_increment (w d : Nat) :
    funeralGrantFen (w + d) = funeralGrantFen w + d * 6 := by
  unfold funeralGrantFen
  omega

/-- 一次性工亡补助金线性增量定理（第 39 条第 1 款第（三）项）：人均可支配收入每增加 `d` 分，一次性工亡补助金精确增加 `20 * d` 分。 -/
theorem art39_one_time_linear_increment (y d : Nat) :
    oneTimeDeathGrantFen (y + d) = oneTimeDeathGrantFen y + d * 20 := by
  unfold oneTimeDeathGrantFen
  omega

/-- 正参数严格为正定理（第 39 条第 1 款第（一）（三）项）：当两项年度统计参数均为正时，两项补助金及合并总额均严格大于 0。 -/
theorem art39_positive_params_yield_positive_grants (w y : Nat) (hw : 0 < w) (hy : 0 < y) :
    0 < funeralGrantFen w ∧ 0 < oneTimeDeathGrantFen y ∧
    0 < funeralGrantFen w + oneTimeDeathGrantFen y := by
  unfold funeralGrantFen oneTimeDeathGrantFen
  omega

/-! ## 三、前置事实缺失保留与负例定理（第 39 条第 1 款） -/

/-- 因工死亡认定缺失保留定理（第 39 条第 1 款）：尚未认定是否因工死亡时返回 `none`。 -/
theorem art39_missing_death_fact_returns_none (inp : DeathLumpSumInput)
    (h : inp.workRelatedDeath = none) :
    evalDeathLumpSum inp = none := by
  unfold evalDeathLumpSum
  simp [h]

/-- 非因工死亡不适用定理（第 39 条第 1 款）：明确不构成因工死亡时返回 `notApplicable`。 -/
theorem art39_non_work_death_not_applicable (inp : DeathLumpSumInput)
    (h : inp.workRelatedDeath = some false) :
    evalDeathLumpSum inp = some .notApplicable := by
  unfold evalDeathLumpSum
  simp [h]

/-- 社平工资参数缺失保留定理（第 39 条第 1 款第（一）项）：统筹地区上年度职工月平均工资缺失时返回 `none`，不静默归零。 -/
theorem art39_missing_wage_returns_none (inp : DeathLumpSumInput)
    (hDeath : inp.workRelatedDeath = some true)
    (hWage : inp.localPrevYearMonthlyAvgWageFen = none) :
    evalDeathLumpSum inp = none := by
  unfold evalDeathLumpSum
  simp [hDeath, hWage]

/-- 城镇居民收入参数缺失保留定理（第 39 条第 1 款第（三）项）：全国城镇居民人均可支配收入缺失时返回 `none`，不静默归零。 -/
theorem art39_missing_income_returns_none (inp : DeathLumpSumInput)
    (hDeath : inp.workRelatedDeath = some true)
    (hInc : inp.nationalPrevYearUrbanDisposableIncomeFen = none) :
    evalDeathLumpSum inp = none := by
  unfold evalDeathLumpSum
  cases inp.localPrevYearMonthlyAvgWageFen <;> simp [hDeath, hInc]

/-! ## 四、具体算例（第 39 条第 1 款第（一）（三）项） -/

/-- 具体算例一（第 39 条第 1 款第（一）（三）项）：月平均工资 10,000.00 元（1,000,000 分）、全国城镇居民人均可支配收入 51,821.00 元（5,182,100 分）时，核验丧葬补助金 60,000.00 元、一次性工亡补助金 1,036,420.00 元及两项合计 1,096,420.00 元。 -/
theorem art39_concrete_lump_sum_example :
    evalDeathLumpSum ⟨some true, some 1000000, some 5182100⟩ =
      some (.entitled ⟨6000000, 103642000, 109642000⟩) ∧
    evalFuneralGrantOnly (some true) (some 1000000) = some 6000000 ∧
    evalOneTimeDeathGrantOnly (some true) (some 5182100) = some 103642000 := by
  decide

/-- 具体算例二（第 39 条第 1 款）：核验非因工死亡返回 `notApplicable`，三类缺失输入均返回 `none`，以及参数增加 1 元（100 分）分别带动丧葬补助金增 600 分、一次性工亡补助金增 2,000 分。 -/
theorem art39_concrete_negative_none_and_increment :
    evalDeathLumpSum ⟨some false, some 1000000, some 5182100⟩ = some .notApplicable ∧
    evalDeathLumpSum ⟨none, some 1000000, some 5182100⟩ = none ∧
    evalDeathLumpSum ⟨some true, none, some 5182100⟩ = none ∧
    evalDeathLumpSum ⟨some true, some 1000000, none⟩ = none ∧
    funeralGrantFen 1000100 - funeralGrantFen 1000000 = 600 ∧
    oneTimeDeathGrantFen 5182200 - oneTimeDeathGrantFen 5182100 = 2000 := by
  decide

/-- 演示输出。 -/
def demoOutput : String :=
  "WorkInjuryDeathLumpSum verified: funeral = 6x local monthly avg wage, one-time death = 20x national urban disposable income (16 public theorems)."

end CnLaw.Semantics.WorkInjuryDeathLumpSum
