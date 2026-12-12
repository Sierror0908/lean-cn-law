import Init

/-!
# CnLaw.Semantics.EstatePartitionFirst — 《民法典》第 1153 条遗产分割前析产顺位与份额守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）继承编
第一千一百五十三条（语料 `corpus/civil_code_succession.md` 第 165–167 行），对遗产分割前
夫妻共同所有财产的先行析分（法定一半与约定优先）、家庭共有财产中他人财产的先行分出，
以及析产后配偶份额、他人财产与被继承人遗产之间的数额守恒进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 1153 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；夫妻对共同所有财产归属的约定配偶份额
以 `Option Nat` 承载（`none` 表示无约定而适用法定一半规则，不静默归零）。

1. **夫妻共同财产先行析产与约定优先**（第 1153 条第 1 款）：“夫妻共同所有的财产，除有约定的外，遗产分割时，应当先将共同所有的财产的一半分出为配偶所有，其余的为被继承人的遗产。”
   无约定时（`none`），先将共同财产的一半分出为配偶所有，其余归入被继承人遗产
   （`art1153_marital_none_default_half`），总额为偶数分时双方份额严格相等
   （`art1153_marital_even_exact_half`）；有合法约定且约定配偶份额不超过共同财产总额时，
   依约定分出配偶份额、余额归入被继承人遗产（`art1153_marital_agreed_valid`）；
   约定配偶份额超过共同财产总额时析产不成立（`art1153_marital_agreed_exceeds_none`、
   `art1153_marital_domain_iff`）。有效析产下，配偶份额与被继承人遗产份额之和恒等于夫妻共同财产总额
   （`art1153_marital_fen_conserved`）。

2. **家庭共有财产先行分出他人财产**（第 1153 条第 2 款）：“遗产在家庭共有财产之中的，遗产分割时，应当先分出他人的财产。”
   家庭其他成员财产份额不超过家庭共有财产总额时，先行分出他人财产，余额归入被继承人遗产
   （`art1153_family_valid_split`、`art1153_family_domain_iff`）；他人份额超过总额时析产不成立
   （`art1153_family_exceeds_none`）；他人份额等于总额时，被继承人自家庭共有财产中所得遗产为 0
   （`art1153_family_all_others_zero_estate`）。有效析产下，他人财产份额与被继承人遗产份额之和
   恒等于家庭共有财产总额（`art1153_family_fen_conserved`）。

3. **先析产后继承顺位与总财产池守恒**（第 1153 条）：夫妻共同财产析产与家庭共有财产析产在程序顺位上
   均先于被继承人遗产的继承分割（`art1153_pre_partition_precedes_distribution`）。
   将被继承人个人合法财产、夫妻共同财产与家庭共有财产三类财产池合并核算时，
   分出的配偶份额、分出的家庭他人财产与最终汇总的被继承人遗产三项之和，恒等于三类原始财产池总额
   （`art1153_combined_pool_conserved`、`art1153_combined_no_agreement_estate`）。

4. **具体算例**（第 1153 条）：以夫妻共同财产 1,000,000 元（100,000,000 分）为例，无约定时
   分出配偶 50,000,000 分、余 50,000,000 分作为遗产；约定配偶占 700,000 元（70,000,000 分）时，
   分出配偶 70,000,000 分、余 30,000,000 分作为遗产；约定 100,000,000 分时遗产为 0，
   约定 100,000,001 分（超出总额 1 分）时返回 `none`（`art1153_marital_default_vs_agreed_concrete`）。
   再以家庭共有财产 600,000 元（60,000,000 分，其中他人财产 40,000,000 分）与个人财产 200,000 元
   （20,000,000 分）并入核算，分出配偶 50,000,000 分与他人 40,000,000 分后，
   被继承人遗产为 90,000,000 分，三项之和恰好等于 180,000,000 分
   （`art1153_family_and_combined_concrete`）。

建模边界：本模块不建模特定财产属于个人财产、夫妻共同财产还是家庭共有财产的权属争议认定，
不建模夫妻财产约定（第 1065 条）的书面形式与效力审查，不建模奇数分财产对半分割时 1 分余数的个案归属裁量，
亦不建模析产完成后的遗产清偿与继承分配——上述事实认定与裁量由审理者认定。与既有 `Succession/Basic.lean`
（建模析产确定后的被继承人遗产法定继承分配与遗嘱效力）分工互补，本模块专责第 1153 条遗产分割前的
先行析产顺位与份额守恒；既有 `EstateDebts.lean`（第 1153、1159、1161–1163 条）以半分为单位侧重
税款债务清偿池核算，本模块则在整分计量与 `Option Nat` 约定分支下对第 1153 条两款规则作独立完整核验。
-/

namespace CnLaw.Semantics.EstatePartitionFirst

/-! ## 一、夫妻共同所有财产先行析产（第 1153 条第 1 款） -/

/-- 第 1153 条第 1 款：“夫妻共同所有的财产，除有约定的外，遗产分割时，应当先将共同所有的财产的一半分出为配偶所有，其余的为被继承人的遗产。”
输入：夫妻共同财产总额（单位：分）及夫妻约定配偶份额（`none` 表示无约定，适用法定一半规则）。 -/
structure MaritalJointPartitionCase where
  jointPropertyFen : Nat
  agreedSpousalShareFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1153 条第 1 款：夫妻共同财产析产结果（单位：分）。 -/
structure MaritalSplitResult where
  spousalShareFen : Nat
  decedentEstateFen : Nat
  deriving Repr, DecidableEq

/-- 第 1153 条第 1 款：对夫妻共同所有财产执行先行析产。
无约定时（`none`）先分出共同财产的一半为配偶所有，其余归入被继承人遗产；
有约定时（`some agreed`），若约定配偶份额不超过共同财产总额则依约定析分，否则返回 `none`。 -/
def partitionMaritalJoint (c : MaritalJointPartitionCase) : Option MaritalSplitResult :=
  match c.agreedSpousalShareFen with
  | none =>
    let spouse := c.jointPropertyFen / 2
    some { spousalShareFen := spouse, decedentEstateFen := c.jointPropertyFen - spouse }
  | some agreed =>
    if agreed ≤ c.jointPropertyFen then
      some { spousalShareFen := agreed, decedentEstateFen := c.jointPropertyFen - agreed }
    else
      none

/-- 第 1153 条第 1 款无约定分支：无夫妻财产约定（`none`）时，恒按法定一半规则析分。 -/
theorem art1153_marital_none_default_half (jointFen : Nat) :
    partitionMaritalJoint { jointPropertyFen := jointFen, agreedSpousalShareFen := none } =
      some { spousalShareFen := jointFen / 2, decedentEstateFen := jointFen - jointFen / 2 } := by
  rfl

/-- 第 1153 条第 1 款偶数分精确对半：无约定且共同财产总额为偶数分（`2 * k`）时，配偶与被继承人各得 `k` 分。 -/
theorem art1153_marital_even_exact_half (k : Nat) :
    partitionMaritalJoint { jointPropertyFen := 2 * k, agreedSpousalShareFen := none } =
      some { spousalShareFen := k, decedentEstateFen := k } := by
  simp [partitionMaritalJoint]
  omega

/-- 第 1153 条第 1 款约定优先：有合法约定且约定配偶份额未超共同财产总额时，依约定分出配偶份额。 -/
theorem art1153_marital_agreed_valid (jointFen agreed : Nat) (h : agreed ≤ jointFen) :
    partitionMaritalJoint { jointPropertyFen := jointFen, agreedSpousalShareFen := some agreed } =
      some { spousalShareFen := agreed, decedentEstateFen := jointFen - agreed } := by
  simp [partitionMaritalJoint, h]

/-- 第 1153 条第 1 款：约定配偶份额超过夫妻共同财产总额的，析产不成立（返回 `none`）。 -/
theorem art1153_marital_agreed_exceeds_none (jointFen agreed : Nat) (h : jointFen < agreed) :
    partitionMaritalJoint { jointPropertyFen := jointFen, agreedSpousalShareFen := some agreed } = none := by
  have hNotLe : ¬ (agreed ≤ jointFen) := by omega
  simp [partitionMaritalJoint, hNotLe]

/-- 第 1153 条第 1 款定义域充要条件：夫妻共同财产析产成立，当且仅当无约定或约定配偶份额不超过共同财产总额。 -/
theorem art1153_marital_domain_iff (c : MaritalJointPartitionCase) :
    (partitionMaritalJoint c).isSome = true ↔
      match c.agreedSpousalShareFen with
      | none => True
      | some agreed => agreed ≤ c.jointPropertyFen := by
  obtain ⟨j, opt⟩ := c
  cases opt with
  | none => simp [partitionMaritalJoint]
  | some agreed =>
    by_cases h : agreed ≤ j
    · simp [partitionMaritalJoint, h]
    · simp [partitionMaritalJoint, h]

/-- 第 1153 条第 1 款守恒定理：有效析产后，配偶分得份额与被继承人遗产份额之和恒等于夫妻共同财产总额。 -/
theorem art1153_marital_fen_conserved (c : MaritalJointPartitionCase) (r : MaritalSplitResult)
    (h : partitionMaritalJoint c = some r) :
    r.spousalShareFen + r.decedentEstateFen = c.jointPropertyFen := by
  obtain ⟨j, opt⟩ := c
  cases opt with
  | none =>
    simp [partitionMaritalJoint] at h
    subst h
    dsimp
    omega
  | some agreed =>
    by_cases hLe : agreed ≤ j
    · simp [partitionMaritalJoint, hLe] at h
      subst h
      dsimp
      omega
    · simp [partitionMaritalJoint, hLe] at h

/-! ## 二、家庭共有财产先行分出他人财产（第 1153 条第 2 款） -/

/-- 第 1153 条第 2 款：“遗产在家庭共有财产之中的，遗产分割时，应当先分出他人的财产。”
输入：家庭共有财产总额（单位：分）及家庭其他成员的财产份额（单位：分）。 -/
structure FamilyCoOwnedPartitionCase where
  familyCoOwnedFen : Nat
  othersShareFen : Nat
  deriving Repr, DecidableEq

/-- 第 1153 条第 2 款：家庭共有财产析产结果（单位：分）。 -/
structure FamilySplitResult where
  othersShareFen : Nat
  decedentEstateFen : Nat
  deriving Repr, DecidableEq

/-- 第 1153 条第 2 款：对家庭共有财产先分出他人财产，余额归入被继承人遗产。 -/
def partitionFamilyCoOwned (c : FamilyCoOwnedPartitionCase) : Option FamilySplitResult :=
  if c.othersShareFen ≤ c.familyCoOwnedFen then
    some { othersShareFen := c.othersShareFen, decedentEstateFen := c.familyCoOwnedFen - c.othersShareFen }
  else
    none

/-- 第 1153 条第 2 款：他人财产份额未超过家庭共有财产总额时，先分出他人财产，余项为被继承人遗产。 -/
theorem art1153_family_valid_split (familyFen othersFen : Nat) (h : othersFen ≤ familyFen) :
    partitionFamilyCoOwned { familyCoOwnedFen := familyFen, othersShareFen := othersFen } =
      some { othersShareFen := othersFen, decedentEstateFen := familyFen - othersFen } := by
  simp [partitionFamilyCoOwned, h]

/-- 第 1153 条第 2 款：主张分出的他人财产份额超过家庭共有财产总额的，析产不成立（返回 `none`）。 -/
theorem art1153_family_exceeds_none (familyFen othersFen : Nat) (h : familyFen < othersFen) :
    partitionFamilyCoOwned { familyCoOwnedFen := familyFen, othersShareFen := othersFen } = none := by
  have hNotLe : ¬ (othersFen ≤ familyFen) := by omega
  simp [partitionFamilyCoOwned, hNotLe]

/-- 第 1153 条第 2 款定义域充要条件：家庭共有财产析产成立，当且仅当他人财产份额不超过家庭共有财产总额。 -/
theorem art1153_family_domain_iff (c : FamilyCoOwnedPartitionCase) :
    (partitionFamilyCoOwned c).isSome = true ↔ c.othersShareFen ≤ c.familyCoOwnedFen := by
  by_cases h : c.othersShareFen ≤ c.familyCoOwnedFen
  · simp [partitionFamilyCoOwned, h]
  · simp [partitionFamilyCoOwned, h]

/-- 第 1153 条第 2 款守恒定理：有效析产后，分出的他人财产与被继承人遗产份额之和恒等于家庭共有财产总额。 -/
theorem art1153_family_fen_conserved (c : FamilyCoOwnedPartitionCase) (r : FamilySplitResult)
    (h : partitionFamilyCoOwned c = some r) :
    r.othersShareFen + r.decedentEstateFen = c.familyCoOwnedFen := by
  by_cases hLe : c.othersShareFen ≤ c.familyCoOwnedFen
  · simp [partitionFamilyCoOwned, hLe] at h
    subst h
    dsimp
    omega
  · simp [partitionFamilyCoOwned, hLe] at h

/-- 第 1153 条第 2 款：家庭共有财产全部属于他人的，先分出他人财产后，被继承人自该财产池所得遗产为 0。 -/
theorem art1153_family_all_others_zero_estate (familyFen : Nat) :
    partitionFamilyCoOwned { familyCoOwnedFen := familyFen, othersShareFen := familyFen } =
      some { othersShareFen := familyFen, decedentEstateFen := 0 } := by
  simp [partitionFamilyCoOwned]

/-! ## 三、先析产后继承顺位与合并财产池守恒（第 1153 条） -/

/-- 第 1153 条：遗产分割的程序顺位阶段——先分出配偶与家庭他人财产，再对被继承人遗产进行继承分割。 -/
inductive PrePartitionStage where
  /-- 第一阶段：先析分夫妻共同所有财产（第 1153 条第 1 款） -/
  | maritalJointSeparation
  /-- 第二阶段：先分出家庭共有财产中的他人财产（第 1153 条第 2 款） -/
  | familyCoOwnedSeparation
  /-- 第三阶段：对确定后的被继承人遗产进行继承分割（转入 `Succession/Basic.lean`） -/
  | estateDistribution
  deriving Repr, DecidableEq

/-- 第 1153 条：各阶段法定程序序号（1、2 先于 3）。 -/
def stageOrder (s : PrePartitionStage) : Nat :=
  match s with
  | .maritalJointSeparation => 1
  | .familyCoOwnedSeparation => 2
  | .estateDistribution => 3

/-- 第 1153 条顺位定理：夫妻共同财产析产与家庭共有财产析产在法定程序上均严格先于遗产继承分割。 -/
theorem art1153_pre_partition_precedes_distribution :
    stageOrder .maritalJointSeparation < stageOrder .estateDistribution ∧
    stageOrder .familyCoOwnedSeparation < stageOrder .estateDistribution := by
  decide

/-- 第 1153 条：三类财产池合并析产输入——个人合法财产（单位：分）、夫妻共同财产与家庭共有财产。 -/
structure CombinedPrePartitionCase where
  separatePropertyFen : Nat
  marital : MaritalJointPartitionCase
  family : FamilyCoOwnedPartitionCase
  deriving Repr, DecidableEq

/-- 第 1153 条：合并析产汇总结果（单位：分）。 -/
structure PrePartitionSummary where
  spousalShareFen : Nat
  othersShareFen : Nat
  decedentEstateFen : Nat
  deriving Repr, DecidableEq

/-- 第 1153 条：综合执行夫妻共同财产析产与家庭共有财产析产，并汇总被继承人的全部遗产。 -/
def computePrePartitionSummary (c : CombinedPrePartitionCase) : Option PrePartitionSummary :=
  match partitionMaritalJoint c.marital, partitionFamilyCoOwned c.family with
  | some m, some f =>
    some
      { spousalShareFen := m.spousalShareFen
      , othersShareFen := f.othersShareFen
      , decedentEstateFen := c.separatePropertyFen + m.decedentEstateFen + f.decedentEstateFen
      }
  | _, _ => none

/-- 第 1153 条总守恒定理：合并析产完成后，配偶份额、家庭他人财产与被继承人遗产三项之和，
恒等于个人合法财产、夫妻共同财产与家庭共有财产三类原始财产池总额。 -/
theorem art1153_combined_pool_conserved (c : CombinedPrePartitionCase) (s : PrePartitionSummary)
    (h : computePrePartitionSummary c = some s) :
    s.spousalShareFen + s.othersShareFen + s.decedentEstateFen =
      c.separatePropertyFen + c.marital.jointPropertyFen + c.family.familyCoOwnedFen := by
  unfold computePrePartitionSummary at h
  cases hm : partitionMaritalJoint c.marital with
  | none => simp [hm] at h
  | some m =>
    cases hf : partitionFamilyCoOwned c.family with
    | none => simp [hm, hf] at h
    | some f =>
      simp [hm, hf] at h
      subst h
      dsimp
      have h1 := art1153_marital_fen_conserved c.marital m hm
      have h2 := art1153_family_fen_conserved c.family f hf
      omega

/-- 第 1153 条：无夫妻财产约定且家庭他人份额合法时，合并析产恒成立且精确归集被继承人遗产。 -/
theorem art1153_combined_no_agreement_estate (sep joint family others : Nat)
    (hOthers : others ≤ family) :
    computePrePartitionSummary
      { separatePropertyFen := sep
      , marital := { jointPropertyFen := joint, agreedSpousalShareFen := none }
      , family := { familyCoOwnedFen := family, othersShareFen := others }
      } =
      some
        { spousalShareFen := joint / 2
        , othersShareFen := others
        , decedentEstateFen := sep + (joint - joint / 2) + (family - others)
        } := by
  simp [computePrePartitionSummary, partitionMaritalJoint, partitionFamilyCoOwned, hOthers]

/-! ## 四、具体算例核验（第 1153 条） -/

/-- 第 1153 条具体算例（一）：以夫妻共同财产 1,000,000 元（100,000,000 分）为例，
核验无约定对半（50,000,000 / 50,000,000）、约定配偶占 700,000 元（70,000,000 / 30,000,000）、
约定全归配偶（100,000,000 / 0）及约定超出总额 1 分（100,000,001 → `none`）四种情形。 -/
theorem art1153_marital_default_vs_agreed_concrete :
    partitionMaritalJoint { jointPropertyFen := 100000000, agreedSpousalShareFen := none } =
      some { spousalShareFen := 50000000, decedentEstateFen := 50000000 } ∧
    partitionMaritalJoint { jointPropertyFen := 100000000, agreedSpousalShareFen := some 70000000 } =
      some { spousalShareFen := 70000000, decedentEstateFen := 30000000 } ∧
    partitionMaritalJoint { jointPropertyFen := 100000000, agreedSpousalShareFen := some 100000000 } =
      some { spousalShareFen := 100000000, decedentEstateFen := 0 } ∧
    partitionMaritalJoint { jointPropertyFen := 100000000, agreedSpousalShareFen := some 100000001 } =
      none := by
  decide

/-- 第 1153 条具体算例（二）：以家庭共有财产 600,000 元（60,000,000 分）核验他人财产 400,000 元、
600,000 元与超出 1 分（60,000,001 分）三种情形，并并入个人财产 200,000 元与夫妻共同财产 1,000,000 元
核验合并析产结果（配偶 50,000,000 + 他人 40,000,000 + 遗产 90,000,000 = 180,000,000 分）。 -/
theorem art1153_family_and_combined_concrete :
    partitionFamilyCoOwned { familyCoOwnedFen := 60000000, othersShareFen := 40000000 } =
      some { othersShareFen := 40000000, decedentEstateFen := 20000000 } ∧
    partitionFamilyCoOwned { familyCoOwnedFen := 60000000, othersShareFen := 60000000 } =
      some { othersShareFen := 60000000, decedentEstateFen := 0 } ∧
    partitionFamilyCoOwned { familyCoOwnedFen := 60000000, othersShareFen := 60000001 } =
      none ∧
    computePrePartitionSummary
      { separatePropertyFen := 20000000
      , marital := { jointPropertyFen := 100000000, agreedSpousalShareFen := none }
      , family := { familyCoOwnedFen := 60000000, othersShareFen := 40000000 }
      } =
      some
        { spousalShareFen := 50000000
        , othersShareFen := 40000000
        , decedentEstateFen := 90000000
        } := by
  decide

/-- Main.lean 演示输出入口：展示第 1153 条夫妻共同财产与家庭共有财产先析产后继承算例。 -/
def demoOutput : IO Unit := do
  let combined : CombinedPrePartitionCase :=
    { separatePropertyFen := 20000000
    , marital := { jointPropertyFen := 100000000, agreedSpousalShareFen := none }
    , family := { familyCoOwnedFen := 60000000, othersShareFen := 40000000 }
    }
  let agreedMarital :=
    partitionMaritalJoint { jointPropertyFen := 100000000, agreedSpousalShareFen := some 70000000 }
  IO.println ""
  IO.println "《民法典》第1153条遗产分割前析产顺位与份额守恒"
  IO.println s!"    - 夫妻共同财产1000000元(约定配偶700000元): {repr agreedMarital}"
  IO.println s!"    - 个人200000元+夫妻共同1000000元(无约定)+家庭共有600000元(他人400000元): {repr (computePrePartitionSummary combined)}"

end CnLaw.Semantics.EstatePartitionFirst
