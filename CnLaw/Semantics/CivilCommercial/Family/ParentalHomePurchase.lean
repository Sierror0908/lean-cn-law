import Init

/-!
# CnLaw.Semantics.ParentalHomePurchase — 《婚姻家庭编解释（一）》父母为子女购房出资归属语义建模与份额守恒证明

本模块基于仓库已收录的官方固定语料：
- `corpus/civil_code_family_interp1.md`（《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》，法释〔2020〕22号，2020 年 12 月 25 日发布，2021 年 1 月 1 日起施行）第 29 条（第 113、115 行）；
- 衔接 `corpus/civil_code_family.md`（《中华人民共和国民法典》，2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第 1062 条第 1 款第 4 项（第 97、105 行）、第 1063 条第 3 项（第 111、117 行）。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；父母出资数额以 `Option Nat` 承载（`none` 表示尚未查明出资数额或未实际给付，不静默归零）。条款编号以阿拉伯数字简称指代语料汉字条号。

## 核验要点与规范发现

1. **婚前父母出资的个人赠与推定与明示除外**（第 29 条第 1 款）：“当事人结婚前，父母为双方购置房屋出资的，该出资应当认定为对自己子女个人的赠与，但父母明确表示赠与双方的除外。”经证明，婚前出资归属仅取决于父母是否明确表示赠与双方（两态）：未明确表示时归自己子女个人，明确表示时归夫妻双方共同所有，不受婚后约定字段影响（`art29_pre_marriage_default_personal`、`art29_pre_marriage_explicit_both_joint`、`art29_pre_marriage_ignores_post_agreement`）。
2. **婚后父母出资的约定优先与法定原则补位**（第 29 条第 2 款）：“当事人结婚后，父母为双方购置房屋出资的，依照约定处理；没有约定或者约定不明确的，按照民法典第一千零六十二条第一款第四项规定的原则处理。”衔接《民法典》第 1062 条第 1 款第 4 项（“继承或者受赠的财产，但是本法第一千零六十三条第三项规定的除外；”）与第 1063 条第 3 项（“遗嘱或者赠与合同中确定只归一方的财产；”）：存在明确约定时一律依约定定性；没有约定或者约定不明确时，若赠与合同确定只归一方则归自己子女个人，否则归夫妻共同所有（`art29_post_marriage_clear_agreement_personal`、`art29_post_marriage_no_or_unclear_agreement_default_joint`、`art29_post_marriage_no_or_unclear_agreement_art1063_3_personal`）。
3. **出资份额守恒与未查明数额隔离**：当出资额查明为 `some amt` 分时，按归属定性分配给夫妻双方的分额之和恒等于总出资额 `amt`（`art29_allocated_shares_conserved`）；当出资额为 `none` 时，分额结果恒为 `none`（`art29_contribution_none_returns_none`）。
4. **具体算例（结婚前后与约定有无）**：以父母出资 500,000 元（50,000,000 分）为例：婚前男方父母出资未明确表示赠与双方，归男方个人 50,000,000 分（女方 0 分）；若明确表示赠与双方，则夫妻双方各享 25,000,000 分——一字明示之差，归属由一方独有转为双方共有（`art29_pre_marriage_two_states_concrete`）。婚后女方父母出资 500,000 元，有明确约定归自己子女时归女方个人 50,000,000 分；没有约定或者约定不明确且赠与合同未确定只归一方时，依《民法典》第 1062 条第 1 款第 4 项归夫妻共同所有，双方各享 25,000,000 分（`art29_post_marriage_agreement_and_default_concrete`）。

## 建模边界与既有模块分工

建模边界：本模块不建模“明确表示赠与双方”或约定是否明确的个案证据认定、赠与合同效力审查、出资系借贷抑或赠与的性质争议、房屋不动产登记名义与所有权归属纠纷，以及《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（二）》（法释〔2025〕1号）第 8 条离婚分割阶段的自由裁量补偿规则——上述裁量事实由审理者认定。与既有 `CnLaw/Semantics/CivilCommercial/Family/SpousalProperty.lean`（该模块建模《民法典》第 1062、1063、1065 条一般夫妻财产归属，并显式排除父母购房出资等特别情形）条文互补、不重叠。
-/

namespace CnLaw.Semantics.ParentalHomePurchase

/-! ## 一、核心数据结构（婚姻家庭编解释（一）第 29 条） -/

/-- 出资父母所属一方：男方/甲一方父母，或女方/乙一方父母。 -/
inductive ContributorSide where
  | spouseAParents
  | spouseBParents
  deriving DecidableEq, Repr

/-- 取另一方标识。 -/
def ContributorSide.other : ContributorSide → ContributorSide
  | .spouseAParents => .spouseBParents
  | .spouseBParents => .spouseAParents

/-- 婚后父母出资的约定状态（第 29 条第 2 款）：无约定、约定不明确，或明确约定归属。 -/
inductive PostMarriageAgreement where
  | noAgreement
  | unclear
  | clearPersonalToChild
  | clearJointToBoth
  | clearPersonalToOther
  deriving DecidableEq, Repr

/-- 父母购房出资的法律归属结论：归甲一方个人、归乙一方个人，或归夫妻共同所有。 -/
inductive GiftAttribution where
  | personalToA
  | personalToB
  | jointToBoth
  deriving DecidableEq, Repr

/-- 将出资方映射为其自己子女的个人归属。 -/
def personalOf : ContributorSide → GiftAttribution
  | .spouseAParents => .personalToA
  | .spouseBParents => .personalToB

/-- 父母为双方购置房屋出资案件要素（第 29 条）。 -/
structure ParentalContributionCase where
  /-- 出资父母所属一方。 -/
  side : ContributorSide
  /-- 是否在当事人结婚后出资（false 表示结婚前，true 表示结婚后）。 -/
  isPostMarriage : Bool
  /-- 婚前情形下，父母是否明确表示赠与双方（第 29 条第 1 款但书）。 -/
  explicitGiftToBoth : Bool
  /-- 婚后情形下，当事人及出资父母关于出资归属的约定状态（第 29 条第 2 款）。 -/
  postAgreement : PostMarriageAgreement
  /-- 婚后无约定或约定不明确时，赠与合同是否确定只归一方（《民法典》第 1063 条第 3 项）。 -/
  giftContractExclusiveToOne : Bool
  /-- 父母出资数额（单位：分；none 表示尚未查明，不静默归零）。 -/
  contributionFen : Option Nat
  deriving DecidableEq, Repr

/-! ## 二、归属判定与份额分配函数（第 29 条、民法典第 1062、1063 条） -/

/-- 父母购房出资归属判定（第 29 条）：
    婚前“该出资应当认定为对自己子女个人的赠与，但父母明确表示赠与双方的除外”；
    婚后“依照约定处理；没有约定或者约定不明确的，按照民法典第一千零六十二条第一款第四项规定的原则处理”。 -/
def classifyContribution (c : ParentalContributionCase) : GiftAttribution :=
  if !c.isPostMarriage then
    if c.explicitGiftToBoth then
      .jointToBoth
    else
      personalOf c.side
  else
    match c.postAgreement with
    | .clearPersonalToChild => personalOf c.side
    | .clearJointToBoth => .jointToBoth
    | .clearPersonalToOther => personalOf c.side.other
    | .noAgreement | .unclear =>
      if c.giftContractExclusiveToOne then
        personalOf c.side
      else
        .jointToBoth

/-- 按归属定性计算夫妻双方各自对应的出资分额（甲分额，乙分额）；
    共同所有按均等基准拆分为 `(amt / 2, amt - amt / 2)` 以保证分额守恒；出资额未知时返回 `none`。 -/
def allocatedSharesFen (c : ParentalContributionCase) : Option (Nat × Nat) :=
  match c.contributionFen with
  | none => none
  | some amt =>
    match classifyContribution c with
    | .personalToA => some (amt, 0)
    | .personalToB => some (0, amt)
    | .jointToBoth => some (amt / 2, amt - amt / 2)

/-! ## 三、规则定理与守恒证明（16 条公开定理） -/

/-- 婚前未明确表示赠与双方（第 29 条第 1 款主文）：应当认定为对自己子女个人的赠与。 -/
theorem art29_pre_marriage_default_personal (c : ParentalContributionCase)
    (hpre : c.isPostMarriage = false) (hno : c.explicitGiftToBoth = false) :
    classifyContribution c = personalOf c.side := by
  simp [classifyContribution, hpre, hno]

/-- 婚前父母明确表示赠与双方（第 29 条第 1 款但书）：认定为夫妻共同所有。 -/
theorem art29_pre_marriage_explicit_both_joint (c : ParentalContributionCase)
    (hpre : c.isPostMarriage = false) (hexp : c.explicitGiftToBoth = true) :
    classifyContribution c = .jointToBoth := by
  simp [classifyContribution, hpre, hexp]

/-- 婚前出资归属不受婚后约定与婚后单方赠与合同字段影响（第 29 条第 1 款独立适用）。 -/
theorem art29_pre_marriage_ignores_post_agreement
    (s : ContributorSide) (exp : Bool) (ag1 ag2 : PostMarriageAgreement)
    (ex1 ex2 : Bool) (amt : Option Nat) :
    classifyContribution ⟨s, false, exp, ag1, ex1, amt⟩ =
    classifyContribution ⟨s, false, exp, ag2, ex2, amt⟩ := by
  simp [classifyContribution]

/-- 婚后明确约定归自己子女（第 29 条第 2 款前段）：依照约定认定为自己子女个人财产。 -/
theorem art29_post_marriage_clear_agreement_personal (c : ParentalContributionCase)
    (hpost : c.isPostMarriage = true)
    (hag : c.postAgreement = .clearPersonalToChild) :
    classifyContribution c = personalOf c.side := by
  simp [classifyContribution, hpost, hag]

/-- 婚后明确约定归双方共有（第 29 条第 2 款前段）：依照约定认定为夫妻共同所有。 -/
theorem art29_post_marriage_clear_agreement_joint (c : ParentalContributionCase)
    (hpost : c.isPostMarriage = true)
    (hag : c.postAgreement = .clearJointToBoth) :
    classifyContribution c = .jointToBoth := by
  simp [classifyContribution, hpost, hag]

/-- 婚后明确约定归配偶另一方（第 29 条第 2 款前段）：依照约定认定为配偶另一方个人财产。 -/
theorem art29_post_marriage_clear_agreement_other (c : ParentalContributionCase)
    (hpost : c.isPostMarriage = true)
    (hag : c.postAgreement = .clearPersonalToOther) :
    classifyContribution c = personalOf c.side.other := by
  simp [classifyContribution, hpost, hag]

/-- 婚后无约定或约定不明确且未确定只归一方（第 29 条第 2 款后段衔接民法典第 1062 条第 1 款第 4 项）：归夫妻共同所有。 -/
theorem art29_post_marriage_no_or_unclear_agreement_default_joint (c : ParentalContributionCase)
    (hpost : c.isPostMarriage = true)
    (hag : c.postAgreement = .noAgreement ∨ c.postAgreement = .unclear)
    (hnotex : c.giftContractExclusiveToOne = false) :
    classifyContribution c = .jointToBoth := by
  rcases hag with h | h <;> simp [classifyContribution, hpost, h, hnotex]

/-- 婚后无约定或约定不明确但赠与合同确定只归一方（第 29 条第 2 款后段衔接民法典第 1063 条第 3 项）：归自己子女个人所有。 -/
theorem art29_post_marriage_no_or_unclear_agreement_art1063_3_personal (c : ParentalContributionCase)
    (hpost : c.isPostMarriage = true)
    (hag : c.postAgreement = .noAgreement ∨ c.postAgreement = .unclear)
    (hex : c.giftContractExclusiveToOne = true) :
    classifyContribution c = personalOf c.side := by
  rcases hag with h | h <;> simp [classifyContribution, hpost, h, hex]

/-- 婚后明确约定优先于缺省单方赠与合同字段（第 29 条第 2 款约定优先）。 -/
theorem art29_post_marriage_clear_agreement_overrides_default
    (s : ContributorSide) (exp : Bool) (ex1 ex2 : Bool) (amt : Option Nat) :
    classifyContribution ⟨s, true, exp, .clearJointToBoth, ex1, amt⟩ =
    classifyContribution ⟨s, true, exp, .clearJointToBoth, ex2, amt⟩ := by
  simp [classifyContribution]

/-- 归属判定三态穷尽：任意父母出资案件必归属于甲个人、乙个人或双方共同所有之一。 -/
theorem art29_attribution_exhaustive (c : ParentalContributionCase) :
    classifyContribution c = .personalToA ∨
    classifyContribution c = .personalToB ∨
    classifyContribution c = .jointToBoth := by
  cases h : classifyContribution c <;> simp

/-- 出资分额守恒定理（全称不变量）：出资数额查明为 `some amt` 分时，夫妻双方对应分额之和恒等于 `amt`。 -/
theorem art29_allocated_shares_conserved (c : ParentalContributionCase) (amt a b : Nat)
    (hamt : c.contributionFen = some amt)
    (hres : allocatedSharesFen c = some (a, b)) :
    a + b = amt := by
  unfold allocatedSharesFen at hres
  rw [hamt] at hres
  cases hcls : classifyContribution c <;> rw [hcls] at hres <;> simp at hres
  · rcases hres with ⟨rfl, rfl⟩; omega
  · rcases hres with ⟨rfl, rfl⟩; omega
  · rcases hres with ⟨rfl, rfl⟩; omega

/-- 未查明出资数额（`none` 分支）：不静默归零，分额结果恒返回 `none`。 -/
theorem art29_contribution_none_returns_none (c : ParentalContributionCase)
    (hnone : c.contributionFen = none) :
    allocatedSharesFen c = none := by
  simp [allocatedSharesFen, hnone]

/-- 认定为一方个人赠与时，该方独享全部出资分额、另一方为 0 分。 -/
theorem art29_personal_share_full_amount (c : ParentalContributionCase) (amt : Nat)
    (hamt : c.contributionFen = some amt) :
    (classifyContribution c = .personalToA → allocatedSharesFen c = some (amt, 0)) ∧
    (classifyContribution c = .personalToB → allocatedSharesFen c = some (0, amt)) := by
  constructor <;> intro h <;> simp [allocatedSharesFen, hamt, h]

/-- 认定为夫妻共同所有且总出资为偶数分 `2 * k` 时，双方各精确享有 `k` 分。 -/
theorem art29_joint_share_even_exact_half (c : ParentalContributionCase) (k : Nat)
    (hamt : c.contributionFen = some (2 * k))
    (hjoint : classifyContribution c = .jointToBoth) :
    allocatedSharesFen c = some (k, k) := by
  simp [allocatedSharesFen, hamt, hjoint]
  omega

/-! ## 四、具体算例（两态对比与未查明数额） -/

/-- 具体算例一（婚前 500,000 元出资两态对比）：
    甲父母婚前出资 50,000,000 分，未明确表示赠与双方时归甲个人 (50,000,000, 0)；
    明确表示赠与双方时归夫妻共同所有 (25,000,000, 25,000,000)；数额未查明返回 `none`。 -/
theorem art29_pre_marriage_two_states_concrete :
    let preDefault : ParentalContributionCase :=
      ⟨.spouseAParents, false, false, .noAgreement, false, some 50000000⟩
    let preExplicitBoth : ParentalContributionCase :=
      ⟨.spouseAParents, false, true, .noAgreement, false, some 50000000⟩
    let preUnknownAmt : ParentalContributionCase :=
      ⟨.spouseAParents, false, false, .noAgreement, false, none⟩
    classifyContribution preDefault = .personalToA ∧
    allocatedSharesFen preDefault = some (50000000, 0) ∧
    classifyContribution preExplicitBoth = .jointToBoth ∧
    allocatedSharesFen preExplicitBoth = some (25000000, 25000000) ∧
    allocatedSharesFen preUnknownAmt = none := by
  decide

/-- 具体算例二（婚后 500,000 元出资约定与法定原则对比）：
    乙父母婚后出资 50,000,000 分：明确约定归自己子女时归乙个人 (0, 50,000,000)；
    无约定或约定不明确且赠与合同未确定只归一方时归夫妻共同所有 (25,000,000, 25,000,000)；
    无约定但赠与合同确定只归一方时依民法典第 1063 条第 3 项归乙个人 (0, 50,000,000)。 -/
theorem art29_post_marriage_agreement_and_default_concrete :
    let postClearPersonal : ParentalContributionCase :=
      ⟨.spouseBParents, true, false, .clearPersonalToChild, false, some 50000000⟩
    let postNoAgreementJoint : ParentalContributionCase :=
      ⟨.spouseBParents, true, false, .noAgreement, false, some 50000000⟩
    let postUnclearJoint : ParentalContributionCase :=
      ⟨.spouseBParents, true, false, .unclear, false, some 50000000⟩
    let postArt1063Exclusive : ParentalContributionCase :=
      ⟨.spouseBParents, true, false, .noAgreement, true, some 50000000⟩
    classifyContribution postClearPersonal = .personalToB ∧
    allocatedSharesFen postClearPersonal = some (0, 50000000) ∧
    classifyContribution postNoAgreementJoint = .jointToBoth ∧
    allocatedSharesFen postNoAgreementJoint = some (25000000, 25000000) ∧
    classifyContribution postUnclearJoint = .jointToBoth ∧
    classifyContribution postArt1063Exclusive = .personalToB ∧
    allocatedSharesFen postArt1063Exclusive = some (0, 50000000) := by
  decide

/-! ## 五、演示输出 -/

/-- 运行时演示输出。 -/
def demoOutput : IO Unit := do
  let preDefault : ParentalContributionCase :=
    ⟨.spouseAParents, false, false, .noAgreement, false, some 50000000⟩
  let preExplicit : ParentalContributionCase :=
    ⟨.spouseAParents, false, true, .noAgreement, false, some 50000000⟩
  let postNoAg : ParentalContributionCase :=
    ⟨.spouseBParents, true, false, .noAgreement, false, some 50000000⟩
  IO.println "=== 婚姻家庭编解释（一）第 29 条：父母购房出资归属核验 ==="
  IO.println s!"婚前甲父母出资 500,000 元（未明示赠与双方）: {repr (classifyContribution preDefault)}, 分额={repr (allocatedSharesFen preDefault)}"
  IO.println s!"婚前甲父母出资 500,000 元（明示赠与双方）  : {repr (classifyContribution preExplicit)}, 分额={repr (allocatedSharesFen preExplicit)}"
  IO.println s!"婚后乙父母出资 500,000 元（无约定按 1062）  : {repr (classifyContribution postNoAg)}, 分额={repr (allocatedSharesFen postNoAg)}"

end CnLaw.Semantics.ParentalHomePurchase
