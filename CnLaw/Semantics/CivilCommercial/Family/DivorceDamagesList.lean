import Init

/-!
# CnLaw.Semantics.DivorceDamagesList — 《民法典》第 1091 条离婚损害赔偿法定情形与无过错方要件语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）婚姻家庭编
第一千零九十一条（语料 `corpus/civil_code_family.md` 第 237–247 行），对离婚损害赔偿的五项法定情形、
导致离婚因果要件以及无过错方请求主体要件进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字
第 1091 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；请求损害赔偿数额以 `Option Nat` 承载
（`none` 表示未提出具体数额请求，不静默归零）。

1. **五项法定过错情形清单与计数守恒**（第 1091 条）：“有下列情形之一，导致离婚的，无过错方有权请求损害赔偿：”
   五项为（一）“重婚”；（二）“与他人同居”；（三）“实施家庭暴力”；（四）“虐待、遗弃家庭成员”；
   （五）“有其他重大过错”。经证明五项法定情形编号一一对应且互不重叠（`art1091_five_grounds_conserved`、
   `art1091_ground_item_injective`）；任意案件中已成立项数与未成立项数之和恒等于 5
   （`art1091_ground_partition_conserved`），存在至少一项法定情形当且仅当已成立项数大于 0
   （`art1091_has_ground_iff_count_pos`）。

2. **单项充分与无情形不成立**（第 1091 条）：只要被请求方存在五项法定情形中任意一项，且导致离婚、
   请求方无过错，损害赔偿请求权即成立（`art1091_each_single_ground_sufficient`）；五项情形均不存在时，
   即便离婚且请求方无过错，损害赔偿请求权亦不成立（`art1091_no_ground_bars_claim`）。

3. **导致离婚与无过错方专属要件**（第 1091 条）：法定情形未导致离婚的，损害赔偿请求权不成立
   （`art1091_divorce_causation_required`）；请求方自身亦有过错（非无过错方）的，损害赔偿请求权不成立
   （`art1091_claimant_fault_bars_claim`）。全称充要条件（`art1091_claim_right_iff`）与两态穷尽性
   （`art1091_claim_exhaustive`）一并经机器核验。

4. **具体算例**（第 1091 条）：以 50,000 元（5,000,000 分）损害赔偿请求为例，被请求方实施五项情形之一
   且导致离婚、请求方无过错时，请求权成立且保留 5,000,000 分请求上限；五项情形均不成立、未导致离婚、
   或者请求方自身亦有过错时，请求权均不成立且返回 `none`；请求权成立但未主张具体数额（`none`）时，
   保留 `none` 而不静默归零（`art1091_five_grounds_and_none_concrete`、
   `art1091_causation_and_nofault_concrete`）。

建模边界：本模块不建模重婚、与他人同居、家庭暴力、虐待或遗弃及“有其他重大过错”的个案事实认定与证据标准，
不建模物质损害与精神损害赔偿的具体数额裁量，亦不建模协议离婚后提出损害赔偿的期限及与离婚经济补偿
（第 1088 条）、离婚经济帮助（第 1090 条）的竞合关系——上述裁量事实由审理者认定。与既有
`DivorceRegistration.lean`（第 1076–1078 条登记离婚）、`DivorceCoolingOff.lean`（第 1077 条离婚冷静期）、
`DivorceLitigation.lean`（第 1079–1082 条诉讼离婚）、`SpousalProperty.lean`（第 1062、1063、1065 条夫妻财产）
及 `SpousalJointDebt.lean`（第 1064 条夫妻共同债务）条文不重叠、分工互补；与同批
`HiddenCommonPropertyPenalty`（第 1092 条隐藏、转移等侵占共同财产的分割惩罚）分工互补。
-/

namespace CnLaw.Semantics.DivorceDamagesList

/-! ## 一、离婚损害赔偿五项法定情形（第 1091 条） -/

/-- 第 1091 条：“有下列情形之一，导致离婚的，无过错方有权请求损害赔偿：”
（一）“重婚”；（二）“与他人同居”；（三）“实施家庭暴力”；（四）“虐待、遗弃家庭成员”；
（五）“有其他重大过错”。 -/
inductive FaultGround where
  | bigamy
  | cohabitationWithThirdParty
  | domesticViolence
  | maltreatmentOrAbandonment
  | otherMajorFault
  deriving Repr, DecidableEq

/-- 第 1091 条：五项法定情形对应的法定项号（1 至 5）。 -/
def groundItemNumber (g : FaultGround) : Nat :=
  match g with
  | .bigamy => 1
  | .cohabitationWithThirdParty => 2
  | .domesticViolence => 3
  | .maltreatmentOrAbandonment => 4
  | .otherMajorFault => 5

/-- 第 1091 条：五项法定情形的完整列表。 -/
def allFaultGrounds : List FaultGround :=
  [ .bigamy
  , .cohabitationWithThirdParty
  , .domesticViolence
  , .maltreatmentOrAbandonment
  , .otherMajorFault
  ]

/-- 第 1091 条：五项法定情形编号覆盖 1 至 5 且总数为 5。 -/
theorem art1091_five_grounds_conserved :
    allFaultGrounds.length = 5 ∧
    allFaultGrounds.map groundItemNumber = [1, 2, 3, 4, 5] := by
  decide

/-- 第 1091 条：五项法定情形彼此互斥，不同情形对应不同法定项号。 -/
theorem art1091_ground_item_injective (g1 g2 : FaultGround)
    (h : groundItemNumber g1 = groundItemNumber g2) : g1 = g2 := by
  cases g1 <;> cases g2 <;> simp [groundItemNumber] at h ⊢

/-! ## 二、被请求方法定过错情形组合与计数守恒（第 1091 条） -/

/-- 第 1091 条：被请求方在五项法定情形上的成立状态。 -/
structure FaultGroundsProfile where
  bigamy : Bool
  cohabitationWithThirdParty : Bool
  domesticViolence : Bool
  maltreatmentOrAbandonment : Bool
  otherMajorFault : Bool
  deriving Repr, DecidableEq

/-- 第 1091 条：五项情形均不成立的空组合。 -/
def noFaultProfile : FaultGroundsProfile :=
  { bigamy := false
  , cohabitationWithThirdParty := false
  , domesticViolence := false
  , maltreatmentOrAbandonment := false
  , otherMajorFault := false
  }

/-- 第 1091 条：仅指定单一法定情形的过错组合。 -/
def singleGroundProfile (g : FaultGround) : FaultGroundsProfile :=
  match g with
  | .bigamy => { noFaultProfile with bigamy := true }
  | .cohabitationWithThirdParty => { noFaultProfile with cohabitationWithThirdParty := true }
  | .domesticViolence => { noFaultProfile with domesticViolence := true }
  | .maltreatmentOrAbandonment => { noFaultProfile with maltreatmentOrAbandonment := true }
  | .otherMajorFault => { noFaultProfile with otherMajorFault := true }

/-- 第 1091 条：判定被请求方是否具有“有下列情形之一”的法定过错情形。 -/
def hasAnyStatutoryGround (p : FaultGroundsProfile) : Bool :=
  p.bigamy || p.cohabitationWithThirdParty || p.domesticViolence ||
    p.maltreatmentOrAbandonment || p.otherMajorFault

/-- 辅助计数：将单个情形是否成立转为 1 或 0。 -/
def flagToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 第 1091 条：已成立的法定过错情形项数（0 至 5）。 -/
def establishedGroundCount (p : FaultGroundsProfile) : Nat :=
  flagToNat p.bigamy + flagToNat p.cohabitationWithThirdParty +
    flagToNat p.domesticViolence + flagToNat p.maltreatmentOrAbandonment +
    flagToNat p.otherMajorFault

/-- 第 1091 条：未成立的法定过错情形项数（0 至 5）。 -/
def unestablishedGroundCount (p : FaultGroundsProfile) : Nat :=
  flagToNat (!p.bigamy) + flagToNat (!p.cohabitationWithThirdParty) +
    flagToNat (!p.domesticViolence) + flagToNat (!p.maltreatmentOrAbandonment) +
    flagToNat (!p.otherMajorFault)

/-- 第 1091 条守恒定理：任意过错情形组合下，已成立项数与未成立项数之和恒等于 5。 -/
theorem art1091_ground_partition_conserved (p : FaultGroundsProfile) :
    establishedGroundCount p + unestablishedGroundCount p = 5 := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

/-- 第 1091 条：存在至少一项法定过错情形，当且仅当已成立项数大于 0。 -/
theorem art1091_has_ground_iff_count_pos (p : FaultGroundsProfile) :
    hasAnyStatutoryGround p = true ↔ 0 < establishedGroundCount p := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := p
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-! ## 三、离婚损害赔偿请求权构成要件与无过错方专属规则（第 1091 条） -/

/-- 第 1091 条：离婚损害赔偿案件输入——被请求方法定过错情形、是否“导致离婚”、
请求方自身是否存在过错（决定是否属“无过错方”），以及请求赔偿数额（单位：分，`none` 表示未提出具体数额）。 -/
structure DivorceDamagesCase where
  respondentGrounds : FaultGroundsProfile
  causedDivorce : Bool
  claimantHasFault : Bool
  claimedAmountFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1091 条：判断请求方是否属于“无过错方”（自身无过错）。 -/
def isNoFaultClaimant (c : DivorceDamagesCase) : Bool :=
  !c.claimantHasFault

/-- 《民法典》第 1091 条：“有下列情形之一，导致离婚的，无过错方有权请求损害赔偿：”
三项构成要件同时满足时，请求权成立；任一要件欠缺时，请求权不成立。 -/
def canClaimDivorceDamages (c : DivorceDamagesCase) : Bool :=
  hasAnyStatutoryGround c.respondentGrounds && c.causedDivorce && isNoFaultClaimant c

/-- 第 1091 条：请求权成立时保留当事人主张的赔偿数额上限（单位：分，未主张具体数额时保持 `none`）；
请求权不成立时返回 `none`。 -/
def recoverableClaimCeilingFen (c : DivorceDamagesCase) : Option Nat :=
  if canClaimDivorceDamages c then c.claimedAmountFen else none

/-- 第 1091 条：五项法定情形均不存在时，离婚损害赔偿请求权不成立。 -/
theorem art1091_no_ground_bars_claim (caused : Bool) (claimantFault : Bool) (amt : Option Nat) :
    canClaimDivorceDamages
      { respondentGrounds := noFaultProfile
      , causedDivorce := caused
      , claimantHasFault := claimantFault
      , claimedAmountFen := amt
      } = false := by
  simp [canClaimDivorceDamages, hasAnyStatutoryGround, noFaultProfile]

/-- 第 1091 条：五项法定情形中任意单一情形单独成立，且导致离婚、请求方无过错的，损害赔偿请求权均成立。 -/
theorem art1091_each_single_ground_sufficient (g : FaultGround) (amt : Option Nat) :
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile g
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := amt
      } = true := by
  cases g <;> rfl

/-- 第 1091 条：法定过错情形未导致离婚的，损害赔偿请求权不成立。 -/
theorem art1091_divorce_causation_required (p : FaultGroundsProfile) (claimantFault : Bool)
    (amt : Option Nat) :
    canClaimDivorceDamages
      { respondentGrounds := p
      , causedDivorce := false
      , claimantHasFault := claimantFault
      , claimedAmountFen := amt
      } = false := by
  simp [canClaimDivorceDamages]

/-- 第 1091 条：请求方自身亦有过错（非无过错方）的，损害赔偿请求权不成立。 -/
theorem art1091_claimant_fault_bars_claim (p : FaultGroundsProfile) (caused : Bool)
    (amt : Option Nat) :
    canClaimDivorceDamages
      { respondentGrounds := p
      , causedDivorce := caused
      , claimantHasFault := true
      , claimedAmountFen := amt
      } = false := by
  simp [canClaimDivorceDamages, isNoFaultClaimant]

/-- 第 1091 条全称充要条件：离婚损害赔偿请求权成立，当且仅当存在五项法定情形之一、导致离婚且请求方无过错。 -/
theorem art1091_claim_right_iff (c : DivorceDamagesCase) :
    canClaimDivorceDamages c = true ↔
      hasAnyStatutoryGround c.respondentGrounds = true ∧
      c.causedDivorce = true ∧
      c.claimantHasFault = false := by
  obtain ⟨g, d, f, a⟩ := c
  cases hg : hasAnyStatutoryGround g <;> cases d <;> cases f <;>
    simp [canClaimDivorceDamages, isNoFaultClaimant, hg]

/-- 第 1091 条两态穷尽性：任意案件中，要么三项构成要件齐备而请求权成立，
要么至少欠缺一项构成要件而请求权不成立。 -/
theorem art1091_claim_exhaustive (c : DivorceDamagesCase) :
    (canClaimDivorceDamages c = true ∧
      hasAnyStatutoryGround c.respondentGrounds = true ∧
      c.causedDivorce = true ∧
      c.claimantHasFault = false) ∨
    (canClaimDivorceDamages c = false ∧
      (hasAnyStatutoryGround c.respondentGrounds = false ∨
        c.causedDivorce = false ∨
        c.claimantHasFault = true)) := by
  obtain ⟨g, d, f, a⟩ := c
  cases hg : hasAnyStatutoryGround g <;> cases d <;> cases f <;>
    simp [canClaimDivorceDamages, isNoFaultClaimant, hg]

/-! ## 四、赔偿数额上限与未主张数额分支（`Option Nat`） -/

/-- 第 1091 条：当事人未提出具体赔偿数额（`none`）时，可主张上限保持 `none`，不静默归零。 -/
theorem art1091_unspecified_amount_preserved_none (c : DivorceDamagesCase)
    (h : c.claimedAmountFen = none) :
    recoverableClaimCeilingFen c = none := by
  simp [recoverableClaimCeilingFen, h]

/-- 第 1091 条：损害赔偿请求权不成立时，无论主张数额几何，可主张上限恒为 `none`。 -/
theorem art1091_barred_claim_yields_none (c : DivorceDamagesCase)
    (h : canClaimDivorceDamages c = false) :
    recoverableClaimCeilingFen c = none := by
  simp [recoverableClaimCeilingFen, h]

/-- 第 1091 条：损害赔偿请求权成立且主张具体数额时，可主张上限原样保留该数额。 -/
theorem art1091_valid_claim_preserves_amount (c : DivorceDamagesCase) (amt : Nat)
    (hClaim : canClaimDivorceDamages c = true) (hAmt : c.claimedAmountFen = some amt) :
    recoverableClaimCeilingFen c = some amt := by
  simp [recoverableClaimCeilingFen, hClaim, hAmt]

/-! ## 五、具体算例核验（第 1091 条） -/

/-- 第 1091 条具体算例（一）：五项法定情形逐一成立（主张 50,000 元即 5,000,000 分）时请求权均成立，
五项情形均不成立时请求权不成立。 -/
theorem art1091_five_grounds_and_none_concrete :
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile .bigamy
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = true ∧
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile .cohabitationWithThirdParty
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = true ∧
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile .domesticViolence
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = true ∧
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile .maltreatmentOrAbandonment
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = true ∧
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile .otherMajorFault
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = true ∧
    canClaimDivorceDamages
      { respondentGrounds := noFaultProfile
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = false ∧
    recoverableClaimCeilingFen
      { respondentGrounds := noFaultProfile
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = none := by
  decide

/-- 第 1091 条具体算例（二）：以实施家庭暴力主张 50,000 元（5,000,000 分）为例，
导致离婚且无过错方主张时成立并保留 5,000,000 分上限；未导致离婚、请求方自身亦有过错时均不成立；
请求权成立但未主张具体数额（`none`）时保持 `none`。 -/
theorem art1091_causation_and_nofault_concrete :
    recoverableClaimCeilingFen
      { respondentGrounds := singleGroundProfile .domesticViolence
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = some 5000000 ∧
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile .domesticViolence
      , causedDivorce := false
      , claimantHasFault := false
      , claimedAmountFen := some 5000000
      } = false ∧
    canClaimDivorceDamages
      { respondentGrounds := singleGroundProfile .domesticViolence
      , causedDivorce := true
      , claimantHasFault := true
      , claimedAmountFen := some 5000000
      } = false ∧
    recoverableClaimCeilingFen
      { respondentGrounds := singleGroundProfile .domesticViolence
      , causedDivorce := true
      , claimantHasFault := true
      , claimedAmountFen := some 5000000
      } = none ∧
    recoverableClaimCeilingFen
      { respondentGrounds := singleGroundProfile .domesticViolence
      , causedDivorce := true
      , claimantHasFault := false
      , claimedAmountFen := none
      } = none := by
  decide

/-- Main.lean 演示输出入口：展示第 1091 条五项法定情形、导致离婚与无过错方要件的判定算例。 -/
def demoOutput : IO Unit := do
  let dvValid : DivorceDamagesCase :=
    { respondentGrounds := singleGroundProfile .domesticViolence
    , causedDivorce := true
    , claimantHasFault := false
    , claimedAmountFen := some 5000000
    }
  let dvMutualFault : DivorceDamagesCase :=
    { dvValid with claimantHasFault := true }
  let dvNoCausation : DivorceDamagesCase :=
    { dvValid with causedDivorce := false }
  let noGround : DivorceDamagesCase :=
    { dvValid with respondentGrounds := noFaultProfile }
  IO.println ""
  IO.println "《民法典》第1091条离婚损害赔偿五项法定情形与无过错方要件"
  IO.println s!"    - 五项情形数: {allFaultGrounds.length}"
  IO.println s!"    - 家庭暴力导致离婚且无过错(主张50000元): 请求权={repr (canClaimDivorceDamages dvValid)} 上限(分)={repr (recoverableClaimCeilingFen dvValid)}"
  IO.println s!"    - 双方均有过错 / 未导致离婚 / 无五项情形: {repr (canClaimDivorceDamages dvMutualFault)} / {repr (canClaimDivorceDamages dvNoCausation)} / {repr (canClaimDivorceDamages noGround)}"

end CnLaw.Semantics.DivorceDamagesList
