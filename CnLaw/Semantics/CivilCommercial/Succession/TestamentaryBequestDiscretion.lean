import Init

/-!
# CnLaw.Semantics.TestamentaryBequestDiscretion — 《民法典》第 1131 条继承人以外受扶养人或扶养较多者酌情分得遗产语义建模与守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）继承编
第一千一百三十一条（语料 `corpus/civil_code_succession.md` 第 83 行），对继承人以外的依靠被继承人扶养的人
或者对被继承人扶养较多的人可以分给适当遗产的主体排除要件、两项法定分支以及遗产总额守恒关系进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 1131 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；拟分给的适当遗产数额以 `Option Nat` 承载
（`none` 表示尚未确定具体分给数额，不静默归零）。

1. **继承人以外的主体前提与两项法定分支**（第 1131 条）：“对继承人以外的依靠被继承人扶养的人，或者继承人以外的对被继承人扶养较多的人，可以分给适当的遗产。”
   经证明本条酌情分得遗产的资格成立，当且仅当请求人属于继承人以外的人，且满足依靠被继承人扶养或者对被继承人扶养较多两项法定情形之一
   （`art1131_eligibility_iff`、`art1131_dependent_branch_sufficient`、`art1131_supporter_branch_sufficient`）；
   本身属于继承人或者两项情形均不具备的，均不适用本条（`art1131_heir_excluded`、`art1131_neither_branch_excluded`、
   `art1131_eligibility_exhaustive`、`art1131_classify_ineligible_iff`）。

2. **酌情分给数额的 `Option Nat` 表达与遗产总额守恒**（第 1131 条）：不具备本条资格时，有效分给数额恒为 `none` 且遗产净额原样保留
   （`art1131_ineligible_yields_none`、`art1131_ineligible_leaves_estate_intact`）；具备资格但尚未确定具体分给数额（`none`）时，
   保持 `none` 而不静默归零（`art1131_unfixed_allotment_preserved_none`）；确定分给数额时以遗产净额为限
   （`art1131_eligible_preserves_within_estate`、`art1131_allotment_capped_by_estate`），且实际分给数额与剩余遗产数额之和
   恒等于可供分配的遗产净额（`art1131_fen_conserved`）。

3. **具体算例**（第 1131 条）：以可供分配遗产净额 500,000 元（50,000,000 分）、拟分给 100,000 元（10,000,000 分）为例，
   继承人以外的依靠被继承人扶养者或对被继承人扶养较多者均具备资格，分得 10,000,000 分、剩余遗产 40,000,000 分；
   法定继承人即便符合扶养事实亦被排除于本条之外且有效分给数额为 `none`，遗产净额仍为 50,000,000 分；
   尚未确定具体分给数额（`none`）时保持 `none`；拟分给 600,000 元超出 500,000 元遗产净额时以 500,000 元为限且剩余为 0
   （`art1131_two_branches_concrete`、`art1131_exclusions_and_none_concrete`、`art1131_cap_concrete`）。

建模边界：本模块不建模依靠扶养或扶养较多的个案事实认定标准，不建模适当遗产具体比例的自由裁量，
亦不建模多名受扶养人或扶养较多者并存时的内部顺位与分配比例——上述裁量事实由审理者认定。
本模块与既有 `Succession/Basic.lean`（第 1125–1128 条法定继承人顺位与份额核算引擎）及同批
`ReservedShareHeirs`（第 1141 条必留份，保护缺乏劳动能力又没有生活来源的继承人）分工明确：第 1141 条面向继承人并具强制保留效力，
第 1131 条仅面向继承人以外之人且属可以分给的酌情规则；同时与既有 `EstateDebts.lean`、`LegacyAcceptance.lean`、
`WillFormalityRequirements.lean` 及同批 `EstatePartitionFirst` 条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.TestamentaryBequestDiscretion

/-! ## 一、继承人以外酌情分得遗产的法定分支（第 1131 条） -/

/-- 第 1131 条：请求人在继承人以外两项法定情形上的归类结果。 -/
inductive Art1131EligibilityBranch where
  | dependentOnDecedent
  | supportedDecedentSubstantially
  | bothQualifying
  | ineligible
  deriving Repr, DecidableEq

/-- 第 1131 条：酌情分得遗产案件输入——是否属于继承人（本条限于继承人以外的人）、
是否属于依靠被继承人扶养的人、是否属于对被继承人扶养较多的人、可供分配的遗产净额（单位：分）
以及拟分给的适当遗产数额（单位：分，`none` 表示尚未确定具体数额）。 -/
structure Art1131EstateShareCase where
  isStatutoryHeir : Bool
  reliedOnDecedentSupport : Bool
  supportedDecedentSubstantially : Bool
  netEstateFen : Nat
  proposedAllotmentFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 1131 条：判定请求人是否属于继承人以外的人。 -/
def isNonHeir (c : Art1131EstateShareCase) : Bool :=
  !c.isStatutoryHeir

/-- 第 1131 条：判定请求人是否满足依靠被继承人扶养或者对被继承人扶养较多两项法定情形之一。 -/
def hasStatutorySupportGround (c : Art1131EstateShareCase) : Bool :=
  c.reliedOnDecedentSupport || c.supportedDecedentSubstantially

/-- 《民法典》第 1131 条：“对继承人以外的依靠被继承人扶养的人，或者继承人以外的对被继承人扶养较多的人，可以分给适当的遗产。”
判定请求人是否具备本条酌情分得遗产的法定资格。 -/
def isEligibleForArt1131Share (c : Art1131EstateShareCase) : Bool :=
  isNonHeir c && hasStatutorySupportGround c

/-- 第 1131 条：按继承人排除要件与两项扶养情形对请求人作细化归类。 -/
def classifyEligibility (c : Art1131EstateShareCase) : Art1131EligibilityBranch :=
  if c.isStatutoryHeir then
    .ineligible
  else
    match c.reliedOnDecedentSupport, c.supportedDecedentSubstantially with
    | true, true => .bothQualifying
    | true, false => .dependentOnDecedent
    | false, true => .supportedDecedentSubstantially
    | false, false => .ineligible

/-- 第 1131 条：确定有效的酌情分给遗产数额（单位：分，`Option Nat` 承载；以可供分配遗产净额为限，
不具备资格或尚未确定具体数额时返回 `none`，不静默归零）。 -/
def allottedShareOptFen (c : Art1131EstateShareCase) : Option Nat :=
  if !isEligibleForArt1131Share c then
    none
  else
    match c.proposedAllotmentFen with
    | none => none
    | some amt => some (Nat.min amt c.netEstateFen)

/-- 第 1131 条：已确定的实际分给遗产数额（单位：分；未确定时实分为 0）。 -/
def allottedShareFen (c : Art1131EstateShareCase) : Nat :=
  match allottedShareOptFen c with
  | some amt => amt
  | none => 0

/-- 第 1131 条：分给适当遗产后可供其余继承处理的剩余遗产净额（单位：分）。 -/
def remainingEstateFen (c : Art1131EstateShareCase) : Nat :=
  c.netEstateFen - allottedShareFen c

/-! ## 二、主体排除要件与两项法定分支定理（第 1131 条） -/

/-- 第 1131 条全称充要条件：具备本条酌情分得遗产资格，当且仅当属于继承人以外的人，
且依靠被继承人扶养或者对被继承人扶养较多。 -/
theorem art1131_eligibility_iff (c : Art1131EstateShareCase) :
    isEligibleForArt1131Share c = true ↔
      c.isStatutoryHeir = false ∧
      (c.reliedOnDecedentSupport = true ∨ c.supportedDecedentSubstantially = true) := by
  obtain ⟨heir, dep, sup, net, prop⟩ := c
  cases heir <;> cases dep <;> cases sup <;>
    simp [isEligibleForArt1131Share, isNonHeir, hasStatutorySupportGround]

/-- 第 1131 条：本身属于继承人的，排除适用本条（应归入法定继承或第 1141 条必留份等规则处理）。 -/
theorem art1131_heir_excluded (dep sup : Bool) (net : Nat) (prop : Option Nat) :
    isEligibleForArt1131Share
      { isStatutoryHeir := true
      , reliedOnDecedentSupport := dep
      , supportedDecedentSubstantially := sup
      , netEstateFen := net
      , proposedAllotmentFen := prop
      } = false := by
  simp [isEligibleForArt1131Share, isNonHeir]

/-- 第 1131 条：既非依靠被继承人扶养、亦未对被继承人扶养较多的，不具备本条资格。 -/
theorem art1131_neither_branch_excluded (heir : Bool) (net : Nat) (prop : Option Nat) :
    isEligibleForArt1131Share
      { isStatutoryHeir := heir
      , reliedOnDecedentSupport := false
      , supportedDecedentSubstantially := false
      , netEstateFen := net
      , proposedAllotmentFen := prop
      } = false := by
  simp [isEligibleForArt1131Share, hasStatutorySupportGround]

/-- 第 1131 条第一分支：继承人以外的依靠被继承人扶养的人，单独满足即可具备本条资格。 -/
theorem art1131_dependent_branch_sufficient (sup : Bool) (net : Nat) (prop : Option Nat) :
    isEligibleForArt1131Share
      { isStatutoryHeir := false
      , reliedOnDecedentSupport := true
      , supportedDecedentSubstantially := sup
      , netEstateFen := net
      , proposedAllotmentFen := prop
      } = true := by
  rfl

/-- 第 1131 条第二分支：继承人以外的对被继承人扶养较多的人，单独满足即可具备本条资格。 -/
theorem art1131_supporter_branch_sufficient (dep : Bool) (net : Nat) (prop : Option Nat) :
    isEligibleForArt1131Share
      { isStatutoryHeir := false
      , reliedOnDecedentSupport := dep
      , supportedDecedentSubstantially := true
      , netEstateFen := net
      , proposedAllotmentFen := prop
      } = true := by
  cases dep <;> rfl

/-- 第 1131 条两态穷尽性：任意案件中，要么同时满足继承人以外与两项扶养情形之一而具备资格，
要么属于继承人或两项情形均不具备而不适用本条。 -/
theorem art1131_eligibility_exhaustive (c : Art1131EstateShareCase) :
    (isEligibleForArt1131Share c = true ∧
      c.isStatutoryHeir = false ∧
      (c.reliedOnDecedentSupport = true ∨ c.supportedDecedentSubstantially = true)) ∨
    (isEligibleForArt1131Share c = false ∧
      (c.isStatutoryHeir = true ∨
        (c.reliedOnDecedentSupport = false ∧ c.supportedDecedentSubstantially = false))) := by
  obtain ⟨heir, dep, sup, net, prop⟩ := c
  cases heir <;> cases dep <;> cases sup <;>
    simp [isEligibleForArt1131Share, isNonHeir, hasStatutorySupportGround]

/-- 第 1131 条：细化归类结果为不具备资格，当且仅当资格判定结果为不成立。 -/
theorem art1131_classify_ineligible_iff (c : Art1131EstateShareCase) :
    classifyEligibility c = .ineligible ↔ isEligibleForArt1131Share c = false := by
  obtain ⟨heir, dep, sup, net, prop⟩ := c
  cases heir <;> cases dep <;> cases sup <;>
    simp [classifyEligibility, isEligibleForArt1131Share, isNonHeir, hasStatutorySupportGround]

/-! ## 三、`Option Nat` 分给数额与遗产总额守恒（第 1131 条） -/

/-- 第 1131 条：不具备本条资格时，有效分给数额恒为 `none`。 -/
theorem art1131_ineligible_yields_none (c : Art1131EstateShareCase)
    (h : isEligibleForArt1131Share c = false) :
    allottedShareOptFen c = none := by
  simp [allottedShareOptFen, h]

/-- 第 1131 条：尚未确定具体分给数额（`none`）时，有效分给数额保持 `none`，不静默归零。 -/
theorem art1131_unfixed_allotment_preserved_none (c : Art1131EstateShareCase)
    (h : c.proposedAllotmentFen = none) :
    allottedShareOptFen c = none := by
  unfold allottedShareOptFen
  cases hElig : isEligibleForArt1131Share c <;> simp [h]

/-- 第 1131 条：具备资格且拟分给数额不超过遗产净额时，有效分给数额原样保留该数额。 -/
theorem art1131_eligible_preserves_within_estate (c : Art1131EstateShareCase) (amt : Nat)
    (hElig : isEligibleForArt1131Share c = true) (hProp : c.proposedAllotmentFen = some amt)
    (hLe : amt ≤ c.netEstateFen) :
    allottedShareOptFen c = some amt := by
  simp [allottedShareOptFen, hElig, hProp, Nat.min_eq_left hLe]

/-- 第 1131 条：实际分给的遗产数额恒不超过可供分配的遗产净额。 -/
theorem art1131_allotment_capped_by_estate (c : Art1131EstateShareCase) :
    allottedShareFen c ≤ c.netEstateFen := by
  unfold allottedShareFen allottedShareOptFen
  cases hElig : isEligibleForArt1131Share c
  · simp
  · cases hProp : c.proposedAllotmentFen with
    | none => simp
    | some amt =>
      simp
      exact Nat.min_le_right amt c.netEstateFen

/-- 第 1131 条遗产总额守恒定理：实际分给数额与剩余遗产数额之和，恒等于可供分配的遗产净额。 -/
theorem art1131_fen_conserved (c : Art1131EstateShareCase) :
    allottedShareFen c + remainingEstateFen c = c.netEstateFen := by
  have hLe := art1131_allotment_capped_by_estate c
  unfold remainingEstateFen
  omega

/-- 第 1131 条：不具备本条资格时，剩余遗产净额与原遗产净额完全一致。 -/
theorem art1131_ineligible_leaves_estate_intact (c : Art1131EstateShareCase)
    (h : isEligibleForArt1131Share c = false) :
    remainingEstateFen c = c.netEstateFen := by
  simp [remainingEstateFen, allottedShareFen, allottedShareOptFen, h]

/-! ## 四、具体算例核验（第 1131 条） -/

/-- 第 1131 条具体算例（一）：遗产净额 500,000 元（50,000,000 分）、拟分给 100,000 元（10,000,000 分），
核验依靠被继承人扶养、对被继承人扶养较多以及两项兼备三种合格情形的归类与遗产分配守恒。 -/
theorem art1131_two_branches_concrete :
    let depCase : Art1131EstateShareCase :=
      { isStatutoryHeir := false
      , reliedOnDecedentSupport := true
      , supportedDecedentSubstantially := false
      , netEstateFen := 50000000
      , proposedAllotmentFen := some 10000000
      }
    let supCase : Art1131EstateShareCase :=
      { depCase with reliedOnDecedentSupport := false, supportedDecedentSubstantially := true }
    let bothCase : Art1131EstateShareCase :=
      { depCase with supportedDecedentSubstantially := true }
    isEligibleForArt1131Share depCase = true ∧
    classifyEligibility depCase = .dependentOnDecedent ∧
    allottedShareOptFen depCase = some 10000000 ∧
    remainingEstateFen depCase = 40000000 ∧
    isEligibleForArt1131Share supCase = true ∧
    classifyEligibility supCase = .supportedDecedentSubstantially ∧
    allottedShareOptFen supCase = some 10000000 ∧
    remainingEstateFen supCase = 40000000 ∧
    classifyEligibility bothCase = .bothQualifying := by
  decide

/-- 第 1131 条具体算例（二）：核验法定继承人被排除、两项扶养情形均不具备被排除，
以及合格但尚未确定具体数额（`none`）时保持 `none` 不静默归零。 -/
theorem art1131_exclusions_and_none_concrete :
    let heirCase : Art1131EstateShareCase :=
      { isStatutoryHeir := true
      , reliedOnDecedentSupport := true
      , supportedDecedentSubstantially := true
      , netEstateFen := 50000000
      , proposedAllotmentFen := some 10000000
      }
    let noGroundCase : Art1131EstateShareCase :=
      { isStatutoryHeir := false
      , reliedOnDecedentSupport := false
      , supportedDecedentSubstantially := false
      , netEstateFen := 50000000
      , proposedAllotmentFen := some 10000000
      }
    let unfixedCase : Art1131EstateShareCase :=
      { isStatutoryHeir := false
      , reliedOnDecedentSupport := false
      , supportedDecedentSubstantially := true
      , netEstateFen := 50000000
      , proposedAllotmentFen := none
      }
    isEligibleForArt1131Share heirCase = false ∧
    classifyEligibility heirCase = .ineligible ∧
    allottedShareOptFen heirCase = none ∧
    remainingEstateFen heirCase = 50000000 ∧
    isEligibleForArt1131Share noGroundCase = false ∧
    allottedShareOptFen noGroundCase = none ∧
    isEligibleForArt1131Share unfixedCase = true ∧
    allottedShareOptFen unfixedCase = none ∧
    remainingEstateFen unfixedCase = 50000000 := by
  decide

/-- 第 1131 条具体算例（三）：拟分给 600,000 元（60,000,000 分）超出 500,000 元（50,000,000 分）
遗产净额时，以 50,000,000 分为限且剩余遗产为 0。 -/
theorem art1131_cap_concrete :
    let overCase : Art1131EstateShareCase :=
      { isStatutoryHeir := false
      , reliedOnDecedentSupport := true
      , supportedDecedentSubstantially := false
      , netEstateFen := 50000000
      , proposedAllotmentFen := some 60000000
      }
    allottedShareOptFen overCase = some 50000000 ∧
    allottedShareFen overCase = 50000000 ∧
    remainingEstateFen overCase = 0 := by
  decide

/-- Main.lean 演示输出入口：展示第 1131 条继承人以外受扶养人或扶养较多者酌情分得遗产的算例。 -/
def demoOutput : IO Unit := do
  let supCase : Art1131EstateShareCase :=
    { isStatutoryHeir := false
    , reliedOnDecedentSupport := false
    , supportedDecedentSubstantially := true
    , netEstateFen := 50000000
    , proposedAllotmentFen := some 10000000
    }
  let heirCase : Art1131EstateShareCase := { supCase with isStatutoryHeir := true }
  let unfixedCase : Art1131EstateShareCase := { supCase with proposedAllotmentFen := none }
  IO.println ""
  IO.println "《民法典》第1131条继承人以外受扶养人或扶养较多者酌情分得遗产"
  IO.println s!"    - 继承人以外扶养较多者(遗产500000元/拟分100000元): 归类={repr (classifyEligibility supCase)} 分得(分)={allottedShareFen supCase} 剩余(分)={remainingEstateFen supCase}"
  IO.println s!"    - 法定继承人(不适用本条): 资格={repr (isEligibleForArt1131Share heirCase)} 有效数额={repr (allottedShareOptFen heirCase)}"
  IO.println s!"    - 尚未确定具体数额: 资格={repr (isEligibleForArt1131Share unfixedCase)} 有效数额={repr (allottedShareOptFen unfixedCase)}"

end CnLaw.Semantics.TestamentaryBequestDiscretion
