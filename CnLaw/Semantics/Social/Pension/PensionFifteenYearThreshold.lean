import Init

/-!
# CnLaw.Semantics.PensionFifteenYearThreshold — 《社会保险法》第 16 条基本养老金累计缴费满十五年条件语义建模与守恒证明

版本与口径：本模块依据《中华人民共和国社会保险法》（2010 年 10 月 28 日通过，2018 年 12 月 29 日修正，
中华人民共和国主席令第 25 号）第十六条（语料 `corpus/social_insurance_law.md` 第 69–71 行），
对参加基本养老保险的个人达到法定退休年龄时累计缴费满十五年按月领取基本养老金，以及不足十五年时的两条法定衔接路径
进行 Lean 4 正面核验。语料汉字条号在本模块注释中以阿拉伯数字第 16 条简称指代。

计量口径：统一以月（`Nat`，1 年 = 12 个月，15 年 = 180 个月）为累计缴费期间计量单位；
个人累计缴费月数以 `Option Nat` 承载（`none` 表示尚未核定，返回待核定，不静默归零）。

1. **满十五年即 180 个月标准与差额守恒**（第 16 条第一款）：“参加基本养老保险的个人，达到法定退休年龄时累计缴费满十五年的，
   按月领取基本养老金。”经证明 15 年精确折合 180 个月（`art16_fifteen_years_eq_180_months`）；
   累计缴费不足 180 个月时，已缴月数与所差月数之和恒等于 180 个月且所差月数严格大于 0
   （`art16_shortfall_conserved`），缴费补足后总月数恰为 180 个月并满足满十五年条件
   （`art16_makeup_reaches_180_months`）；已满 180 个月时所差月数恒为 0 且超出月数守恒
   （`art16_met_shortfall_zero`）。

2. **参保、达到法定退休年龄与缴费月数核定要件**（第 16 条第一款、第二款）：未参加基本养老保险的，
   不适用本条领取或衔接规则（`art16_not_enrolled_bars_entitlement`）；未达到法定退休年龄的，
   即使已缴满 180 个月亦尚未触发本条退休时领取规则（`art16_under_retirement_age_defers`）；
   累计缴费月数未核定（`none`）时保持待核定，不静默归零（`art16_unspecified_months_pending`）；
   已参保且达到法定退休年龄时，满 180 个月按月领取基本养老金（`art16_full_180_months_monthly_pension`），
   不足 180 个月则进入差额衔接情形（`art16_under_180_months_shortfall_options`），按月领取基本养老金的
   全称充要条件一并获证（`art16_monthly_pension_iff`）。

3. **不足十五年时的两条法定衔接路径**（第 16 条第二款）：“参加基本养老保险的个人，达到法定退休年龄时累计缴费不足十五年的，
   可以缴费至满十五年，按月领取基本养老金；也可以转入新型农村社会养老保险或者城镇居民社会养老保险，
   按照国务院规定享受相应的养老保险待遇。”经证明选择缴费至满十五年时最终按月领取基本养老金
   （`art16_continue_paying_yields_monthly_pension`），选择转入城乡居民社会养老保险时不按职工基本养老金口径按月领取
   （`art16_transfer_to_resident_not_employee_monthly`），两条法定衔接路径彼此穷尽（`art16_shortfall_paths_exhaustive`）。

4. **具体算例**（第 16 条）：已参保且达到法定退休年龄的个人，累计缴费 179 个月时差 1 个月满十五年，
   进入两条法定衔接路径（缴费补足 1 个月后即达 180 个月并按月领取基本养老金）；累计缴费 180 个月时即满十五年，
   所差月数为 0，直接按月领取基本养老金；累计缴费 181 个月亦直接按月领取（`art16_179_vs_180_months_concrete`）；
   未达到法定退休年龄（即使已缴 180 个月）、未参保或累计缴费月数为 `none` 时均不直接进入按月领取结果
   （`art16_age_enrollment_and_none_concrete`）。

建模边界：本模块严格依据《社会保险法》（2018 年修正版）第 16 条原文建模；2024 年全国人大常委会关于实施渐进式延迟法定退休年龄的决定
（自 2030 年 1 月 1 日起逐步提高按月领取基本养老金最低缴费年限至二十年）属第 16 条原文之外的新增改革规则，本模块不予建模。
本模块亦不建模法定退休年龄的具体核定、视同缴费年限的个案认定、基本养老金具体计发公式及城乡居民养老保险衔接细则——
上述事项由另行规定与经办机构核定。与既有 `CnLaw/Semantics/Social/Pension/` 下 `BenefitLocation.lean`（待遇领取地）、
`EmployeePensionPaymentMonths.lean`（个人账户计发月数）、`FlexibleRetirement.lean`（渐进延迟退休年龄）、
`SystemTransition.lean`（制度衔接）及各类企业年金、职业年金、个人养老金模块条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.PensionFifteenYearThreshold

/-! ## 一、十五年即 180 个月法定标准与差额守恒（第 16 条） -/

/-- 每年折合 12 个月。 -/
def monthsPerYear : Nat := 12

/-- 第 16 条：“累计缴费满十五年的”法定最低缴费年数（15 年）。 -/
def minimumContributionYears : Nat := 15

/-- 第 16 条：十五年精确折合 180 个月。 -/
def minimumContributionMonths : Nat := 180

/-- 第 16 条：累计缴费不足 180 个月时，距满十五年尚差的月数；已满 180 个月时为 0。 -/
def shortfallMonthsTo15Years (paidMonths : Nat) : Nat :=
  minimumContributionMonths - paidMonths

/-- 第 16 条：累计缴费达到 180 个月以上时，超出 180 个月的月数。 -/
def excessMonthsOver15Years (paidMonths : Nat) : Nat :=
  paidMonths - minimumContributionMonths

/-- 第 16 条：判断累计缴费月数是否已满十五年（180 个月）。 -/
def meetsFifteenYearRequirement (paidMonths : Nat) : Bool :=
  decide (minimumContributionMonths ≤ paidMonths)

/-- 第 16 条：缴费至满十五年后的累计缴费总月数。 -/
def totalMonthsAfterMakeup (paidMonths : Nat) : Nat :=
  paidMonths + shortfallMonthsTo15Years paidMonths

/-- 第 16 条：15 年精确等于 180 个月。 -/
theorem art16_fifteen_years_eq_180_months :
    minimumContributionYears * monthsPerYear = minimumContributionMonths ∧
    minimumContributionMonths = 180 := by
  decide

/-- 第 16 条守恒定理（不足十五年）：已缴月数与所差月数之和恒等于 180 个月，且所差月数严格大于 0。 -/
theorem art16_shortfall_conserved (paid : Nat) (h : paid < minimumContributionMonths) :
    paid + shortfallMonthsTo15Years paid = minimumContributionMonths ∧
    0 < shortfallMonthsTo15Years paid := by
  simp [shortfallMonthsTo15Years, minimumContributionMonths] at h ⊢
  omega

/-- 第 16 条：不足十五年者缴费补足差额后，累计月数恰为 180 个月并满足满十五年条件。 -/
theorem art16_makeup_reaches_180_months (paid : Nat) (h : paid < minimumContributionMonths) :
    totalMonthsAfterMakeup paid = minimumContributionMonths ∧
    meetsFifteenYearRequirement (totalMonthsAfterMakeup paid) = true := by
  have hsum : paid + (180 - paid) = 180 := by
    simp [minimumContributionMonths] at h
    omega
  simp [totalMonthsAfterMakeup, shortfallMonthsTo15Years, meetsFifteenYearRequirement,
    minimumContributionMonths, hsum]

/-- 第 16 条守恒定理（已满十五年）：所差月数恒为 0，且 180 个月与超出月数之和恒等于实际累计缴费月数。 -/
theorem art16_met_shortfall_zero (paid : Nat) (h : minimumContributionMonths ≤ paid) :
    shortfallMonthsTo15Years paid = 0 ∧
    minimumContributionMonths + excessMonthsOver15Years paid = paid := by
  simp [shortfallMonthsTo15Years, excessMonthsOver15Years, minimumContributionMonths] at h ⊢
  omega

/-! ## 二、达到法定退休年龄时的领取资格与两条衔接路径（第 16 条） -/

/-- 第 16 条第二款：累计缴费不足十五年时的两条法定衔接路径。
1. `continuePayingTo15Years`：“可以缴费至满十五年，按月领取基本养老金”；
2. `transferToResidentPension`：“也可以转入新型农村社会养老保险或者城镇居民社会养老保险，按照国务院规定享受相应的养老保险待遇”。 -/
inductive AlternativePath where
  | continuePayingTo15Years
  | transferToResidentPension
  deriving Repr, DecidableEq

/-- 第 16 条：基本养老保险个人在退休时点的法定待遇判定结果。 -/
inductive PensionEntitlementOutcome where
  | monthlyBasicPension
  | shortfallOptions (shortfallMonths : Nat)
  | notYetRetirementAge
  | notEnrolled
  | pendingVerification
  deriving Repr, DecidableEq

/-- 第 16 条：基本养老金领取条件案件输入——是否参加基本养老保险、是否达到法定退休年龄，
以及累计缴费月数（`none` 表示尚未核定，不静默归零）。 -/
structure BasicPensionCase where
  enrolledBasicPension : Bool
  reachedStatutoryRetirementAge : Bool
  cumulativePaidMonths : Option Nat
  deriving Repr, DecidableEq

/-- 《社会保险法》第 16 条：判定个人是否按月领取基本养老金或进入不足十五年衔接路径。 -/
def assessArt16Entitlement (c : BasicPensionCase) : PensionEntitlementOutcome :=
  if !c.enrolledBasicPension then
    .notEnrolled
  else if !c.reachedStatutoryRetirementAge then
    .notYetRetirementAge
  else
    match c.cumulativePaidMonths with
    | none => .pendingVerification
    | some paid =>
      if meetsFifteenYearRequirement paid then
        .monthlyBasicPension
      else
        .shortfallOptions (shortfallMonthsTo15Years paid)

/-- 第 16 条：结合不足十五年时的衔接选择，判定最终是否按月领取基本养老金。 -/
def resolvesToMonthlyBasicPension (c : BasicPensionCase) (choice : AlternativePath) : Bool :=
  match assessArt16Entitlement c with
  | .monthlyBasicPension => true
  | .shortfallOptions _ =>
    match choice with
    | .continuePayingTo15Years => true
    | .transferToResidentPension => false
  | .notYetRetirementAge | .notEnrolled | .pendingVerification => false

/-- 第 16 条：未参加基本养老保险的，不适用本条按月领取或衔接规则。 -/
theorem art16_not_enrolled_bars_entitlement (c : BasicPensionCase)
    (h : c.enrolledBasicPension = false) :
    assessArt16Entitlement c = .notEnrolled := by
  simp [assessArt16Entitlement, h]

/-- 第 16 条：已参保但未达到法定退休年龄的，尚未触发本条退休时按月领取基本养老金规则。 -/
theorem art16_under_retirement_age_defers (c : BasicPensionCase)
    (he : c.enrolledBasicPension = true) (ha : c.reachedStatutoryRetirementAge = false) :
    assessArt16Entitlement c = .notYetRetirementAge := by
  simp [assessArt16Entitlement, he, ha]

/-- 第 16 条：已参保且达到法定退休年龄但累计缴费月数未核定（`none`）时，返回待核定，不静默归零。 -/
theorem art16_unspecified_months_pending (c : BasicPensionCase)
    (he : c.enrolledBasicPension = true) (ha : c.reachedStatutoryRetirementAge = true)
    (hm : c.cumulativePaidMonths = none) :
    assessArt16Entitlement c = .pendingVerification := by
  simp [assessArt16Entitlement, he, ha, hm]

/-- 第 16 条第一款：参加基本养老保险的个人，达到法定退休年龄时累计缴费满 180 个月（15 年）的，按月领取基本养老金。 -/
theorem art16_full_180_months_monthly_pension (c : BasicPensionCase) (paid : Nat)
    (he : c.enrolledBasicPension = true) (ha : c.reachedStatutoryRetirementAge = true)
    (hm : c.cumulativePaidMonths = some paid) (h180 : minimumContributionMonths ≤ paid) :
    assessArt16Entitlement c = .monthlyBasicPension := by
  simp [assessArt16Entitlement, meetsFifteenYearRequirement, he, ha, hm, h180]

/-- 第 16 条第二款：参加基本养老保险的个人，达到法定退休年龄时累计缴费不足 180 个月的，
进入两条法定衔接路径并携带精确所差月数。 -/
theorem art16_under_180_months_shortfall_options (c : BasicPensionCase) (paid : Nat)
    (he : c.enrolledBasicPension = true) (ha : c.reachedStatutoryRetirementAge = true)
    (hm : c.cumulativePaidMonths = some paid) (hlt : paid < minimumContributionMonths) :
    assessArt16Entitlement c = .shortfallOptions (minimumContributionMonths - paid) := by
  have hnot : ¬ (minimumContributionMonths ≤ paid) := by omega
  simp [assessArt16Entitlement, meetsFifteenYearRequirement, shortfallMonthsTo15Years,
    he, ha, hm, hnot]

/-- 第 16 条第一款全称充要条件：直接按月领取基本养老金，当且仅当已参加基本养老保险、
达到法定退休年龄，且经核定的累计缴费月数达到 180 个月以上。 -/
theorem art16_monthly_pension_iff (c : BasicPensionCase) :
    assessArt16Entitlement c = .monthlyBasicPension ↔
      c.enrolledBasicPension = true ∧
      c.reachedStatutoryRetirementAge = true ∧
      ∃ paid, c.cumulativePaidMonths = some paid ∧ minimumContributionMonths ≤ paid := by
  obtain ⟨e, a, m⟩ := c
  cases e <;> cases a <;> cases m with
  | none =>
    simp [assessArt16Entitlement]
  | some paid =>
    by_cases h : minimumContributionMonths ≤ paid
    · simp [assessArt16Entitlement, meetsFifteenYearRequirement, h]
    · simp [assessArt16Entitlement, meetsFifteenYearRequirement, h]

/-- 第 16 条第二款：累计缴费不足十五年时，选择缴费至满十五年的，最终按月领取基本养老金。 -/
theorem art16_continue_paying_yields_monthly_pension (c : BasicPensionCase) (paid : Nat)
    (he : c.enrolledBasicPension = true) (ha : c.reachedStatutoryRetirementAge = true)
    (hm : c.cumulativePaidMonths = some paid) (hlt : paid < minimumContributionMonths) :
    resolvesToMonthlyBasicPension c .continuePayingTo15Years = true := by
  have hnot : ¬ (minimumContributionMonths ≤ paid) := by omega
  simp [resolvesToMonthlyBasicPension, assessArt16Entitlement, meetsFifteenYearRequirement,
    he, ha, hm, hnot]

/-- 第 16 条第二款：累计缴费不足十五年时，选择转入新型农村社会养老保险或者城镇居民社会养老保险的，
按照国务院规定享受相应养老保险待遇，不按职工基本养老金口径按月领取。 -/
theorem art16_transfer_to_resident_not_employee_monthly (c : BasicPensionCase) (paid : Nat)
    (he : c.enrolledBasicPension = true) (ha : c.reachedStatutoryRetirementAge = true)
    (hm : c.cumulativePaidMonths = some paid) (hlt : paid < minimumContributionMonths) :
    resolvesToMonthlyBasicPension c .transferToResidentPension = false := by
  have hnot : ¬ (minimumContributionMonths ≤ paid) := by omega
  simp [resolvesToMonthlyBasicPension, assessArt16Entitlement, meetsFifteenYearRequirement,
    he, ha, hm, hnot]

/-- 第 16 条第二款：不足十五年时的两条法定衔接路径穷尽。 -/
theorem art16_shortfall_paths_exhaustive (p : AlternativePath) :
    p = .continuePayingTo15Years ∨ p = .transferToResidentPension := by
  cases p <;> simp

/-! ## 三、179 个月与 180 个月及未达退休年龄具体算例核验（第 16 条） -/

/-- 第 16 条具体算例（一）：累计缴费 179 个月（差 1 个月满十五年）时进入两条法定衔接路径，
补缴 1 个月后达 180 个月且按月领取基本养老金；累计缴费 180 个月（满十五年）时直接按月领取基本养老金，
所差月数为 0；累计缴费 181 个月亦直接按月领取。 -/
theorem art16_179_vs_180_months_concrete :
    assessArt16Entitlement
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := some 179
      } = .shortfallOptions 1 ∧
    totalMonthsAfterMakeup 179 = 180 ∧
    resolvesToMonthlyBasicPension
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := some 179
      } .continuePayingTo15Years = true ∧
    resolvesToMonthlyBasicPension
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := some 179
      } .transferToResidentPension = false ∧
    assessArt16Entitlement
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := some 180
      } = .monthlyBasicPension ∧
    shortfallMonthsTo15Years 180 = 0 ∧
    assessArt16Entitlement
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := some 181
      } = .monthlyBasicPension := by
  decide

/-- 第 16 条具体算例（二）：已缴满 180 个月但未达到法定退休年龄时返回未达退休年龄；
未参保时返回未参保；累计缴费月数未核定（`none`）时返回待核定，不静默归零。 -/
theorem art16_age_enrollment_and_none_concrete :
    assessArt16Entitlement
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := false
      , cumulativePaidMonths := some 180
      } = .notYetRetirementAge ∧
    assessArt16Entitlement
      { enrolledBasicPension := false
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := some 180
      } = .notEnrolled ∧
    assessArt16Entitlement
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := none
      } = .pendingVerification ∧
    resolvesToMonthlyBasicPension
      { enrolledBasicPension := true
      , reachedStatutoryRetirementAge := true
      , cumulativePaidMonths := none
      } .continuePayingTo15Years = false := by
  decide

/-- Main.lean 演示输出入口：展示第 16 条 179 个月、180 个月与未达法定退休年龄的判定算例。 -/
def demoOutput : IO Unit := do
  let m179 : BasicPensionCase :=
    { enrolledBasicPension := true
    , reachedStatutoryRetirementAge := true
    , cumulativePaidMonths := some 179
    }
  let m180 : BasicPensionCase := { m179 with cumulativePaidMonths := some 180 }
  let underAge : BasicPensionCase := { m180 with reachedStatutoryRetirementAge := false }
  IO.println ""
  IO.println "《社会保险法》第16条基本养老金累计缴费满十五年（180个月）条件"
  IO.println s!"    - 179个月(差1个月) / 180个月(满15年): {repr (assessArt16Entitlement m179)} / {repr (assessArt16Entitlement m180)}"
  IO.println s!"    - 179个月缴费至满15年 / 转入城乡居民养老保险: {repr (resolvesToMonthlyBasicPension m179 .continuePayingTo15Years)} / {repr (resolvesToMonthlyBasicPension m179 .transferToResidentPension)}"
  IO.println s!"    - 缴满180个月但未达法定退休年龄: {repr (assessArt16Entitlement underAge)}"

end CnLaw.Semantics.PensionFifteenYearThreshold
