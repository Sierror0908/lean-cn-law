import Init

/-!
# CnLaw.Semantics.SocialInsuranceBaseBounds — 《社会保险法》第 60 条用人单位缴费义务与外置上下限参数化基数核定

本模块基于仓库已收录的 `corpus/social_insurance_law.md`（《中华人民共和国社会保险法》，中华人民共和国主席令第 25 号 2018 年修法决定，2018 年 12 月 29 日施行，第 291 行、第 293 行），对第六十条用人单位自行申报、按时足额缴纳、非因不可抗力等法定事由不得缓缴减免、代扣代缴及按月明细告知义务进行 Lean 4 正面核验，并结合社保经办实务中按社平工资一定上下限比例（如 60% 与 300%）核定缴费基数的参数化上下限计算口径提供精确整数交叉相乘验证。

口径与来源声明：第六十条原文并未载明具体上下限百分数，缴费基数下限 60% 与上限 300%（一般化为外置参数 `floorPct` 与 `ceilingPct`）属于经办核定参数外置输入，绝不伪造为《社会保险法》第 60 条字面内容。货币金额统一以整数“分”（`Nat`，1 元 = 100 分）计量；比例比较采用精确整数交叉相乘（以 `1/100` 分为单位，避免整数除法截断误差）；前置履行事实与实际月工资均以 `Option` 承载，缺失时返回 `none`，不作静默推定。

## 核验内容

1. **用人单位自行申报、按时足额缴纳、不可抗力缓缴及代扣代缴告知义务**（第 60 条第 1 款）：依据“第六十条 用人单位应当自行申报、按时足额缴纳社会保险费，非因不可抗力等法定事由不得缓缴、减免。职工应当缴纳的社会保险费由用人单位代扣代缴，用人单位应当按月将缴纳社会保险费的明细情况告知本人。”，经证明：无不可抗力等法定事由时不得缓缴减免；用人单位同时完成自行申报、按时足额缴纳（或具备不可抗力等法定缓缴事由）、代扣代缴及按月告知明细四项要件方属合规，任一项未履行即构成不合规，任一项事实未查明（`none`）返回 `none`。
2. **灵活就业人员直接缴费通道**（第 60 条第 2 款）：依据“无雇工的个体工商户、未在用人单位参加社会保险的非全日制从业人员以及其他灵活就业人员，可以直接向社会保险费征收机构缴纳社会保险费。”，以主体身份枚举区分用人单位代扣代缴路径与灵活就业人员直接缴纳路径。
3. **外置上下限参数化缴费基数核定（60%/300% 为经办核定参数外置输入）**：在合法参数区间（`floorPct ≤ ceilingPct`）内，经证明核定基数（以 `1/100` 分精确表示）恒落于下限与上限闭区间内，低于下限时提升至下限、区间内保持实际工资、高于上限时封顶于上限，且随实际工资单调不减；参数配置倒挂（`ceilingPct < floorPct`）或实际工资缺失（`none`）均返回 `none`。具体算例：以外置社平工资 10,000.00 元（1,000,000 分）及外置经办参数 60%/300% 为例，月工资 5,999.99 元（599,999 分）核定为下限 6,000.00 元，月工资 6,000.00 元与 30,000.00 元均按实际工资核定，月工资 30,000.01 元（3,000,001 分）封顶于 30,000.00 元。

建模边界：本模块与既有 `CnLaw/Semantics/Social/SocialInsurance/Arrears.lean`（第 86 条欠缴滞纳金万分之五计收）及 `CnLaw/Semantics/Social/SocialInsurance/Assessment.lean`（第 62 条未申报按上月 110% 核定）条文不重叠、分工互补；本模块不建模养老、医疗、失业、工伤、生育各险种具体费率，不硬编码各省年度全口径社平工资取值，亦不建模“不可抗力等法定事由”的个案事实认定与缓缴审批程序——上述参数与裁量事实由外部核定。
-/

namespace CnLaw.Semantics.SocialInsuranceBaseBounds

/-! ## 一、第 60 条用人单位缴费义务与缴费主体路径（第 60 条） -/

/-- 缴费主体类型（第 60 条）：区分用人单位参保职工（代扣代缴）与灵活就业人员等三类直接缴费主体。 -/
inductive ContributorCategory where
  | employerWithheldEmployee
  | selfEmployedNoWorkers
  | partTimeNotWithEmployer
  | otherFlexibleWorker
  deriving DecidableEq, Repr

/-- 缴费渠道（第 60 条第 1 款、第 2 款）：区分用人单位代扣代缴与直接向征收机构缴纳。 -/
inductive PaymentChannel where
  | employerWithholding
  | directToCollectionAgency
  deriving DecidableEq, Repr

/-- 依据主体类型判定法定缴费渠道（第 60 条第 1 款、第 2 款）。 -/
def statutoryPaymentChannel : ContributorCategory → PaymentChannel
  | .employerWithheldEmployee => .employerWithholding
  | .selfEmployedNoWorkers => .directToCollectionAgency
  | .partTimeNotWithEmployer => .directToCollectionAgency
  | .otherFlexibleWorker => .directToCollectionAgency

/-- 缓缴或减免许可判定（第 60 条第 1 款）。 -/
inductive DeferralPermission where
  | permitted
  | prohibited
  deriving DecidableEq, Repr

/-- 判定是否允许缓缴、减免（第 60 条第 1 款）：“非因不可抗力等法定事由不得缓缴、减免。”；法定事由未查明时返回 `none`。 -/
def evalDeferralPermission (hasStatutoryDeferralGround : Option Bool) : Option DeferralPermission :=
  match hasStatutoryDeferralGround with
  | none => none
  | some true => some .permitted
  | some false => some .prohibited

/-- 用人单位第 60 条第 1 款四项义务履行输入：任一事实未查明均以 `none` 表达。 -/
structure Art60EmployerDutyInput where
  /-- 是否自行申报。 -/
  declaredSelf : Option Bool
  /-- 是否按时足额缴纳。 -/
  paidOnTimeAndFull : Option Bool
  /-- 是否存在不可抗力等法定缓缴、减免事由。 -/
  hasStatutoryDeferralGround : Option Bool
  /-- 是否代扣代缴职工应当缴纳的社会保险费。 -/
  withheldEmployeeShare : Option Bool
  /-- 是否按月将缴纳社会保险费的明细情况告知本人。 -/
  disclosedMonthlyDetail : Option Bool
  deriving DecidableEq, Repr

/-- 用人单位履行第 60 条第 1 款义务状态。 -/
inductive EmployerDutyStatus where
  | compliant
  | nonCompliant
  deriving DecidableEq, Repr

/-- 核定用人单位是否全面履行第 60 条第 1 款义务：任一事实缺失返回 `none`；全部已查明时须同时满足自行申报、按时足额缴纳（或具法定缓缴事由）、代扣代缴与按月告知明细。 -/
def evalEmployerDuties (inp : Art60EmployerDutyInput) : Option EmployerDutyStatus :=
  match inp.declaredSelf, inp.paidOnTimeAndFull, inp.hasStatutoryDeferralGround,
        inp.withheldEmployeeShare, inp.disclosedMonthlyDetail with
  | some decl, some paid, some ground, some withheld, some disclosed =>
    if decl && (paid || ground) && withheld && disclosed then
      some .compliant
    else
      some .nonCompliant
  | _, _, _, _, _ => none

/-! ## 二、外置上下限参数化缴费基数核定（经办核定参数外置输入，精确整数交叉相乘） -/

/-- 外置经办核定基数上下限参数（非第 60 条字面规定；实务常见取值为 `floorPct = 60`、`ceilingPct = 300`）。 -/
structure BaseBoundsParams where
  /-- 外置统筹地区/省级上年度社平工资（分）。 -/
  avgWageFen : Nat
  /-- 外置下限百分数（如 60 表示 60%）。 -/
  floorPct : Nat
  /-- 外置上限百分数（如 300 表示 300%）。 -/
  ceilingPct : Nat
  deriving DecidableEq, Repr

/-- 缴费基数落点区间分类。 -/
inductive BaseZone where
  | belowFloor
  | withinBounds
  | aboveCeiling
  deriving DecidableEq, Repr

/-- 下限精确缩放值（以 `1/100` 分为单位，等于 `avgWageFen * floorPct`，避免整除截断）。 -/
def floorScaled100 (p : BaseBoundsParams) : Nat :=
  p.avgWageFen * p.floorPct

/-- 上限精确缩放值（以 `1/100` 分为单位，等于 `avgWageFen * ceilingPct`）。 -/
def ceilingScaled100 (p : BaseBoundsParams) : Nat :=
  p.avgWageFen * p.ceilingPct

/-- 实际工资精确缩放值（以 `1/100` 分为单位，等于 `actualWageFen * 100`）。 -/
def wageScaled100 (actualWageFen : Nat) : Nat :=
  actualWageFen * 100

/-- 判定实际工资相对于外置上下限的区间归属：参数倒挂（`ceilingPct < floorPct`）返回 `none`。 -/
def classifyBaseZone (p : BaseBoundsParams) (actualWageFen : Nat) : Option BaseZone :=
  if p.floorPct ≤ p.ceilingPct then
    if wageScaled100 actualWageFen < floorScaled100 p then
      some .belowFloor
    else if ceilingScaled100 p < wageScaled100 actualWageFen then
      some .aboveCeiling
    else
      some .withinBounds
  else
    none

/-- 计算外置上下限约束后的核定基数（以 `1/100` 分精确表示）：参数倒挂返回 `none`。 -/
def effectiveBaseScaled100 (p : BaseBoundsParams) (actualWageFen : Nat) : Option Nat :=
  if p.floorPct ≤ p.ceilingPct then
    some (min (max (wageScaled100 actualWageFen) (floorScaled100 p)) (ceilingScaled100 p))
  else
    none

/-- 综合核定区间归属与精确基数：实际工资缺失（`none`）或上下限倒挂均返回 `none`。 -/
def evalContributionBase (p : BaseBoundsParams) (actualWageFen : Option Nat) : Option (BaseZone × Nat) :=
  match actualWageFen with
  | none => none
  | some w =>
    match classifyBaseZone p w, effectiveBaseScaled100 p w with
    | some z, some b => some (z, b)
    | _, _ => none

/-! ## 三、第 60 条法定义务核验定理 -/

/-- 禁止随意缓缴减免定理（第 60 条第 1 款）：无不可抗力等法定事由时，不得缓缴、减免。 -/
theorem art60_deferral_prohibited_without_statutory_ground :
    evalDeferralPermission (some false) = some .prohibited := rfl

/-- 法定事由允许缓缴定理（第 60 条第 1 款）：存在不可抗力等法定事由时，允许依法缓缴、减免。 -/
theorem art60_deferral_permitted_with_statutory_ground :
    evalDeferralPermission (some true) = some .permitted := rfl

/-- 缓缴事由缺失保留定理（第 60 条第 1 款）：法定事由未查明时返回 `none`。 -/
theorem art60_deferral_none_returns_none :
    evalDeferralPermission none = none := rfl

/-- 灵活就业等三类主体直接缴费定理（第 60 条第 2 款）：无雇工个体工商户、未在用人单位参保非全日制人员与其他灵活就业人员均适用直接向征收机构缴纳路径。 -/
theorem art60_flexible_workers_direct_channel :
    statutoryPaymentChannel .employerWithheldEmployee = .employerWithholding ∧
    statutoryPaymentChannel .selfEmployedNoWorkers = .directToCollectionAgency ∧
    statutoryPaymentChannel .partTimeNotWithEmployer = .directToCollectionAgency ∧
    statutoryPaymentChannel .otherFlexibleWorker = .directToCollectionAgency := by
  decide

/-- 任一履责事实缺失返回 `none` 定理（第 60 条第 1 款）：五项输入中任一项为 `none` 时，不作静默推定。 -/
theorem art60_missing_any_duty_fact_returns_none (inp : Art60EmployerDutyInput)
    (h : inp.declaredSelf = none ∨ inp.paidOnTimeAndFull = none ∨
         inp.hasStatutoryDeferralGround = none ∨ inp.withheldEmployeeShare = none ∨
         inp.disclosedMonthlyDetail = none) :
    evalEmployerDuties inp = none := by
  unfold evalEmployerDuties
  rcases h with h1 | h2 | h3 | h4 | h5
  · simp [h1]
  · cases inp.declaredSelf <;> simp [h2]
  · cases inp.declaredSelf <;> cases inp.paidOnTimeAndFull <;> simp [h3]
  · cases inp.declaredSelf <;> cases inp.paidOnTimeAndFull <;>
    cases inp.hasStatutoryDeferralGround <;> simp [h4]
  · cases inp.declaredSelf <;> cases inp.paidOnTimeAndFull <;>
    cases inp.hasStatutoryDeferralGround <;> cases inp.withheldEmployeeShare <;> simp [h5]

/-- 全面履行合规定理（第 60 条第 1 款）：自行申报、按时足额缴纳、代扣代缴与按月告知明细均已履行时，无论是否具法定缓缴事由均为合规。 -/
theorem art60_full_performance_compliant (g : Bool) :
    evalEmployerDuties ⟨some true, some true, some g, some true, some true⟩ = some .compliant := by
  cases g <;> rfl

/-- 无故欠缴不合规定理（第 60 条第 1 款）：未按时足额缴纳且无不可抗力等法定事由时，必然不合规。 -/
theorem art60_unpaid_without_ground_noncompliant (d w m : Bool) :
    evalEmployerDuties ⟨some d, some false, some false, some w, some m⟩ = some .nonCompliant := by
  cases d <;> cases w <;> cases m <;> rfl

/-- 未代扣代缴或未按月告知明细不合规定理（第 60 条第 1 款）：即便已申报缴费，未代扣代缴或未按月告知明细仍属不合规。 -/
theorem art60_missing_withholding_or_disclosure_noncompliant (d p g w m : Bool)
    (h : w = false ∨ m = false) :
    evalEmployerDuties ⟨some d, some p, some g, some w, some m⟩ = some .nonCompliant := by
  rcases h with rfl | rfl <;> cases d <;> cases p <;> cases g <;>
    first | (cases m <;> rfl) | (cases w <;> rfl)

/-! ## 四、外置上下限参数化基数边界、单调性与不变量定理 -/

/-- 参数倒挂拒绝定理：外置下限百分数大于上限百分数时，基数核定返回 `none`。 -/
theorem base_invalid_bounds_returns_none (p : BaseBoundsParams) (w : Nat)
    (h : p.ceilingPct < p.floorPct) :
    effectiveBaseScaled100 p w = none ∧ classifyBaseZone p w = none := by
  have hle : ¬ p.floorPct ≤ p.ceilingPct := by omega
  unfold effectiveBaseScaled100 classifyBaseZone
  simp [hle]

/-- 工资缺失保留定理：实际工资为 `none` 时，综合基数核定返回 `none`，不静默归零。 -/
theorem base_missing_wage_returns_none (p : BaseBoundsParams) :
    evalContributionBase p none = none := rfl

/-- 核定基数上下限闭区间守恒定理：参数合法时，核定基数精确值恒满足下限 ≤ 核定基数 ≤ 上限。 -/
theorem base_clamped_within_floor_and_ceiling (p : BaseBoundsParams) (w : Nat)
    (hvalid : p.floorPct ≤ p.ceilingPct) :
    ∃ b, effectiveBaseScaled100 p w = some b ∧
         floorScaled100 p ≤ b ∧ b ≤ ceilingScaled100 p := by
  unfold effectiveBaseScaled100 floorScaled100 ceilingScaled100 wageScaled100
  have hfc : p.avgWageFen * p.floorPct ≤ p.avgWageFen * p.ceilingPct :=
    Nat.mul_le_mul_left p.avgWageFen hvalid
  refine ⟨min (max (w * 100) (p.avgWageFen * p.floorPct)) (p.avgWageFen * p.ceilingPct), ?_, ?_, ?_⟩
  · simp [hvalid]
  · omega
  · omega

/-- 低于下限托底定理：实际工资低于外置下限时，核定基数精确等于下限。 -/
theorem base_below_floor_lifts_to_floor (p : BaseBoundsParams) (w : Nat)
    (hvalid : p.floorPct ≤ p.ceilingPct)
    (hlow : wageScaled100 w < floorScaled100 p) :
    effectiveBaseScaled100 p w = some (floorScaled100 p) ∧
    classifyBaseZone p w = some .belowFloor := by
  unfold effectiveBaseScaled100 classifyBaseZone floorScaled100 ceilingScaled100 wageScaled100 at *
  have hfc : p.avgWageFen * p.floorPct ≤ p.avgWageFen * p.ceilingPct :=
    Nat.mul_le_mul_left p.avgWageFen hvalid
  constructor
  · simp [hvalid]
    omega
  · simp [hvalid, hlow]

/-- 区间内原值保留定理：实际工资处于外置上下限闭区间内时，核定基数精确等于实际工资。 -/
theorem base_within_bounds_preserves_wage (p : BaseBoundsParams) (w : Nat)
    (hvalid : p.floorPct ≤ p.ceilingPct)
    (hge : floorScaled100 p ≤ wageScaled100 w)
    (hle : wageScaled100 w ≤ ceilingScaled100 p) :
    effectiveBaseScaled100 p w = some (wageScaled100 w) ∧
    classifyBaseZone p w = some .withinBounds := by
  unfold effectiveBaseScaled100 classifyBaseZone floorScaled100 ceilingScaled100 wageScaled100 at *
  have hnotlow : ¬ w * 100 < p.avgWageFen * p.floorPct := by omega
  have hnothigh : ¬ p.avgWageFen * p.ceilingPct < w * 100 := by omega
  constructor
  · simp [hvalid]
    omega
  · simp [hvalid, hnotlow, hnothigh]

/-- 高于上限封顶定理：实际工资超过外置上限时，核定基数精确等于上限。 -/
theorem base_above_ceiling_caps_at_ceiling (p : BaseBoundsParams) (w : Nat)
    (hvalid : p.floorPct ≤ p.ceilingPct)
    (hhigh : ceilingScaled100 p < wageScaled100 w) :
    effectiveBaseScaled100 p w = some (ceilingScaled100 p) ∧
    classifyBaseZone p w = some .aboveCeiling := by
  unfold effectiveBaseScaled100 classifyBaseZone floorScaled100 ceilingScaled100 wageScaled100 at *
  have hfc : p.avgWageFen * p.floorPct ≤ p.avgWageFen * p.ceilingPct :=
    Nat.mul_le_mul_left p.avgWageFen hvalid
  have hnotlow : ¬ w * 100 < p.avgWageFen * p.floorPct := by omega
  constructor
  · simp [hvalid]
    omega
  · simp [hvalid, hnotlow, hhigh]

/-- 核定基数单调不减定理：参数合法时，实际工资越高，核定基数不少于较低工资的核定基数。 -/
theorem base_monotone_in_wage (p : BaseBoundsParams) (w1 w2 : Nat)
    (hvalid : p.floorPct ≤ p.ceilingPct) (hw : w1 ≤ w2)
    (b1 b2 : Nat)
    (h1 : effectiveBaseScaled100 p w1 = some b1)
    (h2 : effectiveBaseScaled100 p w2 = some b2) :
    b1 ≤ b2 := by
  unfold effectiveBaseScaled100 wageScaled100 floorScaled100 ceilingScaled100 at h1 h2
  simp [hvalid] at h1 h2
  omega

/-! ## 五、具体算例 -/

/-- 具体算例一（外置 60%/300% 经办参数）：社平工资 10,000.00 元（1,000,000 分）下，核验 5,999.99 元托底至 6,000.00 元、6,000.00 元与 30,000.00 元原值保留、30,000.01 元封顶于 30,000.00 元，以及工资缺失与参数倒挂均返回 `none`。 -/
theorem base_concrete_60_300_boundaries :
    let p : BaseBoundsParams := ⟨1000000, 60, 300⟩
    evalContributionBase p (some 599999) = some (.belowFloor, 60000000) ∧
    evalContributionBase p (some 600000) = some (.withinBounds, 60000000) ∧
    evalContributionBase p (some 3000000) = some (.withinBounds, 300000000) ∧
    evalContributionBase p (some 3000001) = some (.aboveCeiling, 300000000) ∧
    evalContributionBase p none = none ∧
    evalContributionBase ⟨1000000, 301, 300⟩ (some 1000000) = none := by
  decide

/-- 具体算例二（第 60 条第 1 款）：核验全面履责合规、无故欠缴不合规、因不可抗力缓缴合规、未告知月度明细不合规及事实缺失返回 `none`。 -/
theorem art60_concrete_compliance_and_deferral :
    evalEmployerDuties ⟨some true, some true, some false, some true, some true⟩ = some .compliant ∧
    evalEmployerDuties ⟨some true, some false, some false, some true, some true⟩ = some .nonCompliant ∧
    evalEmployerDuties ⟨some true, some false, some true, some true, some true⟩ = some .compliant ∧
    evalEmployerDuties ⟨some true, some true, some false, some true, some false⟩ = some .nonCompliant ∧
    evalEmployerDuties ⟨some true, some true, some false, some true, none⟩ = none := by
  decide

/-- 演示输出。 -/
def demoOutput : String :=
  "SocialInsuranceBaseBounds verified: Art. 60 employer duties + externalized 60%/300% base bounds (17 public theorems)."

end CnLaw.Semantics.SocialInsuranceBaseBounds
