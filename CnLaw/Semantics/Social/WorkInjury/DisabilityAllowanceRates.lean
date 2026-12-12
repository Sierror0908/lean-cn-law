import Init

/-!
# CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates — 《工伤保险条例》伤残津贴比例、支付主体与最低工资补差语义建模与守恒证明

## 外部官本声明与计量口径
- **外部官本来源**：《工伤保险条例（2010修订）》（中华人民共和国国务院令第586号，2010年12月20日公布，2011年1月1日起施行；经聚法现行有效版本核对，暂未收录于仓库 `corpus/`）。
- **核心条文**：第三十五条第一款第（二）项（一级至四级伤残津贴比例与基金补差）、第三十六条第一款第（二）项（五级、六级难以安排工作时的伤残津贴比例与用人单位补差）。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）；为彻底避免比例乘除中的整数截断误差，津贴与差额计算采用百分之一分（`1/100` 分，即 `本人工资（分） × 百分比例分子`）及整数交叉相乘（`本人工资（分） × 比例分子 < 当地最低工资标准（分） × 100`）进行精确运算。未核定或未提供的本人工资、当地最低工资标准以 `Option Nat` 承载，不静默归零。

## 核心发现与机器核验内容
1. **六档伤残津贴比例与支付主体分流**（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：一级至四级伤残由工伤保险基金按本人工资的 90%、85%、80%、75% 按月支付伤残津贴；五级、六级伤残保留劳动关系并由用人单位安排适当工作，难以安排工作的由用人单位按本人工资的 70%、60% 按月发给伤残津贴；七级至十级伤残不设按月伤残津贴。经证明六档比例严格递减，一至四级与五至六级支付主体互不相交，且五、六级已安排适当工作或工伤职工已办理退休手续时不触发伤残津贴支付。
2. **低于当地最低工资标准补足差额与精确守恒**（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：伤残津贴实际金额低于当地最低工资标准的，一至四级由工伤保险基金补足差额，五、六级由用人单位补足差额。经全称证明，以百分之一分为单位时，按比例核定的原始津贴与最低工资补差额之和恒等于实发伤残津贴，且实发津贴既不低于当地最低工资标准，也不低于按比例核定的原始津贴；交叉相乘判定与补差正数条件充要等价。
3. **具体算例（当地最低工资 2,400 元、六级 60% 两侧精确 1 分之差）**：当地最低工资标准为 2,400.00 元（240,000 分）时，六级伤残难以安排工作的职工，若本人工资为 3,999.99 元（399,999 分），按 60% 核定原始津贴为 2,399.994 元（23,999,940 百分之一分），低于最低工资 0.006 元（60 百分之一分），用人单位须精确补足 60 百分之一分至 2,400.00 元；若本人工资为 4,000.00 元（400,000 分），原始津贴恰为 2,400.00 元，补差额为 0。

## 正交关系与建模边界
- **正交关系**：本模块聚焦《工伤保险条例》第三十五条第一款第（二）项与第三十六条第一款第（二）项的按月伤残津贴比例、支付主体与最低工资补差；与仓库既有 `CnLaw/Semantics/Social/WorkInjury/RetirementSupplement.lean`（第三十五条第一款第（三）项达到退休年龄停发伤残津贴及基本养老保险待遇补差）、`CnLaw/Semantics/Social/WorkInjury/DisabilityGrant.lean`（第三十七条等一次性伤残补助金）正交。
- **建模边界**：本模块不建模劳动能力鉴定与伤残等级评定事实、本人工资基数的上下限核定（第六十四条统筹地区职工平均工资 60% 至 300%）、当地最低工资标准年度调整、第三十五条第二款以伤残津贴为基数缴纳基本医疗保险费，以及第三十六条第二款经职工本人提出解除或终止劳动关系后的一次性工伤医疗补助金与一次性伤残就业补助金——上述裁量事实与地方标准由审理者及统筹地区规范另行核定。
-/

namespace CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates

/-! ## 一、伤残等级、比例与支付主体（第三十五条、第三十六条） -/

/-- 伤残等级分类（第三十五条、第三十六条、第三十七条）：一级至六级按档对应伤残津贴比例，七级至十级无按月伤残津贴。 -/
inductive DisabilityGrade where
  | grade1
  | grade2
  | grade3
  | grade4
  | grade5
  | grade6
  | grade7to10
  deriving DecidableEq, Repr

/-- 伤残津贴及最低工资补差的法定支付主体（第三十五条第一款第（二）项、第三十六条第一款第（二）项）。 -/
inductive AllowancePayer where
  | workInjuryFund
  | employer
  deriving DecidableEq, Repr

/-- 按月伤残津贴法定比例分子（分母为 100）：第三十五条第一款第（二）项规定“一级伤残为本人工资的90%，二级伤残为本人工资的85%，三级伤残为本人工资的80%，四级伤残为本人工资的75%”；第三十六条第一款第（二）项规定“五级伤残为本人工资的70%，六级伤残为本人工资的60%”；七级至十级无伤残津贴（`none`）。 -/
def allowanceRatePct : DisabilityGrade → Option Nat
  | .grade1     => some 90
  | .grade2     => some 85
  | .grade3     => some 80
  | .grade4     => some 75
  | .grade5     => some 70
  | .grade6     => some 60
  | .grade7to10 => none

/-- 伤残津贴适用情形：记录伤残等级、本人工资（分）、当地最低工资标准（分）、五六级是否已安排适当工作以及是否已办理退休手续。 -/
structure AllowanceCase where
  grade                : DisabilityGrade
  personalWageFen      : Option Nat
  localMinWageFen      : Option Nat
  employerArrangedWork : Bool
  retired              : Bool
  deriving DecidableEq, Repr

/-- 伤残津贴按月给付资格（第三十五条第一款第（二）项、第（三）项，第三十六条第一款第（二）项）：
未办理退休手续时，一级至四级直接享有伤残津贴；五级、六级“保留与用人单位的劳动关系，由用人单位安排适当工作。难以安排工作的，由用人单位按月发给伤残津贴”；七级至十级不享有按月伤残津贴。 -/
def allowanceEligible (c : AllowanceCase) : Bool :=
  if c.retired then
    false
  else
    match c.grade with
    | .grade1 | .grade2 | .grade3 | .grade4 => true
    | .grade5 | .grade6                     => !c.employerArrangedWork
    | .grade7to10                           => false

/-- 伤残津贴及补差支付主体（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：
符合给付资格时，一级至四级“从工伤保险基金按月支付伤残津贴”，五级、六级“由用人单位按月发给伤残津贴”。 -/
def allowancePayer (c : AllowanceCase) : Option AllowancePayer :=
  if allowanceEligible c then
    match c.grade with
    | .grade1 | .grade2 | .grade3 | .grade4 => some .workInjuryFund
    | .grade5 | .grade6                     => some .employer
    | .grade7to10                           => none
  else
    none

/-! ## 二、精确津贴核算与最低工资补差（百分之一分精确算术） -/

/-- 按比例核定的原始伤残津贴（单位：百分之一分，即 `wageFen * ratePct`），避免整数除法截断误差；不符合资格或未核定本人工资时返回 `none`。 -/
def rawAllowanceCentiFen (c : AllowanceCase) : Option Nat :=
  if allowanceEligible c then
    match c.personalWageFen, allowanceRatePct c.grade with
    | some wage, some rate => some (wage * rate)
    | _, _                 => none
  else
    none

/-- 精确交叉相乘判断是否低于当地最低工资标准（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：
“伤残津贴实际金额低于当地最低工资标准的”，即 `wageFen * ratePct < localMinWageFen * 100`。 -/
def isBelowLocalMinWage (c : AllowanceCase) : Option Bool :=
  match rawAllowanceCentiFen c, c.localMinWageFen with
  | some raw, some minWage => some (decide (raw < minWage * 100))
  | _, _                   => none

/-- 低于当地最低工资标准的法定补差额（单位：百分之一分）：
一级至四级“由工伤保险基金补足差额”，五级、六级“由用人单位补足差额”；不低于最低工资标准时补差额为 0；任一金额未核定或不符合给付资格时返回 `none`。 -/
def minWageSupplementCentiFen (c : AllowanceCase) : Option Nat :=
  match rawAllowanceCentiFen c, c.localMinWageFen with
  | some raw, some minWage =>
      if raw < minWage * 100 then some (minWage * 100 - raw) else some 0
  | _, _ => none

/-- 补差后的月度实发伤残津贴（单位：百分之一分）：取按比例核定津贴与当地最低工资标准（折算为百分之一分）二者之较大值。 -/
def payableAllowanceCentiFen (c : AllowanceCase) : Option Nat :=
  match rawAllowanceCentiFen c, c.localMinWageFen with
  | some raw, some minWage => some (max raw (minWage * 100))
  | _, _                   => none

/-! ## 三、规则定理与守恒不变量 -/

/-- 六档比例严格递减定理（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：一级至六级伤残津贴比例严格递减（90% > 85% > 80% > 75% > 70% > 60%）。 -/
theorem art35_36_rates_strictly_decreasing :
    allowanceRatePct .grade1 = some 90 ∧
    allowanceRatePct .grade2 = some 85 ∧
    allowanceRatePct .grade3 = some 80 ∧
    allowanceRatePct .grade4 = some 75 ∧
    allowanceRatePct .grade5 = some 70 ∧
    allowanceRatePct .grade6 = some 60 ∧
    (90 > 85 ∧ 85 > 80 ∧ 80 > 75 ∧ 75 > 70 ∧ 70 > 60) := by
  decide

/-- 七级至十级无按月伤残津贴定理（第三十五条、第三十六条、第三十七条）：七级至十级伤残比例为 `none`，给付资格为 `false`，支付主体与实发额均为 `none`。 -/
theorem art37_grade7to10_no_allowance (c : AllowanceCase) (h : c.grade = .grade7to10) :
    allowanceRatePct c.grade = none ∧
    allowanceEligible c = false ∧
    allowancePayer c = none ∧
    payableAllowanceCentiFen c = none := by
  cases c
  simp only at h
  subst h
  simp [allowanceRatePct, allowanceEligible, allowancePayer, rawAllowanceCentiFen, payableAllowanceCentiFen]

/-- 退休停发伤残津贴定理（第三十五条第一款第（三）项）：已办理退休手续的，停发按月伤残津贴，资格为 `false` 且实发额为 `none`。 -/
theorem art35_retired_stops_allowance (c : AllowanceCase) (h : c.retired = true) :
    allowanceEligible c = false ∧
    allowancePayer c = none ∧
    payableAllowanceCentiFen c = none := by
  simp [allowanceEligible, allowancePayer, rawAllowanceCentiFen, payableAllowanceCentiFen, h]

/-- 一至四级基金支付定理（第三十五条第一款第（二）项）：未退休的一级至四级伤残职工，无论用人单位是否安排工作，均享有伤残津贴并由工伤保险基金支付。 -/
theorem art35_grades1to4_fund_pays (c : AllowanceCase) (hRet : c.retired = false)
    (hG : c.grade = .grade1 ∨ c.grade = .grade2 ∨ c.grade = .grade3 ∨ c.grade = .grade4) :
    allowanceEligible c = true ∧ allowancePayer c = some .workInjuryFund := by
  rcases hG with h | h | h | h <;>
    simp [allowanceEligible, allowancePayer, hRet, h]

/-- 五至六级难以安排工作用人单位支付定理（第三十六条第一款第（二）项）：未退休的五级、六级伤残职工难以安排工作时，享有伤残津贴并由用人单位支付。 -/
theorem art36_grades5to6_unable_employer_pays (c : AllowanceCase) (hRet : c.retired = false)
    (hUnarranged : c.employerArrangedWork = false)
    (hG : c.grade = .grade5 ∨ c.grade = .grade6) :
    allowanceEligible c = true ∧ allowancePayer c = some .employer := by
  rcases hG with h | h <;>
    simp [allowanceEligible, allowancePayer, hRet, hUnarranged, h]

/-- 五至六级已安排适当工作不发伤残津贴定理（第三十六条第一款第（二）项）：用人单位已安排适当工作的，不触发按月伤残津贴支付。 -/
theorem art36_grades5to6_arranged_no_allowance (c : AllowanceCase)
    (hArranged : c.employerArrangedWork = true)
    (hG : c.grade = .grade5 ∨ c.grade = .grade6) :
    allowanceEligible c = false ∧
    allowancePayer c = none ∧
    payableAllowanceCentiFen c = none := by
  rcases hG with h | h <;>
    simp [allowanceEligible, allowancePayer, rawAllowanceCentiFen, payableAllowanceCentiFen, hArranged, h]

/-- 未核定本人工资不静默归零定理：`personalWageFen = none` 时原始津贴、补差额与实发额均返回 `none`。 -/
theorem art35_36_missing_wage_returns_none (c : AllowanceCase) (h : c.personalWageFen = none) :
    rawAllowanceCentiFen c = none ∧
    minWageSupplementCentiFen c = none ∧
    payableAllowanceCentiFen c = none := by
  simp [rawAllowanceCentiFen, minWageSupplementCentiFen, payableAllowanceCentiFen, h]

/-- 未提供当地最低工资标准不静默归零定理：`localMinWageFen = none` 时补差判断、补差额与实发额均返回 `none`。 -/
theorem art35_36_missing_min_wage_returns_none (c : AllowanceCase) (h : c.localMinWageFen = none) :
    isBelowLocalMinWage c = none ∧
    minWageSupplementCentiFen c = none ∧
    payableAllowanceCentiFen c = none := by
  simp [isBelowLocalMinWage, minWageSupplementCentiFen, payableAllowanceCentiFen, h]

/-- 伤残津贴与最低工资补差守恒定理（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：
在百分之一分精确口径下，原始按比例津贴与最低工资补差额之和恒等于实发伤残津贴。 -/
theorem art35_36_allowance_supplement_conserved (c : AllowanceCase) (raw sup pay : Nat)
    (hRaw : rawAllowanceCentiFen c = some raw)
    (hSup : minWageSupplementCentiFen c = some sup)
    (hPay : payableAllowanceCentiFen c = some pay) :
    raw + sup = pay := by
  unfold minWageSupplementCentiFen at hSup
  unfold payableAllowanceCentiFen at hPay
  rw [hRaw] at hSup hPay
  cases hMin : c.localMinWageFen with
  | none =>
      rw [hMin] at hSup
      simp at hSup
  | some minWage =>
      rw [hMin] at hSup hPay
      simp only at hSup hPay
      split at hSup
      · rename_i hlt
        injection hSup with hSupEq
        injection hPay with hPayEq
        omega
      · rename_i hge
        injection hSup with hSupEq
        injection hPay with hPayEq
        omega

/-- 实发伤残津贴下限保障定理（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：
实发伤残津贴（百分之一分）恒不低于当地最低工资标准（折算为百分之一分），亦不低于按比例核定的原始津贴。 -/
theorem art35_36_payable_meets_both_floors (c : AllowanceCase) (raw minWage pay : Nat)
    (hRaw : rawAllowanceCentiFen c = some raw)
    (hMin : c.localMinWageFen = some minWage)
    (hPay : payableAllowanceCentiFen c = some pay) :
    pay ≥ minWage * 100 ∧ pay ≥ raw := by
  unfold payableAllowanceCentiFen at hPay
  rw [hRaw, hMin] at hPay
  simp only [Option.some.injEq] at hPay
  omega

/-- 交叉相乘补差触发充要定理：补差额严格大于 0 当且仅当 `raw < minWage * 100`（精确无截断误差）。 -/
theorem art35_36_supplement_positive_iff (c : AllowanceCase) (raw minWage sup : Nat)
    (hRaw : rawAllowanceCentiFen c = some raw)
    (hMin : c.localMinWageFen = some minWage)
    (hSup : minWageSupplementCentiFen c = some sup) :
    sup > 0 ↔ raw < minWage * 100 := by
  unfold minWageSupplementCentiFen at hSup
  rw [hRaw, hMin] at hSup
  simp only at hSup
  split at hSup
  · rename_i hlt
    injection hSup with hEq
    omega
  · rename_i hge
    injection hSup with hEq
    omega

/-- 达到或超过当地最低工资标准时补差为零定理：`raw ≥ minWage * 100` 时补差额为 0 且实发额等于原始按比例津贴。 -/
theorem art35_36_no_supplement_when_at_least_min_wage (c : AllowanceCase) (raw minWage : Nat)
    (hRaw : rawAllowanceCentiFen c = some raw)
    (hMin : c.localMinWageFen = some minWage)
    (hGe : raw ≥ minWage * 100) :
    minWageSupplementCentiFen c = some 0 ∧ payableAllowanceCentiFen c = some raw := by
  unfold minWageSupplementCentiFen payableAllowanceCentiFen
  rw [hRaw, hMin]
  simp only
  have hNotLt : ¬ (raw < minWage * 100) := by omega
  simp [hNotLt, Nat.max_eq_left hGe]

/-- 低于当地最低工资标准时全额补足定理：`raw < minWage * 100` 时实发额恰等于当地最低工资标准（百分之一分）。 -/
theorem art35_36_topped_up_to_min_wage_when_below (c : AllowanceCase) (raw minWage : Nat)
    (hRaw : rawAllowanceCentiFen c = some raw)
    (hMin : c.localMinWageFen = some minWage)
    (hLt : raw < minWage * 100) :
    minWageSupplementCentiFen c = some (minWage * 100 - raw) ∧
    payableAllowanceCentiFen c = some (minWage * 100) := by
  unfold minWageSupplementCentiFen payableAllowanceCentiFen
  rw [hRaw, hMin]
  simp only [hLt, ↓reduceIte, Option.some.injEq, true_and]
  omega

/-- 本人工资单调性定理：相同伤残等级与给付条件下，本人工资不降低则实发伤残津贴不降低。 -/
theorem art35_36_payable_monotone_in_wage (c1 c2 : AllowanceCase) (w1 w2 minWage p1 p2 : Nat)
    (hSameGrade : c1.grade = c2.grade)
    (hSameArr : c1.employerArrangedWork = c2.employerArrangedWork)
    (hSameRet : c1.retired = c2.retired)
    (hMin1 : c1.localMinWageFen = some minWage)
    (hMin2 : c2.localMinWageFen = some minWage)
    (hW1 : c1.personalWageFen = some w1)
    (hW2 : c2.personalWageFen = some w2)
    (hLe : w1 ≤ w2)
    (hP1 : payableAllowanceCentiFen c1 = some p1)
    (hP2 : payableAllowanceCentiFen c2 = some p2) :
    p1 ≤ p2 := by
  have hElig : allowanceEligible c1 = allowanceEligible c2 := by
    simp [allowanceEligible, hSameGrade, hSameArr, hSameRet]
  unfold payableAllowanceCentiFen rawAllowanceCentiFen at hP1 hP2
  rw [hMin1, hW1] at hP1
  rw [hMin2, hW2, ← hSameGrade, ← hElig] at hP2
  cases hE : allowanceEligible c1 with
  | false =>
      rw [hE] at hP1
      simp at hP1
  | true =>
      rw [hE] at hP1 hP2
      cases hR : allowanceRatePct c1.grade with
      | none =>
          rw [hR] at hP1
          simp at hP1
      | some rate =>
          rw [hR] at hP1 hP2
          simp only [↓reduceIte, Option.some.injEq] at hP1 hP2
          have hMul : w1 * rate ≤ w2 * rate := Nat.mul_le_mul_right rate hLe
          omega

/-! ## 四、反空洞具体算例（`decide` 核验） -/

/-- 六档伤残津贴与支付主体具体算例（第三十五条第一款第（二）项、第三十六条第一款第（二）项）：
以本人工资 10,000.00 元（1,000,000 分）、当地最低工资 2,500.00 元（250,000 分）为例，
一级至四级由基金分别支付 9,000/8,500/8,000/7,500 元；五级、六级难以安排工作由用人单位支付 7,000/6,000 元；
五级已安排适当工作或七级至十级均不支付伤残津贴。 -/
theorem art35_36_rates_and_payer_concrete :
    let mk (g : DisabilityGrade) (arr : Bool) : AllowanceCase :=
      { grade := g, personalWageFen := some 1000000, localMinWageFen := some 250000,
        employerArrangedWork := arr, retired := false }
    allowancePayer (mk .grade1 false) = some .workInjuryFund ∧
    payableAllowanceCentiFen (mk .grade1 false) = some 90000000 ∧
    payableAllowanceCentiFen (mk .grade2 false) = some 85000000 ∧
    payableAllowanceCentiFen (mk .grade3 false) = some 80000000 ∧
    payableAllowanceCentiFen (mk .grade4 false) = some 75000000 ∧
    allowancePayer (mk .grade5 false) = some .employer ∧
    payableAllowanceCentiFen (mk .grade5 false) = some 70000000 ∧
    allowancePayer (mk .grade6 false) = some .employer ∧
    payableAllowanceCentiFen (mk .grade6 false) = some 60000000 ∧
    payableAllowanceCentiFen (mk .grade5 true) = none ∧
    payableAllowanceCentiFen (mk .grade7to10 false) = none := by
  decide

/-- 最低工资精确补差与无截断误差具体算例（第三十六条第一款第（二）项）：
当地最低工资标准 2,400.00 元（240,000 分 = 24,000,000 百分之一分），六级伤残（60%）难以安排工作：
本人工资 3,999.99 元（399,999 分）时，原始津贴 23,999,940 百分之一分，低于最低工资 60 百分之一分，精确补差 60 百分之一分；
本人工资 4,000.00 元（400,000 分）时，原始津贴恰为 24,000,000 百分之一分，补差为 0；
本人工资 3,000.00 元（300,000 分）时，原始津贴 1,800.00 元，补差 600.00 元（6,000,000 百分之一分）；
本人工资或最低工资为 `none` 时均返回 `none`。 -/
theorem art35_36_min_wage_supplement_concrete :
    let mk (w m : Option Nat) : AllowanceCase :=
      { grade := .grade6, personalWageFen := w, localMinWageFen := m,
        employerArrangedWork := false, retired := false }
    isBelowLocalMinWage (mk (some 399999) (some 240000)) = some true ∧
    minWageSupplementCentiFen (mk (some 399999) (some 240000)) = some 60 ∧
    payableAllowanceCentiFen (mk (some 399999) (some 240000)) = some 24000000 ∧
    isBelowLocalMinWage (mk (some 400000) (some 240000)) = some false ∧
    minWageSupplementCentiFen (mk (some 400000) (some 240000)) = some 0 ∧
    payableAllowanceCentiFen (mk (some 400000) (some 240000)) = some 24000000 ∧
    minWageSupplementCentiFen (mk (some 300000) (some 240000)) = some 6000000 ∧
    payableAllowanceCentiFen (mk none (some 240000)) = none ∧
    payableAllowanceCentiFen (mk (some 300000) none) = none := by
  decide

/-- Main.lean 演示输出入口：《工伤保险条例》第 35、36 条伤残津贴比例与最低工资补差具体算例演示。 -/
def demoOutput : IO Unit := do
  let g1 : AllowanceCase :=
    { grade := .grade1, personalWageFen := some 1000000, localMinWageFen := some 250000,
      employerArrangedWork := false, retired := false }
  let g6Low : AllowanceCase :=
    { grade := .grade6, personalWageFen := some 399999, localMinWageFen := some 240000,
      employerArrangedWork := false, retired := false }
  let g6Exact : AllowanceCase := { g6Low with personalWageFen := some 400000 }
  IO.println ""
  IO.println "《工伤保险条例》第35、36条伤残津贴比例与最低工资补差"
  IO.println s!"    - 一级伤残(工资10,000元): 主体={repr (allowancePayer g1)} / 实发(1/100分)={repr (payableAllowanceCentiFen g1)}"
  IO.println s!"    - 六级伤残(最低工资2,400元): 工资3,999.99元补差={repr (minWageSupplementCentiFen g6Low)} / 4,000.00元补差={repr (minWageSupplementCentiFen g6Exact)}"

end CnLaw.Semantics.WorkInjuryDisabilityAllowanceRates
