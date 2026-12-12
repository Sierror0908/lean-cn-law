/-!
# CnLaw.Semantics.IncomeTax — 《个人所得税法》及年终奖单独计税语义模型与漏洞证明

本模块依据《中华人民共和国个人所得税法》（2018第七次修正）、《个人所得税法实施条例》（2018）、
《个人所得税专项附加扣除暂行办法》（2023年提高标准后）以及《财政部 税务总局关于延续实施全年一次性奖金个人所得税政策的公告》（2023年第30号，延续至2027年12月31日）建模。
统一以 **分** 为货币计量单位（`1 元 = 100 分`）。

核心成果：
1. **综合所得模型与等价性证明**：证明 7 级超额累进“速算扣除法”与“逐级分段累加法”对所有非负金额严格相等，
   且税后净收入对任意增收（≥ 1 元）严格单调递增——综合所得制度本身**零断崖**；
2. **年终奖单独计税六大“多发反少拿”断崖定理**（`bonus_all_six_cliffs`）：
   由于用“年终奖 ÷ 12”确定税率却只扣除 **1 个月** 速算扣除数，
   在 3.6万、14.4万、30万、42万、66万、96万元 6 个临界点全线发生税后净得倒挂；
3. **补丁证明**：将速算扣除数修正为“12 倍月速算扣除数”（即等效超额累进）后，
   对任意金额彻底消除所有 6 处断崖（`bonus_patched_monotone`）；
4. **低薪“负税基陷阱”定理**（`separate_tax_negative_base_trap`）：
   当平时综合收入低于 6 万元及专项扣除之和时，年终奖“单独计税”将浪费未用足扣除额，导致总税负严格高于合并计税。
-/

namespace CnLaw.Semantics.IncomeTax

/-- 综合所得四大类收入（单位：分，对应《个人所得税法》第二条第一款第（一）至（四）项）。 -/
structure ComprehensiveGross where
  salaryFen : Nat       -- 工资、薪金所得（100%）
  laborServiceFen : Nat -- 劳务报酬所得（80%）
  royaltyFen : Nat      -- 稿酬所得（80% × 70% = 56%）
  franchiseFen : Nat    -- 特许权使用费所得（80%）
  deriving DecidableEq, Repr

/-- 《个人所得税法》第六条第二款规定之综合所得“收入额”折算（单位：分）。 -/
def comprehensiveIncomeAmountFen (g : ComprehensiveGross) : Nat :=
  let laborAmt := (g.laborServiceFen * 80) / 100
  let royaltyAmt := (((g.royaltyFen * 80) / 100) * 70) / 100
  let franchiseAmt := (g.franchiseFen * 80) / 100
  g.salaryFen + laborAmt + royaltyAmt + franchiseAmt

/-- 城市租金扣除档位（直辖市/省会等1500、百万以上1100、其余800）。 -/
inductive RentTier where
  | none
  | tier1500
  | tier1100
  | tier800
  deriving DecidableEq, Repr

def rentDeductionMonthlyFen : RentTier → Nat
  | .none => 0
  | .tier1500 => 150_000
  | .tier1100 => 110_000
  | .tier800 => 80_000

/-- 单个子女在本纳税年度内某一扣除项目的申报参数。
符合条件的月数由调用方依国家税务总局公告2022年第7号第三条核定；
按2023年第14号公告第一条，父母一方全额或双方各半扣除。
未申报的子女不列入清单；同一子女的同一项目不得重复列入。 -/
structure ChildDeduction where
  eligibleMonths : Nat
  halfShare : Bool
  deriving DecidableEq, Repr

def ChildDeduction.annualFen (c : ChildDeduction) : Nat :=
  min c.eligibleMonths 12 * (if c.halfShare then 100_000 else 200_000)

/-- 2023年第14号公告第二条：独生子女定额3000元，非独生子女个人上限1500元。
身份、赡养资格与共同赡养人的合计分摊由调用方核定。 -/
def elderlyMonthlyCapFen (onlyChild : Bool) : Nat :=
  if onlyChild then 300_000 else 150_000

/--
现行七项个人所得税专项附加扣除年度申报参数（2023年及以后标准）。
本模型核验个人申报的算术边界，不负责核定实际资格、家庭跨人分摊或跨年累计期限。
-/
structure SpecialAdditionalDeductions where
  infantCare : List ChildDeduction -- 3岁以下婴幼儿照护，逐孩、逐年核定月数
  childEdu : List ChildDeduction   -- 子女教育，逐孩、逐年核定月数
  degreeEduMonths : Nat        -- 学历（学位）继续教育月数（≤12，400元/月）
  hasVocationalCert : Bool     -- 当年取得职业资格证书（定额3600元）
  majorMedicalExcessFen : Nat  -- 大病医疗自付超15000元部分（年上限80000元）
  housingLoanMonths : Nat      -- 首套房贷利息月数（≤12，1000元/月）
  rentTier : RentTier          -- 住房租金档位
  rentMonths : Nat             -- 住房租金月数（≤12）
  elderlyOnlyChild : Bool      -- 经核定适用独生子女扣除口径
  elderlyMonthlyFen : Nat      -- 独生3000元；非独生分摊≤1500元
  elderlyMonths : Nat          -- 赡养老人适用月数（≤12）
  deriving DecidableEq, Repr

/-- 申报参数的局部合法性校验（非完整资格审查）。 -/
def SpecialAdditionalDeductions.valid (d : SpecialAdditionalDeductions) : Bool :=
  d.infantCare.all (fun c => c.eligibleMonths ≤ 12) &&
  d.childEdu.all (fun c => c.eligibleMonths ≤ 12) &&
  d.degreeEduMonths ≤ 12 &&
  d.housingLoanMonths ≤ 12 &&
  d.rentMonths ≤ 12 &&
  d.elderlyMonths ≤ 12 &&
  d.elderlyMonthlyFen ≤ elderlyMonthlyCapFen d.elderlyOnlyChild &&
  (!d.elderlyOnlyChild || d.elderlyMonths == 0 || d.elderlyMonthlyFen == 300_000) &&
  !(d.housingLoanMonths > 0 && d.rentMonths > 0 && d.rentTier != .none)

/-- 计算年度专项附加扣除总额（分）；调用方须先确认 valid，并核定实际资格及分摊。
对超范围月数和赡养老人金额保留防御性上限，不表示非法申报可获准。 -/
def specialAdditionalTotalFen (d : SpecialAdditionalDeductions) : Nat :=
  let infant := (d.infantCare.map ChildDeduction.annualFen).sum
  let child := (d.childEdu.map ChildDeduction.annualFen).sum
  let degree := min d.degreeEduMonths 12 * 40_000
  let cert := if d.hasVocationalCert then 360_000 else 0
  let medical := min d.majorMedicalExcessFen 8_000_000
  let loan := min d.housingLoanMonths 12 * 100_000
  let rent := min d.rentMonths 12 * rentDeductionMonthlyFen d.rentTier
  let elderly := min d.elderlyMonths 12 * min d.elderlyMonthlyFen (elderlyMonthlyCapFen d.elderlyOnlyChild)
  infant + child + degree + cert + medical + loan + rent + elderly

/-- 对任意合法月数，全额及半额均按实际月数计算。 -/
theorem child_deduction_exact (m : Nat) (h : m ≤ 12) :
    ChildDeduction.annualFen ⟨m, false⟩ = m * 200_000 ∧
    ChildDeduction.annualFen ⟨m, true⟩ = m * 100_000 := by
  simp [ChildDeduction.annualFen, Nat.min_eq_left h]

/-- 任意输入均不超过单孩年度全额上限。 -/
theorem child_deduction_annual_bound (c : ChildDeduction) :
    c.annualFen ≤ 2_400_000 := by
  have h := Nat.min_le_right c.eligibleMonths 12
  cases c with
  | mk m share =>
    cases share <;> simp [ChildDeduction.annualFen] at * <;> omega

/-- 非独生子女的合法申报不得超过每月1500元。 -/
theorem shared_elderly_valid_cap (d : SpecialAdditionalDeductions)
    (h : d.valid = true) (hs : d.elderlyOnlyChild = false) :
    d.elderlyMonthlyFen ≤ 150_000 := by
  simp [SpecialAdditionalDeductions.valid, elderlyMonthlyCapFen, hs] at h
  omega

/-- 独生子女有适用月数时，合法申报须按每月3000元定额。 -/
theorem only_child_elderly_valid_fixed (d : SpecialAdditionalDeductions)
    (h : d.valid = true) (hs : d.elderlyOnlyChild = true) (hm : 0 < d.elderlyMonths) :
    d.elderlyMonthlyFen = 300_000 := by
  simp [SpecialAdditionalDeductions.valid, elderlyMonthlyCapFen, hs] at h
  omega

private def deductionRegressionBase : SpecialAdditionalDeductions :=
  ⟨[], [], 0, false, 0, 0, .none, 0, false, 0, 0⟩

/-- 12月出生且由一方全额扣除；另一个孩子教育仅符合6个月且双方各半。 -/
theorem child_deduction_partial_year_example :
    let d := { deductionRegressionBase with infantCare := [⟨1, false⟩], childEdu := [⟨6, true⟩] }
    d.valid = true ∧ specialAdditionalTotalFen d = 800_000 := by
  decide

/-- 非独生子女越过1500元上限一分即被拒绝。 -/
theorem shared_elderly_boundary_example :
    let d := { deductionRegressionBase with elderlyMonths := 12, elderlyMonthlyFen := 150_000 }
    d.valid = true ∧ specialAdditionalTotalFen d = 1_800_000 ∧
    ({ d with elderlyMonthlyFen := 150_001 }).valid = false := by
  decide

/-- 《个人所得税法》第六条第一款第（一）项：全年应纳税所得额（单位：分，最低为 0）。 -/
def comprehensiveTaxableIncomeFen
    (gross : ComprehensiveGross)
    (socialInsuranceFen : Nat)
    (d : SpecialAdditionalDeductions)
    (otherDeductionsFen : Nat) : Nat :=
  let totalIncome := comprehensiveIncomeAmountFen gross
  let totalDeduction :=
    6_000_000 + socialInsuranceFen + specialAdditionalTotalFen d + otherDeductionsFen
  totalIncome - totalDeduction

/--
个人所得税税率表一（综合所得适用）：速算扣除公式（输入应纳税所得额 `x` 分，输出应纳税额分）。
7 级超额累进税率（3%, 10%, 20%, 25%, 30%, 35%, 45%）。
-/
def comprehensiveTaxQuickFen (x : Nat) : Nat :=
  if x ≤ 3_600_000 then (x * 3) / 100
  else if x ≤ 14_400_000 then (x * 10) / 100 - 252_000
  else if x ≤ 30_000_000 then (x * 20) / 100 - 1_692_000
  else if x ≤ 42_000_000 then (x * 25) / 100 - 3_192_000
  else if x ≤ 66_000_000 then (x * 30) / 100 - 5_292_000
  else if x ≤ 96_000_000 then (x * 35) / 100 - 8_592_000
  else (x * 45) / 100 - 18_192_000

/-- 逐级分段累加公式（按超额累进法律定义直接对各税率区间分段累加）。 -/
def comprehensiveTaxBracketSumFen (x : Nat) : Nat :=
  let s1 := min x 3_600_000
  let s2 := min (x - 3_600_000) 10_800_000
  let s3 := min (x - 14_400_000) 15_600_000
  let s4 := min (x - 30_000_000) 12_000_000
  let s5 := min (x - 42_000_000) 24_000_000
  let s6 := min (x - 66_000_000) 30_000_000
  let s7 := x - 96_000_000
  (s1 * 3) / 100 + (s2 * 10) / 100 + (s3 * 20) / 100 +
  (s4 * 25) / 100 + (s5 * 30) / 100 + (s6 * 35) / 100 + (s7 * 45) / 100

private theorem div100_mul_le_diff (a b r : Nat) (hab : a ≤ b) (hr : r ≤ 100) :
    (b * r) / 100 ≤ (a * r) / 100 + (b - a) := by
  have hba : a + (b - a) = b := Nat.add_sub_of_le hab
  have h1 : b * r = a * r + (b - a) * r := by
    have hmul : (a + (b - a)) * r = a * r + (b - a) * r := Nat.add_mul a (b - a) r
    rwa [hba] at hmul
  rw [h1]
  have h2 : a * r + (b - a) * r ≤ ((a * r) / 100) * 100 + 99 + (b - a) * 100 := by
    have hrem : a * r ≤ ((a * r) / 100) * 100 + 99 := by omega
    have hmul : (b - a) * r ≤ (b - a) * 100 := Nat.mul_le_mul_left _ hr
    omega
  omega

private theorem div100_mul_strict_45 (a b r : Nat) (hab : a ≤ b) (hr : r ≤ 45) :
    (b * r) / 100 ≤ (a * r) / 100 + ((b - a) * 45) / 100 + 1 := by
  have hba : a + (b - a) = b := Nat.add_sub_of_le hab
  have h1 : b * r = a * r + (b - a) * r := by
    have hmul : (a + (b - a)) * r = a * r + (b - a) * r := Nat.add_mul a (b - a) r
    rwa [hba] at hmul
  rw [h1]
  have hmul : (b - a) * r ≤ (b - a) * 45 := Nat.mul_le_mul_left _ hr
  omega

private theorem min_sub_chain (x a d : Nat) :
    min (x - a) d + (x - (a + d)) = x - a := by
  omega

private theorem min_sub_sum_eq (x : Nat) :
    min x 3_600_000 +
    min (x - 3_600_000) 10_800_000 +
    min (x - 14_400_000) 15_600_000 +
    min (x - 30_000_000) 12_000_000 +
    min (x - 42_000_000) 24_000_000 +
    min (x - 66_000_000) 30_000_000 +
    (x - 96_000_000) = x := by
  have h6 : min (x - 66_000_000) 30_000_000 + (x - 96_000_000) = x - 66_000_000 :=
    min_sub_chain x 66_000_000 30_000_000
  have h5 : min (x - 42_000_000) 24_000_000 + (x - 66_000_000) = x - 42_000_000 :=
    min_sub_chain x 42_000_000 24_000_000
  have h4 : min (x - 30_000_000) 12_000_000 + (x - 42_000_000) = x - 30_000_000 :=
    min_sub_chain x 30_000_000 12_000_000
  have h3 : min (x - 14_400_000) 15_600_000 + (x - 30_000_000) = x - 14_400_000 :=
    min_sub_chain x 14_400_000 15_600_000
  have h2 : min (x - 3_600_000) 10_800_000 + (x - 14_400_000) = x - 3_600_000 :=
    min_sub_chain x 3_600_000 10_800_000
  have h1 : min x 3_600_000 + (x - 3_600_000) = x := by
    simpa using min_sub_chain x 0 3_600_000
  omega

private theorem div100_45_add_le (u v : Nat) :
    (u * 45) / 100 + (v * 45) / 100 ≤ ((u + v) * 45) / 100 := by
  omega

private theorem mono7_aux
    {x₁ x₂ u₁ u₂ u₃ u₄ u₅ u₆ u₇ v₁ v₂ v₃ v₄ v₅ v₆ v₇ d₁ d₂ d₃ d₄ d₅ d₆ d₇ : Nat}
    (hx : d₁ + d₂ + d₃ + d₄ + d₅ + d₆ + d₇ = x₂ - x₁)
    (hle : x₁ ≤ x₂)
    (h₁ : v₁ ≤ u₁ + d₁) (h₂ : v₂ ≤ u₂ + d₂) (h₃ : v₃ ≤ u₃ + d₃) (h₄ : v₄ ≤ u₄ + d₄)
    (h₅ : v₅ ≤ u₅ + d₅) (h₆ : v₆ ≤ u₆ + d₆) (h₇ : v₇ ≤ u₇ + d₇) :
    x₁ - (u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇) ≤ x₂ - (v₁ + v₂ + v₃ + v₄ + v₅ + v₆ + v₇) := by
  omega

private theorem strict7_aux
    {x₁ x₂ u₁ u₂ u₃ u₄ u₅ u₆ u₇ v₁ v₂ v₃ v₄ v₅ v₆ v₇ q₁ q₂ q₃ q₄ q₅ q₆ q₇ Q : Nat}
    (hu : u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇ ≤ x₁)
    (hv : v₁ + v₂ + v₃ + v₄ + v₅ + v₆ + v₇ ≤ x₂)
    (hQ : q₁ + q₂ + q₃ + q₄ + q₅ + q₆ + q₇ ≤ Q)
    (hgap : Q + 7 < x₂ - x₁)
    (h₁ : v₁ ≤ u₁ + q₁ + 1) (h₂ : v₂ ≤ u₂ + q₂ + 1) (h₃ : v₃ ≤ u₃ + q₃ + 1)
    (h₄ : v₄ ≤ u₄ + q₄ + 1) (h₅ : v₅ ≤ u₅ + q₅ + 1) (h₆ : v₆ ≤ u₆ + q₆ + 1)
    (h₇ : v₇ ≤ u₇ + q₇ + 1) :
    x₁ - (u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇) < x₂ - (v₁ + v₂ + v₃ + v₄ + v₅ + v₆ + v₇) := by
  omega

private theorem net_monotone_slices
    (x₁ x₂ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Nat)
    (hx₁ : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ = x₁)
    (hx₂ : b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ = x₂)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄)
    (h₅ : a₅ ≤ b₅) (h₆ : a₆ ≤ b₆) (h₇ : a₇ ≤ b₇) :
    x₁ - ((a₁ * 3) / 100 + (a₂ * 10) / 100 + (a₃ * 20) / 100 +
          (a₄ * 25) / 100 + (a₅ * 30) / 100 + (a₆ * 35) / 100 + (a₇ * 45) / 100) ≤
    x₂ - ((b₁ * 3) / 100 + (b₂ * 10) / 100 + (b₃ * 20) / 100 +
          (b₄ * 25) / 100 + (b₅ * 30) / 100 + (b₆ * 35) / 100 + (b₇ * 45) / 100) := by
  exact mono7_aux (by omega) (by omega)
    (div100_mul_le_diff a₁ b₁ 3 h₁ (by omega))
    (div100_mul_le_diff a₂ b₂ 10 h₂ (by omega))
    (div100_mul_le_diff a₃ b₃ 20 h₃ (by omega))
    (div100_mul_le_diff a₄ b₄ 25 h₄ (by omega))
    (div100_mul_le_diff a₅ b₅ 30 h₅ (by omega))
    (div100_mul_le_diff a₆ b₆ 35 h₆ (by omega))
    (div100_mul_le_diff a₇ b₇ 45 h₇ (by omega))

private theorem sum7_45_le (d₁ d₂ d₃ d₄ d₅ d₆ d₇ : Nat) :
    (d₁ * 45) / 100 + (d₂ * 45) / 100 + (d₃ * 45) / 100 + (d₄ * 45) / 100 +
    (d₅ * 45) / 100 + (d₆ * 45) / 100 + (d₇ * 45) / 100 ≤
    ((d₁ + d₂ + d₃ + d₄ + d₅ + d₆ + d₇) * 45) / 100 := by
  have c₁₂ := div100_45_add_le d₁ d₂
  have c₁₃ := div100_45_add_le (d₁ + d₂) d₃
  have c₁₄ := div100_45_add_le (d₁ + d₂ + d₃) d₄
  have c₁₅ := div100_45_add_le (d₁ + d₂ + d₃ + d₄) d₅
  have c₁₆ := div100_45_add_le (d₁ + d₂ + d₃ + d₄ + d₅) d₆
  have c₁₇ := div100_45_add_le (d₁ + d₂ + d₃ + d₄ + d₅ + d₆) d₇
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right c₁₂ _) _) _) _) _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right c₁₃ _) _) _) _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right c₁₄ _) _) _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right c₁₅ _) _)
          (Nat.le_trans (Nat.add_le_add_right c₁₆ _) c₁₇))))

private theorem le_zero_mul_div100 (a r : Nat) (hr : r ≤ 100) : (a * r) / 100 ≤ a := by
  have h := div100_mul_le_diff 0 a r (Nat.zero_le a) hr
  simpa using h

private theorem add7_le_sum {u₁ u₂ u₃ u₄ u₅ u₆ u₇ a₁ a₂ a₃ a₄ a₅ a₆ a₇ S : Nat}
    (h1 : u₁ ≤ a₁) (h2 : u₂ ≤ a₂) (h3 : u₃ ≤ a₃) (h4 : u₄ ≤ a₄)
    (h5 : u₅ ≤ a₅) (h6 : u₆ ≤ a₆) (h7 : u₇ ≤ a₇)
    (hS : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ = S) :
    u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇ ≤ S := by
  omega

private theorem net_strict_yuan_slices
    (x₁ x₂ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Nat)
    (h100 : x₁ + 100 ≤ x₂)
    (hx₁ : a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ = x₁)
    (hx₂ : b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ = x₂)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄)
    (h₅ : a₅ ≤ b₅) (h₆ : a₆ ≤ b₆) (h₇ : a₇ ≤ b₇) :
    x₁ - ((a₁ * 3) / 100 + (a₂ * 10) / 100 + (a₃ * 20) / 100 +
          (a₄ * 25) / 100 + (a₅ * 30) / 100 + (a₆ * 35) / 100 + (a₇ * 45) / 100) <
    x₂ - ((b₁ * 3) / 100 + (b₂ * 10) / 100 + (b₃ * 20) / 100 +
          (b₄ * 25) / 100 + (b₅ * 30) / 100 + (b₆ * 35) / 100 + (b₇ * 45) / 100) := by
  have hd_eq : (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) + (b₄ - a₄) +
               (b₅ - a₅) + (b₆ - a₆) + (b₇ - a₇) = x₂ - x₁ := by
    omega
  have hQ : ((b₁ - a₁) * 45) / 100 + ((b₂ - a₂) * 45) / 100 + ((b₃ - a₃) * 45) / 100 +
            ((b₄ - a₄) * 45) / 100 + ((b₅ - a₅) * 45) / 100 + ((b₆ - a₆) * 45) / 100 +
            ((b₇ - a₇) * 45) / 100 ≤ ((x₂ - x₁) * 45) / 100 := by
    rw [← hd_eq]
    exact sum7_45_le (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) (b₄ - a₄) (b₅ - a₅) (b₆ - a₆) (b₇ - a₇)
  have hgap : ((x₂ - x₁) * 45) / 100 + 7 < x₂ - x₁ := by omega
  have hu := add7_le_sum
    (le_zero_mul_div100 a₁ 3 (by decide))
    (le_zero_mul_div100 a₂ 10 (by decide))
    (le_zero_mul_div100 a₃ 20 (by decide))
    (le_zero_mul_div100 a₄ 25 (by decide))
    (le_zero_mul_div100 a₅ 30 (by decide))
    (le_zero_mul_div100 a₆ 35 (by decide))
    (le_zero_mul_div100 a₇ 45 (by decide))
    hx₁
  have hv := add7_le_sum
    (le_zero_mul_div100 b₁ 3 (by decide))
    (le_zero_mul_div100 b₂ 10 (by decide))
    (le_zero_mul_div100 b₃ 20 (by decide))
    (le_zero_mul_div100 b₄ 25 (by decide))
    (le_zero_mul_div100 b₅ 30 (by decide))
    (le_zero_mul_div100 b₆ 35 (by decide))
    (le_zero_mul_div100 b₇ 45 (by decide))
    hx₂
  exact strict7_aux hu hv hQ hgap
    (div100_mul_strict_45 a₁ b₁ 3 h₁ (by omega))
    (div100_mul_strict_45 a₂ b₂ 10 h₂ (by omega))
    (div100_mul_strict_45 a₃ b₃ 20 h₃ (by omega))
    (div100_mul_strict_45 a₄ b₄ 25 h₄ (by omega))
    (div100_mul_strict_45 a₅ b₅ 30 h₅ (by omega))
    (div100_mul_strict_45 a₆ b₆ 35 h₆ (by omega))
    (div100_mul_strict_45 a₇ b₇ 45 h₇ (by omega))

private theorem div100_split {x a r : Nat} (ha : a ≤ x) (hmod : (a * r) % 100 = 0) :
    (x * r) / 100 = (a * r) / 100 + ((x - a) * r) / 100 := by
  have hba : a + (x - a) = x := Nat.add_sub_of_le ha
  have h1 : x * r = a * r + (x - a) * r := by
    have hmul : (a + (x - a)) * r = a * r + (x - a) * r := Nat.add_mul a (x - a) r
    rwa [hba] at hmul
  rw [h1]
  omega

private theorem add_sub_eq_add {A t Q B : Nat} (hge : Q ≤ A) (heq : A - Q = B) :
    (A + t) - Q = B + t := by
  omega

private theorem sum7_congr_1 {a1 a2 a3 a4 a5 a6 a7 b1 : Nat}
    (h1 : a1 = b1) (h2 : a2 = 0) (h3 : a3 = 0) (h4 : a4 = 0)
    (h5 : a5 = 0) (h6 : a6 = 0) (h7 : a7 = 0) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = b1 := by omega

private theorem sum7_congr_2 {a1 a2 a3 a4 a5 a6 a7 b1 b2 : Nat}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = 0) (h4 : a4 = 0)
    (h5 : a5 = 0) (h6 : a6 = 0) (h7 : a7 = 0) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = b1 + b2 := by omega

private theorem sum7_congr_3 {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 : Nat}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = 0)
    (h5 : a5 = 0) (h6 : a6 = 0) (h7 : a7 = 0) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = b1 + b2 + b3 := by omega

private theorem sum7_congr_4 {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 : Nat}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = 0) (h6 : a6 = 0) (h7 : a7 = 0) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = b1 + b2 + b3 + b4 := by omega

private theorem sum7_congr_5 {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 : Nat}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = 0) (h7 : a7 = 0) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = b1 + b2 + b3 + b4 + b5 := by omega

private theorem sum7_congr_6 {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 : Nat}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = 0) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = b1 + b2 + b3 + b4 + b5 + b6 := by omega

private theorem sum7_congr_7 {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem term_eq {a b r : Nat} (h : a = b) : (a * r) / 100 = (b * r) / 100 := by rw [h]
private theorem term_zero {a d r : Nat} (h : a = 0) : ((min a d) * r) / 100 = 0 := by rw [h]; simp
private theorem tail_zero {a r : Nat} (h : a = 0) : (a * r) / 100 = 0 := by rw [h]; simp

private theorem bsum_b1 {x : Nat} (h1 : x ≤ 3_600_000) :
    comprehensiveTaxBracketSumFen x = (x * 3) / 100 :=
  sum7_congr_1
    (term_eq (Nat.min_eq_left h1))
    (term_zero (by omega))
    (term_zero (by omega))
    (term_zero (by omega))
    (term_zero (by omega))
    (term_zero (by omega))
    (tail_zero (by omega))

private theorem bsum_b2 {x : Nat} (h1 : ¬ x ≤ 3_600_000) (h2 : x ≤ 14_400_000) :
    comprehensiveTaxBracketSumFen x =
    (3_600_000 * 3) / 100 + ((x - 3_600_000) * 10) / 100 :=
  sum7_congr_2
    (term_eq (Nat.min_eq_right (Nat.le_of_not_ge h1)))
    (term_eq (Nat.min_eq_left (by omega)))
    (term_zero (by omega))
    (term_zero (by omega))
    (term_zero (by omega))
    (term_zero (by omega))
    (tail_zero (by omega))

private theorem qform_b2 {x : Nat} (h1 : ¬ x ≤ 3_600_000) :
    (x * 10) / 100 - 252_000 =
    (3_600_000 * 3) / 100 + ((x - 3_600_000) * 10) / 100 := by
  rw [div100_split (Nat.le_of_not_ge h1) (by decide)]
  exact add_sub_eq_add (by decide) (by decide)

private theorem bsum_b3 {x : Nat} (h2 : ¬ x ≤ 14_400_000) (h3 : x ≤ 30_000_000) :
    comprehensiveTaxBracketSumFen x =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + ((x - 14_400_000) * 20) / 100 :=
  sum7_congr_3
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_left (by omega)))
    (term_zero (by omega))
    (term_zero (by omega))
    (term_zero (by omega))
    (tail_zero (by omega))

private theorem qform_b3 {x : Nat} (h2 : ¬ x ≤ 14_400_000) :
    (x * 20) / 100 - 1_692_000 =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + ((x - 14_400_000) * 20) / 100 := by
  rw [div100_split (Nat.le_of_not_ge h2) (by decide)]
  exact add_sub_eq_add (by decide) (by decide)

private theorem bsum_b4 {x : Nat} (h3 : ¬ x ≤ 30_000_000) (h4 : x ≤ 42_000_000) :
    comprehensiveTaxBracketSumFen x =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    ((x - 30_000_000) * 25) / 100 :=
  sum7_congr_4
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_left (by omega)))
    (term_zero (by omega))
    (term_zero (by omega))
    (tail_zero (by omega))

private theorem qform_b4 {x : Nat} (h3 : ¬ x ≤ 30_000_000) :
    (x * 25) / 100 - 3_192_000 =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    ((x - 30_000_000) * 25) / 100 := by
  rw [div100_split (Nat.le_of_not_ge h3) (by decide)]
  exact add_sub_eq_add (by decide) (by decide)

private theorem bsum_b5 {x : Nat} (h4 : ¬ x ≤ 42_000_000) (h5 : x ≤ 66_000_000) :
    comprehensiveTaxBracketSumFen x =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    (12_000_000 * 25) / 100 + ((x - 42_000_000) * 30) / 100 :=
  sum7_congr_5
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_left (by omega)))
    (term_zero (by omega))
    (tail_zero (by omega))

private theorem qform_b5 {x : Nat} (h4 : ¬ x ≤ 42_000_000) :
    (x * 30) / 100 - 5_292_000 =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    (12_000_000 * 25) / 100 + ((x - 42_000_000) * 30) / 100 := by
  rw [div100_split (Nat.le_of_not_ge h4) (by decide)]
  exact add_sub_eq_add (by decide) (by decide)

private theorem bsum_b6 {x : Nat} (h5 : ¬ x ≤ 66_000_000) (h6 : x ≤ 96_000_000) :
    comprehensiveTaxBracketSumFen x =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    (12_000_000 * 25) / 100 + (24_000_000 * 30) / 100 + ((x - 66_000_000) * 35) / 100 :=
  sum7_congr_6
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_left (by omega)))
    (tail_zero (by omega))

private theorem qform_b6 {x : Nat} (h5 : ¬ x ≤ 66_000_000) :
    (x * 35) / 100 - 8_592_000 =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    (12_000_000 * 25) / 100 + (24_000_000 * 30) / 100 + ((x - 66_000_000) * 35) / 100 := by
  rw [div100_split (Nat.le_of_not_ge h5) (by decide)]
  exact add_sub_eq_add (by decide) (by decide)

private theorem bsum_b7 {x : Nat} (h6 : ¬ x ≤ 96_000_000) :
    comprehensiveTaxBracketSumFen x =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    (12_000_000 * 25) / 100 + (24_000_000 * 30) / 100 + (30_000_000 * 35) / 100 +
    ((x - 96_000_000) * 45) / 100 :=
  sum7_congr_7
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    (term_eq (Nat.min_eq_right (by omega)))
    rfl

private theorem qform_b7 {x : Nat} (h6 : ¬ x ≤ 96_000_000) :
    (x * 45) / 100 - 18_192_000 =
    (3_600_000 * 3) / 100 + (10_800_000 * 10) / 100 + (15_600_000 * 20) / 100 +
    (12_000_000 * 25) / 100 + (24_000_000 * 30) / 100 + (30_000_000 * 35) / 100 +
    ((x - 96_000_000) * 45) / 100 := by
  rw [div100_split (Nat.le_of_not_ge h6) (by decide)]
  exact add_sub_eq_add (by decide) (by decide)

/-- **基础正确性定理**：对任意非负应纳税所得额，速算扣除法与逐级分段累加法严格等价。 -/
theorem comprehensive_quick_eq_bracket_sum (x : Nat) :
    comprehensiveTaxQuickFen x = comprehensiveTaxBracketSumFen x := by
  unfold comprehensiveTaxQuickFen
  by_cases h1 : x ≤ 3_600_000
  · simp only [h1, ↓reduceIte]
    exact (bsum_b1 h1).symm
  · by_cases h2 : x ≤ 14_400_000
    · simp only [h1, h2, ↓reduceIte]
      exact (qform_b2 h1).trans (bsum_b2 h1 h2).symm
    · by_cases h3 : x ≤ 30_000_000
      · simp only [h1, h2, h3, ↓reduceIte]
        exact (qform_b3 h2).trans (bsum_b3 h2 h3).symm
      · by_cases h4 : x ≤ 42_000_000
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          exact (qform_b4 h3).trans (bsum_b4 h3 h4).symm
        · by_cases h5 : x ≤ 66_000_000
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            exact (qform_b5 h4).trans (bsum_b5 h4 h5).symm
          · by_cases h6 : x ≤ 96_000_000
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              exact (qform_b6 h5).trans (bsum_b6 h5 h6).symm
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              exact (qform_b7 h6).trans (bsum_b7 h6).symm

/-- 综合所得税后净额（以应纳税所得额 `x` 为自变量）。 -/
def comprehensiveNetFen (x : Nat) : Nat :=
  x - comprehensiveTaxQuickFen x

theorem comprehensiveTaxQuickFen_le (x : Nat) : comprehensiveTaxQuickFen x ≤ x := by
  unfold comprehensiveTaxQuickFen
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · split <;> omega

/-- 证明：综合所得在任何分币精度下均满足税后净得单调不减（不存在任何悬崖）。 -/
theorem comprehensive_net_monotone {x₁ x₂ : Nat} (hle : x₁ ≤ x₂) :
    comprehensiveNetFen x₁ ≤ comprehensiveNetFen x₂ := by
  rw [comprehensiveNetFen, comprehensiveNetFen]
  rw [comprehensive_quick_eq_bracket_sum x₁, comprehensive_quick_eq_bracket_sum x₂]
  unfold comprehensiveTaxBracketSumFen
  dsimp only
  exact net_monotone_slices x₁ x₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (min_sub_sum_eq x₁) (min_sub_sum_eq x₂)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- 证明：综合所得只要多赚至少 1 元（`x₁ + 100 ≤ x₂`），税后净收入严格增加。 -/
theorem comprehensive_net_strictly_monotone_yuan {x₁ x₂ : Nat} (h : x₁ + 100 ≤ x₂) :
    comprehensiveNetFen x₁ < comprehensiveNetFen x₂ := by
  rw [comprehensiveNetFen, comprehensiveNetFen]
  rw [comprehensive_quick_eq_bracket_sum x₁, comprehensive_quick_eq_bracket_sum x₂]
  unfold comprehensiveTaxBracketSumFen
  dsimp only
  exact net_strict_yuan_slices x₁ x₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    (min_sub_sum_eq x₁) (min_sub_sum_eq x₂)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/--
**全年一次性奖金“单独计税”现行公式**（财税〔2018〕164号 & 财政部 税务总局公告2023年第30号，执行至2027年底）：
以 `奖金 ÷ 12` 对照月度税率表确定适用税率，却只扣除 **1 个月** 速算扣除数！
-/
def bonusSeparateTaxFen (bonusFen : Nat) : Nat :=
  if bonusFen ≤ 3_600_000 then (bonusFen * 3) / 100
  else if bonusFen ≤ 14_400_000 then (bonusFen * 10) / 100 - 21_000
  else if bonusFen ≤ 30_000_000 then (bonusFen * 20) / 100 - 141_000
  else if bonusFen ≤ 42_000_000 then (bonusFen * 25) / 100 - 266_000
  else if bonusFen ≤ 66_000_000 then (bonusFen * 30) / 100 - 441_000
  else if bonusFen ≤ 96_000_000 then (bonusFen * 35) / 100 - 716_000
  else (bonusFen * 45) / 100 - 1_516_000

def bonusSeparateNetFen (bonusFen : Nat) : Nat :=
  bonusFen - bonusSeparateTaxFen bonusFen

/--
**核心漏洞定理组（年终奖单独计税 6 大“多发 1 元反亏数万”断崖）**：
在全部 6 个税率跳档点上，只要奖金多发 1 元（+100 分），税后净收入立刻暴跌：
1. 36,000 → 36,001 元：税后反亏 2,309.10 元
2. 144,000 → 144,001 元：税后反亏 13,199.20 元
3. 300,000 → 300,001 元：税后反亏 13,749.25 元
4. 420,000 → 420,001 元：税后反亏 19,249.30 元
5. 660,000 → 660,001 元：税后反亏 30,249.35 元
6. 960,000 → 960,001 元：税后反亏 87,999.45 元
-/
theorem bonus_cliff_36k :
    bonusSeparateNetFen 3_600_000 = 3_492_000 ∧
    bonusSeparateNetFen 3_600_100 = 3_261_090 ∧
    bonusSeparateNetFen 3_600_100 < bonusSeparateNetFen 3_600_000 := by decide

theorem bonus_cliff_144k :
    bonusSeparateNetFen 14_400_000 = 12_981_000 ∧
    bonusSeparateNetFen 14_400_100 = 11_661_080 ∧
    bonusSeparateNetFen 14_400_100 < bonusSeparateNetFen 14_400_000 := by decide

theorem bonus_cliff_300k :
    bonusSeparateNetFen 30_000_000 = 24_141_000 ∧
    bonusSeparateNetFen 30_000_100 = 22_766_075 ∧
    bonusSeparateNetFen 30_000_100 < bonusSeparateNetFen 30_000_000 := by decide

theorem bonus_cliff_420k :
    bonusSeparateNetFen 42_000_000 = 31_766_000 ∧
    bonusSeparateNetFen 42_000_100 = 29_841_070 ∧
    bonusSeparateNetFen 42_000_100 < bonusSeparateNetFen 42_000_000 := by decide

theorem bonus_cliff_660k :
    bonusSeparateNetFen 66_000_000 = 46_641_000 ∧
    bonusSeparateNetFen 66_000_100 = 43_616_065 ∧
    bonusSeparateNetFen 66_000_100 < bonusSeparateNetFen 66_000_000 := by decide

theorem bonus_cliff_960k :
    bonusSeparateNetFen 96_000_000 = 63_116_000 ∧
    bonusSeparateNetFen 96_000_100 = 54_316_055 ∧
    bonusSeparateNetFen 96_000_100 < bonusSeparateNetFen 96_000_000 := by decide

/-- 汇总定理：年终奖单独计税全部 6 个临界点存在非单调倒挂。 -/
theorem bonus_all_six_cliffs :
    bonusSeparateNetFen 3_600_100 < bonusSeparateNetFen 3_600_000 ∧
    bonusSeparateNetFen 14_400_100 < bonusSeparateNetFen 14_400_000 ∧
    bonusSeparateNetFen 30_000_100 < bonusSeparateNetFen 30_000_000 ∧
    bonusSeparateNetFen 42_000_100 < bonusSeparateNetFen 42_000_000 ∧
    bonusSeparateNetFen 66_000_100 < bonusSeparateNetFen 66_000_000 ∧
    bonusSeparateNetFen 96_000_100 < bonusSeparateNetFen 96_000_000 :=
  ⟨bonus_cliff_36k.2.2, bonus_cliff_144k.2.2, bonus_cliff_300k.2.2,
   bonus_cliff_420k.2.2, bonus_cliff_660k.2.2, bonus_cliff_960k.2.2⟩

/--
**立法修法草案模型**：
保留全年一次性奖金单独优惠，但将速算扣除数修正为“12 × 月速算扣除数”
（注：`12 * 210 = 2520`, `12 * 1410 = 16920`, ..., `12 * 15160 = 181920`，恰好等于按综合所得年度税率表单独套用）。
-/
def bonusPatchedTaxFen (bonusFen : Nat) : Nat :=
  comprehensiveTaxQuickFen bonusFen

def bonusPatchedNetFen (bonusFen : Nat) : Nat :=
  bonusFen - bonusPatchedTaxFen bonusFen

theorem bonus_patched_monotone {b₁ b₂ : Nat} (h : b₁ ≤ b₂) :
    bonusPatchedNetFen b₁ ≤ bonusPatchedNetFen b₂ :=
  comprehensive_net_monotone h

theorem bonus_patched_strictly_monotone_yuan {b₁ b₂ : Nat} (h : b₁ + 100 ≤ b₂) :
    bonusPatchedNetFen b₁ < bonusPatchedNetFen b₂ :=
  comprehensive_net_strictly_monotone_yuan h

/-- 全年两种合法计税方式对比与最优选择。 -/
inductive BonusTaxChoice where
  | separate
  | combined
  deriving DecidableEq, Repr

def totalTaxSeparateFen (regularIncomeFen totalDeductionFen bonusFen : Nat) : Nat :=
  comprehensiveTaxQuickFen (regularIncomeFen - totalDeductionFen) + bonusSeparateTaxFen bonusFen

def totalTaxCombinedFen (regularIncomeFen totalDeductionFen bonusFen : Nat) : Nat :=
  comprehensiveTaxQuickFen ((regularIncomeFen + bonusFen) - totalDeductionFen)

def optimalBonusChoice (regularIncomeFen totalDeductionFen bonusFen : Nat) : BonusTaxChoice :=
  if totalTaxCombinedFen regularIncomeFen totalDeductionFen bonusFen <
     totalTaxSeparateFen regularIncomeFen totalDeductionFen bonusFen
  then .combined else .separate

/-- 证明：`optimalBonusChoice` 恒选择合并计税与单独计税中的税额较低者（即严格实现 `min`）。 -/
theorem optimalBonusChoice_spec (r d b : Nat) :
    (match optimalBonusChoice r d b with
     | .combined => totalTaxCombinedFen r d b
     | .separate => totalTaxSeparateFen r d b) =
    min (totalTaxCombinedFen r d b) (totalTaxSeparateFen r d b) := by
  unfold optimalBonusChoice
  by_cases hlt : totalTaxCombinedFen r d b < totalTaxSeparateFen r d b
  · simp only [hlt, ↓reduceIte]
    exact (Nat.min_eq_left (Nat.le_of_lt hlt)).symm
  · simp only [hlt, ↓reduceIte]
    exact (Nat.min_eq_right (Nat.le_of_not_gt hlt)).symm

/-- 全称定理：只要平时收入与年终奖之和不超过全年扣除总额，合并计税应纳税额恒为 0（绝不劣于单独计税）。 -/
theorem combined_zero_when_total_le_deduction (r d b : Nat) (hle : r + b ≤ d) :
    totalTaxCombinedFen r d b = 0 ∧
    totalTaxCombinedFen r d b ≤ totalTaxSeparateFen r d b := by
  have hsub : (r + b) - d = 0 := Nat.sub_eq_zero_of_le hle
  simp [totalTaxCombinedFen, comprehensiveTaxQuickFen, hsub]

/--
**低薪“负税基陷阱”具体算例与证明**：
若纳税人全年工资 50,000 元、扣除额合计 84,000 元（6万起征点 + 2.4万子女教育），另有年终奖 30,000 元：
- 选择“单独计税”：浪费了 34,000 元未用完扣除额，需缴税 `30,000 × 3% = 900 元`；
- 选择“合并计税”：`(50,000 + 30,000) - 84,000 ≤ 0`，应纳税额 `0 元`！
-/
theorem separate_tax_negative_base_trap :
    let regularFen := 5_000_000
    let dedFen := 8_400_000
    let bonusFen := 3_000_000
    totalTaxCombinedFen regularFen dedFen bonusFen = 0 ∧
    totalTaxSeparateFen regularFen dedFen bonusFen = 90_000 ∧
    totalTaxCombinedFen regularFen dedFen bonusFen <
      totalTaxSeparateFen regularFen dedFen bonusFen ∧
    optimalBonusChoice regularFen dedFen bonusFen = .combined := by
  decide

end CnLaw.Semantics.IncomeTax
