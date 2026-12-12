/-!
# CnLaw.Semantics.Bankruptcy — 《企业破产法》语义建模、守恒证明与漏洞证明

本模块对《中华人民共和国企业破产法》（2006年8月27日通过，2007年6月1日起施行）中
高度确定性的清偿顺位、按比例分配与表决门槛规则进行形式化建模
（统一以 **分** 为货币计量单位，`1 元 = 100 分`；日期以“日序号”自然数表示）：

1. **别除权与不足受偿部分转普通债权**（第109条、第110条）：担保物价值的守恒拆分；
2. **清偿顺位瀑布**（第43条、第113条第1款）：破产费用 → 共益债务 → 职工债权 →
   社保与税款 → 普通破产债权；证明**分配总额守恒**与**严格顺位**（后顺位受偿则前顺位必已足额）；
3. **同一顺序按比例分配**（第43条第3款、第113条第2款）：证明不超额受偿、不超发、同额同偿；
4. **第43条“随时清偿”与“先行清偿破产费用”的路径依赖**：同一组费用、同一笔财产，
   仅因发生先后不同，破产费用的受偿额即不同；
5. **第64条第1款表决门槛的分子口径分裂**（结合第59条第3款）：担保债权人对多数事项享有表决权，
   但债权额门槛的分母仅为“无财产担保债权总额”，字面解读下无担保债权人全体反对的决议仍可通过；
6. **第84条第2款分组表决的“隐含出席门槛”**：人数按“出席”计、债权额按“该组债权总额”计；
7. **第113条第3款董事、监事和高级管理人员工资“按照……平均工资计算”的字面替换**：
   工资低于平均工资者（如职工监事）字面上反而多于实际欠薪；
8. **第31条、第32条撤销权临界期以“受理日”为锚**：同一行为、同一申请日，
   仅因受理裁定作出的迟早不同，可撤销性即发生翻转；
9. **第87条第2款第3项普通债权清偿底线**：比较同一普通债权组在重整与清算中的受偿比例，
   并核验该组依第84条通过草案时的另一条路径；
10. **第87条第2款第2项职工和税款债权**：分别核验各组投票或组内逐笔足额清偿；
11. **第87条第2款第1、5项**：核验担保组的表决替代路径、特定财产逐笔给付与跨顺位清偿；
    公平补偿、担保权是否受到实质性损害和同组公平对待由审理者认定。

建模边界：本模块不建模第132条的历史过渡规则（本法公布之日前所欠职工债权相对担保权的优先性）、
第87条第2款第4、6项与整项强制批准裁判。
-/

namespace CnLaw.Semantics.Bankruptcy

/-! ## 〇、基础：金额求和 -/

/-- 金额列表求和（单位：分）。 -/
def sumFen : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumFen xs

/-- 同分母整除的次可加性：`a / t + b / t ≤ (a + b) / t`（向下取整不会多发）。 -/
theorem div_add_div_le_add_div (a b t : Nat) : a / t + b / t ≤ (a + b) / t := by
  cases Nat.eq_zero_or_pos t with
  | inl h0 => subst h0; simp
  | inr hpos =>
    apply (Nat.le_div_iff_mul_le hpos).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a t) (Nat.div_mul_le_self b t)

/-! ## 一、别除权（第109条、第110条） -/

/-- 担保权人就特定财产优先受偿的数额（第109条）：不超过担保物变价款，也不超过债权额。 -/
def securedRecoveryFen (collateralFen claimFen : Nat) : Nat := min collateralFen claimFen

/-- 行使优先受偿权未能完全受偿的部分，作为普通债权（第110条）。 -/
def securedDeficiencyFen (collateralFen claimFen : Nat) : Nat :=
  claimFen - securedRecoveryFen collateralFen claimFen

/-- 担保物变价款清偿担保债权后的余额，归入可供分配的破产财产。 -/
def collateralSurplusFen (collateralFen claimFen : Nat) : Nat :=
  collateralFen - securedRecoveryFen collateralFen claimFen

/-- 担保债权 = 优先受偿额 + 转入普通债权的不足额（第110条不凭空增减债权）。 -/
theorem secured_claim_split_conserved (collateralFen claimFen : Nat) :
    securedRecoveryFen collateralFen claimFen + securedDeficiencyFen collateralFen claimFen
      = claimFen := by
  unfold securedDeficiencyFen securedRecoveryFen
  omega

/-- 担保物变价款 = 优先受偿额 + 归入破产财产的余额。 -/
theorem collateral_value_split_conserved (collateralFen claimFen : Nat) :
    securedRecoveryFen collateralFen claimFen + collateralSurplusFen collateralFen claimFen
      = collateralFen := by
  unfold collateralSurplusFen securedRecoveryFen
  omega

/-! ## 二、清偿顺位瀑布（第43条、第113条第1款） -/

/--
按顺位依次清偿的通用“瀑布”函数：`claims` 按清偿顺位由先到后排列，
每一顺位取“剩余财产”与“该顺位债权总额”的较小者。
-/
def waterfall : Nat → List Nat → List Nat
  | _, [] => []
  | assets, c :: cs => min assets c :: waterfall (assets - min assets c) cs

/-- **分配守恒**：各顺位受偿总额恰等于“可供分配财产”与“债权总额”的较小者，既不超发也不截留。 -/
theorem waterfall_conserved (assets : Nat) (claims : List Nat) :
    sumFen (waterfall assets claims) = min assets (sumFen claims) := by
  induction claims generalizing assets with
  | nil => simp only [waterfall, sumFen]; omega
  | cons c cs ih =>
    simp only [waterfall, sumFen]
    rw [ih]
    omega

/-- **严格顺位**：只要某一顺位未获足额清偿，其后所有顺位的受偿总额为零。 -/
theorem waterfall_strict_priority (assets c : Nat) (later : List Nat) (hshort : assets < c) :
    sumFen (waterfall (assets - min assets c) later) = 0 := by
  rw [waterfall_conserved]
  omega

/-- 破产清算中各顺位的债权总额（单位：分）。 -/
structure ClaimClasses where
  feesFen : Nat           -- 破产费用（第41条）
  commonBenefitFen : Nat  -- 共益债务（第42条）
  employeeFen : Nat       -- 第113条第1款第（一）项：职工债权
  taxSocialFen : Nat      -- 第113条第1款第（二）项：其他社会保险费用和税款
  ordinaryFen : Nat       -- 第113条第1款第（三）项：普通破产债权（含第110条转入部分）
  deriving DecidableEq, Repr

/-- 各顺位实际受偿额（单位：分）。 -/
structure Distribution where
  feesFen : Nat
  commonBenefitFen : Nat
  employeeFen : Nat
  taxSocialFen : Nat
  ordinaryFen : Nat
  deriving DecidableEq, Repr

def ClaimClasses.totalFen (c : ClaimClasses) : Nat :=
  c.feesFen + c.commonBenefitFen + c.employeeFen + c.taxSocialFen + c.ordinaryFen

def Distribution.totalFen (d : Distribution) : Nat :=
  d.feesFen + d.commonBenefitFen + d.employeeFen + d.taxSocialFen + d.ordinaryFen

/--
破产清算分配（第43条第1款、第2款与第113条第1款的静态顺位）：
破产费用 → 共益债务 → 职工债权 → 社保与税款 → 普通破产债权。
-/
def liquidate (assetsFen : Nat) (c : ClaimClasses) : Distribution :=
  let p1 := min assetsFen c.feesFen
  let r1 := assetsFen - p1
  let p2 := min r1 c.commonBenefitFen
  let r2 := r1 - p2
  let p3 := min r2 c.employeeFen
  let r3 := r2 - p3
  let p4 := min r3 c.taxSocialFen
  let r4 := r3 - p4
  { feesFen := p1, commonBenefitFen := p2, employeeFen := p3, taxSocialFen := p4
    ordinaryFen := min r4 c.ordinaryFen }

/-- **第113条分配守恒**：受偿总额 = min(破产财产, 债权总额)。 -/
theorem liquidate_conserved (assetsFen : Nat) (c : ClaimClasses) :
    (liquidate assetsFen c).totalFen = min assetsFen c.totalFen := by
  simp only [liquidate, Distribution.totalFen, ClaimClasses.totalFen]
  omega

/-- 任何顺位的受偿额均不超过其债权额（不存在超额受偿）。 -/
theorem liquidate_no_overpayment (assetsFen : Nat) (c : ClaimClasses) :
    (liquidate assetsFen c).feesFen ≤ c.feesFen ∧
    (liquidate assetsFen c).commonBenefitFen ≤ c.commonBenefitFen ∧
    (liquidate assetsFen c).employeeFen ≤ c.employeeFen ∧
    (liquidate assetsFen c).taxSocialFen ≤ c.taxSocialFen ∧
    (liquidate assetsFen c).ordinaryFen ≤ c.ordinaryFen := by
  simp only [liquidate]
  omega

/-- **第113条严格顺位（无清偿倒挂）**：普通破产债权只要受偿一分钱，其前各顺位必已全额清偿。 -/
theorem liquidate_ordinary_paid_implies_senior_full (assetsFen : Nat) (c : ClaimClasses)
    (h : 0 < (liquidate assetsFen c).ordinaryFen) :
    (liquidate assetsFen c).feesFen = c.feesFen ∧
    (liquidate assetsFen c).commonBenefitFen = c.commonBenefitFen ∧
    (liquidate assetsFen c).employeeFen = c.employeeFen ∧
    (liquidate assetsFen c).taxSocialFen = c.taxSocialFen := by
  simp only [liquidate] at h ⊢
  omega

/-- 社保与税款只要受偿一分钱，职工债权（及破产费用、共益债务）必已全额清偿。 -/
theorem liquidate_tax_paid_implies_employee_full (assetsFen : Nat) (c : ClaimClasses)
    (h : 0 < (liquidate assetsFen c).taxSocialFen) :
    (liquidate assetsFen c).feesFen = c.feesFen ∧
    (liquidate assetsFen c).commonBenefitFen = c.commonBenefitFen ∧
    (liquidate assetsFen c).employeeFen = c.employeeFen := by
  simp only [liquidate] at h ⊢
  omega

/-- 破产财产增加时，每一顺位的受偿额均不减少（分配关于财产单调）。 -/
theorem liquidate_monotone_assets (a₁ a₂ : Nat) (c : ClaimClasses) (h : a₁ ≤ a₂) :
    (liquidate a₁ c).feesFen ≤ (liquidate a₂ c).feesFen ∧
    (liquidate a₁ c).commonBenefitFen ≤ (liquidate a₂ c).commonBenefitFen ∧
    (liquidate a₁ c).employeeFen ≤ (liquidate a₂ c).employeeFen ∧
    (liquidate a₁ c).taxSocialFen ≤ (liquidate a₂ c).taxSocialFen ∧
    (liquidate a₁ c).ordinaryFen ≤ (liquidate a₂ c).ordinaryFen := by
  simp only [liquidate]
  omega

/-! ## 三、同一顺序按比例分配（第43条第3款、第113条第2款） -/

/-- 同一顺序内单个债权人的按比例受偿额：`可分配额 × 本人债权 ÷ 本顺序债权总额`（向下取整到分）。 -/
def proRataFen (poolFen totalFen claimFen : Nat) : Nat := poolFen * claimFen / totalFen

/-- 同一顺序内全体债权人的按比例受偿额。 -/
def proRataAll (poolFen : Nat) (claims : List Nat) : List Nat :=
  claims.map (proRataFen poolFen (sumFen claims))

/-- 可分配额不超过本顺序债权总额时，任何债权人的受偿额不超过其债权额。 -/
theorem proRata_le_claim (poolFen totalFen claimFen : Nat) (h : poolFen ≤ totalFen) :
    proRataFen poolFen totalFen claimFen ≤ claimFen := by
  unfold proRataFen
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right claimFen h)

/-- 同一顺序内债权额较大者受偿额不低于较小者（同额必同偿，体现“按照比例分配”的平等性）。 -/
theorem proRata_monotone_claim (poolFen totalFen c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    proRataFen poolFen totalFen c₁ ≤ proRataFen poolFen totalFen c₂ := by
  unfold proRataFen
  exact Nat.div_le_div_right (Nat.mul_le_mul_left poolFen h)

/-- 按任意分母 `t` 逐笔向下取整后的合计，不超过对合计数一次取整的结果。 -/
theorem proRata_sum_le_div (poolFen t : Nat) (claims : List Nat) :
    sumFen (claims.map (proRataFen poolFen t)) ≤ poolFen * sumFen claims / t := by
  induction claims with
  | nil => simp [sumFen]
  | cons c cs ih =>
    simp only [List.map, sumFen, proRataFen] at ih ⊢
    calc poolFen * c / t + sumFen (List.map (proRataFen poolFen t) cs)
        ≤ poolFen * c / t + poolFen * sumFen cs / t := Nat.add_le_add_left ih _
      _ ≤ (poolFen * c + poolFen * sumFen cs) / t := div_add_div_le_add_div _ _ _
      _ = poolFen * (c + sumFen cs) / t := by rw [Nat.mul_add]

/-- **按比例分配不超发**：同一顺序全体债权人受偿额之和不超过该顺序的可分配额（尾差至多留存，不会透支）。 -/
theorem proRata_total_le_pool (poolFen : Nat) (claims : List Nat) :
    sumFen (proRataAll poolFen claims) ≤ poolFen := by
  unfold proRataAll
  refine Nat.le_trans (proRata_sum_le_div poolFen (sumFen claims) claims) ?_
  exact Nat.div_le_of_le_mul (Nat.le_of_eq (Nat.mul_comm _ _))

/-! ## 四、第43条：“随时清偿”与“先行清偿破产费用”的路径依赖 -/

/-- 受理破产申请后发生的两类优先支出。 -/
inductive ExpenseKind where
  | fee            -- 破产费用（第41条）
  | commonBenefit  -- 共益债务（第42条）
  deriving DecidableEq, Repr

/-- 一笔按发生（到期）先后排列的支出。 -/
structure ExpenseEvent where
  kind : ExpenseKind
  amountFen : Nat
  deriving DecidableEq, Repr

/-- 两类支出的受偿结果（单位：分）。 -/
structure ExpensePaid where
  feesFen : Nat
  commonBenefitFen : Nat
  deriving DecidableEq, Repr

/--
第43条第1款“随时清偿”的字面执行：按到期先后，以当时剩余的债务人财产逐笔清偿，
已清偿的不再追回。
-/
def payAsYouGo : Nat → List ExpenseEvent → ExpensePaid
  | _, [] => { feesFen := 0, commonBenefitFen := 0 }
  | assets, e :: es =>
    let pay := min assets e.amountFen
    let rest := payAsYouGo (assets - pay) es
    match e.kind with
    | .fee => { rest with feesFen := rest.feesFen + pay }
    | .commonBenefit => { rest with commonBenefitFen := rest.commonBenefitFen + pay }

/-- 某一类支出的发生总额。 -/
def expenseTotalFen (k : ExpenseKind) : List ExpenseEvent → Nat
  | [] => 0
  | e :: es => (if e.kind = k then e.amountFen else 0) + expenseTotalFen k es

/--
第43条第2款的静态顺位（亦为本模块建议的统一口径）：不问发生先后，
先以全部财产清偿破产费用总额，余额再清偿共益债务总额。
-/
def expensesByPriority (assets : Nat) (es : List ExpenseEvent) : ExpensePaid :=
  let fees := min assets (expenseTotalFen .fee es)
  { feesFen := fees
    commonBenefitFen := min (assets - fees) (expenseTotalFen .commonBenefit es) }

/--
**发现（第43条第1款 vs 第2款的路径依赖）**：债务人财产 100 万元，先后发生共益债务 60 万元
与破产费用 80 万元（合计 140 万元，财产不足）。
- 共益债务先到期并已“随时清偿”：破产费用仅受偿 40 万元、共益债务受偿 60 万元；
- 破产费用先到期：破产费用受偿 80 万元、共益债务受偿 20 万元；
- 第2款“先行清偿破产费用”的静态结果：破产费用 80 万元、共益债务 20 万元。
同一组债务、同一笔财产，仅因到期先后不同，破产费用少受偿 40 万元；
条文未规定已随时清偿的共益债务应否追回。
-/
theorem art43_pay_as_you_go_path_dependence :
    let cb : ExpenseEvent := { kind := .commonBenefit, amountFen := 60_000_000 }
    let fee : ExpenseEvent := { kind := .fee, amountFen := 80_000_000 }
    let assets := 100_000_000
    payAsYouGo assets [cb, fee] = { feesFen := 40_000_000, commonBenefitFen := 60_000_000 } ∧
    payAsYouGo assets [fee, cb] = { feesFen := 80_000_000, commonBenefitFen := 20_000_000 } ∧
    expensesByPriority assets [cb, fee] = { feesFen := 80_000_000, commonBenefitFen := 20_000_000 } ∧
    payAsYouGo assets [cb, fee] ≠ expensesByPriority assets [cb, fee] := by
  decide

/-- 补丁证明（一）：静态顺位口径与发生先后无关（任意相邻两笔支出对调，结果不变）。 -/
theorem art43_patched_order_independent (assets : Nat) (e₁ e₂ : ExpenseEvent)
    (rest : List ExpenseEvent) :
    expensesByPriority assets (e₁ :: e₂ :: rest) = expensesByPriority assets (e₂ :: e₁ :: rest) := by
  have swap : ∀ k, expenseTotalFen k (e₁ :: e₂ :: rest) = expenseTotalFen k (e₂ :: e₁ :: rest) := by
    intro k
    simp only [expenseTotalFen]
    omega
  simp only [expensesByPriority, swap]

/-- 补丁证明（二）：静态顺位口径下，共益债务只要受偿一分钱，破产费用必已全额清偿。 -/
theorem art43_patched_fees_first (assets : Nat) (es : List ExpenseEvent)
    (h : 0 < (expensesByPriority assets es).commonBenefitFen) :
    (expensesByPriority assets es).feesFen = expenseTotalFen .fee es := by
  simp only [expensesByPriority] at h ⊢
  omega

/-! ## 五、债权人会议表决（第59条、第64条、第84条） -/

/-- 债权人会议成员及其对某一议案的表决情况。 -/
structure Voter where
  claimFen : Nat
  /-- 对债务人的特定财产享有担保权且未放弃优先受偿权利（第59条第3款）。 -/
  secured : Bool
  attends : Bool
  votesYes : Bool
  deriving DecidableEq, Repr

/-- 满足条件 `p` 的债权人人数。 -/
def countWhere (p : Voter → Bool) : List Voter → Nat
  | [] => 0
  | v :: vs => (if p v then 1 else 0) + countWhere p vs

/-- 满足条件 `p` 的债权人所代表的债权额合计。 -/
def amountWhere (p : Voter → Bool) : List Voter → Nat
  | [] => 0
  | v :: vs => (if p v then v.claimFen else 0) + amountWhere p vs

/-- 条件越宽，合计债权额越大。 -/
theorem amountWhere_mono (p q : Voter → Bool) (vs : List Voter)
    (h : ∀ v, p v = true → q v = true) : amountWhere p vs ≤ amountWhere q vs := by
  induction vs with
  | nil => simp [amountWhere]
  | cons v vs ih =>
    simp only [amountWhere]
    cases hp : p v with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true => simp only [h v hp, ↓reduceIte]; omega

/-- 两个条件在名单内每个债权人身上取值相同，则合计债权额相同。 -/
theorem amountWhere_congr (p q : Voter → Bool) (vs : List Voter)
    (h : ∀ v ∈ vs, p v = q v) : amountWhere p vs = amountWhere q vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [amountWhere]
    rw [h v (List.mem_cons_self), ih (fun w hw => h w (List.mem_cons_of_mem v hw))]

/-- 出席会议并同意。 -/
def presentYes (v : Voter) : Bool := v.attends && v.votesYes

/-- 第64条第1款债权额门槛中“其所代表的债权额”（分子）的两种解读。 -/
inductive Art64AmountReading where
  /-- 字面口径：全部出席并同意的有表决权债权人（含担保债权人）所代表的债权额。 -/
  | allYesVoters
  /-- 限缩口径：仅计入出席并同意的无财产担保债权人所代表的债权额，与分母同口径。 -/
  | unsecuredYesOnly
  deriving DecidableEq, Repr

/-- 第64条第1款债权额门槛的分子。 -/
def art64YesAmountFen (r : Art64AmountReading) (vs : List Voter) : Nat :=
  match r with
  | .allYesVoters => amountWhere presentYes vs
  | .unsecuredYesOnly => amountWhere (fun v => presentYes v && !v.secured) vs

/-- 第64条第1款债权额门槛的分母：无财产担保债权总额（不问是否出席）。 -/
def unsecuredTotalFen (vs : List Voter) : Nat := amountWhere (fun v => !v.secured) vs

/--
第64条第1款一般决议的通过条件（适用于担保债权人同样享有表决权的事项，
即第61条第1款第七项、第十项以外的事项）：
1. 出席会议的有表决权的债权人**过半数**同意（人数，严格大于二分之一）；
2. 其所代表的债权额占无财产担保债权总额的**二分之一以上**（含本数）。
-/
def art64Passes (r : Art64AmountReading) (vs : List Voter) : Bool :=
  decide (countWhere (fun v => v.attends) vs < 2 * countWhere presentYes vs) &&
  decide (unsecuredTotalFen vs ≤ 2 * art64YesAmountFen r vs)

/--
**发现（第64条第1款分子口径分裂）**：三户担保债权人（各 500 万元）一致同意某项财产变价方案，
两户无担保债权人（600 万元、400 万元）一致反对，五户全部出席。
- 人数：3/5 过半数；
- 字面口径：同意方债权额 1,500 万元，对“无财产担保债权总额”1,000 万元之比为 150%，决议**通过**
  ——无担保债权人无一同意，且“所占比例”超过了 100%；
- 限缩口径：同意方无担保债权额为 0，决议**不通过**。
同一表决结果在两种均有文义依据的解读下结论相反。
-/
theorem art64_secured_voter_amount_divergence :
    let vs : List Voter :=
      [ { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
      , { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
      , { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
      , { claimFen := 600_000_000, secured := false, attends := true, votesYes := false }
      , { claimFen := 400_000_000, secured := false, attends := true, votesYes := false } ]
    art64Passes .allYesVoters vs = true ∧
    art64Passes .unsecuredYesOnly vs = false ∧
    unsecuredTotalFen vs < art64YesAmountFen .allYesVoters vs ∧
    art64YesAmountFen .unsecuredYesOnly vs = 0 := by
  decide

/-- 限缩口径下，分子恒不超过分母（“所占比例”不会超过 100%）。 -/
theorem art64_unsecured_only_ratio_le_one (vs : List Voter) :
    art64YesAmountFen .unsecuredYesOnly vs ≤ unsecuredTotalFen vs := by
  unfold art64YesAmountFen unsecuredTotalFen
  apply amountWhere_mono
  intro v hv
  simp only [Bool.and_eq_true] at hv
  exact hv.2

/--
**修法补丁模型（第64条第1款）**：分子、分母同口径——
以“对该事项有表决权的债权总额”为分母，以其中出席并同意者所代表的债权额为分子。
-/
def art64PatchedPasses (vs : List Voter) : Bool :=
  decide (countWhere (fun v => v.attends) vs < 2 * countWhere presentYes vs) &&
  decide (amountWhere (fun _ => true) vs ≤ 2 * amountWhere presentYes vs)

/-- 补丁证明（一）：同口径后，同意方债权额恒不超过分母（比例不会超过 100%）。 -/
theorem art64_patched_ratio_le_one (vs : List Voter) :
    amountWhere presentYes vs ≤ amountWhere (fun _ => true) vs :=
  amountWhere_mono _ _ vs (fun _ _ => rfl)

/-- 补丁证明（二）：没有担保债权人参与表决时，补丁与现行规定的两种解读结论完全一致（不改变通常情形）。 -/
theorem art64_patched_agrees_when_no_secured (vs : List Voter)
    (h : ∀ v ∈ vs, v.secured = false) (r : Art64AmountReading) :
    art64PatchedPasses vs = art64Passes r vs := by
  have hden : amountWhere (fun _ => true) vs = unsecuredTotalFen vs := by
    unfold unsecuredTotalFen
    apply amountWhere_congr
    intro v hv
    simp [h v hv]
  have hnum : amountWhere presentYes vs = art64YesAmountFen r vs := by
    cases r with
    | allYesVoters => rfl
    | unsecuredYesOnly =>
      unfold art64YesAmountFen
      apply amountWhere_congr
      intro v hv
      simp [h v hv]
  unfold art64PatchedPasses art64Passes
  rw [hden, hnum]

/--
第84条第2款重整计划草案的分组表决：出席会议的同一表决组的债权人**过半数**同意，
并且其所代表的债权额占**该组债权总额**的三分之二以上（`vs` 为同一表决组的全体债权人）。
-/
def art84GroupPasses (vs : List Voter) : Bool :=
  decide (countWhere (fun v => v.attends) vs < 2 * countWhere presentYes vs) &&
  decide (2 * amountWhere (fun _ => true) vs ≤ 3 * amountWhere presentYes vs)

/--
**第84条第2款的隐含出席门槛**：人数门槛按“出席”计，债权额门槛按“该组债权总额”计。
只要出席债权人所代表的债权额不足该组债权总额的三分之二，
即使出席者**全体一致同意**，该组也不可能通过重整计划草案。
-/
theorem art84_fails_when_attendance_below_two_thirds (vs : List Voter)
    (h : 3 * amountWhere (fun v => v.attends) vs < 2 * amountWhere (fun _ => true) vs) :
    art84GroupPasses vs = false := by
  have hle : amountWhere presentYes vs ≤ amountWhere (fun v => v.attends) vs := by
    apply amountWhere_mono
    intro v hv
    simp only [presentYes, Bool.and_eq_true] at hv
    exact hv.1
  unfold art84GroupPasses
  have hfalse : decide (2 * amountWhere (fun _ => true) vs ≤ 3 * amountWhere presentYes vs) = false := by
    apply decide_eq_false
    omega
  rw [hfalse, Bool.and_false]

/-- 具体算例：某组债权总额 900 万元，仅 500 万元债权出席且全票同意（出席率 55.6%），该组仍未通过。 -/
theorem art84_unanimous_attendees_still_fail :
    let vs : List Voter :=
      [ { claimFen := 300_000_000, secured := false, attends := true, votesYes := true }
      , { claimFen := 200_000_000, secured := false, attends := true, votesYes := true }
      , { claimFen := 400_000_000, secured := false, attends := false, votesYes := false } ]
    countWhere presentYes vs = countWhere (fun v => v.attends) vs ∧
    art84GroupPasses vs = false := by
  decide

/-! ### 第87条第2款第2项：职工债权与税款债权 -/

/-- 已核定的债权归类。other 包括第83条所指的其他社会保险费用。 -/
inductive PlanClaimClass where
  | employee | tax | other
  deriving DecidableEq, Repr

/-- 同一笔已确认债权及草案为其安排的现金给付（单位：分）。 -/
structure PlanClaim where
  kind : PlanClaimClass
  owedFen : Nat
  offeredFen : Nat
  deriving DecidableEq, Repr

/-- 同一组内每位债权人一行。ballot 为 none 表示未出席，some true 表示出席且同意，
some false 表示出席且未投同意票。该债权人可以持有多笔债权。 -/
structure PlanCreditor where
  creditorId : Nat
  ballot : Option Bool
  claims : List PlanClaim
  deriving DecidableEq, Repr

/-- 第84条按人计票，并按该人在本组的债权额加权。 -/
def PlanCreditor.toVoter (c : PlanCreditor) : Voter :=
  { claimFen := (c.claims.map PlanClaim.owedFen).sum, secured := false,
    attends := c.ballot.isSome, votesYes := c.ballot == some true }

private def validPlanGroup (kind : PlanClaimClass) (group : List PlanCreditor) : Bool :=
  decide (group.map PlanCreditor.creditorId).Nodup &&
    group.all (fun c => !c.claims.isEmpty && c.claims.all (fun q => q.kind == kind && 0 < q.owedFen))

private def voteOrFullPayment (group : List PlanCreditor) : Bool :=
  art84GroupPasses (group.map PlanCreditor.toVoter) ||
    group.all (fun c => c.claims.all (fun q => q.owedFen ≤ q.offeredFen))

/-- 输入为按第82条第1款第2、3项已分别归类的完整名册，含未出席者。空名册表示
经核实无此类债权。第83条所指其他社会保险费用不参加表决。仅判断第87条第2款
第2项的名义现金方案。组内重复债权人、无债权的成员、错组或零额债权使输入无效。 -/
def art87EmployeeTaxCondition (employees taxes : List PlanCreditor) : Option Bool :=
  if validPlanGroup .employee employees && validPlanGroup .tax taxes then
    some (voteOrFullPayment employees && voteOrFullPayment taxes)
  else none

private theorem validPlanGroup_iff (kind : PlanClaimClass) (g : List PlanCreditor) :
    validPlanGroup kind g = true ↔ (g.map PlanCreditor.creditorId).Nodup ∧
      ∀ c ∈ g, c.claims ≠ [] ∧ ∀ q ∈ c.claims, q.kind = kind ∧ 0 < q.owedFen := by
  simp [validPlanGroup]

/-- 即使某组已通过草案，成员无债权、零额或错组条目、同组重复计人仍返回 none。 -/
theorem art87_employee_tax_none_iff (employees taxes : List PlanCreditor) :
    art87EmployeeTaxCondition employees taxes = none ↔
      ∃ entry ∈ ([(.employee, employees), (.tax, taxes)] : List (PlanClaimClass × List PlanCreditor)),
        ¬ (entry.2.map PlanCreditor.creditorId).Nodup ∨
          ∃ c ∈ entry.2, c.claims = [] ∨ ∃ q ∈ c.claims, q.kind ≠ entry.1 ∨ q.owedFen = 0 := by
  simp [art87EmployeeTaxCondition, validPlanGroup_iff, Classical.not_and_iff_not_or_not, -not_and]

/-- 对每一组，该组依第84条通过草案或组内逐笔足额清偿，均可满足该组条件。 -/
theorem art87_employee_tax_pass_iff (employees taxes : List PlanCreditor) :
    art87EmployeeTaxCondition employees taxes = some true ↔
      ∀ entry ∈ ([(.employee, employees), (.tax, taxes)] : List (PlanClaimClass × List PlanCreditor)),
        ((entry.2.map PlanCreditor.creditorId).Nodup ∧
          ∀ c ∈ entry.2, c.claims ≠ [] ∧ ∀ q ∈ c.claims, q.kind = entry.1 ∧ 0 < q.owedFen) ∧
        (art84GroupPasses (entry.2.map PlanCreditor.toVoter) = true ∨
          ∀ c ∈ entry.2, ∀ q ∈ c.claims, q.owedFen ≤ q.offeredFen) := by
  unfold art87EmployeeTaxCondition
  split <;> simp_all [voteOrFullPayment, validPlanGroup_iff] <;> grind

/-- 合法名册中，某组未通过且有一笔少付，就是本项不满足的充要条件。 -/
theorem art87_employee_tax_fail_iff (employees taxes : List PlanCreditor)
    (hv : art87EmployeeTaxCondition employees taxes ≠ none) :
    art87EmployeeTaxCondition employees taxes = some false ↔
      ∃ g ∈ [employees, taxes], art84GroupPasses (g.map PlanCreditor.toVoter) = false ∧
        ∃ c ∈ g, ∃ q ∈ c.claims, q.offeredFen < q.owedFen := by
  unfold art87EmployeeTaxCondition at hv ⊢
  split <;> simp_all [voteOrFullPayment, List.all_eq_false] <;> grind

/-- 两组都经核实无此类债权时，本项无待满足的债权。 -/
theorem art87_employee_tax_no_claims : art87EmployeeTaxCondition [] [] = some true := by
  decide

/-- 任意正数债权（n+1 分）：另一组已投票通过，本组未通过时，恰好付清与少一分
得到相反结论。交换职工和税款两组，结果相同。 -/
theorem art87_employee_tax_one_fen (n : Nat) :
    let assent := fun kind => [PlanCreditor.mk 1 (some true) [⟨kind, 1, 0⟩]]
    let dissent := fun kind paid => [PlanCreditor.mk 2 (some false) [⟨kind, n + 1, paid⟩]]
    art87EmployeeTaxCondition (assent .employee) (dissent .tax (n + 1)) = some true ∧
    art87EmployeeTaxCondition (assent .employee) (dissent .tax n) = some false ∧
    art87EmployeeTaxCondition (dissent .employee (n + 1)) (assent .tax) = some true ∧
    art87EmployeeTaxCondition (dissent .employee n) (assent .tax) = some false := by
  simp [art87EmployeeTaxCondition, validPlanGroup, voteOrFullPayment, PlanCreditor.toVoter,
    art84GroupPasses, presentYes, countWhere, amountWhere]

/-- 同一反对组的两人各有一元债权，方案总额两元。一人多一分仍不能填补另一人少一分。 -/
theorem art87_employee_tax_no_offset :
    let employees : List PlanCreditor :=
      [⟨1, some false, [⟨.employee, 100, 101⟩]⟩, ⟨2, some false, [⟨.employee, 100, 99⟩]⟩]
    let claims := employees.flatMap PlanCreditor.claims
    (claims.map PlanClaim.owedFen).sum = (claims.map PlanClaim.offeredFen).sum ∧
    art87EmployeeTaxCondition employees [] = some false := by decide

/-- 两人均出席，赞成者持两笔债权，刚好占全组金额的三分之二。
人数仍为一人赞成、一人反对，不能以两笔债权充作两张赞成票。 -/
theorem art87_employee_tax_one_vote_per_creditor :
    let taxes : List PlanCreditor :=
      [⟨1, some true, [⟨.tax, 60, 0⟩, ⟨.tax, 60, 0⟩]⟩,
       ⟨2, some false, [⟨.tax, 60, 0⟩]⟩]
    let voters := taxes.map PlanCreditor.toVoter
    3 * amountWhere presentYes voters = 2 * amountWhere (fun _ => true) voters ∧
    countWhere presentYes voters = 1 ∧ countWhere (fun v => v.attends) voters = 2 ∧
    art87EmployeeTaxCondition [] taxes = some false := by decide

/-! ### 第87条第2款第3项：普通债权组的清算比较 -/

/--
以草案提请批准时的可分配破产财产（已扣除第109条特定财产优先受偿部分）及债权为基准。
假设普通债权仅设一组，组内适用同一现金清偿比例；`ordinaryGroup` 是该组完整的投票名册（含未出席者），
`planFen` 是草案给该组的名义现金总额（不设 100% 上限，不涉及分期折现、以股抵债等非现金估值）。
两种方案以同一正数债权总额为分母，可直接比较分子，保留一分钱的差额；当清算可得为 0 时，任意非负
`planFen`（含 0）在字面口径下均满足“不低于”（0% ≥ 0%）。
当普通债权总额为零、名册混入未放弃优先受偿权的担保债权人（`v.secured = true`，依第82条第1款第1项
应归入担保债权组）、存在零债权额条目（`v.claimFen = 0`）或名册总额与清算输入不符时，返回 `none`。
此函数只判断第87条第2款第（三）项。
-/
def art87OrdinaryCondition (assetsAtSubmissionFen : Nat) (claims : ClaimClasses)
    (ordinaryGroup : List Voter) (planFen : Nat) : Option Bool :=
  if claims.ordinaryFen = 0 ∨
      ordinaryGroup.any (fun v => v.secured) = true ∨
      ordinaryGroup.any (fun v => v.claimFen == 0) = true ∨
      amountWhere (fun _ => true) ordinaryGroup ≠ claims.ordinaryFen then
    none
  else
    some (art84GroupPasses ordinaryGroup ||
      decide ((liquidate assetsAtSubmissionFen claims).ordinaryFen ≤ planFen))

/--
输入不满足单一普通债权组前提时返回 `none`：包括普通债权总额为零、名册混入未放弃优先受偿权的
担保债权人、存在零债权额条目，或名册债权总额与清算普通债权总额不一致。
-/
theorem art87_none_iff (assets planFen : Nat) (c : ClaimClasses) (vs : List Voter) :
    art87OrdinaryCondition assets c vs planFen = none ↔
      c.ordinaryFen = 0 ∨
        (∃ v ∈ vs, v.secured = true) ∨
        (∃ v ∈ vs, v.claimFen = 0) ∨
        amountWhere (fun _ => true) vs ≠ c.ordinaryFen := by
  unfold art87OrdinaryCondition
  split
  · rename_i h
    simp only [true_iff]
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · rw [List.any_eq_true] at h2
      exact Or.inr (Or.inl h2)
    · rw [List.any_eq_true] at h3
      rcases h3 with ⟨v, hv, hz⟩
      exact Or.inr (Or.inr (Or.inl ⟨v, hv, beq_iff_eq.mp hz⟩))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro hcond
    apply h
    rcases hcond with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl (List.any_eq_true.mpr h2))
    · rcases h3 with ⟨v, hv, hz⟩
      exact Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨v, hv, beq_iff_eq.mpr hz⟩)))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- 该组未通过时，本项恰好要求方案给普通债权的总额达到提请批准时的清算基准。 -/
theorem art87_dissenting_group_iff (assets planFen : Nat) (c : ClaimClasses) (vs : List Voter)
    (hpos : 0 < c.ordinaryFen)
    (hunsec : ∀ v ∈ vs, v.secured = false)
    (hclaimPos : ∀ v ∈ vs, 0 < v.claimFen)
    (htotal : amountWhere (fun _ => true) vs = c.ordinaryFen)
    (hvote : art84GroupPasses vs = false) :
    art87OrdinaryCondition assets c vs planFen = some true ↔
      (liquidate assets c).ordinaryFen ≤ planFen := by
  have hnoSec : vs.any (fun v => v.secured) = false := by
    rw [List.any_eq_false]
    intro v hv
    simp [hunsec v hv]
  have hnoZero : vs.any (fun v => v.claimFen == 0) = false := by
    rw [List.any_eq_false]
    intro v hv
    have hgt := hclaimPos v hv
    simp [Nat.ne_of_gt hgt]
  simp [art87OrdinaryCondition, Nat.ne_of_gt hpos, hnoSec, hnoZero, htotal, hvote]

/-- 该组未通过且清算可获正数时，等额达标，少一分即不达标。 -/
theorem art87_one_fen_boundary (assets : Nat) (c : ClaimClasses) (vs : List Voter)
    (hunsec : ∀ v ∈ vs, v.secured = false)
    (hclaimPos : ∀ v ∈ vs, 0 < v.claimFen)
    (htotal : amountWhere (fun _ => true) vs = c.ordinaryFen)
    (hvote : art84GroupPasses vs = false) (hfloor : 0 < (liquidate assets c).ordinaryFen) :
    let floorFen := (liquidate assets c).ordinaryFen
    art87OrdinaryCondition assets c vs floorFen = some true ∧
      art87OrdinaryCondition assets c vs (floorFen - 1) = some false := by
  have hcap := (liquidate_no_overpayment assets c).2.2.2.2
  have hpos : c.ordinaryFen ≠ 0 := by omega
  have hshort : ¬ (liquidate assets c).ordinaryFen ≤ (liquidate assets c).ordinaryFen - 1 := by omega
  have hnoSec : vs.any (fun v => v.secured) = false := by
    rw [List.any_eq_false]
    intro v hv
    simp [hunsec v hv]
  have hnoZero : vs.any (fun v => v.claimFen == 0) = false := by
    rw [List.any_eq_false]
    intro v hv
    have hgt := hclaimPos v hv
    simp [Nat.ne_of_gt hgt]
  simp [art87OrdinaryCondition, hpos, hnoSec, hnoZero, htotal, hvote, hshort]

/-- 清算下普通债权可得 0 分时，即使该组未通过且方案给付为 0，字面口径仍满足 `0% ≥ 0%`。 -/
theorem art87_zero_liquidation_floor (assets planFen : Nat) (c : ClaimClasses) (vs : List Voter)
    (hpos : 0 < c.ordinaryFen)
    (hunsec : ∀ v ∈ vs, v.secured = false)
    (hclaimPos : ∀ v ∈ vs, 0 < v.claimFen)
    (htotal : amountWhere (fun _ => true) vs = c.ordinaryFen)
    (hzero : (liquidate assets c).ordinaryFen = 0) :
    art87OrdinaryCondition assets c vs planFen = some true := by
  have hnoSec : vs.any (fun v => v.secured) = false := by
    rw [List.any_eq_false]
    intro v hv
    simp [hunsec v hv]
  have hnoZero : vs.any (fun v => v.claimFen == 0) = false := by
    rw [List.any_eq_false]
    intro v hv
    have hgt := hclaimPos v hv
    simp [Nat.ne_of_gt hgt]
  simp [art87OrdinaryCondition, Nat.ne_of_gt hpos, hnoSec, hnoZero, htotal, hzero]

/-- 该组依第84条通过时，即使方案给付低于清算基准，也满足第（三）项。 -/
theorem art87_assenting_group (assets planFen : Nat) (c : ClaimClasses) (vs : List Voter)
    (hpos : 0 < c.ordinaryFen)
    (hunsec : ∀ v ∈ vs, v.secured = false)
    (hclaimPos : ∀ v ∈ vs, 0 < v.claimFen)
    (htotal : amountWhere (fun _ => true) vs = c.ordinaryFen)
    (hvote : art84GroupPasses vs = true) :
    art87OrdinaryCondition assets c vs planFen = some true := by
  have hnoSec : vs.any (fun v => v.secured) = false := by
    rw [List.any_eq_false]
    intro v hv
    simp [hunsec v hv]
  have hnoZero : vs.any (fun v => v.claimFen == 0) = false := by
    rw [List.any_eq_false]
    intro v hv
    have hgt := hclaimPos v hv
    simp [Nat.ne_of_gt hgt]
  simp [art87OrdinaryCondition, Nat.ne_of_gt hpos, hnoSec, hnoZero, htotal, hvote]

/-! ### 第87条第2款第（一）（五）项：担保债权组与清偿顺序

第（二）项沿用 art87EmployeeTaxCondition。第（一）项输入已核定的担保债权，
每笔记录对应确定的特定财产；第（五）项核验各顺位间的清偿顺序。金额以分计。
-/

/-- 一笔已核定担保债权，及草案就其特定财产安排的给付。两项定性由审理者输入。 -/
structure SecuredPlanClaim where
  owedFen : Nat
  planFromCollateralFen : Nat
  delayCompensationFair : Bool
  securityUnimpaired : Bool
  deriving DecidableEq, Repr

/-- 每位债权人一行；同组多笔担保债权各自核验，在表决人数中只计一次。 -/
structure SecuredPlanRow where
  creditorId : Nat
  ballot : Option Bool
  claims : List SecuredPlanClaim
  deriving DecidableEq, Repr

def SecuredPlanRow.toVoter (r : SecuredPlanRow) : Voter :=
  { claimFen := (r.claims.map SecuredPlanClaim.owedFen).sum, secured := true,
    attends := r.ballot.isSome, votesYes := r.ballot == some true }

def securedPlanFullAndFair (rows : List SecuredPlanRow) : Bool :=
  rows.all (fun r => r.claims.all (fun q => q.owedFen ≤ q.planFromCollateralFen &&
      q.delayCompensationFair && q.securityUnimpaired))

private def validSecuredRows (rows : List SecuredPlanRow) : Bool :=
  decide (rows.map SecuredPlanRow.creditorId).Nodup &&
    rows.all (fun r => !r.claims.isEmpty && r.claims.all (fun q => 0 < q.owedFen))

/-- 担保债权组表决通过，或每笔均获全额并符合两项定性。空名册表示已核实无此类债权。 -/
def art87SecuredCondition (rows : List SecuredPlanRow) : Option Bool :=
  if validSecuredRows rows then
    some (art84GroupPasses (rows.map SecuredPlanRow.toVoter) || securedPlanFullAndFair rows)
  else none

theorem art87_secured_none_iff (rows : List SecuredPlanRow) :
    art87SecuredCondition rows = none ↔
      ¬ (rows.map SecuredPlanRow.creditorId).Nodup ∨
      ∃ r ∈ rows, r.claims = [] ∨ ∃ q ∈ r.claims, q.owedFen = 0 := by
  simp [art87SecuredCondition, validSecuredRows, Classical.not_and_iff_not_or_not, -not_and]

theorem art87_secured_dissent_value (rows : List SecuredPlanRow)
    (hvalid : (rows.map SecuredPlanRow.creditorId).Nodup ∧
      ∀ r ∈ rows, r.claims ≠ [] ∧ ∀ q ∈ r.claims, 0 < q.owedFen)
    (hvote : art84GroupPasses (rows.map SecuredPlanRow.toVoter) = false) :
    art87SecuredCondition rows = some (securedPlanFullAndFair rows) := by
  have hv : validSecuredRows rows = true := by simpa [validSecuredRows] using hvalid
  simp [art87SecuredCondition, hv, hvote]

theorem art87_secured_assenting_group (rows : List SecuredPlanRow)
    (hvalid : (rows.map SecuredPlanRow.creditorId).Nodup ∧
      ∀ r ∈ rows, r.claims ≠ [] ∧ ∀ q ∈ r.claims, 0 < q.owedFen)
    (hvote : art84GroupPasses (rows.map SecuredPlanRow.toVoter) = true) :
    art87SecuredCondition rows = some true := by
  have hv : validSecuredRows rows = true := by simpa [validSecuredRows] using hvalid
  simp [art87SecuredCondition, hv, hvote]

/-- 组未通过时，同一债权人其他担保物上的额外给付无法补足这笔债权的一分钱短付。 -/
theorem art87_secured_one_fen_boundary :
    let q : SecuredPlanClaim := ⟨1_000_000, 999_999, true, true⟩
    let assess := fun (claims : List SecuredPlanClaim) =>
      art87SecuredCondition [⟨1, some false, claims⟩]
    assess [q] = some false ∧
    assess [{q with planFromCollateralFen := 1_000_000}] = some true ∧
    assess [{q with planFromCollateralFen := 1_000_000, securityUnimpaired := false}] = some false ∧
    assess [q, {q with planFromCollateralFen := 1_000_001}] = some false := by
  decide

/--
第87条第2款第（五）项中“所规定的债权清偿顺序不违反本法第一百一十三条的规定”的
确定性部分：后一顺位只要受偿一分钱，其前各顺位必须已经按债权额足额清偿。
“公平对待同一表决组的成员”属个案裁量，以外部布尔输入表示，不由本谓词推断。
-/
abbrev planPriorityOk (claims : ClaimClasses) (plan : Distribution) : Prop :=
  (0 < plan.commonBenefitFen → claims.feesFen ≤ plan.feesFen) ∧
  (0 < plan.employeeFen → claims.feesFen ≤ plan.feesFen ∧
      claims.commonBenefitFen ≤ plan.commonBenefitFen) ∧
  (0 < plan.taxSocialFen → claims.feesFen ≤ plan.feesFen ∧
      claims.commonBenefitFen ≤ plan.commonBenefitFen ∧
      claims.employeeFen ≤ plan.employeeFen) ∧
  (0 < plan.ordinaryFen → claims.feesFen ≤ plan.feesFen ∧
      claims.commonBenefitFen ≤ plan.commonBenefitFen ∧
      claims.employeeFen ≤ plan.employeeFen ∧
      claims.taxSocialFen ≤ plan.taxSocialFen)

/-- 第（五）项判定：同组公平对待的外部定性与第113条顺序要求的合取。 -/
def art87PriorityCondition (claims : ClaimClasses) (plan : Distribution)
    (fairWithinClass : Bool) : Bool :=
  fairWithinClass && decide (planPriorityOk claims plan)

/-- 第（五）项的“公平对待”外部定性为否定时，本项必不成立。 -/
theorem art87_priority_rejects_unfair (claims : ClaimClasses) (plan : Distribution) :
    art87PriorityCondition claims plan false = false := by
  rfl

/-- 第113条顺序本身的正面性质：依第43条、第113条清算得出的分配不会违反该顺序。 -/
theorem liquidate_respects_113_priority (assets : Nat) (claims : ClaimClasses) :
    planPriorityOk claims (liquidate assets claims) := by
  unfold planPriorityOk
  constructor
  · intro h
    simp only [liquidate] at h ⊢
    omega
  constructor
  · intro h
    simp only [liquidate] at h ⊢
    omega
  constructor
  · intro h
    simp only [liquidate] at h ⊢
    omega
  · intro h
    simp only [liquidate] at h ⊢
    omega

/-- 依第113条清算得出的分配，在“公平对待”外部定性为肯定时满足第（五）项。 -/
theorem art87_priority_accepts_liquidation (assets : Nat) (claims : ClaimClasses) :
    art87PriorityCondition claims (liquidate assets claims) true = true := by
  unfold art87PriorityCondition
  change (true && decide (planPriorityOk claims (liquidate assets claims))) = true
  rw [Bool.true_and, decide_eq_true_eq]
  exact liquidate_respects_113_priority assets claims

/--
一分钱边界（第（五）项顺序部分）：破产费用债权 100 元、职工债权 200 元。
草案给普通债权 0.01 元时，职工债权已付清时，破产费用给付 100 元则顺序合规，仅给 99.99 元则不合规。
-/
theorem art87_priority_one_fen_boundary :
    let claims : ClaimClasses :=
      { feesFen := 10_000, commonBenefitFen := 0, employeeFen := 20_000
        taxSocialFen := 0, ordinaryFen := 50_000 }
    let compliant : Distribution :=
      { feesFen := 10_000, commonBenefitFen := 0, employeeFen := 20_000
        taxSocialFen := 0, ordinaryFen := 1 }
    let inverted : Distribution := { compliant with feesFen := 9_999 }
    art87PriorityCondition claims compliant true = true ∧
    art87PriorityCondition claims inverted true = false := by
  decide

/-! ## 六、第113条第3款：董事、监事和高级管理人员工资 -/

/-- 对照模型：将董事、监事和高级管理人员的月工资替换为企业职工平均工资。 -/
def execWageLiteralFen (months avgWageFen : Nat) : Nat := months * avgWageFen

/--
修法补丁模型（第113条第3款）：平均工资仅作为**上限**——
计入第113条第1款第（一）项顺位的数额为 `月数 × min(本人月工资, 职工月平均工资)`。
-/
def execWagePriorityFen (months wageFen avgWageFen : Nat) : Nat :=
  months * min wageFen avgWageFen

/-- 修法补丁模型：高出职工平均工资的部分不消灭，作为普通破产债权。 -/
def execWageOrdinaryFen (months wageFen avgWageFen : Nat) : Nat :=
  months * (wageFen - min wageFen avgWageFen)

/--
第113条第3款的字面替换对照：以企业职工平均工资替换低于平均的月工资时，
计算值严格大于实欠数额。普通欠薪能否按这一数额核定债权留待法学复核。
-/
theorem art113_exec_wage_literal_exceeds_actual_debt (months wageFen avgWageFen : Nat)
    (hm : 0 < months) (hlow : wageFen < avgWageFen) :
    months * wageFen < execWageLiteralFen months avgWageFen := by
  unfold execWageLiteralFen
  have h : months * (wageFen + 1) ≤ months * avgWageFen := Nat.mul_le_mul_left months hlow
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-- 普通欠薪的条件比较：实际欠薪 24,000 元，字面替换值 36,000 元，
按平均工资封顶的对照值 24,000 元。 -/
theorem art113_exec_wage_concrete_supervisor :
    6 * 400_000 = 2_400_000 ∧
    execWageLiteralFen 6 600_000 = 3_600_000 ∧
    execWagePriorityFen 6 400_000 600_000 = 2_400_000 ∧
    execWageOrdinaryFen 6 400_000 600_000 = 0 := by
  decide

/-- 补丁证明（一）：优先顺位数额永不超过实际欠薪。 -/
theorem exec_wage_patched_le_actual (months wageFen avgWageFen : Nat) :
    execWagePriorityFen months wageFen avgWageFen ≤ months * wageFen := by
  unfold execWagePriorityFen
  exact Nat.mul_le_mul_left months (Nat.min_le_left _ _)

/-- 补丁证明（二）：优先顺位部分 + 普通债权部分 = 实际欠薪（债权既不虚增也不消灭）。 -/
theorem exec_wage_patched_split_conserved (months wageFen avgWageFen : Nat) :
    execWagePriorityFen months wageFen avgWageFen + execWageOrdinaryFen months wageFen avgWageFen
      = months * wageFen := by
  unfold execWagePriorityFen execWageOrdinaryFen
  rw [← Nat.mul_add]
  congr 1
  omega

/-- 补丁证明（三）：工资不低于平均工资时，补丁口径的优先顺位数额与字面口径完全一致。 -/
theorem exec_wage_patched_eq_literal_when_high (months wageFen avgWageFen : Nat)
    (h : avgWageFen ≤ wageFen) :
    execWagePriorityFen months wageFen avgWageFen = execWageLiteralFen months avgWageFen := by
  unfold execWagePriorityFen execWageLiteralFen
  rw [Nat.min_eq_right h]

/-- 补丁证明（四）：优先顺位数额关于本人工资单调不减。 -/
theorem exec_wage_patched_monotone (months w₁ w₂ avgWageFen : Nat) (h : w₁ ≤ w₂) :
    execWagePriorityFen months w₁ avgWageFen ≤ execWagePriorityFen months w₂ avgWageFen := by
  unfold execWagePriorityFen
  apply Nat.mul_le_mul_left
  omega

/-! ## 七、第31条、第32条：撤销权临界期以“受理日”为锚 -/

/--
临界期判断（日期以日序号表示）：行为发生在人民法院受理破产申请之前，
且距受理日不超过 `windowDays` 日。第31条的“一年内”、第32条的“六个月内”
均以**受理破产申请**之日而非**提出破产申请**之日向前回溯。
-/
def withinAvoidanceWindow (windowDays actDay acceptDay : Nat) : Bool :=
  decide (actDay ≤ acceptDay) && decide (acceptDay - actDay ≤ windowDays)

/-- 受理越晚，行为越容易落到临界期之外：可撤销性关于受理日只会丧失、不会恢复。 -/
theorem avoidance_window_antitone_in_acceptance (w actDay d₁ d₂ : Nat)
    (hact : actDay ≤ d₁) (h : d₁ ≤ d₂) (hin : withinAvoidanceWindow w actDay d₂ = true) :
    withinAvoidanceWindow w actDay d₁ = true := by
  simp only [withinAvoidanceWindow, Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
  omega

/--
**发现（第31条、第32条临界期的受理日依赖）**：对任意临界期长度 `w` 与任意在申请日仍处于
临界期内的行为，只要受理裁定比申请日晚 `w - (applyDay - actDay) + 1` 日作出，
该行为即落到临界期之外。距临界期届满越近的行为，所需的拖延越短。
-/
theorem avoidance_lost_by_acceptance_delay (w actDay applyDay : Nat)
    (h1 : actDay ≤ applyDay) (h2 : applyDay - actDay ≤ w) :
    withinAvoidanceWindow w actDay applyDay = true ∧
    withinAvoidanceWindow w actDay (applyDay + (w - (applyDay - actDay)) + 1) = false := by
  constructor
  · simp only [withinAvoidanceWindow, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp only [withinAvoidanceWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

/--
具体算例（第31条，一年按 365 日计）：债务人于第 0 日无偿转让财产，第 350 日债权人提出破产申请。
- 人民法院于第 360 日裁定受理：距行为 360 日，可撤销；
- 人民法院于第 370 日裁定受理：距行为 370 日，不可依第31条撤销。
同一行为、同一申请日，受理裁定相差 10 日，结论相反。
-/
theorem art31_window_concrete_acceptance_delay :
    withinAvoidanceWindow 365 0 360 = true ∧
    withinAvoidanceWindow 365 0 370 = false := by
  decide

/-- 修法补丁模型：临界期自**提出破产申请之日**向前回溯，并连续延伸至**受理破产申请之日**（不留审查期空白）。 -/
def withinAvoidanceWindowPatched (windowDays actDay applyDay acceptDay : Nat) : Bool :=
  decide (actDay ≤ acceptDay) &&
  (decide (applyDay ≤ actDay) || decide (applyDay - actDay ≤ windowDays))

/-- 补丁证明（一）：对提出破产申请前发生的行为，以申请日为起算锚点后，只要该申请最终获受理，可撤销性与受理裁定作出的迟早无关。 -/
theorem avoidance_patched_independent_of_acceptance (w actDay applyDay accept₁ accept₂ : Nat)
    (hact : actDay ≤ applyDay) (h1 : applyDay ≤ accept₁) (h2 : applyDay ≤ accept₂) :
    withinAvoidanceWindowPatched w actDay applyDay accept₁ =
    withinAvoidanceWindowPatched w actDay applyDay accept₂ := by
  have ha1 : actDay ≤ accept₁ := Nat.le_trans hact h1
  have ha2 : actDay ≤ accept₂ := Nat.le_trans hact h2
  simp [withinAvoidanceWindowPatched, ha1, ha2]

/-- 补丁证明（二）：在提出破产申请后至人民法院受理破产申请的审查期间（`applyDay ≤ actDay ≤ acceptDay`）发生的行为均落入可撤销窗口，不出现空白。 -/
theorem avoidance_patched_covers_review_period (w actDay applyDay acceptDay : Nat)
    (h1 : applyDay ≤ actDay) (h2 : actDay ≤ acceptDay) :
    withinAvoidanceWindowPatched w actDay applyDay acceptDay = true := by
  simp [withinAvoidanceWindowPatched, h1, h2]

/-! ## 破产法规定（二）第10、24条与未结案件过渡规定第15条 -/

/-- 第10条所列转入路径与已经核实的程序日期。 -/
inductive BankruptcyEntry where
  | direct
  | afterAdministrativeRevocation (revocationDay : Nat)
  | afterCourtLiquidation (liquidationAcceptanceDay : Nat)
  deriving DecidableEq

/-- 第31、32条通常以破产申请受理日为参照；第10条为两种转入程序另定参照日。 -/
def avoidanceAnchor (entry : BankruptcyEntry) (bankruptcyAcceptanceDay : Nat) : Option Nat :=
  let day := match entry with
    | .direct => bankruptcyAcceptanceDay
    | .afterAdministrativeRevocation d | .afterCourtLiquidation d => d
  if day ≤ bankruptcyAcceptanceDay then some day else none

/-- 对参照日前的行为检查回溯窗口。当天及其后的行为不在本函数范围内。
windowDays 是以核定日历计算的一年或六个月的日序差。 -/
def transferredAvoidanceWindow (entry : BankruptcyEntry) (accepted actDay windowDays : Nat) :
    Option Bool := do
  let anchor ← avoidanceAnchor entry accepted
  if actDay < anchor then some (withinAvoidanceWindow windowDays actDay anchor) else none

theorem art10_anchors (accepted d : Nat) :
    avoidanceAnchor .direct accepted = some accepted ∧
    avoidanceAnchor (.afterAdministrativeRevocation d) accepted =
      (if d ≤ accepted then some d else none) ∧
    avoidanceAnchor (.afterCourtLiquidation d) accepted =
      (if d ≤ accepted then some d else none) := by simp [avoidanceAnchor]

theorem art10_window_iff (entry : BankruptcyEntry) (accepted actDay days anchor : Nat)
    (h : avoidanceAnchor entry accepted = some anchor) :
    transferredAvoidanceWindow entry accepted actDay days = some true ↔
      actDay < anchor ∧ anchor - actDay ≤ days := by
  by_cases hb : actDay < anchor
  · simp [transferredAvoidanceWindow, h, hb, withinAvoidanceWindow, Nat.le_of_lt hb]
  · simp [transferredAvoidanceWindow, h, hb]

theorem art10_window_none_iff (entry : BankruptcyEntry) (accepted actDay days : Nat) :
    transferredAvoidanceWindow entry accepted actDay days = none ↔
      avoidanceAnchor entry accepted = none ∨
      ∃ anchor, avoidanceAnchor entry accepted = some anchor ∧ anchor ≤ actDay := by
  cases h : avoidanceAnchor entry accepted with
  | none => simp [transferredAvoidanceWindow, h]
  | some anchor =>
    by_cases hb : actDay < anchor <;> simp [transferredAvoidanceWindow, h, hb] <;> omega

/-- 第24条第3款：区分本案已经认定和实际返还的非正常收入类别。 -/
inductive ExecutiveClaimBasis where
  | returnedPerformanceBonus
  | returnedOtherAbnormalIncome
  | returnedWagesDuringGeneralArrears
  | unrelatedClaim
  deriving DecidableEq

structure ReturnedIncomeRanking where
  wagePriorityFen : Nat
  eligibleAsOrdinaryFen : Nat
  deriving DecidableEq, Repr

/-- returned 为因返还形成的债权额。第1款第2项的工资性收入在已核实工资基准范围内
按主法第113条第3款与第24条第3款分列。低于平均工资基准的情形留待单独解释。
eligibleAsOrdinaryFen 表示可以作为普通破产债权清偿的部分，不计算实际分配额。 -/
def returnedExecutiveRanking (basis : ExecutiveClaimBasis) (returned months avgWage : Nat) :
    Option ReturnedIncomeRanking :=
  match basis with
  | .returnedPerformanceBonus | .returnedOtherAbnormalIncome => some ⟨0, returned⟩
  | .returnedWagesDuringGeneralArrears =>
    let reference := execWageLiteralFen months avgWage
    if reference ≤ returned then some ⟨reference, returned - reference⟩ else none
  | .unrelatedClaim => none

theorem art24_returned_wages_iff (r m a : Nat) (out : ReturnedIncomeRanking) :
    returnedExecutiveRanking .returnedWagesDuringGeneralArrears r m a = some out ↔
      execWageLiteralFen m a ≤ r ∧ out = ⟨execWageLiteralFen m a, r - execWageLiteralFen m a⟩ := by
  by_cases h : execWageLiteralFen m a ≤ r <;> simp [returnedExecutiveRanking, h, eq_comm]

theorem art24_returned_wages_conserve (r m a : Nat) (out : ReturnedIncomeRanking)
    (h : returnedExecutiveRanking .returnedWagesDuringGeneralArrears r m a = some out) :
    out.wagePriorityFen + out.eligibleAsOrdinaryFen = r := by
  rcases (art24_returned_wages_iff r m a out).mp h with ⟨hle, rfl⟩
  simp only
  omega

theorem art24_other_bases (r m a : Nat) :
    returnedExecutiveRanking .returnedPerformanceBonus r m a = some ⟨0, r⟩ ∧
    returnedExecutiveRanking .returnedOtherAbnormalIncome r m a = some ⟨0, r⟩ ∧
    returnedExecutiveRanking .unrelatedClaim r m a = none := ⟨rfl, rfl, rfl⟩

theorem art24_none_iff (basis : ExecutiveClaimBasis) (r m a : Nat) :
    returnedExecutiveRanking basis r m a = none ↔ basis = .unrelatedClaim ∨
      (basis = .returnedWagesDuringGeneralArrears ∧ r < execWageLiteralFen m a) := by
  cases basis <;> simp [returnedExecutiveRanking] <;> omega

/-- 过渡规定的案件在主法施行前受理、施行时尚未审结。此处只定位应当调整工资的案件
及主法参照基数；案件状态、所欠董监高工资、核定月份与企业职工平均工资由外部认定。 -/
def pendingCaseWageReference (acceptedBefore pendingAtEffective executiveWages : Bool)
    (months avgWage : Nat) : Option Nat :=
  if acceptedBefore && pendingAtEffective && executiveWages then
    some (execWageLiteralFen months avgWage)
  else none

theorem art15_scope_iff (before pending executive : Bool) (m a reference : Nat) :
    pendingCaseWageReference before pending executive m a = some reference ↔
      before = true ∧ pending = true ∧ executive = true ∧ reference = execWageLiteralFen m a := by
  cases before <;> cases pending <;> cases executive <;> simp [pendingCaseWageReference, eq_comm]

/-- Keep ordinary arrears distinct from a claim created by an actual return under Article 24. -/
inductive ExecutiveWageClaim where
  | ordinaryArrears (months wageFen averageFen : Nat)
  | returnedUnderArticle24 (basis : ExecutiveClaimBasis) (returnedFen months averageFen : Nat)
  | sourceUnverified
  deriving DecidableEq

inductive ExecutiveWageReview where
  | ordinaryArrearsUnderReview (actualArrearsFen literalReplacementFen : Nat)
  | article24Ranking (ranking : ReturnedIncomeRanking)
  | unresolved
  deriving DecidableEq, Repr

/-- A confirmed ranking requires a verified Article 24 return and its applicable facts. -/
def reviewExecutiveWageClaim : ExecutiveWageClaim → ExecutiveWageReview
  | .ordinaryArrears months wage average =>
    .ordinaryArrearsUnderReview (months * wage) (execWageLiteralFen months average)
  | .returnedUnderArticle24 basis returned months average =>
    match returnedExecutiveRanking basis returned months average with
    | some ranking => .article24Ranking ranking
    | none => .unresolved
  | .sourceUnverified => .unresolved

theorem ordinary_arrears_remain_under_review (months wage average : Nat) :
    reviewExecutiveWageClaim (.ordinaryArrears months wage average) =
      .ordinaryArrearsUnderReview (months * wage) (execWageLiteralFen months average) := rfl

theorem reviewed_returned_wages_iff (returned months average : Nat)
    (ranking : ReturnedIncomeRanking) :
    reviewExecutiveWageClaim (.returnedUnderArticle24 .returnedWagesDuringGeneralArrears
        returned months average) = .article24Ranking ranking ↔
      returnedExecutiveRanking .returnedWagesDuringGeneralArrears returned months average =
        some ranking := by
  cases h : returnedExecutiveRanking .returnedWagesDuringGeneralArrears returned months average <;>
    simp [reviewExecutiveWageClaim, h]

theorem executive_wage_same_values_distinct_claims :
    reviewExecutiveWageClaim (.ordinaryArrears 6 400000 600000) =
        .ordinaryArrearsUnderReview 2400000 3600000 ∧
    reviewExecutiveWageClaim (.returnedUnderArticle24
        .returnedWagesDuringGeneralArrears 2400000 6 600000) = .unresolved ∧
    reviewExecutiveWageClaim (.returnedUnderArticle24
        .returnedWagesDuringGeneralArrears 4500000 6 600000) =
        .article24Ranking ⟨3600000, 900000⟩ := by
  decide


end CnLaw.Semantics.Bankruptcy
