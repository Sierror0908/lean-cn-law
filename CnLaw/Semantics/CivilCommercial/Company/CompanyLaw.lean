import CnLaw.Kernel.Basic
import CnLaw.Kernel.Interpretation

/-!
# CnLaw.Semantics.CompanyLaw — 《中华人民共和国公司法》（2023年修订）语义模型核验与补丁定理

基于国家法律法规数据库现行逐字文本（2023年12月29日第十四届全国人大常委会第七次会议第二次修订，
2024年7月1日起施行，全法共 266 条）：
- **方法论边界**：本模块在 Lean 4 内核中证明的是**在明确假设条件下的形式化模型性质**，而非对司法机关在具体个案中如何行使目的解释或行政裁量作出实然断言。
- **算术精度边界**：所有法定比例阈值均采用**精确整数交叉相乘**比较（零除法、零舍入误差）；涉及按“分”（`1 元 = 100 分`）实际支付或分配时，显式建模整除取整、余数分配规则与尾差界限。
- **第一部分（第1–3节）**证明三项制度模型正面性质：
  1. 第214条第3款：法定公积金转增注册资本 25% 留存底线与任意有限轮次（`List Nat`）抗分拆不变式；
  2. 第142条第3款、第213条：无面额股计入注册资本与资本公积金守恒；
  3. 第236条第2款、第237条：公司非破产清算分配顺位守恒、严格优先与资不抵债转破产分流条件。
- **第二部分（第4–10节）**形式化核验 1 项排期模型观察（不计入缺陷表）与 6 项入库条文边界及备选补丁性质：
  - 排期模型观察（第115条第1款与第159条第2款，未证成为立法瑕疵，不计入缺陷统计）；
  - 2 项 `legislativeDefect`（第265条第（二）项严格字面 50% 漏空、第252条法定罚款区间潜在倒挂）；
  - 3 项原登记 `interpretiveGap`（第52条第2款+第66条第3款见第12节法学复核勘误：减资表决分母已有国市监注发〔2026〕5号登记规范回应，现列为 `underReview`，保留按分最大余数法精确补缴分析；第15条第3款特定回避场景与联动《担保制度解释》第10条空白；第152条第1款普通股股本数量占比静态累计与动态滚雪球稀释对照）；
  - 1 项 `constructiveLeave`（第116条第2、3款限定前提下无最低出席门槛 vs 第103条成立大会）。
- **第11节**核验减资议案依第116条第3款和第146条第1款应同时满足的两场表决门槛。
- **第12节**基于 `CnLaw.Interpretation` 多解释内核，对照第52、58、65、66条与国市监注发〔2026〕5号登记规范（2026年5月1日起施行），区分表决权权重与注册资本、施行日前后及章程另有规定，验证失权减资表决单分支反例不构成现行跨解释稳健僵局。
-/

namespace CnLaw.Semantics.CompanyLaw

/-! ## 一、第214条第3款：法定公积金转增注册资本 25% 留存底线与任意有限轮次抗分拆不变式 -/

/--
第214条第3款：“法定公积金转为增加注册资本时，所留存的该项公积金不得少于转增前公司注册资本的百分之二十五。”
以精确整数交叉相乘检验：`convert ≤ reserve ∧ 4 * (reserve - convert) ≥ capital`。
-/
def reserveConversionValid (capital reserve convert : Nat) : Bool :=
  decide (convert ≤ reserve) && decide (4 * (reserve - convert) ≥ capital)

/-- 多轮依次转增的合法性检查：每轮以前一轮转增后的新注册资本与剩余法定公积金为基准。 -/
def reserveConversionRoundsValid (capital reserve : Nat) : List Nat → Bool
  | [] => true
  | k :: ks =>
    reserveConversionValid capital reserve k &&
    reserveConversionRoundsValid (capital + k) (reserve - k) ks

/-- 不变式（一）：合法转增前后，注册资本与法定公积金之和（股东权益内部结构）严格守恒。 -/
theorem art214_conversion_equity_conserved (capital reserve convert : Nat)
    (h : reserveConversionValid capital reserve convert = true) :
    (capital + convert) + (reserve - convert) = capital + reserve := by
  simp only [reserveConversionValid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- 不变式（二）：单次合法转增额满足 `capital + 4 * convert ≤ 4 * reserve`。 -/
theorem art214_max_conversion_bound (capital reserve convert : Nat)
    (h : reserveConversionValid capital reserve convert = true) :
    capital + 4 * convert ≤ 4 * reserve := by
  simp only [reserveConversionValid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- 不变式（三，两轮对照）：连续两轮合法转增总和满足原基准条件，且上限进一步收紧 `k₁`。 -/
theorem art214_splitting_cannot_exceed_single_round (capital reserve k₁ k₂ : Nat)
    (h1 : reserveConversionValid capital reserve k₁ = true)
    (h2 : reserveConversionValid (capital + k₁) (reserve - k₁) k₂ = true) :
    reserveConversionValid capital reserve (k₁ + k₂) = true ∧
    capital + k₁ + 4 * (k₁ + k₂) ≤ 4 * reserve := by
  simp only [reserveConversionValid, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  omega

/--
不变式（四，任意有限轮次归纳）：对任意非空有限轮次转增序列 `ks : List Nat`（`ks ≠ []`），只要每一轮都符合第214条第3款，
其累计转增总额 `ks.sum` 必在初始基准 `(capital, reserve)` 下同样合法（无法通过任意次拆分突破 25% 留存底线）。
-/
theorem art214_arbitrary_rounds_cannot_exceed_single_round (capital reserve : Nat) (ks : List Nat)
    (hne : ks ≠ [])
    (h : reserveConversionRoundsValid capital reserve ks = true) :
    reserveConversionValid capital reserve ks.sum = true := by
  induction ks generalizing capital reserve with
  | nil => contradiction
  | cons k ks ih =>
    simp only [reserveConversionRoundsValid, Bool.and_eq_true] at h
    cases ks with
    | nil =>
      simpa using h.1
    | cons k₂ ks' =>
      have hk := h.1
      have hrest := ih (capital + k) (reserve - k) (by simp) h.2
      rw [reserveConversionValid, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hk hrest ⊢
      rw [List.sum_cons, ← Nat.sub_sub]
      omega

/-- 任意非空有限轮次合法转增后，注册资本与法定公积金总额同样严格守恒。 -/
theorem art214_arbitrary_rounds_equity_conserved (capital reserve : Nat) (ks : List Nat)
    (hne : ks ≠ [])
    (h : reserveConversionRoundsValid capital reserve ks = true) :
    (capital + ks.sum) + (reserve - ks.sum) = capital + reserve := by
  have hsum := art214_arbitrary_rounds_cannot_exceed_single_round capital reserve ks hne h
  exact art214_conversion_equity_conserved capital reserve ks.sum hsum

/-! ## 二、第142条第3款、第213条：无面额股计入注册资本与资本公积金守恒 -/

/--
第142条第3款：“采用无面额股的，应当将发行股份所得股款的二分之一以上计入注册资本。”
第213条：“……发行无面额股所得股款未计入注册资本的金额……应当列为公司资本公积金。”
-/
def noParSplitValid (proceeds capitalPart : Nat) : Bool :=
  decide (capitalPart ≤ proceeds) && decide (2 * capitalPart ≥ proceeds)

def noParCapitalReserve (proceeds capitalPart : Nat) : Nat :=
  proceeds - capitalPart

/-- 不变式：无面额股所得股款在注册资本与资本公积金之间严格守恒，且资本公积金部分永不超过总股款的二分之一。 -/
theorem art142_no_par_conserved (proceeds capitalPart : Nat)
    (h : noParSplitValid proceeds capitalPart = true) :
    capitalPart + noParCapitalReserve proceeds capitalPart = proceeds ∧
    2 * noParCapitalReserve proceeds capitalPart ≤ proceeds := by
  simp only [noParSplitValid, noParCapitalReserve, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-! ## 三、第236条第2款、第237条：公司非破产清算分配顺位守恒与资不抵债转破产分流 -/

structure LiquidationClaims where
  feesFen : Nat
  employeeFen : Nat
  taxFen : Nat
  debtFen : Nat
  deriving DecidableEq, Repr

def LiquidationClaims.totalFen (c : LiquidationClaims) : Nat :=
  c.feesFen + c.employeeFen + c.taxFen + c.debtFen

structure LiquidationDist where
  feesFen : Nat
  employeeFen : Nat
  taxFen : Nat
  debtFen : Nat
  shareholderResidualFen : Nat
  deriving DecidableEq, Repr

/-- 第237条第1款分流判据：公司财产不足清偿全部费用与债务时，应当依法向人民法院申请破产清算。 -/
def art237MustApplyBankruptcy (assetsFen : Nat) (c : LiquidationClaims) : Bool :=
  decide (assetsFen < c.totalFen)

/-- 第236条第2款：依次支付清算费用、职工工资/社保/法定补偿金、所欠税款、公司债务，剩余财产分配给股东。 -/
def liquidateCompany (assetsFen : Nat) (c : LiquidationClaims) : LiquidationDist :=
  let pFees := min assetsFen c.feesFen
  let r1 := assetsFen - pFees
  let pEmp := min r1 c.employeeFen
  let r2 := r1 - pEmp
  let pTax := min r2 c.taxFen
  let r3 := r2 - pTax
  let pDebt := min r3 c.debtFen
  let r4 := r3 - pDebt
  { feesFen := pFees
    employeeFen := pEmp
    taxFen := pTax
    debtFen := pDebt
    shareholderResidualFen := r4 }

/-- 不变式（一）：分配给各顺位权利人及股东的金额之和恒等于公司可分配财产总额。 -/
theorem art236_liquidation_conserved (assetsFen : Nat) (c : LiquidationClaims) :
    let d := liquidateCompany assetsFen c
    d.feesFen + d.employeeFen + d.taxFen + d.debtFen + d.shareholderResidualFen = assetsFen := by
  dsimp [liquidateCompany]
  omega

/-- 不变式（二，严格优先）：只要股东分得哪怕 1 分钱剩余财产，所有清算费用、职工、税款与公司债务必已获得全额清偿。 -/
theorem art236_shareholders_paid_implies_all_creditors_full
    (assetsFen : Nat) (c : LiquidationClaims)
    (h : (liquidateCompany assetsFen c).shareholderResidualFen > 0) :
    let d := liquidateCompany assetsFen c
    d.feesFen = c.feesFen ∧
    d.employeeFen = c.employeeFen ∧
    d.taxFen = c.taxFen ∧
    d.debtFen = c.debtFen := by
  dsimp [liquidateCompany] at h ⊢
  omega

/-- 不变式（三，足额清偿分支）：当未触发第237条资不抵债情形时，全部在先权利全额受偿，股东分配精确余额。 -/
theorem art236_solvent_liquidation_full_payment
    (assetsFen : Nat) (c : LiquidationClaims)
    (hsol : art237MustApplyBankruptcy assetsFen c = false) :
    let d := liquidateCompany assetsFen c
    d.feesFen = c.feesFen ∧
    d.employeeFen = c.employeeFen ∧
    d.taxFen = c.taxFen ∧
    d.debtFen = c.debtFen ∧
    d.shareholderResidualFen = assetsFen - c.totalFen := by
  rw [art237MustApplyBankruptcy, decide_eq_false_iff_not] at hsol
  dsimp [liquidateCompany, LiquidationClaims.totalFen] at hsol ⊢
  omega

/-- 不变式（四，第237条分流）：当公司财产不足以清偿全部费用与债务时，股东剩余财产恒为 0，应依法转入破产清算程序。 -/
theorem art237_insolvent_leaves_zero_for_shareholders
    (assetsFen : Nat) (c : LiquidationClaims)
    (hinsol : art237MustApplyBankruptcy assetsFen c = true) :
    (liquidateCompany assetsFen c).shareholderResidualFen = 0 := by
  rw [art237MustApplyBankruptcy, decide_eq_true_eq] at hinsol
  dsimp [liquidateCompany, LiquidationClaims.totalFen] at hinsol ⊢
  omega

/-! ## 四、发现一【立法技术瑕疵】：第265条第（二）项“控股股东”严格字面模型在 50% 处的漏空 -/

/--
2023年《公司法》第265条第（二）项**严格字面口径模型**：
前段“超过百分之五十”（`2 * share > total`），后段“虽然低于百分之五十”（`2 * share < total`）。
注：本模型刻画的是严格文义结构；司法实务中法院仍可能通过目的解释、体系解释填补 50% 边界，但条文自身存在明确字面漏洞。
-/
def isControllingLiteral (share total : Nat) (hasMajorInfluence : Bool) : Bool :=
  decide (total > 0) &&
  (decide (2 * share > total) || (decide (2 * share < total) && hasMajorInfluence))

/-- 2018年《公司法》第216条第（二）项（“百分之五十以上”与“不足百分之五十”）作历史对照。 -/
def isControlling2018 (share total : Nat) (hasMajorInfluence : Bool) : Bool :=
  decide (total > 0) &&
  (decide (2 * share ≥ total) || (decide (2 * share < total) && hasMajorInfluence))

/-- 漏洞证明（一）：在严格字面模型下，只要持股恰好等于 50%（`share = k, total = 2 * k`），无论表决权影响多重大均落空为 `false`。 -/
theorem art265_exact_half_excluded (k : Nat) (_hk : k > 0) :
    isControllingLiteral k (2 * k) true = false := by
  simp only [isControllingLiteral, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  right
  omega

/--
漏洞证明（二，非单调点漏空）：在严格字面模型下，对具有重大表决权影响的股东，
持股 49% 为控股股东，增持 1% 至恰好 50% 反而丧失控股股东地位，再增持 1% 至 51% 又恢复。
-/
theorem art265_non_monotone_at_half :
    isControllingLiteral 49 100 true = true ∧
    isControllingLiteral 50 100 true = false ∧
    isControllingLiteral 51 100 true = true := by
  decide

/-- 历史对照：2018年旧法第216条第（二）项在恰好 50% 处直接落入前段“百分之五十以上”，不存在漏空。 -/
theorem art265_2018_had_no_half_gap (k : Nat) (hk : k > 0) :
    isControlling2018 k (2 * k) true = true ∧
    isControlling2018 k (2 * k) false = true := by
  simp only [isControlling2018, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- 修法补丁模型：将后段“虽然低于百分之五十”修改为“虽然不超过百分之五十”（即 `2 * share ≤ total`）。 -/
def isControllingPatched (share total : Nat) (hasMajorInfluence : Bool) : Bool :=
  decide (total > 0) &&
  (decide (2 * share > total) || (decide (2 * share ≤ total) && hasMajorInfluence))

/-- 补丁证明（一，全局单调）：在表决权影响力不变时，持股比例越高越不会丧失“控股股东”资格。 -/
theorem art265_patched_monotone (s₁ s₂ total : Nat) (inf : Bool)
    (hle : s₁ ≤ s₂) (h1 : isControllingPatched s₁ total inf = true) :
    isControllingPatched s₂ total inf = true := by
  simp only [isControllingPatched, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
  rcases h1 with ⟨ht, hcore⟩
  refine ⟨ht, ?_⟩
  rcases hcore with hgt | ⟨hle1, hinf⟩
  · left; omega
  · by_cases hgt2 : 2 * s₂ > total
    · left; exact hgt2
    · right; exact ⟨by omega, hinf⟩

/-- 补丁证明（二）：恰好 50% 时若对股东会决议足以产生重大影响则构成控股股东，否则不构成。 -/
theorem art265_patched_exact_half_semantics (k : Nat) (hk : k > 0) :
    isControllingPatched k (2 * k) true = true ∧
    isControllingPatched k (2 * k) false = false := by
  simp [isControllingPatched, hk]

/-- 补丁证明（三，零回归）：在除恰好 50% 之外的一切持股比例上，补丁与现行条文完全等价。 -/
theorem art265_patched_agrees_away_from_half (share total : Nat) (inf : Bool)
    (hne : 2 * share ≠ total) :
    isControllingPatched share total inf = isControllingLiteral share total inf := by
  by_cases hgt : 2 * share > total
  · simp [isControllingPatched, isControllingLiteral, hgt]
  · have hlt : 2 * share < total := by omega
    have hle : 2 * share ≤ total := by omega
    simp [isControllingPatched, isControllingLiteral, hgt, hlt, hle]

/-! ## 五、发现二【立法技术瑕疵】：第252条法定罚款区间潜在倒挂（精确整数交叉相乘） -/

/--
第252条：“公司的发起人、股东虚假出资，未交付或者未按期交付作为出资的货币或者非货币财产的，
由公司登记机关责令改正，可以处以五万元以上二十万元以下的罚款；
情节严重的，处以虚假出资或者未出资金额百分之五以上百分之十五以下的罚款……”
注：一般情形采用授权词“可以”，且小额未出资在执法中是否构成“情节严重”属行政裁量；本节证明的是**法定罚款区间本身在数学上的潜在倒挂关系**。
-/
def art252GeneralMinFen : Nat := 5_000_000   -- 5 万元
def art252GeneralMaxFen : Nat := 20_000_000  -- 20 万元

/-- 一般情形（若决定科处罚款）法定罚款区间：`5 万元 ≤ fineFen ≤ 20 万元`。 -/
def art252OrdinaryFineValid (fineFen : Nat) : Prop :=
  art252GeneralMinFen ≤ fineFen ∧ fineFen ≤ art252GeneralMaxFen

/-- 情节严重法定罚款区间（精确整数交叉相乘，零除法零舍入）：`5% * unpaidFen ≤ fineFen ≤ 15% * unpaidFen`。 -/
def art252SeriousFineValid (unpaidFen fineFen : Nat) : Prop :=
  5 * unpaidFen ≤ 100 * fineFen ∧ 100 * fineFen ≤ 15 * unpaidFen

/-- 按“分”离散支付时的精确合法上下界：下限向上取整 `(5 * u + 99) / 100`，上限向下取整 `(15 * u) / 100`。 -/
def art252SeriousMinCeilFen (unpaidFen : Nat) : Nat := (5 * unpaidFen + 99) / 100
def art252SeriousMaxFloorFen (unpaidFen : Nat) : Nat := (15 * unpaidFen) / 100

/-- 离散取整等价定理：整数“分”罚款落入精确 5%–15% 区间，当且仅当其介于向上取整下限与向下取整上限之间。 -/
theorem art252_discrete_bounds_iff (unpaidFen fineFen : Nat) :
    art252SeriousFineValid unpaidFen fineFen ↔
    art252SeriousMinCeilFen unpaidFen ≤ fineFen ∧ fineFen ≤ art252SeriousMaxFloorFen unpaidFen := by
  unfold art252SeriousFineValid art252SeriousMinCeilFen art252SeriousMaxFloorFen
  omega

/-- 漏洞证明（一，法定区间完全倒挂）：当未出资金额低于 `333,333.34` 元时，情节严重区间内的任何合法罚款都严格低于一般情形区间内的任何合法罚款。 -/
theorem art252_disjoint_penalty_inversion (unpaidFen fSerious fOrdinary : Nat)
    (h : 15 * unpaidFen < 100 * art252GeneralMinFen)
    (hs : art252SeriousFineValid unpaidFen fSerious)
    (ho : art252OrdinaryFineValid fOrdinary) :
    fSerious < fOrdinary := by
  unfold art252SeriousFineValid art252OrdinaryFineValid art252GeneralMinFen at *
  omega

/-- 漏洞证明（二，上限倒挂）：当未出资金额低于 `1,333,333.34` 元时，情节严重区间内的任何合法罚款都严格低于一般情形法定最高罚款（20 万元）。 -/
theorem art252_ceiling_inversion (unpaidFen fSerious : Nat)
    (h : 15 * unpaidFen < 100 * art252GeneralMaxFen)
    (hs : art252SeriousFineValid unpaidFen fSerious) :
    fSerious < art252GeneralMaxFen := by
  unfold art252SeriousFineValid art252GeneralMaxFen at *
  omega

/-- 具体算例（含 10 万元、100 万元倒挂及 101 分向上取整精确检验）。 -/
theorem art252_concrete_inversion :
    art252SeriousMaxFloorFen 10_000_000 = 1_500_000 ∧
    art252SeriousMaxFloorFen 10_000_000 < art252GeneralMinFen ∧
    art252SeriousMaxFloorFen 100_000_000 = 15_000_000 ∧
    art252SeriousMaxFloorFen 100_000_000 < art252GeneralMaxFen ∧
    art252SeriousMinCeilFen 101 = 6 ∧
    ¬ art252SeriousFineValid 101 5 ∧
    art252SeriousFineValid 101 6 := by
  unfold art252SeriousMaxFloorFen art252GeneralMinFen art252GeneralMaxFen
    art252SeriousMinCeilFen art252SeriousFineValid
  omega

/--
政策备选补丁模型（示例，具体定额幅度属立法政策裁量，不由数学唯一决定）：
将“情节严重”幅度设为 `[max(20万元, 5% u), max(60万元, 15% u)]`（精确交叉相乘表达），
在 400 万元处与现行 5%–15% 比例区间平滑衔接。
-/
def art252SeriousFinePatchedValid (unpaidFen fineFen : Nat) : Prop :=
  art252GeneralMaxFen ≤ fineFen ∧
  5 * unpaidFen ≤ 100 * fineFen ∧
  (fineFen ≤ 60_000_000 ∨ 100 * fineFen ≤ 15 * unpaidFen)

/-- 补丁证明（一）：在示例补丁区间下，情节严重时的任意合法罚款均不低于一般情形的任意合法罚款（彻底消除区间倒挂）。 -/
theorem art252_patched_no_inversion (u fSerious fOrdinary : Nat)
    (hs : art252SeriousFinePatchedValid u fSerious)
    (ho : art252OrdinaryFineValid fOrdinary) :
    fOrdinary ≤ fSerious := by
  unfold art252SeriousFinePatchedValid art252OrdinaryFineValid at *
  omega

/-- 补丁证明（二）：对任意未出资金额 `u`，补丁区间始终非空（至少存在 `max 20万元 ((5u+99)/100)` 这一合法罚款额）。 -/
theorem art252_patched_nonempty (u : Nat) :
    ∃ f, art252SeriousFinePatchedValid u f := by
  refine ⟨max art252GeneralMaxFen (art252SeriousMinCeilFen u), ?_⟩
  unfold art252SeriousFinePatchedValid art252GeneralMaxFen art252SeriousMinCeilFen
  omega

/-- 补丁证明（三）：当未出资金额达到 400 万元及以上时，补丁区间与现行 5%–15% 精确比例区间完全等价。 -/
theorem art252_patched_iff_original_above_4m (u f : Nat) (h : u ≥ 400_000_000) :
    art252SeriousFinePatchedValid u f ↔ art252SeriousFineValid u f := by
  unfold art252SeriousFinePatchedValid art252SeriousFineValid art252GeneralMaxFen
  omega

/-! ## 六、排期模型观察（不计入缺陷表）：第115条第1款（15日最短通知）与第159条第2款（20日名册冻结）排期窗口 -/

inductive MeetingKind where
  | annual        -- 第115条第1款：股东会年会（20日前通知）
  | extraordinary -- 第115条第1款：临时股东会（15日前通知）
  deriving DecidableEq, Repr

def minNoticeDays : MeetingKind → Nat
  | .annual => 20
  | .extraordinary => 15

def noticeValid (kind : MeetingKind) (noticeDay meetingDay : Nat) : Bool :=
  decide (noticeDay + minNoticeDays kind ≤ meetingDay)

/-- 第159条第2款前句（非上市股份公司适用）：“股东会会议召开前二十日内……不得变更股东名册。” -/
def inRegisterFreezeLiteral (regDay meetingDay : Nat) : Bool :=
  decide (regDay < meetingDay) && decide (meetingDay ≤ regDay + 20)

/--
排期模型观察（一，15日最低通知期下的窗口重叠区间）：若临时股东会按第115条第1款
15日最短提前量发出通知（`noticeDay = meetingDay - 15`），则 `meetingDay - 20 ≤ regDay < meetingDay - 15`
同时满足“位于通知发出前”与“落入第159条第2款会前二十日内名册冻结窗口”。
（注：本定理仅刻画实务排期约束，并未证明“冻结期必须晚于通知期”或“两条构成不可调和的立法错误”，故不作为 `legislativeDefect` 入库。）
-/
theorem art159_egm_15day_overlaps_freeze_window (meetingDay regDay : Nat)
    (hm : meetingDay ≥ 20)
    (h1 : meetingDay - 20 ≤ regDay)
    (h2 : regDay < meetingDay - 15) :
    noticeValid .extraordinary (meetingDay - 15) meetingDay = true ∧
    regDay < meetingDay - 15 ∧
    inRegisterFreezeLiteral regDay meetingDay = true := by
  have ha : noticeValid .extraordinary (meetingDay - 15) meetingDay = true := by
    rw [noticeValid, decide_eq_true_eq]
    dsimp [minNoticeDays]
    omega
  have hc : inRegisterFreezeLiteral regDay meetingDay = true := by
    rw [inRegisterFreezeLiteral, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  exact ⟨ha, h2, hc⟩

/-- 性质证明（二，两条可兼容路径）：15 日为最短提前量；只要公司主动提前至少 20 日通知，通知前一切过户均不与 20 日冻结期重叠。 -/
theorem art159_egm_20day_notice_avoids_overlap (meetingDay noticeDay regDay : Nat)
    (h20 : noticeDay + 20 ≤ meetingDay)
    (hbefore : regDay < noticeDay) :
    noticeValid .extraordinary noticeDay meetingDay = true ∧
    inRegisterFreezeLiteral regDay meetingDay = false := by
  rw [noticeValid, decide_eq_true_eq]
  dsimp [minNoticeDays]
  rw [inRegisterFreezeLiteral, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  exact ⟨by omega, Or.inr (by omega)⟩

/-- 具体排期对照算例：第 30 日召开临时股东会，第 15 日通知时第 12 日登记落入 20 日窗口；提前至第 10 日通知时第 9 日登记完全规避重叠。 -/
theorem art159_concrete_scheduling_contrast :
    (noticeValid .extraordinary 15 30 = true ∧ inRegisterFreezeLiteral 12 30 = true) ∧
    (noticeValid .extraordinary 10 30 = true ∧ inRegisterFreezeLiteral 9 30 = false) := by
  decide

/-- 修法补丁模型：将股东名册冻结期与第115条通知期对齐（年会前二十日内、临时股东会前十五日内）。 -/
def inRegisterFreezePatched (kind : MeetingKind) (regDay meetingDay : Nat) : Bool :=
  decide (regDay < meetingDay) && decide (meetingDay ≤ regDay + minNoticeDays kind)

/-- 补丁证明：冻结期与最低通知期对齐后，只要满足法定最低通知期，通知发出前的所有过户均不再落入冻结窗口。 -/
theorem art159_patched_no_overlap_before_notice (kind : MeetingKind)
    (regDay noticeDay meetingDay : Nat)
    (hn : noticeValid kind noticeDay meetingDay = true)
    (hbefore : regDay < noticeDay) :
    inRegisterFreezePatched kind regDay meetingDay = false := by
  simp only [noticeValid] at hn
  simp only [inRegisterFreezePatched, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  simp only [decide_eq_true_eq] at hn
  cases kind <;> simp [minNoticeDays] at hn ⊢ <;> omega

/-! ## 七、发现三【司法解释待填补空白】：第52条第2款 + 第66条第3款条件僵局与按分（最大余数法）补缴守恒 -/

/-- 第66条第3款字面口径：修改章程、减少注册资本决议须经“代表三分之二以上表决权的股东通过”。 -/
def llcSpecialResolutionLiteral (yesWeight totalCapital : Nat) : Bool :=
  decide (totalCapital > 0) && decide (3 * yesWeight ≥ 2 * totalCapital)

/--
条件性质证明（一，若未扣减失权股权分母）：
**假设**已失权未转让注销的股权仍计入第66条第3款“表决权总数”分母（`totalCapital`），
则一旦失权比例超过三分之一（`3 * forfeited > totalCapital`），哪怕其余守约股东 100% 投赞成票，减资注销决议在算术上也永远无法达到 2/3。
（注：本定理证明的是该不扣减口径下的条件蕴涵；司法解释或公司章程亦可通过扣减失权表决权化解该僵局。）
-/
theorem art52_art66_reduction_deadlock_if_unadjusted (totalCapital forfeited : Nat)
    (hf : forfeited ≤ totalCapital) (hgt : 3 * forfeited > totalCapital) :
    llcSpecialResolutionLiteral (totalCapital - forfeited) totalCapital = false := by
  simp only [llcSpecialResolutionLiteral, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- 具体算例：注册资本 100 万元，40% 股权失权且未扣减分母时，余下 60% 股东全票赞成仍 `< 2/3`。 -/
theorem art52_art66_concrete_deadlock :
    llcSpecialResolutionLiteral 60 100 = false := by
  decide

/-- 司法解释补丁模型（一）：表决权总数扣减已失权股权，以有效表决权 `totalCapital - forfeited` 为分母。 -/
def llcSpecialResolutionPatched (yesWeight totalCapital forfeited : Nat) : Bool :=
  let eff := totalCapital - forfeited
  decide (eff > 0) && decide (3 * yesWeight ≥ 2 * eff)

theorem art52_art66_patched_unanimous_passes (totalCapital forfeited : Nat)
    (hrem : forfeited < totalCapital) :
    llcSpecialResolutionPatched (totalCapital - forfeited) totalCapital forfeited = true := by
  simp only [llcSpecialResolutionPatched, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem sum_map_mul (xs : List Nat) (k : Nat) :
    (xs.map (· * k)).sum = xs.sum * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.sum_cons, ih, Nat.add_mul]

private theorem sum_div_mul_add_mod (xs : List Nat) (d : Nat) :
    (xs.map (· / d)).sum * d + (xs.map (· % d)).sum = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hdiv := Nat.div_add_mod x d
    have hmul : d * (x / d) = (x / d) * d := Nat.mul_comm d (x / d)
    rw [Nat.add_mul]
    omega

/-- 列表 `(实缴分, 余数)` 中的最大余数。 -/
def maxRem : List (Nat × Nat) → Nat
  | [] => 0
  | (_, r) :: xs => max r (maxRem xs)

/-- 尚余正余数（`r > 0`）待补齐尾差的户数。 -/
def countPosRem : List (Nat × Nat) → Nat
  | [] => 0
  | (_, r) :: xs => (if r > 0 then 1 else 0) + countPosRem xs

/-- 将第一个余数恰好等于 `target` 的股东实缴额加 1 分并将其余数清零（同余数按原列表顺序决胜）。 -/
def bumpFirstEq (target : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (v, r) :: xs =>
    if r == target then (v + 1, 0) :: xs
    else (v, r) :: bumpFirstEq target xs

/-- 按最大余数法（Hamilton 方法，同余数按固定股东顺序）分摊 `k` 分取整尾差。 -/
def applyBumps : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs => xs
  | k + 1, xs =>
    let m := maxRem xs
    if m == 0 then xs
    else applyBumps k (bumpFirstEq m xs)

private theorem bumpFirstEq_props (xs : List (Nat × Nat)) (hm : maxRem xs > 0) :
    ((bumpFirstEq (maxRem xs) xs).map Prod.fst).sum = (xs.map Prod.fst).sum + 1 ∧
    countPosRem (bumpFirstEq (maxRem xs) xs) + 1 = countPosRem xs := by
  induction xs with
  | nil => simp [maxRem] at hm
  | cons hd rest ih =>
    rcases hd with ⟨v, r⟩
    simp only [maxRem] at hm ⊢
    by_cases hEq : r = max r (maxRem rest)
    · have hrpos : r > 0 := by omega
      have hbeq : (r == max r (maxRem rest)) = true := beq_iff_eq.mpr hEq
      simp only [bumpFirstEq, hbeq, ↓reduceIte, List.map_cons, List.sum_cons, countPosRem, hrpos,
        Nat.lt_irrefl]
      omega
    · have hmax : max r (maxRem rest) = maxRem rest := by omega
      have hrestpos : maxRem rest > 0 := by omega
      obtain ⟨hsum, hcnt⟩ := ih hrestpos
      have hne : (r == max r (maxRem rest)) = false := beq_false_of_ne hEq
      simp only [bumpFirstEq, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, countPosRem]
      rw [hmax]
      omega

private theorem sum_applyBumps (xs : List (Nat × Nat)) (k : Nat) (hk : k ≤ countPosRem xs) :
    ((applyBumps k xs).map Prod.fst).sum = (xs.map Prod.fst).sum + k := by
  induction k generalizing xs with
  | zero => simp [applyBumps]
  | succ k ih =>
    have hpos : maxRem xs > 0 := by
      have hc : countPosRem xs > 0 := by omega
      clear hk ih
      induction xs with
      | nil => simp [countPosRem] at hc
      | cons hd rest ihxs =>
        rcases hd with ⟨v, r⟩
        simp only [maxRem, countPosRem] at hc ⊢
        by_cases hr : r > 0
        · omega
        · have : countPosRem rest > 0 := by simp [hr] at hc; exact hc
          have := ihxs this
          omega
    have hmne : (maxRem xs == 0) = false := beq_false_of_ne (by omega)
    obtain ⟨hsum, hcnt⟩ := bumpFirstEq_props xs hpos
    have hk' : k ≤ countPosRem (bumpFirstEq (maxRem xs) xs) := by omega
    simp only [applyBumps, hmne, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ hk', hsum]
    omega

private theorem sum_snd_le_countPosRem_mul (xs : List (Nat × Nat)) (s : Nat)
    (hbound : ∀ p ∈ xs, p.2 ≤ s) :
    (xs.map Prod.snd).sum ≤ countPosRem xs * s := by
  induction xs with
  | nil => simp [countPosRem]
  | cons hd rest ih =>
    rcases hd with ⟨v, r⟩
    have hrle : r ≤ s := hbound (v, r) (by simp)
    have hrest : (rest.map Prod.snd).sum ≤ countPosRem rest * s :=
      ih (fun p hp => hbound p (by simp [hp]))
    simp only [List.map_cons, List.sum_cons, countPosRem]
    by_cases hr : r > 0
    · simp only [hr, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add]
      exact hrest

private def StepRel : (Nat × Nat) → (Nat × Nat) → Prop
  | (v0, r0), (v1, r1) =>
    (r0 = 0 ∧ v1 = v0 ∧ r1 = 0) ∨
    (r0 > 0 ∧ ((v1 = v0 ∧ r1 = r0) ∨ (v1 = v0 + 1 ∧ r1 = 0)))

private theorem stepRel_refl (p : Nat × Nat) : StepRel p p := by
  rcases p with ⟨v, r⟩
  by_cases hr : r > 0
  · exact Or.inr ⟨hr, Or.inl ⟨rfl, rfl⟩⟩
  · have hr0 : r = 0 := by omega
    exact Or.inl ⟨hr0, rfl, hr0⟩

private inductive PairRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : PairRel R [] []
  | cons {a b xs ys} : R a b → PairRel R xs ys → PairRel R (a :: xs) (b :: ys)

private theorem pairRel_refl {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x) :
    ∀ xs, PairRel R xs xs
  | [] => PairRel.nil
  | x :: xs => PairRel.cons (hrefl x) (pairRel_refl hrefl xs)

private theorem pairRel_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : PairRel R xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem pairRel_zip_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : PairRel R xs ys) : ∀ p ∈ xs.zip ys, R p.1 p.2 := by
  induction h with
  | nil =>
    intro p hp
    simp at hp
  | @cons a b xs ys hab _ ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact hab
    · exact ih p hmem

private theorem pairRel_map_left {α β γ : Type} {f : γ → α} {R : α → β → Prop} :
    ∀ {xs : List γ} {ys : List β}, PairRel R (xs.map f) ys → PairRel (fun x y => R (f x) y) xs ys
  | [], [], _ => PairRel.nil
  | _ :: _, _ :: _, PairRel.cons hab hrest => PairRel.cons hab (pairRel_map_left hrest)

private theorem pairRel_map_right {α β δ : Type} {g : β → δ} {R : α → δ → Prop} :
    ∀ {xs : List α} {ys : List β}, PairRel (fun x y => R x (g y)) xs ys → PairRel R xs (ys.map g)
  | [], [], _ => PairRel.nil
  | _ :: _, _ :: _, PairRel.cons hab hrest => PairRel.cons hab (pairRel_map_right hrest)

private theorem pairRel_imp {α β : Type} {R S : α → β → Prop}
    (himp : ∀ a b, R a b → S a b) :
    ∀ {xs : List α} {ys : List β}, PairRel R xs ys → PairRel S xs ys
  | [], [], PairRel.nil => PairRel.nil
  | _ :: _, _ :: _, PairRel.cons hab hrest => PairRel.cons (himp _ _ hab) (pairRel_imp himp hrest)

private theorem bumpFirstEq_preserves_stepRel (orig curr : List (Nat × Nat)) (m : Nat) (hm : m > 0)
    (hrel : PairRel StepRel orig curr) :
    PairRel StepRel orig (bumpFirstEq m curr) := by
  induction hrel with
  | nil => simp [bumpFirstEq]; exact PairRel.nil
  | @cons a b xs ys hab hrest ih =>
    rcases a with ⟨v0, r0⟩
    rcases b with ⟨v, r⟩
    by_cases hEq : (r == m) = true
    · have hrm : r = m := beq_iff_eq.mp hEq
      have hrpos : r > 0 := by omega
      have hnew : StepRel (v0, r0) (v + 1, 0) := by
        rcases hab with ⟨hr0, _, hrz⟩ | ⟨hr0pos, ⟨hv, hr⟩ | ⟨_, hrz⟩⟩
        · omega
        · exact Or.inr ⟨hr0pos, Or.inr ⟨by omega, rfl⟩⟩
        · omega
      simp only [bumpFirstEq, hEq, ↓reduceIte]
      exact PairRel.cons hnew hrest
    · have hne : (r == m) = false := Bool.eq_false_iff.mpr hEq
      simp only [bumpFirstEq, hne, Bool.false_eq_true, ↓reduceIte]
      exact PairRel.cons hab ih

private theorem applyBumps_preserves_stepRel (orig curr : List (Nat × Nat)) (k : Nat)
    (hrel : PairRel StepRel orig curr) :
    PairRel StepRel orig (applyBumps k curr) := by
  induction k generalizing curr with
  | zero => simpa [applyBumps] using hrel
  | succ k ih =>
    simp only [applyBumps]
    split
    · exact hrel
    · next hne =>
      have hmpos : maxRem curr > 0 := by
        have : maxRem curr ≠ 0 := fun h => hne (beq_iff_eq.mpr h)
        omega
      exact ih _ (bumpFirstEq_preserves_stepRel orig curr (maxRem curr) hmpos hrel)

private theorem div_le_ceil_div (x s : Nat) (hs : s > 0) :
    x / s ≤ (x + s - 1) / s := by
  apply Nat.div_le_div_right
  omega

private theorem div_succ_eq_ceil_div_of_mod_pos (x s : Nat) (hs : s > 0) (hmod : x % s > 0) :
    x / s + 1 = (x + s - 1) / s := by
  have hdm := Nat.div_add_mod x s
  have hlt : x % s < s := Nat.mod_lt x hs
  have h1 : x + s - 1 = (x % s - 1) + s * (x / s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2 : x % s - 1 < s := by omega
  rw [h1, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt h2]
  omega

/-- 第52条第2款“由公司其他股东按照其出资比例足额缴纳相应出资”的分子之和（`∑ c_i * forfeited`）。 -/
def backfillNumerator (others : List Nat) (forfeited : Nat) : Nat :=
  (others.map (· * forfeited)).sum

/-- 重归一化后各其他股东按“分”向下取整的实际补缴额：`⌊c_i * forfeited / others.sum⌋`。 -/
def backfillFloorFen (others : List Nat) (forfeited : Nat) : List Nat :=
  let s := others.sum
  others.map (fun c => c * forfeited / s)

/--
按最大余数法（Hamilton 方法，余数相等按原列表固定顺序）含尾差补齐规则的按“分”精确补缴清单：
先计算每户向下取整额及非负余数，再将 `forfeited - sum` 分按各户余数从大到小每户至多补加 1 分。
-/
def backfillExactFen (others : List Nat) (forfeited : Nat) : List Nat :=
  let s := others.sum
  let items := others.map (fun c => (c * forfeited / s, (c * forfeited) % s))
  let baseSum := (items.map Prod.fst).sum
  (applyBumps (forfeited - baseSum) items).map Prod.fst

/-- 边界情形证明：若无其他出资股东（如一人公司或全体股东失权，`others = []`），无论是向下取整分配还是最大余数法精确分配，都无法补足 `forfeited > 0`。 -/
theorem art52_backfill_empty_others_impossible (forfeited : Nat) (hf : forfeited > 0) :
    (backfillFloorFen [] forfeited).sum = 0 ∧
    (backfillFloorFen [] forfeited).sum < forfeited ∧
    (backfillExactFen [] forfeited).sum = 0 ∧
    (backfillExactFen [] forfeited).sum < forfeited := by
  cases forfeited with
  | zero => omega
  | succ n =>
    simp [backfillFloorFen, backfillExactFen, applyBumps, maxRem]

/--
漏洞证明（二，按原始总资本比例补缴必然不足额）：
若“其出资比例”按全公司总资本 `others.sum + forfeited` 计算，分子总和恒严格小于
`(others.sum + forfeited) * forfeited`（与同句“足额缴纳”矛盾）。
-/
theorem art52_raw_ratio_shortfall (others : List Nat) (forfeited : Nat)
    (hf : forfeited > 0) :
    backfillNumerator others forfeited < (others.sum + forfeited) * forfeited := by
  unfold backfillNumerator
  rw [sum_map_mul, Nat.add_mul]
  have hsq : 0 < forfeited * forfeited := Nat.mul_pos hf hf
  omega

/-- 补丁证明（一，有效分母下有理数精确守恒）：在存在其他有出资记录股东（`others.sum > 0`）时，重归一化比例的精确有理数总和等于 `forfeited`。 -/
theorem art52_renormalized_rational_conserved (others : List Nat) (forfeited : Nat)
    (hpos : others.sum > 0) :
    others.sum > 0 ∧ backfillNumerator others forfeited = others.sum * forfeited := by
  exact ⟨hpos, sum_map_mul others forfeited⟩

/-- 补丁证明（二，按分向下取整永不超缴）：在 `others.sum > 0` 前提下，各户向下取整到“分”后的实缴之和不超过 `forfeited`。 -/
theorem art52_floor_sum_le_forfeited (others : List Nat) (forfeited : Nat)
    (hpos : others.sum > 0) :
    (backfillFloorFen others forfeited).sum ≤ forfeited := by
  unfold backfillFloorFen
  have hmap : (others.map (fun c => c * forfeited / others.sum)).sum =
      ((others.map (· * forfeited)).map (· / others.sum)).sum := by
    simp [List.map_map, Function.comp_def]
  rw [hmap]
  have hdm := sum_div_mul_add_mod (others.map (· * forfeited)) others.sum
  rw [sum_map_mul] at hdm
  have hle : ((others.map (· * forfeited)).map (· / others.sum)).sum * others.sum ≤ others.sum * forfeited := by
    omega
  rw [Nat.mul_comm others.sum forfeited] at hle
  exact Nat.le_of_mul_le_mul_right hle hpos

/-- 补丁证明（三，按最大余数法补齐后总金额精确守恒）：`backfillExactFen` 实缴总和恒严格等于 `forfeited`（零缺口、零超缴）。 -/
theorem art52_exact_fen_conserved (others : List Nat) (forfeited : Nat)
    (hpos : others.sum > 0) :
    (backfillExactFen others forfeited).sum = forfeited := by
  unfold backfillExactFen
  dsimp only
  let items := others.map (fun c => (c * forfeited / others.sum, (c * forfeited) % others.sum))
  have hitems_fst : (items.map Prod.fst).sum = (backfillFloorFen others forfeited).sum := by
    simp [items, backfillFloorFen, List.map_map, Function.comp_def]
  have hitems_snd : (items.map Prod.snd).sum = ((others.map (· * forfeited)).map (· % others.sum)).sum := by
    simp [items, List.map_map, Function.comp_def]
  have hdm := sum_div_mul_add_mod (others.map (· * forfeited)) others.sum
  rw [sum_map_mul] at hdm
  have hbase_le : (items.map Prod.fst).sum ≤ forfeited := by
    rw [hitems_fst]
    exact art52_floor_sum_le_forfeited others forfeited hpos
  have hmul_eq : (forfeited - (items.map Prod.fst).sum) * others.sum = (items.map Prod.snd).sum := by
    have hmap : ((others.map (· * forfeited)).map (· / others.sum)).sum = (items.map Prod.fst).sum := by
      simp [items, List.map_map, Function.comp_def]
    rw [hmap] at hdm
    rw [hitems_snd, Nat.sub_mul, Nat.mul_comm forfeited others.sum]
    omega
  have hbound : ∀ p ∈ items, p.2 ≤ others.sum := by
    intro p hp
    simp only [items, List.mem_map] at hp
    rcases hp with ⟨c, _, rfl⟩
    exact Nat.le_of_lt (Nat.mod_lt _ hpos)
  have hrem_le : (items.map Prod.snd).sum ≤ countPosRem items * others.sum :=
    sum_snd_le_countPosRem_mul items others.sum hbound
  have hk_le : forfeited - (items.map Prod.fst).sum ≤ countPosRem items :=
    Nat.le_of_mul_le_mul_right (by omega) hpos
  have hsum := sum_applyBumps items (forfeited - (items.map Prod.fst).sum) hk_le
  change ((applyBumps (forfeited - (items.map Prod.fst).sum) items).map Prod.fst).sum = forfeited
  rw [hsum]
  omega

/-- 补丁证明（四，逐户上下界保证）：在 `others.sum > 0` 下，每位其他股东的实缴额位于其精确比例份额向下取整与向上取整的闭区间内（含端点）。 -/
theorem art52_exact_fen_pointwise_bracket (others : List Nat) (forfeited : Nat)
    (hpos : others.sum > 0) :
    (backfillExactFen others forfeited).length = others.length ∧
    ∀ p ∈ others.zip (backfillExactFen others forfeited),
      p.1 * forfeited / others.sum ≤ p.2 ∧
      p.2 ≤ (p.1 * forfeited + others.sum - 1) / others.sum := by
  unfold backfillExactFen
  dsimp only
  let items := others.map (fun c => (c * forfeited / others.sum, (c * forfeited) % others.sum))
  have hrel : PairRel StepRel items (applyBumps (forfeited - (items.map Prod.fst).sum) items) :=
    applyBumps_preserves_stepRel items items (forfeited - (items.map Prod.fst).sum)
      (pairRel_refl stepRel_refl items)
  have hleft : PairRel (fun c p => StepRel (c * forfeited / others.sum, (c * forfeited) % others.sum) p)
      others (applyBumps (forfeited - (items.map Prod.fst).sum) items) :=
    pairRel_map_left hrel
  have hbr : PairRel
      (fun c paid =>
        c * forfeited / others.sum ≤ paid ∧
        paid ≤ (c * forfeited + others.sum - 1) / others.sum)
      others ((applyBumps (forfeited - (items.map Prod.fst).sum) items).map Prod.fst) := by
    refine pairRel_map_right (pairRel_imp ?_ hleft)
    intro c p hstep
    rcases p with ⟨paid, r'⟩
    rcases hstep with ⟨hr0, hpaid, _⟩ | ⟨hrpos, ⟨hpaid, _⟩ | ⟨hpaid, _⟩⟩
    · subst hpaid
      exact ⟨Nat.le_refl _, div_le_ceil_div (c * forfeited) others.sum hpos⟩
    · subst hpaid
      exact ⟨Nat.le_refl _, div_le_ceil_div (c * forfeited) others.sum hpos⟩
    · subst hpaid
      refine ⟨Nat.le_succ _, ?_⟩
      rw [← div_succ_eq_ceil_div_of_mod_pos (c * forfeited) others.sum hpos hrpos]
      exact Nat.le_refl _
  exact ⟨pairRel_length hbr, pairRel_zip_mem hbr⟩

/-- 补丁证明（五，零权重户分配为零）：出资额为 `0` 的股东在 `backfillExactFen` 中分得补缴额恒为 `0`。 -/
theorem art52_exact_fen_zero_weight_pays_zero (others : List Nat) (forfeited : Nat) :
    (backfillExactFen others forfeited).length = others.length ∧
    ∀ p ∈ others.zip (backfillExactFen others forfeited),
      p.1 = 0 → p.2 = 0 := by
  unfold backfillExactFen
  dsimp only
  let items := others.map (fun c => (c * forfeited / others.sum, (c * forfeited) % others.sum))
  have hrel : PairRel StepRel items (applyBumps (forfeited - (items.map Prod.fst).sum) items) :=
    applyBumps_preserves_stepRel items items (forfeited - (items.map Prod.fst).sum)
      (pairRel_refl stepRel_refl items)
  have hleft : PairRel (fun c p => StepRel (c * forfeited / others.sum, (c * forfeited) % others.sum) p)
      others (applyBumps (forfeited - (items.map Prod.fst).sum) items) :=
    pairRel_map_left hrel
  have hz : PairRel (fun c paid => c = 0 → paid = 0)
      others ((applyBumps (forfeited - (items.map Prod.fst).sum) items).map Prod.fst) := by
    refine pairRel_map_right (pairRel_imp ?_ hleft)
    intro c p hstep hc0
    subst hc0
    rcases p with ⟨paid, r'⟩
    simp only [Nat.zero_mul, Nat.zero_div, Nat.zero_mod] at hstep
    rcases hstep with ⟨_, hpaid, _⟩ | ⟨hgt, _⟩
    · exact hpaid
    · omega
  exact ⟨pairRel_length hz, pairRel_zip_mem hz⟩

/--
具体算例（含最大余数法对照反例校验）：
- `[30万, 30万]` 均分 40万 -> `[20万, 20万]`；
- `[1, 1, 1]` 分摊 100 分（1元）-> 向下取整 `[33, 33, 33]`，最大余数法按顺序补 1 分 -> `[34, 33, 33]`；
- `[0, 1, 1]` 分摊 1 分 -> `[0, 1, 0]`（零权重户分得 0 分）；
- `[2, 1, 1]` 分摊 2 分 -> `[1, 1, 0]`（余数为 0 的大股东维持精确份额 1 分，余数较大的后两位分摊剩余 1 分）；
- `[1, 2]` 分摊 1 分 -> `[0, 1]`（余数 `2/3 > 1/3` 者优先获得 1 分）。
-/
theorem art52_backfill_concrete :
    backfillFloorFen [30_000_000, 30_000_000] 40_000_000 = [20_000_000, 20_000_000] ∧
    backfillFloorFen [1, 1, 1] 100 = [33, 33, 33] ∧
    backfillExactFen [1, 1, 1] 100 = [34, 33, 33] ∧
    backfillExactFen [0, 1, 1] 1 = [0, 1, 0] ∧
    backfillExactFen [2, 1, 1] 2 = [1, 1, 0] ∧
    backfillExactFen [1, 2] 1 = [0, 1] := by
  decide

/-! ## 八、发现四【司法解释待填补空白】：第15条第3款特定全员回避场景与一人股份公司衔接空白 -/

/--
第15条第2、3款：“公司为公司股东或者实际控制人提供担保的，应当经股东会决议。
前款规定的股东或者受前款规定的实际控制人支配的股东，不得参加前款规定事项的表决。该项表决由出席会议的其他股东所持表决权的过半数通过。”
注：本节建模的是**内部股东会决议程序能否表决通过**；对外担保合同效力及善意相对人保护另受《民法典担保制度解释》第7条、第10条规范。
-/
def art15GuaranteePasses (eligibleTotal eligibleAttend eligibleYes : Nat) : Bool :=
  decide (eligibleAttend ≤ eligibleTotal) &&
  decide (eligibleYes ≤ eligibleAttend) &&
  decide (2 * eligibleYes > eligibleAttend)

/-- 漏洞证明（一，内部决议空集悖论）：当全部股东均属本次担保事项的回避对象时（如为其唯一股东担保，或为其实际控制人担保且全部股东均受该实际控制人支配），`eligibleTotal = 0` 使“出席会议的其他股东所持表决权的过半数”恒为 `false`。 -/
theorem art15_empty_eligible_impossible (attend yes : Nat) :
    art15GuaranteePasses 0 attend yes = false := by
  simp only [art15GuaranteePasses, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- 联动《民法典担保制度解释》（2020年，已收录本库）第10条的适用公司与特定担保场景枚举。 -/
inductive GuaranteeCompanyProfile where
  | onePersonLLC                    -- 一人有限责任公司为其唯一股东担保（担保制度解释第10条已明确不予支持公司以违反决议程序抗辩）
  | onePersonJSC                    -- 2023年《公司法》第92条新设的一人股份有限公司为其唯一股东担保
  | guaranteedControllerControlsAll -- 公司为其实际控制人提供担保，且全部股东均受该实际控制人支配（全部落入第15条第3款回避对象）
  | normalMulti                     -- 存在非回避股东的普通公司或一般担保事项
  deriving DecidableEq, Repr

/-- 《民法典担保制度解释》第10条规定公司以未按决议程序为由主张不承担担保责任时，对“一人有限责任公司”不予支持；该条尚未明确覆盖一人股份有限公司与全员均属回避对象的实际控制人担保情形。 -/
def securityInterpArt10BarsProceduralDefense : GuaranteeCompanyProfile → Bool
  | .onePersonLLC => true
  | _ => false

theorem art15_security_interp_gap_for_one_person_jsc :
    securityInterpArt10BarsProceduralDefense .onePersonLLC = true ∧
    securityInterpArt10BarsProceduralDefense .onePersonJSC = false ∧
    securityInterpArt10BarsProceduralDefense .guaranteedControllerControlsAll = false := by
  decide

/-- 司法解释/修法补丁模型：当无其他非回避表决权股东时，由全体股东一致书面决定/签署通过（对齐第59条第3款、第60条及第112条第2款）；存在非回避股东时仍严守回避表决。 -/
def art15GuaranteePatched (eligibleTotal eligibleAttend eligibleYes : Nat)
    (allShareholdersWrittenConsent : Bool) : Bool :=
  if eligibleTotal == 0 then allShareholdersWrittenConsent
  else art15GuaranteePasses eligibleTotal eligibleAttend eligibleYes

theorem art15_patched_unblocks_empty_set :
    art15GuaranteePatched 0 0 0 true = true ∧
    art15GuaranteePatched 0 0 0 false = false := by
  decide

theorem art15_patched_agrees_when_eligible_pos (et ea ey : Nat) (c : Bool) (h : et > 0) :
    art15GuaranteePatched et ea ey c = art15GuaranteePasses et ea ey := by
  have hne : et ≠ 0 := by omega
  simp [art15GuaranteePatched, hne]

/-! ## 九、发现五【司法解释待填补空白】：第152条第1款授权资本制“三年内 50%”股份数量比例对照模型 -/

/--
口径 A（静态累计上限）：三年内董事会累计发行股份不超过授权时已发行股份总数的 50%。
口径 B（假设的动态逐次上限）：若将“不超过已发行股份百分之五十”解读为每次发行前不超过当时已发行股份总数的 50%。
注：本节严格刻画**总股本数量占比**边界（在未发行第144–146条差异表决权类别股的普通股基准下），
不自动等同于控制权集团表决权（原股东亦非必然为单一行动人），亦不断言现行法必然采纳动态口径。
-/
def authCapStaticValid (initialShares : Nat) (tranches : List Nat) : Bool :=
  decide (2 * tranches.sum ≤ initialShares)

def applyDynamicTranches (current : Nat) : List Nat → Option Nat
  | [] => some current
  | t :: ts =>
    if 2 * t ≤ current then applyDynamicTranches (current + t) ts else none

/-- 性质证明（一，动态假设口径）：初始 100 股依动态口径连续两批发行 `[50, 75]` 后总股本增至 225 股，原有股份总数占比跌破 50%（`100 / 225`）。 -/
theorem art152_dynamic_two_tranches_dilutes_below_half :
    applyDynamicTranches 100 [50, 75] = some 225 ∧
    2 * 100 < 225 := by
  decide

/-- 全称股本守恒：动态逐次发行序列通过时，最终已发行股本恒等于初始股本加上全部批次发行量之和。 -/
theorem art152_dynamic_tranches_some_eq (current : Nat) (ts : List Nat) (final : Nat)
    (h : applyDynamicTranches current ts = some final) :
    final = current + ts.sum := by
  induction ts generalizing current with
  | nil =>
    simp [applyDynamicTranches] at h ⊢
    omega
  | cons t rest ih =>
    by_cases hcap : 2 * t ≤ current
    · simp only [applyDynamicTranches, hcap, ↓reduceIte] at h
      have hrest := ih (current + t) h
      simp only [List.sum_cons]
      omega
    · simp [applyDynamicTranches, hcap] at h

/-- 全称分段组合与错误传播：任意两段批次 `xs ++ ys` 的动态执行等价于先执行 `xs`，若前段已超限返回 `none`，则整体必返回 `none`。 -/
theorem art152_dynamic_tranches_append (current : Nat) (xs ys : List Nat) :
    applyDynamicTranches current (xs ++ ys) =
      (applyDynamicTranches current xs).bind (fun mid => applyDynamicTranches mid ys) := by
  induction xs generalizing current with
  | nil => rfl
  | cons t rest ih =>
    by_cases hcap : 2 * t ≤ current
    · simp [applyDynamicTranches, hcap, ih]
    · simp [applyDynamicTranches, hcap]

/-- 全称拒否充要刻画：动态逐次发行序列返回 `none`，当且仅当存在某个合法前缀 `pre`、超限当期发行量 `t` 与后续列表 `suf` 使得 `ts = pre ++ t :: suf`，且在累计股本 `current + pre.sum` 下满足 `2 * t > current + pre.sum`。 -/
theorem art152_dynamic_tranches_none_iff (current : Nat) (ts : List Nat) :
    applyDynamicTranches current ts = none ↔
      ∃ pre t suf, ts = pre ++ t :: suf ∧
        applyDynamicTranches current pre = some (current + pre.sum) ∧
        2 * t > current + pre.sum := by
  constructor
  · intro h
    induction ts generalizing current with
    | nil =>
      simp [applyDynamicTranches] at h
    | cons t rest ih =>
      by_cases hcap : 2 * t ≤ current
      · simp only [applyDynamicTranches, hcap, ↓reduceIte] at h
        rcases ih (current + t) h with ⟨pre, t', suf, hrest, hpre, hgt⟩
        refine ⟨t :: pre, t', suf, by simp [hrest], ?_, ?_⟩
        · simp only [applyDynamicTranches, hcap, ↓reduceIte, List.sum_cons]
          simpa [Nat.add_assoc] using hpre
        · simp only [List.sum_cons]
          omega
      · refine ⟨[], t, rest, rfl, ?_, ?_⟩
        · simp [applyDynamicTranches]
        · simp only [List.sum_nil]
          omega
  · rintro ⟨pre, t, suf, rfl, hpre, hgt⟩
    rw [art152_dynamic_tranches_append, hpre]
    have hnot : ¬ (2 * t ≤ current + pre.sum) := by omega
    simp [Option.bind, applyDynamicTranches, hnot]

/-- 性质证明（二，静态累计口径）：在静态累计上限下，无论董事会分多少批发行，原有股份总数的股本数量占比永不低于三分之二（`2/3`）。 -/
theorem art152_static_preserves_two_thirds_share_ratio (initialShares : Nat) (tranches : List Nat)
    (h : authCapStaticValid initialShares tranches = true) :
    3 * initialShares ≥ 2 * (initialShares + tranches.sum) := by
  simp only [authCapStaticValid, decide_eq_true_eq] at h
  omega

/-! ## 十、发现六【制度性差异设计】：第116条股份公司股东会无最低出席门槛（限定前提下） -/

/-- 已核实票数后，特别决议须有正数出席表决权，且赞成表决权达到三分之二。 -/
private def specialVotePasses (present yes : Nat) : Bool :=
  decide (0 < present ∧ 2 * present ≤ 3 * yes)

/--
第116条第2、3款：在依法合规通知、公司章程未另设最低出席门槛、且不涉及类别股/回避表决等特别表决规则的前提下，
股份有限公司股东会仅以“出席会议的股东所持表决权”为分母。
-/
def jscResolutionPasses (isSpecial : Bool) (totalShares attendShares yesShares : Nat) : Bool :=
  decide (attendShares ≤ totalShares) &&
  decide (yesShares ≤ attendShares) &&
  (if isSpecial then specialVotePasses attendShares yesShares
   else decide (0 < attendShares ∧ 2 * yesShares > attendShares))

/-- 对照第103条、第104条：募集设立股份有限公司成立大会明确要求“持有表决权过半数的认股人出席”，且须“出席会议的认股人所持表决权过半数通过”。 -/
def foundingMeetingPasses (totalShares attendShares yesShares : Nat) : Bool :=
  decide (attendShares ≤ totalShares) &&
  decide (yesShares ≤ attendShares) &&
  decide (2 * attendShares > totalShares) &&
  decide (2 * yesShares > attendShares)

/-- 性质证明（一）：在上述限定前提下，即便总股本中仅 1 股出席并赞成，亦可满足第116条第3款三分之二表决门槛。 -/
theorem art116_zero_quorum_single_share_passes (totalShares : Nat) (ht : totalShares ≥ 1) :
    jscResolutionPasses true totalShares 1 1 = true := by
  simp [jscResolutionPasses, specialVotePasses, ht]

/-- 性质证明（二，对比第103条第1款与第104条第2款）：成立大会因双重过半门槛，在算术上必然保证赞成票严格超过全部表决权的四分之一（`> 25%`）。 -/
theorem art103_founding_meeting_exceeds_quarter (total attend yes : Nat)
    (h : foundingMeetingPasses total attend yes = true) :
    4 * yes > total := by
  simp only [foundingMeetingPasses, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-! ## 十一、第146条第1款：减资议案的两场表决 -/

/-- 同一议案在一场会议中的表决权数。eligible 是该会议就该议案有权行使的总数，
present 是出席者所持表决权，yes 是其中赞成的表决权。三者均按已核定的票权计。 -/
structure MeetingVotes where
  eligible : Nat
  present : Nat
  yes : Nat
  deriving Repr, DecidableEq

/-- 同一场会议中，赞成数不能超过出席表决权，出席数不能超过有权行使的总数。 -/
def MeetingVotes.consistent (v : MeetingVotes) : Bool :=
  decide (v.yes ≤ v.present ∧ v.present ≤ v.eligible)

/-- 第116条第3款及第146条第1款。输入是同一项减资议案的两份独立计票记录，
其中恰有一个类别的股东权利可能受影响，此适用事实由外部核定。假设通知、召集等
程序及章程附加要求已另行核实。公司持有的本公司股份无表决权，类别股按其实际票权计。
缺少任一记录或票数矛盾返回 none。已知出席表决权为零时，该场表决未达门槛。 -/
def art146CapitalReductionVote (general affectedClass : Option MeetingVotes) : Option Bool := do
  let g ← general
  let c ← affectedClass
  if g.consistent && c.consistent then
    return specialVotePasses g.present g.yes && specialVotePasses c.present c.yes
  else none

/-- 能够判定的前提是两场会议均有记录，且各份记录内部的票数关系成立。 -/
theorem art146_none_iff (general affectedClass : Option MeetingVotes) :
    art146CapitalReductionVote general affectedClass = none ↔
      ¬ ∃ g c, general = some g ∧ affectedClass = some c ∧
        (g.yes ≤ g.present ∧ g.present ≤ g.eligible) ∧
        (c.yes ≤ c.present ∧ c.present ≤ c.eligible) := by
  cases general <;> cases affectedClass <;> simp [art146CapitalReductionVote, MeetingVotes.consistent]

/-- 两场会议分别以该场出席表决权为分母，各自达标才通过。 -/
theorem art146_pass_iff (g c : MeetingVotes) :
    art146CapitalReductionVote (some g) (some c) = some true ↔
      ∀ v ∈ [g, c], (v.yes ≤ v.present ∧ v.present ≤ v.eligible) ∧
        0 < v.present ∧ 2 * v.present ≤ 3 * v.yes := by
  simp [art146CapitalReductionVote, MeetingVotes.consistent, specialVotePasses]
  omega

/-- 对两份一致的记录，只要有一场无人持票出席，或其赞成表决权不足三分之二，就未达标。 -/
theorem art146_fail_iff (g c : MeetingVotes) (hg : g.consistent = true)
    (hc : c.consistent = true) :
    art146CapitalReductionVote (some g) (some c) = some false ↔
      ∃ v ∈ [g, c], v.present = 0 ∨ 3 * v.yes < 2 * v.present := by
  simp [art146CapitalReductionVote, hg, hc, specialVotePasses]
  simp [MeetingVotes.consistent] at hg hc
  omega

/-- 出席表决权为正时，每场最少赞成票数都是其出席表决权的三分之二向上取整。 -/
theorem art146_minimum_yes (g c : MeetingVotes) (hg : g.consistent = true)
    (hc : c.consistent = true) (hgp : 0 < g.present) (hcp : 0 < c.present) :
    art146CapitalReductionVote (some g) (some c) = some true ↔
      (2 * g.present + 2) / 3 ≤ g.yes ∧ (2 * c.present + 2) / 3 ≤ c.yes := by
  rw [art146_pass_iff]
  simp [MeetingVotes.consistent] at hg hc
  simp
  omega

/-- 每场出席表决权均为 3n（n 为正）时，两场各有 2n 票赞成恰好达标。
任一场少一票，另一场即使全票赞成也不能补足。 -/
theorem art146_one_vote_boundary (n : Nat) (hn : 0 < n) :
    let vote := fun yes => some (MeetingVotes.mk (3 * n) (3 * n) yes)
    art146CapitalReductionVote (vote (2 * n)) (vote (2 * n)) = some true ∧
    art146CapitalReductionVote (vote (3 * n)) (vote (2 * n - 1)) = some false ∧
    art146CapitalReductionVote (vote (2 * n - 1)) (vote (3 * n)) = some false := by
  simp [art146CapitalReductionVote, MeetingVotes.consistent, specialVotePasses]
  omega

/-- 错将两场计票合并，会让类别股会议的一票之差消失：269/390 达到三分之二，
但 59/90 未达标；同一议案的类别股赞成票增至 60 时，两场才都达标。 -/
theorem art146_pooling_counterexample :
    let g : MeetingVotes := ⟨500, 300, 210⟩
    let c : MeetingVotes := ⟨100, 90, 59⟩
    jscResolutionPasses true (g.eligible + c.eligible) (g.present + c.present) (g.yes + c.yes) = true ∧
    art146CapitalReductionVote (some g) (some c) = some false ∧
    art146CapitalReductionVote (some g) (some { c with yes := 60 }) = some true := by decide

/-! ## 十二、多解释语义核验：第52条第2款、第58条、第65条、第66条第3款与国市监注发〔2026〕5号失权减资表决 -/

/--
有限责任公司因股东失权减少注册资本的表决情形（响应 #160 与 #169 法学复核）：
- 显式区分**注册资本（`registeredCapitalFen`）**与**表决权权重（`totalVotingRights`、`forfeitedVotingRights`、`yesVotingRights`）**，
  对应第 65 条“按照出资比例行使表决权；但是，公司章程另有规定的除外”及第 66 条以表决权而非注册资本计票；
- 记录登记机关办理变更登记的日期 `registrationDate`（`YYYYMMDD`），用于核对 2026 年 5 月 1 日起启用的登记材料规范；
- 显式保留章程另有规定的分支 `charterOverride : Option Bool`；
- 数值表决门槛满足与否，**不**自动推出通知、债权人公告、变更登记等其余法定程序要件均已满足。
-/
structure ForfeitureVoteCase where
  registrationDate : Nat
  registeredCapitalFen : Nat
  totalVotingRights : Nat
  forfeitedVotingRights : Nat
  yesVotingRights : Nat
  charterOverride : Option Bool := none
  deriving DecidableEq, Repr

/-- 市场监管总局国市监注发〔2026〕5号附件2《经营主体登记提交材料规范（2026年版）》统一启用日期。 -/
def samr2026EffectiveDate : Nat := 20260501

/-- 失权减资登记材料规范的法源依据元数据。 -/
def forfeitureSamr2026Basis : CnLaw.Interpretation.AuthorityBasis :=
  { kind := .adminNormative
    sourceTitle := "国家市场监督管理总局《经营主体登记提交材料规范（2026年版）》"
    documentNumber := "国市监注发〔2026〕5号附件2第9页第3项（7）③"
    effectiveDate := some samr2026EffectiveDate
    endDate := none
    scopeNote := "有限责任公司因股东失权减少注册资本决议的登记口径：扣除失权股权、以剩余有效表决权计三分之二，章程另有规定的从其规定；属行政登记规范，不替代个案全面司法审查及其他法定程序" }

/-- 表决权计票良构性：失权表决权不超过总表决权，且其余有效股东的赞成表决权不超过剩余有效表决权。 -/
def ForfeitureVoteCase.consistent (c : ForfeitureVoteCase) : Prop :=
  c.forfeitedVotingRights ≤ c.totalVotingRights ∧
  c.yesVotingRights ≤ c.totalVotingRights - c.forfeitedVotingRights

/-- 原条件对照口径（反事实/已被登记口径排除）：假设已失权表决权仍计入分母，但仍要求票数不超过总表决权。 -/
def art52_66_unadjustedHolds (c : ForfeitureVoteCase) : Prop :=
  c.forfeitedVotingRights ≤ c.totalVotingRights ∧
  c.yesVotingRights ≤ c.totalVotingRights ∧
  c.totalVotingRights > 0 ∧
  3 * c.yesVotingRights ≥ 2 * c.totalVotingRights

/--
现行登记与体系口径（交叉相乘形式）：章程另有规定的从其规定；否则要求计票良构、
扣除失权股权对应的表决权后剩余有效表决权为正，且满足 `3 * yes ≥ 2 * eff`。
-/
def art52_66_effectiveHolds (c : ForfeitureVoteCase) : Prop :=
  match c.charterOverride with
  | some b => b = true
  | none =>
    let eff := c.totalVotingRights - c.forfeitedVotingRights
    c.consistent ∧ eff > 0 ∧ 3 * c.yesVotingRights ≥ 2 * eff

/-- 同一规则的等价向上取整阈值表达（用于验证语义等价写法不产生误报冲突）。 -/
def art52_66_effectiveCeilForm (c : ForfeitureVoteCase) : Prop :=
  match c.charterOverride with
  | some b => b = true
  | none =>
    let eff := c.totalVotingRights - c.forfeitedVotingRights
    c.consistent ∧ eff > 0 ∧ (2 * eff + 2) / 3 ≤ c.yesVotingRights

/-- 候选解释一：原未扣减分母条件模型（保留供历史对照，不进入现行有效登记规则集）。 -/
def forfeitureUnadjustedCandidate : CnLaw.Interpretation.Candidate ForfeitureVoteCase :=
  { id := "company-52-66-unadjusted-literal"
    provisionId := "/cn/law/company_law/art52/p2+art66/p3"
    methods := [.literal]
    basis :=
      { kind := .counterfactualOrDraft
        sourceTitle := "《公司法》第52条第2款、第66条第3款未扣减分母假设对照"
        scopeNote := "仅作条件蕴涵对照，未纳入2026年登记口径与体系解释" }
    status := .supersededByAuthority
    applies := fun c => c.charterOverride = none
    holds := art52_66_unadjustedHolds }

/-- 候选解释二：结合第52、58、65、66条体系理解与国市监注发〔2026〕5号登记口径的现行有效表决权模型（适用域直接绑定 `basis.activeOn`）。 -/
def forfeitureSamr2026Candidate : CnLaw.Interpretation.Candidate ForfeitureVoteCase :=
  { id := "company-52-66-samr-2026-effective-voting"
    provisionId := "/cn/law/company_law/art52/p2+art66/p3"
    methods := [.systematic, .purposive]
    basis := forfeitureSamr2026Basis
    status := .activeAuthoritative
    applies := fun c => forfeitureSamr2026Basis.activeOn c.registrationDate = true
    holds := art52_66_effectiveHolds }

/-- 挂载在同一法条标识上的双分支候选解释列表。 -/
def forfeitureCandidates : List (CnLaw.Interpretation.Candidate ForfeitureVoteCase) :=
  [forfeitureUnadjustedCandidate, forfeitureSamr2026Candidate]

/-- 登记规范生效边界：2026年4月30日尚未启用，2026年5月1日起进入适用区间。 -/
theorem art52_art66_samr2026_active_boundaries :
    forfeitureSamr2026Basis.activeOn 20260430 = false ∧
    forfeitureSamr2026Basis.activeOn 20260501 = true := by
  decide

/-- 适用域隔离验证：2026年5月1日启用前（如 2026年4月30日），国市监注发〔2026〕5号候选不覆盖该历史域。 -/
theorem art52_art66_samr2026_not_applicable_before_effective_date :
    ¬ forfeitureSamr2026Candidate.appliesTo (fun c => c.registrationDate = 20260430) := by
  intro happ
  have h := happ ⟨20260430, 100_000_000, 100, 40, 60, none⟩ rfl
  simp [forfeitureSamr2026Candidate, forfeitureSamr2026Basis,
    CnLaw.Interpretation.AuthorityBasis.activeOn, samr2026EffectiveDate] at h

/-- 交叉相乘与向上取整阈值两种等价写法在全域语义等价。 -/
theorem art52_art66_effective_equiv_ceil :
    CnLaw.Interpretation.EquivalentOn (fun _ => True)
      art52_66_effectiveHolds art52_66_effectiveCeilForm := by
  intro c _
  cases hch : c.charterOverride with
  | some b =>
    simp [art52_66_effectiveHolds, art52_66_effectiveCeilForm, hch]
  | none =>
    simp only [art52_66_effectiveHolds, art52_66_effectiveCeilForm, hch]
    constructor <;> intro ⟨hcons, heff, hcmp⟩ <;> exact ⟨hcons, heff, by omega⟩

/-- 等价数学表达不会触发 `Interpretation.DisagreeOn` 误报冲突。 -/
theorem art52_art66_effective_no_false_conflict :
    ¬ CnLaw.Interpretation.DisagreeOn (fun _ => True)
      art52_66_effectiveHolds art52_66_effectiveCeilForm :=
  CnLaw.Interpretation.not_disagree_of_equivalent _ _ _ art52_art66_effective_equiv_ceil

/-- 扣除失权股权后，只要仍有有效表决权且章程未另作否定安排，剩余有效表决权全体赞成恒通过三分之二门槛。 -/
theorem art52_art66_effective_unanimous_passes (c : ForfeitureVoteCase)
    (hch : c.charterOverride = none)
    (hrem : c.forfeitedVotingRights < c.totalVotingRights)
    (hun : c.yesVotingRights = c.totalVotingRights - c.forfeitedVotingRights) :
    art52_66_effectiveHolds c := by
  simp only [art52_66_effectiveHolds, ForfeitureVoteCase.consistent, hch, hun]
  omega

/-- 全称边界（一）：当全部表决权均已失权或输入失权数不小于总数时（无剩余有效表决权），减资表决恒不成立。 -/
theorem art52_art66_effective_zero_remaining_false (c : ForfeitureVoteCase)
    (hch : c.charterOverride = none)
    (hzero : c.totalVotingRights ≤ c.forfeitedVotingRights) :
    ¬ art52_66_effectiveHolds c := by
  simp only [art52_66_effectiveHolds, ForfeitureVoteCase.consistent, hch]
  omega

/-- 全称边界（二）：若计票畸形（赞成票超过剩余有效表决权，例如误将已失权票计入赞成票），表决恒不成立。 -/
theorem art52_art66_effective_exceeds_remaining_false (c : ForfeitureVoteCase)
    (hch : c.charterOverride = none)
    (hover : c.totalVotingRights - c.forfeitedVotingRights < c.yesVotingRights) :
    ¬ art52_66_effectiveHolds c := by
  simp only [art52_66_effectiveHolds, ForfeitureVoteCase.consistent, hch]
  omega

/-- 全称反面验证：即使扣减失权分母，赞成票严格不足剩余有效表决权三分之二时，减资决议仍不通过。 -/
theorem art52_art66_effective_below_two_thirds_false (c : ForfeitureVoteCase)
    (hch : c.charterOverride = none)
    (hshort : 3 * c.yesVotingRights < 2 * (c.totalVotingRights - c.forfeitedVotingRights)) :
    ¬ art52_66_effectiveHolds c := by
  simp only [art52_66_effectiveHolds, ForfeitureVoteCase.consistent, hch]
  omega

/-- 紧致临界算例（总表决权 100、失权 40、剩余 60）：39 票赞成不通过，40 票恰达三分之二通过，畸形 80 票（超剩余）被拒。 -/
theorem art52_art66_effective_threshold_boundary :
    ¬ art52_66_effectiveHolds ⟨20260501, 100_000_000, 100, 40, 39, none⟩ ∧
    art52_66_effectiveHolds ⟨20260501, 100_000_000, 100, 40, 40, none⟩ ∧
    ¬ art52_66_effectiveHolds ⟨20260501, 100_000_000, 100, 40, 80, none⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art52_66_effectiveHolds, ForfeitureVoteCase.consistent]
  · simp [art52_66_effectiveHolds, ForfeitureVoteCase.consistent]
  · simp [art52_66_effectiveHolds, ForfeitureVoteCase.consistent]

/-- 章程另有规定时（第65条及国市监注发〔2026〕5号附件2），模型直接尊从章程约定的表决结果。 -/
theorem art52_art66_charter_override_controls (c : ForfeitureVoteCase) (b : Bool)
    (hch : c.charterOverride = some b) :
    art52_66_effectiveHolds c ↔ b = true := by
  simp [art52_66_effectiveHolds, hch]

/-- 第66条按表决权权重计票：在表决权结构不变时，改变注册资本数额不影响表决门槛判定。 -/
theorem art52_art66_voting_rights_independent_of_capital (c : ForfeitureVoteCase) (newCapFen : Nat) :
    art52_66_effectiveHolds { c with registeredCapitalFen := newCapFen } ↔
      art52_66_effectiveHolds c := by
  cases hch : c.charterOverride <;> simp [art52_66_effectiveHolds, ForfeitureVoteCase.consistent, hch]

/-- 失权比例超过三分之一且其余有效表决权全票赞成时，未扣减对照口径与现行有效口径在共同适用域上产生真实语义分歧。 -/
theorem art52_art66_branches_disagree_above_one_third :
    CnLaw.Interpretation.DisagreeOn
      (fun c =>
        forfeitureSamr2026Candidate.applies c ∧
        c.charterOverride = none ∧
        c.forfeitedVotingRights < c.totalVotingRights ∧
        3 * c.forfeitedVotingRights > c.totalVotingRights ∧
        c.yesVotingRights = c.totalVotingRights - c.forfeitedVotingRights)
      art52_66_unadjustedHolds art52_66_effectiveHolds := by
  refine ⟨⟨20260501, 100_000_000, 100, 40, 60, none⟩, ?_, ?_⟩
  · simp [forfeitureSamr2026Candidate, forfeitureSamr2026Basis,
      CnLaw.Interpretation.AuthorityBasis.activeOn, samr2026EffectiveDate]
  · right
    refine ⟨?_, ?_⟩
    · simp [art52_66_effectiveHolds, ForfeitureVoteCase.consistent]
    · simp [art52_66_unadjustedHolds]

/--
防误报核心结论：在国市监注发〔2026〕5号启用后的适用域（`forfeitureSamr2026Candidate.applies`）上，
“失权超三分之一必然导致减资死锁”不再是跨现行解释稳健成立的性质（`¬ RobustPropertyOn`）。
-/
theorem art52_art66_deadlock_not_robust :
    ¬ CnLaw.Interpretation.RobustPropertyOn
      forfeitureSamr2026Candidate.applies
      forfeitureCandidates
      (fun R =>
        ∀ c : ForfeitureVoteCase,
          forfeitureSamr2026Candidate.applies c →
          c.charterOverride = none →
          c.forfeitedVotingRights < c.totalVotingRights →
          3 * c.forfeitedVotingRights > c.totalVotingRights →
          c.yesVotingRights = c.totalVotingRights - c.forfeitedVotingRights →
          ¬ R c) := by
  apply CnLaw.Interpretation.single_branch_failure_refutes_robustOn
    forfeitureSamr2026Candidate.applies forfeitureCandidates forfeitureSamr2026Candidate
  · simp [forfeitureCandidates]
  · rfl
  · intro _ hx
    exact hx
  · intro hdead
    let sample : ForfeitureVoteCase := ⟨20260501, 100_000_000, 100, 40, 60, none⟩
    have happ : forfeitureSamr2026Candidate.applies sample := by
      simp [forfeitureSamr2026Candidate, forfeitureSamr2026Basis,
        CnLaw.Interpretation.AuthorityBasis.activeOn, samr2026EffectiveDate, sample]
    have hpass : art52_66_effectiveHolds sample := by
      simp [art52_66_effectiveHolds, ForfeitureVoteCase.consistent, sample]
    exact hdead sample happ rfl (by decide) (by decide) rfl hpass

/-- The same two candidates leave this older registration case unresolved. -/
theorem art52_art66_older_registration_conclusion_open (c : ForfeitureVoteCase)
    (hday : c.registrationDate < samr2026EffectiveDate) (outcome : Prop) :
    ¬ CnLaw.Interpretation.ConclusionAt forfeitureCandidates c.registrationDate c outcome := by
  intro h
  obtain ⟨cand, hmem, helig⟩ := h.1
  simp [forfeitureCandidates] at hmem
  rcases hmem with rfl | rfl
  · simp [CnLaw.Interpretation.Candidate.eligibleAt, forfeitureUnadjustedCandidate,
      CnLaw.Interpretation.Candidate.isCurrent,
      CnLaw.Interpretation.CandidateStatus.inCurrentRuleSet] at helig
  · have hinactive : forfeitureSamr2026Basis.activeOn c.registrationDate = false :=
      CnLaw.Interpretation.authority_activeOn_before_start_false
        forfeitureSamr2026Basis samr2026EffectiveDate c.registrationDate rfl hday
    exact CnLaw.Interpretation.inactive_source_not_eligible
      forfeitureSamr2026Candidate c.registrationDate c hinactive helig

/-- On and after the change, eligible branches give the effective-vote result. -/
theorem art52_art66_registration_conclusion (c : ForfeitureVoteCase)
    (hday : samr2026EffectiveDate ≤ c.registrationDate) :
    CnLaw.Interpretation.ConclusionAt forfeitureCandidates c.registrationDate c
      (art52_66_effectiveHolds c) := by
  have helig : forfeitureSamr2026Candidate.eligibleAt c.registrationDate c := by
    simp [CnLaw.Interpretation.Candidate.eligibleAt, forfeitureSamr2026Candidate,
      CnLaw.Interpretation.Candidate.isCurrent, CnLaw.Interpretation.CandidateStatus.inCurrentRuleSet,
      forfeitureSamr2026Basis, CnLaw.Interpretation.AuthorityBasis.activeOn, hday]
  refine ⟨⟨forfeitureSamr2026Candidate, by simp [forfeitureCandidates], helig⟩, ?_⟩
  intro cand hmem h
  simp [forfeitureCandidates] at hmem
  rcases hmem with rfl | rfl
  · simp [CnLaw.Interpretation.Candidate.eligibleAt, forfeitureUnadjustedCandidate,
      CnLaw.Interpretation.Candidate.isCurrent,
      CnLaw.Interpretation.CandidateStatus.inCurrentRuleSet] at h
  · exact Iff.rfl

end CnLaw.Semantics.CompanyLaw
