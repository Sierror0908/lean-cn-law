import CnLaw.Kernel.Basic

/-!
# CnLaw.Semantics.CompanyReservesWaterfall — 《中华人民共和国公司法》第210、214条第2款、第225条公积金提取、补亏顺位与简易减资分红限制核验

基于国家法律法规数据库现行逐字文本（2023年12月29日修订，2024年7月1日起施行）及财政部
《关于公司法、外商投资法施行后有关财务处理问题的通知》（财资〔2025〕101号，2025年6月9日印发），
在既有 `CnLaw/Semantics/CivilCommercial/Company/CompanyLaw.lean`（第214条第3款 25% 转增留存底线等）与
`CnLaw/Semantics/CivilCommercial/Company/CompanyTransactions.lean` 之外，独立核验三条互不重叠的刚性财务算术规则：

1. **第210条（法定公积金 10% 提取、50% 停提临界双口径对照与年度利润分配守恒）**：
   - 第210条第2款：先用当年税后利润弥补以前年度亏损；
   - 第210条第1款：按补亏后利润的 10% 提取并列入法定公积金（累计达注册资本 50% 以上可不再提取），
     对比“字面条件触发（未满 50% 仍全额提 10%）”与作为假设对照的“差额补足封顶（不超过补足至 50% 所需差额）”两种口径；
   - 第210条第3–4款：年度利润在补亏、法定公积金、任意公积金、股东分红与未分配结转之间严格守恒，且未弥补以前年度亏损前不得分配利润。
2. **第214条第2款与第225条第1–2款（严格补亏顺位瀑布与简易减资合规检验）**：
   - 依第214条第2款及财资〔2025〕101号一（一），以期末未分配利润负数弥补至零为限，严格按
     “任意公积金 → 法定公积金 → 合规可补亏资本公积金 → 简易减资补亏”逐级冲减；
   - 检验简易减资补亏的前置耗尽条件、正注册资本底线保留、不得向股东分配、不得免除股东出资义务及决议后 30 日内公告要求。
3. **第225条第3款与第210条第1款联动（简易减资后分红禁令、5 倍利润解禁下界与交叉义务）**：
   - 依法执行简易减资补亏后，因任意与法定公积金已清零且存续注册资本为正，减资完成瞬间必触发现行第225条第3款分红禁令；
   - 若仅靠每年提取税后利润 10% 的法定公积金（不另提任意公积金），解除分红禁令至少需累计实现新注册资本 5 倍的税后利润；
   - 若经股东会决议同时提取任意公积金（第210条第3款），累计利润达新注册资本 0.5 倍即可解除第225条第3款分红禁令，
     但在法定公积金本身单独达到注册资本 50% 之前，第210条第1款的法定公积金提取义务仍不免除。

方法论与精度边界：
- 所有金额均以整数“分”（`1 元 = 100 分`）表示，所有法定比例门槛均采用精确整数交叉相乘（`2 * s ≥ c`、`10 * s ≥ b`）；
- 无效边界输入（如注册资本为 0、保留注册资本底线为 0 或高于现注册资本）统一经 `Option` 返回 `none`；
- 本模块核验法定财务算术约束与顺位不变量；公司决议程序合法性、特定资本公积金项目是否属于财资〔2025〕101号所列可补亏范围、
  第210条第4款具体分红比例约定以及第211条/第226条违规返还赔偿责任均由外部法学与审计程序核实。
-/

namespace CnLaw.Semantics.CompanyLaw.ReservesWaterfall

/-! ## 一、第210条：先补亏、10% 法定公积金提取、50% 停提双口径与利润分配守恒 -/

/-- 法定公积金累计额是否已达到公司注册资本的 50% 以上（精确交叉相乘，`《公司法》第210条第1款`）。 -/
def statReserve50PctReached (statReserveFen regCapitalFen : Nat) : Bool :=
  decide (2 * statReserveFen ≥ regCapitalFen)

/-- 达到注册资本 50% 所需的最小整数分额（`⌈regCap / 2⌉`）。 -/
def halfRegCapitalCeilFen (regCapitalFen : Nat) : Nat :=
  (regCapitalFen + 1) / 2

/-- 满足不少于利润 10%（`10 * s ≥ base`）所需的最小整数分额（`⌈base / 10⌉`）。 -/
def tenPctCeilFen (baseFen : Nat) : Nat :=
  (baseFen + 9) / 10

/-- 当年税后利润实际用于弥补以前年度亏损的金额（`《公司法》第210条第2款`）。 -/
def priorLossCoveredByProfit (currentProfitFen priorLossFen : Nat) : Nat :=
  min currentProfitFen priorLossFen

/-- 先用当年税后利润弥补以前年度亏损后的剩余税后利润基数（`《公司法》第210条第2款`）。 -/
def profitAfterPriorLossFen (currentProfitFen priorLossFen : Nat) : Nat :=
  currentProfitFen - priorLossFen

/-- 经当年税后利润抵减后仍未弥补的以前年度亏损余额。 -/
def remainingPriorLossAfterProfit (currentProfitFen priorLossFen : Nat) : Nat :=
  priorLossFen - min currentProfitFen priorLossFen

/-- 第210条第1款 50% 停提临界点的法条字面条件与一项假设：
- `literalThreshold`：字面条件触发（提取前累计未达 50% 时，将补亏后利润的 10% 按分向上取整作为核验基准）；
- `cappedTopUp`：假设的差额补足封顶（提取前未达 50% 时，仅提取“补足至 50% 所需差额”与“利润 10%”之较小值）。 -/
inductive ReserveCapMode where
  | literalThreshold
  | cappedTopUp
  deriving DecidableEq, Repr

/-- 第210条年度利润分配核算输入（单位：分）。 -/
structure AnnualProfitInput where
  /-- 公司注册资本（须为正；0 返回 `none`）。 -/
  regCapitalFen : Nat
  /-- 提取前法定公积金累计余额。 -/
  priorStatReserveFen : Nat
  /-- 当年经审计税后利润（非负）。 -/
  currentProfitFen : Nat
  /-- 拟先以当年利润弥补的以前年度未弥补亏损额。 -/
  priorLossFen : Nat
  deriving DecidableEq, Repr

/-- 计算第210条第1–2款下的法定公积金最低提取额（单位：分）。
注册资本为 0 时返回 `none`。 -/
def minStatutoryReserveFen (mode : ReserveCapMode) (inp : AnnualProfitInput) : Option Nat :=
  if inp.regCapitalFen = 0 then
    none
  else if statReserve50PctReached inp.priorStatReserveFen inp.regCapitalFen then
    some 0
  else
    let base := profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen
    let tenPct := tenPctCeilFen base
    match mode with
    | .literalThreshold => some tenPct
    | .cappedTopUp => some (min tenPct (halfRegCapitalCeilFen inp.regCapitalFen - inp.priorStatReserveFen))

/-- 扣除法定公积金最低提取额后的最大剩余可分配（含待提任意公积金）利润额（单位：分）。 -/
def maxPostStatutoryProfitFen (mode : ReserveCapMode) (inp : AnnualProfitInput) : Option Nat :=
  (minStatutoryReserveFen mode inp).map fun req =>
    profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen - req

/-- 年度利润分配方案（补亏后剩余税后利润的四项去向，单位：分）。 -/
structure ProfitAllocationPlan where
  /-- 实际提取法定公积金。 -/
  statutoryReserveFen : Nat
  /-- 经股东会决议提取的任意公积金（第210条第3款）。 -/
  discretionaryReserveFen : Nat
  /-- 拟向股东分配的利润（第210条第4款）。 -/
  dividendFen : Nat
  /-- 留存未分配利润结转额。 -/
  retainedUndistributedFen : Nat
  deriving DecidableEq, Repr

/-- 检验年度利润分配方案是否符合第210条法定公积金最低提取要求与金额守恒。
注册资本为 0 时返回 `none`。超出法定提取额的部分按任意公积金的法律条件另行核实。 -/
def profitAllocationFloorAndBalance (mode : ReserveCapMode) (inp : AnnualProfitInput)
    (plan : ProfitAllocationPlan) : Option Bool :=
  (minStatutoryReserveFen mode inp).map fun req =>
    let base := profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen
    decide (req ≤ plan.statutoryReserveFen ∧
      plan.statutoryReserveFen + plan.discretionaryReserveFen +
        plan.dividendFen + plan.retainedUndistributedFen = base)

/-- 定理 1.1：精确交叉相乘 `2 * s ≥ c` 与按分上取整阈值 `⌈c / 2⌉ ≤ s` 严格等价。 -/
theorem halfRegCapitalCeilFen_iff (statReserve regCap : Nat) :
    statReserve50PctReached statReserve regCap = true ↔
      halfRegCapitalCeilFen regCap ≤ statReserve := by
  unfold statReserve50PctReached halfRegCapitalCeilFen
  simp only [decide_eq_true_eq]
  omega

/-- 定理 1.2：精确交叉相乘 `10 * s ≥ base` 与按分上取整阈值 `⌈base / 10⌉ ≤ s` 严格等价。 -/
theorem tenPctCeilFen_iff (extracted base : Nat) :
    10 * extracted ≥ base ↔ tenPctCeilFen base ≤ extracted := by
  unfold tenPctCeilFen
  omega

/-- 定理 1.3：按 10% 上取整的法定公积金提取额永不超过补亏后税后利润本身。 -/
theorem tenPctCeilFen_le_self (base : Nat) :
    tenPctCeilFen base ≤ base := by
  unfold tenPctCeilFen
  omega

/-- 定理 1.4：当利润基数为 10 分（0.10 元）的整数倍时，10% 上取整与整除完全一致。 -/
theorem tenPctCeilFen_eq_div_of_dvd (base : Nat) (hdvd : base % 10 = 0) :
    tenPctCeilFen base = base / 10 := by
  unfold tenPctCeilFen
  omega

/-- 定理 1.5（第210条第2款当年利润补亏守恒）：
当年税后利润与以前年度亏损各自严格守恒，不会产生重复抵减或凭空增减。 -/
theorem art210_prior_loss_absorption_conserved (profit priorLoss : Nat) :
    priorLossCoveredByProfit profit priorLoss + profitAfterPriorLossFen profit priorLoss = profit ∧
    priorLossCoveredByProfit profit priorLoss + remainingPriorLossAfterProfit profit priorLoss = priorLoss := by
  unfold priorLossCoveredByProfit profitAfterPriorLossFen remainingPriorLossAfterProfit
  omega

/-- 定理 1.6（第210条输入防御校验）：
法定公积金最低提取额、最大剩余可分配利润及年度利润分配方案核验返回 `none`，当且仅当注册资本为 0。 -/
theorem art210_none_iff (mode : ReserveCapMode) (inp : AnnualProfitInput)
    (plan : ProfitAllocationPlan) :
    (minStatutoryReserveFen mode inp = none ↔ inp.regCapitalFen = 0) ∧
    (maxPostStatutoryProfitFen mode inp = none ↔ inp.regCapitalFen = 0) ∧
    (profitAllocationFloorAndBalance mode inp plan = none ↔ inp.regCapitalFen = 0) := by
  have hmin : minStatutoryReserveFen mode inp = none ↔ inp.regCapitalFen = 0 := by
    unfold minStatutoryReserveFen
    by_cases h0 : inp.regCapitalFen = 0
    · simp [h0]
    · by_cases h50 : statReserve50PctReached inp.priorStatReserveFen inp.regCapitalFen = true
      · simp [h0, h50]
      · cases mode <;> simp [h0, h50]
  refine ⟨hmin, ?_, ?_⟩
  · unfold maxPostStatutoryProfitFen
    rw [Option.map_eq_none_iff]
    exact hmin
  · unfold profitAllocationFloorAndBalance
    rw [Option.map_eq_none_iff]
    exact hmin

/-- 定理 1.7（第210条第2款未弥补亏损阻断效应）：
当注册资本为正且当年税后利润不足以弥补以前年度亏损（`currentProfitFen ≤ priorLossFen`）时，
两种口径下的法定公积金提取额与最大可分配利润均为 0。 -/
theorem art210_no_profit_after_loss_zero_extraction (mode : ReserveCapMode) (inp : AnnualProfitInput)
    (hcap : 0 < inp.regCapitalFen) (hloss : inp.currentProfitFen ≤ inp.priorLossFen) :
    minStatutoryReserveFen mode inp = some 0 ∧
    maxPostStatutoryProfitFen mode inp = some 0 := by
  have hne : inp.regCapitalFen ≠ 0 := by omega
  have hbase : profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen = 0 := by
    unfold profitAfterPriorLossFen
    omega
  have hten : tenPctCeilFen 0 = 0 := by decide
  unfold maxPostStatutoryProfitFen minStatutoryReserveFen
  by_cases h50 : statReserve50PctReached inp.priorStatReserveFen inp.regCapitalFen = true
  · simp [hne, h50, hbase]
  · cases mode <;> simp [hne, h50, hbase, hten]

/-- 定理 1.8（第210条第1款 50% 停提线全称临界跳变——字面口径）：
对任意注册资本 `regCap ≥ 2`（分）及任意补亏后有正利润（`priorLoss < profit`）的年度核算：
令 `thr := halfRegCapitalCeilFen regCap`，在字面条件触发口径下，当提取前法定公积金从 `thr - 1`
增加 1 分至 `thr` 时，最低法定提取额从 `tenPctCeilFen (profit - priorLoss)` 骤降至 `0`，
最大剩余可分配利润发生等于 `tenPctCeilFen (profit - priorLoss)` 的严格跃升。 -/
theorem art210_literal_50pct_cliff_universal (regCap profit priorLoss : Nat)
    (hcap : 2 ≤ regCap) (hnet : priorLoss < profit) :
    let thr := halfRegCapitalCeilFen regCap
    let base := profitAfterPriorLossFen profit priorLoss
    let req := tenPctCeilFen base
    let inpBelow : AnnualProfitInput := ⟨regCap, thr - 1, profit, priorLoss⟩
    let inpAt : AnnualProfitInput := ⟨regCap, thr, profit, priorLoss⟩
    minStatutoryReserveFen .literalThreshold inpBelow = some req ∧
    minStatutoryReserveFen .literalThreshold inpAt = some 0 ∧
    maxPostStatutoryProfitFen .literalThreshold inpBelow = some (base - req) ∧
    maxPostStatutoryProfitFen .literalThreshold inpAt = some base ∧
    (base - req) + req = base ∧
    base - req < base := by
  dsimp only
  have hne : regCap ≠ 0 := by omega
  have hbelow : statReserve50PctReached (halfRegCapitalCeilFen regCap - 1) regCap = false := by
    unfold statReserve50PctReached halfRegCapitalCeilFen
    simp only [decide_eq_false_iff_not]
    omega
  have hat : statReserve50PctReached (halfRegCapitalCeilFen regCap) regCap = true := by
    unfold statReserve50PctReached halfRegCapitalCeilFen
    simp only [decide_eq_true_eq]
    omega
  have hreqPos : 0 < tenPctCeilFen (profitAfterPriorLossFen profit priorLoss) := by
    unfold tenPctCeilFen profitAfterPriorLossFen
    omega
  have hreqLe : tenPctCeilFen (profitAfterPriorLossFen profit priorLoss) ≤
      profitAfterPriorLossFen profit priorLoss :=
    tenPctCeilFen_le_self _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [minStatutoryReserveFen, hne, hbelow]
  · simp [minStatutoryReserveFen, hne, hat]
  · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, hbelow]
  · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, hat]
  · omega
  · omega

/-- 定理 1.9（第210条第1款双口径具体算例）：
注册资本 100 万元（`100_000_000` 分）、当年补亏后税后利润 100 万元：
- 法定公积金 499,999.99 元（差 1 分满 50%）时，字面口径需提 10 万元（剩 90 万元可分配），
  差额补足口径仅需提 0.01 元（剩 999,999.99 元可分配）；
- 法定公积金 500,000.00 元（刚满 50%）时，两种口径均允许不提（剩 100 万元可分配）。 -/
theorem art210_literal_vs_capped_concrete :
    let inpBelow : AnnualProfitInput := ⟨100_000_000, 49_999_999, 100_000_000, 0⟩
    let inpAt : AnnualProfitInput := ⟨100_000_000, 50_000_000, 100_000_000, 0⟩
    minStatutoryReserveFen .literalThreshold inpBelow = some 10_000_000 ∧
    maxPostStatutoryProfitFen .literalThreshold inpBelow = some 90_000_000 ∧
    minStatutoryReserveFen .cappedTopUp inpBelow = some 1 ∧
    maxPostStatutoryProfitFen .cappedTopUp inpBelow = some 99_999_999 ∧
    minStatutoryReserveFen .literalThreshold inpAt = some 0 ∧
    minStatutoryReserveFen .cappedTopUp inpAt = some 0 ∧
    maxPostStatutoryProfitFen .literalThreshold inpAt = some 100_000_000 ∧
    maxPostStatutoryProfitFen .cappedTopUp inpAt = some 100_000_000 := by
  decide

/-- 定理 1.10（差额补足封顶口径的全局单调性）：
在正注册资本下，采用假设的差额补足封顶口径时，提取前法定公积金余额 `s₁ ≤ s₂`
必使最低法定提取额单调不增、最大剩余可分配利润单调不减，彻底消除 50% 临界跳变。 -/
theorem art210_capped_monotone_distributable (regCap s₁ s₂ profit priorLoss : Nat)
    (hcap : 0 < regCap) (hle : s₁ ≤ s₂) :
    let inp₁ : AnnualProfitInput := ⟨regCap, s₁, profit, priorLoss⟩
    let inp₂ : AnnualProfitInput := ⟨regCap, s₂, profit, priorLoss⟩
    ∃ req₁ req₂ dist₁ dist₂,
      minStatutoryReserveFen .cappedTopUp inp₁ = some req₁ ∧
      minStatutoryReserveFen .cappedTopUp inp₂ = some req₂ ∧
      maxPostStatutoryProfitFen .cappedTopUp inp₁ = some dist₁ ∧
      maxPostStatutoryProfitFen .cappedTopUp inp₂ = some dist₂ ∧
      req₂ ≤ req₁ ∧ dist₁ ≤ dist₂ := by
  dsimp only
  have hne : regCap ≠ 0 := by omega
  let base := profitAfterPriorLossFen profit priorLoss
  let tenPct := tenPctCeilFen base
  let thr := halfRegCapitalCeilFen regCap
  by_cases h1 : statReserve50PctReached s₁ regCap = true
  · have h2 : statReserve50PctReached s₂ regCap = true := by
      unfold statReserve50PctReached at h1 ⊢
      simp only [decide_eq_true_eq] at h1 ⊢
      omega
    refine ⟨0, 0, base, base, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · simp [minStatutoryReserveFen, hne, h1]
    · simp [minStatutoryReserveFen, hne, h2]
    · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, h1, base]
    · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, h2, base]
  · have h1f : statReserve50PctReached s₁ regCap = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : statReserve50PctReached s₂ regCap = true
    · refine ⟨min tenPct (thr - s₁), 0, base - min tenPct (thr - s₁), base, ?_, ?_, ?_, ?_, by omega, by omega⟩
      · simp [minStatutoryReserveFen, hne, h1f, base, tenPct, thr]
      · simp [minStatutoryReserveFen, hne, h2]
      · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, h1f, base, tenPct, thr]
      · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, h2, base]
    · have h2f : statReserve50PctReached s₂ regCap = false := Bool.eq_false_iff.mpr h2
      refine ⟨min tenPct (thr - s₁), min tenPct (thr - s₂),
              base - min tenPct (thr - s₁), base - min tenPct (thr - s₂),
              ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [minStatutoryReserveFen, hne, h1f, base, tenPct, thr]
      · simp [minStatutoryReserveFen, hne, h2f, base, tenPct, thr]
      · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, h1f, base, tenPct, thr]
      · simp [maxPostStatutoryProfitFen, minStatutoryReserveFen, hne, h2f, base, tenPct, thr]
      · omega
      · omega

/-- 定理 1.11（差额补足口径精确封顶无超提）：
在差额补足封顶口径下，若提取前法定公积金低于 50% 阈值，则提取后的法定公积金累计额绝不超过
`halfRegCapitalCeilFen regCap`；且一旦利润 10% 足以补足差额，提取后恰好精确达到 50% 阈值。 -/
theorem art210_capped_never_overshoots_50pct (inp : AnnualProfitInput) (req : Nat)
    (hbelow : inp.priorStatReserveFen < halfRegCapitalCeilFen inp.regCapitalFen)
    (hreq : minStatutoryReserveFen .cappedTopUp inp = some req) :
    inp.priorStatReserveFen + req ≤ halfRegCapitalCeilFen inp.regCapitalFen ∧
    (halfRegCapitalCeilFen inp.regCapitalFen - inp.priorStatReserveFen ≤
        tenPctCeilFen (profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen) →
      inp.priorStatReserveFen + req = halfRegCapitalCeilFen inp.regCapitalFen) := by
  unfold minStatutoryReserveFen at hreq
  by_cases h0 : inp.regCapitalFen = 0
  · simp [h0] at hreq
  · have h50 : statReserve50PctReached inp.priorStatReserveFen inp.regCapitalFen = false := by
      unfold halfRegCapitalCeilFen at hbelow
      unfold statReserve50PctReached
      simp only [decide_eq_false_iff_not]
      omega
    simp [h0, h50] at hreq
    subst hreq
    constructor <;> omega

/-- 定理 1.12（非临界区间双口径零回退等价）：
凡提取前法定公积金已满 50%，或提取前余额加上利润 10% 仍不超过 50% 阈值的区间，
字面触发口径与差额补足封顶口径的计算结果完全一致。 -/
theorem art210_capped_agrees_away_from_cap (inp : AnnualProfitInput)
    (haway : halfRegCapitalCeilFen inp.regCapitalFen ≤ inp.priorStatReserveFen ∨
      inp.priorStatReserveFen +
        tenPctCeilFen (profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen) ≤
        halfRegCapitalCeilFen inp.regCapitalFen) :
    minStatutoryReserveFen .cappedTopUp inp = minStatutoryReserveFen .literalThreshold inp ∧
    maxPostStatutoryProfitFen .cappedTopUp inp = maxPostStatutoryProfitFen .literalThreshold inp := by
  unfold maxPostStatutoryProfitFen minStatutoryReserveFen
  by_cases h0 : inp.regCapitalFen = 0
  · simp [h0]
  · by_cases h50 : statReserve50PctReached inp.priorStatReserveFen inp.regCapitalFen = true
    · simp [h0, h50]
    · have h50f : statReserve50PctReached inp.priorStatReserveFen inp.regCapitalFen = false :=
        Bool.eq_false_iff.mpr h50
      have hlt : inp.priorStatReserveFen < halfRegCapitalCeilFen inp.regCapitalFen := by
        unfold statReserve50PctReached at h50f
        unfold halfRegCapitalCeilFen
        simp only [decide_eq_false_iff_not] at h50f
        omega
      have hle : tenPctCeilFen (profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen) ≤
          halfRegCapitalCeilFen inp.regCapitalFen - inp.priorStatReserveFen := by
        rcases haway with hge | hsum
        · omega
        · omega
      simp [h0, h50f, Nat.min_eq_left hle]

/-- 定理 1.13（第210条第1–4款年度利润分配守恒与分红上界）：
任意通过 `profitAllocationFloorAndBalance` 核验的年度利润分配方案满足：
1. 注册资本为正；
2. 弥补以前年度亏损、法定公积金、任意公积金、股东分红与未分配结转五项之和恒等于当年税后利润总额；
3. 股东分红总额不超过扣除法定公积金最低提取额后的剩余可分配利润。 -/
theorem art210_allocation_conserved (mode : ReserveCapMode) (inp : AnnualProfitInput)
    (plan : ProfitAllocationPlan)
    (hvalid : profitAllocationFloorAndBalance mode inp plan = some true) :
    0 < inp.regCapitalFen ∧
    priorLossCoveredByProfit inp.currentProfitFen inp.priorLossFen +
      plan.statutoryReserveFen + plan.discretionaryReserveFen +
      plan.dividendFen + plan.retainedUndistributedFen = inp.currentProfitFen ∧
    ∃ req, minStatutoryReserveFen mode inp = some req ∧
      req ≤ plan.statutoryReserveFen ∧
      plan.dividendFen ≤ profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen - req := by
  unfold profitAllocationFloorAndBalance at hvalid
  cases hreq : minStatutoryReserveFen mode inp with
  | none =>
    simp [hreq] at hvalid
  | some req =>
    simp [hreq, decide_eq_true_eq] at hvalid
    have hpos : 0 < inp.regCapitalFen := by
      have hne : inp.regCapitalFen ≠ 0 := by
        intro h0
        have hnone := (art210_none_iff mode inp plan).1.mpr h0
        rw [hreq] at hnone
        cases hnone
      omega
    have hcons := (art210_prior_loss_absorption_conserved inp.currentProfitFen inp.priorLossFen).1
    refine ⟨hpos, ?_, req, rfl, hvalid.1, ?_⟩
    · omega
    · omega

/-- 定理 1.14（第210条第2款无盈利余额禁分红）：
若当年税后利润未超过以前年度亏损，则任何合规年度分配方案的法定公积金提取、任意公积金提取、
股东分红与未分配结转必然全部为 0。 -/
theorem art210_no_dividend_when_loss_uncovered (mode : ReserveCapMode) (inp : AnnualProfitInput)
    (plan : ProfitAllocationPlan)
    (hloss : inp.currentProfitFen ≤ inp.priorLossFen)
    (hvalid : profitAllocationFloorAndBalance mode inp plan = some true) :
    plan.statutoryReserveFen = 0 ∧
    plan.discretionaryReserveFen = 0 ∧
    plan.dividendFen = 0 ∧
    plan.retainedUndistributedFen = 0 := by
  unfold profitAllocationFloorAndBalance at hvalid
  cases hreq : minStatutoryReserveFen mode inp with
  | none =>
    simp [hreq] at hvalid
  | some req =>
    simp [hreq, decide_eq_true_eq] at hvalid
    have hbase : profitAfterPriorLossFen inp.currentProfitFen inp.priorLossFen = 0 := by
      unfold profitAfterPriorLossFen
      omega
    omega

/-! ## 二、第214条第2款（联动财资〔2025〕101号）与第225条第1–2款：严格补亏顺位瀑布与简易减资核验 -/

/-- 补亏方案启用的法定工具层级（嵌套递进，杜绝越级组合）：
- `surplusReservesOnly`：仅动用盈余公积（任意公积金 → 法定公积金）；
- `withEligibleCapReserve`：第214条第2款 + 财资〔2025〕101号（再动用合规可补亏资本公积金）；
- `withSimpleReduction`：第214条第2款 + 第225条第1款（公积金耗尽后仍有亏损时，启动简易减资补亏）。 -/
inductive LossCoverScope where
  | surplusReservesOnly
  | withEligibleCapReserve
  | withSimpleReduction
  deriving DecidableEq, Repr

/-- 补亏顺位瀑布输入状态（单位：分）。 -/
structure LossCoverInput where
  /-- 经审计期末未分配利润负数绝对值（以弥补至零为限）。 -/
  initialLossFen : Nat
  /-- 任意公积金余额。 -/
  discReserveFen : Nat
  /-- 法定公积金余额。 -/
  statReserveFen : Nat
  /-- 依第214条第2款及财资〔2025〕101号一（一）可用于补亏的资本公积金净额（不含特定股东专享、限定用途或附条件未定数额）。 -/
  eligibleCapReserveFen : Nat
  /-- 现行注册资本。 -/
  regCapitalFen : Nat
  /-- 减资后须保留的最低正注册资本底线（须满足 `0 < minRemainingRegCapitalFen ≤ regCapitalFen`；如特殊行业有法定最低注册资本亦由此填入）。 -/
  minRemainingRegCapitalFen : Nat
  deriving DecidableEq, Repr

/-- 补亏顺位瀑布执行结果（单位：分）。 -/
structure LossCoverResult where
  coveredByDisc : Nat
  coveredByStat : Nat
  coveredByCap : Nat
  coveredBySimpleRed : Nat
  remDisc : Nat
  remStat : Nat
  remCap : Nat
  remRegCap : Nat
  remLoss : Nat
  deriving DecidableEq, Repr

/-- 按《公司法》第214条第2款、财资〔2025〕101号一（一）及第225条第1款执行严格顺位补亏瀑布：
`任意公积金 → 法定公积金 → 合规可补亏资本公积金 → 简易减资补亏（保留正注册资本底线）`。
若 `minRemainingRegCapitalFen = 0` 或 `regCapitalFen < minRemainingRegCapitalFen`，返回 `none`。 -/
def coverLossWaterfall (inp : LossCoverInput) (scope : LossCoverScope) : Option LossCoverResult :=
  if inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen then
    none
  else
    let cDisc := min inp.initialLossFen inp.discReserveFen
    let l1 := inp.initialLossFen - cDisc
    let cStat := min l1 inp.statReserveFen
    let l2 := l1 - cStat
    let cCap :=
      match scope with
      | .surplusReservesOnly => 0
      | .withEligibleCapReserve | .withSimpleReduction => min l2 inp.eligibleCapReserveFen
    let l3 := l2 - cCap
    let cRed :=
      match scope with
      | .withSimpleReduction => min l3 (inp.regCapitalFen - inp.minRemainingRegCapitalFen)
      | .surplusReservesOnly | .withEligibleCapReserve => 0
    let l4 := l3 - cRed
    some
      { coveredByDisc := cDisc
        coveredByStat := cStat
        coveredByCap := cCap
        coveredBySimpleRed := cRed
        remDisc := inp.discReserveFen - cDisc
        remStat := inp.statReserveFen - cStat
        remCap := inp.eligibleCapReserveFen - cCap
        remRegCap := inp.regCapitalFen - cRed
        remLoss := l4 }

/-- 第225条第1–2款简易减资金额与公告条件（单位：分、日）。 -/
structure Art225ReductionRequest where
  input : LossCoverInput
  /-- 拟减少注册资本用于补亏的数额。 -/
  plannedReductionFen : Nat
  /-- 本次减资中拟向股东分配的数额（第225条第1款要求为 0）。 -/
  distributionToShareholdersFen : Nat
  /-- 本次减资中拟免除股东缴纳出资或股款的数额（第225条第1款要求为 0）。 -/
  waivedContributionFen : Nat
  /-- 自股东会作出减资决议之日起至报纸或国家企业信用信息公示系统公告所经天数（第225条第2款要求 `≤ 30`）。 -/
  announcementDaysFromResolution : Nat
  deriving DecidableEq, Repr

/-- 检验第225条第1–2款简易减资方案的金额与公告门槛。第 2 项按账面金额模拟先补亏，实际冲减由凭证另核。
1. 注册资本与最低保留底线有效（否则返回 `none`）；
2. 依第214条第2款动用任意、法定及合规资本公积金后仍有未弥补亏损；
3. 拟减资额为正、不超过残余亏损且不突破最低注册资本底线；
4. 不得向股东分配，也不得免除股东缴纳出资或股款义务；
5. 自股东会决议之日起 30 日内公告（豁免第224条第2款债权人个别通知与清偿/担保请求程序）。 -/
def art225ReductionPlanChecks (req : Art225ReductionRequest) : Option Bool :=
  if req.input.minRemainingRegCapitalFen = 0 ∨
      req.input.regCapitalFen < req.input.minRemainingRegCapitalFen then
    none
  else
    let reservesTotal :=
      req.input.discReserveFen + req.input.statReserveFen + req.input.eligibleCapReserveFen
    some (decide (
      reservesTotal < req.input.initialLossFen ∧
      0 < req.plannedReductionFen ∧
      req.plannedReductionFen ≤ req.input.initialLossFen - reservesTotal ∧
      req.plannedReductionFen ≤ req.input.regCapitalFen - req.input.minRemainingRegCapitalFen ∧
      req.distributionToShareholdersFen = 0 ∧
      req.waivedContributionFen = 0 ∧
      req.announcementDaysFromResolution ≤ 30))

/-- Actual book entries before the reduction resolution, independently verified
against the same audited loss and the eligible reserves. Amounts are in fen. -/
structure AppliedReserves where
  discretionaryFen : Nat
  statutoryFen : Nat
  eligibleCapitalFen : Nat
  deriving DecidableEq

/-- Check the limited amount and publication conditions once the required
prior use of eligible reserves is supported by the corresponding book entries.
The resolution's legal validity is verified separately. -/
def art225AfterReservesApplied (req : Art225ReductionRequest)
    (applied : Option AppliedReserves) : Option Bool := do
  let entries ← applied
  let plan ← art225ReductionPlanChecks req
  return plan && decide
    (entries.discretionaryFen = req.input.discReserveFen ∧
     entries.statutoryFen = req.input.statReserveFen ∧
     entries.eligibleCapitalFen = req.input.eligibleCapReserveFen)

theorem art225_missing_reserve_entries (req : Art225ReductionRequest) :
    art225AfterReservesApplied req none = none := rfl

theorem art225_prior_reserve_entries_required (req : Art225ReductionRequest)
    (entries : AppliedReserves) :
    art225AfterReservesApplied req (some entries) = some true ↔
      art225ReductionPlanChecks req = some true ∧
      entries.discretionaryFen = req.input.discReserveFen ∧
      entries.statutoryFen = req.input.statReserveFen ∧
      entries.eligibleCapitalFen = req.input.eligibleCapReserveFen := by
  cases h : art225ReductionPlanChecks req with
  | none => simp [art225AfterReservesApplied, h]
  | some plan => cases plan <;> simp [art225AfterReservesApplied, h]

theorem art225_plan_and_actual_entries_differ :
    let req : Art225ReductionRequest := ⟨⟨100, 10, 10, 0, 200, 1⟩, 1, 0, 0, 0⟩
    art225ReductionPlanChecks req = some true ∧
    art225AfterReservesApplied req none = none ∧
    art225AfterReservesApplied req (some ⟨0, 0, 0⟩) = some false ∧
    art225AfterReservesApplied req (some ⟨10, 10, 0⟩) = some true := by decide

/-- 定理 2.1（补亏瀑布输入防御校验）：
`coverLossWaterfall` 返回 `none`，当且仅当最低保留注册资本底线为 0 或现注册资本低于该底线。 -/
theorem loss_waterfall_none_iff (inp : LossCoverInput) (scope : LossCoverScope) :
    coverLossWaterfall inp scope = none ↔
      inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen := by
  unfold coverLossWaterfall
  by_cases h : inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen
  · simp [h]
  · simp [h]

/-- 定理 2.2（补亏瀑布全账目守恒与正资本底线不变量）：
对任意合规输入与工具层级，亏损总额、三类公积金账户、注册资本账户均严格守恒，
且减资后注册资本恒不低于 `minRemainingRegCapitalFen`（从而严格大于 0），总补亏额不超过初始亏损（弥补至零为限）。 -/
theorem loss_waterfall_conserved (inp : LossCoverInput) (scope : LossCoverScope) (r : LossCoverResult)
    (h : coverLossWaterfall inp scope = some r) :
    r.coveredByDisc + r.coveredByStat + r.coveredByCap + r.coveredBySimpleRed + r.remLoss =
      inp.initialLossFen ∧
    r.coveredByDisc + r.remDisc = inp.discReserveFen ∧
    r.coveredByStat + r.remStat = inp.statReserveFen ∧
    r.coveredByCap + r.remCap = inp.eligibleCapReserveFen ∧
    r.coveredBySimpleRed + r.remRegCap = inp.regCapitalFen ∧
    inp.minRemainingRegCapitalFen ≤ r.remRegCap ∧
    0 < r.remRegCap := by
  unfold coverLossWaterfall at h
  by_cases hbad : inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at h
    subst h
    cases scope <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- 定理 2.3（财资〔2025〕101号一（一）盈余公积内部顺位不变量）：
只要动用了法定公积金补亏，任意公积金必然已全部清零。 -/
theorem loss_waterfall_stat_priority (inp : LossCoverInput) (scope : LossCoverScope) (r : LossCoverResult)
    (h : coverLossWaterfall inp scope = some r) (hstat : 0 < r.coveredByStat) :
    r.remDisc = 0 := by
  unfold coverLossWaterfall at h
  by_cases hbad : inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at h
    subst h
    dsimp only at hstat ⊢
    omega

/-- 定理 2.4（第214条第2款资本公积金补亏顺位不变量）：
只要动用了资本公积金补亏，任意公积金与法定公积金必然均已清零。 -/
theorem loss_waterfall_capital_reserve_priority (inp : LossCoverInput) (scope : LossCoverScope)
    (r : LossCoverResult) (h : coverLossWaterfall inp scope = some r)
    (hcap : 0 < r.coveredByCap) :
    r.remDisc = 0 ∧ r.remStat = 0 := by
  unfold coverLossWaterfall at h
  by_cases hbad : inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at h
    subst h
    cases scope <;> dsimp only at hcap ⊢ <;> omega

/-- 定理 2.5（第225条第1款简易减资前置顺位不变量）：
只要启动了第225条第1款简易减资补亏，任意公积金、法定公积金与合规可补亏资本公积金必然全部已清零。 -/
theorem loss_waterfall_simple_reduction_priority (inp : LossCoverInput) (scope : LossCoverScope)
    (r : LossCoverResult) (h : coverLossWaterfall inp scope = some r)
    (hred : 0 < r.coveredBySimpleRed) :
    r.remDisc = 0 ∧ r.remStat = 0 ∧ r.remCap = 0 := by
  unfold coverLossWaterfall at h
  by_cases hbad : inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at h
    subst h
    cases scope <;> dsimp only at hred ⊢ <;> omega

/-- 定理 2.6（未授权更高层级时相应账户严格不动用）：
- 仅启用盈余公积时，资本公积金与注册资本均保持不变；
- 仅启用至资本公积金时，注册资本保持不变。 -/
theorem loss_waterfall_scope_bounds (inp : LossCoverInput)
    (hmin : 0 < inp.minRemainingRegCapitalFen) (hcap : inp.minRemainingRegCapitalFen ≤ inp.regCapitalFen) :
    (∃ r₁, coverLossWaterfall inp .surplusReservesOnly = some r₁ ∧
      r₁.coveredByCap = 0 ∧ r₁.coveredBySimpleRed = 0 ∧
      r₁.remCap = inp.eligibleCapReserveFen ∧ r₁.remRegCap = inp.regCapitalFen) ∧
    (∃ r₂, coverLossWaterfall inp .withEligibleCapReserve = some r₂ ∧
      r₂.coveredBySimpleRed = 0 ∧ r₂.remRegCap = inp.regCapitalFen) := by
  have hok : ¬ (inp.minRemainingRegCapitalFen = 0 ∨ inp.regCapitalFen < inp.minRemainingRegCapitalFen) := by
    omega
  constructor
  · simp only [coverLossWaterfall, hok, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, Nat.sub_zero _, Nat.sub_zero _⟩
  · simp only [coverLossWaterfall, hok, ↓reduceIte]
    exact ⟨_, rfl, rfl, Nat.sub_zero _⟩

/-- 定理 2.7（第225条第1–2款简易减资申报输入防御校验）。 -/
theorem art225_request_none_iff (req : Art225ReductionRequest) :
    art225ReductionPlanChecks req = none ↔
      req.input.minRemainingRegCapitalFen = 0 ∨
      req.input.regCapitalFen < req.input.minRemainingRegCapitalFen := by
  unfold art225ReductionPlanChecks
  by_cases h : req.input.minRemainingRegCapitalFen = 0 ∨
      req.input.regCapitalFen < req.input.minRemainingRegCapitalFen
  · simp [h]
  · simp [h]

/-- 定理 2.8（第225条第1–2款简易减资方案金额和公告条件）：
该检查通过，当且仅当底线有效、模拟使用公积金后仍有残余亏损、减资额为正且不超残余亏损及资本底线、
零股东分配、零出资免除且 30 日内完成公告。 -/
theorem art225_request_valid_iff (req : Art225ReductionRequest) :
    art225ReductionPlanChecks req = some true ↔
      0 < req.input.minRemainingRegCapitalFen ∧
      req.input.minRemainingRegCapitalFen ≤ req.input.regCapitalFen ∧
      req.input.discReserveFen + req.input.statReserveFen + req.input.eligibleCapReserveFen <
        req.input.initialLossFen ∧
      0 < req.plannedReductionFen ∧
      req.plannedReductionFen ≤
        req.input.initialLossFen -
          (req.input.discReserveFen + req.input.statReserveFen + req.input.eligibleCapReserveFen) ∧
      req.plannedReductionFen ≤ req.input.regCapitalFen - req.input.minRemainingRegCapitalFen ∧
      req.distributionToShareholdersFen = 0 ∧
      req.waivedContributionFen = 0 ∧
      req.announcementDaysFromResolution ≤ 30 := by
  unfold art225ReductionPlanChecks
  by_cases hbad : req.input.minRemainingRegCapitalFen = 0 ∨
      req.input.regCapitalFen < req.input.minRemainingRegCapitalFen
  · simp only [hbad, ↓reduceIte, reduceCtorEq, false_iff]
    omega
  · simp only [hbad, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
    constructor <;> intro h <;> omega

/-- 定理 2.9（第225条第1–2款红线否决定理）：
对任意资本底线合法的简易减资方案，只要存在未耗尽第214条第2款公积金、减资额超逾残余未弥补亏损、
向股东分配、免除股东出资义务或超过 30 日公告中的任一违规情形，申报必然被判为不合规（`some false`）。 -/
theorem art225_request_rejects_violations (req : Art225ReductionRequest)
    (hmin : 0 < req.input.minRemainingRegCapitalFen)
    (hcap : req.input.minRemainingRegCapitalFen ≤ req.input.regCapitalFen)
    (hviol :
      req.input.initialLossFen ≤
        req.input.discReserveFen + req.input.statReserveFen + req.input.eligibleCapReserveFen ∨
      req.input.initialLossFen -
          (req.input.discReserveFen + req.input.statReserveFen + req.input.eligibleCapReserveFen) <
        req.plannedReductionFen ∨
      0 < req.distributionToShareholdersFen ∨
      0 < req.waivedContributionFen ∨
      30 < req.announcementDaysFromResolution) :
    art225ReductionPlanChecks req = some false := by
  unfold art225ReductionPlanChecks
  have hok : ¬ (req.input.minRemainingRegCapitalFen = 0 ∨
      req.input.regCapitalFen < req.input.minRemainingRegCapitalFen) := by
    omega
  simp only [hok, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not]
  omega

/-! ## 三、第225条第3款与第210条联动：减资后分红禁令、5 倍利润解禁下界与交叉提取义务 -/

/-- 简易减资后的利润分配解禁判定（《公司法》第225条第3款）：
在法定公积金和任意公积金累计额达到公司注册资本 50% 前，不得分配利润。
注册资本为 0 时返回 `none`。 -/
def art225DividendLockCleared (statReserveFen discReserveFen newRegCapitalFen : Nat) :
    Option Bool :=
  if newRegCapitalFen = 0 then
    none
  else
    some (decide (2 * (statReserveFen + discReserveFen) ≥ newRegCapitalFen))

/-- 多年度仅按当年利润 10% 向下取整提取法定公积金的累计额。 -/
def totalFloorTenPct (profits : List Nat) : Nat :=
  (profits.map (· / 10)).sum

/-- 多年度按当年利润 10% 向上取整（`tenPctCeilFen`）提取法定公积金的累计额。 -/
def totalCeilTenPct (profits : List Nat) : Nat :=
  (profits.map tenPctCeilFen).sum

/-- 定理 3.1（第225条第3款分红解禁输入防御校验）。 -/
theorem art225_dividend_lock_none_iff (statReserve discReserve newRegCap : Nat) :
    art225DividendLockCleared statReserve discReserve newRegCap = none ↔
      newRegCap = 0 := by
  unfold art225DividendLockCleared
  by_cases h : newRegCap = 0
  · simp [h]
  · simp [h]

/-- 定理 3.2（第225条第3款分红解禁充要条件）。 -/
theorem art225_dividend_lock_pass_iff (statReserve discReserve newRegCap : Nat) :
    art225DividendLockCleared statReserve discReserve newRegCap = some true ↔
      0 < newRegCap ∧ 2 * (statReserve + discReserve) ≥ newRegCap := by
  unfold art225DividendLockCleared
  by_cases h : newRegCap = 0
  · simp [h]
  · simp only [h, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
    omega

/-- 定理 3.3（第225条第1款与第3款联动：简易减资完成瞬间必禁分红）：
只要依法执行了简易减资补亏（`coveredBySimpleRed > 0`），因前置顺位已将任意与法定公积金全部清零
且保留正注册资本底线，减资完成瞬间必然触发第225条第3款分红禁令（`some false`）。 -/
theorem art225_post_reduction_blocks_immediate_dividend (inp : LossCoverInput) (r : LossCoverResult)
    (h : coverLossWaterfall inp .withSimpleReduction = some r)
    (hred : 0 < r.coveredBySimpleRed) :
    art225DividendLockCleared r.remStat r.remDisc r.remRegCap = some false := by
  have hcons := loss_waterfall_conserved inp .withSimpleReduction r h
  have hpri := loss_waterfall_simple_reduction_priority inp .withSimpleReduction r h hred
  have hne : r.remRegCap ≠ 0 := by omega
  unfold art225DividendLockCleared
  simp only [hne, ↓reduceIte, Option.some.injEq, decide_eq_false_iff_not]
  omega

/-- 定理 3.4（第225条第3款 × 第210条第1款：纯法定公积金路径的 5 倍利润解禁下界）：
简易减资后若不另提任意公积金（`discReserve = 0`），仅靠按不超过税后利润 10% 提取法定公积金
（`10 * statReserve ≤ cumProfit`），则解除分红禁令至少需要累计实现新注册资本 **5 倍**的税后利润。 -/
theorem art225_statutory_only_requires_5x_profit (statReserve cumProfit newRegCap : Nat)
    (hrate : 10 * statReserve ≤ cumProfit)
    (hunlock : art225DividendLockCleared statReserve 0 newRegCap = some true) :
    cumProfit ≥ 5 * newRegCap := by
  have hpass := (art225_dividend_lock_pass_iff statReserve 0 newRegCap).mp hunlock
  omega

/-- 定理 3.5（多年度 10% 整除累计提取上界引理）：
对任意有限年度的税后利润列表 `profits`，各年度按 `p / 10` 提取之和的 10 倍永不超过各年度利润总和。 -/
theorem totalFloorTenPct_mul_le (profits : List Nat) :
    10 * totalFloorTenPct profits ≤ profits.sum := by
  unfold totalFloorTenPct
  induction profits with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- 定理 3.6（多年度纯法定公积金 10% 路径的 5 倍累计利润下界）：
对任意有限个盈利年度 `profits : List Nat`，若简易减资后未另提任意公积金，仅每年按 `p / 10`
提取法定公积金（含每年度利润均为 10 分整数倍的精确 10% 情形），则解除第225条第3款分红禁令
至少需要多年度累计利润达到新注册资本的 5 倍。 -/
theorem art225_multiyear_statutory_floor_requires_5x_profit (profits : List Nat) (newRegCap : Nat)
    (hunlock : art225DividendLockCleared (totalFloorTenPct profits) 0 newRegCap = some true) :
    profits.sum ≥ 5 * newRegCap :=
  art225_statutory_only_requires_5x_profit
    (totalFloorTenPct profits) profits.sum newRegCap (totalFloorTenPct_mul_le profits) hunlock

/-- 定理 3.7（多年度 10% 向上取整提取的精确尾差界限）：
若每年度采用 `tenPctCeilFen` 向上取整至分提取法定公积金，则跨 `profits.length` 个年度的
10 倍累计提取额最多比累计利润多 `9 * profits.length` 分（每年度至多 0.09 元离散取整尾差），
从而纯法定公积金路径解禁仍须满足 `profits.sum + 9 * profits.length ≥ 5 * newRegCap`。 -/
theorem totalCeilTenPct_mul_le (profits : List Nat) :
    10 * totalCeilTenPct profits ≤ profits.sum + 9 * profits.length := by
  unfold totalCeilTenPct
  induction profits with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hp : 10 * tenPctCeilFen p ≤ p + 9 := by
      unfold tenPctCeilFen
      omega
    omega

/-- 定理 3.8（多年度 10% 上取整路径的 5 倍利润含尾差下界）：
衔接第一节 `tenPctCeilFen` 口径：跨 `n` 个盈利年度按 10% 上取整提取法定公积金且不提任意公积金时，
解除第225条第3款分红禁令必满足 `profits.sum + 9 * profits.length ≥ 5 * newRegCap`。 -/
theorem art225_multiyear_statutory_ceil_requires_5x_bound (profits : List Nat) (newRegCap : Nat)
    (hunlock : art225DividendLockCleared (totalCeilTenPct profits) 0 newRegCap = some true) :
    profits.sum + 9 * profits.length ≥ 5 * newRegCap := by
  have hpass := (art225_dividend_lock_pass_iff (totalCeilTenPct profits) 0 newRegCap).mp hunlock
  have hbound := totalCeilTenPct_mul_le profits
  omega

/-- 定理 3.9（第210条第3款任意公积金加速解禁至 0.5 倍利润）：
若经股东会决议将补亏后全部税后利润计入法定与任意公积金（`statReserve + discReserve = cumProfit`），
则累计利润一经达到新注册资本的 50%（0.5 倍），即可解除第225条第3款分红禁令。 -/
theorem art225_discretionary_reserve_accelerates_unlock
    (cumProfit statReserve discReserve newRegCap : Nat)
    (hcap : 0 < newRegCap)
    (hfull : statReserve + discReserve = cumProfit)
    (hhalf : 2 * cumProfit ≥ newRegCap) :
    art225DividendLockCleared statReserve discReserve newRegCap = some true := by
  exact (art225_dividend_lock_pass_iff statReserve discReserve newRegCap).mpr ⟨hcap, by omega⟩

/-- 定理 3.10（第225条第3款与第210条第1款的阈值分离效应）：
第225条第3款以“法定公积金 + 任意公积金 ≥ 注册资本 50%”解禁分红，而第210条第1款仅以
“法定公积金单独 ≥ 注册资本 50%”作为停提条件；因此当两者合计满 50% 但法定公积金单独未满 50% 时，
分红禁令已解除，但后续年度盈利仍须依法提取法定公积金。 -/
theorem art225_unlock_does_not_waive_art210_statutory_extraction
    (statReserve discReserve newRegCap : Nat)
    (hcap : 0 < newRegCap)
    (hcombined : 2 * (statReserve + discReserve) ≥ newRegCap)
    (hstatLow : 2 * statReserve < newRegCap) :
    art225DividendLockCleared statReserve discReserve newRegCap = some true ∧
    statReserve50PctReached statReserve newRegCap = false := by
  refine ⟨(art225_dividend_lock_pass_iff statReserve discReserve newRegCap).mpr ⟨hcap, hcombined⟩, ?_⟩
  unfold statReserve50PctReached
  simp only [decide_eq_false_iff_not]
  omega

/-- 定理 3.11（全链路具体算例：第214条第2款 → 第225条第1–3款 → 第210条第1款）：
注册资本 1,000 万元（底线 100 万元）、任意公积金 50 万元、法定公积金 150 万元、合规资本公积金 200 万元、
期末未弥补亏损 1,200 万元：
1. 补亏瀑布依次冲减 50 / 150 / 200 万元公积金，并以 800 万元简易减资将亏损清零，剩注册资本 200 万元、三类公积金全 0；
2. 减资完成瞬间禁止分红（`some false`）；
3. 若仅靠 10% 法定公积金（任意公积金为 0），999.99 万元利润不足解禁，须满 1,000 万元（5 倍新注册资本）方可解禁；
4. 若将 100 万元利润（0.5 倍新注册资本）按 10 万元法定 + 90 万元任意全部留存，则第225条第3款解禁分红，
   但法定公积金仅达新注册资本的 5%（未满 50%），第210条第1款法定提取义务仍然存续。 -/
theorem art225_full_lifecycle_concrete :
    let inp : LossCoverInput :=
      { initialLossFen := 1_200_000_000
        discReserveFen := 50_000_000
        statReserveFen := 150_000_000
        eligibleCapReserveFen := 200_000_000
        regCapitalFen := 1_000_000_000
        minRemainingRegCapitalFen := 100_000_000 }
    let expected : LossCoverResult :=
      { coveredByDisc := 50_000_000
        coveredByStat := 150_000_000
        coveredByCap := 200_000_000
        coveredBySimpleRed := 800_000_000
        remDisc := 0
        remStat := 0
        remCap := 0
        remRegCap := 200_000_000
        remLoss := 0 }
    coverLossWaterfall inp .withSimpleReduction = some expected ∧
    art225DividendLockCleared 0 0 200_000_000 = some false ∧
    art225DividendLockCleared (999_990_000 / 10) 0 200_000_000 = some false ∧
    art225DividendLockCleared (1_000_000_000 / 10) 0 200_000_000 = some true ∧
    art225DividendLockCleared 10_000_000 90_000_000 200_000_000 = some true ∧
    statReserve50PctReached 10_000_000 200_000_000 = false := by
  decide

end CnLaw.Semantics.CompanyLaw.ReservesWaterfall
