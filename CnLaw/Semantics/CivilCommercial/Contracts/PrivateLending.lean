/-!
# 民间借贷司法解释：利率保护上限、砍头息还原与复利双约束核验

本模块依据《最高人民法院关于审理民间借贷案件适用法律若干问题的规定》
（第二次修正决定于2020年12月23日通过、12月29日公布，法释〔2020〕17号，2021年1月1日施行，逐字语料见
`corpus/private_lending_interp.md`）第 24 至 29 条建模。

## 建模单位与显式假设
- 金额统一以**分**（`1 元 = 100 分`）计量，利率统一以**基点**（万分率 `bps`，`1% = 100 bps`，
  `100% = 10,000 bps`）计量；
- 所有不等式均采用精确整数交叉相乘或同分母分子表达，杜绝除法截断误差；
- **第 27 条复利模型显式假设**：假设各复利结算期**长度相等**（例如按整年逐期结算）、每期适用**同一期利率 `rateBps`**，
  且 `rateBps` 与 `lprCapBps lprBps` 采用同一计息周期口径（按年化基点与整年期数对齐）；不规则变长期间或逐期浮动利率不在本模型范围内。

## 定理分层声明（反空洞锚定理 vs 规格刻画定理）
- **反空洞锚定理（模型定义若出错则必然编译失败，共 4 条，含 2 条 `decide` 具体数字锚）**：
  1. `art26_pre_deduction_exceeds_four_lpr_cap`（全称精确交叉相乘锚：卡线 4 倍 LPR 且预扣正利息时，按名义本金计息分子严格大于以实付本金计算的 4 倍 LPR 法定上限分子）；
  2. `art27_compound_strictly_exceeds_simple_cap`（全称数学归纳锚：任意正本金、正利率、等长 `periods ≥ 2` 期下，复利分子严格大于同利率全程单利分子；每期利率恰达 4 倍 LPR 时触发第 2 款法定封顶）；
  3. `art27_two_period_concrete_100k`（`decide` 具体数字锚 #1：10 万元、3.45% LPR、2 期复利，双向对照 13.80% 满额触发截断 vs 6.00% 低息不触发截断）；
  4. `art26_art29_concrete_anchor`（`decide` 具体数字锚 #2：10 万元预扣 1 万元砍头息的实付本金与利息差额 + `none` 越界分支 + 第 29 条 10%/5%/3% 拆单截断与 `none` 缺省项对照）。
- **接口与边界规格刻画定理（用于锁定函数接口、单调性与 `Option.none` 分支，不作为独立“发现”包装）**：
  - `art25_protected_le_bounds`、`art25_protected_eq_agreed_iff`
  - `art26_actual_principal_some_iff`、`art26_actual_principal_none_of_ge`
  - `art27_single_period_no_gap`、`art27_supported_le_simple_cap`
  - `art29_none_components`、`art29_total_capped_at_four_lpr`、`art29_monotone`

## 未建模事项
- 2020年8月20日之后新受理的一审案件中，合同成立于该日之前时的分段计息（第31条第2款）；
- 第30条借款人提前偿还借款的例外约定；
- 多期不规则部分清偿的本息冲抵顺序，以及借款合同无效、职业放贷人认定等个案事实裁量。
-/

namespace CnLaw.Semantics.PrivateLending

/-- 利率分母常量：100% = 10,000 基点（bps）。 -/
def bpsScale : Nat := 10_000

/--
法定利率保护上限（万分率 bps）。
- 逐字依据《民间借贷司法解释》第二十五条第一款：“……但是双方约定的利率超过合同成立时一年期贷款市场报价利率四倍的除外。”
- 假设：`lprBps` 为合同成立时一年期 LPR 的基点值（如 3.45% 记为 `345`）。
-/
def lprCapBps (lprBps : Nat) : Nat := 4 * lprBps

/--
受人民法院保护的借期内年化利率（基点）。
- 逐字依据《民间借贷司法解释》第二十五条第一款：“出借人请求借款人按照合同约定利率支付利息的，人民法院应予支持，但是双方约定的利率超过合同成立时一年期贷款市场报价利率四倍的除外。”
- 仅刻画双方已明确约定借期内利率 `agreedBps` 的情形（借期内利息未约定或约定不明见第24条，不在本函数范围内）。
-/
def art25ProtectedRateBps (agreedBps lprBps : Nat) : Nat :=
  min agreedBps (lprCapBps lprBps)

/-- 借期内与逾期分别录入。基点只在利率已经查明时给出。 -/
inductive RateAgreement where
  | absent
  /-- 完成合同解释及补充协议核查后，是否约定付息仍不明确。 -/
  | unclear
  /-- 已明确约定付息，但计息单位或具体标准仍须查明。 -/
  | rateUnresolved
  | agreed (bps : Nat)
  deriving DecidableEq, Repr

/-- 出借人的借期内利息请求。需要法院依交易事实确定时保留该结论。 -/
inductive TermInterestDecision where
  | noClaim
  | unsupported
  | determineFromEvidence
  | protectedRate (bps : Nat)
  deriving DecidableEq, Repr

def termInterest (claimed bothNaturalPersons : Bool) (term : RateAgreement)
    (formationLprBps : Nat) : TermInterestDecision :=
  if !claimed then .noClaim else
    match term with
    | .absent => .unsupported
    | .unclear => if bothNaturalPersons then .unsupported else .determineFromEvidence
    | .rateUnresolved => .determineFromEvidence
    | .agreed bps => .protectedRate (art25ProtectedRateBps bps formationLprBps)

/-- 仅在第24条要求法院结合合同、交易方式与习惯等因素确定利息时转交事实判断。 -/
theorem termInterest_evidence_iff (claim natural : Bool) (term : RateAgreement) (lpr : Nat) :
    termInterest claim natural term lpr = .determineFromEvidence ↔
      claim = true ∧ ((natural = false ∧ term = .unclear) ∨ term = .rateUnresolved) := by
  cases claim <;> cases natural <;> cases term <;> simp [termInterest]

/-- 对已查明的借期内约定，直接核验请求入口采用第25条保护上限。 -/
theorem termInterest_agreed (natural : Bool) (bps formationLpr : Nat) :
    termInterest true natural (.agreed bps) formationLpr =
      .protectedRate (min bps (4 * formationLpr)) := rfl

/-- 借期内约定年利率 6%，合同成立时一年期 LPR 为 3.45%。 -/
theorem termInterest_agreed_600 (natural : Bool) :
    termInterest true natural (.agreed 600) 345 = .protectedRate 600 := rfl

/-- 第28条第2款的请求结果。保留利率依据与起算日，便于区分违约责任和借期内利息。 -/
inductive OverdueDecision where
  | noClaim
  | beforeDefault
  | waived
  | governedByAgreedOverdueRate
  | determineOverdueAgreement
  | determineTermAgreement
  | contemporaneousLpr (fromDay bps : Nat)
  | protectedTermRate (fromDay bps : Nat)
  deriving DecidableEq, Repr

/-- 日期为同一日历下的日序数。两项 LPR 分别取逾期首日与合同成立日的值。
仅借期内免息不等于免除逾期责任；逾期也免息须单独录入。
借期内付息约定经解释仍不明时，只有确认双方均为自然人才按无借期内利息处理。 -/
def overdueInterest (claimed : Bool) (term overdue : RateAgreement)
    (firstOverdueDay asOfDay contemporaneousLprBps formationLprBps : Nat)
    (bothNaturalPersons : Option Bool := none) : OverdueDecision :=
  if !claimed then .noClaim else
  if asOfDay < firstOverdueDay then .beforeDefault else
    let statutory := OverdueDecision.contemporaneousLpr firstOverdueDay contemporaneousLprBps
    match overdue with
    | .agreed 0 => .waived
    | .agreed _ => .governedByAgreedOverdueRate
    | .rateUnresolved => .determineOverdueAgreement
    | .absent | .unclear =>
      match term with
      | .absent | .agreed 0 => statutory
      | .agreed bps => .protectedTermRate firstOverdueDay (art25ProtectedRateBps bps formationLprBps)
      | .unclear => if bothNaturalPersons = some true then statutory else .determineTermAgreement
      | .rateUnresolved => .determineTermAgreement

/-- 以日期查取一年期 LPR。观察日只用于判断是否已经逾期。 -/
def overdueInterestAt (claimed : Bool) (term overdue : RateAgreement)
    (formationDay firstOverdueDay asOfDay : Nat) (oneYearLprOn : Nat → Nat)
    (bothNaturalPersons : Option Bool := none) : OverdueDecision :=
  overdueInterest claimed term overdue firstOverdueDay asOfDay
    (oneYearLprOn firstOverdueDay) (oneYearLprOn formationDay) bothNaturalPersons

/-- 对原记载中已约定付息、利率待查的借期内条款，另行录入法院就该争点作出的认定。
尚无裁判认定时传入 `none`，即使当事人已无其他证据可提交。 -/
inductive TermRateFinding where
  /-- 法院查明双方约定的利率，已折算为年化基点。 -/
  | establishedAnnualBps (bps : Nat)
  /-- 法院经解释认定本案无可执行的借期内利率，依未约定借期内利率处理。 -/
  | noEnforceableTermRate
  deriving DecidableEq, Repr

/-- 仅用另录的裁判认定处理借期内利率待查的请求，保留原始约定。 -/
def termInterestWithFinding (claimed bothNaturalPersons : Bool) (term : RateAgreement)
    (finding : Option TermRateFinding) (formationLprBps : Nat) : TermInterestDecision :=
  match termInterest claimed bothNaturalPersons term formationLprBps, term, finding with
  | .determineFromEvidence, .rateUnresolved, some (.establishedAnnualBps bps) =>
    .protectedRate (art25ProtectedRateBps bps formationLprBps)
  | .determineFromEvidence, .rateUnresolved, some .noEnforceableTermRate => .unsupported
  | decision, _, _ => decision

/-- 仅在第28条逾期请求须查明借期内利率时用该项认定。约定逾期利率及其查明仍优先。 -/
def overdueInterestAtWithFinding (claimed : Bool) (term overdue : RateAgreement)
    (finding : Option TermRateFinding) (formationDay firstOverdueDay asOfDay : Nat)
    (oneYearLprOn : Nat → Nat) (bothNaturalPersons : Option Bool := none) : OverdueDecision :=
  match overdueInterestAt claimed term overdue formationDay firstOverdueDay asOfDay
      oneYearLprOn bothNaturalPersons, term, finding with
  | .determineTermAgreement, .rateUnresolved, some (.establishedAnnualBps bps) =>
    overdueInterestAt claimed (.agreed bps) overdue formationDay firstOverdueDay asOfDay
      oneYearLprOn bothNaturalPersons
  | .determineTermAgreement, .rateUnresolved, some .noEnforceableTermRate =>
    .contemporaneousLpr firstOverdueDay (oneYearLprOn firstOverdueDay)
  | decision, _, _ => decision

/-- 未录入认定时保留两个原入口的结果。其他借期内约定也不受这项利率认定影响。 -/
theorem termRateFinding_preserves_raw (claim natural : Bool) (term overdue : RateAgreement)
    (finding : Option TermRateFinding) (formation start day : Nat) (lprOn : Nat → Nat)
    (parties : Option Bool) (h : finding = none ∨ term ≠ .rateUnresolved) :
    termInterestWithFinding claim natural term finding (lprOn formation) =
      termInterest claim natural term (lprOn formation) ∧
    overdueInterestAtWithFinding claim term overdue finding formation start day lprOn parties =
      overdueInterestAt claim term overdue formation start day lprOn parties := by
  constructor
  · unfold termInterestWithFinding
    split <;> simp_all
  · unfold overdueInterestAtWithFinding
    split <;> simp_all

/-- 已请求借期内利息时，区分仍待查明、查明利率后封顶、本案已认定无可执行利率。 -/
theorem termInterestWithFinding_unresolved (natural : Bool) (lpr bps : Nat) :
    termInterestWithFinding true natural .rateUnresolved none lpr = .determineFromEvidence ∧
    termInterestWithFinding true natural .rateUnresolved (some (.establishedAnnualBps bps)) lpr =
      .protectedRate (min bps (4 * lpr)) ∧
    termInterestWithFinding true natural .rateUnresolved (some .noEnforceableTermRate) lpr =
      .unsupported := ⟨rfl, rfl, rfl⟩

/-- 未确定逾期利率时的四种借期内状态：待查、已认定无可执行利率、查明为零或为正。
第28条第2款两项分别取逾期首日的 LPR 或受合同成立日上限保护的借期内利率。 -/
theorem overdueInterestAtWithFinding_unresolved (overdue : RateAgreement) (natural : Option Bool)
    (formation start day bps : Nat) (lprOn : Nat → Nat)
    (hday : start ≤ day) (hOverdue : overdue = .absent ∨ overdue = .unclear) :
    let decision := fun finding =>
      overdueInterestAtWithFinding true .rateUnresolved overdue finding formation start day lprOn natural
    decision none = .determineTermAgreement ∧
    decision (some .noEnforceableTermRate) = .contemporaneousLpr start (lprOn start) ∧
    decision (some (.establishedAnnualBps 0)) = .contemporaneousLpr start (lprOn start) ∧
    decision (some (.establishedAnnualBps (bps + 1))) =
      .protectedTermRate start (min (bps + 1) (4 * lprOn formation)) := by
  rcases hOverdue with rfl | rfl <;>
    simp [overdueInterestAtWithFinding, overdueInterestAt, overdueInterest, Nat.not_lt_of_ge hday,
      art25ProtectedRateBps, lprCapBps]

/-- 无请求、尚未逾期、明示免除或另有逾期约定（含待查逾期标准）均保留原决定。 -/
theorem overdueInterestAtWithFinding_priority (claim : Bool) (term overdue : RateAgreement)
    (finding : Option TermRateFinding) (formation start day : Nat) (lprOn : Nat → Nat)
    (natural : Option Bool)
    (h : overdueInterestAt claim term overdue formation start day lprOn natural ≠ .determineTermAgreement) :
    overdueInterestAtWithFinding claim term overdue finding formation start day lprOn natural =
      overdueInterestAt claim term overdue formation start day lprOn natural := by
  unfold overdueInterestAtWithFinding
  cases heq : overdueInterestAt claim term overdue formation start day lprOn natural <;> simp_all

theorem overdueInterest_before_default (term overdue : RateAgreement) (start day lpr cap : Nat)
    (h : day < start) :
    overdueInterest true term overdue start day lpr cap = .beforeDefault := by
  simp [overdueInterest, h]

theorem overdueInterest_no_claim (term overdue : RateAgreement) (start day lpr cap : Nat) :
    overdueInterest false term overdue start day lpr cap = .noClaim := rfl

/-- 借期内和逾期均未约定时，逾期首日即按当时 LPR 处理，不依赖合同成立时的 LPR。 -/
theorem overdueInterest_first_day (start lpr formationLpr : Nat) :
    overdueInterest true .absent .absent start start lpr formationLpr = .contemporaneousLpr start lpr := by
  simp [overdueInterest]

/-- 即便报价在逾期后发生变化，双未约定时，起算日和参照报价均取逾期首日。 -/
theorem overdueInterestAt_after_default (formation start day : Nat) (lprOn : Nat → Nat)
    (h : start ≤ day) :
    overdueInterestAt true .absent .absent formation start day lprOn =
      .contemporaneousLpr start (lprOn start) := by
  simp [overdueInterestAt, overdueInterest, Nat.not_lt_of_ge h]

/-- 第28条第2款第1项的适用边界，包括仅借期内免息及自然人付息约定不明。 -/
theorem overdueInterest_statutory_iff (term overdue : RateAgreement) (natural : Option Bool)
    (start day lpr formationLpr : Nat) (h : start ≤ day) :
    overdueInterest true term overdue start day lpr formationLpr natural = .contemporaneousLpr start lpr ↔
      (overdue = .absent ∨ overdue = .unclear) ∧
      (term = .absent ∨ term = .agreed 0 ∨ (term = .unclear ∧ natural = some true)) := by
  rcases term with _ | _ | _ | (_ | termBps) <;>
    rcases overdue with _ | _ | _ | (_ | overdueBps) <;>
    simp [overdueInterest, Nat.not_lt_of_ge h]

/-- 交叉样例涵盖借期内、逾期、待查明及明示免除逾期利息等请求。 -/
theorem overdueInterest_agreement_regressions :
    let lprOn : Nat → Nat := fun | 21 => 300 | 22 => 310 | _ => 350
    termInterest true true .absent 350 = .unsupported ∧
    termInterest true true .unclear 350 = .unsupported ∧
    termInterest true true .rateUnresolved 350 = .determineFromEvidence ∧
    overdueInterest true .absent .absent 21 21 300 350 = .contemporaneousLpr 21 300 ∧
    overdueInterest true (.agreed 600) .absent 21 21 300 350 = .protectedTermRate 21 600 ∧
    overdueInterest true (.agreed 1800) .unclear 21 22 300 345 = .protectedTermRate 21 1380 ∧
    overdueInterestAt true .absent .absent 1 21 22 lprOn = .contemporaneousLpr 21 300 ∧
    overdueInterestAt true .unclear .absent 1 21 22 lprOn = .determineTermAgreement ∧
    overdueInterestAt true .unclear .absent 1 21 22 lprOn (some false) = .determineTermAgreement ∧
    overdueInterestAt true .unclear .absent 1 21 22 lprOn (some true) = .contemporaneousLpr 21 300 ∧
    overdueInterestAt true .rateUnresolved .absent 1 21 22 lprOn (some true) = .determineTermAgreement ∧
    overdueInterestAt true (.agreed 600) .rateUnresolved 1 21 22 lprOn = .determineOverdueAgreement ∧
    overdueInterestAt true (.agreed 0) .absent 1 21 22 lprOn = .contemporaneousLpr 21 300 ∧
    overdueInterestAt true (.agreed 0) (.agreed 0) 1 21 22 lprOn = .waived ∧
    overdueInterestAt true .absent (.agreed 400) 1 21 22 lprOn = .governedByAgreedOverdueRate := by
  decide

/-- [规格刻画] 第25条受保护利率同时不超过约定利率与 4 倍 LPR。 -/
theorem art25_protected_le_bounds (agreedBps lprBps : Nat) :
    art25ProtectedRateBps agreedBps lprBps ≤ agreedBps ∧
    art25ProtectedRateBps agreedBps lprBps ≤ lprCapBps lprBps := by
  unfold art25ProtectedRateBps
  omega

/-- [规格刻画] 第25条受保护利率等于约定利率当且仅当约定利率不超过 4 倍 LPR。 -/
theorem art25_protected_eq_agreed_iff (agreedBps lprBps : Nat) :
    art25ProtectedRateBps agreedBps lprBps = agreedBps ↔
      agreedBps ≤ lprCapBps lprBps := by
  unfold art25ProtectedRateBps
  omega

/--
预先在本金中扣除利息（“砍头息”）后的法定实际本金（单位：分）。
- 逐字依据《民间借贷司法解释》第二十六条：“借据、收据、欠条等债权凭证载明的借款金额，一般认定为本金。预先在本金中扣除利息的，人民法院应当将实际出借的金额认定为本金。”
- 防御性边界：当 `preDeductedFen < facePrincipalFen` 时返回 `some (facePrincipalFen - preDeductedFen)`；
  当 `facePrincipalFen ≤ preDeductedFen`（无正实付本金）时返回 `none`，避免静默归零。
-/
def art26ActualPrincipalFen (facePrincipalFen preDeductedFen : Nat) : Option Nat :=
  if preDeductedFen < facePrincipalFen then
    some (facePrincipalFen - preDeductedFen)
  else
    none

/-- [规格刻画] 第26条返回有效实际本金当且仅当预扣金额严格小于借据载明本金。 -/
theorem art26_actual_principal_some_iff (facePrincipalFen preDeductedFen : Nat) :
    (art26ActualPrincipalFen facePrincipalFen preDeductedFen).isSome = true ↔
      preDeductedFen < facePrincipalFen := by
  unfold art26ActualPrincipalFen
  split <;> simp_all

/-- [规格刻画 / Option.none 分支覆盖] 预扣金额不小于借据载明本金时，返回 `none`。 -/
theorem art26_actual_principal_none_of_ge
    (facePrincipalFen preDeductedFen : Nat)
    (hge : facePrincipalFen ≤ preDeductedFen) :
    art26ActualPrincipalFen facePrincipalFen preDeductedFen = none := by
  unfold art26ActualPrincipalFen
  have hnot : ¬ (preDeductedFen < facePrincipalFen) := by omega
  simp [hnot]

/--
[反空洞锚定理 #1] **第26条精确交叉相乘边界定理（卡线 4 倍 LPR 下的砍头息超限）**：
在有效还原实际本金（`art26ActualPrincipalFen facePrincipalFen preDeductedFen = some actualFen`）、
存在正预扣额（`0 < preDeductedFen`）且 `0 < lprBps` 的前提下，
按借据名义本金与 4 倍 LPR 计算的利息分子（`facePrincipalFen * lprCapBps lprBps`）
**严格大于**按第 26 条还原后的实际本金与 4 倍 LPR 计算的法定上限利息分子（`actualFen * lprCapBps lprBps`）。
即：名义利率卡线等于 4 倍 LPR 且预扣正利息时，名义计息在精确整数交叉相乘意义下严格高于以实际本金计算的 4 倍 LPR 上限。
-/
theorem art26_pre_deduction_exceeds_four_lpr_cap
    {facePrincipalFen preDeductedFen actualFen lprBps : Nat}
    (hactual : art26ActualPrincipalFen facePrincipalFen preDeductedFen = some actualFen)
    (hpre : 0 < preDeductedFen)
    (hlpr : 0 < lprBps) :
    actualFen * lprCapBps lprBps < facePrincipalFen * lprCapBps lprBps := by
  unfold art26ActualPrincipalFen at hactual
  split at hactual
  · cases hactual
    have hlt : facePrincipalFen - preDeductedFen < facePrincipalFen := by omega
    have hcap : 0 < lprCapBps lprBps := by unfold lprCapBps; omega
    exact Nat.mul_lt_mul_of_pos_right hlt hcap
  · contradiction

/--
第27条第1款按等长计息周期与固定每期利率复利滚动 `periods` 期后的期末本息和精确分子
（统一以 `bpsScale ^ periods` 为分母，零舍入误差）：`principal * (10_000 + rateBps) ^ periods`。
- 逐字依据《民间借贷司法解释》第二十七条第一款：“借贷双方对前期借款本息结算后将利息计入后期借款本金并重新出具债权凭证，如果前期利率没有超过合同成立时一年期贷款市场报价利率四倍，重新出具的债权凭证载明的金额可认定为后期借款本金。超过部分的利息，不应认定为后期借款本金。”
- 显式假设：各结算期长度相等且每期适用同一合法期利率 `rateBps`。
-/
def compoundAmountNum (principal rateBps periods : Nat) : Nat :=
  principal * (bpsScale + rateBps) ^ periods

/--
第27条第2款全程单利封顶本息和的同分母精确分子（适用于 `periods ≥ 1`，分母同样为 `bpsScale ^ periods`）：
`principal * (10_000 + periods * capRateBps) * 10_000 ^ (periods - 1)`；`periods = 0` 时退化为 `principal`。
- 逐字依据《民间借贷司法解释》第二十七条第二款：“按前款计算，借款人在借款期间届满后应当支付的本息之和，超过以最初借款本金与以最初借款本金为基数、以合同成立时一年期贷款市场报价利率四倍计算的整个借款期间的利息之和的，人民法院不予支持。”
- 显式假设：整个借款期间由 `periods` 个等长周期组成，单期上限 `capRateBps` 与 `periods` 口径一致。
-/
def simpleCapAmountNum (principal capRateBps periods : Nat) : Nat :=
  if periods = 0 then principal
  else principal * (bpsScale + periods * capRateBps) * bpsScale ^ (periods - 1)

/--
第27条第1款与第2款双重约束下受保护的期末本息和精确分子（分母为 `bpsScale ^ periods`）：
先依第1款将单期计入本金的利率封顶于 `art25ProtectedRateBps agreedBps lprBps`，
再依第2款将最终本息和封顶于最初本金按 4 倍 LPR 计算的全程单利本息和。
- 显式假设：各期等长且每期约定利率均为 `agreedBps`。
-/
def art27SupportedAmountNum (principal agreedBps lprBps periods : Nat) : Nat :=
  let periodRate := art25ProtectedRateBps agreedBps lprBps
  min (compoundAmountNum principal periodRate periods)
      (simpleCapAmountNum principal (lprCapBps lprBps) periods)

/-- [规格刻画] 单期借款（`periods = 1`）不产生复利滚算，第27条第1款与第2款同利率分子严格相等。 -/
theorem art27_single_period_no_gap (principal rateBps : Nat) :
    compoundAmountNum principal rateBps 1 = simpleCapAmountNum principal rateBps 1 := by
  unfold compoundAmountNum simpleCapAmountNum
  simp

private theorem bernoulli_strict (r : Nat) (hr : 0 < r) :
    ∀ k : Nat, (bpsScale + (k + 2) * r) * bpsScale ^ (k + 1) < (bpsScale + r) ^ (k + 2)
  | 0 => by
      simp only [Nat.zero_add, Nat.pow_one]
      have hsq : (bpsScale + r) ^ 2 = bpsScale * bpsScale + 2 * r * bpsScale + r * r := by
        rw [Nat.pow_succ, Nat.pow_one]
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        have h1 : bpsScale * r = r * bpsScale := Nat.mul_comm _ _
        have h2 : 2 * r * bpsScale = r * bpsScale + r * bpsScale := by
          rw [Nat.two_mul, Nat.add_mul]
        omega
      have hlhs : (bpsScale + 2 * r) * bpsScale = bpsScale * bpsScale + 2 * r * bpsScale := by
        rw [Nat.add_mul]
      have hrr : 0 < r * r := Nat.mul_pos hr hr
      omega
  | k + 1 => by
      have ih := bernoulli_strict r hr k
      have hpos : 0 < bpsScale + r := by unfold bpsScale; omega
      have hstep :
          (bpsScale + (k + 2) * r) * bpsScale ^ (k + 1) * (bpsScale + r) <
            (bpsScale + r) ^ (k + 2) * (bpsScale + r) :=
        Nat.mul_lt_mul_of_pos_right ih hpos
      have hpow : (bpsScale + r) ^ (k + 2) * (bpsScale + r) = (bpsScale + r) ^ (k + 3) := rfl
      rw [hpow] at hstep
      have hle :
          (bpsScale + (k + 3) * r) * bpsScale ^ (k + 2) ≤
            (bpsScale + (k + 2) * r) * bpsScale ^ (k + 1) * (bpsScale + r) := by
        have h1 : bpsScale ^ (k + 2) = bpsScale ^ (k + 1) * bpsScale := by
          rw [Nat.pow_succ]
        rw [h1]
        have hleft :
            (bpsScale + (k + 3) * r) * (bpsScale ^ (k + 1) * bpsScale) =
              ((bpsScale + (k + 3) * r) * bpsScale) * bpsScale ^ (k + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_right_comm]
        have hright :
            (bpsScale + (k + 2) * r) * bpsScale ^ (k + 1) * (bpsScale + r) =
              ((bpsScale + (k + 2) * r) * (bpsScale + r)) * bpsScale ^ (k + 1) := by
          rw [Nat.mul_right_comm]
        rw [hleft, hright]
        apply Nat.mul_le_mul_right
        have hexp :
            (bpsScale + (k + 3) * r) * bpsScale ≤
              (bpsScale + (k + 2) * r) * (bpsScale + r) := by
          have h3 : (k + 3) * r = (k + 2) * r + r := by
            rw [show k + 3 = (k + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [h3]
          simp only [Nat.add_mul, Nat.mul_add]
          have hcomm : bpsScale * r = r * bpsScale := Nat.mul_comm _ _
          omega
        exact hexp
      exact Nat.lt_of_le_of_lt hle hstep

/--
[反空洞锚定理 #2] **第27条全称归纳定理（等长多期复利在 `periods ≥ 2` 必然严格超过同利率全程单利分子）**：
在各期等长与固定正利率前提下，只要最初本金 `principal > 0`、单期正利率 `rateBps > 0` 且期数 `periods ≥ 2`，
复利分子 `compoundAmountNum principal rateBps periods` 严格大于同利率全程单利分子
`simpleCapAmountNum principal rateBps periods`。
特别地，当 `rateBps = lprCapBps lprBps > 0`（每期满额卡线 4 倍 LPR）时，第27条第1款复利结果必然触发第2款的二次截断。
-/
theorem art27_compound_strictly_exceeds_simple_cap
    (principal rateBps periods : Nat)
    (hp : 0 < principal)
    (hr : 0 < rateBps)
    (hn : 2 ≤ periods) :
    simpleCapAmountNum principal rateBps periods <
      compoundAmountNum principal rateBps periods := by
  obtain ⟨k, rfl⟩ : ∃ k, periods = k + 2 := ⟨periods - 2, by omega⟩
  unfold simpleCapAmountNum compoundAmountNum
  have hne : k + 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hlt := bernoulli_strict rateBps hr k
  have hmul :
      principal * ((bpsScale + (k + 2) * rateBps) * bpsScale ^ (k + 1)) <
        principal * (bpsScale + rateBps) ^ (k + 2) :=
    Nat.mul_lt_mul_of_pos_left hlt hp
  simpa [Nat.mul_assoc] using hmul

/-- [规格刻画] 第27条双重约束下，受保护期末本息和分子恒不超过第2款全程 4 倍 LPR 单利封顶分子。 -/
theorem art27_supported_le_simple_cap
    (principal agreedBps lprBps periods : Nat) :
    art27SupportedAmountNum principal agreedBps lprBps periods ≤
      simpleCapAmountNum principal (lprCapBps lprBps) periods := by
  unfold art27SupportedAmountNum
  exact Nat.min_le_right _ _

/--
[反空洞锚定理 #3 / `decide` 具体数字锚 #1] **第27条双向对照数字算例（10 万元、1 年期 LPR 3.45%、等长 2 期）**：
1. 满额卡线 13.80%（`1380 bps`）复利 2 期：第1款复利分子 = `1_295_044_000_000_000`（129,504.40 元），
   第2款单利封顶分子 = `1_276_000_000_000_000`（127,600.00 元），依法截断至单利上限（削平 1,904.40 元）；
2. 低利率 6.00%（`600 bps`）复利 2 期：第1款复利分子 = `1_123_600_000_000_000`（112,360.00 元）低于单利封顶，
   第27条第1款复利结果完整保留、不触发第2款截断。
-/
theorem art27_two_period_concrete_100k :
    let principalFen := 10_000_000  -- 100,000.00 元
    let lprBps := 345               -- 3.45%（4 倍 LPR = 13.80% = 1380 bps）
    let capBps := lprCapBps lprBps
    compoundAmountNum principalFen capBps 2 = 1_295_044_000_000_000 ∧
    simpleCapAmountNum principalFen capBps 2 = 1_276_000_000_000_000 ∧
    art27SupportedAmountNum principalFen capBps lprBps 2 = 1_276_000_000_000_000 ∧
    art27SupportedAmountNum principalFen 600 lprBps 2 = 1_123_600_000_000_000 := by
  decide

/--
第29条：逾期利率、违约金与其他费用一并主张时的受保护总年化费率（基点）。
- 逐字依据《民间借贷司法解释》第二十九条：“出借人与借款人既约定了逾期利率，又约定了违约金或者其他费用，出借人可以选择主张逾期利息、违约金或者其他费用，也可以一并主张，但是总计超过合同成立时一年期贷款市场报价利率四倍的部分，人民法院不予支持。”
- 防御性设计：三项费用均为可选约定项，采用 `Option Nat`（`none` 表示本案未约定或未主张该项，求和时贡献 `0`，
  仅与 `lprCapBps lprBps` 取 `min`，不存在“缺数据导致总上限被静默清零”的路径）；
- 显式假设：违约金与其他费用已由外部按同一年度基准折算为年化基点。
-/
def art29ProtectedTotalBps
    (overdueBps penaltyBps otherFeeBps : Option Nat) (lprBps : Nat) : Nat :=
  let totalClaimed := overdueBps.getD 0 + penaltyBps.getD 0 + otherFeeBps.getD 0
  min totalClaimed (lprCapBps lprBps)

/-- [规格刻画 / Option.none 分支覆盖] 未约定违约金与其他费用时退化为单逾期利率封顶；三项均未主张时，约定项目的合计为 0，第28条第2款的逾期责任另行判断。 -/
theorem art29_none_components (overdueBps lprBps : Nat) :
    art29ProtectedTotalBps (some overdueBps) none none lprBps = min overdueBps (lprCapBps lprBps) ∧
    art29ProtectedTotalBps none none none lprBps = 0 := by
  unfold art29ProtectedTotalBps
  simp

/-- [规格刻画] 第29条受保护总费率恒不超过 4 倍 LPR，且不超过实际主张总和。 -/
theorem art29_total_capped_at_four_lpr
    (overdueBps penaltyBps otherFeeBps : Option Nat) (lprBps : Nat) :
    art29ProtectedTotalBps overdueBps penaltyBps otherFeeBps lprBps ≤ lprCapBps lprBps ∧
    art29ProtectedTotalBps overdueBps penaltyBps otherFeeBps lprBps ≤
      overdueBps.getD 0 + penaltyBps.getD 0 + otherFeeBps.getD 0 := by
  unfold art29ProtectedTotalBps
  dsimp only
  omega

/-- [规格刻画] 第29条受保护总费率关于各项有效主张与 LPR 基准均单调不减。 -/
theorem art29_monotone
    (o₁ o₂ p₁ p₂ f₁ f₂ : Option Nat) (l₁ l₂ : Nat)
    (ho : o₁.getD 0 ≤ o₂.getD 0)
    (hp : p₁.getD 0 ≤ p₂.getD 0)
    (hf : f₁.getD 0 ≤ f₂.getD 0)
    (hl : l₁ ≤ l₂) :
    art29ProtectedTotalBps o₁ p₁ f₁ l₁ ≤ art29ProtectedTotalBps o₂ p₂ f₂ l₂ := by
  unfold art29ProtectedTotalBps lprCapBps
  dsimp only
  omega

/--
[反空洞锚定理 #4 / `decide` 具体数字锚 #2] **第26条砍头息与第29条拆单封顶组合具体数字算例**：
1. 第26条：借据 100,000 元预扣 10,000 元，还原实付本金 `some 9_000_000` 分（90,000 元）；
   预扣 100,000 元（无正实付本金）返回 `none`；在 1 年期 LPR 3.45%（4 倍 = 1380 bps）下，
   名义年息分子 `10_000_000 * 1380 = 13_800_000_000`（13,800 元）严格高于实付本金上限分子
   `9_000_000 * 1380 = 12_420_000_000`（12,420 元）；
2. 第29条：逾期利率 10.00% + 违约金 5.00% + 服务费 3.00%（总计 18.00%）截断至 `1380 bps`（13.80%）；
   仅主张逾期利率 8.00%（违约金与其他费用为 `none`）保持 `800 bps`。
-/
theorem art26_art29_concrete_anchor :
    let lprBps := 345
    let capBps := lprCapBps lprBps
    art26ActualPrincipalFen 10_000_000 1_000_000 = some 9_000_000 ∧
    art26ActualPrincipalFen 10_000_000 10_000_000 = none ∧
    9_000_000 * capBps = 12_420_000_000 ∧
    10_000_000 * capBps = 13_800_000_000 ∧
    art29ProtectedTotalBps (some 1000) (some 500) (some 300) lprBps = 1380 ∧
    art29ProtectedTotalBps (some 800) none none lprBps = 800 := by
  decide

end CnLaw.Semantics.PrivateLending
