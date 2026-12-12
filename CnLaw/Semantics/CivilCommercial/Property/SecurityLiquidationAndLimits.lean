/-!
# 《民法典》物权编流押/流质清算转化、留置权 60 日宽限期与最高额抵押确定

基于 `corpus/civil_code_property.md` 第四百零一、四百一十三、四百一十九、四百二十三、四百二十八、
四百五十三、四百五十五条，形式化担保物权实现阶段的四组核心刚性边界：
1. 流押/流质条款转化规则（第 401、428 条）与变价清算守恒（第 413、455 条）：履行期届满前约定不履行债务时担保财产归债权人所有的，禁止直接取得所有权，但债权人仍依法享有优先受偿权，且多退少补严格守恒；
2. 留置权 60 日债务履行宽限期（第 453 条）：无约定时须给债务人 60 日以上宽限期，鲜活易腐等不易保管动产除外；
3. 抵押权应在主债权诉讼时效期间内行使（第 419 条）：逾期行使人民法院不予保护；
4. 最高额抵押权债权确定规则（第 423 条）：无约定期限时，自最高额抵押权设立之日起满二年（以 730 日建模）后请求确定债权，或发生查封/破产/不可能再发生新债权等法定事由时即时确定。

## 建模边界（未建模范围）
- 履行期限届满后达成的“以物抵债”协议效力不在第 401/428 条“届满前”流押/流质禁止范围内；
- 主债权诉讼时效起算、中止与中断（《民法典》总则编第 188–195 条）由外部输入 `limitationEndDay` 给定；
- “二年”按平年 730 日建模，闰年及自然月日历换算与担保财产评估变现程序费用不在本模块内。
-/

namespace CnLaw.Semantics.SecurityLiquidationAndLimits

/-- 担保物权类型（用于第 401 条流押与第 428 条流质统一转化）。 -/
inductive SecurityKind where
  | mortgage
  | pledge
  deriving Repr, DecidableEq

/-- 担保财产变价清算结果（分）。 -/
structure LiquidationSettlement where
  /-- 流押/流质条款能否导致债权人直接取得担保物所有权（恒为 `false`）。 -/
  directTitleTransferAllowed : Bool
  /-- 债权人依法享有的优先受偿权是否存续（恒为 `true`）。 -/
  preferentialRightSurvives : Bool
  /-- 债权人实际受偿金额（分）。 -/
  creditorPayoutFen : Nat
  /-- 变价款超出债权额归担保人/债务人所有的余额（分）。 -/
  surplusToOwnerFen : Nat
  /-- 变价款不足清偿债权额由债务人继续清偿的差额（分）。 -/
  deficiencyByDebtorFen : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第四百零一、四百一十三、四百二十八、四百五十五条：
"第四百零一条 抵押权人在债务履行期限届满前，与抵押人约定债务人不履行到期债务时抵押财产归债权人所有的，
只能依法就抵押财产优先受偿。"
"第四百二十八条 质权人在债务履行期限届满前，与出质人约定债务人不履行到期债务时质押财产归债权人所有的，
只能依法就质押财产优先受偿。"
"第四百一十三条 抵押财产折价或者拍卖、变卖后，其价款超过债权数额的部分归抵押人所有，不足部分由债务人清偿。"

无论是否订立流押/流质条款（`hasForfeitureClause`），均不允许直接流质归属，
而是依法按多退少补清算优先受偿。 -/
def settleWithForfeitureRule
    (_kind : SecurityKind) (_hasForfeitureClause : Bool)
    (debtFen proceedsFen : Nat) : LiquidationSettlement :=
  let payout := Nat.min debtFen proceedsFen
  { directTitleTransferAllowed := false
    preferentialRightSurvives := true
    creditorPayoutFen := payout
    surplusToOwnerFen := proceedsFen - payout
    deficiencyByDebtorFen := debtFen - payout }

/-- 留置权实现宽限期输入（第 453 条）。 -/
structure LienGraceCase where
  /-- 是否属于鲜活易腐等不易保管的动产。 -/
  isPerishable : Bool
  /-- 当事人约定的留置后债务履行期限（天），`none` 表示无约定或约定不明确。 -/
  agreedGraceDays : Option Nat
  /-- 自留置/催告起已过天数。 -/
  elapsedDays : Nat
  /-- 债务人是否仍未履行债务。 -/
  debtorUnpaid : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第四百五十三条所需最低宽限天数：
"留置权人与债务人应当约定留置财产后的债务履行期限；没有约定或者约定不明确的，
留置权人应当给债务人六十日以上履行债务的期限，但是鲜活易腐等不易保管的动产除外。" -/
def requiredLienGraceDays (c : LienGraceCase) : Nat :=
  if c.isPerishable then
    0
  else
    match c.agreedGraceDays with
    | some d => d
    | none => 60

/-- 留置权人当前是否可以依法折价、拍卖或变卖留置财产。 -/
def canRealizeLien (c : LienGraceCase) : Bool :=
  c.debtorUnpaid && decide (c.elapsedDays ≥ requiredLienGraceDays c)

/-- 《民法典》第四百一十九条：
"抵押权人应当在主债权诉讼时效期间行使抵押权；未行使的，人民法院不予保护。" -/
def isMortgageProtectedByCourt
    (exerciseDay : Option Nat) (mainClaimLimitationEndDay : Nat) : Bool :=
  match exerciseDay with
  | none => false
  | some d => decide (d ≤ mainClaimLimitationEndDay)

/-- 最高额抵押权债权确定审查输入（第 423 条，2 年按 730 日计）。 -/
structure MaxMortgageCrystallizationCase where
  /-- 最高额抵押权设立日。 -/
  setupDay : Nat
  /-- 约定的债权确定期间届满日，`none` 表示没有约定或约定不明确。 -/
  agreedPeriodEndDay : Option Nat
  /-- 当事人请求确定债权之日，`none` 表示未提出请求。 -/
  partyRequestDay : Option Nat
  /-- 当前审查日。 -/
  queryDay : Nat
  /-- 是否已发生法定即时确定事由（新的债权不可能发生、知道/应当知道财产被查封扣押、破产解散等）。 -/
  statutoryImmediateEvent : Bool
  deriving Repr, DecidableEq

/-- 《民法典》第四百二十三条最高额抵押权债权是否确定。 -/
def isMaxMortgageCrystallized (c : MaxMortgageCrystallizationCase) : Bool :=
  if c.statutoryImmediateEvent then
    true
  else
    match c.agreedPeriodEndDay with
    | some endDay => decide (c.queryDay ≥ endDay)
    | none =>
        match c.partyRequestDay with
        | none => false
        | some reqDay => decide (reqDay ≥ c.setupDay + 730 ∧ c.queryDay ≥ reqDay)

/-! ### 核心核验定理 -/

/-- 定理 1（第 401/428 条流押/流质条款零影响不变性）：无论抵押还是质押，
履行期届满前订立流押/流质条款均不改变最终清算结果，恒禁止直接归属且保留优先受偿权。 -/
theorem art401_art428_forfeiture_clause_invariance
    (k : SecurityKind) (debt proceeds : Nat) :
    settleWithForfeitureRule k true debt proceeds = settleWithForfeitureRule k false debt proceeds ∧
    (settleWithForfeitureRule k true debt proceeds).directTitleTransferAllowed = false ∧
    (settleWithForfeitureRule k true debt proceeds).preferentialRightSurvives = true := by
  simp [settleWithForfeitureRule]

/-- 定理 2（第 413/455 条变价清算双守恒）：债权人受偿额加担保人余额恒等于变价款，
债权人受偿额加债务人补足差额恒等于债权总额，且超额与不足绝不同时为正。 -/
theorem art413_art455_liquidation_double_conservation
    (k : SecurityKind) (f : Bool) (debt proceeds : Nat) :
    let s := settleWithForfeitureRule k f debt proceeds
    s.creditorPayoutFen + s.surplusToOwnerFen = proceeds ∧
    s.creditorPayoutFen + s.deficiencyByDebtorFen = debt ∧
    (s.surplusToOwnerFen = 0 ∨ s.deficiencyByDebtorFen = 0) := by
  simp only [settleWithForfeitureRule, Nat.min_def]
  split <;> omega

/-- 定理 3（流押/流质多退少补具体算例）：60 万元债权对应 100 万元担保物，即便签有流押条款，
债权人仍只能受偿 60 万元、须退还 40 万元余额；若变价仅 45 万元，则受偿 45 万元、债务人补足 15 万元。 -/
theorem art401_art413_liquidation_concrete :
    settleWithForfeitureRule .mortgage true 60_000_000 100_000_000 =
      ⟨false, true, 60_000_000, 40_000_000, 0⟩ ∧
    settleWithForfeitureRule .pledge true 60_000_000 45_000_000 =
      ⟨false, true, 45_000_000, 0, 15_000_000⟩ := by
  decide

/-- 定理 4（第 453 条留置权 60 日宽限期与鲜活易腐例外具体断崖）：
非易腐动产无约定时第 59 日不得变现、第 60 日可以变现；鲜活易腐动产第 0 日即可变现。 -/
theorem art453_lien_60day_and_perishable_cliff_concrete :
    canRealizeLien ⟨false, none, 59, true⟩ = false ∧
    canRealizeLien ⟨false, none, 60, true⟩ = true ∧
    canRealizeLien ⟨true, none, 0, true⟩ = true ∧
    canRealizeLien ⟨false, some 30, 30, true⟩ = true ∧
    canRealizeLien ⟨false, none, 90, false⟩ = false := by
  decide

/-- 定理 5（第 453 条无约定非易腐动产未满 60 日恒禁止变现）：`agreedGraceDays = none` 且非易腐时，
未满 60 日恒不得行使留置变现权。 -/
theorem art453_non_perishable_none_blocked_before_60 (elapsed : Nat) (hLt : elapsed < 60) :
    canRealizeLien ⟨false, none, elapsed, true⟩ = false := by
  have hNotGe : ¬ (elapsed ≥ 60) := by omega
  simp [canRealizeLien, requiredLienGraceDays, hNotGe]

/-- 定理 6（第 453 条鲜活易腐动产豁免宽限期）：鲜活易腐动产在债务人未履行时，
所需最低宽限天数为 0，任意已过天数均可依法变现。 -/
theorem art453_perishable_waives_grace (agreed : Option Nat) (elapsed : Nat) :
    requiredLienGraceDays ⟨true, agreed, elapsed, true⟩ = 0 ∧
    canRealizeLien ⟨true, agreed, elapsed, true⟩ = true := by
  simp [requiredLienGraceDays, canRealizeLien]

/-- 定理 7（第 419 条抵押权诉讼时效断崖与 `none` 分支）：未行使（`none`）或超过主债权诉讼时效届满日，
人民法院恒不予保护；届满当日行使受保护。 -/
theorem art419_mortgage_limitation_protection
    (limEnd : Nat) :
    isMortgageProtectedByCourt none limEnd = false ∧
    isMortgageProtectedByCourt (some limEnd) limEnd = true ∧
    isMortgageProtectedByCourt (some (limEnd + 1)) limEnd = false := by
  simp [isMortgageProtectedByCourt]

/-- 定理 8（第 423 条第 2 项最高额抵押满 2 年确定断崖算例）：
第 100 日设立且无约定期限时，第 829 日（差 1 天满 730 日）请求确定不成立，
第 830 日（恰满 730 日）请求确定即成立；未请求（`partyRequestDay = none`）即使第 1000 日亦不确定。 -/
theorem art423_max_mortgage_2year_cliff_concrete :
    isMaxMortgageCrystallized ⟨100, none, some 829, 829, false⟩ = false ∧
    isMaxMortgageCrystallized ⟨100, none, some 830, 830, false⟩ = true ∧
    isMaxMortgageCrystallized ⟨100, none, none, 1000, false⟩ = false ∧
    isMaxMortgageCrystallized ⟨100, some 300, none, 300, false⟩ = true := by
  decide

/-- 定理 9（第 423 条无约定期限且未请求且无即时事由 `none` 分支）：
无约定确定期、无人请求确定且无查封/破产等法定事由时，最高额抵押债权恒处于未确定状态。 -/
theorem art423_none_period_none_request_uncrystallized (setup q : Nat) :
    isMaxMortgageCrystallized ⟨setup, none, none, q, false⟩ = false := by
  rfl

/-- 定理 10（第 423 条法定即时事由优先确定）：发生查封扣押、破产解散或新债权不可能发生等事由时，
无论约定期间或 2 年期限是否届满，最高额抵押债权恒立即确定。 -/
theorem art423_statutory_event_immediately_crystallizes
    (c : MaxMortgageCrystallizationCase)
    (hEv : c.statutoryImmediateEvent = true) :
    isMaxMortgageCrystallized c = true := by
  simp [isMaxMortgageCrystallized, hEv]

end CnLaw.Semantics.SecurityLiquidationAndLimits
