import Init

/-!
# 《民法典》所有权保留买卖取回权、75% 已付价款悬崖与再出卖清算核验（第 641–643 条及买卖合同解释第 26 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 641、642、643 条）与 `corpus/sale_contract_interp.md`
（法释〔2020〕17号《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》，2021-01-01 生效，第 26 条；语料头版本日期 2020-12-23 为审判委员会通过日，聚法公布日为 2020-12-29，以语料条文文本为准），
对出卖人保留标的物所有权的登记对抗规则、买受人违约时出卖人的取回权三类事由及其与"买受人已经支付标的物总价款的
百分之七十五以上"取回障碍的关系、回赎期限内消除取回事由的回赎规则，以及到期未回赎时再出卖价款的清算
（扣除未付价款与必要费用后有剩余的返还买受人、不足部分由买受人清偿）进行正面核验。

## 建模口径与未建模范围声明
- 金额统一以非负整数元（`Nat`）计量；不涉及费用类 `Option`，必要费用直接以 `Nat` 参数输入。
- 期间口径与 `CnLaw/Semantics/CivilTimeLimits.lean`（总则编第 201 条：按照日计算的期间，开始的当日不计入，
  自下一日开始计算）一致：出卖人取回标的物之日（`sellerRetrievedDay`）不计入，约定或者指定的回赎期限 `p` 日
  对应第 `sellerRetrievedDay + 1` 日至第 `sellerRetrievedDay + p` 日，买受人在第 `sellerRetrievedDay + p` 日（含）
  前消除取回事由的可以请求回赎，第 `sellerRetrievedDay + p + 1` 日起不能；以自然日序数建模的平年整日算术近似，
  不替代具体个案的闰年或日历核算。
- 第 642 条第 1 款第一项"经催告后在合理期限内仍未支付"中催告的效力与"合理期限"长短属外部事实认定，以布尔事实参数
  `unpaidAfterCureDeadlineMissed` 承载；第 643 条第 1 款"双方约定或者出卖人指定的合理回赎期限"以参数
  `redemptionPeriodDays : Option Nat` 承载（`none` 表示期限尚未约定或指定，回赎机会尚未因期限届满而消灭）；
  第 643 条第 2 款"以合理价格"出卖中的价格合理性属外部裁量，再出卖价款以参数 `resalePrice` 显式输入。
- 《买卖合同解释》第 26 条第 2 款（“在民法典第六百四十二条第一款第三项情形下，第三人依据民法典第三百一十一条的规定已经善意取得标的物所有权或者其他物权，出卖人主张取回标的物的，人民法院不予支持。”）涉及第三人善意取得的个案认定，
  本模块不建模，仅作外部范围声明；第 642 条第 2 款"参照适用担保物权的实现程序"的具体程序规则亦属外部范围，
  本模块仅核验协商与参照两种路径的分流。
- 保留所有权约定之存在与标的物所有权尚未转移，为第 642 条全部输入的共同语境前提，不作为逐案输入建模。
- 与同批 `InstallmentSaleTermination.lean`（第 634 条分期付款买卖解除悬崖与双选择权）分工：本模块建模第 641–643 条取回权悬崖，两模块条文不重叠。
- 与既有模块的分工：`SaleInspectionPeriod.lean` 建模第 620–623 条检验期间与质量保证期（该模块明确不引用买卖合同解释；
  本模块在 75% 悬崖处引用该解释第 26 条，两者条文不重叠）；`Contracts/Deposit.lean`/`StatutoryDeposit.lean` 建模定金规则；
  担保物权编模块（如 `SecurityPriority.lean`）建模第 386 条以下担保物权顺位，其说明中仅提及所有权保留属非典型担保
  外部范围；本模块与上述模块条文互不重叠。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art641_opposition_truth_table_concrete`（`decide` 具体锚 #1：登记状态 × 第三人善意完整真值表——未登记 × 善意
     不可对抗、已登记 × 善意可对抗、未登记 × 恶意可对抗、已登记 × 恶意可对抗，及善意第三人专用接口两分支）；
  2. `art642_retrieval_grounds_concrete`（`decide` 具体锚 #2：第 642 条第 1 款三类事由逐项单独成立、全部成立、
     无事由不成立、未造成损害不成立、另有约定排除）；
  3. `art642_effective_right_and_route_concrete`（`decide` 具体锚 #3：总价 1,000,000 元时已付 749,999 元第一项、
     第三项事由下取回权仍可行使、已付 750,000 元被 75% 悬崖阻断；协商不成走参照路径、协商成功走协商路径）；
  4. `interp26_75_percent_cliff_concrete`（`decide` 具体锚 #4：总价 1,000,000 元时已付 749,999 元不构成取回障碍、
     已付 750,000 元（恰达 75%）与 750,001 元构成障碍）；
  5. `art643_1_redemption_period_discipline`（`decide` 具体锚 #5 与全称 `none` 分支：取回之日第 100 日、回赎期限
     30 日时第 130 日（含）前消除事由可回赎、第 131 日起不能、未消除事由不能、期限内成功回赎阻断再出卖；
     期限未定时回赎机会存续）；
  6. `art643_2_liquidation_conserved`（`decide` 具体锚 #6 与全称守恒：再卖 800,000/未付 300,000/费用 20,000 →
     返还 480,000、不足 0；再卖 300,000/未付 400,000/费用 20,000 → 返还 0、不足 120,000；再卖恰等于未付加费用 →
     返还 0、不足 0；全称金额守恒）。
- **接口与边界规格定理**：
  `art641_unregistered_good_faith_requires_registration`、`art642_retrieval_right_iff`、
  `interp26_75_cliff_iff_quarter_ratio`、`art643_2_redemption_blocks_resale`。
-/

namespace CnLaw.Semantics.RetentionOfTitleSale

/-- 《民法典》第 641 条：
“当事人可以在买卖合同中约定买受人未履行支付价款或者其他义务的，标的物的所有权属于出卖人。

出卖人对标的物保留的所有权，未经登记，不得对抗善意第三人。”
登记状态 × 第三人善意 → 出卖人能否对抗该第三人：已登记的保留所有权可对抗任意第三人；未经登记的保留所有权
仅能对抗恶意（非善意）第三人，不得对抗善意第三人。 -/
def canOpposeThirdParty (registered goodFaith : Bool) : Bool :=
  registered || !goodFaith

/-- 第 641 条第 2 款善意第三人专用对抗接口：出卖人欲对抗善意第三人，以保留所有权已经登记为前提。 -/
def canOpposeGoodFaithThirdParty (registered : Bool) : Bool :=
  canOpposeThirdParty registered true

/-- 《民法典》第 642 条第 1 款取回权事由输入：
“当事人约定出卖人保留合同标的物的所有权，在标的物所有权转移前，买受人有下列情形之一，造成出卖人损害的，除当事人另有约定外，出卖人有权取回标的物：

（一）未按照约定支付价款，经催告后在合理期限内仍未支付；

（二）未按照约定完成特定条件；

（三）将标的物出卖、出质或者作出其他不当处分。”
第一项"经催告后在合理期限内仍未支付"以布尔事实承载（催告效力与合理期限长短属外部认定）；`sellerDamaged`
对应"造成出卖人损害"；`otherAgreement` 对应"当事人另有约定"。 -/
structure RetrievalInput where
  unpaidAfterCureDeadlineMissed : Bool
  failedSpecialConditions : Bool
  improperDisposal : Bool
  sellerDamaged : Bool
  otherAgreement : Bool
  deriving Repr, DecidableEq

/-- 第 642 条第 1 款法定取回权成立判定：买受人有三类事由之一、造成出卖人损害、且当事人不另有约定的，
出卖人有权取回标的物；另有约定的，不成立法定取回权。 -/
def hasRetrievalRight (inp : RetrievalInput) : Bool :=
  !inp.otherAgreement && inp.sellerDamaged &&
    (inp.unpaidAfterCureDeadlineMissed || inp.failedSpecialConditions || inp.improperDisposal)

/-- 《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》（法释〔2020〕17号，2021-01-01 生效）第 26 条第 1 款：
“买受人已经支付标的物总价款的百分之七十五以上，出卖人主张取回标的物的，人民法院不予支持。”
"以上"包括本数：以精确整数比较建模，取回权被本条阻断 ⇔ 100 × 已付价款 ≥ 75 × 总价款（已付比例不低于 75%）。 -/
def retrievalBarredBy75Percent (paid total : Nat) : Bool :=
  decide (100 * paid >= 75 * total)

/-- 第 642 条第 1 款法定取回权叠加《买卖合同解释》第 26 条第 1 款 75% 悬崖后的实际可得性：事由成立、不另有约定、
造成损害，且买受人已付价款未达总价款 75%，出卖人方可行使取回权。 -/
def effectiveRetrievalRight (inp : RetrievalInput) (paid total : Nat) : Bool :=
  hasRetrievalRight inp && !retrievalBarredBy75Percent paid total

/-- 《民法典》第 642 条第 2 款取回路径：
“出卖人可以与买受人协商取回标的物；协商不成的，可以参照适用担保物权的实现程序。”
`negotiationFailed` 表示协商不成；参照担保物权实现程序的具体程序规则属外部范围，不在本模块建模。 -/
inductive RetrievalChoice where
  | negotiate
  | referToSecurityInterestProcedure
  deriving Repr, DecidableEq

/-- 第 642 条第 2 款路径分流：协商成功的走协商取回，协商不成的参照适用担保物权的实现程序。 -/
def retrievalChoice (negotiationFailed : Bool) : RetrievalChoice :=
  if negotiationFailed then RetrievalChoice.referToSecurityInterestProcedure
  else RetrievalChoice.negotiate

/-- 《民法典》第 643 条第 1 款回赎输入：
“出卖人依据前条第一款的规定取回标的物后，买受人在双方约定或者出卖人指定的合理回赎期限内，消除出卖人取回标的物的事由的，可以请求回赎标的物。”
`redemptionPeriodDays = none` 表示双方尚未约定且出卖人尚未指定回赎期限；`cureAccomplished` 表示买受人
已消除出卖人取回标的物的事由。 -/
structure RedemptionInput where
  sellerRetrievedDay : Nat
  redemptionPeriodDays : Option Nat
  cureDay : Nat
  cureAccomplished : Bool
  deriving Repr, DecidableEq

/-- 第 643 条第 1 款回赎可能性判定：回赎期限未定（`none`）时回赎机会尚未因期限届满而消灭；期限 `p` 日自
取回之日的次日起算（第 201 条当日不计入口径），买受人在第 `sellerRetrievedDay + p` 日（含）前消除取回事由的
可以请求回赎，第 `sellerRetrievedDay + p + 1` 日起不能。 -/
def redemptionPossible (inp : RedemptionInput) : Bool :=
  match inp.redemptionPeriodDays with
  | none => true
  | some p => inp.cureAccomplished && decide (inp.cureDay <= inp.sellerRetrievedDay + p)

/-- 《民法典》第 643 条第 2 款：
“买受人在回赎期限内没有回赎标的物，出卖人可以以合理价格将标的物出卖给第三人，出卖所得价款扣除买受人未支付的价款以及必要费用后仍有剩余的，应当返还买受人；不足部分由买受人清偿。”
买受人已在回赎期限内消除取回事由（回赎成功）的，取回事由消灭，出卖人不得再依本款再出卖；"以合理价格"的
认定属外部裁量，再出卖价款以参数显式输入。 -/
def mayResellToThirdParty (inp : RedemptionInput) : Bool :=
  !redemptionPossible inp

/-- 第 643 条第 2 款再出卖清算结果：`returnToBuyer` 为应返还买受人的剩余价款；`shortfall` 为应由买受人清偿的
不足部分。二者不同时为正。 -/
structure ResaleLiquidation where
  returnToBuyer : Nat
  shortfall : Nat
  deriving Repr, DecidableEq

/-- 第 643 条第 2 款清算：再出卖所得价款扣除买受人未支付的价款以及必要费用后仍有剩余的，应当返还买受人
（返还剩余部分、不足为零）；不足部分由买受人清偿（返还为零、不足为未付价款加必要费用超出所得的部分）。 -/
def liquidateResale (resalePrice unpaid necessaryExpenses : Nat) : ResaleLiquidation :=
  if resalePrice >= unpaid + necessaryExpenses then
    ⟨resalePrice - (unpaid + necessaryExpenses), 0⟩
  else
    ⟨0, unpaid + necessaryExpenses - resalePrice⟩

/-- 反空洞锚定理（`decide` 具体锚 #1）：第 641 条第 2 款登记对抗真值表——未经登记不得对抗善意第三人，
已登记可对抗善意第三人，未登记仍可对抗恶意第三人，已登记当然可对抗恶意第三人。 -/
theorem art641_opposition_truth_table_concrete :
    canOpposeThirdParty false true = false ∧
    canOpposeThirdParty true true = true ∧
    canOpposeThirdParty false false = true ∧
    canOpposeThirdParty true false = true ∧
    canOpposeGoodFaithThirdParty false = false ∧
    canOpposeGoodFaithThirdParty true = true := by
  decide

/-- 规格定理（全称）：对抗善意第三人以登记为充要前提，即第 641 条第 2 款"未经登记，不得对抗善意第三人"的
正面表述：登记则可对抗，未登记则不可对抗。 -/
theorem art641_unregistered_good_faith_requires_registration (registered : Bool) :
    canOpposeGoodFaithThirdParty registered = registered := by
  cases registered <;> rfl

/-- 规格定理（全称）：第 642 条第 1 款法定取回权成立的充要条件——当事人不另有约定、买受人造成出卖人损害、
且三类事由至少一项成立。 -/
theorem art642_retrieval_right_iff (inp : RetrievalInput) :
    hasRetrievalRight inp = true ↔
      inp.otherAgreement = false ∧
        inp.sellerDamaged = true ∧
          (inp.unpaidAfterCureDeadlineMissed = true ∨
            inp.failedSpecialConditions = true ∨ inp.improperDisposal = true) := by
  cases inp with
  | mk g1 g2 g3 dmg other =>
    cases g1 <;> cases g2 <;> cases g3 <;> cases dmg <;> cases other <;> decide

/-- 反空洞锚定理（`decide` 具体锚 #2）：第 642 条第 1 款三类事由逐项单独成立与组合成立、无事由不成立、
未造成损害不成立、另有约定排除。 -/
theorem art642_retrieval_grounds_concrete :
    hasRetrievalRight ⟨true, false, false, true, false⟩ = true ∧
    hasRetrievalRight ⟨false, true, false, true, false⟩ = true ∧
    hasRetrievalRight ⟨false, false, true, true, false⟩ = true ∧
    hasRetrievalRight ⟨true, true, true, true, false⟩ = true ∧
    hasRetrievalRight ⟨false, false, false, true, false⟩ = false ∧
    hasRetrievalRight ⟨true, false, false, false, false⟩ = false ∧
    hasRetrievalRight ⟨true, false, false, true, true⟩ = false ∧
    hasRetrievalRight ⟨false, false, true, true, true⟩ = false := by
  decide

/-- 反空洞锚定理（`decide` 具体锚 #3）：75% 悬崖叠加后的取回权实际可得性与第 642 条第 2 款协商路径分流——
总价 1,000,000 元时已付 749,999 元的第一项、第三项事由下取回权仍可行使，已付 750,000 元被阻断；
协商成功走协商取回，协商不成参照担保物权实现程序。 -/
theorem art642_effective_right_and_route_concrete :
    effectiveRetrievalRight ⟨true, false, false, true, false⟩ 749999 1000000 = true ∧
    effectiveRetrievalRight ⟨true, false, false, true, false⟩ 750000 1000000 = false ∧
    effectiveRetrievalRight ⟨false, false, true, true, false⟩ 749999 1000000 = true ∧
    effectiveRetrievalRight ⟨false, false, true, true, false⟩ 750000 1000000 = false ∧
    retrievalChoice false = RetrievalChoice.negotiate ∧
    retrievalChoice true = RetrievalChoice.referToSecurityInterestProcedure := by
  decide

/-- 反空洞锚定理（`decide` 具体锚 #4）：《买卖合同解释》第 26 条第 1 款 75% 悬崖双向边界——总价 1,000,000 元时
已付 749,999 元不构成取回障碍，已付 750,000 元（恰达 75%，"以上"包括本数）与 750,001 元构成障碍。 -/
theorem interp26_75_percent_cliff_concrete :
    retrievalBarredBy75Percent 749999 1000000 = false ∧
    retrievalBarredBy75Percent 750000 1000000 = true ∧
    retrievalBarredBy75Percent 750001 1000000 = true := by
  decide

/-- 规格定理（全称）：75% 悬崖的代数等价刻画——取回权被阻断 ⇔ 已付价款的 4 倍不小于总价款的 3 倍。 -/
theorem interp26_75_cliff_iff_quarter_ratio (paid total : Nat) :
    retrievalBarredBy75Percent paid total = true ↔ 4 * paid ≥ 3 * total := by
  simp only [retrievalBarredBy75Percent, decide_eq_true_eq]
  omega

/-- 反空洞锚定理（`decide` 具体锚 #5 与全称 `none` 分支）：第 643 条第 1 款回赎期限纪律——出卖人于第 100 日
取回标的物、回赎期限 30 日（第 101 日至第 130 日）时，买受人于第 130 日（含）前消除事由可请求回赎、第 131 日起
不能、未消除事由不能；期限内成功回赎的不得再依第 643 条第 2 款再出卖；回赎期限未定（`none`）时回赎机会存续。 -/
theorem art643_1_redemption_period_discipline :
    redemptionPossible ⟨100, some 30, 130, true⟩ = true ∧
    redemptionPossible ⟨100, some 30, 131, true⟩ = false ∧
    redemptionPossible ⟨100, some 30, 130, false⟩ = false ∧
    mayResellToThirdParty ⟨100, some 30, 130, true⟩ = false ∧
    ∀ (start cureDay : Nat) (cured : Bool),
      redemptionPossible ⟨start, none, cureDay, cured⟩ = true := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro start cureDay cured
  rfl

/-- 规格定理（全称）：回赎成功（买受人在回赎期限内消除取回标的物的事由）后取回事由消灭，出卖人不得再依
第 643 条第 2 款将标的物出卖给第三人。 -/
theorem art643_2_redemption_blocks_resale (inp : RedemptionInput)
    (h : redemptionPossible inp = true) : mayResellToThirdParty inp = false := by
  simp only [mayResellToThirdParty, h, Bool.not_true]

/-- 反空洞锚定理（`decide` 具体锚 #6 与全称守恒）：第 643 条第 2 款清算分支边界与全称金额守恒——再卖 800,000、
未付 300,000、费用 20,000 → 返还 480,000、不足 0；再卖 300,000、未付 400,000、费用 20,000 → 返还 0、不足 120,000；
再卖恰等于未付加费用 → 返还 0、不足 0；且无论金额如何，恒有"再出卖价款 + 买受人清偿的不足部分 = 返还买受人 +
未付价款 + 必要费用"（出卖人自第三人取得的价款与向买受人收取的不足部分之和，恰好覆盖其保留的未付价款、
必要费用与应返还买受人的剩余）。 -/
theorem art643_2_liquidation_conserved :
    liquidateResale 800000 300000 20000 = ⟨480000, 0⟩ ∧
    liquidateResale 300000 400000 20000 = ⟨0, 120000⟩ ∧
    liquidateResale 320000 300000 20000 = ⟨0, 0⟩ ∧
    ∀ (resalePrice unpaid necessaryExpenses : Nat),
      resalePrice + (liquidateResale resalePrice unpaid necessaryExpenses).shortfall
        = (liquidateResale resalePrice unpaid necessaryExpenses).returnToBuyer
          + unpaid + necessaryExpenses := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro resalePrice unpaid necessaryExpenses
  simp only [liquidateResale]
  split <;> rename_i h <;> simp <;> omega

end CnLaw.Semantics.RetentionOfTitleSale
