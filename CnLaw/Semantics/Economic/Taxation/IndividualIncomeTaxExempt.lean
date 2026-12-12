import Init

/-!
# CnLaw.Semantics.IndividualIncomeTaxExempt — 《个人所得税法》第 4、5 条免征清单与减征授权守恒语义建模

版本与口径：本模块依据《中华人民共和国个人所得税法》（1980 年 9 月 10 日通过，2018 年 8 月 31 日第七次修正，
2019 年 1 月 1 日起全面施行）第四条、第五条（语料 `corpus/income_tax_law.md` 第 57–88 行），
对十项法定免征个人所得税清单、第十项免税备案义务、第五条减征情形与省级/国务院分级授权备案机制，
以及经批准减征幅度与实纳税额之间的精确守恒进行 Lean 4 正面核验。
语料汉字条号在本模块注释中以阿拉伯数字第 4 条、第 5 条简称指代。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；减征幅度以万分比整数 `rateBps` 表示
（0 至 10000，例如 5000 表示减征 50%），所有比例约束均采用精确整数运算与交叉相乘；
未经核定的减征幅度与批准期限状态以 `Option` 承载（`none` 表示尚未核定，不静默归零）。

1. **十项法定免征个人所得税清单与备案规则**（第 4 条）：“下列各项个人所得，免征个人所得税：”
   列明省级人民政府及国务院部委等颁发奖金、国债与国家发行金融债券利息、国家统一规定补贴津贴、
   福利费抚恤金救济金、保险赔款、军人转业复员退役金、安家退职退休离休费、外交领事免税所得、
   国际公约协议免税所得、国务院规定的其他免税所得共十项；
   “前款第十项免税规定，由国务院报全国人民代表大会常务委员会备案。”
   经证明十项编号一一对应 1 至 10 且彼此互斥（`art4_ten_exempt_items_conserved`、
   `art4_exempt_item_number_injective`），仅第十项须报全国人民代表大会常务委员会备案
   （`art4_only_tenth_item_requires_npc_filing`）；落入任一免税项时直接全额免征、实纳税额为 0
   （`art4_exempt_overrides_reduction`、`art4_exempt_zero_tax`）。

2. **减征个人所得税情形、分级授权与备案机制**（第 5 条）：“有下列情形之一的，可以减征个人所得税，具体幅度和期限，由省、自治区、直辖市人民政府规定，并报同级人民代表大会常务委员会备案：”
   包括“残疾、孤老人员和烈属的所得；”与“因自然灾害遭受重大损失的。”两项；
   “国务院可以规定其他减税情形，报全国人民代表大会常务委员会备案。”
   经证明前两项由省级人民政府规定并报同级人大常委会备案（`art5_provincial_grounds_authorization`），
   其他减税情形由国务院规定并报全国人大常委会备案（`art5_state_council_ground_authorization`）。

3. **经批准减征的精确整数守恒与未核定保留**（第 5 条）：属第 5 条减征情形但幅度或期限未核定（`none`），
   或减征幅度超出 100%（> 10000 万分比）的，均保持待核定状态（`art5_missing_rate_pending`、
   `art5_missing_term_pending`、`art5_invalid_rate_over_10000_pending`）；超出批准期限的恢复全额纳税
   （`art5_outside_term_standard_tax`）；批准有效时减征额与实纳税额之和恒等于原应纳税额，
   且减征额满足精确整数交叉相乘上界（`art5_reduction_conserved`、`art5_reduction_cross_mul_bound`、
   `art5_zero_rate_no_reduction`、`art5_full_rate_zero_payable`）。

4. **具体算例**（第 4 条、第 5 条）：其一，国债利息与保险赔款全额免征且无需报全国人大常委会备案，
   国务院规定的其他免税所得须报全国人大常委会备案，第 5 条两类地方减征与国务院其他减税授权层级各归其位
   （`art4_art5_exempt_and_filing_concrete`）；其二，以原应纳税额 10,000 元（1,000,000 分）为例，
   残疾人员在批准期限内减征 50%（5000 万分比）时减征 500,000 分、实纳 500,000 分，减征 100% 时实纳 0 分，
   超出批准期限时恢复实纳 1,000,000 分，幅度或期限为 `none` 时保持待核定（`art5_reduction_calculation_concrete`）。

建模边界：本模块不建模具体补贴津贴是否属于国家统一规定的事实认定、自然灾害重大损失的程度评估，
亦不建模全年一次性奖金优惠衔接、综合所得七级税率计算及专项附加扣除——上述认定与计税由主管税务机关及
既有模块处理。本模块与既有 `Economic/Taxation/IncomeTax.lean` 及同批 `ComprehensiveIncomeReconciliation.lean`
（第 11、12 条年度汇算清缴）正交互补、条文不重叠。
-/

namespace CnLaw.Semantics.IndividualIncomeTaxExempt

/-! ## 一、十项法定免征个人所得税清单（第 4 条） -/

/-- 《个人所得税法》第 4 条第 1 款十项法定免征个人所得税所得清单。 -/
inductive ExemptItem where
  /-- （一）“省级人民政府、国务院部委和中国人民解放军军以上单位，以及外国组织、国际组织颁发的科学、教育、技术、文化、卫生、体育、环境保护等方面的奖金；” -/
  | ministerialAward
  /-- （二）“国债和国家发行的金融债券利息；” -/
  | nationalBondInterest
  /-- （三）“按照国家统一规定发给的补贴、津贴；” -/
  | stateSubsidyAllowance
  /-- （四）“福利费、抚恤金、救济金；” -/
  | welfareRelief
  /-- （五）“保险赔款；” -/
  | insuranceIndemnity
  /-- （六）“军人的转业费、复员费、退役金；” -/
  | militaryDemobilizationPay
  /-- （七）“按照国家统一规定发给干部、职工的安家费、退职费、基本养老金或者退休费、离休费、离休生活补助费；” -/
  | retirementSettlementPay
  /-- （八）“依照有关法律规定应予免税的各国驻华使馆、领事馆的外交代表、领事官员和其他人员的所得；” -/
  | diplomaticIncome
  /-- （九）“中国政府参加的国际公约、签订的协议中规定免税的所得；” -/
  | treatyExemptIncome
  /-- （十）“国务院规定的其他免税所得。” -/
  | stateCouncilOtherExempt
  deriving Repr, DecidableEq

/-- 第 4 条第 1 款十项免税清单法定项号（1 至 10）。 -/
def exemptItemNumber (item : ExemptItem) : Nat :=
  match item with
  | .ministerialAward => 1
  | .nationalBondInterest => 2
  | .stateSubsidyAllowance => 3
  | .welfareRelief => 4
  | .insuranceIndemnity => 5
  | .militaryDemobilizationPay => 6
  | .retirementSettlementPay => 7
  | .diplomaticIncome => 8
  | .treatyExemptIncome => 9
  | .stateCouncilOtherExempt => 10

/-- 第 4 条第 1 款全部十项免税清单列表。 -/
def allExemptItems : List ExemptItem :=
  [ .ministerialAward
  , .nationalBondInterest
  , .stateSubsidyAllowance
  , .welfareRelief
  , .insuranceIndemnity
  , .militaryDemobilizationPay
  , .retirementSettlementPay
  , .diplomaticIncome
  , .treatyExemptIncome
  , .stateCouncilOtherExempt
  ]

/-- 《个人所得税法》第 4 条第 2 款：“前款第十项免税规定，由国务院报全国人民代表大会常务委员会备案。”
判定该免税项是否触发国务院报全国人大常委会备案程序。 -/
def requiresNpcStandingCommitteeFiling (item : ExemptItem) : Bool :=
  match item with
  | .stateCouncilOtherExempt => true
  | _ => false

/-- 第 4 条第 1 款守恒定理：法定免征个人所得税清单共计 10 项且项号恰好覆盖 1 至 10。 -/
theorem art4_ten_exempt_items_conserved :
    allExemptItems.length = 10 ∧
    allExemptItems.map exemptItemNumber = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by
  decide

/-- 第 4 条第 1 款互斥定理：十项免税清单的法定项号一一对应、彼此互斥。 -/
theorem art4_exempt_item_number_injective (a b : ExemptItem)
    (h : exemptItemNumber a = exemptItemNumber b) :
    a = b := by
  cases a <;> cases b <;> simp [exemptItemNumber] at h <;> rfl

/-- 第 4 条第 2 款：十项免税清单中，仅第十项（国务院规定的其他免税所得）须报全国人民代表大会常务委员会备案。 -/
theorem art4_only_tenth_item_requires_npc_filing (item : ExemptItem) :
    requiresNpcStandingCommitteeFiling item = true ↔ item = .stateCouncilOtherExempt := by
  cases item <;> simp [requiresNpcStandingCommitteeFiling]

/-! ## 二、减征个人所得税情形、分级授权与守恒计算（第 5 条） -/

/-- 第 5 条：可以减征个人所得税的三类情形（第 1 款两项及第 2 款国务院其他减税情形）。 -/
inductive ReductionGround where
  /-- 第 5 条第 1 款（一）：“残疾、孤老人员和烈属的所得；” -/
  | disabledElderlyMartyrFamily
  /-- 第 5 条第 1 款（二）：“因自然灾害遭受重大损失的。” -/
  | naturalDisasterMajorLoss
  /-- 第 5 条第 2 款：“国务院可以规定其他减税情形，报全国人民代表大会常务委员会备案。” -/
  | stateCouncilOtherReduction
  deriving Repr, DecidableEq

/-- 减征规定主体。 -/
inductive AuthorizingBody where
  | provincialGov
  | stateCouncil
  deriving Repr, DecidableEq

/-- 减征备案接收主体。 -/
inductive FilingBody where
  | provincialPeopleCongressSC
  | npcStandingCommittee
  deriving Repr, DecidableEq

/-- 《个人所得税法》第 5 条：判定各类减征情形的法定规定主体与备案接收主体。 -/
def reductionAuthorization (g : ReductionGround) : AuthorizingBody × FilingBody :=
  match g with
  | .disabledElderlyMartyrFamily => (.provincialGov, .provincialPeopleCongressSC)
  | .naturalDisasterMajorLoss => (.provincialGov, .provincialPeopleCongressSC)
  | .stateCouncilOtherReduction => (.stateCouncil, .npcStandingCommittee)

/-- 第 4、5 条综合税收优惠案件输入。 -/
structure TaxReliefCase where
  grossTaxBeforeReliefFen : Nat
  exemptItem : Option ExemptItem
  reductionGround : Option ReductionGround
  reductionRateBps : Option Nat
  withinApprovedTerm : Option Bool
  deriving Repr, DecidableEq

/-- 第 4、5 条税收优惠处理结果。 -/
inductive TaxReliefOutcome where
  | fullyExempt (exemptedFen : Nat)
  | reducedTax (reducedByFen payableFen : Nat)
  | pendingApproval
  | standardTax (payableFen : Nat)
  deriving Repr, DecidableEq

/-- 按万分比精确计算减征税额（单位：分），上限锁定 10000 万分比（100%）。 -/
def calcReductionFen (origFen rateBps : Nat) : Nat :=
  (origFen * min rateBps 10000) / 10000

/-- 按万分比计算减征后实纳税额（单位：分）。 -/
def calcPayableAfterReductionFen (origFen rateBps : Nat) : Nat :=
  origFen - calcReductionFen origFen rateBps

/-- 第 4、5 条：判定个人所得税免征、减征、待核定或全额纳税结论。
免征优先于减征；属减征情形时须同时核定合法幅度（≤ 10000 万分比）与批准期限。 -/
def evalTaxRelief (c : TaxReliefCase) : TaxReliefOutcome :=
  match c.exemptItem with
  | some _ => .fullyExempt c.grossTaxBeforeReliefFen
  | none =>
      match c.reductionGround with
      | none => .standardTax c.grossTaxBeforeReliefFen
      | some _ =>
          match c.reductionRateBps, c.withinApprovedTerm with
          | some rate, some true =>
              if rate ≤ 10000 then
                let red := calcReductionFen c.grossTaxBeforeReliefFen rate
                .reducedTax red (c.grossTaxBeforeReliefFen - red)
              else
                .pendingApproval
          | some _, some false => .standardTax c.grossTaxBeforeReliefFen
          | _, _ => .pendingApproval

/-- 从处理结果提取实纳税额（单位：分）；待核定时返回 `none`。 -/
def outcomePayableFen (o : TaxReliefOutcome) : Option Nat :=
  match o with
  | .fullyExempt _ => some 0
  | .reducedTax _ p => some p
  | .pendingApproval => none
  | .standardTax p => some p

/-- 第 5 条第 1 款：残疾、孤老人员和烈属所得以及自然灾害重大损失两项，由省级人民政府规定并报同级人大常委会备案。 -/
theorem art5_provincial_grounds_authorization :
    reductionAuthorization .disabledElderlyMartyrFamily = (.provincialGov, .provincialPeopleCongressSC) ∧
    reductionAuthorization .naturalDisasterMajorLoss = (.provincialGov, .provincialPeopleCongressSC) := by
  decide

/-- 第 5 条第 2 款：国务院规定的其他减税情形，由国务院规定并报全国人大常委会备案。 -/
theorem art5_state_council_ground_authorization :
    reductionAuthorization .stateCouncilOtherReduction = (.stateCouncil, .npcStandingCommittee) := by
  rfl

/-- 第 4 条优先定理：落入第 4 条任一免税项时，无论是否同时存在第 5 条减征情形，均直接全额免征。 -/
theorem art4_exempt_overrides_reduction (c : TaxReliefCase) (item : ExemptItem)
    (h : c.exemptItem = some item) :
    evalTaxRelief c = .fullyExempt c.grossTaxBeforeReliefFen := by
  simp [evalTaxRelief, h]

/-- 第 4 条全额免征实纳税额定理：落入免税项时实纳税额恒为 0。 -/
theorem art4_exempt_zero_tax (c : TaxReliefCase) (item : ExemptItem)
    (h : c.exemptItem = some item) :
    outcomePayableFen (evalTaxRelief c) = some 0 := by
  simp [evalTaxRelief, outcomePayableFen, h]

/-- 第 5 条：属减征情形但尚未核定减征幅度（`none`）时，结果保持待核定。 -/
theorem art5_missing_rate_pending (c : TaxReliefCase) (g : ReductionGround)
    (he : c.exemptItem = none) (hg : c.reductionGround = some g)
    (hr : c.reductionRateBps = none) :
    evalTaxRelief c = .pendingApproval := by
  simp [evalTaxRelief, he, hg, hr]

/-- 第 5 条：属减征情形但尚未核定是否在批准期限内（`none`）时，结果保持待核定。 -/
theorem art5_missing_term_pending (c : TaxReliefCase) (g : ReductionGround)
    (he : c.exemptItem = none) (hg : c.reductionGround = some g)
    (ht : c.withinApprovedTerm = none) :
    evalTaxRelief c = .pendingApproval := by
  cases c.reductionRateBps <;> simp [evalTaxRelief, he, hg, ht]

/-- 第 5 条：超出批准减征期限（`some false`）时，不予减征并恢复全额纳税。 -/
theorem art5_outside_term_standard_tax (c : TaxReliefCase) (g : ReductionGround) (rate : Nat)
    (he : c.exemptItem = none) (hg : c.reductionGround = some g)
    (hr : c.reductionRateBps = some rate) (ht : c.withinApprovedTerm = some false) :
    evalTaxRelief c = .standardTax c.grossTaxBeforeReliefFen := by
  simp [evalTaxRelief, he, hg, hr, ht]

/-- 第 5 条：减征幅度超过 100%（> 10000 万分比）时不予自动放行，保持待核定。 -/
theorem art5_invalid_rate_over_10000_pending (c : TaxReliefCase) (g : ReductionGround) (rate : Nat)
    (he : c.exemptItem = none) (hg : c.reductionGround = some g)
    (hr : c.reductionRateBps = some rate) (ht : c.withinApprovedTerm = some true)
    (hover : rate > 10000) :
    evalTaxRelief c = .pendingApproval := by
  have hnot : ¬ rate ≤ 10000 := by omega
  simp [evalTaxRelief, he, hg, hr, ht, hnot]

/-- 第 5 条金额守恒定理：经批准减征的减征额与实纳税额之和，恒等于原应纳税额。 -/
theorem art5_reduction_conserved (origFen rateBps : Nat) :
    calcReductionFen origFen rateBps + calcPayableAfterReductionFen origFen rateBps = origFen := by
  unfold calcPayableAfterReductionFen calcReductionFen
  have hle : origFen * min rateBps 10000 / 10000 ≤ origFen := by
    have hm : min rateBps 10000 ≤ 10000 := Nat.min_le_right rateBps 10000
    have hmul : origFen * min rateBps 10000 ≤ origFen * 10000 := Nat.mul_le_mul_left origFen hm
    omega
  omega

/-- 第 5 条精确整数交叉相乘上界定理：减征额乘以 10000 不超过原应纳税额与有效减征万分比的乘积。 -/
theorem art5_reduction_cross_mul_bound (origFen rateBps : Nat) :
    calcReductionFen origFen rateBps * 10000 ≤ origFen * min rateBps 10000 := by
  unfold calcReductionFen
  have h := Nat.div_mul_le_self (origFen * min rateBps 10000) 10000
  exact h

/-- 第 5 条：减征幅度为 0 万分比时，减征额为 0 且实纳税额等于原应纳税额。 -/
theorem art5_zero_rate_no_reduction (origFen : Nat) :
    calcReductionFen origFen 0 = 0 ∧ calcPayableAfterReductionFen origFen 0 = origFen := by
  simp [calcReductionFen, calcPayableAfterReductionFen]

/-- 第 5 条：减征幅度为 10000 万分比（100%）时，全额减征且实纳税额为 0。 -/
theorem art5_full_rate_zero_payable (origFen : Nat) :
    calcReductionFen origFen 10000 = origFen ∧ calcPayableAfterReductionFen origFen 10000 = 0 := by
  have h1 : (origFen * 10000) / 10000 = origFen := Nat.mul_div_cancel origFen (by decide)
  simp [calcReductionFen, calcPayableAfterReductionFen, h1]

/-! ## 三、具体算例（第 4 条、第 5 条） -/

/-- 第 4、5 条清单与授权具体算例：核验国债利息、保险赔款与国务院其他免税项的备案规则差异，
以及第 5 条省级与国务院分级授权。 -/
theorem art4_art5_exempt_and_filing_concrete :
    requiresNpcStandingCommitteeFiling .nationalBondInterest = false ∧
    requiresNpcStandingCommitteeFiling .insuranceIndemnity = false ∧
    requiresNpcStandingCommitteeFiling .stateCouncilOtherExempt = true ∧
    reductionAuthorization .disabledElderlyMartyrFamily = (.provincialGov, .provincialPeopleCongressSC) ∧
    reductionAuthorization .naturalDisasterMajorLoss = (.provincialGov, .provincialPeopleCongressSC) ∧
    reductionAuthorization .stateCouncilOtherReduction = (.stateCouncil, .npcStandingCommittee) := by
  decide

/-- 第 4、5 条减征与免征具体算例：以原应纳税额 10,000 元（1,000,000 分）为例，
核验国债利息全额免征、残疾人员 50% 减征、100% 减征、超出批准期限恢复全额纳税及未核定 `none` 保留。 -/
theorem art5_reduction_calculation_concrete :
    let exemptCase : TaxReliefCase :=
      { grossTaxBeforeReliefFen := 1000000
      , exemptItem := some .nationalBondInterest
      , reductionGround := none
      , reductionRateBps := none
      , withinApprovedTerm := none
      }
    let halfReduction : TaxReliefCase :=
      { grossTaxBeforeReliefFen := 1000000
      , exemptItem := none
      , reductionGround := some .disabledElderlyMartyrFamily
      , reductionRateBps := some 5000
      , withinApprovedTerm := some true
      }
    let fullReduction : TaxReliefCase := { halfReduction with reductionRateBps := some 10000 }
    let expiredTerm : TaxReliefCase := { halfReduction with withinApprovedTerm := some false }
    let pendingRate : TaxReliefCase := { halfReduction with reductionRateBps := none }
    evalTaxRelief exemptCase = .fullyExempt 1000000 ∧
    outcomePayableFen (evalTaxRelief exemptCase) = some 0 ∧
    evalTaxRelief halfReduction = .reducedTax 500000 500000 ∧
    evalTaxRelief fullReduction = .reducedTax 1000000 0 ∧
    evalTaxRelief expiredTerm = .standardTax 1000000 ∧
    evalTaxRelief pendingRate = .pendingApproval ∧
    outcomePayableFen (evalTaxRelief pendingRate) = none := by
  decide

/-- Main.lean 演示输出入口：展示第 4、5 条十项免税清单、分级授权与减征守恒算例。 -/
def demoOutput : IO Unit := do
  let exemptCase : TaxReliefCase :=
    { grossTaxBeforeReliefFen := 1000000
    , exemptItem := some .nationalBondInterest
    , reductionGround := none
    , reductionRateBps := none
    , withinApprovedTerm := none
    }
  let halfReduction : TaxReliefCase :=
    { grossTaxBeforeReliefFen := 1000000
    , exemptItem := none
    , reductionGround := some .disabledElderlyMartyrFamily
    , reductionRateBps := some 5000
    , withinApprovedTerm := some true
    }
  IO.println ""
  IO.println "《个人所得税法》第4、5条免税清单与减征授权规则"
  IO.println s!"    - 第4条免税项总数={allExemptItems.length} 国债利息结果={repr (evalTaxRelief exemptCase)}"
  IO.println s!"    - 第5条残疾人员减征50%(原税10000元): 结果={repr (evalTaxRelief halfReduction)} 实纳(分)={repr (outcomePayableFen (evalTaxRelief halfReduction))}"

end CnLaw.Semantics.IndividualIncomeTaxExempt
