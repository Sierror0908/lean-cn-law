import Init

/-!
# CnLaw.Semantics.LoanInterestStructure — 《民法典》借款合同成立时点与利息三重结构语义建模与核验

本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编
第十二章借款合同第六百七十九条、第六百八十条（逐字语料见 `corpus/civil_code_contracts.md` 第 791–797 行；
注释中阿拉伯数字条号对应语料汉字条号）进行 Lean 4 正面核验。

口径与计量单位：本金与利息数额统一以分（fen）为货币计量单位（1 元 = 100 分）；利率以基点（bps，
1% = 100 bps，100% = 10,000 bps）表示；日期以自然数表示日序号。未达成合意、未提供借款或外部
法定利率上限未给定等缺省项统一以 `Option Nat` 承载（`none` 表示缺省，不静默归零）。

## 核心规则与核验内容

1. **自然人之间借款合同的实践性成立时点**（第 679 条）：自然人之间的借款合同，自贷款人提供借款时成立。经证明，自然人之间借款在贷款人尚未提供借款（`disbursementDay = none`）或尚未达成合意（`agreedDay = none`）时均不成立；提供借款的，以提供借款之日为成立日，区别于非自然人之间借款合同以合意之日成立（`art679_natural_unfunded_not_formed`、`art679_natural_formed_at_disbursement`、`art679_natural_no_agreement_not_formed`、`art679_non_natural_formed_at_agreement`、`art679_formation_concrete`）。
2. **禁止高利放贷与利率上限拆分守恒**（第 680 条第 1 款）：禁止高利放贷，借款的利率不得违反国家有关规定。经证明，外部法定上限未给定（`capBps = none`）时合规判定保持 `none` 而不静默归零（`art680_cap_none_unknown`）；给定上限 `cap` 时，约定利率不超过 `cap` 为合规，超过即违反禁止高利放贷规定（`art680_rate_compliant_iff`、`art680_usury_rejected`），且任意约定利率恒等于合规保留部分与超限部分之和（`art680_rate_split_conserved`）。
3. **无利息约定与约定不明的二元分流结构**（第 680 条第 2、3 款）：借款合同对支付利息没有约定的，无论主体类型一律视为没有利息（`art680_none_agreed_always_zero`）；对支付利息约定不明确且当事人不能达成补充协议的，非自然人之间借款按当地或者当事人的交易方式、交易习惯、市场利率等因素确定利息（`art680_unclear_non_natural_external`），而自然人之间借款的视为没有利息（`art680_unclear_natural_zero`）；当事人达成补充协议的，按补充协议利率执行（`art680_supplement_overrides_unclear`）。视为没有利息时，应付利息为 0 且应还总额恒等于本金（`art680_zero_interest_repayment_conserved`）。
4. **具体算例**（`art679_formation_concrete`、`art680_interest_structure_concrete`）：自然人借款第 10 日达成合意、第 15 日提供借款，成立日为第 15 日而非第 10 日，未提供借款则不成立；国家有关规定利率上限设为 1,200 bps（12.00%）时，约定 1,200 bps 合规，约定 1,201 bps（仅高 1 bps）即违背禁止高利放贷规定且超限部分为 1 bps；约定不明且无补充协议时，自然人之间借款视为没有利息，非自然人之间借款则转由交易方式、习惯与市场利率确定。

## 边界声明与建模边界

- **与既有 `CnLaw/Semantics/CivilCommercial/Contracts/PrivateLending.lean` 分工**：既有模块依据《最高人民法院关于审理民间借贷案件适用法律若干问题的规定》（法释〔2020〕17 号）建模一年期 LPR 四倍司法保护上限、砍头息还原与复利双约束；本模块建模《民法典》第 679–680 条的法定基础框架（自然人借款实践性成立、禁止高利放贷原则、无约定与约定不明时的无息推定及主体分流），两者层次互补、条文不重叠。
- **建模边界**：本模块不建模金融机构借款利率监管细则及国家有关规定具体上限之确定、交易方式/交易习惯/市场利率之个案估值核算、补充协议效力审查，以及借款交付方式（现金、转账、票据等）之事实认定；上述事项由审理者结合外部规范与事实另行认定。
-/

namespace CnLaw.Semantics.LoanInterestStructure

/-! ## 一、借款主体类型与自然人借款合同成立时点（第 679 条） -/

/-- 借款合同主体类型：区分自然人之间借款与非自然人参与之借款。 -/
inductive LoanPartyType where
  | naturalToNatural
  | nonNaturalInvolved
  deriving Repr, DecidableEq

/-- 第 679 条借款合同成立时点案件输入。
未达成合意时 `agreedDay = none`，贷款人尚未提供借款时 `disbursementDay = none`。 -/
structure LoanFormationCase where
  /-- 借款主体类型。 -/
  partyType : LoanPartyType
  /-- 双方达成借款合意之日序号；`none` 表示尚未达成合意。 -/
  agreedDay : Option Nat
  /-- 贷款人提供借款之日序号；`none` 表示尚未提供借款。 -/
  disbursementDay : Option Nat
  deriving Repr, DecidableEq

/-- 借款合同成立之日判定（第 679 条）：
“自然人之间的借款合同，自贷款人提供借款时成立。”
自然人之间借款须合意与提供借款兼具，并以提供借款之日为成立日；非自然人之间借款以达成合意之日为成立日。 -/
def formationDay (c : LoanFormationCase) : Option Nat :=
  match c.partyType with
  | .naturalToNatural =>
    match c.agreedDay, c.disbursementDay with
    | some _, some dd => some dd
    | _, _ => none
  | .nonNaturalInvolved => c.agreedDay

/-- 借款合同是否成立判定（第 679 条）。 -/
def isFormed (c : LoanFormationCase) : Bool :=
  (formationDay c).isSome

/-- 第 679 条未提供借款分支（`disbursementDay = none`）：自然人之间的借款合同尚未提供借款的，合同不成立。 -/
theorem art679_natural_unfunded_not_formed (c : LoanFormationCase)
    (hNat : c.partyType = .naturalToNatural)
    (hNoFund : c.disbursementDay = none) :
    formationDay c = none ∧ isFormed c = false := by
  cases hA : c.agreedDay <;> simp [formationDay, isFormed, hNat, hNoFund, hA]

/-- 第 679 条提供借款时成立：自然人之间达成合意并由贷款人提供借款的，自提供借款之日成立。 -/
theorem art679_natural_formed_at_disbursement (c : LoanFormationCase) (ad dd : Nat)
    (hNat : c.partyType = .naturalToNatural)
    (hA : c.agreedDay = some ad) (hD : c.disbursementDay = some dd) :
    formationDay c = some dd ∧ isFormed c = true := by
  simp [formationDay, isFormed, hNat, hA, hD]

/-- 第 679 条未达成合意分支（`agreedDay = none`）：尚未达成合意的，自然人之间借款合同不成立。 -/
theorem art679_natural_no_agreement_not_formed (c : LoanFormationCase)
    (hNat : c.partyType = .naturalToNatural)
    (hNoAgree : c.agreedDay = none) :
    formationDay c = none ∧ isFormed c = false := by
  simp [formationDay, isFormed, hNat, hNoAgree]

/-- 非自然人之间借款对照：非自然人参与的借款合同自达成合意之日成立，不以提供借款为成立要件。 -/
theorem art679_non_natural_formed_at_agreement (c : LoanFormationCase) (ad : Nat)
    (hNon : c.partyType = .nonNaturalInvolved)
    (hA : c.agreedDay = some ad) :
    formationDay c = some ad ∧ isFormed c = true := by
  simp [formationDay, isFormed, hNon, hA]

/-- 第 679 条具体算例：自然人借款第 10 日达成合意、第 15 日提供借款，则第 15 日成立；未提供借款则不成立；
非自然人借款第 10 日达成合意，即便尚未放款亦于第 10 日成立。 -/
theorem art679_formation_concrete :
    formationDay { partyType := .naturalToNatural, agreedDay := some 10, disbursementDay := some 15 } = some 15 ∧
    isFormed { partyType := .naturalToNatural, agreedDay := some 10, disbursementDay := some 15 } = true ∧
    formationDay { partyType := .naturalToNatural, agreedDay := some 10, disbursementDay := none } = none ∧
    isFormed { partyType := .naturalToNatural, agreedDay := some 10, disbursementDay := none } = false ∧
    formationDay { partyType := .nonNaturalInvolved, agreedDay := some 10, disbursementDay := none } = some 10 ∧
    isFormed { partyType := .nonNaturalInvolved, agreedDay := some 10, disbursementDay := none } = true := by
  decide

/-! ## 二、禁止高利放贷与利息三重结构（第 680 条） -/

/-- 借款合同利息约定状态（第 680 条第 2、3 款）。 -/
inductive InterestStipulation where
  /-- 对支付利息没有约定。 -/
  | noneAgreed
  /-- 对支付利息约定不明确，且当事人不能达成补充协议。 -/
  | unclearNoSupplement
  /-- 对支付利息约定不明确，但当事人达成补充协议（约定利率，单位 bps）。 -/
  | unclearWithSupplement (rateBps : Nat)
  /-- 明确约定利息（约定利率，单位 bps）。 -/
  | clearAgreed (rateBps : Nat)
  deriving Repr, DecidableEq

/-- 借款利息法律效果分类（第 680 条第 2、3 款）。 -/
inductive InterestOutcome where
  /-- 视为没有利息。 -/
  | zeroInterest
  /-- 按照当地或者当事人的交易方式、交易习惯、市场利率等因素确定利息。 -/
  | determinedByExternalFactors
  /-- 按约定利率计息（仍须受第 680 条第 1 款国家有关规定限制）。 -/
  | governedByRate (rateBps : Nat)
  deriving Repr, DecidableEq

/-- 利息法律效果判定（第 680 条第 2、3 款）：
“借款合同对支付利息没有约定的，视为没有利息。”
“借款合同对支付利息约定不明确，当事人不能达成补充协议的，按照当地或者当事人的交易方式、交易习惯、市场利率等因素确定利息；自然人之间借款的，视为没有利息。” -/
def resolveInterest (party : LoanPartyType) (stip : InterestStipulation) : InterestOutcome :=
  match stip with
  | .noneAgreed => .zeroInterest
  | .unclearNoSupplement =>
    match party with
    | .naturalToNatural => .zeroInterest
    | .nonNaturalInvolved => .determinedByExternalFactors
  | .unclearWithSupplement r => .governedByRate r
  | .clearAgreed r => .governedByRate r

/-- 禁止高利放贷合规判定（第 680 条第 1 款）：
“禁止高利放贷，借款的利率不得违反国家有关规定。”
外部法定利率上限未给定（`none`）时返回 `none`，不静默归零；给定上限 `cap` 时，判定 `rateBps ≤ cap`。 -/
def rateCompliant (rateBps : Nat) (capBps : Option Nat) : Option Bool :=
  match capBps with
  | none => none
  | some cap => some (decide (rateBps ≤ cap))

/-- 合规保留利率（不超过国家有关规定上限的部分，单位 bps）。 -/
def cappedRateBps (rateBps : Nat) (capBps : Option Nat) : Option Nat :=
  match capBps with
  | none => none
  | some cap => some (min rateBps cap)

/-- 超出国家有关规定上限的利率部分（单位 bps）。 -/
def excessRateBps (rateBps capBps : Nat) : Nat :=
  rateBps - capBps

/-- 视为没有利息时的应还总额核算（单位：分）。 -/
def repaymentUnderOutcome (principalFen : Nat) (outcome : InterestOutcome) (externalInterestFen : Nat) : Nat :=
  match outcome with
  | .zeroInterest => principalFen
  | .determinedByExternalFactors => principalFen + externalInterestFen
  | .governedByRate _ => principalFen + externalInterestFen

/-- 第 680 条第 2 款：借款合同对支付利息没有约定的，无论主体类型，一律视为没有利息。 -/
theorem art680_none_agreed_always_zero (party : LoanPartyType) :
    resolveInterest party .noneAgreed = .zeroInterest := by
  rfl

/-- 第 680 条第 3 款但书：自然人之间借款对支付利息约定不明确且不能达成补充协议的，视为没有利息。 -/
theorem art680_unclear_natural_zero :
    resolveInterest .naturalToNatural .unclearNoSupplement = .zeroInterest := by
  rfl

/-- 第 680 条第 3 款主文：非自然人之间借款对支付利息约定不明确且不能达成补充协议的，
按照当地或者当事人的交易方式、交易习惯、市场利率等因素确定利息。 -/
theorem art680_unclear_non_natural_external :
    resolveInterest .nonNaturalInvolved .unclearNoSupplement = .determinedByExternalFactors := by
  rfl

/-- 第 680 条第 3 款补充协议优先：约定不明确但当事人达成补充协议的，按补充协议利率确定。 -/
theorem art680_supplement_overrides_unclear (party : LoanPartyType) (r : Nat) :
    resolveInterest party (.unclearWithSupplement r) = .governedByRate r := by
  rfl

/-- 第 680 条第 1 款上限缺省分支（`capBps = none`）：国家有关规定上限未给定时，合规判定与保留利率均保持 `none`。 -/
theorem art680_cap_none_unknown (r : Nat) :
    rateCompliant r none = none ∧ cappedRateBps r none = none := by
  simp [rateCompliant, cappedRateBps]

/-- 第 680 条第 1 款合规充要条件：给定国家有关规定上限 `cap` 时，借款利率合规当且仅当 `r ≤ cap`。 -/
theorem art680_rate_compliant_iff (r cap : Nat) :
    rateCompliant r (some cap) = some true ↔ r ≤ cap := by
  simp [rateCompliant]

/-- 第 680 条第 1 款禁止高利放贷：借款利率超过国家有关规定上限的，违反该款规定。 -/
theorem art680_usury_rejected (r cap : Nat) (h : cap < r) :
    rateCompliant r (some cap) = some false := by
  have hNotLe : ¬ (r ≤ cap) := by omega
  simp [rateCompliant, hNotLe]

/-- 第 680 条第 1 款利率拆分守恒定理：任意约定利率 `r` 恒等于合规保留部分 `min r cap` 与超限部分 `r - cap` 之和。 -/
theorem art680_rate_split_conserved (r cap : Nat) :
    min r cap + excessRateBps r cap = r := by
  simp [excessRateBps]
  omega

/-- 第 680 条第 2、3 款无息本金守恒定理：依法视为没有利息时，应还总额恒等于本金，不受外部试算利息数额影响。 -/
theorem art680_zero_interest_repayment_conserved (principalFen extIntFen : Nat) :
    repaymentUnderOutcome principalFen .zeroInterest extIntFen = principalFen := by
  rfl

/-- 第 680 条具体算例：国家规定上限 1,200 bps（12.00%）时，1,200 bps 合规，1,201 bps（高 1 bps）违背规定且超限 1 bps，
上限 `none` 时返回 `none`；无约定一律无息，约定不明且无补充协议时自然人无息而非自然人按外部因素确定。 -/
theorem art680_interest_structure_concrete :
    rateCompliant 1200 (some 1200) = some true ∧
    rateCompliant 1201 (some 1200) = some false ∧
    excessRateBps 1201 1200 = 1 ∧
    rateCompliant 1200 none = none ∧
    resolveInterest .naturalToNatural .noneAgreed = .zeroInterest ∧
    resolveInterest .nonNaturalInvolved .noneAgreed = .zeroInterest ∧
    resolveInterest .naturalToNatural .unclearNoSupplement = .zeroInterest ∧
    resolveInterest .nonNaturalInvolved .unclearNoSupplement = .determinedByExternalFactors ∧
    resolveInterest .naturalToNatural (.unclearWithSupplement 600) = .governedByRate 600 ∧
    repaymentUnderOutcome 10_000_000 .zeroInterest 500_000 = 10_000_000 := by
  decide

/-- Main.lean 演示输出入口：第 679–680 条自然人借款成立时点与利息三重结构算例。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第679-680条借款合同成立时点与利息三重结构"
  IO.println s!"    - 第679条成立日(自然人合意第10日/放款第15日; 自然人未放款; 非自然人未放款): {repr (formationDay { partyType := .naturalToNatural, agreedDay := some 10, disbursementDay := some 15 })} / {repr (formationDay { partyType := .naturalToNatural, agreedDay := some 10, disbursementDay := none })} / {repr (formationDay { partyType := .nonNaturalInvolved, agreedDay := some 10, disbursementDay := none })}"
  IO.println s!"    - 第680条第1款利率合规(上限1200bps; 1200/1201/上限缺省): {repr (rateCompliant 1200 (some 1200))} / {repr (rateCompliant 1201 (some 1200))} / {repr (rateCompliant 1200 none)}"
  IO.println s!"    - 第680条第2-3款分流(无约定/自然人约定不明/非自然人约定不明): {repr (resolveInterest .naturalToNatural .noneAgreed)} / {repr (resolveInterest .naturalToNatural .unclearNoSupplement)} / {repr (resolveInterest .nonNaturalInvolved .unclearNoSupplement)}"

end CnLaw.Semantics.LoanInterestStructure
