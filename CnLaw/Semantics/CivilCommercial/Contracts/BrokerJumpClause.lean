import Init

/-!
# CnLaw.Semantics.BrokerJumpClause — 《民法典》第 965 条中介合同绕开中介人直接订立合同支付报酬语义建模及守恒证明

版本与口径：本模块依据《民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）合同编
第二十六章第九百六十五条（语料 `corpus/civil_code_contracts.md` 第 1677 行），并参照第九百六十三条
第 1 款报酬确定规则（同语料第 1671 行），对委托人接受中介服务后利用交易机会或媒介服务绕开中介人
直接订立合同时的报酬支付义务进行 Lean 4 正面核验。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；合同约定报酬与根据中介人劳务合理确定的
报酬均以 `Option Nat` 承载（`none` 表示未约定或尚未核定），不静默归零。条款编号以阿拉伯数字简称
指代语料汉字条号（如第 965 条指代第九百六十五条）。

1. **四项累积构成要件**（第 965 条）：“委托人在接受中介人的服务后，利用中介人提供的交易机会或者媒介服务，绕开中介人直接订立合同的，应当向中介人支付报酬。”
   第 965 条报酬支付义务的成立须同时具备四项要件：委托人接受中介人的服务、利用中介人提供的交易机会
   或者媒介服务、绕开中介人、直接订立合同（`art965_trigger_iff`）。其中交易机会与媒介服务二者择一
   或兼具均满足（`art965_trading_opportunity_suffices`、`art965_intermediary_service_suffices`）；
   欠缺任一要件的，不触发第 965 条报酬支付义务（`art965_no_accepted_service_not_triggered`、
   `art965_neither_contribution_not_triggered`、`art965_no_bypass_not_triggered`、
   `art965_no_direct_contract_not_triggered`、`art965_not_triggered_payable_none`）。具体算例：
   约定中介费 20,000 元时，四要件齐备（利用交易机会或媒介服务）应付 20,000 元，任一要件缺失则
   应付为 `none`（`art965_elements_concrete`）。

2. **报酬数额的确定顺位**（第 965 条、第 963 条第 1 款）：触发第 965 条义务时，有约定报酬（`some a`）
   的优先按约定报酬支付（`art965_agreed_fee_takes_precedence`）；未约定报酬（`none`）的，依合理报酬
   确定（`art965_fallback_to_reasonable_fee_when_agreed_none`）；约定报酬与合理报酬均为 `none` 时，
   应付报酬保持 `none` 而非静默归零（`art965_both_fees_none_returns_none`）。具体算例：约定 20,000 元
   且合理报酬 15,000 元时按约定付 20,000 元；未约定时按合理报酬付 15,000 元；两者皆 `none` 时返回
   `none`（`art965_fee_resolution_concrete`）。

3. **报酬分配守恒与两态穷尽**（第 965 条）：委托人应支付的报酬与免于支付的数额之和恒等于基准报酬额
   （`art965_remuneration_allocation_conserved`）；第 965 条报酬义务触发与否呈两态穷尽
   （`art965_trigger_exhaustive`）。

建模边界：本模块不建模“交易机会”是否具独家性或可公开获取的事实认定、多家房产中介同时提供同一房源
信息时的因果关系判断、委托人借用近亲属或关联主体名义订立合同的实质主体认定、第 963 条第 1 款
合理报酬的具体劳务估价、以及违约金酌减或第 964 条必要费用请求——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.BrokerJumpClause

/-! ## 一、中介服务利用情形与案件结构（第 965 条） -/

/-- 第 965 条委托人利用中介服务的类型：利用交易机会、利用媒介服务、两者兼具、或均未利用。 -/
inductive BrokerContribution where
  | tradingOpportunity
  | intermediaryService
  | both
  | neither
  deriving Repr, DecidableEq

/-- 判定委托人是否利用了中介人提供的交易机会或者媒介服务（第 965 条）。 -/
def usedBrokerContribution (c : BrokerContribution) : Bool :=
  match c with
  | .neither => false
  | _ => true

/-- 第 965 条绕开中介人直接订立合同案件输入：是否接受中介人服务、利用中介服务的类型、是否绕开中介人、
是否直接订立合同、约定报酬（分）及合理报酬（分）。 -/
structure BrokerJumpCase where
  acceptedService : Bool
  contributionUsed : BrokerContribution
  bypassedBroker : Bool
  concludedDirectly : Bool
  agreedFeeFen : Option Nat
  reasonableFeeFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 965 条报酬支付义务触发判定：“委托人在接受中介人的服务后，利用中介人提供的交易机会或者媒介服务，绕开中介人直接订立合同的，应当向中介人支付报酬。” -/
def jumpClauseTriggered (x : BrokerJumpCase) : Bool :=
  x.acceptedService && usedBrokerContribution x.contributionUsed && x.bypassedBroker && x.concludedDirectly

/-- 基准报酬确定（参照第 963 条第 1 款）：“对中介人的报酬没有约定或者约定不明确，依据本法第五百一十条的规定仍不能确定的，根据中介人的劳务合理确定。” -/
def baseRemunerationFen (x : BrokerJumpCase) : Option Nat :=
  match x.agreedFeeFen with
  | some a => some a
  | none => x.reasonableFeeFen

/-- 委托人依第 965 条应向中介人支付的报酬（分）。 -/
def payableRemunerationFen (x : BrokerJumpCase) : Option Nat :=
  if jumpClauseTriggered x then baseRemunerationFen x else none

/-- 委托人依第 965 条免于支付的基准报酬部分（分）。 -/
def unpaidClaimedFeeFen (x : BrokerJumpCase) : Nat :=
  (baseRemunerationFen x).getD 0 - (payableRemunerationFen x).getD 0

/-! ## 二、四项构成要件与逐项缺失判定（第 965 条） -/

/-- 触发充要条件（第 965 条）：支付报酬义务成立当且仅当接受服务、利用交易机会或媒介服务、绕开中介人、
直接订立合同四项要件同时具备。 -/
theorem art965_trigger_iff (x : BrokerJumpCase) :
    jumpClauseTriggered x = true ↔
      x.acceptedService = true ∧
      x.contributionUsed ≠ .neither ∧
      x.bypassedBroker = true ∧
      x.concludedDirectly = true := by
  cases x with
  | mk acc contrib byp dir ag reas =>
    cases acc <;> cases contrib <;> cases byp <;> cases dir <;>
      simp [jumpClauseTriggered, usedBrokerContribution]

/-- 仅利用交易机会即可触发（第 965 条）：其余三要件齐备且利用交易机会的，触发支付报酬义务。 -/
theorem art965_trading_opportunity_suffices (x : BrokerJumpCase)
    (ha : x.acceptedService = true) (hc : x.contributionUsed = .tradingOpportunity)
    (hb : x.bypassedBroker = true) (hd : x.concludedDirectly = true) :
    jumpClauseTriggered x = true := by
  simp [jumpClauseTriggered, usedBrokerContribution, ha, hc, hb, hd]

/-- 仅利用媒介服务即可触发（第 965 条）：其余三要件齐备且利用媒介服务的，触发支付报酬义务。 -/
theorem art965_intermediary_service_suffices (x : BrokerJumpCase)
    (ha : x.acceptedService = true) (hc : x.contributionUsed = .intermediaryService)
    (hb : x.bypassedBroker = true) (hd : x.concludedDirectly = true) :
    jumpClauseTriggered x = true := by
  simp [jumpClauseTriggered, usedBrokerContribution, ha, hc, hb, hd]

/-- 未接受中介人服务不触发（第 965 条）：委托人未接受中介人服务的，不触发第 965 条义务。 -/
theorem art965_no_accepted_service_not_triggered (x : BrokerJumpCase)
    (ha : x.acceptedService = false) :
    jumpClauseTriggered x = false := by
  simp [jumpClauseTriggered, ha]

/-- 未利用交易机会及媒介服务不触发（第 965 条）：委托人既未利用交易机会又未利用媒介服务的，不触发第 965 条义务。 -/
theorem art965_neither_contribution_not_triggered (x : BrokerJumpCase)
    (hc : x.contributionUsed = .neither) :
    jumpClauseTriggered x = false := by
  simp [jumpClauseTriggered, usedBrokerContribution, hc]

/-- 未绕开中介人不触发（第 965 条）：委托人未绕开中介人的，不适用第 965 条绕开规则。 -/
theorem art965_no_bypass_not_triggered (x : BrokerJumpCase)
    (hb : x.bypassedBroker = false) :
    jumpClauseTriggered x = false := by
  simp [jumpClauseTriggered, hb]

/-- 未直接订立合同不触发（第 965 条）：委托人未直接订立合同的，不触发第 965 条义务。 -/
theorem art965_no_direct_contract_not_triggered (x : BrokerJumpCase)
    (hd : x.concludedDirectly = false) :
    jumpClauseTriggered x = false := by
  simp [jumpClauseTriggered, hd]

/-- 未触发时应付报酬为 `none`（第 965 条）：四项要件任一欠缺时，依本条应付报酬恒为 `none`。 -/
theorem art965_not_triggered_payable_none (x : BrokerJumpCase)
    (h : jumpClauseTriggered x = false) :
    payableRemunerationFen x = none := by
  simp [payableRemunerationFen, h]

/-! ## 三、报酬顺位、缺失分支与守恒不变量（第 965 条、第 963 条第 1 款） -/

/-- 约定报酬优先（第 965 条、第 963 条第 1 款）：要件齐备且有约定报酬 `some a` 时，按约定报酬支付。 -/
theorem art965_agreed_fee_takes_precedence (x : BrokerJumpCase) (a : Nat)
    (ht : jumpClauseTriggered x = true) (ha : x.agreedFeeFen = some a) :
    payableRemunerationFen x = some a := by
  simp [payableRemunerationFen, baseRemunerationFen, ht, ha]

/-- 未约定报酬时适用合理报酬（`Option Nat` 的 `none` 分支）：要件齐备且 `agreedFeeFen = none` 时，
依合理报酬确定应付数额。 -/
theorem art965_fallback_to_reasonable_fee_when_agreed_none (x : BrokerJumpCase)
    (ht : jumpClauseTriggered x = true) (ha : x.agreedFeeFen = none) :
    payableRemunerationFen x = x.reasonableFeeFen := by
  simp [payableRemunerationFen, baseRemunerationFen, ht, ha]

/-- 双项报酬均缺失（`none`）：约定报酬与合理报酬均为 `none` 时，应付报酬恒为 `none`，不静默归零。 -/
theorem art965_both_fees_none_returns_none (x : BrokerJumpCase)
    (ha : x.agreedFeeFen = none) (hr : x.reasonableFeeFen = none) :
    payableRemunerationFen x = none := by
  by_cases ht : jumpClauseTriggered x
  · simp [payableRemunerationFen, baseRemunerationFen, ht, ha, hr]
  · simp [payableRemunerationFen, ht]

/-- 报酬分配守恒（第 965 条）：委托人应支付报酬与免于支付数额之和恒等于基准报酬额。 -/
theorem art965_remuneration_allocation_conserved (x : BrokerJumpCase) :
    (payableRemunerationFen x).getD 0 + unpaidClaimedFeeFen x = (baseRemunerationFen x).getD 0 := by
  by_cases ht : jumpClauseTriggered x
  · simp [payableRemunerationFen, unpaidClaimedFeeFen, ht]
  · simp [payableRemunerationFen, unpaidClaimedFeeFen, ht]

/-- 触发结果两态穷尽（第 965 条）：任一案件或者触发第 965 条报酬义务，或者不触发。 -/
theorem art965_trigger_exhaustive (x : BrokerJumpCase) :
    jumpClauseTriggered x = true ∨ jumpClauseTriggered x = false := by
  cases jumpClauseTriggered x <;> simp

/-! ## 四、具体算例（`decide` 零公理核验） -/

/-- 四项要件逐项缺失具体算例（第 965 条）：约定中介费 20,000 元（2,000,000 分），四要件齐备（利用
交易机会或利用媒介服务）均应付 20,000 元；分别缺失接受服务、利用机会或服务、绕开中介人、直接订立合同
任一项时，应付报酬均为 `none`。 -/
theorem art965_elements_concrete :
    let fullOpp : BrokerJumpCase :=
      { acceptedService := true
        contributionUsed := .tradingOpportunity
        bypassedBroker := true
        concludedDirectly := true
        agreedFeeFen := some 2000000
        reasonableFeeFen := some 1500000 }
    payableRemunerationFen fullOpp = some 2000000 ∧
    payableRemunerationFen { fullOpp with contributionUsed := .intermediaryService } = some 2000000 ∧
    payableRemunerationFen { fullOpp with acceptedService := false } = none ∧
    payableRemunerationFen { fullOpp with contributionUsed := .neither } = none ∧
    payableRemunerationFen { fullOpp with bypassedBroker := false } = none ∧
    payableRemunerationFen { fullOpp with concludedDirectly := false } = none := by
  decide

/-- 报酬确定顺位具体算例（第 965 条、第 963 条第 1 款）：有约定 20,000 元且核定合理报酬 15,000 元时
按约定付 20,000 元；未约定（`none`）时按合理报酬付 15,000 元；两者皆 `none` 时返回 `none`。 -/
theorem art965_fee_resolution_concrete :
    let base : BrokerJumpCase :=
      { acceptedService := true
        contributionUsed := .both
        bypassedBroker := true
        concludedDirectly := true
        agreedFeeFen := some 2000000
        reasonableFeeFen := some 1500000 }
    payableRemunerationFen base = some 2000000 ∧
    payableRemunerationFen { base with agreedFeeFen := none } = some 1500000 ∧
    payableRemunerationFen { base with agreedFeeFen := none, reasonableFeeFen := none } = none := by
  decide

/-- Main.lean 演示输出入口：第 965 条绕开中介人直接订立合同报酬支付具体算例演示。 -/
def demoOutput : IO Unit := do
  let fullOpp : BrokerJumpCase :=
    { acceptedService := true, contributionUsed := .tradingOpportunity, bypassedBroker := true,
      concludedDirectly := true, agreedFeeFen := some 2000000, reasonableFeeFen := some 1500000 }
  let noUse : BrokerJumpCase := { fullOpp with contributionUsed := .neither }
  let noAgreed : BrokerJumpCase := { fullOpp with agreedFeeFen := none }
  IO.println ""
  IO.println "《民法典》第965条绕开中介人直接订立合同支付报酬"
  IO.println s!"    - 四要件齐备(约定20,000元): 应付={repr (payableRemunerationFen fullOpp)} / 未利用机会或服务={repr (payableRemunerationFen noUse)}"
  IO.println s!"    - 未约定报酬转合理报酬(15,000元): 应付={repr (payableRemunerationFen noAgreed)}"

end CnLaw.Semantics.BrokerJumpClause
