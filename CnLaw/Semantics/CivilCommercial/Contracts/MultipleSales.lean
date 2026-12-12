import Init.Omega

/-!
《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》
（2020年修正，2021年1月1日起施行）第6、7条。限同一出卖人就同一动产
与甲乙分别订立买卖合同。输出是相应请求可获支持的买受人和请求类型。
合同效力、交付认定、何种付款计为支付价款、登记效力均依外部核实。
-/

namespace CnLaw.Semantics.MultipleSales

inductive Buyer where
  | a | b
  deriving Repr, DecidableEq

/-- 各类事件内部的先后序号，可为零，不在不同类型的事件之间比较。 -/
inductive Event where
  | absent
  | occurred (rank : Nat)
  | unknown
  deriving Repr, DecidableEq

inductive Priority where
  | neither
  | first (buyer : Buyer)
  | uncertain
  deriving Repr, DecidableEq

def compareEvents : Event → Event → Priority
  | .absent, .absent => .neither
  | .occurred _, .absent => .first .a
  | .absent, .occurred _ => .first .b
  | .occurred x, .occurred y =>
    if x < y then .first .a else if y < x then .first .b else .uncertain
  | _, _ => .uncertain

theorem neither_iff (x y : Event) :
    compareEvents x y = .neither ↔ x = .absent ∧ y = .absent := by
  cases x <;> cases y <;> simp [compareEvents]
  split <;> simp_all
  split <;> simp

theorem strict_priority (x y : Nat) :
    (compareEvents (.occurred x) (.occurred y) = .first .a ↔ x < y) ∧
    (compareEvents (.occurred x) (.occurred y) = .first .b ↔ y < x) := by
  simp only [compareEvents]
  by_cases h : x < y
  · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · by_cases h' : y < x <;> simp [h, h']

theorem missing_order (x : Event) :
    compareEvents .unknown x = .uncertain ∧ compareEvents x .unknown = .uncertain := by
  cases x <;> exact ⟨rfl, rfl⟩

inductive Claim where
  | confirmTitle
  | deliver
  | registerToBuyer
  | deliverAndRegister
  deriving Repr, DecidableEq

inductive Result where
  | support (buyer : Buyer) (claim : Claim)
  | review
  | outside
  deriving Repr, DecidableEq

/-- 仅在已确认两人都未实施本层事件时，才查下一层。 -/
def Priority.resolve (p : Priority) (claim : Claim) (fallback : Result) : Result :=
  match p with
  | .neither => fallback
  | .first buyer => .support buyer claim
  | .uncertain => .review

inductive Movable where
  | ordinary | special
  deriving Repr, DecidableEq

structure Facts where
  bothValid : Bool
  bothSeekPerformance : Bool
  receipt : Priority
  payment : Priority
  registration : Priority
  /-- 合同均已成立时，以依法成立在先者为准，无法区分则待核。 -/
  earlierContract : Option Buyer
  deriving Repr, DecidableEq

private def byContract (earlier : Option Buyer) (claim : Claim) : Result :=
  match earlier with
  | some buyer => .support buyer claim
  | none => .review

/-- 第7条第一、四项在此同归为受领者请求登记到自己名下。 -/
def assess (kind : Movable) (f : Facts) : Result :=
  if f.bothValid && f.bothSeekPerformance then
    match kind with
    | .ordinary => f.receipt.resolve .confirmTitle
        (f.payment.resolve .deliver (byContract f.earlierContract .deliver))
    | .special => f.receipt.resolve .registerToBuyer
        (f.registration.resolve .deliver (byContract f.earlierContract .deliverAndRegister))
  else .outside

private theorem resolve_outside (p : Priority) (claim : Claim) (fallback : Result)
    (h : fallback ≠ .outside) : p.resolve claim fallback ≠ .outside := by
  cases p <;> simp [Priority.resolve, h]

theorem outside_iff (k : Movable) (f : Facts) :
    assess k f = .outside ↔ f.bothValid = false ∨ f.bothSeekPerformance = false := by
  cases hv : f.bothValid <;> cases hp : f.bothSeekPerformance <;> simp [assess, hv, hp]
  cases k <;> apply resolve_outside <;> apply resolve_outside <;>
    cases f.earlierContract <;> simp [byContract]

/-- 只有普通动产在均未交付、均未付款时，才按合同先后单独支持交付。
特殊动产以合同先后确定顺位时同时涉及登记，另属 deliverAndRegister。 -/
theorem delivery_iff (kind : Movable) (f : Facts) (buyer : Buyer) :
    assess kind f = .support buyer .deliver ↔
      f.bothValid = true ∧ f.bothSeekPerformance = true ∧ f.receipt = .neither ∧
        match kind with
        | .ordinary => f.payment = .first buyer ∨
            (f.payment = .neither ∧ f.earlierContract = some buyer)
        | .special => f.registration = .first buyer := by
  cases hv : f.bothValid <;> cases hp : f.bothSeekPerformance <;> simp [assess, hv, hp]
  cases kind
  · cases f.receipt <;> cases f.payment <;> cases f.earlierContract <;>
      simp [Priority.resolve, byContract]
  · cases f.receipt <;> cases f.registration <;> cases f.earlierContract <;>
      simp [Priority.resolve, byContract]

theorem receipt_controls (buyer : Buyer) (paid registered : Priority) (earlier : Option Buyer) :
    assess .ordinary ⟨true, true, .first buyer, paid, registered, earlier⟩ =
      .support buyer .confirmTitle ∧
    assess .special ⟨true, true, .first buyer, paid, registered, earlier⟩ =
      .support buyer .registerToBuyer := by
  exact ⟨rfl, rfl⟩

theorem delivery_order_unresolved (k : Movable) (p r : Priority) (c : Option Buyer) :
    assess k ⟨true, true, .uncertain, p, r, c⟩ = .review := by
  cases k <;> rfl

/-- 两类动产均未交付，付款在先者与登记在先者可以不同。 -/
theorem competing_priorities (payer registrant : Buyer) (c : Option Buyer) :
    assess .ordinary ⟨true, true, .neither, .first payer, .first registrant, c⟩ =
      .support payer .deliver ∧
    assess .special ⟨true, true, .neither, .first payer, .first registrant, c⟩ =
      .support registrant .deliver := by
  exact ⟨rfl, rfl⟩

theorem second_order_unresolved (p : Priority) (c : Option Buyer) :
    assess .ordinary ⟨true, true, .neither, .uncertain, p, c⟩ = .review ∧
    assess .special ⟨true, true, .neither, p, .uncertain, c⟩ = .review := by
  exact ⟨rfl, rfl⟩

theorem contract_fallback (p : Priority) (buyer : Buyer) :
    assess .ordinary ⟨true, true, .neither, .neither, p, some buyer⟩ = .support buyer .deliver ∧
    assess .special ⟨true, true, .neither, p, .neither, some buyer⟩ =
      .support buyer .deliverAndRegister := by
  exact ⟨rfl, rfl⟩

theorem no_contract_priority (p : Priority) :
    assess .ordinary ⟨true, true, .neither, .neither, p, none⟩ = .review ∧
    assess .special ⟨true, true, .neither, p, .neither, none⟩ = .review := by
  exact ⟨rfl, rfl⟩

theorem tie_stops (n : Nat) (k : Movable) (p r : Priority) (c : Option Buyer) :
    assess k ⟨true, true, compareEvents (.occurred n) (.occurred n), p, r, c⟩ = .review := by
  simp [compareEvents, delivery_order_unresolved]

theorem irrelevant_facts (f : Facts) (p : Priority) :
    assess .ordinary { f with registration := p } = assess .ordinary f ∧
    assess .special { f with payment := p } = assess .special f := by
  exact ⟨rfl, rfl⟩

private def competing : Facts :=
  ⟨true, true, .neither, compareEvents (.occurred 1) (.occurred 2),
    compareEvents .absent (.occurred 1), some .b⟩

theorem different_buyers :
    assess .ordinary competing = .support .a .deliver ∧
    assess .special competing = .support .b .deliver ∧
    assess .special { competing with receipt := .first .a } =
      .support .a .registerToBuyer := by decide

private def describe : Result → String
  | .outside => "超出范围"
  | .review => "待核"
  | .support buyer claim =>
    let who := if buyer == .a then "甲" else "乙"
    let what := match claim with
      | .confirmTitle => "确认所有权已转移"
      | .deliver => "交付"
      | .registerToBuyer => "登记到自己名下"
      | .deliverAndRegister => "交付并登记"
    s!"支持{who}请求{what}"

def demoOutput : IO Unit := do
  let f := competing
  IO.println s!"均未受领，甲先付款。普通动产{describe (assess .ordinary f)}，特殊动产由乙先办登记则{describe (assess .special f)}。"
  IO.println s!"特殊动产交付甲又登记给乙，{describe (assess .special { f with receipt := .first .a })}。"

end CnLaw.Semantics.MultipleSales
