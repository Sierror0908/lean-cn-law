import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-!
《企业破产法》（2007年6月1日起施行）第2条第1款、第32条，
破产法规定（二）（2020年修正，2021年1月1日起施行）第9条第1款、第10条、
第14至16条。限管理人依第32条就一笔已核实的个别清偿请求撤销并返还财产。
只核对所列要件，不计算返还金额，也不判断第31条等其他撤销依据。
-/

namespace CnLaw.Semantics.Bankruptcy.PaymentAvoidance

/-- 已按适用参照日和实际日历核定六个月跨度，不以固定天数折算。 -/
structure Dates where
  entry : BankruptcyEntry
  accepted : Nat
  payment : Nat
  sixMonthDays : Nat

/-- 清偿时债务人自有财产担保物权所涉担保财产的价值。 -/
inductive Security where
  | noOwnCollateral
  | own (valueFen : Nat)
  deriving DecidableEq, Repr

inductive Forum where
  | litigation | arbitration | enforcement
  deriving DecidableEq, Repr

inductive Route where
  | direct
  /-- 真表示债务人与债权人恶意串通且损害其他债权人利益，须外部认定。 -/
  | proceeding (forum : Forum) (harmfulCollusion : Bool)
  deriving DecidableEq, Repr

inductive Purpose where
  /-- 已认定为维系基本生产需要而支付的水费、电费等。 -/
  | essentialUtilities
  | laborRemuneration
  | personalInjuryCompensation
  | otherEstateBenefit
  | ordinary
  deriving DecidableEq, Repr

/-- 各项均在清偿时判断。事实未查明时，向 assess 传入 none。 -/
structure Facts where
  unableToPayDue : Bool
  assetsInsufficient : Bool
  manifestInability : Bool
  security : Security
  route : Route
  purpose : Purpose
  deriving DecidableEq, Repr

def insolvent (f : Facts) : Bool :=
  f.unableToPayDue && (f.assetsInsufficient || f.manifestInability)

def protectedBySecurity (claimFen : Nat) : Security → Bool
  | .noOwnCollateral => false
  | .own valueFen => decide (claimFen ≤ valueFen)

def protectedByProcedure : Route → Bool
  | .direct => false
  | .proceeding _ harmfulCollusion => !harmfulCollusion

/-- 三类不支持事由独立检查。第14条比较债权额，不比较本次实际清偿额。 -/
def protectedPayment (claimFen : Nat) (f : Facts) : Bool :=
  protectedBySecurity claimFen f.security || protectedByProcedure f.route ||
    f.purpose != .ordinary

inductive Result where
  | invalid
  | review
  | prerequisitesAbsent
  | protectedPayment
  | support
  deriving Repr, DecidableEq

/-- 一笔清偿的债权额与清偿额均以分计。参照日当天或以后不在回溯函数范围内。 -/
def assess (d : Dates) (claimFen paidFen : Nat) (facts : Option Facts) : Result :=
  if d.sixMonthDays = 0 ∨ paidFen = 0 ∨ claimFen < paidFen then .invalid
  else
    match transferredAvoidanceWindow d.entry d.accepted d.payment d.sixMonthDays, facts with
    | some inside, some f =>
      if !(inside && insolvent f) then .prerequisitesAbsent
      else if protectedPayment claimFen f then .protectedPayment else .support
    | _, _ => .review

theorem invalid_iff (d : Dates) (c p : Nat) (facts : Option Facts) :
    assess d c p facts = .invalid ↔ d.sixMonthDays = 0 ∨ p = 0 ∨ c < p := by
  unfold assess
  split
  · simp_all
  · split <;> simp_all
    split
    · simp; omega
    split <;> simp <;> omega

theorem missing_facts (d : Dates) (c p : Nat) (hw : 0 < d.sixMonthDays)
    (hp : 0 < p) (hc : p ≤ c) : assess d c p none = .review := by
  simp [assess, Nat.ne_of_gt hw, Nat.ne_of_gt hp, Nat.not_lt_of_ge hc]

theorem missing_window (d : Dates) (c p : Nat) (facts : Option Facts)
    (hw : 0 < d.sixMonthDays) (hp : 0 < p) (hc : p ≤ c)
    (h : transferredAvoidanceWindow d.entry d.accepted d.payment d.sixMonthDays = none) :
    assess d c p facts = .review := by
  simp [assess, Nat.ne_of_gt hw, Nat.ne_of_gt hp, Nat.not_lt_of_ge hc, h]

theorem insolvent_iff (f : Facts) :
    insolvent f = true ↔ f.unableToPayDue = true ∧
      (f.assetsInsufficient = true ∨ f.manifestInability = true) := by
  simp [insolvent]

theorem support_iff (d : Dates) (c p : Nat) (f : Facts) :
    assess d c p (some f) = .support ↔
      0 < d.sixMonthDays ∧ 0 < p ∧ p ≤ c ∧
      transferredAvoidanceWindow d.entry d.accepted d.payment d.sixMonthDays = some true ∧
      insolvent f = true ∧ protectedPayment c f = false := by
  unfold assess
  split
  · simp; omega
  · have hw : 0 < d.sixMonthDays := by omega
    have hp : 0 < p := by omega
    have hc : p ≤ c := by omega
    cases h : transferredAvoidanceWindow d.entry d.accepted d.payment d.sixMonthDays with
    | none => simp [hw, hp, hc]
    | some b =>
      cases b <;> cases hi : insolvent f <;> cases he : protectedPayment c f <;>
        simp [hw, hp, hc, hi, he]

theorem window_iff (d : Dates) (c p anchor : Nat) (f : Facts)
    (ha : avoidanceAnchor d.entry d.accepted = some anchor)
    (hw : 0 < d.sixMonthDays) (hp : 0 < p) (hc : p ≤ c)
    (hi : insolvent f = true) (he : protectedPayment c f = false) :
    assess d c p (some f) = .support ↔
      d.payment < anchor ∧ anchor - d.payment ≤ d.sixMonthDays := by
  simp [support_iff, hw, hp, hc, hi, he, art10_window_iff _ _ _ _ _ ha]

theorem security_threshold (c v : Nat) (f : Facts) :
    protectedPayment c { f with security := .own v } = false ↔
      v < c ∧ protectedByProcedure f.route = false ∧ f.purpose = .ordinary := by
  simp [protectedPayment, protectedBySecurity, and_assoc]

/-- 恰好足额与短缺一分。另有程序保护或第16条事由时，短缺仍不足以撤销。 -/
theorem one_fen (d : Dates) (c p : Nat) (f : Facts)
    (hw : 0 < d.sixMonthDays) (hp : 0 < p) (hc : p ≤ c + 1)
    (ht : transferredAvoidanceWindow d.entry d.accepted d.payment d.sixMonthDays = some true)
    (hi : insolvent f = true) :
    assess d (c + 1) p (some { f with security := .own (c + 1) }) = .protectedPayment ∧
    (assess d (c + 1) p (some { f with security := .own c }) = .support ↔
      protectedByProcedure f.route = false ∧ f.purpose = .ordinary) := by
  constructor
  · have hi' : insolvent { f with security := .own (c + 1) } = true := hi
    simp [assess, Nat.ne_of_gt hw, Nat.ne_of_gt hp, Nat.not_lt_of_ge hc, ht, hi',
      protectedPayment, protectedBySecurity]
  · have hi' : insolvent { f with security := .own c } = true := hi
    simp [support_iff, hw, hp, hc, ht, hi', security_threshold]

theorem proceeding_iff (forum : Forum) (harm : Bool) (c : Nat) (f : Facts) :
    protectedPayment c { f with route := .proceeding forum harm } = false ↔
      protectedBySecurity c f.security = false ∧ harm = true ∧ f.purpose = .ordinary := by
  simp [protectedPayment, protectedByProcedure, and_assoc]

theorem protected_purpose (d : Dates) (c p : Nat) (f : Facts) (h : f.purpose ≠ .ordinary) :
    assess d c p (some f) ≠ .support := by
  simp [support_iff, protectedPayment, h]

/-- 其他要件不变时，部分清偿与全额清偿适用相同的担保价值门槛。 -/
theorem partial_payment (d : Dates) (c p : Nat) (f : Facts)
    (hp : 0 < p) (hc : p ≤ c) :
    assess d c p (some f) = assess d c c (some f) := by
  have h : 0 < c := by omega
  simp [assess, Nat.ne_of_gt hp, Nat.ne_of_gt h, Nat.not_lt_of_ge hc]

/-- 示例已核定六个月在此参照日对应183天，清偿发生在受理前一天。 -/
private def sample (value : Nat) (route : Route) (purpose : Purpose) : Result :=
  assess ⟨.direct, 500, 499, 183⟩ 100 50
    (some ⟨true, true, false, .own value, route, purpose⟩)

theorem overlapping_exceptions :
    sample 100 .direct .ordinary = .protectedPayment ∧
    sample 99 .direct .ordinary = .support ∧
    sample 99 (.proceeding .arbitration false) .ordinary = .protectedPayment ∧
    sample 99 (.proceeding .arbitration true) .ordinary = .support ∧
    sample 99 .direct .laborRemuneration = .protectedPayment := by decide

private def describe : Result → String
  | .invalid => "输入无效"
  | .review => "待核"
  | .prerequisitesAbsent => "未满足前提"
  | .protectedPayment => "不支持撤销"
  | .support => "支持撤销"

def demoOutput : IO Unit := do
  IO.println s!"个别清偿，债权100分、清偿50分。自有担保物值100分时{describe (sample 100 .direct .ordinary)}，值99分时{describe (sample 99 .direct .ordinary)}。"
  IO.println s!"同为99分，经仲裁且无恶意串通损害则{describe (sample 99 (.proceeding .arbitration false) .ordinary)}，直接支付劳动报酬则{describe (sample 99 .direct .laborRemuneration)}。"

end CnLaw.Semantics.Bankruptcy.PaymentAvoidance
