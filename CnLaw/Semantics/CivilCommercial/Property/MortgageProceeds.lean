import CnLaw.Generated.CivilCommercial.CivilCodeProperty
import CnLaw.Generated.CivilCommercial.CivilCodeSecurityInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
# 抵押物毁损等情形下的代位款和通知先后

《民法典》第390条与担保制度解释（法释〔2020〕28号）第42条，均自2021年1月1日起施行。
一笔依法设立的抵押权，一笔与毁损、灭失或征收等直接对应的保险金、赔偿金或补偿金。
原顺位及适用前提由外部核定。只核验顺位延续、未届期提存选项和第42条第二款的抗辩边界，
不计算实际获偿额。事件序号须保留实际先后，同号视为先后未明。
-/

namespace CnLaw.Semantics.MortgageProceeds

open Generated

theorem sources :
    [(CivilCodeProperty.sec_390, [1]), (CivilCodeSecurityInterp.sec_42, [1]),
     (CivilCodeSecurityInterp.sec_42, [2])].all
      (fun (s, path) => (TextPosition.ofPath? corpusDigest? s path).isSome) = true := by decide

structure Basis where
  established : Nat
  loss : Nat
  rank : Nat
  duringSecurity : Bool
  proceedsConfirmed : Bool
  deriving Repr

/-- 原顺位从一开始。非担保期间、代位款性质未核定或时序不符，均不进入本模型。 -/
def eligible (b : Basis) : Bool :=
  decide (b.established < b.loss ∧ 0 < b.rank) && b.duringSecurity && b.proceedsConfirmed

/-- 第390条后句只开出未届期的提存选项，不判定其他提存依据或具体资金是否仍可交付。 -/
def earlyDeposit (b : Basis) (notYetDue : Bool) : Option Bool :=
  if eligible b then some notYetDue else none

inductive Payment where
  | notPaidToMortgagor
  | paidToMortgagor (time : Nat)
  | unknown
  deriving Repr, DecidableEq

/-- 接到抵押权人要求向其给付这笔款项的通知。发出时间不作接到时间。 -/
inductive Notice where
  | notReceived
  | received (time : Nat)
  | unknown
  deriving Repr, DecidableEq

inductive DirectClaim where
  | priorPaymentBar
  | noticeException
  | noPriorPayment
  | unresolved
  deriving Repr, DecidableEq

/-- 第42条第二款。不适用已付抗辩时，不推断直接给付请求必获支持。
仅处理损失发生后的具体通知及一次完整给付。 -/
private def direct (loss : Nat) (p : Payment) (n : Notice) : DirectClaim :=
  match p with
  | .unknown => .unresolved
  | .notPaidToMortgagor => .noPriorPayment
  | .paidToMortgagor paid =>
    if paid ≤ loss then .unresolved
    else match n with
      | .notReceived => .priorPaymentBar
      | .unknown => .unresolved
      | .received received =>
        if received ≤ loss ∨ received = paid then .unresolved
        else if received < paid then .noticeException
        else .priorPaymentBar

structure Assessment where
  rank : Nat
  directClaim : DirectClaim
  deriving Repr, DecidableEq

/-- 同时给出优先受偿的原顺位和针对给付义务人的独立判断。 -/
def assess (b : Basis) (p : Payment) (n : Notice) : Option Assessment :=
  if eligible b then some ⟨b.rank, direct b.loss p n⟩ else none

theorem excluded_iff (b : Basis) (p : Payment) (n : Notice) :
    assess b p n = none ↔ b.loss ≤ b.established ∨ b.rank = 0 ∨
      b.duringSecurity = false ∨ b.proceedsConfirmed = false := by
  simp [assess, eligible]
  grind

theorem rank_preserved (b : Basis) (p : Payment) (n : Notice) (r : Nat) :
    (assess b p n).map Assessment.rank = some r ↔ eligible b = true ∧ r = b.rank := by
  cases h : eligible b <;> simp [assess, h, eq_comm]

theorem deposit_iff (b : Basis) (early : Bool) :
    (earlyDeposit b early = none ↔ eligible b = false) ∧
    (earlyDeposit b early = some true ↔ eligible b = true ∧ early = true) ∧
    (earlyDeposit b early = some false ↔ eligible b = true ∧ early = false) := by
  cases h : eligible b <;> simp [earlyDeposit, h]

theorem exception_iff (b : Basis) (p : Payment) (n : Notice) :
    (assess b p n).map Assessment.directClaim = some .noticeException ↔
      eligible b = true ∧ ∃ paid received,
        p = .paidToMortgagor paid ∧ n = .received received ∧ b.loss < received ∧ received < paid := by
  cases p <;> cases n <;> cases h : eligible b <;> simp [assess, h, direct] <;> grind

theorem prior_payment_bar_iff (b : Basis) (p : Payment) (n : Notice) :
    (assess b p n).map Assessment.directClaim = some .priorPaymentBar ↔
      eligible b = true ∧ ∃ paid, p = .paidToMortgagor paid ∧ b.loss < paid ∧
        (n = .notReceived ∨ ∃ received, n = .received received ∧ paid < received) := by
  cases p <;> cases n <;> cases h : eligible b <;> simp [assess, h, direct] <;> grind

theorem no_payment_iff (b : Basis) (p : Payment) (n : Notice) :
    (assess b p n).map Assessment.directClaim = some .noPriorPayment ↔
      eligible b = true ∧ p = .notPaidToMortgagor := by
  cases p <;> cases n <;> cases h : eligible b <;> simp [assess, h, direct] <;> grind

theorem paid_too_early (b : Basis) (h : eligible b = true) (paid : Nat)
    (n : Notice) (early : paid ≤ b.loss) :
    assess b (.paidToMortgagor paid) n = some ⟨b.rank, .unresolved⟩ := by
  simp [assess, h, direct, early]

theorem timing_unresolved (b : Basis) (h : eligible b = true) (paid received : Nat)
    (unclear : paid ≤ b.loss ∨ received ≤ b.loss ∨ paid = received) :
    assess b (.paidToMortgagor paid) (.received received) = some ⟨b.rank, .unresolved⟩ := by
  simp [assess, h, direct]
  grind

theorem missing_evidence (b : Basis) (h : eligible b = true) (paid : Nat) (n : Notice) :
    assess b .unknown n = some ⟨b.rank, .unresolved⟩ ∧
    assess b (.paidToMortgagor paid) .unknown = some ⟨b.rank, .unresolved⟩ := by
  simp [assess, h, direct]

/-- 固定原顺位，通知提前一个序位、同序、推迟一个序位时，结论依次为除外、待核、不支持。 -/
theorem receipt_boundary (b : Basis) (h : eligible b = true) (t : Nat) (afterLoss : b.loss < t) :
    let p := Payment.paidToMortgagor (t + 1)
    assess b p (.received t) = some ⟨b.rank, .noticeException⟩ ∧
    assess b p (.received (t + 1)) = some ⟨b.rank, .unresolved⟩ ∧
    assess b p (.received (t + 2)) = some ⟨b.rank, .priorPaymentBar⟩ := by
  simp [assess, h, direct]
  grind

private def policy : Basis := ⟨1, 4, 2, true, true⟩

theorem insurance_example :
    assess policy (.paidToMortgagor 8) (.received 7) = some ⟨2, .noticeException⟩ ∧
    assess policy (.paidToMortgagor 8) (.received 9) = some ⟨2, .priorPaymentBar⟩ ∧
    earlyDeposit policy true = some true ∧ earlyDeposit policy false = some false := by decide

def demoOutput : IO Unit := do
  let claim := fun t => match assess policy (.paidToMortgagor 8) (.received t) with
    | some ⟨rank, result⟩ =>
      let label := match result with
        | .noticeException => "落入除外"
        | .priorPaymentBar => "不支持重复给付"
        | .unresolved => "待核"
        | .noPriorPayment => "尚未向抵押人给付"
      s!"第{rank}顺位，{label}"
    | none => "超出范围"
  IO.println s!"抵押物灭失，保险人于时点8向抵押人给付。通知在时点7、8、9到达，依次为（{claim 7}）、（{claim 8}）、（{claim 9}）。"
  IO.println s!"    - 民法典第390条未届期提存选项（未届期、已届期） {repr (earlyDeposit policy true)} / {repr (earlyDeposit policy false)}"

end CnLaw.Semantics.MortgageProceeds
