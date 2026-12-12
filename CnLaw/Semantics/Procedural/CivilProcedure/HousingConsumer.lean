import Init.Omega

/-!
法释〔2025〕10号第十一条，依第二十三条自 2025-07-24 施行。
https://www.court.gov.cn/zixun/xiangqing/471731.html
限适用本解释、进入实体审理的案外人商品房消费者执行异议之诉。
事实输入均为已证明的事实。时刻为能区分事件先后的序号，金额为分。
-/
namespace CnLaw.Semantics.HousingConsumer

inductive Claim where
  | constructionPriority
  | mortgage
  | ordinaryMoney

structure Facts where
  /-- 执行标的是登记在被执行房地产开发企业名下的新建商品房。 -/
  developerHome : Bool
  /-- 已与房地产开发企业等签订合法有效的书面买卖合同。 -/
  validWrittenSale : Bool
  signed : Nat
  seizure : Nat
  debateEnd : Nat
  familyUse : Bool

/-- 只收录交人民法院执行的余款，排除直接付给开发商的款项。 -/
structure Receipt where
  time : Nat
  fen : Nat

structure Payment where
  price : Nat
  /-- 查封前已付合计，不与余款重复计算。 -/
  prepaid : Nat
  asAgreed : Bool
  receipts : List Receipt

def total (rs : List Receipt) : Nat := (rs.map Receipt.fen).sum

def timely (f : Facts) (r : Receipt) : Bool :=
  f.seizure < r.time && r.time < f.debateEnd

/-- 不推断超额给付的法律效果。 -/
def coherent (p : Payment) : Bool :=
  0 < p.price && p.prepaid + total p.receipts ≤ p.price

private def paymentMet (f : Facts) (p : Payment) : Bool :=
  p.prepaid == p.price ||
    (p.asAgreed && 0 < p.prepaid && p.prepaid < p.price &&
      total (p.receipts.filter (timely f)) == p.price - p.prepaid)

/-- 三类权利共用第十一条第一款。false 只表示此款支持依据未成立。 -/
def supports (_claim : Claim) (f : Facts) (p : Payment) : Bool :=
  f.developerHome && f.validWrittenSale && f.signed < f.seizure &&
    f.familyUse && coherent p && paymentMet f p

def transfer (requested : Bool) (c : Claim) (f : Facts) (p : Payment) : Bool :=
  requested && supports c f p

/-- 第三款以判决驳回为独立事实。none 表示未触发、有待核账或无款可退。 -/
def promptReturn (dismissed : Bool) (p : Payment) : Option Nat :=
  if dismissed && coherent p && 0 < total p.receipts then some (total p.receipts)
  else none

private theorem filtered_le (f : Facts) (rs : List Receipt) :
    total (rs.filter (timely f)) ≤ total rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons a rs ih =>
    by_cases h : timely f a = true <;> simp [h, total] at * <;> omega

/-- 过滤不损失金额，当且仅当每笔正额均在窗口内。 -/
theorem timely_total_iff (f : Facts) (rs : List Receipt) :
    total (rs.filter (timely f)) = total rs ↔
      ∀ r ∈ rs, 0 < r.fen → f.seizure < r.time ∧ r.time < f.debateEnd := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    by_cases h : timely f r = true
    · have ht := h
      simp [timely] at ht
      simp [h, total, ht]
      exact ih
    · have le := filtered_le f rs
      have ht : ¬ (f.seizure < r.time ∧ r.time < f.debateEnd) := by
        simpa [timely] using h
      simp only [List.mem_cons, forall_eq_or_imp, ← ih]
      simp [h, ht, total] at *
      omega

theorem support_iff (c : Claim) (f : Facts) (p : Payment) :
    supports c f p = true ↔
      f.developerHome ∧ f.validWrittenSale ∧ f.signed < f.seizure ∧ f.familyUse ∧
      0 < p.price ∧ p.prepaid + total p.receipts = p.price ∧
      (p.prepaid = p.price ∨
        (p.asAgreed ∧ 0 < p.prepaid ∧ p.prepaid < p.price ∧
          ∀ r ∈ p.receipts, 0 < r.fen → f.seizure < r.time ∧ r.time < f.debateEnd)) := by
  rw [← timely_total_iff]
  have le := filtered_le f p.receipts
  simp [supports, coherent, paymentMet, and_assoc]
  grind

theorem full_payment (c : Claim) (f : Facts) (price : Nat) (agreed : Bool) :
    supports c f ⟨price, price, agreed, []⟩ = true ↔
    f.developerHome ∧ f.validWrittenSale ∧ f.signed < f.seizure ∧ f.familyUse ∧
    0 < price := by simp [support_iff, total]

theorem single_top_up (c : Claim) (f : Facts) (price paid amount t : Nat)
    (part : 0 < paid ∧ paid < price) :
    supports c f ⟨price, paid, true, [⟨t, amount⟩]⟩ = true ↔
    f.developerHome ∧ f.validWrittenSale ∧ f.signed < f.seizure ∧ f.familyUse ∧
    amount = price - paid ∧ f.seizure < t ∧ t < f.debateEnd := by
  simp [support_iff, total]
  grind

theorem invalid_account (c : Claim) (f : Facts) (p : Payment) (dismissed : Bool)
    (h : p.price = 0 ∨ p.price < p.prepaid + total p.receipts) :
    supports c f p = false ∧ promptReturn dismissed p = none := by
  have bad : coherent p = false := by simp [coherent]; omega
  simp [supports, promptReturn, bad]

theorem shortfall (c : Claim) (f : Facts) (p : Payment)
    (h : p.prepaid + total p.receipts < p.price) : supports c f p = false := by
  rw [← Bool.not_eq_true, support_iff]
  omega

theorem transfer_iff (requested : Bool) (c : Claim) (f : Facts) (p : Payment) :
    transfer requested c f p = true ↔ requested ∧ supports c f p := by
  simp [transfer]

theorem return_iff (dismissed : Bool) (p : Payment) (amount : Nat) :
    promptReturn dismissed p = some amount ↔
    dismissed ∧ 0 < amount ∧ amount = total p.receipts ∧
      p.prepaid + amount ≤ p.price := by
  simp [promptReturn, coherent]
  grind

private def home : Facts := ⟨true, true, 1, 2, 4, true⟩
private def examplePayment (fen : Nat) : Payment :=
  ⟨100000000, 40000000, true, [⟨3, fen⟩]⟩

theorem million_example (c : Claim) :
    supports c home (examplePayment 60000000) = true ∧
    supports c home (examplePayment 59999900) = false ∧
    promptReturn false (examplePayment 59999900) = none ∧
    promptReturn true (examplePayment 59999900) = some 59999900 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def demoOutput : IO Unit := do
  let check := supports .mortgage home
  IO.println s!"商品房执行异议：补足60万元 {check (examplePayment 60000000)}，少1元 {check (examplePayment 59999900)}"

end CnLaw.Semantics.HousingConsumer
