import Init.Omega

/-!
《最高人民法院关于人民法院网络司法拍卖若干问题的规定》第二十四条
（法释〔2016〕18号，2017-01-01 施行）
https://www.court.gov.cn/zixun/xiangqing/24391.html

仅处理法院网络司法拍卖。成交后买受人悔拍由外部认定。金额均为分，
两类债务已核定、扣除重叠。按条文列举次序分列两类债务，不处理类内顺序。
-/

namespace CnLaw.Semantics.AuctionDefault

/-- 四项已核定需求。差价只计原价高于重拍价的部分。 -/
structure Uses where
  loss : Nat
  gap : Nat
  caseDebt : Nat
  relatedDebt : Nat
  deriving Repr

structure Allocation extends Uses where
  unapplied : Nat
  deriving Repr

/-- 第一款的记账层。余额只表示四项尚未使用的部分。 -/
def allocate (deposit : Nat) (u : Uses) : Allocation :=
  let afterLoss := deposit - u.loss
  let afterGap := afterLoss - u.gap
  let afterCase := afterGap - u.caseDebt
  { loss := min deposit u.loss
    gap := min afterLoss u.gap
    caseDebt := min afterGap u.caseDebt
    relatedDebt := min afterCase u.relatedDebt
    unapplied := afterCase - u.relatedDebt }

theorem conservation (d : Nat) (u : Uses) :
    let a := allocate d u
    a.loss + a.gap + a.caseDebt + a.relatedDebt + a.unapplied = d := by
  simp only [allocate]
  omega

theorem bounds (d : Nat) (u : Uses) :
    let a := allocate d u
    a.loss ≤ u.loss ∧ a.gap ≤ u.gap ∧ a.caseDebt ≤ u.caseDebt ∧
      a.relatedDebt ≤ u.relatedDebt := by
  simp only [allocate]
  omega

theorem priority (d : Nat) (u : Uses) :
    let a := allocate d u
    (a.loss < u.loss → a.gap = 0 ∧ a.caseDebt = 0 ∧ a.relatedDebt = 0 ∧ a.unapplied = 0) ∧
    (a.gap < u.gap → a.caseDebt = 0 ∧ a.relatedDebt = 0 ∧ a.unapplied = 0) ∧
    (a.caseDebt < u.caseDebt → a.relatedDebt = 0 ∧ a.unapplied = 0) ∧
    (a.relatedDebt < u.relatedDebt → a.unapplied = 0) := by
  simp only [allocate]
  omega

/-- 每一顺位取得至少一分的充要条件，包括前序需求为零或恰好用尽的边界。 -/
theorem first_fen (d : Nat) (u : Uses) :
    let a := allocate d u
    (0 < a.loss ↔ 0 < u.loss ∧ 0 < d) ∧
    (0 < a.gap ↔ 0 < u.gap ∧ u.loss < d) ∧
    (0 < a.caseDebt ↔ 0 < u.caseDebt ∧ u.loss + u.gap < d) ∧
    (0 < a.relatedDebt ↔ 0 < u.relatedDebt ∧ u.loss + u.gap + u.caseDebt < d) ∧
    (0 < a.unapplied ↔ u.loss + u.gap + u.caseDebt + u.relatedDebt < d) := by
  simp only [allocate]
  omega

/-- 除 outside 外均已确认成交后悔拍。undecided 表示尚未决定是否重拍，
noResale 表示已确定不重拍，pendingResale 表示已启动重拍、结果未定。 -/
inductive Stage where
  | outside
  | undecided
  | noResale
  | pendingResale
  | resold (price : Nat)
  deriving DecidableEq

/-- 第一款不退还的实交金额。none 表示本条不作判断。 -/
def withheld (s : Stage) (deposit : Nat) : Option Nat :=
  if s = .outside then none else some deposit

theorem withheld_spec (s : Stage) (d : Nat) :
    (withheld s d = none ↔ s = .outside) ∧
    (withheld s d = some d ↔ s ≠ .outside) := by
  cases s <;> simp [withheld]

/-- 第二款仅判断本次重拍的禁令，成交后也可回查该场竞买。 -/
def barred (s : Stage) (originalBuyer : Bool) : Bool :=
  match s with
  | .pendingResale | .resold _ => originalBuyer
  | _ => false

theorem barred_iff (s : Stage) (b : Bool) :
    barred s b = true ↔ b = true ∧ (s = .pendingResale ∨ ∃ p, s = .resold p) := by
  cases s <;> simp [barred]

/-- 仅在差价可确定时给出完整分配。未重拍且已确定不重拍时无差价。 -/
def settle (s : Stage) (deposit loss original caseDebt relatedDebt : Nat) : Option Allocation :=
  match s with
  | .outside | .undecided | .pendingResale => none
  | .noResale => some (allocate deposit ⟨loss, 0, caseDebt, relatedDebt⟩)
  | .resold p => some (allocate deposit ⟨loss, original - p, caseDebt, relatedDebt⟩)

theorem settle_none_iff (s : Stage) (d l o c r : Nat) :
    settle s d l o c r = none ↔ s = .outside ∨ s = .undecided ∨ s = .pendingResale := by
  cases s <;> simp [settle]

theorem settle_some_iff (s : Stage) (d l o c r : Nat) (a : Allocation) :
    settle s d l o c r = some a ↔
      (s = .noResale ∧ a = allocate d ⟨l, 0, c, r⟩) ∨
      ∃ p, s = .resold p ∧ a = allocate d ⟨l, o - p, c, r⟩ := by
  cases s <;> simp [settle, eq_comm]

theorem gap_paid_iff (d l o p c r : Nat) :
    ∀ a, settle (.resold p) d l o c r = some a →
      (0 < a.gap ↔ p < o ∧ l < d) := by
  intro a h
  simp only [settle, Option.some.injEq] at h
  subst a
  simp only [allocate]
  omega

-- 仅作算术测试，30 超过原成交价 100 的两成。
example : settle (.resold 80) 30 5 100 10 8 = some ⟨⟨5, 20, 5, 0⟩, 0⟩ := rfl

-- 起拍价与原成交价均为 150 时，30 恰为起拍价的两成。
example : settle (.resold 130) 30 5 150 10 8 = some ⟨⟨5, 20, 5, 0⟩, 0⟩ := rfl

end CnLaw.Semantics.AuctionDefault
