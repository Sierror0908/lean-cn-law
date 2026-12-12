import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-!
《企业破产法》（2007-06-01 施行）第118、119条。每笔均为管理人已提存的货币分配额。
第117条附条件债权在入口排除。类别依分配时事实固定，期限与受领事实由外部核定。
-/
namespace CnLaw.Semantics.Bankruptcy.Deposit

inductive Basis where
  | collectible  -- 已确定可领取而未领
  | pending      -- 分配时诉讼或仲裁未决
  deriving DecidableEq, Repr

structure Review where
  /-- 自最后分配公告、程序终结分别届满的整月数。none 表示相应起点尚未发生。 -/
  notice : Option Nat
  closure : Option Nat
  stillUncollected : Bool  -- 第118条仍不领取
  stillUnable : Bool       -- 第119条仍不能受领

inductive Duty where
  | hold
  | outsideScope  -- 受领条件变化，另核后续处理
  | deemedWaiver  -- 视为放弃受领分配的权利，管理人或者人民法院分给其他债权人
  | courtOnly     -- 人民法院分给其他债权人
  deriving DecidableEq, Repr

def persists (b : Basis) (r : Review) : Bool :=
  match b with
  | .collectible => r.stillUncollected
  | .pending => r.stillUnable

def duty (b : Basis) (r : Review) : Duty :=
  if !(persists b r) then .outsideScope
  else match b with
    | .collectible => if 2 ≤ r.notice.getD 0 then .deemedWaiver else .hold
    | .pending => if 24 ≤ r.closure.getD 0 then .courtOnly else .hold

theorem collectible_iff (r : Review) :
    duty .collectible r = .deemedWaiver ↔
      r.stillUncollected = true ∧ ∃ m, r.notice = some m ∧ 2 ≤ m := by
  rcases r with ⟨_ | m, c, _ | _, u⟩ <;> simp [duty, persists]

theorem pending_iff (r : Review) :
    duty .pending r = .courtOnly ↔
      r.stillUnable = true ∧ ∃ m, r.closure = some m ∧ 24 ≤ m := by
  rcases r with ⟨n, _ | m, i, _ | _⟩ <;> simp [duty, persists]

theorem hold_iff (b : Basis) (r : Review) :
    duty b r = .hold ↔ persists b r = true ∧
      (match b with
       | .collectible => r.notice.getD 0 < 2
       | .pending => r.closure.getD 0 < 24) := by
  cases h : persists b r <;> cases b <;> simp [duty, h]

theorem changed_status (b : Basis) (r : Review) (h : persists b r = false) :
    duty b r = .outsideScope := by simp [duty, h]

theorem closure_irrelevant (r : Review) (c : Option Nat) :
    duty .collectible { r with closure := c } = duty .collectible r := rfl

theorem notice_irrelevant (r : Review) (n : Option Nat) :
    duty .pending { r with notice := n } = duty .pending r := rfl

inductive Actor where
  | administrator
  | court
  deriving DecidableEq, Repr

/-- 只记向其他债权人的再分配。返回本次转出金额（分），零表示本次没有转出。 -/
def transfer (balance : Nat) (d : Duty) (a : Actor) : Nat :=
  match d, a with
  | .deemedWaiver, _ | .courtOnly, .court => balance
  | _, _ => 0

theorem transfer_iff (balance : Nat) (d : Duty) (a : Actor) :
    0 < transfer balance d a ↔ 0 < balance ∧
      (d = .deemedWaiver ∨ (d = .courtOnly ∧ a = .court)) := by
  cases d <;> cases a <;> simp [transfer]

/-- 同笔提存逐次扣减，返回正额转出清单与余额。 -/
def process (b : Basis) (balance : Nat) : List (Review × Actor) → List Nat × Nat
  | [] => ([], balance)
  | (r, a) :: rest =>
    let paid := transfer balance (duty b r) a
    let next := process b (balance - paid) rest
    if paid = 0 then next else (paid :: next.1, next.2)

theorem exhausted (b : Basis) (xs : List (Review × Actor)) :
    process b 0 xs = ([], 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r, a⟩
    rw [process]
    cases duty b r <;> cases a <;> simp [transfer, ih]

theorem release_then_stop (b : Basis) (balance : Nat) (r : Review) (a : Actor)
    (xs : List (Review × Actor)) (h : 0 < transfer balance (duty b r) a) :
    process b balance ((r, a) :: xs) = ([balance], 0) := by
  rw [process]
  cases hd : duty b r <;> cases a <;>
    simp [hd, transfer] at h <;> simp [transfer, Nat.ne_of_gt h, exhausted]

theorem single_transfer (b : Basis) (balance : Nat) (xs : List (Review × Actor)) :
    process b balance xs = ([], balance) ∨
      (0 < balance ∧ process b balance xs = ([balance], 0)) := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rcases x with ⟨r, a⟩
    by_cases h : balance = 0
    · subst balance
      exact .inl (exhausted _ _)
    rw [process]
    cases duty b r <;> cases a <;>
      simp [transfer, exhausted, h, Nat.pos_of_ne_zero h] <;> simpa [Nat.pos_of_ne_zero h] using ih

theorem conservation (b : Basis) (balance : Nat) (xs : List (Review × Actor)) :
    sumFen (process b balance xs).1 + (process b balance xs).2 = balance := by
  rcases single_transfer b balance xs with h | ⟨_, h⟩ <;> simp [h, sumFen]

theorem able_but_uncollected (n c : Option Nat) (a : Actor) (balance : Nat) :
    transfer balance (duty .pending ⟨n, c, true, false⟩) a = 0 := by
  cases a <;> rfl

theorem two_deposits :
    let available : Review := ⟨some 3, some 1, true, false⟩
    let disputed : Review := ⟨some 3, some 1, true, true⟩
    duty .collectible available = .deemedWaiver ∧
    duty .pending disputed = .hold ∧
    process .collectible 1000000 [(available, .administrator)] = ([1000000], 0) ∧
    process .pending 1000000 [(disputed, .court)] = ([], 1000000) := by decide

end CnLaw.Semantics.Bankruptcy.Deposit
