/-!
《住房公积金管理条例》第16至18条，2026年9月20日起施行的第三次修订文本。
https://xzfg.moj.gov.cn/front/law/detail?LawID=1822
个人常规缴存。身份、工资口径、当地核定比例及国家上限由外部查明。
排除第20条获批降比或缓缴；只核算一般月份或第17条的首笔，不推算之后的调基。
-/
namespace CnLaw.HousingFund

/-- 连续自然月序号，跨年不重置。调入后的首次发薪事件以相距月数定位。 -/
inductive Case where
  | regular (month : Nat)
  | firstJob (joined : Nat)
  | transfer (joined monthsUntilPay : Nat)
  deriving Repr

/-- 区分一般计缴月、从第二个月开始和从调入单位发薪之日开始。 -/
inductive Trigger where
  | regularMonth
  | secondMonth
  | firstPayday
  deriving Repr, DecidableEq

structure Assessment where
  trigger : Trigger
  month : Nat
  baseFen : Nat
  deriving Repr, DecidableEq

/-- 工资按月索引，上一年度月均工资已另行核定。 -/
def assess (c : Case) (previousAverage : Nat) (wage : Nat → Nat) : Assessment :=
  match c with
  | .regular m => ⟨.regularMonth, m, previousAverage⟩
  | .firstJob m => ⟨.secondMonth, m + 1, wage (m + 1)⟩
  | .transfer m lag => ⟨.firstPayday, m + lag, wage (m + lag)⟩

/-- 个人比例和国家上限以基点输入。返回万分之一分的整数倍，未取整。
零基数不在本模型的正工资范围内。 -/
def amount (a : Assessment) (rate cap : Nat) : Option Nat :=
  if 0 < a.baseFen ∧ 500 ≤ rate ∧ rate ≤ cap ∧ cap ≤ 10000 then
    some (a.baseFen * rate)
  else none

theorem regular_base (m avg : Nat) (w : Nat → Nat) :
    assess (.regular m) avg w = ⟨.regularMonth, m, avg⟩ := rfl

theorem first_job (m avg : Nat) (w : Nat → Nat) :
    assess (.firstJob m) avg w = ⟨.secondMonth, m + 1, w (m + 1)⟩ := rfl

theorem transfer_payday (m lag avg : Nat) (w : Nat → Nat) :
    assess (.transfer m lag) avg w = ⟨.firstPayday, m + lag, w (m + lag)⟩ := rfl

theorem transfer_earlier_iff (m lag avg : Nat) (w : Nat → Nat) :
    (assess (.transfer m lag) avg w).month < (assess (.firstJob m) avg w).month ↔
      lag = 0 := by
  simp [assess]

theorem same_month_and_base_iff (m lag avg : Nat) (w : Nat → Nat) :
    ((assess (.transfer m lag) avg w).month = (assess (.firstJob m) avg w).month ∧
     (assess (.transfer m lag) avg w).baseFen = (assess (.firstJob m) avg w).baseFen) ↔
      lag = 1 := by
  simp [assess]
  intro h; rw [h]

theorem amount_none_iff (a : Assessment) (r cap : Nat) :
    amount a r cap = none ↔ a.baseFen = 0 ∨ r < 500 ∨ cap < r ∨ 10000 < cap := by
  unfold amount
  split <;> simp <;> omega

theorem amount_some_iff (a : Assessment) (r cap n : Nat) :
    amount a r cap = some n ↔
      0 < a.baseFen ∧ 500 ≤ r ∧ r ≤ cap ∧ cap ≤ 10000 ∧ a.baseFen * r = n := by
  unfold amount
  split <;> simp_all <;> grind

theorem endpoints (a : Assessment) (cap : Nat) (hb : 0 < a.baseFen)
    (lo : 500 ≤ cap) (hi : cap ≤ 10000) :
    amount a 500 cap = some (a.baseFen * 500) ∧
    amount a cap cap = some (a.baseFen * cap) := by
  simp [amount, hb, lo, hi]

theorem zero_base (t : Trigger) (m r cap : Nat) :
    amount ⟨t, m, 0⟩ r cap = none := by simp [amount]

theorem one_fen (t : Trigger) (m r cap : Nat)
    (lo : 500 ≤ r) (le : r ≤ cap) (hi : cap ≤ 10000) :
    amount ⟨t, m, 1⟩ r cap = some r := by simp [amount, lo, le, hi]

/-- 同一工资表。示例用3、4代表施行后某年的三、四月，1200为假设上限。 -/
theorem march_example (avg : Nat) :
    let w := fun m : Nat => if m = 3 then 800000 else if m = 4 then 900000 else 0
    let a := assess (.firstJob 3) avg w
    let b := assess (.transfer 3 0) avg w
    a.month = 4 ∧ amount a 800 1200 = some (72000 * 10000) ∧
    b.month = 3 ∧ amount b 800 1200 = some (64000 * 10000) := by
  simp [assess, amount]

end CnLaw.HousingFund
