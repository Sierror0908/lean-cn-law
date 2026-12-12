import CnLaw.Generated.Social.SocialInsuranceLaw

/-!
《社会保险法》（2018 年修正）第 86 条。限于用人单位未按时足额缴费、
欠缴本金恒定的一段期间。输入为已核实的欠缴本金（分）与自欠缴之日起
计收的天数。缺失或零值均不足以建立正额欠缴期间，返回待核。
-/
namespace CnLaw.Semantics.SocialInsuranceArrears

theorem source_valid :
    Loc.valid ⟨Generated.SocialInsuranceLaw.sec_86, "", none⟩ = true := by decide

/-- 以万分之一分为单位，保留不足一分的部分，不指定结算舍入方式。 -/
def lateFee (principal days : Option Nat) : Option Nat := do
  let p ← principal
  let d ← days
  guard (p > 0 && d > 0)
  return p * d * 5

/-- 仅记录社会保险费征收机构责令限期缴纳或者补足的履行状态。
期限已届满但是否仍不缴纳不明时，整个状态传 none。 -/
inductive OrderStatus where
  | noOrder
  | beforeDeadline
  | compliedInTime
  | overdueUnpaid
  deriving DecidableEq, Repr

inductive Fine where
  | notTriggered
  | range (minFen maxFen : Nat)
  deriving DecidableEq, Repr

/-- 有关行政部门的法定罚款区间。本金不含滞纳金，计费天数不能替代责令履行状态。 -/
def fine (principal : Option Nat) (status : Option OrderStatus) : Option Fine :=
  match principal, status with
  | none, _ | some 0, _ | _, none => none
  | some p, some .overdueUnpaid => some (.range p (3 * p))
  | some _, some _ => some .notTriggered

theorem lateFee_pending_iff (p d : Option Nat) :
    lateFee p d = none ↔ p = none ∨ p = some 0 ∨ d = none ∨ d = some 0 := by
  cases p <;> cases d <;> simp [lateFee, guard, Nat.pos_iff_ne_zero] <;> grind

theorem lateFee_exact (p d : Nat) (hp : 0 < p) (hd : 0 < d) :
    lateFee (some p) (some d) = some (p * d * 5) := by
  simp [lateFee, guard, hp, hd]

theorem fine_pending_iff (p : Option Nat) (s : Option OrderStatus) :
    fine p s = none ↔ p = none ∨ p = some 0 ∨ s = none := by
  unfold fine
  split <;> grind

theorem fine_range_iff (p : Option Nat) (s : Option OrderStatus) (lo hi : Nat) :
    fine p s = some (.range lo hi) ↔
      p = some lo ∧ 0 < lo ∧ hi = 3 * lo ∧ s = some .overdueUnpaid := by
  unfold fine
  split <;> grind

theorem fine_notTriggered_iff (p : Nat) (s : Option OrderStatus) :
    fine (some p) s = some .notTriggered ↔
      0 < p ∧ (s = some .noOrder ∨ s = some .beforeDeadline ∨ s = some .compliedInTime) := by
  unfold fine
  split <;> grind [cases OrderStatus]

theorem one_fen (d : Nat) (hd : 0 < d) :
    lateFee (some 1) (some d) = some (d * 5) ∧
    fine (some 1) (some .overdueUnpaid) = some (.range 1 3) := by
  exact ⟨by simpa using lateFee_exact 1 d (by decide) hd, rfl⟩

theorem ten_days_example :
    lateFee (some 1000000) (some 10) = some (5000 * 10000) ∧
    fine (some 1000000) (some .beforeDeadline) = some .notTriggered ∧
    fine (some 1000000) (some .overdueUnpaid) = some (.range 1000000 3000000) := by
  decide

end CnLaw.Semantics.SocialInsuranceArrears

/-!
《中华人民共和国社会保险法》（2018 年修正）第 63 条第 2 款后句、第 3 款。
限定在第 1 款责令期限已过的用人单位。按同一时点、同一笔费款核算，
应缴总额已扣除依法减免和尚未到期的缓缴款，已缴含已实际划拨入账部分。
两项独立核验仅说明条文所列条件，不判断具体程序是否完备。
-/
namespace CnLaw.Semantics.SocialInsuranceArrears

def sources : List Loc :=
  [⟨Generated.SocialInsuranceLaw.sec_63, "2", some 1⟩,
   ⟨Generated.SocialInsuranceLaw.sec_63, "3", some 2⟩]

theorem sources_valid : sources.all Loc.valid = true := by decide

/-- 经核实的应缴总额与已缴额，单位为分。 -/
structure Payment where
  due : Nat
  paid : Nat

/-- 要求担保、签订延期缴费协议的余额条件。余额未知且仍欠费时无法判断。 -/
def securityTest (p : Payment) (balance : Option Nat) : Option Bool :=
  if p.due ≤ p.paid then some false
  else balance.map fun b => decide (b < p.due - p.paid)

/-- 申请法院执行的第 3 款条件。担保是否已有效提供须外部核实。 -/
def courtTest (p : Payment) (secured : Option Bool) : Option Bool :=
  if p.due ≤ p.paid then some false else secured.map Bool.not

theorem security_iff (p : Payment) (b : Nat) :
    securityTest p (some b) = some true ↔ p.paid + b < p.due := by
  simp [securityTest]
  split <;> simp <;> omega

theorem court_iff (p : Payment) (s : Option Bool) :
    courtTest p s = some true ↔ p.paid < p.due ∧ s = some false := by
  cases s with
  | none => simp [courtTest]
  | some v => cases v <;> simp [courtTest, Nat.not_le]

theorem unknown_balance_iff (p : Payment) :
    securityTest p none = none ↔ p.paid < p.due := by
  simp [securityTest, Nat.not_le]

theorem unknown_security_iff (p : Payment) (s : Option Bool) :
    courtTest p s = none ↔ p.paid < p.due ∧ s = none := by
  cases s <;> by_cases h : p.due ≤ p.paid <;> simp [courtTest, h] <;> omega

theorem paid_in_full (p : Payment) (h : p.due ≤ p.paid) (b : Option Nat) (s : Option Bool) :
    securityTest p b = some false ∧ courtTest p s = some false := by
  simp [securityTest, courtTest, h]

theorem secured_blocks_court (p : Payment) :
    courtTest p (some true) = some false := by
  simp [courtTest]

/-- 差一分时两条件可同时成立。余额达到或超过欠费额不等于已缴。 -/
theorem balance_boundary (p : Payment) (h : p.paid < p.due) (extra : Nat) :
    securityTest p (some (p.due - p.paid - 1)) = some true ∧
    securityTest p (some (p.due - p.paid + extra)) = some false ∧
    courtTest p (some false) = some true := by
  rw [security_iff, court_iff]
  simp [securityTest, Nat.not_le.mpr h]
  omega

example :
    securityTest ⟨1000000, 0⟩ (some 999900) = some true ∧
    courtTest ⟨1000000, 0⟩ (some false) = some true ∧
    courtTest ⟨1000000, 0⟩ (some true) = some false := by decide

end CnLaw.Semantics.SocialInsuranceArrears
