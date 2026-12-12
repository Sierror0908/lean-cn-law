import CnLaw.Generated.CivilCommercial.EnterpriseBankruptcyLaw
import CnLaw.Generated.CivilCommercial.BankruptcyInterp2
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 买受人破产时的在途取回。仅处理已查明事实，金额以分计。
不审查所有权保留、其他取回权源或已经完成的取回。 -/
namespace CnLaw.Semantics.Bankruptcy.Transit

open Generated

theorem sources :
    (TextPosition.ofPath? corpusDigest? EnterpriseBankruptcyLaw.sec_39 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? BankruptcyInterp2.sec_39 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? BankruptcyInterp2.sec_39 [2]).isSome = true := by
  decide

/-- 法院受理时固定的事实。发运须指向作为买受人的债务人。 -/
structure Acceptance where
  sentToDebtorBuyer : Bool
  received : Bool
  price : Nat
  paid : Nat

def eligible (a : Acceptance) : Bool :=
  a.sentToDebtorBuyer && !a.received && a.paid < a.price

/-- 到达管理人前的有效取回主张。通知途径限已主张而未实现的情形。 -/
inductive FailedNotice where
  | carrier | actualPossessor | otherEquivalent
  deriving DecidableEq, Repr

structure History where
  failed : Option FailedNotice
  claimedToManagerBeforeArrival : Bool

def timely (h : History) : Bool :=
  h.failed.isSome || h.claimedToManagerBeforeArrival

inductive Stage where
  | inTransit
  | arrived (history : History) (claimedToManagerAfterArrival : Bool)

inductive Outcome where
  | outside | mayReclaim | noApplication | allow | refuse | deliver
  deriving DecidableEq, Repr

/-- 第三十九条但书的联读口径。已付计入总价，补款和交付请求均在争议处理前查明。
未触发但书时仅判断在途资格或到货后的行权时点，不裁判其他抗辩。 -/
def resolve (a : Acceptance) (s : Stage) (extra : Nat) (request : Bool) : Outcome :=
  if !eligible a then .outside
  else if request && a.price ≤ a.paid + extra then .deliver
  else match s with
    | .inTransit => .mayReclaim
    | .arrived _ false => .noApplication
    | .arrived h true => if timely h then .allow else .refuse

theorem outside_iff (a : Acceptance) (s : Stage) (x : Nat) (r : Bool) :
    resolve a s x r = .outside ↔
      a.sentToDebtorBuyer = false ∨ a.received = true ∨ a.price ≤ a.paid := by
  unfold resolve eligible
  grind

theorem deliver_iff (a : Acceptance) (s : Stage) (x : Nat) (r : Bool) :
    resolve a s x r = .deliver ↔
      eligible a = true ∧ r = true ∧ a.price - a.paid ≤ x := by
  unfold resolve
  grind

theorem transit_iff (a : Acceptance) (x : Nat) (r : Bool) :
    resolve a .inTransit x r = .mayReclaim ↔
      eligible a = true ∧ (r = false ∨ a.paid + x < a.price) := by
  grind [resolve]

theorem no_application_iff (a : Acceptance) (h : History) (x : Nat) (r c : Bool) :
    resolve a (.arrived h c) x r = .noApplication ↔
      eligible a = true ∧ (r = false ∨ a.paid + x < a.price) ∧ c = false := by
  cases c <;> grind [resolve]

theorem allow_iff (a : Acceptance) (h : History) (x : Nat) (r c : Bool) :
    resolve a (.arrived h c) x r = .allow ↔
      eligible a = true ∧ (r = false ∨ a.paid + x < a.price) ∧ c = true ∧
        (h.failed ≠ none ∨ h.claimedToManagerBeforeArrival = true) := by
  rcases h with ⟨_ | n, prior⟩ <;> cases c <;> grind [resolve, timely, Option.isSome]

theorem refuse_iff (a : Acceptance) (h : History) (x : Nat) (r c : Bool) :
    resolve a (.arrived h c) x r = .refuse ↔
      eligible a = true ∧ (r = false ∨ a.paid + x < a.price) ∧ c = true ∧
        h.failed = none ∧ h.claimedToManagerBeforeArrival = false := by
  rcases h with ⟨_ | n, prior⟩ <;> cases c <;> grind [resolve, timely, Option.isSome]

/-- 对任一未果通知途径，即便管理人请求交付，差一分仍准取回，补齐则转交付。 -/
theorem one_fen_switch (a : Acceptance) (ha : eligible a = true)
    (n : FailedNotice) (prior : Bool) :
    let s := Stage.arrived ⟨some n, prior⟩ true
    resolve a s (a.price - a.paid - 1) true = .allow ∧
    resolve a s (a.price - a.paid) true = .deliver := by
  simp [allow_iff, deliver_iff, ha]
  simp [eligible] at ha
  omega

theorem carrier_example :
    let a : Acceptance := ⟨true, false, 10000000, 9000000⟩
    let s := Stage.arrived ⟨some .carrier, false⟩ true
    resolve a s 0 false = .allow ∧ resolve a s 1000000 true = .deliver := by
  decide

end CnLaw.Semantics.Bankruptcy.Transit
