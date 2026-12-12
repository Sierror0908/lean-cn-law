import CnLaw.Kernel.Organization

/-!
《中华人民共和国企业破产法》（2006 年通过，2007 年 6 月 1 日施行）第十七条。
每次评价一项确定的义务和对应的履行。受理先后按履行时点认定，不按公告日推定。
第七十三条自行管理以及管理人已不再负责受领的情形另行审查。
-/
namespace CnLaw.Semantics.BankruptcyPerformance
open CnLaw.Organization

inductive Phase where
  | beforeAcceptance
  | afterAcceptanceWithAdministrator
  | separateRegime
  deriving DecidableEq, Repr

/-- 以所负义务区分债务人的债务人和财产持有人。财产编号无需折价。 -/
inductive Obligation where
  | pay (fen : {n : Nat // 0 < n})
  | deliver (assetId : Nat)
  deriving DecidableEq, Repr

inductive Recipient where
  | administrator
  | debtor
  | thirdParty
  | noPerformance
  deriving DecidableEq, Repr

structure Facts where
  phase : Phase
  -- none 表示对该笔履行不属于法定主体，受理阶段和主体事实须预先核明。
  obligation : Option Obligation
  recipient : Recipient
  intentionalBreach : FactStatus
  causedCreditorLoss : FactStatus

/-- 第一款指定向管理人履行的义务，独立于履行是否发生。 -/
def dueToAdministrator (f : Facts) : Option Obligation :=
  if f.phase = .afterAcceptanceWithAdministrator then f.obligation else none

inductive Result where
  | notReleased (original : Obligation)
  | notTriggered
  | unresolved
  deriving DecidableEq, Repr

/-- 第二款只判断该次履行能否触发不免责规则。没有肯定免责或计算追偿额的分支。 -/
def assess (f : Facts) : Result :=
  match dueToAdministrator f, f.recipient with
  | some original, .debtor =>
    match f.intentionalBreach.and f.causedCreditorLoss with
    | .established => .notReleased original
    | .negated => .notTriggered
    | .undetermined => .unresolved
  | _, _ => .notTriggered

theorem duty_iff (f : Facts) (o : Obligation) :
    dueToAdministrator f = some o ↔
      f.phase = .afterAcceptanceWithAdministrator ∧ f.obligation = some o := by
  simp [dueToAdministrator]

theorem outside_duty_iff (f : Facts) :
    dueToAdministrator f = none ↔
      f.phase ≠ .afterAcceptanceWithAdministrator ∨ f.obligation = none := by
  unfold dueToAdministrator
  split <;> simp_all

/-- 反向亦锁定同一标的，排除更换财产、改变金额及将损失额替代原债务。 -/
theorem notReleased_iff (f : Facts) (o : Obligation) :
    assess f = .notReleased o ↔
      f.phase = .afterAcceptanceWithAdministrator ∧ f.obligation = some o ∧
      f.recipient = .debtor ∧ f.intentionalBreach = .established ∧
      f.causedCreditorLoss = .established := by
  rw [← and_assoc, ← duty_iff, ← FactStatus.and_eq_established_iff]
  unfold assess
  cases dueToAdministrator f <;> cases f.recipient <;>
    cases f.intentionalBreach.and f.causedCreditorLoss <;> simp

theorem notTriggered_iff (f : Facts) :
    assess f = .notTriggered ↔
      dueToAdministrator f = none ∨ f.recipient ≠ .debtor ∨
      f.intentionalBreach = .negated ∨ f.causedCreditorLoss = .negated := by
  unfold assess
  cases dueToAdministrator f <;> cases f.recipient <;> simp
  cases f.intentionalBreach <;> cases f.causedCreditorLoss <;> simp [FactStatus.and]

theorem unresolved_iff (f : Facts) :
    assess f = .unresolved ↔
      dueToAdministrator f ≠ none ∧ f.recipient = .debtor ∧
      f.intentionalBreach ≠ .negated ∧ f.causedCreditorLoss ≠ .negated ∧
      (f.intentionalBreach = .undetermined ∨ f.causedCreditorLoss = .undetermined) := by
  unfold assess
  cases dueToAdministrator f <;> cases f.recipient <;> simp
  cases f.intentionalBreach <;> cases f.causedCreditorLoss <;> simp [FactStatus.and]

/-- 同笔履行仅改变损失认定，第一款方向不变，第二款结论改变。 -/
theorem loss_boundary (o : Obligation) :
    let f : Facts := ⟨.afterAcceptanceWithAdministrator, some o, .debtor, .established, .established⟩
    let g := { f with causedCreditorLoss := .negated }
    dueToAdministrator f = dueToAdministrator g ∧
      assess f = .notReleased o ∧ assess g = .notTriggered := by
  exact ⟨rfl, rfl, rfl⟩

def paymentExample (loss : FactStatus) : Result :=
  assess ⟨.afterAcceptanceWithAdministrator, some (.pay ⟨30_000_000, by decide⟩),
    .debtor, .established, loss⟩

theorem payment_example :
    paymentExample .established = .notReleased (.pay ⟨30_000_000, by decide⟩) ∧
    paymentExample .negated = .notTriggered ∧ paymentExample .undetermined = .unresolved := by
  decide

end CnLaw.Semantics.BankruptcyPerformance
