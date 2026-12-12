import CnLaw.Semantics.Procedural.LaborArbitration.LaborArbitrationFinality

/-!
# 劳动仲裁先予执行

《劳动争议调解仲裁法》第 44 条、《劳动人事争议仲裁办案规则》第 51 条。
只复用第 47 条模型的四类名称，不引入终局裁决金额门槛。
追索类别、权利义务关系及不先予执行对申请人生活的影响均由外部查明。
-/

namespace CnLaw.Semantics.LaborAdvanceExecution

open LaborArbitrationFinality (AwardKind)

/-- 已归类的追索请求。正整数分表示实际追索额，其他案件可没有金额。 -/
inductive Claim where
  | listed (kind : AwardKind) (requestedFen : { n : Nat // 0 < n })
  | other

/-- 仅记录先予执行申请，区别于申请劳动仲裁本身。 -/
inductive Application where
  | absent
  | worker
  | otherParty
  deriving DecidableEq

structure Facts where
  claim : Claim
  application : Application
  rightsAndDutiesClear : Bool
  seriousImpactWithoutExecution : Bool

/-- 第三款只给劳动者申请提供免担保依据，不能反推其他人必须担保。 -/
def workerMayOmitSecurity (a : Application) : Bool := a == .worker

/-- 第一、二款合并核验。通过只表示仲裁庭可以裁决先予执行。 -/
def mayOrder (f : Facts) : Bool :=
  match f.claim with
  | .other => false
  | .listed .. => f.application != .absent && f.rightsAndDutiesClear &&
      f.seriousImpactWithoutExecution

inductive Outcome where
  | conditionsNotMet
  | declined
  | orderAndReferToCourt
  deriving DecidableEq, Repr

/-- 仲裁庭选择裁决先予执行时移送人民法院执行，不预测执行结果。 -/
def resolve (f : Facts) (grant : Bool) : Outcome :=
  if mayOrder f then
    if grant then .orderAndReferToCourt else .declined
  else .conditionsNotMet

theorem security_iff (a : Application) :
    workerMayOmitSecurity a = true ↔ a = .worker := by
  cases a <;> decide

theorem mayOrder_iff (f : Facts) :
    mayOrder f = true ↔
      (∃ k amount, f.claim = .listed k amount) ∧ f.application ≠ .absent ∧
      f.rightsAndDutiesClear = true ∧ f.seriousImpactWithoutExecution = true := by
  cases f with
  | mk claim a clear impact =>
    cases claim <;> simp [mayOrder, and_assoc]

theorem blocked_iff (f : Facts) (grant : Bool) :
    resolve f grant = .conditionsNotMet ↔
      f.claim = .other ∨ f.application = .absent ∨ f.rightsAndDutiesClear = false ∨
      f.seriousImpactWithoutExecution = false := by
  cases f with
  | mk claim a clear impact =>
    cases claim <;> cases grant <;> simp [resolve, mayOrder] <;> grind

theorem discretion_iff (f : Facts) :
    (resolve f true = .orderAndReferToCourt ∧ resolve f false = .declined) ↔
      mayOrder f = true := by
  cases h : mayOrder f <;> simp [resolve, h]

theorem amount_irrelevant (f : Facts) (k : AwardKind) (x y : { n : Nat // 0 < n })
    (grant : Bool) :
    resolve { f with claim := .listed k x } grant =
    resolve { f with claim := .listed k y } grant := by
  rfl

def wageExample : Facts :=
  ⟨.listed .laborRemuneration ⟨800_000, by decide⟩, .worker, true, true⟩

theorem wages_8000 :
    workerMayOmitSecurity wageExample.application = true ∧ mayOrder wageExample = true ∧
    resolve wageExample true = .orderAndReferToCourt ∧
    resolve wageExample false = .declined := by
  decide

end CnLaw.Semantics.LaborAdvanceExecution
