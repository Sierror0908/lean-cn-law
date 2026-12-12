import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp2

/-!
婚姻家庭编解释（二）第16、17条（法释〔2025〕1号，2025-02-01 起施行）。
限于离婚后、解释适用且事实已经查明的案件。分别查询针对非直接抚养方的
支付请求。新请求不产生既往到期额，既有承诺也不以情势变化为条件。
-/
namespace CnLaw.Semantics.ChildSupport
open CnLaw.Generated.CivilCodeFamilyInterp2

theorem paragraph_locations :
    Loc.valid ⟨sec_16, "1", some 0⟩ ∧ Loc.valid ⟨sec_16, "2", some 1⟩ ∧
    Loc.valid ⟨sec_17, "1", some 0⟩ ∧ Loc.valid ⟨sec_17, "2", some 1⟩ := by
  decide

/-- 请求时的状态。成年与能否独立生活须分别查明。 -/
inductive Child where
  | minor
  | dependentAdult
  | independentAdult
  deriving DecidableEq

/-- 仅讨论第16条所指有效免付约定，变化均发生于离婚后。 -/
structure Changes where
  financesChanged : Bool
  /-- 该经济变化导致原生活水平显著降低，须有因果认定。 -/
  causedSignificantDrop : Bool
  necessaryReasonableExpenses : Bool
  significantIncrease : Bool

def exceptionApplies (c : Child) (f : Changes) : Bool :=
  c != .independentAdult &&
    ((f.financesChanged && f.causedSignificantDrop) ||
     (f.necessaryReasonableExpenses && f.significantIncrease))

inductive Payment where
  | noException
  | assessAmount
  deriving DecidableEq

/-- 第16条第1款，查询子女请求。支持时仍须综合裁量数额，双方约定并未失效。 -/
def childRequest (c : Child) (f : Changes) : Payment :=
  if exceptionApplies c f then .assessAmount else .noException

/-- 第2款，另一方是否以直接抚养方无抚养能力为由请求变更。
返回真仅指引至民法典第1084条，不预判是否变更。 -/
def refer1084 (c : Child) (f : Changes) (changeRequestedForInability : Bool) : Bool :=
  exceptionApplies c f && changeRequestedForInability

theorem assess_iff (c : Child) (f : Changes) :
    childRequest c f = .assessAmount ↔
      (c = .minor ∨ c = .dependentAdult) ∧
      ((f.financesChanged ∧ f.causedSignificantDrop) ∨
       (f.necessaryReasonableExpenses ∧ f.significantIncrease)) := by
  cases c <;> simp [childRequest, exceptionApplies] <;> grind

theorem no_exception_iff (c : Child) (f : Changes) :
    childRequest c f = .noException ↔ c = .independentAdult ∨
      ((f.financesChanged → ¬f.causedSignificantDrop) ∧
       (f.necessaryReasonableExpenses → ¬f.significantIncrease)) := by
  cases c <;> simp [childRequest, exceptionApplies, not_and, not_or]

theorem referral_iff (c : Child) (f : Changes) (r : Bool) :
    refer1084 c f r ↔ childRequest c f = .assessAmount ∧ r := by
  simp [refer1084, childRequest]

/-- 第17条的同一笔有效承诺。只计已到期部分及归入该笔的实付额，单位为分。 -/
inductive Source where
  | divorceAgreement
  | otherPromise

structure Account where
  source : Source
  due : Nat
  paid : Nat

inductive Claimant where
  | child
  | directCarer
  deriving DecidableEq

/-- 查询欠付余额及本条明确支持的请求主体。无承诺时传入 none。 -/
def arrears (c : Child) (account : Option Account) : Option (Claimant × Nat) := do
  let a ← account
  if a.paid < a.due then
    return (if c = .independentAdult then .directCarer else .child, a.due - a.paid)
  else none

theorem no_arrears_iff (c : Child) (a : Option Account) :
    arrears c a = none ↔ ∀ b, a = some b → b.due ≤ b.paid := by
  cases a <;> simp [arrears, Nat.not_lt]

theorem arrears_iff (c : Child) (a : Account) (who : Claimant) (n : Nat) :
    arrears c (some a) = some (who, n) ↔
      0 < n ∧ a.paid + n = a.due ∧
      ((c = .independentAdult ∧ who = .directCarer) ∨
       ((c = .minor ∨ c = .dependentAdult) ∧ who = .child)) := by
  cases c <;> cases who <;> simp [arrears] <;> omega

/-- 未成年或成年但不能独立生活时可请求的每笔余额，在成年且独立后
由直接抚养方请求，余额不变。反向亦成立，且涵盖无承诺、无余额情形。 -/
theorem independence_preserves_balance (c : Child) (h : c ≠ .independentAdult)
    (a : Option Account) (n : Nat) :
    arrears c a = some (.child, n) ↔
    arrears .independentAdult a = some (.directCarer, n) := by
  cases a with
  | none => simp [arrears]
  | some a => cases c <;> simp_all [arrears_iff]

theorem further_payment (c : Child) (a : Account) (who : Claimant) (n extra : Nat)
    (h : arrears c (some a) = some (who, n)) :
    arrears c (some { a with paid := a.paid + extra }) =
      if extra < n then some (who, n - extra) else none := by
  rw [arrears_iff] at h
  split
  · rw [arrears_iff]
    exact ⟨by omega, by simp; omega, h.2.2⟩
  · rw [no_arrears_iff]
    simp
    omega

-- 已认定必要合理的医疗费确有显著增加。
example : childRequest .minor ⟨false, false, true, true⟩ = .assessAmount := by decide

example : arrears .independentAdult (some ⟨.divorceAgreement, 300000, 0⟩) =
    some (.directCarer, 300000) := by decide

end CnLaw.Semantics.ChildSupport
