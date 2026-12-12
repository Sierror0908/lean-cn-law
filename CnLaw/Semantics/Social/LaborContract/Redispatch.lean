import Lean

/-!
《劳务派遣暂行规定》（人社部令第 22 号，2014 年 3 月 1 日起施行）第 15 条。
仅判断派遣单位能否以拒绝重新派遣为由解除仍有效的劳动合同。
适用范围、退回合法性（含第 13 条限制）、重新派遣方案和当事人意思均须先核定。
-/

namespace CnLaw.Semantics.LaborRedispatch

/-- 重新派遣方案与原劳动合同约定条件的整体比较。 -/
inductive Terms where
  | maintained
  | improved
  | reduced
  deriving DecidableEq, Repr

structure Facts where
  lawfulArt12Return : Bool
  terms : Terms
  refused : Bool
  workerRequestedTermination : Bool
  deriving Repr

inductive Outcome where
  | outsideArt15
  | agencyMayTerminate
  | agencyMayNotTerminate
  | workerRequestException
  deriving DecidableEq, Repr

/-- 第二款但书只排除该款禁止，不据此推导派遣单位单方解除权。 -/
def assess (f : Facts) : Outcome :=
  if f.lawfulArt12Return && f.refused then
    match f.terms with
    | .maintained | .improved => .agencyMayTerminate
    | .reduced =>
      if f.workerRequestedTermination then .workerRequestException else .agencyMayNotTerminate
  else .outsideArt15

theorem outside_iff (f : Facts) :
    assess f = .outsideArt15 ↔ f.lawfulArt12Return = false ∨ f.refused = false := by
  rcases f with ⟨r, t, d, w⟩
  cases r <;> cases d <;> cases t <;> cases w <;> decide

theorem may_iff (f : Facts) :
    assess f = .agencyMayTerminate ↔ f.lawfulArt12Return ∧ f.refused ∧
      (f.terms = .maintained ∨ f.terms = .improved) := by
  rcases f with ⟨r, t, d, w⟩
  cases r <;> cases d <;> cases t <;> cases w <;> decide

theorem prohibition_iff (f : Facts) :
    assess f = .agencyMayNotTerminate ↔ f.lawfulArt12Return ∧ f.refused ∧
      f.terms = .reduced ∧ f.workerRequestedTermination = false := by
  rcases f with ⟨r, t, d, w⟩
  cases r <;> cases d <;> cases t <;> cases w <;> decide

theorem exception_iff (f : Facts) :
    assess f = .workerRequestException ↔ f.lawfulArt12Return ∧ f.refused ∧
      f.terms = .reduced ∧ f.workerRequestedTermination := by
  rcases f with ⟨r, t, d, w⟩
  cases r <;> cases d <;> cases t <;> cases w <;> decide

/-- 工资算例专用。月薪为正整数分，其他条件不变，已依法按第 12 条退回且拒绝重新派遣。 -/
def payOnly (oldPay newPay : {n : Nat // 0 < n}) (requested : Bool) : Outcome :=
  let terms := if newPay.val < oldPay.val then Terms.reduced
    else if newPay.val = oldPay.val then .maintained else .improved
  assess ⟨true, terms, true, requested⟩

theorem pay_boundary (oldPay newPay : {n : Nat // 0 < n}) (requested : Bool) :
    payOnly oldPay newPay requested =
      if oldPay.val ≤ newPay.val then .agencyMayTerminate
      else if requested then .workerRequestException else .agencyMayNotTerminate := by
  unfold payOnly
  by_cases h : newPay.val < oldPay.val
  · simp [h, Nat.not_le.mpr h, assess]
  · simp [h, Nat.le_of_not_gt h]
    split <;> rfl

theorem acceptance :
    payOnly ⟨600000, by decide⟩ ⟨599900, by decide⟩ false = .agencyMayNotTerminate ∧
    payOnly ⟨600000, by decide⟩ ⟨600000, by decide⟩ false = .agencyMayTerminate ∧
    payOnly ⟨600000, by decide⟩ ⟨600001, by decide⟩ false = .agencyMayTerminate ∧
    payOnly ⟨600000, by decide⟩ ⟨599900, by decide⟩ true = .workerRequestException := by
  decide

end CnLaw.Semantics.LaborRedispatch
