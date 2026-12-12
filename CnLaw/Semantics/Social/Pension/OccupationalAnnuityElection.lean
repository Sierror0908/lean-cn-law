import CnLaw.Generated.Social.OccupationalAnnuityMeasures

/-!
国办发〔2015〕18 号第九条第（一）项（自 2014 年 10 月 1 日起）。
只核验退休后本人选择按月领取方式的申请。既有选择指已核实的本人有效选择。
不核算金额，不判断保险契约内容、继承人或其他领取事由。
-/

namespace CnLaw.Semantics.OccupationalAnnuityElection

inductive Method where
  | insurance
  | account
  deriving DecidableEq, Repr

inductive Payment where
  | singlePurchaseThenContractBenefits
  | retirementDivisorUntilExhaustion
  deriving DecidableEq, Repr

inductive Inheritance where
  | underContract
  | remainingAccountBalance
  deriving DecidableEq, Repr

def terms : Method → Payment × Inheritance
  | .insurance => (.singlePurchaseThenContractBenefits, .underContract)
  | .account => (.retirementDivisorUntilExhaustion, .remainingAccountBalance)

/-- Payment history is context only. Zero includes the interval before the first payment. -/
inductive History where
  | unselected
  | selected (original : Method) (monthsPaid : Nat)
  deriving DecidableEq, Repr

inductive Decision where
  | prerequisitesUnmet
  | firstChoice (effective : Method)
  | unchanged (effective : Method)
  | changeDenied (retained : Method)
  deriving DecidableEq, Repr

private def decideRequest (eligible retired personal : Bool) (prior : History)
    (target : Method) : Decision :=
  if eligible && retired && personal then
    match prior with
    | .unselected => .firstChoice target
    | .selected original _ =>
      if original = target then .unchanged original
      else .changeDenied original
  else .prerequisitesUnmet

/-- Missing evidence takes precedence. An unknown history cannot establish a first choice. -/
def assess (retirementConditions lawfulFormalities personalChoice : Option Bool)
    (history : Option History) (requested : Option Method) : Option Decision := do
  let eligible ← retirementConditions
  let retired ← lawfulFormalities
  let personal ← personalChoice
  let prior ← history
  let target ← requested
  return decideRequest eligible retired personal prior target

theorem pending_iff (e r p h m) :
    assess e r p h m = none ↔
      e = none ∨ r = none ∨ p = none ∨ h = none ∨ m = none := by
  cases e <;> cases r <;> cases p <;> cases h <;> cases m <;>
    simp [assess]

theorem prerequisites_unmet_iff (e r p : Bool) (h m) :
    assess (some e) (some r) (some p) (some h) (some m) = some .prerequisitesUnmet ↔
      e = false ∨ r = false ∨ p = false := by
  cases e <;> cases r <;> cases p <;> cases h <;> simp [assess, decideRequest] <;> split <;> simp

theorem first_choice (m : Method) :
    assess (some true) (some true) (some true) (some .unselected) (some m) =
      some (.firstChoice m) := rfl

theorem insurance_terms :
    terms .insurance = (.singlePurchaseThenContractBenefits, .underContract) := rfl

theorem account_terms :
    terms .account = (.retirementDivisorUntilExhaustion, .remainingAccountBalance) := rfl

theorem same_method (m months) :
    assess (some true) (some true) (some true) (some (.selected m months)) (some m) =
      some (.unchanged m) := by simp [assess, decideRequest]

theorem change_denied_iff (original target months) :
    assess (some true) (some true) (some true) (some (.selected original months))
      (some target) = some (.changeDenied original) ↔ original ≠ target := by
  simp [assess, decideRequest]

theorem before_first_payment (original target : Method) (different : original ≠ target) :
    assess (some true) (some true) (some true) (some (.selected original 0))
      (some target) = some (.changeDenied original) :=
  (change_denied_iff original target 0).mpr different

theorem after_three_months :
    assess (some true) (some true) (some true) (some (.selected .account 3))
      (some .insurance) = some (.changeDenied .account) := by decide

end CnLaw.Semantics.OccupationalAnnuityElection
