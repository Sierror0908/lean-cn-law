import CnLaw.Generated.Criminal.CriminalLawGeneral
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
单罪、生效有期徒刑、犯罪年龄明确，无再审改判、漏罪或新罪。
刑诉法（2018 年修正）第 286 条、刑法（2023 年修正）第 99、100 条。
查询假定应封存的记录已依法封存。详见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.JuvenileRecord

open Generated.CriminalLawGeneral

theorem criminal_sources :
    (TextPosition.ofPath? Generated.corpusDigest? sec_99 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? sec_100 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? sec_100 [2]).isSome = true := by
  decide

/-- Only the two statutory grounds and requests known to lack a ground.
Approval is an external finding after procedural review. -/
inductive Request where
  | noGround
  | judicialCase (approved : Bool)
  | unitUnderNationalRules (approved : Bool)
  deriving DecidableEq, Repr

inductive Access where
  | outsideSealingRule
  | withhold
  | confidentialOnly
  deriving DecidableEq, Repr

structure Result where
  mustSeal : Bool
  mustReport : Bool  -- Art. 100 at enlistment or employment
  access : Access
  deriving DecidableEq, Repr

private def sealedAccess : Request → Access
  | .judicialCase true | .unitUnderNationalRules true => .confidentialOnly
  | _ => .withhold

/-- Completed years and whole months of the sentence imposed. This compares
thresholds given a final conviction, without validating the sentence itself. -/
def assess (offence judgment months : Nat) (request : Request) : Option Result :=
  if judgment < offence ∨ months = 0 then none
  else
    let required := decide (offence < 18 ∧ months ≤ 5 * 12)
    let report := !(decide (offence < 18 ∧ months ≤ 60))
    some ⟨required, report, if required then sealedAccess request else .outsideSealingRule⟩

variable (a j m : Nat) (q : Request)

theorem rejected_iff :
    assess a j m q = none ↔ j < a ∨ m = 0 := by
  simp [assess]
  omega

theorem protections_iff (time : a ≤ j) (positive : 0 < m) :
    (∃ access, assess a j m q = some ⟨true, false, access⟩) ↔
      a < 18 ∧ m ≤ 60 := by
  simp [assess, Nat.not_lt.mpr time, Nat.ne_of_gt positive]

theorem report_required_iff (time : a ≤ j) (positive : 0 < m) :
    assess a j m q = some ⟨false, true, .outsideSealingRule⟩ ↔
      18 ≤ a ∨ 60 < m := by
  simp [assess, Nat.not_lt.mpr time, Nat.ne_of_gt positive]
  omega

theorem one_month_transition_iff (time : a ≤ j) (positive : 0 < m) :
    ((∃ access, assess a j m q = some ⟨true, false, access⟩) ∧
      assess a j (m + 1) q = some ⟨false, true, .outsideSealingRule⟩) ↔
      a < 18 ∧ m = 60 := by
  rw [protections_iff a j m q time positive,
      report_required_iff a j (m + 1) q time (by omega)]
  omega

theorem judgment_age_irrelevant (later : Nat) (first : a ≤ j) (second : a ≤ later) :
    assess a j m q = assess a later m q := by
  simp [assess, Nat.not_lt.mpr first, Nat.not_lt.mpr second]

theorem confidential_query_iff (time : a ≤ j) (positive : 0 < m) :
    assess a j m q = some ⟨true, false, .confidentialOnly⟩ ↔
      a < 18 ∧ m ≤ 60 ∧
        (q = .judicialCase true ∨ q = .unitUnderNationalRules true) := by
  cases q with
  | noGround =>
    simp [assess, Nat.not_lt.mpr time, Nat.ne_of_gt positive, sealedAccess]
    split <;> simp
  | judicialCase ok | unitUnderNationalRules ok =>
    cases ok <;> simp [assess, Nat.not_lt.mpr time, Nat.ne_of_gt positive, sealedAccess] <;>
      split <;> simp

theorem withhold_iff (time : a ≤ j) (positive : 0 < m) :
    assess a j m q = some ⟨true, false, .withhold⟩ ↔
      a < 18 ∧ m ≤ 60 ∧ q ≠ .judicialCase true ∧ q ≠ .unitUnderNationalRules true := by
  cases q with
  | noGround => simp [assess, Nat.not_lt.mpr time, Nat.ne_of_gt positive, sealedAccess]
  | judicialCase ok | unitUnderNationalRules ok =>
    cases ok <;> simp [assess, Nat.not_lt.mpr time, Nat.ne_of_gt positive, sealedAccess] <;> split <;> simp

theorem boundaries :
    assess 17 19 60 .noGround = some ⟨true, false, .withhold⟩ ∧
    assess 17 19 60 (.judicialCase true) = some ⟨true, false, .confidentialOnly⟩ ∧
    assess 17 19 60 (.unitUnderNationalRules true) = some ⟨true, false, .confidentialOnly⟩ ∧
    assess 17 19 61 .noGround = some ⟨false, true, .outsideSealingRule⟩ ∧
    assess 18 19 60 .noGround = some ⟨false, true, .outsideSealingRule⟩ := by
  decide

end CnLaw.Semantics.JuvenileRecord
