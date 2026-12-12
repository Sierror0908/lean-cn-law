import CnLaw.Generated.Social.SocialInsuranceAdministrationArticle31

/-!
《社会保险经办条例》第31条（国务院令第765号，2023-12-01起施行）。
输入限于用人单位或个人办理社会保险事务时，经办机构要求提供的身份证件或其他证明。
依据仅录入已核实对该项要求有效且适用的来源，是否已穷尽核查由外部给定。
-/
namespace CnLaw.Semantics.SocialInsuranceProof

inductive Source where
  | law | administrativeRegulation | localRegulation | otherRegulation
  | stateCouncilDecision | departmentalRule | internalList | otherNonBasis
  deriving DecidableEq, Repr

/-- 原文的“和”按法源类别列举理解。规章或内部清单自身不能替代上位依据。 -/
def qualifies : Source → Bool
  | .law | .administrativeRegulation | .localRegulation | .otherRegulation
  | .stateCouncilDecision => true
  | .departmentalRule | .internalList | .otherNonBasis => false

inductive Request where
  | identity (label : String)
  | proof (label : String) (sources : List Source) (reviewComplete : Bool)
  deriving DecidableEq, Repr

inductive Result where
  | excluded | supported | pending | unsupported
  deriving DecidableEq, Repr

def assess : Request → Result
  | .identity _ => .excluded
  | .proof _ sources complete =>
    if sources.any qualifies then .supported
    else if complete then .unsupported else .pending

/-- 保留每一项及其核查记录，重名材料也不合并。 -/
def flagged (requests : List Request) : List Request :=
  requests.filter fun r => assess r == .unsupported

theorem qualifies_iff (s : Source) :
    qualifies s = true ↔ s = .law ∨ s = .administrativeRegulation ∨
      s = .localRegulation ∨ s = .otherRegulation ∨ s = .stateCouncilDecision := by
  cases s <;> simp [qualifies]

theorem excluded_iff (r : Request) :
    assess r = .excluded ↔ ∃ name, r = .identity name := by
  cases r with
  | identity => simp [assess]
  | proof _ _ done => cases done <;> simp [assess] <;> split <;> simp

theorem supported_iff (name : String) (ss : List Source) (done : Bool) :
    assess (.proof name ss done) = .supported ↔
      ∃ s ∈ ss, qualifies s = true := by
  cases done <;> simp [assess, List.any_eq_true]

theorem pending_iff (name : String) (ss : List Source) (done : Bool) :
    assess (.proof name ss done) = .pending ↔
      done = false ∧ ∀ s ∈ ss, qualifies s = false := by
  cases done <;> simp [assess, List.any_eq_true] <;> split <;> simp

theorem unsupported_iff (name : String) (ss : List Source) (done : Bool) :
    assess (.proof name ss done) = .unsupported ↔
      done = true ∧ ∀ s ∈ ss, qualifies s = false := by
  cases done <;> simp [assess, List.any_eq_true] <;> split <;> simp

theorem no_sources (name : String) (done : Bool) :
    assess (.proof name [] done) = if done then .unsupported else .pending := by
  rfl

theorem mem_flagged (r : Request) (rs : List Request) :
    r ∈ flagged rs ↔ r ∈ rs ∧ ∃ name ss, r = .proof name ss true ∧
      ∀ s ∈ ss, qualifies s = false := by
  cases r with
  | identity => simp [flagged, assess]
  | proof name ss done => cases done <;> simp [flagged, unsupported_iff, and_assoc]

theorem flagged_nil : flagged [] = [] := rfl

theorem flagged_append (xs ys : List Request) :
    flagged (xs ++ ys) = flagged xs ++ flagged ys :=
  List.filter_append xs ys

theorem mixed_requests (id a b : String) (extra : List Source) (done : Bool) :
    flagged [.identity id, .proof a (.administrativeRegulation :: extra) done,
      .proof b [.internalList] true] = [.proof b [.internalList] true] := by
  rfl

def demo : List Request :=
  flagged [.identity "身份证", .proof "甲" [.administrativeRegulation] true,
    .proof "乙" [.internalList] true]

end CnLaw.Semantics.SocialInsuranceProof
