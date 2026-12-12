import CnLaw.Generated.Social.LaborDispatchInterimRules

/-!
# 劳务派遣暂行规定第 5 条（人社部令第 22 号，2014-03-01 施行）

仅核对订立时的书面形式、固定期限类型和约定期限。适用时点及派遣事实由外部查明。
-/

namespace CnLaw.Semantics.LaborDispatchContract

def article5 : Sec := Generated.LaborDispatchInterimRules.sec_5

/-- 第 2 条范围内的派遣，包括第 25 条特殊用工和第 27 条已认定的派遣。 -/
inductive Dispatch where
  | ordinary
  | postAndRatioExempt
  | confirmedInSubstance

/-- 已查明的派遣单位与被派遣劳动者之间的订约情况。 -/
inductive Contract where
  | missing
  | unwritten
  | writtenOtherTerm
  | writtenFixed (months : Nat)
  | unresolved

/-- 单位间协议等其他材料不能替代劳动合同。第 26 条等范围外情形单列。 -/
inductive Evidence where
  | covered (kind : Dispatch) (contract : Contract)
  | otherDocument
  | outsideScope
  | unresolvedScope

inductive Result where
  | meets
  | tooShort
  | noWrittenContract
  | notFixedTerm
  | review
  | outside
  deriving DecidableEq, Repr

/-- 任务期限仅供对照。合同期限须以正整数月精确表达，零值交回复核。 -/
def assess (e : Evidence) (_assignmentMonths : Nat) : Result :=
  match e with
  | .outsideScope => .outside
  | .otherDocument | .unresolvedScope | .covered _ .unresolved => .review
  | .covered _ .missing | .covered _ .unwritten => .noWrittenContract
  | .covered _ .writtenOtherTerm => .notFixedTerm
  | .covered _ (.writtenFixed m) =>
    if m = 0 then .review else if 24 ≤ m then .meets else .tooShort

theorem assignment_independent (e : Evidence) (a b : Nat) :
    assess e a = assess e b := rfl

theorem scope_checks (a : Nat) :
    assess .outsideScope a = .outside ∧ assess .otherDocument a = .review ∧
    assess .unresolvedScope a = .review := ⟨rfl, rfl, rfl⟩

theorem form_checks (d : Dispatch) (a : Nat) :
    assess (.covered d .missing) a = .noWrittenContract ∧
    assess (.covered d .unwritten) a = .noWrittenContract ∧
    assess (.covered d .writtenOtherTerm) a = .notFixedTerm ∧
    assess (.covered d .unresolved) a = .review := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem zero_requires_review (d : Dispatch) (a : Nat) :
    assess (.covered d (.writtenFixed 0)) a = .review := rfl

theorem meets_iff (e : Evidence) (a : Nat) :
    assess e a = .meets ↔ ∃ d m, e = .covered d (.writtenFixed m) ∧ 24 ≤ m := by
  cases e with
  | covered d c =>
    cases c <;> simp [assess, and_assoc]
    split <;> simp_all <;> omega
  | _ => simp [assess]

theorem tooShort_iff (e : Evidence) (a : Nat) :
    assess e a = .tooShort ↔ ∃ d m, e = .covered d (.writtenFixed m) ∧ 0 < m ∧ m < 24 := by
  cases e with
  | covered d c =>
    cases c <;> simp [assess, and_assoc]
    split <;> simp_all <;> omega
  | _ => simp [assess]

theorem month_boundary (d : Dispatch) (a : Nat) :
    assess (.covered d (.writtenFixed 23)) a = .tooShort ∧
    assess (.covered d (.writtenFixed 24)) a = .meets := ⟨rfl, rfl⟩

example := month_boundary .ordinary 6

end CnLaw.Semantics.LaborDispatchContract
