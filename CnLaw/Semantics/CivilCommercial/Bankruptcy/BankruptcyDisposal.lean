import CnLaw.Generated.CivilCommercial.EnterpriseBankruptcyLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 企业破产法（2007-06-01 施行）第 69 条与破产法规定（三）
（2020 年修正）第 15 条。只核验同一重大财产处分的方案、报告及停止义务。 -/

namespace CnLaw.Semantics.BankruptcyDisposal

def source (path : List Nat) := TextPosition.ofPath? Generated.corpusDigest?
  Generated.EnterpriseBankruptcyLaw.sec_69 path

theorem sources_exist : (source [1, 3]).isSome = true ∧ (source [2]).isSome = true := by
  decide

/-- 其他行为须已核定同时落入第 69 条和解释第 15 条。 -/
inductive Act where
  | allInventory
  | otherCovered
  | outside
  deriving DecidableEq, Repr

structure Scope where
  act : Act
  firstMeetingHeld : Bool
  administratorInCharge : Bool
  effectiveSubstituteOrder : Bool
  deriving Repr

def applies (s : Scope) : Bool :=
  decide (s.act ≠ .outside) && s.firstMeetingHeld && s.administratorInCharge &&
    !s.effectiveSubstituteOrder

inductive Kind where
  | management
  | realization
  deriving Repr

/-- 相对于同一通过方案的核验状态。法院认定单列，不能从一般偏离推断。 -/
inductive Review where
  | conforms
  | unresolved
  | deviation
  | courtFindsDeviation
  deriving DecidableEq, Repr

/-- passed 表示事先制作、提交并由债权人会议有效通过。 -/
inductive Plan where
  | missing
  | prepared (kind : Kind)
  | submitted (kind : Kind)
  | rejected (kind : Kind)
  | passed (kind : Kind) (review : Review)
  deriving Repr

inductive Recipient where
  | committee
  | court
  deriving DecidableEq, Repr

def required (committee : Bool) : Recipient := if committee then .committee else .court

structure Report where
  toWhom : Recipient
  written : Bool
  day : Nat
  deriving Repr

/-- 只收本次处分的报告，日期按核定日序号。不得拼接不同报告的要件。 -/
def reported (committee : Bool) (day : Nat) (rs : List Report) : Bool :=
  rs.any fun r => decide (r.toWhom = required committee) && r.written &&
    decide (r.day + 10 ≤ day)

theorem reported_iff (c : Bool) (d : Nat) (rs : List Report) :
    reported c d rs = true ↔
      ∃ r ∈ rs, r.toWhom = required c ∧ r.written = true ∧ r.day + 10 ≤ d := by
  simp [reported, and_assoc]

/-- 程序核验通过不等于判定交易有效。停止命令是法院的义务。 -/
structure Result where
  planPassed : Bool
  reportOK : Bool
  checksPass : Bool
  mustOrderStop : Bool
  deriving Repr, DecidableEq

def assess (p : Plan) (c : Bool) (d : Nat) (rs : List Report) : Result :=
  let ok := reported c d rs
  match p with
  | .passed _ review =>
    ⟨true, ok, ok && decide (review = .conforms), decide (review = .courtFindsDeviation)⟩
  | _ => ⟨false, ok, false, false⟩

def evaluate (s : Scope) (p : Plan) (c : Bool) (d : Nat) (rs : List Report) : Option Result :=
  if applies s then some (assess p c d rs) else none

theorem outside_iff (s : Scope) (p : Plan) (c : Bool) (d : Nat) (rs : List Report) :
    evaluate s p c d rs = none ↔ s.act = .outside ∨ s.firstMeetingHeld = false ∨
      s.administratorInCharge = false ∨ s.effectiveSubstituteOrder = true := by
  simp [evaluate, applies]
  grind

theorem approval_iff (p : Plan) (c : Bool) (d : Nat) (rs : List Report) :
    (assess p c d rs).planPassed = true ↔ ∃ k v, p = .passed k v := by
  cases p <;> simp [assess]

theorem checks_iff (p : Plan) (c : Bool) (d : Nat) (rs : List Report) :
    (assess p c d rs).checksPass = true ↔
      (∃ k, p = .passed k .conforms) ∧
      ∃ r ∈ rs, r.toWhom = required c ∧ r.written = true ∧ r.day + 10 ≤ d := by
  rw [← reported_iff]
  cases p <;> simp [assess, and_comm]

theorem stop_iff (p : Plan) (c : Bool) (d : Nat) (rs : List Report) :
    (assess p c d rs).mustOrderStop = true ↔ ∃ k, p = .passed k .courtFindsDeviation := by
  cases p <;> simp [assess]

theorem rejected_blocked (k : Kind) (c : Bool) (d : Nat) (rs : List Report) :
    (assess (.rejected k) c d rs).checksPass = false := rfl

theorem missing_report (p : Plan) (c : Bool) (d : Nat) :
    (assess p c d []).checksPass = false := by
  cases p <;> rfl

/-- 将所有报告的收件人互换，设委员会与未设委员会两种核验结果完全相同。 -/
def swap (r : Report) : Report :=
  { r with toWhom := if r.toWhom = .court then .committee else .court }

theorem reroute (p : Plan) (d : Nat) (rs : List Report) :
    assess p false d (rs.map swap) = assess p true d rs := by
  have h : reported false d (rs.map swap) = reported true d rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      unfold reported at *
      cases r with
      | mk toWhom w t =>
        cases toWhom <;> simp [swap, List.any_cons, required] at * <;> rw [ih]
  unfold assess
  rw [h]

theorem ten_day_boundary (p : Plan) (c : Bool) (t n : Nat) :
    (assess p c (t + n) [⟨required c, true, t⟩]).reportOK = true ↔ 10 ≤ n := by
  cases p <;> simp [assess, reported]

theorem inventory_examples (t : Nat) :
    let run := fun n review => evaluate ⟨.allInventory, true, true, false⟩
      (.passed .realization review) false (t + n) [⟨.court, true, t⟩]
    run 9 .conforms = some ⟨true, false, false, false⟩ ∧
    run 10 .conforms = some ⟨true, true, true, false⟩ ∧
    run 10 .courtFindsDeviation = some ⟨true, true, false, true⟩ := by
  simp [evaluate, applies, assess, reported, required]

end CnLaw.Semantics.BankruptcyDisposal
