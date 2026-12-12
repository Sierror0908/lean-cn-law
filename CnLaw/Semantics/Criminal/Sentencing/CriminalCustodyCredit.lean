import CnLaw.Kernel.DatedReference
import Std.Data.HashSet.Lemmas

/-!
《中华人民共和国刑法》（2023 年修正，2024-03-01 施行）第 41、44、47 条。
见 corpus/criminal_law_general.md。只核算单一刑种已核定的日数，不从月数推算。
-/
namespace CnLaw.Semantics.CriminalCustodyCredit

open CnLaw.DatedReference (Day)

inductive Kind where
  | control | detention | fixed
  deriving Repr, DecidableEq

/-- 同一核算范围内已核实的日期。监视居住和已用日期按日排除，冲突须另核。 -/
structure Ledger where
  execution : Day
  custody : List Day
  residential : List Day
  credited : List Day

/-- 只使用集合成员及基数，不依赖哈希表枚举顺序。 -/
def eligible (l : Ledger) : List Day :=
  (Std.HashSet.ofList (l.custody.filter fun d =>
    decide (d < l.execution ∧ d ∉ l.residential ∧ d ∉ l.credited))).toList

theorem eligible_iff (l : Ledger) (d : Day) :
    d ∈ eligible l ↔ d ∈ l.custody ∧ d < l.execution ∧
      d ∉ l.residential ∧ d ∉ l.credited := by
  simp [eligible, Std.HashSet.mem_toList, Std.HashSet.mem_ofList]

theorem eligible_nodup (l : Ledger) : (eligible l).Nodup := by
  unfold eligible
  generalize Std.HashSet.ofList (_ : List Day) = s
  simpa [List.Nodup] using (Std.HashSet.distinct_toList (m := s))

/-- 换算单位为刑期日。 -/
def converted (k : Kind) (days : Nat) : Nat :=
  match k with
  | .control => 2 * days
  | .detention | .fixed => days

structure Balance where
  applied : Nat
  remaining : Nat
  excess : Nat
  deriving Repr, DecidableEq

/-- 日数算术允许零值；超额仅供核验。 -/
def balance (k : Kind) (term days : Nat) : Balance :=
  let raw := converted k days
  ⟨min term raw, term - raw, raw - term⟩

def assess (k : Kind) (term : Nat) (l : Ledger) : Balance :=
  balance k term (eligible l).length

theorem conservation (k : Kind) (t n : Nat) :
    (balance k t n).applied + (balance k t n).remaining = t ∧
    (balance k t n).applied + (balance k t n).excess = converted k n := by
  simp only [balance]
  omega

theorem remaining_antitone (k : Kind) (t a b : Nat) (h : a ≤ b) :
    (balance k t b).remaining ≤ (balance k t a).remaining := by
  cases k <;> simp only [balance, converted] <;> omega

/-- 同一执行日和排除清单下，补录羁押日期不会增加余刑。 -/
theorem additional_dates (k : Kind) (t : Nat) (l : Ledger) (more : List Day) :
    (assess k t { l with custody := l.custody ++ more }).remaining ≤
      (assess k t l).remaining := by
  apply remaining_antitone
  apply (eligible_nodup l).length_le_of_subset
  intro d hd
  simp only [eligible_iff, List.mem_append] at *
  exact ⟨Or.inl hd.1, hd.2⟩

/-- 任意重排或重复登记均不改变核算结果。 -/
theorem same_dates (k : Kind) (t : Nat) (l : Ledger) (xs : List Day)
    (h : ∀ d, d ∈ xs ↔ d ∈ l.custody) :
    assess k t { l with custody := xs } = assess k t l := by
  unfold assess
  apply congrArg (balance k t)
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (eligible_nodup _) (eligible_nodup _)).mpr
  intro d
  simp only [eligible_iff, h]

theorem thresholds (k : Kind) (t n : Nat) :
    ((balance k t n).remaining = 0 ↔ (if k = .control then (t + 1) / 2 else t) ≤ n) ∧
    (0 < (balance k t n).excess ↔ (if k = .control then t / 2 else t) < n) := by
  cases k <;> simp [balance, converted] <;> omega

theorem zero_custody (k : Kind) (t : Nat) : balance k t 0 = ⟨0, t, 0⟩ := by
  cases k <;> simp [balance, converted]

theorem zero_term (k : Kind) (n : Nat) :
    balance k 0 n = ⟨0, 0, converted k n⟩ := by simp [balance]

theorem worked_examples :
    balance .control 120 61 = ⟨120, 0, 2⟩ ∧
    balance .detention 120 61 = ⟨61, 59, 0⟩ ∧
    balance .fixed 365 61 = ⟨61, 304, 0⟩ := by decide

end CnLaw.Semantics.CriminalCustodyCredit
