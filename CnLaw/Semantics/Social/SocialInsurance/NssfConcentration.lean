import CnLaw.Kernel.DatedReference

/-! 《全国社会保障基金境内投资管理办法》（两部令第117号）第19、59条。
https://tfs.mof.gov.cn/caizhengbuling/202612/t20261207_4006050.htm
一名受托管理人、一个标的。企业仅发行一种同质证券，各份取得成本相同。
-/
namespace CnLaw.Semantics.NssfConcentration
open DatedReference

def article19 : Window :=
  ⟨⟨"全国社会保障基金境内投资管理办法（第117号）", 19, 0, 1⟩, 20270101, none⟩

inductive TargetKind where
  | soleSecurity
  | otherFund
  | ownFund (writtenRecognition : Bool)
  deriving DecidableEq, Repr

structure Mandate where
  kind : TargetKind
  issued : Nat
  unitCostFen : Nat
  managedAssetsFen : Nat
  deriving Repr

/-- One entry per portfolio, including zero positions. -/
structure Checks where
  managerIssue : Bool
  managerAssets : Bool
  portfolios : Bool
  recognitionSatisfied : Bool
  deriving DecidableEq, Repr

def recognition : TargetKind → Bool
  | .ownFund written => written
  | _ => true

def checks (m : Mandate) (xs : List Nat) : Checks :=
  ⟨decide (10 * xs.sum ≤ m.issued),
   decide (10 * (xs.sum * m.unitCostFen) ≤ m.managedAssetsFen),
   xs.all (fun n => decide (20 * n ≤ m.issued)),
   recognition m.kind⟩

inductive Result where
  | beforeCommencement
  | invalidSnapshot
  | assessed (report : Checks)
  deriving DecidableEq, Repr

def assess (d : Day) (m : Mandate) (xs : List Nat) : Result :=
  if !article19.covers article19.target d then .beforeCommencement
  else if xs.sum = 0 ∨ m.issued = 0 ∨ m.unitCostFen = 0 ∨ m.managedAssetsFen = 0 ∨
      m.issued < xs.sum then .invalidSnapshot
  else .assessed (checks m xs)

theorem before_iff (d : Day) (m : Mandate) (xs : List Nat) :
    assess d m xs = .beforeCommencement ↔ d < 20270101 := by
  simp only [assess, article19, Window.covers]
  split <;> simp_all <;> grind

theorem invalid_iff (d : Day) (m : Mandate) (xs : List Nat) :
    assess d m xs = .invalidSnapshot ↔ 20270101 ≤ d ∧
      (xs.sum = 0 ∨ m.issued = 0 ∨ m.unitCostFen = 0 ∨ m.managedAssetsFen = 0 ∨
        m.issued < xs.sum) := by
  simp only [assess, article19, Window.covers]
  split <;> simp_all <;> grind

theorem assessed_iff (d : Day) (m : Mandate) (xs : List Nat) (r : Checks) :
    assess d m xs = .assessed r ↔ 20270101 ≤ d ∧ 0 < xs.sum ∧ 0 < m.issued ∧
      0 < m.unitCostFen ∧ 0 < m.managedAssetsFen ∧ xs.sum ≤ m.issued ∧ checks m xs = r := by
  simp only [assess, article19, Window.covers]
  split <;> simp_all <;> grind

theorem all_checks_iff (m : Mandate) (xs : List Nat) :
    checks m xs = ⟨true, true, true, true⟩ ↔
      10 * xs.sum ≤ m.issued ∧ 10 * (xs.sum * m.unitCostFen) ≤ m.managedAssetsFen ∧
      (∀ n ∈ xs, 20 * n ≤ m.issued) ∧ m.kind ≠ .ownFund false := by
  cases m with
  | mk k i c a =>
    cases k <;> simp [checks, recognition, List.all_eq_true]

/-- Every feasible transfer away from a compliant donor preserves both
manager tests. The recipient alone determines whether all checks still pass. -/
theorem transfer (d : Day) (m : Mandate) (a b k : Nat) (rest : List Nat)
    (start : assess d m (a :: b :: rest) = .assessed ⟨true, true, true, true⟩)
    (available : k ≤ b) :
    assess d m ((a + k) :: (b - k) :: rest) =
      .assessed ⟨true, true, decide (20 * (a + k) ≤ m.issued), true⟩ := by
  have total : ((a + k) :: (b - k) :: rest).sum = (a :: b :: rest).sum := by
    simp only [List.sum_cons]
    omega
  obtain ⟨hd, hx, hi, hc, ha, hs, hr⟩ := (assessed_iff ..).mp start
  refine (assessed_iff ..).mpr ⟨hd, total.symm ▸ hx, hi, hc, ha, total.symm ▸ hs, ?_⟩
  simp only [checks, Checks.mk.injEq] at hr ⊢
  obtain ⟨h₁, h₂, hp, hw⟩ := hr
  rw [total]
  refine ⟨h₁, h₂, ?_, hw⟩
  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
  have donor : 20 * (b - k) ≤ m.issued := by omega
  simp [List.all_cons, donor, hp.2.2]

example : assess 20270101 ⟨.soleSecurity, 1000000000, 100, 125000000000⟩
    [50000000, 50000000] = .assessed ⟨true, true, true, true⟩ := by decide

example : assess 20270101 ⟨.soleSecurity, 1000000000, 100, 125000000000⟩
    [50000001, 49999999] = .assessed ⟨true, true, false, true⟩ := by decide

/-- With two portfolios, the per-portfolio bound implies the issue bound.
At full manager capacity both allocations must be identical. -/
theorem two_portfolios (m : Mandate) (a b : Nat)
    (h : (checks m [a, b]).portfolios = true) :
    (checks m [a, b]).managerIssue = true ∧
    (10 * (a + b) = m.issued → a = b) := by
  simp [checks] at h
  constructor
  · apply decide_eq_true
    simp [List.sum_cons]
    omega
  · omega

example : assess 20270101 ⟨.soleSecurity, 100, 100, 20000⟩ [5, 5, 1] =
    .assessed ⟨false, true, true, true⟩ := by decide

example : assess 20270101 ⟨.otherFund, 100, 100, 9999⟩ [5, 5] =
    .assessed ⟨true, false, true, true⟩ := by decide

example : assess 20270101 ⟨.ownFund false, 100, 100, 10000⟩ [5, 5] =
    .assessed ⟨true, true, true, false⟩ := by decide

end CnLaw.Semantics.NssfConcentration
