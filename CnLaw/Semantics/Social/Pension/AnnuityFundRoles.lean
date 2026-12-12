import Std

/-! 《企业年金基金管理办法》（2015 年修订）第 5–6 条，同一计划的机构核验。
主体编号跨角色统一。输入为完整名册，重复记录不新增主体。 -/
namespace CnLaw.Semantics.AnnuityFundRoles

def exactlyOne : List Nat → Bool
  | [] => false
  | x :: xs => xs.all (· == x)

theorem missing : exactlyOne [] = false := rfl

theorem one_iff (x : Nat) (xs : List Nat) :
    exactlyOne (x :: xs) = true ↔ ∀ y ∈ xs, y = x := by
  simp [exactlyOne]

theorem extra_party (x y : Nat) (xs : List Nat) (hy : y ∈ xs) (hne : y ≠ x) :
    exactlyOne (x :: xs) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => hne ((one_iff x xs).mp h y hy)

def overlaps (xs ys : List Nat) : Bool := xs.any (ys.contains ·)

theorem overlap_iff (xs ys : List Nat) :
    overlaps xs ys = true ↔ ∃ x ∈ xs, x ∈ ys := by
  simp [overlaps]

inductive TrusteeForm where
  | council (foundingEnterprise : Nat)
  | corporate (accountQualified investmentQualified : Bool)

structure Plan where
  trustees : List Nat
  accounts : List Nat
  custodians : List Nat
  investors : List Nat
  form : TrusteeForm

def counts (p : Plan) : Bool :=
  exactlyOne p.trustees && exactlyOne p.accounts && exactlyOne p.custodians

theorem counts_iff (p : Plan) :
    counts p = true ↔ exactlyOne p.trustees = true ∧ exactlyOne p.accounts = true ∧
      exactlyOne p.custodians = true := by
  simp [counts, and_assoc]

/-- Art. 6(1), institutional prohibitions only. -/
def conflict (p : Plan) : Bool :=
  overlaps p.custodians p.trustees || overlaps p.custodians p.investors ||
    match p.form with
    | .council e => p.custodians.contains e
    | .corporate _ _ => false

theorem conflict_iff (p : Plan) :
    conflict p = true ↔ (∃ c ∈ p.custodians, c ∈ p.trustees) ∨
      (∃ c ∈ p.custodians, c ∈ p.investors) ∨
      (∃ e ∈ p.custodians, p.form = .council e) := by
  cases h : p.form <;> simp [conflict, h, overlap_iff, or_assoc]

theorem custodian_invests (p : Plan) (c : Nat)
    (hc : c ∈ p.custodians) (hi : c ∈ p.investors) : conflict p = true :=
  (conflict_iff p).mpr (.inr (.inl ⟨c, hc, hi⟩))

/-- Art. 6(2) support for each additional role, independent of Art. 7 controls. -/
def rolesSupported (p : Plan) : Bool :=
  let (a, i) := match p.form with
    | .council _ => (false, false)
    | .corporate a i => (a, i)
  (!overlaps p.trustees p.accounts || a) && (!overlaps p.trustees p.investors || i)

theorem supported_iff (p : Plan) :
    rolesSupported p = true ↔
      ((∃ t ∈ p.trustees, t ∈ p.accounts) → ∃ i, p.form = .corporate true i) ∧
      ((∃ t ∈ p.trustees, t ∈ p.investors) → ∃ a, p.form = .corporate a true) := by
  rw [← overlap_iff, ← overlap_iff]
  cases h : p.form with
  | council => simp [rolesSupported, h]
  | corporate a i => cases a <;> cases i <;> simp [rolesSupported, h]

def passes (p : Plan) : Bool := counts p && !conflict p && rolesSupported p

theorem passes_iff (p : Plan) :
    passes p = true ↔ counts p = true ∧ conflict p = false ∧ rolesSupported p = true := by
  simp [passes, and_assoc]

theorem qualified_investor (t a c : Nat) (rest : List Nat)
    (hta : t ≠ a) (hct : c ≠ t) (hc : c ∉ rest) :
    passes ⟨[t], [a], [c], t :: rest, .corporate false true⟩ = true := by
  simp [passes, counts, exactlyOne, conflict, rolesSupported, overlaps, hta, hct, hc]

def examplePlan : Plan := ⟨[1], [2], [3], [4, 3], .corporate false false⟩

example : counts examplePlan = true ∧ conflict examplePlan = true ∧ passes examplePlan = false := by
  decide

end CnLaw.Semantics.AnnuityFundRoles
