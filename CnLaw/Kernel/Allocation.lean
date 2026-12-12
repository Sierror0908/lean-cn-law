/-!
# CnLaw.Kernel.Allocation — Generic Exact Rational, Pro-Rata & Priority Waterfall Kernel

Pure, law-agnostic kernel primitives (zero external dependencies) for exact quantitative
distribution without floating-point drift:
1. **Exact non-negative rationals (`ExactRat`) & integer ceiling division (`ceilDiv`)**:
   positive-denominator invariant, cross-multiplication equivalence and total preorder,
   exact arithmetic (`add`, `mul`, `subClamped`, `divNat`, fail-closed `div?`), canonical
   `gcd` reduction (with coprimality, idempotence, and canonicality), exact `floor`/`ceil`
   (with invariance under equivalence), and same-denominator list-sum collapse;
2. **Pro-rata proportional distribution**:
   - `splitProRataExact`: uncapped proportional split of a `pool` across positive-sum weights
     (fail-closed to `none` iff `sumNat weights = 0`), with exact sum conservation, equal-weight
     symmetry, weight monotonicity, and proportionality;
   - `payProRataExact`: claim-capped proportional payout returning `(payouts, surplus)` with
     universal conservation `(∑ payouts) + surplus ≡ pool`, per-claim cap `payout ≤ claim`,
     full payout when sufficient, pool/claim monotonicity, and strict proportional fairness;
   - `payProRataFloor`: integer-unit (e.g. smallest currency unit) floor payout with proved
     no-overpayment, no-overdistribution, exact agreement with `ExactRat.floor` of
     `payProRataExact`, pool/claim monotonicity, exact full payout when sufficient, and tight
     rounding-dust bound `paid - ∑ floorPayouts < claims.length` (when `claims ≠ []`);
3. **Multi-tier priority waterfall (`waterfallTiers` & `waterfallDetailed`)**:
   - Aggregate tier waterfall with proved conservation, per-tier cap, arbitrary-index
     `(i < j)` strict priority isolation (and contrapositive paid-implies-senior-full),
     pool monotonicity, and suffix independence;
   - Two-level detailed waterfall pairing ordered priority tiers with within-tier exact
     rational pro-rata distribution, proving global exact conservation, exact tier-sum
     agreement with `waterfallTiers`, per-claimant cap, cross-tier strict priority isolation
     (both direct and contrapositive), within-tier proportionality, pool monotonicity, suffix
     independence, and full payout when total assets suffice.
-/

namespace CnLaw.Allocation

/-! ## 1. Exact Non-Negative Rationals (`ExactRat`) & `ceilDiv` -/

/-- Exact non-negative rational number `num / den` with proved positive denominator. -/
structure ExactRat where
  num : Nat
  den : Nat
  denPos : 0 < den
  deriving Repr

/-- Exact integer ceiling division `⌈a / b⌉` (`0` when `b = 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

/-- Exact minimality of `ceilDiv`: for `0 < b`, `ceilDiv a b` is the least natural `q`
satisfying `a ≤ b * q`. -/
theorem ceilDiv_spec {a b : Nat} (hb : 0 < b) :
    a ≤ b * ceilDiv a b ∧ (0 < ceilDiv a b → b * (ceilDiv a b - 1) < a) := by
  have hne : (b == 0) = false := by
    cases h : (b == 0)
    · rfl
    · simp only [beq_iff_eq] at h; omega
  unfold ceilDiv
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  constructor
  · omega
  · intro hpos
    have hmul : b * ((a + b - 1) / b - 1) + b = b * ((a + b - 1) / b) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : b ≤ b * ((a + b - 1) / b) := by
        calc b = b * 1 := (Nat.mul_one b).symm
          _ ≤ b * ((a + b - 1) / b) := Nat.mul_le_mul_left b hpos
      omega
    omega

/-- `ceilDiv a b = 0` iff `a = 0` (when `0 < b`). -/
theorem ceilDiv_eq_zero_iff {a b : Nat} (hb : 0 < b) :
    ceilDiv a b = 0 ↔ a = 0 := by
  have ⟨h1, h2⟩ := ceilDiv_spec (a := a) hb
  constructor
  · intro hz; rw [hz] at h1; omega
  · intro ha
    by_cases hq : 0 < ceilDiv a b
    · have := h2 hq; omega
    · omega

/-- Galois connection for `ceilDiv`: for `0 < b`, `ceilDiv a b ≤ q ↔ a ≤ b * q`. -/
theorem ceilDiv_le_iff {a b q : Nat} (hb : 0 < b) :
    ceilDiv a b ≤ q ↔ a ≤ b * q := by
  have ⟨h1, h2⟩ := ceilDiv_spec (a := a) hb
  constructor
  · intro hle
    exact Nat.le_trans h1 (Nat.mul_le_mul_left b hle)
  · intro hle
    by_cases h : ceilDiv a b ≤ q
    · exact h
    · have hgt : q < ceilDiv a b := Nat.lt_of_not_ge h
      have hpos : 0 < ceilDiv a b := by omega
      have hlt : b * (ceilDiv a b - 1) < a := h2 hpos
      have hqle : q ≤ ceilDiv a b - 1 := by omega
      have hmul : b * q ≤ b * (ceilDiv a b - 1) := Nat.mul_le_mul_left b hqle
      omega

/-- List sum of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_map_mul_left (k : Nat) (xs : List Nat) :
    sumNat (xs.map (fun x => k * x)) = k * sumNat xs := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.mul_add]

namespace ExactRat

def zero : ExactRat := ⟨0, 1, by omega⟩
def one : ExactRat := ⟨1, 1, by omega⟩
def ofNat (n : Nat) : ExactRat := ⟨n, 1, by omega⟩

instance : Inhabited ExactRat := ⟨zero⟩

/-- Cross-multiplication mathematical equivalence (`a.num / a.den = b.num / b.den`). -/
def eqv (a b : ExactRat) : Prop :=
  a.num * b.den = b.num * a.den

instance : DecidableRel eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

/-- Cross-multiplication non-strict order (`a ≤ b`). -/
def le (a b : ExactRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

/-- Cross-multiplication strict order (`a < b`). -/
def lt (a b : ExactRat) : Prop :=
  a.num * b.den < b.num * a.den

instance : DecidableRel lt := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def add (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def mul (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Clamped non-negative subtraction `max(0, a - b)`. -/
def subClamped (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def divNat (a : ExactRat) (n : Nat) (hn : 0 < n) : ExactRat :=
  ⟨a.num, a.den * n, Nat.mul_pos a.denPos hn⟩

/-- Fail-closed exact division (`none` when `b.num = 0`). -/
def div? (a b : ExactRat) : Option ExactRat :=
  if h : 0 < b.num then
    some ⟨a.num * b.den, a.den * b.num, Nat.mul_pos a.denPos h⟩
  else
    none

/-- Canonical lowest-terms reduction via `Nat.gcd`. -/
def reduce (a : ExactRat) : ExactRat :=
  let g := Nat.gcd a.num a.den
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right a.num a.denPos
  have hdenDiv : g ∣ a.den := Nat.gcd_dvd_right a.num a.den
  have hdenPos : 0 < a.den / g := by
    have hle : g ≤ a.den := Nat.le_of_dvd a.denPos hdenDiv
    exact Nat.div_pos hle hgPos
  ⟨a.num / g, a.den / g, hdenPos⟩

def floor (a : ExactRat) : Nat :=
  a.num / a.den

def ceil (a : ExactRat) : Nat :=
  ceilDiv a.num a.den

def sum : List ExactRat → ExactRat
  | [] => zero
  | x :: xs => x.add (sum xs)

/-! ### Algebraic & Order Theorems for `ExactRat` -/

theorem eqv_refl (a : ExactRat) : eqv a a := rfl

theorem eqv_symm {a b : ExactRat} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : ExactRat} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.denPos hmul

theorem le_refl (a : ExactRat) : le a a := Nat.le_refl _

theorem le_trans {a b c : ExactRat} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have hmid : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  have hleft : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
  have hright : (c.num * a.den) * b.den = (c.num * b.den) * a.den := Nat.mul_right_comm _ _ _
  have hcomb : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by omega
  exact Nat.le_of_mul_le_mul_right hcomb b.denPos

theorem le_antisymm_eqv {a b : ExactRat} (hab : le a b) (hba : le b a) : eqv a b :=
  Nat.le_antisymm hab hba

theorem le_total (a b : ExactRat) : le a b ∨ le b a :=
  Nat.le_total (a.num * b.den) (b.num * a.den)

theorem le_of_eqv_left {a a' b : ExactRat} (h : eqv a a') : le a b ↔ le a' b :=
  ⟨fun hab => le_trans (Nat.le_of_eq h.symm) hab, fun ha'b => le_trans (Nat.le_of_eq h) ha'b⟩

theorem le_of_eqv_right {a b b' : ExactRat} (h : eqv b b') : le a b ↔ le a b' :=
  ⟨fun hab => le_trans hab (Nat.le_of_eq h), fun hab' => le_trans hab' (Nat.le_of_eq h.symm)⟩

theorem lt_iff_le_not_le (a b : ExactRat) : lt a b ↔ le a b ∧ ¬ le b a := by
  unfold lt le; omega

theorem lt_irrefl (a : ExactRat) : ¬ lt a a := by
  unfold lt; omega

theorem lt_trans {a b c : ExactRat} (hab : lt a b) (hbc : lt b c) : lt a c := by
  unfold lt at *
  have h1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Nat.mul_lt_mul_of_pos_right hab c.denPos
  have h2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Nat.mul_lt_mul_of_pos_right hbc a.denPos
  have hmid : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  have hleft : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
  have hright : (c.num * a.den) * b.den = (c.num * b.den) * a.den := Nat.mul_right_comm _ _ _
  have hcomb : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by omega
  exact Nat.lt_of_mul_lt_mul_right hcomb

theorem lt_of_eqv_left {a a' b : ExactRat} (h : eqv a a') : lt a b ↔ lt a' b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, le_of_eqv_left h, le_of_eqv_right h]

theorem lt_of_eqv_right {a b b' : ExactRat} (h : eqv b b') : lt a b ↔ lt a b' := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, le_of_eqv_right h, le_of_eqv_left h]

theorem add_comm_eqv (a b : ExactRat) : eqv (a.add b) (b.add a) := by
  unfold eqv add
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]

theorem add_assoc_eqv (a b c : ExactRat) : eqv ((a.add b).add c) (a.add (b.add c)) := by
  unfold eqv add
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

theorem zero_add_eqv (a : ExactRat) : eqv (zero.add a) a := by
  unfold eqv add zero
  simp

theorem add_zero_eqv (a : ExactRat) : eqv (a.add zero) a := by
  unfold eqv add zero
  simp

theorem add_eqv_add {a₁ a₂ b₁ b₂ : ExactRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (a₁.add b₁) (a₂.add b₂) := by
  unfold eqv add at *
  calc
    (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * b₁.den * b₂.den + (b₁.num * b₂.den) * a₁.den * a₂.den := by
            rw [Nat.add_mul]; congr 1 <;> ac_rfl
    _ = (a₂.num * a₁.den) * b₁.den * b₂.den + (b₂.num * b₁.den) * a₁.den * a₂.den := by
            rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
            rw [Nat.add_mul]; congr 1 <;> ac_rfl

theorem mul_comm_eqv (a b : ExactRat) : eqv (a.mul b) (b.mul a) := by
  unfold eqv mul
  dsimp only
  ac_rfl

theorem mul_assoc_eqv (a b c : ExactRat) : eqv ((a.mul b).mul c) (a.mul (b.mul c)) := by
  unfold eqv mul
  dsimp only
  ac_rfl

theorem mul_eqv_mul {a₁ a₂ b₁ b₂ : ExactRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (a₁.mul b₁) (a₂.mul b₂) := by
  unfold eqv mul at *
  calc
    (a₁.num * b₁.num) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl

theorem mul_one_eqv (a : ExactRat) : eqv (a.mul one) a := by
  unfold eqv mul one; simp

theorem one_mul_eqv (a : ExactRat) : eqv (one.mul a) a := by
  unfold eqv mul one; simp

theorem mul_zero_eqv (a : ExactRat) : eqv (a.mul zero) zero := by
  unfold eqv mul zero; simp

theorem mul_add_eqv (a b c : ExactRat) : eqv (a.mul (b.add c)) ((a.mul b).add (a.mul c)) := by
  unfold eqv mul add
  dsimp only
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  congr 1 <;> ac_rfl

theorem subClamped_eq_zero_of_le {a b : ExactRat} (h : le a b) :
    eqv (subClamped a b) zero := by
  unfold eqv subClamped zero le at *
  dsimp only
  have hz : a.num * b.den - b.num * a.den = 0 := Nat.sub_eq_zero_of_le h
  simp [hz]

theorem subClamped_add_eqv_of_le {a b : ExactRat} (h : le b a) :
    eqv ((subClamped a b).add b) a := by
  unfold eqv add subClamped le at *
  dsimp only
  have hsub : (a.num * b.den - b.num * a.den) * b.den + b.num * (a.den * b.den) =
      a.num * (b.den * b.den) := by
    have hmul : b.num * (a.den * b.den) = (b.num * a.den) * b.den := by ac_rfl
    rw [hmul, ← Nat.add_mul, Nat.sub_add_cancel h]
    ac_rfl
  calc
    ((a.num * b.den - b.num * a.den) * b.den + b.num * (a.den * b.den)) * a.den
        = (a.num * (b.den * b.den)) * a.den := by rw [hsub]
    _ = a.num * (a.den * b.den * b.den) := by ac_rfl

theorem subClamped_le_left (a b : ExactRat) : le (subClamped a b) a := by
  unfold le subClamped
  dsimp only
  have h1 : a.num * b.den - b.num * a.den ≤ a.num * b.den := Nat.sub_le _ _
  have h2 : (a.num * b.den - b.num * a.den) * a.den ≤ (a.num * b.den) * a.den :=
    Nat.mul_le_mul_right a.den h1
  have hr : a.num * (a.den * b.den) = (a.num * b.den) * a.den := by ac_rfl
  omega

theorem subClamped_congr {a₁ a₂ b₁ b₂ : ExactRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (subClamped a₁ b₁) (subClamped a₂ b₂) := by
  unfold eqv subClamped at *
  dsimp only
  rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
    calc a₁.num * b₁.den * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
      _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
  have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
    calc b₁.num * a₁.den * (a₂.den * b₂.den)
        = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
      _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
      _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
  rw [h1, h2]

theorem divNat_mul_eqv (a : ExactRat) (n : Nat) (hn : 0 < n) :
    eqv ((a.divNat n hn).mul (ofNat n)) a := by
  unfold eqv mul divNat ofNat
  dsimp only
  ac_rfl

theorem divNat_congr {a b : ExactRat} (h : eqv a b) (n : Nat) (hn : 0 < n) :
    eqv (a.divNat n hn) (b.divNat n hn) := by
  unfold eqv divNat at *
  dsimp only
  calc a.num * (b.den * n) = (a.num * b.den) * n := by ac_rfl
    _ = (b.num * a.den) * n := by rw [h]
    _ = b.num * (a.den * n) := by ac_rfl

theorem reduce_eqv (a : ExactRat) : eqv a.reduce a := by
  unfold eqv reduce
  dsimp only
  let g := Nat.gcd a.num a.den
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right a.num a.denPos
  have h1 : a.num / g * g = a.num := Nat.div_mul_cancel (Nat.gcd_dvd_left a.num a.den)
  have h2 : a.den / g * g = a.den := Nat.div_mul_cancel (Nat.gcd_dvd_right a.num a.den)
  have hmul : (a.num / g * a.den) * g = (a.num * (a.den / g)) * g := by
    calc
      (a.num / g * a.den) * g = (a.num / g * g) * a.den := by ac_rfl
      _ = a.num * a.den := by rw [h1]
      _ = a.num * (a.den / g * g) := by rw [h2]
      _ = (a.num * (a.den / g)) * g := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hgPos hmul

theorem reduce_coprime (a : ExactRat) : Nat.gcd a.reduce.num a.reduce.den = 1 := by
  unfold reduce
  dsimp only
  let g := Nat.gcd a.num a.den
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right a.num a.denPos
  let k := Nat.gcd (a.num / g) (a.den / g)
  have hkPos : 0 < k := Nat.gcd_pos_of_pos_right _ (by
    have hle : g ≤ a.den := Nat.le_of_dvd a.denPos (Nat.gcd_dvd_right a.num a.den)
    exact Nat.div_pos hle hgPos)
  have hka : k * g ∣ a.num := by
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left (a.num / g) (a.den / g)
    refine ⟨m, ?_⟩
    calc a.num = a.num / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a.num a.den)).symm
      _ = (k * m) * g := by rw [hm]
      _ = k * g * m := by ac_rfl
  have hkb : k * g ∣ a.den := by
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right (a.num / g) (a.den / g)
    refine ⟨m, ?_⟩
    calc a.den = a.den / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a.num a.den)).symm
      _ = (k * m) * g := by rw [hm]
      _ = k * g * m := by ac_rfl
  have hkg : k * g ∣ g := Nat.dvd_gcd hka hkb
  have hle : k * g ≤ g := Nat.le_of_dvd hgPos hkg
  have hk1 : k ≤ 1 := by
    have hmul : k * g ≤ 1 * g := by simpa using hle
    exact Nat.le_of_mul_le_mul_right hmul hgPos
  exact Nat.le_antisymm hk1 hkPos

theorem reduce_idem (a : ExactRat) : a.reduce.reduce = a.reduce := by
  have hc : Nat.gcd a.reduce.num a.reduce.den = 1 := reduce_coprime a
  cases hr : a.reduce with
  | mk n d hd =>
    rw [hr] at hc
    unfold reduce
    simp [hc]

theorem reduce_eq_iff_eqv (a b : ExactRat) : a.reduce = b.reduce ↔ eqv a b := by
  constructor
  · intro h
    exact eqv_trans (eqv_symm (reduce_eqv a)) (h ▸ reduce_eqv b)
  · intro hab
    have hred : eqv a.reduce b.reduce :=
      eqv_trans (reduce_eqv a) (eqv_trans hab (eqv_symm (reduce_eqv b)))
    have hca : Nat.Coprime a.reduce.den a.reduce.num := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact reduce_coprime a
    have hcb : Nat.Coprime b.reduce.den b.reduce.num := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact reduce_coprime b
    have hdvd1 : a.reduce.den ∣ b.reduce.den := by
      have hmul : a.reduce.den ∣ a.reduce.num * b.reduce.den := by
        rw [hred]
        exact Nat.dvd_mul_left a.reduce.den b.reduce.num
      exact hca.dvd_of_dvd_mul_left hmul
    have hdvd2 : b.reduce.den ∣ a.reduce.den := by
      have hmul : b.reduce.den ∣ b.reduce.num * a.reduce.den := by
        rw [← hred]
        exact Nat.dvd_mul_left b.reduce.den a.reduce.num
      exact hcb.dvd_of_dvd_mul_left hmul
    have hden : a.reduce.den = b.reduce.den := Nat.dvd_antisymm hdvd1 hdvd2
    have hnum : a.reduce.num = b.reduce.num := by
      unfold eqv at hred
      rw [hden] at hred
      exact Nat.eq_of_mul_eq_mul_right b.reduce.denPos hred
    cases ha' : a.reduce with
    | mk n1 d1 hd1 =>
      cases hb' : b.reduce with
      | mk n2 d2 hd2 =>
        rw [ha', hb'] at hden hnum
        dsimp only at hden hnum
        subst hden hnum
        rfl

theorem div?_eq_none_iff (a b : ExactRat) : div? a b = none ↔ b.num = 0 := by
  unfold div?
  split
  · rename_i hpos
    constructor
    · intro h; cases h
    · intro h; omega
  · rename_i hneg
    constructor
    · intro _; omega
    · intro _; rfl

theorem div?_zero_none {a b : ExactRat} (hz : b.num = 0) :
    div? a b = none :=
  (div?_eq_none_iff a b).mpr hz

theorem div?_some_mul_eqv {a b q : ExactRat} (h : div? a b = some q) :
    eqv (q.mul b) a := by
  unfold div? at h
  split at h
  · cases h
    unfold eqv mul
    dsimp only
    ac_rfl
  · cases h

theorem floor_le_exact_le_ceil (a : ExactRat) :
    le (ofNat a.floor) a ∧ le a (ofNat a.ceil) := by
  constructor
  · unfold le ofNat floor
    dsimp only
    rw [Nat.mul_one]
    exact Nat.div_mul_le_self a.num a.den
  · unfold le ofNat ceil
    dsimp only
    rw [Nat.mul_one, Nat.mul_comm]
    exact (ceilDiv_spec a.denPos).1

theorem floor_congr {a b : ExactRat} (h : eqv a b) : a.floor = b.floor := by
  unfold eqv at h
  unfold floor
  have ha1 : a.num / a.den * a.den ≤ a.num := Nat.div_mul_le_self a.num a.den
  have ha2 : a.num < (a.num / a.den + 1) * a.den := by
    have hdm := Nat.div_add_mod a.num a.den
    have hmod := Nat.mod_lt a.num a.denPos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a.num / a.den) a.den]
    omega
  have hb1 : b.num / b.den * b.den ≤ b.num := Nat.div_mul_le_self b.num b.den
  have hb2 : b.num < (b.num / b.den + 1) * b.den := by
    have hdm := Nat.div_add_mod b.num b.den
    have hmod := Nat.mod_lt b.num b.denPos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (b.num / b.den) b.den]
    omega
  have hle1 : a.num / a.den < b.num / b.den + 1 := by
    have hmul : (a.num / a.den) * (a.den * b.den) < (b.num / b.den + 1) * (a.den * b.den) := by
      calc (a.num / a.den) * (a.den * b.den)
          = (a.num / a.den * a.den) * b.den := by ac_rfl
        _ ≤ a.num * b.den := Nat.mul_le_mul_right b.den ha1
        _ = b.num * a.den := h
        _ < ((b.num / b.den + 1) * b.den) * a.den := Nat.mul_lt_mul_of_pos_right hb2 a.denPos
        _ = (b.num / b.den + 1) * (a.den * b.den) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hle2 : b.num / b.den < a.num / a.den + 1 := by
    have hmul : (b.num / b.den) * (a.den * b.den) < (a.num / a.den + 1) * (a.den * b.den) := by
      calc (b.num / b.den) * (a.den * b.den)
          = (b.num / b.den * b.den) * a.den := by ac_rfl
        _ ≤ b.num * a.den := Nat.mul_le_mul_right a.den hb1
        _ = a.num * b.den := h.symm
        _ < ((a.num / a.den + 1) * a.den) * b.den := Nat.mul_lt_mul_of_pos_right ha2 b.denPos
        _ = (a.num / a.den + 1) * (a.den * b.den) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right hmul
  omega

theorem ceil_congr {a b : ExactRat} (h : eqv a b) : a.ceil = b.ceil := by
  unfold eqv at h
  unfold ceil
  have hiff : ∀ q : Nat, ceilDiv a.num a.den ≤ q ↔ ceilDiv b.num b.den ≤ q := by
    intro q
    rw [ceilDiv_le_iff a.denPos, ceilDiv_le_iff b.denPos]
    constructor
    · intro hle
      have hmul : b.num * a.den ≤ (b.den * q) * a.den := by
        calc b.num * a.den = a.num * b.den := h.symm
          _ ≤ (a.den * q) * b.den := Nat.mul_le_mul_right b.den hle
          _ = (b.den * q) * a.den := by ac_rfl
      exact Nat.le_of_mul_le_mul_right hmul a.denPos
    · intro hle
      have hmul : a.num * b.den ≤ (a.den * q) * b.den := by
        calc a.num * b.den = b.num * a.den := h
          _ ≤ (b.den * q) * a.den := Nat.mul_le_mul_right a.den hle
          _ = (a.den * q) * b.den := by ac_rfl
      exact Nat.le_of_mul_le_mul_right hmul b.denPos
  exact Nat.le_antisymm
    ((hiff (ceilDiv b.num b.den)).mpr (Nat.le_refl _))
    ((hiff (ceilDiv a.num a.den)).mp (Nat.le_refl _))

theorem floor_le_ceil (a : ExactRat) : a.floor ≤ a.ceil := by
  have ⟨h1, h2⟩ := floor_le_exact_le_ceil a
  have h := le_trans h1 h2
  unfold le ofNat at h
  dsimp only at h
  omega

theorem ceil_le_floor_succ (a : ExactRat) : a.ceil ≤ a.floor + 1 := by
  unfold ceil floor
  apply (ceilDiv_le_iff a.denPos).mpr
  have hdm := Nat.div_add_mod a.num a.den
  have hmod := Nat.mod_lt a.num a.denPos
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem sum_append_eqv (xs ys : List ExactRat) :
    eqv (sum (xs ++ ys)) ((sum xs).add (sum ys)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sum]
    exact eqv_symm (zero_add_eqv (sum ys))
  | cons x xs ih =>
    simp only [List.cons_append, sum]
    exact eqv_trans (add_eqv_add (eqv_refl x) ih) (eqv_symm (add_assoc_eqv x (sum xs) (sum ys)))

theorem sum_map_same_den (xs : List Nat) (d : Nat) (hd : 0 < d) :
    eqv (sum (xs.map (fun x => ⟨x, d, hd⟩))) ⟨sumNat xs, d, hd⟩ := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sum, sumNat, zero, eqv]
    simp
  | cons x xs ih =>
    simp only [List.map_cons, sum, sumNat]
    have hstep := add_eqv_add (eqv_refl ⟨x, d, hd⟩) ih
    have hmerge : eqv (ExactRat.add ⟨x, d, hd⟩ ⟨sumNat xs, d, hd⟩) ⟨x + sumNat xs, d, hd⟩ := by
      unfold eqv add
      dsimp only
      rw [← Nat.add_mul]
      ac_rfl
    exact eqv_trans hstep hmerge

theorem sum_zero_of_all_zero {xs : List ExactRat}
    (hall : ∀ x ∈ xs, eqv x zero) : eqv (sum xs) zero := by
  induction xs with
  | nil => exact eqv_refl zero
  | cons x xs ih =>
    simp only [sum]
    have hx := hall x List.mem_cons_self
    have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
    exact eqv_trans (add_eqv_add hx hxs) (zero_add_eqv zero)

end ExactRat

/-! ## 2. Pro-Rata Proportional Distribution (`ProRata`) -/

/-- Uncapped exact proportional split of `pool` across `weights`.
Fails closed to `none` when `sumNat weights = 0` (empty list or all-zero weights). -/
def splitProRataExact (pool : Nat) (weights : List Nat) : Option (List ExactRat) :=
  let total := sumNat weights
  if h : 0 < total then
    some (weights.map (fun w => ⟨pool * w, total, h⟩))
  else
    none

/-- Exact conservation for `splitProRataExact`: whenever `sumNat weights > 0`, the sum of
all exact rational shares equals `pool` identically. -/
theorem splitProRataExact_sum_conserved {pool : Nat} {weights : List Nat} {shares : List ExactRat}
    (h : splitProRataExact pool weights = some shares) :
    ExactRat.eqv (ExactRat.sum shares) (ExactRat.ofNat pool) := by
  unfold splitProRataExact at h
  dsimp only at h
  split at h
  · rename_i hpos
    cases h
    have hmap : weights.map (fun w => (⟨pool * w, sumNat weights, hpos⟩ : ExactRat)) =
        (weights.map (fun w => pool * w)).map (fun x => ⟨x, sumNat weights, hpos⟩) := by
      rw [List.map_map]; rfl
    rw [hmap]
    have hsum := ExactRat.sum_map_same_den (weights.map (fun w => pool * w)) (sumNat weights) hpos
    rw [sumNat_map_mul_left] at hsum
    have hcancel : ExactRat.eqv ⟨pool * sumNat weights, sumNat weights, hpos⟩ (ExactRat.ofNat pool) := by
      unfold ExactRat.eqv ExactRat.ofNat
      dsimp only
      omega
    exact ExactRat.eqv_trans hsum hcancel
  · cases h

/-- Zero total weight fails closed in `splitProRataExact`. -/
theorem splitProRataExact_eq_none_iff (pool : Nat) (weights : List Nat) :
    splitProRataExact pool weights = none ↔ sumNat weights = 0 := by
  unfold splitProRataExact
  dsimp only
  split
  · rename_i hpos
    constructor
    · intro h; cases h
    · intro h; omega
  · rename_i hneg
    constructor
    · intro _; omega
    · intro _; rfl

theorem splitProRataExact_zero_total_none {pool : Nat} {weights : List Nat}
    (hz : sumNat weights = 0) :
    splitProRataExact pool weights = none :=
  (splitProRataExact_eq_none_iff pool weights).mpr hz

theorem splitProRataExact_length {pool : Nat} {weights : List Nat} {shares : List ExactRat}
    (h : splitProRataExact pool weights = some shares) :
    shares.length = weights.length := by
  unfold splitProRataExact at h
  dsimp only at h
  split at h
  · cases h; simp
  · cases h

/-- Weight monotonicity for `splitProRataExact`: `weights[i] ≤ weights[j] → share[i] ≤ share[j]`. -/
theorem splitProRataExact_mono_weight {pool : Nat} {weights : List Nat} {shares : List ExactRat}
    (h : splitProRataExact pool weights = some shares)
    (i j : Nat) (hi : i < weights.length) (hj : j < weights.length)
    (hle : weights[i]'hi ≤ weights[j]'hj) :
    ExactRat.le (shares[i]'(by rw [splitProRataExact_length h]; exact hi))
      (shares[j]'(by rw [splitProRataExact_length h]; exact hj)) := by
  unfold splitProRataExact at h
  dsimp only at h
  split at h
  · cases h
    simp only [List.getElem_map, ExactRat.le]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left pool hle)
  · cases h

/-- Equal-weight symmetry for `splitProRataExact`: equal weights receive equivalent shares. -/
theorem splitProRataExact_equal_weight_symm {pool : Nat} {weights : List Nat} {shares : List ExactRat}
    (h : splitProRataExact pool weights = some shares)
    (i j : Nat) (hi : i < weights.length) (hj : j < weights.length)
    (heq : weights[i]'hi = weights[j]'hj) :
    ExactRat.eqv (shares[i]'(by rw [splitProRataExact_length h]; exact hi))
      (shares[j]'(by rw [splitProRataExact_length h]; exact hj)) :=
  ExactRat.le_antisymm_eqv
    (splitProRataExact_mono_weight h i j hi hj (Nat.le_of_eq heq))
    (splitProRataExact_mono_weight h j i hj hi (Nat.le_of_eq heq.symm))

/-- Strict proportional fairness for `splitProRataExact`:
`share[i] * weights[j] ≡ share[j] * weights[i]`. -/
theorem splitProRataExact_proportional {pool : Nat} {weights : List Nat} {shares : List ExactRat}
    (h : splitProRataExact pool weights = some shares)
    (i j : Nat) (hi : i < weights.length) (hj : j < weights.length) :
    ExactRat.eqv
      ((shares[i]'(by rw [splitProRataExact_length h]; exact hi)).mul (ExactRat.ofNat (weights[j]'hj)))
      ((shares[j]'(by rw [splitProRataExact_length h]; exact hj)).mul (ExactRat.ofNat (weights[i]'hi))) := by
  unfold splitProRataExact at h
  dsimp only at h
  split at h
  · cases h
    simp only [List.getElem_map, ExactRat.eqv, ExactRat.mul, ExactRat.ofNat]
    ac_rfl
  · cases h

/-- Result of claim-capped proportional payment across `claims`. -/
structure ProRataExactResult where
  payouts : List ExactRat
  surplus : Nat
  deriving Repr

/-- Claim-capped exact rational pro-rata payment of `pool` across `claims`:
- Distributes `paid = min pool (sumNat claims)` proportionally across `claims`, with
  `surplus = pool - paid`;
- When `sumNat claims = 0`, every claim is `0`, so every claimant receives `ExactRat.zero`
  and `surplus = pool`. -/
def payProRataExact (pool : Nat) (claims : List Nat) : ProRataExactResult :=
  let total := sumNat claims
  if h : 0 < total then
    let paid := min pool total
    {
      payouts := claims.map (fun c => ⟨paid * c, total, h⟩)
      surplus := pool - paid
    }
  else
    {
      payouts := claims.map (fun _ => ExactRat.zero)
      surplus := pool
    }

/-- Universal exact conservation for `payProRataExact`:
`(∑ payouts) + surplus ≡ pool` for ALL `pool` and ALL `claims` (including empty / all-zero). -/
theorem payProRataExact_conserved (pool : Nat) (claims : List Nat) :
    let res := payProRataExact pool claims
    ExactRat.eqv ((ExactRat.sum res.payouts).add (ExactRat.ofNat res.surplus))
      (ExactRat.ofNat pool) := by
  unfold payProRataExact
  dsimp only
  split
  · rename_i hpos
    dsimp only
    let paid := min pool (sumNat claims)
    have hmap : claims.map (fun c => (⟨paid * c, sumNat claims, hpos⟩ : ExactRat)) =
        (claims.map (fun c => paid * c)).map (fun x => ⟨x, sumNat claims, hpos⟩) := by
      rw [List.map_map]; rfl
    rw [hmap]
    have hsum := ExactRat.sum_map_same_den (claims.map (fun c => paid * c)) (sumNat claims) hpos
    rw [sumNat_map_mul_left] at hsum
    have hpaid : ExactRat.eqv ⟨paid * sumNat claims, sumNat claims, hpos⟩ (ExactRat.ofNat paid) := by
      unfold ExactRat.eqv ExactRat.ofNat; dsimp only; omega
    have hsumPaid := ExactRat.eqv_trans hsum hpaid
    have hadd := ExactRat.add_eqv_add hsumPaid (ExactRat.eqv_refl (ExactRat.ofNat (pool - paid)))
    have hcomb : ExactRat.eqv ((ExactRat.ofNat paid).add (ExactRat.ofNat (pool - paid)))
        (ExactRat.ofNat pool) := by
      unfold ExactRat.eqv ExactRat.add ExactRat.ofNat
      dsimp only
      have hle : paid ≤ pool := Nat.min_le_left _ _
      omega
    exact ExactRat.eqv_trans hadd hcomb
  · rename_i hnot
    dsimp only
    have hall : ∀ x ∈ claims.map (fun _ => ExactRat.zero), ExactRat.eqv x ExactRat.zero := by
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact ExactRat.eqv_refl ExactRat.zero
    have hsz := ExactRat.sum_zero_of_all_zero hall
    have hadd := ExactRat.add_eqv_add hsz (ExactRat.eqv_refl (ExactRat.ofNat pool))
    exact ExactRat.eqv_trans hadd (ExactRat.zero_add_eqv (ExactRat.ofNat pool))

private theorem sumNat_eq_zero_mem {xs : List Nat} (hz : sumNat xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [sumNat] at hz
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · omega
    · exact ih (by omega) x hmem

theorem payProRataExact_length (pool : Nat) (claims : List Nat) :
    (payProRataExact pool claims).payouts.length = claims.length := by
  unfold payProRataExact; dsimp only; split <;> simp

/-- Every individual payout in `payProRataExact` is capped at the corresponding claim `c`. -/
theorem payProRataExact_capped_per_claim (pool : Nat) (claims : List Nat) (i : Nat)
    (hi : i < claims.length) :
    ExactRat.le ((payProRataExact pool claims).payouts[i]'(by rw [payProRataExact_length]; exact hi))
      (ExactRat.ofNat (claims[i]'hi)) := by
  unfold payProRataExact
  dsimp only
  split
  · rename_i hpos
    simp only [List.getElem_map, ExactRat.le, ExactRat.ofNat]
    have hmin : min pool (sumNat claims) ≤ sumNat claims := Nat.min_le_right _ _
    have hmul : min pool (sumNat claims) * claims[i] ≤ sumNat claims * claims[i] :=
      Nat.mul_le_mul_right _ hmin
    rw [Nat.mul_one, Nat.mul_comm claims[i] (sumNat claims)]
    exact hmul
  · simp only [List.getElem_map, ExactRat.le, ExactRat.zero, ExactRat.ofNat]
    omega

/-- When `sumNat claims ≤ pool`, every claimant receives their exact full claim `c`
and `surplus = pool - sumNat claims`. -/
theorem payProRataExact_full_when_sufficient {pool : Nat} {claims : List Nat}
    (hsuff : sumNat claims ≤ pool) :
    (payProRataExact pool claims).surplus = pool - sumNat claims ∧
    ∀ (i : Nat) (hi : i < claims.length),
      ExactRat.eqv ((payProRataExact pool claims).payouts[i]'(by rw [payProRataExact_length]; exact hi))
        (ExactRat.ofNat (claims[i]'hi)) := by
  unfold payProRataExact
  dsimp only
  split
  · rename_i hpos
    have hmin : min pool (sumNat claims) = sumNat claims := Nat.min_eq_right hsuff
    refine ⟨by simp [hmin], ?_⟩
    intro i hi
    simp only [List.getElem_map, ExactRat.eqv, ExactRat.ofNat, hmin]
    rw [Nat.mul_one, Nat.mul_comm]
  · rename_i hnot
    have hz : sumNat claims = 0 := by omega
    refine ⟨by simp [hz], ?_⟩
    intro i hi
    have hci : claims[i]'hi = 0 := sumNat_eq_zero_mem hz (claims[i]'hi) (List.getElem_mem hi)
    simp [ExactRat.eqv, ExactRat.zero, ExactRat.ofNat, hci]

/-- Strict proportional fairness: for any two claimants `i, j`,
`payout_i * claim_j ≡ payout_j * claim_i` (in particular, equal claims get equal payouts). -/
theorem payProRataExact_proportional_fairness (pool : Nat) (claims : List Nat)
    (i j : Nat) (hi : i < claims.length) (hj : j < claims.length) :
    ExactRat.eqv
      (((payProRataExact pool claims).payouts[i]'(by rw [payProRataExact_length]; exact hi)).mul
        (ExactRat.ofNat (claims[j]'hj)))
      (((payProRataExact pool claims).payouts[j]'(by rw [payProRataExact_length]; exact hj)).mul
        (ExactRat.ofNat (claims[i]'hi))) := by
  unfold payProRataExact
  dsimp only
  split
  · simp only [List.getElem_map, ExactRat.eqv, ExactRat.mul, ExactRat.ofNat]
    ac_rfl
  · simp only [List.getElem_map, ExactRat.eqv, ExactRat.mul, ExactRat.zero, ExactRat.ofNat]
    simp

/-- Pool monotonicity for `payProRataExact`: increasing `pool` never decreases any payout. -/
theorem payProRataExact_mono_pool {pool₁ pool₂ : Nat} (hle : pool₁ ≤ pool₂) (claims : List Nat)
    (i : Nat) (hi : i < claims.length) :
    ExactRat.le
      ((payProRataExact pool₁ claims).payouts[i]'(by rw [payProRataExact_length]; exact hi))
      ((payProRataExact pool₂ claims).payouts[i]'(by rw [payProRataExact_length]; exact hi)) := by
  unfold payProRataExact
  dsimp only
  split
  · simp only [List.getElem_map, ExactRat.le]
    have hmin : min pool₁ (sumNat claims) ≤ min pool₂ (sumNat claims) :=
      Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hle, Nat.min_le_right _ _⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmin)
  · simp only [List.getElem_map]
    exact ExactRat.le_refl ExactRat.zero

/-- Claim monotonicity for `payProRataExact`: `claims[i] ≤ claims[j] → payout[i] ≤ payout[j]`. -/
theorem payProRataExact_mono_claim (pool : Nat) (claims : List Nat)
    (i j : Nat) (hi : i < claims.length) (hj : j < claims.length)
    (hle : claims[i]'hi ≤ claims[j]'hj) :
    ExactRat.le
      ((payProRataExact pool claims).payouts[i]'(by rw [payProRataExact_length]; exact hi))
      ((payProRataExact pool claims).payouts[j]'(by rw [payProRataExact_length]; exact hj)) := by
  unfold payProRataExact
  dsimp only
  split
  · simp only [List.getElem_map, ExactRat.le]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
  · simp only [List.getElem_map]
    exact ExactRat.le_refl ExactRat.zero

/-- Integer-unit (e.g. smallest currency unit) floor pro-rata distribution result. -/
structure ProRataFloorResult where
  payouts : List Nat
  roundingDust : Nat
  surplus : Nat
  deriving DecidableEq, Repr

/-- Integer-unit floor pro-rata distribution: pays `⌊paid * c / total⌋` to each claim,
explicitly separating `roundingDust` (unallocated sub-unit remainders) from `surplus`
(funds remaining after full satisfaction of all claims). -/
def payProRataFloor (pool : Nat) (claims : List Nat) : ProRataFloorResult :=
  let total := sumNat claims
  if total == 0 then
    { payouts := claims.map (fun _ => 0), roundingDust := 0, surplus := pool }
  else
    let paid := min pool total
    let payouts := claims.map (fun c => (paid * c) / total)
    {
      payouts := payouts
      roundingDust := paid - sumNat payouts
      surplus := pool - paid
    }

theorem payProRataFloor_length (pool : Nat) (claims : List Nat) :
    (payProRataFloor pool claims).payouts.length = claims.length := by
  unfold payProRataFloor; dsimp only; split <;> simp

private theorem sumNat_map_zero : ∀ (xs : List Nat), sumNat (xs.map (fun _ => 0)) = 0
  | [] => rfl
  | _ :: xs => by simp [sumNat, sumNat_map_zero xs]

private theorem map_zero_eq_of_sumNat_zero :
    ∀ {xs : List Nat}, sumNat xs = 0 → xs.map (fun _ => 0) = xs
  | [], _ => rfl
  | c :: cs, hz => by
    simp only [sumNat] at hz
    have hc : c = 0 := by omega
    subst hc
    have hcs : sumNat cs = 0 := by omega
    simp [map_zero_eq_of_sumNat_zero hcs]

private theorem sumNat_floor_div_le (paid total : Nat) (claims : List Nat) :
    total * sumNat (claims.map (fun c => (paid * c) / total)) +
    sumNat (claims.map (fun c => (paid * c) % total)) = paid * sumNat claims := by
  induction claims with
  | nil => simp [sumNat]
  | cons c cs ih =>
    simp only [List.map_cons, sumNat, Nat.mul_add]
    have hdm := Nat.div_add_mod (paid * c) total
    omega

private theorem sumNat_mod_le (paid total : Nat) (ht : 0 < total) (claims : List Nat) :
    sumNat (claims.map (fun c => (paid * c) % total)) ≤ claims.length * (total - 1) := by
  induction claims with
  | nil => simp [sumNat]
  | cons c cs ih =>
    simp only [List.map_cons, sumNat, List.length_cons]
    have hmod : (paid * c) % total ≤ total - 1 := by
      have := Nat.mod_lt (paid * c) ht; omega
    have hstep : (cs.length + 1) * (total - 1) = cs.length * (total - 1) + (total - 1) :=
      Nat.succ_mul cs.length (total - 1)
    omega

/-- Complete invariants of integer-unit floor pro-rata (`payProRataFloor`):
1. Never overpays any individual claim (`payout_i ≤ claim_i`);
2. Never overdistributes (`∑ payouts ≤ min pool (sumNat claims)`);
3. Exact integer conservation (`∑ payouts + roundingDust + surplus = pool`);
4. Tight rounding-dust bound: whenever `claims ≠ []`, `roundingDust < claims.length`
   (strictly less than 1 unit lost per claimant). -/
theorem payProRataFloor_invariants (pool : Nat) (claims : List Nat) :
    (∀ (i : Nat) (hi : i < claims.length),
      (payProRataFloor pool claims).payouts[i]'(by rw [payProRataFloor_length]; exact hi) ≤ claims[i]'hi) ∧
    sumNat (payProRataFloor pool claims).payouts ≤ min pool (sumNat claims) ∧
    sumNat (payProRataFloor pool claims).payouts + (payProRataFloor pool claims).roundingDust +
      (payProRataFloor pool claims).surplus = pool ∧
    (claims ≠ [] → (payProRataFloor pool claims).roundingDust < claims.length) := by
  by_cases hz : (sumNat claims == 0) = true
  · simp only [payProRataFloor, hz, ↓reduceIte, sumNat_map_zero]
    refine ⟨?_, Nat.zero_le _, by omega, ?_⟩
    · intro i hi; simp
    · intro hne
      cases claims with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => simp
  · have hpos : 0 < sumNat claims := by
      have hne : sumNat claims ≠ 0 := by intro h; apply hz; simp [h]
      omega
    have hpaid_le_pool : min pool (sumNat claims) ≤ pool := Nat.min_le_left _ _
    have hpaid_le_tot : min pool (sumNat claims) ≤ sumNat claims := Nat.min_le_right _ _
    have hmul_eq := sumNat_floor_div_le (min pool (sumNat claims)) (sumNat claims) claims
    have hle_paid : sumNat (claims.map (fun c => (min pool (sumNat claims) * c) / sumNat claims)) ≤
        min pool (sumNat claims) := by
      have hle_mul : sumNat claims *
          sumNat (claims.map (fun c => (min pool (sumNat claims) * c) / sumNat claims)) ≤
          sumNat claims * min pool (sumNat claims) := by
        rw [Nat.mul_comm (sumNat claims) (min pool (sumNat claims))]; omega
      exact Nat.le_of_mul_le_mul_left hle_mul hpos
    have hzf : (sumNat claims == 0) = false := by
      cases h : (sumNat claims == 0)
      · rfl
      · exact absurd h hz
    simp only [payProRataFloor, hzf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hle_paid, by omega, ?_⟩
    · intro i hi
      simp only [List.getElem_map]
      apply (Nat.div_le_iff_le_mul_add_pred hpos).mpr
      have h1 : min pool (sumNat claims) * claims[i] ≤ sumNat claims * claims[i] :=
        Nat.mul_le_mul_right _ hpaid_le_tot
      omega
    · intro hne
      have hlen : 0 < claims.length := by
        cases claims with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => simp
      have hmod_le := sumNat_mod_le (min pool (sumNat claims)) (sumNat claims) hpos claims
      have hdust_mul : sumNat claims *
          (min pool (sumNat claims) -
            sumNat (claims.map (fun c => (min pool (sumNat claims) * c) / sumNat claims))) =
          sumNat (claims.map (fun c => (min pool (sumNat claims) * c) % sumNat claims)) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_comm (sumNat claims) (min pool (sumNat claims))]
        omega
      have hlt_mul : sumNat claims *
          (min pool (sumNat claims) -
            sumNat (claims.map (fun c => (min pool (sumNat claims) * c) / sumNat claims))) <
          sumNat claims * claims.length := by
        have hsub : (sumNat claims - 1) + 1 = sumNat claims := Nat.sub_add_cancel hpos
        have hstep : claims.length * (sumNat claims - 1) + claims.length =
            claims.length * sumNat claims := by
          calc claims.length * (sumNat claims - 1) + claims.length
              = claims.length * ((sumNat claims - 1) + 1) := (Nat.mul_succ _ _).symm
            _ = claims.length * sumNat claims := by rw [hsub]
        rw [hdust_mul, Nat.mul_comm (sumNat claims) claims.length]
        omega
      exact Nat.lt_of_mul_lt_mul_left hlt_mul

/-- When `sumNat claims ≤ pool`, integer-unit floor pro-rata pays every claim in full
with zero rounding dust. -/
theorem payProRataFloor_exact_when_sufficient {pool : Nat} {claims : List Nat}
    (hsuff : sumNat claims ≤ pool) :
    (payProRataFloor pool claims).payouts = claims ∧
    (payProRataFloor pool claims).roundingDust = 0 ∧
    (payProRataFloor pool claims).surplus = pool - sumNat claims := by
  unfold payProRataFloor
  dsimp only
  by_cases hz : (sumNat claims == 0) = true
  · rw [ite_eq_left hz]
    dsimp only
    have hsum0 : sumNat claims = 0 := beq_iff_eq.mp hz
    exact ⟨map_zero_eq_of_sumNat_zero hsum0, rfl, by omega⟩
  · rw [ite_eq_right hz]
    dsimp only
    have hpos : 0 < sumNat claims := by
      have hne : sumNat claims ≠ 0 := by intro h; apply hz; simp [h]
      omega
    have hmin : min pool (sumNat claims) = sumNat claims := Nat.min_eq_right hsuff
    have hmap : ∀ xs : List Nat, xs.map (fun c => (sumNat claims * c) / sumNat claims) = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons c cs ih =>
        rw [List.map_cons, Nat.mul_div_right c hpos, ih]
    simp [hmin, hmap claims]

/-- Exact-to-floor bridge: each entry of `payProRataFloor` is identically `ExactRat.floor` of
the corresponding `payProRataExact` entry. -/
theorem payProRataFloor_eq_exact_floor (pool : Nat) (claims : List Nat)
    (i : Nat) (hi : i < claims.length) :
    (payProRataFloor pool claims).payouts[i]'(by rw [payProRataFloor_length]; exact hi) =
      ((payProRataExact pool claims).payouts[i]'(by rw [payProRataExact_length]; exact hi)).floor := by
  unfold payProRataFloor payProRataExact
  dsimp only
  by_cases hz : sumNat claims = 0
  · have hbeq : (sumNat claims == 0) = true := beq_iff_eq.mpr hz
    have hneg : ¬(0 < sumNat claims) := by omega
    simp [hbeq, hneg, ExactRat.floor, ExactRat.zero]
  · have hbeq : (sumNat claims == 0) = false := by
      cases h : (sumNat claims == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hz
    have hpos : 0 < sumNat claims := by omega
    simp [hbeq, hpos, ExactRat.floor]

/-- `payProRataFloor` and `payProRataExact` leave the exact same unallocated `surplus`. -/
theorem payProRataFloor_surplus_eq_exact (pool : Nat) (claims : List Nat) :
    (payProRataFloor pool claims).surplus = (payProRataExact pool claims).surplus := by
  unfold payProRataFloor payProRataExact
  dsimp only
  by_cases hz : sumNat claims = 0
  · have hbeq : (sumNat claims == 0) = true := beq_iff_eq.mpr hz
    have hneg : ¬(0 < sumNat claims) := by omega
    simp [hbeq, hneg]
  · have hbeq : (sumNat claims == 0) = false := by
      cases h : (sumNat claims == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hz
    have hpos : 0 < sumNat claims := by omega
    simp [hbeq, hpos]

/-- Pool monotonicity for `payProRataFloor`. -/
theorem payProRataFloor_mono_pool {pool₁ pool₂ : Nat} (hle : pool₁ ≤ pool₂) (claims : List Nat)
    (i : Nat) (hi : i < claims.length) :
    (payProRataFloor pool₁ claims).payouts[i]'(by rw [payProRataFloor_length]; exact hi) ≤
    (payProRataFloor pool₂ claims).payouts[i]'(by rw [payProRataFloor_length]; exact hi) := by
  unfold payProRataFloor
  dsimp only
  split
  · simp
  · simp only [List.getElem_map]
    have hmin : min pool₁ (sumNat claims) ≤ min pool₂ (sumNat claims) :=
      Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hle, Nat.min_le_right _ _⟩
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hmin)

/-- Claim monotonicity for `payProRataFloor`. -/
theorem payProRataFloor_mono_claim (pool : Nat) (claims : List Nat)
    (i j : Nat) (hi : i < claims.length) (hj : j < claims.length)
    (hle : claims[i]'hi ≤ claims[j]'hj) :
    (payProRataFloor pool claims).payouts[i]'(by rw [payProRataFloor_length]; exact hi) ≤
    (payProRataFloor pool claims).payouts[j]'(by rw [payProRataFloor_length]; exact hj) := by
  unfold payProRataFloor
  dsimp only
  split
  · simp
  · simp only [List.getElem_map]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)

/-! ## 3. Multi-Tier Priority Waterfall Engine (`Waterfall`) -/

/-- Aggregate priority waterfall across ordered tier demands: each tier receives
`min remaining demand` before any lower tier is funded. -/
def waterfallTiers : Nat → List Nat → List Nat
  | _, [] => []
  | pool, d :: ds =>
    let paid := min pool d
    paid :: waterfallTiers (pool - paid) ds

theorem waterfallTiers_length (pool : Nat) (tiers : List Nat) :
    (waterfallTiers pool tiers).length = tiers.length := by
  induction tiers generalizing pool with
  | nil => rfl
  | cons d ds ih => simp [waterfallTiers, ih]

theorem waterfallTiers_conserved (pool : Nat) (tiers : List Nat) :
    sumNat (waterfallTiers pool tiers) = min pool (sumNat tiers) := by
  induction tiers generalizing pool with
  | nil => simp [waterfallTiers, sumNat]
  | cons d ds ih =>
    simp only [waterfallTiers, sumNat]
    rw [ih]
    omega

theorem waterfallTiers_surplus_conserved (pool : Nat) (tiers : List Nat) :
    sumNat (waterfallTiers pool tiers) + (pool - sumNat tiers) = pool := by
  rw [waterfallTiers_conserved]
  omega

theorem waterfallTiers_capped (pool : Nat) (tiers : List Nat) :
    ∀ (i : Nat) (hi : i < tiers.length),
      (waterfallTiers pool tiers)[i]'(by rw [waterfallTiers_length]; exact hi) ≤ tiers[i]'hi := by
  induction tiers generalizing pool with
  | nil => intro i hi; cases hi
  | cons d ds ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [waterfallTiers, List.getElem_cons_zero]
      exact Nat.min_le_right _ _
    | succ k =>
      simp only [waterfallTiers, List.getElem_cons_succ]
      exact ih (pool - min pool d) k (Nat.lt_of_succ_lt_succ hi)

private theorem waterfallTiers_zero_pool (tiers : List Nat) :
    ∀ (i : Nat) (hi : i < tiers.length),
      (waterfallTiers 0 tiers)[i]'(by rw [waterfallTiers_length]; exact hi) = 0 := by
  induction tiers with
  | nil => intro i hi; cases hi
  | cons d ds ih =>
    intro i hi
    cases i with
    | zero => simp [waterfallTiers]
    | succ k =>
      simp only [waterfallTiers, Nat.zero_min, Nat.sub_zero, List.getElem_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

/-- Arbitrary-index strict priority isolation: whenever any higher tier `i` is underpaid
(`payout[i] < tiers[i]`), EVERY lower tier `j > i` receives strictly `0`. -/
theorem waterfallTiers_strict_priority (pool : Nat) (tiers : List Nat) :
    ∀ (i j : Nat) (hi : i < tiers.length) (hj : j < tiers.length),
      i < j →
      (waterfallTiers pool tiers)[i]'(by rw [waterfallTiers_length]; exact hi) < tiers[i]'hi →
      (waterfallTiers pool tiers)[j]'(by rw [waterfallTiers_length]; exact hj) = 0 := by
  induction tiers generalizing pool with
  | nil => intro i _ hi; cases hi
  | cons d ds ih =>
    intro i j hi hj hij hshort
    cases j with
    | zero => omega
    | succ j' =>
      cases i with
      | zero =>
        simp only [waterfallTiers, List.getElem_cons_zero, List.getElem_cons_succ] at hshort ⊢
        have hlt : pool < d := by
          by_cases h : pool ≤ d
          · rw [Nat.min_eq_left h] at hshort; exact hshort
          · rw [Nat.min_eq_right (Nat.le_of_not_ge h)] at hshort; exact absurd hshort (Nat.lt_irrefl d)
        have hrem : pool - min pool d = 0 := by rw [Nat.min_eq_left (Nat.le_of_lt hlt)]; omega
        simp only [hrem]
        exact waterfallTiers_zero_pool ds j' (Nat.lt_of_succ_lt_succ hj)
      | succ i' =>
        simp only [waterfallTiers, List.getElem_cons_succ] at hshort ⊢
        exact ih (pool - min pool d) i' j' (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) hshort

/-- Contrapositive strict priority for `waterfallTiers`: if any lower tier `j` receives a
positive payout, every strictly higher tier `i < j` is paid in full (`payout[i] = tiers[i]`). -/
theorem waterfallTiers_paid_implies_senior_full (pool : Nat) (tiers : List Nat)
    (i j : Nat) (hi : i < tiers.length) (hj : j < tiers.length) (hij : i < j)
    (hpos : 0 < (waterfallTiers pool tiers)[j]'(by rw [waterfallTiers_length]; exact hj)) :
    (waterfallTiers pool tiers)[i]'(by rw [waterfallTiers_length]; exact hi) = tiers[i]'hi := by
  have hle := waterfallTiers_capped pool tiers i hi
  by_cases hlt : (waterfallTiers pool tiers)[i]'(by rw [waterfallTiers_length]; exact hi) < tiers[i]'hi
  · have hz := waterfallTiers_strict_priority pool tiers i j hi hj hij hlt
    omega
  · omega

/-- Monotonicity in available pool: increasing `pool` never decreases any tier's payout. -/
theorem waterfallTiers_mono_pool {pool₁ pool₂ : Nat} (hle : pool₁ ≤ pool₂) (tiers : List Nat) :
    ∀ (i : Nat) (hi : i < tiers.length),
      (waterfallTiers pool₁ tiers)[i]'(by rw [waterfallTiers_length]; exact hi) ≤
      (waterfallTiers pool₂ tiers)[i]'(by rw [waterfallTiers_length]; exact hi) := by
  induction tiers generalizing pool₁ pool₂ with
  | nil => intro i hi; cases hi
  | cons d ds ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [waterfallTiers, List.getElem_cons_zero]
      exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hle, Nat.min_le_right _ _⟩
    | succ k =>
      simp only [waterfallTiers, List.getElem_cons_succ]
      have hrem : pool₁ - min pool₁ d ≤ pool₂ - min pool₂ d := by
        by_cases h1 : pool₁ ≤ d <;> by_cases h2 : pool₂ ≤ d
        · rw [Nat.min_eq_left h1, Nat.min_eq_left h2]; omega
        · rw [Nat.min_eq_left h1, Nat.min_eq_right (Nat.le_of_not_ge h2)]; omega
        · omega
        · rw [Nat.min_eq_right (Nat.le_of_not_ge h1), Nat.min_eq_right (Nat.le_of_not_ge h2)]; omega
      exact ih hrem k (Nat.lt_of_succ_lt_succ hi)

/-- Full payment when available funds cover all tiers. -/
theorem waterfallTiers_full_when_sufficient {pool : Nat} {tiers : List Nat}
    (hsuff : sumNat tiers ≤ pool) :
    waterfallTiers pool tiers = tiers := by
  induction tiers generalizing pool with
  | nil => rfl
  | cons d ds ih =>
    simp only [sumNat] at hsuff
    simp only [waterfallTiers]
    have hmin : min pool d = d := Nat.min_eq_right (by omega)
    rw [hmin]
    congr 1
    exact ih (by omega)

/-- Suffix independence: appending or modifying lower-priority tiers after `prefixTiers`
never changes any payout in `prefixTiers`. -/
theorem waterfallTiers_prefix_indep (pool : Nat) (prefixTiers suffix1 suffix2 : List Nat) :
    (waterfallTiers pool (prefixTiers ++ suffix1)).take prefixTiers.length =
    (waterfallTiers pool (prefixTiers ++ suffix2)).take prefixTiers.length := by
  induction prefixTiers generalizing pool with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, waterfallTiers, List.length_cons, List.take_succ_cons]
    congr 1
    exact ih (pool - min pool d)

/-- Result of a two-level detailed priority waterfall (ordered priority tiers ×
within-tier exact rational pro-rata payouts + global surplus). -/
structure DetailedWaterfallResult where
  tierPayouts : List (List ExactRat)
  surplus : Nat
  deriving Repr

/-- Per-tier exact rational payouts for a two-level detailed priority waterfall. -/
def waterfallDetailedPayouts : Nat → List (List Nat) → List (List ExactRat)
  | _, [] => []
  | pool, claims :: rest =>
    let tierBudget := min pool (sumNat claims)
    (payProRataExact tierBudget claims).payouts ::
      waterfallDetailedPayouts (pool - tierBudget) rest

/-- Two-level detailed priority waterfall:
1. Allocates `pool` strictly across ordered priority tiers `tiers : List (List Nat)`;
2. Within each tier, distributes that tier's budget proportionally across individual claims
   via `payProRataExact` with zero floating-point drift;
3. Returns per-tier exact rational payouts and the global leftover `surplus = pool - totalDemand`. -/
def waterfallDetailed (pool : Nat) (tiers : List (List Nat)) : DetailedWaterfallResult :=
  {
    tierPayouts := waterfallDetailedPayouts pool tiers
    surplus := pool - sumNat (tiers.map sumNat)
  }

theorem waterfallDetailed_length (pool : Nat) (tiers : List (List Nat)) :
    (waterfallDetailed pool tiers).tierPayouts.length = tiers.length := by
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool with
  | nil => rfl
  | cons c cs ih => simp [waterfallDetailedPayouts, ih]

theorem waterfallDetailed_tier_length (pool : Nat) (tiers : List (List Nat)) :
    ∀ (i : Nat) (hi : i < tiers.length),
      ((waterfallDetailed pool tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi)).length =
      (tiers[i]'hi).length := by
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool with
  | nil => intro i hi; cases hi
  | cons c cs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_zero]
      exact payProRataExact_length _ c
    | succ k =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_succ]
      exact ih (pool - min pool (sumNat c)) k (Nat.lt_of_succ_lt_succ hi)

private theorem waterfallDetailedPayouts_sum_eqv :
    ∀ (pool : Nat) (tiers : List (List Nat)),
      ExactRat.eqv (ExactRat.sum (waterfallDetailedPayouts pool tiers).flatten)
        (ExactRat.ofNat (min pool (sumNat (tiers.map sumNat))))
  | _, [] => by
    simp only [waterfallDetailedPayouts, List.flatten_nil, List.map_nil, sumNat, Nat.min_zero, ExactRat.sum]
    exact ExactRat.eqv_refl ExactRat.zero
  | pool, claims :: rest => by
    simp only [waterfallDetailedPayouts, List.flatten_cons, List.map_cons, sumNat]
    let tierBudget := min pool (sumNat claims)
    have htier := payProRataExact_conserved tierBudget claims
    dsimp only at htier
    have hsurp0 : (payProRataExact tierBudget claims).surplus = 0 := by
      unfold payProRataExact; dsimp only; split
      · have hmin : min tierBudget (sumNat claims) = tierBudget :=
          Nat.min_eq_left (Nat.min_le_right _ _)
        dsimp only; rw [hmin]; omega
      · rename_i hnot
        have hz : sumNat claims = 0 := by omega
        dsimp only [tierBudget]; rw [hz]; exact Nat.min_zero _
    rw [hsurp0] at htier
    have htierEq : ExactRat.eqv (ExactRat.sum (payProRataExact tierBudget claims).payouts)
        (ExactRat.ofNat tierBudget) :=
      ExactRat.eqv_trans (ExactRat.eqv_symm (ExactRat.add_zero_eqv _)) htier
    have hrest := waterfallDetailedPayouts_sum_eqv (pool - tierBudget) rest
    have happ := ExactRat.sum_append_eqv (payProRataExact tierBudget claims).payouts
      (waterfallDetailedPayouts (pool - tierBudget) rest).flatten
    have hadd := ExactRat.add_eqv_add htierEq hrest
    have hcomb : ExactRat.eqv
        ((ExactRat.ofNat tierBudget).add (ExactRat.ofNat (min (pool - tierBudget) (sumNat (rest.map sumNat)))))
        (ExactRat.ofNat (min pool (sumNat claims + sumNat (rest.map sumNat)))) := by
      unfold ExactRat.eqv ExactRat.add ExactRat.ofNat
      dsimp only [tierBudget]
      by_cases h1 : pool ≤ sumNat claims
      · rw [Nat.min_eq_left h1, Nat.sub_self, Nat.zero_min, Nat.min_eq_left (by omega)]; omega
      · have hge : sumNat claims ≤ pool := Nat.le_of_not_ge h1
        rw [Nat.min_eq_right hge]
        by_cases h2 : pool - sumNat claims ≤ sumNat (rest.map sumNat)
        · rw [Nat.min_eq_left h2, Nat.min_eq_left (by omega)]; omega
        · rw [Nat.min_eq_right (Nat.le_of_not_ge h2), Nat.min_eq_right (by omega)]; omega
    exact ExactRat.eqv_trans happ (ExactRat.eqv_trans hadd hcomb)

/-- Global exact conservation of `waterfallDetailed`:
the exact rational sum of ALL individual payouts across ALL tiers plus global `surplus`
equals `pool` identically. -/
theorem waterfallDetailed_conserved (pool : Nat) (tiers : List (List Nat)) :
    let res := waterfallDetailed pool tiers
    ExactRat.eqv ((ExactRat.sum res.tierPayouts.flatten).add (ExactRat.ofNat res.surplus))
      (ExactRat.ofNat pool) := by
  unfold waterfallDetailed
  dsimp only
  have hsum := waterfallDetailedPayouts_sum_eqv pool tiers
  have hadd := ExactRat.add_eqv_add hsum (ExactRat.eqv_refl (ExactRat.ofNat (pool - sumNat (tiers.map sumNat))))
  have hcomb : ExactRat.eqv
      ((ExactRat.ofNat (min pool (sumNat (tiers.map sumNat)))).add
        (ExactRat.ofNat (pool - sumNat (tiers.map sumNat))))
      (ExactRat.ofNat pool) := by
    unfold ExactRat.eqv ExactRat.add ExactRat.ofNat
    dsimp only
    by_cases h : pool ≤ sumNat (tiers.map sumNat)
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; omega
  exact ExactRat.eqv_trans hadd hcomb

private theorem waterfallDetailedPayouts_zero_pool :
    ∀ (tiers : List (List Nat)) (j : Nat) (hj : j < tiers.length) (x : ExactRat),
      x ∈ (waterfallDetailedPayouts 0 tiers)[j]'(by
        have h := waterfallDetailed_length 0 tiers; unfold waterfallDetailed at h; simpa [h] using hj) →
      ExactRat.eqv x ExactRat.zero
  | [], _, hj, _, _ => nomatch hj
  | claims :: rest, j, hj, x, hx => by
    cases j with
    | zero =>
      simp only [waterfallDetailedPayouts, Nat.zero_min, List.getElem_cons_zero] at hx
      unfold payProRataExact at hx; dsimp only at hx
      split at hx
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        simp [ExactRat.eqv, ExactRat.zero]
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        exact ExactRat.eqv_refl ExactRat.zero
    | succ j' =>
      simp only [waterfallDetailedPayouts, Nat.zero_min, Nat.sub_zero, List.getElem_cons_succ] at hx
      exact waterfallDetailedPayouts_zero_pool rest j' (Nat.lt_of_succ_lt_succ hj) x hx

/-- Exact tier-sum alignment between `waterfallDetailed` and `waterfallTiers`:
for every tier `i`, the exact rational sum of individual payouts in tier `i` equals
the aggregate tier budget `(waterfallTiers pool (tiers.map sumNat))[i]`. -/
theorem waterfallDetailed_tier_sum_eq_waterfallTiers (pool : Nat) (tiers : List (List Nat)) :
    ∀ (i : Nat) (hi : i < tiers.length),
      ExactRat.eqv
        (ExactRat.sum ((waterfallDetailed pool tiers).tierPayouts[i]'(by
          rw [waterfallDetailed_length]; exact hi)))
        (ExactRat.ofNat ((waterfallTiers pool (tiers.map sumNat))[i]'(by
          rw [waterfallTiers_length, List.length_map]; exact hi))) := by
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool with
  | nil => intro i hi; cases hi
  | cons claims rest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [waterfallDetailedPayouts, List.map_cons, waterfallTiers, List.getElem_cons_zero]
      let tierBudget := min pool (sumNat claims)
      have htier := payProRataExact_conserved tierBudget claims
      dsimp only at htier
      have hsurp0 : (payProRataExact tierBudget claims).surplus = 0 := by
        unfold payProRataExact; dsimp only; split
        · have hmin : min tierBudget (sumNat claims) = tierBudget :=
            Nat.min_eq_left (Nat.min_le_right _ _)
          dsimp only; rw [hmin]; omega
        · rename_i hnot
          have hz : sumNat claims = 0 := by omega
          dsimp only [tierBudget]; rw [hz]; exact Nat.min_zero _
      rw [hsurp0] at htier
      exact ExactRat.eqv_trans (ExactRat.eqv_symm (ExactRat.add_zero_eqv _)) htier
    | succ i' =>
      simp only [waterfallDetailedPayouts, List.map_cons, waterfallTiers, List.getElem_cons_succ]
      exact ih (pool - min pool (sumNat claims)) i' (Nat.lt_of_succ_lt_succ hi)

/-- Cross-tier strict priority for `waterfallDetailed`: whenever tier `i`'s exact payout sum is
strictly below its total demand (`pool` exhausted at or before tier `i`), EVERY individual
claimant in EVERY lower tier `j > i` receives `ExactRat.zero` (`≡ 0`). -/
theorem waterfallDetailed_strict_priority (pool : Nat) (tiers : List (List Nat)) :
    ∀ (i j : Nat) (hi : i < tiers.length) (hj : j < tiers.length),
      i < j →
      ExactRat.lt
        (ExactRat.sum ((waterfallDetailed pool tiers).tierPayouts[i]'(by
          rw [waterfallDetailed_length]; exact hi)))
        (ExactRat.ofNat (sumNat (tiers[i]'hi))) →
      ∀ x ∈ (waterfallDetailed pool tiers).tierPayouts[j]'(by rw [waterfallDetailed_length]; exact hj),
        ExactRat.eqv x ExactRat.zero := by
  intro i j hi hj hij hlt x hx
  have htierEq := waterfallDetailed_tier_sum_eq_waterfallTiers pool tiers i hi
  have hltAgg : ExactRat.lt
      (ExactRat.ofNat ((waterfallTiers pool (tiers.map sumNat))[i]'(by
        rw [waterfallTiers_length, List.length_map]; exact hi)))
      (ExactRat.ofNat (sumNat (tiers[i]'hi))) :=
    (ExactRat.lt_of_eqv_left htierEq).mp hlt
  have hshort :
      (waterfallTiers pool (tiers.map sumNat))[i]'(by
        rw [waterfallTiers_length, List.length_map]; exact hi) < sumNat (tiers[i]'hi) := by
    unfold ExactRat.lt ExactRat.ofNat at hltAgg
    dsimp only at hltAgg
    omega
  clear hlt htierEq hltAgg
  unfold waterfallDetailed at hx
  dsimp only at hx
  induction tiers generalizing pool i j with
  | nil => cases hi
  | cons claims rest ih =>
    cases j with
    | zero => omega
    | succ j' =>
      cases i with
      | zero =>
        simp only [List.map_cons, waterfallTiers, List.getElem_cons_zero] at hshort
        have hltPool : pool < sumNat claims := by
          by_cases h : pool ≤ sumNat claims
          · rw [Nat.min_eq_left h] at hshort; exact hshort
          · rw [Nat.min_eq_right (Nat.le_of_not_ge h)] at hshort
            exact absurd hshort (Nat.lt_irrefl _)
        have hrem : pool - min pool (sumNat claims) = 0 := by
          rw [Nat.min_eq_left (Nat.le_of_lt hltPool)]; omega
        simp only [waterfallDetailedPayouts, hrem, List.getElem_cons_succ] at hx
        exact waterfallDetailedPayouts_zero_pool rest j' (Nat.lt_of_succ_lt_succ hj) x hx
      | succ i' =>
        simp only [List.map_cons, waterfallTiers, List.getElem_cons_succ] at hshort
        simp only [waterfallDetailedPayouts, List.getElem_cons_succ] at hx
        exact ih (pool - min pool (sumNat claims)) i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
          hx hshort

/-- Contrapositive strict priority for `waterfallDetailed`: if any individual claimant in lower
tier `j` receives a strictly positive payout, then every individual claimant in every strictly
higher tier `i < j` receives their exact full claim. -/
theorem waterfallDetailed_paid_implies_senior_full (pool : Nat) (tiers : List (List Nat)) :
    ∀ (i j : Nat) (hi : i < tiers.length) (hj : j < tiers.length),
      i < j →
      (∃ x ∈ (waterfallDetailed pool tiers).tierPayouts[j]'(by rw [waterfallDetailed_length]; exact hj),
        ExactRat.lt ExactRat.zero x) →
      ∀ (k : Nat) (hk : k < (tiers[i]'hi).length),
        ExactRat.eqv
          (((waterfallDetailed pool tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi))[k]'(by
            rw [waterfallDetailed_tier_length]; exact hk))
          (ExactRat.ofNat ((tiers[i]'hi)[k]'hk)) := by
  intro i j hi hj hij ⟨x, hxMem, hxPos⟩
  have htierFull :
      (waterfallTiers pool (tiers.map sumNat))[i]'(by
        rw [waterfallTiers_length, List.length_map]; exact hi) = sumNat (tiers[i]'hi) := by
    have hcap := waterfallTiers_capped pool (tiers.map sumNat) i (by rw [List.length_map]; exact hi)
    simp only [List.getElem_map] at hcap
    by_cases hlt :
        (waterfallTiers pool (tiers.map sumNat))[i]'(by
          rw [waterfallTiers_length, List.length_map]; exact hi) < sumNat (tiers[i]'hi)
    · have htierEq := waterfallDetailed_tier_sum_eq_waterfallTiers pool tiers i hi
      have hltRat : ExactRat.lt
          (ExactRat.sum ((waterfallDetailed pool tiers).tierPayouts[i]'(by
            rw [waterfallDetailed_length]; exact hi)))
          (ExactRat.ofNat (sumNat (tiers[i]'hi))) := by
        apply (ExactRat.lt_of_eqv_left htierEq).mpr
        unfold ExactRat.lt ExactRat.ofNat
        dsimp only
        omega
      have hxZero := waterfallDetailed_strict_priority pool tiers i j hi hj hij hltRat x hxMem
      have hcontra : ExactRat.lt ExactRat.zero ExactRat.zero :=
        (ExactRat.lt_of_eqv_right hxZero).mp hxPos
      exact False.elim (ExactRat.lt_irrefl ExactRat.zero hcontra)
    · omega
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool i j with
  | nil => cases hi
  | cons claims rest ih =>
    intro k hk
    cases i with
    | zero =>
      simp only [List.map_cons, waterfallTiers, List.getElem_cons_zero] at htierFull
      simp only [waterfallDetailedPayouts, List.getElem_cons_zero, htierFull]
      exact (payProRataExact_full_when_sufficient (Nat.le_refl (sumNat claims))).2 k hk
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.map_cons, waterfallTiers, List.getElem_cons_succ] at htierFull
        simp only [waterfallDetailedPayouts, List.getElem_cons_succ]
        have hxMem' : x ∈ (waterfallDetailed (pool - min pool (sumNat claims)) rest).tierPayouts[j']'(by
            rw [waterfallDetailed_length]; exact Nat.lt_of_succ_lt_succ hj) := by
          simpa [waterfallDetailed, waterfallDetailedPayouts] using hxMem
        exact ih (pool - min pool (sumNat claims)) i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
          hxMem' htierFull k hk

/-- Within-tier proportional fairness for `waterfallDetailed`: for any tier `i` and any two
claimants `k₁, k₂` in tier `i`, `payout[i][k₁] * claim[i][k₂] ≡ payout[i][k₂] * claim[i][k₁]`. -/
theorem waterfallDetailed_within_tier_proportional (pool : Nat) (tiers : List (List Nat)) :
    ∀ (i : Nat) (hi : i < tiers.length)
      (k₁ k₂ : Nat) (hk₁ : k₁ < (tiers[i]'hi).length) (hk₂ : k₂ < (tiers[i]'hi).length),
      ExactRat.eqv
        ((((waterfallDetailed pool tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi))[k₁]'(by
          rw [waterfallDetailed_tier_length]; exact hk₁)).mul (ExactRat.ofNat ((tiers[i]'hi)[k₂]'hk₂)))
        ((((waterfallDetailed pool tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi))[k₂]'(by
          rw [waterfallDetailed_tier_length]; exact hk₂)).mul (ExactRat.ofNat ((tiers[i]'hi)[k₁]'hk₁))) := by
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool with
  | nil => intro i hi; cases hi
  | cons claims rest ih =>
    intro i hi k₁ k₂ hk₁ hk₂
    cases i with
    | zero =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_zero]
      exact payProRataExact_proportional_fairness (min pool (sumNat claims)) claims k₁ k₂ hk₁ hk₂
    | succ i' =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_succ]
      exact ih (pool - min pool (sumNat claims)) i' (Nat.lt_of_succ_lt_succ hi) k₁ k₂ hk₁ hk₂

/-- Pool monotonicity for `waterfallDetailed`: increasing `pool` never decreases any claimant's
payout in any tier. -/
theorem waterfallDetailed_mono_pool {pool₁ pool₂ : Nat} (hle : pool₁ ≤ pool₂)
    (tiers : List (List Nat)) :
    ∀ (i : Nat) (hi : i < tiers.length) (k : Nat) (hk : k < (tiers[i]'hi).length),
      ExactRat.le
        (((waterfallDetailed pool₁ tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi))[k]'(by
          rw [waterfallDetailed_tier_length]; exact hk))
        (((waterfallDetailed pool₂ tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi))[k]'(by
          rw [waterfallDetailed_tier_length]; exact hk)) := by
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool₁ pool₂ with
  | nil => intro i hi; cases hi
  | cons claims rest ih =>
    intro i hi k hk
    cases i with
    | zero =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_zero]
      have hmin : min pool₁ (sumNat claims) ≤ min pool₂ (sumNat claims) :=
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hle, Nat.min_le_right _ _⟩
      exact payProRataExact_mono_pool hmin claims k hk
    | succ i' =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_succ]
      have hrem : pool₁ - min pool₁ (sumNat claims) ≤ pool₂ - min pool₂ (sumNat claims) := by
        by_cases h1 : pool₁ ≤ sumNat claims <;> by_cases h2 : pool₂ ≤ sumNat claims
        · rw [Nat.min_eq_left h1, Nat.min_eq_left h2]; omega
        · rw [Nat.min_eq_left h1, Nat.min_eq_right (Nat.le_of_not_ge h2)]; omega
        · omega
        · rw [Nat.min_eq_right (Nat.le_of_not_ge h1), Nat.min_eq_right (Nat.le_of_not_ge h2)]; omega
      exact ih hrem i' (Nat.lt_of_succ_lt_succ hi) k hk

/-- Suffix independence for `waterfallDetailed`: appending or modifying lower-priority tiers
after `prefixTiers` never changes any payout in `prefixTiers`. -/
theorem waterfallDetailed_prefix_indep (pool : Nat)
    (prefixTiers suffix1 suffix2 : List (List Nat)) :
    (waterfallDetailed pool (prefixTiers ++ suffix1)).tierPayouts.take prefixTiers.length =
    (waterfallDetailed pool (prefixTiers ++ suffix2)).tierPayouts.take prefixTiers.length := by
  unfold waterfallDetailed
  dsimp only
  induction prefixTiers generalizing pool with
  | nil => simp
  | cons claims rest ih =>
    simp only [List.cons_append, waterfallDetailedPayouts, List.length_cons, List.take_succ_cons]
    congr 1
    exact ih (pool - min pool (sumNat claims))

/-- Every individual claimant in every tier of `waterfallDetailed` is capped at their own claim. -/
theorem waterfallDetailed_claim_capped (pool : Nat) (tiers : List (List Nat)) :
    ∀ (i : Nat) (hi : i < tiers.length) (k : Nat) (hk : k < (tiers[i]'hi).length),
      ExactRat.le
        (((waterfallDetailed pool tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi))[k]'(by
          rw [waterfallDetailed_tier_length]; exact hk))
        (ExactRat.ofNat ((tiers[i]'hi)[k]'hk)) := by
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool with
  | nil => intro i hi; cases hi
  | cons claims rest ih =>
    intro i hi k hk
    cases i with
    | zero =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_zero]
      exact payProRataExact_capped_per_claim (min pool (sumNat claims)) claims k hk
    | succ i' =>
      simp only [waterfallDetailedPayouts, List.getElem_cons_succ]
      exact ih (pool - min pool (sumNat claims)) i' (Nat.lt_of_succ_lt_succ hi) k hk

/-- When `pool` covers the aggregate sum of all tiers, every individual claimant in every tier
receives their exact full claim and `surplus = pool - totalDemand`. -/
theorem waterfallDetailed_full_when_sufficient {pool : Nat} {tiers : List (List Nat)}
    (hsuff : sumNat (tiers.map sumNat) ≤ pool) :
    (waterfallDetailed pool tiers).surplus = pool - sumNat (tiers.map sumNat) ∧
    ∀ (i : Nat) (hi : i < tiers.length) (k : Nat) (hk : k < (tiers[i]'hi).length),
      ExactRat.eqv
        (((waterfallDetailed pool tiers).tierPayouts[i]'(by rw [waterfallDetailed_length]; exact hi))[k]'(by
          rw [waterfallDetailed_tier_length]; exact hk))
        (ExactRat.ofNat ((tiers[i]'hi)[k]'hk)) := by
  refine ⟨rfl, ?_⟩
  unfold waterfallDetailed
  dsimp only
  induction tiers generalizing pool with
  | nil => intro i hi; cases hi
  | cons claims rest ih =>
    simp only [List.map_cons, sumNat] at hsuff
    have hmin : min pool (sumNat claims) = sumNat claims := Nat.min_eq_right (by omega)
    intro i hi k hk
    cases i with
    | zero =>
      simp only [waterfallDetailedPayouts, hmin, List.getElem_cons_zero]
      exact (payProRataExact_full_when_sufficient (Nat.le_refl (sumNat claims))).2 k hk
    | succ i' =>
      simp only [waterfallDetailedPayouts, hmin, List.getElem_cons_succ]
      exact ih (by omega) i' (Nat.lt_of_succ_lt_succ hi) k hk

end CnLaw.Allocation
