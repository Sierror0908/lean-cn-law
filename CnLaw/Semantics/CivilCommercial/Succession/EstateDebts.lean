import Std

/-! Civil Code Arts. 1153, 1159 and 1161–1163. All inputs are established
cash values. Ownership, necessary support, debts, renunciation and the applicable
titles to succession are determined outside the arithmetic model. -/
namespace CnLaw.Semantics.EstateDebts

inductive SpousePropertyRule where
  | defaultHalf
  | agreed (spouseFen : Nat)
  | unresolvedAgreement
  deriving DecidableEq, Repr

/-- Each field counts half-fen units. An odd number of fen splits exactly. -/
structure OwnershipSplit where
  spouseHalfFen : Nat
  otherFamilyHalfFen : Nat
  estateHalfFen : Nat
  deriving DecidableEq, Repr

private def spousePart (marital : Nat) : SpousePropertyRule → Option Nat
  | .defaultHalf => some marital
  | .agreed amount => if amount ≤ marital then some (2 * amount) else none
  | .unresolvedAgreement => none

/-- Art. 1153. The separate, marital and wider-family pools are disjoint. Under
a verified alternative agreement, the spouse's part of the marital pool has
already been valued in whole fen. Other family members' property is taken out first. -/
def ownership (separate marital family others : Nat) (rule : SpousePropertyRule) : Option OwnershipSplit := do
  if family < others then none else
    let spouse ← spousePart marital rule
    return ⟨spouse, 2 * others, 2 * separate + (2 * marital - spouse) + 2 * (family - others)⟩

theorem ownership_domain (own marital family others : Nat) (rule : SpousePropertyRule) :
    (ownership own marital family others rule).isSome = true ↔ others ≤ family ∧
      (match rule with | .defaultHalf => True | .agreed x => x ≤ marital | .unresolvedAgreement => False) := by
  cases rule with
  | defaultHalf => by_cases f : family < others <;> simp [ownership, spousePart, f] <;> omega
  | unresolvedAgreement => by_cases f : family < others <;> simp [ownership, spousePart, f]
  | agreed x => by_cases f : family < others <;> by_cases a : x ≤ marital <;>
      simp [ownership, spousePart, f, a] <;> omega

theorem ownership_conserved (own marital family others : Nat) (rule : SpousePropertyRule)
    (r : OwnershipSplit) (h : ownership own marital family others rule = some r) :
    r.spouseHalfFen + r.otherFamilyHalfFen + r.estateHalfFen = 2 * (own + marital + family) ∧
    r.otherFamilyHalfFen = 2 * others := by
  by_cases f : family < others
  · simp [ownership, f] at h
  · cases rule with
    | defaultHalf => simp [ownership, f, spousePart] at h; subst r; simp; omega
    | unresolvedAgreement => simp [ownership, f, spousePart] at h
    | agreed x =>
      by_cases a : x ≤ marital
      · simp [ownership, f, spousePart, a] at h; subst r; simp; omega
      · simp [ownership, f, spousePart, a] at h

/-- One fen of jointly owned marital property contributes one half-fen to each side. -/
theorem default_spouse_half (own marital family others : Nat) (h : others ≤ family) :
    ownership own marital family others .defaultHalf =
      some ⟨marital, 2 * others, 2 * own + marital + 2 * (family - others)⟩ := by
  simp [ownership, spousePart, Nat.not_lt.mpr h]
  omega

/-- Art. 1159. Use one exact unit throughout the cash calculation (normally fen;
when carrying an odd half-fen from ownership, scale *all* amounts by two).
Both conditions refer to the same heir, in a case with one potential beneficiary
of this reserve. A qualified heir's necessary reserve
must be assessed, positive for a positive estate, and within the estate. -/
def debtPool (estate : Nat) (lacksWorkCapacity noLivelihood : Bool) (assessed : Option Nat) : Option Nat :=
  if lacksWorkCapacity && noLivelihood then do
    let keep ← assessed
    if keep ≤ estate ∧ (estate = 0 ∨ 0 < keep) then some (estate - keep) else none
  else if assessed.getD 0 = 0 then some estate else none

theorem qualified_reserve_iff (estate pool : Nat) (assessment : Option Nat) :
    debtPool estate true true assessment = some pool ↔
      ∃ k, assessment = some k ∧ k ≤ estate ∧ (estate = 0 ∨ 0 < k) ∧ estate - k = pool := by
  cases assessment with
  | none => simp [debtPool]
  | some k =>
    by_cases h : k ≤ estate ∧ (estate = 0 ∨ 0 < k)
    · simp [debtPool, h]
    · simp [debtPool, h] <;> omega

theorem reserve_requires_both_conditions (e : Nat) (capacity livelihood : Bool) (v : Option Nat)
    (h : (capacity && livelihood) = false) :
    debtPool e capacity livelihood v = (if v.getD 0 = 0 then some e else none) := by
  simp [debtPool, h]

inductive HeirPosition where
  | accepted (actualValue protectedWithinValue : Nat)
  | validRenunciation
  | unconfirmed
  deriving DecidableEq, Repr

inductive HeirCharge where
  | accepting (compulsory voluntaryExcess : Nat)
  | noInheritanceCharge
  | undetermined
  deriving DecidableEq, Repr

/-- Art. 1161, on the basis of inheritance only. The debt has already been
allocated to this heir. Subtract the Art. 1159 reserve included in their actual
receipt before computing the compulsory charge. The voluntary component records
only an offer from own funds towards debt above the gross receipt (Art. 1161(1)).
Renunciation requires verification, including Succession Interpretation I, Art. 32. -/
def heirCharge (position : HeirPosition) (allocatedDebt offeredExtra : Nat) : HeirCharge :=
  match position with
  | .accepted value protectedValue =>
    if protectedValue ≤ value then
      .accepting (min allocatedDebt (value - protectedValue)) (min offeredExtra (allocatedDebt - value))
    else .undetermined
  | .validRenunciation => .noInheritanceCharge
  | .unconfirmed => .undetermined

theorem accepting_heir_limits (value protectedValue debt offered : Nat) (bounded : protectedValue ≤ value) :
    let required := min debt (value - protectedValue)
    let extra := min offered (debt - value)
    heirCharge (.accepted value protectedValue) debt offered = .accepting required extra ∧
      required + protectedValue ≤ value ∧ required + extra ≤ debt ∧ extra ≤ offered := by
  simp only [heirCharge, ite_eq_left bounded, true_and]
  exact ⟨by omega, by omega, Nat.min_le_left ..⟩

/-- If the receipt consists entirely of the Art. 1159 reserve, the compulsory
charge is zero. A reserve exceeding the entire receipt is inconsistent. -/
theorem protected_receipt (value debt offered : Nat) :
    heirCharge (.accepted value value) debt offered = .accepting 0 (min offered (debt - value)) ∧
    ∀ keep, value < keep → heirCharge (.accepted value keep) debt offered = .undetermined := by
  constructor
  · simp [heirCharge]
  · intro keep h
    simp [heirCharge, Nat.not_le.mpr h]

theorem renunciation_needs_confirmation (debt offered : Nat) :
    heirCharge .validRenunciation debt offered = .noInheritanceCharge ∧
    heirCharge .unconfirmed debt offered = .undetermined := ⟨rfl, rfl⟩

/-- Art. 1162. Cash remaining after all prior reservations, aggregate outstanding
taxes and debts, and the otherwise executable cash legacy, in the same unit.
This is an upper bound on executing that legacy. -/
def cashLegacyCap (available debt promised : Nat) : Nat := min promised (available - debt)

theorem cash_legacy_exact_limit (available debt promised amount : Nat) :
    amount ≤ cashLegacyCap available debt promised ↔
      amount ≤ promised ∧ amount + min debt available ≤ available := by
  unfold cashLegacyCap
  omega

theorem reserved_cash_legacy (estate keep debt promised : Nat) (bounded : keep ≤ estate)
    (assessed : estate = 0 ∨ 0 < keep) :
    (debtPool estate true true (some keep)).map (fun available => cashLegacyCap available debt promised) =
      some (min promised (estate - keep - debt)) := by
  simp [debtPool, bounded, assessed, cashLegacyCap]

structure MixedCharges where
  intestatePaid : Nat
  laterNumerators : List Nat
  denominator : Nat
  unpaid : Nat
  deriving DecidableEq, Repr

private def allocateMixed (debt intestate : Nat) (values : List Nat) : MixedCharges :=
  let total := values.sum
  let laterPaid := min (debt - intestate) total
  ⟨min debt intestate, values.map (laterPaid * ·), max 1 total, debt - intestate - total⟩

/-- Art. 1163. `mixed` confirms that legal succession coexists with testamentary
succession or a legacy. The disjoint values available to bear this debt are
already established after any necessary reservations. One entry per testamentary
or legacy share, in input order, for any number of recipients. The intestate
pool is charged collectively; its internal allocation is a separate question. -/
def mixedSettlement (mixed : Bool) (debt intestate : Nat) (values : List Nat) : Option MixedCharges :=
  if mixed ∧ values ≠ [] then some (allocateMixed debt intestate values) else none

theorem mixed_domain (mixed : Bool) (debt intestate : Nat) (values : List Nat) :
    (mixedSettlement mixed debt intestate values).isSome = true ↔ mixed = true ∧ values ≠ [] := by
  unfold mixedSettlement
  split <;> simp_all

private theorem scaled_sum (k : Nat) (xs : List Nat) : (xs.map (k * ·)).sum = k * xs.sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

private theorem allocation_of_result {d s : Nat} {vs : List Nat} {r : MixedCharges}
    (h : mixedSettlement true d s vs = some r) : r = allocateMixed d s vs := by
  unfold mixedSettlement at h
  split at h <;> simp_all

theorem mixed_priority_and_shares (d s : Nat) (vs : List Nat) (r : MixedCharges)
    (h : mixedSettlement true d s vs = some r) :
    r.intestatePaid = min d s ∧ r.denominator = max 1 vs.sum ∧
    r.laterNumerators = vs.map (min (d - s) vs.sum * ·) ∧ r.unpaid = d - s - vs.sum := by
  rw [allocation_of_result h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem mixed_conservation (d s : Nat) (vs : List Nat) (r : MixedCharges)
    (h : mixedSettlement true d s vs = some r) :
    0 < r.denominator ∧ r.intestatePaid * r.denominator + r.laterNumerators.sum +
      r.unpaid * r.denominator = d * r.denominator := by
  obtain ⟨hs, hd, hv, hu⟩ := mixed_priority_and_shares d s vs r h
  rw [hs, hd, hv, hu, scaled_sum]
  constructor
  · omega
  · have bal : min d s + min (d - s) vs.sum + (d - s - vs.sum) = d := by omega
    by_cases z : vs.sum = 0
    · simp [z] at bal ⊢; omega
    · rw [Nat.max_eq_right (show 1 ≤ vs.sum by omega), ← Nat.add_mul, ← Nat.add_mul, bal]

theorem mixed_individual_cap (d s : Nat) (vs : List Nat) (r : MixedCharges)
    (h : mixedSettlement true d s vs = some r) (value : Nat) (member : value ∈ vs) :
    let n := min (d - s) vs.sum * value
    n ∈ r.laterNumerators ∧ n ≤ value * r.denominator := by
  obtain ⟨_, hd, hv, _⟩ := mixed_priority_and_shares d s vs r h
  dsimp
  rw [hv, hd]
  constructor
  · exact List.mem_map.mpr ⟨value, member, rfl⟩
  · rw [Nat.mul_comm value]
    exact Nat.mul_le_mul_right value (Nat.le_trans (Nat.min_le_right ..) (Nat.le_max_right ..))

theorem mixed_cash_example :
    let r := mixedSettlement true 90_000_000 60_000_000 [30_000_000, 30_000_000]
    r = some ⟨60_000_000, [15_000_000 * 60_000_000, 15_000_000 * 60_000_000], 60_000_000, 0⟩ ∧
    mixedSettlement true 2 1 [1, 2] = some ⟨1, [1, 2], 3, 0⟩ := by decide

example : ownership 0 1 0 0 .defaultHalf = some ⟨1, 0, 1⟩ ∧
    debtPool 100 true true none = none ∧ debtPool 100 true true (some 25) = some 75 ∧
    heirCharge (.accepted 25 25) 30 0 = .accepting 0 0 ∧
    heirCharge (.accepted 25 26) 30 0 = .undetermined ∧
    heirCharge (.accepted 20_000_000 0) 30_000_000 15_000_000 = .accepting 20_000_000 10_000_000 ∧
    cashLegacyCap 75 65 25 = 10 ∧ cashLegacyCap 75 80 25 = 0 := by decide

end CnLaw.Semantics.EstateDebts
