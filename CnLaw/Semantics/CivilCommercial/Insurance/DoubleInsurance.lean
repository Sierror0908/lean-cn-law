import Std

/-! Insurance Law (2015 edition), Article 56(2), (4). All monetary inputs are in fen. -/
namespace CnLaw.Semantics.DoubleInsurance

inductive InterestBasis where
  | ownership | carrierLiability | other (id : Nat)
  deriving DecidableEq, Repr

/-- The person whose interest the policy covers, and the legal basis of that interest. -/
structure InsurableInterest where
  holder : Nat
  basis : InterestBasis
  deriving DecidableEq, Repr

/-- Compare the overlapping subject and event at the time of the loss. Record the contracting
    party separately. An unresolved insured interest must be supplied as `none`. -/
structure Risk where
  policyholder : Nat
  subjectMatter : Nat
  interest : Option InsurableInterest
  insuredEvent : Nat
  deriving DecidableEq, Repr

/-- One established, positive effective sum insured per distinct insurer in the candidate group.
    Consolidate the same insurer's cover for the same risk before submitting the ledger. -/
structure Cover where
  insurer : Nat
  risk : Risk
  sumInsuredFen : Nat
  deriving Repr

structure Portfolio where
  rows : List Cover
  valueFen : Nat
  /-- Number of distinct effective contracts represented by the submitted cover on the overlap
      at the event. Several co-insurers can sign one policy. Supply `none` if the count is unresolved. -/
  policyCount : Option Nat
  deriving Repr

def totalInsured (rows : List Cover) : Nat := (rows.map Cover.sumInsuredFen).sum

def validLedger (p : Portfolio) : Bool :=
  decide (p.rows.map Cover.insurer).Nodup && p.rows.all (fun r => 0 < r.sumInsuredFen) &&
    (p.rows.isEmpty || 0 < p.valueFen) &&
    p.policyCount.all (fun count => p.rows.isEmpty == (count == 0))

private def allEqual {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (y = x))

private theorem allEqual_members {α : Type} [DecidableEq α] {xs : List α}
    (h : allEqual xs = true) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at ha
  | cons x xs =>
    have eqHead : ∀ y ∈ x :: xs, y = x := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact of_decide_eq_true (List.all_eq_true.mp h y hy)
    exact (eqHead a ha).trans (eqHead b hb).symm

/-- Only established interests can contradict one another. Subject and event are established
    identities in each row, so a mismatch there also rules out this particular group. -/
def compatibleRisk (rows : List Cover) : Bool :=
  allEqual (rows.map (fun r => (r.risk.subjectMatter, r.risk.insuredEvent))) &&
    allEqual (rows.filterMap (fun r => r.risk.interest))

def interestsEstablished (rows : List Cover) : Bool := rows.all (fun r => r.risk.interest.isSome)

def sameRisk (rows : List Cover) : Bool := compatibleRisk rows && interestsEstablished rows

/-- Independent numerical conditions in paragraph 4. Distinct insurer IDs are checked by the ledger. -/
def exceedsValueWithMultipleInsurers (p : Portfolio) : Prop :=
  2 ≤ p.rows.length ∧ p.valueFen < totalInsured p.rows

instance (p : Portfolio) : Decidable (exceedsValueWithMultipleInsurers p) := by
  unfold exceedsValueWithMultipleInsurers; infer_instance

def multipleContracts (p : Portfolio) : Option Bool := p.policyCount.map (fun count => decide (2 ≤ count))

/-- Substantive conditions that established facts have not ruled out. The ledger is checked separately. -/
def definitionStillPossible (p : Portfolio) : Prop :=
  exceedsValueWithMultipleInsurers p ∧ compatibleRisk p.rows = true ∧ multipleContracts p ≠ some false

instance (p : Portfolio) : Decidable (definitionStillPossible p) := by
  unfold definitionStillPossible; infer_instance

/-- Paragraph 4's requirements for the submitted candidate group on the identified overlap under
    ordinary property insurance. A qualifying subset establishes at least two distinct contracts and
    insurers whose total cover exceeds the value. Failure on a subset leaves other cover open. Settlement
    separately checks that the roster is complete before determining anyone's share. -/
def Qualifies (p : Portfolio) : Prop :=
  validLedger p = true ∧ exceedsValueWithMultipleInsurers p ∧ sameRisk p.rows = true ∧
    multipleContracts p = some true

instance (p : Portfolio) : Decidable (Qualifies p) := by unfold Qualifies; infer_instance

/-- Marine insurance and other regimes require their own applicable rules. -/
inductive Regime where
  | ordinaryProperty | marine | other | unknown
  deriving DecidableEq, Repr

/-- Completeness concerns all effective insurers for the risk, including those absent from a claim. -/
inductive Roster where
  | complete | incomplete | unknown
  deriving DecidableEq, Repr

inductive Terms where
  | unresolved | statutoryDefault | otherAgreement
  deriving DecidableEq, Repr

/-- Each identified insurer pays its numerator divided by the common denominator, in fen. -/
structure Allocation where
  denominator : Nat
  positive : 0 < denominator
  numerators : List (Nat × Nat)
  deriving DecidableEq, Repr

inductive Decision where
  | pending
  | outsideRegime
  | invalidLedger
  | outsideDefinition
  | aboveCeiling (valueFen : Nat)
  | referToContract (approvedFen : Nat)
  | statutory (allocation : Allocation)
  deriving DecidableEq, Repr

private def proportional (p : Portfolio) (paid : Nat) (h : Qualifies p)
    (_withinValue : paid ≤ p.valueFen) : Allocation :=
  ⟨totalInsured p.rows, Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.1.2,
    p.rows.map (fun r => (r.insurer, paid * r.sumInsuredFen))⟩

/-- Settlement needs every effective insurer for the same risk. Two known insurers can already
    exceed the value, but an incomplete roster leaves their final shares undetermined. -/
def settle (regime : Regime) (roster : Roster) (facts : Option Portfolio)
    (assessedFen : Option Nat) (terms : Terms) : Decision :=
  match regime, roster, facts with
  | .marine, _, _ | .other, _, _ => .outsideRegime
  | .ordinaryProperty, .complete, some p =>
    if h : Qualifies p then
      match assessedFen with
      | none => .pending
      | some amount =>
        if ha : amount > p.valueFen then .aboveCeiling p.valueFen
        else match terms with
          | .unresolved => .pending
          | .otherAgreement => .referToContract amount
          | .statutoryDefault => .statutory (proportional p amount h (Nat.le_of_not_gt ha))
    else if !validLedger p then .invalidLedger
    else if definitionStillPossible p then .pending
    else .outsideDefinition
  | _, _, _ => .pending

theorem regime_routes (r : Roster) (p : Option Portfolio) (a : Option Nat) (t : Terms) :
    settle .marine r p a t = .outsideRegime ∧ settle .other r p a t = .outsideRegime ∧
    settle .unknown r p a t = .pending := ⟨rfl, rfl, rfl⟩

theorem roster_routes (p : Option Portfolio) (a : Option Nat) (t : Terms) :
    settle .ordinaryProperty .incomplete p a t = .pending ∧
    settle .ordinaryProperty .unknown p a t = .pending := ⟨rfl, rfl⟩

theorem invalid_ledger (p : Portfolio) (h : validLedger p = false) (a : Option Nat)
    (t : Terms) : settle .ordinaryProperty .complete (some p) a t = .invalidLedger := by
  have hn : ¬ Qualifies p := by simp [Qualifies, h]
  simp [settle, hn, h]

theorem outside_definition (p : Portfolio) (a : Option Nat) (t : Terms)
    (hv : validLedger p = true) (hn : ¬ definitionStillPossible p) :
    settle .ordinaryProperty .complete (some p) a t = .outsideDefinition := by
  have hq : ¬ Qualifies p := fun h =>
    hn ⟨h.2.1, (Bool.and_eq_true_iff.mp h.2.2.1).1, by simp [h.2.2.2]⟩
  simp [settle, hq, hv, hn]

/-- Two established and distinct interests exclude the group, even if a third policy's interest
    has not yet been established. A narrower group must be assessed on its own complete roster. -/
theorem conflicting_interests (p : Portfolio) (hv : validLedger p = true)
    (r s : Cover) (hr : r ∈ p.rows) (hs : s ∈ p.rows) (i j : InsurableInterest)
    (hi : r.risk.interest = some i) (hj : s.risk.interest = some j) (hne : i ≠ j)
    (a : Option Nat) (t : Terms) :
    settle .ordinaryProperty .complete (some p) a t = .outsideDefinition := by
  apply outside_definition p a t hv
  intro ⟨_, hc, _⟩
  exact hne (allEqual_members (Bool.and_eq_true_iff.mp hc).2
    (List.mem_filterMap.mpr ⟨r, hr, hi⟩) (List.mem_filterMap.mpr ⟨s, hs, hj⟩))

/-- Missing interest evidence precludes qualification. An otherwise eligible complete ledger
    stays pending, even when an indemnity and the allocation terms have already been supplied. -/
theorem missing_interest (p : Portfolio) (r : Cover) (hr : r ∈ p.rows) (hi : r.risk.interest = none) :
    ¬ Qualifies p ∧ (validLedger p = true → definitionStillPossible p →
      ∀ a t, settle .ordinaryProperty .complete (some p) a t = .pending) := by
  have hq : ¬ Qualifies p := by
    intro h
    have known := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.2.2.1).2 r hr
    simp [hi] at known
  exact ⟨hq, fun hv hp a t => by simp [settle, hq, hv, hp]⟩

/-- Any number of co-insurers can be parties to one contract. Their distinct identities alone
    cannot establish that the insured risk was independently covered twice. -/
theorem single_contract_excluded (p : Portfolio) (hv : validLedger p = true)
    (hc : p.policyCount = some 1) (a : Option Nat) (t : Terms) :
    ¬ Qualifies p ∧ settle .ordinaryProperty .complete (some p) a t = .outsideDefinition := by
  have one : multipleContracts p = some false := by simp [multipleContracts, hc]
  exact ⟨by simp [Qualifies, one],
    outside_definition p a t hv (by simp [definitionStillPossible, one])⟩

theorem missing_policy_count (p : Portfolio) (hc : p.policyCount = none) :
    ¬ Qualifies p ∧ (validLedger p = true → exceedsValueWithMultipleInsurers p →
      compatibleRisk p.rows = true → ∀ a t, settle .ordinaryProperty .complete (some p) a t = .pending) := by
  have unknown : multipleContracts p = none := by simp [multipleContracts, hc]
  have hq : ¬ Qualifies p := by simp [Qualifies, unknown]
  exact ⟨hq, fun hv hm hr a t => by simp [settle, hq, hv, definitionStillPossible, hm, hr, unknown]⟩

/-- Changing the recorded contracting party independently in every row preserves both decisions. -/
theorem policyholder_invariant (p : Portfolio) (f : Cover → Nat) :
    let updated := {p with rows := p.rows.map (fun r => {r with risk := {r.risk with policyholder := f r}})}
    (Qualifies updated ↔ Qualifies p) ∧
      ∀ g roster a t, settle g roster (some updated) a t = settle g roster (some p) a t := by
  dsimp only
  constructor
  · simp [Qualifies, validLedger, exceedsValueWithMultipleInsurers, multipleContracts, totalInsured, sameRisk,
      compatibleRisk, interestsEstablished, List.map_map, List.filterMap_map, List.all_map, Function.comp_def]
  · intro g roster a t
    cases g <;> cases roster <;>
      simp [settle, proportional, Qualifies, definitionStillPossible, validLedger,
        exceedsValueWithMultipleInsurers, multipleContracts, totalInsured,
        sameRisk, compatibleRisk, interestsEstablished, List.map_map, List.filterMap_map,
        List.all_map, Function.comp_def]

/-- A zero insurance value cannot coexist with an established positive effective cover. -/
theorem zero_value_with_cover (r : Cover) (rs : List Cover) (count a : Option Nat) (t : Terms) :
    settle .ordinaryProperty .complete (some ⟨r :: rs, 0, count⟩) a t = .invalidLedger := by
  apply invalid_ledger
  simp [validLedger]

/-- In a complete ledger, zero contracts and an empty ledger must agree when the count is known.
    An incomplete roster still defers before judging whether its submitted rows are exhaustive. -/
theorem contract_count_ledger_boundaries (r : Cover) (rs : List Cover) (n value : Nat)
    (a : Option Nat) (t : Terms) :
    let empty := fun count => some (Portfolio.mk [] value count)
    settle .ordinaryProperty .complete (some ⟨r :: rs, value, some 0⟩) a t = .invalidLedger ∧
    settle .ordinaryProperty .complete (empty (some (n + 1))) a t = .invalidLedger ∧
    settle .ordinaryProperty .incomplete (empty (some (n + 1))) a t = .pending ∧
    settle .ordinaryProperty .complete (empty (some 0)) a t = .outsideDefinition ∧
    settle .ordinaryProperty .complete (empty none) a t = .outsideDefinition := by
  dsimp only
  refine ⟨invalid_ledger _ ?_ a t, invalid_ledger _ ?_ a t, rfl, ?_, ?_⟩
  · simp [validLedger]
  · simp [validLedger]
  all_goals
    apply outside_definition <;> simp [validLedger, definitionStillPossible, exceedsValueWithMultipleInsurers]

theorem equality_excluded (p : Portfolio) (h : totalInsured p.rows ≤ p.valueFen) :
    ¬ Qualifies p := fun hp => (Nat.not_lt.mpr h) hp.2.1.2

theorem missing_facts (a : Option Nat) (t : Terms) :
    settle .ordinaryProperty .complete none a t = .pending := rfl

theorem missing_indemnity (p : Portfolio) (h : Qualifies p) (t : Terms) :
    settle .ordinaryProperty .complete (some p) none t = .pending := by simp [settle, h]

theorem cap_all_terms (p : Portfolio) (h : Qualifies p) (a : Nat) (ha : p.valueFen < a)
    (t : Terms) : settle .ordinaryProperty .complete (some p) (some a) t = .aboveCeiling p.valueFen := by
  simp [settle, h, ha]

theorem within_ceiling_routes (p : Portfolio) (h : Qualifies p) (a : Nat) (ha : a ≤ p.valueFen) :
    settle .ordinaryProperty .complete (some p) (some a) .unresolved = .pending ∧
    settle .ordinaryProperty .complete (some p) (some a) .otherAgreement = .referToContract a ∧
    settle .ordinaryProperty .complete (some p) (some a) .statutoryDefault =
      .statutory ⟨totalInsured p.rows, Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.1.2,
        p.rows.map (fun r => (r.insurer, a * r.sumInsuredFen))⟩ := by
  simp [settle, h, Nat.not_lt.mpr ha, proportional]

private theorem allocation_details (g : Regime) (s : Roster) (p : Portfolio) (a : Nat) (t : Terms)
    (out : Allocation) (h : settle g s (some p) (some a) t = .statutory out) :
    out.denominator = totalInsured p.rows ∧
    out.numerators = p.rows.map (fun r => (r.insurer, a * r.sumInsuredFen)) ∧ a ≤ p.valueFen := by
  cases g <;> cases s <;> simp [settle] at h
  split at h
  · split at h
    · contradiction
    · cases t <;> simp at h
      subst out
      exact ⟨rfl, rfl, Nat.le_of_not_gt (by assumption)⟩
  · split at h <;> (try split at h) <;> contradiction

theorem insurer_share (g : Regime) (s : Roster) (p : Portfolio) (a : Nat) (t : Terms)
    (out : Allocation) (h : settle g s (some p) (some a) t = .statutory out)
    (r : Cover) (hr : r ∈ p.rows) :
    (r.insurer, a * r.sumInsuredFen) ∈ out.numerators ∧ out.denominator = totalInsured p.rows := by
  obtain ⟨hd, hn, _⟩ := allocation_details g s p a t out h
  rw [hn]
  exact ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, hd⟩

private theorem weighted_sum (rows : List Cover) (a : Nat) :
    (rows.map (fun r => a * r.sumInsuredFen)).sum = a * totalInsured rows := by
  induction rows with
  | nil => simp [totalInsured]
  | cons r rs ih => simpa [totalInsured, Nat.mul_add] using congrArg (a * r.sumInsuredFen + ·) ih

/-- Every statutory output, for any number of insurers, pays precisely the assessed indemnity
    when the fractions are added, and respects the aggregate value ceiling. -/
theorem statutory_conserves (g : Regime) (s : Roster) (p : Portfolio) (a : Nat) (t : Terms)
    (out : Allocation) (h : settle g s (some p) (some a) t = .statutory out) :
    (out.numerators.map Prod.snd).sum = a * out.denominator ∧ a ≤ p.valueFen := by
  obtain ⟨hd, hn, ha⟩ := allocation_details g s p a t out h
  rw [hd, hn]
  exact ⟨by simpa [List.map_map, Function.comp_def] using weighted_sum p.rows a, ha⟩

private def risk : Risk := ⟨1, 1, some ⟨1, .ownership⟩, 1⟩

private def twoInsurers (a b value : Nat) : Portfolio :=
  ⟨[⟨1, risk, a⟩, ⟨2, risk, b⟩], value, some 2⟩

/-- The example in ten-thousand yuan is converted to fen before calling the model. -/
theorem two_insurer_awards :
    let p := twoInsurers 80_000_000 40_000_000 100_000_000
    let d := totalInsured p.rows
    settle .ordinaryProperty .complete (some p) (some 60_000_000) .statutoryDefault =
      .statutory ⟨d, by decide, [(1, 40_000_000 * d), (2, 20_000_000 * d)]⟩ := by decide

private def threeInsurers (a b c : Nat) : Portfolio :=
  ⟨[⟨1, risk, a⟩, ⟨2, risk, b⟩, ⟨3, risk, c⟩], 100, some 3⟩

theorem three_equal_awards :
    let p := threeInsurers 50 50 50
    let d := totalInsured p.rows
    settle .ordinaryProperty .complete (some p) (some 90) .statutoryDefault =
      .statutory ⟨d, by decide, [(1, 30 * d), (2, 30 * d), (3, 30 * d)]⟩ := by decide

theorem three_unequal_awards :
    let p := threeInsurers 80 40 60
    let d := totalInsured p.rows
    settle .ordinaryProperty .complete (some p) (some 90) .statutoryDefault =
      .statutory ⟨d, by decide, [(1, 40 * d), (2, 20 * d), (3, 30 * d)]⟩ := by decide

/-- The first two insurers alone could change either qualification or the size of every award. -/
theorem incomplete_pairs_pending :
    settle .ordinaryProperty .incomplete (some (twoInsurers 50 50 100)) (some 90) .statutoryDefault =
      .pending ∧
    settle .ordinaryProperty .incomplete (some (twoInsurers 80 40 100)) (some 90) .statutoryDefault =
      .pending := by decide

theorem definition_boundaries :
    ¬ Qualifies (twoInsurers 80 20 100) ∧
    ¬ Qualifies ⟨[⟨1, risk, 120⟩], 100, some 2⟩ ∧
    ¬ Qualifies ⟨[⟨1, risk, 80⟩, ⟨1, risk, 40⟩], 100, some 2⟩ ∧
    Qualifies ⟨[⟨1, risk, 80⟩, ⟨2, {risk with policyholder := 2}, 40⟩], 100, some 2⟩ ∧
    ¬ Qualifies ⟨[⟨1, risk, 80⟩, ⟨2, {risk with subjectMatter := 2}, 40⟩], 100, some 2⟩ ∧
    ¬ Qualifies ⟨[⟨1, risk, 80⟩, ⟨2, {risk with interest := some ⟨2, .ownership⟩}, 40⟩], 100, some 2⟩ ∧
    ¬ Qualifies ⟨[⟨1, risk, 80⟩, ⟨2, {risk with insuredEvent := 2}, 40⟩], 100, some 2⟩ ∧
    settle .ordinaryProperty .complete (some (threeInsurers 80 40 0)) (some 90) .statutoryDefault =
      .invalidLedger ∧
    Qualifies (twoInsurers 80 21 100) := by decide

/-- Two contracting parties insure the same equipment against the same accident. Vary only the
    interest covered by the second policy. Both amount and terms are known in every example. -/
theorem interest_settlement_routes :
    let route := fun interest =>
      let second := {risk with policyholder := 2, interest}
      settle .ordinaryProperty .complete (some ⟨[⟨1, risk, 80⟩, ⟨2, second, 40⟩], 100, some 2⟩)
        (some 90) .statutoryDefault
    route (some ⟨1, .ownership⟩) = .statutory ⟨120, by decide, [(1, 7200), (2, 3600)]⟩ ∧
    route (some ⟨2, .ownership⟩) = .outsideDefinition ∧
    route (some ⟨1, .carrierLiability⟩) = .outsideDefinition ∧
    route none = .pending := by decide

/-- Hold three insurers and their total of 180 against value 100 fixed. A single co-insurance
    contract, two independent contracts and unidentified contracts take three distinct routes. -/
theorem coinsurance_contract_routes :
    let route := fun count =>
      settle .ordinaryProperty .complete (some {threeInsurers 80 40 60 with policyCount := count})
        (some 90) .statutoryDefault
    route (some 1) = .outsideDefinition ∧
    route (some 2) = .statutory ⟨180, by decide, [(1, 7200), (2, 3600), (3, 5400)]⟩ ∧
    route none = .pending := by decide

theorem fractional_fen :
    settle .ordinaryProperty .complete (some (twoInsurers 1 1 1)) (some 1) .statutoryDefault =
      .statutory ⟨2, by decide, [(1, 1), (2, 1)]⟩ := by decide

theorem zero_and_ceiling :
    let p := some (twoInsurers 1 1 1)
    settle .ordinaryProperty .complete p (some 0) .statutoryDefault =
      .statutory ⟨2, by decide, [(1, 0), (2, 0)]⟩ ∧
    settle .ordinaryProperty .complete p (some 1) .otherAgreement = .referToContract 1 ∧
    settle .ordinaryProperty .complete p (some 2) .otherAgreement = .aboveCeiling 1 := by decide

end CnLaw.Semantics.DoubleInsurance
