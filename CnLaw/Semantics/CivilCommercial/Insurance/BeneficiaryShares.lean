import Std

/-! Personal insurance. Interpretation III, Art. 12, Insurance Law, Arts. 40 and 42.
The input concerns a single currently payable tier and, if ordered, its immediate successor. -/
namespace CnLaw.Semantics.BeneficiaryShares

inductive Treatment where
  | absent | unclear | agreed
  deriving DecidableEq

inductive Status where
  | eligible | diedBeforeEvent | waived | legallyDisqualified
  deriving DecidableEq

structure Person where
  id : Nat
  status : Status
  /-- Positive relative units within this tier, or absent throughout for equal division. -/
  units : Option Nat

structure Case where
  treatment : Treatment
  fixedShares : Bool
  current : List Person
  /-- No order means a single pool. An ordered designation may have no further tier. -/
  successor : Option (List Person)

def eligible (p : Person) : Bool := decide (p.status = .eligible)

def Case.recipients (c : Case) : List Person :=
  let peers := c.current.filter eligible
  if peers.isEmpty then (c.successor.getD []).filter eligible else peers

def Case.people (c : Case) := c.current ++ c.successor.getD []

def weight (p : Person) := p.units.getD 1

def validUnits (fixed : Bool) (p : Person) : Bool :=
  p.units.isSome == fixed && decide (0 < weight p)

def admissible (c : Case) : Bool :=
  c.treatment != .agreed && decide (c.people.map Person.id).Nodup &&
    c.people.all (validUnits c.fixedShares) && c.current.any (!eligible ·) &&
    !c.recipients.isEmpty

/-- Each pair holds an ID and a numerator in fen over the shared denominator. -/
structure Division where
  denominator : Nat
  entries : List (Nat × Nat)
  deriving DecidableEq, Repr

def divide (fen : Nat) (c : Case) : Option Division :=
  if admissible c then
    some ⟨(c.recipients.map weight).sum, c.recipients.map (fun p => (p.id, fen * weight p))⟩
  else none

theorem rejected_iff (fen : Nat) (c : Case) :
    divide fen c = none ↔
      c.treatment = .agreed ∨ ¬ (c.people.map Person.id).Nodup ∨
      (∃ p ∈ c.people, validUnits c.fixedShares p = false) ∨
      (∀ p ∈ c.current, eligible p = true) ∨ c.recipients = [] := by
  have fail : divide fen c = none ↔ admissible c = false := by
    unfold divide
    split <;> simp_all
  rw [fail]
  simp only [admissible, Bool.and_eq_false_iff, List.all_eq_false, List.any_eq_false]
  simp [or_assoc]

theorem same_order (c : Case) (p : Person) (hp : p ∈ c.current) (he : eligible p = true) :
    c.recipients = c.current.filter eligible := by
  have hn := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp, he⟩)
  simp [Case.recipients, hn]

theorem next_order (c : Case) (h : ∀ p ∈ c.current, eligible p = false) :
    c.recipients = (c.successor.getD []).filter eligible := by
  have hem : c.current.filter eligible = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hm, he⟩ := List.mem_filter.mp hp
    simp [h p hm] at he
  simp [Case.recipients, hem]

private theorem selected {c : Case} {p : Person} (hp : p ∈ c.recipients) :
    p ∈ c.people ∧ eligible p = true := by
  simp only [Case.recipients] at hp
  split at hp <;> obtain ⟨hm, he⟩ := List.mem_filter.mp hp <;> simp [Case.people, hm, he]

variable {c : Case} {fen : Nat} {d : Division}

private theorem accepted (h : divide fen c = some d) :
    (c.people.map Person.id).Nodup ∧
    (∀ p ∈ c.people, validUnits c.fixedShares p = true) ∧ c.recipients ≠ [] ∧
    d.denominator = (c.recipients.map weight).sum ∧
    d.entries = c.recipients.map (fun p => (p.id, fen * weight p)) := by
  unfold divide at h
  split at h
  · rename_i ok
    simp [admissible] at ok
    cases h
    exact ⟨ok.1.1.1.2, ok.1.1.2, ok.2, rfl, rfl⟩
  · contradiction

theorem successor_excluded (h : divide fen c = some d)
    (p : Person) (hp : p ∈ c.current) (he : eligible p = true)
    (q : Person) (hq : q ∈ c.successor.getD []) :
    q.id ∉ d.entries.map Prod.fst := by
  obtain ⟨uniq, _, _, _, entries⟩ := accepted h
  rw [entries, same_order c p hp he, List.map_map]
  simp only [Case.people, List.map_append, List.nodup_append] at uniq
  intro hm
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp hm
  exact uniq.2.2 _ (List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, eq⟩)
    q.id (List.mem_map.mpr ⟨q, hq, rfl⟩) rfl

theorem allocation (h : divide fen c = some d) (p : Person) (hp : p ∈ c.recipients) :
    eligible p = true ∧
    (if c.fixedShares then p.units = some (weight p) else weight p = 1) ∧
    (p.id, fen * weight p) ∈ d.entries := by
  obtain ⟨_, valid, _, _, entries⟩ := accepted h
  obtain ⟨hm, he⟩ := selected hp
  refine ⟨he, ?_, entries.symm ▸ List.mem_map.mpr ⟨p, hp, rfl⟩⟩
  have hv := valid p hm
  cases hf : c.fixedShares <;> cases hu : p.units <;>
    simp [validUnits, weight, hf, hu] at hv ⊢

theorem conservation (h : divide fen c = some d) :
    0 < d.denominator ∧ (d.entries.map Prod.snd).sum = fen * d.denominator := by
  obtain ⟨_, valid, ne, den, entries⟩ := accepted h
  rw [den, entries, List.map_map]
  constructor
  · cases hr : c.recipients with
    | nil => contradiction
    | cons p ps =>
      have hv := valid p (selected (c := c) (p := p) (by simp [hr])).1
      simp [validUnits] at hv
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_pos_left hv.2 _
  · generalize c.recipients = ps
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih, Function.comp_apply]

/-- Cross-multiplied identity for a surviving peer. With surviving weight S and
departing weight X, the final share w/S equals w/(S+X) plus X/(S+X) times w/S. -/
theorem original_plus_increment (h : divide fen c = some d) (p : Person)
    (hp : p ∈ c.current) (he : eligible p = true) :
    let x := ((c.current.filter (!eligible ·)).map weight).sum
    let total := (c.current.map weight).sum
    (p.id, fen * weight p) ∈ d.entries ∧
      fen * weight p * total =
        fen * weight p * d.denominator + fen * weight p * x := by
  have splitSum (ps : List Person) :
      (ps.map weight).sum = ((ps.filter eligible).map weight).sum +
        ((ps.filter (!eligible ·)).map weight).sum := by
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      cases ha : eligible a <;> simp [ha, ih] <;> omega
  have mem : p ∈ c.recipients := by
    rw [same_order c p hp he]
    exact List.mem_filter.mpr ⟨hp, he⟩
  refine ⟨(allocation h p mem).2.2, ?_⟩
  rw [(accepted h).2.2.2.1, same_order c p hp he, splitSum c.current, Nat.mul_add]

theorem zero_pool (h : divide 0 c = some d) :
    ∀ entry ∈ d.entries, entry.2 = 0 := by
  rw [(accepted h).2.2.2.2]
  simp

def sample : Case :=
  ⟨.absent, true, [⟨1, .diedBeforeEvent, some 50⟩, ⟨2, .eligible, some 30⟩,
    ⟨3, .eligible, some 20⟩], some [⟨4, .eligible, some 100⟩]⟩

example : divide 10000000 sample = some ⟨50, [(2, 300000000), (3, 200000000)]⟩ := by decide

example : divide 1 ⟨.unclear, false, [⟨1, .waived, none⟩],
    some [⟨2, .eligible, none⟩, ⟨3, .eligible, none⟩]⟩ = some ⟨2, [(2, 1), (3, 1)]⟩ := by decide

example : divide 10 ⟨.absent, false, [⟨1, .legallyDisqualified, none⟩,
    ⟨2, .eligible, none⟩], none⟩ = some ⟨1, [(2, 10)]⟩ := by decide

example : divide 10 { sample with successor := none } =
    some ⟨50, [(2, 300), (3, 200)]⟩ := by decide

end CnLaw.Semantics.BeneficiaryShares
