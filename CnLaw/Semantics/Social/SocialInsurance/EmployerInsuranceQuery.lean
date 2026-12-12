import Init

/-!
《社会保险个人权益记录管理办法》（人社部令第14号，2011年7月1日起施行）
第2条、第15条第3款、第22条。仅处理参保用人单位以本款为依据的查询。
https://fgk.chinatax.gov.cn/zcfgk/c100013/c5195216/content.html
-/

namespace CnLaw.Semantics.EmployerInsuranceQuery

/-- Article 2, splitting item (2) to make the subsidy branch explicit. -/
inductive Field where
  | registration | contribution | relatedSubsidy
  | benefitEligibilityOrReceipt | contributionYearsOrAccount | other
  deriving DecidableEq

/-- One requesting employer and one employee. Each employee field has an assessed
    reference time, independent of the date the query is submitted. -/
inductive Entry where
  | ownContributions
  | employee (time : Nat) (field : Field)
  deriving DecidableEq

structure Request where
  insuredEmployer : Bool
  validProof : Bool
  wholeDatabaseExchange : Bool
  workedHere : Nat → Bool

def inScope (q : Request) : Entry → Bool
  | .ownContributions => true
  | .employee t f => q.workedHere t &&
    match f with
    | .registration | .contribution | .relatedSubsidy => true
    | _ => false

/-- Article 22 blocks a database exchange even if all supplied fields pass the filter. -/
def disclose (q : Request) (requested : List Entry) : List Entry :=
  if q.insuredEmployer && q.validProof && !q.wholeDatabaseExchange then
    requested.filter (inScope q)
  else []

theorem blocked (q : Request) (xs : List Entry)
    (h : q.insuredEmployer = false ∨ q.validProof = false ∨ q.wholeDatabaseExchange = true) :
    disclose q xs = [] := by
  rcases h with h | h | h <;> simp [disclose, h]

theorem own_iff (q : Request) (xs : List Entry) :
    .ownContributions ∈ disclose q xs ↔
      q.insuredEmployer = true ∧ q.validProof = true ∧ q.wholeDatabaseExchange = false ∧
      Entry.ownContributions ∈ xs := by
  unfold disclose
  split <;> simp_all [inScope, and_assoc]

theorem employee_iff (q : Request) (xs : List Entry) (t : Nat) (f : Field) :
    .employee t f ∈ disclose q xs ↔
      q.insuredEmployer = true ∧ q.validProof = true ∧ q.wholeDatabaseExchange = false ∧
      Entry.employee t f ∈ xs ∧ q.workedHere t = true ∧
      (f = .registration ∨ f = .contribution ∨ f = .relatedSubsidy) := by
  unfold disclose
  split <;> cases f <;> simp_all [inScope, and_assoc]

/-- A single assessed spell uses the first included and first excluded instants. -/
def singleSpell (start stop : Nat) : Request :=
  ⟨true, true, false, fun t => decide (start ≤ t ∧ t < stop)⟩

theorem spell_boundaries (start stop : Nat) (xs : List Entry) :
    disclose (singleSpell start stop)
      [.employee start .registration, .employee stop .relatedSubsidy] =
      (if start < stop then [.employee start .registration] else []) ∧
    (stop ≤ start → disclose (singleSpell start stop) xs =
      xs.filter (fun e => decide (e = .ownContributions))) := by
  constructor
  · by_cases h : start < stop <;> simp [disclose, singleSpell, inScope, h]
  · intro h
    simp only [disclose, singleSpell, Bool.not_false, Bool.and_self, ite_true]
    congr 1
    funext e
    cases e with
    | ownContributions => rfl
    | employee t f =>
      have hn : ¬(start ≤ t ∧ t < stop) := fun p => Nat.not_lt_of_ge (Nat.le_trans h p.1) p.2
      simp [inScope, hn]

theorem july_hire :
    disclose ⟨true, true, false, fun month => decide (7 ≤ month)⟩
      [.employee 6 .contribution, .employee 8 .contribution,
       .employee 8 .benefitEligibilityOrReceipt] = [.employee 8 .contribution] := by decide

end CnLaw.Semantics.EmployerInsuranceQuery
