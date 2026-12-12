/-!
基层法院管辖的成年自然人公诉案。刑诉法（2018 年修正）第 214–216、220 条，
最高法刑诉解释（2021 年施行）第 359、360、366 条。法源和输入范围见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.CriminalSummary

structure Defendant where
  confesses : Bool
  acceptsChargedFacts : Bool
  consents : Bool
  blindDeafOrMute : Bool
  partialMentalCapacity : Bool
  innocenceDefense : Bool
  possibleNonCrime : Bool

structure Facts where
  clearFacts : Bool
  sufficientEvidence : Bool
  majorSocialImpact : Bool
  otherwiseUnsuitable : Bool
  defendants : List Defendant

def passes (d : Defendant) : Bool :=
  d.confesses && d.acceptsChargedFacts && d.consents &&
    !(d.blindDeafOrMute || d.partialMentalCapacity || d.innocenceDefense || d.possibleNonCrime)

/-- 共同犯罪逐人核验。空名单不产生许可。 -/
def eligible (f : Facts) : Bool :=
  f.clearFacts && f.sufficientEvidence && !f.majorSocialImpact && !f.otherwiseUnsuitable &&
    !f.defendants.isEmpty && f.defendants.all passes

/-- 已依法评估的全案最重可能刑罚。有期徒刑按整月输入。 -/
inductive Exposure where
  | lighter
  | fixed (months : Nat)

def overThree : Exposure → Bool
  | .lighter => false
  | .fixed n => decide (3 * 12 < n)

inductive Bench where
  | singleOrPanel
  | panelOnly
  deriving DecidableEq, Repr

inductive Limit where
  | twentyDays
  | oneAndHalfMonths
  deriving DecidableEq, Repr

structure Plan where
  bench : Bench
  limitFromAcceptance : Limit
  prosecutorRequired : Bool
  deriving DecidableEq, Repr

/-- 若法院选择简易程序，给出审判组织及审限。extend 表示行使可用的延期权。 -/
def plan (f : Facts) (e : Exposure) (extend : Bool) : Option Plan :=
  if eligible f then
    some ⟨if overThree e then .panelOnly else .singleOrPanel,
      if overThree e && extend then .oneAndHalfMonths else .twentyDays, true⟩
  else none

theorem admission_iff (f : Facts) (e : Exposure) (x : Bool) :
    (plan f e x).isSome = true ↔
      f.clearFacts = true ∧ f.sufficientEvidence = true ∧ f.majorSocialImpact = false ∧
      f.otherwiseUnsuitable = false ∧ f.defendants ≠ [] ∧
      ∀ d ∈ f.defendants, d.confesses = true ∧ d.acceptsChargedFacts = true ∧
        d.consents = true ∧ d.blindDeafOrMute = false ∧ d.partialMentalCapacity = false ∧
        d.innocenceDefense = false ∧ d.possibleNonCrime = false := by
  simp [plan, apply_ite Option.isSome, eligible, passes, and_assoc]

theorem blocked_iff (f : Facts) (e : Exposure) (x : Bool) :
    plan f e x = none ↔ eligible f = false := by
  simp [plan]

theorem one_veto (f : Facts) (e : Exposure) (x : Bool) (d : Defendant)
    (hd : d ∈ f.defendants) (h : passes d = false) : plan f e x = none := by
  rw [blocked_iff]
  have noAll : f.defendants.all passes ≠ true :=
    fun ha => Bool.noConfusion (h.symm.trans (List.all_eq_true.mp ha d hd))
  simp [eligible, Bool.eq_false_iff.mpr noAll]

theorem duties (f : Facts) (e : Exposure) (x : Bool) (p : Plan)
    (h : plan f e x = some p) :
    p.prosecutorRequired = true ∧
    (p.bench = .panelOnly ↔ overThree e = true) ∧
    (p.limitFromAcceptance = .oneAndHalfMonths ↔ overThree e = true ∧ x = true) := by
  cases he : overThree e <;> cases x <;> cases hf : eligible f <;>
    simp [plan, hf, he] at h <;> subst p <;> simp

theorem ordinary_limit (f : Facts) (hf : eligible f = true) (e : Exposure)
    (h : overThree e = false) (x : Bool) :
    plan f e x = some ⟨.singleOrPanel, .twentyDays, true⟩ := by
  simp [plan, hf, h]

theorem fixed_boundary (f : Facts) (hf : eligible f = true) (n : Nat) (x : Bool) :
    (plan f (.fixed n) x = some ⟨.singleOrPanel, .twentyDays, true⟩ ↔ n ≤ 36) ∧
    (plan f (.fixed n) x =
      some ⟨.panelOnly, if x then .oneAndHalfMonths else .twentyDays, true⟩ ↔ 37 ≤ n) := by
  by_cases h : 36 < n <;> simp [plan, hf, overThree, h] <;> omega

/-- 独任中重新评估，仍适宜简易程序时必须转合议庭的充要条件。 -/
theorem reassessment (f : Facts) (old new : Nat) (x y : Bool)
    (h : plan f (.fixed old) x = some ⟨.singleOrPanel, .twentyDays, true⟩) :
    (plan f (.fixed new) y =
      some ⟨.panelOnly, if y then .oneAndHalfMonths else .twentyDays, true⟩) ↔
      old ≤ 36 ∧ 36 < new := by
  have hf : eligible f = true := by
    cases he : eligible f <;> simp_all [plan]
  rw [(fixed_boundary f hf new y).2]
  have := (fixed_boundary f hf old x).1.mp h
  omega

def sample : Facts :=
  ⟨true, true, false, false, [⟨true, true, true, false, false, false, false⟩]⟩

theorem adjacent_witness :
    plan sample (.fixed 36) true = some ⟨.singleOrPanel, .twentyDays, true⟩ ∧
    plan sample (.fixed 37) false = some ⟨.panelOnly, .twentyDays, true⟩ ∧
    plan sample (.fixed 37) true = some ⟨.panelOnly, .oneAndHalfMonths, true⟩ := by
  decide

end CnLaw.Semantics.CriminalSummary
