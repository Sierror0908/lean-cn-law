import CnLaw.Generated.Social.SocialInsuranceHandlingArticle55
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 《社会保险经办条例》第55条（2023-12-01施行）。只计算本条通常后果，
不处理上位法适用、减免、重复处罚或具体裁量。金额均为分。 -/
namespace CnLaw.Semantics.SocialInsuranceFundFraud

def source : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.SocialInsuranceHandlingArticle55.sec_55 [1]

theorem source_exists : source.isSome = true := by decide

/-- Externally classified under Arts. 55 and 61. The last case requires a confirmed
non-provider, e.g. a handling agency. Unknown status must be resolved first. -/
inductive Actor where
  | designatedMedicalOrPharmacy
  | otherServiceProvider
  | nonProvider
  deriving DecidableEq, Repr

/-- Suspension covers only fund-related services of responsible departments.
The handling agency terminates agreements. The first branch records the statutory
range up to termination, without deciding when termination follows. -/
inductive ServiceMeasure where
  | suspendUpToTermination (minMonths maxMonths : Nat)
  | terminateAgreement
  | noProviderClause
  deriving DecidableEq, Repr

def measure : Actor → ServiceMeasure
  | .designatedMedicalOrPharmacy => .suspendUpToTermination 6 12
  | .otherServiceProvider => .terminateAgreement
  | .nonProvider => .noProviderClause

structure Outcome where
  returnFen : Nat
  minFineFen : Nat
  maxFineFen : Nat
  service : ServiceMeasure
  deriving DecidableEq, Repr

/-- The competent human resources and social security or healthcare security
department orders return and imposes the fine within its remit. Established means
actual fraudulent fund expenditure, including by forged evidence or other means. -/
def assess (established : Bool) (amount : Nat) (actor : Actor) : Option Outcome :=
  if established && amount > 0 then
    some ⟨amount, 2 * amount, 5 * amount, measure actor⟩
  else none

theorem no_result_iff (b : Bool) (n : Nat) (a : Actor) :
    assess b n a = none ↔ b = false ∨ n = 0 := by
  cases b <;> simp [assess]

theorem established_result (n : Nat) (h : 0 < n) (a : Actor) :
    assess true n a = some ⟨n, 2 * n, 5 * n, measure a⟩ := by
  simp [assess, h]

def Outcome.inFineBand (o : Outcome) (fine : Nat) : Bool :=
  o.minFineFen ≤ fine && fine ≤ o.maxFineFen

theorem fine_iff {b : Bool} {n : Nat} {a : Actor} {o : Outcome}
    (h : assess b n a = some o) (fine : Nat) :
    o.inFineBand fine = true ↔ 2 * n ≤ fine ∧ fine ≤ 5 * n := by
  unfold assess at h
  split at h
  · cases h
    simp [Outcome.inFineBand]
  · contradiction

theorem fine_boundaries (n : Nat) (hn : 0 < n) (a : Actor) :
    ∃ o, assess true n a = some o ∧ o.returnFen = n ∧
      o.inFineBand (2 * n - 1) = false ∧ o.inFineBand (2 * n) = true ∧
      o.inFineBand (5 * n) = true ∧ o.inFineBand (5 * n + 1) = false := by
  rw [established_result n hn]
  simp [Outcome.inFineBand] <;> omega

theorem service_routes (a : Actor) :
    (measure a = .suspendUpToTermination 6 12 ↔ a = .designatedMedicalOrPharmacy) ∧
    (measure a = .terminateAgreement ↔ a = .otherServiceProvider) ∧
    (measure a = .noProviderClause ↔ a = .nonProvider) := by
  cases a <;> simp [measure]

def ServiceMeasure.includesSuspension (s : ServiceMeasure) (months : Nat) : Bool :=
  match s with
  | .suspendUpToTermination lo hi => lo ≤ months && months ≤ hi
  | _ => false

theorem suspension_iff (a : Actor) (months : Nat) :
    (measure a).includesSuspension months = true ↔
      a = .designatedMedicalOrPharmacy ∧ 6 ≤ months ∧ months ≤ 12 := by
  cases a <;> simp [measure, ServiceMeasure.includesSuspension]

/-- Test the final sentence for one person in an established case.
Revocation lies with the relevant competent authority. -/
def revokeQualification (responsibleLeader directlyResponsible qualified : Bool) : Bool :=
  (responsibleLeader || directlyResponsible) && qualified

theorem revocation_iff (leader direct qualified : Bool) :
    revokeQualification leader direct qualified = true ↔
      (leader = true ∨ direct = true) ∧ qualified = true := by
  simp [revokeQualification]

theorem other_provider_example :
    assess true 2000000 .otherServiceProvider =
      some ⟨2000000, 4000000, 10000000, .terminateAgreement⟩ := by decide

end CnLaw.Semantics.SocialInsuranceFundFraud
