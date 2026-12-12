import CnLaw.Generated.CivilCommercial.CivilCodeTort
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.Organization

/-! 《民法典》第 1177 条。限于受害人已为保护自身权益采取措施且本条适用的情形。 -/
namespace CnLaw.Semantics.EmergencySelfHelp

open Organization

theorem sources_exist :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeTort.sec_1177 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeTort.sec_1177 [2]).isSome = true := by
  decide

/-- 采取措施时的评价。扣留侵权人的财物只是措施的一例。 -/
structure Action where
  lawfulInterestInfringed : FactStatus
  urgent : FactStatus
  noTimelyStateProtection : FactStatus
  hardToRemedyIfDelayed : FactStatus
  withinNecessaryScope : FactStatus
  reasonable : FactStatus

def conditions (a : Action) : List FactStatus :=
  [a.lawfulInterestInfringed, a.urgent, a.noTimelyStateProtection,
   a.hardToRemedyIfDelayed, a.withinNecessaryScope, a.reasonable]

def permission (a : Action) := FactStatus.all (conditions a)

theorem permission_iff (a : Action) :
    permission a = .established ↔
      a.lawfulInterestInfringed = .established ∧ a.urgent = .established ∧
      a.noTimelyStateProtection = .established ∧ a.hardToRemedyIfDelayed = .established ∧
      a.withinNecessaryScope = .established ∧ a.reasonable = .established := by
  simp [permission, conditions, FactStatus.all, FactStatus.and_eq_established_iff]

private theorem all_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ .negated ∈ xs := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    rw [FactStatus.all, List.mem_cons, ← ih]
    cases x <;> cases FactStatus.all xs <;> decide

theorem permission_boundary (a : Action) :
    (permission a = .negated ↔ .negated ∈ conditions a) ∧
    (permission a = .undetermined ↔
      .negated ∉ conditions a ∧ .undetermined ∈ conditions a) := by
  have hn := all_negated_iff (conditions a)
  have he := FactStatus.all_eq_established_iff (conditions a)
  unfold permission
  refine ⟨hn, ?_⟩
  constructor
  · intro h
    have n : .negated ∉ conditions a := by grind
    refine ⟨n, Classical.byContradiction ?_⟩
    intro hu
    have e := he.mpr (by intro x hx; cases x <;> grind)
    grind
  · rintro ⟨n, u⟩
    cases h : FactStatus.all (conditions a) <;> grind

/-- 只对许可成立的路径输出确定的义务判断，避免反推越界者免于请求。 -/
inductive RequestDuty where
  | fulfilled
  | breached
  | performanceUnknown
  | outsidePermissionProof
  deriving DecidableEq, Repr

/-- requested 指立即请求有关国家机关处理，迟延或未请求均为 negated。 -/
def requestDuty (a : Action) (requested : FactStatus) : RequestDuty :=
  if permission a = .established then
    match requested with
    | .established => .fulfilled
    | .negated => .breached
    | .undetermined => .performanceUnknown
  else .outsidePermissionProof

theorem permitted_requires_request (a : Action) (r : FactStatus)
    (h : permission a = .established) :
    requestDuty a r ≠ .outsidePermissionProof ∧
    (requestDuty a r = .fulfilled ↔ r = .established) ∧
    (requestDuty a r = .breached ↔ r = .negated) ∧
    (requestDuty a r = .performanceUnknown ↔ r = .undetermined) := by
  cases r <;> simp [requestDuty, h]

theorem outside_permission_iff (a : Action) (r : FactStatus) :
    requestDuty a r = .outsidePermissionProof ↔ permission a ≠ .established := by
  cases r <;> by_cases h : permission a = .established <;> simp [requestDuty, h]

/-- 第二款独立核查实际措施不当、他人损害及二者间的因果关系。 -/
structure Consequences where
  improper : FactStatus
  harmToAnother : FactStatus
  causalLink : FactStatus

def tortGround (c : Consequences) :=
  FactStatus.all [c.improper, c.harmToAnother, c.causalLink]

theorem tort_boundary (c : Consequences) :
    (tortGround c = .established ↔ c.improper = .established ∧
      c.harmToAnother = .established ∧ c.causalLink = .established) ∧
    (tortGround c = .negated ↔ c.improper = .negated ∨
      c.harmToAnother = .negated ∨ c.causalLink = .negated) := by
  constructor
  · simp [tortGround, FactStatus.all, FactStatus.and_eq_established_iff]
  · unfold tortGround
    rw [all_negated_iff]
    simp [eq_comm]

def assess (a : Action) (r : FactStatus) (c : Consequences) :=
  (permission a, requestDuty a r, tortGround c)

theorem omission_without_harm (a : Action) (c : Consequences)
    (h : permission a = .established) (hn : c.harmToAnother = .negated) :
    assess a .negated c = (.established, .breached, .negated) := by
  have ht := (tort_boundary c).2.mpr (.inr (.inl hn))
  simp [assess, h, requestDuty, ht]

theorem improper_harm_despite_request (a : Action) (r : FactStatus) :
    (assess a r ⟨.established, .established, .established⟩).2.2 = .established := by
  rfl

example : assess ⟨.established, .established, .established, .established, .established,
    .established⟩ .negated ⟨.negated, .negated, .undetermined⟩ =
    (.established, .breached, .negated) := by decide

end CnLaw.Semantics.EmergencySelfHelp
