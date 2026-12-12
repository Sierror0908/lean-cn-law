import CnLaw.Semantics.CivilCommercial.Property.RegistryProtectionBonaFide

namespace CnLaw.Semantics.ObjectionRemedies

open RegistryProtectionBonaFide

/-! 《民法典》第 220、311 条与物权编解释（一）第 1–3、14–15、17、20 条。
沿用无期间顺延的日序模型。仅讨论普通民事确权之诉，其他受理条件均已满足，
不涉及仲裁、重复起诉或其他程序障碍。第 2 条的两项证明均针对审理时的权属。
-/

inductive Joinder where
  | notRequested
  | requestedOnly
  | requestedAndHeardTogether
  deriving DecidableEq, Repr

structure Claim where
  registered : Nat
  filed : Nat
  recordMismatchProved : Bool
  currentRightProved : Bool
  joinder : Joinder

def Claim.entry (claim : Claim) : ObjectionReg :=
  ⟨some claim.registered, some claim.filed⟩

inductive ClaimRoute where
  | administrativeJoinder
  | civilReview
  | civilSupport
  deriving DecidableEq, Repr

def route (claim : Claim) : ClaimRoute :=
  if claim.joinder = .requestedAndHeardTogether then .administrativeJoinder
  else if claim.recordMismatchProved && claim.currentRightProved then .civilSupport
  else .civilReview

theorem late_filing_no_revival (claim : Claim) (day : Nat)
    (late : claim.registered + 15 < claim.filed) (afterFiling : claim.filed ≤ day) :
    isObjectionValid claim.entry day = false := by
  simp [isObjectionValid, Claim.entry, show ¬ day < claim.registered by omega,
    show ¬ claim.filed ≤ claim.registered + 15 by omega,
    show ¬ day ≤ claim.registered + 15 by omega]

theorem expiry_does_not_bar_review (claim : Claim)
    (late : claim.registered + 15 < claim.filed)
    (separate : claim.joinder ≠ .requestedAndHeardTogether) :
    isObjectionValid claim.entry claim.filed = false ∧
    (route claim = .civilReview ∨ route claim = .civilSupport) := by
  refine ⟨late_filing_no_revival claim _ late (Nat.le_refl _), ?_⟩
  simp only [route, separate, ite_false]
  split <;> simp

theorem support_route_iff (claim : Claim) :
    route claim = .civilSupport ↔ claim.joinder ≠ .requestedAndHeardTogether ∧
      claim.recordMismatchProved = true ∧ claim.currentRightProved = true := by
  cases claim with
  | mk registered filed mismatch current joined =>
    cases joined <;> cases mismatch <;> cases current <;> simp [route]

theorem joinder_iff (claim : Claim) :
    route claim = .administrativeJoinder ↔ claim.joinder = .requestedAndHeardTogether := by
  unfold route
  split <;> simp_all
  split <;> simp

/-! 受让时点取完成转移登记时。日期相同须外部核实先后，已在完成时知情才计入当日，
完成后才知情的同日事实不作为当时知情输入。其余恶意、重大过失仍由原案输入。
-/

structure Evidence where
  knewWrongHolder : Option Nat
  knewOtherRight : Option Nat
  shouldHaveKnownProved : Bool

def knownBy (day : Nat) (firstKnown : Option Nat) : Bool :=
  firstKnown.any (fun known => decide (known ≤ day))

def blocked (evidence : Evidence) (day : Nat) : Bool :=
  knownBy day evidence.knewWrongHolder || knownBy day evidence.knewOtherRight ||
    evidence.shouldHaveKnownProved

def assess (deal : ImmovableTransferCase) (evidence : Evidence) : ImmovableTransferCase :=
  { deal with noOtherBadFaithOrGrossNegligence :=
    deal.noOtherBadFaithOrGrossNegligence && !blocked evidence deal.transferRegDay }

theorem acquisition_iff (deal : ImmovableTransferCase) (evidence : Evidence) :
    immovableBonaFideAcquires (assess deal evidence) = true ↔
      immovableBonaFideAcquires deal = true ∧ blocked evidence deal.transferRegDay = false := by
  simp [immovableBonaFideAcquires, isImmovableTransfereeGoodFaith, assess,
    and_assoc, and_left_comm, and_comm]

theorem existing_bar_preserved (deal : ImmovableTransferCase) (evidence : Evidence)
    (bar : immovableBonaFideAcquires deal = false) :
    immovableBonaFideAcquires (assess deal evidence) = false := by
  apply Bool.eq_false_iff.mpr
  simp [ne_eq, acquisition_iff, bar]

theorem knowledge_cutoff (deal : ImmovableTransferCase) (known : Nat)
    (otherwiseEligible : immovableBonaFideAcquires deal = true) :
    immovableBonaFideAcquires (assess deal ⟨some known, none, false⟩) = true ↔
      deal.transferRegDay < known := by
  simp [acquisition_iff, otherwiseEligible, blocked, knownBy]

theorem other_right_or_negligence_blocks (deal : ImmovableTransferCase) (evidence : Evidence)
    (proof : knownBy deal.transferRegDay evidence.knewOtherRight = true ∨
      evidence.shouldHaveKnownProved = true) :
    immovableBonaFideAcquires (assess deal evidence) = false := by
  apply Bool.eq_false_iff.mpr
  rcases proof with actual | negligent <;> simp [ne_eq, acquisition_iff, blocked, *]

/-! 仅标记第 311 条第二款请求权基础，不判断其他请求权、损害数额或判赔。 -/

def art311Claim (deal : ImmovableTransferCase) (evidence : Evidence) : Bool :=
  immovableBonaFideAcquires (assess deal evidence)

theorem late_claim_transfer_iff (claim : Claim) (deal : ImmovableTransferCase)
    (evidence : Evidence) (sameEntry : deal.objection = claim.entry)
    (late : claim.registered + 15 < claim.filed) (afterFiling : claim.filed ≤ deal.transferRegDay) :
    art311Claim deal evidence = true ↔
      immovableBonaFideAcquires { deal with objection := ⟨none, none⟩ } = true ∧
      blocked evidence deal.transferRegDay = false := by
  have expired : isObjectionValid deal.objection deal.transferRegDay = false := by
    rw [sameEntry]
    exact late_filing_no_revival claim _ late afterFiling
  rw [art311Claim, acquisition_iff]
  have absent : isObjectionValid ⟨none, none⟩ deal.transferRegDay = false := rfl
  simp only [immovableBonaFideAcquires, isImmovableTransfereeGoodFaith, expired, absent]

def sampleDeal (day : Nat) : ImmovableTransferCase :=
  ⟨day, ⟨some 100, some 116⟩, ⟨none, false, none, none⟩, false, false, true, true, true, true⟩

theorem day_sixteen_comparison :
    route ⟨100, 116, true, false, .notRequested⟩ = .civilReview ∧
    route ⟨100, 116, true, true, .requestedOnly⟩ = .civilSupport ∧
    route ⟨100, 116, true, true, .requestedAndHeardTogether⟩ = .administrativeJoinder ∧
    art311Claim (sampleDeal 115) ⟨some 117, none, false⟩ = false ∧
    art311Claim (sampleDeal 116) ⟨some 115, none, false⟩ = false ∧
    art311Claim (sampleDeal 116) ⟨some 117, none, false⟩ = true ∧
    art311Claim (sampleDeal 116) ⟨none, none, true⟩ = false := by decide

end CnLaw.Semantics.ObjectionRemedies
