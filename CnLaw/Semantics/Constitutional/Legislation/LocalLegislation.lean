import CnLaw.Semantics.Constitutional.Legislation.AdministrativeRegulations

/-! Local legislation under Arts. 80–90 of the 2023 PRC Legislation Law. -/
namespace CnLaw.Semantics.Legislation.LocalLegislation

/-- Province includes autonomous region and municipality directly under the central government.
City means a city divided into districts. Each invocation concerns the competent local body. -/
inductive Level where | province | city | autonomousPrefecture deriving DecidableEq, Repr

/-- Art. 81(1). Where a law otherwise provides the subject scope, its verified
answer replaces the ordinary subject classification, including the statutory “等”. -/
def cityMatterAllowed (ordinary : Bool) (statutoryOverride : Option Bool) : Bool :=
  statutoryOverride.getD ordinary

/-- The classifications relate to the same measure and territory. -/
structure LocalFacts where
  actualLocalNeed : Bool
  compatibleWithConstitutionLawAdmin : Bool
  compatibleWithProvincialLegislation : Bool
  cityMatter : Bool
  specialStatute : Option Bool
  startAuthorized : Bool
  implementsNationalNormForLocalConditions : Bool
  localAffairRequiringLegislation : Bool
  /-- The specific operative provision itself regulates an Art. 11 reserved matter. Local
  details implementing enacted law are classified by their own operative effect. -/
  art11Reserved : Bool
  nationalLawOrAdminAlreadyMade : Bool

/-- Arts. 80, 81(1),(3),(4), 82(1)–(3). This tests competence to make an
ordinary local regulation; approval and promulgation are later stages.
The pre-emptive legislative route closes once a national instrument is made;
the transition for a conflicting existing provision uses its effective date. -/
def ordinaryLocalCompetence (level : Level) (f : LocalFacts) : Bool :=
  !f.art11Reserved && f.actualLocalNeed && f.compatibleWithConstitutionLawAdmin &&
  (level == .province || (f.compatibleWithProvincialLegislation && f.startAuthorized &&
    cityMatterAllowed f.cityMatter f.specialStatute)) &&
  (f.implementsNationalNormForLocalConditions || f.localAffairRequiringLegislation ||
    !f.nationalLawOrAdminAlreadyMade)

theorem city_override_excludes (f : LocalFacts) :
    ordinaryLocalCompetence .city {f with specialStatute := some false} = false ∧
    ordinaryLocalCompetence .autonomousPrefecture {f with specialStatute := some false} = false := by
  simp [ordinaryLocalCompetence, cityMatterAllowed]

theorem reserved_matter_excluded (level : Level) (f : LocalFacts) :
    ordinaryLocalCompetence level {f with art11Reserved := true} = false := by
  simp [ordinaryLocalCompetence]

/-- Art. 81(1)–(2). Compatibility is the provincial Standing Committee's
legality assessment. The four-month endpoint is legally computed from submission.
A clash with a provincial *government rule* independently requires a disposition. -/
inductive ApprovalState where
  | beforeSubmission | awaitingLegalityReview | noPositiveLegalityFinding
  | withinTime | atDeadline | overdue | grantedOnTime | grantedLate
  deriving DecidableEq, Repr

def approvalState (submitted deadline today : Nat) (legality : Option Bool)
    (grantDay : Option Nat) : Option ApprovalState :=
  if deadline < submitted || grantDay.any (fun d => decide (d < submitted ∨ today < d)) then none
  else if today < submitted then some .beforeSubmission
  else match legality, grantDay with
    | some true, some d => some (if d ≤ deadline then .grantedOnTime else .grantedLate)
    | some true, none => some (if today < deadline then .withinTime
                        else if today = deadline then .atDeadline else .overdue)
    | none, none => some .awaitingLegalityReview
    | some false, none => some .noPositiveLegalityFinding
    | _, some _ => none

theorem approval_deadline_boundary (submitted deadline : Nat) (h : submitted ≤ deadline) :
    approvalState submitted deadline deadline (some true) none = some .atDeadline ∧
    approvalState submitted deadline (deadline+1) (some true) none = some .overdue := by
  simp [approvalState, Nat.not_lt.mpr h, show ¬deadline + 1 < submitted by omega]

theorem invalid_approval_iff (s d t : Nat) (legal : Option Bool) (g : Option Nat) :
    approvalState s d t legal g = none ↔
      d < s ∨ (∃ x ∈ g, x < s ∨ t < x) ∨ (g.isSome ∧ legal ≠ some true) := by
  cases legal with
  | none => cases g <;> simp [approvalState] <;> grind
  | some b => cases b <;> cases g <;> simp [approvalState] <;> grind

def conflictDispositionCompliant (regionalRuleConflict provincialSCDecided : Bool) : Bool :=
  !regionalRuleConflict || provincialSCDecided

/-- Art. 81(3)–(4). For jurisdictions that require a commencement determination,
the province / autonomous region's SC determines steps and timing, considers the
named factors and files with both national institutions. -/
def commencementRecord (populationAreaDevelopment needsAndCapacity stepsAndTimeByProvincialSC
    filedNationalSC filedCouncil : Bool) : Bool :=
  populationAreaDevelopment && needsAndCapacity && stepsAndTimeByProvincialSC &&
    filedNationalSC && filedCouncil

/-- Art. 81(3)–(5). Identified city classes have an existing legislative start.
Autonomous prefectures follow the provincial determination route. -/
inductive CityClass where | provincialSeat | sezSeat | previouslyApprovedLarger | other
  deriving DecidableEq, Repr

def previouslyCompetent (c : CityClass) := c != .other

def mayStart (level : Level) (c : CityClass) (provincialStartReached : Bool) : Bool :=
  match level with
  | .province => true
  | .city => previouslyCompetent c || provincialStartReached
  | .autonomousPrefecture => provincialStartReached

def preserveOldOutsideScope (c : CityClass) (previouslyEnacted outsideScope : Bool) :=
  previouslyCompetent c && previouslyEnacted && outsideScope

/-- Art. 82(2). Results apply to the conflicting provision of a prior first-mover
regulation. The enacting body must amend or repeal it promptly. -/
def localProvisionDisplaced (firstMover conflicts : Bool) (nationalEffectiveDay asOf : Nat) : Bool :=
  firstMover && conflicts && decide (nationalEffectiveDay ≤ asOf)

inductive RepetitionGuidance where | generallyAvoidRepetition | noDirectionHere deriving DecidableEq

/-- Art. 82(4) gives qualified drafting guidance where a higher instrument is already clear. -/
def repetitionGuidance (clearHigherRule repeatsItsContent : Bool) : RepetitionGuidance :=
  if clearHigherRule && repeatsItsContent then .generallyAvoidRepetition else .noDirectionHere

theorem displacement_boundary (day : Nat) :
    localProvisionDisplaced true true (day+1) day = false ∧
    localProvisionDisplaced true true (day+1) (day+1) = true ∧
    localProvisionDisplaced true false (day+1) (day+1) = false := by
  simp [localProvisionDisplaced]

/-- Art. 83. Each participating people's congress or its standing committee
makes coordinated legislation for a regional development need. -/
def coordinatedTerritory (coordinationNeed ownArea relevantArea : Bool) : Bool :=
  coordinationNeed && (ownArea || relevantArea)

/-- Art. 84. Each input represents the applicable institution by place and
the verified legal basis of adoption. Both people's congress and its standing
committee are eligible. -/
inductive Zone where | specialEconomic | pudong | hainanFreeTrade deriving DecidableEq, Repr
inductive ZoneIssuer where | sezHostProvinceOrCity | shanghai | hainan | other deriving DecidableEq
inductive Mandate where | npcDecision | standingCommitteeDecision | law | other deriving DecidableEq

def zoneAuthority (z : Zone) (issuer : ZoneIssuer) (basis : Mandate) (inZone : Bool) : Bool :=
  inZone && match z with
  | .specialEconomic => issuer == .sezHostProvinceOrCity && basis == .npcDecision
  | .pudong => issuer == .shanghai && basis == .standingCommitteeDecision
  | .hainanFreeTrade => issuer == .hainan && basis == .law

theorem zone_outside (z : Zone) (issuer : ZoneIssuer) (basis : Mandate) :
    zoneAuthority z issuer basis false = false := by simp [zoneAuthority]

inductive EthnicArea where | region | prefecture | county deriving DecidableEq
inductive Approver where | nationalSC | provincialSC deriving DecidableEq

def ethnicApprover : EthnicArea → Approver
  | .region => .nationalSC
  | .prefecture | .county => .provincialSC

/-- Art. 85(1). Adoption by the local people's congress in accordance with
the area's ethnic characteristics, followed by the correct body's approval. -/
def ethnicApproved (area : EthnicArea) (byCongress reflectsCharacteristics : Bool)
    (approval : Option Approver) : Bool :=
  byCongress && reflectsCharacteristics && approval == some (ethnicApprover area)

/-- Art. 85(2). The target is precisely the provision to be varied. -/
inductive VariationTarget where
  | ordinaryLaw | administrativeRegulation | constitution | regionalAutonomyLaw | ethnicSpecific | other
  deriving DecidableEq

def mayVary (target : VariationTarget) (ethnicCharacteristics respectsBasicPrinciples : Bool) : Bool :=
  ethnicCharacteristics && respectsBasicPrinciples &&
    (target == .ordinaryLaw || target == .administrativeRegulation)

theorem protected_targets (ethnic principles : Bool) :
    mayVary .constitution ethnic principles = false ∧
    mayVary .regionalAutonomyLaw ethnic principles = false ∧
    mayVary .ethnicSpecific ethnic principles = false := by simp [mayVary]

/-- Art. 86. The general competence of either organ is narrowed on especially
important matters. Importance is determined for the administrative area. -/
def plenaryRequiredSatisfied (especiallyImportant adoptedByCongress : Bool) : Bool :=
  !especiallyImportant || adoptedByCongress

/-- Art. 88. For provincial-level local regulations the announcing body varies
with the enacting body. The other two routes require prior approval. -/
inductive Enactment where
  | provincialCongress | provincialSC | cityOrPrefecture | ethnic
  deriving DecidableEq
inductive Announcer where | presidium | ownStandingCommittee deriving DecidableEq

def announcement (e : Enactment) (approved : Bool) : Option Announcer :=
  match e with
  | .provincialCongress => some .presidium
  | .provincialSC => some .ownStandingCommittee
  | .cityOrPrefecture | .ethnic => if approved then some .ownStandingCommittee else none

theorem announcement_requires_approval (e : Enactment) (approved : Bool) :
    announcement e approved = none ↔
      (e = .cityOrPrefecture ∨ e = .ethnic) ∧ approved = false := by
  cases e <;> cases approved <;> decide

/-- Art. 89. Each channel must carry the full required packet (text, draft
explanation, deliberation report, and other required items). -/
def localPublication (timely localSCGazette npcWebsite localCongressWebsite localNewspaper : Bool) : Bool :=
  timely && localSCGazette && npcWebsite && localCongressWebsite && localNewspaper

/-- Art. 87. The local congress sets procedures for submission, deliberation
and voting on these bills under the Organic Law, with the referenced sections.
The body responsible for unified deliberation produces both deliverables. -/
def localProcedureRecord (setByOwnCongress groundedInOrganicLaw
    refersChapterIISectionsTwoThreeFive : Bool) : Bool :=
  setByOwnCongress && groundedInOrganicLaw && refersChapterIISectionsTwoThreeFive

def unifiedReviewComplete (byUnifiedReviewBody report amendedDraft : Bool) : Bool :=
  byUnifiedReviewBody && report && amendedDraft

/-- Art. 90. Local standing committees of the specified levels establish
contacts when needed and hear grassroots and other interested parties. -/
def contactsCompliant (actualNeed establishedByOwnSC heardGrassroots heardOtherParties : Bool) : Bool :=
  !actualNeed || (establishedByOwnSC && heardGrassroots && heardOtherParties)

end CnLaw.Semantics.Legislation.LocalLegislation
