import CnLaw.Semantics.Constitutional.Legislation.Conflict

/-! Applicability, corrective powers and filing under Arts. 98–109 of the
2023 Legislation Law. The evidence supplied for a statutory ground is the
legal authority's finding. A positive result identifies a power or a duty;
exercise of that power is a distinct event. -/
namespace CnLaw.Semantics.Legislation.Supervision

/-- Arts. 98, 102. Constitutional compatibility is required for every kind
of subordinate instrument. For two peer rules under Art. 102, the scope of
each issuer's competence remains an independent fact. -/
theorem constitutional_supremacy (k : Kind) (different : k ≠ .constitution)
    (localScope provincial : Bool) : higher .constitution k localScope provincial = true := by
  cases k <;> simp_all [higher]

def peerRuleApplicable (rule other : Kind) (withinPower : Bool) : Bool :=
  match rule, other with
  | .departmentalRule, .departmentalRule | .departmentalRule, .localGovernmentRule
  | .localGovernmentRule, .departmentalRule => withinPower
  | _, _ => false

theorem peer_scopes_independent (dept localGov : Bool) :
    (peerRuleApplicable .departmentalRule .localGovernmentRule dept,
     peerRuleApplicable .localGovernmentRule .departmentalRule localGov) = (dept, localGov) := rfl

/-- Arts. 105–106. Each pattern already classifies the types, issuers and,
for an old-special/new-general case, the opposing temporal and subject-matter
priorities. Art. 106(1)(1) requires the same issuer, encoded in its pattern.
Every case presupposes established incompatibility. Additional conditions
vary by subparagraph. -/
def mayRefer (r : Residual) (inconsistent sameMatter cannotDetermine : Bool) : Bool :=
  inconsistent && match r with
    | .oldSpecialNewGeneralLaws | .oldSpecialNewGeneralAdmin
    | .localVersusDepartmental _ => sameMatter && cannotDetermine
    | .authorizedRegulationVersusLaw => cannotDetermine
    | .differentDepartmentRules | .departmentVersusLocalGovernment => sameMatter
    | .oldSpecialNewGeneralLocalSameIssuer => true

structure ConflictFacts where
  pattern : Residual
  inconsistent : Bool
  sameMatter : Bool
  undetermined : Bool
  deriving Repr

inductive Assessment where
  | factsMissing | routeConditionsNotMet | statutoryOutcome (outcome : Outcome)
  deriving DecidableEq, Repr

def assessReferral : Option ConflictFacts → Assessment
  | none => .factsMissing
  | some f => if mayRefer f.pattern f.inconsistent f.sameMatter f.undetermined then
      .statutoryOutcome (referral (some f.pattern))
    else .routeConditionsNotMet

theorem missing_iff (f : Option ConflictFacts) : assessReferral f = .factsMissing ↔ f = none := by
  cases f with
  | none => simp [assessReferral]
  | some facts => simp [assessReferral]; split <;> simp

theorem no_route_without_conflict (r : Residual) (s u : Bool) :
    assessReferral (some ⟨r,false,s,u⟩) = .routeConditionsNotMet := by
  simp [assessReferral, mayRefer]

theorem residual_thresholds (r : Residual) (s u : Bool) :
    mayRefer r false s u = false := by simp [mayRefer]

theorem departmental_routes (same unresolved : Bool) (o : CouncilOpinion) :
    mayRefer .differentDepartmentRules true same unresolved = same ∧
    mayRefer (.localVersusDepartmental o) true same unresolved = (same && unresolved) := by
  simp [mayRefer]

/-- Art. 107. In (3) the adjudication must direct amendment or annulment of
the contested rule. (4) requires the determination that correction is due. -/
structure Grounds where
  excessPower : Bool
  contraryToHigher : Bool
  sameMatterRuleConflict : Bool
  rulingRequiresCorrection : Bool
  ruleInappropriateAndRequiresCorrection : Bool
  procedureViolated : Bool
  deriving Repr

def ruleKind : Kind → Bool
  | .departmentalRule | .localGovernmentRule => true
  | _ => false

def correctionGround (k : Kind) (g : Grounds) : Bool :=
  k != .constitution &&
    (g.excessPower || g.contraryToHigher || g.procedureViolated ||
     (ruleKind k && ((g.sameMatterRuleConflict && g.rulingRequiresCorrection) ||
                      g.ruleInappropriateAndRequiresCorrection)))

theorem rule_conflict_alone_insufficient (k : Kind) :
    correctionGround k ⟨false,false,true,false,false,false⟩ = false := by
  cases k <;> decide

/-- Art. 108. The target records the legally verified relation to the actor
(e.g. an act approved by the actor's own standing committee). The defect
identifies the finding required for that particular head of competence. -/
inductive Supervisor where
  | npc | npcStanding | stateCouncil | provincialCongress | localStanding
  | provincialOrRegionalGovernment | grantor
  deriving DecidableEq, Repr

inductive Target where
  | npcStandingLaw | autonomyApprovedNationally | adminRegulation | localRegulation
  | autonomyApprovedProvincially | departmentalRule | localGovRule
  | localRegulationMadeOrApprovedByOwnStanding | ruleOfOwnGovernment
  | ruleOfNextLowerGovernment | ownDelegatedRegulation
  deriving DecidableEq, Repr

inductive Defect where
  | inappropriate | breachesAutonomyLimit | conflictsConstitutionOrLaw
  | conflictsAdministrativeRegulation | exceedsGrant | defeatsGrantPurpose
  deriving DecidableEq, Repr

inductive Remedy where | changeText | annulText | revokeGrant
  deriving DecidableEq, Repr

def authorized (actor : Supervisor) (target : Target) (finding : Defect)
    (action : Remedy) (revocationNecessary : Bool) : Bool :=
  match actor, target, finding with
  | .npc, .npcStandingLaw, .inappropriate
  | .stateCouncil, .departmentalRule, .inappropriate
  | .stateCouncil, .localGovRule, .inappropriate
  | .stateCouncil, .ruleOfOwnGovernment, .inappropriate
  | .stateCouncil, .ruleOfNextLowerGovernment, .inappropriate
  | .provincialCongress, .localRegulationMadeOrApprovedByOwnStanding, .inappropriate
  | .provincialOrRegionalGovernment, .ruleOfNextLowerGovernment, .inappropriate =>
    action != .revokeGrant
  | .npc, .autonomyApprovedNationally, .breachesAutonomyLimit
  | .npcStanding, .adminRegulation, .conflictsConstitutionOrLaw
  | .npcStanding, .localRegulation, .conflictsConstitutionOrLaw
  | .npcStanding, .localRegulationMadeOrApprovedByOwnStanding, .conflictsConstitutionOrLaw
  | .npcStanding, .localRegulationMadeOrApprovedByOwnStanding, .conflictsAdministrativeRegulation
  | .npcStanding, .localRegulation, .conflictsAdministrativeRegulation
  | .npcStanding, .autonomyApprovedProvincially, .breachesAutonomyLimit
  | .localStanding, .ruleOfOwnGovernment, .inappropriate => action == .annulText
  | .grantor, .ownDelegatedRegulation, .exceedsGrant
  | .grantor, .ownDelegatedRegulation, .defeatsGrantPurpose =>
    action == .annulText || (action == .revokeGrant && revocationNecessary)
  | _, _, _ => false

theorem grant_revocation_requires_necessity (t : Target) (d : Defect) (a : Supervisor) :
    authorized a t d .revokeGrant false = false := by
  cases a <;> cases t <;> cases d <;> rfl

theorem local_supervisors_differ (necessary : Bool) :
    authorized .localStanding .ruleOfOwnGovernment .inappropriate .changeText necessary = false ∧
    authorized .provincialOrRegionalGovernment .ruleOfNextLowerGovernment .inappropriate
      .changeText necessary = true := by constructor <;> rfl

/-- Art. 109. Authority identifiers are resolved against the instrument's
territory and the actual grant decision. Conditional routes accumulate with
the instrument's ordinary filing obligations. -/
inductive FilingKind where
  | admin | provincialLocal | cityOrPrefectureLocal | autonomousPrefectureOrCounty
  | departmental | provincialGovRule | cityOrPrefectureGovRule | otherAutonomy | other
  deriving Repr, DecidableEq

inductive Recipient where
  | npcStanding | stateCouncil | ownStanding | provincialStanding | provincialGovernment
  | named (id : String)
  deriving Repr, DecidableEq

inductive Sender where | issuer | provinceOrRegionStanding | provincialLevelStanding
  deriving Repr, DecidableEq

def specifiedSender : FilingKind → Option Sender
  | .cityOrPrefectureLocal => some .provinceOrRegionStanding
  | .autonomousPrefectureOrCounty => some .provincialLevelStanding
  | _ => none

def ordinaryRecipients : FilingKind → List Recipient
  | .admin => [.npcStanding]
  | .provincialLocal | .cityOrPrefectureLocal | .autonomousPrefectureOrCounty =>
    [.npcStanding,.stateCouncil]
  | .departmental => [.stateCouncil]
  | .provincialGovRule => [.stateCouncil,.ownStanding]
  | .cityOrPrefectureGovRule => [.stateCouncil,.ownStanding,.provincialStanding,.provincialGovernment]
  | .otherAutonomy | .other => []

/-- The autonomous instruments covered by the explanation duty include any
other autonomy instrument submitted for filing. The explicit prefecture/county
recipient rule does not imply recipients for autonomous-region legislation.
The grant's addressee(s) must come from the authorization decision.
`specialZone` means an SEZ, Pudong New Area or Hainan Free Trade Port regulation. -/
structure Filing where
  kind : FilingKind
  underGrant : Bool
  grantRecipients : List Recipient
  specialZone : Bool
  deriving Repr

def requiredRecipients (f : Filing) : List Recipient :=
  ordinaryRecipients f.kind ++ (if f.underGrant then f.grantRecipients else [])

def explanationDue (f : Filing) : Bool :=
  f.kind == .autonomousPrefectureOrCounty || f.kind == .otherAutonomy || f.specialZone

/-- Counts days on an ordinal-day axis, including day 30 and rejecting
a purported filing before promulgation. -/
def timely (published filed : Nat) : Bool :=
  decide (published ≤ filed ∧ filed ≤ published + 30)

def filingComplete (f : Filing) (sender : Sender) (sent : List Recipient)
    (explained : Bool) (published filed : Nat) : Bool :=
  let required := requiredRecipients f
  !required.isEmpty && (!f.underGrant || !f.grantRecipients.isEmpty) &&
    (specifiedSender f.kind).all (· == sender) && required.all (fun r => sent.contains r) &&
    (!explanationDue f || explained) && timely published filed

theorem filing_days_iff (p f : Nat) :
    timely p f = true ↔ p ≤ f ∧ f ≤ p + 30 := by simp [timely]

theorem filing_boundary (p : Nat) : timely p (p+30) = true ∧ timely p (p+31) = false := by
  simp [timely]

theorem missing_grant_recipient (k : FilingKind) (z : Bool) (s : Sender)
    (sent : List Recipient) (explain : Bool) (p f : Nat) :
    filingComplete ⟨k,true,[],z⟩ s sent explain p f = false := by
  simp [filingComplete]

theorem city_rule_needs_all (p : Nat) :
    let f : Filing := ⟨.cityOrPrefectureGovRule,false,[],false⟩
    filingComplete f .issuer [.stateCouncil,.ownStanding,.provincialStanding] true p (p+30) = false ∧
    filingComplete f .issuer [.stateCouncil,.ownStanding,.provincialStanding,.provincialGovernment]
      true p (p+30) = true := by
  have ht : timely p (p+30) = true := (filing_boundary p).1
  constructor
  · rfl
  · change timely p (p+30) = true
    exact ht

end CnLaw.Semantics.Legislation.Supervision
