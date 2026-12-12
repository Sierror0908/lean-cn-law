import CnLaw.Semantics.Constitutional.Legislation.Foundations

/-! Administrative regulations under Arts. 72–79, PRC Legislation Law (2023). -/
namespace CnLaw.Semantics.Legislation.AdministrativeRegulations

/-- Art. 72. The draft is a State Council administrative regulation. An
Art. 11 reservation requires a valid prior authorization under Arts. 12–15. -/
def mayRegulate (constitutionAndLawSatisfied reserved validGrant
    implementsLaw withinConstitutionArt89 : Bool) : Bool :=
  constitutionAndLawSatisfied &&
    (if reserved then validGrant else implementsLaw || withinConstitutionArt89)

theorem reservation_controls (basis grant implement management : Bool) :
    mayRegulate basis true grant implement management = (basis && grant) := by
  simp [mayRegulate]

/-- Compute the Art. 72 reservation route from the Art. 12 grant and exercise. -/
def mayRegulateReserved (constitutionAndLawSatisfied : Bool) (grant : Grant) (exercise : Exercise) : Bool :=
  mayRegulate constitutionAndLawSatisfied true (reservedInstrument .administrativeRegulation grant exercise)
    false false

theorem enacted_reserved_subject_closed (g : Grant) (e : Exercise) (basis : Bool) :
    mayRegulateReserved basis g {e with governedByLaw := true} = false := by
  simp [mayRegulateReserved, mayRegulate, reservedInstrument, law_ends_authorization]

def mustRequestLaw (priorAuthorizedRegulation tested mature : Bool) : Bool :=
  priorAuthorizedRegulation && tested && mature

/-- Art. 73. At the planning stage the Council legal affairs body drafts the
plan from the national work arrangements. Its law projects must connect to
the NPC Standing Committee's legislative program and plans. -/
def annualPlanCompliant (preparedByLegalBody nationalArrangements
    submittedForCouncilApproval hasLawProjects aligned : Bool) : Bool :=
  preparedByLegalBody && nationalArrangements && submittedForCouncilApproval &&
    (!hasLawProjects || aligned)

def departmentProjectRequest (departmentSeesNeed requestedCouncilProject : Bool) : Bool :=
  !departmentSeesNeed || requestedCouncilProject

/-- Art. 74. The responsible drafter and the organizer for important drafts
are distinct roles. Broad consultation remains required on the nonpublic route. -/
inductive DraftOffice where | competentDepartment | legalAffairsBody | other
  deriving DecidableEq

def draftingResponsible (office : DraftOffice) : Bool :=
  office == .competentDepartment || office == .legalAffairsBody

def consultation (organs organizations deputies publicInput councilDecidedNoPublication
    draftPublishedForComments : Bool) : Bool :=
  organs && organizations && deputies && publicInput &&
    (councilDecidedNoPublication || draftPublishedForComments)

theorem publication_exception_preserves_consultation (a b c d published : Bool) :
    consultation a b c d true published = (a && b && c && d) := by simp [consultation]

def importantDraftOrganizer (important : Bool) (organizer : DraftOffice) : Bool :=
  !important || organizer == .legalAffairsBody

/-- Art. 75. The drafting unit submits the specified materials to legal affairs.
The review report explaining the main issues and the revised draft go to the Council. -/
def reviewFile (draft explanation disagreements materials sentToLegalAffairs : Bool) : Bool :=
  draft && explanation && disagreements && materials && sentToLegalAffairs

def reviewToCouncil (report explainsMainIssues revisedDraft sentToCouncil : Bool) : Bool :=
  report && explainsMainIssues && revisedDraft && sentToCouncil

/-- Art. 77. Each constructor denotes both the signer(s) and corresponding order. -/
inductive Order where
  | premierCouncilOrder | premierAndCmcChairJointOrder | other
  deriving DecidableEq

def authorizedOrder (defense : Bool) : Order → Bool
  | .premierCouncilOrder => true
  | .premierAndCmcChairJointOrder => defense
  | .other => false

theorem defense_orders (defense : Bool) :
    authorizedOrder defense .premierCouncilOrder = true ∧
    authorizedOrder defense .premierAndCmcChairJointOrder = defense := by decide +revert

/-- Arts. 78 and 97. Each publication flag denotes the entire required text
on that medium after signature and promulgation. -/
structure Media where
  councilGazette : Bool := false
  departmentGazette : Bool := false
  localGovernmentGazette : Bool := false
  governmentLegalWebsite : Bool := false
  nationalNewspaper : Bool := false
  regionalNewspaper : Bool := false
  timely : Bool := false

inductive Instrument where | administrative | departmental | localGovernment deriving DecidableEq

def published (instrument : Instrument) (m : Media) : Bool :=
  m.timely && m.governmentLegalWebsite &&
    match instrument with
    | .administrative => m.councilGazette && m.nationalNewspaper
    | .departmental => (m.councilGazette || m.departmentGazette) && m.nationalNewspaper
    | .localGovernment => m.localGovernmentGazette && m.regionalNewspaper

/-- Arts. 76, 87(1), 94. The selected procedural source depends on the instrument.
Only the local congress route refers to the Local Organic Law and the named
sections of Chapter II. Both kinds of rules use procedures set by the State Council. -/
inductive ProcedureInstrument where
  | administrative | localOrEthnicRegulation | departmentalRule | governmentRule
  deriving DecidableEq
inductive ProceduralSource where
  | stateCouncilOrganicLaw | ownCongressUnderLocalOrganicLaw | councilWithReferenceToChapterIII
  deriving DecidableEq
def proceduralSource : ProcedureInstrument → ProceduralSource
  | .administrative => .stateCouncilOrganicLaw
  | .localOrEthnicRegulation => .ownCongressUnderLocalOrganicLaw
  | .departmentalRule | .governmentRule => .councilWithReferenceToChapterIII

theorem chapter_three_reference_iff (i : ProcedureInstrument) :
    proceduralSource i = .councilWithReferenceToChapterIII ↔
      i = .departmentalRule ∨ i = .governmentRule := by cases i <;> decide

inductive Medium where | councilGazette | departmentGazette | localGovernmentGazette | other
  deriving DecidableEq

def standardText : Instrument → Medium → Bool
  | .administrative, .councilGazette
  | .departmental, .councilGazette | .departmental, .departmentGazette
  | .localGovernment, .localGovernmentGazette => true
  | _, _ => false

theorem gazette_alternative (m : Media) :
    published .administrative m = true → published .departmental m = true := by
  simp [published, Bool.and_eq_true]
  intro time website gazette newspaper
  exact ⟨⟨time, website⟩, Or.inl gazette, newspaper⟩

/-- Art. 79. Applies to a provision named in a Council decision, for the
specified matter, within the defined dates and scope. The same window is
used for a temporary adjustment or a suspension. -/
def temporaryDecision (byCouncil reformNeed specificMatter provisionAndScope : Bool)
    (first last day : Nat) : Bool :=
  byCouncil && reformNeed && specificMatter && provisionAndScope &&
    decide (first ≤ day ∧ day ≤ last)

theorem expired_decision (first last day : Nat) (issuer need matter scope : Bool)
    (expired : last < day) : temporaryDecision issuer need matter scope first last day = false := by
  simp [temporaryDecision, Nat.not_le.mpr expired]

end CnLaw.Semantics.Legislation.AdministrativeRegulations
