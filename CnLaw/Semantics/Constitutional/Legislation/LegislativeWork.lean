import CnLaw.Semantics.Constitutional.Legislation.Authority

/-! Duties in national legislative work (2023 Legislation Law, Arts. 55–71).
The predicates describe the specified statutory steps. Evidence of adequate
reasoning, necessity, or public involvement is supplied by legal reviewers. -/
namespace CnLaw.Semantics.Legislation.Work

inductive Drafter where
  | specialCommittee | standingCommitteeOffice | expert | teachingResearchBody | socialOrganization | other
  deriving DecidableEq, Repr

/-- Art. 56. The staff prepares and monitors the plan. The Council of
Chairpersons adopts it; the resulting plan must be made public. -/
structure PlanRecord where
  proposalsStudied : Bool
  opinionsWidelySought : Bool
  assessmentCompleted : Bool
  prioritiesAndNeedsConsidered : Bool
  preparedByStaff : Bool
  adoptedByChairpersons : Bool
  madePublic : Bool

def planAdoptedAndPublished (p : PlanRecord) : Bool :=
  p.proposalsStudied && p.opinionsWidelySought && p.assessmentCompleted &&
  p.prioritiesAndNeedsConsidered && p.preparedByStaff && p.adoptedByChairpersons && p.madePublic

/-- Art. 57. For a qualifying important bill the committee or office may
organize drafting. Specialist participation and entrusted drafting are distinct. -/
def mayOrganizeImportantDraft (qualifies : Bool) (who : Drafter) : Bool :=
  qualifies && (who == .specialCommittee || who == .standingCommitteeOffice)

def mayEntrustSpecialistDraft (specialized : Bool) (who : Drafter) : Bool :=
  specialized && (who == .expert || who == .teachingResearchBody || who == .socialOrganization)

/-- Art. 58. A contemporaneous filing includes the draft, explanatory statement
(with the applicable contents), and necessary reference materials. -/
structure BillFile where
  draft : Bool
  statement : Bool
  references : Bool
  necessityFeasibilityAndContents : Bool
  constitutionalViewsWhereRelevant : Bool
  handlingOfMajorDifferences : Bool
  beforeAfterComparison : Bool

def filingComplete (amendment : Bool) (f : BillFile) : Bool :=
  f.draft && f.statement && f.references && f.necessityFeasibilityAndContents &&
  f.constitutionalViewsWhereRelevant && f.handlingOfMajorDifferences &&
  (!amendment || f.beforeAfterComparison)

theorem amendment_needs_comparison (f : BillFile) :
    filingComplete true f = (filingComplete false f && f.beforeAfterComparison) := by
  simp [filingComplete]

/-- Art. 59. The proposer's own withdrawal right before agenda inclusion. -/
def preAgendaWithdrawal (byProposer onAgenda : Bool) : Bool := byProposer && !onAgenda

/-- Art. 60. A plenary rejection permits resubmission under the prescribed
procedure if the proposer considers enactment necessary. For an NPC rejection
the further decision must go to the NPC. The agenda authorities retain choice. -/
inductive Plenary where | congress | standingCommittee deriving DecidableEq, Repr
def resubmission (rejectedBy proposedVenue : Plenary) (necessary procedureFollowed : Bool) : Bool :=
  necessary && procedureFollowed && (rejectedBy != .congress || proposedVenue == .congress)

theorem rejection_by_congress (venue : Plenary) (need proc : Bool) :
    resubmission .congress venue need proc = true ↔
      need = true ∧ proc = true ∧ venue = .congress := by
  cases venue <;> simp [resubmission, Bool.and_eq_true]

/-- Art. 62. Required Presidential Order particulars. Publication carries the
law, explanation, deliberation report and other required material on each medium. -/
structure LawPublication where
  enactingBodyNamed : Bool
  adoptionDateNamed : Bool
  effectiveDateNamed : Bool
  timely : Bool
  standingCommitteeGazettePacket : Bool
  npcWebsitePacket : Bool
  nationalNewspaperPacket : Bool

def lawPublicationComplete (p : LawPublication) : Bool :=
  p.enactingBodyNamed && p.adoptionDateNamed && p.effectiveDateNamed && p.timely &&
  p.standingCommitteeGazettePacket && p.npcWebsitePacket && p.nationalNewspaperPacket

/-- Art. 64. Proposer and reviewing committees have separate duties. -/
def proposerCoordination (inconsistent companionNeeded explanation treatment companionFiled : Bool) : Bool :=
  !inconsistent || (explanation && treatment && (!companionNeeded || companionFiled))

def committeeCoordination (changeConsideredNeeded treatment : Bool) : Bool :=
  !changeConsideredNeeded || treatment

/-- Art. 65(3). Entries supplied in the note are compared to the verified
history, including the order, the organ and date of each amendment. -/
structure AdoptionEntry where
  organ : String
  date : Nat
  deriving DecidableEq

def captionMatches (recorded enacted : AdoptionEntry) (listed history : List AdoptionEntry) : Bool :=
  recorded == enacted && listed == history

theorem caption_faithful (a b : AdoptionEntry) (xs ys : List AdoptionEntry) :
    captionMatches a b xs ys = true ↔ a = b ∧ xs = ys := by simp [captionMatches]

/-- Art. 66. All dates are legally determined calendar day indices.
The statutory override need not equal the ordinary one-year anniversary.
A late enactment does not erase the duty to explain the missed deadline. -/
def explanationDue (expressRequirement : Bool) (ordinaryDeadline : Nat)
    (override issued : Option Nat) (asOf : Nat) : Prop :=
  expressRequirement = true ∧ override.getD ordinaryDeadline < asOf ∧
    ∀ day ∈ issued, override.getD ordinaryDeadline < day

theorem overdue_unissued (ordinary : Nat) (override : Option Nat) (day : Nat) :
    explanationDue true ordinary override none day ↔ override.getD ordinary < day := by
  simp [explanationDue]

theorem issued_in_time (required : Bool) (ordinary date asOf : Nat) (override : Option Nat)
    (onTime : date ≤ override.getD ordinary) :
    ¬explanationDue required ordinary override (some date) asOf := by
  simp [explanationDue, Nat.not_lt.mpr onTime]

theorem overdue_late_issue (ordinary : Nat) (override : Option Nat) (later asOf : Nat)
    (late : override.getD ordinary < later) :
    explanationDue true ordinary override (some later) asOf ↔ override.getD ordinary < asOf := by
  simp [explanationDue, late]

/-- Art. 67. Who may organize evaluation; once conducted the results must
be reported to the Standing Committee. -/
def evaluationAllowed (who : Drafter) : Bool :=
  who == .specialCommittee || who == .standingCommitteeOffice

def evaluationReportCompliant (assessed reportedToStandingCommittee : Bool) : Bool :=
  !assessed || reportedToStandingCommittee

/-- Art. 69. The staff may research and answer a specific legal inquiry and
must file the answer with the Standing Committee. -/
def inquiryReplyCompliant (who : Drafter) (concrete researched filed : Bool) : Bool :=
  who == .standingCommitteeOffice && concrete && researched && filed

/-- Art. 57(1). The competent special committee and working body must
participate early in others' drafting; organizations entrusted with specialist
drafting are not for that reason subject to this particular duty. -/
def earlyParticipationRequired (who : Drafter) (competentForDraft : Bool) : Bool :=
  competentForDraft && (who == .specialCommittee || who == .standingCommitteeOffice)

/-- Art. 65(1)–(2). Position is one-based within a sequence of the chosen
kind (e.g. article numbering in a law). Paragraphs carry no printed ordinal. -/
def printedOrdinal (unit : UnitKind) (priorCount : Nat) : Option (Numeration × Nat) :=
  match unit with
  | .paragraph => none
  | other => some (art65Numeration other, priorCount + 1)

theorem unnumbered_iff_paragraph (unit : UnitKind) (prior : Nat) :
    printedOrdinal unit prior = none ↔ unit = .paragraph := by cases unit <;> simp [printedOrdinal]

/-- Art. 68 concerns decisions on legal issues of the NPC or its Standing Committee. -/
def decisionsUseRelevantProvisions (organ : Body) (onLegalIssue : Bool) : Bool :=
  onLegalIssue && (organ == .npc || organ == .standingCommittee)

/-- Art. 70. Establishment where needed; through the contact points the staff
hears constituents and concerned parties on bills and legislative work. -/
def nationalContacts (needed established heardGrassroots heardConcernedParties : Bool) : Bool :=
  !needed || (established && heardGrassroots && heardConcernedParties)

/-- Art. 71. Substantive adequacy of outreach remains a reviewed fact. -/
def outreach (variedMeans legislativeInfoPublished explanations concernsAnswered : Bool) : Bool :=
  variedMeans && legislativeInfoPublished && explanations && concernsAnswered

end CnLaw.Semantics.Legislation.Work
