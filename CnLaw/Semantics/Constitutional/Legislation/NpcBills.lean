import CnLaw.Semantics.Constitutional.Legislation.Procedure

/-! National legislative procedure in the 2023 Legislation Law.
The queries concern the specified bill and assembly. Facts such as a major
technical question and decisions taken by competent bodies come from the record. -/
namespace CnLaw.Semantics.Legislation

/-- The six categories common to Arts. 17(2), 29(2) and 49(1). -/
inductive NationalSponsor where
  | stateCouncil | centralMilitaryCommission | nationalSupervisoryCommission
  | supremeCourt | supremeProcuratorate | npcSpecialCommittee
  deriving DecidableEq, Repr

inductive BillSponsor where
  | national (body : NationalSponsor)
  | presidium | standingCommittee | delegation | councilOfChairpersons
  | deputies (jointSigners : Nat) | committeeMembers (jointSigners : Nat)
  | other
  deriving DecidableEq, Repr

inductive AgendaRoute where
  | assemblyDeliberates
  | presidiumLists | presidiumDecidesWhether
  | chairpersonsListOrSeekRevision | chairpersonsDecideWhether
  | noSubmissionOnThisBasis
  deriving DecidableEq, Repr

instance (a : Assembly) (n : Nat) : Decidable (signaturesSufficient a n) := by
  unfold signaturesSufficient
  infer_instance

/-- Arts. 17–18 and 29–30. Encodes the route to consideration, before a
particular exercise of the Presidium's or Chairpersons' discretion. -/
def agendaRoute : Assembly → BillSponsor → AgendaRoute
  | .nationalCongress, .presidium | .standingCommittee, .councilOfChairpersons =>
      .assemblyDeliberates
  | .nationalCongress, .standingCommittee | .nationalCongress, .national _ => .presidiumLists
  | .nationalCongress, .delegation => .presidiumDecidesWhether
  | .nationalCongress, .deputies n =>
      if signaturesSufficient .nationalCongress n then .presidiumDecidesWhether else .noSubmissionOnThisBasis
  | .standingCommittee, .national _ => .chairpersonsListOrSeekRevision
  | .standingCommittee, .committeeMembers n =>
      if signaturesSufficient .standingCommittee n then .chairpersonsDecideWhether else .noSubmissionOnThisBasis
  | _, _ => .noSubmissionOnThisBasis

theorem joint_submission_routes (n : Nat) :
    (agendaRoute .nationalCongress (.deputies n) = .presidiumDecidesWhether ↔ 30 ≤ n) ∧
    (agendaRoute .standingCommittee (.committeeMembers n) = .chairpersonsDecideWhether ↔ 10 ≤ n) := by
  simp [agendaRoute, signaturesSufficient]

/-- Arts. 18, 29–30. Whether this agenda route permits preliminary review by
a relevant special committee. Under Arts. 18(2) and 30(2), the committee reviewing
the delegation's or signatories' submission may invite the proposer to attend
and give views. Art. 29(2) separately calls for a committee report. -/
def maySeekCommitteeAdvice : AgendaRoute → Bool
  | .presidiumDecidesWhether | .chairpersonsDecideWhether | .chairpersonsListOrSeekRevision => true
  | _ => false

def mayInviteProposerAtScreening (route : AgendaRoute) (referredToCommittee : Bool) : Bool :=
  referredToCommittee && (route == .presidiumDecidesWhether || route == .chairpersonsDecideWhether)

def maySuggestRevisedSubmission (route : AgendaRoute) (majorIssuesNeedStudy : Bool) : Bool :=
  route == .chairpersonsListOrSeekRevision && majorIssuesNeedStudy

/-- Art. 30. If a qualifying joint proposal is not listed, one of the two
notification routes suffices: report to the Standing Committee or explain to
the proposer. -/
def nonListingNotice (route : AgendaRoute) (notListed reported explained : Bool) : Prop :=
  route = .chairpersonsDecideWhether → notListed = true → reported = true ∨ explained = true

/-- Art. 19. In recess the Standing Committee may first receive an NPC bill.
After Section 3 consideration and a decision to refer to the NPC, either the
Standing Committee or the proposer can explain it to the NPC plenary. -/
inductive Presenter where | standingCommittee | proposer | other deriving DecidableEq, Repr

def recessReferral (inRecess firstSubmitted consideredUnderSection3 decidedToRefer : Bool)
    (speaker : Presenter) : Bool :=
  inRecess && firstSubmitted && consideredUnderSection3 && decidedToRefer &&
    (speaker == .standingCommittee || speaker == .proposer)

theorem recess_referral_actors (r s c d : Bool) :
    recessReferral r s c d .standingCommittee = recessReferral r s c d .proposer ∧
    recessReferral r s c d .other = false := by simp [recessReferral]

/-- Art. 19(2) applies while considering the bill under the recess procedure.
The Standing Committee seeks deputies' views through multiple channels and
provides feedback. Special committees and working bodies may invite relevant
deputies to legislative research. -/
def recessConsultation (considering soughtThroughMultipleForms feedback : Bool) : Prop :=
  considering = true → soughtThroughMultipleForms = true ∧ feedback = true

/-- Art. 20. The caller supplies the civil-calendar date one month before
the session; using 30 days in its place would change the result in some months.
Relevant deputies may additionally be organized to study, discuss and comment. -/
def npcDispatch (sentDay oneCalendarMonthBefore : Nat) : Bool :=
  decide (sentDay ≤ oneCalendarMonthBefore)

theorem npc_dispatch_boundary (deadline : Nat) :
    npcDispatch deadline deadline = true ∧ npcDispatch (deadline + 1) deadline = false := by
  simp [npcDispatch]

/-- A briefing from the relevant institution or organization is mandatory on request during review
by NPC delegations (Art. 21) or Standing Committee groups (Art. 34).
The proposer sends a representative to hear opinions and answer questions
in both cases. -/
def groupParticipation (listened answered briefingRequested relevantBodyExplained : Bool) : Bool :=
  listened && answered && (!briefingRequested || relevantBodyExplained)

theorem requested_briefing (listened answered : Bool) :
    groupParticipation listened answered true false = false ∧
    groupParticipation listened answered false false = (listened && answered) := by
  simp [groupParticipation]

/-- Arts. 21–23, 27. The steps concern an agenda-listed NPC bill. Indexes are
positions in a procedural record. The plenary hears the explanation before delegations deliberate;
the unified review draws on both delegations' and special committees' input.
No ordering between those two streams of input is assumed. -/
structure CongressRecord where
  plenaryHeardProposer : Nat
  delegationsReviewed : Nat
  committeeOpinions : Nat
  unifiedReview : Nat
  presidiumApprovedReportAndRevision : Nat
  circulatedReportAndRevision : Nat
  delegationsReviewedRevision : Nat
  lawCommitteePreparedVotingText : Nat
  presidiumSubmittedToPlenary : Nat
  deriving Repr

def congressSequence (r : CongressRecord) : Prop :=
  r.plenaryHeardProposer < r.delegationsReviewed ∧
  r.delegationsReviewed < r.unifiedReview ∧ r.committeeOpinions < r.unifiedReview ∧
  r.unifiedReview < r.presidiumApprovedReportAndRevision ∧
  r.presidiumApprovedReportAndRevision < r.circulatedReportAndRevision ∧
  r.circulatedReportAndRevision < r.delegationsReviewedRevision ∧
  r.delegationsReviewedRevision < r.lawCommitteePreparedVotingText ∧
  r.lawCommitteePreparedVotingText < r.presidiumSubmittedToPlenary

theorem voting_text_after_both_inputs (r : CongressRecord) (h : congressSequence r) :
    r.committeeOpinions < r.presidiumSubmittedToPlenary ∧
    r.delegationsReviewed < r.presidiumSubmittedToPlenary := by
  unfold congressSequence at h
  omega

/-- Arts. 22–23. The special committee gives its opinion to the Presidium
and circulates it to the meeting. The Constitution and Law Committee's unified
report accounts for constitutional issues involved and important differing views. -/
def reportContents (constitutionalIssue importantDissent explainsIssue explainsDissent : Bool) : Bool :=
  (!constitutionalIssue || explainsIssue) && (!importantDissent || explainsDissent)

def congressCommitteeDocuments (opinionToPresidium opinionCirculated reportAndRevisionToPresidium
    constitutionalIssue importantDissent explainsIssue explainsDissent : Bool) : Bool :=
  opinionToPresidium && opinionCirculated && reportAndRevisionToPresidium &&
    reportContents constitutionalIssue importantDissent explainsIssue explainsDissent

inductive CongressDiscussion where | delegationHeads | selectedDeputies deriving DecidableEq, Repr

/-- Art. 24. If the Presidium's executive chairpersons use either optional
route, its subject, participants and reporting requirement remain binding. -/
def art24Discussion (route : CongressDiscussion) (necessary major technical selectedByDelegations
    resultsAndViewsReported : Bool) : Bool :=
  resultsAndViewsReported && major && match route with
    | .delegationHeads => necessary
    | .selectedDeputies => technical && selectedByDelegations

/-- Arts. 25 and 43. The assembly fixes the competent consenting body and
the recipient of the report. Withdrawal request includes the proposer's reasons. -/
inductive AgendaBody where | presidium | chairpersons deriving DecidableEq, Repr

def agendaBody : Assembly → AgendaBody
  | .nationalCongress => .presidium
  | .standingCommittee => .chairpersons

def withdrawalEndsReview (a : Assembly) (listed beforeVote proposerRequested gaveReasons : Bool)
    (consent : Option AgendaBody) (reportedTo : Option Assembly) : Bool :=
  listed && beforeVote && proposerRequested && gaveReasons &&
    consent == some (agendaBody a) && reportedTo == some a

theorem withdrawal_requires_consent_and_report (a : Assembly) (l b p r : Bool)
    (consent : Option AgendaBody) (reportedTo : Option Assembly)
    (h : withdrawalEndsReview a l b p r consent reportedTo = true) :
    consent = some (agendaBody a) ∧ reportedTo = some a ∧ b = true := by
  simp [withdrawalEndsReview] at h
  exact ⟨h.1.2, h.2, h.1.1.1.1.2⟩

/-- Art. 26. A major issue needing further study may be referred on the
Presidium's proposal and the NPC plenary's decision. The selected mandate
determines what the Standing Committee brings to the next NPC meeting. -/
inductive FurtherMandate where | decideAndReport | proposeAmendment deriving DecidableEq, Repr
inductive NextSession where | reportDecision | submitRevisionForNpcDecision deriving DecidableEq, Repr

def nextNpcSession (majorIssueNeedsStudy presidiumProposed plenaryAuthorized : Bool)
    (mandate : FurtherMandate) : Option NextSession :=
  if majorIssueNeedsStudy && presidiumProposed && plenaryAuthorized then
    match mandate with
    | .decideAndReport => some .reportDecision
    | .proposeAmendment => some .submitRevisionForNpcDecision
  else none

theorem mandate_boundary (m : FurtherMandate) (s p a : Bool) :
    nextNpcSession s p a m = none ↔ ¬(s = true ∧ p = true ∧ a = true) := by
  cases m <;> simp [nextNpcSession] <;> grind

inductive Publication where | presidentialOrder | committeeAnnouncement deriving DecidableEq, Repr

/-- Arts. 28, 47 and 52. For a duly submitted final voting text, return the
prescribed publication instrument after passage; the underlying vote still
distinguishes a legitimate rejection from invalid counts. -/
def publicationAfterVote (interpretation : Bool) (members attending yes : Nat) : Option Publication :=
  if wholeBodyVote members attending yes == some true then
    some (if interpretation then .committeeAnnouncement else .presidentialOrder)
  else none

theorem publication_requires_passage (i : Bool) (m a y : Nat) :
    (publicationAfterVote i m a y).isSome = true ↔ 0 < m ∧ a ≤ m ∧ y ≤ a ∧ m < 2*y := by
  simpa [publicationAfterVote, apply_ite] using passage_iff m a y

end CnLaw.Semantics.Legislation
