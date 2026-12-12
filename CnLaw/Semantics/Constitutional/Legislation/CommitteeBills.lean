import CnLaw.Semantics.Constitutional.Legislation.NpcBills

namespace CnLaw.Semantics.Legislation

/-- Art. 31. The exception to the seven-day circulation rule leaves the duty
to invite relevant NPC deputies to the deliberation intact. Natural-number
day indexes refer to the same civil calendar. -/
def committeeSessionNotice (special invitedDeputies : Bool) (sent meeting : Nat) : Prop :=
  (special = true ∨ sent + 7 ≤ meeting) ∧ invitedDeputies = true

theorem exception_preserves_invitation (sent meeting : Nat) :
    committeeSessionNotice true false sent meeting ↔ False := by simp [committeeSessionNotice]

theorem committee_notice_boundary (sent : Nat) :
    committeeSessionNotice false true sent (sent+7) ∧
    ¬committeeSessionNotice false true sent (sent+6) := by
  simp [committeeSessionNotice]

inductive Reading where | first | second | third deriving DecidableEq, Repr
inductive ReadingDocument where
  | proposerExplanation | amendmentsAndMainQuestions | deliberationResult
  deriving DecidableEq, Repr
inductive GroupTask where | preliminary | furtherStudy | revisedDraft deriving DecidableEq, Repr

/-- Art. 32(2–4). Each listed plenary report precedes the corresponding group
review. Under para. 5 the Committee may also convene joint groups or a plenary
to discuss major questions as needed. -/
def readingAgenda : Reading → ReadingDocument × GroupTask
  | .first => (.proposerExplanation, .preliminary)
  | .second => (.amendmentsAndMainQuestions, .furtherStudy)
  | .third => (.deliberationResult, .revisedDraft)

def readingRecord (r : Reading) (document : ReadingDocument) (task : GroupTask)
    (heardAt groupAt : Nat) : Bool :=
  (document, task) == readingAgenda r && decide (heardAt < groupAt)

/-- Arts. 32–33. These are available submission routes, not time limits for
completion. Art. 33's short-bill qualification scopes the one-reading route.
In particular the reading used here follows the institutional commentary
linked in the coverage notes. Urgency is assessed as a fact. -/
def maySubmitAfterReading (r : Reading) (broadAgreement singleMatter partialAmendment urgent : Bool) : Bool :=
  match r with
  | .first => (singleMatter || partialAmendment) && (broadAgreement || urgent)
  | .second => broadAgreement
  | .third => true

theorem ordinary_three_readings (r : Reading) :
    maySubmitAfterReading r false false false false = true ↔ r = .third := by
  cases r <;> simp [maySubmitAfterReading]

theorem emergency_short_bill (singleMatter partialAmendment : Bool) :
    maySubmitAfterReading .first false singleMatter partialAmendment true =
      (singleMatter || partialAmendment) := by simp [maySubmitAfterReading]

/-- Arts. 35–38. For the listed bill, each relevant special committee reviews
and circulates its views. It may invite members of other special committees.
Unified review draws on SC members', committees' and other views. If an
opinion is rejected it must go back to the committee. In the unified review
the invitation to the relevant committees' members is obligatory. -/
structure CommitteeReview where
  specialOpinionCirculated : Bool
  specialCommitteeInPlenary : Bool
  memberCommitteeAndOtherViewsConsidered : Bool
  accountOfChangesOrResultAndRevision : Bool
  constitutionalIssue : Bool
  importantDissent : Bool
  explainsIssue : Bool
  explainsDissent : Bool
  relevantMembersInvited : Bool
  rejectedSpecialOpinion : Bool
  feedbackToCommittee : Bool
  majorDisagreementBetweenCommittees : Bool
  reportedToChairpersons : Bool
  deriving Repr

def committeeReviewComplete (r : CommitteeReview) : Bool :=
  r.specialOpinionCirculated && r.specialCommitteeInPlenary &&
  r.memberCommitteeAndOtherViewsConsidered && r.accountOfChangesOrResultAndRevision &&
  reportContents r.constitutionalIssue r.importantDissent r.explainsIssue r.explainsDissent &&
  r.relevantMembersInvited && (!r.rejectedSpecialOpinion || r.feedbackToCommittee) &&
  (!r.majorDisagreementBetweenCommittees || r.reportedToChairpersons)

theorem rejected_opinion_needs_feedback (r : CommitteeReview) (h : r.rejectedSpecialOpinion = true) :
    committeeReviewComplete { r with feedbackToCommittee := false } = false := by
  simp [committeeReviewComplete, h]

/-- Arts. 35–37. Permission to request that relevant bodies send responsible
officials is conditional on need; the committee still deliberates in plenary. -/
inductive CommitteeMeetingKind where | specialReview | unifiedReview deriving DecidableEq, Repr
inductive Invitation where | permitted | required deriving DecidableEq, Repr

def memberInvitation : CommitteeMeetingKind → Invitation
  | .specialReview => .permitted
  | .unifiedReview => .required

def mayRequestOfficials (needForBriefing : Bool) : Bool := needForBriefing

/-- Art. 39(2–3). The two fact patterns can overlap, producing two duties.
The need for a feasibility assessment or hearing is an externally established
judgment. Each required meeting includes its respective constituencies and
generates a report to the Standing Committee. -/
structure ConsultationFacts where
  technical : Bool
  needsFeasibility : Bool
  majorDisagreement : Bool
  majorInterestAdjustment : Bool
  needsHearing : Bool
  deriving Repr

def needsExpertMeeting (f : ConsultationFacts) : Bool := f.technical && f.needsFeasibility

def needsPublicHearing (f : ConsultationFacts) : Bool :=
  (f.majorDisagreement || f.majorInterestAdjustment) && f.needsHearing

structure ConsultationRecord where
  -- Views heard by the Constitution and Law Committee, relevant committees and SC staff.
  allThreeBodiesHeardViews : Bool
  -- Draft sent to relevant deputies, local standing committees, bodies, organizations and experts.
  staffSoughtListedRecipientsViews : Bool
  -- Each meeting includes the participants listed in the corresponding paragraph.
  expertMeetingWithParticipants : Bool
  expertMeetingReportedToSC : Bool
  hearingWithParticipants : Bool
  hearingReportedToSC : Bool
  deriving Repr

def consultationComplete (f : ConsultationFacts) (r : ConsultationRecord) : Bool :=
  r.allThreeBodiesHeardViews && r.staffSoughtListedRecipientsViews &&
  (!needsExpertMeeting f || (r.expertMeetingWithParticipants && r.expertMeetingReportedToSC)) &&
  (!needsPublicHearing f || (r.hearingWithParticipants && r.hearingReportedToSC))

theorem overlapping_consultation_duties (f : ConsultationFacts) (r : ConsultationRecord)
    (ex : needsExpertMeeting f = true) (hearing : needsPublicHearing f = true)
    (valid : consultationComplete f r = true) :
    r.expertMeetingWithParticipants = true ∧ r.expertMeetingReportedToSC = true ∧
    r.hearingWithParticipants = true ∧ r.hearingReportedToSC = true := by
  simp [consultationComplete, ex, hearing] at valid
  exact ⟨valid.1.2.1, valid.1.2.2, valid.2.1, valid.2.2⟩

/-- Art. 40. After the session the ordinary route publishes the draft and
explanations. The consultation generally lasts at least 30 days. A shorter
period calls for assessment under that qualification. Only a Chairpersons'
Council decision supplies the specified exception to releasing the draft. -/
inductive CommentWindow where
  | exemptFromDraftRelease | draftOrNotesMissing | ordinaryWindow | assessShortWindow
  deriving DecidableEq, Repr

def assessCommentWindow (chairpersonsWithheld afterSessionDraftAndNotes : Bool)
    (days : Nat) : CommentWindow :=
  if chairpersonsWithheld then .exemptFromDraftRelease
  else if !afterSessionDraftAndNotes then .draftOrNotesMissing
  else if 30 ≤ days then .ordinaryWindow else .assessShortWindow

/-- Where comments were sought, the consultation outcome must be communicated publicly. -/
def publicFeedback (consultationHeld outcomePublished : Bool) : Prop :=
  consultationHeld = true → outcomePublished = true

theorem ordinary_window_iff (days : Nat) :
    assessCommentWindow false true days = .ordinaryWindow ↔ 30 ≤ days := by
  simp [assessCommentWindow]

/-- Arts. 41–42. The staff collate group and other views and supporting
materials, distributing them to both kinds of committee, and to the session
as needed. Before the results report on a bill intended for adoption staff
may evaluate feasibility, timing, social effects and likely problems. The
Constitution and Law Committee explains an evaluation in its report. -/
def distributeMaterials (collated sentToLawCommittee sentToRelevantCommittees neededAtSession
    printedForSession : Bool) : Bool :=
  collated && sentToLawCommittee && sentToRelevantCommittees && (!neededAtSession || printedForSession)

def mayEvaluate (intendedForAdoption beforeResultsReport : Bool) : Bool :=
  intendedForAdoption && beforeResultsReport

def evaluationAccountedFor (evaluated explainedInReport : Bool) : Prop :=
  evaluated = true → explainedInReport = true

/-- Art. 44(1): formal submission to the plenary presupposes the Standing
Committee reading of the revised draft, preparation of the voting text by the
Constitution and Law Committee in light of members' views, then submission by
the Chairpersons' Council. The vote itself is checked with wholeBodyVote. -/
def committeeVotingSequence (considered prepared submitted : Nat) : Prop :=
  considered < prepared ∧ prepared < submitted

/-- Art. 44(2–3). A separate clause vote needs the Council's decision before
the final vote on a specific important and much-disputed provision. Afterwards
the Council can submit the text or hold it over for further committee study.
Neither numerical outcome of the clause vote itself enacts the entire bill. -/
def separateVoteAvailable (beforeBillVote individualImportantClause majorDisagreement
    chairpersonsDecidedAfterReview : Bool) : Bool :=
  beforeBillVote && individualImportantClause && majorDisagreement && chairpersonsDecidedAfterReview

inductive AfterClauseVote where | submitBill | holdForCommittees deriving DecidableEq, Repr
def clauseVoteDisposition (clauseVoteHeld : Bool) (decision : Option AfterClauseVote) : Option AfterClauseVote :=
  if clauseVoteHeld then decision else none

theorem clause_vote_needs_further_decision (held : Bool) (decision : Option AfterClauseVote) :
    clauseVoteDisposition held decision = none ↔ held = false ∨ decision = none := by
  cases held <;> simp [clauseVoteDisposition]

/-- Art. 45. Inputs record completed calendar years from shelving due to major
disagreements about necessity/feasibility, or from a deferred vote with no
relisting. Relisting defeats the second ground. Permission to terminate includes
reporting to the Standing Committee; necessity can support an extension instead. -/
inductive DelayGround where
  | shelved (majorDisagreement : Bool)
  | voteDeferred (relisted : Bool)
  deriving DecidableEq, Repr

def delayEligible (ground : DelayGround) (years : Nat) : Bool :=
  decide (2 ≤ years) && match ground with
    | .shelved disagreement => disagreement
    | .voteDeferred relisted => !relisted

inductive DelayChoice where | terminate | extend deriving DecidableEq, Repr
def delayChoiceAvailable (ground : DelayGround) (years : Nat) (choice : DelayChoice)
    (extensionNecessary : Bool) : Bool :=
  delayEligible ground years && match choice with
    | .terminate => true
    | .extend => extensionNecessary

def terminationReport (chairpersonsTerminated reportedToCommittee : Bool) : Prop :=
  chairpersonsTerminated = true → reportedToCommittee = true

theorem deferred_bill_relisted (years : Nat) :
    delayEligible (.voteDeferred true) years = false := by simp [delayEligible]

theorem two_years_opens_choice (necessary : Bool) :
    delayChoiceAvailable (.shelved true) 1 .terminate necessary = false ∧
    delayChoiceAvailable (.shelved true) 2 .terminate necessary = true ∧
    delayChoiceAvailable (.shelved true) 2 .extend necessary = necessary := by
  simp [delayChoiceAvailable, delayEligible]

/-- Art. 46. Once the grouped amendment satisfies all conditions and the
Chairpersons' Council so decides, both joint and separate votes are available. -/
inductive PackageVote where | jointly | separately deriving DecidableEq, Repr
def packageVoting (multipleLaws relatedSubject individualProvisions submittedTogether
    councilDecided : Bool) (_ : PackageVote) : Bool :=
  multipleLaws && relatedSubject && individualProvisions && submittedTogether && councilDecided

theorem package_methods_equivalent (m s p j d : Bool) :
    packageVoting m s p j d .jointly = packageVoting m s p j d .separately := rfl

end CnLaw.Semantics.Legislation
