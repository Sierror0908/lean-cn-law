import CnLaw.Semantics.Constitutional.Legislation.Supervision
import CnLaw.Semantics.Constitutional.Legislation.StatutoryInterpretation

/-! The record-and-review procedures in Arts. 110–116 and the special regimes
in Arts. 117–120 of the 2023 Legislation Law. Institutional findings, calendar
cutoffs and any necessary discretionary decisions are explicit inputs. -/
namespace CnLaw.Semantics.Legislation.RecordReview
open Supervision

inductive Instrument where
  | law | admin | localRegulation | autonomy | departmentalRule | provincialGovRule | otherLocalGovRule
  | otherNormativeDocument
  deriving DecidableEq, Repr

def ordinaryReviewTarget : Instrument → Bool
  | .admin | .localRegulation | .autonomy => true
  | _ => false

inductive Applicant where
  | stateCouncil | militaryCommission | supervisionCommission | supremeCourt
  | supremeProcuratorate | provincialLevelStanding | otherStateOrgan
  | socialGroup | enterpriseOrInstitution | citizen
  deriving DecidableEq, Repr

def requestBody : Applicant → Bool
  | .stateCouncil | .militaryCommission | .supervisionCommission | .supremeCourt
  | .supremeProcuratorate | .provincialLevelStanding => true
  | _ => false

inductive Intake where
  | requestJointReview | suggestionWorkingBody | suggestionAlsoToCommittee | outsideArt110
  deriving DecidableEq, Repr

/-- Art. 110. Both submissions are written and addressed to the NPC Standing
Committee. The applicant's assessment triggers review. A request goes to the
special committee and working body for review and opinion. A suggestion goes
to the working body with a further referral if necessary. -/
def intake (a : Applicant) (i : Instrument) (writtenToNpc contradiction otherLegalityIssue
    committeeNeeded : Bool) : Intake :=
  if !writtenToNpc || !ordinaryReviewTarget i then .outsideArt110
  else if requestBody a then
    if contradiction || otherLegalityIssue then .requestJointReview else .outsideArt110
  else if !contradiction then .outsideArt110
  else if committeeNeeded then .suggestionAlsoToCommittee else .suggestionWorkingBody

theorem only_designated_bodies_make_requests (a : Applicant) (i : Instrument) (w c l n : Bool)
    (h : intake a i w c l n = .requestJointReview) : requestBody a = true := by
  unfold intake at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all

theorem suggestion_referral (n : Bool) :
    intake .citizen .localRegulation true true false n =
      (if n then .suggestionAlsoToCommittee else .suggestionWorkingBody) ∧
    intake .citizen .localRegulation true false true n = .outsideArt110 := by
  cases n <;> decide

inductive ReviewOffice where | npcCommitteeOrWorkingBody | councilFilingOffice
  deriving Repr, DecidableEq

/-- Art. 111. The NPC list is open ("等"); extension must be affirmatively
established for the submitted instrument. The Council has its own list. -/
def proactive (office : ReviewOffice) (i : Instrument) (filed otherNpcBasis : Bool) : Bool :=
  filed && match office with
  | .npcCommitteeOrWorkingBody => ordinaryReviewTarget i || otherNpcBasis
  | .councilFilingOffice => match i with
    | .localRegulation | .autonomy | .departmentalRule | .provincialGovRule => true
    | _ => false

def targeted (office : ReviewOffice) (i : Instrument) (filed otherNpcBasis needed : Bool) : Bool :=
  proactive office i filed otherNpcBasis && needed

theorem targeted_requires_filing_and_need (o : ReviewOffice) (i : Instrument) (b n : Bool) :
    targeted o i false b n = false ∧ targeted o i true b false = false := by
  simp [targeted, proactive]

inductive OpinionRoute where | directWritten | jointMeetingThenWritten
  deriving DecidableEq, Repr

/-- Art. 112(1). The joint meeting comprises the Constitution and Law Committee,
relevant special committee(s) and working body. The issuer must be called
to explain before the written opinion on that route. -/
def writtenOpinion (i : Instrument) (concern : Bool) (route : OpinionRoute)
    (jointMeeting issuerCalledToExplain issuedInWriting : Bool) : Bool :=
  ordinaryReviewTarget i && concern && issuedInWriting &&
    match route with
    | .directWritten => true
    | .jointMeetingThenWritten => jointMeeting && issuerCalledToExplain

inductive ReplyTo where | constitutionAndLaw | concernedCommittee | workingBody | other
  deriving Repr, DecidableEq

/-- Day numbers and the deadline two calendar months from the opinion are
supplied on the same legal calendar. The issuer studies and states whether to
amend/repeal and gives feedback to one of the listed bodies. -/
def replyInTime (opinionDay twoMonthDeadline replyDay : Nat) (studiedAndStated : Bool)
    (recipient : ReplyTo) : Bool :=
  studiedAndStated && recipient != .other &&
    decide (opinionDay ≤ replyDay ∧ replyDay ≤ twoMonthDeadline)

theorem reply_window (s deadline day : Nat) (r : ReplyTo) (study : Bool) :
    replyInTime s deadline day study r = true ↔
    study = true ∧ r ≠ .other ∧ s ≤ day ∧ day ≤ deadline := by
  simp [replyInTime, and_assoc]

inductive IssuerAction where | changedAsAdvised | repealedAsAdvised | refusal | pending
  deriving Repr, DecidableEq

inductive Next where
  | closeReview | submitRevocationToChairs | awaitDecision
  deriving Repr, DecidableEq

/-- 112(2–3). Closing requires compliance with the issued opinion. Once the
review establishes that a concern requires amendment/repeal and the issuer
refuses, the reviewing bodies must submit a revocation motion/proposal. The
Council of Chairpersons decides on submission to the Standing Committee. -/
def nextStep (opinionIssued reviewRequiresChange : Bool) : IssuerAction → Next
  | .changedAsAdvised | .repealedAsAdvised =>
    if opinionIssued then .closeReview else .awaitDecision
  | .refusal => if reviewRequiresChange then .submitRevocationToChairs else .awaitDecision
  | .pending => .awaitDecision

theorem closure_requires_compliance (o need : Bool) (a : IssuerAction) :
    nextStep o need a = .closeReview ↔
    o = true ∧ (a = .changedAsAdvised ∨ a = .repealedAsAdvised) := by
  cases a <;> cases o <;> cases need <;> decide

theorem escalation_requires_refusal (o need : Bool) (a : IssuerAction) :
    nextStep o need a = .submitRevocationToChairs ↔ need = true ∧ a = .refusal := by
  cases a <;> cases o <;> cases need <;> decide

inductive RevocationStage where | noMotion | beforeChairs | beforeNpcStanding | decidedByNpcStanding
  deriving Repr, DecidableEq

def revocationStage (step : Next) (submittedToChairs chairsReferred standingDecided : Bool) :
    RevocationStage :=
  if step != .submitRevocationToChairs || !submittedToChairs then .noMotion
  else if !chairsReferred then .beforeChairs
  else if standingDecided then .decidedByNpcStanding else .beforeNpcStanding

theorem decision_requires_referral (step : Next) (sent referred decided : Bool) :
    revocationStage step sent referred decided = .decidedByNpcStanding ↔
    step = .submitRevocationToChairs ∧ sent = true ∧ referred = true ∧ decided = true := by
  cases step <;> cases sent <;> cases referred <;> cases decided <;> decide

/-- Arts. 113–115. Feedback follows a suggestion under Art. 110(2), whereas
publication is optional. Record-review bodies must maintain coordination and
promptly transfer both requests and suggestions belonging to another body. -/
def suggestionFeedback : Intake → Bool
  | .suggestionWorkingBody | .suggestionAlsoToCommittee => true
  | _ => false

/-- Article 113 leaves public disclosure of suggestion reviews to the reviewing
bodies. Other tracks require their own legal basis. -/
def feedbackComplete (track : Intake) (givenAsRequired _publiclyDisclosed : Bool) : Option Bool :=
  if suggestionFeedback track then some givenAsRequired else none

theorem publication_cannot_replace_feedback (published : Bool) :
    feedbackComplete .suggestionWorkingBody false published = some false ∧
    feedbackComplete .suggestionAlsoToCommittee false published = some false := ⟨rfl, rfl⟩

theorem feedback_scope (track : Intake) (given published : Bool) :
    feedbackComplete track given published = none ↔ suggestionFeedback track = false := by
  cases track <;> simp [feedbackComplete,suggestionFeedback]

inductive Submission where | request | suggestion deriving DecidableEq, Repr

def transferDue (_ : Submission) (belongsElsewhere : Bool) : Bool := belongsElsewhere

def coordinationComplete (s : Submission) (mechanismEstablishedAndMaintained
    belongsElsewhere promptlyTransferred : Bool) : Bool :=
  mechanismEstablishedAndMaintained && (!transferDue s belongsElsewhere || promptlyTransferred)

def otherRecipientSetsProcedure (i : Instrument) (otherAcceptingBody filed
    preservesLegalUnity : Bool) : Bool :=
  otherAcceptingBody && filed && preservesLegalUnity &&
    match i with
    | .localRegulation | .autonomy | .departmentalRule | .provincialGovRule | .otherLocalGovRule => true
    | _ => false

theorem both_tracks_transfer (elsewhere : Bool) :
    transferDue .request elsewhere = elsewhere ∧ transferDue .suggestion elsewhere = elsewhere :=
  ⟨rfl,rfl⟩

/-- Art. 116 assigns the clean-up of the enumerated instruments, including
other normative documents, to their own issuers, guided by legal unity and
the needs of reform and development. -/
def cleanup (_ : Instrument) (ownIssuer unityPrinciple reformDevelopmentNeeds : Bool) : Bool :=
  ownIssuer && unityPrinciple && reformDevelopmentNeeds

inductive MilitaryActor where
  | centralCommission | theaterCommand | serviceOrArm | armedPolice | other
  deriving DecidableEq, Repr

inductive MilitaryInstrument where | regulation | rule deriving DecidableEq, Repr

/-- Art. 117(1–2). The regulation basis is the Constitution and laws. Rule
basis means the applicable laws and CMC military regulations, decisions and
orders; authority within the actor's own sphere is additionally required. -/
def militaryIssuer (a : MilitaryActor) (k : MilitaryInstrument) (basis inScope : Bool) : Bool :=
  match a, k with
  | .centralCommission, .regulation => basis
  | .theaterCommand, .rule | .serviceOrArm, .rule | .armedPolice, .rule => basis && inScope
  | _, _ => false

def militaryImplementation (_ : MilitaryInstrument) (insideForces : Bool) : Bool := insideForces

def militaryProcedures (a : MilitaryActor) (followsLawPrinciples : Bool) : Bool :=
  a == .centralCommission && followsLawPrinciples

theorem military_scope (k : MilitaryInstrument) :
    militaryImplementation k false = false ∧ militaryImplementation k true = true := ⟨rfl,rfl⟩

/-- Art. 118: the National Commission of Supervision issues supervisory
regulations under the Constitution, laws and relevant NPCSC decisions and
files them with the NPCSC. This provision specifies the recipient. -/
def supervisionRegulation (issuer : Applicant) (hasLegalBasis filedWithNpcStanding : Bool) : Bool :=
  issuer == .supervisionCommission && hasLegalBasis && filedWithNpcStanding

inductive JudicialActor where | supremeCourt | supremeProcuratorate | otherCourt | otherProcuratorate
  deriving DecidableEq, Repr

inductive LegislativeReferral where | none | requestInterpretation | proposeEnactmentOrAmendment
  deriving DecidableEq, Repr

/-- Art. 119. Inputs concern a judicial/procuratorial interpretation on
concrete application in the issuer's adjudicative/procuratorial work.
Art. 48(2) lists two triggers; either requires one of the two NPCSC routes. -/
def judicialInterpretation (a : JudicialActor) (chieflySpecific faithfulToPurposePrinciplesIntent
    requiresMeaning subsequentSituation basisUnclear : Bool) (response : LegislativeReferral) : Bool :=
  (a == .supremeCourt || a == .supremeProcuratorate) && chieflySpecific &&
    faithfulToPurposePrinciplesIntent && (!(interpretationGround requiresMeaning subsequentSituation basisUnclear) || response != .none)

def interpretationFiling (filedWithNpcStanding : Bool) (published filed : Nat) : Bool :=
  filedWithNpcStanding && timely published filed

theorem lower_court_excluded (specific faithful meaning facts basis : Bool) (r : LegislativeReferral) :
    judicialInterpretation .otherCourt specific faithful meaning facts basis r = false ∧
    judicialInterpretation .otherProcuratorate specific faithful meaning facts basis r = false := ⟨rfl,rfl⟩

theorem art48_requires_referral (m n b : Bool) :
    judicialInterpretation .supremeCourt true true m n b .none = true ↔
      interpretationGround m n b = false := by
  cases m <;> cases n <;> cases b <;> decide

/-- Art. 120 gives the original law's commencement. The later amendment
decision separately fixes commencement of the 2023 wording. Comparisons
take a valid calendar-date key YYYYMMDD. -/
inductive CommencementEvent where | original2000 | amendment2023
  deriving Repr, DecidableEq

def commencement : CommencementEvent → Nat
  | .original2000 => 20000701
  | .amendment2023 => 20230315

theorem edition_starts_differ (day : Nat) (h₁ : 20000701 ≤ day) (h₂ : day < 20230315) :
    commencement .original2000 ≤ day ∧ ¬commencement .amendment2023 ≤ day := by
  simp [commencement, h₁, Nat.not_le.mpr h₂]

end CnLaw.Semantics.Legislation.RecordReview
