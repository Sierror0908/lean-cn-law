import CnLaw.Semantics.Constitutional.Legislation.NpcBills

namespace CnLaw.Semantics.Legislation

/-- Arts. 48–49. The Standing Committee exercises the power of statutory
interpretation. Two grounds can coexist. Subsequent events alone only qualify
if they give rise to a need to clarify the legal basis for application. -/
def interpretationGround (meaningNeedsClarification subsequentSituation applicationBasisUnclear : Bool) : Bool :=
  meaningNeedsClarification || (subsequentSituation && applicationBasisUnclear)

inductive Requester where
  | national (body : NationalSponsor)
  | provincialStandingCommittee -- province, autonomous region or centrally administered municipality
  | other
  deriving DecidableEq, Repr
inductive RequestKind where | interpretation | relatedBill deriving DecidableEq, Repr

def art49Request : Requester → RequestKind → Bool
  | .national _, _ | .provincialStandingCommittee, .interpretation => true
  | _, _ => false

theorem request_and_competence_differ (body : NationalSponsor) :
    art49Request (.national body) .relatedBill = true ∧
    art49Request .provincialStandingCommittee .interpretation = true ∧
    art49Request .provincialStandingCommittee .relatedBill = false := by simp [art49Request]

/-- Arts. 50–52. Timestamps index the staff's researched draft, the Council's
agenda decision, Standing Committee consideration, Constitution and Law
Committee revision in light of members' views and resulting voting text,
plenary vote, and announcement by the Standing Committee. -/
structure InterpretationProceedings where
  staffDraft : Nat
  chairpersonsList : Nat
  standingCommitteeConsideration : Nat
  lawCommitteeVotingText : Nat
  standingCommitteeVote : Nat
  standingCommitteeAnnouncement : Nat
  deriving Repr

def interpretationSequence (r : InterpretationProceedings) : Prop :=
  r.staffDraft < r.chairpersonsList ∧ r.chairpersonsList < r.standingCommitteeConsideration ∧
  r.standingCommitteeConsideration < r.lawCommitteeVotingText ∧
  r.lawCommitteeVotingText < r.standingCommitteeVote ∧
  r.standingCommitteeVote < r.standingCommitteeAnnouncement

/-- Arts. 48, 50–53. Evidence for a duly issued interpretation by the SC under
this route. Art. 49 permits requests; such a request is not a necessary premise
for every interpretation. Once issued, the interpretation has the force of law. -/
def interpretationIssued (meaning later basis : Bool) (r : InterpretationProceedings)
    (members attending yes : Nat) : Prop :=
  interpretationGround meaning later basis = true ∧ interpretationSequence r ∧
  publicationAfterVote true members attending yes = some .committeeAnnouncement

theorem issued_requires_lawful_vote (m l b : Bool) (r : InterpretationProceedings)
    (n a y : Nat) (h : interpretationIssued m l b r n a y) :
    r.staffDraft < r.standingCommitteeAnnouncement ∧ 0 < n ∧ a ≤ n ∧ y ≤ a ∧ n < 2*y := by
  obtain ⟨_, seq, vote⟩ := h
  have yesVote : wholeBodyVote n a y = some true := by
    simpa [publicationAfterVote] using vote
  obtain ⟨hn, ha, hy, hmajor⟩ := (passage_iff n a y).1 yesVote
  refine ⟨?_, hn, ha, hy, hmajor⟩
  unfold interpretationSequence at seq
  omega

/-- A fully ordered enactment record is possible. In a body of three, two
affirmative votes can pass an interpretation even if the third member is absent. -/
theorem interpretation_complete_example :
    interpretationIssued true false false ⟨0,1,2,3,4,5⟩ 3 2 2 := by
  unfold interpretationIssued interpretationSequence
  decide

theorem new_facts_alone (later : Bool) : interpretationGround false later false = false := by
  simp [interpretationGround]

/-- Art. 53 attaches equal force to the SC's statutory interpretation. Both
constructors refer to issued instruments; a draft has its own procedural type. -/
inductive EnactedInstrument where | nationalLaw | scStatutoryInterpretation deriving DecidableEq, Repr
def hasForceOfNationalLaw : EnactedInstrument → Bool
  | .nationalLaw | .scStatutoryInterpretation => true

/-- Art. 54 assigns legislative leadership and coordination to these two
assemblies. How to strengthen organization and coordination in a particular
legislative program requires institutional judgment. -/
def art54LeadInstitutions : List Assembly := [.nationalCongress, .standingCommittee]

end CnLaw.Semantics.Legislation
