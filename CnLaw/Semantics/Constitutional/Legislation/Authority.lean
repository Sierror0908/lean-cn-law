import CnLaw.Generated.Constitutional.LegislationLaw

/-! # 2023 年《立法法》第 10–16、61、63、65 条
日期输入采用按法定历法核定的日序号。期间的末日在数据中注明；
五年上限和届满前六个月的报告截止日均由同一起止日期按历法换算。 -/
namespace CnLaw.Semantics.Legislation

inductive Body where
  | npc | standingCommittee | stateCouncil | other
  deriving DecidableEq, Repr

/-- Four routes expressly described in article 10. Each query tests one named route.
Partial amendments during a recess must preserve
the basic principles of the NPC law; express delegation is a separate route. -/
inductive LegislativeAct where
  | npcBasic | otherLaw | partialNpcAmendment (inRecess preservesPrinciples : Bool)
  | expresslyAuthorizedByNpc
  deriving DecidableEq, Repr

def art10Authority : Body → LegislativeAct → Bool
  | .npc, .npcBasic | .standingCommittee, .otherLaw
  | .standingCommittee, .expresslyAuthorizedByNpc => true
  | .standingCommittee, .partialNpcAmendment recess faithful => recess && faithful
  | _, _ => false

/-- Art. 11 enumeration. The catch-all and the scope of judicial matters under
Art. 12 require classification of the subject of the particular measure. -/
inductive ReservedMatter where
  | sovereignty | stateOrgans | autonomousInstitutions | crimePenalty | politicalOrPersonalLiberty
  | basicTax | takingPrivateProperty | basicCivil | basicEconomic | litigationArbitration | otherReserved
  deriving DecidableEq, Repr

/-- Further Art. 12 exclusions indicated by “等事项” require independent legal review. -/
inductive FurtherExclusions where | cleared | applies | unexamined
  deriving DecidableEq, Repr

def mayDelegateSubject (matter : ReservedMatter) (judicialSystem : Bool)
    (further : FurtherExclusions) : Bool :=
  match matter with
  | .crimePenalty | .politicalOrPersonalLiberty => false
  | _ => !judicialSystem && further == .cleared

structure Grant where
  issuer : Body
  recipient : Body
  matters : List ReservedMatter
  /-- Purpose, scope, term and guiding principles are stated, as required by Art. 13. -/
  termsSpecified : Bool
  startDay : Nat
  lastDay : Nat
  fiveYearLastDay : Nat
  differentTermSpecified : Bool
  deriving Repr

structure Exercise where
  matter : ReservedMatter
  day : Nat
  actor : Body
  practicalNeed : Bool
  withinStatedScope : Bool
  withinPurposeAndPrinciples : Bool
  judicialSystem : Bool
  furtherExclusions : FurtherExclusions
  /-- The reserved subject is already governed by enacted law, including under Art. 14. -/
  governedByLaw : Bool
  deriving Repr

/-- Authority to adopt an administrative regulation first, on an Art. 11 subject.
The same grant cannot be used by another agency. The dates are inclusive. -/
def art12Authorized (g : Grant) (e : Exercise) : Bool :=
  (g.issuer == .npc || g.issuer == .standingCommittee) &&
    g.recipient == .stateCouncil && e.actor == g.recipient &&
    g.termsSpecified && g.matters.contains e.matter && e.practicalNeed &&
    e.withinStatedScope && e.withinPurposeAndPrinciples && mayDelegateSubject e.matter e.judicialSystem e.furtherExclusions &&
    !e.governedByLaw && decide (g.startDay ≤ e.day ∧ e.day ≤ g.lastDay) &&
    (g.differentTermSpecified || decide (g.lastDay ≤ g.fiveYearLastDay))

/-- Art. 13(3). The calendar-derived deadline is inclusive. The report must
cover implementation and give a view on whether legislation is needed. -/
def art13ReportTimely (day sixMonthsBeforeExpiry : Nat)
    (coversImplementation givesLegislationOpinion : Bool) : Bool :=
  decide (day ≤ sixMonthsBeforeExpiry) && coversImplementation && givesLegislationOpinion

/-- Art. 16 permits a distinct, temporary adjustment or suspension specified
by the NPC or its Standing Committee. The provision is identified in the decision. -/
def art16WithinDecision (issuer : Body) (reformNeed inSpecifiedScope listedProvision : Bool)
    (start last day : Nat) : Bool :=
  (issuer == .npc || issuer == .standingCommittee) && reformNeed &&
    inSpecifiedScope && listedProvision && decide (start ≤ day ∧ day ≤ last)

/-- After practical testing shows the conditions for a law are mature,
Art. 14 calls for timely enactment by the NPC or its Standing Committee. -/
def art14EnactAfterTrial (tested conditionsMature : Bool) : Bool := tested && conditionsMature

inductive PilotFollowUp where | amendLaw | mayExtendOrRestore | bothClausesEngaged | noDispositionSpecified
  deriving Repr, DecidableEq

/-- Art. 16(2). Feasibility established by practice calls for timely amendment.
If amendment is not yet ripe the authority may extend the grant or restore the law. -/
def art16FollowUp (feasible amendmentMature : Bool) : PilotFollowUp :=
  match feasible, amendmentMature with
  | true, true => .amendLaw
  | false, false => .mayExtendOrRestore
  | true, false => .bothClausesEngaged
  | false, true => .noDispositionSpecified

theorem trial_outcomes (tested mature : Bool) :
    (art14EnactAfterTrial tested mature = true ↔ tested = true ∧ mature = true) ∧
    (art16FollowUp tested mature = .bothClausesEngaged ↔ tested = true ∧ mature = false) ∧
    art16FollowUp false false = .mayExtendOrRestore ∧ art16FollowUp true true = .amendLaw := by
  cases tested <;> cases mature <;> decide

theorem npc_partial_amendment (recess faithful : Bool) :
    art10Authority .standingCommittee (.partialNpcAmendment recess faithful) = true ↔
      recess = true ∧ faithful = true := by simp [art10Authority]

theorem no_redelegation (g : Grant) (e : Exercise) (h : e.actor ≠ g.recipient) :
    art12Authorized g e = false := by simp [art12Authorized, h]

theorem law_ends_authorization (g : Grant) (e : Exercise) (h : e.governedByLaw = true) :
    art12Authorized g e = false := by simp [art12Authorized, h]

theorem excluded_matters (judicial : Bool) (m : ReservedMatter) (f : FurtherExclusions) :
    mayDelegateSubject .crimePenalty judicial f = false ∧
    mayDelegateSubject .politicalOrPersonalLiberty judicial f = false ∧
    mayDelegateSubject m true f = false := by cases m <;> simp [mayDelegateSubject]

theorem clearance_required (m : ReservedMatter) (judicial : Bool) :
    mayDelegateSubject m judicial .applies = false ∧
    mayDelegateSubject m judicial .unexamined = false := by cases m <;> decide +revert

theorem five_year_default (g : Grant) (e : Exercise) (h : g.differentTermSpecified = false)
    (long : g.fiveYearLastDay < g.lastDay) : art12Authorized g e = false := by
  simp [art12Authorized, h, Nat.not_le.mpr long]

theorem report_boundary (d : Nat) :
    art13ReportTimely d d true true = true ∧ art13ReportTimely (d+1) d true true = false := by
  simp [art13ReportTimely]

theorem temporary_authority_ends (issuer : Body) (scope included reform : Bool)
    (start last day : Nat) (afterEnd : last < day) :
    art16WithinDecision issuer reform scope included start last day = false := by
  simp [art16WithinDecision, Nat.not_le.mpr afterEnd]

/-- Art. 61 concerns an explicit effective date. Art. 63 requires publication of
a revised text, or a presidential order announcing repeal except where another law
provides for repeal. The Chapter II procedural requirements apply to both. -/
inductive Change where | amendment | repealByOtherLaw | otherRepeal
  deriving DecidableEq, Repr

def art61DateStated (date : Option Nat) : Bool := date.isSome

def art63Publication (change : Change) (chapterTwoProcedure newText presidentialOrder : Bool) : Bool :=
  chapterTwoProcedure && match change with
    | .amendment => newText
    | .repealByOtherLaw => true
    | .otherRepeal => presidentialOrder

inductive UnitKind where | book | chapter | section | article | paragraph | item | subitem
  deriving DecidableEq, Repr

inductive Numeration where | chinese | unnumbered | parenthesizedChinese | arabic
  deriving DecidableEq, Repr

def art65Numeration : UnitKind → Numeration
  | .book | .chapter | .section | .article => .chinese
  | .paragraph => .unnumbered
  | .item => .parenthesizedChinese
  | .subitem => .arabic

theorem publication_and_structure (newText order : Bool) :
    art63Publication .amendment true newText order = newText ∧
    art63Publication .otherRepeal true newText order = order ∧
    art63Publication .repealByOtherLaw true newText order = true ∧
    art65Numeration .paragraph = .unnumbered ∧ art65Numeration .subitem = .arabic := by
  simp [art63Publication, art65Numeration]

/-- Same facts except for the expressly different term, subject, actor or date. -/
theorem tax_delegation_examples :
    let grant : Grant := ⟨.npc, .stateCouncil, [.basicTax], true, 100, 2290, 1925, true⟩
    let exercise : Exercise := ⟨.basicTax, 2290, .stateCouncil, true, true, true, false, .cleared, false⟩
    art12Authorized grant exercise = true ∧
    art12Authorized { grant with differentTermSpecified := false } exercise = false ∧
    art12Authorized grant { exercise with actor := .other } = false ∧
    art12Authorized grant { exercise with day := 2291 } = false ∧
    art12Authorized grant { exercise with withinStatedScope := false } = false ∧
    art12Authorized grant { exercise with furtherExclusions := .unexamined } = false ∧
    art12Authorized grant { exercise with furtherExclusions := .applies } = false := by decide

end CnLaw.Semantics.Legislation
