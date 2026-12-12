import CnLaw.Kernel.Norm

/-!
《最高人民法院关于适用〈中华人民共和国刑事诉讼法〉的解释》
（法释〔2021〕1号，2021-03-01 施行）第393、394、400条。
https://www.court.gov.cn/zixun/xiangqing/286491.html
-/
namespace CnLaw.Semantics.CriminalAppealHearing

structure Defendant where
  deathSentence : Bool
  appealed : Bool

inductive Objector where
  | defendant | privateProsecutor | legalRepresentativeOfEither | other
  deriving DecidableEq

structure Objection where
  byWhom : Objector
  firstInstanceFactsOrEvidence : Bool
  mayAffectConvictionOrSentence : Bool

def material (o : Objection) : Bool :=
  o.byWhom != .other && o.firstInstanceFactsOrEvidence && o.mayAffectConvictionOrSentence

/-- 经二审法院审查后的判断。事实不清、证据不足作为一个法定事由输入。 -/
structure Review where
  factualGround : Bool
  procedureUnder238 : Bool
  needsRemand : Bool

structure Case where
  first : Defendant
  others : List Defendant := []
  nonDefendantAppeal : Bool := false
  procuratorateProtest : Bool := false
  objections : List Objection := []
  otherMandatoryHearing : Bool := false
  review : Option Review := none

def defendants (c : Case) := c.first :: c.others

def appeal (c : Case) : Bool :=
  c.nonDefendantAppeal || (defendants c).any (·.appealed)

/-- 第393条按案件判断，死刑与上诉可以分别落在两名被告人身上。 -/
def trigger (c : Case) : Bool :=
  (appeal c && (c.objections.any material || (defendants c).any (·.deathSentence))) ||
    c.procuratorateProtest || c.otherMandatoryHearing

def remand (c : Case) : Bool :=
  c.review.any fun r => (r.factualGround || r.procedureUnder238) && r.needsRemand

inductive Decision where
  | outsideScope | mustHear | mayOmitForRemand | unresolved
  deriving DecidableEq, Repr

def decideHearing (c : Case) : Decision :=
  if !(appeal c || c.procuratorateProtest) then .outsideScope
  else if remand c then .mayOmitForRemand
  else if trigger c then .mustHear
  else .unresolved

theorem material_iff (xs : List Objection) :
    xs.any material = true ↔ ∃ o ∈ xs, o.byWhom ≠ .other ∧
      o.firstInstanceFactsOrEvidence = true ∧ o.mayAffectConvictionOrSentence = true := by
  simp [List.any_eq_true, material, and_assoc]

theorem outside_iff (c : Case) :
    decideHearing c = .outsideScope ↔ appeal c = false ∧ c.procuratorateProtest = false := by
  simp [decideHearing]; split <;> simp_all <;> split <;> simp_all

theorem permission_iff (c : Case) :
    decideHearing c = .mayOmitForRemand ↔
      (appeal c = true ∨ c.procuratorateProtest = true) ∧
      ∃ r, c.review = some r ∧ (r.factualGround = true ∨ r.procedureUnder238 = true) ∧
        r.needsRemand = true := by
  cases h : c.review <;> simp [decideHearing, remand, h] <;> grind

theorem mandatory_iff (c : Case) :
    decideHearing c = .mustHear ↔ remand c = false ∧
      (c.procuratorateProtest = true ∨ (appeal c = true ∧
        (c.otherMandatoryHearing = true ∨ (∃ d ∈ defendants c, d.deathSentence = true) ∨
          ∃ o ∈ c.objections, material o = true))) := by
  simp [decideHearing, trigger, List.any_eq_true]
  grind

theorem unresolved_iff (c : Case) :
    decideHearing c = .unresolved ↔ appeal c = true ∧ c.procuratorateProtest = false ∧
      remand c = false ∧ c.otherMandatoryHearing = false ∧
      (∀ d ∈ defendants c, d.deathSentence = false) ∧
      (∀ o ∈ c.objections, material o = false) := by
  simp [decideHearing, trigger]
  grind

/-- 第393条第二款。两名被告人在名单中的位置任意，上诉状态保证二者不同。 -/
theorem coDefendantAppeal (c : Case) (a b : Defendant)
    (ha : a ∈ defendants c) (hb : b ∈ defendants c)
    (death : a.deathSentence = true) (silent : a.appealed = false)
    (filed : b.appealed = true) :
    a ≠ b ∧ decideHearing c = if remand c then .mayOmitForRemand else .mustHear := by
  have ap : appeal c = true := by
    simp only [appeal, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨b, hb, filed⟩
  have capital : (defendants c).any (·.deathSentence) = true :=
    List.any_eq_true.mpr ⟨a, ha, death⟩
  exact ⟨by grind, by simp [decideHearing, trigger, ap, capital]⟩

inductive Action where
  | questionDefendant | hearOtherParties | hearDefenders | hearLitigationAgents
  | everyMemberReadsFile | submitWrittenReview
  deriving DecidableEq, Repr

/-- 第400条。其他根据下依法不开庭须另行确认，不能从未命中第393条推定。 -/
def duties (lawfullyOmitted writtenNecessary : Bool) : List (NKind × Action) :=
  if lawfullyOmitted then
    let actions : List Action := [.questionDefendant, .hearOtherParties, .hearDefenders,
      .hearLitigationAgents, .everyMemberReadsFile]
    (if writtenNecessary then actions ++ [.submitWrittenReview] else actions).map
      (fun a => (.duty, a))
  else []

theorem duty_iff (omitted necessary : Bool) (a : Action) :
    (.duty, a) ∈ duties omitted necessary ↔
      omitted = true ∧ (a = .submitWrittenReview → necessary = true) := by
  cases omitted <;> cases necessary <;> cases a <;> decide

/-- 对拟不开庭的方案作核验。仅在三条未决时接受外部确认的合法依据。 -/
def omissionPlan (c : Case) (otherBasis necessary : Bool) : Option (List (NKind × Action)) :=
  match decideHearing c with
  | .mayOmitForRemand => some (duties true necessary)
  | .unresolved => if otherBasis then some (duties true necessary) else none
  | .mustHear | .outsideScope => none

theorem plan_iff (c : Case) (otherBasis necessary : Bool) (xs : List (NKind × Action)) :
    omissionPlan c otherBasis necessary = some xs ↔
      (decideHearing c = .mayOmitForRemand ∨
        (decideHearing c = .unresolved ∧ otherBasis = true)) ∧ xs = duties true necessary := by
  cases h : decideHearing c <;> cases otherBasis <;> simp [omissionPlan, h, eq_comm]

theorem allOmissions (c : Case) (otherBasis necessary : Bool) (xs : List (NKind × Action))
    (ok : omissionPlan c otherBasis necessary = some xs) (a : Action) :
    (.duty, a) ∈ xs ↔ (a = .submitWrittenReview → necessary = true) := by
  simp [((plan_iff ..).mp ok).2, duty_iff]

private def pairCase : Case :=
  { first := ⟨true, false⟩, others := [⟨false, true⟩] }

example : decideHearing pairCase = .mustHear := by decide
example : decideHearing { pairCase with review := some ⟨true, false, true⟩ } =
    .mayOmitForRemand := by decide
example : decideHearing { pairCase with review := some ⟨false, true, false⟩ } =
    .mustHear := by decide

end CnLaw.Semantics.CriminalAppealHearing
