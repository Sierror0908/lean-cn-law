/-!
《中华人民共和国行政诉讼法》第五十六条（2017 年修正）。
限诉讼期间。损失、损害及无损害均输入法院的判断，不从申请本身推出。
-/
namespace CnLaw.Semantics.AdministrativeLitigationStay

structure Application where
  plaintiff : Bool := false
  interestedPerson : Bool := false
  irreparableLoss : Bool := false
  staySafeForState : Bool := false
  staySafeForPublic : Bool := false

def Application.qualifies (a : Application) : Bool :=
  (a.plaintiff || a.interestedPerson) && a.irreparableLoss &&
    a.staySafeForState && a.staySafeForPublic

/-- 第（一）（三）（四）项。重大损害指执行行政行为的后果。 -/
structure Independent where
  defendantSeesNeed : Bool := false
  seriousStateHarm : Bool := false
  seriousPublicHarm : Bool := false
  lawRequires : Bool := false
  regulationRequires : Bool := false

def Independent.requiresStay (i : Independent) : Bool :=
  i.defendantSeesNeed || (i.seriousStateHarm || i.seriousPublicHarm) ||
    (i.lawRequires || i.regulationRequires)

/-- false 仅表示本条不要求停执，不推定已作出裁定。 -/
def mustStay (i : Independent) (a : Application) : Bool :=
  i.requiresStay || a.qualifies

theorem mustStay_iff (i : Independent) (a : Application) :
    mustStay i a = true ↔
      i.defendantSeesNeed = true ∨
      ((a.plaintiff = true ∨ a.interestedPerson = true) ∧ a.irreparableLoss = true ∧
        a.staySafeForState = true ∧ a.staySafeForPublic = true) ∨
      (i.seriousStateHarm = true ∨ i.seriousPublicHarm = true) ∨
      (i.lawRequires = true ∨ i.regulationRequires = true) := by
  simp [mustStay, Independent.requiresStay, Application.qualifies, and_assoc,
    or_left_comm, or_comm]

/-- 任一独立事由均足以排除申请人身份和第（二）项其余条件的影响。 -/
theorem independent_suffices (i : Independent) (a : Application)
    (h : i.defendantSeesNeed = true ∨ i.seriousStateHarm = true ∨
      i.seriousPublicHarm = true ∨ i.lawRequires = true ∨ i.regulationRequires = true) :
    mustStay i a = true := by
  have hi : i.requiresStay = true := by
    simpa [Independent.requiresStay, or_assoc] using h
  simp [mustStay, hi]

/-- 恰在没有其他事由且三项法院判断齐备时，从无人申请改为有人申请才改变结论。 -/
theorem application_changes_result_iff (i : Independent) (a : Application) :
    mustStay i { a with plaintiff := false, interestedPerson := false } ≠ mustStay i a ↔
      i.requiresStay = false ∧ (a.plaintiff = true ∨ a.interestedPerson = true) ∧
      a.irreparableLoss = true ∧ a.staySafeForState = true ∧ a.staySafeForPublic = true := by
  cases h : i.requiresStay <;> simp [mustStay, h, Application.qualifies, and_assoc]

theorem noStay_iff (i : Independent) (a : Application) :
    mustStay i a = false ↔ i.requiresStay = false ∧
      ((a.plaintiff = false ∧ a.interestedPerson = false) ∨ a.irreparableLoss = false ∨
        a.staySafeForState = false ∨ a.staySafeForPublic = false) := by
  simp [mustStay, Application.qualifies]
  grind

example : mustStay {}
    { plaintiff := true, irreparableLoss := true,
      staySafeForState := true, staySafeForPublic := false } = false := by decide

example : mustStay { seriousPublicHarm := true } {} = true := by decide

inductive Ruling where
  | stay
  | noStay

/-- 同一当事人对同一裁定的既往申请次数。无裁定时不能据第二款申请复议。 -/
def maySeekReview (r : Option Ruling) (partyObjects : Bool) (prior : Nat) : Bool :=
  r.isSome && partyObjects && prior == 0

theorem review_iff (r : Option Ruling) (objects : Bool) (n : Nat) :
    maySeekReview r objects n = true ↔
      (r = some .stay ∨ r = some .noStay) ∧ objects = true ∧ n = 0 := by
  cases r with
  | none => simp [maySeekReview]
  | some ruling => cases ruling <;> simp [maySeekReview]

theorem no_repeat_review (r : Option Ruling) (objects : Bool) (n : Nat) :
    maySeekReview r objects (n + 1) = false := by
  simp [maySeekReview]

end CnLaw.Semantics.AdministrativeLitigationStay
