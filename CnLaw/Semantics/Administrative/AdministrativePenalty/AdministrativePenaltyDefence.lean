import CnLaw.Generated.Administrative.AdministrativePenaltyLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
《中华人民共和国行政处罚法》（2021 年修订，2021-07-15 施行）第 44、45、62 条。
仅核验决定前的已查明事实。第 62 条按明列事由单独输出，不推导决定整体效力。
-/

namespace CnLaw.Semantics.AdministrativePenaltyDefence

open Generated.AdministrativePenaltyLaw

def sources : List (Option TextPosition) :=
  [(sec_44, [1]), (sec_45, [1]), (sec_45, [2]), (sec_62, [1])].map
    fun (s, path) => TextPosition.ofPath? Generated.corpusDigest? s path

theorem sources_exist : sources.all Option.isSome = true := by decide

/-- 同一单项罚款，金额均以分计。none 表示未告知具体数额。 -/
structure Notice where
  proposed : Nat
  disclosed : Option Nat
  facts : Bool
  reasons : Bool
  basis : Bool
  applicableRights : Bool

def Notice.substance (n : Notice) : Bool :=
  n.disclosed == some n.proposed && n.facts && n.reasons && n.basis

def noticeComplete (n : Notice) : Bool := n.substance && n.applicableRights

/-- 针对本次所涉陈述或申辩。放弃的明示性和范围由外部核定。 -/
inductive Response where
  | silent
  | expresslyWaived
  | refused
  | partiallyHeard
  | fullyHeard
  deriving DecidableEq

def barred (n : Notice) (r : Response) : Bool :=
  r != .expresslyWaived && (!n.substance || r == .refused)

theorem notice_complete_iff (n : Notice) :
    noticeComplete n = true ↔ n.disclosed = some n.proposed ∧ n.facts = true ∧
      n.reasons = true ∧ n.basis = true ∧ n.applicableRights = true := by
  simp [noticeComplete, Notice.substance, and_assoc]

theorem bar_iff (n : Notice) (r : Response) (h : r ≠ .expresslyWaived) :
    barred n r = true ↔ n.disclosed ≠ some n.proposed ∨ n.facts = false ∨
      n.reasons = false ∨ n.basis = false ∨ r = .refused := by
  simp [barred, h, Notice.substance, or_assoc]

theorem missing_amount_blocks (n : Notice) (r : Response) (h : r ≠ .expresslyWaived) :
    barred { n with disclosed := none } r = true :=
  (bar_iff _ _ h).mpr (.inl (by simp))

theorem refusal_blocks (n : Notice) : barred n .refused = true := by
  simp [barred]

theorem silence_and_waiver (n : Notice) :
    barred n .silent = !n.substance ∧ barred n .expresslyWaived = false := by
  cases h : n.substance <;> unfold barred <;> rw [h] <;> decide

inductive Kind where
  | fact | reason | evidence

/-- 每个已提出的事实、理由或证据单列一项。成立与否由外部认定。 -/
structure Submission where
  kind : Kind
  reviewed : Bool
  established : Bool
  adopted : Bool

def reviewedAll (xs : List Submission) := xs.all (·.reviewed)

def adoptedAllEstablished (xs : List Submission) :=
  xs.all fun x => !x.established || x.adopted

/-- 仅检查已提出意见的处理。沉默或放弃时没有待听意见的情形不调用此检查。 -/
def handled (r : Response) (xs : List Submission) : Bool :=
  r == .fullyHeard && reviewedAll xs && adoptedAllEstablished xs

theorem handled_iff (r : Response) (xs : List Submission) :
    handled r xs = true ↔ r = .fullyHeard ∧
      (∀ x ∈ xs, x.reviewed = true) ∧
      (∀ x ∈ xs, x.established = true → x.adopted = true) := by
  have aux (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> cases b <;> decide
  simp only [handled, reviewedAll, adoptedAllEstablished, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, aux, and_assoc]

/-- 第 62 条明列事由未触发，仍可能同时欠缺权利告知与充分听取。 -/
theorem separate_duties (n : Notice) (xs : List Submission) (h : n.substance = true) :
    let m := { n with applicableRights := false }
    barred m .partiallyHeard = false ∧ noticeComplete m = false ∧
      handled .partiallyHeard xs = false := by
  have hm : ({ n with applicableRights := false } : Notice).substance = true := h
  simp [barred, hm, noticeComplete, handled]

theorem omitted_item_fails (r : Response) (xs : List Submission) (x : Submission)
    (hx : x ∈ xs) (bad : x.reviewed = false ∨ (x.established = true ∧ x.adopted = false)) :
    handled r xs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, review, adopt⟩ := (handled_iff r xs).mp ok
  rcases bad with h | ⟨he, ha⟩
  · exact Bool.noConfusion (h.symm.trans (review x hx))
  · exact Bool.noConfusion (ha.symm.trans (adopt x hx he))

/-- 第 45 条第 2 款。因陈述或申辩而加重的因果归属须独立查明。 -/
def prohibitedIncrease (n : Notice) (finalFine : Nat) (dueToSpeech : Bool) : Bool :=
  dueToSpeech && decide (n.proposed < finalFine)

theorem increase_boundary (n : Notice) (amount : Nat) (cause : Bool) :
    prohibitedIncrease n amount cause = true ↔ cause = true ∧ n.proposed + 1 ≤ amount := by
  simp [prohibitedIncrease, Nat.lt_iff_add_one_le]

theorem full_review_no_exception (n : Notice) (xs : List Submission) (amount : Nat)
    (hn : noticeComplete n = true) (hr : reviewedAll xs = true)
    (ha : adoptedAllEstablished xs = true) (higher : n.proposed < amount) :
    barred n .fullyHeard = false ∧ handled .fullyHeard xs = true ∧
      prohibitedIncrease n amount true = true ∧ prohibitedIncrease n amount false = false := by
  have hs := (Bool.and_eq_true _ _).mp hn
  simp [barred, hs.1, handled, hr, ha, prohibitedIncrease, higher]

theorem fine_example :
    let n : Notice := ⟨50000, some 50000, true, true, true, true⟩
    let xs : List Submission := [⟨.evidence, true, true, true⟩, ⟨.reason, true, false, false⟩]
    noticeComplete n = true ∧ barred n .refused = true ∧
    barred n .fullyHeard = false ∧ handled .fullyHeard xs = true ∧
    prohibitedIncrease n 60000 true = true ∧ prohibitedIncrease n 50000 true = false := by
  decide

end CnLaw.Semantics.AdministrativePenaltyDefence
