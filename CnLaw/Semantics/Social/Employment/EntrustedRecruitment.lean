import Init

/-!
# 委托招聘材料与机构审查

《人力资源市场暂行条例》（国务院令第700号，2018年6月29日公布，2018年10月1日起施行）
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d0f9fd2e7dcb4286a55c87b188f38bbc.html

第二十六条　人力资源服务机构接受用人单位委托招聘人员，应当要求用人单位提供招聘简章、营业执照或者有关部门批准设立的文件、经办人的身份证件、用人单位的委托证明，并对所提供材料的真实性、合法性进行审查。

依第2条先由外部核定境内市场范围及特别规定。只核对种类和审查行为，不判断材料效力或处罚。
-/

namespace CnLaw.Semantics.EntrustedRecruitment

inductive Kind where
  | notice | businessLicense | establishmentApproval | handlerID | employerMandate
  deriving DecidableEq, Repr

/-- 同一类可以提交多份。两个标志记录审查行为，不表示审查结论。 -/
structure Document where
  kind : Kind
  authenticityReviewed : Bool
  legalityReviewed : Bool
  deriving Repr

open Kind

def complete (ks : List Kind) : Bool :=
  decide (notice ∈ ks ∧ (businessLicense ∈ ks ∨ establishmentApproval ∈ ks) ∧
    handlerID ∈ ks ∧ employerMandate ∈ ks)

theorem complete_iff (ks : List Kind) :
    complete ks = true ↔ notice ∈ ks ∧ handlerID ∈ ks ∧ employerMandate ∈ ks ∧
      (businessLicense ∈ ks ∨ establishmentApproval ∈ ks) := by
  simp only [complete, decide_eq_true_eq]
  exact ⟨fun ⟨n, e, i, m⟩ => ⟨n, i, m, e⟩, fun ⟨n, i, m, e⟩ => ⟨n, e, i, m⟩⟩

theorem establishment_alternatives (ks : List Kind) (n : notice ∈ ks)
    (i : handlerID ∈ ks) (m : employerMandate ∈ ks) :
    complete ks = true ↔ businessLicense ∈ ks ∨ establishmentApproval ∈ ks := by
  simp [complete_iff, n, i, m]

theorem no_establishment_evidence (ks : List Kind)
    (l : businessLicense ∉ ks) (a : establishmentApproval ∉ ks) :
    complete ks = false := by
  simp [complete, l, a]

theorem missing_mandatory (ks : List Kind)
    (h : notice ∉ ks ∨ handlerID ∉ ks ∨ employerMandate ∉ ks) :
    complete ks = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨n, i, m, _⟩ := (complete_iff ks).mp ok
  exact h.elim (· n) (fun d => d.elim (· i) (· m))

/-- 无材料可审时不报告已审查。即使种类不齐也逐份核对已提供材料。 -/
def review (docs : List Document) : Option Bool :=
  if docs.isEmpty then none
  else some (docs.all fun d => d.authenticityReviewed && d.legalityReviewed)

theorem review_none_iff (docs : List Document) : review docs = none ↔ docs = [] := by
  cases docs <;> simp [review]

theorem review_done_iff (docs : List Document) :
    review docs = some true ↔ docs ≠ [] ∧
      ∀ d ∈ docs, d.authenticityReviewed = true ∧ d.legalityReviewed = true := by
  cases docs <;> simp [review, List.all_eq_true]

theorem review_pending_iff (docs : List Document) :
    review docs = some false ↔
      ∃ d ∈ docs, d.authenticityReviewed = false ∨ d.legalityReviewed = false := by
  cases docs with
  | nil => simp [review]
  | cons d ds =>
    simp only [review, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rw [← Bool.not_eq_true, List.all_eq_true]
    simp only [Bool.and_eq_true, Classical.not_forall]
    grind

structure CaseFacts where
  domesticMarket : Bool
  specialRuleControls : Bool
  /-- 人力资源服务机构已接受用人单位委托招聘人员。 -/
  accepted : Bool
  /-- 机构已要求用人单位按本条提供全套材料，由外部认定。 -/
  requested : Bool
  supplied : List Document

structure Check where
  requested : Bool
  kindsComplete : Bool
  reviewDone : Option Bool
  deriving Repr

def check (c : CaseFacts) : Option Check :=
  if c.domesticMarket && !c.specialRuleControls && c.accepted then
    some ⟨c.requested, complete (c.supplied.map Document.kind), review c.supplied⟩
  else none

theorem outside_iff (c : CaseFacts) :
    check c = none ↔ c.domesticMarket = false ∨ c.specialRuleControls = true ∨
      c.accepted = false := by
  unfold check
  grind

theorem check_iff (c : CaseFacts) (r : Check) :
    check c = some r ↔ c.domesticMarket = true ∧ c.specialRuleControls = false ∧
      c.accepted = true ∧ r.requested = c.requested ∧
      r.kindsComplete = complete (c.supplied.map Document.kind) ∧
      r.reviewDone = review c.supplied := by
  cases r
  unfold check
  grind

/-- 对任意齐全的材料种类清单，均可构造未作合法性审查的提交记录。 -/
theorem complete_without_review (ks : List Kind) (h : complete ks = true) :
    ∃ docs : List Document, docs.map Document.kind = ks ∧ review docs = some false := by
  refine ⟨ks.map (fun k => ⟨k, true, false⟩), ?_, ?_⟩
  · simp [Function.comp_def]
  · apply (review_pending_iff _).mpr
    exact ⟨⟨notice, true, false⟩, List.mem_map.mpr ⟨notice, ((complete_iff ks).mp h).1, rfl⟩,
      Or.inr rfl⟩

example : complete [notice, establishmentApproval, handlerID, employerMandate] = true := by decide
example : complete [notice, businessLicense, establishmentApproval, handlerID] = false := by decide
example : complete [notice, businessLicense, establishmentApproval, handlerID, employerMandate] =
    true := by decide

-- 两份同类材料中只有一份审查完整，不能用前一份的记录覆盖后一份。
example : review [⟨notice, true, true⟩, ⟨notice, false, true⟩] = some false := by decide

end CnLaw.Semantics.EntrustedRecruitment
