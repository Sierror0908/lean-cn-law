import CnLaw.Kernel.Organization

/-!
《行政诉讼法》（2017 年修正）第八十六、八十七条。
仅输入依法受理的行政上诉，按第八十六条原文判断能否省略开庭。
繁简分流意见第十六条另见 docs/admin-appeal-hearing.md。
-/

namespace CnLaw.Semantics.AdminAppealHearing

open CnLaw.Organization

/-- 选择审理方式时的案情。新增事项指当事人提出的内容。 -/
structure Appeal where
  fileReviewed : FactStatus
  investigated : FactStatus
  partiesQuestioned : FactStatus
  newFacts : FactStatus
  newEvidence : FactStatus
  newGrounds : FactStatus
  panelDeemsHearingUnnecessary : FactStatus

/-- 成立表示可以不开庭，否定表示此时须开庭，待核表示尚不能确定例外。 -/
def mayOmit (a : Appeal) : FactStatus :=
  FactStatus.all [a.fileReviewed, a.investigated, a.partiesQuestioned,
    a.newFacts.not, a.newEvidence.not, a.newGrounds.not, a.panelDeemsHearingUnnecessary]

private theorem not_established (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

private theorem not_negated (x : FactStatus) :
    x.not = .negated ↔ x = .established := by cases x <;> decide

private theorem and_negated (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

theorem mayOmit_iff (a : Appeal) :
    mayOmit a = .established ↔
      a.fileReviewed = .established ∧ a.investigated = .established ∧
      a.partiesQuestioned = .established ∧ a.newFacts = .negated ∧
      a.newEvidence = .negated ∧ a.newGrounds = .negated ∧
      a.panelDeemsHearingUnnecessary = .established := by
  simp [mayOmit, FactStatus.all, FactStatus.and_eq_established_iff, not_established]

theorem hearingRequired_iff (a : Appeal) :
    mayOmit a = .negated ↔
      a.fileReviewed = .negated ∨ a.investigated = .negated ∨
      a.partiesQuestioned = .negated ∨ a.newFacts = .established ∨
      a.newEvidence = .established ∨ a.newGrounds = .established ∨
      a.panelDeemsHearingUnnecessary = .negated := by
  simp [mayOmit, FactStatus.all, and_negated, not_negated]

theorem newMatter_requires_hearing (a : Appeal)
    (h : a.newFacts = .established ∨ a.newEvidence = .established ∨
      a.newGrounds = .established) : mayOmit a = .negated := by
  rw [hearingRequired_iff]
  rcases h with h | h | h <;> simp [h]

/-- 以实际审理记录核验两条规定。原审裁判按案件对应判决或裁定。 -/
structure Record where
  hearingHeld : Bool
  panelFormed : Bool
  originalDecisionFullyReviewed : Bool
  challengedActFullyReviewed : Bool
  deriving Repr

def check (a : Appeal) (r : Record) : FactStatus :=
  if r.panelFormed && r.originalDecisionFullyReviewed && r.challengedActFullyReviewed then
    if r.hearingHeld then .established else mayOmit a
  else .negated

theorem check_iff (a : Appeal) (r : Record) :
    check a r = .established ↔
      r.panelFormed ∧ r.originalDecisionFullyReviewed ∧ r.challengedActFullyReviewed ∧
      (r.hearingHeld ∨ mayOmit a = .established) := by
  unfold check
  split
  · cases h : r.hearingHeld <;> simp_all
  · simp_all [and_assoc]

theorem missingDuty_rejected (a : Appeal) (r : Record)
    (h : r.panelFormed = false ∨ r.originalDecisionFullyReviewed = false ∨
      r.challengedActFullyReviewed = false) : check a r = .negated := by
  rcases h with h | h | h <;> simp [check, h]

theorem bothModes_iff (a : Appeal) :
    (∀ held, check a ⟨held, true, true, true⟩ = .established) ↔
      mayOmit a = .established := by
  simp [check]

theorem unresolved_iff (a : Appeal) (r : Record) :
    check a r = .undetermined ↔
      r.panelFormed ∧ r.originalDecisionFullyReviewed ∧ r.challengedActFullyReviewed ∧
      r.hearingHeld = false ∧ mayOmit a = .undetermined := by
  unfold check
  split
  · cases h : r.hearingHeld <;> simp_all
  · simp_all [and_assoc]

/-- 其余条件齐备时，仅改变新理由这一项，三种状态均可达。 -/
theorem groundsOnly (g : FactStatus) :
    mayOmit ⟨.established, .established, .established, .negated, .negated,
      g, .established⟩ = g.not := by
  cases g <;> rfl

end CnLaw.Semantics.AdminAppealHearing
