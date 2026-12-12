import CnLaw.Kernel.Interpretation

/-!
# 交强险在先诉与共同起诉中的分流（#230）

全国司法解释第十九条处理同时起诉。粤高法发〔2024〕3号第四条另处理仅部分被侵权人起诉。
本模型聚焦同一事故中两名已知被侵权人，独立记录起诉、通知和放弃权利三项事实。
-/

namespace CnLaw.Semantics.TrafficVictimReservation

open CnLaw.Interpretation

inductive Filing where
  | bothTogether
  | onlyFirst
  | otherOrUnknown
  deriving DecidableEq

inductive WaiverRecord where
  | confirmedNoWaiver
  | confirmedEffectiveWaiver
  | unresolved
  deriving DecidableEq

structure Case where
  /-- Two known injured persons and the same accident and insurance limit have been verified. -/
  twoVictimsSameAccident : Bool
  filing : Filing
  /-- None means lawful completion of the required notice has not yet been verified. -/
  secondNoticeDutyFulfilled : Option Bool
  secondWaiver : WaiverRecord
  /-- The Guangdong court guidance and its applicability to this case have been verified. -/
  guangdongGuidanceApplies : Bool

private def article19Basis : AuthorityBasis :=
  ⟨.judicialInterpretation, "道路交通事故损害赔偿司法解释（2020年修正）第十九条",
    "法释〔2020〕17号", some 20210101, none, "同一事故多名被侵权人同时起诉"⟩

/-- Only selects loss-proportional allocation for concurrent filing in this pilot. -/
def selectsArticle19 (day : Nat) (c : Case) : Bool :=
  article19Basis.activeOn day && c.twoVictimsSameAccident && decide (c.filing = .bothTogether)

def inLocalScope (c : Case) : Prop :=
  c.guangdongGuidanceApplies = true ∧ c.twoVictimsSameAccident = true ∧ c.filing = .onlyFirst

instance (c : Case) : Decidable (inLocalScope c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Notice of the pending action to the other known victim is its own procedural step. -/
def outstandingNotice (c : Case) : Option Bool :=
  if inLocalScope c then c.secondNoticeDutyFulfilled.map (! ·) else none

/-- Selection of the reservation duty under Guangdong guidance, independent of notice status. -/
def reservesUnderGuangdong (c : Case) : Option Bool :=
  if inLocalScope c then
    match c.secondWaiver with
    | .confirmedNoWaiver => some true
    | .confirmedEffectiveWaiver => some false
    | .unresolved => none
  else none

theorem split_filing_does_not_select_article19 (day : Nat) (c : Case)
    (hf : c.filing = .onlyFirst) : selectsArticle19 day c = false := by
  simp [selectsArticle19, hf]

theorem completed_notice_leaves_reservation_to_waiver_record (c : Case)
    (hs : inLocalScope c) (hn : c.secondNoticeDutyFulfilled = some true) :
    outstandingNotice c = some false ∧
    (reservesUnderGuangdong c = some true ↔ c.secondWaiver = .confirmedNoWaiver) := by
  constructor
  · simp [outstandingNotice, hs, hn]
  · cases h : c.secondWaiver <;> simp [reservesUnderGuangdong, hs, h]

theorem outstanding_notice_independent_of_reservation (c : Case)
    (hs : inLocalScope c) (hn : c.secondNoticeDutyFulfilled = some false)
    (hw : c.secondWaiver = .confirmedNoWaiver) :
    outstandingNotice c = some true ∧ reservesUnderGuangdong c = some true := by
  simp [outstandingNotice, reservesUnderGuangdong, hs, hn, hw]

theorem unresolved_waiver_stays_unresolved (c : Case) (hw : c.secondWaiver = .unresolved) :
    reservesUnderGuangdong c = none := by
  simp [reservesUnderGuangdong, hw]

theorem outside_guangdong_scope_stays_open (c : Case) (ha : c.guangdongGuidanceApplies = false) :
    outstandingNotice c = none ∧ reservesUnderGuangdong c = none := by
  simp [outstandingNotice, reservesUnderGuangdong, inLocalScope, ha]

theorem express_waiver_takes_this_victim_out_of_reservation (c : Case)
    (hs : inLocalScope c) (hw : c.secondWaiver = .confirmedEffectiveWaiver) :
    reservesUnderGuangdong c = some false := by
  simp [reservesUnderGuangdong, hs, hw]

theorem concurrent_claims_follow_article19 (day : Nat) (c : Case)
    (hd : 20210101 ≤ day) (ha : c.twoVictimsSameAccident = true) (hf : c.filing = .bothTogether) :
    selectsArticle19 day c = true ∧ reservesUnderGuangdong c = none := by
  simp [selectsArticle19, article19Basis, AuthorityBasis.activeOn, reservesUnderGuangdong,
    inLocalScope, hd, ha, hf]

end CnLaw.Semantics.TrafficVictimReservation
