import CnLaw.Generated.CivilCommercial.CompanyLaw

/-!
《中华人民共和国公司法》（2023 年修订，2024-07-01 施行）第 61–63 条。
仅讨论有限公司临时股东会。提议是否触发召开义务与已需召开的会议由谁召集、主持分别判断。
-/
namespace CnLaw.Semantics.CompanyMeeting

open CnLaw.Generated.CompanyLaw in
theorem provisions_live :
    sec_61.live "1" && sec_62.live "1" && sec_62.live "2" &&
    sec_63.live "1" && sec_63.live "2" := by decide

/-- 事实均由外部核实。权重按第 65 条含章程安排折为同一整数单位。
提议与自行召集可由不同股东提出，两组可重叠。推举人数只计共同推举同一名董事者。 -/
structure Facts where
  firstMeeting : Bool
  multipleShareholders : Bool
  hasBoard : Bool
  hasSupervisoryBoard : Bool
  votes : Nat
  proposingVotes : Nat
  candidateVotes : Nat
  directors : Nat
  proposingDirectors : Nat
  supervisorsPropose : Bool
  boardCannotOrDoesNotConvene : Bool
  supervisorsDoNotConveneAndChair : Bool
  chairUnavailable : Bool
  viceUnavailable : Bool
  electors : Nat
  deriving Repr

/-- 第 60、61、68、69、75、83 条相关范围及计数校验。 -/
def valid (f : Facts) : Bool :=
  !f.firstMeeting && f.hasBoard && f.hasSupervisoryBoard &&
  f.multipleShareholders && decide (0 < f.votes ∧ f.proposingVotes ≤ f.votes ∧
    f.candidateVotes ≤ f.votes ∧ 3 ≤ f.directors ∧ f.proposingDirectors ≤ f.directors ∧
    f.electors ≤ f.directors)

inductive Route where
  | boardChair
  | boardVice
  | boardElectedDirector
  | boardElectionPending
  | supervisoryBoard
  | candidateMayConveneAndChair
  | candidateBelowThreshold
  deriving DecidableEq, Repr

private def route (f : Facts) : Route :=
  if f.boardCannotOrDoesNotConvene then
    if !f.supervisorsDoNotConveneAndChair then .supervisoryBoard
    else if f.votes ≤ 10 * f.candidateVotes then .candidateMayConveneAndChair
    else .candidateBelowThreshold
  else if !f.chairUnavailable then .boardChair
  else if !f.viceUnavailable then .boardVice
  else if f.directors < 2 * f.electors then .boardElectedDirector
  else .boardElectionPending

/-- 第一个分量仅表示第 62 条第 2 款提议触发，第二个分量以会议应召开为前提。
不能履职或不履职由外部认定，未设副董事长时按无可用副职处理。 -/
def assess (f : Facts) : Option (Bool × Route) :=
  if valid f then
    some (decide (f.votes ≤ 10 * f.proposingVotes ∨ f.directors ≤ 3 * f.proposingDirectors)
      || f.supervisorsPropose, route f)
  else none

variable (f : Facts)

theorem rejected_iff : assess f = none ↔
    f.firstMeeting = true ∨ f.hasBoard = false ∨ f.hasSupervisoryBoard = false ∨
    f.multipleShareholders = false ∨ f.votes = 0 ∨ f.votes < f.proposingVotes ∨
    f.votes < f.candidateVotes ∨ f.directors < 3 ∨ f.directors < f.proposingDirectors ∨
    f.directors < f.electors := by
  simp [assess, valid]
  grind

theorem triggered_iff : (assess f).map Prod.fst = some true ↔
    valid f ∧ (f.votes ≤ 10 * f.proposingVotes ∨ f.directors ≤ 3 * f.proposingDirectors ∨
      f.supervisorsPropose) := by
  by_cases h : valid f <;> simp [assess, h, or_assoc]

theorem untriggered_iff : (assess f).map Prod.fst = some false ↔
    valid f ∧ 10 * f.proposingVotes < f.votes ∧ 3 * f.proposingDirectors < f.directors ∧
      f.supervisorsPropose = false := by
  by_cases h : valid f <;> simp [assess, h, and_assoc]

private theorem route_iff (r : Route) :
    (assess f).map Prod.snd = some r ↔ valid f ∧ route f = r := by
  by_cases h : valid f <;> simp [assess, h]

theorem chair_iff : (assess f).map Prod.snd = some .boardChair ↔
    valid f ∧ f.boardCannotOrDoesNotConvene = false ∧ f.chairUnavailable = false := by
  rw [route_iff]
  unfold route
  grind

theorem vice_iff : (assess f).map Prod.snd = some .boardVice ↔
    valid f ∧ f.boardCannotOrDoesNotConvene = false ∧ f.chairUnavailable ∧
      f.viceUnavailable = false := by
  rw [route_iff]
  unfold route
  grind

theorem elected_iff : (assess f).map Prod.snd = some .boardElectedDirector ↔
    valid f ∧ f.boardCannotOrDoesNotConvene = false ∧ f.chairUnavailable ∧
      f.viceUnavailable ∧ f.directors < 2 * f.electors := by
  rw [route_iff]
  unfold route
  grind

theorem pending_iff : (assess f).map Prod.snd = some .boardElectionPending ↔
    valid f ∧ f.boardCannotOrDoesNotConvene = false ∧ f.chairUnavailable ∧
      f.viceUnavailable ∧ 2 * f.electors ≤ f.directors := by
  rw [route_iff]
  unfold route
  grind

theorem supervisors_iff : (assess f).map Prod.snd = some .supervisoryBoard ↔
    valid f ∧ f.boardCannotOrDoesNotConvene ∧ f.supervisorsDoNotConveneAndChair = false := by
  rw [route_iff]
  unfold route
  grind

theorem self_iff : (assess f).map Prod.snd = some .candidateMayConveneAndChair ↔
    valid f ∧ f.boardCannotOrDoesNotConvene ∧ f.supervisorsDoNotConveneAndChair ∧
      f.votes ≤ 10 * f.candidateVotes := by
  rw [route_iff]
  unfold route
  grind

theorem below_iff : (assess f).map Prod.snd = some .candidateBelowThreshold ↔
    valid f ∧ f.boardCannotOrDoesNotConvene ∧ f.supervisorsDoNotConveneAndChair ∧
      10 * f.candidateVotes < f.votes := by
  rw [route_iff]
  unfold route
  grind

/-- 任意两组合法提议，即使改变是否触发召开义务，也不能改变第 63 条顺位。 -/
theorem proposal_independent (votes directors : Nat) (supervisors : Bool)
    (h : valid f) (hv : votes ≤ f.votes) (hd : directors ≤ f.directors) :
    (assess { f with
      proposingVotes := votes
      proposingDirectors := directors
      supervisorsPropose := supervisors }).map Prod.snd = (assess f).map Prod.snd := by
  have he : valid { f with
      proposingVotes := votes
      proposingDirectors := directors
      supervisorsPropose := supervisors } := by
    simp [valid] at h ⊢
    grind
  simp [assess, h, he, route]

/-- 对任意正分母，单独依董事提议触发所需的最小人数为向上取整的三分之一。 -/
theorem directors_only (h : valid f) (hv : 10 * f.proposingVotes < f.votes)
    (hs : f.supervisorsPropose = false) :
    (assess f).map Prod.fst = some true ↔ (f.directors + 2) / 3 ≤ f.proposingDirectors := by
  rw [triggered_iff]
  simp [h, hs, Nat.not_le.mpr hv]
  omega

/-- 依次未履责后，对任意整数表决权单位计算自行召集主持的最小权重。 -/
theorem candidate_minimum (h : valid f) (hb : f.boardCannotOrDoesNotConvene)
    (hs : f.supervisorsDoNotConveneAndChair) :
    (assess f).map Prod.snd = some .candidateMayConveneAndChair ↔
      (f.votes + 9) / 10 ≤ f.candidateVotes := by
  rw [self_iff]
  simp [h, hb, hs]
  omega

private def six : Facts where
  firstMeeting := false
  multipleShareholders := true
  hasBoard := true
  hasSupervisoryBoard := true
  votes := 100
  proposingVotes := 0
  candidateVotes := 10
  directors := 6
  proposingDirectors := 2
  supervisorsPropose := false
  boardCannotOrDoesNotConvene := false
  supervisorsDoNotConveneAndChair := false
  chairUnavailable := true
  viceUnavailable := true
  electors := 3

theorem meeting_examples :
    assess six = some (true, .boardElectionPending) ∧
    assess { six with electors := 4 } = some (true, .boardElectedDirector) ∧
    assess { six with proposingDirectors := 1 } = some (false, .boardElectionPending) ∧
    assess { six with boardCannotOrDoesNotConvene := true } = some (true, .supervisoryBoard) ∧
    assess { six with
      boardCannotOrDoesNotConvene := true
      supervisorsDoNotConveneAndChair := true } = some (true, .candidateMayConveneAndChair) ∧
    assess { six with
      boardCannotOrDoesNotConvene := true
      supervisorsDoNotConveneAndChair := true, candidateVotes := 9 } =
        some (true, .candidateBelowThreshold) := by decide

end CnLaw.Semantics.CompanyMeeting
