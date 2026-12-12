import CnLaw.Kernel.Interpretation

/-!
# 国家赔偿精神损害抚慰金的通常比例与裁量（#253）

区分适用版本、金钱救济前提、超通常比例的依据和裁判已经酌定的金额。
比较以整数分表示，不从羁押天数计算应判的抚慰金。
-/

namespace CnLaw.Semantics.StateCompensationDiscretion

open CnLaw.Interpretation

inductive Regime where
  | guidance2014
  | interpretation2021
  deriving DecidableEq, BEq, Repr

inductive PostureAtChange where
  | committeeAcceptedAndPending
  | laterCaseConfirmedInScope
  | concludedAtEffectiveDate
  | unconfirmed
  deriving DecidableEq

private def modernBasis : AuthorityBasis :=
  ⟨.judicialInterpretation, "国家赔偿精神损害责任解释第7至9条",
    "法释〔2021〕3号", some 20210401, none, "2021 年解释及赔偿委员会在审案件的过渡"⟩

/-- Historical decisions enter only after verifying the earlier guidance applied. -/
def regime (decisionDay : Nat) (posture : PostureAtChange)
    (uses2014Guidance : Bool) : Option Regime :=
  if modernBasis.activeOn decisionDay then
    match posture with
    | .committeeAcceptedAndPending | .laterCaseConfirmedInScope => some .interpretation2021
    | .concludedAtEffectiveDate | .unconfirmed => none
  else if uses2014Guidance then some .guidance2014 else none

structure AwardCase where
  libertyCompensationFen : Nat
  lifeAndHealthCompensationFen : Nat
  assessedAwardFen : Nat
  monetaryReliefEstablished : Option Bool
  particularlySeriousFound : Option Bool
  noEnumeratedArt7Situation : Option Bool
  ordinaryBandInsufficientProved : Option Bool

inductive Review where
  | withinOrdinaryBand
  | aboveHistoricalBenchmark
  | aboveBandWithEstablishedGround
  | aboveBandEvidenceOpen
  | aboveBandNoRecordedGround
  | monetaryReliefNotEstablished
  deriving DecidableEq, BEq, Repr

/-- Article 8's second branch requires both absence of an enumerated Art. 7(2) case
and actual proof that the ordinary benchmark is inadequate. -/
def insufficiencyGround (c : AwardCase) : Option Bool :=
  match c.noEnumeratedArt7Situation, c.ordinaryBandInsufficientProved with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Above the 50% benchmark, either of the independently verified grounds can support discretion. -/
def aboveBandGround (c : AwardCase) : Option Bool :=
  match c.particularlySeriousFound, insufficiencyGround c with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def reviewAward (version : Regime) (c : AwardCase) : Option Review := do
  let eligible ← c.monetaryReliefEstablished
  if !eligible then some .monetaryReliefNotEstablished
  else
    let base := c.libertyCompensationFen + c.lifeAndHealthCompensationFen
    match version with
    | .guidance2014 =>
      some (if c.assessedAwardFen * 100 ≤ 35 * base
        then .withinOrdinaryBand else .aboveHistoricalBenchmark)
    | .interpretation2021 =>
      if c.assessedAwardFen * 2 ≤ base then some .withinOrdinaryBand
      else some (match aboveBandGround c with
        | some true => .aboveBandWithEstablishedGround
        | some false => .aboveBandNoRecordedGround
        | none => .aboveBandEvidenceOpen)

theorem accepted_pending_uses_new_rule (day : Nat) (hd : 20210401 ≤ day) (old : Bool) :
    regime day .committeeAcceptedAndPending old = some .interpretation2021 := by
  simp [regime, modernBasis, AuthorityBasis.activeOn, hd]

theorem unconfirmed_posture_leaves_modern_version_open (day : Nat) (hd : 20210401 ≤ day)
    (old : Bool) :
    regime day .unconfirmed old = none := by
  simp [regime, modernBasis, AuthorityBasis.activeOn, hd]

theorem concluded_case_is_not_a_pending_transition (day : Nat) (hd : 20210401 ≤ day)
    (old : Bool) :
    regime day .concludedAtEffectiveDate old = none := by
  simp [regime, modernBasis, AuthorityBasis.activeOn, hd]

theorem exactly_half_within_ordinary_band (c : AwardCase)
    (h : c.assessedAwardFen * 2 = c.libertyCompensationFen + c.lifeAndHealthCompensationFen)
    (he : c.monetaryReliefEstablished = some true) :
    reviewAward .interpretation2021 c = some .withinOrdinaryBand := by
  simp [reviewAward, he, h]

theorem either_exception_suffices (c : AwardCase)
    (h : c.particularlySeriousFound = some true ∨ insufficiencyGround c = some true) :
    aboveBandGround c = some true := by
  rcases h with h | h
  · simp [aboveBandGround, h]
  · cases hs : c.particularlySeriousFound with
    | none => simp [aboveBandGround, h, hs]
    | some b => cases b <;> simp [aboveBandGround, h, hs]

theorem insufficiency_ground_requires_both_findings (c : AwardCase) :
    insufficiencyGround c = some true ↔
      c.noEnumeratedArt7Situation = some true ∧ c.ordinaryBandInsufficientProved = some true := by
  cases hn : c.noEnumeratedArt7Situation with
  | none =>
    cases hp : c.ordinaryBandInsufficientProved with
    | none => simp [insufficiencyGround, hn, hp]
    | some b => cases b <;> simp [insufficiencyGround, hn, hp]
  | some b =>
    cases b <;> cases hp : c.ordinaryBandInsufficientProved <;> simp [insufficiencyGround, hn, hp]
    all_goals rename_i d; cases d <;> simp [insufficiencyGround, hn, hp]

theorem above_half_with_missing_evidence_stays_open (c : AwardCase)
    (h : c.libertyCompensationFen + c.lifeAndHealthCompensationFen < c.assessedAwardFen * 2)
    (he : c.monetaryReliefEstablished = some true)
    (hs : c.particularlySeriousFound = none) (hp : insufficiencyGround c = none) :
    reviewAward .interpretation2021 c = some .aboveBandEvidenceOpen := by
  simp [reviewAward, aboveBandGround, Nat.not_le.mpr h, he, hs, hp]

theorem monetary_relief_unknown (version : Regime) (c : AwardCase)
    (h : c.monetaryReliefEstablished = none) : reviewAward version c = none := by
  simp [reviewAward, h]

end CnLaw.Semantics.StateCompensationDiscretion
