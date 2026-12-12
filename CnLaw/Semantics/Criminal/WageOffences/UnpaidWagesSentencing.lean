import CnLaw.Kernel.Interpretation

/-!
# 拒不支付劳动报酬罪的补发与总则从宽（#237）

分别记录两条路径：已经足额支付并依法承担赔偿责任的时点，以及法院认定的自首、
犯罪较轻、情节轻微与处罚必要性。输出用于核对可适用的条款，具体量刑属于裁判。
-/

namespace CnLaw.Semantics.UnpaidWagesSentencing

open CnLaw.Interpretation

inductive CureStage where
  | beforeCriminalFiling
  | afterFilingBeforeProsecution
  | afterProsecutionBeforeFirstJudgment
  | notCompletedBeforeFirstJudgment
  deriving DecidableEq, Repr

inductive SpecialRoute where
  | mayTreatAsNotCrime
  | mayMitigateOrExempt
  | mayPunishMoreLeniently
  | mayOfferDiscretionaryLeniency
  | unavailable
  deriving DecidableEq, BEq, Repr

structure SpecialFacts where
  interpretationApplies : Bool
  /-- Full payment and applicable compensation are both accounted for at this procedural stage. -/
  cureStage : Option CureStage
  seriousConsequences : Option Bool
  /-- Both wages and applicable compensation were completed before the judgment relevant under Article 6(3). -/
  completedBeforeRelevantJudgment : Option Bool

private def basis : AuthorityBasis :=
  ⟨.judicialInterpretation, "拒不支付劳动报酬刑事案件解释第6条",
    "法释〔2013〕3号", some 20130123, none, "补发报酬、承担赔偿与从宽裁量"⟩

def specialRoute (day : Nat) (c : SpecialFacts) : Option SpecialRoute := do
  if !(basis.activeOn day && c.interpretationApplies) then none
  else
    let serious ← c.seriousConsequences
    if serious then
      let inTime ← c.completedBeforeRelevantJudgment
      some (if inTime then .mayOfferDiscretionaryLeniency else .unavailable)
    else
      let stage ← c.cureStage
      some (match stage with
        | .beforeCriminalFiling => .mayTreatAsNotCrime
        | .afterFilingBeforeProsecution => .mayMitigateOrExempt
        | .afterProsecutionBeforeFirstJudgment => .mayPunishMoreLeniently
        | .notCompletedBeforeFirstJudgment => .unavailable)

structure GeneralFacts where
  voluntarySurrenderFound : Option Bool
  lighterCrimeFound : Option Bool
  minorCircumstancesAndNoNeedToPunishFound : Option Bool

/-- The conditional permission under Article 67(1), with each fact established separately. -/
def mayExemptUnderArt67 (c : GeneralFacts) : Option Bool :=
  match c.voluntarySurrenderFound, c.lighterCrimeFound with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Article 37 evaluates the court's combined finding on circumstances and the need to punish. -/
def mayExemptUnderArt37 (c : GeneralFacts) : Option Bool :=
  c.minorCircumstancesAndNoNeedToPunishFound

theorem post_prosecution_special_route (day : Nat) (c : SpecialFacts)
    (hd : 20130123 ≤ day) (ha : c.interpretationApplies = true)
    (hs : c.seriousConsequences = some false)
    (hc : c.cureStage = some .afterProsecutionBeforeFirstJudgment) :
    specialRoute day c = some .mayPunishMoreLeniently := by
  simp [specialRoute, basis, AuthorityBasis.activeOn, hd, ha, hs, hc]

theorem serious_consequences_apply_separate_discretion (day : Nat) (c : SpecialFacts)
    (hd : 20130123 ≤ day) (ha : c.interpretationApplies = true)
    (hs : c.seriousConsequences = some true)
    (hc : c.completedBeforeRelevantJudgment = some true) :
    specialRoute day c = some .mayOfferDiscretionaryLeniency := by
  simp [specialRoute, basis, AuthorityBasis.activeOn, hd, ha, hs, hc]

theorem unconfirmed_cure_does_not_open_special_route (day : Nat) (c : SpecialFacts)
    (hs : c.seriousConsequences = some false) (hc : c.cureStage = none) :
    specialRoute day c = none := by
  simp [specialRoute, hs, hc]

theorem unconfirmed_severity_stays_open (day : Nat) (c : SpecialFacts)
    (hs : c.seriousConsequences = none) :
    specialRoute day c = none := by
  simp [specialRoute, hs]

theorem art67_exemption_requires_both_findings (c : GeneralFacts) :
    mayExemptUnderArt67 c = some true ↔
      c.voluntarySurrenderFound = some true ∧ c.lighterCrimeFound = some true := by
  cases c with
  | mk surrendered lighter minor =>
    cases surrendered <;> cases lighter <;> simp [mayExemptUnderArt67]
    all_goals first | (rename_i a b; cases a <;> cases b <;> simp)
                    | (rename_i a; cases a <;> simp)

theorem surrender_alone_leaves_exemption_open (c : GeneralFacts)
    (hs : c.voluntarySurrenderFound = some true) (hl : c.lighterCrimeFound = none) :
    mayExemptUnderArt67 c = none := by
  simp [mayExemptUnderArt67, hs, hl]

/-- Article 6(3) requires its own verified completion date. -/
theorem serious_unconfirmed_cure_stays_open (day : Nat) (c : SpecialFacts)
    (hs : c.seriousConsequences = some true) (hc : c.completedBeforeRelevantJudgment = none) :
    specialRoute day c = none := by
  simp [specialRoute, hs, hc]

/-- The general route remains available on qualifying findings even after the special deadline. -/
theorem distinct_routes_can_coexist (day : Nat) (hd : 20130123 ≤ day)
    (specific : SpecialFacts) (general : GeneralFacts)
    (ha : specific.interpretationApplies = true)
    (hs : specific.seriousConsequences = some false)
    (hc : specific.cureStage = some .afterProsecutionBeforeFirstJudgment)
    (hself : general.voluntarySurrenderFound = some true)
    (hlesser : general.lighterCrimeFound = some true)
    (hminor : general.minorCircumstancesAndNoNeedToPunishFound = some true) :
    specialRoute day specific = some .mayPunishMoreLeniently ∧
    mayExemptUnderArt67 general = some true ∧ mayExemptUnderArt37 general = some true := by
  simp [post_prosecution_special_route day specific hd ha hs hc,
    mayExemptUnderArt67, mayExemptUnderArt37, hself, hlesser, hminor]

end CnLaw.Semantics.UnpaidWagesSentencing
