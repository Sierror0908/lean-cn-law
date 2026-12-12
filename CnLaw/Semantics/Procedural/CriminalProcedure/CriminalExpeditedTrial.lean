import CnLaw.Semantics.Criminal.Sentencing.CriminalPenaltyCombination

/-!
刑事诉讼法第222、223、225、226条（2018年第三次修正）及最高法刑诉解释
第370、375条（2021年3月1日起施行）。限同案受审的共同犯罪公诉案件。
输入为已查明事实，名单逐人列全且不重复。法源和口径见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.CriminalExpeditedTrial

/-- 可能判处的刑罚。轻于有期徒刑者单列，不把其他刑种的期限计入延长条件。 -/
inductive Forecast where
  | lighter
  | imprisonment (months : Nat)
  | heavier

def withinLimit : Forecast → Bool
  | .lighter => true
  | .imprisonment m => CriminalPenaltyCombination.validPrincipal (.fixed m) && decide (m ≤ 36)
  | .heavier => false

def overYear : Forecast → Bool
  | .imprisonment m => decide (12 < m)
  | _ => false

structure Defendant where
  forecast : Forecast
  pleadsGuilty : Bool
  acceptsPunishment : Bool
  consents : Bool
  minor : Bool
  blindDeafOrMute : Bool
  partialMentalIncapacity : Bool
  unresolvedCivilMatters : Bool
  innocenceDefense : Bool
  disputesFacts : Bool
  disputesCharge : Bool
  disputesRecommendation : Bool
  disputesProcedure : Bool

structure CaseFacts where
  basicCourt : Bool
  publicProsecution : Bool
  clearFacts : Bool
  reliableSufficientEvidence : Bool
  majorSocialImpact : Bool
  otherwiseUnsuitable : Bool

def caseReady (c : CaseFacts) : Bool :=
  c.basicCourt && c.publicProsecution && c.clearFacts && c.reliableSufficientEvidence &&
    !c.majorSocialImpact && !c.otherwiseUnsuitable

def objects (d : Defendant) : Bool :=
  d.disputesFacts || d.disputesCharge || d.disputesRecommendation || d.disputesProcedure

def qualifies (d : Defendant) : Bool :=
  withinLimit d.forecast && d.pleadsGuilty && d.acceptsPunishment && d.consents &&
    !d.minor && !d.blindDeafOrMute && !d.partialMentalIncapacity &&
    !d.unresolvedCivilMatters && !d.innocenceDefense && !objects d

/-- 第222条的许可。名单不足二人时不满足本专题范围。 -/
def eligible (c : CaseFacts) (ds : List Defendant) : Bool :=
  decide (2 ≤ ds.length) && caseReady c && ds.all qualifies

/-- 如法院决定适用速裁，受理后十日内审结，第二种情形可以延长至十五日。 -/
inductive Window where
  | tenDays
  | tenExtendibleToFifteen
  deriving DecidableEq

def window (c : CaseFacts) (ds : List Defendant) : Option Window :=
  if eligible c ds then
    some (if ds.any (fun d => overYear d.forecast) then .tenExtendibleToFifteen else .tenDays)
  else none

theorem eligible_iff (c : CaseFacts) (ds : List Defendant) :
    eligible c ds = true ↔ 2 ≤ ds.length ∧ caseReady c = true ∧
      ∀ d ∈ ds, qualifies d = true := by
  simp [eligible, List.all_eq_true, and_assoc]

theorem no_window_iff (c : CaseFacts) (ds : List Defendant) :
    window c ds = none ↔ ds.length < 2 ∨ caseReady c = false ∨
      ∃ d ∈ ds, qualifies d = false := by
  simp [window, eligible_iff]
  by_cases hl : 2 ≤ ds.length
  · cases caseReady c <;> simp [hl, Nat.not_lt.mpr hl]
  · simp [hl, Nat.lt_of_not_ge hl]

theorem member_blocks (c : CaseFacts) {ds : List Defendant} {d : Defendant}
    (hd : d ∈ ds) (h : qualifies d = false) :
    eligible c ds = false ∧ window c ds = none := by
  have hn : eligible c ds ≠ true := fun he => by
    have := ((eligible_iff c ds).mp he).2.2 d hd
    simp [h] at this
  simp [window, hn]

theorem joint_veto (c : CaseFacts) {ds : List Defendant} {d : Defendant}
    (hd : d ∈ ds) (h : d.disputesFacts ∨ d.disputesCharge ∨
      d.disputesRecommendation ∨ d.disputesProcedure) :
    eligible c ds = false ∧ window c ds = none := by
  apply member_blocks c hd
  have ho : objects d = true := by simpa [objects, or_assoc] using h
  simp [qualifies, ho]

theorem excluded_person (c : CaseFacts) {ds : List Defendant} {d : Defendant}
    (hd : d ∈ ds) (h : ¬d.pleadsGuilty ∨ ¬d.acceptsPunishment ∨ ¬d.consents ∨
      d.minor ∨ d.blindDeafOrMute ∨ d.partialMentalIncapacity ∨
      d.unresolvedCivilMatters ∨ d.innocenceDefense) :
    eligible c ds = false ∧ window c ds = none := by
  apply member_blocks c hd
  rcases h with h|h|h|h|h|h|h|h <;> simp_all [qualifies]

theorem term_outside (c : CaseFacts) {ds : List Defendant} {d : Defendant}
    (hd : d ∈ ds) {m : Nat} (hf : d.forecast = .imprisonment m)
    (h : m < 6 ∨ 36 < m) : eligible c ds = false ∧ window c ds = none := by
  apply member_blocks c hd
  have hn : withinLimit d.forecast = false := by
    simp [hf, withinLimit, CriminalPenaltyCombination.validPrincipal]
    omega
  simp [qualifies, hn]

theorem extension_iff (c : CaseFacts) (ds : List Defendant) :
    window c ds = some .tenExtendibleToFifteen ↔ eligible c ds = true ∧
      ∃ d ∈ ds, overYear d.forecast = true := by
  simp [window, List.any_eq_true]

theorem ten_days_iff (c : CaseFacts) (ds : List Defendant) :
    window c ds = some .tenDays ↔ eligible c ds = true ∧
      ∀ d ∈ ds, overYear d.forecast = false := by
  simp [window, List.any_eq_true]

theorem term_boundaries (m : Nat) :
    (withinLimit (.imprisonment m) = true ∧ overYear (.imprisonment m) = true ↔
      13 ≤ m ∧ m ≤ 36) ∧
    (withinLimit (.imprisonment m) = true ∧ overYear (.imprisonment m) = false ↔
      6 ≤ m ∧ m ≤ 12) := by
  simp [withinLimit, CriminalPenaltyCombination.validPrincipal, overYear]
  omega

/-- 已实际适用速裁后的庭审发现。涉人事项均指至少一名被告人。 -/
structure Hearing where
  possibleNonCrime : Bool
  shouldNotProsecute : Bool
  involuntaryPlea : Bool
  deniesChargedFacts : Bool
  difficultOrComplex : Bool
  majorLegalDispute : Bool
  otherwiseUnsuitable : Bool

def mustRetry (h : Hearing) : Bool :=
  h.possibleNonCrime || h.shouldNotProsecute || h.involuntaryPlea ||
    h.deniesChargedFacts || h.difficultOrComplex || h.majorLegalDispute ||
    h.otherwiseUnsuitable

theorem mustRetry_iff (h : Hearing) :
    mustRetry h = true ↔ h.possibleNonCrime ∨ h.shouldNotProsecute ∨
      h.involuntaryPlea ∨ h.deniesChargedFacts ∨ h.difficultOrComplex ∨
      h.majorLegalDispute ∨ h.otherwiseUnsuitable := by
  simp [mustRetry, or_assoc]

theorem denial_forces_retrial (h : Hearing) (hd : h.deniesChargedFacts) :
    mustRetry h = true := by
  simp [mustRetry, hd]

private def ready : CaseFacts := ⟨true, true, true, true, false, false⟩
private def adult (m : Nat) : Defendant :=
  ⟨.imprisonment m, true, true, true, false, false, false, false, false,
    false, false, false, false⟩

example : window ready [adult 12, adult 36] = some .tenExtendibleToFifteen := by decide
example : window ready [adult 12, { adult 36 with disputesRecommendation := true }] = none := by decide
example : window ready [adult 12, adult 12] = some .tenDays := by decide
example : window ready [adult 12, adult 37] = none := by decide

end CnLaw.Semantics.CriminalExpeditedTrial
