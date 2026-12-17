import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# PropertyTemporal

SPC Interpretation on Property Service Disputes, Article 5.
《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》第5条，
2020-12-23修正，2021-01-01施行；本条保留2009-10-01原施行界限。

Sources:
* Original interpretation: 法释〔2009〕8号, former Article 13.
  https://www.court.gov.cn/zixun/xiangqing/67.html
* Amendment: 法释〔2020〕17号, adopted 2020-12-23,
  effective 2021-01-01.
  https://www.court.gov.cn/zixun/xiangqing/282621.html
* Civil Code, Article 1260.
  https://www.court.gov.cn/zixun/xiangqing/233181.html
* Civil Code temporal-effect interpretation, Articles 1–5.
  https://www.court.gov.cn/shenpan/xiangqing/282051.html

Corpus: corpus/property_service_interp.md

Article 5 retains the original commencement date, 2009-10-01.
The amended version takes effect on 2021-01-01.

This module determines only the Article 5 exclusion.
Absence of that exclusion does not establish applicability.

Dates are validated, order-preserving YYYYMMDD keys supplied
by the caller. Calendar validation, legal finality, disputed
procedural facts and selection of the governing substantive
law remain external determinations.
-/

namespace CnLaw.Semantics.PropertyTemporal

/-- Original commencement retained by Article 5. -/
@[legal_model]
def originalEffective : Nat := 20091001

/-- Commencement of the 2020 amendment and Civil Code. -/
@[legal_model]
def revisedEffective : Nat := 20210101

/-- Missing evidence is distinct from established absence. -/
@[legal_model, legal_non_action]
inductive DayEvidence where
  | missing
  | absent
  | known (day : Nat)
  deriving DecidableEq, Repr

/-- A negative screen is not a positive applicability ruling. -/
@[legal_model, legal_non_action]
inductive Screen where
  | excluded
  | notTriggered
  | needsReview
  deriving DecidableEq, Repr

/-- Calendar period only; not a choice-of-law determination. -/
@[legal_model, legal_non_action]
inductive TextPeriod where
  | beforeOriginal
  | originalPeriod
  | revisedPeriod
  | needsReview
  deriving DecidableEq, Repr

@[legal_model]
def textPeriodAt (day : Option Nat) : TextPeriod :=
  match day with
  | none => .needsReview
  | some d =>
    if revisedEffective ≤ d then
      .revisedPeriod
    else if originalEffective ≤ d then
      .originalPeriod
    else
      .beforeOriginal

/-- Constitutive facts for one retrial route.

The event must be either the party's application for retrial
or the decision to retry under adjudication supervision.

The commencement day is included in the effective period.
Chronological consistency is checked at calendar-day precision.
-/
@[legal_model]
def qualifies (cutoff : Nat) :
    DayEvidence → DayEvidence → Prop
  | .known f, .known e =>
    f ≤ e ∧ f < cutoff ∧ cutoff ≤ e
  | _, _ => False

/-- Executable exclusion screen for one procedural route.

The cutoff parameter supports explicit comparison of the
2009 threshold with a hypothetical amendment-date reset.

Only originalEffective is used by the primary Article 5
entry point below.
-/
@[legal_model]
def routeAt (cutoff : Nat) :
    DayEvidence → DayEvidence → Screen
  | .missing, _ => .needsReview
  | _, .missing => .needsReview
  | _, .absent => .notTriggered
  | .absent, .known _ => .needsReview
  | .known f, .known e =>
    if f ≤ e then
      if f < cutoff ∧ cutoff ≤ e then
        .excluded
      else
        .notTriggered
    else
      .needsReview

/-- Either established qualifying route is sufficient.

A missing second route does not erase an independently
established exclusion on the first route.

Without a positive exclusion witness, unresolved evidence
prevents a definitive negative aggregate result.
-/
@[legal_model]
def merge : Screen → Screen → Screen
  | .excluded, _ => .excluded
  | _, .excluded => .excluded
  | .needsReview, _ => .needsReview
  | _, .needsReview => .needsReview
  | .notTriggered, .notTriggered => .notTriggered

/-- Article 5: application and supervision are separate routes. -/
@[legal_model]
def art5
    (finality application supervision : DayEvidence) :
    Screen :=
  merge
    (routeAt originalEffective finality application)
    (routeAt originalEffective finality supervision)

/-- Non-normative comparison: replacing the retained 2009
threshold with the amendment's 2021 effective date.

This is a diagnostic alternative, not the adopted rule.
-/
@[legal_model]
def amendmentResetDiagnostic
    (finality application supervision : DayEvidence) :
    Screen :=
  merge
    (routeAt revisedEffective finality application)
    (routeAt revisedEffective finality supervision)

/-- Alternative literal reading of "after commencement":
exclude the commencement day itself from qualifying events.

This alternative is retained only for legal review.
The primary model treats the commencement day as effective.
-/
@[legal_model]
def routeStrictAfter
    (cutoff : Nat)
    (finality event : DayEvidence) : Screen :=
  if event = .known cutoff ∧
      routeAt cutoff finality event = .excluded then
    .notTriggered
  else
    routeAt cutoff finality event

@[legal_model]
def strictAfterDiagnostic
    (finality application supervision : DayEvidence) :
    Screen :=
  merge
    (routeStrictAfter originalEffective finality application)
    (routeStrictAfter originalEffective finality supervision)

/-- Evidence adapter for the existing Civil Code temporal
effect models.

This is ONLY the finality-date premise of their retrial rules.
The retrial posture must be independently established before
the premise is supplied to those rules.
-/
@[legal_model]
def preCodeFinalFlag : DayEvidence → Option Bool
  | .missing => none
  | .absent => some false
  | .known d => some (decide (d < revisedEffective))

/-- Downstream legal-basis screening.

The external assessment must address the applicable text
version, governing substantive law and relevant temporal
rules. It is not inferred from the Article 5 screen.
-/
@[legal_model, legal_non_action]
inductive MeritsGate where
  | blockedByArt5
  | legalBasisUnavailable
  | needsReview
  | reviewMerits
  deriving DecidableEq, Repr

@[legal_model]
def meritsGate
    (screen : Screen)
    (legalBasisAvailable : Option Bool) : MeritsGate :=
  match screen, legalBasisAvailable with
  | .excluded, _ => .blockedByArt5
  | .needsReview, _ => .needsReview
  | .notTriggered, none => .needsReview
  | .notTriggered, some false => .legalBasisUnavailable
  | .notTriggered, some true => .reviewMerits

/-! ## Universal proofs -/

/-- The two statutory dates are strictly distinct. -/
theorem effective_dates_distinct :
    originalEffective < revisedEffective := by
  decide

/-- Selection of the revised calendar period uses 2021. -/
theorem revised_period_iff (d : Nat) :
    textPeriodAt (some d) = .revisedPeriod ↔
      revisedEffective ≤ d := by
  by_cases h : revisedEffective ≤ d
  · simp [textPeriodAt, h]
  · by_cases k : originalEffective ≤ d
    · simp [textPeriodAt, h, k]
    · simp [textPeriodAt, h, k]

/-- Soundness and completeness of the one-route screen
relative to the explicitly defined qualifying facts. -/
theorem route_excluded_iff
    (cutoff : Nat)
    (finality event : DayEvidence) :
    routeAt cutoff finality event = .excluded ↔
      qualifies cutoff finality event := by
  cases finality with
  | missing =>
    cases event <;> simp [routeAt, qualifies]
  | absent =>
    cases event <;> simp [routeAt, qualifies]
  | known f =>
    cases event with
    | missing =>
      simp [routeAt, qualifies]
    | absent =>
      simp [routeAt, qualifies]
    | known e =>
      by_cases h : f ≤ e <;>
      by_cases k : f < cutoff ∧ cutoff ≤ e <;>
      simp [routeAt, qualifies, h, k]

theorem merge_excluded_iff (a b : Screen) :
    merge a b = .excluded ↔
      a = .excluded ∨ b = .excluded := by
  cases a <;> cases b <;> decide

theorem merge_not_triggered_iff (a b : Screen) :
    merge a b = .notTriggered ↔
      a = .notTriggered ∧ b = .notTriggered := by
  cases a <;> cases b <;> decide

/-- Representative theorem for Article 5.

Either procedural route may supply the exclusion witness.
The original commencement date governs both routes.
-/
theorem art5_excluded_iff
    (finality application supervision : DayEvidence) :
    art5 finality application supervision = .excluded ↔
      qualifies originalEffective finality application ∨
      qualifies originalEffective finality supervision := by
  simp only [art5, merge_excluded_iff, route_excluded_iff]

/-- S1: with known, chronologically consistent retrial
evidence, finality on or after commencement does not
trigger this route's exclusion. -/
theorem final_on_or_after_not_triggered
    (f e : Nat)
    (hf : originalEffective ≤ f)
    (he : f ≤ e) :
    routeAt originalEffective (.known f) (.known e) =
      .notTriggered := by
  have hn : ¬ f < originalEffective :=
    Nat.not_lt.mpr hf
  simp [routeAt, he, hn]

/-- S2: an application alone can establish exclusion,
regardless of the evidence for the supervision route. -/
theorem application_sufficient
    (f e : Nat)
    (supervision : DayEvidence)
    (horder : f ≤ e)
    (hbefore : f < originalEffective)
    (hafter : originalEffective ≤ e) :
    art5 (.known f) (.known e) supervision =
      .excluded := by
  apply
    (art5_excluded_iff
      (.known f) (.known e) supervision).mpr
  exact Or.inl ⟨horder, hbefore, hafter⟩

/-- S2: a supervision decision alone can establish exclusion,
regardless of the evidence for the application route. -/
theorem supervision_sufficient
    (f e : Nat)
    (application : DayEvidence)
    (horder : f ≤ e)
    (hbefore : f < originalEffective)
    (hafter : originalEffective ≤ e) :
    art5 (.known f) application (.known e) =
      .excluded := by
  apply
    (art5_excluded_iff
      (.known f) application (.known e)).mpr
  exact Or.inr ⟨horder, hbefore, hafter⟩

/-- A known procedural event before commencement does not
satisfy that route's exclusion conditions. -/
theorem event_before_not_triggered
    (f e : Nat)
    (horder : f ≤ e)
    (he : e < originalEffective) :
    routeAt originalEffective (.known f) (.known e) =
      .notTriggered := by
  have hn : ¬ originalEffective ≤ e :=
    Nat.not_le.mpr he
  simp [routeAt, horder, hn]

/-- An event preceding the established finality date
requires factual review rather than legal classification. -/
theorem invalid_chronology_needs_review
    (cutoff f e : Nat)
    (h : e < f) :
    routeAt cutoff (.known f) (.known e) =
      .needsReview := by
  have hn : ¬ f ≤ e := Nat.not_le.mpr h
  simp [routeAt, hn]

/-- Missing finality evidence cannot be treated as
established post-commencement finality. -/
theorem missing_finality_needs_review
    (application supervision : DayEvidence) :
    art5 .missing application supervision =
      .needsReview := by
  cases application <;> cases supervision <;> rfl

/-- Missing application evidence is not proof of absence. -/
theorem missing_application_needs_review (f : Nat) :
    art5 (.known f) .missing .absent =
      .needsReview := by
  rfl

/-- Missing supervision evidence is not proof of absence. -/
theorem missing_supervision_needs_review (f : Nat) :
    art5 (.known f) .absent .missing =
      .needsReview := by
  rfl

/-- Established absence of both procedures means Article 5
does not trigger, not that the interpretation applies. -/
theorem no_retrial_not_triggered (f : Nat) :
    art5 (.known f) .absent .absent =
      .notTriggered := by
  rfl

/-- Missing observation date prevents version classification. -/
theorem missing_version_date_needs_review :
    textPeriodAt none = .needsReview := by
  rfl

/-- Exact disagreement between inclusive commencement
and the diagnostic strict-after reading. -/
theorem strict_after_disagreement_iff
    (cutoff : Nat)
    (finality event : DayEvidence) :
    routeStrictAfter cutoff finality event ≠
        routeAt cutoff finality event ↔
      event = .known cutoff ∧
        routeAt cutoff finality event = .excluded := by
  unfold routeStrictAfter
  split
  · next h =>
      exact ⟨fun _ => h, fun _ => by rw [h.2]; decide⟩
  · next h =>
      exact ⟨fun hne => (hne rfl).elim, fun hc => (h hc).elim⟩

/-- The main-law temporal premise uses the separate 2021
threshold, not Article 5's 2009 threshold. -/
theorem pre_code_final_flag_iff (d : Nat) :
    preCodeFinalFlag (.known d) = some true ↔
      d < revisedEffective := by
  simp [preCodeFinalFlag]

/-- No substantive review is authorized solely by the
absence of the Article 5 exclusion. -/
theorem merits_gate_iff
    (s : Screen)
    (basis : Option Bool) :
    meritsGate s basis = .reviewMerits ↔
      s = .notTriggered ∧ basis = some true := by
  cases s <;> cases basis with
  | none => decide
  | some b => cases b <;> decide

/-- Article 5 exclusion is not overridden by a positive
external main-law assessment. -/
theorem exclusion_blocks_merits (basis : Option Bool) :
    meritsGate .excluded basis = .blockedByArt5 := by
  cases basis <;> rfl

/-! ## Executable scenario checks -/

/-- S1: change only the finality date. -/
theorem s1_finality_boundary :
    art5 (.known 20090930) (.known 20091002) .absent =
      .excluded ∧
    art5 (.known 20091001) (.known 20091002) .absent =
      .notTriggered := by
  decide

/-- S2: change only the party's application date. -/
theorem s2_application_boundary :
    art5 (.known 20090929) (.known 20090930) .absent =
      .notTriggered ∧
    art5 (.known 20090929) (.known 20091001) .absent =
      .excluded ∧
    art5 (.known 20090929) (.known 20091002) .absent =
      .excluded := by
  decide

/-- S2: change only the supervision decision date. -/
theorem s2_supervision_boundary :
    art5 (.known 20090929) .absent (.known 20090930) =
      .notTriggered ∧
    art5 (.known 20090929) .absent (.known 20091001) =
      .excluded ∧
    art5 (.known 20090929) .absent (.known 20091002) =
      .excluded := by
  decide

/-- Either route suffices; an unknown second route does not
defeat an established positive witness. -/
theorem s2_independent_routes :
    art5 (.known 20090930) (.known 20091002) .missing =
      .excluded ∧
    art5 (.known 20090930) .missing (.known 20091002) =
      .excluded ∧
    art5 (.known 20090930) (.known 20091002)
      (.known 20091003) = .excluded := by
  decide

/-- Missing evidence, established absence and contradictory
chronology are intentionally distinguished. -/
theorem evidence_examples :
    art5 .missing (.known 20091002) .absent =
      .needsReview ∧
    art5 (.known 20090930) .missing .absent =
      .needsReview ∧
    art5 (.known 20090930) .absent .missing =
      .needsReview ∧
    art5 (.known 20090930) .absent .absent =
      .notTriggered ∧
    art5 .absent (.known 20091002) .absent =
      .needsReview ∧
    art5 (.known 20091002) (.known 20091001) .absent =
      .needsReview := by
  decide

/-- Distinguish original commencement and amendment date. -/
theorem version_boundaries :
    textPeriodAt (some 20090930) = .beforeOriginal ∧
    textPeriodAt (some 20091001) = .originalPeriod ∧
    textPeriodAt (some 20201231) = .originalPeriod ∧
    textPeriodAt (some 20210101) = .revisedPeriod ∧
    textPeriodAt none = .needsReview := by
  decide

/-- Counterexamples to resetting the Article 5 cutoff
to the amendment's effective date. -/
theorem amendment_reset_counterexamples :
    art5 (.known 20201231) (.known 20210102) .absent =
      .notTriggered ∧
    amendmentResetDiagnostic
      (.known 20201231) (.known 20210102) .absent =
      .excluded ∧
    art5 (.known 20090930) (.known 20091002) .absent =
      .excluded ∧
    amendmentResetDiagnostic
      (.known 20090930) (.known 20091002) .absent =
      .notTriggered := by
  decide

/-- Compare the two readings of "after commencement"
without silently deciding the linguistic issue. -/
theorem strict_after_counterexamples :
    art5 (.known 20090930) (.known 20091001) .absent =
      .excluded ∧
    strictAfterDiagnostic
      (.known 20090930) (.known 20091001) .absent =
      .notTriggered ∧
    art5 (.known 20090930) (.known 20091002) .absent =
      .excluded ∧
    strictAfterDiagnostic
      (.known 20090930) (.known 20091002) .absent =
      .excluded := by
  decide

/-- A 2020 final judgment followed by a 2021 retrial
does not trigger the property-specific 2009 exclusion,
but supplies the pre-2021 finality premise for the
separate Civil Code temporal-effect exclusion.
-/
theorem cross_law_examples :
    art5 (.known 20201231) (.known 20210102) .absent =
      .notTriggered ∧
    preCodeFinalFlag (.known 20201231) = some true ∧
    preCodeFinalFlag (.known 20210101) = some false ∧
    preCodeFinalFlag .missing = none ∧
    meritsGate
      (art5 (.known 20201231) (.known 20210102) .absent)
      none = .needsReview ∧
    meritsGate
      (art5 (.known 20201231) (.known 20210102) .absent)
      (some false) = .legalBasisUnavailable := by
  decide

/-- Identical Article 5 results may have different
downstream legal-basis assessments. -/
theorem no_reverse_inference_examples :
    meritsGate .notTriggered none = .needsReview ∧
    meritsGate .notTriggered (some false) =
      .legalBasisUnavailable ∧
    meritsGate .notTriggered (some true) =
      .reviewMerits ∧
    meritsGate .excluded (some true) =
      .blockedByArt5 ∧
    meritsGate .needsReview (some true) =
      .needsReview := by
  decide

open CnLaw.Interpretation

/-- All three screens receive the same dates and evidence states. -/
@[legal_model]
structure RetrialRecord where
  finality : DayEvidence
  application : DayEvidence
  supervision : DayEvidence
  deriving Repr

/-- Restrict comparison to known finality, without imposing either
cutoff or requiring a particular retrial route. The screens themselves
still handle absent and missing finality. -/
@[legal_model]
def comparisonDomain (r : RetrialRecord) : Prop :=
  ∃ d, r.finality = .known d

/-- Compare only affirmative exclusion. A failure to establish
exclusion never supplies a positive basis for applying the text. -/
@[legal_model]
private def comparisonCandidate (key title : String) (method : Method)
    (status : CandidateStatus)
    (screen : DayEvidence → DayEvidence → DayEvidence → Screen) :
    Candidate RetrialRecord where
  id := key
  provisionId := "property_service_interp:5"
  methods := [method]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := title
    scopeNote := "Article 5 and former Article 13. Analytical comparison only."
  }
  status := status
  applies := comparisonDomain
  holds := fun r => screen r.finality r.application r.supervision = .excluded

@[legal_model]
def inclusiveCandidate : Candidate RetrialRecord :=
  comparisonCandidate "property-temporal-inclusive"
    "Art. 5 para. 2 read with commencement under para. 1"
    .systematic .unverified art5

@[legal_model]
def strictAfterCandidate : Candidate RetrialRecord :=
  comparisonCandidate "property-temporal-strict-after"
    "Art. 5 para. 2 read as strictly after the commencement day"
    .literal .unverified strictAfterDiagnostic

@[legal_model]
def resetCandidate : Candidate RetrialRecord :=
  comparisonCandidate "property-temporal-reset"
    "Counterfactual substitution of the amendment date for original commencement"
    (.custom "cutoff substitution") .counterfactual amendmentResetDiagnostic

/-- 第5条第二款待复核的解释分歧：施行前已经终审、恰于2009-10-01申请再审时，
含施行当日与严格晚于当日的口径对排除是否触发结论不同。
两候选均为 unverified，仅登记语言边界，不认定现实裁判存在分歧；
不将修正文本2021-01-01生效日重置为本条排除界限。 -/
theorem art5_commencement_interpretation_divergence :
    DisagreeOn comparisonDomain inclusiveCandidate.holds strictAfterCandidate.holds := by
  refine ⟨⟨.known 20090930, .known 20091001, .absent⟩, ⟨_, rfl⟩,
    Or.inl ⟨strict_after_counterexamples.1, ?_⟩⟩
  change ¬ strictAfterDiagnostic (.known 20090930) (.known 20091001) .absent =
    .excluded
  rw [strict_after_counterexamples.2.1]
  decide

theorem amendment_reset_disagreement :
    DisagreeOn comparisonDomain inclusiveCandidate.holds resetCandidate.holds := by
  refine ⟨⟨.known 20201231, .known 20210102, .absent⟩, ⟨_, rfl⟩,
    Or.inr ⟨amendment_reset_counterexamples.2.1, ?_⟩⟩
  change ¬ art5 (.known 20201231) (.known 20210102) .absent = .excluded
  rw [amendment_reset_counterexamples.1]
  decide

theorem comparison_candidates_not_current :
    inclusiveCandidate.isCurrent = false ∧
    strictAfterCandidate.isCurrent = false ∧
    resetCandidate.isCurrent = false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## Source-bound architecture (Article 5; no change to the original rules) -/

open CnLaw CnLaw.LawSource

-- Corpus keys do not establish national-catalog registration. The pending key
-- and current official title are shared across the two editions; the edition
-- and article locators below distinguish the original and revised texts.
@[legal_source]
def art5CommencementSource : SourceText where
  provision := ⟨.pending "property_service_interp"
    "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 5, "1"⟩
  quotation := "本解释自2009年10月1日起施行。"

@[legal_source]
def art5ExclusionSource : SourceText where
  provision := ⟨.pending "property_service_interp"
    "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 5, "2"⟩
  quotation := "本解释施行前已经终审，本解释施行后当事人申请再审或者按照审判监督程序决定再审的案件，不适用本解释。"

-- Official 2009 text, former Article 13, not Article 5 of that edition.
-- Its original title was 最高人民法院关于审理物业服务纠纷案件具体应用法律若干问题的解释.
-- The shared pending identity uses the revised title; the edition stays 2009-04-20.
@[legal_source]
def formerArt13CommencementSource : SourceText where
  provision := ⟨.pending "property_service_interp"
    "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释", "2009-04-20", .ordinary 13, "1"⟩
  quotation := "本解释自2009年10月1日起施行。"

@[legal_source]
def formerArt13ExclusionSource : SourceText where
  provision := ⟨.pending "property_service_interp"
    "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释", "2009-04-20", .ordinary 13, "2"⟩
  quotation := "本解释施行前已经终审，本解释施行后当事人申请再审或者按照审判监督程序决定再审的案件，不适用本解释。"

-- The separate amending decision is identified by its real title and date.
-- Its unnumbered final commencement sentence has no fabricated article number:
-- base 0 / body is a locator for this unnumbered text, not Article 0.
@[legal_source]
def amendmentCommencementSource : SourceText where
  provision := ⟨.pending "spc_2020_amendment_17"
    "最高人民法院关于修改《最高人民法院关于在民事审判工作中适用〈中华人民共和国工会法〉若干问题的解释》等二十七件民事类司法解释的决定",
    "2020-12-23", .ordinary 0, "body"⟩
  quotation := "本决定自2021年1月1日起施行。"

-- The companion judicial interpretation has its own pending corpus key; no
-- national-catalog registration is asserted without evidence.
@[legal_source]
def codeFinalitySource : SourceText where
  provision := ⟨.pending "civil_code_time_effect"
    "最高人民法院关于适用《中华人民共和国民法典》时间效力的若干规定", "2020-12-14", .ordinary 5, "1"⟩
  quotation := "民法典施行前已经终审的案件，当事人申请再审或者按照审判监督程序决定再审的，不适用民法典的规定。"

@[legal_source]
def codeCommencementSource : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 1260, "1"⟩
  quotation := "本法自2021年1月1日起施行。"

-- These constructors are evidence states, derived calendar periods or review
-- outcomes, not additional statutory enumerations. Their types and the functions
-- using them remain substantive and source-bound; only non-textual constructors
-- receive an explicit classification. The stated exclusion is mapped below.
attribute [legal_auxiliary "证据缺失状态，并非法条明列的程序行为"] DayEvidence.missing
attribute [legal_auxiliary "经核实不存在的证据状态，并非法条明列的程序行为"] DayEvidence.absent
attribute [legal_auxiliary "承载外部核实日期的证据状态，并非法条明列的程序行为"] DayEvidence.known
attribute [legal_auxiliary "排除条件未触发的模型结果，并非法条规定的当然适用"] Screen.notTriggered
attribute [legal_auxiliary "时间证据不足或矛盾时的复核状态，并非法定法律效果"] Screen.needsReview
attribute [legal_auxiliary "由施行日比较派生的施行前时间区间，并非法定明列项"] TextPeriod.beforeOriginal
attribute [legal_auxiliary "由两版日期比较派生的原解释时间区间，并非法定明列项"] TextPeriod.originalPeriod
attribute [legal_auxiliary "由修正决定施行日期派生的区间，并非法定明列项"] TextPeriod.revisedPeriod
attribute [legal_auxiliary "观察日期缺失的复核状态，并非法定明列项"] TextPeriod.needsReview
attribute [legal_auxiliary "外部法律依据未具备的下游审查状态，并非本条列举效果"] MeritsGate.legalBasisUnavailable
attribute [legal_auxiliary "下游证据或法律依据待复核状态，并非本条列举效果"] MeritsGate.needsReview
attribute [legal_auxiliary "进入实体要件审查的流程状态，不代表法条当然适用"] MeritsGate.reviewMerits

/-- The two expressly named retrial actions, not the evidence or screen states. -/
@[legal_model, legal_action]
inductive RetrialAction where
  | partyApplication
  | supervisoryDecision
  deriving DecidableEq, Repr

@[legal_model]
def retrialActionScreen (r : RetrialRecord) : RetrialAction → Screen
  | .partyApplication => routeAt originalEffective r.finality r.application
  | .supervisoryDecision => routeAt originalEffective r.finality r.supervision

/-- Exact, executable connection to the unchanged public Article 5 function. -/
theorem retrial_action_screen_aggregate (r : RetrialRecord) :
    merge (retrialActionScreen r .partyApplication)
      (retrialActionScreen r .supervisoryDecision) =
      art5 r.finality r.application r.supervision := by
  rfl

@[legal_model]
def retrialActionsModel : LegalModel (List RetrialAction) where
  reading := {
    source := art5ExclusionSource
    methods := [.literal]
    conclusion := "当事人申请再审与按照审判监督程序决定再审是两个择一的明列程序行为。"
    scopeNote := "只识别第5条第2款的程序行为类别；不授权启动程序或推定终审。"
    externalFacts := ["申请或决定的实际发生及其日期须核实。"] }
  expected := [.partyApplication, .supervisoryDecision]

@[legal_model]
def retrialActionsMapping : LegalModel.EnumerationMapping retrialActionsModel where
  entries := [("当事人申请再审", [.partyApplication]),
    ("按照审判监督程序决定再审", [.supervisoryDecision])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by exact List.Perm.refl _

@[legal_model]
def retrialActionAdapter : LegalModel
    (RetrialAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) where
  reading := {
    source := art5ExclusionSource
    methods := [.literal]
    conclusion := "申请再审对应抽象请求行为；决定再审对应抽象决定行为。"
    scopeNote := "审判监督程序限定决定再审的程序语境，不额外抽取监督权限；抽象动作不改变主体或效果。" }
  expected := fun
    | .partyApplication => [.request]
    | .supervisoryDecision => [.decide]

/-- One expressly stated negative effect, expressed at both screen layers.
This singleton is not a claim that the derived review states are statutory items. -/
@[legal_model]
def exclusionEffectModel : LegalModel (List (Screen × MeritsGate)) where
  reading := {
    source := art5ExclusionSource
    methods := [.literal, .systematic]
    conclusion := "不适用本解释，表现为本条筛查排除并阻却基于本解释的实体审查。"
    scopeNote := "仅绑定明文排除效果；不排除其他法律依据，不反推当然适用。" }
  expected := [(.excluded, .blockedByArt5)]

@[legal_model]
def exclusionEffectMapping : LegalModel.EnumerationMapping exclusionEffectModel where
  entries := [("不适用本解释", [(.excluded, .blockedByArt5)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by exact List.Perm.refl _

@[legal_model]
def originalCommencementModel : LegalModel Nat where
  reading := {
    source := art5CommencementSource
    methods := [.literal, .historical]
    conclusion := "现行第5条第1款保留2009年10月1日原解释施行日。"
    scopeNote := "只绑定原施行界限，不将修正文本生效日重置为原施行日。"
    supporting := [⟨formerArt13CommencementSource, .historicalText,
      "法释〔2009〕8号原第13条第1款；核对保留的施行日。"⟩] }
  expected := originalEffective

@[legal_model]
def textPeriodModel : LegalModel (Nat × (Option Nat → TextPeriod)) where
  reading := {
    source := amendmentCommencementSource
    methods := [.literal, .historical, .systematic]
    conclusion := "2021年1月1日为修正决定施行日；与原施行日比较仅划分文本时间区间。"
    scopeNote := "不根据观察日期决定个案适用的实体法或解释版本；修正决定末尾为无条号施行句。"
    supporting := [⟨art5CommencementSource, .relatedProvision,
      "修正后第5条第1款仍保留2009年界限。"⟩]
    externalFacts := ["经核实的观察日期；缺失时保留复核状态。"] }
  expected := (revisedEffective, textPeriodAt)

@[legal_model]
def routeConditionsModel : LegalModel
    ((Nat → DayEvidence → DayEvidence → Prop) ×
      (Nat → DayEvidence → DayEvidence → Screen)) where
  reading := {
    source := art5ExclusionSource
    methods := [.literal, .systematic]
    conclusion := "单一路径排除须有施行前终审及施行后相应再审程序的事实；施行当日程序纳入。"
    scopeNote := "以2009年界限为主；参数化界限用于对照。未知或矛盾证据不裁判；排除未触发不等于适用。"
    supporting := [⟨art5CommencementSource, .relatedProvision, "提供第2款的施行界限。"⟩,
      ⟨formerArt13ExclusionSource, .historicalText, "原第13条第2款保留同一排除规则。"⟩]
    assumptions := ["日期以经验证的YYYYMMDD整数键比较，按日核验时序。"]
    externalFacts := ["法律意义上的终审日期、申请日期或审监决定日期及其证据状态。"] }
  expected := (qualifies, routeAt)

@[legal_model]
def art5Model : LegalModel
    ((DayEvidence → DayEvidence → DayEvidence → Screen) ×
      (RetrialRecord → RetrialAction → Screen)) where
  reading := {
    source := art5ExclusionSource
    methods := [.literal, .systematic]
    conclusion := "两种程序路径择一足以触发排除；明确排除不被另一条路径证据缺失抹去。"
    scopeNote := "仅判断第5条排除；三值聚合是证据处理约定，不是法定程序分类。"
    supporting := [⟨art5CommencementSource, .relatedProvision, "使用2009年10月1日界限。"⟩]
    externalFacts := ["终审及两类程序事实分别核实；未证实不等于不存在。"] }
  expected := (art5, retrialActionScreen)

@[legal_model]
def mainLawFinalityModel : LegalModel (DayEvidence → Option Bool) where
  reading := {
    source := codeFinalitySource
    methods := [.literal, .systematic]
    conclusion := "民法典时间效力第5条的施行前终审事实以2021年1月1日为界。"
    scopeNote := "只提供终审时间前提，不代替该条再审条件或其他时间效力判断。"
    supporting := [⟨codeCommencementSource, .companionNorm, "民法典第1260条首句规定其施行日期。"⟩]
    externalFacts := ["终审日期及实际再审程序须分别核实。"] }
  expected := preCodeFinalFlag

@[legal_model]
def meritsGateModel : LegalModel (Screen → Option Bool → MeritsGate) where
  reading := {
    source := art5ExclusionSource
    methods := [.literal, .systematic]
    conclusion := "第5条排除阻却基于本解释的实体审查；未触发排除仍需独立适用依据。"
    scopeNote := "流程入口，不判断实体请求成立，不将排除条款的反面作为当然适用。"
    supporting := [⟨codeFinalitySource, .companionNorm, "民法典再审适用限制独立核验。"⟩]
    externalFacts := ["具体法律及版本适用依据由外部核实。"] }
  expected := meritsGate

@[legal_model]
def inclusiveReadingModel : LegalModel (Candidate RetrialRecord) where
  reading := {
    source := art5ExclusionSource
    methods := [.systematic]
    conclusion := "按施行日起有效的体系理解，施行当日程序可触发排除。"
    scopeNote := "原未核验候选，仅比较肯定排除；不认定当然适用。"
    supporting := [⟨art5CommencementSource, .relatedProvision, "第1款原施行日。"⟩]
    assumptions := ["比较域保持原comparisonDomain：已知终审日期。"] }
  expected := inclusiveCandidate

@[legal_model]
def strictAfterReadingModel : LegalModel
    ((Nat → DayEvidence → DayEvidence → Screen) ×
      ((DayEvidence → DayEvidence → DayEvidence → Screen) × Candidate RetrialRecord)) where
  reading := {
    source := art5ExclusionSource
    methods := [.literal]
    conclusion := "严格晚于施行日的文义对照不纳入施行当日的再审程序。"
    scopeNote := "保留原未核验候选及原比较域，不宣称现实裁判已确认分歧。"
    supporting := [⟨art5CommencementSource, .relatedProvision, "比较同一原施行日。"⟩] }
  expected := (routeStrictAfter, (strictAfterDiagnostic, strictAfterCandidate))

@[legal_model]
def resetReadingModel : LegalModel
    ((DayEvidence → DayEvidence → DayEvidence → Screen) × Candidate RetrialRecord) where
  reading := {
    source := art5ExclusionSource
    methods := [.custom "cutoff substitution"]
    conclusion := "反事实将2009年界限替换为2021年修正施行日，产生不同排除结果。"
    scopeNote := "原反事实候选，不作为现行规则或同等权威解释；原比较域与状态不变。"
    supporting := [⟨art5CommencementSource, .relatedProvision, "第5条第1款明定原施行日。"⟩,
      ⟨amendmentCommencementSource, .companionNorm, "仅为反事实替代日期的真实来源。"⟩] }
  expected := (amendmentResetDiagnostic, resetCandidate)

-- Both statutory routes, the exact threshold and the independent main-law
-- premise are checked through the bound functions, not a second rule engine.
example : art5Model.expected.1 (.known 20090930) (.known 20091002) .absent = .excluded ∧
    art5Model.expected.1 (.known 20091001) (.known 20091002) .absent = .notTriggered := by
  exact s1_finality_boundary

example : art5Model.expected.2 ⟨.known 20090929, .known 20091001, .absent⟩
      .partyApplication = .excluded ∧
    art5Model.expected.2 ⟨.known 20090929, .absent, .known 20091001⟩
      .supervisoryDecision = .excluded := by decide

example : mainLawFinalityModel.expected (.known 20201231) = some true ∧
    mainLawFinalityModel.expected (.known 20210101) = some false := by decide

end CnLaw.Semantics.PropertyTemporal
