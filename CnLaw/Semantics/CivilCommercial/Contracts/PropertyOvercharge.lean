import Std
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# PropertyOvercharge

Property service dispute interpretation, Article 2.
2020 revision, effective 2021-01-01.

Links to Civil Code Articles 278 and 944.
Cases calibrate the model but do not constitute its normative source.

Amounts are exact natural numbers in RMB fen.
Unknown evidence is distinct from established negative evidence.
-/

namespace CnLaw.Semantics.PropertyOvercharge

open CnLaw.LawSource CnLaw.LegalModel
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_auxiliary "通用三值证据状态，不是本条法定枚举；具体法律事实及效果由绑定模型决定。"]
inductive Evidence where
  | no
  | unknown
  | yes
  deriving DecidableEq, Repr, Inhabited

@[legal_auxiliary "通用三值合取，不独立判断具体法律事实。"]
def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

@[legal_auxiliary "通用三值析取，不独立判断具体法律事实。"]
def either : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

@[legal_auxiliary "通用三值否定，不独立判断具体法律事实。"]
def negate : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

@[legal_auxiliary "三值合取的纯逻辑性质，与具体规范无关。"]
theorem both_yes_iff (a b : Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取的纯逻辑性质，与具体规范无关。"]
theorem either_yes_iff (a b : Evidence) :
    either a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

/--
The kind identifies the disputed charge component,
not the complete property service invoice.

Duplicate means charging again for the same legally
identified item and period, not merely two instalments.
-/
@[legal_model, legal_action]
inductive ChargeKind where
  | scopeExpansion
  | rateIncrease
  | duplicate
  | ordinary
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "普通收费是非违规类别的对照输入，不是第2条明列行为。"] ChargeKind.ordinary
attribute [legal_auxiliary "证据不足占位，不是第2条明列行为。"] ChargeKind.unknown

/--
The strict interpretation requires collective approval
for a substantive fee adjustment.

The existing-term interpretation additionally distinguishes
implementation of an independently established, lawful
and already effective pricing mechanism from a new
substantive adjustment.

The second interpretation is a review candidate, not an
established exception to Article 278.
-/
@[legal_model, legal_non_action]
inductive AdjustmentReading where
  | strict
  | existingTerm
  deriving DecidableEq, Repr

attribute [legal_auxiliary "作者并列解释的严格口径标签，并非条文明列项；判断本身须绑定法源。"] AdjustmentReading.strict
attribute [legal_auxiliary "作者并列解释的既有条款口径标签，并非条文明列项；判断本身须绑定法源。"] AdjustmentReading.existingTerm

@[legal_model]
structure ChargeFacts where
  kind : ChargeKind := .unknown

  -- Violation of the contract or applicable mandatory
  -- law, regulation or departmental rule.
  contractBreach : Evidence := .unknown
  lawBreach : Evidence := .unknown
  regulationBreach : Evidence := .unknown
  departmentalRuleBreach : Evidence := .unknown

  -- Article 278 interface: lawful collective decision.
  -- No fabricated voting statistics.
  collectiveDecision : Evidence := .unknown

  -- Remaining applicable requirements for adjustment,
  -- including contractual and regulatory requirements.
  otherAdjustmentRequirements : Evidence := .unknown

  -- Independently established lawful implementation of
  -- an existing pricing term, not mere notice or payment.
  existingTermImplementation : Evidence := .unknown
  deriving Repr

@[legal_model]
def breach (f : ChargeFacts) : Evidence :=
  either f.contractBreach
    (either f.lawBreach
      (either f.regulationBreach f.departmentalRuleBreach))

@[legal_model]
def adjustmentAuthority
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  match reading with
  | .strict => f.collectiveDecision
  | .existingTerm =>
      either f.collectiveDecision f.existingTermImplementation

@[legal_model]
def validAdjustment
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  both (negate (breach f))
    (both (adjustmentAuthority reading f)
      f.otherAdjustmentRequirements)

/--
Article 2, paragraph 1: classification of the disputed
charge component.

For an actual rate adjustment, established lack of
required authority or other mandatory requirements
precludes effective adjustment.

An ordinary charge is outside this particular
overcharge classification, not necessarily lawful
under every other rule.
-/
@[legal_model]
def illegalCharge
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  match f.kind with
  | .scopeExpansion => breach f
  | .rateIncrease => negate (validAdjustment reading f)
  | .duplicate => breach f
  | .ordinary => .no
  | .unknown => .unknown

@[legal_model]
structure RemedyFacts where
  -- Outstanding disputed component demanded by provider.
  unpaidDemand : Evidence := .unknown

  -- Owner raises the illegal-charge defence.
  illegalChargeDefenseRaised : Evidence := .unknown

  -- Provider has actually collected the disputed amount.
  collected : Evidence := .unknown

  -- Owner requests return of the collected illegal charge.
  refundRequested : Evidence := .unknown

  -- Independently established illegal amount collected.
  -- Not total property fees or a reverse-engineered amount.
  collectedIllegalFen : Option Nat := none
  deriving Repr

@[legal_model]
def defenseSupport
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) : Evidence :=
  both (illegalCharge reading f)
    (both r.unpaidDemand r.illegalChargeDefenseRaised)

@[legal_model]
def refundSupport
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) : Evidence :=
  both (illegalCharge reading f)
    (both r.collected r.refundRequested)

/--
Quantification is separate from entitlement.
An established refund ground may coexist with an
unestablished amount.

Zero is not a positive collected illegal amount.
An inconsistent zero input does not establish a
quantified award.
-/
@[legal_model]
def refundFen
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) : Option Nat :=
  match refundSupport reading f r with
  | .yes =>
      match r.collectedIllegalFen with
      | some n => if 0 < n then some n else none
      | none => none
  | _ => none

/--
Article 944 interface for a distinct, lawful agreed
charge component.

This does not reimplement collection, reminder,
litigation or arbitration rules.
-/
@[legal_model]
structure OrdinaryFeeFacts where
  lawfulAgreedComponent : Evidence := .unknown
  conformingService : Evidence := .unknown
  onlyNonUseDefense : Evidence := .unknown
  deriving Repr

@[legal_model]
def nonUseDefenseExcluded
    (f : OrdinaryFeeFacts) : Evidence :=
  both f.lawfulAgreedComponent
    (both f.conformingService f.onlyNonUseDefense)

-- =========================================================
-- S1: Scope, increased rates, duplicate charging.
-- =========================================================

theorem breach_iff (f : ChargeFacts) :
    breach f = .yes ↔
      f.contractBreach = .yes ∨
      f.lawBreach = .yes ∨
      f.regulationBreach = .yes ∨
      f.departmentalRuleBreach = .yes := by
  simp only [breach, either_yes_iff]

theorem expansion_rule
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (h : f.kind = .scopeExpansion) :
    illegalCharge reading f = breach f := by
  simp [illegalCharge, h]

theorem duplicate_rule
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (h : f.kind = .duplicate) :
    illegalCharge reading f = breach f := by
  simp [illegalCharge, h]

theorem increase_rule
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (h : f.kind = .rateIncrease) :
    illegalCharge reading f =
      negate (validAdjustment reading f) := by
  simp [illegalCharge, h]

/--
Article 278: an established absence of required
collective approval defeats a substantive adjustment
under the strict reading.
-/
theorem strict_no_collective_decision
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hv : f.collectiveDecision = .no) :
    illegalCharge .strict f = .yes := by
  rw [increase_rule .strict f hk]
  unfold validAdjustment adjustmentAuthority
  rw [hv]
  cases breach f <;>
    cases f.otherAdjustmentRequirements <;> rfl

theorem effective_adjustment_not_illegal
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hv : validAdjustment reading f = .yes) :
    illegalCharge reading f = .no := by
  rw [increase_rule reading f hk, hv]
  rfl

/--
《民法典》第278条与物业服务纠纷司法解释第2条：履行既有合法定价条款是否仍需重新共同决定？
仅讨论提高收费标准、无独立违约或违法事由、其余调价条件满足且未作新共同决定的情形。
若确认属于履行既有合法条款，严格口径与既有条款口径对是否构成擅自提价结论相反。
此为待复核的解释分歧，不是已确认的法律缺陷。
-/
theorem readings_diverge
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hb : breach f = .no)
    (hv : f.collectiveDecision = .no)
    (ho : f.otherAdjustmentRequirements = .yes)
    (he : f.existingTermImplementation = .yes) :
    illegalCharge .strict f = .yes ∧
    illegalCharge .existingTerm f = .no := by
  constructor
  · exact strict_no_collective_decision f hk hv
  · apply effective_adjustment_not_illegal
      .existingTerm f hk
    simp [validAdjustment, adjustmentAuthority,
      hb, hv, ho, he, negate, either, both]

theorem missing_vote_remains_unknown
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hb : breach f = .no)
    (hv : f.collectiveDecision = .unknown)
    (ho : f.otherAdjustmentRequirements = .yes) :
    illegalCharge .strict f = .unknown := by
  simp [illegalCharge, hk, validAdjustment,
    adjustmentAuthority, hb, hv, ho, negate, both]

-- =========================================================
-- S2: Unpaid defence and collected-charge restitution.
-- =========================================================

/--
Representative substantive theorem for Article 2.
The two remedies have distinct factual and procedural
conditions; neither follows from the other alone.
-/
theorem article2_remedies_iff
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) :
    (defenseSupport reading f r = .yes ↔
      illegalCharge reading f = .yes ∧
      r.unpaidDemand = .yes ∧
      r.illegalChargeDefenseRaised = .yes) ∧
    (refundSupport reading f r = .yes ↔
      illegalCharge reading f = .yes ∧
      r.collected = .yes ∧
      r.refundRequested = .yes) := by
  simp [defenseSupport, refundSupport, both_yes_iff]

theorem unpaid_only_no_refund
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (h : r.collected = .no) :
    refundSupport reading f r = .no := by
  unfold refundSupport
  rw [h]
  cases illegalCharge reading f <;>
    cases r.refundRequested <;> rfl

theorem collection_unknown
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (hi : illegalCharge reading f = .yes)
    (hc : r.collected = .unknown)
    (hr : r.refundRequested = .yes) :
    refundSupport reading f r = .unknown := by
  simp [refundSupport, hi, hc, hr, both]

theorem refund_exact_fen
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (n : Nat)
    (hs : refundSupport reading f r = .yes)
    (ha : r.collectedIllegalFen = some n)
    (hp : 0 < n) :
    refundFen reading f r = some n := by
  simp [refundFen, hs, ha, hp]

theorem refund_amount_missing
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (h : r.collectedIllegalFen = none) :
    refundFen reading f r = none := by
  unfold refundFen
  rw [h]
  cases refundSupport reading f r <;> rfl

theorem refund_zero_not_positive_award
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (h : r.collectedIllegalFen = some 0) :
    refundFen reading f r = none := by
  unfold refundFen
  rw [h]
  cases refundSupport reading f r <;> decide

-- =========================================================
-- Cross-article consistency: Articles 278 and 944.
-- =========================================================

theorem art944_non_use_iff (f : OrdinaryFeeFacts) :
    nonUseDefenseExcluded f = .yes ↔
      f.lawfulAgreedComponent = .yes ∧
      f.conformingService = .yes ∧
      f.onlyNonUseDefense = .yes := by
  simp only [nonUseDefenseExcluded, both_yes_iff]

/--
The exclusion of a mere non-use defence for a lawful
component and the defence against a distinct illegal
component are compatible.

Article 944 is not a blanket validation of charges.
-/
theorem art944_compatible_with_article2
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (ordinary : OrdinaryFeeFacts)
    (ho : nonUseDefenseExcluded ordinary = .yes)
    (hi : illegalCharge reading f = .yes)
    (hu : r.unpaidDemand = .yes)
    (hd : r.illegalChargeDefenseRaised = .yes) :
    nonUseDefenseExcluded ordinary = .yes ∧
    defenseSupport reading f r = .yes := by
  exact ⟨ho, by simp [defenseSupport, hi, hu, hd, both]⟩

-- =========================================================
-- Executable scenario fixtures.
-- All examples here are synthetic, not case findings.
-- =========================================================

@[legal_auxiliary "合成有效调价测试输入，不是法定规则或真实案情。"]
def lawfulIncrease : ChargeFacts := {
  kind := .rateIncrease
  contractBreach := .no
  lawBreach := .no
  regulationBreach := .no
  departmentalRuleBreach := .no
  collectiveDecision := .yes
  otherAdjustmentRequirements := .yes
  existingTermImplementation := .no
}

@[legal_auxiliary "合成单变量表决反例的测试输入，不是法定规则。"]
def unauthorizedIncrease : ChargeFacts :=
  { lawfulIncrease with collectiveDecision := .no }

@[legal_auxiliary "合成扩围测试输入，不是法定规则或真实案情。"]
def expandedCharge : ChargeFacts :=
  { lawfulIncrease with
    kind := .scopeExpansion
    contractBreach := .yes }

@[legal_auxiliary "合成重复收费测试输入，不是法定规则或真实案情。"]
def duplicateCharge : ChargeFacts :=
  { expandedCharge with kind := .duplicate }

@[legal_auxiliary "合成未付抗辩测试输入，不是法定规则。"]
def unpaidExample : RemedyFacts := {
  unpaidDemand := .yes
  illegalChargeDefenseRaised := .yes
  collected := .no
  refundRequested := .yes
}

@[legal_auxiliary "合成已付返还测试输入，不是法定规则。"]
def paidExample : RemedyFacts := {
  unpaidDemand := .no
  illegalChargeDefenseRaised := .yes
  collected := .yes
  refundRequested := .yes
  collectedIllegalFen := some 100
}

@[legal_auxiliary "合成正常收费组件测试输入，不是法定规则。"]
def ordinaryExample : OrdinaryFeeFacts := {
  lawfulAgreedComponent := .yes
  conformingService := .yes
  onlyNonUseDefense := .yes
}

-- S1: Three prohibited charging patterns.

example : illegalCharge .strict expandedCharge = .yes := by
  decide

example : illegalCharge .strict duplicateCharge = .yes := by
  decide

example :
    illegalCharge .strict unauthorizedIncrease = .yes := by
  decide

-- Single-variable counterexamples: breach established/no.

example :
    illegalCharge .strict
      { expandedCharge with contractBreach := .no } = .no := by
  decide

example :
    illegalCharge .strict
      { duplicateCharge with contractBreach := .no } = .no := by
  decide

-- Single-variable counterexample: collective approval.

example : illegalCharge .strict lawfulIncrease = .no := by
  decide

-- Collective approval alone does not cure other violations.

example :
    illegalCharge .strict
      { lawfulIncrease with regulationBreach := .yes } =
      .yes := by
  decide

-- A departmental-rule violation is independently sufficient.

example :
    illegalCharge .strict
      { expandedCharge with
        contractBreach := .no
        departmentalRuleBreach := .yes } = .yes := by
  decide

-- Missing evidence is not an established violation.

example :
    illegalCharge .strict
      { expandedCharge with contractBreach := .unknown } =
      .unknown := by
  decide

example :
    illegalCharge .strict
      { lawfulIncrease with collectiveDecision := .unknown } =
      .unknown := by
  decide

example :
    illegalCharge .strict
      { lawfulIncrease with kind := .unknown } = .unknown := by
  decide

-- Parallel interpretation: existing lawful pricing term.

example :
    illegalCharge .strict
      { unauthorizedIncrease with
        existingTermImplementation := .yes } = .yes ∧
    illegalCharge .existingTerm
      { unauthorizedIncrease with
        existingTermImplementation := .yes } = .no := by
  decide

-- Missing existing-term evidence does not establish validity.

example :
    illegalCharge .existingTerm
      { unauthorizedIncrease with
        existingTermImplementation := .unknown } =
      .unknown := by
  decide

-- S2: Unpaid versus paid.

example :
    defenseSupport .strict unauthorizedIncrease unpaidExample =
      .yes := by
  decide

example :
    refundSupport .strict unauthorizedIncrease unpaidExample =
      .no := by
  decide

example :
    defenseSupport .strict unauthorizedIncrease paidExample =
      .no := by
  decide

example :
    refundSupport .strict unauthorizedIncrease paidExample =
      .yes := by
  decide

example :
    refundFen .strict unauthorizedIncrease paidExample =
      some 100 := by
  decide

-- Single-variable change: whether refund was requested.

example :
    refundSupport .strict unauthorizedIncrease
      { paidExample with refundRequested := .no } = .no := by
  decide

-- Missing collection evidence.

example :
    refundSupport .strict unauthorizedIncrease
      { paidExample with collected := .unknown } =
      .unknown := by
  decide

-- Established entitlement, amount not established.

example :
    refundSupport .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := none } = .yes ∧
    refundFen .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := none } = none := by
  decide

-- Exact fen boundaries.

example :
    refundFen .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := some 0 } =
      none := by
  decide

example :
    refundFen .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := some 1 } =
      some 1 := by
  decide

-- Payment alone does not establish unlawful charging.

example :
    refundSupport .strict lawfulIncrease paidExample =
      .no := by
  decide

-- Mixed invoice: lawful base fee plus unlawful component.

example :
    nonUseDefenseExcluded ordinaryExample = .yes ∧
    defenseSupport .strict unauthorizedIncrease unpaidExample =
      .yes := by
  decide

example :
    nonUseDefenseExcluded
      { ordinaryExample with conformingService := .unknown } =
      .unknown := by
  decide

open CnLaw.Interpretation

/-- Only the classification of an apparent increase under an existing term
is compared. Neither candidate establishes that such a term is valid. -/
@[legal_model]
def rateCandidate (mode : AdjustmentReading) : Candidate ChargeFacts where
  id := match mode with
    | .strict => "property-rate-strict"
    | .existingTerm => "property-rate-existing-term"
  provisionId := "property_service_interp:2"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 2 and Civil Code Art. 278: adjustment or execution of a pricing term"
    scopeNote := "Competing readings for review only."
  }
  status := .unverified
  applies := fun f => f.kind = .rateIncrease
  holds := fun f => illegalCharge mode f = .yes

theorem rate_disagreement :
    DisagreeOn (fun f => f.kind = .rateIncrease)
      (rateCandidate .strict).holds (rateCandidate .existingTerm).holds := by
  let f := { unauthorizedIncrease with existingTermImplementation := .yes }
  have h := readings_diverge f rfl rfl rfl rfl rfl
  refine ⟨f, rfl, Or.inl ⟨h.1, ?_⟩⟩
  change ¬ illegalCharge .existingTerm f = .yes
  simp [h.2]

theorem rate_candidates_unverified (mode : AdjustmentReading) :
    (rateCandidate mode).isCurrent = false := by rfl


/-! ## Versioned legal sources and actual model associations

The interpretation has a corpus key but is pending national-library
registration; its identity is not inferred from corpus/manifest.json.
The amendment date 2020-12-23 is the edition, not the effective date
(2021-01-01). Source quotations follow the public corpus paragraphs.
The Civil Code sources retain registered identity cn_03_001, edition
2020-05-28; they are supporting provisions, not duplicate coverage
registrations. The original candidate IDs and provisionId are unchanged;
neither reading candidate is adopted by these associations.
-/

@[legal_source]
def art2DefenseSource : SourceText where
  provision := ⟨.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 2, "1"⟩
  quotation := "物业服务人违反物业服务合同约定或者法律、法规、部门规章规定，擅自扩大收费范围、提高收费标准或者重复收费，业主以违规收费为由提出抗辩的，人民法院应予支持。"

@[legal_source]
def art2RefundSource : SourceText where
  provision := ⟨.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 2, "2"⟩
  quotation := "业主请求物业服务人退还其已经收取的违规费用的，人民法院应予支持。"

@[legal_source]
def art278MajorSource : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 278, "1.9"⟩
  quotation := "（九）有关共有和共同管理权利的其他重大事项。"

@[legal_source]
def art278VotingSource : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 278, "2"⟩
  quotation := "业主共同决定事项，应当由专有部分面积占比三分之二以上的业主且人数占比三分之二以上的业主参与表决。决定前款第六项至第八项规定的事项，应当经参与表决专有部分面积四分之三以上的业主且参与表决人数四分之三以上的业主同意。决定前款其他事项，应当经参与表决专有部分面积过半数的业主且参与表决人数过半数的业主同意。"

@[legal_source]
def art944PaymentSource : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 944, "1"⟩
  quotation := "业主应当按照约定向物业服务人支付物业费。物业服务人已经按照约定和有关规定提供服务的，业主不得以未接受或者无需接受相关物业服务为由拒绝支付物业费。"

/-- The statutory list concerns conduct, not a finding of illegality by itself. -/
def chargeKindReading : Reading SourceText where
  source := art2DefenseSource
  methods := [.literal]
  conclusion := "明列三种收费行为：擅自扩大收费范围、提高收费标准、重复收费。"
  scopeNote := "仅识别争议收费组成部分的行为类别；尚须判断合同或规范违反及救济条件。"
  assumptions := ["ordinary 与 unknown 是对照及未知状态，不是法定明列行为。"]
  externalFacts := ["收费项目、标准、期间与是否对同一项目重复收费。"]

@[legal_model]
def chargeKindBinding : LegalModel (List ChargeKind) where
  reading := chargeKindReading
  expected := [.scopeExpansion, .rateIncrease, .duplicate]

@[legal_model]
def chargeKindMapping : EnumerationMapping chargeKindBinding where
  entries := [("擅自扩大收费范围", [.scopeExpansion]),
    ("提高收费标准", [.rateIncrease]), ("重复收费", [.duplicate])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by exact List.Perm.refl _

/-- Shared vocabulary records only abstract conduct. It has no charging-specific
constructor: scope/rate changes are changes, and charging has demand/collection
aspects. The latter list does not assert that both occurred (nor that either is
lawful); actual collection is assessed separately by RemedyFacts. -/
@[legal_model]
def sharedChargingAction : ChargeKind → List Action
  | .scopeExpansion => [.change]
  | .rateIncrease => [.change]
  | .duplicate => [.request, .receive]
  | .ordinary | .unknown => []

@[legal_model]
def chargingActionBinding : LegalModel (ChargeKind → List Action) where
  reading := chargeKindReading
  expected := sharedChargingAction

/-- Sources of a violation are normative grounds, not actions. They project
onto the four existing independent evidence fields without changing breach. -/
@[legal_model, legal_non_action]
inductive ViolationBasis where
  | contract
  | law
  | regulation
  | departmentalRule
  deriving DecidableEq, Repr

def violationBasisReading : Reading SourceText where
  source := art2DefenseSource
  methods := [.literal]
  conclusion := "物业服务合同约定、法律、法规、部门规章是分别核验的违反依据。"
  scopeNote := "仅表示第2条第1款明列依据，不枚举全部具体法律、法规或部门规章。"
  externalFacts := ["合同内容与有关规范的适用性及实际违反情况。"]

@[legal_model]
def violationBasisBinding : LegalModel (List ViolationBasis) where
  reading := violationBasisReading
  expected := [.contract, .law, .regulation, .departmentalRule]

@[legal_model]
def violationBasisMapping : EnumerationMapping violationBasisBinding where
  entries := [("物业服务合同约定", [.contract]), ("法律", [.law]),
    ("法规", [.regulation]), ("部门规章", [.departmentalRule])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by exact List.Perm.refl _

@[legal_model]
def basisEvidence (f : ChargeFacts) : ViolationBasis → Evidence
  | .contract => f.contractBreach
  | .law => f.lawBreach
  | .regulation => f.regulationBreach
  | .departmentalRule => f.departmentalRuleBreach

@[legal_model]
def basisEvidenceBinding : LegalModel (ChargeFacts → ViolationBasis → Evidence) where
  reading := violationBasisReading
  expected := basisEvidence

@[legal_model]
def breachBinding : LegalModel (ChargeFacts → Evidence) where
  reading := violationBasisReading
  expected := breach

/-- The enumeration is connected to the existing executable violation test,
including negative and unknown evidence, not merely a parallel vocabulary. -/
theorem listed_bases_reconstruct_breach (f : ChargeFacts) :
    violationBasisBinding.expected.foldr
      (fun b acc => either (basisEvidence f b) acc) .no = breach f := by
  change either f.contractBreach
    (either f.lawBreach (either f.regulationBreach
      (either f.departmentalRuleBreach .no))) = breach f
  cases h : f.departmentalRuleBreach <;> simp [breach, h, either]

/-- Both adjustment readings are kept on the original common input domain. -/
def adjustmentModelReading : Reading SourceText where
  source := art2DefenseSource
  methods := [.literal, .systematic]
  conclusion := "区分擅自提价与有效调价；严格口径要求共同决定，既有条款口径另考虑依法成立的既有定价机制的实施。"
  scopeNote := "第278条第1款第9项是重大事项的体系解释依据，不是条文明定全部调价都须重新表决；两候选仍未核验。"
  supporting := [
    { source := art278MajorSource, role := .relatedProvision,
      scopeNote := "共同管理重大事项的类别；实质性调价是否归入该项须复核。" },
    { source := art278VotingSource, role := .companionNorm,
      scopeNote := "依法共同决定的参与及同意条件；接收外部核验结果，不重做票数。" }]
  assumptions := ["三值证据保留未知；共同决定不消除独立违反。",
    "既有条款实施解释只是待复核候选，不从单方通知、付款或条款文字本身推定有效。"]
  externalFacts := ["共同决定是否成立、其余调价条件、既有定价机制是否合法有效及是否仅为实施。"]

@[legal_model]
def adjustmentAuthorityBinding : LegalModel (AdjustmentReading → ChargeFacts → Evidence) where
  reading := adjustmentModelReading
  expected := adjustmentAuthority

@[legal_model]
def validAdjustmentBinding : LegalModel (AdjustmentReading → ChargeFacts → Evidence) where
  reading := adjustmentModelReading
  expected := validAdjustment

/-- Same source and supports, with the classification conclusion stated separately. -/
def classificationReading : Reading SourceText where
  source := art2DefenseSource
  methods := [.literal, .systematic]
  conclusion := "扩围及重复收费核验违反依据；提价核验调价有效性，两种解释并列。"
  scopeNote := "仅针对第2条的争议收费组件；ordinary 不是全面合法性结论，unknown 不推定违规或合法。"
  supporting := adjustmentModelReading.supporting
  assumptions := adjustmentModelReading.assumptions
  externalFacts := adjustmentModelReading.externalFacts ++ violationBasisReading.externalFacts

@[legal_model]
def illegalChargeBinding : LegalModel (AdjustmentReading → ChargeFacts → Evidence) where
  reading := classificationReading
  expected := illegalCharge

def defenseReading : Reading SourceText where
  source := art2DefenseSource
  methods := [.literal, .systematic]
  conclusion := "违规收费且存在未付争议请求、业主提出违规收费抗辩时支持该抗辩。"
  scopeNote := "仅本模型未付收费组件的抗辩，不判普通欠费催缴及其他诉讼请求。"
  supporting := adjustmentModelReading.supporting ++ [
    { source := art944PaymentSource, role := .relatedProvision,
      scopeNote := "正常缴费义务不排除第2条违规收费抗辩。" }]
  externalFacts := ["争议收费的违法性、未付收费请求及抗辩是否提出。"]

@[legal_model]
def defenseBinding : LegalModel (AdjustmentReading → ChargeFacts → RemedyFacts → Evidence) where
  reading := defenseReading
  expected := defenseSupport

def refundReading : Reading SourceText where
  source := art2RefundSource
  methods := [.literal, .systematic]
  conclusion := "已收取的违规费用与业主返还请求分别核验；金额已认定才输出具体正整数分。"
  scopeNote := "仅违规收费组成部分，不推定总付款均违法，也不裁判抵销、时效或执行金额。"
  supporting := [
    { source := art2DefenseSource, role := .companionNorm,
      scopeNote := "第1款提供违规收费的行为与违反依据。" }] ++ adjustmentModelReading.supporting
  assumptions := ["返还依据与具体金额分离；同笔金额不得作为已付和未付重复计入。",
    "精确整数分是模型约定，零分不形成正额给付，不改写返还依据。"]
  externalFacts := ["实际收取及返还请求、独立认定的违规收费金额及金额归属。"]

@[legal_model]
def refundBinding : LegalModel (AdjustmentReading → ChargeFacts → RemedyFacts → Evidence) where
  reading := refundReading
  expected := refundSupport

@[legal_model]
def refundFenBinding : LegalModel (AdjustmentReading → ChargeFacts → RemedyFacts → Option Nat) where
  reading := refundReading
  expected := refundFen

def normalFeeReading : Reading SourceText where
  source := art944PaymentSource
  methods := [.literal, .systematic]
  conclusion := "合法约定收费组件且依法依约提供服务时，仅以未使用或无需服务拒付的抗辩被排除。"
  scopeNote := "仅第944条第1款；不扩展到逾期催缴、仲裁、诉讼及停供规则。"
  supporting := [
    { source := art2DefenseSource, role := .relatedProvision,
      scopeNote := "违规收费组件独立适用第2条抗辩。" }]
  externalFacts := ["正常收费组件是否合法依约、履行服务情况及抗辩是否仅为未使用或无需服务。"]

@[legal_model]
def normalFeeBinding : LegalModel (OrdinaryFeeFacts → Evidence) where
  reading := normalFeeReading
  expected := nonUseDefenseExcluded

/-- The proposition is the existing representative theorem's statement,
not its proof body or a second registration of Article 2. -/
@[legal_model]
def remediesStatementBinding : LegalModel Prop where
  reading := { defenseReading with
    conclusion := "未付抗辩与已收返还的成立条件分别具备；一个救济不当然推出另一个。"
    supporting := defenseReading.supporting ++ [
      { source := art2RefundSource, role := .companionNorm,
        scopeNote := "同条第2款独立规定已收违规费用返还请求。" }] }
  expected := ∀ (mode : AdjustmentReading) (f : ChargeFacts) (r : RemedyFacts),
    (defenseSupport mode f r = .yes ↔
      illegalCharge mode f = .yes ∧ r.unpaidDemand = .yes ∧
      r.illegalChargeDefenseRaised = .yes) ∧
    (refundSupport mode f r = .yes ↔
      illegalCharge mode f = .yes ∧ r.collected = .yes ∧
      r.refundRequested = .yes)

example : remediesStatementBinding.expected := article2_remedies_iff

@[legal_model]
def rateCandidateBinding : LegalModel (AdjustmentReading → Candidate ChargeFacts) where
  reading := adjustmentModelReading
  expected := rateCandidate

/-- Two distinct review questions about the same rate candidates. The
first is divergence on the common rate-increase domain; the second records,
for each reading, whether it is excluded from the current rule set.
Neither proposition establishes that a candidate is legally adopted, and
neither is defined by the truth of the other. The fields retain the actual
propositions, not proof witnesses or a renamed alias for Prop. -/
@[legal_model]
structure RateReview where
  disagreement : Prop
  candidateNotCurrent : AdjustmentReading → Prop

/-- One source-bound review of the rate candidates, with independently
inspectable projections for divergence and current-rule-set status. -/
@[legal_model]
def rateReviewBinding : LegalModel RateReview where
  reading := { adjustmentModelReading with
    conclusion := "在同一提价事实域并列核验两种候选的分类分歧，以及各候选是否未进入现行规则集；二者分别判断，不以分歧推定采纳或排除。" }
  expected := {
    disagreement := DisagreeOn (fun f => f.kind = .rateIncrease)
      (rateCandidate .strict).holds (rateCandidate .existingTerm).holds
    candidateNotCurrent := fun mode => (rateCandidate mode).isCurrent = false }

/-- Exactly the former divergence proposition on the entire original domain. -/
theorem rate_review_disagreement_projection :
    rateReviewBinding.expected.disagreement =
      DisagreeOn (fun f => f.kind = .rateIncrease)
        (rateCandidate .strict).holds (rateCandidate .existingTerm).holds := rfl

/-- Pointwise preservation of the former status judgment for every reading. -/
theorem rate_review_status_projection (mode : AdjustmentReading) :
    rateReviewBinding.expected.candidateNotCurrent mode =
      ((rateCandidate mode).isCurrent = false) := rfl

/-- Quantifying the status projection recovers the former status proposition. -/
theorem rate_review_all_status_projection :
    (∀ mode : AdjustmentReading, rateReviewBinding.expected.candidateNotCurrent mode) =
      (∀ mode : AdjustmentReading, (rateCandidate mode).isCurrent = false) := rfl

example : rateReviewBinding.expected.disagreement := rate_disagreement

example : ∀ mode : AdjustmentReading, rateReviewBinding.expected.candidateNotCurrent mode :=
  rate_candidates_unverified

-- A divergence witness is compatible with both candidates remaining unverified.
-- The candidate propositions still disagree on the same facts, independently
-- of current-rule-set eligibility; neither status is inferred from divergence.
example :
    (rateCandidateBinding.expected .strict).holds
      { unauthorizedIncrease with existingTermImplementation := .yes } ∧
    ¬ (rateCandidateBinding.expected .existingTerm).holds
      { unauthorizedIncrease with existingTermImplementation := .yes } ∧
    rateReviewBinding.expected.candidateNotCurrent .strict ∧
    rateReviewBinding.expected.candidateNotCurrent .existingTerm := by
  let f := { unauthorizedIncrease with existingTermImplementation := .yes }
  have h := readings_diverge f rfl rfl rfl rfl rfl
  change illegalCharge .strict f = .yes ∧
    (¬ illegalCharge .existingTerm f = .yes) ∧
    rateReviewBinding.expected.candidateNotCurrent .strict ∧
    rateReviewBinding.expected.candidateNotCurrent .existingTerm
  exact ⟨h.1, by simp [h.2], rate_candidates_unverified .strict,
    rate_candidates_unverified .existingTerm⟩

-- The exact legal bindings retain both candidate outcomes and identifiers.
example : illegalChargeBinding.expected .strict unauthorizedIncrease = .yes := by decide
example : illegalChargeBinding.expected .strict lawfulIncrease = .no := by decide
example : defenseBinding.expected .strict unauthorizedIncrease unpaidExample = .yes := by decide
example : refundBinding.expected .strict unauthorizedIncrease paidExample = .yes := by decide
example : refundFenBinding.expected .strict unauthorizedIncrease paidExample = some 100 := by decide
example : normalFeeBinding.expected ordinaryExample = .yes := by decide
example : (rateCandidateBinding.expected .strict).id = "property-rate-strict" := by decide
example : (rateCandidateBinding.expected .existingTerm).id = "property-rate-existing-term" := by decide
example : chargeKindMapping.decode "重复收费" = some [.duplicate] := by decide
example : violationBasisMapping.decode "部门规章" = some [.departmentalRule] := by decide
example : chargeKindMapping.decode "普通收费" = none := by decide
example : violationBasisMapping.decode "管理规约" = none := by decide

end CnLaw.Semantics.PropertyOvercharge
