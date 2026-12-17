import Std
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes

/-!
# PropertyPrepayment

《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》
第3条，法释〔2020〕17号修正，2021-01-01施行。

Source:
https://www.court.gov.cn/zixun/xiangqing/282621.html

Associated Civil Code provisions: Articles 944, 948, 949, 950.
https://ipc.court.gov.cn/zh-cn/news/view-371.html

S1: termination, owner request and actual advance payment.
S2: service-period partition, actual performance and the
distinction between unlawful retention and lawful transition.

Amounts are externally established integer fen.
No daily rate or duration-based monetary allocation is inferred.

None denotes unresolved evidence or invalid settlement input.
Some 0 denotes no positive refund under the selected rule,
not a comprehensive rejection of all possible legal remedies.
-/

namespace CnLaw.Semantics.PropertyPrepayment

open CnLaw CnLaw.LawSource CnLaw.Interpretation

/-- Relative position of a nonempty half-open interval. -/
@[legal_model, legal_non_action]
inductive Phase where
  | before
  | after
  deriving DecidableEq, Repr

-- The earlier interval is the modeled complement, not a separately listed
-- statutory item. Its legal scope remains subject to the two earlier readings.
attribute [legal_auxiliary "终止前是半开区间划分的互补技术状态，并非法条正面明列的时间项；不排除原终止前返还解释"] Phase.before

/--
Effective termination and the owner's refund request are
externally established facts, not inferred from expiry alone.
-/
@[legal_model]
structure Context where
  ended : Option Bool
  ownerClaim : Option Bool
  terminationDay : Option Nat
  deriving DecidableEq, Repr

/--
Each segment has externally established advance-payment allocation.

bar949:
  Whether Article 949 bars post-termination fees.

eligible950:
  Preliminary Article 950 fee eligibility supplied by the
  corresponding model or legal fact-finder, before applying
  the Article 949 bar.

Neither field is inferred from continued physical occupation.
-/
@[legal_model]
structure Segment where
  startDay : Nat
  endDay : Nat
  advanceFen : Option Nat
  provided : Option Bool
  bar949 : Option Bool
  eligible950 : Option Bool
  deriving DecidableEq, Repr

/--
Intervals use [startDay, endDay).

A segment crossing termination must be split.
Empty and reversed intervals are invalid.
-/
@[legal_model]
def classify (s e t : Nat) : Option Phase :=
  if s < e then
    if e ≤ t then some .before
    else if t ≤ s then some .after
    else none
  else none

/-- Evidence gate; missing evidence is not established falsity. -/
@[legal_model]
def gate (fact : Option Bool) (result : Option Nat) :
    Option Nat :=
  match fact with
  | some true => result
  | some false => some 0
  | none => none

@[legal_model]
abbrev SegmentRule := Phase → Segment → Option Nat

/--
Common evidential and accounting interface.

A confirmed zero advance cannot generate a refund.
Otherwise, the relevant interval must be established.
-/
@[legal_model]
def run (c : Context) (s : Segment)
    (rule : SegmentRule) : Option Nat :=
  gate c.ended
    (gate c.ownerClaim
      (if s.advanceFen = some 0 then some 0
       else
         match c.terminationDay with
         | none => none
         | some t =>
           match classify s.startDay s.endDay t with
           | none => none
           | some p => rule p s))

/--
Literal Article 3 rule.

The factual question is whether service was provided for
the allocated period, not whether an individual owner
personally used the service.
-/
@[legal_model]
def literalSlice : SegmentRule :=
  fun _ s =>
    match s.provided with
    | some true => some 0
    | some false => s.advanceFen
    | none => none

@[legal_model]
def literalRefund (c : Context) (s : Segment) :
    Option Nat :=
  run c s literalSlice

/--
Systematic candidate interpretation:

If Article 949 independently establishes a post-termination
fee bar, advance payment should not defeat that protection.

This is an open interpretive candidate, not an assertion
that Article 949 expressly provides a refund cause of action.
-/
@[legal_model]
def integratedSlice : SegmentRule :=
  fun p s =>
    match p with
    | .before => literalSlice .before s
    | .after =>
      match s.bar949 with
      | some true => s.advanceFen
      | some false => literalSlice .after s
      | none =>
        match s.provided with
        | some false => s.advanceFen
        | _ => none

@[legal_model]
def integratedRefund (c : Context) (s : Segment) :
    Option Nat :=
  run c s integratedSlice

/--
Alternative prospective interpretation:

Article 3 directly settles the post-termination period.
An unserved pre-termination segment is reserved for review,
rather than automatically rejected or awarded.
-/
@[legal_model]
def prospectiveSlice : SegmentRule :=
  fun p s =>
    match p with
    | .after => literalSlice .after s
    | .before =>
      match s.provided with
      | some true => some 0
      | _ => none

@[legal_model]
def prospectiveRefund (c : Context) (s : Segment) :
    Option Nat :=
  run c s prospectiveSlice

/--
Interface-level consistency check only.

Article 949's confirmed prohibition prevails over preliminary
Article 950 eligibility. No Article 950 eligibility test is
reimplemented here.
-/
@[legal_model]
def netTransitionEligibility
    (bar eligible : Option Bool) : Option Bool :=
  match bar, eligible with
  | some true, _ => some false
  | some false, e => e
  | none, some false => some false
  | none, _ => none

/-- Missing settlement amounts propagate to the total. -/
@[legal_model]
def combine (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/--
Two adjacent segments may be settled together only if their
allocated advances reconcile with the externally established
total.

No overlap, empty segment, gap or invented rate is accepted.
This is an accounting interface, not a new statutory condition.
-/
@[legal_model]
def splitRefund (c : Context) (a b : Segment)
    (totalFen : Nat) (rule : SegmentRule) : Option Nat :=
  if a.startDay < a.endDay ∧
     a.endDay = b.startDay ∧
     b.startDay < b.endDay then
    match a.advanceFen, b.advanceFen with
    | some x, some y =>
      if x + y = totalFen then
        combine (run c a rule) (run c b rule)
      else none
    | _, _ => none
  else none

/-! ## Versioned sources and actual Article 3 model bindings -/

/-- The corpus key is confirmed, but a national-library registration number
has not been established. It is intentionally a pending law identity. -/
@[legal_source]
def art3Source : SourceText :=
  { provision := ⟨.pending "property_service_interp"
      "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释",
      "2020-12-23", .ordinary 3, "1"⟩
    quotation := "物业服务合同的权利义务终止后，业主请求物业服务人退还已经预收，但尚未提供物业服务期间的物业费的，人民法院应予支持。" }

@[legal_source]
def art944Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 944, "1"⟩
    quotation := "业主应当按照约定向物业服务人支付物业费。物业服务人已经按照约定和有关规定提供服务的，业主不得以未接受或者无需接受相关物业服务为由拒绝支付物业费。" }

@[legal_source]
def art948Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 948, "1"⟩
    quotation := "物业服务期限届满后，业主没有依法作出续聘或者另聘物业服务人的决定，物业服务人继续提供物业服务的，原物业服务合同继续有效，但是服务期限为不定期。" }

@[legal_source]
def art949DutySource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 949, "1"⟩
    quotation := "物业服务合同终止的，原物业服务人应当在约定期限或者合理期限内退出物业服务区域，将物业服务用房、相关设施、物业服务所必需的相关资料等交还给业主委员会、决定自行管理的业主或者其指定的人，配合新物业服务人做好交接工作，并如实告知物业的使用和管理状况。" }

@[legal_source]
def art949BarSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 949, "2"⟩
    quotation := "原物业服务人违反前款规定的，不得请求业主支付物业服务合同终止后的物业费；造成业主损失的，应当赔偿损失。" }

@[legal_source]
def art950Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 950, "1"⟩
    quotation := "物业服务合同终止后，在业主或者业主大会选聘的新物业服务人或者决定自行管理的业主接管之前，原物业服务人应当继续处理物业服务事项，并可以请求业主支付该期间的物业费。" }

/-- The source expressly uses the post-termination marker. Half-open intervals
and the complementary earlier phase are modeling choices, not a statutory list. -/
def phaseReading : Reading SourceText :=
  { source := art3Source
    methods := [.literal, .systematic]
    conclusion := "以合同有效终止时点区分终止后期间；跨界区间不得直接归为某一侧。"
    scopeNote := "2020年修正第3条，2021-01-01施行；不决定终止前未服务费用能否返还。"
    assumptions := ["采用非空半开区间；终止时点作为右侧区间起点，跨界需分段。日内时点未由本模块推定。"]
    externalFacts := ["有效终止时点及各服务区间边界由外部核定。"] }

@[legal_model]
def phaseBinding : LegalModel (Nat → Nat → Nat → Option Phase) :=
  { reading := phaseReading, expected := classify }

/-- Only the positive source term is mapped. Phase.before is deliberately not
included: it is the complementary interval of the original implementation. -/
@[legal_model]
def postPhaseBinding : LegalModel (List Phase) :=
  { reading := phaseReading, expected := [.after] }

@[legal_model]
def postPhaseMapping : LegalModel.EnumerationMapping postPhaseBinding :=
  { entries := [("终止后", [.after])]
    termsPresent := by decide
    distinctTerms := by simp
    distinctValues := by simp
    complete := List.Perm.refl _ }

/-- The direct Article 3 rule concerns actual provision of service, not an
owner's personal use. Expiry is not proof of effective termination. -/
def literalRefundReading : Reading SourceText :=
  { source := art3Source
    methods := [.literal]
    conclusion := "合同权利义务终止、业主请求返还且已预收时，尚未提供服务区间的已分配预收金额应返还。已服务区间不直接产生本条正额返还。"
    scopeNote := "仅第3条直接返还路径；终止前未服务范围仍保留原解释分歧。不是对其他请求权的否定。"
    supporting := [
      ⟨art944Source, .relatedProvision, "已依约依法提供服务与业主个人是否使用服务不同；不复建催缴。"⟩,
      ⟨art948Source, .relatedProvision, "届满后可能继续有效，不将届满推定为终止。"⟩]
    assumptions := ["整数分为已确定的预收金额，零表示本路径无正额返还，none保留未知；不推定费率。"]
    externalFacts := ["合同是否有效终止、业主是否请求返还、终止及区间边界、实际服务、该段实际预收与分配金额。"] }

@[legal_model]
def literalRefundBinding : LegalModel (Context → Segment → Option Nat) :=
  { reading := literalRefundReading, expected := literalRefund }

/-- Bind the actual intermediate evidence gate as well as the rule runner;
these are the original evidence/amount conventions, not extra statutory tests. -/
def refundEvidenceReading : Reading SourceText :=
  { literalRefundReading with
    conclusion := "已确认未终止或未提出请求时不产生本路径正额返还；证据未知保留待核；已确认零预收无需推算期间。"
    assumptions := ["证据门控与区间核验是模型计算约定；未知不等于否定。",
      "有非零或未知预收额时需要已确认终止时点与非跨界区间；不增设实体法要件。"] }

@[legal_model]
def evidenceGateBinding : LegalModel (Option Bool → Option Nat → Option Nat) :=
  { reading := refundEvidenceReading, expected := gate }

@[legal_model]
def refundRunBinding : LegalModel (Context → Segment → SegmentRule → Option Nat) :=
  { reading := refundEvidenceReading, expected := run }

/-- The competing systematic reading is not an authoritative restitution rule. -/
def integratedRefundReading : Reading SourceText :=
  { literalRefundReading with
    methods := [.systematic, .purposive]
    conclusion := "候选解释：终止后第949条收费阻却成立时，即使已经实际服务，也返还对应预收额；与文义路径并列。"
    scopeNote := "未核候选，不把第949条请求权阻却等同于明文返还请求权；未服务时仍可直接适用第3条。"
    supporting := literalRefundReading.supporting ++ [
      ⟨art949DutySource, .companionNorm, "退出移交义务是否违反由外部认定，不重建各项义务。"⟩,
      ⟨art949BarSource, .companionNorm, "第949条明文为收费阻却与损失赔偿；预收返还扩展是解释候选。"⟩,
      ⟨art950Source, .companionNorm, "正常接管前继续服务的收费资格由外部输入。"⟩]
    externalFacts := literalRefundReading.externalFacts ++ ["第949条阻却与第950条初步资格由相应模型或事实认定提供。"] }

@[legal_model]
def integratedRefundBinding : LegalModel (Context → Segment → Option Nat) :=
  { reading := integratedRefundReading, expected := integratedRefund }

/-- Narrower temporal scope remains open, not a denial of other remedies. -/
def prospectiveRefundReading : Reading SourceText :=
  { literalRefundReading with
    methods := [.systematic]
    conclusion := "候选解释：第3条直接清算终止后未服务的预收金额；终止前未服务部分保留待核。"
    scopeNote := "终止前区间与原广义文义候选并列；不认定终止前费用不可返还。" }

@[legal_model]
def prospectiveRefundBinding : LegalModel (Context → Segment → Option Nat) :=
  { reading := prospectiveRefundReading, expected := prospectiveRefund }

/-- The three independently evaluated answers to the same segment question.
Field names identify interpretations, not a statutory enumeration or an adopted
reading. Unknown and zero remain distinct in each field. -/
@[legal_model]
structure SliceOutcomes where
  literal : Option Nat
  integrated : Option Nat
  prospective : Option Nat

/-- One source-bound comparison on the same phase and evidence; none of the
original rules is rewritten or chosen as a default for another. -/
@[legal_model]
def sliceAlternativesBinding : LegalModel (Phase → Segment → SliceOutcomes) :=
  { reading := { integratedRefundReading with
      methods := [.literal, .systematic, .purposive]
      conclusion := "对同一服务区间并列计算第3条文义返还、第949条体系解释候选和终止前范围限缩候选。"
      scopeNote := "三种实际区间判断独立保留；第949条收费阻却并非明文预收返还请求权，终止前未服务在限缩路径仍待核；不采纳任何待核解释。" }
    expected := fun p s =>
      { literal := literalSlice p s
        integrated := integratedSlice p s
        prospective := prospectiveSlice p s } }

theorem slice_literal_projection (p : Phase) (s : Segment) :
    (sliceAlternativesBinding.expected p s).literal = literalSlice p s := rfl

theorem slice_integrated_projection (p : Phase) (s : Segment) :
    (sliceAlternativesBinding.expected p s).integrated = integratedSlice p s := rfl

theorem slice_prospective_projection (p : Phase) (s : Segment) :
    (sliceAlternativesBinding.expected p s).prospective = prospectiveSlice p s := rfl

-- The grouped slice projections can also be passed to the original evidence
-- gate and accounting interface for every input, including unknown evidence.
theorem slice_refund_projections (c : Context) (s : Segment) :
    run c s (fun p seg => (sliceAlternativesBinding.expected p seg).literal) = literalRefund c s ∧
    run c s (fun p seg => (sliceAlternativesBinding.expected p seg).integrated) = integratedRefund c s ∧
    run c s (fun p seg => (sliceAlternativesBinding.expected p seg).prospective) = prospectiveRefund c s :=
  ⟨rfl, rfl, rfl⟩

theorem slice_split_projections (c : Context) (a b : Segment) (total : Nat) :
    splitRefund c a b total (fun p seg => (sliceAlternativesBinding.expected p seg).literal) =
      splitRefund c a b total literalSlice ∧
    splitRefund c a b total (fun p seg => (sliceAlternativesBinding.expected p seg).integrated) =
      splitRefund c a b total integratedSlice ∧
    splitRefund c a b total (fun p seg => (sliceAlternativesBinding.expected p seg).prospective) =
      splitRefund c a b total prospectiveSlice :=
  ⟨rfl, rfl, rfl⟩

/-- Only the interface effect of Articles 949 and 950 is modeled here. -/
def transitionReading : Reading SourceText :=
  { source := art949BarSource
    methods := [.systematic]
    conclusion := "已确认的第949条收费阻却优先于第950条初步资格；未确认阻却不视为合规交接。"
    scopeNote := "仅终止后物业费资格联动，不重作第950条资格、不计算损害赔偿或费率。"
    supporting := [
      ⟨art949DutySource, .companionNorm, "前款退出移交义务的事实由外部认定。"⟩,
      ⟨art950Source, .companionNorm, "接管前继续服务的初步收费资格。"⟩,
      ⟨art3Source, .relatedProvision, "区分收费请求资格与未服务预收返还路径。"⟩]
    externalFacts := ["第949条阻却是否成立及第950条初步收费资格。"] }

@[legal_model]
def transitionBinding : LegalModel (Option Bool → Option Bool → Option Bool) :=
  { reading := transitionReading, expected := netTransitionEligibility }

/-- Settlement is an exact accounting operation on externally allocated
amounts, not an additional rule requiring a statutory two-segment format. -/
def splitReading : Reading SourceText :=
  { literalRefundReading with
    conclusion := "已服务和未服务期间分别按实际分配的预收额评价，合法相邻分段的结果可精确合计。"
    scopeNote := "仅原有两段结算接口；重叠、间隙、空段、金额不守恒或未决金额均不自动结算。"
    assumptions := ["非空相邻半开区间，分配额之和等于外部总预收额；精确整数分。",
      "两段接口是计算约定，并非法条限定分段数；不按天数分摊或虚构日费率。"] }

@[legal_model]
def combineBinding : LegalModel (Option Nat → Option Nat → Option Nat) :=
  { reading := splitReading, expected := combine }

@[legal_model]
def splitRefundBinding : LegalModel (Context → Segment → Segment → Nat → SegmentRule → Option Nat) :=
  { reading := splitReading, expected := splitRefund }

/-! ## Universal interval-boundary theorems -/

theorem phase_before (s e t : Nat)
    (hne : s < e) (h : e ≤ t) :
    classify s e t = some .before := by
  simp [classify, hne, h]

theorem phase_after (s e t : Nat)
    (hne : s < e) (h : t ≤ s) :
    classify s e t = some .after := by
  have hn : ¬ e ≤ t :=
    Nat.not_le_of_lt (Nat.lt_of_le_of_lt h hne)
  simp [classify, hne, hn, h]

theorem phase_crossing (s e t : Nat)
    (h1 : s < t) (h2 : t < e) :
    classify s e t = none := by
  have hne : s < e := Nat.lt_trans h1 h2
  simp [classify, hne,
    Nat.not_le_of_lt h2, Nat.not_le_of_lt h1]

theorem phase_invalid (s e t : Nat)
    (h : e ≤ s) :
    classify s e t = none := by
  simp [classify, Nat.not_lt_of_ge h]

/-! ## S1: termination, request and payment evidence -/

theorem art3_not_terminated
    (c : Context) (s : Segment)
    (h : c.ended = some false) :
    literalRefund c s = some 0 := by
  simp [literalRefund, run, gate, h]

theorem art3_missing_termination
    (c : Context) (s : Segment)
    (h : c.ended = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, h]

theorem art3_no_owner_claim
    (c : Context) (s : Segment)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some false) :
    literalRefund c s = some 0 := by
  simp [literalRefund, run, gate, he, hq]

theorem art3_missing_owner_claim
    (c : Context) (s : Segment)
    (he : c.ended = some true)
    (hq : c.ownerClaim = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, he, hq]

theorem art3_no_advance
    (c : Context) (s : Segment)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ha : s.advanceFen = some 0) :
    literalRefund c s = some 0 := by
  simp [literalRefund, run, gate, he, hq, ha]

/--
Reusable evaluation lemma: positive allocated payment,
established context and established segment.
-/
theorem run_known
    (c : Context) (s : Segment)
    (rule : SegmentRule) (t : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (ha : s.advanceFen ≠ some 0) :
    run c s rule = rule p s := by
  simp [run, gate, he, hq, ht, hp, ha]

/--
Representative Article 3 theorem.

For every positive amount of established advance payment,
termination plus an owner's refund claim and established
non-performance yields exactly the allocated advance.
-/
theorem art3_unserved_refund
    (c : Context) (s : Segment)
    (t n : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (hs : s.provided = some false)
    (ha : s.advanceFen = some (Nat.succ n)) :
    literalRefund c s = some (Nat.succ n) := by
  simp [literalRefund, run, gate, literalSlice,
    he, hq, ht, hp, hs, ha]

theorem art3_missing_advance
    (c : Context) (s : Segment)
    (t : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (hs : s.provided = some false)
    (ha : s.advanceFen = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, literalSlice,
    he, hq, ht, hp, hs, ha]

theorem art3_missing_service
    (c : Context) (s : Segment)
    (t n : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (ha : s.advanceFen = some (Nat.succ n))
    (hs : s.provided = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, literalSlice,
    he, hq, ht, hp, ha, hs]

theorem art3_missing_termination_day
    (c : Context) (s : Segment)
    (n : Nat)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = none)
    (ha : s.advanceFen = some (Nat.succ n)) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, he, hq, ht, ha]

theorem art3_served_no_literal_refund
    (c : Context) (s : Segment)
    (t : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (hs : s.provided = some true) :
    literalRefund c s = some 0 := by
  by_cases ha : s.advanceFen = some 0
  · simp [literalRefund, run, gate, he, hq, ha]
  · simp [literalRefund, run, gate, literalSlice,
      he, hq, ht, hp, hs, ha]

/-! ## S2: Article 949/950 consistency and open interpretations -/

theorem art949_bar_prevails
    (eligible : Option Bool) :
    netTransitionEligibility (some true) eligible =
      some false := by
  cases eligible <;> rfl

theorem art950_no_bar_preserves_input
    (eligible : Option Bool) :
    netTransitionEligibility (some false) eligible =
      eligible := by
  cases eligible <;> rfl

theorem transition_missing_bar :
    netTransitionEligibility none (some true) =
      none := rfl

/--
Normal transition and actual service are consistent with
both refund interpretations.

Article 950 eligibility is an external premise, not a
conclusion derived by this module.
-/
theorem art950_normal_transition_no_refund
    (c : Context) (s : Segment)
    (t n : Nat)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some .after)
    (ha : s.advanceFen = some (Nat.succ n))
    (hs : s.provided = some true)
    (hb : s.bar949 = some false)
    (hf : s.eligible950 = some true) :
    literalRefund c s = some 0 ∧
    integratedRefund c s = some 0 ∧
    netTransitionEligibility s.bar949 s.eligible950 =
      some true := by
  simp [literalRefund, integratedRefund, run, gate,
    literalSlice, integratedSlice,
    netTransitionEligibility,
    he, hq, ht, hp, ha, hs, hb, hf]

/--
Open interpretive difference:
actual performance plus a confirmed Article 949 fee bar.

The literal Article 3 route gives no positive refund;
the systematic candidate returns the allocated advance.
-/
theorem art949_prepaid_served_disagreement
    (c : Context) (s : Segment)
    (t n : Nat)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some .after)
    (ha : s.advanceFen = some (Nat.succ n))
    (hs : s.provided = some true)
    (hb : s.bar949 = some true) :
    literalRefund c s = some 0 ∧
    integratedRefund c s = some (Nat.succ n) := by
  simp [literalRefund, integratedRefund, run, gate,
    literalSlice, integratedSlice,
    he, hq, ht, hp, ha, hs, hb]

/--
Where non-performance itself is established, Article 3
does not depend on resolving the Article 949 question.
-/
theorem art3_unserved_independent_of_949
    (s : Segment)
    (hs : s.provided = some false) :
    integratedSlice .after s =
      literalSlice .after s := by
  cases hb : s.bar949 with
  | none =>
    simp [integratedSlice, literalSlice, hb, hs]
  | some b =>
    cases b <;>
      simp [integratedSlice, literalSlice, hb, hs]

theorem art949_missing_bar_requires_review
    (s : Segment)
    (hs : s.provided = some true)
    (hb : s.bar949 = none) :
    integratedSlice .after s = none := by
  simp [integratedSlice, hs, hb]

/--
The temporal-scope question is kept separate from the
post-termination Article 949 dispute.
-/
theorem earlier_unserved_scope_disagreement
    (s : Segment) (n : Nat)
    (hs : s.provided = some false)
    (ha : s.advanceFen = some (Nat.succ n)) :
    literalSlice .before s = some (Nat.succ n) ∧
    prospectiveSlice .before s = none := by
  simp [literalSlice, prospectiveSlice, hs, ha]

/-! ## Settlement consistency -/

theorem combine_known (a b : Nat) :
    combine (some a) (some b) = some (a + b) :=
  rfl

theorem combine_missing_left (b : Option Nat) :
    combine none b = none := by
  cases b <;> rfl

theorem combine_missing_right (a : Option Nat) :
    combine a none = none := by
  cases a <;> rfl

theorem split_reconciled
    (c : Context) (a b : Segment)
    (x y total : Nat) (rule : SegmentRule)
    (h1 : a.startDay < a.endDay)
    (h2 : a.endDay = b.startDay)
    (h3 : b.startDay < b.endDay)
    (ha : a.advanceFen = some x)
    (hb : b.advanceFen = some y)
    (ht : x + y = total) :
    splitRefund c a b total rule =
      combine (run c a rule) (run c b rule) := by
  rw [splitRefund, ite_eq_left ⟨h1, h2, h3⟩, ha, hb]
  simp [ht]

theorem split_invalid_partition
    (c : Context) (a b : Segment)
    (total : Nat) (rule : SegmentRule)
    (h : ¬ (a.startDay < a.endDay ∧
      a.endDay = b.startDay ∧
      b.startDay < b.endDay)) :
    splitRefund c a b total rule = none := by
  simp [splitRefund, h]

theorem split_unreconciled
    (c : Context) (a b : Segment)
    (x y total : Nat) (rule : SegmentRule)
    (h1 : a.startDay < a.endDay)
    (h2 : a.endDay = b.startDay)
    (h3 : b.startDay < b.endDay)
    (ha : a.advanceFen = some x)
    (hb : b.advanceFen = some y)
    (ht : x + y ≠ total) :
    splitRefund c a b total rule = none := by
  rw [splitRefund, ite_eq_left ⟨h1, h2, h3⟩, ha, hb]
  simp [ht]

/-! ## Shared interpretation metadata -/

@[legal_model]
abbrev Case := Context × Segment

@[legal_model]
def phaseDomain (p : Phase) (x : Case) : Prop :=
  x.1.ended = some true ∧
  x.1.ownerClaim = some true ∧
  ∃ t : Nat,
    x.1.terminationDay = some t ∧
    classify x.2.startDay x.2.endDay t = some p

@[legal_model]
def positiveRefund (rule : SegmentRule) (x : Case) : Prop :=
  ∃ n : Nat, run x.1 x.2 rule = some (Nat.succ n)

@[legal_auxiliary "既有候选解释的法源类别、文号、生效日及范围元数据；不是独立实体判断"]
def article3Basis : CnLaw.Interpretation.AuthorityBasis :=
  {
    kind := .judicialInterpretation
    sourceTitle :=
      "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释"
    documentNumber := "法释〔2020〕17号"
    effectiveDate := some 20210101
    scopeNote := "第3条；2020年修正版本"
  }

@[legal_model]
def literalPostCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-literal-post"
    provisionId := "property_service_interp:3"
    methods := [.literal]
    basis := article3Basis
    status := .unverified
    applies := phaseDomain .after
    holds := positiveRefund literalSlice
  }

@[legal_model]
def integratedPostCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-systematic-949"
    provisionId := "property_service_interp:3"
    methods := [.systematic, .purposive]
    basis := { article3Basis with scopeNote := "第3条与民法典第949条第2款的体系解释候选" }
    status := .unverified
    applies := phaseDomain .after
    holds := positiveRefund integratedSlice
  }

@[legal_model]
def literalEarlierCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-earlier-literal"
    provisionId := "property_service_interp:3"
    methods := [.literal]
    basis := article3Basis
    status := .unverified
    applies := phaseDomain .before
    holds := positiveRefund literalSlice
  }

@[legal_model]
def prospectiveEarlierCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-earlier-prospective"
    provisionId := "property_service_interp:3"
    methods := [.systematic]
    basis := article3Basis
    status := .unverified
    applies := phaseDomain .before
    holds := positiveRefund prospectiveSlice
  }

/-! ## Source-bound candidate values (not adoption decisions) -/

@[legal_model]
def refundQuestionBinding : LegalModel ((Phase → Case → Prop) × (SegmentRule → Case → Prop)) :=
  { reading := { literalRefundReading with
      conclusion := "在共同终止及请求、已确定区间的适用域内比较原路径能否直接证成正额返还。"
      scopeNote := "比较的是正额返还命题，不把待核路径解释为所有救济均不成立。" }
    expected := (phaseDomain, positiveRefund) }

/-- Four actual candidates retained together by temporal scope and method.
This record preserves the full Candidate values, including IDs, bases,
statuses, applicability predicates and positive-refund propositions. -/
@[legal_model]
structure RefundCandidates where
  literalPost : Candidate Case
  integratedPost : Candidate Case
  literalEarlier : Candidate Case
  prospectiveEarlier : Candidate Case

@[legal_model]
def refundCandidatesBinding : LegalModel RefundCandidates :=
  { reading := { integratedRefundReading with
      methods := [.literal, .systematic, .purposive]
      conclusion := "终止后并列文义及第949条体系候选；终止前并列广义文义及限缩候选。广义文义也审查此前未提供服务区间的预收款；限缩候选保留待核。"
      scopeNote := "四个原Candidate均为unverified；共同适用域、正额返还问题与解释分歧不变。第949条收费阻却不得直接视为明文返还请求权，终止前范围亦未经核定。" }
    expected :=
      { literalPost := literalPostCandidate
        integratedPost := integratedPostCandidate
        literalEarlier := literalEarlierCandidate
        prospectiveEarlier := prospectiveEarlierCandidate } }

-- Whole-value equalities preserve every field, not just the chosen outcome.
theorem candidate_literal_post_projection :
    refundCandidatesBinding.expected.literalPost = literalPostCandidate := rfl

theorem candidate_integrated_post_projection :
    refundCandidatesBinding.expected.integratedPost = integratedPostCandidate := rfl

theorem candidate_literal_earlier_projection :
    refundCandidatesBinding.expected.literalEarlier = literalEarlierCandidate := rfl

theorem candidate_prospective_earlier_projection :
    refundCandidatesBinding.expected.prospectiveEarlier = prospectiveEarlierCandidate := rfl

-- In particular, applicability and the actual legal question agree for every case.
theorem candidate_projections_on_case (x : Case) :
    (refundCandidatesBinding.expected.literalPost.applies x ↔ literalPostCandidate.applies x) ∧
    (refundCandidatesBinding.expected.literalPost.holds x ↔ literalPostCandidate.holds x) ∧
    (refundCandidatesBinding.expected.integratedPost.applies x ↔ integratedPostCandidate.applies x) ∧
    (refundCandidatesBinding.expected.integratedPost.holds x ↔ integratedPostCandidate.holds x) ∧
    (refundCandidatesBinding.expected.literalEarlier.applies x ↔ literalEarlierCandidate.applies x) ∧
    (refundCandidatesBinding.expected.literalEarlier.holds x ↔ literalEarlierCandidate.holds x) ∧
    (refundCandidatesBinding.expected.prospectiveEarlier.applies x ↔ prospectiveEarlierCandidate.applies x) ∧
    (refundCandidatesBinding.expected.prospectiveEarlier.holds x ↔ prospectiveEarlierCandidate.holds x) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ## Executable synthetic scenarios -/

@[legal_auxiliary "合成回归的固定终止与请求输入，不认定现实案件事实"]
def sampleContext : Context :=
  {
    ended := some true
    ownerClaim := some true
    terminationDay := some 10
  }

@[legal_auxiliary "合成回归的未服务区间和预收金额，不是法定费率"]
def unservedPost : Segment :=
  {
    startDay := 10
    endDay := 20
    advanceFen := some 6000
    provided := some false
    bar949 := some false
    eligible950 := some false
  }

@[legal_auxiliary "合成回归的已服务区间和预收金额，不是法定费率"]
def servedBefore : Segment :=
  {
    startDay := 0
    endDay := 10
    advanceFen := some 4000
    provided := some true
    bar949 := none
    eligible950 := none
  }

@[legal_auxiliary "合成对照的正常过渡输入，不是第950条资格判定函数"]
def normalTransition : Segment :=
  {
    unservedPost with
    provided := some true
    eligible950 := some true
  }

/-- Synthetic fixture; not reconstructed from a judgment. -/
@[legal_auxiliary "合成分歧见证输入，不是裁判事实或独立法律规则"]
def refusalAfterService : Segment :=
  { normalTransition with bar949 := some true }

/-- 第3条待复核的解释分歧：有效终止后已服务且收费阻却已确认时，
文义路径不产生正额返还，体系解释候选返还该段预收额。
收费请求阻却不等于明文返还请求权，候选仍为 unverified。 -/
theorem post_refund_witness :
    CnLaw.Interpretation.DisagreeOn
      (fun x => literalPostCandidate.applies x ∧ integratedPostCandidate.applies x)
      literalPostCandidate.holds integratedPostCandidate.holds := by
  refine ⟨(sampleContext, refusalAfterService), ⟨?_, ?_⟩, Or.inr ⟨⟨5999, rfl⟩, ?_⟩⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · rintro ⟨n, h⟩
    change some 0 = some (Nat.succ n) at h
    cases h

/-- 第3条待复核的解释分歧：合同终止前未服务的预收费用，
广义文义候选给出返还，限于终止后清算的候选保留待核。
两候选均为 unverified，不将待核输出理解为否定其他返还依据。 -/
theorem earlier_refund_witness :
    CnLaw.Interpretation.DisagreeOn
      (fun x => literalEarlierCandidate.applies x ∧ prospectiveEarlierCandidate.applies x)
      literalEarlierCandidate.holds prospectiveEarlierCandidate.holds := by
  refine ⟨(sampleContext, { servedBefore with provided := some false }),
    ⟨?_, ?_⟩, Or.inl ⟨⟨3999, rfl⟩, ?_⟩⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · rintro ⟨n, h⟩
    change none = some (Nat.succ n) at h
    cases h

/- S1: positive baseline. -/
example :
    literalRefund sampleContext unservedPost =
      some 6000 := by decide

/- S1: change only the termination fact. -/
example :
    literalRefund
      { sampleContext with ended := some false }
      unservedPost = some 0 := by decide

/- S1: change only the prepaid amount. -/
example :
    literalRefund sampleContext
      { unservedPost with advanceFen := some 0 } =
        some 0 := by decide

/- One-fen positive boundary. -/
example :
    literalRefund sampleContext
      { unservedPost with advanceFen := some 1 } =
        some 1 := by decide

/- S1: owner does not request the refund. -/
example :
    literalRefund
      { sampleContext with ownerClaim := some false }
      unservedPost = some 0 := by decide

/- Missing evidence is distinct from established falsity. -/
example :
    literalRefund
      { sampleContext with ended := none }
      unservedPost = none := by decide

example :
    literalRefund
      { sampleContext with ownerClaim := none }
      unservedPost = none := by decide

example :
    literalRefund
      { sampleContext with terminationDay := none }
      unservedPost = none := by decide

example :
    literalRefund sampleContext
      { unservedPost with advanceFen := none } =
        none := by decide

example :
    literalRefund sampleContext
      { unservedPost with provided := none } =
        none := by decide

/- S2: change only the actual performance fact. -/
example :
    literalRefund sampleContext
      { unservedPost with provided := some true } =
        some 0 := by decide

/- Exact externally allocated settlement: 4000 + 6000. -/
example :
    splitRefund sampleContext servedBefore unservedPost
      10000 literalSlice = some 6000 := by decide

/- Change only total allocation by one fen. -/
example :
    splitRefund sampleContext servedBefore unservedPost
      9999 literalSlice = none := by decide

/- Change only the second segment's start: overlap. -/
example :
    splitRefund sampleContext servedBefore
      { unservedPost with startDay := 9 }
      10000 literalSlice = none := by decide

/- Change only the second segment's start: gap. -/
example :
    splitRefund sampleContext servedBefore
      { unservedPost with startDay := 11 }
      10000 literalSlice = none := by decide

/- Crossing termination is not allocated automatically. -/
example :
    literalRefund sampleContext
      { unservedPost with startDay := 9 } =
        none := by decide

/- Empty interval. -/
example :
    literalRefund sampleContext
      { unservedPost with endDay := 10 } =
        none := by decide

/- Normal transition. -/
example :
    literalRefund sampleContext normalTransition =
      some 0 ∧
    integratedRefund sampleContext normalTransition =
      some 0 := by decide

/- Only Article 949 bar changes; competing interpretations. -/
example :
    literalRefund sampleContext refusalAfterService =
      some 0 ∧
    integratedRefund sampleContext refusalAfterService =
      some 6000 ∧
    netTransitionEligibility
      refusalAfterService.bar949
      refusalAfterService.eligible950 = some false :=
  by decide

/- Unknown Article 949 bar does not become compliance. -/
example :
    integratedRefund sampleContext
      { normalTransition with bar949 := none } =
        none := by decide

/- Earlier unserved period: temporal-scope interpretation. -/
example :
    literalRefund sampleContext
      { servedBefore with provided := some false } =
        some 4000 ∧
    prospectiveRefund sampleContext
      { servedBefore with provided := some false } =
        none := by decide

/-! ## Actual proof statements and boundary regressions -/

/-- Joint proof obligations for the same direct Article 3 refund and its
termination boundary. Each field is the full original proposition. -/
@[legal_model]
structure RefundBoundaryJudgments where
  unservedRefund : Prop
  terminationBoundary : Prop

@[legal_model]
def refundBoundaryJudgments : LegalModel RefundBoundaryJudgments :=
  { reading := { literalRefundReading with
      methods := [.literal, .systematic]
      conclusion := "对任意已确定的有效区间证明未服务预收返还，并分别核验终止当日作为前段排他终点、后段起点、跨界和空段。"
      scopeNote := "保留原第3条直接返还命题全部前提及终止边界四项合取；不解决终止前范围争议。"
      assumptions := literalRefundReading.assumptions ++ phaseReading.assumptions }
    expected :=
      { unservedRefund := ∀ (c : Context) (s : Segment) (t n : Nat) (p : Phase),
          c.ended = some true → c.ownerClaim = some true →
          c.terminationDay = some t → classify s.startDay s.endDay t = some p →
          s.provided = some false → s.advanceFen = some (Nat.succ n) →
          literalRefund c s = some (Nat.succ n)
        terminationBoundary := ∀ (s t e : Nat), s < t → t < e →
          classify s t t = some .before ∧ classify t e t = some .after ∧
          classify s e t = none ∧ classify t t t = none } }

theorem unserved_refund_judgment_projection :
    refundBoundaryJudgments.expected.unservedRefund ↔
      (∀ (c : Context) (s : Segment) (t n : Nat) (p : Phase),
        c.ended = some true → c.ownerClaim = some true →
        c.terminationDay = some t → classify s.startDay s.endDay t = some p →
        s.provided = some false → s.advanceFen = some (Nat.succ n) →
        literalRefund c s = some (Nat.succ n)) := Iff.rfl

theorem termination_boundary_judgment_projection :
    refundBoundaryJudgments.expected.terminationBoundary ↔
      (∀ (s t e : Nat), s < t → t < e →
        classify s t t = some .before ∧ classify t e t = some .after ∧
        classify s e t = none ∧ classify t t t = none) := Iff.rfl

example : refundBoundaryJudgments.expected.unservedRefund := art3_unserved_refund

example : refundBoundaryJudgments.expected.terminationBoundary := by
  intro s t e hs he
  exact ⟨phase_before s t t hs (Nat.le_refl t),
    phase_after t e t he (Nat.le_refl t),
    phase_crossing s e t hs he, phase_invalid t t t (Nat.le_refl t)⟩

@[legal_model]
def splitRefundJudgment : LegalModel Prop :=
  { reading := splitReading
    expected := ∀ (c : Context) (a b : Segment) (x y total : Nat) (rule : SegmentRule),
      a.startDay < a.endDay → a.endDay = b.startDay → b.startDay < b.endDay →
      a.advanceFen = some x → b.advanceFen = some y → x + y = total →
      splitRefund c a b total rule = combine (run c a rule) (run c b rule) }

example : splitRefundJudgment.expected := split_reconciled

/-- Independent propositions for the two original open disagreements;
consolidation does not assert either competing interpretation is adopted. -/
@[legal_model]
structure RefundDisagreementJudgments where
  post : Prop
  earlier : Prop

@[legal_model]
def refundDisagreementJudgments : LegalModel RefundDisagreementJudgments :=
  { reading := { integratedRefundReading with
      methods := [.literal, .systematic, .purposive]
      conclusion := "分别保留终止后已服务但第949条阻却成立的分歧，以及终止前未服务范围的分歧；均使用原共同适用域及正额返还命题。"
      scopeNote := "两个原分歧见证独立保留，未核候选不进入现行规则集；限缩路径待核不等于全面否定其他救济。" }
    expected :=
      { post := DisagreeOn
          (fun x => refundCandidatesBinding.expected.literalPost.applies x ∧ refundCandidatesBinding.expected.integratedPost.applies x)
          refundCandidatesBinding.expected.literalPost.holds refundCandidatesBinding.expected.integratedPost.holds
        earlier := DisagreeOn
          (fun x => refundCandidatesBinding.expected.literalEarlier.applies x ∧ refundCandidatesBinding.expected.prospectiveEarlier.applies x)
          refundCandidatesBinding.expected.literalEarlier.holds refundCandidatesBinding.expected.prospectiveEarlier.holds } }

theorem post_disagreement_judgment_projection :
    refundDisagreementJudgments.expected.post ↔
      (DisagreeOn
        (fun x => literalPostCandidate.applies x ∧ integratedPostCandidate.applies x)
        literalPostCandidate.holds integratedPostCandidate.holds) := Iff.rfl

theorem earlier_disagreement_judgment_projection :
    refundDisagreementJudgments.expected.earlier ↔
      (DisagreeOn
        (fun x => literalEarlierCandidate.applies x ∧ prospectiveEarlierCandidate.applies x)
        literalEarlierCandidate.holds prospectiveEarlierCandidate.holds) := Iff.rfl

example : refundDisagreementJudgments.expected.post := post_refund_witness
example : refundDisagreementJudgments.expected.earlier := earlier_refund_witness

-- Exercise the bound computations themselves, not a parallel model.
example : literalRefundBinding.expected sampleContext unservedPost = some 6000 := by decide
example : literalRefundBinding.expected sampleContext
    { unservedPost with advanceFen := some 0 } = some 0 := by decide
example : literalRefundBinding.expected { sampleContext with ended := some false }
    unservedPost = some 0 := by decide
example : splitRefundBinding.expected sampleContext servedBefore unservedPost
    10000 (fun p s => (sliceAlternativesBinding.expected p s).literal) = some 6000 := by decide
example : splitRefundBinding.expected sampleContext servedBefore unservedPost
    9999 (fun p s => (sliceAlternativesBinding.expected p s).literal) = none := by decide
example : phaseBinding.expected 9 10 10 = some .before ∧
    phaseBinding.expected 10 11 10 = some .after ∧
    phaseBinding.expected 9 11 10 = none ∧
    phaseBinding.expected 10 10 10 = none := by decide
example : literalRefundBinding.expected sampleContext
    { unservedPost with endDay := 11 } = some 6000 ∧
    literalRefundBinding.expected sampleContext
    { unservedPost with startDay := 9, endDay := 11 } = none := by decide
example : integratedRefundBinding.expected sampleContext normalTransition = some 0 ∧
    integratedRefundBinding.expected sampleContext refusalAfterService = some 6000 ∧
    transitionBinding.expected refusalAfterService.bar949 refusalAfterService.eligible950 = some false := by decide

example : refundCandidatesBinding.expected.literalPost.status = .unverified := rfl
example : refundCandidatesBinding.expected.integratedPost.status = .unverified := rfl
example : refundCandidatesBinding.expected.literalEarlier.status = .unverified := rfl
example : refundCandidatesBinding.expected.prospectiveEarlier.status = .unverified := rfl

-- Compare the grouped values directly. A one-field change of evidence or
-- the interval side must not be erased by the consolidation.
example : (sliceAlternativesBinding.expected .after unservedPost).literal = some 6000 := rfl
example : (sliceAlternativesBinding.expected .after unservedPost).integrated = some 6000 := rfl
example : (sliceAlternativesBinding.expected .after unservedPost).prospective = some 6000 := rfl
example : (sliceAlternativesBinding.expected .after normalTransition).integrated = some 0 := rfl
example : (sliceAlternativesBinding.expected .after refusalAfterService).literal = some 0 := rfl
example : (sliceAlternativesBinding.expected .after refusalAfterService).integrated = some 6000 := rfl
example : (sliceAlternativesBinding.expected .after refusalAfterService).prospective = some 0 := rfl
example : (sliceAlternativesBinding.expected .before
    { servedBefore with provided := some false }).literal = some 4000 := rfl
example : (sliceAlternativesBinding.expected .before
    { servedBefore with provided := some false }).prospective = none := rfl
example : (sliceAlternativesBinding.expected .after
    { normalTransition with bar949 := none }).integrated = none := rfl
example : (sliceAlternativesBinding.expected .after
    { unservedPost with advanceFen := none }).literal = none := rfl
example : run sampleContext { unservedPost with endDay := 11 }
    (fun p s => (sliceAlternativesBinding.expected p s).literal) = some 6000 := rfl
example : run sampleContext { unservedPost with startDay := 9, endDay := 11 }
    (fun p s => (sliceAlternativesBinding.expected p s).literal) = none := rfl

/-! ## Reproducible demonstration -/

@[legal_auxiliary "仅展示既有合成回归的计算结果，不产生法律判断"]
def demoOutput : IO Unit := do
  IO.println "PropertyPrepayment: synthetic scenarios"
  IO.println s!"S1 unserved: {repr (literalRefund sampleContext unservedPost)}"
  IO.println s!"S2 split: {repr (splitRefund sampleContext servedBefore unservedPost 10000 literalSlice)}"
  IO.println s!"S2 normal transition: {repr (integratedRefund sampleContext normalTransition)}"
  IO.println s!"S2 refusal/literal: {repr (literalRefund sampleContext refusalAfterService)}"
  IO.println s!"S2 refusal/systematic: {repr (integratedRefund sampleContext refusalAfterService)}"

end CnLaw.Semantics.PropertyPrepayment
