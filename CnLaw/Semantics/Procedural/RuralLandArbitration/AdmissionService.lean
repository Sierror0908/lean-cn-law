import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 农村土地承包经营纠纷调解仲裁法第20–24条 · 受理与通知
2009-06-27通过，2010-01-01施行。https://xxgk.qinshui.gov.cn/xzf/qszrzyj/fdzdgknr/gzdt/202312/t20231208_1900079.shtml
《农村土地承包经营纠纷仲裁规则》第16、58条 https://www.forestry.gov.cn/c/www/gkbmgz/300092.jhtml
同一纠纷、同一委员会，区分申请条件、口头手续、受理前后及收件和受理两个时点。
期间仅对已按序发生的事件使用经核实的工作日用时，起日不计，当日起点后完成为0。
-/

namespace CnLaw.Semantics.RuralLandArbitration.AdmissionService
open CnLaw CnLaw.Organization

@[legal_auxiliary "只展开三值析取的真值表，无部门法含义"]
private theorem or_pos (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑中否定的确证条件"]
private theorem not_pos (x : FactStatus) :
    x.not = .established ↔ x = .negated := by
  cases x <;> decide

@[legal_source] def directInterest : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 20, "1.1"⟩,
       "（一）申请人与纠纷有直接的利害关系；"⟩

@[legal_source] def respondent : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 20, "1.2"⟩,
       "（二）有明确的被申请人；"⟩

@[legal_source] def specific : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 20, "1.3"⟩,
       "（三）有具体的仲裁请求和事实、理由；"⟩

@[legal_source] def jurisdiction : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 20, "1.4"⟩,
       "（四）属于农村土地承包仲裁委员会的受理范围。"⟩

/-- 四个判断均须核实。申请人与纠纷的直接利害关系不同于第三人的利害关系。 -/
@[legal_model] structure Application where
  direct : FactStatus
  identified : FactStatus
  claimFactsReasons : FactStatus
  inScope : FactStatus

@[legal_model] def qualifies : LegalModel (Application → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 20, "1"⟩,
       "申请农村土地承包经营纠纷仲裁应当符合下列条件："⟩
     methods := [.literal]
     supporting := [⟨directInterest, .relatedProvision, "申请人资格。"⟩,
       ⟨respondent, .relatedProvision, "明确被申请人。"⟩,
       ⟨specific, .relatedProvision, "请求及其依据。"⟩,
       ⟨jurisdiction, .relatedProvision, "委员会受理范围。"⟩]
     conclusion := "四项并列，已知一项不符即不符合，不能以一项未核实推断欠缺。"
     scopeNote := "仅第20条条件，受理范围含第2条的排除判断，由外部核实。"
     externalFacts := ["直接利害关系、被申请人明确、仲裁请求和事实理由具体、在受理范围内。"] },
   fun a => a.direct.and (a.identified.and (a.claimFactsReasons.and a.inScope))⟩

theorem qualification_iff (a : Application) :
    qualifies.expected a = .established ↔
      a.direct = .established ∧ a.identified = .established ∧
      a.claimFactsReasons = .established ∧ a.inScope = .established := by
  simp only [qualifies, FactStatus.and_eq_established_iff]

theorem uncertain_scope :
    qualifies.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    qualifies.expected ⟨.established, .negated, .established, .undetermined⟩ = .negated := by decide

/-- 已有口头申请，后三种确认方式均指经申请人核实笔录后对该笔录所为。 -/
@[legal_model] structure Oral where
  difficulty : FactStatus
  recorded : FactStatus
  verified : FactStatus
  signed : FactStatus
  sealed : FactStatus
  fingerprinted : FactStatus

@[legal_model] def oralFiling : LegalModel (Oral → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 21, "2"⟩,
       "书面申请确有困难的，可以口头申请，由农村土地承包仲裁委员会记入笔录，经申请人核实后由其签名、盖章或者按指印。"⟩
     methods := [.literal]
     conclusion := "分别判断能否采用口头途径、该途径的笔录核实与确认手续是否齐备。"
     scopeNote := "限已向适格委员会口头提出。不从手续欠缺直接推定不符合第20条。"
     externalFacts := ["确有书面困难、委员会笔录、申请人核实和其后的签名、盖章、按指印。"] },
   fun o => (o.difficulty, o.recorded.and (o.verified.and (o.signed.or (o.sealed.or o.fingerprinted))))⟩

theorem oral_complete_iff (o : Oral) :
    (oralFiling.expected o).2 = .established ↔
      o.recorded = .established ∧ o.verified = .established ∧
      (o.signed = .established ∨ o.sealed = .established ∨ o.fingerprinted = .established) := by
  simp only [oralFiling, FactStatus.and_eq_established_iff, or_pos]

theorem fingerprint_after_check :
    oralFiling.expected ⟨.established, .established, .established, .negated, .negated, .established⟩ =
      (.established, .established) ∧
    oralFiling.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩ =
      (.established, .negated) := by decide

@[legal_source] def ineligible : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 22, "1.1"⟩,
       "（一）不符合申请条件；"⟩

@[legal_source] def court : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 22, "1.2"⟩,
       "（二）人民法院已受理该纠纷；"⟩

@[legal_source] def elsewhere : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 22, "1.3"⟩,
       "（三）法律规定该纠纷应当由其他机构处理；"⟩

@[legal_source] def disposed : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 22, "1.4"⟩,
       "（四）对该纠纷已有生效的判决、裁定、仲裁裁决、行政处理决定等。"⟩

/-- 第22条的另外三项排除事实。已受理指法院受理同一纠纷，仅起诉不能代替。 -/
@[legal_model] structure Bars where
  courtAccepted : FactStatus
  assignedElsewhere : FactStatus
  effectiveDisposition : FactStatus

/-- 三个输出依次是应受理、应不予受理、应终止。仅限第22条的原因。 -/
@[legal_model] def review :
    LegalModel (Application → Bars → Bool → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 22, "1"⟩,
       "农村土地承包仲裁委员会应当对仲裁申请予以审查，认为符合本法第二十条规定的，应当受理。有下列情形之一的，不予受理；已受理的，终止仲裁程序："⟩
     methods := [.literal, .systematic]
     supporting := [⟨ineligible, .relatedProvision, "回接第20条。"⟩,
       ⟨court, .relatedProvision, "法院已经受理。"⟩,
       ⟨elsewhere, .relatedProvision, "依法另由其他机构处理。"⟩,
       ⟨disposed, .relatedProvision, "已有生效处理，列举开放。"⟩]
     conclusion := "四种事由任一成立，受理前不予受理，受理后终止。受理前各项均排除才确认应受理。"
     scopeNote := "限第22条审查，其余时效、手续等另核。已受理时不重新判断是否应当受理。"
     externalFacts := ["申请条件、三项外部排除事实、委员会是否已受理。"] },
   fun a b accepted =>
     let stop := (qualifies.expected a).not.or
       (b.courtAccepted.or (b.assignedElsewhere.or b.effectiveDisposition))
     if accepted then (.negated, .negated, stop) else (stop.not, stop, .negated)⟩

theorem refusal_iff (a : Application) (b : Bars) :
    (review.expected a b false).2.1 = .established ↔
      qualifies.expected a = .negated ∨ b.courtAccepted = .established ∨
      b.assignedElsewhere = .established ∨ b.effectiveDisposition = .established := by
  simp only [review, Bool.false_eq_true, ite_false, or_pos, not_pos]

theorem acceptance_iff (a : Application) (b : Bars) :
    (review.expected a b false).1 = .established ↔
      qualifies.expected a = .established ∧ b.courtAccepted = .negated ∧
      b.assignedElsewhere = .negated ∧ b.effectiveDisposition = .negated := by
  have hn (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  simp only [review, Bool.false_eq_true, ite_false, not_pos, FactStatus.or_eq_negated_iff, hn]

theorem refusal_becomes_termination (a : Application) (b : Bars) :
    (review.expected a b false).2.1 = (review.expected a b true).2.2 ∧
    (review.expected a b true).2.1 = .negated ∧
    (review.expected a b false).2.2 = .negated := by exact ⟨rfl, rfl, rfl⟩

theorem court_bar (a : Application) (b : Bars) :
    (review.expected a {b with courtAccepted := .established} true).2.2 = .established := by
  rw [← (refusal_becomes_termination _ _).1, refusal_iff]
  exact .inr (.inl rfl)

theorem pending_court_record :
    review.expected ⟨.established, .established, .established, .established⟩
      ⟨.undetermined, .negated, .negated⟩ false = (.undetermined, .undetermined, .negated) := by decide

@[legal_source] def notice : LawSource.SourceText := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 23, "1"⟩,
       "农村土地承包仲裁委员会决定受理的，应当自收到仲裁申请之日起五个工作日内，将受理通知书、仲裁规则和仲裁员名册送达申请人；决定不予受理或者终止仲裁程序的，应当自收到仲裁申请或者发现终止仲裁程序情形之日起五个工作日内书面通知申请人，并说明理由。"⟩

@[legal_source] def periods : LawSource.SourceText :=
  ⟨⟨.pending "rural-land-arbitration-rules" "农村土地承包经营纠纷仲裁规则",
      "2010-01-01", .ordinary 58, "2"⟩, "期间以日、月、年计算，期间开始日不计算在期间内。"⟩

/-- 已决定不予受理或终止，并已通知申请人。输入两种起点至该次通知的有向工作日用时。
负值表示反序，未知为 none。仅考察所选起点，未发现终止事由时无需填入发现日。 -/
@[legal_model] def adverseNotice :
    LegalModel (Bool → Option Int → Option Int → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := notice
     methods := [.literal, .systematic]
     supporting := [⟨periods, .companionNorm, "期间起日不计。反序单独标识。"⟩]
     conclusion := "不予受理从收到申请起算，终止从发现终止事由起算。均要求在五个工作日内书面说明理由。"
     scopeNote := "首参真指终止，假指不予受理。同日先后另核，缺证不推断超期。"
     externalFacts := ["决定种类、自收件及自发现至通知的用时、书面通知、说明理由。"] },
   fun terminate fromReceipt fromDiscovery written reasons =>
     let timely := match (if terminate then fromDiscovery else fromReceipt) with
       | none => FactStatus.undetermined
       | some d => FactStatus.ofBool (decide (0 ≤ d ∧ d ≤ 5))
     timely.and (written.and reasons)⟩

@[legal_auxiliary "布尔值嵌入三值事实的逻辑等价"]
private theorem established_bool (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide

theorem termination_iff (r : Option Int) (d : Int) (w j : FactStatus) :
    adverseNotice.expected true r (some d) w j = .established ↔
      (0 ≤ d ∧ d ≤ 5) ∧ w = .established ∧ j = .established := by
  simp [adverseNotice, FactStatus.and_eq_established_iff, established_bool]

theorem refusal_notice_iff (d : Int) (s : Option Int) (w j : FactStatus) :
    adverseNotice.expected false (some d) s w j = .established ↔
      (0 ≤ d ∧ d ≤ 5) ∧ w = .established ∧ j = .established := by
  simp [adverseNotice, FactStatus.and_eq_established_iff, established_bool]

theorem missing_start (r : Option Int) :
    adverseNotice.expected true r none .established .established = .undetermined ∧
    adverseNotice.expected false none r .established .negated = .negated := by exact ⟨rfl, rfl⟩

theorem adverse_boundaries :
    adverseNotice.expected true (some 9) (some 5) .established .established = .established ∧
    adverseNotice.expected false (some 6) none .established .established = .negated ∧
    adverseNotice.expected true (some 4) (some (-1)) .established .established = .negated ∧
    adverseNotice.expected false (some 0) none .established .established = .established := by decide

@[legal_source] def serviceRule : LawSource.SourceText :=
  ⟨⟨.pending "rural-land-arbitration-rules" "农村土地承包经营纠纷仲裁规则",
      "2010-01-01", .ordinary 16, "1"⟩,
    "仲裁委员会决定受理仲裁申请的，应当自收到仲裁申请之日起五个工作日内，将受理通知书、仲裁规则、仲裁员名册送达申请人，将受理通知书、仲裁申请书副本、仲裁规则、仲裁员名册送达被申请人。"⟩

/-- 比较同一批次送达。lag 是收件至受理，after 是受理至送达，两个连续区间的工作日数。
第一项是申请人按法第23条，第二、三项是被申请人按法第24条和规则第16条的时限。 -/
@[legal_model] def service : LegalModel (Nat → Nat → Bool × Bool × Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_09_008", "2009-06-27", .ordinary 24, "1"⟩,
       "农村土地承包仲裁委员会应当自受理仲裁申请之日起五个工作日内，将受理通知书、仲裁申请书副本、仲裁规则和仲裁员名册送达被申请人。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨notice, .relatedProvision, "申请人从收到申请起算。"⟩,
       ⟨serviceRule, .companionNorm, "规则对被申请人也写作收到申请之日。"⟩,
       ⟨periods, .companionNorm, "统一日历，分段不重复计算受理日。"⟩]
     conclusion := "法第24条用受理日，规则第16条用收件日。分别计算，不预判规范适用。"
     scopeNote := "固定收件、受理、送达顺序及统一日历。仅校验期限，分开送达时分别代入各方送达时点。"
     externalFacts := ["受理通知书、规则和名册齐备，被申请人另有申请书副本。各自有效送达时间与工作日数已核定。"] },
   fun lag after => (decide (lag + after ≤ 5), decide (after ≤ 5), decide (lag + after ≤ 5))⟩

theorem divergence_iff (l d : Nat) :
    (service.expected l d).2.1 ≠ (service.expected l d).2.2 ↔ d ≤ 5 ∧ 5 < l + d := by
  simp [service]
  omega

theorem rule_implies_statute (l d : Nat) :
    (service.expected l d).2.2 = true → (service.expected l d).2.1 = true := by
  simp [service]
  omega

theorem aligned_on_receipt (d : Nat) :
    (service.expected 0 d).1 = (service.expected 0 d).2.1 ∧
    (service.expected 0 d).2.1 = (service.expected 0 d).2.2 := by simp [service]

theorem respondent_endpoints :
    service.expected 1 4 = (true, true, true) ∧
    service.expected 1 5 = (false, true, false) ∧
    service.expected 1 6 = (false, false, false) := by decide

/-! ## 逐条原文—规则机器核验投影（第 20–24 条） -/

/-- 第 20–24 条规范分句与申请、不予受理条件列举项。 -/
@[legal_model, legal_non_action] inductive AdmissionServiceClause where
  | art20Para1QualifyStem
  | art20Para1Item1DirectInterest
  | art20Para1Item2Respondent
  | art20Para1Item3ClaimFacts
  | art20Para1Item4InScope
  | art21Para1WrittenApplication
  | art21Para2OralApplication
  | art22Para1ReviewStem
  | art22Para1Item1Ineligible
  | art22Para1Item2CourtAccepted
  | art22Para1Item3AssignedElsewhere
  | art22Para1Item4EffectiveDisposition
  | art23Para1ApplicantNotice
  | art24Para1RespondentService
  deriving DecidableEq, Repr

@[legal_model] def art20Para1StemModel : LegalModel (List AdmissionServiceClause) :=
  qualifies.reading.source.literalModel
    "申请农村土地承包经营纠纷仲裁应当符合四项法定条件。"
    "仅核对第 20 条第 1 款统领句。"
    [.art20Para1QualifyStem]
@[legal_model] def art20Para1StemMap : LegalModel.EnumerationMapping art20Para1StemModel :=
  art20Para1StemModel.mapSingleExplicit "申请农村土地承包经营纠纷仲裁应当符合下列条件" [.art20Para1QualifyStem]
@[norm_projection] def art20Para1StemProjection : LegalModel.EnumerationProjection art20Para1StemModel :=
  art20Para1StemMap.statement .procedure "申请人"
    (decode := art20Para1StemMap.decodeExact
      "申请农村土地承包经营纠纷仲裁应当符合下列条件：申请人与纠纷有直接的利害关系；有明确的被申请人；有具体的仲裁请求和事实、理由；属于农村土地承包仲裁委员会的受理范围"
      "申请农村土地承包经营纠纷仲裁应当符合下列条件")

@[legal_model] def art20Para1ItemsModel : LegalModel (List AdmissionServiceClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 20) "1"
    "申请农村土地承包经营纠纷仲裁应当符合下列条件：\n（一）申请人与纠纷有直接的利害关系；\n（二）有明确的被申请人；\n（三）有具体的仲裁请求和事实、理由；\n（四）属于农村土地承包仲裁委员会的受理范围。").literalModel
    "第 20 条第 1 款四项仲裁申请条件全文。"
    "核对第 20 条第 1 款四项条件全文。"
    [.art20Para1Item1DirectInterest, .art20Para1Item2Respondent, .art20Para1Item3ClaimFacts, .art20Para1Item4InScope]
@[legal_model] def art20Para1ItemsMap : LegalModel.EnumerationMapping art20Para1ItemsModel :=
  art20Para1ItemsModel.mapAtoms [
    ("（一）申请人与纠纷有直接的利害关系", .art20Para1Item1DirectInterest),
    ("（二）有明确的被申请人", .art20Para1Item2Respondent),
    ("（三）有具体的仲裁请求和事实、理由", .art20Para1Item3ClaimFacts),
    ("（四）属于农村土地承包仲裁委员会的受理范围", .art20Para1Item4InScope)
  ]

@[legal_model] def art21Para1Model : LegalModel (List AdmissionServiceClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 21) "1"
    "当事人申请仲裁，应当向纠纷涉及的土地所在地的农村土地承包仲裁委员会递交仲裁申请书。仲裁申请书可以邮寄或者委托他人代交。仲裁申请书应当载明申请人和被申请人的基本情况，仲裁请求和所根据的事实、理由，并提供相应的证据和证据来源。").literalModel
    "当事人申请仲裁应当递交载明法定事项的仲裁申请书，可邮寄或委托代交。"
    "仅核对第 21 条第 1 款。"
    [.art21Para1WrittenApplication]
@[legal_model] def art21Para1Map : LegalModel.EnumerationMapping art21Para1Model :=
  art21Para1Model.mapSingleExplicit "当事人申请仲裁，应当向纠纷涉及的土地所在地的农村土地承包仲裁委员会递交仲裁申请书。仲裁申请书可以邮寄或者委托他人代交。仲裁申请书应当载明申请人和被申请人的基本情况，仲裁请求和所根据的事实、理由，并提供相应的证据和证据来源"
  [.art21Para1WrittenApplication]
@[norm_projection] def art21Para1Projection : LegalModel.EnumerationProjection art21Para1Model :=
  art21Para1Map.statement .procedure "当事人"
    (decode := art21Para1Map.decodeExact
      "向纠纷涉及的土地所在地的农村土地承包仲裁委员会递交仲裁申请书。仲裁申请书可以邮寄或者委托他人代交。仲裁申请书应当载明申请人和被申请人的基本情况，仲裁请求和所根据的事实、理由，并提供相应的证据和证据来源"
      "当事人申请仲裁，应当向纠纷涉及的土地所在地的农村土地承包仲裁委员会递交仲裁申请书。仲裁申请书可以邮寄或者委托他人代交。仲裁申请书应当载明申请人和被申请人的基本情况，仲裁请求和所根据的事实、理由，并提供相应的证据和证据来源")

@[legal_model] def art21Para2Model : LegalModel (List AdmissionServiceClause) :=
  oralFiling.reading.source.literalModel
    "书面申请确有困难的可以口头申请，记入笔录经申请人核实后签名、盖章或按指印。"
    "仅核对第 21 条第 2 款。"
    [.art21Para2OralApplication]
@[legal_model] def art21Para2Map : LegalModel.EnumerationMapping art21Para2Model :=
  art21Para2Model.mapSingleExplicit "书面申请确有困难的，可以口头申请，由农村土地承包仲裁委员会记入笔录，经申请人核实后由其签名、盖章或者按指印"
  [.art21Para2OralApplication]
@[norm_projection] def art21Para2Projection : LegalModel.EnumerationProjection art21Para2Model :=
  art21Para2Map.statement .procedure "申请人"
    (prerequisites := ["书面申请确有困难"])

@[legal_model] def art22Para1StemModel : LegalModel (List AdmissionServiceClause) :=
  review.reading.source.literalModel
    "仲裁委员会审查申请符合条件应当受理；有列举四类情形的不予受理或终止程序。"
    "仅核对第 22 条第 1 款统领句。"
    [.art22Para1ReviewStem]
@[legal_model] def art22Para1StemMap : LegalModel.EnumerationMapping art22Para1StemModel :=
  art22Para1StemModel.mapSingleExplicit "农村土地承包仲裁委员会应当对仲裁申请予以审查，认为符合本法第二十条规定的，应当受理。有下列情形之一的，不予受理；已受理的，终止仲裁程序"
  [.art22Para1ReviewStem]
@[norm_projection] def art22Para1StemProjection : LegalModel.EnumerationProjection art22Para1StemModel :=
  art22Para1StemMap.statement .procedure "农村土地承包仲裁委员会"
    (decode := art22Para1StemMap.decodeExact
      "对仲裁申请予以审查，认为符合本法第二十条规定的，应当受理。有下列情形之一的，不予受理；已受理的，终止仲裁程序：不符合申请条件；人民法院已受理该纠纷；法律规定该纠纷应当由其他机构处理；对该纠纷已有生效的判决、裁定、仲裁裁决、行政处理决定等"
      "农村土地承包仲裁委员会应当对仲裁申请予以审查，认为符合本法第二十条规定的，应当受理。有下列情形之一的，不予受理；已受理的，终止仲裁程序")

@[legal_model] def art22Para1ItemsModel : LegalModel (List AdmissionServiceClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_008", "2009-06-27"⟩ (.ordinary 22) "1"
    "农村土地承包仲裁委员会应当对仲裁申请予以审查，认为符合本法第二十条规定的，应当受理。有下列情形之一的，不予受理；已受理的，终止仲裁程序：\n（一）不符合申请条件；\n（二）人民法院已受理该纠纷；\n（三）法律规定该纠纷应当由其他机构处理；\n（四）对该纠纷已有生效的判决、裁定、仲裁裁决、行政处理决定等。").literalModel
    "第 22 条第 1 款四项不予受理及终止仲裁程序情形全文。"
    "核对第 22 条第 1 款四项情形全文。"
    [.art22Para1Item1Ineligible, .art22Para1Item2CourtAccepted, .art22Para1Item3AssignedElsewhere, .art22Para1Item4EffectiveDisposition]
@[legal_model] def art22Para1ItemsMap : LegalModel.EnumerationMapping art22Para1ItemsModel :=
  art22Para1ItemsModel.mapAtoms [
    ("（一）不符合申请条件", .art22Para1Item1Ineligible),
    ("（二）人民法院已受理该纠纷", .art22Para1Item2CourtAccepted),
    ("（三）法律规定该纠纷应当由其他机构处理", .art22Para1Item3AssignedElsewhere),
    ("（四）对该纠纷已有生效的判决、裁定、仲裁裁决、行政处理决定等", .art22Para1Item4EffectiveDisposition)
  ]

@[legal_model] def art23Para1Model : LegalModel (List AdmissionServiceClause) :=
  notice.literalModel
    "决定受理的五个工作日内送达申请人相关文书，决定不予受理或终止的五个工作日内书面通知并说明理由。"
    "仅核对第 23 条第 1 款。"
    [.art23Para1ApplicantNotice]
@[legal_model] def art23Para1Map : LegalModel.EnumerationMapping art23Para1Model :=
  art23Para1Model.mapSingleExplicit "农村土地承包仲裁委员会决定受理的，应当自收到仲裁申请之日起五个工作日内，将受理通知书、仲裁规则和仲裁员名册送达申请人；决定不予受理或者终止仲裁程序的，应当自收到仲裁申请或者发现终止仲裁程序情形之日起五个工作日内书面通知申请人，并说明理由"
  [.art23Para1ApplicantNotice]
@[norm_projection] def art23Para1Projection : LegalModel.EnumerationProjection art23Para1Model :=
  art23Para1Map.statement .procedure "农村土地承包仲裁委员会"
    (decode := art23Para1Map.decodeExact
      "决定受理的，应当自收到仲裁申请之日起五个工作日内，将受理通知书、仲裁规则和仲裁员名册送达申请人；决定不予受理或者终止仲裁程序的，应当自收到仲裁申请或者发现终止仲裁程序情形之日起五个工作日内书面通知申请人，并说明理由"
      "农村土地承包仲裁委员会决定受理的，应当自收到仲裁申请之日起五个工作日内，将受理通知书、仲裁规则和仲裁员名册送达申请人；决定不予受理或者终止仲裁程序的，应当自收到仲裁申请或者发现终止仲裁程序情形之日起五个工作日内书面通知申请人，并说明理由")
    (proceduralTiming := some "自收到仲裁申请之日起五个工作日内；自收到仲裁申请或者发现终止仲裁程序情形之日起五个工作日内")
    (quantityConstraint := some "五个工作日")

@[legal_model] def art24Para1Model : LegalModel (List AdmissionServiceClause) :=
  service.reading.source.literalModel
    "仲裁委员会应当自受理仲裁申请之日起五个工作日内向被申请人送达法定文书。"
    "仅核对第 24 条第 1 款。"
    [.art24Para1RespondentService]
@[legal_model] def art24Para1Map : LegalModel.EnumerationMapping art24Para1Model :=
  art24Para1Model.mapSingleExplicit "农村土地承包仲裁委员会应当自受理仲裁申请之日起五个工作日内，将受理通知书、仲裁申请书副本、仲裁规则和仲裁员名册送达被申请人"
  [.art24Para1RespondentService]
@[norm_projection] def art24Para1Projection : LegalModel.EnumerationProjection art24Para1Model :=
  art24Para1Map.statement .procedure "农村土地承包仲裁委员会"
    (decode := art24Para1Map.decodeExact
      "应当自受理仲裁申请之日起五个工作日内，将受理通知书、仲裁申请书副本、仲裁规则和仲裁员名册送达被申请人"
      "农村土地承包仲裁委员会应当自受理仲裁申请之日起五个工作日内，将受理通知书、仲裁申请书副本、仲裁规则和仲裁员名册送达被申请人")
    (proceduralTiming := some "自受理仲裁申请之日起五个工作日内")
    (quantityConstraint := some "五个工作日")

end CnLaw.Semantics.RuralLandArbitration.AdmissionService
