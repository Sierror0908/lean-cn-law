import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国外交特权与豁免条例（1986-09-05 公布施行）
第20条第2款首句转引第14、15条，结合第25条第3项。
先判断使馆行政技术人员及家属资格，再分别计算民事或行政案件中能否援用管辖豁免、
是否仍有判决执行豁免。只评价本款路径，不处理其他身份、第26、27条的个案调整。
事实按同一人、行为、诉讼与拟议执行措施输入，未核定用 undetermined。
原文 https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml
-/
namespace CnLaw.Semantics.DiplomaticPrivileges
open CnLaw CnLaw.Organization


/-- 各身份相对于同一使馆行政技术人员。国籍和永久居留指请求豁免者本人。 -/
@[legal_model] structure Person where
  staff : FactStatus
  spouse : FactStatus
  minorChild : FactStatus
  livesWithStaff : FactStatus
  chinese : FactStatus
  permanentResident : FactStatus

@[legal_model] def eligible (p : Person) : FactStatus :=
  let family := (p.spouse.or p.minorChild).and p.livesWithStaff
  ((p.staff.or family).and p.chinese.not).and p.permanentResident.not

@[legal_model] def eligibilityModel : LegalModel (Person → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 20) "2"
       "使馆行政技术人员和与其共同生活的配偶及未成年子女，如果不是中国公民并且不是在中国永久居留的，享有第十二条至第十七条所规定的特权与豁免，但民事管辖豁免和行政管辖豁免，仅限于执行公务的行为。"
     methods := [.literal]
     conclusion := "共同生活修饰配偶、未成年子女。两项消极身份条件同时适用于本人和家属。"
     scopeNote := "仅判断第20条第2款首句主体范围。"
     externalFacts := ["行政技术人员身份、亲属关系、年龄、共同生活、国籍及在华永久居留。"] },
   eligible⟩

@[legal_source] def art25item3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 25, "1.3"⟩
  quotation := "（三）不得在中国境内为私人利益从事任何职业或者商业活动；"

/-- 对享有外交特权与豁免的人员，判断同一活动是否落入第25条第3项禁令。 -/
@[legal_model] def prohibited (inChina privateGain professional commercial : FactStatus) : FactStatus :=
  (inChina.and privateGain).and (professional.or commercial)

@[legal_model] def prohibitionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25item3, methods := [.literal]
     conclusion := "职业与商业活动择一即可，均须在中国境内且为私人利益。"
     scopeNote := "只判断享有外交特权与豁免人员的活动，未直接判断诉讼性质。"
     externalFacts := ["活动地点、利益归属、职业或商业性质。"] }, prohibited⟩

@[legal_source] def succession : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 14, "2.1"⟩
  quotation := "（一）外交代表以私人身份进行的遗产继承的诉讼；"

@[legal_source] def activity : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 14, "2.2"⟩
  quotation := "（二）外交代表违反第二十五条第三项规定在中国境内从事公务范围以外的职业或者商业活动的诉讼。"

/-- 本案是私人身份继承诉讼，或涉及所指活动。公务性质指涉诉行为。 -/
@[legal_model] structure Suit where
  privateSuccession : FactStatus
  concernsActivity : FactStatus
  official : FactStatus
  inChina : FactStatus
  privateGain : FactStatus
  professional : FactStatus
  commercial : FactStatus

@[legal_model] def listed (s : Suit) : FactStatus :=
  s.privateSuccession.or ((s.concernsActivity.and s.official.not).and
    (prohibited s.inChina s.privateGain s.professional s.commercial))

@[legal_model] def exceptionModel : LegalModel (Suit → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 14) "2"
       "外交代表享有民事管辖豁免和行政管辖豁免，但下列各项除外："
     methods := [.literal, .systematic]
     conclusion := "两项并列。第二项须诉涉该活动、公务范围以外且违反转引禁令。"
     scopeNote := "提取民事、行政诉讼的列举事由，供管辖与执行分别使用。"
     supporting := [⟨succession, .relatedProvision, "第一项限私人身份继承。"⟩,
       ⟨activity, .relatedProvision, "第二项明示公务范围及转致。"⟩,
       ⟨art25item3, .relatedProvision, "转致保留私人利益要件。"⟩]
     externalFacts := ["诉讼标的、继承身份、公务范围与活动事实。"] }, listed⟩

@[legal_source] def art15p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 15, "1"⟩
  quotation := "外交代表和第二十条规定享有豁免的人员的管辖豁免可以由派遣国政府明确表示放弃。"

@[legal_source] def art15p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 15, "2"⟩
  quotation := "外交代表和第二十条规定享有豁免的人员如果主动提起诉讼，对与本诉直接有关的反诉，不得援用管辖豁免。"

/-- 管辖放弃的主体与明示分开。反诉关联只针对本次抗辩。 -/
@[legal_model] structure Plea where
  sendingGovernment : FactStatus
  expressWaiver : FactStatus
  initiated : FactStatus
  directlyRelatedCounterclaim : FactStatus

@[legal_model] def canInvoke (p : Person) (s : Suit) (a : Plea) : FactStatus :=
  let base := ((eligible p).and s.official).and (listed s).not
  let waived := a.sendingGovernment.and a.expressWaiver
  let barred := a.initiated.and a.directlyRelatedCounterclaim
  (base.and waived.not).and barred.not

@[legal_model] def pleaModel : LegalModel (Person → Suit → Plea → FactStatus) :=
  ⟨{ source := art15p2, methods := [.literal, .systematic]
     conclusion := "公务行为通过列举例外筛查后，还须排除派遣国政府明示放弃及主动起诉后直接相关反诉。"
     scopeNote := "仅第20条第2款民事、行政管辖抗辩。不得援用不等同于主动放弃。"
     supporting := [⟨eligibilityModel.reading.source, .relatedProvision, "主体与公务限制。"⟩,
       ⟨exceptionModel.reading.source, .relatedProvision, "适用两项例外。"⟩,
       ⟨art15p1, .relatedProvision, "管辖放弃的主体及形式。"⟩]
     externalFacts := ["本案放弃表示及其归属、主动起诉和反诉直接关联性。"] }, canInvoke⟩

@[legal_source] def art14p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 14, "3"⟩
  quotation := "外交代表免受强制执行，但对前款所列情况，强制执行对其人身和寓所不构成侵犯的，不在此限。"

@[legal_source] def art15p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 15, "3"⟩
  quotation := "放弃民事管辖豁免或者行政管辖豁免，不包括对判决的执行也放弃豁免。放弃对判决执行的豁免须另作明确表示。"

/-- 侵及人身、侵及寓所以及另作有效明示放弃均须独立查明。 -/
@[legal_model] structure Measure where
  invadesPerson : FactStatus
  invadesResidence : FactStatus
  separateExpressWaiver : FactStatus

@[legal_model] def executionImmune (p : Person) (s : Suit) (m : Measure) : FactStatus :=
  let exception := ((listed s).and m.invadesPerson.not).and m.invadesResidence.not
  ((eligible p).and exception.not).and m.separateExpressWaiver.not

@[legal_model] def executionModel : LegalModel (Person → Suit → Measure → FactStatus) :=
  ⟨{ source := art14p3, methods := [.literal, .systematic]
     conclusion := "前款所列情况仅指两项诉讼，且人身、寓所均不受侵犯。管辖放弃不替代执行放弃。"
     scopeNote := "只判断判决执行豁免。豁免被排除也不授权侵犯人身或寓所。"
     supporting := [⟨exceptionModel.reading.source, .relatedProvision, "前款指向列举诉讼。"⟩,
       ⟨eligibilityModel.reading.source, .relatedProvision, "公务限制仅明列民事、行政管辖豁免。"⟩,
       ⟨art15p3, .relatedProvision, "执行放弃须另作明确表示。"⟩]
     externalFacts := ["具体执行措施对人身与寓所的影响、另行明示放弃的有效性。"] },
   executionImmune⟩

/-! ## 成立条件与边界 -/

@[legal_auxiliary "三值逻辑辅助引理，不涉及具体法律判断"]
private theorem or_yes (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑辅助引理，不涉及具体法律判断"]
private theorem not_yes (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

@[legal_auxiliary "三值逻辑辅助引理，不涉及具体法律判断"]
private theorem not_no (x : FactStatus) :
    x.not = .negated ↔ x = .established := by cases x <;> decide

@[legal_auxiliary "三值逻辑辅助引理，不涉及具体法律判断"]
private theorem and_no (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

/-- 家属须共同生活，本人无此要求。两类主体都须排除国籍与永久居留。 -/
theorem eligible_iff (p : Person) :
    eligible p = .established ↔
      ((p.staff = .established ∨ (p.spouse = .established ∨ p.minorChild = .established) ∧
        p.livesWithStaff = .established) ∧ p.chinese = .negated) ∧
        p.permanentResident = .negated := by
  simp only [eligible, FactStatus.and_eq_established_iff, or_yes, not_yes]

/-- 私人利益不能仅由职业或商业性质推定。 -/
theorem prohibited_iff (c g p b : FactStatus) :
    prohibited c g p b = .established ↔
      (c = .established ∧ g = .established) ∧ (p = .established ∨ b = .established) := by
  simp only [prohibited, FactStatus.and_eq_established_iff, or_yes]

/-- 私人继承不依赖活动事实，职业或商业活动须满足转引的全部条件。 -/
theorem listed_iff (s : Suit) :
    listed s = .established ↔ s.privateSuccession = .established ∨
      (s.concernsActivity = .established ∧ s.official = .negated) ∧
      (s.inChina = .established ∧ s.privateGain = .established) ∧
      (s.professional = .established ∨ s.commercial = .established) := by
  simp only [listed, or_yes, FactStatus.and_eq_established_iff, not_yes, prohibited_iff]

/-- 公务行为下第二项不成立，只需再排除私人继承及两条独立的程序阻却路径。 -/
theorem canInvoke_iff (p : Person) (s : Suit) (a : Plea) :
    canInvoke p s a = .established ↔
      (((eligible p = .established ∧ s.official = .established) ∧
        s.privateSuccession = .negated) ∧
        (a.sendingGovernment = .negated ∨ a.expressWaiver = .negated)) ∧
        (a.initiated = .negated ∨ a.directlyRelatedCounterclaim = .negated) := by
  cases h : s.official <;>
    simp [canInvoke, listed, h, FactStatus.and_eq_established_iff, not_yes,
      FactStatus.or_eq_negated_iff, and_no, not_no]

/-- 保留执行豁免须排除另行放弃，并排除列举情形或确认至少一项侵犯。 -/
theorem executionImmune_iff (p : Person) (s : Suit) (m : Measure) :
    executionImmune p s m = .established ↔
      (eligible p = .established ∧
        ((listed s = .negated ∨ m.invadesPerson = .established) ∨
          m.invadesResidence = .established)) ∧ m.separateExpressWaiver = .negated := by
  simp only [executionImmune, FactStatus.and_eq_established_iff, not_yes, and_no, not_no]

/-- 仅有另行放弃的证据缺口时，不能推定仍享有或已经失去执行豁免。 -/
theorem execution_unresolved (p : Person) (s : Suit) (m : Measure)
    (hp : eligible p = .established) (hs : listed s = .negated)
    (hm : m.separateExpressWaiver = .undetermined) :
    executionImmune p s m = .undetermined := by
  rw [executionImmune, hp, hs, hm]
  rfl

/-- 初筛 76ab3bf5ec4e 的一般化。任意管辖放弃与反诉状态都不改变此分离。 -/
theorem private_unlisted_split (p : Person) (s : Suit) (a : Plea) (m : Measure)
    (hp : eligible p = .established) (ho : s.official = .negated)
    (hs : listed s = .negated) (hm : m.separateExpressWaiver = .negated) :
    canInvoke p s a = .negated ∧ executionImmune p s m = .established := by
  rw [canInvoke, executionImmune, hp, ho, hs, hm]
  exact ⟨rfl, rfl⟩

/-- 合成回归。行政技术人员本人、共同生活与分居的配偶、未成年子女及身份边界。 -/
example :
    let p : Person := ⟨.established, .negated, .negated, .negated, .negated, .negated⟩
    let spouse := { p with staff := .negated, spouse := .established, livesWithStaff := .established }
    eligible p = .established ∧ eligible spouse = .established ∧
    eligible { spouse with livesWithStaff := .negated } = .negated ∧
    eligible { spouse with spouse := .negated, minorChild := .established } = .established ∧
    eligible { p with chinese := .established } = .negated ∧
    eligible { p with permanentResident := .established } = .negated ∧
    eligible { p with permanentResident := .undetermined } = .undetermined := by decide

/-- 合成回归。私人租房与继承、境内商业活动只在相应事实发生变化时进入执行例外。 -/
example :
    let p : Person := ⟨.established, .negated, .negated, .negated, .negated, .negated⟩
    let rent : Suit := ⟨.negated, .negated, .negated, .established, .negated, .negated, .negated⟩
    let trade := { rent with concernsActivity := .established, commercial := .established, privateGain := .established }
    let m : Measure := ⟨.negated, .negated, .negated⟩
    let a : Plea := ⟨.negated, .negated, .negated, .negated⟩
    canInvoke p rent a = .negated ∧ executionImmune p rent m = .established ∧
    executionImmune p rent { m with separateExpressWaiver := .established } = .negated ∧
    executionImmune p { rent with privateSuccession := .established } m = .negated ∧
    executionImmune p trade m = .negated ∧
    executionImmune p { trade with privateGain := .negated } m = .established ∧
    executionImmune p trade { m with invadesPerson := .established } = .established ∧
    executionImmune p trade { m with invadesResidence := .established } = .established ∧
    executionImmune p trade { m with invadesResidence := .undetermined } = .undetermined := by decide

/-- 合成回归。公务案件中，单方表示、派遣国政府放弃和相关反诉的后果不同。 -/
example :
    let p : Person := ⟨.established, .negated, .negated, .negated, .negated, .negated⟩
    let s : Suit := ⟨.negated, .negated, .established, .established, .negated, .negated, .negated⟩
    let a : Plea := ⟨.negated, .established, .established, .negated⟩
    canInvoke p s a = .established ∧
    canInvoke p s { a with sendingGovernment := .established } = .negated ∧
    canInvoke p s { a with directlyRelatedCounterclaim := .established } = .negated ∧
    canInvoke p s { a with sendingGovernment := .undetermined } = .undetermined ∧
    executionImmune p s ⟨.negated, .negated, .negated⟩ = .established := by decide


/-! ## 补齐关联款项规则与 NormVerify 逐条明列对照（第14、15、20、25条） -/

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 14, "1"⟩
  quotation := "外交代表享有刑事管辖豁免。"

@[legal_source] def art14p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 14, "4"⟩
  quotation := "外交代表没有以证人身份作证的义务。"

/-- 第14条外交代表四款豁免规则项及第2款两项民事/行政例外。 -/
@[legal_model, legal_non_action] inductive Art14ImmunityRule where
  | criminalJurisdictionImmunity
  | civilAdminImmunityLead
  | privateSuccessionException
  | privateBusinessActivityException
  | executionImmunity
  | witnessExemption
  deriving DecidableEq, Repr

@[legal_model] def art14p1Scope : LegalModel (List Art14ImmunityRule) :=
  art14p1.literalModel "外交代表享有刑事管辖豁免。" "对应第14条第1款。" [.criminalJurisdictionImmunity]
@[legal_model] def art14p1Mapping : LegalModel.EnumerationMapping art14p1Scope :=
  art14p1Scope.mapSingle "外交代表享有刑事管辖豁免"
@[norm_projection] def art14p1Projection : LegalModel.EnumerationProjection art14p1Scope :=
  art14p1Mapping.statement .exemption "外交代表"
    (decode := art14p1Mapping.decodeWrapped "外交代表")

@[legal_model] def art14p2Scope : LegalModel (List Art14ImmunityRule) :=
  ⟨exceptionModel.reading, [.civilAdminImmunityLead]⟩
@[legal_model] def art14p2Mapping : LegalModel.EnumerationMapping art14p2Scope :=
  art14p2Scope.mapSingle "外交代表享有民事管辖豁免和行政管辖豁免，但下列各项除外"
@[norm_projection] def art14p2Projection : LegalModel.EnumerationProjection art14p2Scope :=
  art14p2Mapping.statement .exemption "外交代表"
    (decode := art14p2Mapping.decodeWrapped "外交代表" "，但下列各项除外")
    (exceptions :=
      ["外交代表以私人身份进行的遗产继承的诉讼",
       "外交代表违反第二十五条第三项规定在中国境内从事公务范围以外的职业或者商业活动的诉讼"])

@[legal_model] def art14p2Item1Scope : LegalModel (List Art14ImmunityRule) :=
  succession.literalModel "第14条第2款第1项私人身份遗产继承诉讼例外。" "对应第14条第2款第1项。" [.privateSuccessionException]
@[legal_model] def art14p2Item1Mapping : LegalModel.EnumerationMapping art14p2Item1Scope :=
  art14p2Item1Scope.mapSingle "外交代表以私人身份进行的遗产继承的诉讼"

@[legal_model] def art14p2Item2Scope : LegalModel (List Art14ImmunityRule) :=
  activity.literalModel "第14条第2款第2项境内公务外职业或商业活动诉讼例外。" "对应第14条第2款第2项。" [.privateBusinessActivityException]
@[legal_model] def art14p2Item2Mapping : LegalModel.EnumerationMapping art14p2Item2Scope :=
  art14p2Item2Scope.mapSingle "外交代表违反第二十五条第三项规定在中国境内从事公务范围以外的职业或者商业活动的诉讼"

@[legal_model] def art14p3Scope : LegalModel (List Art14ImmunityRule) :=
  ⟨executionModel.reading, [.executionImmunity]⟩
@[legal_model] def art14p3Mapping : LegalModel.EnumerationMapping art14p3Scope :=
  art14p3Scope.mapSingle "外交代表免受强制执行，但对前款所列情况，强制执行对其人身和寓所不构成侵犯的，不在此限"
@[norm_projection] def art14p3Projection : LegalModel.EnumerationProjection art14p3Scope :=
  art14p3Mapping.statement .exemption "外交代表"
    (decode := art14p3Mapping.decodeWrapped "外交代表" "，但对前款所列情况，强制执行对其人身和寓所不构成侵犯的，不在此限")
    (exceptions := ["对前款所列情况，强制执行对其人身和寓所不构成侵犯的，不在此限"])

@[legal_model] def art14p4Scope : LegalModel (List Art14ImmunityRule) :=
  art14p4.literalModel "外交代表没有以证人身份作证的义务。" "对应第14条第4款。" [.witnessExemption]
@[legal_model] def art14p4Mapping : LegalModel.EnumerationMapping art14p4Scope :=
  art14p4Scope.mapSingle "外交代表没有以证人身份作证的义务"
@[norm_projection] def art14p4Projection : LegalModel.EnumerationProjection art14p4Scope :=
  art14p4Mapping.statement .exemption "外交代表"
    (decode := art14p4Mapping.decodeWrapped "外交代表")

/-- 第15条三款管辖豁免放弃、反诉限制与执行豁免另行放弃。 -/
@[legal_model, legal_non_action] inductive Art15WaiverRule where
  | expressJurisdictionWaiver
  | counterclaimBarOnInitiation
  | separateExecutionWaiver
  deriving DecidableEq, Repr

@[legal_model] def art15p1Scope : LegalModel (List Art15WaiverRule) :=
  art15p1.literalModel "派遣国政府可以明确表示放弃外交代表和第20条规定人员的管辖豁免。" "对应第15条第1款。" [.expressJurisdictionWaiver]
@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Scope :=
  art15p1Scope.mapSingle "外交代表和第二十条规定享有豁免的人员的管辖豁免可以由派遣国政府明确表示放弃"
@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Scope :=
  art15p1Mapping.statement .authority "派遣国政府"
    (decode := art15p1Mapping.decodeExact
      "可以明确表示放弃外交代表和第二十条规定享有豁免的人员的管辖豁免"
      "外交代表和第二十条规定享有豁免的人员的管辖豁免可以由派遣国政府明确表示放弃")

@[legal_model] def art15p2Scope : LegalModel (List Art15WaiverRule) :=
  ⟨pleaModel.reading, [.counterclaimBarOnInitiation]⟩
@[legal_model] def art15p2Mapping : LegalModel.EnumerationMapping art15p2Scope :=
  art15p2Scope.mapSingle "外交代表和第二十条规定享有豁免的人员如果主动提起诉讼，对与本诉直接有关的反诉，不得援用管辖豁免"
@[norm_projection] def art15p2Projection : LegalModel.EnumerationProjection art15p2Scope :=
  art15p2Mapping.statement .prohibition "外交代表和第二十条规定享有豁免的人员"
    (decode := art15p2Mapping.decodeWrapped "外交代表和第二十条规定享有豁免的人员如果主动提起诉讼，对与本诉直接有关的反诉，")
    (prerequisites := ["主动提起诉讼"])
    (territorialScope := some "对与本诉直接有关的反诉")

@[legal_model] def art15p3Scope : LegalModel (List Art15WaiverRule) :=
  art15p3.literalModel "放弃民事或行政管辖豁免不包括对判决执行的豁免，须另作明确表示。" "对应第15条第3款。" [.separateExecutionWaiver]
@[legal_model] def art15p3Mapping : LegalModel.EnumerationMapping art15p3Scope :=
  art15p3Scope.mapSingle "放弃民事管辖豁免或者行政管辖豁免，不包括对判决的执行也放弃豁免。放弃对判决执行的豁免须另作明确表示"
@[norm_projection] def art15p3Projection : LegalModel.EnumerationProjection art15p3Scope :=
  art15p3Mapping.statement .procedure "派遣国政府"
    (decode := art15p3Mapping.decodeWrapped "放弃民事管辖豁免或者行政管辖豁免，不包括对判决的执行也放弃豁免。")
    (prerequisites := ["放弃民事管辖豁免或者行政管辖豁免"])

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 20, "1"⟩
  quotation := "与外交代表共同生活的配偶及未成年子女，如果不是中国公民，享有第十二条至第十八条所规定的特权与豁免。"

@[legal_source] def art20p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", .ordinary 20, "4"⟩
  quotation := "使馆人员的私人服务员如果不是中国公民并且不是在中国永久居留的，其受雇所得的报酬免纳所得税。"

/-- 第20条各款使馆其他人员及家属特权与豁免规则项。 -/
@[legal_model, legal_non_action] inductive Art20PrivilegeRule where
  | diplomatFamilyPrivileges
  | adminTechAndFamilyPrivileges
  | adminTechSettlingInDutyFree
  | serviceStaffOfficialImmunity
  | serviceStaffSalaryTaxExemption
  | serviceStaffSettlingInDutyFree
  | privateServantSalaryTaxExemption
  deriving DecidableEq, Repr

@[legal_model] def diplomatFamilyEligible (spouseOrMinorChild livesWithDiplomat chinese : FactStatus) :
    FactStatus :=
  (spouseOrMinorChild.and livesWithDiplomat).and chinese.not

@[legal_model] def art20p1Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  art20p1.literalModel
    "与外交代表共同生活的配偶及未成年子女如果不是中国公民，享有第十二条至第十八条所规定的特权与豁免。"
    "对应第20条第1款。"
    diplomatFamilyEligible
    (externalFacts := ["配偶或未成年子女身份、是否共同生活、是否中国公民"])

theorem diplomatFamilyEligible_iff (s l c : FactStatus) :
    diplomatFamilyEligible s l c = .established ↔
      s = .established ∧ l = .established ∧ c = .negated := by
  simp only [diplomatFamilyEligible, FactStatus.and_eq_established_iff, not_yes, and_assoc]

@[legal_model] def art20p1Scope : LegalModel (List Art20PrivilegeRule) :=
  ⟨art20p1Binding.reading, [.diplomatFamilyPrivileges]⟩
@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Scope :=
  art20p1Scope.mapSingle "与外交代表共同生活的配偶及未成年子女，如果不是中国公民，享有第十二条至第十八条所规定的特权与豁免"
@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Scope :=
  art20p1Mapping.statement .right "与外交代表共同生活的配偶及未成年子女"
    (decode := art20p1Mapping.decodeWrapped "与外交代表共同生活的配偶及未成年子女，如果不是中国公民，")
    (prerequisites := ["不是中国公民"])

@[legal_model] def art20p2MainScope : LegalModel (List Art20PrivilegeRule) :=
  ⟨eligibilityModel.reading, [.adminTechAndFamilyPrivileges]⟩
@[legal_model] def art20p2MainMapping : LegalModel.EnumerationMapping art20p2MainScope :=
  art20p2MainScope.mapSingle "使馆行政技术人员和与其共同生活的配偶及未成年子女，如果不是中国公民并且不是在中国永久居留的，享有第十二条至第十七条所规定的特权与豁免，但民事管辖豁免和行政管辖豁免，仅限于执行公务的行为"
@[norm_projection] def art20p2MainProjection : LegalModel.EnumerationProjection art20p2MainScope :=
  art20p2MainMapping.statement .right "使馆行政技术人员和与其共同生活的配偶及未成年子女"
    (decode := art20p2MainMapping.decodeWrapped "使馆行政技术人员和与其共同生活的配偶及未成年子女，如果不是中国公民并且不是在中国永久居留的，")
    (prerequisites := ["不是中国公民并且不是在中国永久居留的"])

@[legal_model] def art20p2GoodsScope : LegalModel (List Art20PrivilegeRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 20) "2"
    "使馆行政技术人员到任后半年内运进的安家物品享有第十八条第一款所规定的免税的特权。").literalModel
    "使馆行政技术人员到任后半年内运进的安家物品享有第18条第1款免税特权。"
    "对应第20条第2款第2句；半年期限按法定日历月核定。"
    [.adminTechSettlingInDutyFree]
@[legal_model] def art20p2GoodsMapping : LegalModel.EnumerationMapping art20p2GoodsScope :=
  art20p2GoodsScope.mapSingle "使馆行政技术人员到任后半年内运进的安家物品享有第十八条第一款所规定的免税的特权"
@[norm_projection] def art20p2GoodsProjection : LegalModel.EnumerationProjection art20p2GoodsScope :=
  art20p2GoodsMapping.statement .exemption "使馆行政技术人员"
    (decode := art20p2GoodsMapping.decodeWrapped "使馆行政技术人员")
    (prerequisites := ["到任后半年内运进安家物品"])
    (proceduralTiming := some "到任后半年内")

@[legal_model] def art20p3OfficialScope : LegalModel (List Art20PrivilegeRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 20) "3"
    "使馆服务人员如果不是中国公民并且不是在中国永久居留的，其执行公务的行为享有豁免，其受雇所得报酬免纳所得税。").literalModel
    "非中国公民且非在华永居的使馆服务人员执行公务的行为享有豁免。"
    "对应第20条第3款第1句前半段。"
    [.serviceStaffOfficialImmunity]
@[legal_model] def art20p3OfficialMapping : LegalModel.EnumerationMapping art20p3OfficialScope :=
  art20p3OfficialScope.mapSingle "使馆服务人员如果不是中国公民并且不是在中国永久居留的，其执行公务的行为享有豁免"
@[norm_projection] def art20p3OfficialProjection : LegalModel.EnumerationProjection art20p3OfficialScope :=
  art20p3OfficialMapping.statement .exemption "使馆服务人员"
    (decode := art20p3OfficialMapping.decodeWrapped "使馆服务人员如果不是中国公民并且不是在中国永久居留的，其")
    (prerequisites := ["不是中国公民并且不是在中国永久居留的"])

@[legal_model] def art20p3SalaryScope : LegalModel (List Art20PrivilegeRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 20) "3"
    "其受雇所得报酬免纳所得税。").literalModel
    "非中国公民且非在华永居的使馆服务人员受雇所得报酬免纳所得税。"
    "对应第20条第3款第1句后半段。"
    [.serviceStaffSalaryTaxExemption]
@[legal_model] def art20p3SalaryMapping : LegalModel.EnumerationMapping art20p3SalaryScope :=
  art20p3SalaryScope.mapSingle "其受雇所得报酬免纳所得税"
@[norm_projection] def art20p3SalaryProjection : LegalModel.EnumerationProjection art20p3SalaryScope :=
  art20p3SalaryMapping.statement .exemption "使馆服务人员"
    (decode := art20p3SalaryMapping.decodeWrapped "其")
    (prerequisites := ["不是中国公民并且不是在中国永久居留的"])

@[legal_model] def art20p3GoodsScope : LegalModel (List Art20PrivilegeRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 20) "3"
    "其到任后半年内运进的安家物品享有第十八条第一款所规定的免税的特权。").literalModel
    "使馆服务人员到任后半年内运进的安家物品享有第18条第1款免税特权。"
    "对应第20条第3款第2句。"
    [.serviceStaffSettlingInDutyFree]
@[legal_model] def art20p3GoodsMapping : LegalModel.EnumerationMapping art20p3GoodsScope :=
  art20p3GoodsScope.mapSingle "其到任后半年内运进的安家物品享有第十八条第一款所规定的免税的特权"
@[norm_projection] def art20p3GoodsProjection : LegalModel.EnumerationProjection art20p3GoodsScope :=
  art20p3GoodsMapping.statement .exemption "使馆服务人员"
    (decode := art20p3GoodsMapping.decodeWrapped "其")
    (prerequisites := ["到任后半年内运进安家物品"])
    (proceduralTiming := some "到任后半年内")

@[legal_model] def art20p4Scope : LegalModel (List Art20PrivilegeRule) :=
  art20p4.literalModel
    "非中国公民且非在华永居的使馆人员的私人服务员受雇所得的报酬免纳所得税。"
    "对应第20条第4款。"
    [.privateServantSalaryTaxExemption]
@[legal_model] def art20p4Mapping : LegalModel.EnumerationMapping art20p4Scope :=
  art20p4Scope.mapSingle "使馆人员的私人服务员如果不是中国公民并且不是在中国永久居留的，其受雇所得的报酬免纳所得税"
@[norm_projection] def art20p4Projection : LegalModel.EnumerationProjection art20p4Scope :=
  art20p4Mapping.statement .exemption "使馆人员的私人服务员"
    (decode := art20p4Mapping.decodeWrapped "使馆人员的私人服务员如果不是中国公民并且不是在中国永久居留的，其")
    (prerequisites := ["不是中国公民并且不是在中国永久居留的"])

/-- 第25条享有外交特权与豁免人员的统领主体与四项义务/禁止规范。 -/
@[legal_model, legal_non_action] inductive Art25ObligationRule where
  | privilegedPersonnelSubject
  | respectChineseLaws
  | noInterferenceInInternalAffairs
  | noPrivateProfessionalOrCommercialActivity
  | noIncompatibleUseOfPremises
  deriving DecidableEq, Repr

@[legal_model] def art25IntroScope : LegalModel (List Art25ObligationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 25) "1"
    "享有外交特权与豁免的人员：").literalModel
    "第25条统领主体为享有外交特权与豁免的人员。" "对应第25条统领句。" [.privilegedPersonnelSubject]
@[legal_model] def art25IntroMapping : LegalModel.EnumerationMapping art25IntroScope :=
  art25IntroScope.mapSingle "享有外交特权与豁免的人员"

@[legal_model] def art25Item1Scope : LegalModel (List Art25ObligationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 25) "1"
    "应当尊重中国的法律、法规；").literalModel
    "享有外交特权与豁免的人员应当尊重中国的法律、法规。" "对应第25条第1项。" [.respectChineseLaws]
@[legal_model] def art25Item1Mapping : LegalModel.EnumerationMapping art25Item1Scope :=
  art25Item1Scope.mapSingle "应当尊重中国的法律、法规"
@[norm_projection] def art25Item1Projection : LegalModel.EnumerationProjection art25Item1Scope :=
  art25Item1Mapping.statement .duty "享有外交特权与豁免的人员"
    (decode := art25Item1Mapping.decodeWrapped "应当")

@[legal_model] def art25Item2Scope : LegalModel (List Art25ObligationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 25) "1"
    "不得干涉中国的内政；").literalModel
    "享有外交特权与豁免的人员不得干涉中国的内政。" "对应第25条第2项。" [.noInterferenceInInternalAffairs]
@[legal_model] def art25Item2Mapping : LegalModel.EnumerationMapping art25Item2Scope :=
  art25Item2Scope.mapSingle "不得干涉中国的内政"
@[norm_projection] def art25Item2Projection : LegalModel.EnumerationProjection art25Item2Scope :=
  art25Item2Mapping.statement .prohibition "享有外交特权与豁免的人员"
    (decode := art25Item2Mapping.decodeWrapped "不得")

@[legal_model] def art25Item3Scope : LegalModel (List Art25ObligationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 25) "1"
    "不得在中国境内为私人利益从事任何职业或者商业活动；").literalModel
    "享有外交特权与豁免的人员不得在中国境内为私人利益从事任何职业或者商业活动。" "对应第25条第3项。" [.noPrivateProfessionalOrCommercialActivity]
@[legal_model] def art25Item3Mapping : LegalModel.EnumerationMapping art25Item3Scope :=
  art25Item3Scope.mapSingle "不得在中国境内为私人利益从事任何职业或者商业活动"
@[norm_projection] def art25Item3Projection : LegalModel.EnumerationProjection art25Item3Scope :=
  art25Item3Mapping.statement .prohibition "享有外交特权与豁免的人员"
    (decode := art25Item3Mapping.decodeWrapped "不得")

@[legal_model] def art25Item4Scope : LegalModel (List Art25ObligationRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_011", "1986-09-05"⟩ (.ordinary 25) "1"
    "不得将使馆馆舍和使馆工作人员寓所充作与使馆职务不相符合的用途。").literalModel
    "享有外交特权与豁免的人员不得将使馆馆舍和使馆工作人员寓所充作与使馆职务不相符合的用途。" "对应第25条第4项。" [.noIncompatibleUseOfPremises]
@[legal_model] def art25Item4Mapping : LegalModel.EnumerationMapping art25Item4Scope :=
  art25Item4Scope.mapSingle "不得将使馆馆舍和使馆工作人员寓所充作与使馆职务不相符合的用途"
@[norm_projection] def art25Item4Projection : LegalModel.EnumerationProjection art25Item4Scope :=
  art25Item4Mapping.statement .prohibition "享有外交特权与豁免的人员"
    (decode := art25Item4Mapping.decodeWrapped "不得")

end CnLaw.Semantics.DiplomaticPrivileges
