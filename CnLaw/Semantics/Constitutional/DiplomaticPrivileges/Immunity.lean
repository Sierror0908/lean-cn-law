import CnLaw.Kernel.LegalModel.Attributes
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

@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨20, 0⟩, "2"⟩
  quotation := "使馆行政技术人员和与其共同生活的配偶及未成年子女，如果不是中国公民并且不是在中国永久居留的，享有第十二条至第十七条所规定的特权与豁免，但民事管辖豁免和行政管辖豁免，仅限于执行公务的行为。"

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
  ⟨{ source := art20p2, methods := [.literal]
     conclusion := "共同生活修饰配偶、未成年子女。两项消极身份条件同时适用于本人和家属。"
     scopeNote := "仅判断第20条第2款首句主体范围。"
     externalFacts := ["行政技术人员身份、亲属关系、年龄、共同生活、国籍及在华永久居留。"] },
   eligible⟩

@[legal_source] def art25item3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨25, 0⟩, "1"⟩
  quotation := "不得在中国境内为私人利益从事任何职业或者商业活动；"

/-- 对享有外交特权与豁免的人员，判断同一活动是否落入第25条第3项禁令。 -/
@[legal_model] def prohibited (inChina privateGain professional commercial : FactStatus) : FactStatus :=
  (inChina.and privateGain).and (professional.or commercial)

@[legal_model] def prohibitionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25item3, methods := [.literal]
     conclusion := "职业与商业活动择一即可，均须在中国境内且为私人利益。"
     scopeNote := "只判断享有外交特权与豁免人员的活动，未直接判断诉讼性质。"
     externalFacts := ["活动地点、利益归属、职业或商业性质。"] }, prohibited⟩

@[legal_source] def art14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨14, 0⟩, "2"⟩
  quotation := "外交代表享有民事管辖豁免和行政管辖豁免，但下列各项除外："

@[legal_source] def succession : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨14, 0⟩, "2"⟩
  quotation := "（一）外交代表以私人身份进行的遗产继承的诉讼；"

@[legal_source] def activity : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨14, 0⟩, "2"⟩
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
  ⟨{ source := art14p2, methods := [.literal, .systematic]
     conclusion := "两项并列。第二项须诉涉该活动、公务范围以外且违反转引禁令。"
     scopeNote := "提取民事、行政诉讼的列举事由，供管辖与执行分别使用。"
     supporting := [⟨succession, .relatedProvision, "第一项限私人身份继承。"⟩,
       ⟨activity, .relatedProvision, "第二项明示公务范围及转致。"⟩,
       ⟨art25item3, .relatedProvision, "转致保留私人利益要件。"⟩]
     externalFacts := ["诉讼标的、继承身份、公务范围与活动事实。"] }, listed⟩

@[legal_source] def art15p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨15, 0⟩, "1"⟩
  quotation := "外交代表和第二十条规定享有豁免的人员的管辖豁免可以由派遣国政府明确表示放弃。"

@[legal_source] def art15p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨15, 0⟩, "2"⟩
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
     supporting := [⟨art20p2, .relatedProvision, "主体与公务限制。"⟩,
       ⟨art14p2, .relatedProvision, "适用两项例外。"⟩,
       ⟨art15p1, .relatedProvision, "管辖放弃的主体及形式。"⟩]
     externalFacts := ["本案放弃表示及其归属、主动起诉和反诉直接关联性。"] }, canInvoke⟩

@[legal_source] def art14p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨14, 0⟩, "3"⟩
  quotation := "外交代表免受强制执行，但对前款所列情况，强制执行对其人身和寓所不构成侵犯的，不在此限。"

@[legal_source] def art15p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", ⟨15, 0⟩, "3"⟩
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
     supporting := [⟨art14p2, .relatedProvision, "前款指向列举诉讼。"⟩,
       ⟨art20p2, .relatedProvision, "公务限制仅明列民事、行政管辖豁免。"⟩,
       ⟨art15p3, .relatedProvision, "执行放弃须另作明确表示。"⟩]
     externalFacts := ["具体执行措施对人身与寓所的影响、另行明示放弃的有效性。"] },
   executionImmune⟩

/-! ## 成立条件与边界 -/

private theorem or_yes (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

private theorem not_yes (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

private theorem not_no (x : FactStatus) :
    x.not = .negated ↔ x = .established := by cases x <;> decide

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

end CnLaw.Semantics.DiplomaticPrivileges
