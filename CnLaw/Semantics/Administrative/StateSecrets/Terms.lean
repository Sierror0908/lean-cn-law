import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保守国家秘密法》第二章 · 保密期限与解密
2024年2月27日第二次修订，2024年5月1日起施行。
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_4870c40a6f8249389684d03786d41639.html

依次核对第14、20条的一般年限与正式公布，第23条的通知，第24条的延长及自行解密。
末节另列国家保密局令2025年第1号《国家秘密定密管理规定》第43条第1款
（2025年3月18日公布，2025年5月1日起施行），不溯用于此前。
https://www.gjbmj.gov.cn/n1/2025/1212/c461457-40623278.html
事实待定不等于否定。只检查列明的要件，不从解密推出可以公开。
-/
namespace CnLaw.Semantics.StateSecrets.Terms
open CnLaw CnLaw.Organization

@[legal_source] def grades : LawSource.SourceText where
  provision := ⟨.registered "cn_04_013", "2024-02-27", 14, "1"⟩
  quotation := "国家秘密的密级分为绝密、机密、秘密三级。"

/-- 已核定的绝密、机密、秘密三级，不从损害事实自动评定。 -/
@[legal_model, legal_non_action] inductive Grade where
  | top | confidential | secret
  deriving DecidableEq

@[legal_model] def listedGrades : LegalModel (List Grade) :=
  ⟨{ source := grades, methods := [.literal]
     conclusion := "按第14条第1款逐项列出三个密级。"
     scopeNote := "只列类别，不判断具体事项应定的密级。" },
    [.top, .confidential, .secret]⟩

@[legal_model] def gradeMapping : LegalModel.EnumerationMapping listedGrades where
  entries := [("绝密", [.top]), ("机密", [.confidential]), ("秘密", [.secret])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_source] def limits : LawSource.SourceText where
  provision := ⟨.registered "cn_04_013", "2024-02-27", 20, "2"⟩
  quotation := "国家秘密的保密期限，除另有规定外，绝密级不超过三十年，机密级不超过二十年，秘密级不超过十年。"

@[legal_model] def years : Grade → Nat
  | .top => 30
  | .confidential => 20
  | .secret => 10

@[legal_model] def listedCaps : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := limits, methods := [.literal, .systematic]
     supporting := [⟨grades, .relatedProvision, "密级取第14条第1款所列三级。"⟩]
     conclusion := "逐级配对一般上限，单位为年，含本数。"
     scopeNote := "仅列一般上限，另有规定时不据此判断。" },
    listedGrades.expected.map (fun g => (g, years g))⟩

@[legal_model] def capMapping : LegalModel.EnumerationMapping listedCaps where
  entries := [("绝密级不超过三十年", [(.top, 30)]),
    ("机密级不超过二十年", [(.confidential, 20)]), ("秘密级不超过十年", [(.secret, 10)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 仅问是否违反本款一般上限。整年数之外有正余期时，恰满上限再多一天也超限。 -/
@[legal_model] def exceeds (g : Grade) (whole : Nat) (extra : Bool) (special : FactStatus) :
    FactStatus :=
  special.not.and (.ofBool (decide (years g < whole) || (whole == years g && extra)))

@[legal_model] def limitReading : LegalModel (Grade → Nat → Bool → FactStatus → FactStatus) :=
  ⟨{ source := limits, methods := [.literal, .systematic]
     supporting := [⟨grades, .relatedProvision, "第14条第1款提供适用三个年限的密级分类。"⟩]
     conclusion := "不超过含本数，另有规定排除一般上限的适用，不表示特别规定下合规。"
     scopeNote := "限具体期限，不判断必要性、长期定密或个案起算日。"
     assumptions := ["从法定起点按周年分解，余期小于一年，不按每年365天折算。"]
     externalFacts := ["密级、完整周年数、是否有正余期、是否另有适用规定。"] }, exceeds⟩

theorem grade_limits (g : Grade) :
    (years g = 30 ↔ g = .top) ∧ (years g = 20 ↔ g = .confidential) ∧
    (years g = 10 ↔ g = .secret) := by cases g <;> decide

theorem exceeds_iff (g : Grade) (n : Nat) (e : Bool) (s : FactStatus) :
    exceeds g n e s = .established ↔
      s = .negated ∧ (years g < n ∨ n = years g ∧ e = true) := by
  cases s <;> simp [exceeds, FactStatus.and_eq_established_iff, FactStatus.not, FactStatus.ofBool]
    <;> split <;> simp_all

theorem exception_blocks (g : Grade) (n : Nat) (e : Bool) :
    exceeds g n e .established = .negated := rfl

example :
    exceeds .top 30 false .negated = .negated ∧ exceeds .top 30 true .negated = .established ∧
    exceeds .confidential 20 false .negated = .negated ∧
    exceeds .confidential 21 false .negated = .established ∧
    exceeds .secret 9 true .negated = .negated ∧ exceeds .secret 10 false .negated = .negated ∧
    exceeds .secret 10 true .negated = .established ∧
    exceeds .secret 11 false .undetermined = .undetermined ∧
    exceeds .secret 0 false .negated = .negated := by decide

@[legal_source] def publication : LawSource.SourceText where
  provision := ⟨.registered "cn_04_013", "2024-02-27", 20, "4"⟩
  quotation := "机关、单位对在决定和处理有关事项工作过程中确定需要保密的事项，根据工作需要决定公开的，正式公布时即视为解密。"

/-- 依次为工作过程中确定需保密、因工作需要决定公开、已经正式公布。 -/
@[legal_model] def deemed (inProcess decision announced : FactStatus) : FactStatus :=
  inProcess.and (decision.and announced)

@[legal_model] def publicationReading : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := publication, methods := [.literal]
     conclusion := "决定公开与正式公布是两个节点，只有后者到达才触发本款视为解密。"
     scopeNote := "限机关、单位在决定和处理有关事项过程中确定需保密的事项。"
     externalFacts := ["事项形成背景、工作需要及公开决定、正式公布事实。"] }, deemed⟩

theorem deemed_iff (p d a : FactStatus) :
    deemed p d a = .established ↔ p = .established ∧ d = .established ∧ a = .established := by
  simp only [deemed, FactStatus.and_eq_established_iff]

example :
    deemed .established .established .negated = .negated ∧
    deemed .established .established .undetermined = .undetermined ∧
    deemed .established .established .established = .established := by decide

@[legal_source] def notice : LawSource.SourceText where
  provision := ⟨.registered "cn_04_013", "2024-02-27", 23, "2"⟩
  quotation := "国家秘密的密级、保密期限和知悉范围变更的，应当及时书面通知知悉范围内的机关、单位或者人员。"

/-- 针对一个拟通知对象，判断及时书面通知义务。重新确定不当然表示内容变更。 -/
@[legal_model] def noticeDue (grade term scope recipient : FactStatus) : FactStatus :=
  recipient.and (grade.or (term.or scope))

@[legal_model] def noticeReading : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := notice, methods := [.literal]
     conclusion := "三项列明变更的对象，任一内容变更即须及时书面通知范围内的对象。"
     scopeNote := "不判定通知是否及时送达或变更本身是否合法。"
     externalFacts := ["三项各自有无变更、机关单位或人员是否属于应通知的知悉范围。"] }, noticeDue⟩

@[legal_auxiliary "对三值事实的析取作真值表分解，供通知和延长证明复用，不判断法律要件。"]
private theorem eitherFact (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem noticeDue_iff (g t s r : FactStatus) :
    noticeDue g t s r = .established ↔
      r = .established ∧ (g = .established ∨ t = .established ∨ s = .established) := by
  simp only [noticeDue, FactStatus.and_eq_established_iff, eitherFact]

theorem term_change_only (r : FactStatus) :
    noticeDue .negated .established .negated r = r := by cases r <;> decide

@[legal_source] def expiry : LawSource.SourceText where
  provision := ⟨.registered "cn_04_013", "2024-02-27", 24, "2"⟩
  quotation := "国家秘密的保密期限已满的，自行解密。在保密期限内因保密事项范围调整不再作为国家秘密，或者公开后不会损害国家安全和利益，不需要继续保密的，应当及时解密；需要延长保密期限的，应当在原保密期限届满前重新确定密级、保密期限和知悉范围。提前解密或者延长保密期限的，由原定密机关、单位决定，也可以由其上级机关决定。"

/-- 对需要延长的事项，按职权角色检查决定主体与三项重定。比较最后完成时点与原届满时点。 -/
@[legal_model] def extension (responsible superior grade term scope : FactStatus)
    (completion : Option Ordering) : FactStatus :=
  let timely : FactStatus := match completion with
    | none => .undetermined
    | some ord => .ofBool (ord == .lt)
  (responsible.or superior).and (grade.and (term.and (scope.and timely)))

@[legal_model] def extensionReading : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Option Ordering → FactStatus) :=
  ⟨{ source := expiry, methods := [.literal, .systematic]
     conclusion := "由依法负责的机关、单位或有权的上级机关决定，密级、期限、知悉范围均须在原期限届满前重新确定。"
     scopeNote := "只检查上述要件，不推断机构沿革、延长需要、报批或通知。"
     assumptions := ["responsible 通常指原定密机关、单位。适用《中华人民共和国保守国家秘密法实施条例》第23条（2024年9月1日起施行）时，原机关、单位被撤销、合并或分立的，由承担其职能的机关、单位负责。没有相应机关、单位的，由其上级机关、单位或者同级保密行政管理部门指定的机关、单位负责。",
       "https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2024/art_8f6dddff03bf45eb907697833dab7eb9.html",
       "lt、eq、gt 分别表示早于、恰逢、晚于原届满时点，none 为时序未知。"]
     externalFacts := ["先依法核定决定者是否承担上述职责（responsible）及是否为第24条有权决定的上级机关（superior），按角色分别填报，未核定填待定。", "三项重定事实及完成时序。"] }, extension⟩

theorem extension_iff (o u g t s : FactStatus) (c : Option Ordering) :
    extension o u g t s c = .established ↔
      (o = .established ∨ u = .established) ∧ g = .established ∧ t = .established ∧
      s = .established ∧ c = some .lt := by
  cases c with
  | none => simp [extension, FactStatus.and_eq_established_iff]
  | some ord => cases ord <;> simp [extension, FactStatus.and_eq_established_iff, eitherFact,
      FactStatus.ofBool]

theorem unknown_completion (o u g t s : FactStatus) :
    extension o u g t s none ≠ .established := by simp [extension_iff]

example :
    extension .negated .established .established .established .established (some .lt) = .established ∧
    extension .established .negated .established .established .established (some .eq) = .negated ∧
    extension .established .negated .established .established .established (some .gt) = .negated ∧
    extension .established .negated .established .established .negated (some .lt) = .negated ∧
    extension .established .negated .established .established .established none = .undetermined := by
  decide

/-- 三项均及时重定且已排除上级机关路径时，结果完整保留负责主体资格的三值。 -/
theorem extension_responsible_status (r : FactStatus) :
    extension r .negated .established .established .established (some .lt) = r := by
  cases r <;> decide

-- 原单位撤销，非上级的新单位已依法承接职能（无承接者时依法获指定亦同）。
example : extension .established .negated .established .established
    .established (some .lt) = .established := by decide

-- 尚未核定承接或指定资格。
example : extension .undetermined .negated .established .established
    .established (some .lt) = .undetermined := by decide

-- 无关第三人，两项资格均已排除。
example : extension .negated .negated .established .established
    .established (some .lt) = .negated := by decide

-- 主体待核也不能推翻已知的逾时事实。
example : extension .undetermined .negated .established .established
    .established (some .eq) = .negated := by decide

/-! ## 第24条与配套规章的衔接
旧体检只观察法律字面是否列出日期、条件。本节计算规章明列的触发事实。
-/
@[legal_source] def forms : LawSource.SourceText where
  provision := ⟨.registered "cn_04_013", "2024-02-27", 20, "3"⟩
  quotation := "机关、单位应当根据工作需要，确定具体的保密期限、解密时间或者解密条件。"

@[legal_source] def management : LawSource.SourceText where
  provision := ⟨.pending "gjbmj-2025-1" "国家秘密定密管理规定", "2025-05-01", 43, "1"⟩
  quotation := "明确标注具体保密期限的国家秘密事项，保密期限已满，经原定密机关、单位审核未延长保密期限的，自行解密。解密时间已到或者符合解密条件的，自行解密。"

/-- 三条证据路径各自携带必要事实，避免将审核要件误加到日期和条件上。 -/
@[legal_model, legal_non_action] inductive Trigger where
  | markedTerm (expired reviewedWithoutExtension : FactStatus)
  | date (reached : FactStatus)
  | condition (met : FactStatus)
  deriving DecidableEq

/-- 只列规章所述触发事实均成立的完整组合。否定、待定仍是可输入的证据状态。 -/
@[legal_model] def listedTriggers : LegalModel (List Trigger) :=
  ⟨{ source := management, methods := [.literal, .systematic]
     supporting := [⟨forms, .relatedProvision, "第20条第3款区分期限、时间、条件。"⟩,
       ⟨expiry, .relatedProvision, "第24条第2款规定期满自行解密。"⟩]
     conclusion := "明标期限路径要求期满且审核未延长，时间已到与条件符合分别独立成项。"
     scopeNote := "限2025年5月1日起规章第43条第1款的肯定情形，不据缺证推定继续保密。"
     externalFacts := ["标注方式及各项触发事实须由外部核定。"] },
    [.markedTerm .established .established, .date .established, .condition .established]⟩

@[legal_model] def triggerMapping : LegalModel.EnumerationMapping listedTriggers where
  entries := [("保密期限已满，经原定密机关、单位审核未延长保密期限的",
      [.markedTerm .established .established]),
    ("解密时间已到", [.date .established]), ("符合解密条件", [.condition .established])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 只判断第43条第1款所列自行解密路径是否得到证实。 -/
@[legal_model] def automatic : Trigger → FactStatus
  | .markedTerm expired reviewed => expired.and reviewed
  | .date reached => reached
  | .condition met => met

@[legal_model] def automaticReading : LegalModel (Trigger → FactStatus) :=
  ⟨{ source := expiry, methods := [.systematic, .literal]
     supporting := [⟨forms, .relatedProvision, "第20条第3款区分三种表示方式。"⟩,
       ⟨management, .companionNorm, "2025年5月1日起，按第43条第1款分别核对各路径。"⟩]
     conclusion := "规章首句对明确标注具体期限的事项列出期满和原定密机关、单位审核未延长；次句分别以时间已到、条件符合为触发事实。"
     scopeNote := "不把审核缺证解释为法律上继续保密，不处理未标注且未书面通知、长期或提前解密。"
     externalFacts := ["适用的标注方式、是否届满、原定密机关单位审核未延长的事实、时间到达或条件成就。"] },
    automatic⟩

/-- 对全部证据组合，规章路径得到证实恰好对应明列的肯定情形。 -/
theorem automatic_iff_listed (t : Trigger) :
    automatic t = .established ↔ t ∈ listedTriggers.expected := by
  cases t with
  | markedTerm e r => cases e <;> cases r <;> decide
  | date f | condition f => cases f <;> decide

theorem marked_iff (e r : FactStatus) :
    automatic (.markedTerm e r) = .established ↔ e = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff e r

theorem date_and_condition (f : FactStatus) :
    automatic (.date f) = f ∧ automatic (.condition f) = f := by cases f <;> decide

/-- 规章第二句的两条正例，与首句期满但审核情况不明的证据状态不同。 -/
example :
    automatic (.markedTerm .established .undetermined) = .undetermined ∧
    automatic (.markedTerm .established .established) = .established ∧
    automatic (.date .established) = .established ∧
    automatic (.condition .established) = .established ∧
    automatic (.condition .negated) = .negated := by decide

/-! ## 逐条原文—规则机器核验投影（第14、20、23、24条） -/

/-- 第14、20、23、24条各款分句的规范核验标识。 -/
@[legal_model, legal_non_action] inductive TermsClause where
  | art14Para1ThreeGrades
  | art14Para2TopSecretDef
  | art14Para2ConfidentialDef
  | art14Para2SecretDef
  | art20Para1NecessaryTermOrCondition
  | art20Para2MaximumTerms
  | art20Para3DetermineTermTimeCondition
  | art20Para4FormalPublicationDeemedDeclassified
  | art23Para1TimelyChange
  | art23Para1ChangeAuthority
  | art23Para2WrittenNoticeOfChange
  | art24Para1AnnualReview
  | art24Para2AutoDeclassifyOnExpiry
  | art24Para2EarlyDeclassifyDuty
  | art24Para2ExtensionBeforeExpiry
  | art24Para2EarlyOrExtendAuthority
  deriving DecidableEq, Repr

@[legal_model] def art14Para1ClauseModel : LegalModel (List TermsClause) :=
  grades.literalModel
    "国家秘密的密级分为绝密、机密、秘密三级。"
    "仅核对第14条第1款。"
    [.art14Para1ThreeGrades]
@[legal_model] def art14Para1ClauseMap : LegalModel.EnumerationMapping art14Para1ClauseModel :=
  art14Para1ClauseModel.mapSingleExplicit "国家秘密的密级分为绝密、机密、秘密三级" [.art14Para1ThreeGrades]
@[norm_projection] def art14Para1Projection : LegalModel.EnumerationProjection art14Para1ClauseModel :=
  art14Para1ClauseMap.statement .composition "国家秘密的密级"
    (decode := art14Para1ClauseMap.decodeExact "分为绝密、机密、秘密三级" "国家秘密的密级分为绝密、机密、秘密三级")

@[legal_model] def art14Para2Rec1Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 14 "2"
    "绝密级国家秘密是最重要的国家秘密，泄露会使国家安全和利益遭受特别严重的损害；").literalModel
    "界定绝密级国家秘密标准。"
    "仅核对第14条第2款第1分句。"
    [.art14Para2TopSecretDef]
@[legal_model] def art14Para2Rec1Map : LegalModel.EnumerationMapping art14Para2Rec1Model :=
  art14Para2Rec1Model.mapSingleExplicit "绝密级国家秘密是最重要的国家秘密，泄露会使国家安全和利益遭受特别严重的损害" [.art14Para2TopSecretDef]
@[norm_projection] def art14Para2Rec1Projection : LegalModel.EnumerationProjection art14Para2Rec1Model :=
  art14Para2Rec1Map.statement .composition "绝密级国家秘密"
    (decode := art14Para2Rec1Map.decodeExact
      "是最重要的国家秘密，泄露会使国家安全和利益遭受特别严重的损害"
      "绝密级国家秘密是最重要的国家秘密，泄露会使国家安全和利益遭受特别严重的损害")

@[legal_model] def art14Para2Rec2Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 14 "2"
    "机密级国家秘密是重要的国家秘密，泄露会使国家安全和利益遭受严重的损害；").literalModel
    "界定机密级国家秘密标准。"
    "仅核对第14条第2款第2分句。"
    [.art14Para2ConfidentialDef]
@[legal_model] def art14Para2Rec2Map : LegalModel.EnumerationMapping art14Para2Rec2Model :=
  art14Para2Rec2Model.mapSingleExplicit "机密级国家秘密是重要的国家秘密，泄露会使国家安全和利益遭受严重的损害" [.art14Para2ConfidentialDef]
@[norm_projection] def art14Para2Rec2Projection : LegalModel.EnumerationProjection art14Para2Rec2Model :=
  art14Para2Rec2Map.statement .composition "机密级国家秘密"
    (decode := art14Para2Rec2Map.decodeExact
      "是重要的国家秘密，泄露会使国家安全和利益遭受严重的损害"
      "机密级国家秘密是重要的国家秘密，泄露会使国家安全和利益遭受严重的损害")

@[legal_model] def art14Para2Rec3Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 14 "2"
    "秘密级国家秘密是一般的国家秘密，泄露会使国家安全和利益遭受损害。").literalModel
    "界定秘密级国家秘密标准。"
    "仅核对第14条第2款第3分句。"
    [.art14Para2SecretDef]
@[legal_model] def art14Para2Rec3Map : LegalModel.EnumerationMapping art14Para2Rec3Model :=
  art14Para2Rec3Model.mapSingleExplicit "秘密级国家秘密是一般的国家秘密，泄露会使国家安全和利益遭受损害" [.art14Para2SecretDef]
@[norm_projection] def art14Para2Rec3Projection : LegalModel.EnumerationProjection art14Para2Rec3Model :=
  art14Para2Rec3Map.statement .composition "秘密级国家秘密"
    (decode := art14Para2Rec3Map.decodeExact
      "是一般的国家秘密，泄露会使国家安全和利益遭受损害"
      "秘密级国家秘密是一般的国家秘密，泄露会使国家安全和利益遭受损害")

@[legal_model] def art20Para1Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 20 "1"
    "国家秘密的保密期限，应当根据事项的性质和特点，按照维护国家安全和利益的需要，限定在必要的期限内；不能确定期限的，应当确定解密的条件。").literalModel
    "国家秘密保密期限应当限定在必要期限内，不能确定期限的应当确定解密条件。"
    "仅核对第20条第1款。"
    [.art20Para1NecessaryTermOrCondition]
@[legal_model] def art20Para1Map : LegalModel.EnumerationMapping art20Para1Model :=
  art20Para1Model.mapSingleExplicit
    "国家秘密的保密期限，应当根据事项的性质和特点，按照维护国家安全和利益的需要，限定在必要的期限内；不能确定期限的，应当确定解密的条件"
    [.art20Para1NecessaryTermOrCondition]
@[norm_projection] def art20Para1Projection : LegalModel.EnumerationProjection art20Para1Model :=
  art20Para1Map.statement .duty "机关、单位"

@[legal_model] def art20Para2ClauseModel : LegalModel (List TermsClause) :=
  limits.literalModel
    "除另有规定外，绝密、机密、秘密一般保密期限分别不超过三十年、二十年、十年。"
    "仅核对第20条第2款。"
    [.art20Para2MaximumTerms]
@[legal_model] def art20Para2ClauseMap : LegalModel.EnumerationMapping art20Para2ClauseModel :=
  art20Para2ClauseModel.mapSingleExplicit "国家秘密的保密期限，除另有规定外，绝密级不超过三十年，机密级不超过二十年，秘密级不超过十年" [.art20Para2MaximumTerms]
@[norm_projection] def art20Para2Projection : LegalModel.EnumerationProjection art20Para2ClauseModel :=
  art20Para2ClauseMap.statement .composition "国家秘密的保密期限"
    (decode := art20Para2ClauseMap.decodeExact
      "除另有规定外，绝密级不超过三十年，机密级不超过二十年，秘密级不超过十年"
      "国家秘密的保密期限，除另有规定外，绝密级不超过三十年，机密级不超过二十年，秘密级不超过十年")
    (exceptions := ["另有规定"])
    (quantityConstraint := some "绝密级不超过三十年，机密级不超过二十年，秘密级不超过十年")

@[legal_model] def art20Para3ClauseModel : LegalModel (List TermsClause) :=
  forms.literalModel
    "机关、单位应当根据工作需要确定具体的保密期限、解密时间或者解密条件。"
    "仅核对第20条第3款。"
    [.art20Para3DetermineTermTimeCondition]
@[legal_model] def art20Para3ClauseMap : LegalModel.EnumerationMapping art20Para3ClauseModel :=
  art20Para3ClauseModel.mapSingleExplicit "机关、单位应当根据工作需要，确定具体的保密期限、解密时间或者解密条件" [.art20Para3DetermineTermTimeCondition]
@[norm_projection] def art20Para3Projection : LegalModel.EnumerationProjection art20Para3ClauseModel :=
  art20Para3ClauseMap.statement .duty "机关、单位"
    (decode := art20Para3ClauseMap.decodeExact
      "应当根据工作需要，确定具体的保密期限、解密时间或者解密条件"
      "机关、单位应当根据工作需要，确定具体的保密期限、解密时间或者解密条件")

@[legal_model] def art20Para4ClauseModel : LegalModel (List TermsClause) :=
  publication.literalModel
    "决定和处理事项过程中确定需保密的事项决定公开的，正式公布时即视为解密。"
    "仅核对第20条第4款。"
    [.art20Para4FormalPublicationDeemedDeclassified]
@[legal_model] def art20Para4ClauseMap : LegalModel.EnumerationMapping art20Para4ClauseModel :=
  art20Para4ClauseModel.mapSingleExplicit
    "机关、单位对在决定和处理有关事项工作过程中确定需要保密的事项，根据工作需要决定公开的，正式公布时即视为解密"
    [.art20Para4FormalPublicationDeemedDeclassified]
@[norm_projection] def art20Para4Projection : LegalModel.EnumerationProjection art20Para4ClauseModel :=
  art20Para4ClauseMap.statement .effect "机关、单位"
    (decode := art20Para4ClauseMap.decodeExact
      "对在决定和处理有关事项工作过程中确定需要保密的事项，根据工作需要决定公开的，正式公布时即视为解密"
      "机关、单位对在决定和处理有关事项工作过程中确定需要保密的事项，根据工作需要决定公开的，正式公布时即视为解密")
    (prerequisites := ["在决定和处理有关事项工作过程中确定需要保密的事项", "根据工作需要决定公开"])
    (proceduralTiming := some "正式公布时")

@[legal_model] def art23Para1Rec1Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 23 "1"
    "国家秘密的密级、保密期限和知悉范围，应当根据情况变化及时变更。").literalModel
    "国家秘密的密级、保密期限和知悉范围应当根据情况变化及时变更。"
    "仅核对第23条第1款第1句。"
    [.art23Para1TimelyChange]
@[legal_model] def art23Para1Rec1Map : LegalModel.EnumerationMapping art23Para1Rec1Model :=
  art23Para1Rec1Model.mapSingleExplicit "国家秘密的密级、保密期限和知悉范围，应当根据情况变化及时变更" [.art23Para1TimelyChange]
@[norm_projection] def art23Para1Rec1Projection : LegalModel.EnumerationProjection art23Para1Rec1Model :=
  art23Para1Rec1Map.statement .duty "机关、单位"
    (proceduralTiming := some "及时")

@[legal_model] def art23Para1Rec2Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 23 "1"
    "国家秘密的密级、保密期限和知悉范围的变更，由原定密机关、单位决定，也可以由其上级机关决定。").literalModel
    "变更由原定密机关、单位决定，也可以由其上级机关决定。"
    "仅核对第23条第1款第2句。"
    [.art23Para1ChangeAuthority]
@[legal_model] def art23Para1Rec2Map : LegalModel.EnumerationMapping art23Para1Rec2Model :=
  art23Para1Rec2Model.mapSingleExplicit "国家秘密的密级、保密期限和知悉范围的变更，由原定密机关、单位决定，也可以由其上级机关决定" [.art23Para1ChangeAuthority]
@[norm_projection] def art23Para1Rec2Projection : LegalModel.EnumerationProjection art23Para1Rec2Model :=
  art23Para1Rec2Map.statement .authority "原定密机关、单位或其上级机关"
    (decode := art23Para1Rec2Map.decodeExact
      "决定国家秘密的密级、保密期限和知悉范围的变更"
      "国家秘密的密级、保密期限和知悉范围的变更，由原定密机关、单位决定，也可以由其上级机关决定")

@[legal_model] def art23Para2ClauseModel : LegalModel (List TermsClause) :=
  notice.literalModel
    "国家秘密密级、期限和知悉范围变更的，应当及时书面通知知悉范围内的机关、单位或人员。"
    "仅核对第23条第2款。"
    [.art23Para2WrittenNoticeOfChange]
@[legal_model] def art23Para2ClauseMap : LegalModel.EnumerationMapping art23Para2ClauseModel :=
  art23Para2ClauseModel.mapSingleExplicit "国家秘密的密级、保密期限和知悉范围变更的，应当及时书面通知知悉范围内的机关、单位或者人员"
  [.art23Para2WrittenNoticeOfChange]
@[norm_projection] def art23Para2Projection : LegalModel.EnumerationProjection art23Para2ClauseModel :=
  art23Para2ClauseMap.statement .duty "机关、单位"
    (prerequisites := ["国家秘密的密级、保密期限和知悉范围变更"])
    (proceduralTiming := some "及时")

@[legal_model] def art24Para1Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 24 "1"
    "机关、单位应当每年审核所确定的国家秘密。").literalModel
    "机关、单位应当每年审核所确定的国家秘密。"
    "仅核对第24条第1款。"
    [.art24Para1AnnualReview]
@[legal_model] def art24Para1Map : LegalModel.EnumerationMapping art24Para1Model :=
  art24Para1Model.mapSingleExplicit "机关、单位应当每年审核所确定的国家秘密" [.art24Para1AnnualReview]
@[norm_projection] def art24Para1Projection : LegalModel.EnumerationProjection art24Para1Model :=
  art24Para1Map.statement .duty "机关、单位"
    (decode := art24Para1Map.decodeExact "应当每年审核所确定的国家秘密" "机关、单位应当每年审核所确定的国家秘密")
    (proceduralTiming := some "每年")

@[legal_model] def art24Para2Rec1Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 24 "2"
    "国家秘密的保密期限已满的，自行解密。").literalModel
    "国家秘密的保密期限已满的自行解密。"
    "仅核对第24条第2款第1句。"
    [.art24Para2AutoDeclassifyOnExpiry]
@[legal_model] def art24Para2Rec1Map : LegalModel.EnumerationMapping art24Para2Rec1Model :=
  art24Para2Rec1Model.mapSingleExplicit "国家秘密的保密期限已满的，自行解密" [.art24Para2AutoDeclassifyOnExpiry]
@[norm_projection] def art24Para2Rec1Projection : LegalModel.EnumerationProjection art24Para2Rec1Model :=
  art24Para2Rec1Map.statement .effect "国家秘密"
    (decode := art24Para2Rec1Map.decodeExact "保密期限已满的，自行解密" "国家秘密的保密期限已满的，自行解密")
    (prerequisites := ["保密期限已满"])

@[legal_model] def art24Para2Rec2Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 24 "2"
    "在保密期限内因保密事项范围调整不再作为国家秘密，或者公开后不会损害国家安全和利益，不需要继续保密的，应当及时解密；").literalModel
    "保密期限内不再作为国家秘密或公开不损害国家安全利益的应当及时解密。"
    "仅核对第24条第2款第2句前段。"
    [.art24Para2EarlyDeclassifyDuty]
@[legal_model] def art24Para2Rec2Map : LegalModel.EnumerationMapping art24Para2Rec2Model :=
  art24Para2Rec2Model.mapSingleExplicit
    "在保密期限内因保密事项范围调整不再作为国家秘密，或者公开后不会损害国家安全和利益，不需要继续保密的，应当及时解密"
    [.art24Para2EarlyDeclassifyDuty]
@[norm_projection] def art24Para2Rec2Projection : LegalModel.EnumerationProjection art24Para2Rec2Model :=
  art24Para2Rec2Map.statement .duty "机关、单位"
    (prerequisites := ["在保密期限内", "因保密事项范围调整不再作为国家秘密，或者公开后不会损害国家安全和利益，不需要继续保密"])
    (proceduralTiming := some "及时")

@[legal_model] def art24Para2Rec3Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 24 "2"
    "需要延长保密期限的，应当在原保密期限届满前重新确定密级、保密期限和知悉范围。").literalModel
    "需要延长保密期限的应当在原保密期限届满前重新确定密级、保密期限和知悉范围。"
    "仅核对第24条第2款第2句后段。"
    [.art24Para2ExtensionBeforeExpiry]
@[legal_model] def art24Para2Rec3Map : LegalModel.EnumerationMapping art24Para2Rec3Model :=
  art24Para2Rec3Model.mapSingleExplicit "需要延长保密期限的，应当在原保密期限届满前重新确定密级、保密期限和知悉范围" [.art24Para2ExtensionBeforeExpiry]
@[norm_projection] def art24Para2Rec3Projection : LegalModel.EnumerationProjection art24Para2Rec3Model :=
  art24Para2Rec3Map.statement .duty "机关、单位"
    (prerequisites := ["需要延长保密期限"])
    (proceduralTiming := some "原保密期限届满前")

@[legal_model] def art24Para2Rec4Model : LegalModel (List TermsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_013", "2024-02-27"⟩ 24 "2"
    "提前解密或者延长保密期限的，由原定密机关、单位决定，也可以由其上级机关决定。").literalModel
    "提前解密或延长保密期限由原定密机关、单位决定，也可由其上级机关决定。"
    "仅核对第24条第2款末句。"
    [.art24Para2EarlyOrExtendAuthority]
@[legal_model] def art24Para2Rec4Map : LegalModel.EnumerationMapping art24Para2Rec4Model :=
  art24Para2Rec4Model.mapSingleExplicit "提前解密或者延长保密期限的，由原定密机关、单位决定，也可以由其上级机关决定" [.art24Para2EarlyOrExtendAuthority]
@[norm_projection] def art24Para2Rec4Projection : LegalModel.EnumerationProjection art24Para2Rec4Model :=
  art24Para2Rec4Map.statement .authority "原定密机关、单位或其上级机关"
    (decode := art24Para2Rec4Map.decodeExact
      "决定提前解密或者延长保密期限"
      "提前解密或者延长保密期限的，由原定密机关、单位决定，也可以由其上级机关决定")

end CnLaw.Semantics.StateSecrets.Terms
