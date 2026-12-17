import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国国家通用语言文字法》用语用字义务与法律责任

2000-10-31 第九届全国人大常委会第十八次会议通过，2025-12-27 第十四届全国人大常委会
第十九次会议修订，2026-01-01 施行。版别日取施行日（全国目录 `cn_02_036`）。
官方文本 https://www.npc.gov.cn/npc/c2/c30834/202512/t20251227_450731.html
固定镜像 `lexifina/china-law@8cfb75cf` 与官方文本在本文所建模条款上逐字一致。

第二章第十五、十六条给出应当使用国家通用语言文字的情形；第十八、十九条给出方言与
繁体字、异体字的许可；第四章第二十九、三十、三十一条给出违反第二章及干涉他人
学习使用国家通用语言文字的法律责任。

建模口径：未核实的情形保留 `undetermined`；「可以给予警告」是执法裁量，不升格为强制；
第二十九条与第三十条的竞合，制定法未规定优先规则，按多解释内核并列呈现并
证明真实分歧，不擅自添设前置条件消解。本模块不判断具体用字是否符合规范与标准，
也不整体评价合法性。
-/

namespace CnLaw.Semantics.CommonLanguage
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的成立条件，仅用于分解逐项核定结果，与具体法律无关"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第十五条：应当以国家通用语言文字为基本的用语用字的情形 -/

/-- 七项情形逐项核定；第七项以存在并适用该情形的法律、行政法规为外部核定输入。 -/
@[legal_model] structure UsageContext where
  broadcastFilmTv : FactStatus
  onlineAudiovisualOrPublication : FactStatus
  publicPlaceFacility : FactStatus
  signOrAdvertisement : FactStatus
  enterpriseOrInstitutionName : FactStatus
  goodsNamePackageDescription : FactStatus
  otherByLawOrRegulation : FactStatus

@[legal_source] def art15 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 15, "1"⟩
  quotation := "下列情形，应当以国家通用语言文字为基本的用语用字：\n（一）广播、电影、电视用语用字；\n（二）网络文艺节目、网络剧、网络电影等网络视听节目以及网络游戏等网络出版物用语用字；\n（三）公共场所的设施用字；\n（四）招牌、广告用字；\n（五）企业事业组织名称；\n（六）在境内销售的商品的名称、包装、说明；\n（七）法律、行政法规规定的其他情形。"

/-- 第15条按项核定的基本用语用字义务条件。各项可同时成立。 -/
@[legal_model, legal_non_action] inductive UsageCondition where
  | broadcastFilmTv
  | onlineAudiovisualOrPublication
  | publicPlaceFacility
  | signOrAdvertisement
  | enterpriseOrInstitutionName
  | goodsNamePackageDescription
  | otherByLawOrRegulation
  deriving DecidableEq

@[legal_model] def art15Conditions : LegalModel (List UsageCondition) :=
  ⟨{ source := art15
     methods := [.literal]
     conclusion := "按原文项号区分基本用语用字义务的独立条件，同一项内的表述合并核定。"
     scopeNote := "仅列条件类别，具体事实及依据需另行核定。第七项须有适用的法律、行政法规规定。" },
   [.broadcastFilmTv,
    .onlineAudiovisualOrPublication,
    .publicPlaceFacility,
    .signOrAdvertisement,
    .enterpriseOrInstitutionName,
    .goodsNamePackageDescription,
    .otherByLawOrRegulation]⟩

@[legal_model] def art15Mapping : LegalModel.EnumerationMapping art15Conditions where
  entries :=
    [("广播、电影、电视用语用字", [.broadcastFilmTv]),
     ("网络文艺节目、网络剧、网络电影等网络视听节目以及网络游戏等网络出版物用语用字", [.onlineAudiovisualOrPublication]),
     ("公共场所的设施用字", [.publicPlaceFacility]),
     ("招牌、广告用字", [.signOrAdvertisement]),
     ("企业事业组织名称", [.enterpriseOrInstitutionName]),
     ("在境内销售的商品的名称、包装、说明", [.goodsNamePackageDescription]),
     ("法律、行政法规规定的其他情形", [.otherByLawOrRegulation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 各项可重叠，任一项成立即产生基本用语用字义务。 -/
@[legal_model] def basicUsageRequired (c : UsageContext) : FactStatus :=
  art15Conditions.expected.foldr (fun item rest =>
    let fact := match item with
      | .broadcastFilmTv => c.broadcastFilmTv
      | .onlineAudiovisualOrPublication => c.onlineAudiovisualOrPublication
      | .publicPlaceFacility => c.publicPlaceFacility
      | .signOrAdvertisement => c.signOrAdvertisement
      | .enterpriseOrInstitutionName => c.enterpriseOrInstitutionName
      | .goodsNamePackageDescription => c.goodsNamePackageDescription
      | .otherByLawOrRegulation => c.otherByLawOrRegulation
    fact.or rest) .negated

@[legal_model] def art15Binding : LegalModel (UsageContext → FactStatus) :=
  LegalModel.mk
    { source := art15
      methods := [.literal]
      conclusion := "七项情形逐一核定，任一项成立即应以国家通用语言文字为基本的用语用字。"
      scopeNote := "只判断第十五条义务是否存在；不判断具体用字是否符合规范和标准，也不处理第十八、十九条许可。"
      assumptions := ["逐项独立输入；第七项以法律、行政法规已就该情形作出规定为核定内容，不因「等」字自动开放。"]
      externalFacts := ["各项情形是否成立；第七项所依据的法律、行政法规及其适用范围。"] }
    basicUsageRequired

theorem basicUsageRequired_iff (c : UsageContext) :
    basicUsageRequired c = .established ↔
      c.broadcastFilmTv = .established ∨
      c.onlineAudiovisualOrPublication = .established ∨
      c.publicPlaceFacility = .established ∨
      c.signOrAdvertisement = .established ∨
      c.enterpriseOrInstitutionName = .established ∨
      c.goodsNamePackageDescription = .established ∨
      c.otherByLawOrRegulation = .established := by
  simp [basicUsageRequired, art15Conditions, or_established_iff]

/-! ## 第十六条：国际展览、国际会议等的外文标识并用义务 -/

/-- 仅在境内举办的国际展览、国际会议等且标识等需要使用外国语言文字时触发。 -/
@[legal_model] def concurrentRequired (domesticIntlEvent foreignLangNeeded : FactStatus) : FactStatus :=
  domesticIntlEvent.and foreignLangNeeded

@[legal_source] def art16 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 16, "1"⟩
  quotation := "在境内举办的国际展览、国际会议等，其标识、标牌、宣传品等需要使用外国语言文字的，应当同时使用国家通用语言文字。"

@[legal_model] def art16Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.mk
    { source := art16
      methods := [.literal]
      conclusion := "境内国际展览、国际会议等的标识等需使用外文时，应当同时用国家通用语言文字。"
      scopeNote := "只判断并用义务是否触发；境外举办或无需外文时不适用，不判断并用是否达到规范和标准。"
      externalFacts := ["活动是否在境内举办及是否属于国际展览、国际会议等；标识、标牌、宣传品等是否需使用外国语言文字。"] }
    concurrentRequired

theorem concurrentRequired_iff (d f : FactStatus) :
    concurrentRequired d f = .established ↔ d = .established ∧ f = .established := by
  exact FactStatus.and_eq_established_iff d f

/-! ## 第十八条、第十九条：方言与繁体字、异体字的许可 -/

@[legal_source] def art18 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 18, "1"⟩
  quotation := "本章有关规定中，有下列情形的，可以使用方言：\n（一）国家机关工作人员执行公务时确需使用的；\n（二）经国务院广播电视主管部门或者省级人民政府广播电视主管部门批准的播音用语；\n（三）戏曲、影视等艺术形式中需要使用的；\n（四）出版、教学、研究中确需使用的。"

/-- 第18条按项核定的方言许可条件。各项可同时成立。 -/
@[legal_model, legal_non_action] inductive DialectCondition where
  | officialDutyNeed
  | approvedBroadcast
  | artsNeed
  | publishingTeachingResearchNeed
  deriving DecidableEq

@[legal_model] def art18Conditions : LegalModel (List DialectCondition) :=
  ⟨{ source := art18
     methods := [.literal]
     conclusion := "按原文项号区分方言许可的独立条件，同一项内的表述合并核定。"
     scopeNote := "仅列条件类别，具体事实及依据需另行核定。" },
   [.officialDutyNeed,
    .approvedBroadcast,
    .artsNeed,
    .publishingTeachingResearchNeed]⟩

@[legal_model] def art18Mapping : LegalModel.EnumerationMapping art18Conditions where
  entries :=
    [("国家机关工作人员执行公务时确需使用的", [.officialDutyNeed]),
     ("经国务院广播电视主管部门或者省级人民政府广播电视主管部门批准的播音用语", [.approvedBroadcast]),
     ("戏曲、影视等艺术形式中需要使用的", [.artsNeed]),
     ("出版、教学、研究中确需使用的", [.publishingTeachingResearchNeed])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第十八条四项许可，任一项成立即可使用方言。 -/
@[legal_model] def dialectPermitted (officialDutyNeed approvedBroadcast artsNeed
    publishingTeachingResearchNeed : FactStatus) : FactStatus :=
  art18Conditions.expected.foldr (fun item rest =>
    let fact := match item with
      | .officialDutyNeed => officialDutyNeed
      | .approvedBroadcast => approvedBroadcast
      | .artsNeed => artsNeed
      | .publishingTeachingResearchNeed => publishingTeachingResearchNeed
    fact.or rest) .negated

@[legal_model] def art18Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.mk
    { source := art18
      methods := [.literal]
      conclusion := "四项情形任一项成立即可使用方言；第二项须有法定机关批准。"
      scopeNote := "这是许可而非义务；是否据此满足第十五条「为基本用语用字」的要求属于解释问题，本模块不替执法机关决定。"
      externalFacts := ["执行公务确需、播音批准机关与批准、艺术形式需要、出版教学研究需要等事实。"] }
    dialectPermitted

theorem dialectPermitted_iff (a b c d : FactStatus) :
    dialectPermitted a b c d = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  simp [dialectPermitted, art18Conditions, or_established_iff]

@[legal_source] def art19 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 19, "1"⟩
  quotation := "本章有关规定中，有下列情形的，可以保留或者使用繁体字、异体字：\n（一）文物古迹；\n（二）姓氏中的异体字；\n（三）书法、篆刻等艺术作品；\n（四）题词和招牌的手书字；\n（五）出版、教学、研究中需要使用的；\n（六）经国务院有关部门批准的特殊情形。"

/-- 第19条按项核定的繁体字、异体字许可条件。各项可同时成立。 -/
@[legal_model, legal_non_action] inductive VariantCondition where
  | culturalRelic
  | surnameVariant
  | calligraphySealArt
  | handwrittenInscriptionSign
  | publishingTeachingResearchNeed
  | approvedSpecial
  deriving DecidableEq

@[legal_model] def art19Conditions : LegalModel (List VariantCondition) :=
  ⟨{ source := art19
     methods := [.literal]
     conclusion := "按原文项号区分繁体字、异体字许可的独立条件，同一项内的表述合并核定。"
     scopeNote := "仅列条件类别，具体事实及依据需另行核定。" },
   [.culturalRelic,
    .surnameVariant,
    .calligraphySealArt,
    .handwrittenInscriptionSign,
    .publishingTeachingResearchNeed,
    .approvedSpecial]⟩

@[legal_model] def art19Mapping : LegalModel.EnumerationMapping art19Conditions where
  entries :=
    [("文物古迹", [.culturalRelic]),
     ("姓氏中的异体字", [.surnameVariant]),
     ("书法、篆刻等艺术作品", [.calligraphySealArt]),
     ("题词和招牌的手书字", [.handwrittenInscriptionSign]),
     ("出版、教学、研究中需要使用的", [.publishingTeachingResearchNeed]),
     ("经国务院有关部门批准的特殊情形", [.approvedSpecial])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第十九条六项许可，任一项成立即可保留或使用繁体字、异体字。 -/
@[legal_model] def variantPermitted (culturalRelic surnameVariant calligraphySealArt
    handwrittenInscriptionSign publishingTeachingResearchNeed approvedSpecial : FactStatus) : FactStatus :=
  art19Conditions.expected.foldr (fun item rest =>
    let fact := match item with
      | .culturalRelic => culturalRelic
      | .surnameVariant => surnameVariant
      | .calligraphySealArt => calligraphySealArt
      | .handwrittenInscriptionSign => handwrittenInscriptionSign
      | .publishingTeachingResearchNeed => publishingTeachingResearchNeed
      | .approvedSpecial => approvedSpecial
    fact.or rest) .negated

@[legal_model] def art19Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.mk
    { source := art19
      methods := [.literal]
      conclusion := "六项情形任一项成立即可保留或使用繁体字、异体字；第六项须经国务院有关部门批准。"
      scopeNote := "这是许可而非义务；与第十五条义务之间的关系不在此确定。"
      externalFacts := ["文物古迹、姓氏异体字、艺术作品、手书字、出版教学研究需要及国务院有关部门批准等事实。"] }
    variantPermitted

theorem variantPermitted_iff (a b c d e f : FactStatus) :
    variantPermitted a b c d e f = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
      d = .established ∨ e = .established ∨ f = .established := by
  simp [variantPermitted, art19Conditions, or_established_iff]

/-! ## 第二十九条：第二十一条第二款人员的特别处理 -/

/-- 第二十一条第二款人员用语违反第二章时，有关单位负有批评教育、责令改正的义务。 -/
@[legal_model] def art29CorrectiveDuty (art21SecondPersonnel speechViolation : FactStatus) : FactStatus :=
  art21SecondPersonnel.and speechViolation

/-- 拒不改正后，由有关单位作出处理。 -/
@[legal_model] def art29Disposition (art21SecondPersonnel speechViolation refusesUnitOrder : FactStatus) :
    FactStatus :=
  art29CorrectiveDuty art21SecondPersonnel speechViolation |>.and refusesUnitOrder

@[legal_source] def art29 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 29, "1"⟩
  quotation := "本法第二十一条第二款规定的人员用语违反本法第二章有关规定的，有关单位应当对直接责任人员进行批评教育，责令改正；拒不改正的，由有关单位作出处理。"

@[legal_model] def art29Binding :
    LegalModel ((FactStatus → FactStatus → FactStatus) × (FactStatus → FactStatus → FactStatus → FactStatus)) :=
  LegalModel.mk
    { source := art29
      methods := [.literal]
      conclusion := "主体限于第二十一条第二款人员；用语违反第二章时有关单位先批评教育、责令改正，拒不改正再作出处理。"
      scopeNote := "「由有关单位作出处理」的具体内容制定法未列明，本模块只判断处理阶段是否触发；不推断处理种类。"
      supporting := [⟨art15, .relatedProvision, "第二章第十五条义务示例。"⟩]
      externalFacts := ["是否属于第二十一条第二款人员、用语是否违反第二章、经有关单位责令改正后是否拒不改正。"] }
    (art29CorrectiveDuty, art29Disposition)

theorem art29Disposition_iff (p v r : FactStatus) :
    art29Disposition p v r = .established ↔ p = .established ∧ v = .established ∧ r = .established := by
  simp only [art29Disposition, art29CorrectiveDuty, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第三十条：违反第二章的一般罚则与「另有规定从其规定」 -/

/-- 责令改正阶段随违反第二章成立而触发，不以拒不改正为前提。 -/
@[legal_model] def art30CorrectiveOrder (violation : FactStatus) : FactStatus := violation

/-- 拒不改正且无其他法律、行政法规另有规定时，警告或者通报批评与处分成立；
    有其他规定则本法罚则不确定，交由该规定判断。 -/
@[legal_model] def art30Sanction (violation refusesDepartmentOrder otherProvision : FactStatus) : FactStatus :=
  match otherProvision with
  | .negated => violation.and refusesDepartmentOrder
  | _ => .undetermined

@[legal_source] def art30 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 30, "1"⟩
  quotation := "违反本法第二章有关规定的，由教育、新闻出版、广播电视、市场监督管理、住房城乡建设、文化和旅游、电影、交通运输、民政、公安、文物、网信、工业和信息化等有关部门依据各自职责责令改正；拒不改正的，给予警告或者通报批评，对直接负责的主管人员和其他直接责任人员依法给予处分。法律、行政法规另有规定的，从其规定。"

@[legal_model] def art30Binding :
    LegalModel ((FactStatus → FactStatus) × (FactStatus → FactStatus → FactStatus → FactStatus)) :=
  LegalModel.mk
    { source := art30
      methods := [.literal, .systematic]
      conclusion := "违反第二章先责令改正；拒不改正才进入警告或者通报批评与处分档次；法律、行政法规另有规定的从其规定。"
      scopeNote := "警告与通报批评为择一而非并罚；处分对象须为直接负责的主管人员和其他直接责任人员，其认定属外部事实；部门按职责分工属外部核定事实；不处理第二十九条竞合。"
      assumptions := ["「另有规定」成立时本条罚则结果保留未定，不推定为零处罚。"]
      externalFacts := ["违反第二章的事实、经有关主管部门责令改正后是否拒不改正、有无其他法律或行政法规另有规定及其内容、相关机关职责、直接负责的主管人员和其他直接责任人员的认定。"] }
    (art30CorrectiveOrder, art30Sanction)

theorem art30Sanction_iff (v r o : FactStatus) :
    art30Sanction v r o = .established ↔ o = .negated ∧ v = .established ∧ r = .established := by
  cases o <;> simp [art30Sanction, FactStatus.and_eq_established_iff]

theorem art30Sanction_defers (v r : FactStatus) :
    art30Sanction v r .established = .undetermined ∧
    art30Sanction v r .undetermined = .undetermined := by
  simp [art30Sanction]

theorem art30Sanction_negated_iff (v r o : FactStatus) :
    art30Sanction v r o = .negated ↔ o = .negated ∧ (v = .negated ∨ r = .negated) := by
  cases o <;> cases v <;> cases r <;> decide

/-! ## 第三十一条：干涉他人学习使用的责任与裁量警告 -/

@[legal_model] def art31InterferenceHandling (interference : FactStatus) : FactStatus := interference

/-- 「可以给予警告」为裁量：是否给予取决于执法机关实际行使，不由干涉事实单独推出。 -/
@[legal_model] def art31Warning (interference discretionExercised : FactStatus) : FactStatus :=
  interference.and discretionExercised

/-- 跨法转致：是否构成违反治安管理行为须依治安管理处罚法核定。 -/
@[legal_model] def art31PublicSecurity (interference constitutesOffence : FactStatus) : FactStatus :=
  interference.and constitutesOffence

@[legal_source] def art4p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 4, "1"⟩
  quotation := "公民有学习和使用国家通用语言文字的权利。任何组织或者个人都不得妨碍公民学习和使用国家通用语言文字。"

@[legal_source] def art31 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_036", "2026-01-01", 31, "1"⟩
  quotation := "违反本法规定，干涉他人学习和使用国家通用语言文字的，由有关部门进行批评教育，责令改正，可以给予警告；构成违反治安管理行为的，依法给予治安管理处罚。"

@[legal_model] def art31Binding :
    LegalModel ((FactStatus → FactStatus) × (FactStatus → FactStatus → FactStatus) ×
      (FactStatus → FactStatus → FactStatus)) :=
  LegalModel.mk
    { source := art31
      methods := [.literal]
      conclusion := "干涉事实成立即应批评教育、责令改正；警告为可以裁量；构成违反治安管理行为才转致治安管理处罚。"
      scopeNote := "「可以给予警告」属立法有意留白的裁量，不认定必须以警告为处罚；转致条款的内容不由本条提供。"
      supporting := [⟨art4p1, .relatedProvision, "第四条第一款公民学习使用权与禁止妨碍。"⟩]
      externalFacts := ["干涉事实、执法机关是否行使警告裁量、是否构成违反治安管理行为及其法律依据。"] }
    (art31InterferenceHandling, art31Warning, art31PublicSecurity)

theorem art31Warning_iff (i d : FactStatus) :
    art31Warning i d = .established ↔ i = .established ∧ d = .established := by
  exact FactStatus.and_eq_established_iff i d

theorem art31PublicSecurity_iff (i o : FactStatus) :
    art31PublicSecurity i o = .established ↔ i = .established ∧ o = .established := by
  exact FactStatus.and_eq_established_iff i o

/-! ## 反隐藏冲突：第二十九条与第三十条竞合的解释分歧

第二十九条对第二十一条第二款人员设专门处理，第三十条对一切违反第二章者设行政罚则。
制定法未规定二者何者优先，第三十条末句「法律、行政法规另有规定的，从其规定」
指向本法以外的规范，不能消解本法内部的竞合。下面并列两种均未获有权确认的
可接受读法，用多解释内核如实证明分歧，不擅自选定优先规则。
-/

/-- 分别核定用语违规与一般第二章违规。各拒改事实均指相应主体责令改正后拒不改正；
    已知尚未发出该命令时为否定，是否发出及拒改均未查清时为未定。 -/
@[legal_model] structure ConcurrenceCase where
  art21SecondPersonnel : FactStatus
  speechViolation : FactStatus
  chapter2Violation : FactStatus
  refusesUnitOrder : FactStatus
  refusesDepartmentOrder : FactStatus
  otherLawProvides : FactStatus

/-- 有关单位的处理阶段只取本单位责令改正后的拒改事实。 -/
@[legal_model] def art29InCase (c : ConcurrenceCase) : FactStatus :=
  art29Disposition c.art21SecondPersonnel c.speechViolation c.refusesUnitOrder

@[legal_model] def art29InCaseBinding : LegalModel (ConcurrenceCase → FactStatus) :=
  ⟨art29Binding.reading, art29InCase⟩

@[legal_auxiliary "仅用于比较两种解释：同一人员用语违规且对单位和主管部门的命令均拒不改正"]
private def concurrenceDomain (c : ConcurrenceCase) : Prop :=
  c.art21SecondPersonnel = .established ∧ c.speechViolation = .established ∧
  c.chapter2Violation = .established ∧ c.refusesUnitOrder = .established ∧
  c.refusesDepartmentOrder = .established

/-- 读法一（特别法优先）：按第二十九条的人员与用语范围排除一般罚则。 -/
@[legal_model] def art30UnderLexSpecialis (c : ConcurrenceCase) : FactStatus :=
  match art29CorrectiveDuty c.art21SecondPersonnel c.speechViolation with
  | .established => .negated
  | .negated => art30Sanction c.chapter2Violation c.refusesDepartmentOrder c.otherLawProvides
  | .undetermined => .undetermined

/-- 读法二（并行适用）：主管部门按职责责令改正后的拒改独立核定。 -/
@[legal_model] def art30UnderCumulative (c : ConcurrenceCase) : FactStatus :=
  art30Sanction c.chapter2Violation c.refusesDepartmentOrder c.otherLawProvides

@[legal_model] def lexSpecialisBinding : LegalModel (ConcurrenceCase → FactStatus) :=
  LegalModel.mk
    { source := art29
      methods := [.systematic]
      supporting := [⟨art30, .relatedProvision, "第三十条一般罚则与末句另有规定。"⟩]
      conclusion := "第二十九条是第二十一条第二款人员用语违反第二章时的特别处理，依此读法排斥第三十条对该行为的行政罚则。"
      scopeNote := "仅为可接受候选读法，未获有权确认；是否采纳须法学复核。"
      assumptions := ["特别法优先作为体系解释方法，制定法未明文规定优先顺序。"]
      externalFacts := ["主体身份、用语违规、一般第二章违规、有关单位和主管部门各自责令改正后的拒改事实、另有规定及有无认可特别法优先的规范依据。"] }
    art30UnderLexSpecialis

@[legal_model] def cumulativeBinding : LegalModel (ConcurrenceCase → FactStatus) :=
  LegalModel.mk
    { source := art30
      methods := [.systematic]
      supporting := [⟨art29, .relatedProvision, "第二十九条对第二十一条第二款人员的单位处理。"⟩]
      conclusion := "第二十九条与第三十条构成要件分别成立时可并用，单位处理不吸收行政罚则。"
      scopeNote := "仅为可接受候选读法，未获有权确认；是否采纳须法学复核。"
      assumptions := ["竞合时各条依自身构成要件判断，制定法未规定排斥。"]
      externalFacts := ["主体身份、用语违规、一般第二章违规、有关单位和主管部门各自责令改正后的拒改事实、另有规定及有无排斥并用的规范依据。"] }
    art30UnderCumulative

@[legal_model] private def lexSpecialisCandidate : CnLaw.Interpretation.Candidate ConcurrenceCase :=
  { id := "common-language-art29-30-lex-specialis"
    provisionId := "cn_02_036:29/30"
    methods := [.systematic]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "《国家通用语言文字法》第29、30条竞合的体系解释（特别法优先）"
        scopeNote := "可接受候选读法，无有权确认；待法学复核" }
    status := .admissibleOpen
    applies := concurrenceDomain
    holds := fun c => art30UnderLexSpecialis c = .established }

@[legal_model] private def lexSpecialisCandidateBinding :
    LegalModel (CnLaw.Interpretation.Candidate ConcurrenceCase) :=
  ⟨lexSpecialisBinding.reading, lexSpecialisCandidate⟩

@[legal_model] private def cumulativeCandidate : CnLaw.Interpretation.Candidate ConcurrenceCase :=
  { id := "common-language-art29-30-cumulative"
    provisionId := "cn_02_036:29/30"
    methods := [.systematic]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "《国家通用语言文字法》第29、30条竞合的体系解释（并行适用）"
        scopeNote := "可接受候选读法，无有权确认；待法学复核" }
    status := .admissibleOpen
    applies := concurrenceDomain
    holds := fun c => art30UnderCumulative c = .established }

@[legal_model] private def cumulativeCandidateBinding :
    LegalModel (CnLaw.Interpretation.Candidate ConcurrenceCase) :=
  ⟨cumulativeBinding.reading, cumulativeCandidate⟩

theorem art29_30_concurrence_disagreement :
    CnLaw.Interpretation.DisagreeOn concurrenceDomain
      lexSpecialisCandidate.holds cumulativeCandidate.holds := by
  refine ⟨⟨.established, .established, .established, .established, .established, .negated⟩, ?_, ?_⟩
  · simp [concurrenceDomain]
  · right
    constructor
    · simp [cumulativeCandidate, art30UnderCumulative, art30Sanction, FactStatus.and]
    · simp [lexSpecialisCandidate, art30UnderLexSpecialis, art29CorrectiveDuty, FactStatus.and]

theorem both_readings_current :
    lexSpecialisCandidate.isCurrent = true ∧ cumulativeCandidate.isCurrent = true := by
  simp [lexSpecialisCandidate, cumulativeCandidate,
    CnLaw.Interpretation.Candidate.isCurrent,
    CnLaw.Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 两种读法均进入现行规则集且适用同一事实，故该事实没有唯一的第三十条结论。 -/
theorem no_unique_art30_conclusion (outcome : Prop) :
    ¬ CnLaw.Interpretation.ConclusionAt
        [lexSpecialisCandidate, cumulativeCandidate]
        20260101 ⟨.established, .established, .established, .established, .established, .negated⟩
        outcome := by
  intro h
  have hs := h.2 lexSpecialisCandidate (by simp) (by
    simp [CnLaw.Interpretation.Candidate.eligibleAt, CnLaw.Interpretation.Candidate.isCurrent,
      CnLaw.Interpretation.CandidateStatus.inCurrentRuleSet, lexSpecialisCandidate,
      concurrenceDomain, CnLaw.Interpretation.AuthorityBasis.activeOn])
  have hc := h.2 cumulativeCandidate (by simp) (by
    simp [CnLaw.Interpretation.Candidate.eligibleAt, CnLaw.Interpretation.Candidate.isCurrent,
      CnLaw.Interpretation.CandidateStatus.inCurrentRuleSet, cumulativeCandidate,
      concurrenceDomain, CnLaw.Interpretation.AuthorityBasis.activeOn])
  have contra := hs.mpr (hc.mp (by rfl))
  simp [lexSpecialisCandidate, art30UnderLexSpecialis, art29CorrectiveDuty, FactStatus.and] at contra

/-- 身份及两项违规成立、无另有规定时，并行读法的两项结果逐一保留各自拒改的三值状态。 -/
theorem art29_30_independent_refusals (u d : FactStatus) :
    let c : ConcurrenceCase := ⟨.established, .established, .established, u, d, .negated⟩
    art29InCase c = u ∧ art30UnderCumulative c = d := by
  cases u <;> cases d <;> decide

/-- 教师仅拒学校要求，主管部门尚未责令改正。 -/
example :
    let c : ConcurrenceCase := ⟨.established, .established, .established, .established, .negated, .negated⟩
    art29InCase c = .established ∧ art30UnderCumulative c = .negated := by decide

/-- 仅拒主管部门命令。 -/
example :
    let c : ConcurrenceCase := ⟨.established, .established, .established, .negated, .established, .negated⟩
    art29InCase c = .negated ∧ art30UnderCumulative c = .established := by decide

/-- 非用语的第二章违规不因人员身份而排除第三十条。 -/
example :
    let c : ConcurrenceCase := ⟨.established, .negated, .established, .undetermined, .established, .negated⟩
    art29InCase c = .negated ∧ art30UnderLexSpecialis c = .established ∧
      art30UnderCumulative c = .established := by decide

/-! ## 合成边界回归 -/

/-- 第十五条：全部否定则无义务；单项成立即触发；第七项未核定时义务未定。 -/
example :
    basicUsageRequired ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    basicUsageRequired ⟨.negated, .negated, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    basicUsageRequired ⟨.negated, .negated, .negated, .negated, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-- 第十六条：双重要件缺一即不触发，未核定时义务未定。 -/
example :
    concurrentRequired .established .established = .established ∧
    concurrentRequired .established .negated = .negated ∧
    concurrentRequired .negated .established = .negated ∧
    concurrentRequired .undetermined .established = .undetermined := by decide

/-- 第十八、十九条：四项/六项许可的临界与未定。 -/
example :
    dialectPermitted .negated .negated .negated .negated = .negated ∧
    dialectPermitted .negated .negated .established .negated = .established ∧
    dialectPermitted .negated .undetermined .negated .negated = .undetermined ∧
    variantPermitted .negated .negated .negated .negated .negated .negated = .negated ∧
    variantPermitted .negated .negated .negated .negated .negated .established = .established := by
  decide

/-- 第二十九、三十条：拒不改正是罚则临界；另有规定使本条罚则未定。 -/
example :
    art29Disposition .established .established .negated = .negated ∧
    art29Disposition .established .established .established = .established ∧
    art30Sanction .established .negated .negated = .negated ∧
    art30Sanction .established .established .negated = .established ∧
    art30Sanction .established .established .established = .undetermined ∧
    art30Sanction .established .established .undetermined = .undetermined := by decide

/-- 第三十一条：干涉不单独推出警告；裁量未行使或未核定分别处理。 -/
example :
    art31Warning .established .negated = .negated ∧
    art31Warning .established .established = .established ∧
    art31Warning .established .undetermined = .undetermined ∧
    art31PublicSecurity .established .negated = .negated ∧
    art31PublicSecurity .established .established = .established := by decide

end CnLaw.Semantics.CommonLanguage
