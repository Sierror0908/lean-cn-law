import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公共图书馆法》免费服务、读者隐私与责任分流
本版自2018-10-26施行。https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html

第33、43、44、50、53条。每次核对同一公共图书馆、同一读者和同一事件。
先判免费的法定范围、信息保护和停止服务权限，再查主管部门处理、直接责任与民事损害。
法定对象身份已核定；其余事实用三值，缺证不视为否定。
-/

namespace CnLaw.Semantics.PublicLibrary.ReaderRights
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑中析取的确证条件，用于并列事实的等价证明"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def basic : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 33, "2"⟩
  quotation := "公共图书馆应当免费向社会公众提供下列服务：\n（一）文献信息查询、借阅；\n（二）阅览室、自习室等公共空间设施场地开放；\n（三）公益性讲座、阅读推广、培训、展览；\n（四）国家规定的其他免费服务项目。"

/-- 面向社会公众提供的同一项目可有多个依据；第三项按该项原文由外部归类。
nationalOther 只记录可核实的国家依据，地方优惠或未检索到依据不能径作本项。 -/
@[legal_model] structure Service where
  lookupOrLoan : FactStatus
  publicSpace : FactStatus
  itemThree : FactStatus
  nationalOther : FactStatus

@[legal_model] def free : LegalModel (Service → FactStatus) :=
  ⟨{ source := basic
     methods := [.literal]
     conclusion := "文献查询借阅、公共空间开放、第三项活动和国家另定免费项目任一路径即可触发免费要求。"
     scopeNote := "适用于各类公共图书馆对公众的服务。未命中本款不能推定可收费。"
     externalFacts := ["是否符合各项，含公益性质、公共空间属性和具体国家规定。"] },
   fun s => (s.lookupOrLoan.or s.publicSpace).or (s.itemThree.or s.nationalOther)⟩

theorem free_iff (s : Service) :
    free.expected s = .established ↔
      (s.lookupOrLoan = .established ∨ s.publicSpace = .established) ∨
      s.itemThree = .established ∨ s.nationalOther = .established := by
  simp only [free, either]

theorem other_basis (x : FactStatus) :
    free.expected ⟨.negated, .negated, .negated, x⟩ = x := by
  cases x <;> rfl

@[legal_source] def privacy : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 43, "1"⟩
  quotation := "公共图书馆应当妥善保护读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息，不得出售或者以其他方式非法向他人提供。"

/-- 返回保护义务适用、出售或其他非法提供两项结果。保护不善和对外提供分别取证。
otherUnlawful 指已核实以其他方式非法向他人提供，不能仅凭他人取得信息推定。 -/
@[legal_model] structure ReaderData where
  personal : FactStatus
  loanRecord : FactStatus
  otherPossiblePrivacy : FactStatus
  sold : FactStatus
  otherUnlawful : FactStatus

@[legal_model] def protection : LegalModel (ReaderData → FactStatus × FactStatus) :=
  ⟨{ source := privacy
     methods := [.literal]
     conclusion := "三类信息均须妥善保护；出售或其他非法向他人提供其中任何一类均触及禁令。"
     scopeNote := "借阅信息本身即列明。第二项仅指本条对外提供禁令，不涵盖全部保护义务。"
     externalFacts := ["信息与读者的关联、类别、是否出售以及其他对外提供行为的违法性。"] },
   fun r =>
     let covered := r.personal.or (r.loanRecord.or r.otherPossiblePrivacy)
     (covered, covered.and (r.sold.or r.otherUnlawful))⟩

theorem prohibited_iff (r : ReaderData) :
    (protection.expected r).2 = .established ↔
      (r.personal = .established ∨ r.loanRecord = .established ∨
        r.otherPossiblePrivacy = .established) ∧
      (r.sold = .established ∨ r.otherUnlawful = .established) := by
  simp only [protection, FactStatus.and_eq_established_iff, either]

theorem loan_record (p q : FactStatus) :
    (protection.expected ⟨p, .established, q, .negated, .undetermined⟩).1 = .established ∧
    (protection.expected ⟨p, .established, q, .negated, .undetermined⟩).2 = .undetermined := by
  cases p <;> cases q <;> decide

@[legal_source] def reader : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 44, "1"⟩
  quotation := "读者应当遵守公共图书馆的相关规定，自觉维护公共图书馆秩序，爱护公共图书馆的文献信息、设施设备，合法利用文献信息；借阅文献信息的，应当按照规定时限归还。"
@[legal_source] def intervention : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 44, "2"⟩
  quotation := "对破坏公共图书馆文献信息、设施设备，或者扰乱公共图书馆秩序的，公共图书馆工作人员有权予以劝阻、制止；经劝阻、制止无效的，公共图书馆可以停止为其提供服务。"

/-- 工作人员劝阻、制止权限和图书馆停止服务权限。failed 指已经依法干预且无效。 -/
@[legal_model] def response :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := intervention
     methods := [.literal, .systematic]
     supporting := [⟨reader, .relatedProvision, "读者的按时归还义务与第二款可干预事由分开。"⟩]
     conclusion := "破坏文献信息或设施设备、扰乱秩序可触发工作人员干预；停止服务另须干预无效。"
     scopeNote := "仅判断本款两种权限，未及时归还本身不自动证明破坏或扰序。"
     externalFacts := ["破坏行为、扰乱秩序和经劝阻制止无效的事实。"] },
   fun destruction disorder failed =>
     let ground := destruction.or disorder
     (ground, ground.and failed)⟩

theorem stop_iff (d o f : FactStatus) :
    (response.expected d o f).2 = .established ↔
      (d = .established ∨ o = .established) ∧ f = .established := by
  simp only [response, FactStatus.and_eq_established_iff, either]

theorem intervention_not_enough (f : FactStatus) :
    response.expected .negated .established f = (.established, f) := by
  cases f <;> rfl

@[legal_source] def cultural : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 50, "1"⟩
  quotation := "公共图书馆及其工作人员有下列行为之一的，由文化主管部门责令改正，没收违法所得：\n（一）违规处置文献信息；\n（二）出售或者以其他方式非法向他人提供读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息；\n（三）向社会公众提供文献信息违反有关法律、行政法规的规定，或者向未成年人提供内容不适宜的文献信息；\n（四）将设施设备场地用于与公共图书馆服务无关的商业经营活动；\n（五）其他不履行本法规定的公共图书馆服务要求的行为。"
@[legal_source] def pricing : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 50, "2"⟩
  quotation := "公共图书馆及其工作人员对应当免费提供的服务收费或者变相收费的，由价格主管部门依照前款规定给予处罚。"
@[legal_source] def personnel : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 50, "3"⟩
  quotation := "公共图书馆及其工作人员有前两款规定行为的，对直接负责的主管人员和其他直接责任人员依法追究法律责任。"

/-- 只跟踪第一款第二项和第二款。两个分支各自触发责令改正、没收违法所得的入口；
末项为前述行为下所核人员的直接责任入口，不能排除其他项另行成立。 -/
@[legal_model] structure Referrals where
  culturalItemTwo : FactStatus
  priceDepartment : FactStatus
  directPersonnel : FactStatus

@[legal_model] def referral : LegalModel
    (Service → ReaderData → FactStatus → FactStatus → FactStatus → Referrals) :=
  ⟨{ source := pricing
     methods := [.literal, .systematic]
     supporting := [⟨basic, .relatedProvision, "核对免费服务依据。"⟩,
       ⟨privacy, .relatedProvision, "核对出售或者其他非法提供行为。"⟩,
       ⟨cultural, .relatedProvision, "第一款第二项的文化主管部门处理及第二款转引的处罚内容。"⟩,
       ⟨personnel, .relatedProvision, "第三款另查主管人员或其他责任人员的直接责任。"⟩]
     conclusion := "应免费服务直接或变相收费接入价格主管部门处理，读者信息禁令接入文化主管部门处理，任一路径均须另核直接责任身份。"
     scopeNote := "只判本专题两项行为的处理条件。未推定责任形式、违法所得金额或多项违法的合并处理。"
     externalFacts := ["同一图书馆或其工作人员的服务、信息、收费事实及所核人员是否为直接负责的主管人员或其他直接责任人员。"] },
   fun s r charged disguised direct =>
     let info := (protection.expected r).2
     let fee := (free.expected s).and (charged.or disguised)
     ⟨info, fee, (info.or fee).and direct⟩⟩

theorem price_iff (s : Service) (r : ReaderData) (c m d : FactStatus) :
    (referral.expected s r c m d).priceDepartment = .established ↔
      free.expected s = .established ∧ (c = .established ∨ m = .established) := by
  simp only [referral, FactStatus.and_eq_established_iff, either]

theorem direct_iff (s : Service) (r : ReaderData) (c m d : FactStatus) :
    (referral.expected s r c m d).directPersonnel = .established ↔
      ((protection.expected r).2 = .established ∨
       (referral.expected s r c m d).priceDepartment = .established) ∧ d = .established := by
  simp only [referral]
  rw [FactStatus.and_eq_established_iff, either]

theorem disguised_space_charge (r : ReaderData) (d : FactStatus) :
    let x := referral.expected ⟨.negated, .established, .negated, .undetermined⟩
      r .negated .established d
    x.priceDepartment = .established ∧ x.directPersonnel = d := by
  refine ⟨rfl, ?_⟩
  change ((protection.expected r).2.or .established).and d = d
  cases (protection.expected r).2 <;> cases d <;> rfl

theorem sold_loan_record (s : Service) :
    let x := referral.expected s ⟨.negated, .established, .undetermined, .established, .negated⟩
      .negated .negated .undetermined
    x.culturalItemTwo = .established ∧ x.priceDepartment = .negated ∧
      x.directPersonnel = .undetermined := by
  simp only [referral]
  cases free.expected s <;> decide

@[legal_source] def loss : LawSource.SourceText where
  provision := ⟨.registered "cn_04_067", "2018-10-26", 53, "1"⟩
  quotation := "损坏公共图书馆的文献信息、设施设备或者未按照规定时限归还所借文献信息，造成财产损失或者其他损害的，依法承担民事责任。"

/-- 分别查明因损坏和因超期未还造成损害，防止把甲事由与乙事由的损害拼接。 -/
@[legal_model] def civil :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := loss
     methods := [.literal, .systematic]
     supporting := [⟨reader, .relatedProvision, "爱护和归还义务不直接推出已造成损害。"⟩]
     conclusion := "损坏文献信息、设施设备和逾期未还各自须与财产损失或其他损害有因果联系。"
     scopeNote := "仅判断本条列明的行为和损害关联，具体归责、数额及抗辩另核。"
     externalFacts := ["损坏、未按规定时限归还及分别由各自行为造成的损害。"] },
   fun damage fromDamage overdue fromDelay =>
     (damage.and fromDamage).or (overdue.and fromDelay)⟩

theorem harm_iff (a b c d : FactStatus) :
    civil.expected a b c d = .established ↔
      (a = .established ∧ b = .established) ∨ (c = .established ∧ d = .established) := by
  simp only [civil, either, FactStatus.and_eq_established_iff]

theorem overdue_only (h f : FactStatus) :
    civil.expected .negated .negated .established h = h ∧
    (response.expected .negated .negated f).2 = .negated := by
  cases h <;> cases f <;> decide

theorem unrelated_harm (d o : FactStatus) :
    civil.expected d .negated o .negated = .negated := by
  cases d <;> cases o <;> rfl

/-! ## 逐条原文—规则机器核验投影（第 33、43、44、50、53 条） -/

/-- 第 33、43、44、50、53 条规范分句与违法行为列举项。 -/
@[legal_model, legal_non_action] inductive ReaderRightsClause where
  | art33Para1EqualService
  | art33Para2FreeServices
  | art43Para1ProtectInfo
  | art43Para1NoUnlawfulDisclosure
  | art44Para1ReaderConduct
  | art44Para1TimelyReturn
  | art44Para2StaffIntervene
  | art44Para2StopService
  | art50Para1CulturalStem
  | art50Para1Item1Disposal
  | art50Para1Item2Privacy
  | art50Para1Item3UnlawfulContent
  | art50Para1Item4BusinessUse
  | art50Para1Item5OtherBreach
  | art50Para2PricePenalty
  | art50Para3DirectPersonnel
  | art53Para1CivilLiability
  deriving DecidableEq, Repr

@[legal_model] def art33Para1Model : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 33) "1"
    "公共图书馆应当按照平等、开放、共享的要求向社会公众提供服务。").literalModel
    "公共图书馆应当按照平等、开放、共享的要求向社会公众提供服务。"
    "仅核对第 33 条第 1 款。"
    [.art33Para1EqualService]
@[legal_model] def art33Para1Map : LegalModel.EnumerationMapping art33Para1Model :=
  art33Para1Model.mapSingleExplicit "公共图书馆应当按照平等、开放、共享的要求向社会公众提供服务" [.art33Para1EqualService]
@[norm_projection] def art33Para1Projection : LegalModel.EnumerationProjection art33Para1Model :=
  art33Para1Map.statement .duty "公共图书馆"
    (decode := art33Para1Map.decodeExact
      "向社会公众提供服务"
      "公共图书馆应当按照平等、开放、共享的要求向社会公众提供服务")
    (prerequisites := ["按照平等、开放、共享的要求"])

@[legal_model] def art33Para2Model : LegalModel (List ReaderRightsClause) :=
  basic.literalModel
    "公共图书馆应当免费向社会公众提供四类法定基本服务。"
    "仅核对第 33 条第 2 款。"
    [.art33Para2FreeServices]
@[legal_model] def art33Para2Map : LegalModel.EnumerationMapping art33Para2Model :=
  art33Para2Model.mapSingleExplicit "公共图书馆应当免费向社会公众提供下列服务：\n（一）文献信息查询、借阅；\n（二）阅览室、自习室等公共空间设施场地开放；\n（三）公益性讲座、阅读推广、培训、展览；\n（四）国家规定的其他免费服务项目"
  [.art33Para2FreeServices]
@[norm_projection] def art33Para2Projection : LegalModel.EnumerationProjection art33Para2Model :=
  art33Para2Map.statement .duty "公共图书馆"
    (decode := art33Para2Map.decodeExact
      "免费向社会公众提供文献信息查询、借阅；阅览室、自习室等公共空间设施场地开放；公益性讲座、阅读推广、培训、展览；国家规定的其他免费服务项目"
      "公共图书馆应当免费向社会公众提供下列服务：\n（一）文献信息查询、借阅；\n（二）阅览室、自习室等公共空间设施场地开放；\n（三）公益性讲座、阅读推广、培训、展览；\n（四）国家规定的其他免费服务项目")
    (joinPrintedLines := true)

@[legal_model] def art43Para1ProtectModel : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 43) "1"
    "公共图书馆应当妥善保护读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息").literalModel
    "公共图书馆应当妥善保护读者个人信息、借阅信息及其他可能涉隐私信息。"
    "仅核对第 43 条第 1 款保护义务分句。"
    [.art43Para1ProtectInfo]
@[legal_model] def art43Para1ProtectMap : LegalModel.EnumerationMapping art43Para1ProtectModel :=
  art43Para1ProtectModel.mapSingleExplicit "公共图书馆应当妥善保护读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息" [.art43Para1ProtectInfo]
@[norm_projection] def art43Para1ProtectProjection : LegalModel.EnumerationProjection art43Para1ProtectModel :=
  art43Para1ProtectMap.statement .duty "公共图书馆"
    (decode := art43Para1ProtectMap.decodeExact
      "妥善保护读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息"
      "公共图书馆应当妥善保护读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息")

@[legal_model] def art43Para1NoSellModel : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 43) "1"
    "不得出售或者以其他方式非法向他人提供。").literalModel
    "公共图书馆不得出售或以其他方式非法向他人提供读者信息。"
    "仅核对第 43 条第 1 款禁令分句。"
    [.art43Para1NoUnlawfulDisclosure]
@[legal_model] def art43Para1NoSellMap : LegalModel.EnumerationMapping art43Para1NoSellModel :=
  art43Para1NoSellModel.mapSingleExplicit "不得出售或者以其他方式非法向他人提供" [.art43Para1NoUnlawfulDisclosure]
@[norm_projection] def art43Para1NoSellProjection : LegalModel.EnumerationProjection art43Para1NoSellModel :=
  art43Para1NoSellMap.statement .prohibition "公共图书馆"
    (decode := art43Para1NoSellMap.decodeExact
      "不得出售或者以其他方式非法向他人提供读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息"
      "不得出售或者以其他方式非法向他人提供")

@[legal_model] def art44Para1ConductModel : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 44) "1"
    "读者应当遵守公共图书馆的相关规定，自觉维护公共图书馆秩序，爱护公共图书馆的文献信息、设施设备，合法利用文献信息").literalModel
    "读者应当遵守规定、维护秩序、爱护文献设施并合法利用。"
    "仅核对第 44 条第 1 款前段读者义务分句。"
    [.art44Para1ReaderConduct]
@[legal_model] def art44Para1ConductMap : LegalModel.EnumerationMapping art44Para1ConductModel :=
  art44Para1ConductModel.mapSingleExplicit "读者应当遵守公共图书馆的相关规定，自觉维护公共图书馆秩序，爱护公共图书馆的文献信息、设施设备，合法利用文献信息"
  [.art44Para1ReaderConduct]
@[norm_projection] def art44Para1ConductProjection : LegalModel.EnumerationProjection art44Para1ConductModel :=
  art44Para1ConductMap.statement .duty "读者"
    (decode := art44Para1ConductMap.decodeExact
      "遵守公共图书馆的相关规定，自觉维护公共图书馆秩序，爱护公共图书馆的文献信息、设施设备，合法利用文献信息"
      "读者应当遵守公共图书馆的相关规定，自觉维护公共图书馆秩序，爱护公共图书馆的文献信息、设施设备，合法利用文献信息")

@[legal_model] def art44Para1ReturnModel : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 44) "1"
    "借阅文献信息的，应当按照规定时限归还。").literalModel
    "借阅文献信息的，读者应当按照规定时限归还。"
    "仅核对第 44 条第 1 款后段按期归还分句。"
    [.art44Para1TimelyReturn]
@[legal_model] def art44Para1ReturnMap : LegalModel.EnumerationMapping art44Para1ReturnModel :=
  art44Para1ReturnModel.mapSingleExplicit "借阅文献信息的，应当按照规定时限归还" [.art44Para1TimelyReturn]
@[norm_projection] def art44Para1ReturnProjection : LegalModel.EnumerationProjection art44Para1ReturnModel :=
  art44Para1ReturnMap.statement .duty "读者"
    (prerequisites := ["借阅文献信息"])
    (proceduralTiming := some "规定时限")

@[legal_model] def art44Para2InterveneModel : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 44) "2"
    "对破坏公共图书馆文献信息、设施设备，或者扰乱公共图书馆秩序的，公共图书馆工作人员有权予以劝阻、制止").literalModel
    "工作人员对破坏文献设施或扰乱秩序的行为有权劝阻、制止。"
    "仅核对第 44 条第 2 款前段劝阻制止分句。"
    [.art44Para2StaffIntervene]
@[legal_model] def art44Para2InterveneMap : LegalModel.EnumerationMapping art44Para2InterveneModel :=
  art44Para2InterveneModel.mapSingleExplicit "对破坏公共图书馆文献信息、设施设备，或者扰乱公共图书馆秩序的，公共图书馆工作人员有权予以劝阻、制止"
  [.art44Para2StaffIntervene]
@[norm_projection] def art44Para2InterveneProjection : LegalModel.EnumerationProjection art44Para2InterveneModel :=
  art44Para2InterveneMap.statement .authority "公共图书馆工作人员"
    (decode := art44Para2InterveneMap.decodeExact
      "对破坏公共图书馆文献信息、设施设备，或者扰乱公共图书馆秩序的行为予以劝阻、制止"
      "对破坏公共图书馆文献信息、设施设备，或者扰乱公共图书馆秩序的，公共图书馆工作人员有权予以劝阻、制止")
    (prerequisites := ["破坏公共图书馆文献信息、设施设备，或者扰乱公共图书馆秩序"])

@[legal_model] def art44Para2StopModel : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 44) "2"
    "经劝阻、制止无效的，公共图书馆可以停止为其提供服务。").literalModel
    "经劝阻、制止无效的，公共图书馆可以停止为其提供服务。"
    "仅核对第 44 条第 2 款后段停止服务分句。"
    [.art44Para2StopService]
@[legal_model] def art44Para2StopMap : LegalModel.EnumerationMapping art44Para2StopModel :=
  art44Para2StopModel.mapSingleExplicit "经劝阻、制止无效的，公共图书馆可以停止为其提供服务" [.art44Para2StopService]
@[norm_projection] def art44Para2StopProjection : LegalModel.EnumerationProjection art44Para2StopModel :=
  art44Para2StopMap.statement .permission "公共图书馆"
    (decode := art44Para2StopMap.decodeExact
      "经劝阻、制止无效的，可以停止为其提供服务"
      "经劝阻、制止无效的，公共图书馆可以停止为其提供服务")
    (prerequisites := ["经劝阻、制止无效"])

@[legal_model] def art50Para1StemModel : LegalModel (List ReaderRightsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 50) "1"
    "公共图书馆及其工作人员有下列行为之一的，由文化主管部门责令改正，没收违法所得：").literalModel
    "公共图书馆及其工作人员有列举五类行为之一的由文化主管部门责令改正并没收违法所得。"
    "仅核对第 50 条第 1 款统领句。"
    [.art50Para1CulturalStem]
@[legal_model] def art50Para1StemMap : LegalModel.EnumerationMapping art50Para1StemModel :=
  art50Para1StemModel.mapSingleExplicit "公共图书馆及其工作人员有下列行为之一的，由文化主管部门责令改正，没收违法所得" [.art50Para1CulturalStem]
@[norm_projection] def art50Para1StemProjection : LegalModel.EnumerationProjection art50Para1StemModel :=
  art50Para1StemMap.statement .penalty "公共图书馆及其工作人员"
    (decode := art50Para1StemMap.decodeExact
      "由文化主管部门责令改正，没收违法所得"
      "公共图书馆及其工作人员有下列行为之一的，由文化主管部门责令改正，没收违法所得")
    (prerequisites := ["有违规处置文献信息等五类行为之一"])

@[legal_model] def art50Para1ItemsModel : LegalModel (List ReaderRightsClause) :=
  cultural.literalModel
    "第 50 条第 1 款五项列明文化主管部门处罚的违法行为。"
    "核对第 50 条第 1 款五项违法行为全文。"
    [.art50Para1Item1Disposal, .art50Para1Item2Privacy, .art50Para1Item3UnlawfulContent,
     .art50Para1Item4BusinessUse, .art50Para1Item5OtherBreach]
@[legal_model] def art50Para1ItemsMap : LegalModel.EnumerationMapping art50Para1ItemsModel :=
  art50Para1ItemsModel.mapAtoms [
    ("（一）违规处置文献信息", .art50Para1Item1Disposal),
    ("（二）出售或者以其他方式非法向他人提供读者的个人信息、借阅信息以及其他可能涉及读者隐私的信息", .art50Para1Item2Privacy),
    ("（三）向社会公众提供文献信息违反有关法律、行政法规的规定，或者向未成年人提供内容不适宜的文献信息", .art50Para1Item3UnlawfulContent),
    ("（四）将设施设备场地用于与公共图书馆服务无关的商业经营活动", .art50Para1Item4BusinessUse),
    ("（五）其他不履行本法规定的公共图书馆服务要求的行为", .art50Para1Item5OtherBreach)
  ]

@[legal_model] def art50Para2Model : LegalModel (List ReaderRightsClause) :=
  pricing.literalModel
    "对应当免费提供的服务收费或者变相收费的由价格主管部门依前款处罚。"
    "仅核对第 50 条第 2 款。"
    [.art50Para2PricePenalty]
@[legal_model] def art50Para2Map : LegalModel.EnumerationMapping art50Para2Model :=
  art50Para2Model.mapSingleExplicit "公共图书馆及其工作人员对应当免费提供的服务收费或者变相收费的，由价格主管部门依照前款规定给予处罚" [.art50Para2PricePenalty]
@[norm_projection] def art50Para2Projection : LegalModel.EnumerationProjection art50Para2Model :=
  art50Para2Map.statement .penalty "公共图书馆及其工作人员"
    (decode := art50Para2Map.decodeExact
      "由价格主管部门依照前款规定给予处罚"
      "公共图书馆及其工作人员对应当免费提供的服务收费或者变相收费的，由价格主管部门依照前款规定给予处罚")
    (prerequisites := ["对应当免费提供的服务收费或者变相收费"])

@[legal_model] def art50Para3Model : LegalModel (List ReaderRightsClause) :=
  personnel.literalModel
    "对有前两款行为的直接负责的主管人员和其他直接责任人员依法追究法律责任。"
    "仅核对第 50 条第 3 款。"
    [.art50Para3DirectPersonnel]
@[legal_model] def art50Para3Map : LegalModel.EnumerationMapping art50Para3Model :=
  art50Para3Model.mapSingleExplicit "公共图书馆及其工作人员有前两款规定行为的，对直接负责的主管人员和其他直接责任人员依法追究法律责任" [.art50Para3DirectPersonnel]
@[norm_projection] def art50Para3Projection : LegalModel.EnumerationProjection art50Para3Model :=
  art50Para3Map.statement .penalty "直接负责的主管人员和其他直接责任人员"
    (decode := art50Para3Map.decodeExact
      "依法追究法律责任"
      "公共图书馆及其工作人员有前两款规定行为的，对直接负责的主管人员和其他直接责任人员依法追究法律责任")
    (prerequisites := ["公共图书馆及其工作人员有前两款规定行为"])

@[legal_model] def art53Para1Model : LegalModel (List ReaderRightsClause) :=
  loss.literalModel
    "损坏文献设施或逾期未还造成财产损失或其他损害的依法承担民事责任。"
    "仅核对第 53 条第 1 款。"
    [.art53Para1CivilLiability]
@[legal_model] def art53Para1Map : LegalModel.EnumerationMapping art53Para1Model :=
  art53Para1Model.mapSingleExplicit "损坏公共图书馆的文献信息、设施设备或者未按照规定时限归还所借文献信息，造成财产损失或者其他损害的，依法承担民事责任"
  [.art53Para1CivilLiability]
@[norm_projection] def art53Para1Projection : LegalModel.EnumerationProjection art53Para1Model :=
  art53Para1Map.statement .penalty "行为人"
    (decode := art53Para1Map.decodeExact
      "依法承担民事责任"
      "损坏公共图书馆的文献信息、设施设备或者未按照规定时限归还所借文献信息，造成财产损失或者其他损害的，依法承担民事责任")
    (prerequisites := ["损坏公共图书馆的文献信息、设施设备或者未按照规定时限归还所借文献信息，造成财产损失或者其他损害"])

end CnLaw.Semantics.PublicLibrary.ReaderRights
