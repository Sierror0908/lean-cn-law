import CnLaw.Kernel.LegalModel.Attributes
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

end CnLaw.Semantics.PublicLibrary.ReaderRights
