import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农民专业合作社法》总则、出资规则、设立大会、章程与工商登记

2017 年 12 月 27 日修订，2018 年 7 月 1 日起施行，现行有效（`cn_03_021`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c12435/201905/t20190521_275660.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农民专业合作社法`。

本模块建模并证明第一章全部条文（第 1–11 条）与第二章未覆盖条文（第 13–18 条），合计 17 条
（与既有 `Cooperative` 专题零重叠）：
- 第 1–4 条：立法宗旨与互助性经济组织定义、四类法定业务范围、五项基本原则；
- 第 5–9 条：法人资格与五类债务责任财产、成员以“出资额 + 公积金份额”为限的有限责任（单位：分）、
  平等市场地位与权益保护、不得从事与章程规定无关的活动、自愿设立或加入联合社；
- 第 10–11 条：国家扶持渠道与县级以上政府综合协调机制；
- 第 13 条：货币及可估价可依法转让的非货币出资（含土地经营权、林权）与“禁止债权充抵出资、禁止出资抵销债务”双向禁令；
- 第 14–15 条：全体设立人参加的设立大会及章程全体一致通过（复用 `CnLaw.Kernel.VotingThreshold.unanimity`）、十二项章程必备事项；
- 第 16 条（覆盖总账静态线索 `aa8fd798e475`）：七项设立登记材料、二十日办结期限、零登记收费、变更登记与同级农业部门通报，
  并忠实建模条文沿用机构改革前名称“工商行政管理部门”与 2018 年机构改革后“市场监督管理部门”的机构名称衔接对照；
- 第 17–18 条：年度报告报送与公示、对外投资以出资额为限承担有限责任。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeFoundationAndRegistration

open CnLaw CnLaw.Organization CnLaw.VotingThreshold

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第一章 总则（第 1–11 条） -/

/-- 第 3 条：农民专业合作社可开展的四类法定业务。 -/
@[legal_model, legal_non_action] inductive CoopBusinessCategory where
  | agriculturalInputsPurchaseAndUse
  | agriProductProductionSaleProcessing
  | ruralCraftsLeisureTourism
  | agriTechInfoFacilityService
  deriving DecidableEq, Repr

@[legal_model] def coopBusinessCategories : LegalModel (List CoopBusinessCategory) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 3 "1"
       "农民专业合作社以其成员为主要服务对象，开展以下一种或者多种业务："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 3 "1.1" "（一）农业生产资料的购买、使用；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 3 "1.2" "（二）农产品的生产、销售、加工、运输、贮藏及其他相关服务；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 3 "1.3" "（三）农村民间工艺及制品、休闲农业和乡村旅游资源的开发经营等；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 3 "1.4" "（四）与农业生产经营有关的技术、信息、设施建设运营等服务。", .relatedProvision, "第4项"⟩]
     conclusion := "农民专业合作社以成员为主要服务对象，可开展上述四类业务中的一种或多种。"
     scopeNote := "至少开展其中一种业务且以成员为主要服务对象；具体许可经营项目另受单行法约束。" },
   [.agriculturalInputsPurchaseAndUse, .agriProductProductionSaleProcessing,
    .ruralCraftsLeisureTourism, .agriTechInfoFacilityService]⟩

@[legal_model] def coopBusinessCategoriesMapping :
    LegalModel.EnumerationMapping coopBusinessCategories :=
  { entries := [
      ("农业生产资料的购买、使用", [.agriculturalInputsPurchaseAndUse]),
      ("农产品的生产、销售、加工、运输、贮藏及其他相关服务", [.agriProductProductionSaleProcessing]),
      ("农村民间工艺及制品、休闲农业和乡村旅游资源的开发经营等", [.ruralCraftsLeisureTourism]),
      ("与农业生产经营有关的技术、信息、设施建设运营等服务", [.agriTechInfoFacilityService])] }

/-- 第 1–3 条：农民专业合作社定义与业务范围合规核验。 -/
@[legal_model] structure CoopDefinitionFacts where
  householdContractBasis : FactStatus
  voluntaryAndDemocraticMutualAid : FactStatus
  primaryServiceToMembers : FactStatus
  activeCategories : List CoopBusinessCategory

@[legal_model] def coopDefinitionAndScopeMet : LegalModel (CoopDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 2 "1"
       "本法所称农民专业合作社，是指在农村家庭承包经营基础上，农产品的生产经营者或者农业生产经营服务的提供者、利用者，自愿联合、民主管理的互助性经济组织。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 1 "1"
          "为了规范农民专业合作社的组织和行为，鼓励、支持、引导农民专业合作社的发展，保护农民专业合作社及其成员的合法权益，推进农业农村现代化，制定本法。",
        .relatedProvision, "第1条明定立法宗旨。"⟩,
       ⟨coopBusinessCategories.reading.source, .relatedProvision, "第3条要求以成员为主要服务对象并开展一种或多种法定业务。"⟩]
     conclusion := "须以农村家庭承包经营为基础、自愿联合民主管理互助、以成员为主要服务对象，且至少开展第3条四类业务之一。"
     scopeNote := "业务清单为空时直接否定第3条“一种或者多种业务”要件。"
     externalFacts := ["家庭承包经营基础、自愿联合与民主管理特征、是否以成员为主要服务对象及实际开展业务类别。"] },
   fun f =>
     let hasBusiness := FactStatus.ofBool (!f.activeCategories.isEmpty)
     FactStatus.all [f.householdContractBasis, f.voluntaryAndDemocraticMutualAid,
       f.primaryServiceToMembers, hasBusiness]⟩

theorem art1_to_3_definition_iff (f : CoopDefinitionFacts) :
    coopDefinitionAndScopeMet.expected f = .established ↔
      f.householdContractBasis = .established ∧
      f.voluntaryAndDemocraticMutualAid = .established ∧
      f.primaryServiceToMembers = .established ∧
      f.activeCategories ≠ [] := by
  cases h : f.activeCategories with
  | nil =>
    simp [coopDefinitionAndScopeMet, h, FactStatus.all_eq_established_iff, FactStatus.ofBool]
  | cons _ _ =>
    simp [coopDefinitionAndScopeMet, h, FactStatus.all_eq_established_iff, FactStatus.ofBool]

theorem art1_purpose_requires_nonempty_service (f : CoopDefinitionFacts)
    (hEmpty : f.activeCategories = []) :
    coopDefinitionAndScopeMet.expected f = .negated := by
  unfold coopDefinitionAndScopeMet
  dsimp only
  rw [hEmpty]
  cases f.householdContractBasis <;> cases f.voluntaryAndDemocraticMutualAid <;>
    cases f.primaryServiceToMembers <;> rfl

theorem art3_business_categories_complete (c : CoopBusinessCategory) :
    coopBusinessCategories.expected.contains c = true := by
  cases c <;> decide

/-- 第 4 条：农民专业合作社须遵循的五项法定原则。 -/
@[legal_model, legal_non_action] inductive CoopPrinciple where
  | farmerMajority
  | serveMembersCommonInterest
  | voluntaryEntryFreeExit
  | equalStatusDemocraticManagement
  | surplusMainlyByTradeVolume
  deriving DecidableEq, Repr

@[legal_model] def coopPrinciples : LegalModel (List CoopPrinciple) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 4 "1"
       "农民专业合作社应当遵循下列原则："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 4 "1.1" "（一）成员以农民为主体；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 4 "1.2" "（二）以服务成员为宗旨，谋求全体成员的共同利益；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 4 "1.3" "（三）入社自愿、退社自由；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 4 "1.4" "（四）成员地位平等，实行民主管理；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 4 "1.5" "（五）盈余主要按照成员与农民专业合作社的交易量（额）比例返还。", .relatedProvision, "第5项"⟩]
     conclusion := "五项基本原则构成农民专业合作社区别于一般营利公司与农村集体经济组织的核心法律特征。"
     scopeNote := "量化规则分别由第20、22、25、44条具体落实。" },
   [.farmerMajority, .serveMembersCommonInterest, .voluntaryEntryFreeExit,
    .equalStatusDemocraticManagement, .surplusMainlyByTradeVolume]⟩

@[legal_model] def coopPrinciplesMapping : LegalModel.EnumerationMapping coopPrinciples :=
  { entries := [
      ("成员以农民为主体", [.farmerMajority]),
      ("以服务成员为宗旨，谋求全体成员的共同利益", [.serveMembersCommonInterest]),
      ("入社自愿、退社自由", [.voluntaryEntryFreeExit]),
      ("成员地位平等，实行民主管理", [.equalStatusDemocraticManagement]),
      ("盈余主要按照成员与农民专业合作社的交易量（额）比例返还", [.surplusMainlyByTradeVolume])] }

@[legal_model] def followsAllCoopPrinciples :
    LegalModel ((CoopPrinciple → FactStatus) → FactStatus) :=
  ⟨{ source := coopPrinciples.reading.source
     methods := [.literal]
     conclusion := "五项原则均须遵守，任一项明确违背即否定本条合规。"
     scopeNote := "逐项核验外部查明状态。"
     externalFacts := ["五项原则各自的遵守状态。"] },
   fun f => FactStatus.all (coopPrinciples.expected.map f)⟩

theorem art4_principles_iff (f : CoopPrinciple → FactStatus) :
    followsAllCoopPrinciples.expected f = .established ↔
      ∀ p ∈ coopPrinciples.expected, f p = .established := by
  simp [followsAllCoopPrinciples, FactStatus.all_eq_established_iff]

/-- 第 5 条、第 6 条：合作社法人财产来源、法人债务承担与成员有限责任边界（金额单位：分）。 -/
@[legal_model, legal_non_action] inductive CoopPropertySource where
  | memberContribution
  | commonReserve
  | stateFiscalSubsidy
  | thirdPartyDonation
  | otherLawfulAssets
  deriving DecidableEq, Repr

@[legal_model] def coopPropertySources : LegalModel (List CoopPropertySource) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 5 "2"
       "农民专业合作社对由成员出资、公积金、国家财政直接补助、他人捐赠以及合法取得的其他资产所形成的财产，享有占有、使用和处分的权利，并以上述财产对债务承担责任。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 5 "1"
          "农民专业合作社依照本法登记，取得法人资格。",
        .relatedProvision, "第5条第1款确定登记取得法人资格。"⟩]
     conclusion := "合作社对成员出资、公积金、国家财政直接补助、他人捐赠及其他合法资产享有占有、使用和处分权，并以全部上述财产对外承担债务责任。"
     scopeNote := "注意与第53条区分：国家财政直接补助财产可对外清偿债务，但解散破产清算时不得作为可分配剩余资产分配给成员。" },
   [.memberContribution, .commonReserve, .stateFiscalSubsidy,
    .thirdPartyDonation, .otherLawfulAssets]⟩

@[legal_model] def coopPropertySourcesMapping :
    LegalModel.EnumerationMapping coopPropertySources :=
  { entries := [
      ("成员出资", [.memberContribution]),
      ("公积金", [.commonReserve]),
      ("国家财政直接补助", [.stateFiscalSubsidy]),
      ("他人捐赠", [.thirdPartyDonation]),
      ("合法取得的其他资产", [.otherLawfulAssets])] }

/-- 第 6 条：成员对合作社承担责任的法定上限为账户内记载的出资额与公积金份额之和（单位：分）。 -/
@[legal_model] def memberLiabilityCapFen : LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 6 "1"
       "农民专业合作社成员以其账户内记载的出资额和公积金份额为限对农民专业合作社承担责任。"
     methods := [.literal]
     conclusion := "面对任一合作社债务额，单个成员承担的有限责任上限为 min(所涉债务, 成员账户出资额 + 公积金份额)。"
     scopeNote := "注意与第58条联合社成员责任区分：普通合作社成员责任含公积金份额，联合社成员仅以出资额为限。"
     externalFacts := ["成员账户记载的出资额（分）、公积金份额（分）及所涉合作社债务（分）。"] },
   fun contributionFen reserveShareFen debtFen =>
     min debtFen (contributionFen + reserveShareFen)⟩

theorem art5_property_sources_complete (s : CoopPropertySource) :
    coopPropertySources.expected.contains s = true := by
  cases s <;> decide

theorem art6_member_liability_bounded (c r d : Nat) :
    memberLiabilityCapFen.expected c r d ≤ c + r ∧
    memberLiabilityCapFen.expected c r d ≤ d := by
  simp [memberLiabilityCapFen]
  omega

/-- 第 5、7、8、9 条：登记法人状态、平等地位保护、章程业务界限与自愿加入联合社权利。 -/
@[legal_model] structure CoopGeneralStatusFacts where
  registeredUnderLaw : FactStatus
  infringedByThirdParty : FactStatus
  obeysLawAndEthics : FactStatus
  activityWithinCharterScope : FactStatus
  voluntarilyElectsFederation : FactStatus

@[legal_model] structure CoopGeneralStatusOutput where
  hasLegalPersonStatus : FactStatus
  protectedAgainstInfringement : FactStatus
  conductCompliant : FactStatus
  mayFormOrJoinFederation : FactStatus

@[legal_model] def coopGeneralStatus :
    LegalModel (CoopGeneralStatusFacts → CoopGeneralStatusOutput) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 8 "1"
       "农民专业合作社从事生产经营活动，应当遵守法律，遵守社会公德、商业道德，诚实守信，不得从事与章程规定无关的活动。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 5 "1"
          "农民专业合作社依照本法登记，取得法人资格。",
        .relatedProvision, "第5条第1款法人资格。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 7 "1"
          "国家保障农民专业合作社享有与其他市场主体平等的法律地位。",
        .relatedProvision, "第7条第1款平等市场主体地位。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 7 "2"
          "国家保护农民专业合作社及其成员的合法权益，任何单位和个人不得侵犯。",
        .relatedProvision, "第7条第2款禁止侵犯合法权益。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 9 "1"
          "农民专业合作社为扩大生产经营和服务的规模，发展产业化经营，提高市场竞争力，可以依法自愿设立或者加入农民专业合作社联合社。",
        .relatedProvision, "第9条自愿设立或加入联合社权利。"⟩]
     conclusion := "依法登记取得法人资格；平等市场地位与合法权益受国家保护；生产经营活动须守法诚信且不得超出章程规定范围；在自愿基础上可依法设立或加入联合社。"
     scopeNote := "超出章程规定无关活动直接否定第8条合规性；设立联合社还须满足第56条三个以上合作社要件。"
     externalFacts := ["是否依法登记、是否存在外部侵害、是否守法诚信、活动是否在章程范围内、是否自愿设立或加入联合社。"] },
   fun f =>
     { hasLegalPersonStatus := f.registeredUnderLaw
       protectedAgainstInfringement := f.infringedByThirdParty.not
       conductCompliant := f.obeysLawAndEthics.and f.activityWithinCharterScope
       mayFormOrJoinFederation := f.registeredUnderLaw.and f.voluntarilyElectsFederation }⟩

theorem art8_ultra_vires_prohibited (f : CoopGeneralStatusFacts)
    (hOut : f.activityWithinCharterScope = .negated) :
    (coopGeneralStatus.expected f).conductCompliant = .negated := by
  unfold coopGeneralStatus
  dsimp only
  rw [hOut]
  cases f.obeysLawAndEthics <;> rfl

theorem art7_art9_status_iff (f : CoopGeneralStatusFacts) :
    (coopGeneralStatus.expected f).hasLegalPersonStatus = .established ↔
      f.registeredUnderLaw = .established := Iff.rfl

theorem art7_infringement_negates_protection (f : CoopGeneralStatusFacts) :
    (coopGeneralStatus.expected f).protectedAgainstInfringement = .established ↔
      f.infringedByThirdParty = .negated := by
  unfold coopGeneralStatus
  dsimp only
  cases f.infringedByThirdParty <;> decide

theorem art9_federation_requires_registration_and_voluntariness (f : CoopGeneralStatusFacts) :
    (coopGeneralStatus.expected f).mayFormOrJoinFederation = .established ↔
      f.registeredUnderLaw = .established ∧ f.voluntarilyElectsFederation = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 第 10、11 条：国家扶持渠道与县级以上政府综合协调、农业部门指导服务职责。 -/
@[legal_model] def stateSupportAndCoordinationMet :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 11 "1"
       "县级以上人民政府应当建立农民专业合作社工作的综合协调机制，统筹指导、协调、推动农民专业合作社的建设和发展。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 10 "1"
          "国家通过财政支持、税收优惠和金融、科技、人才的扶持以及产业政策引导等措施，促进农民专业合作社的发展。",
        .relatedProvision, "第10条第1款规定国家六类扶持引导措施。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 10 "2"
          "国家鼓励和支持公民、法人和其他组织为农民专业合作社提供帮助和服务。",
        .relatedProvision, "第10条第2款鼓励社会力量提供帮助服务。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 10 "3"
          "对发展农民专业合作社事业做出突出贡献的单位和个人，按照国家有关规定予以表彰和奖励。",
        .relatedProvision, "第10条第3款突出贡献表彰奖励。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 11 "2"
          "县级以上人民政府农业主管部门、其他有关部门和组织应当依据各自职责，对农民专业合作社的建设和发展给予指导、扶持和服务。",
        .relatedProvision, "第11条第2款规定农业主管部门及其他部门职责分工。"⟩]
     conclusion := "分别核验第10条突出贡献表彰条件与第11条县级以上政府综合协调及部门指导扶持履职状态。"
     scopeNote := "具体扶持政策由第八章第64–68条细化。"
     externalFacts := ["是否作出突出贡献并符合国家表彰规定、县级以上政府是否建立综合协调机制、农业等有关部门是否依法履行指导扶持服务职责。"] },
   fun awardQualified coordinationMechanismSet departmentsFulfilled =>
     (awardQualified, coordinationMechanismSet.and departmentsFulfilled)⟩

theorem art10_award_eligibility_iff (a c d : FactStatus) :
    (stateSupportAndCoordinationMet.expected a c d).1 = .established ↔ a = .established := Iff.rfl

theorem art10_art11_coordination_iff (a c d : FactStatus) :
    (stateSupportAndCoordinationMet.expected a c d).2 = .established ↔
      c = .established ∧ d = .established :=
  FactStatus.and_eq_established_iff c d

/-! ## 第二章 出资、设立大会、章程与登记（第 13–18 条） -/

/-- 第 13 条第 1 款：允许的出资方式类别。 -/
@[legal_model, legal_non_action] inductive ContributionAssetKind where
  | currency
  | physicalProperty
  | intellectualProperty
  | landManagementRight
  | forestryRight
  | otherCharterAllowed
  deriving DecidableEq, Repr

@[legal_model] def contributionAssetKinds : LegalModel (List ContributionAssetKind) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 13 "1"
       "农民专业合作社成员可以用货币出资，也可以用实物、知识产权、土地经营权、林权等可以用货币估价并可以依法转让的非货币财产，以及章程规定的其他方式作价出资；但是，法律、行政法规规定不得作为出资的财产除外。"
     methods := [.literal]
     conclusion := "货币、实物、知识产权、土地经营权、林权及其他章程允许方式均可作价出资，非货币财产须可估价、可依法转让且不属于法律法规禁止出资财产。"
     scopeNote := "不替代具体评估作价或权属过户登记审查。" },
   [.currency, .physicalProperty, .intellectualProperty,
    .landManagementRight, .forestryRight, .otherCharterAllowed]⟩

@[legal_model] def contributionAssetKindsMapping :
    LegalModel.EnumerationMapping contributionAssetKinds :=
  { entries := [
      ("货币", [.currency]),
      ("实物", [.physicalProperty]),
      ("知识产权", [.intellectualProperty]),
      ("土地经营权", [.landManagementRight]),
      ("林权", [.forestryRight]),
      ("章程规定的其他方式", [.otherCharterAllowed])] }

/-- 第 13 条第 1–2 款：出资合法性与“禁债权充抵出资 / 禁出资抵销债务”双向禁令核验。 -/
@[legal_model] structure CapitalContributionFacts where
  assetKind : ContributionAssetKind
  monetaryAppraisable : FactStatus
  lawfullyTransferable : FactStatus
  prohibitedByLawOrAdminReg : FactStatus
  usesClaimToOffsetContribution : FactStatus
  usesContributionToOffsetDebt : FactStatus

@[legal_model] def capitalContributionValid : LegalModel (CapitalContributionFacts → FactStatus) :=
  ⟨{ source := contributionAssetKinds.reading.source
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 13 "2"
          "农民专业合作社成员不得以对该社或者其他成员的债权，充抵出资；不得以缴纳的出资，抵销对该社或者其他成员的债务。",
        .relatedProvision, "第13条第2款设置双向绝对禁止抵销规则。"⟩]
     conclusion := "货币出资须排除法律法规禁止与双向抵销；非货币出资还须同时满足可用货币估价且可依法转让；凡涉及债权充抵出资或出资抵销债务任一情形，一律禁止。"
     scopeNote := "双向抵销禁令同时覆盖针对合作社与针对其他成员的债权债务。"
     externalFacts := ["出资财产类别、能否货币估价、能否依法转让、是否属法律法规禁止出资财产、是否以债权充抵出资或以出资抵销债务。"] },
   fun f =>
     let assetOk := match f.assetKind with
       | .currency => .established
       | _ => f.monetaryAppraisable.and f.lawfullyTransferable
     FactStatus.all [assetOk, f.prohibitedByLawOrAdminReg.not,
       f.usesClaimToOffsetContribution.not, f.usesContributionToOffsetDebt.not]⟩

theorem art13_dual_setoff_prohibited (f : CapitalContributionFacts) :
    (f.usesClaimToOffsetContribution = .established → capitalContributionValid.expected f = .negated) ∧
    (f.usesContributionToOffsetDebt = .established → capitalContributionValid.expected f = .negated) := by
  constructor <;> intro h <;> unfold capitalContributionValid <;> dsimp only <;> rw [h]
  · cases f.assetKind <;>
      cases f.monetaryAppraisable <;> cases f.lawfullyTransferable <;>
      cases f.prohibitedByLawOrAdminReg <;> cases f.usesContributionToOffsetDebt <;> rfl
  · cases f.assetKind <;>
      cases f.monetaryAppraisable <;> cases f.lawfullyTransferable <;>
      cases f.prohibitedByLawOrAdminReg <;> cases f.usesClaimToOffsetContribution <;> rfl

/-- 第 14 条：设立大会由全体设立人参加，章程须由全体设立人一致通过（复用 `VotingThreshold.unanimity`）。 -/
@[legal_model] def foundingCharterAdoptionRule : LegalModel VoteRule :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 14 "2.1"
       "（一）通过本社章程，章程应当由全体设立人一致通过；"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 14 "1"
          "设立农民专业合作社，应当召开由全体设立人参加的设立大会。设立时自愿成为该社成员的人为设立人。",
        .relatedProvision, "第14条第1款要求全体设立人参加设立大会。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 14 "2"
          "设立大会行使下列职权：", .relatedProvision, "第14条第2款设立大会三项职权统领句。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 14 "2.2"
          "（二）选举产生理事长、理事、执行监事或者监事会成员；", .relatedProvision, "第2项选举职权。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 14 "2.3"
          "（三）审议其他重大事项。", .relatedProvision, "第3项审议其他重大事项。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 12 "1.1"
          "（一）有五名以上符合本法第十九条、第二十条规定的成员；",
        .relatedProvision, "第12条第1项规定设立人数下限为5名。"⟩]
     conclusion := "设立大会须全体设立人（至少5人）出席，通过章程须全体设立人一致同意（100% 表决通过，任一人缺席或反对均不能通过）。"
     scopeNote := "仅建模设立大会通过章程的一致同意规则，选举产生理事长等事项的表决细则由设立大会程序确定。" },
   { quorum := some unanimity
     approval := unanimity
     approvalBase := .totalEligible
     minTotal := 5
     minPresent := 5 }⟩

theorem art14_charter_unanimity_iff (t : Tally) (hExcl : t.excluded = 0) :
    evaluateVote foundingCharterAdoptionRule.expected t = some .approved ↔
      5 ≤ t.total ∧ t.present = t.total ∧ t.yes = t.total := by
  rw [evaluateVote_approved_iff]
  change (foundingCharterAdoptionRule.expected.valid = true) ∧
    (decide (5 ≤ t.total ∧ t.excluded ≤ t.total ∧ 0 < t.total - t.excluded ∧
      t.present ≤ t.total - t.excluded ∧ t.yes ≤ t.present) = true) ∧
    ((decide (5 ≤ t.present) && decide (1 * (t.total - t.excluded) ≤ 1 * t.present)) = true) ∧
    (decide (1 * (t.total - t.excluded) ≤ 1 * t.yes) = true) ↔ _
  have hv : foundingCharterAdoptionRule.expected.valid = true := by decide
  simp only [hv, hExcl, Nat.sub_zero, Nat.one_mul, Bool.and_eq_true, decide_eq_true_eq, true_and]
  constructor <;> intro h <;> omega

theorem art14_single_dissent_blocks_charter (n : Nat) (hn : 5 ≤ n) :
    evaluateVote foundingCharterAdoptionRule.expected ⟨n, 0, n, n - 1⟩ = some .rejected := by
  rw [evaluateVote_rejected_iff]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · change decide (5 ≤ n ∧ 0 ≤ n ∧ 0 < n - 0 ∧ n ≤ n - 0 ∧ n - 1 ≤ n) = true
    rw [decide_eq_true_eq]; omega
  · change (decide (5 ≤ n) && decide (1 * (n - 0) ≤ 1 * n)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · change decide (1 * (n - 0) ≤ 1 * (n - 1)) = false
    rw [decide_eq_false_iff_not]; omega

/-- 第 15 条：农民专业合作社章程应当载明的十二项法定事项。 -/
@[legal_model, legal_non_action] inductive CoopCharterItem where
  | nameAndDomicile
  | businessScope
  | membershipAndExitExpulsion
  | memberRightsAndDuties
  | organsAndRules
  | contributionTransferInheritPledge
  | financeSurplusAndLoss
  | charterAmendmentProcedure
  | dissolutionAndLiquidation
  | announcementMattersAndChannel
  | additionalVotingRights
  | otherRequiredMatters
  deriving DecidableEq, Repr

@[legal_model] def coopCharterItems : LegalModel (List CoopCharterItem) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1"
       "农民专业合作社章程应当载明下列事项："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.1" "（一）名称和住所；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.2" "（二）业务范围；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.3" "（三）成员资格及入社、退社和除名；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.4" "（四）成员的权利和义务；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.5" "（五）组织机构及其产生办法、职权、任期、议事规则；", .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.6" "（六）成员的出资方式、出资额，成员出资的转让、继承、担保；", .relatedProvision, "第6项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.7" "（七）财务管理和盈余分配、亏损处理；", .relatedProvision, "第7项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.8" "（八）章程修改程序；", .relatedProvision, "第8项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.9" "（九）解散事由和清算办法；", .relatedProvision, "第9项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.10" "（十）公告事项及发布方式；", .relatedProvision, "第10项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.11" "（十一）附加表决权的设立、行使方式和行使范围；", .relatedProvision, "第11项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 15 "1.12" "（十二）需要载明的其他事项。", .relatedProvision, "第12项"⟩]
     conclusion := "合作社章程须齐备全部十二项法定事项，缺任一项均不完备。"
     scopeNote := "第12项依具体合作社实际需要核验。" },
   [.nameAndDomicile, .businessScope, .membershipAndExitExpulsion,
    .memberRightsAndDuties, .organsAndRules, .contributionTransferInheritPledge,
    .financeSurplusAndLoss, .charterAmendmentProcedure, .dissolutionAndLiquidation,
    .announcementMattersAndChannel, .additionalVotingRights, .otherRequiredMatters]⟩

@[legal_model] def coopCharterItemsMapping : LegalModel.EnumerationMapping coopCharterItems :=
  { entries := [
      ("名称和住所", [.nameAndDomicile]),
      ("业务范围", [.businessScope]),
      ("成员资格及入社、退社和除名", [.membershipAndExitExpulsion]),
      ("成员的权利和义务", [.memberRightsAndDuties]),
      ("组织机构及其产生办法、职权、任期、议事规则", [.organsAndRules]),
      ("成员的出资方式、出资额，成员出资的转让、继承、担保", [.contributionTransferInheritPledge]),
      ("财务管理和盈余分配、亏损处理", [.financeSurplusAndLoss]),
      ("章程修改程序", [.charterAmendmentProcedure]),
      ("解散事由和清算办法", [.dissolutionAndLiquidation]),
      ("公告事项及发布方式", [.announcementMattersAndChannel]),
      ("附加表决权的设立、行使方式和行使范围", [.additionalVotingRights]),
      ("需要载明的其他事项", [.otherRequiredMatters])] }

@[legal_model] def coopCharterComplete : LegalModel ((CoopCharterItem → FactStatus) → FactStatus) :=
  ⟨{ source := coopCharterItems.reading.source
     methods := [.literal]
     conclusion := "十二项章程必备事项逐项齐备时方满足第15条。"
     scopeNote := "仅核内容齐备，不替代全体设立人一致通过要件（见第14条）。"
     externalFacts := ["十二项章程事项各自的记载状态。"] },
   fun recorded => FactStatus.all (coopCharterItems.expected.map recorded)⟩

theorem art15_charter_complete_iff (r : CoopCharterItem → FactStatus) :
    coopCharterComplete.expected r = .established ↔
      ∀ c ∈ coopCharterItems.expected, r c = .established := by
  simp [coopCharterComplete, FactStatus.all_eq_established_iff]

/-! ### 第 16 条：设立登记材料、20 日办结、零收费及机构改革名称衔接（静态线索 `aa8fd798e475`） -/

/-- 第 16 条第 1 款：设立登记须提交的七项材料。 -/
@[legal_model, legal_non_action] inductive RegistrationDocument where
  | applicationForm
  | signedFoundingMinutes
  | signedCharter
  | officerAppointmentAndId
  | signedContributionList
  | domicileUseProof
  | otherStatutoryDocuments
  deriving DecidableEq, Repr

@[legal_model] def registrationDocuments : LegalModel (List RegistrationDocument) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1"
       "设立农民专业合作社，应当向工商行政管理部门提交下列文件，申请设立登记："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1.1" "（一）登记申请书；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1.2" "（二）全体设立人签名、盖章的设立大会纪要；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1.3" "（三）全体设立人签名、盖章的章程；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1.4" "（四）法定代表人、理事的任职文件及身份证明；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1.5" "（五）出资成员签名、盖章的出资清单；", .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1.6" "（六）住所使用证明；", .relatedProvision, "第6项"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "1.7" "（七）法律、行政法规规定的其他文件。", .relatedProvision, "第7项"⟩]
     conclusion := "设立登记须齐备申请书、全体设立人签章的设立大会纪要与章程、任职与身份证明、出资清单、住所使用证明及其他法定文件共七项。"
     scopeNote := "条文沿用 2018 年国务院机构改革前名称“工商行政管理部门”，现行职责已由市场监督管理部门承继。" },
   [.applicationForm, .signedFoundingMinutes, .signedCharter, .officerAppointmentAndId,
    .signedContributionList, .domicileUseProof, .otherStatutoryDocuments]⟩

@[legal_model] def registrationDocumentsMapping :
    LegalModel.EnumerationMapping registrationDocuments :=
  { entries := [
      ("登记申请书", [.applicationForm]),
      ("全体设立人签名、盖章的设立大会纪要", [.signedFoundingMinutes]),
      ("全体设立人签名、盖章的章程", [.signedCharter]),
      ("法定代表人、理事的任职文件及身份证明", [.officerAppointmentAndId]),
      ("出资成员签名、盖章的出资清单", [.signedContributionList]),
      ("住所使用证明", [.domicileUseProof]),
      ("法律、行政法规规定的其他文件", [.otherStatutoryDocuments])] }

/-- 第 16 条第 2、4、5 款：登记办理程序核验（材料齐备、自受理之日起二十日内办结、零登记费用、通报同级农业等部门）。 -/
@[legal_model] structure RegistrationProcedureFacts where
  documentsSubmitted : RegistrationDocument → FactStatus
  processingDays : Option Nat
  chargedFeeFen : Nat
  notifiedAgriDepartment : FactStatus

@[legal_model] def registrationProcedureCompliant :
    LegalModel (RegistrationProcedureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "2"
       "登记机关应当自受理登记申请之日起二十日内办理完毕，向符合登记条件的申请者颁发营业执照，登记类型为农民专业合作社。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨registrationDocuments.reading.source, .relatedProvision, "第16条第1款七项设立登记提交材料。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "3"
          "农民专业合作社法定登记事项变更的，应当申请变更登记。",
        .relatedProvision, "第16条第3款变更登记义务。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "4"
          "登记机关应当将农民专业合作社的登记信息通报同级农业等有关部门。",
        .relatedProvision, "第16条第4款跨部门登记信息通报义务。"⟩,
       ⟨.inEdition ⟨"cn_03_021", "2018-07-01"⟩ 16 "5"
          "农民专业合作社登记办法由国务院规定。办理登记不得收取费用。",
        .relatedProvision, "第16条第5款明定办理登记不得收取费用。"⟩]
     conclusion := "七项材料齐备、受理后二十日内办结（含第二十日）、登记收费为零且依法向同级农业等部门通报登记信息，方全面满足第16条程序要求。"
     scopeNote := "收取任何正数登记费（chargedFeeFen > 0）或超二十日办结均违反本条。"
     externalFacts := ["七项材料提交情况、受理至办结计入日数、实收登记费用（分）、是否通报同级农业等部门。"] },
   fun f =>
     let docsOk := FactStatus.all (registrationDocuments.expected.map f.documentsSubmitted)
     let timeOk := match f.processingDays with
       | none => .undetermined
       | some d => FactStatus.ofBool (decide (d ≤ 20))
     let freeOk := FactStatus.ofBool (decide (f.chargedFeeFen = 0))
     FactStatus.all [docsOk, timeOk, freeOk, f.notifiedAgriDepartment]⟩

theorem art16_twenty_day_and_zero_fee_boundaries :
    registrationProcedureCompliant.expected ⟨fun _ => .established, some 20, 0, .established⟩ = .established ∧
    registrationProcedureCompliant.expected ⟨fun _ => .established, some 21, 0, .established⟩ = .negated ∧
    registrationProcedureCompliant.expected ⟨fun _ => .established, some 10, 1, .established⟩ = .negated ∧
    registrationProcedureCompliant.expected ⟨fun _ => .established, none, 0, .established⟩ = .undetermined := by
  decide

/-- 第 16 条第 1 款机构名称沿革对照（静态线索 `aa8fd798e475`）：
区分条文字面名称（工商行政管理部门）与 2018 年机构改革后承继机关名称（市场监督管理部门）。 -/
@[legal_model, legal_non_action] inductive RegistrationAuthorityName where
  | industryCommerceAdmin
  | marketRegulationAdmin
  deriving DecidableEq, Repr

attribute [legal_auxiliary "2018年国务院机构改革后承继登记职能的现行机关名称，用于对照第16条字面机构名称滞后"]
  RegistrationAuthorityName.marketRegulationAdmin

@[legal_model] def literalRegistrationAuthorities : LegalModel (List RegistrationAuthorityName) :=
  ⟨{ source := registrationDocuments.reading.source
     methods := [.literal]
     conclusion := "第16条第1款字面文本仍写“工商行政管理部门”，尚未随 2018 年国务院机构改革同步修订为“市场监督管理部门”。"
     scopeNote := "本模型忠实记载条文字面名称，实务承继适用《2018年国务院机构改革方案》与《市场主体登记管理条例》。" },
   [.industryCommerceAdmin]⟩

@[legal_model] def literalRegistrationAuthoritiesMapping :
    LegalModel.EnumerationMapping literalRegistrationAuthorities :=
  { entries := [("工商行政管理部门", [.industryCommerceAdmin])] }

/-- 2018 年机构改革后实务承继机关对照函数（仅作跨规范机构名称衔接对照）。 -/
@[legal_auxiliary "2018年国务院机构改革后承继机关对照函数，不改写第16条原文"]
def post2018ReformRegistrationAuthority (a : RegistrationAuthorityName) : Bool :=
  match a with
  | .marketRegulationAdmin => true
  | .industryCommerceAdmin => false

/-- 静态线索 `aa8fd798e475` 名称滞后分歧证明：
条文字面机关名称与 2018 年机构改革后现行市场监管部门名称不一致（`Interpretation.DisagreeOn`），提示修法时同步更新机关名称。 -/
theorem art16_agency_name_reform_divergence :
    Interpretation.DisagreeOn
      (fun _ : RegistrationAuthorityName => True)
      (fun a => literalRegistrationAuthorities.expected.contains a = true)
      (fun a => post2018ReformRegistrationAuthority a = true) := by
  refine ⟨.marketRegulationAdmin, trivial, Or.inr ⟨rfl, by decide⟩⟩

/-! ### 第 17、18 条：年度报告公示与对外出资有限责任 -/

/-- 第 17 条：向登记机关报送年度报告并向社会公示的双重要件。 -/
@[legal_model] def annualReportDutyMet : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 17 "1"
       "农民专业合作社应当按照国家有关规定，向登记机关报送年度报告，并向社会公示。"
     methods := [.literal]
     conclusion := "须同时完成向登记机关报送年度报告和向社会公示两项义务。"
     scopeNote := "报送时限与公示平台由国家企业信用信息公示相关行政法规规定。"
     externalFacts := ["是否按规定向登记机关报送年度报告、是否向社会公示。"] },
   fun filedWithRegistry disclosedToPublic => filedWithRegistry.and disclosedToPublic⟩

theorem art17_annual_report_iff (f p : FactStatus) :
    annualReportDutyMet.expected f p = .established ↔ f = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff f p

/-- 第 18 条：农民专业合作社向公司等企业投资时，以出资额为限对所投资企业承担责任（单位：分）。 -/
@[legal_model] def externalInvestmentLiabilityCapFen : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_03_021", "2018-07-01"⟩ 18 "1"
       "农民专业合作社可以依法向公司等企业投资，以其出资额为限对所投资企业承担责任。"
     methods := [.literal]
     conclusion := "对外投资企业的债务责任上限为 min(所涉企业债务, 合作社对该企业的出资额)。"
     scopeNote := "金额单位为分；对外投资决策须依第29条第3项经成员大会决定。"
     externalFacts := ["合作社对所投资企业的出资额（分）与所投资企业债务额（分）。"] },
   fun investedContributionFen enterpriseDebtFen =>
     min enterpriseDebtFen investedContributionFen⟩

theorem art18_investment_liability_bounded (c d : Nat) :
    externalInvestmentLiabilityCapFen.expected c d ≤ c ∧
    externalInvestmentLiabilityCapFen.expected c d ≤ d := by
  simp [externalInvestmentLiabilityCapFen]
  omega

/-! ### 匿名纯内核回归例 -/

example :
    coopDefinitionAndScopeMet.expected ⟨.established, .established, .established, [.agriTechInfoFacilityService]⟩ = .established ∧
    coopDefinitionAndScopeMet.expected ⟨.established, .established, .established, []⟩ = .negated ∧
    memberLiabilityCapFen.expected 500_000 100_000 900_000 = 600_000 ∧
    capitalContributionValid.expected ⟨.landManagementRight, .established, .established, .negated, .negated, .negated⟩ = .established ∧
    capitalContributionValid.expected ⟨.currency, .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    evaluateVote foundingCharterAdoptionRule.expected ⟨5, 0, 5, 5⟩ = some .approved ∧
    externalInvestmentLiabilityCapFen.expected 200_000 500_000 = 200_000 := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art1_to_3_definition_negated_iff (f : CoopDefinitionFacts) :
    coopDefinitionAndScopeMet.expected f = .negated ↔
      f.householdContractBasis = .negated ∨
      f.voluntaryAndDemocraticMutualAid = .negated ∨
      f.primaryServiceToMembers = .negated ∨
      f.activeCategories = [] := by
  simp [coopDefinitionAndScopeMet, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff]

theorem art4_principles_negated_iff (f : CoopPrinciple → FactStatus) :
    followsAllCoopPrinciples.expected f = .negated ↔
      ∃ p ∈ coopPrinciples.expected, f p = .negated := by
  simp [followsAllCoopPrinciples, FactStatus.all_eq_negated_iff]

theorem art7_to_9_coopGeneralStatus_tristate_iff (f : CoopGeneralStatusFacts) :
    (coopGeneralStatus.expected f).hasLegalPersonStatus = f.registeredUnderLaw ∧
    ((coopGeneralStatus.expected f).protectedAgainstInfringement = .negated ↔
      f.infringedByThirdParty = .established) ∧
    ((coopGeneralStatus.expected f).conductCompliant = .established ↔
      f.obeysLawAndEthics = .established ∧ f.activityWithinCharterScope = .established) ∧
    ((coopGeneralStatus.expected f).conductCompliant = .negated ↔
      f.obeysLawAndEthics = .negated ∨ f.activityWithinCharterScope = .negated) ∧
    ((coopGeneralStatus.expected f).mayFormOrJoinFederation = .negated ↔
      f.registeredUnderLaw = .negated ∨ f.voluntarilyElectsFederation = .negated) := by
  simp [coopGeneralStatus, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art10_art11_stateSupportAndCoordination_tristate_iff (a c d : FactStatus) :
    (stateSupportAndCoordinationMet.expected a c d).1 = a ∧
    ((stateSupportAndCoordinationMet.expected a c d).2 = .negated ↔
      c = .negated ∨ d = .negated) := by
  simp [stateSupportAndCoordinationMet, FactStatus.and_eq_negated_iff]

theorem art13_capitalContribution_tristate_iff (f : CapitalContributionFacts) :
    (capitalContributionValid.expected f = .established ↔
      (f.assetKind = .currency ∨
       (f.monetaryAppraisable = .established ∧ f.lawfullyTransferable = .established)) ∧
      f.prohibitedByLawOrAdminReg = .negated ∧
      f.usesClaimToOffsetContribution = .negated ∧
      f.usesContributionToOffsetDebt = .negated) ∧
    (capitalContributionValid.expected f = .negated ↔
      (f.assetKind ≠ .currency ∧
       (f.monetaryAppraisable = .negated ∨ f.lawfullyTransferable = .negated)) ∨
      f.prohibitedByLawOrAdminReg = .established ∨
      f.usesClaimToOffsetContribution = .established ∨
      f.usesContributionToOffsetDebt = .established) := by
  cases hk : f.assetKind <;>
    simp [capitalContributionValid, hk, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
      FactStatus.not_eq_negated_iff]

theorem art15_charter_complete_negated_iff (r : CoopCharterItem → FactStatus) :
    coopCharterComplete.expected r = .negated ↔
      ∃ c ∈ coopCharterItems.expected, r c = .negated := by
  simp [coopCharterComplete, FactStatus.all_eq_negated_iff]

theorem art16_registrationProcedure_tristate_iff (f : RegistrationProcedureFacts) :
    (registrationProcedureCompliant.expected f = .established ↔
      (∀ doc ∈ registrationDocuments.expected, f.documentsSubmitted doc = .established) ∧
      (∃ d, f.processingDays = some d ∧ d ≤ 20) ∧
      f.chargedFeeFen = 0 ∧
      f.notifiedAgriDepartment = .established) ∧
    (registrationProcedureCompliant.expected f = .negated ↔
      (∃ doc ∈ registrationDocuments.expected, f.documentsSubmitted doc = .negated) ∨
      (∃ d, f.processingDays = some d ∧ 20 < d) ∨
      f.chargedFeeFen ≠ 0 ∨
      f.notifiedAgriDepartment = .negated) := by
  cases hp : f.processingDays with
  | none =>
    simp [registrationProcedureCompliant, hp, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.all_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]
  | some d =>
    simp [registrationProcedureCompliant, hp, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.all_eq_established_iff,
      FactStatus.all_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem art17_annual_report_negated_iff (f p : FactStatus) :
    annualReportDutyMet.expected f p = .negated ↔
      f = .negated ∨ p = .negated :=
  FactStatus.and_eq_negated_iff f p

theorem art17_annual_report_tristate_iff (f p : FactStatus) :
    (annualReportDutyMet.expected f p = .established ↔ f = .established ∧ p = .established) ∧
    (annualReportDutyMet.expected f p = .negated ↔ f = .negated ∨ p = .negated) ∧
    (annualReportDutyMet.expected f p = .undetermined ↔
      (f ≠ .negated ∧ p ≠ .negated) ∧ (f = .undetermined ∨ p = .undetermined)) := by
  cases f <;> cases p <;> decide

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeFoundationAndRegistration
