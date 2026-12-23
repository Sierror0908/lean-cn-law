import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions

/-!
# 《中华人民共和国未成年人保护法》第四章 社会保护（第 42–60、63 条）

本模块形式化《中华人民共和国未成年人保护法》（2024-04-26 第二次修正版）第四章社会保护的
全部 20 个未覆盖条文（第 61、62 条已由 `CnLaw.Semantics.Social.MinorsProtection.Safeguards`
建模，本模块严守零冲突隔离边界）：
- 社会风尚与鼓励支持（第 42 条）、居委会/村委会专人专岗及委托照护监督报告（第 43 条）；
- 公共场馆两级免费/优惠开放（第 44 条）、客运票价优惠（第 45 条）、母婴与幼儿卫生设施（第 46 条）、禁止违法限制照顾优惠（第 47 条）；
- 文化创作鼓励（第 48 条）、新闻媒体客观审慎报道与隐私名誉底线（第 49 条）；
- 危害身心健康出版物绝对禁令（第 50 条）、可能影响身心健康内容显著提示义务（第 51 条）、涉未成年人淫秽色情物品含“持有”绝对禁令（第 52 条）、三类广告禁令（第 53 条）；
- 严重侵害未成年人违法犯罪三款禁令（第 54 条）、未成年人专用产品标准与未标注意事项禁售（第 55 条）；
- 公共场所安全标准、大型场所走失警报系统启动报告及突发事件优先救护（第 56 条）、住宿经营者“五必须”询问与报告义务（第 57 条）；
- 校园周边设址禁令、不适宜场所禁入与游艺娱乐场所电子游戏设备法定节假日例外（第 58 条）、烟酒彩票销售及公共场所禁烟禁酒（第 59 条）、管制刀具及致伤器具禁售（第 60 条）；
- 通信日记电邮隐私保护与三项穷尽开拆查阅例外（第 63 条）。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.SocialProtection

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 第 42–43 条：社会风尚与基层群众性自治组织职责 -/

/-- 第 42 条：全社会风尚与国家鼓励支持引导社会活动和服务。 -/
@[legal_model] def socialEthosAndEncouragement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 42) "1"
       "全社会应当树立关心、爱护未成年人的良好风尚。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 42) "2"
         "国家鼓励、支持和引导人民团体、企业事业单位、社会组织以及其他组织和个人，开展有利于未成年人健康成长的社会活动和服务。",
        .relatedProvision, "第 2 款明确国家鼓励、支持和引导开展有益社会活动和服务。"⟩]
     methods := [.literal]
     conclusion := "社会风尚倡议与国家对有益社会活动及服务的鼓励支持构成社会保护总纲。"
     scopeNote := "属于引导促进型条款，不直接设定行政罚款。"
     externalFacts := ["社会活动或服务是否有利于未成年人健康成长及国家鼓励支持事实。"] },
   fun benefitsGrowth stateSupported => benefitsGrowth.and stateSupported⟩

theorem art42_social_encouragement_iff (b s : FactStatus) :
    (socialEthosAndEncouragement.expected b s = .established ↔
      b = .established ∧ s = .established) ∧
    (socialEthosAndEncouragement.expected b s = .negated ↔
      b = .negated ∨ s = .negated) := by
  cases b <;> cases s <;> decide

/-- 第 43 条居民委员会、村民委员会两款职责输入。 -/
@[legal_model] structure GrassrootsCommitteeInput where
  isResidentsOrVillagersCommittee : FactStatus
  dedicatedStaffAndArchivesCare : FactStatus
  delegatedCareObserved : FactStatus
  caregiverLacksAbilityOrNeglects : FactStatus
  reportedToGovernment : FactStatus
  notifiedGuardian : FactStatus
  urgedCaregiver : FactStatus

/-- 第 43 条：前项核验专人专岗与建档帮扶；后项核验监督委托照护发现异常时的三项联动义务（向政府报告、告知监护人、帮助督促被委托人）。 -/
@[legal_model] def grassrootsCommitteeDuty :
    LegalModel (GrassrootsCommitteeInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 43) "2"
       "居民委员会、村民委员会应当协助政府有关部门监督未成年人委托照护情况，发现被委托人缺乏照护能力、怠于履行照护职责等情况，应当及时向政府有关部门报告，并告知未成年人的父母或者其他监护人，帮助、督促被委托人履行照护职责。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 43) "1"
         "居民委员会、村民委员会应当设置专人专岗负责未成年人保护工作，协助政府有关部门宣传未成年人保护方面的法律法规，指导、帮助和监督未成年人的父母或者其他监护人依法履行监护职责，建立留守未成年人、困境未成年人的信息档案并给予关爱帮扶。",
        .relatedProvision, "第 1 款要求设专人专岗并建档帮扶留守与困境未成年人。"⟩]
     methods := [.literal]
     conclusion := "居委会、村委会发现被委托人缺乏照护能力或怠于履职时，须同时履行向政府报告、告知监护人与帮助督促被委托人三项义务。"
     scopeNote := "居委会、村委会对监护人一般失职的劝诫报告职责另见第 118 条。"
     externalFacts := ["居/村委会身份、专人专岗建设及委托照护异常发现与处置事实。"] },
   fun x =>
     let baseOk := checked x.isResidentsOrVillagersCommittee x.dedicatedStaffAndArchivesCare
     let alertTrigger := x.isResidentsOrVillagersCommittee.and
       (x.delegatedCareObserved.and x.caregiverLacksAbilityOrNeglects)
     let alertOk := checked alertTrigger
       (x.reportedToGovernment.and (x.notifiedGuardian.and x.urgedCaregiver))
     (baseOk, alertOk)⟩

theorem art43_committee_delegation_supervision_iff (x : GrassrootsCommitteeInput)
    (hc : x.isResidentsOrVillagersCommittee = .established)
    (hd : x.delegatedCareObserved = .established)
    (hl : x.caregiverLacksAbilityOrNeglects = .established) :
    ((grassrootsCommitteeDuty.expected x).2 = .established ↔
      x.reportedToGovernment = .established ∧
      x.notifiedGuardian = .established ∧
      x.urgedCaregiver = .established) ∧
    ((grassrootsCommitteeDuty.expected x).2 = .negated ↔
      x.reportedToGovernment = .negated ∨
      x.notifiedGuardian = .negated ∨
      x.urgedCaregiver = .negated) := by
  simp [grassrootsCommitteeDuty, hc, hd, hl, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 44–47 条：公共场馆分级免费优惠、交通票价优惠与设施保障 -/

/-- 第 44 条第 1 款两级公共场所分类：五类强制免费场馆 vs 按规定免费或优惠开放场馆。 -/
@[legal_model, legal_non_action] inductive PublicVenueTier where
  | patriotismBase | library | youthPalace | childActivityCenter | childHome
  | museumOrDiscountedVenue
  deriving DecidableEq, Repr

@[legal_model] def publicVenueTiers : LegalModel (List PublicVenueTier) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 44) "1"
       "爱国主义教育基地、图书馆、青少年宫、儿童活动中心、儿童之家应当对未成年人免费开放；博物馆、纪念馆、科技馆、展览馆、美术馆、文化馆、社区公益性互联网上网服务场所以及影剧院、体育场馆、动物园、植物园、公园等场所，应当按照有关规定对未成年人免费或者优惠开放。"
     methods := [.literal]
     conclusion := "前五类场馆负有无条件免费开放义务，其余博物馆、纪念馆、科技馆、影剧院、公园等场所须按有关规定实行免费或者优惠开放。"
     scopeNote := "仅免费或优惠收费规则，不涵盖第 2 至 4 款的鼓励性专场与开放日。" },
   [.patriotismBase, .library, .youthPalace, .childActivityCenter, .childHome,
    .museumOrDiscountedVenue]⟩

@[legal_model] def publicVenueTiersMapping : LegalModel.EnumerationMapping publicVenueTiers where
  entries := [("爱国主义教育基地", [.patriotismBase]),
              ("图书馆", [.library]),
              ("青少年宫", [.youthPalace]),
              ("儿童活动中心", [.childActivityCenter]),
              ("儿童之家", [.childHome]),
              ("博物馆、纪念馆、科技馆", [.museumOrDiscountedVenue])]

/-- 第 44 条：核验给定公共场所对未成年人实际收费（分）是否符合法定免费或优惠要求（仅优惠不足以满足前五类强制免费场馆）。 -/
@[legal_model] def publicVenueFreeOrDiscountedAccess :
    LegalModel (PublicVenueTier → Nat → FactStatus → FactStatus) :=
  ⟨{ source := publicVenueTiers.reading.source
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 44) "2"
         "国家鼓励爱国主义教育基地、博物馆、科技馆、美术馆等公共场馆开设未成年人专场，为未成年人提供有针对性的服务。",
        .relatedProvision, "第 2 款鼓励开设未成年人专场。"⟩]
     methods := [.literal]
     conclusion := "前五类强制免费场馆收费必须严格为 0 分；第二档场馆免费或符合有关规定的优惠均合法。"
     scopeNote := "违反本条的行政罚则见第 120 条（拒不改正处 1 万至 10 万元罚款）。"
     externalFacts := ["场所类别、对未成年人实际收取的票价（分）及是否符合有关优惠规定。"] },
   fun tier feeFen compliesWithDiscountRule =>
     match tier with
     | .museumOrDiscountedVenue =>
       if feeFen == 0 then .established else compliesWithDiscountRule
     | _ => FactStatus.ofBool (decide (feeFen = 0))⟩

theorem art44_mandatory_free_vs_discounted_iff (feeFen : Nat) (d : FactStatus) :
    (publicVenueFreeOrDiscountedAccess.expected .library feeFen d = .established ↔ feeFen = 0) ∧
    (publicVenueFreeOrDiscountedAccess.expected .library feeFen d = .negated ↔ feeFen ≠ 0) ∧
    (publicVenueFreeOrDiscountedAccess.expected .museumOrDiscountedVenue 1000 .established = .established) := by
  refine ⟨?_, ?_, by decide⟩
  · by_cases h : feeFen = 0 <;> simp [publicVenueFreeOrDiscountedAccess, h, FactStatus.ofBool]
  · by_cases h : feeFen = 0 <;> simp [publicVenueFreeOrDiscountedAccess, h, FactStatus.ofBool]

/-- 第 45 条：城市公共交通及公路、铁路、水路、航空客运按有关规定实施免费或优惠票价。 -/
@[legal_model] def transportFareConcession :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 45) "1"
       "城市公共交通以及公路、铁路、水路、航空客运等应当按照有关规定对未成年人实施免费或者优惠票价。"
     methods := [.literal]
     conclusion := "属于客运运营主体时，须按有关身高/年龄等配套规定落实未成年人免费或优惠票价。"
     scopeNote := "未给予免费或优惠待遇适用第 120 条罚则。"
     externalFacts := ["是否属于所列客运主体及是否落实适用票价优惠规定。"] },
   fun isPassengerTransport grantsRegulatedConcession =>
     checked isPassengerTransport grantsRegulatedConcession⟩

theorem art45_transport_concession_iff (t g : FactStatus) :
    (transportFareConcession.expected t g = .established ↔
      t = .established ∧ g = .established) ∧
    (transportFareConcession.expected t g = .negated ↔
      t = .established ∧ g = .negated) := by
  cases t <;> cases g <;> decide

/-- 第 46 条：国家鼓励大型公共场所、公共交通工具、旅游景区景点设置母婴室、婴儿护理台与幼儿卫生设施。 -/
@[legal_model] def nursingRoomAndChildFacilities :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 46) "1"
       "国家鼓励大型公共场所、公共交通工具、旅游景区景点等设置母婴室、婴儿护理台以及方便幼儿使用的坐便器、洗手台等卫生设施，为未成年人提供便利。"
     methods := [.literal]
     conclusion := "属于鼓励性公共便利规范，大型公共场所等设置母婴室及幼儿卫生设施符合国家鼓励导向。"
     scopeNote := "本条使用“国家鼓励”，未纳入第 120 条强制罚款范围。"
     externalFacts := ["场所类型及母婴/幼儿卫生设施配置情况。"] },
   fun isEligibleVenue providesChildFacilities =>
     checked isEligibleVenue providesChildFacilities⟩

theorem art46_facility_encouragement_iff (v f : FactStatus) :
    (nursingRoomAndChildFacilities.expected v f = .established ↔
      v = .established ∧ f = .established) ∧
    (nursingRoomAndChildFacilities.expected v f = .negated ↔
      v = .established ∧ f = .negated) := by
  cases v <;> cases f <;> decide

/-- 第 47 条：任何组织或者个人不得违反有关规定限制未成年人应当享有的照顾或者优惠。 -/
@[legal_model] def banRestrictingConcessions :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 47) "1"
       "任何组织或者个人不得违反有关规定，限制未成年人应当享有的照顾或者优惠。"
     methods := [.literal]
     conclusion := "未成年人依法享有照顾或优惠而被违反规定加以限制的，即构成本条违法。"
     scopeNote := "违反本条与第 44、45 条一并适用第 120 条行政处罚。"
     externalFacts := ["未成年人是否依规定享有该项照顾优惠及行为人是否违法限制。"] },
   fun entitledByRegulation unlawfullyRestricted =>
     entitledByRegulation.and unlawfullyRestricted⟩

theorem art47_no_unlawful_restriction_iff (e r : FactStatus) :
    (banRestrictingConcessions.expected e r = .established ↔
      e = .established ∧ r = .established) ∧
    (banRestrictingConcessions.expected e r = .negated ↔
      e = .negated ∨ r = .negated) := by
  cases e <;> cases r <;> decide

/-! ## 第 48–53 条：健康文化鼓励、新闻报道底线、有害出版物、色情持有与广告禁令 -/

/-- 第 48 条：国家鼓励创作、出版、制作和传播有利于未成年人健康成长的文化作品与网络信息。 -/
@[legal_model] def healthyCulturalCreation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 48) "1"
       "国家鼓励创作、出版、制作和传播有利于未成年人健康成长的图书、报刊、电影、广播电视节目、舞台艺术作品、音像制品、电子出版物和网络信息等。"
     methods := [.literal]
     conclusion := "涵盖八类传统与网络文化载体，属国家正向鼓励规范。"
     scopeNote := "仅表达正向鼓励范围，与第 50、51 条负面管制边界相对。"
     externalFacts := ["作品载体归属及是否有利于未成年人健康成长。"] },
   fun coveredMedium benefitsMinors => coveredMedium.and benefitsMinors⟩

theorem art48_cultural_encouragement_iff (m b : FactStatus) :
    (healthyCulturalCreation.expected m b = .established ↔
      m = .established ∧ b = .established) ∧
    (healthyCulturalCreation.expected m b = .negated ↔
      m = .negated ∨ b = .negated) := by
  cases m <;> cases b <;> decide

/-- 第 49 条：新闻媒体报道涉及未成年人事件须客观审慎适度，不得侵犯名誉、隐私和其他合法权益。 -/
@[legal_model] def newsMediaReportingLimits :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 49) "1"
       "新闻媒体应当加强未成年人保护方面的宣传，对侵犯未成年人合法权益的行为进行舆论监督。新闻媒体采访报道涉及未成年人事件应当客观、审慎和适度，不得侵犯未成年人的名誉、隐私和其他合法权益。"
     methods := [.literal]
     conclusion := "前项核验客观审慎适度报道义务，后项核验侵犯名誉、隐私或其他合法权益的绝对禁令。"
     scopeNote := "涉案未成年人身份信息的司法披露禁令另见第 103 条。"
     externalFacts := ["是否属新闻媒体涉未成年人采访报道、是否客观审慎适度及是否侵犯名誉隐私权益。"] },
   fun isMinorReport objectivePrudentModerate infringesReputationPrivacyRights =>
     (checked isMinorReport objectivePrudentModerate,
      checked isMinorReport infringesReputationPrivacyRights)⟩

theorem art49_media_privacy_limits_iff (r o i : FactStatus) (hr : r = .established) :
    newsMediaReportingLimits.expected r o i = (.established, .negated) ↔
      o = .established ∧ i = .negated := by
  simp [newsMediaReportingLimits, hr, checked]

/-- 第 50 条：禁止制作、复制、出版、发布、传播含有危害未成年人身心健康内容的各类出版物与网络信息。 -/
@[legal_model] def banHarmfulPublications :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 50) "1"
       "禁止制作、复制、出版、发布、传播含有宣扬淫秽、色情、暴力、邪教、迷信、赌博、引诱自杀、恐怖主义、分裂主义、极端主义等危害未成年人身心健康内容的图书、报刊、电影、广播电视节目、舞台艺术作品、音像制品、电子出版物和网络信息等。"
     methods := [.literal]
     conclusion := "凡涉及十类及同类危害未成年人身心健康内容的制作、复制、出版、发布、传播行为，一律禁止，不因作出警示提示而合法化。"
     scopeNote := "行政处罚见第 121 条（高额违法所得 100 万元阶梯断崖另见缺陷分析模块）。"
     externalFacts := ["是否实施制作复制出版发布传播行为及载体是否含危害未成年人身心健康内容。"] },
   fun actsOnCoveredMedium containsHarmfulContent =>
     actsOnCoveredMedium.and containsHarmfulContent⟩

theorem art50_harmful_media_ban_iff (a h : FactStatus) :
    (banHarmfulPublications.expected a h = .established ↔
      a = .established ∧ h = .established) ∧
    (banHarmfulPublications.expected a h = .negated ↔
      a = .negated ∨ h = .negated) := by
  cases a <;> cases h <;> decide

/-- 第 51 条：包含“可能影响”未成年人身心健康内容的出版物或网络信息须以显著方式作出提示。 -/
@[legal_model] def prominentNoticeForAffectingMedia :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 51) "1"
       "任何组织或者个人出版、发布、传播的图书、报刊、电影、广播电视节目、舞台艺术作品、音像制品、电子出版物或者网络信息，包含可能影响未成年人身心健康内容的，应当以显著方式作出提示。"
     methods := [.literal]
     conclusion := "区别于第 50 条绝对禁止的“危害”内容，本条针对“可能影响”内容设立显著提示义务，未作显著提示即构成违反。"
     scopeNote := "违反本条与第 50 条共用第 121 条同一套行政处罚幅度；网络服务提供者发现未提示的处置另见第 80 条第 1 款。"
     externalFacts := ["是否出版发布传播、是否含可能影响未成年人身心健康内容及是否已显著提示。"] },
   fun publishesOrDisseminates mayAffectHealth prominentNoticeGiven =>
     (publishesOrDisseminates.and mayAffectHealth).and prominentNoticeGiven.not⟩

theorem art51_prominent_notice_duty_iff (p a n : FactStatus) :
    (prominentNoticeForAffectingMedia.expected p a n = .established ↔
      p = .established ∧ a = .established ∧ n = .negated) ∧
    (prominentNoticeForAffectingMedia.expected p a n = .negated ↔
      p = .negated ∨ a = .negated ∨ n = .established) := by
  cases p <;> cases a <;> cases n <;> decide

/-- 第 52 条：绝对禁止制作、复制、发布、传播或者“持有”涉未成年人淫秽色情物品和网络信息。 -/
@[legal_model] def banChildPornography :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 52) "1"
       "禁止制作、复制、发布、传播或者持有有关未成年人的淫秽色情物品和网络信息。"
     methods := [.literal]
     conclusion := "与第 50 条不同，涉未成年人淫秽色情物品及网络信息连单纯“持有”亦绝对禁止。"
     scopeNote := "本条未列入第 121 条行政处罚条款，而衔接第 129 条治安管理处罚与刑事责任。"
     externalFacts := ["是否涉未成年人淫秽色情物品或网络信息、是否实施制作复制发布传播或单纯持有行为。"] },
   fun involvesChildPornography producesOrDisseminates possesses =>
     involvesChildPornography.and (producesOrDisseminates.or possesses)⟩

theorem art52_possession_ban_iff (c d p : FactStatus) (hc : c = .established) :
    (banChildPornography.expected c d p = .established ↔
      d = .established ∨ p = .established) ∧
    (banChildPornography.expected c d p = .negated ↔
      d = .negated ∧ p = .negated) := by
  simp [banChildPornography, hc, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 53 条：三项独立广告禁令（危害身心健康广告、校园/幼儿园内商业广告、利用校服教材等发布或变相发布商业广告）。 -/
@[legal_model] def advertisingRestrictions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 53) "1"
       "任何组织或者个人不得刊登、播放、张贴或者散发含有危害未成年人身心健康内容的广告；不得在学校、幼儿园播放、张贴或者散发商业广告；不得利用校服、教材等发布或者变相发布商业广告。"
     methods := [.literal]
     conclusion := "三类广告禁令各自独立，校园及校服教材商业广告禁令不以内容本身具有危害性为前提。"
     scopeNote := "本条未列入本章专门罚款条款，实务须另核《广告法》对应罚则。"
     externalFacts := ["广告危害性、是否在学校或幼儿园投放以及是否利用校服教材变相发布商业广告。"] },
   fun harmfulAd commercialAdInSchool adViaUniformOrTextbook =>
     harmfulAd.or (commercialAdInSchool.or adViaUniformOrTextbook)⟩

theorem art53_three_ad_bans_iff (a b c : FactStatus) :
    (advertisingRestrictions.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established) ∧
    (advertisingRestrictions.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated) := by
  simp [advertisingRestrictions, factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 54–57 条：严重侵害禁令、产品质量警示、大型场所走失警报与住宿“五必须” -/

/-- 第 54 条：三款严重侵害未成年人绝对禁令（拐卖绑架虐待非法收养性侵害性骚扰、胁迫引诱教唆涉黑或违法犯罪、胁迫诱骗利用乞讨）。 -/
@[legal_model] def banSeriousCrimesAgainstMinors :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 54) "1"
       "禁止拐卖、绑架、虐待、非法收养未成年人，禁止对未成年人实施性侵害、性骚扰。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 54) "2"
         "禁止胁迫、引诱、教唆未成年人参加黑社会性质组织或者从事违法犯罪活动。",
        .relatedProvision, "第 2 款严禁胁迫引诱教唆涉黑或违法犯罪。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 54) "3"
         "禁止胁迫、诱骗、利用未成年人乞讨。",
        .relatedProvision, "第 3 款严禁胁迫诱骗利用未成年人乞讨。"⟩]
     methods := [.literal]
     conclusion := "三款所列严重侵害行为任一成立即构成绝对违法，均无豁免情形。"
     scopeNote := "民事、治安与刑事追责衔接第 129 条及刑法对应罪名。"
     externalFacts := ["三款侵害未成年人行为的客观存在事实。"] },
   fun traffickingAbuseSexual gangOrCrimeInstigation forcedBegging =>
     traffickingAbuseSexual.or (gangOrCrimeInstigation.or forcedBegging)⟩

theorem art54_three_crime_bans_iff (a b c : FactStatus) :
    (banSeriousCrimesAgainstMinors.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established) ∧
    (banSeriousCrimesAgainstMinors.expected a b c = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated) := by
  simp [banSeriousCrimesAgainstMinors, factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 55 条：用于未成年人的食品、药品、玩具、用具及游乐设施标准合规与未标注意事项禁售。 -/
@[legal_model] def minorProductSafetyAndLabeling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 55) "1"
       "生产、销售用于未成年人的食品、药品、玩具、用具和游戏游艺设备、游乐设施等，应当符合国家或者行业标准，不得危害未成年人的人身安全和身心健康。上述产品的生产者应当在显著位置标明注意事项，未标明注意事项的不得销售。"
     methods := [.literal]
     conclusion := "前项核验产品符合国家/行业标准且不危害安全健康，后项核验未在显著位置标明注意事项时的绝对禁售义务。"
     scopeNote := "即使产品符合质量标准，未在显著位置标明注意事项仍不得销售。"
     externalFacts := ["是否属用于未成年人的规定产品、标准合规性、是否危害安全健康及显著位置注意事项标注情况。"] },
   fun isMinorProduct meetsStandardAndSafe noticesMarkedProminently =>
     (checked isMinorProduct meetsStandardAndSafe,
      checked isMinorProduct noticesMarkedProminently.not)⟩

theorem art55_unlabeled_sale_ban_iff (p s m : FactStatus) (hp : p = .established) :
    ((minorProductSafetyAndLabeling.expected p s m).2 = .established ↔ m = .negated) ∧
    ((minorProductSafetyAndLabeling.expected p s m).2 = .negated ↔ m = .established) := by
  simp [minorProductSafetyAndLabeling, hp, checked,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

/-- 第 56 条公共场所安全、走失警报与优先救护输入。 -/
@[legal_model] structure PublicVenueSafetyInput where
  isMinorConcentratedVenue : FactStatus
  standardsMaintenanceSignsAndAttendant : FactStatus
  isLargePublicVenue : FactStatus
  hasLostChildAlarmSystem : FactStatus
  receivedLostChildHelpRequest : FactStatus
  activatedAlarmSearchedAndReportedPolice : FactStatus
  emergencyOccurred : FactStatus
  prioritizedMinorRescue : FactStatus

/-- 第 56 条：依次输出（1）一般公共场所安全履职、（2）大型场所走失警报配置与接求助后立即启动搜寻报警履职、（3）突发事件优先救护履职。 -/
@[legal_model] def publicVenueSafetyAndLostChildAlert :
    LegalModel (PublicVenueSafetyInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 56) "2"
       "大型的商场、超市、医院、图书馆、博物馆、科技馆、游乐场、车站、码头、机场、旅游景区景点等场所运营单位应当设置搜寻走失未成年人的安全警报系统。场所运营单位接到求助后，应当立即启动安全警报系统，组织人员进行搜寻并向公安机关报告。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 56) "1"
         "未成年人集中活动的公共场所应当符合国家或者行业安全标准，并采取相应安全保护措施。对可能存在安全风险的设施，应当定期进行维护，在显著位置设置安全警示标志并标明适龄范围和注意事项；必要时应当安排专门人员看管。",
        .relatedProvision, "第 1 款规定集中活动公共场所安全标准、维护、警示与看管义务。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 56) "3"
         "公共场所发生突发事件时，应当优先救护未成年人。",
        .relatedProvision, "第 3 款确立公共场所突发事件优先救护未成年人原则。"⟩]
     methods := [.literal]
     conclusion := "大型场所既负平时配置警报系统义务，又负接求助后立即启动、搜寻并报警的联动义务；第 122 条罚则仅直接挂接本条第 2 款。"
     scopeNote := "第 1 款与第 3 款未列入第 122 条罚款触发范围。"
     externalFacts := ["场所属性、安全设施维护、警报配置、求助接收响应及突发事件救护顺序。"] },
   fun x =>
     let p1 := checked x.isMinorConcentratedVenue x.standardsMaintenanceSignsAndAttendant
     let p2 := checked x.isLargePublicVenue
       (x.hasLostChildAlarmSystem.and
         (x.receivedLostChildHelpRequest.not.or x.activatedAlarmSearchedAndReportedPolice))
     let p3 := checked x.emergencyOccurred x.prioritizedMinorRescue
     (p1, p2, p3)⟩

theorem art56_lost_child_alert_and_priority_iff (x : PublicVenueSafetyInput)
    (hl : x.isLargePublicVenue = .established)
    (hr : x.receivedLostChildHelpRequest = .established) :
    ((publicVenueSafetyAndLostChildAlert.expected x).2.1 = .established ↔
      x.hasLostChildAlarmSystem = .established ∧
      x.activatedAlarmSearchedAndReportedPolice = .established) ∧
    ((publicVenueSafetyAndLostChildAlert.expected x).2.1 = .negated ↔
      x.hasLostChildAlarmSystem = .negated ∨
      x.activatedAlarmSearchedAndReportedPolice = .negated) := by
  simp [publicVenueSafetyAndLostChildAlert, hl, hr, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not, factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 57 条住宿经营者接待未成年人入住输入。 -/
@[legal_model] structure LodgingCheckInInput where
  isLodgingOperator : FactStatus
  minorAloneOrWithAdult : FactStatus
  inquiredGuardianContactAndRelation : FactStatus
  suspectedCrimeOrIllegality : FactStatus
  immediatelyReportedPolice : FactStatus
  timelyContactedGuardian : FactStatus

/-- 第 57 条：住宿经营者常态询问核验义务，及发现违法犯罪嫌疑时立即报警并及时联系监护人的双重义务。 -/
@[legal_model] def lodgingMinorCheckInDuty :
    LegalModel (LodgingCheckInInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 57) "1"
       "旅馆、宾馆、酒店等住宿经营者接待未成年人入住，或者接待未成年人和成年人共同入住时，应当询问父母或者其他监护人的联系方式、入住人员的身份关系等有关情况；发现有违法犯罪嫌疑的，应当立即向公安机关报告，并及时联系未成年人的父母或者其他监护人。"
     methods := [.literal]
     conclusion := "不论未成年人单独入住还是与成年人共同入住，均须先询问联系方式与身份关系；一旦发现违法犯罪嫌疑，立即报公安与及时联系监护人缺一不可。"
     scopeNote := "违反本条适用第 122 条罚则（拒不改正或造成严重后果可停业整顿、吊销证照并处 1 万至 10 万元罚款）。"
     externalFacts := ["住宿经营者身份、入住情形、询问落实、违法犯罪嫌疑发现及报警联系事实。"] },
   fun x =>
     let scope := x.isLodgingOperator.and x.minorAloneOrWithAdult
     let inquiryOk := checked scope x.inquiredGuardianContactAndRelation
     let suspectReportOk := checked (scope.and x.suspectedCrimeOrIllegality)
       (x.immediatelyReportedPolice.and x.timelyContactedGuardian)
     (inquiryOk, suspectReportOk)⟩

theorem art57_lodging_inquiry_and_report_iff (x : LodgingCheckInInput)
    (ho : x.isLodgingOperator = .established)
    (hm : x.minorAloneOrWithAdult = .established)
    (hs : x.suspectedCrimeOrIllegality = .established) :
    ((lodgingMinorCheckInDuty.expected x).2 = .established ↔
      x.immediatelyReportedPolice = .established ∧ x.timelyContactedGuardian = .established) ∧
    ((lodgingMinorCheckInDuty.expected x).2 = .negated ↔
      x.immediatelyReportedPolice = .negated ∨ x.timelyContactedGuardian = .negated) := by
  simp [lodgingMinorCheckInDuty, ho, hm, hs, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 58–60、63 条：不适宜场所与节假日例外、烟酒彩票、管制刀具与通信隐私例外 -/

/-- 第 58 条区分的四类场所或设备场景。 -/
@[legal_model, legal_non_action] inductive Art58VenueKind where
  | commercialSongDance
  | bar
  | internetCafe
  | arcadeElectronicGames
  deriving DecidableEq, Repr

@[legal_model] def art58VenueKinds : LegalModel (List Art58VenueKind) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 58) "1"
       "学校、幼儿园周边不得设置营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所。营业性歌舞娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动场所的经营者，不得允许未成年人进入；游艺娱乐场所设置的电子游戏设备，除国家法定节假日外，不得向未成年人提供。经营者应当在显著位置设置未成年人禁入、限入标志；对难以判明是否是未成年人的，应当要求其出示身份证件。"
     methods := [.literal]
     conclusion := "营业性歌舞娱乐场所、酒吧、网吧全时段禁止未成年人进入；游艺娱乐场所电子游戏设备在国家法定节假日除外。"
     scopeNote := "首句周边禁设使用更宽泛的“营业性娱乐场所”，次句禁入收窄为“营业性歌舞娱乐场所”并对“游艺娱乐场所”单设国家法定节假日例外，与第 17 条第 7 项的体系张力见缺陷分析模块。" },
   [.commercialSongDance, .bar, .internetCafe, .arcadeElectronicGames]⟩

@[legal_model] def art58VenueKindsMapping : LegalModel.EnumerationMapping art58VenueKinds where
  entries := [("营业性歌舞娱乐场所", [.commercialSongDance]),
              ("酒吧", [.bar]),
              ("互联网上网服务营业场所", [.internetCafe]),
              ("游艺娱乐场所设置的电子游戏设备", [.arcadeElectronicGames])]

/-- 第 58 条：判断向未成年人开放进入或提供电子游戏设备是否构成禁令违反（国家法定节假日仅豁免游艺娱乐场所电子游戏设备）。 -/
@[legal_model] def unsuitableVenueAccessProhibited :
    LegalModel (Art58VenueKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art58VenueKinds.reading.source
     methods := [.literal]
     conclusion := "歌舞娱乐场所、酒吧、网吧不论是否法定节假日均禁止未成年人进入；游艺娱乐场所电子游戏设备仅在非国家法定节假日禁止向未成年人提供。"
     scopeNote := "经营者另负显著标志与难以判明年龄时查验身份证件的义务；罚则见第 123 条。"
     externalFacts := ["场所/设备类别、对象是否未成年人、当日是否属于国家法定节假日。"] },
   fun kind isMinor isNationalStatutoryHoliday =>
     checked isMinor <| match kind with
       | .commercialSongDance | .bar | .internetCafe => .established
       | .arcadeElectronicGames => isNationalStatutoryHoliday.not⟩

theorem art58_arcade_holiday_exception_iff (h : FactStatus) :
    unsuitableVenueAccessProhibited.expected .arcadeElectronicGames .established h = h.not ∧
    unsuitableVenueAccessProhibited.expected .bar .established h = .established ∧
    unsuitableVenueAccessProhibited.expected .commercialSongDance .established h = .established := by
  cases h <;> decide

/-- 第 59 条烟酒彩票及公共场所禁烟禁酒输入。 -/
@[legal_model] structure TobaccoAlcoholLotteryInput where
  sitedNearSchoolOrKindergarten : FactStatus
  soldTobaccoAlcoholLotteryOrPaidPrizeToMinor : FactStatus
  missingSignOrSkippedIdCheck : FactStatus
  smokedOrDrankInMinorPublicPlace : FactStatus

/-- 第 59 条：前项核验第 1 款网点设址、向未成年人售卖兑奖、标志与查验义务违反（适用第 123 条）；后项核验第 2 款未成年人集中场所吸烟饮酒违反（适用第 124 条）。 -/
@[legal_model] def tobaccoAlcoholLotteryAndSmokingBan :
    LegalModel (TobaccoAlcoholLotteryInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 59) "1"
       "学校、幼儿园周边不得设置烟、酒、彩票销售网点。禁止向未成年人销售烟、酒、彩票或者兑付彩票奖金。烟、酒和彩票经营者应当在显著位置设置不向未成年人销售烟、酒或者彩票的标志；对难以判明是否是未成年人的，应当要求其出示身份证件。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 59) "2"
         "任何人不得在学校、幼儿园和其他未成年人集中活动的公共场所吸烟、饮酒。",
        .relatedProvision, "第 2 款确立未成年人集中公共场所全面禁烟禁酒规则。"⟩]
     methods := [.literal]
     conclusion := "第 1 款面向销售网点与经营者（含电子烟，见第 17 条第 4 项），第 2 款约束任何人；两款分别对应第 123 条与第 124 条不同罚则。"
     scopeNote := "仅判定两款各自违规触发，具体罚款幅度分别见第 123、124 条。"
     externalFacts := ["校园周边设址、向未成年人销售兑奖、标志查验及集中场所吸烟饮酒事实。"] },
   fun x =>
     (x.sitedNearSchoolOrKindergarten.or
        (x.soldTobaccoAlcoholLotteryOrPaidPrizeToMinor.or x.missingSignOrSkippedIdCheck),
      x.smokedOrDrankInMinorPublicPlace)⟩

theorem art59_tobacco_alcohol_lottery_iff (x : TobaccoAlcoholLotteryInput) :
    ((tobaccoAlcoholLotteryAndSmokingBan.expected x).1 = .established ↔
      x.sitedNearSchoolOrKindergarten = .established ∨
      x.soldTobaccoAlcoholLotteryOrPaidPrizeToMinor = .established ∨
      x.missingSignOrSkippedIdCheck = .established) ∧
    ((tobaccoAlcoholLotteryAndSmokingBan.expected x).1 = .negated ↔
      x.sitedNearSchoolOrKindergarten = .negated ∧
      x.soldTobaccoAlcoholLotteryOrPaidPrizeToMinor = .negated ∧
      x.missingSignOrSkippedIdCheck = .negated) := by
  simp [tobaccoAlcoholLotteryAndSmokingBan,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 60 条：禁止向未成年人提供、销售管制刀具或其他可能致人严重伤害的器具，难以判明年龄须查验身份证件。 -/
@[legal_model] def controlledKnivesAndDangerousItems :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 60) "1"
       "禁止向未成年人提供、销售管制刀具或者其他可能致人严重伤害的器具等物品。经营者难以判明购买者是否是未成年人的，应当要求其出示身份证件。"
     methods := [.literal]
     conclusion := "向未成年人提供或销售管制刀具/致伤器具，或者年龄存疑而未查验身份证件，均构成本条违法。"
     scopeNote := "罚则适用第 123 条。"
     externalFacts := ["是否向未成年人提供销售危险器具、年龄难以判明及是否要求出示身份证件。"] },
   fun suppliedDangerousItemToMinor ageUnclear askedForId =>
     suppliedDangerousItemToMinor.or (ageUnclear.and askedForId.not)⟩

theorem art60_dangerous_item_ban_iff (s u i : FactStatus) :
    (controlledKnivesAndDangerousItems.expected s u i = .established ↔
      s = .established ∨ (u = .established ∧ i = .negated)) ∧
    (controlledKnivesAndDangerousItems.expected s u i = .negated ↔
      s = .negated ∧ (u = .negated ∨ i = .established)) := by
  cases s <;> cases u <;> cases i <;> decide

/-- 第 63 条未成年人通信、日记与网络通讯隐私核验输入。 -/
@[legal_model] structure CorrespondencePrivacyInput where
  minorAge : Option Nat
  hidDestroyedOrIllegallyDeleted : FactStatus
  openedOrRead : FactStatus
  actorIsGuardian : FactStatus
  lawfulSecurityOrCriminalInspection : FactStatus
  emergencyForMinorOwnSafety : FactStatus

/-- 第 63 条：前项为第 1 款绝对禁止隐匿毁弃非法删除（无例外）；后项为第 2 款开拆查阅违禁（仅三项穷尽例外，监护人代拆仅限于未满 8 周岁无民事行为能力未成年人）。 -/
@[legal_model] def correspondencePrivacyAndExceptions :
    LegalModel (CorrespondencePrivacyInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 63) "2"
       "除下列情形外，任何组织或者个人不得开拆、查阅未成年人的信件、日记、电子邮件或者其他网络通讯内容："
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 63) "1"
         "任何组织或者个人不得隐匿、毁弃、非法删除未成年人的信件、日记、电子邮件或者其他网络通讯内容。",
        .relatedProvision, "第 1 款绝对禁止隐匿、毁弃、非法删除，不设例外。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 63) "2.1"
         "（一）无民事行为能力未成年人的父母或者其他监护人代未成年人开拆、查阅；",
        .relatedProvision, "第一项例外仅限无民事行为能力未成年人（结合民法典第 20 条为不满 8 周岁）。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 63) "2.2"
         "（二）因国家安全或者追查刑事犯罪依法进行检查；",
        .relatedProvision, "第二项国家安全或追查刑事犯罪依法检查例外。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 63) "2.3"
         "（三）紧急情况下为了保护未成年人本人的人身安全。",
        .relatedProvision, "第三项紧急情况下保护未成年人本人人身安全例外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第 1 款隐匿毁弃非法删除绝对禁止；第 2 款开拆查阅仅三项例外，其中监护人例外严格限定于无民事行为能力未成年人（不满 8 周岁），年满 8 周岁限制民事行为能力未成年人的日记邮件，监护人在非紧急情况下亦无权擅自开拆查阅。"
     scopeNote := "结合《民法典》第 20 条以不满 8 周岁刻画无民事行为能力未成年人；8 周岁以上因精神状况被宣告无民事行为能力的极特殊情形须另行外部核定。"
     externalFacts := ["未成年人周岁、行为人身份、是否存在依法检查或保护本人人身安全的紧急情况。"] },
   fun x =>
     match x.minorAge with
     | none => (.undetermined, .undetermined)
     | some n =>
       if !(n < 18) then (.undetermined, .undetermined)
       else
         let exc1 := x.actorIsGuardian.and (FactStatus.ofBool (decide (n < 8)))
         let anyExc := exc1.or
           (x.lawfulSecurityOrCriminalInspection.or x.emergencyForMinorOwnSafety)
         (x.hidDestroyedOrIllegallyDeleted, x.openedOrRead.and anyExc.not)⟩

theorem art63_correspondence_privacy_iff (n : Nat) (hn : n < 18)
    (h o g sec em : FactStatus) :
    correspondencePrivacyAndExceptions.expected ⟨some n, h, o, g, sec, em⟩ =
      (h, o.and ((g.and (FactStatus.ofBool (decide (n < 8)))).or (sec.or em)).not) := by
  have hnot : ¬ (18 ≤ n) := by omega
  simp [correspondencePrivacyAndExceptions, hnot]

/-- 第 63 条关键边界定理：8 周岁至 17 周岁未成年人在非国安刑侦、非紧急护身情形下，即便是父母或监护人亦不得开拆查阅其日记或网络通讯。 -/
theorem art63_parent_barred_for_limited_capacity_minor (n : Nat) (h8 : 8 ≤ n) (h18 : n < 18) :
    correspondencePrivacyAndExceptions.expected
      ⟨some n, .negated, .established, .established, .negated, .negated⟩ =
      (.negated, .established) := by
  have hnot8 : ¬ n < 8 := by omega
  simp [correspondencePrivacyAndExceptions, h18, hnot8, FactStatus.ofBool,
    FactStatus.and, FactStatus.or, FactStatus.not]

end CnLaw.Semantics.Social.MinorsProtectionLaw.SocialProtection
