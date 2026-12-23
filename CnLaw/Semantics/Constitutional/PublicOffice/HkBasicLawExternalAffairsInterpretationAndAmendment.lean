import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon

/-!
# 《中华人民共和国香港特别行政区基本法》对外事务、解释修改与附则（第150至160条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日通过，1997 年 7 月 1 日施行（版本键 `1997-07-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第七章对外事务（第 150 至 157 条）、第八章本法的解释和修改（第 158 至 159 条）及
  第九章附则（第 160 条），共 11 条。
- **阅读导航**：
  1. 第 150 至 157 条（对外事务）：特区代表参加中央直接涉港外交谈判、“中国香港”八大领域单独缔约履约、
     国家为单位/非国家为单位国际组织会议参与规则、中国缔结与未参加国际协议适用规则、
     特区护照与旅行证件签发及出入境管制、互免签证协议协助授权、境外官办/半官方经贸机构备案、
     外国在港设立机构中央批准及三类外交关系分级（建交保留 / 未建交保留或改半官方 / 未承认仅限民间机构）；
  2. 第 158 条（基本法解释）：全国人大常委会总解释权、授权特区法院自行解释自治范围条款、
     终审法院在“涉及中央管理事务或中央与特区关系条款 + 影响案件判决 + 不可上诉终局判决前”三要件满足时的
     强制提请释法义务、释法拘束力与既判力不溯及既往保护、释法前必征询基本法委员会意见；
  3. 第 159 条（基本法修改）：全国人大专属修改权、三类提案主体（常委会/国务院/香港特区）、
     香港特区提案三重同意门槛（香港全国人大代表三分之二 + 立法会全体议员三分之二 + 行政长官同意）、
     列入议程前基本法委员会研究提意见及“不得同国家对港既定基本方针政策相抵触”不可修改红线；
  4. 第 160 条（附则）：成立时原有法律采用与常委会宣布抵触例外、事后发现抵触修改或停效、
     原有文件证件契约权利义务不抵触基本法继续有效。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.ExternalAffairsInterpretationAndAmendment

open CnLaw CnLaw.Organization CnLaw.VotingThreshold CnLaw.LegalModel
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitutional.HongKongBasicLaw

@[legal_auxiliary "第159条第2款：全体成员三分之二多数表决规则（适用于香港全国人大代表与立法会全体议员）"]
def twoThirdsAllRule : VoteRule :=
  { quorum := none, approval := atLeastTwoThirds, approvalBase := .totalEligible, minTotal := 1 }

/-! ## 第七章 对外事务（第 150 至 157 条） -/

/-- 第 150 条：特区政府代表作为中国政府代表团成员参加中央直接涉港外交谈判要件。 -/
@[legal_model] structure Art150Facts where
  conductedByCpg : FactStatus
  directlyAffectsHksar : FactStatus
  hksarRepsInPrcDelegation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art150DiplomaticNegotiationParticipation : LegalModel (Art150Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 150) "1"
      "香港特别行政区政府的代表，可作为中华人民共和国政府代表团的成员，参加由中央人民政府进行的同香港特别行政区直接有关的外交谈判。")
    "由中央人民政府进行且同香港特区直接有关的外交谈判，香港特区政府代表可作为中国政府代表团成员参加。"
    "特区政府不得以独立主权国代表团名义另行进行外交谈判。"
    (fun f => FactStatus.all [f.conductedByCpg, f.directlyAffectsHksar, f.hksarRepsInPrcDelegation])
    (externalFacts := ["谈判是否由中央人民政府进行", "是否同香港特区直接有关", "特区代表是否以中国政府代表团成员身份参加"])

theorem art150_diplomatic_participation_conjunction (f : Art150Facts) :
    art150DiplomaticNegotiationParticipation.expected f = .established ↔
      f.conductedByCpg = .established ∧
      f.directlyAffectsHksar = .established ∧
      f.hksarRepsInPrcDelegation = .established := by
  simp [art150DiplomaticNegotiationParticipation, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 151 条明列的香港特别行政区可以“中国香港”名义单独对外交往缔约的八大领域。 -/
@[legal_model, legal_non_action] inductive Art151ExternalField where
  | economy
  | trade
  | finance
  | shipping
  | communications
  | tourism
  | culture
  | sports
  deriving DecidableEq, Repr

@[legal_model] def art151ExternalFields : LegalModel (List Art151ExternalField) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 151) "1"
      "香港特别行政区可在经济、贸易、金融、航运、通讯、旅游、文化、体育等领域以“中国香港”的名义，单独地同世界各国、各地区及有关国际组织保持和发展关系，签订和履行有关协议。")
    "第151条明列经济、贸易、金融、航运、通讯、旅游、文化、体育八大领域，香港特区可以“中国香港”名义单独对外保持发展关系并签订履行协议。"
    "原文含“等领域”开放列举，但外交国防等非自治领域排除在单方缔约范围之外。"
    [.economy, .trade, .finance, .shipping, .communications, .tourism, .culture, .sports]

@[legal_model] def art151ExternalFieldTerms : LegalModel.EnumerationMapping art151ExternalFields :=
  art151ExternalFields.mapAtoms [
    ("经济", .economy),
    ("贸易", .trade),
    ("金融", .finance),
    ("航运", .shipping),
    ("通讯", .communications),
    ("旅游", .tourism),
    ("文化", .culture),
    ("体育", .sports)
  ]

/-- 第 151 条：八大领域以“中国香港”名义单独对外缔约履约要件。 -/
@[legal_model] structure Art151Facts where
  field : Art151ExternalField
  usesHongKongChinaName : FactStatus
  withinAutonomousExternalScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art151AutonomousExternalAgreements : LegalModel (Art151Facts → FactStatus) :=
  art151ExternalFields.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art151ExternalFields.expected.contains f.field)
      FactStatus.all [listed, f.usesHongKongChinaName, f.withinAutonomousExternalScope])
    "香港特区在明列八大领域单独对外签订履行协议须使用“中国香港”名义并限于基本法授权范围。"
    "不得超越对外事务界限从事主权外交缔约。"

theorem art151_requires_hk_china_name (f : Art151Facts) :
    art151AutonomousExternalAgreements.expected f = .established ↔
      f.usesHongKongChinaName = .established ∧ f.withinAutonomousExternalScope = .established := by
  have hmem : f.field ∈ art151ExternalFields.expected := by
    cases h : f.field <;> decide
  simp [art151AutonomousExternalAgreements, LegalModel.withExpected, hmem, FactStatus.ofBool,
    FactStatus.all_eq_established_iff]

/-- 第 152 条：国际组织与国际会议（国家为单位 vs 非国家为单位）参与规则要件。 -/
@[legal_model] structure Art152Facts where
  isStateLevelOrgOrConference : Bool
  affectsHksarAndAppropriateField : FactStatus
  inPrcDelegationOrPermittedByCpgAndOrg : FactStatus
  usesHongKongChinaName : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art152InternationalOrganizations : LegalModel (Art152Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 152) "1"
      "对以国家为单位参加的、同香港特别行政区有关的、适当领域的国际组织和国际会议，香港特别行政区政府可派遣代表作为中华人民共和国代表团的成员或以中央人民政府和上述有关国际组织或国际会议允许的身份参加，并以“中国香港”的名义发表意见。")
    "以国家为单位参加的国际组织/会议，香港特区须限于同特区有关之适当领域并作为中国代表团成员或经中央及该组织允许之身份参加、以“中国香港”名义发表意见；不以国家为单位参加者可直接以“中国香港”名义参加。"
    "第3、4款另规定中央人民政府采取必要措施使香港特区继续保持或参加既已参与的国际组织。"
    (fun f =>
      if f.isStateLevelOrgOrConference then
        FactStatus.all [f.affectsHksarAndAppropriateField, f.inPrcDelegationOrPermittedByCpgAndOrg,
          f.usesHongKongChinaName]
      else
        f.usesHongKongChinaName)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 152) "2"
        "香港特别行政区可以“中国香港”的名义参加不以国家为单位参加的国际组织和国际会议。")
        "第2款规定不以国家为单位参加的国际组织/会议以“中国香港”名义参加。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 152) "3"
        "对中华人民共和国已参加而香港也以某种形式参加了的国际组织，中央人民政府将采取必要措施使香港特别行政区以适当形式继续保持在这些组织中的地位。")
        "第3款规定中央保障香港在双方已参加国际组织中的地位。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 152) "4"
        "对中华人民共和国尚未参加而香港已以某种形式参加的国际组织，中央人民政府将根据需要使香港特别行政区以适当形式继续参加这些组织。")
        "第4款规定中央根据需要保障香港在未由中国参加的既参组织中的继续参加。"
    ])
    (externalFacts := ["组织/会议是否以国家为单位参加", "是否同香港特区有关且属适当领域", "是否属中国代表团成员或获中央与该组织允许", "是否使用“中国香港”名义"])

theorem art152_state_level_org_requires_cpg_channel (f : Art152Facts)
    (hstate : f.isStateLevelOrgOrConference = true)
    (hnoch : f.inPrcDelegationOrPermittedByCpgAndOrg = .negated) :
    art152InternationalOrganizations.expected f = .negated := by
  simp [art152InternationalOrganizations, LegalModel.literal, hstate, hnoch,
    FactStatus.all, fs_negated_and, fs_and_negated]

/-- 第 153 条：中国缔结国际协议适用征询决定与未参加但原适用于香港协议继续适用要件。 -/
@[legal_model] structure Art153Facts where
  isPrcConcludedTreaty : Bool
  cpgConsultedHksarGovAndDecidedApplicable : FactStatus
  alreadyAppliedToHkBeforeHandover : FactStatus
  cpgAuthorizedOrAssistedOtherTreatyArrangement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art153InternationalAgreementsApplication : LegalModel (Art153Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 153) "1"
      "中华人民共和国缔结的国际协议，中央人民政府可根据香港特别行政区的情况和需要，在征询香港特别行政区政府的意见后，决定是否适用于香港特别行政区。")
    "中国缔结的国际协议并非自动当然适用于香港特区，须由中央人民政府在征询特区政府意见后决定是否适用；中国尚未参加但已适用于香港的国际协议仍可继续适用，其他有关协议可由中央授权或协助特区作出安排。"
    "两款区分“中国已缔结”与“中国尚未参加”两类国际协议路径。"
    (fun f =>
      if f.isPrcConcludedTreaty then
        f.cpgConsultedHksarGovAndDecidedApplicable
      else
        f.alreadyAppliedToHkBeforeHandover.or f.cpgAuthorizedOrAssistedOtherTreatyArrangement)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 153) "2"
        "中华人民共和国尚未参加但已适用于香港的国际协议仍可继续适用。中央人民政府根据需要授权或协助香港特别行政区政府作出适当安排，使其他有关国际协议适用于香港特别行政区。")
        "第2款规定中国未参加但已适用于香港之协议继续适用及中央授权协助安排。"
    ])
    (externalFacts := ["是否属中国缔结的国际协议", "中央是否征询特区政府意见后决定适用", "是否已于回归前适用于香港或获中央授权协助安排"])

theorem art153_prc_treaty_not_applicable_without_cpg_decision (f : Art153Facts)
    (hprc : f.isPrcConcludedTreaty = true)
    (hnodec : f.cpgConsultedHksarGovAndDecidedApplicable = .negated) :
    art153InternationalAgreementsApplication.expected f = .negated := by
  simp [art153InternationalAgreementsApplication, LegalModel.literal, hprc, hnodec]

/-- 第 154 条：特区护照（永久性居民中国公民）与其他旅行证件签发资格、文书返回权记载，以及出入境管制权限与实际行使分离要件。 -/
@[legal_model] structure Art154Facts where
  isChineseCitizenWithHkPermanentId : FactStatus
  isOtherLawfulResidentInHk : FactStatus
  cpgAuthorizedIssuance : FactStatus
  statesRightOfReturnToHksar : FactStatus
  isForeignOrRegionalEntryStayOrDeparture : FactStatus
  hksarExercisesImmigrationControl : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art154Outcome where
  eligibleForHksarPassport : FactStatus
  eligibleForOtherHkTravelDoc : FactStatus
  travelDocEndorsementCompliant : FactStatus
  immigrationControlAuthorityExists : FactStatus
  immigrationControlExercisedUnderAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art154PassportsAndImmigrationControl : LegalModel (Art154Facts → Art154Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 154) "1"
      "中央人民政府授权香港特别行政区政府依照法律给持有香港特别行政区永久性居民身份证的中国公民签发中华人民共和国香港特别行政区护照，给在香港特别行政区的其他合法居留者签发中华人民共和国香港特别行政区的其他旅行证件。上述护照和证件，前往各国和各地区有效，并载明持有人有返回香港特别行政区的权利。")
    "第1款区分主体获证资格与证件文书记载：经中央授权，持香港永久性居民身份证的中国公民有资格获发特区护照，其他在港合法居留者有资格获发其他香港特区旅行证件，且所签发证件须载明持有人返回香港特区的权利；第2款区分法定出入境管制权限与个案实际行使，特区政府对世界各国或各地区人员入境、逗留和离境享有出入境管制权，个案未行使管制不消灭法定权限。"
    "证件漏载返回权使文书合规项为否，但不得反向否定申请人本身的获证资格；第2款权限存在与否独立于个案是否行使；内地人员赴港审批仍受第22条第4款特别调整。"
    (fun f =>
      let passElig := f.cpgAuthorizedIssuance.and f.isChineseCitizenWithHkPermanentId
      let otherElig := f.cpgAuthorizedIssuance.and f.isOtherLawfulResidentInHk
      let docEndorse := f.statesRightOfReturnToHksar
      let immigAuth := f.isForeignOrRegionalEntryStayOrDeparture
      let immigExercised := f.isForeignOrRegionalEntryStayOrDeparture.and f.hksarExercisesImmigrationControl
      ⟨passElig, otherElig, docEndorse, immigAuth, immigExercised⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 154) "2"
        "对世界各国或各地区的人入境、逗留和离境，香港特别行政区政府可实行出入境管制。")
        "第2款赋予特区政府出入境管制权。"
    ])
    (externalFacts := ["申请人是否为持香港永久性居民身份证的中国公民", "是否为其他在港合法居留者", "中央是否授权签发", "证件是否载明返回香港特区的权利", "是否涉及各国或各地区人员入境、逗留或离境", "特区政府在该个案中是否实际行使出入境管制"])

theorem art154_passport_restricted_to_permanent_id_chinese_citizens (f : Art154Facts)
    (hnoncit : f.isChineseCitizenWithHkPermanentId = .negated) :
    (art154PassportsAndImmigrationControl.expected f).eligibleForHksarPassport = .negated := by
  simp [art154PassportsAndImmigrationControl, LegalModel.literal, hnoncit, fs_and_negated]

/-- 第 154 条资格与文书分离、权限与行使分离定理：
（1）中央授权且申请人是持永久证中国公民时，即使证件漏载返回权，其获发护照资格仍为 `.established`，仅文书记载合规项为 `.negated`；
（2）涉及各国或各地区人员入出逗留时，即使个案未实际行使出入境管制，特区政府出入境管制权限仍为 `.established`，不因未行使而消灭。 -/
theorem art154_separates_eligibility_endorsement_and_authority_from_exercise (f : Art154Facts)
    (hauth : f.cpgAuthorizedIssuance = .established)
    (hcit : f.isChineseCitizenWithHkPermanentId = .established)
    (hscope : f.isForeignOrRegionalEntryStayOrDeparture = .established) :
    (art154PassportsAndImmigrationControl.expected f).eligibleForHksarPassport = .established ∧
    (art154PassportsAndImmigrationControl.expected f).travelDocEndorsementCompliant = f.statesRightOfReturnToHksar ∧
    (art154PassportsAndImmigrationControl.expected f).immigrationControlAuthorityExists = .established ∧
    (art154PassportsAndImmigrationControl.expected f).immigrationControlExercisedUnderAuthority =
      f.hksarExercisesImmigrationControl := by
  simp [art154PassportsAndImmigrationControl, LegalModel.literal, hauth, hcit, hscope,
    FactStatus.established_and]

/-- 第 155 条：中央人民政府协助或授权香港特区政府缔结互免签证协议要件。 -/
@[legal_model] structure Art155Facts where
  assistedByCpg : FactStatus
  authorizedByCpg : FactStatus
  concludedWithForeignStateOrRegion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art155VisaAbolitionAgreements : LegalModel (Art155Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 155) "1"
      "中央人民政府协助或授权香港特别行政区政府与各国或各地区缔结互免签证协议。")
    "香港特区政府与各国或各地区缔结互免签证协议须获得中央人民政府协助或授权。"
    "协助与授权两路任一成立即满足中央介入要件。"
    (fun f => (f.assistedByCpg.or f.authorizedByCpg).and f.concludedWithForeignStateOrRegion)
    (externalFacts := ["是否获中央人民政府协助", "是否获中央人民政府授权", "是否同外国或地区缔结互免签证协议"])

theorem art155_visa_agreement_requires_cpg_assist_or_auth (f : Art155Facts)
    (hconcl : f.concludedWithForeignStateOrRegion = .established) :
    art155VisaAbolitionAgreements.expected f = .established ↔
      f.assistedByCpg = .established ∨ f.authorizedByCpg = .established := by
  simp [art155VisaAbolitionAgreements, LegalModel.literal, hconcl,
    FactStatus.and_established, fs_or_eq_established_iff]

/-- 第 156 条：在外国设立官方或半官方经贸机构并报中央人民政府备案要件。 -/
@[legal_model] structure Art156Facts where
  isOfficialOrSemiOfficialEconTradeMissionAbroad : FactStatus
  establishedAsNeededByHksar : FactStatus
  reportedToCpgForRecord : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art156OverseasTradeMissions : LegalModel (Art156Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 156) "1"
      "香港特别行政区可根据需要在外国设立官方或半官方的经济和贸易机构，报中央人民政府备案。")
    "香港特区在外国设立官方或半官方经济贸易机构须报中央人民政府备案。"
    "驻外经贸机构不具使馆或领事外交代表机构地位。"
    (fun f => FactStatus.all [f.isOfficialOrSemiOfficialEconTradeMissionAbroad,
      f.establishedAsNeededByHksar, f.reportedToCpgForRecord])
    (externalFacts := ["是否为境外官方或半官方经贸机构", "是否根据需要设立", "是否报中央人民政府备案"])

theorem art156_overseas_mission_requires_cpg_filing (f : Art156Facts) :
    art156OverseasTradeMissions.expected f = .established ↔
      f.isOfficialOrSemiOfficialEconTradeMissionAbroad = .established ∧
      f.establishedAsNeededByHksar = .established ∧
      f.reportedToCpgForRecord = .established := by
  simp [art156OverseasTradeMissions, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 157 条区分的三类外国与中国外交承认状态。 -/
@[legal_model, legal_non_action] inductive Art157DiplomaticTier where
  | formalDiplomaticRelations
  | recognizedWithoutFormalDiplomaticRelations
  | unrecognizedByPrc
  deriving DecidableEq, Repr

@[legal_model] def art157DiplomaticTiers : LegalModel (List Art157DiplomaticTier) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 157) "2"
      "已同中华人民共和国建立正式外交关系的国家在香港设立的领事机构和其他官方机构，可予保留。")
    "第157条第2至4款按与中华人民共和国的外交承认关系将外国分为三档：已建交国、尚未建立正式外交关系国、尚未为中华人民共和国承认国。"
    "三档对应不同的在港机构保留与设立权限，且任何领事或官方/半官方机构设立均须经中央人民政府批准。"
    [.formalDiplomaticRelations, .recognizedWithoutFormalDiplomaticRelations, .unrecognizedByPrc]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 157) "3"
        "尚未同中华人民共和国建立正式外交关系的国家在香港设立的领事机构和其他官方机构，可根据情况允许保留或改为半官方机构。")
        "第3款界定尚未建立正式外交关系国家的保留或改半官方安排。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 157) "4"
        "尚未为中华人民共和国承认的国家，只能在香港特别行政区设立民间机构。")
        "第4款限定未获承认国家仅能设立民间机构。"
    ])

@[legal_model] def art157DiplomaticTierTerms : LegalModel.EnumerationMapping art157DiplomaticTiers :=
  art157DiplomaticTiers.mapAtoms [
    ("已同中华人民共和国建立正式外交关系的国家", .formalDiplomaticRelations),
    ("尚未同中华人民共和国建立正式外交关系的国家", .recognizedWithoutFormalDiplomaticRelations),
    ("尚未为中华人民共和国承认的国家", .unrecognizedByPrc)
  ]

/-- 第 157 条：外国在港设立领事、官方、半官方或民间机构分级许可要件。 -/
@[legal_model] structure Art157Facts where
  diplomaticTier : Art157DiplomaticTier
  requestsConsularOrOfficialMission : Bool
  requestsSemiOfficialMission : Bool
  approvedByCpg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art157ForeignMissionsInHksar : LegalModel (Art157Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 157) "1"
      "外国在香港特别行政区设立领事机构或其他官方、半官方机构，须经中央人民政府批准。")
    "外国在港设立领事、官方或半官方机构均须经中央人民政府批准；尚未为中华人民共和国承认的国家绝对禁止设立领事、官方或半官方机构（只能设立民间机构）。"
    "已建交国与未建交国既有领事/官方机构保留或转半官方之裁量由中央人民政府依第2、3款决定。"
    (fun f =>
      match f.diplomaticTier with
      | .unrecognizedByPrc =>
        if f.requestsConsularOrOfficialMission || f.requestsSemiOfficialMission then .negated
        else .established
      | .formalDiplomaticRelations | .recognizedWithoutFormalDiplomaticRelations =>
        if f.requestsConsularOrOfficialMission || f.requestsSemiOfficialMission then f.approvedByCpg
        else .established)
    (methods := [.literal, .systematic])
    (supporting := [art157DiplomaticTiers.asRelatedSupport "第2至4款确立外国在港机构的三档外交关系分级规则。"])
    (externalFacts := ["外国与中国外交承认档次", "拟设机构是否属领事/官方或半官方性质", "是否经中央人民政府批准"])

theorem art157_unrecognized_state_cannot_set_official_or_semiofficial_mission
    (approved : FactStatus) :
    art157ForeignMissionsInHksar.expected ⟨.unrecognizedByPrc, true, false, approved⟩ = .negated ∧
    art157ForeignMissionsInHksar.expected ⟨.unrecognizedByPrc, false, true, approved⟩ = .negated ∧
    art157ForeignMissionsInHksar.expected ⟨.unrecognizedByPrc, false, false, approved⟩ = .established := by
  cases approved <;> decide

/-! ## 第八章 本法的解释和修改（第 158 至 159 条） -/

/-- 第 158 条：全国人大常委会释法权、法院自治范围自行解释权、终审法院三要件强制提请释法与既判力保护要件。 -/
@[legal_model] structure Art158Facts where
  isWithinHksarAutonomyProvision : FactStatus
  involvesCentralAffairsOrCentralHksarRelations : FactStatus
  interpretationAffectsCaseJudgment : FactStatus
  isCourtOfFinalAppealBeforeUnappealableFinalJudgment : FactStatus
  cfaReferredToNpcscBeforeFinalJudgment : FactStatus
  npcscConsultedBasicLawCommittee : FactStatus
  npcscIssuedInterpretation : FactStatus
  courtFollowedNpcscInterpretation : FactStatus
  priorFinalJudgmentAffected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art158Outcome where
  mandatoryCfaReferralTriggered : FactStatus
  judicialProcedureCompliant : FactStatus
  npcscInterpretationProcedureValid : FactStatus
  resJudicataPreserved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art158BasicLawInterpretation : LegalModel (Art158Facts → Art158Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 158) "3"
      "香港特别行政区法院在审理案件时对本法的其他条款也可解释。但如香港特别行政区法院在审理案件时需要对本法关于中央人民政府管理的事务或中央和香港特别行政区关系的条款进行解释，而该条款的解释又影响到案件的判决，在对该案件作出不可上诉的终局判决前，应由香港特别行政区终审法院请全国人民代表大会常务委员会对有关条款作出解释。如全国人民代表大会常务委员会作出解释，香港特别行政区法院在引用该条款时，应以全国人民代表大会常务委员会的解释为准。但在此以前作出的判决不受影响。")
    "基本法解释权属于全国人大常委会（释法前须征询基本法委员会）；香港法院获授权自行解释自治范围条款及其他条款，但在同时满足（一）涉及中央管理事务或中央与特区关系条款、（二）解释影响案件判决、（三）终审法院作出不可上诉终局判决前时，终审法院负有强制提请全国人大常委会释法义务；常委会释法对法院具有约束力但不影响此前已作出的判决。"
    "非终审法院（下级法院）审理案件时不负第158条第3款强制提请释法义务，待上诉至终审法院作出不可上诉终局判决前触发。"
    (fun f =>
      let mandatoryRef := FactStatus.all [
        f.isWithinHksarAutonomyProvision.not,
        f.involvesCentralAffairsOrCentralHksarRelations,
        f.interpretationAffectsCaseJudgment,
        f.isCourtOfFinalAppealBeforeUnappealableFinalJudgment
      ]
      let refCompliant := mandatoryRef.not.or f.cfaReferredToNpcscBeforeFinalJudgment
      let followCompliant := f.npcscIssuedInterpretation.not.or f.courtFollowedNpcscInterpretation
      let npcProc := f.npcscIssuedInterpretation.not.or f.npcscConsultedBasicLawCommittee
      let resJud := f.npcscIssuedInterpretation.not.or f.priorFinalJudgmentAffected.not
      ⟨mandatoryRef, refCompliant.and followCompliant, npcProc, resJud⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 158) "1" "本法的解释权属于全国人民代表大会常务委员会。")
        "第1款确立全国人大常委会的根本解释权。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 158) "2"
        "全国人民代表大会常务委员会授权香港特别行政区法院在审理案件时对本法关于香港特别行政区自治范围内的条款自行解释。")
        "第2款授权特区法院审理案件时自行解释自治范围内条款。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 158) "4"
        "全国人民代表大会常务委员会在对本法进行解释前，征询其所属的香港特别行政区基本法委员会的意见。")
        "第4款规定全国人大常委会释法前必经征询基本法委员会程序。"
    ])
    (externalFacts := ["涉案条款是否属特区自治范围或中央管理事务/中央与特区关系条款", "解释是否影响案件判决", "是否处于终审法院不可上诉终局判决前", "终审法院是否提请释法", "常委会是否征询基本法委员会及是否作出释法", "法院是否遵从释法及此前判决是否不受影响"])

theorem art158_mandatory_referral_and_res_judicata_guarantees (f : Art158Facts)
    (hnonauto : f.isWithinHksarAutonomyProvision = .negated)
    (hcent : f.involvesCentralAffairsOrCentralHksarRelations = .established)
    (haff : f.interpretationAffectsCaseJudgment = .established)
    (hcfa : f.isCourtOfFinalAppealBeforeUnappealableFinalJudgment = .established)
    (hnoref : f.cfaReferredToNpcscBeforeFinalJudgment = .negated) :
    (art158BasicLawInterpretation.expected f).mandatoryCfaReferralTriggered = .established ∧
    (art158BasicLawInterpretation.expected f).judicialProcedureCompliant = .negated := by
  simp [art158BasicLawInterpretation, LegalModel.literal, hnonauto, hcent, haff, hcfa, hnoref,
    fs_not_negated, FactStatus.all, FactStatus.and, fs_not_established, fs_negated_or]

/-- 第 159 条明列的享有基本法修改提案权的三类主体。 -/
@[legal_model, legal_non_action] inductive Art159AmendmentProposer where
  | npcStandingCommittee
  | stateCouncil
  | hksar
  deriving DecidableEq, Repr

@[legal_model] def art159AmendmentProposers : LegalModel (List Art159AmendmentProposer) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 159) "2"
      "本法的修改提案权属于全国人民代表大会常务委员会、国务院和香港特别行政区。香港特别行政区的修改议案，须经香港特别行政区的全国人民代表大会代表三分之二多数、香港特别行政区立法会全体议员三分之二多数和香港特别行政区行政长官同意后，交由香港特别行政区出席全国人民代表大会的代表团向全国人民代表大会提出。")
    "第159条第2款穷尽列举全国人大常委会、国务院和香港特别行政区三类基本法修改提案主体，并对香港特区修改议案设置三重同意门槛。"
    "修改决定权专属于全国人民代表大会（第1款），且任何修改不得同国家对香港既定基本方针政策相抵触（第4款）。"
    [.npcStandingCommittee, .stateCouncil, .hksar]

@[legal_model] def art159AmendmentProposerTerms : LegalModel.EnumerationMapping art159AmendmentProposers :=
  art159AmendmentProposers.mapAtoms [
    ("全国人民代表大会常务委员会", .npcStandingCommittee),
    ("国务院", .stateCouncil),
    ("香港特别行政区", .hksar)
  ]

@[legal_model, legal_organization_use]
def art159AmendmentProposerOrgs : OrganizationReferences art159AmendmentProposerTerms :=
  art159AmendmentProposerTerms.orgRefs fun
    | .npcStandingCommittee => some (.organization npcscOrgId)
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .hksar => none

/-- 第 159 条：基本法修改权专属全国人大、特区三重同意门槛、基本法委员会前置研究并提出意见与既定基本方针政策不可抵触红线要件。 -/
@[legal_model] structure Art159Facts where
  enactedByNpc : FactStatus
  proposer : Art159AmendmentProposer
  hkNpcDeputiesTally : Tally
  legCoAllMembersTally : Tally
  ceConsented : FactStatus
  submittedViaHkNpcDelegation : FactStatus
  studiedByBasicLawCommitteeBeforeNpcAgenda : FactStatus
  basicLawCommitteeSubmittedOpinionBeforeNpcAgenda : FactStatus
  contravenesEstablishedBasicPoliciesOfPrc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art159Outcome where
  proposalGateSatisfied : FactStatus
  amendmentValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art159BasicLawAmendment : LegalModel (Art159Facts → Art159Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 159) "1" "本法的修改权属于全国人民代表大会。")
    "基本法修改须同时满足：（一）由全国人民代表大会行使修改权；（二）由三类法定提案主体之一提出，其中香港特区提案须经香港全国人大代表三分之二多数、立法会全体议员三分之二多数及行政长官三重同意并由香港全国人大代表团提出；（三）列入全国人大议程前由基本法委员会研究并提出意见（研究与提出意见两步均须满足）；（四）不得同中华人民共和国对香港既定的基本方针政策相抵触。"
    "任何抵触既定基本方针政策的修改均被第4款永恒条款否定；仅研究而未提出意见亦不满足第3款前置程序要件。"
    (fun f =>
      let propGate := match f.proposer with
        | .npcStandingCommittee | .stateCouncil => .established
        | .hksar =>
          FactStatus.all [
            voteOutcomeToStatus twoThirdsAllRule f.hkNpcDeputiesTally,
            voteOutcomeToStatus twoThirdsAllRule f.legCoAllMembersTally,
            f.ceConsented,
            f.submittedViaHkNpcDelegation
          ]
      let valid := FactStatus.all [
        f.enactedByNpc,
        propGate,
        f.studiedByBasicLawCommitteeBeforeNpcAgenda,
        f.basicLawCommitteeSubmittedOpinionBeforeNpcAgenda,
        f.contravenesEstablishedBasicPoliciesOfPrc.not
      ]
      ⟨propGate, valid⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      art159AmendmentProposers.asRelatedSupport "第2款规定三类提案主体及香港特区提案三重同意门槛。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 159) "3"
        "本法的修改议案在列入全国人民代表大会的议程前，先由香港特别行政区基本法委员会研究并提出意见。")
        "第3款规定列入全国人大议程前基本法委员会前置研究并提出意见程序。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 159) "4"
        "本法的任何修改，均不得同中华人民共和国对香港既定的基本方针政策相抵触。")
        "第4款设定不可同既定基本方针政策相抵触的实质修改红线。"
    ])
    (externalFacts := ["是否由全国人大修改", "提案主体", "香港全国人大代表与立法会全体议员表决票数及行政长官同意", "基本法委员会是否前置研究", "基本法委员会是否在列入议程前提出意见", "是否抵触国家对香港既定基本方针政策"])

theorem art159_hksar_triple_lock_and_eternity_clause :
    let dep24 : Tally := { total := 36, present := 36, yes := 24 }
    let dep23 : Tally := { total := 36, present := 36, yes := 23 }
    let leg60 : Tally := { total := 90, present := 90, yes := 60 }
    (art159BasicLawAmendment.expected
      ⟨.established, .hksar, dep24, leg60, .established, .established, .established, .established, .negated⟩).amendmentValid = .established ∧
    (art159BasicLawAmendment.expected
      ⟨.established, .hksar, dep23, leg60, .established, .established, .established, .established, .negated⟩).proposalGateSatisfied = .negated ∧
    (art159BasicLawAmendment.expected
      ⟨.established, .npcStandingCommittee, dep24, leg60, .established, .established, .established, .established, .established⟩).amendmentValid = .negated := by
  decide

/-- 第 159 条第 3 款基本法委员会“研究并提出意见”独立要件普遍定理：
当全国人大修改、提案门槛、前置研究与不抵触既定方针均已成立时，提案项保持 `.established`，
而修改程序项严格随“提出意见”状态变化：意见缺失为 `.negated`、意见未明为 `.undetermined`、已提出意见为 `.established`。 -/
theorem art159_committee_opinion_required_after_study (f : Art159Facts)
    (hnpc : f.enactedByNpc = .established)
    (hprop : (art159BasicLawAmendment.expected f).proposalGateSatisfied = .established)
    (hstudy : f.studiedByBasicLawCommitteeBeforeNpcAgenda = .established)
    (hnocon : f.contravenesEstablishedBasicPoliciesOfPrc = .negated) :
    (art159BasicLawAmendment.expected f).proposalGateSatisfied = .established ∧
    (art159BasicLawAmendment.expected f).amendmentValid = f.basicLawCommitteeSubmittedOpinionBeforeNpcAgenda ∧
    (f.basicLawCommitteeSubmittedOpinionBeforeNpcAgenda = .negated →
      (art159BasicLawAmendment.expected f).amendmentValid = .negated) ∧
    (f.basicLawCommitteeSubmittedOpinionBeforeNpcAgenda = .undetermined →
      (art159BasicLawAmendment.expected f).amendmentValid = .undetermined) ∧
    (f.basicLawCommitteeSubmittedOpinionBeforeNpcAgenda = .established →
      (art159BasicLawAmendment.expected f).amendmentValid = .established) := by
  have heq : (art159BasicLawAmendment.expected f).amendmentValid =
      f.basicLawCommitteeSubmittedOpinionBeforeNpcAgenda := by
    simp only [art159BasicLawAmendment, LegalModel.literal, FactStatus.all,
      FactStatus.and_established] at hprop ⊢
    simp [hnpc, hprop, hstudy, hnocon, FactStatus.not,
      FactStatus.established_and, FactStatus.and_established]
  exact ⟨hprop, heq, fun h => by rw [heq, h], fun h => by rw [heq, h], fun h => by rw [heq, h]⟩

/-! ## 第九章 附则（第 160 条） -/

/-- 第 160 条：成立时原有法律采用、常委会宣布抵触排除、事后发现抵触可依程序修改/停效权限与实际办理程序合规分离及原有文书延续要件。 -/
@[legal_model] structure Art160Facts where
  wasPreviousHkLawAtEstablishment : FactStatus
  declaredContraveningByNpcscAtEstablishment : FactStatus
  subsequentlyFoundContraveningBasicLaw : FactStatus
  postDiscoveryActionTaken : FactStatus
  amendedOrCeasedForcePerBasicLawProcedure : FactStatus
  validDocumentContractOrRightUnderPreviousLaw : FactStatus
  documentOrRightContravenesBasicLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art160Outcome where
  adoptedAsHksarLawAtEstablishment : FactStatus
  mayAmendOrCeaseByProcedure : FactStatus
  postDiscoveryHandlingCompliant : FactStatus
  previousDocumentOrRightRemainsValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art160PreviousLawsAndDocumentsContinuity : LegalModel (Art160Facts → Art160Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 160) "1"
      "香港特别行政区成立时，香港原有法律除由全国人民代表大会常务委员会宣布为同本法抵触者外，采用为香港特别行政区法律，如以后发现有的法律与本法抵触，可依照本法规定的程序修改或停止生效。")
    "特区成立时原有法律除经全国人大常委会宣布同基本法抵触者外均采用为特区法律；事后发现抵触的，法律许可依照基本法规定的程序修改或停止生效（`mayAmendOrCeaseByProcedure`），而尚未办理改停本身不构成程序违法，仅在实际采取修改或停效处理却未遵循基本法程序时 `postDiscoveryHandlingCompliant` 为否；原有法律下有效的文件、证件、契约和权利义务在不抵触基本法前提下继续有效并受承认保护。"
    "1997年2月23日全国人大常委会关于根据第160条处理香港原有法律的决定为本条核心配套规范（区分整部不采用、部分条款不采用及适应性变更）；本模型逐条评估并区分“允许依程序处理”与“实际办理是否违法”。"
    (fun f =>
      let adopted := f.wasPreviousHkLawAtEstablishment.and f.declaredContraveningByNpcscAtEstablishment.not
      let mayHandle := adopted.and f.subsequentlyFoundContraveningBasicLaw
      let postOk := (mayHandle.and f.postDiscoveryActionTaken).not.or
        f.amendedOrCeasedForcePerBasicLawProcedure
      let docValid := f.validDocumentContractOrRightUnderPreviousLaw.and f.documentOrRightContravenesBasicLaw.not
      ⟨adopted, mayHandle, postOk, docValid⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 160) "2"
        "在香港原有法律下有效的文件、证件、契约和权利义务，在不抵触本法的前提下继续有效，受香港特别行政区的承认和保护。")
        "第2款规定原有有效文件、证件、契约及权利义务在不抵触基本法前提下继续有效。"
    ])
    (externalFacts := ["是否属成立时原有法律及是否经常委会宣布抵触", "事后是否发现抵触、是否已实际采取修改或停效处理及该处理是否依基本法程序", "原有文件证件契约权利义务是否有效且不抵触基本法"])

theorem art160_npcsc_contravention_declaration_blocks_adoption (f : Art160Facts)
    (hprev : f.wasPreviousHkLawAtEstablishment = .established)
    (hdecl : f.declaredContraveningByNpcscAtEstablishment = .established) :
    (art160PreviousLawsAndDocumentsContinuity.expected f).adoptedAsHksarLawAtEstablishment = .negated := by
  simp [art160PreviousLawsAndDocumentsContinuity, LegalModel.literal, hprev, hdecl,
    fs_not_established, fs_and_negated]

/-- 第 160 条事后发现抵触“许可改停”与“实际办理程序合规”分离定理：
原有法律在成立时获采用且事后发现抵触时，法律许可依基本法程序修改或停效（`mayAmendOrCeaseByProcedure = .established`）；
若尚未办理改停（`postDiscoveryActionTaken = .negated`）不构成程序违法（`.established`）；
若已实际办理但未遵循基本法程序则构成程序违法（`.negated`），遵循程序则合规（`.established`），未明则 `.undetermined`。 -/
theorem art160_separates_post_discovery_permission_from_unlawful_procedure (f : Art160Facts)
    (hprev : f.wasPreviousHkLawAtEstablishment = .established)
    (hnodecl : f.declaredContraveningByNpcscAtEstablishment = .negated)
    (hfound : f.subsequentlyFoundContraveningBasicLaw = .established) :
    (art160PreviousLawsAndDocumentsContinuity.expected f).adoptedAsHksarLawAtEstablishment = .established ∧
    (art160PreviousLawsAndDocumentsContinuity.expected f).mayAmendOrCeaseByProcedure = .established ∧
    (f.postDiscoveryActionTaken = .negated →
      (art160PreviousLawsAndDocumentsContinuity.expected f).postDiscoveryHandlingCompliant = .established) ∧
    (f.postDiscoveryActionTaken = .established →
      (art160PreviousLawsAndDocumentsContinuity.expected f).postDiscoveryHandlingCompliant =
        f.amendedOrCeasedForcePerBasicLawProcedure) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art160PreviousLawsAndDocumentsContinuity, LegalModel.literal, hprev, hnodecl,
      FactStatus.not, FactStatus.and]
  · simp [art160PreviousLawsAndDocumentsContinuity, LegalModel.literal, hprev, hnodecl, hfound,
      FactStatus.not, FactStatus.and]
  · intro hnoact
    simp [art160PreviousLawsAndDocumentsContinuity, LegalModel.literal, hprev, hnodecl, hfound,
      hnoact, FactStatus.not, FactStatus.and, fs_established_or]
  · intro hact
    simp [art160PreviousLawsAndDocumentsContinuity, LegalModel.literal, hprev, hnodecl, hfound,
      hact, FactStatus.not, FactStatus.and, fs_negated_or]

/-! ## 全输出字段三态普遍刻画定理（第 150 至 160 条） -/

theorem art150_to_art160_full_tristate_spec
    (f150 : Art150Facts) (f151 : Art151Facts) (f152 : Art152Facts) (f153 : Art153Facts)
    (f154 : Art154Facts) (f155 : Art155Facts) (f156 : Art156Facts) (f157 : Art157Facts)
    (f158 : Art158Facts) (f159 : Art159Facts) (f160 : Art160Facts) :
    (art150DiplomaticNegotiationParticipation.expected f150 = .negated ↔
      f150.conductedByCpg = .negated ∨ f150.directlyAffectsHksar = .negated ∨
      f150.hksarRepsInPrcDelegation = .negated) ∧
    (art151AutonomousExternalAgreements.expected f151 = .negated ↔
      f151.usesHongKongChinaName = .negated ∨ f151.withinAutonomousExternalScope = .negated) ∧
    (art152InternationalOrganizations.expected f152 =
      if f152.isStateLevelOrgOrConference then
        FactStatus.all [f152.affectsHksarAndAppropriateField,
          f152.inPrcDelegationOrPermittedByCpgAndOrg, f152.usesHongKongChinaName]
      else f152.usesHongKongChinaName) ∧
    (art153InternationalAgreementsApplication.expected f153 =
      if f153.isPrcConcludedTreaty then
        f153.cpgConsultedHksarGovAndDecidedApplicable
      else
        f153.alreadyAppliedToHkBeforeHandover.or f153.cpgAuthorizedOrAssistedOtherTreatyArrangement) ∧
    ((art154PassportsAndImmigrationControl.expected f154).eligibleForHksarPassport = .established ↔
      f154.cpgAuthorizedIssuance = .established ∧ f154.isChineseCitizenWithHkPermanentId = .established) ∧
    ((art154PassportsAndImmigrationControl.expected f154).eligibleForHksarPassport = .negated ↔
      f154.cpgAuthorizedIssuance = .negated ∨ f154.isChineseCitizenWithHkPermanentId = .negated) ∧
    ((art154PassportsAndImmigrationControl.expected f154).eligibleForOtherHkTravelDoc = .established ↔
      f154.cpgAuthorizedIssuance = .established ∧ f154.isOtherLawfulResidentInHk = .established) ∧
    ((art154PassportsAndImmigrationControl.expected f154).eligibleForOtherHkTravelDoc = .negated ↔
      f154.cpgAuthorizedIssuance = .negated ∨ f154.isOtherLawfulResidentInHk = .negated) ∧
    ((art154PassportsAndImmigrationControl.expected f154).travelDocEndorsementCompliant =
      f154.statesRightOfReturnToHksar) ∧
    ((art154PassportsAndImmigrationControl.expected f154).immigrationControlAuthorityExists =
      f154.isForeignOrRegionalEntryStayOrDeparture) ∧
    ((art154PassportsAndImmigrationControl.expected f154).immigrationControlExercisedUnderAuthority =
      f154.isForeignOrRegionalEntryStayOrDeparture.and f154.hksarExercisesImmigrationControl) ∧
    (art155VisaAbolitionAgreements.expected f155 = .established ↔
      (f155.assistedByCpg = .established ∨ f155.authorizedByCpg = .established) ∧
      f155.concludedWithForeignStateOrRegion = .established) ∧
    (art155VisaAbolitionAgreements.expected f155 = .negated ↔
      (f155.assistedByCpg = .negated ∧ f155.authorizedByCpg = .negated) ∨
      f155.concludedWithForeignStateOrRegion = .negated) ∧
    (art156OverseasTradeMissions.expected f156 = .negated ↔
      f156.isOfficialOrSemiOfficialEconTradeMissionAbroad = .negated ∨
      f156.establishedAsNeededByHksar = .negated ∨
      f156.reportedToCpgForRecord = .negated) ∧
    (art157ForeignMissionsInHksar.expected f157 =
      match f157.diplomaticTier with
      | .unrecognizedByPrc =>
        if f157.requestsConsularOrOfficialMission || f157.requestsSemiOfficialMission then .negated
        else .established
      | .formalDiplomaticRelations | .recognizedWithoutFormalDiplomaticRelations =>
        if f157.requestsConsularOrOfficialMission || f157.requestsSemiOfficialMission then f157.approvedByCpg
        else .established) ∧
    ((art158BasicLawInterpretation.expected f158).mandatoryCfaReferralTriggered = .established ↔
      f158.isWithinHksarAutonomyProvision = .negated ∧
      f158.involvesCentralAffairsOrCentralHksarRelations = .established ∧
      f158.interpretationAffectsCaseJudgment = .established ∧
      f158.isCourtOfFinalAppealBeforeUnappealableFinalJudgment = .established) ∧
    ((art158BasicLawInterpretation.expected f158).mandatoryCfaReferralTriggered = .negated ↔
      f158.isWithinHksarAutonomyProvision = .established ∨
      f158.involvesCentralAffairsOrCentralHksarRelations = .negated ∨
      f158.interpretationAffectsCaseJudgment = .negated ∨
      f158.isCourtOfFinalAppealBeforeUnappealableFinalJudgment = .negated) ∧
    ((art158BasicLawInterpretation.expected f158).judicialProcedureCompliant =
      ((art158BasicLawInterpretation.expected f158).mandatoryCfaReferralTriggered.not.or
        f158.cfaReferredToNpcscBeforeFinalJudgment).and
      (f158.npcscIssuedInterpretation.not.or f158.courtFollowedNpcscInterpretation)) ∧
    ((art158BasicLawInterpretation.expected f158).npcscInterpretationProcedureValid =
      f158.npcscIssuedInterpretation.not.or f158.npcscConsultedBasicLawCommittee) ∧
    ((art158BasicLawInterpretation.expected f158).resJudicataPreserved =
      f158.npcscIssuedInterpretation.not.or f158.priorFinalJudgmentAffected.not) ∧
    ((art159BasicLawAmendment.expected f159).proposalGateSatisfied =
      match f159.proposer with
      | .npcStandingCommittee | .stateCouncil => .established
      | .hksar =>
        FactStatus.all [
          voteOutcomeToStatus twoThirdsAllRule f159.hkNpcDeputiesTally,
          voteOutcomeToStatus twoThirdsAllRule f159.legCoAllMembersTally,
          f159.ceConsented, f159.submittedViaHkNpcDelegation]) ∧
    ((art159BasicLawAmendment.expected f159).amendmentValid =
      FactStatus.all [f159.enactedByNpc, (art159BasicLawAmendment.expected f159).proposalGateSatisfied,
        f159.studiedByBasicLawCommitteeBeforeNpcAgenda,
        f159.basicLawCommitteeSubmittedOpinionBeforeNpcAgenda,
        f159.contravenesEstablishedBasicPoliciesOfPrc.not]) ∧
    ((art160PreviousLawsAndDocumentsContinuity.expected f160).adoptedAsHksarLawAtEstablishment = .established ↔
      f160.wasPreviousHkLawAtEstablishment = .established ∧
      f160.declaredContraveningByNpcscAtEstablishment = .negated) ∧
    ((art160PreviousLawsAndDocumentsContinuity.expected f160).adoptedAsHksarLawAtEstablishment = .negated ↔
      f160.wasPreviousHkLawAtEstablishment = .negated ∨
      f160.declaredContraveningByNpcscAtEstablishment = .established) ∧
    ((art160PreviousLawsAndDocumentsContinuity.expected f160).mayAmendOrCeaseByProcedure =
      (art160PreviousLawsAndDocumentsContinuity.expected f160).adoptedAsHksarLawAtEstablishment.and
        f160.subsequentlyFoundContraveningBasicLaw) ∧
    ((art160PreviousLawsAndDocumentsContinuity.expected f160).postDiscoveryHandlingCompliant =
      ((art160PreviousLawsAndDocumentsContinuity.expected f160).mayAmendOrCeaseByProcedure.and
        f160.postDiscoveryActionTaken).not.or
      f160.amendedOrCeasedForcePerBasicLawProcedure) ∧
    ((art160PreviousLawsAndDocumentsContinuity.expected f160).previousDocumentOrRightRemainsValid = .established ↔
      f160.validDocumentContractOrRightUnderPreviousLaw = .established ∧
      f160.documentOrRightContravenesBasicLaw = .negated) ∧
    ((art160PreviousLawsAndDocumentsContinuity.expected f160).previousDocumentOrRightRemainsValid = .negated ↔
      f160.validDocumentContractOrRightUnderPreviousLaw = .negated ∨
      f160.documentOrRightContravenesBasicLaw = .established) := by
  have h151 : f151.field ∈ art151ExternalFields.expected := by cases h : f151.field <;> decide
  simp [art150DiplomaticNegotiationParticipation, art151AutonomousExternalAgreements,
    art152InternationalOrganizations, art153InternationalAgreementsApplication,
    art154PassportsAndImmigrationControl, art155VisaAbolitionAgreements,
    art156OverseasTradeMissions, art157ForeignMissionsInHksar,
    art158BasicLawInterpretation, art159BasicLawAmendment,
    art160PreviousLawsAndDocumentsContinuity,
    LegalModel.literal, LegalModel.withExpected, h151, FactStatus.ofBool,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.ExternalAffairsInterpretationAndAmendment
