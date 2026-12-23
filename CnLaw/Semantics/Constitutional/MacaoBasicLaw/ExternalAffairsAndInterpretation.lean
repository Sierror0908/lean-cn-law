import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国澳门特别行政区基本法》第七至九章：对外事务、本法的解释和修改及附则（第 135–145 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 135 条至第 145 条（共 11 条）
- **阅读导航**：
  1. 第 135–138 条：参与中央涉澳外交谈判、以“中国澳门”名义在九类适当领域单独对外签约、国际组织与国际会议四类情景参与矩阵、中国缔结协议征询特区适用与既往协议延续适用；
  2. 第 139–142 条：澳门特区护照（中国籍永久性居民）与其他旅行证件（其他合法居留者）签发及出入境管制、互免签证谈判授权协助、驻外经贸机构报中央备案、外国驻澳领事/官方/半官方/民间机构四级分流与中央批准；
  3. 第 143 条：基本法解释权归全国人大常委会、授权澳门法院自行解释自治范围条款、终审法院就中央事务或中央与澳门关系条款影响判决时的终局前强制提请释法机制、此前判决不受影响及释法前必征询基本法委员会；
  4. 第 144 条：基本法修改权专属全国人大、三类提案主体、澳门特区修改议案三重同意门槛（澳门全国人大代表 2/3 + 立法会全体议员 2/3 + 行政长官同意，经澳门代表团提交）、列入议程前基本法委员会研究、不得抵触对澳既定基本方针政策红线；
  5. 第 145 条：成立时原有法律采用与常委会宣布抵触排除、原有文件证件契约继续有效、以及原澳门政府所签有效期超过 `1999-12-19` 契约的精确公历分界与过渡期安排公开宣布重审例外。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.ExternalAffairsAndInterpretation

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common
open CnLaw.Semantics.OrganizationAuthority (npcscOrgId stateCouncilOrgId)

/-! ## 第 135、136 条：涉澳外交谈判参与与“中国澳门”单独对外领域 -/

/-- 第 135 条外交谈判参与核定事实。 -/
@[legal_model] structure Art135NegotiationFacts where
  conductedByCentralGovt : FactStatus
  directlyAffectsMacaoSar : FactStatus
  joinsAsMemberOfPrcDelegation : FactStatus
  deriving DecidableEq, Repr

/-- 第 135 条：澳门特区政府代表可作为中国政府代表团成员，参加中央人民政府进行的同澳门特区直接有关的外交谈判。 -/
@[legal_model] def art135DiplomaticNegotiationEligible :
    LegalModel (Art135NegotiationFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 135) "1" "澳门特别行政区政府的代表，可作为中华人民共和国政府代表团的成员，参加由中央人民政府进行的同澳门特别行政区直接有关的外交谈判。")
    "特区政府代表参加外交谈判须满足中央人民政府主导、同澳门特区直接有关、并以中华人民共和国政府代表团成员身份参加三项条件。"
    "特区政府不能越过中央单独进行国家间外交谈判。"
    (fun f => FactStatus.all [
      f.conductedByCentralGovt, f.directlyAffectsMacaoSar, f.joinsAsMemberOfPrcDelegation
    ])

theorem art135_negotiation_iff (f : Art135NegotiationFacts) :
    (art135DiplomaticNegotiationEligible.expected f = .established ↔
      f.conductedByCentralGovt = .established ∧
      f.directlyAffectsMacaoSar = .established ∧
      f.joinsAsMemberOfPrcDelegation = .established) ∧
    (art135DiplomaticNegotiationEligible.expected f = .negated ↔
      f.conductedByCentralGovt = .negated ∨
      f.directlyAffectsMacaoSar = .negated ∨
      f.joinsAsMemberOfPrcDelegation = .negated) := by
  constructor
  · simp only [art135DiplomaticNegotiationEligible, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art135DiplomaticNegotiationEligible, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 136 条明列的澳门特区可以“中国澳门”名义单独对外签约的九个适当领域。 -/
@[legal_model, legal_non_action] inductive Art136ExternalField where
  | economy        -- 经济
  | trade          -- 贸易
  | finance        -- 金融
  | shipping       -- 航运
  | communications -- 通讯
  | tourism        -- 旅游
  | culture        -- 文化
  | sciTech        -- 科技
  | sports         -- 体育
  deriving DecidableEq, Repr

@[legal_model] def art136ExternalFields : LegalModel (List Art136ExternalField) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 136) "1" "澳门特别行政区可在经济、贸易、金融、航运、通讯、旅游、文化、科技、体育等适当领域以“中国澳门”的名义，单独地同世界各国、各地区及有关国际组织保持和发展关系，签订和履行有关协议。")
    "第136条授权澳门特区在经济、贸易、金融、航运、通讯、旅游、文化、科技、体育等适当领域以“中国澳门”名义单独对外发展关系与签订履行协议。"
    "原文含“等适当领域”开放语，但排除国防、外交等中央专管事务。"
    [.economy, .trade, .finance, .shipping, .communications, .tourism, .culture, .sciTech, .sports]

@[legal_model] def art136ExternalFieldsMap : LegalModel.EnumerationMapping art136ExternalFields :=
  art136ExternalFields.mapAtoms [
    ("经济", .economy),
    ("贸易", .trade),
    ("金融", .finance),
    ("航运", .shipping),
    ("通讯", .communications),
    ("旅游", .tourism),
    ("文化", .culture),
    ("科技", .sciTech),
    ("体育", .sports)
  ]

/-- 第 136 条单独对外签约合法性核定事实。 -/
@[legal_model] structure Art136AgreementFacts where
  field : Art136ExternalField
  usesMacaoChinaName : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art136SeparateAgreementPermitted : LegalModel (Art136AgreementFacts → FactStatus) :=
  art136ExternalFields.withExpected
    (fun f =>
      if art136ExternalFields.expected.contains f.field then f.usesMacaoChinaName else .negated)
    (conclusion := "在九类明列适当领域内，澳门特区以“中国澳门”名义可单独对外签订和履行有关协议。")

theorem art136_requires_macao_china_name (field : Art136ExternalField) (n : FactStatus) :
    art136SeparateAgreementPermitted.expected ⟨field, n⟩ = n := by
  cases field <;> rfl

/-! ## 第 137、138 条：国际组织参与四类矩阵与国际协议适用机制 -/

/-- 第 137 条国际组织与国际会议参与及既有席位延续核定事实。
完整区分四款情形：第 1 款以国家为单位、第 2 款不以国家为单位的直接参与，
以及第 3 款（中国已参加且澳门已以某种形式参加，中央采取措施保持地位）与
第 4 款（中国尚未参加而澳门已以某种形式参加，中央安排继续参加）。 -/
@[legal_model] structure Art137IntlOrgFacts where
  limitedToStates : FactStatus
  relatesToMacaoAppropriateField : FactStatus
  asPrcDelegationOrPermittedCapacity : FactStatus
  usesMacaoChinaName : FactStatus
  prcIsMember : FactStatus
  macaoPreviouslyParticipated : FactStatus
  centralMeasuresMaintainStatus : FactStatus
  centralArrangementsContinueParticipation : FactStatus
  deriving DecidableEq, Repr

/-- 第 137 条双组件评估结果：第 1–2 款一般参与是否合规，以及第 3–4 款既有席位维持/继续参加安排是否具备
（澳门从未参加者第 3–4 款不适用，返回 `.undetermined`）。 -/
@[legal_model] structure Art137IntlOrgOutcome where
  generalParticipationPermitted : FactStatus
  priorSeatContinuationArranged : FactStatus
  deriving DecidableEq, Repr

/-- 第 137 条：四款完整矩阵——
（1）以国家为单位的组织/会议须涉澳门适当领域、以中国代表团成员或获准身份参加并以“中国澳门”发表意见；
（2）不以国家为单位的组织/会议可直接以“中国澳门”名义参加；
（3）中国已参加且澳门已参加的组织，由中央采取措施保持澳门适当形式地位；
（4）中国未参加而澳门已参加的组织，由中央根据情况和需要安排澳门继续参加。 -/
@[legal_model] def art137IntlOrgParticipationValid : LegalModel (Art137IntlOrgFacts → Art137IntlOrgOutcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 137) "1" "对以国家为单位参加的、同澳门特别行政区有关的、适当领域的国际组织和国际会议，澳门特别行政区政府可派遣代表作为中华人民共和国代表团的成员或以中央人民政府和上述有关国际组织或国际会议允许的身份参加，并以“中国澳门”的名义发表意见。")
    "第137条完整建立四款矩阵：第1、2款区分以国家为单位与非国家单位一般参与路径；第3、4款就澳门既往已参加的国际组织，按中华人民共和国是否已参加分别核验中央保持地位措施（第3款）与继续参加安排（第4款）。"
    "对澳门从未参加的国际组织，第3、4款既有席位延续分支不适用（priorSeatContinuationArranged 返回 `.undetermined`）。"
    (fun f =>
      let generalOk :=
        whenStatus f.limitedToStates
          (FactStatus.all [f.relatesToMacaoAppropriateField, f.asPrcDelegationOrPermittedCapacity, f.usesMacaoChinaName])
          f.usesMacaoChinaName
      let priorSeatOk :=
        whenStatus f.macaoPreviouslyParticipated
          (whenStatus f.prcIsMember f.centralMeasuresMaintainStatus f.centralArrangementsContinueParticipation)
          .undetermined
      { generalParticipationPermitted := generalOk
        priorSeatContinuationArranged := priorSeatOk })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 137) "2" "澳门特别行政区可以“中国澳门”的名义参加不以国家为单位参加的国际组织和国际会议。")
        "第137条第2款明定非国家单位组织直接以“中国澳门”名义参加。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 137) "3" "对中华人民共和国已参加而澳门也以某种形式参加的国际组织，中央人民政府将根据情况和澳门特别行政区的需要采取措施，使澳门特别行政区以适当形式继续保持在这些组织中的地位。")
        "第137条第3款规定中澳均已参加组织的继续保持机制。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 137) "4" "对中华人民共和国尚未参加而澳门已以某种形式参加的国际组织，中央人民政府将根据情况和需要使澳门特别行政区以适当形式继续参加这些组织。")
        "第137条第4款规定中国未参加而澳门已参加组织的延续机制。"
    ])

theorem art137_state_limited_vs_non_state_orgs (f : Art137IntlOrgFacts) :
    let out := art137IntlOrgParticipationValid.expected f
    out.generalParticipationPermitted =
      whenStatus f.limitedToStates
        (FactStatus.all [f.relatesToMacaoAppropriateField, f.asPrcDelegationOrPermittedCapacity, f.usesMacaoChinaName])
        f.usesMacaoChinaName ∧
    out.priorSeatContinuationArranged =
      whenStatus f.macaoPreviouslyParticipated
        (whenStatus f.prcIsMember f.centralMeasuresMaintainStatus f.centralArrangementsContinueParticipation)
        .undetermined ∧
    (art137IntlOrgParticipationValid.expected ⟨.established, .established, .negated, .established, .established, .negated, .negated, .negated⟩) =
      ⟨.negated, .undetermined⟩ ∧
    (art137IntlOrgParticipationValid.expected ⟨.negated, .negated, .negated, .established, .established, .negated, .established, .established⟩) =
      ⟨.established, .undetermined⟩ ∧
    (art137IntlOrgParticipationValid.expected ⟨.negated, .negated, .negated, .established, .established, .established, .established, .negated⟩) =
      ⟨.established, .established⟩ ∧
    (art137IntlOrgParticipationValid.expected ⟨.negated, .negated, .negated, .established, .established, .established, .negated, .established⟩) =
      ⟨.established, .negated⟩ ∧
    (art137IntlOrgParticipationValid.expected ⟨.negated, .negated, .negated, .established, .negated, .established, .negated, .established⟩) =
      ⟨.established, .established⟩ ∧
    (art137IntlOrgParticipationValid.expected ⟨.negated, .negated, .negated, .established, .negated, .established, .established, .negated⟩) =
      ⟨.established, .negated⟩ := by
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- 第 138 条国际协议适用核定事实。 -/
@[legal_model] structure Art138TreatyFacts where
  concludedByPrc : FactStatus
  centralConsultedMacaoGov : FactStatus
  centralDecidedApplicable : FactStatus
  previouslyApplicableToMacao : FactStatus
  centralAuthorizedOrAssistedArrangement : FactStatus
  deriving DecidableEq, Repr

/-- 第 138 条：中国缔结的国际协议须中央人民政府征询特区政府意见后决定是否适用；
中国尚未参加但已适用于澳门的国际协议继续适用；其他有关协议经中央授权或协助安排适用。 -/
@[legal_model] def art138TreatyApplicable : LegalModel (Art138TreatyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 138) "1" "中华人民共和国缔结的国际协议，中央人民政府可根据情况和澳门特别行政区的需要，在征询澳门特别行政区政府的意见后，决定是否适用于澳门特别行政区。")
    "中国缔结条约不自动适用于澳门，须由中央人民政府征询特区政府意见后决定；中国未参加但已适用于澳门的条约继续适用，其他相关条约须经中央授权或协助安排。"
    "两款合体构成完整条约适用判断。"
    (fun f =>
      whenStatus f.concludedByPrc
        (FactStatus.and f.centralConsultedMacaoGov f.centralDecidedApplicable)
        (FactStatus.or f.previouslyApplicableToMacao f.centralAuthorizedOrAssistedArrangement))
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 138) "2" "中华人民共和国尚未参加但已适用于澳门的国际协议仍可继续适用。中央人民政府根据情况和需要授权或协助澳门特别行政区政府作出适当安排，使其他与其有关的国际协议适用于澳门特别行政区。")
        "第138条第2款明定既往非中国条约延续及其他条约授权协助安排。"
    ])

theorem art138_prc_treaty_requires_consultation_and_decision (f : Art138TreatyFacts) :
    art138TreatyApplicable.expected f =
      whenStatus f.concludedByPrc
        (FactStatus.and f.centralConsultedMacaoGov f.centralDecidedApplicable)
        (FactStatus.or f.previouslyApplicableToMacao f.centralAuthorizedOrAssistedArrangement) ∧
    art138TreatyApplicable.expected ⟨.established, .negated, .established, .negated, .negated⟩ = .negated ∧
    art138TreatyApplicable.expected ⟨.established, .established, .established, .negated, .negated⟩ = .established ∧
    art138TreatyApplicable.expected ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art138TreatyApplicable.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

/-! ## 第 139–142 条：护照旅行证件、互免签证、驻外经贸机构与外国驻澳机构四级分流 -/

/-- 第 139 条明列的两类澳门特区旅行证件。 -/
@[legal_model, legal_non_action] inductive Art139TravelDocKind where
  | macaoSarPassport     -- 中华人民共和国澳门特别行政区护照
  | otherMacaoTravelDoc  -- 中华人民共和国澳门特别行政区的其他旅行证件
  deriving DecidableEq, Repr

@[legal_model] def art139TravelDocKinds : LegalModel (List Art139TravelDocKind) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 139) "1" "中央人民政府授权澳门特别行政区政府依照法律给持有澳门特别行政区永久性居民身份证的中国公民签发中华人民共和国澳门特别行政区护照，给在澳门特别行政区的其他合法居留者签发中华人民共和国澳门特别行政区的其他旅行证件。上述护照和旅行证件，前往各国和各地区有效，并载明持有人有返回澳门特别行政区的权利。")
    "澳门特区护照仅签发给持有澳门永久性居民身份证的中国公民；其他合法居留者签发澳门特区其他旅行证件；两类证件均载明返回澳门特区的权利。第2款并确认特区政府出入境管制权。"
    "非中国籍或非永久性居民身份证持有人不具备签发澳门特区护照资格。"
    [.macaoSarPassport, .otherMacaoTravelDoc]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 139) "2" "对世界各国或各地区的人入境、逗留和离境，澳门特别行政区政府可实行出入境管制。")
        "第139条第2款明定特区政府出入境管制权。"
    ])

@[legal_model] def art139TravelDocKindsMap : LegalModel.EnumerationMapping art139TravelDocKinds :=
  art139TravelDocKinds.mapAtoms [
    ("中华人民共和国澳门特别行政区护照", .macaoSarPassport),
    ("中华人民共和国澳门特别行政区的其他旅行证件", .otherMacaoTravelDoc)
  ]

/-- 第 139 条证件签发资格核定事实。 -/
@[legal_model] structure Art139DocEligibilityFacts where
  docKind : Art139TravelDocKind
  holdsMacaoPrIdCard : FactStatus
  isChineseCitizen : FactStatus
  isOtherLawfulResidentInMacao : FactStatus
  statesRightOfReturn : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art139TravelDocEligible : LegalModel (Art139DocEligibilityFacts → FactStatus) :=
  art139TravelDocKinds.withExpected
    (fun f =>
      match f.docKind with
      | .macaoSarPassport =>
        FactStatus.all [f.holdsMacaoPrIdCard, f.isChineseCitizen, f.statesRightOfReturn]
      | .otherMacaoTravelDoc =>
        FactStatus.and f.isOtherLawfulResidentInMacao f.statesRightOfReturn)
    (conclusion := "澳门特区护照须同时具备永久性居民身份证与中国公民身份并载明返回权；其他旅行证件面向其他合法居留者并载明返回权。")

theorem art139_passport_restricted_to_chinese_pr_id_holders (f : Art139DocEligibilityFacts) :
    (f.docKind = .macaoSarPassport →
      (art139TravelDocEligible.expected f = .established ↔
        f.holdsMacaoPrIdCard = .established ∧ f.isChineseCitizen = .established ∧ f.statesRightOfReturn = .established) ∧
      (art139TravelDocEligible.expected f = .negated ↔
        f.holdsMacaoPrIdCard = .negated ∨ f.isChineseCitizen = .negated ∨ f.statesRightOfReturn = .negated)) ∧
    (f.docKind = .otherMacaoTravelDoc →
      (art139TravelDocEligible.expected f = .established ↔
        f.isOtherLawfulResidentInMacao = .established ∧ f.statesRightOfReturn = .established) ∧
      (art139TravelDocEligible.expected f = .negated ↔
        f.isOtherLawfulResidentInMacao = .negated ∨ f.statesRightOfReturn = .negated)) ∧
    art139TravelDocEligible.expected ⟨.macaoSarPassport, .established, .established, .negated, .established⟩ = .established ∧
    art139TravelDocEligible.expected ⟨.macaoSarPassport, .established, .negated, .established, .established⟩ = .negated ∧
    art139TravelDocEligible.expected ⟨.otherMacaoTravelDoc, .negated, .negated, .established, .established⟩ = .established := by
  cases f with | mk d pr ch oth ret => cases d <;> cases pr <;> cases ch <;> cases oth <;> cases ret <;> decide

/-- 第 140 条互免签证协议谈判签订核定事实。 -/
@[legal_model] structure Art140VisaWaiverFacts where
  assistedByCentralGovt : FactStatus
  authorizedByCentralGovt : FactStatus
  negotiatedByMacaoSarGov : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art140VisaWaiverValid : LegalModel (Art140VisaWaiverFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 140) "1" "中央人民政府协助或授权澳门特别行政区政府同有关国家和地区谈判和签订互免签证协议。")
    "特区政府同有关国家和地区谈判签订互免签证协议，须具备中央人民政府的协助或授权（析取关系，区别于第94条司法互助“协助和授权”的合取）。"
    "原文使用“协助或授权”析取表述。"
    (fun f => FactStatus.and (FactStatus.or f.assistedByCentralGovt f.authorizedByCentralGovt) f.negotiatedByMacaoSarGov)

theorem art140_assistance_or_authorization_suffices (f : Art140VisaWaiverFacts) :
    (art140VisaWaiverValid.expected f = .established ↔
      (f.assistedByCentralGovt = .established ∨ f.authorizedByCentralGovt = .established) ∧
      f.negotiatedByMacaoSarGov = .established) ∧
    (art140VisaWaiverValid.expected f = .negated ↔
      (f.assistedByCentralGovt = .negated ∧ f.authorizedByCentralGovt = .negated) ∨
      f.negotiatedByMacaoSarGov = .negated) ∧
    art140VisaWaiverValid.expected ⟨.established, .negated, .established⟩ = .established ∧
    art140VisaWaiverValid.expected ⟨.negated, .established, .established⟩ = .established ∧
    art140VisaWaiverValid.expected ⟨.negated, .negated, .established⟩ = .negated := by
  cases f with | mk a b n => cases a <;> cases b <;> cases n <;> decide

/-- 第 141 条驻外经贸机构报备核定事实。 -/
@[legal_model] structure Art141OverseasMissionFacts where
  isOfficialOrSemiOfficialEconTradeMission : FactStatus
  basedOnNeed : FactStatus
  filedWithCentralGovt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art141OverseasMissionCompliant : LegalModel (Art141OverseasMissionFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 141) "1" "澳门特别行政区可根据需要在外国设立官方或半官方的经济和贸易机构，报中央人民政府备案。")
    "澳门特区在外国设立官方或半官方经贸机构，须报中央人民政府备案（区别于第142条外国在澳设机构须报中央批准）。"
    "限于经济和贸易机构，不含外交领事机构。"
    (fun f => FactStatus.all [f.isOfficialOrSemiOfficialEconTradeMission, f.basedOnNeed, f.filedWithCentralGovt])

theorem art141_overseas_mission_requires_filing (f : Art141OverseasMissionFacts) (m n : FactStatus) :
    art141OverseasMissionCompliant.expected f =
      FactStatus.all [f.isOfficialOrSemiOfficialEconTradeMission, f.basedOnNeed, f.filedWithCentralGovt] ∧
    art141OverseasMissionCompliant.expected ⟨m, n, .negated⟩ = .negated ∧
    art141OverseasMissionCompliant.expected ⟨.established, .established, .established⟩ = .established := by
  refine ⟨rfl, ?_, by decide⟩
  cases m <;> cases n <;> decide

/-- 第 142 条明列的外国与中华人民共和国外交关系三档状态。 -/
@[legal_model, legal_non_action] inductive Art142DiplomaticTier where
  | formalDiplomaticTies  -- 已同中华人民共和国建立正式外交关系的国家
  | recognizedNoFormalTie -- 尚未同中华人民共和国建立正式外交关系的国家
  | unrecognizedState     -- 尚未为中华人民共和国承认的国家
  deriving DecidableEq, Repr

/-- 第 142 条明列的外国在澳设立机构允许形态。 -/
@[legal_model, legal_non_action] inductive Art142ForeignMissionKind where
  | consularOrOfficial -- 领事机构和其他官方机构
  | semiOfficial       -- 半官方机构
  | nonGovernmental    -- 民间机构
  deriving DecidableEq, Repr

@[legal_model] def art142DiplomaticTiers : LegalModel (List Art142DiplomaticTier) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 142) "2" "已同中华人民共和国建立正式外交关系的国家在澳门设立的领事机构和其他官方机构，可予保留。")
    "第142条按与中华人民共和国的外交状态将外国分为三档：已建正式外交关系、尚未建正式外交关系、尚未获承认。"
    "设立领事、官方或半官方机构均须经中央人民政府批准。"
    [.formalDiplomaticTies, .recognizedNoFormalTie, .unrecognizedState]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 142) "1" "外国在澳门特别行政区设立领事机构或其他官方、半官方机构，须经中央人民政府批准。")
        "第142条第1款确立中央人民政府批准前置。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 142) "3" "尚未同中华人民共和国建立正式外交关系的国家在澳门设立的领事机构和其他官方机构，可根据情况予以保留或改为半官方机构。")
        "第142条第3款规定未建交国既有机构保留或改半官方。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 142) "4" "尚未为中华人民共和国承认的国家，只能在澳门特别行政区设立民间机构。")
        "第142条第4款限定未获承认国家仅能设立民间机构。"
    ])

@[legal_model] def art142DiplomaticTiersMap : LegalModel.EnumerationMapping art142DiplomaticTiers :=
  art142DiplomaticTiers.mapAtoms [
    ("已同中华人民共和国建立正式外交关系的国家", .formalDiplomaticTies),
    ("尚未同中华人民共和国建立正式外交关系的国家", .recognizedNoFormalTie),
    ("尚未为中华人民共和国承认的国家", .unrecognizedState)
  ]

@[legal_model] def art142MissionKinds : LegalModel (List Art142ForeignMissionKind) :=
  art142DiplomaticTiers.withExpected [.consularOrOfficial, .semiOfficial, .nonGovernmental]
    (conclusion := "外国在澳机构按性质分为领事和其他官方机构、半官方机构、民间机构三类。")

@[legal_model] def art142MissionKindsMap : LegalModel.EnumerationMapping art142MissionKinds :=
  art142MissionKinds.mapAtoms [
    ("领事机构和其他官方机构", .consularOrOfficial),
    ("半官方机构", .semiOfficial),
    ("民间机构", .nonGovernmental)
  ]

/-- 第 142 条外国在澳设机构合法性核定事实。 -/
@[legal_model] structure Art142MissionFacts where
  stateTier : Art142DiplomaticTier
  missionKind : Art142ForeignMissionKind
  centralGovApproved : FactStatus
  deriving DecidableEq, Repr

/-- 第 142 条：尚未获中国承认的国家在澳只能设民间机构（领事/官方/半官方一律禁止）；
其余国家设立领事、官方或半官方机构均须经中央人民政府批准。 -/
@[legal_model] def art142ForeignMissionPermitted : LegalModel (Art142MissionFacts → FactStatus) :=
  art142DiplomaticTiers.withExpected
    (fun f =>
      match f.stateTier, f.missionKind with
      | .unrecognizedState, .nonGovernmental => .established
      | .unrecognizedState, .consularOrOfficial | .unrecognizedState, .semiOfficial => .negated
      | _, .nonGovernmental => .established
      | _, .consularOrOfficial | _, .semiOfficial => f.centralGovApproved)
    (conclusion := "未获承认国家不得在澳设立领事、官方或半官方机构，仅可设民间机构；其他国家在澳设立领事、官方或半官方机构均须经中央人民政府批准。")

theorem art142_unrecognized_state_restricted_to_ngo (f : Art142MissionFacts) (c : FactStatus) :
    art142ForeignMissionPermitted.expected f =
      (match f.stateTier, f.missionKind with
       | .unrecognizedState, .nonGovernmental => .established
       | .unrecognizedState, .consularOrOfficial | .unrecognizedState, .semiOfficial => .negated
       | _, .nonGovernmental => .established
       | _, .consularOrOfficial | _, .semiOfficial => f.centralGovApproved) ∧
    art142ForeignMissionPermitted.expected ⟨.unrecognizedState, .consularOrOfficial, c⟩ = .negated ∧
    art142ForeignMissionPermitted.expected ⟨.unrecognizedState, .semiOfficial, c⟩ = .negated ∧
    art142ForeignMissionPermitted.expected ⟨.unrecognizedState, .nonGovernmental, c⟩ = .established ∧
    art142ForeignMissionPermitted.expected ⟨.formalDiplomaticTies, .consularOrOfficial, .negated⟩ = .negated ∧
    art142ForeignMissionPermitted.expected ⟨.recognizedNoFormalTie, .semiOfficial, c⟩ = c := by
  refine ⟨rfl, ?_, ?_, ?_, by decide, rfl⟩ <;> cases c <;> decide

/-! ## 第 143 条：基本法解释权、终审法院强制提请释法与此前判决不受影响 -/

/-- 第 143 条基本法解释程序与效力核定事实。
- `beforeFinalUnappealableJudgment`：当前是否仍处于作出不可上诉终局判决之前（仅刻画当前是否仍有判决前待行提请窗口）；
- `cfaReferredBeforeFinalJudgment`：终审法院是否已在作出不可上诉终局判决前按时提请全国人大常委会释法；
- `cfaBelatedReferralAfterFinalJudgment`：终审法院是否在作出终局判决后才补行提请（事后补提不得冒作判决前及时履责）。 -/
@[legal_model] structure Art143InterpretationFacts where
  isAutonomyClause : FactStatus
  isCentralAffairsOrCentralSarClause : FactStatus
  interpretationAffectsJudgment : FactStatus
  beforeFinalUnappealableJudgment : FactStatus
  cfaReferredBeforeFinalJudgment : FactStatus
  cfaBelatedReferralAfterFinalJudgment : FactStatus
  npcscConsultedBasicLawCommittee : FactStatus
  judgmentRenderedBeforeNpcscInterp : FactStatus
  deriving DecidableEq, Repr

/-- 第 143 条评估结果：
- `mandatoryCfaReferralTriggered`：当前阶段是否仍处于终局判决前的强制提请触发窗口；
- `referralCompliance`：历史上满足实体提请条件时，终审法院是否已在终局判决前按时履责提请（与当前是否已作终局判决分立；判决后未提请或仅事后补提均为 `.negated`，是否按时提请缺证为 `.undetermined`）；
- `npcscProcedureCompliant`：常委会释法前是否征询澳门基本法委员会；
- `priorJudgmentAffected`：此前作出的判决是否受随后释法影响。 -/
@[legal_model] structure Art143Outcome where
  mandatoryCfaReferralTriggered : FactStatus
  referralCompliance : FactStatus
  npcscProcedureCompliant : FactStatus
  priorJudgmentAffected : FactStatus
  deriving DecidableEq, Repr

/-- 第 143 条：解释权属全国人大常委会（释法前须征询澳门基本法委员会）；
授权澳门法院自行解释自治范围条款；审理中涉及中央管理事务或中央与澳门关系条款且影响判决的，
作出不可上诉终局判决前须由终审法院提请全国人大常委会解释；此前作出的判决不受影响。 -/
@[legal_model] def art143BasicLawInterpretation :
    LegalModel (Art143InterpretationFacts → Art143Outcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 143) "3" "澳门特别行政区法院在审理案件时对本法的其他条款也可解释。但如澳门特别行政区法院在审理案件时需要对本法关于中央人民政府管理的事务或中央和澳门特别行政区关系的条款进行解释，而该条款的解释又影响到案件的判决，在对该案件作出不可上诉的终局判决前，应由澳门特别行政区终审法院提请全国人民代表大会常务委员会对有关条款作出解释。如全国人民代表大会常务委员会作出解释，澳门特别行政区法院在引用该条款时，应以全国人民代表大会常务委员会的解释为准。但在此以前作出的判决不受影响。")
    "第143条建立“常委会最终解释权 + 澳门法院自治条款自行解释 + 终审法院涉中央/中央与特区关系条款且影响判决之终局前强制提请 + 此前判决不受影响 + 释法前征询基本法委员会”完整架构。"
    "区分当前阶段触发（`mandatoryCfaReferralTriggered` 须仍处终局判决前）与历史履责合规（`referralCompliance` 仅按实体三要件与终局前是否按时提请判断）：满足实体提请条件而未在终局判决前提请者，即使终局判决已作或事后补提，其 `referralCompliance` 仍为 `.negated`；此前判决不受随后释法影响亦不补救漏提请。"
    (fun f =>
      let substantivelyRequired := FactStatus.all [
        FactStatus.not f.isAutonomyClause,
        f.isCentralAffairsOrCentralSarClause,
        f.interpretationAffectsJudgment
      ]
      let trigger := FactStatus.and substantivelyRequired f.beforeFinalUnappealableJudgment
      let refOk := whenStatus substantivelyRequired f.cfaReferredBeforeFinalJudgment .established
      let priorAffected := whenStatus f.judgmentRenderedBeforeNpcscInterp .negated .undetermined
      { mandatoryCfaReferralTriggered := trigger
        referralCompliance := refOk
        npcscProcedureCompliant := f.npcscConsultedBasicLawCommittee
        priorJudgmentAffected := priorAffected })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 143) "1" "本法的解释权属于全国人民代表大会常务委员会。") "第143条第1款明定解释权归属。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 143) "2" "全国人民代表大会常务委员会授权澳门特别行政区法院在审理案件时对本法关于澳门特别行政区自治范围内的条款自行解释。")
        "第143条第2款授权自行解释自治条款。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 143) "4" "全国人民代表大会常务委员会在对本法进行解释前，征询其所属的澳门特别行政区基本法委员会的意见。")
        "第143条第4款规定释法前必征询基本法委员会。"
    ])

/-- 第 143 条终局前后强制提请、事后漏提/补提与此前判决不受影响核心边界定理：
1. 终局判决前满足实体条件且未提请时，当前触发确立且履责合规否定；
2. 固定终局判决已作（`beforeFinalUnappealableJudgment = .negated`）且满足实体三要件时，当前触发为 `.negated`，
   而 `referralCompliance` 对“判决前及时提请”“判决前未提请”“是否及时提请缺证”“判决后补提（判决前未提）”四情形
   分别精确输出 `.established`、`.negated`、`.undetermined`、`.negated`（补提不得冒作及时，此前判决不受影响亦不补救漏提请）。 -/
theorem art143_mandatory_referral_and_prior_judgment_protection :
    -- 判决前未提请
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .established, .negated, .negated, .established, .established⟩).mandatoryCfaReferralTriggered = .established ∧
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .established, .negated, .negated, .established, .established⟩).referralCompliance = .negated ∧
    -- 固定终局已作：判决前及时提请 → 触发否、履责是
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .negated, .established, .negated, .established, .established⟩).mandatoryCfaReferralTriggered = .negated ∧
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .negated, .established, .negated, .established, .established⟩).referralCompliance = .established ∧
    -- 固定终局已作：从未提请 → 触发否、履责否（此前判决不受影响亦不补救漏提请）
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .negated, .negated, .negated, .established, .established⟩).mandatoryCfaReferralTriggered = .negated ∧
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .negated, .negated, .negated, .established, .established⟩).referralCompliance = .negated ∧
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .negated, .negated, .negated, .established, .established⟩).priorJudgmentAffected = .negated ∧
    -- 固定终局已作：是否及时提请缺证 → 触发否、履责待
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .negated, .undetermined, .negated, .established, .established⟩).referralCompliance = .undetermined ∧
    -- 固定终局已作：判决后补提（判决前未提）→ 补提不得冒作及时，履责仍否
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, .negated, .negated, .established, .established, .established⟩).referralCompliance = .negated ∧
    -- 自治条款无需提请
    (art143BasicLawInterpretation.expected
      ⟨.established, .negated, .established, .established, .negated, .negated, .established, .negated⟩).mandatoryCfaReferralTriggered = .negated ∧
    (art143BasicLawInterpretation.expected
      ⟨.established, .negated, .established, .established, .negated, .negated, .established, .negated⟩).referralCompliance = .established := by
  decide

/-- 第 143 条四输出全称刻画与三态未决传播定理（严格分离当前阶段触发 `mandatoryCfaReferralTriggered` 与历史按时履责 `referralCompliance`，
并证明无论 `beforeFinalUnappealableJudgment` 与 `cfaBelatedReferralAfterFinalJudgment` 取何值，实体应提请而终局前未提请者履责必否定）。 -/
theorem art143_full_outcome_universal (f : Art143InterpretationFacts) :
    let out := art143BasicLawInterpretation.expected f
    let substReq := FactStatus.all [FactStatus.not f.isAutonomyClause,
      f.isCentralAffairsOrCentralSarClause, f.interpretationAffectsJudgment]
    let trig := FactStatus.and substReq f.beforeFinalUnappealableJudgment
    out.mandatoryCfaReferralTriggered = trig ∧
    out.referralCompliance = whenStatus substReq f.cfaReferredBeforeFinalJudgment .established ∧
    out.npcscProcedureCompliant = f.npcscConsultedBasicLawCommittee ∧
    out.priorJudgmentAffected = whenStatus f.judgmentRenderedBeforeNpcscInterp .negated .undetermined ∧
    (art143BasicLawInterpretation.expected
      ⟨.negated, .established, .established, f.beforeFinalUnappealableJudgment,
        f.cfaReferredBeforeFinalJudgment, f.cfaBelatedReferralAfterFinalJudgment,
        f.npcscConsultedBasicLawCommittee, f.judgmentRenderedBeforeNpcscInterp⟩).referralCompliance =
      f.cfaReferredBeforeFinalJudgment ∧
    (art143BasicLawInterpretation.expected
      ⟨.negated, .undetermined, .established, .established, f.cfaReferredBeforeFinalJudgment,
        f.cfaBelatedReferralAfterFinalJudgment, .undetermined, .undetermined⟩) =
      ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 第 144 条：基本法修改权、三类提案主体、澳门特区三重同意门槛与基本方针政策红线 -/

/-- 第 144 条第 2 款明列的三类基本法修改提案主体。 -/
@[legal_model, legal_non_action] inductive Art144AmendmentProposer where
  | npcsc        -- 全国人民代表大会常务委员会
  | stateCouncil -- 国务院
  | macaoSar     -- 澳门特别行政区
  deriving DecidableEq, Repr

@[legal_model] def art144AmendmentProposers : LegalModel (List Art144AmendmentProposer) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 144) "2" "本法的修改提案权属于全国人民代表大会常务委员会、国务院和澳门特别行政区。澳门特别行政区的修改议案，须经澳门特别行政区的全国人民代表大会代表三分之二多数、澳门特别行政区立法会全体议员三分之二多数和澳门特别行政区行政长官同意后，交由澳门特别行政区出席全国人民代表大会的代表团向全国人民代表大会提出。")
    "第144条将修改权专属全国人大，修改提案权限定于全国人大常委会、国务院和澳门特区三主体；澳门特区提案须过三重同意门槛并交澳门全国人大代表团提出；列入议程前须基本法委员会研究，且不得抵触国家对澳既定基本方针政策。"
    "2/3 基准口径与第54条一致采用含本数 `atLeastTwoThirds`（12名澳门全国人大代表需≥8名、33席立法会需≥22名）。"
    [.npcsc, .stateCouncil, .macaoSar]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 144) "1" "本法的修改权属于全国人民代表大会。") "第144条第1款明定修改权专属全国人大。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 144) "3" "本法的修改议案在列入全国人民代表大会的议程前，先由澳门特别行政区基本法委员会研究并提出意见。")
        "第144条第3款规定列入议程前基本法委员会研究前置。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 144) "4" "本法的任何修改，均不得同中华人民共和国对澳门既定的基本方针政策相抵触。")
        "第144条第4款确立不可抵触既定基本方针政策实体红线。"
    ])

@[legal_model] def art144AmendmentProposersMap : LegalModel.EnumerationMapping art144AmendmentProposers :=
  art144AmendmentProposers.mapAtoms [
    ("全国人民代表大会常务委员会", .npcsc),
    ("国务院", .stateCouncil),
    ("澳门特别行政区", .macaoSar)
  ]

@[legal_model, legal_organization_use] def art144AmendmentProposersOrgRefs :
    OrganizationReferences art144AmendmentProposersMap :=
  art144AmendmentProposersMap.orgRefs fun
    | .npcsc => some (.organization npcscOrgId)
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .macaoSar => none

/-- 第 144 条基本法修改提案及实质合宪性核定事实。 -/
@[legal_model] structure Art144AmendmentFacts where
  proposer : Art144AmendmentProposer
  macaoNpcDeputiesTotal : Nat
  macaoNpcDeputiesYes : Nat
  laTotalMembers : Nat
  laYesVotes : Nat
  ceConsented : FactStatus
  submittedViaMacaoNpcDelegation : FactStatus
  studiedByBasicLawCommitteeBeforeAgenda : FactStatus
  conflictsWithEstablishedBasicPolicies : FactStatus
  decidedByNpc : FactStatus
  deriving DecidableEq, Repr

/-- 第 144 条：综合核验提案程序、基本法委员会前置研究、全国人大决定权及不抵触国家对澳既定基本方针政策红线。 -/
@[legal_model] def art144AmendmentValid : LegalModel (Art144AmendmentFacts → FactStatus) :=
  art144AmendmentProposers.withExpected
    (fun f =>
      let proposerOk : FactStatus :=
        match f.proposer with
        | .npcsc | .stateCouncil => .established
        | .macaoSar =>
          if f.macaoNpcDeputiesTotal = 0 || f.macaoNpcDeputiesYes > f.macaoNpcDeputiesTotal ||
             f.laTotalMembers = 0 || f.laYesVotes > f.laTotalMembers then
            .undetermined
          else
            FactStatus.all [
              FactStatus.ofBool (atLeastTwoThirds.meets f.macaoNpcDeputiesYes f.macaoNpcDeputiesTotal),
              FactStatus.ofBool (atLeastTwoThirds.meets f.laYesVotes f.laTotalMembers),
              f.ceConsented,
              f.submittedViaMacaoNpcDelegation
            ]
      FactStatus.all [
        proposerOk,
        f.studiedByBasicLawCommitteeBeforeAgenda,
        FactStatus.not f.conflictsWithEstablishedBasicPolicies,
        f.decidedByNpc
      ])
    (conclusion := "澳门特区修改议案须同时通过澳门全国人大代表2/3、立法会全体议员2/3及行政长官同意并经澳门代表团提交；一切修改议案均须经基本法委员会研究、由全国人大行使修改权且不得抵触对澳既定基本方针政策。")

theorem art144_macao_triple_consent_and_basic_policy_red_line (f : Art144AmendmentFacts) :
    let proposerOk : FactStatus :=
      match f.proposer with
      | .npcsc | .stateCouncil => .established
      | .macaoSar =>
        if f.macaoNpcDeputiesTotal = 0 || f.macaoNpcDeputiesYes > f.macaoNpcDeputiesTotal ||
           f.laTotalMembers = 0 || f.laYesVotes > f.laTotalMembers then .undetermined
        else FactStatus.all [
          FactStatus.ofBool (atLeastTwoThirds.meets f.macaoNpcDeputiesYes f.macaoNpcDeputiesTotal),
          FactStatus.ofBool (atLeastTwoThirds.meets f.laYesVotes f.laTotalMembers),
          f.ceConsented, f.submittedViaMacaoNpcDelegation]
    (art144AmendmentValid.expected f = .established ↔
      proposerOk = .established ∧ f.studiedByBasicLawCommitteeBeforeAgenda = .established ∧
      f.conflictsWithEstablishedBasicPolicies = .negated ∧ f.decidedByNpc = .established) ∧
    (art144AmendmentValid.expected f = .negated ↔
      proposerOk = .negated ∨ f.studiedByBasicLawCommitteeBeforeAgenda = .negated ∨
      f.conflictsWithEstablishedBasicPolicies = .established ∨ f.decidedByNpc = .negated) ∧
    art144AmendmentValid.expected ⟨.macaoSar, 12, 8, 33, 22, .established, .established, .established, .negated, .established⟩ = .established ∧
    art144AmendmentValid.expected ⟨.macaoSar, 12, 7, 33, 22, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art144AmendmentValid.expected ⟨.macaoSar, 12, 8, 33, 21, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art144AmendmentValid.expected ⟨.macaoSar, 12, 8, 33, 22, .negated, .established, .established, .negated, .established⟩ = .negated ∧
    art144AmendmentValid.expected ⟨.npcsc, 0, 0, 0, 0, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art144AmendmentValid.expected ⟨.stateCouncil, 0, 0, 0, 0, .negated, .negated, .established, .negated, .established⟩ = .established := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · simp only [art144AmendmentValid, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_eq_established_iff]
  · simp only [art144AmendmentValid, LegalModel.withExpected, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_eq_negated_iff]

/-! ## 第 145 条：原有法律采用、原有文件契约有效及 `1999-12-19` 原政府契约过渡审查 -/

/-- 第 145 条三层过渡核定事实：原有法律（第 1 款）、原有法律认可的文件证件契约及权利义务（第 2 款），
以及原澳门政府跨 `1999-12-19` 契约（第 3 款）。 -/
@[legal_model] structure Art145TransitionFacts where
  isPreExistingMacaoLaw : FactStatus
  declaredConflictingByNpcscAtEstablishment : FactStatus
  laterFoundConflictingAndNotAmended : FactStatus
  validUnderPriorLawDocumentOrRight : FactStatus
  documentOrRightConflictsBasicLaw : FactStatus
  contractSignedByPrevMacaoGov : FactStatus
  contractExpiryDate : Ymd
  publiclyDeclaredInconsistentWithJointDecl : FactStatus
  reexaminedAndApprovedBySarGov : FactStatus
  deriving DecidableEq, Repr

/-- 第 145 条三层评估结果：原有法律采用与有效（第 1 款）、原有文件证件契约及权利义务继续有效受保护（第 2 款），
以及原澳门政府跨 `1999-12-19` 契约继续有效（第 3 款）。 -/
@[legal_model] structure Art145Outcome where
  preExistingLawAdoptedAndValid : FactStatus
  priorDocumentOrRightProtected : FactStatus
  prevGovContractContinuesValid : FactStatus
  deriving DecidableEq, Repr

/-- 第 145 条：成立时原有法律除全国人大常委会宣布抵触者外采用为特区法律；
根据澳门原有法律取得效力的文件、证件、契约及其所包含的权利和义务，在不抵触本法的前提下继续有效并受承认和保护；
原澳门政府所签有效期超过 `1999-12-19`（`macaoPreHandoverCutoff.lt contractExpiryDate`）的契约继续有效，
但经中央人民政府授权机构已公开宣布不符合中葡联合声明过渡期安排而须经特区政府重新审查者，须通过重审方继续有效。 -/
@[legal_model] def art145TransitionContinuity :
    LegalModel (Art145TransitionFacts → Art145Outcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 145) "3" "原澳门政府所签订的有效期超过一九九九年十二月十九日的契约，除中央人民政府授权的机构已公开宣布为不符合中葡联合声明关于过渡时期安排的规定，须经澳门特别行政区政府重新审查者外，继续有效。")
    "第145条确立三层过渡延续：（1）原有法律除常委会宣布抵触外采用，日后发现抵触可依法修改或停止生效；（2）根据澳门原有法律取得效力的文件、证件、契约及权利义务，在不抵触本法前提下继续有效受承认保护；（3）原澳门政府所签有效期严格超过1999-12-19的契约原则继续有效，唯公开宣布不符中葡联合声明过渡期安排者须经特区政府重审。"
    "三款分别独立输出；第3款以精确公历日 1999-12-19 作为有效期跨越分界，无效日期返回 `.undetermined`。"
    (fun f =>
      let lawOk := FactStatus.all [
        f.isPreExistingMacaoLaw,
        FactStatus.not f.declaredConflictingByNpcscAtEstablishment,
        FactStatus.not f.laterFoundConflictingAndNotAmended
      ]
      let docRightOk := unlessException f.validUnderPriorLawDocumentOrRight f.documentOrRightConflictsBasicLaw
      let contractOk : FactStatus :=
        if !f.contractExpiryDate.valid then .undetermined
        else
          let extendsBeyond := FactStatus.ofBool (macaoPreHandoverCutoff.lt f.contractExpiryDate)
          whenStatus (FactStatus.and f.contractSignedByPrevMacaoGov extendsBeyond)
            (whenStatus f.publiclyDeclaredInconsistentWithJointDecl f.reexaminedAndApprovedBySarGov .established)
            .undetermined
      { preExistingLawAdoptedAndValid := lawOk
        priorDocumentOrRightProtected := docRightOk
        prevGovContractContinuesValid := contractOk })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 145) "1" "澳门特别行政区成立时，澳门原有法律除由全国人民代表大会常务委员会宣布为同本法抵触者外，采用为澳门特别行政区法律，如以后发现有的法律与本法抵触，可依照本法规定和法定程序修改或停止生效。")
        "第145条第1款规定原有法律采用与抵触处理。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 145) "2" "根据澳门原有法律取得效力的文件、证件、契约及其所包含的权利和义务，在不抵触本法的前提下继续有效，受澳门特别行政区的承认和保护。")
        "第145条第2款规定原有文件证件契约继续有效。"
    ])

theorem art145_transition_and_1999_12_19_contract_boundary :
    (art145TransitionContinuity.expected
      ⟨.established, .negated, .negated, .established, .negated, .established, ⟨1999, 12, 20⟩, .negated, .negated⟩).preExistingLawAdoptedAndValid = .established ∧
    (art145TransitionContinuity.expected
      ⟨.established, .established, .negated, .established, .negated, .established, ⟨1999, 12, 20⟩, .negated, .negated⟩).preExistingLawAdoptedAndValid = .negated ∧
    (art145TransitionContinuity.expected
      ⟨.established, .negated, .negated, .established, .negated, .established, ⟨1999, 12, 20⟩, .negated, .negated⟩).priorDocumentOrRightProtected = .established ∧
    (art145TransitionContinuity.expected
      ⟨.established, .negated, .negated, .established, .established, .established, ⟨1999, 12, 20⟩, .negated, .negated⟩).priorDocumentOrRightProtected = .negated ∧
    (art145TransitionContinuity.expected
      ⟨.established, .negated, .negated, .established, .negated, .established, ⟨1999, 12, 20⟩, .negated, .negated⟩).prevGovContractContinuesValid = .established ∧
    (art145TransitionContinuity.expected
      ⟨.established, .negated, .negated, .established, .negated, .established, ⟨1999, 12, 20⟩, .established, .negated⟩).prevGovContractContinuesValid = .negated ∧
    (art145TransitionContinuity.expected
      ⟨.established, .negated, .negated, .established, .negated, .established, ⟨1999, 12, 19⟩, .negated, .negated⟩).prevGovContractContinuesValid = .undetermined := by
  decide

/-- 第 145 条三输出全称刻画与三态未决/无效日期传播定理（锁定原法、原有文件证件契约权利义务与原政府跨期契约全分支）。 -/
theorem art145_full_outcome_universal (f : Art145TransitionFacts) :
    let out := art145TransitionContinuity.expected f
    out.preExistingLawAdoptedAndValid = FactStatus.all [f.isPreExistingMacaoLaw,
      FactStatus.not f.declaredConflictingByNpcscAtEstablishment,
      FactStatus.not f.laterFoundConflictingAndNotAmended] ∧
    out.priorDocumentOrRightProtected =
      unlessException f.validUnderPriorLawDocumentOrRight f.documentOrRightConflictsBasicLaw ∧
    (f.contractExpiryDate.valid = false → out.prevGovContractContinuesValid = .undetermined) ∧
    (f.contractExpiryDate.valid = true →
      out.prevGovContractContinuesValid =
        whenStatus (FactStatus.and f.contractSignedByPrevMacaoGov
            (FactStatus.ofBool (macaoPreHandoverCutoff.lt f.contractExpiryDate)))
          (whenStatus f.publiclyDeclaredInconsistentWithJointDecl f.reexaminedAndApprovedBySarGov .established)
          .undetermined) ∧
    (art145TransitionContinuity.expected
      ⟨.established, .undetermined, .negated, .established, .undetermined,
       .established, ⟨1999, 12, 20⟩, .undetermined, f.reexaminedAndApprovedBySarGov⟩) =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · intro hinv
    simp [art145TransitionContinuity, LegalModel.literal, hinv]
  · intro hval
    simp [art145TransitionContinuity, LegalModel.literal, hval]

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.ExternalAffairsAndInterpretation
