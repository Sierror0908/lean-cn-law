import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国国际刑事司法协助法》总则、机关架构与请求提出处理（第 1 至 3、5 至 12、17 至 19 条）

法源：《中华人民共和国国际刑事司法协助法》，2018 年 10 月 26 日通过并公布施行（`cn_09_010`，`2018-10-26` 版）。
对应全国骨架 `CnLawNational.S.Procedural.S010` 的 `s_1` 至 `s_3`、`s_5` 至 `s_12`、`s_17` 至 `s_19`。

本文件覆盖第一章总则（不含已由既有 `IncomingRequests` 建模的第 4 条）与第二章请求提出、接收和处理的
其余全部 14 个未覆盖条文：
- 第 1 至 3 条：立法宗旨、七类国际刑事司法协助法定外延、法律适用层级及不违反中国法律基本原则前提下的条约/协商办理规则；
- 第 5、6 条：对外联系机关（司法部等）与无条约外交途径兜底、主管机关（国家监委、最高法、最高检、公安部、国家安全部，及移管被判刑人案件中的司法部）与办案机关职责分立；
- 第 7、8 条：国家经费保障与费用承担的“条约优先 → 平等互惠协商”规则；
- 第 9 至 12 条：向外国请求三步审核报送链、请求书内容三层规则与中文+被请求国官方文字双语要求、附条件承诺职权分置（外交部 / 被请求国明示认可的对外联系机关 / 最高检限制追诉 / 最高法量刑）及约束力、外国结果转交与诉讼结果通报转交；
- 第 17 至 19 条：办案机关依法执行及个人信息与权益保护、严格用途限定（证据用于他案须经主管机关同意）、执行结果转告与涉及对中国公民提起刑事诉讼时必须同步通知外交部的强制义务。
-/

namespace CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.IntlAssistanceGeneralAndOutbound

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三值析取成立的纯逻辑刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的纯逻辑刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取为否定的纯逻辑刻画"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为否定的纯逻辑刻画"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 第 1、2、3 条：立法宗旨、协助范围七类事项与法律适用 -/

@[legal_model, legal_non_action] inductive AssistanceAim where
  | normalConduct
  | internationalJudicialCooperation
  | punishCrimeEffectively
  | protectLawfulRights
  | safeguardNationalAndSocialOrder
  deriving DecidableEq, Repr

@[legal_model] def assistanceAims : LegalModel (List AssistanceAim) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 1 "1"
       "为了保障国际刑事司法协助的正常进行，加强刑事司法领域的国际合作，有效惩治犯罪，保护个人和组织的合法权益，维护国家利益和社会秩序，制定本法。"
     methods := [.literal]
     conclusion := "第1条明列五项立法目的。"
     scopeNote := "用于界定全法规范目的，不单独创设具体拒绝或同意义务。" },
   [.normalConduct, .internationalJudicialCooperation, .punishCrimeEffectively,
    .protectLawfulRights, .safeguardNationalAndSocialOrder]⟩

@[legal_model] def assistanceAimsMapping : LegalModel.EnumerationMapping assistanceAims where
  entries := [
    ("保障国际刑事司法协助的正常进行", [.normalConduct]),
    ("加强刑事司法领域的国际合作", [.internationalJudicialCooperation]),
    ("有效惩治犯罪", [.punishCrimeEffectively]),
    ("保护个人和组织的合法权益", [.protectLawfulRights]),
    ("维护国家利益和社会秩序", [.safeguardNationalAndSocialOrder])]

@[legal_model] def assistanceAimRecognized : LegalModel (AssistanceAim → FactStatus) :=
  ⟨{ assistanceAims.reading with
     conclusion := "第1条明列全部五项目标均受本法立法宗旨覆盖。" },
   fun a => FactStatus.ofBool (assistanceAims.expected.contains a)⟩

theorem art1_aims_recognized (a : AssistanceAim) :
    assistanceAimRecognized.expected a = .established := by
  cases a <;> decide

/-- 第 2 条明列的七类国际刑事司法协助事项。 -/
@[legal_model, legal_non_action] inductive AssistanceKind where
  | serviceOfDocuments
  | investigationAndEvidence
  | witnessTestimonyOrAssistance
  | seizureFreezingAttachment
  | confiscationAndRestitution
  | transferOfSentencedPersons
  | otherAssistance
  deriving DecidableEq, Repr

@[legal_model] def assistanceKinds : LegalModel (List AssistanceKind) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 2 "1"
       "本法所称国际刑事司法协助，是指中华人民共和国和外国在刑事案件调查、侦查、起诉、审判和执行等活动中相互提供协助，包括送达文书，调查取证，安排证人作证或者协助调查，查封、扣押、冻结涉案财物，没收、返还违法所得及其他涉案财物，移管被判刑人以及其他协助。"
     methods := [.literal]
     conclusion := "国际刑事司法协助涵盖刑事案件调查、侦查、起诉、审判、执行等活动中的七类法定协助形态（含“其他协助”开放项）。"
     scopeNote := "仅限中华人民共和国与外国之间在刑事案件活动中的相互协助，不包括引渡（另由《引渡法》调整）。" },
   [.serviceOfDocuments, .investigationAndEvidence, .witnessTestimonyOrAssistance,
    .seizureFreezingAttachment, .confiscationAndRestitution,
    .transferOfSentencedPersons, .otherAssistance]⟩

@[legal_model] def assistanceKindsMapping : LegalModel.EnumerationMapping assistanceKinds where
  entries := [
    ("送达文书", [.serviceOfDocuments]),
    ("调查取证", [.investigationAndEvidence]),
    ("安排证人作证或者协助调查", [.witnessTestimonyOrAssistance]),
    ("查封、扣押、冻结涉案财物", [.seizureFreezingAttachment]),
    ("没收、返还违法所得及其他涉案财物", [.confiscationAndRestitution]),
    ("移管被判刑人", [.transferOfSentencedPersons]),
    ("其他协助", [.otherAssistance])]

@[legal_model] structure Art2ScopeFacts where
  betweenPrcAndForeign : FactStatus
  inCriminalCaseStage : FactStatus
  kind : Option AssistanceKind

@[legal_model] def art2WithinScope : LegalModel (Art2ScopeFacts → FactStatus) :=
  ⟨{ assistanceKinds.reading with
     conclusion := "须满足中国与外国之间、刑事案件诉讼/调查/执行阶段且属于法定协助类别之一。"
     externalFacts := ["是否中国与外国之间、是否处于刑事案件调查/侦查/起诉/审判/执行等活动及协助类别。"] },
   fun f =>
     let kindOk := match f.kind with
       | some k => FactStatus.ofBool (assistanceKinds.expected.contains k)
       | none => .undetermined
     FactStatus.all [f.betweenPrcAndForeign, f.inCriminalCaseStage, kindOk]⟩

theorem art2_scope_iff (f : Art2ScopeFacts) (k : AssistanceKind) (hk : f.kind = some k) :
    art2WithinScope.expected f = .established ↔
      f.betweenPrcAndForeign = .established ∧ f.inCriminalCaseStage = .established := by
  cases k <;>
    simp [art2WithinScope, assistanceKinds, hk, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.ofBool]

/-- 第 3 条法律适用与特别程序协商权限：
第 3 款允许对签署机关、语言文字、办理期限和具体程序按条约或协商办理，但严格受“不违反中华人民共和国法律的基本原则”约束。 -/
@[legal_model] structure Art3ProcedureOverrideFacts where
  isProceduralFlexibilityMatter : FactStatus
  coveredByTreatyOrBilateralAgreement : FactStatus
  violatesPrcBasicPrinciples : FactStatus

@[legal_model] def art3SpecialProcedurePermitted :
    LegalModel (Art3ProcedureOverrideFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 3 "3"
       "对于请求书的签署机关、请求书及所附材料的语言文字、有关办理期限和具体程序等事项，在不违反中华人民共和国法律的基本原则的情况下，可以按照刑事司法协助条约规定或者双方协商办理。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 3 "1"
         "中华人民共和国和外国之间开展刑事司法协助，依照本法进行。",
         .relatedProvision, "第1款确立本法基本适用原则。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 3 "2"
         "执行外国提出的刑事司法协助请求，适用本法、刑事诉讼法及其他相关法律的规定。",
         .relatedProvision, "第2款规定执行外国请求的国内法转致体系。"⟩]
     methods := [.literal]
     conclusion := "签署机关、语言文字、办理期限与具体程序等事项，在不违反中国法律基本原则且有条约规定或双方协商时，可按条约或协商办理。"
     scopeNote := "一旦违反中国法律基本原则，即不得适用第3款特别办理路径。"
     externalFacts := ["是否属第3款程序弹性事项、有无条约或协商安排、是否违反中国法律基本原则。"] },
   fun f =>
     FactStatus.all
       [f.isProceduralFlexibilityMatter,
        f.coveredByTreatyOrBilateralAgreement,
        f.violatesPrcBasicPrinciples.not]⟩

theorem art3_override_iff (f : Art3ProcedureOverrideFacts) :
    art3SpecialProcedurePermitted.expected f = .established ↔
      f.isProceduralFlexibilityMatter = .established ∧
      f.coveredByTreatyOrBilateralAgreement = .established ∧
      f.violatesPrcBasicPrinciples = .negated := by
  simp [art3SpecialProcedurePermitted, FactStatus.all, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-! ## 第 5、6 条：对外联系机关、无条约外交途径与主管机关/办案机关职责分立 -/

@[legal_model, legal_non_action] inductive ContactChannel where
  | liaisonOrgan
  | diplomaticChannel
  deriving DecidableEq, Repr

@[legal_model] def contactChannels : LegalModel (List ContactChannel) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 5 "1"
       "中华人民共和国和外国之间开展刑事司法协助，通过对外联系机关联系。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 5 "2"
         "中华人民共和国司法部等对外联系机关负责提出、接收和转递刑事司法协助请求，处理其他与国际刑事司法协助相关的事务。",
         .relatedProvision, "第2款列明司法部等对外联系机关职责。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 5 "3"
         "中华人民共和国和外国之间没有刑事司法协助条约的，通过外交途径联系。",
         .relatedProvision, "第3款规定无条约时通过外交途径联系。"⟩]
     methods := [.literal]
     conclusion := "有刑事司法协助条约时通过对外联系机关联系；没有刑事司法协助条约时通过外交途径联系。"
     scopeNote := "条约是否存在未核定时返回 none。" },
   [.liaisonOrgan, .diplomaticChannel]⟩

@[legal_model] def contactChannelsMapping : LegalModel.EnumerationMapping contactChannels where
  entries := [
    ("通过对外联系机关联系", [.liaisonOrgan]),
    ("通过外交途径联系", [.diplomaticChannel])]

@[legal_model] def art5SelectChannel : LegalModel (FactStatus → Option ContactChannel) :=
  ⟨{ contactChannels.reading with
     conclusion := "有条约走对外联系机关，无条约走外交途径，条约状态未知保持未决。"
     externalFacts := ["中国与该外国之间是否存在刑事司法协助条约。"] },
   fun hasTreaty =>
     match hasTreaty with
     | .established => some .liaisonOrgan
     | .negated => some .diplomaticChannel
     | .undetermined => none⟩

theorem art5_channel_iff (hasTreaty : FactStatus) :
    (art5SelectChannel.expected hasTreaty = some .liaisonOrgan ↔ hasTreaty = .established) ∧
    (art5SelectChannel.expected hasTreaty = some .diplomaticChannel ↔ hasTreaty = .negated) ∧
    (art5SelectChannel.expected hasTreaty = none ↔ hasTreaty = .undetermined) := by
  cases hasTreaty <;> decide

/-- 第 6 条明列的主管机关（含移管被判刑人案件中按职责承担主管机关职责的司法部）。 -/
@[legal_model, legal_non_action] inductive CompetentOrgan where
  | nationalSupervisionCommission
  | supremePeopleCourt
  | supremePeopleProcuratorate
  | ministryOfPublicSecurity
  | ministryOfStateSecurity
  | ministryOfJusticeTransferOnly
  deriving DecidableEq, Repr

@[legal_model] def competentOrgans : LegalModel (List CompetentOrgan) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 6 "1"
       "国家监察委员会、最高人民法院、最高人民检察院、公安部、国家安全部等部门是开展国际刑事司法协助的主管机关,按照职责分工,审核向外国提出的刑事司法协助请求,审查处理对外联系机关转递的外国提出的刑事司法协助请求,承担其他与国际刑事司法协助相关的工作。在移管被判刑人案件中，司法部按照职责分工，承担相应的主管机关职责。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 6 "2"
         "办理刑事司法协助相关案件的机关是国际刑事司法协助的办案机关,负责向所属主管机关提交需要向外国提出的刑事司法协助请求、执行所属主管机关交办的外国提出的刑事司法协助请求。",
         .relatedProvision, "第2款界定办案机关的提交与执行职责。"⟩]
     methods := [.literal]
     conclusion := "国家监委、最高法、最高检、公安部、国家安全部是一般主管机关；司法部在移管被判刑人案件中按职责分工承担相应主管机关职责。"
     scopeNote := "国家监委、最高法、最高检关联宪法既有组织身份；“等部门”留有开放空间，不排斥依法另有指定的主管机关。" },
   [.nationalSupervisionCommission, .supremePeopleCourt, .supremePeopleProcuratorate,
    .ministryOfPublicSecurity, .ministryOfStateSecurity, .ministryOfJusticeTransferOnly]⟩

@[legal_model] def competentOrgansMapping : LegalModel.EnumerationMapping competentOrgans where
  entries := [
    ("国家监察委员会", [.nationalSupervisionCommission]),
    ("最高人民法院", [.supremePeopleCourt]),
    ("最高人民检察院", [.supremePeopleProcuratorate]),
    ("公安部", [.ministryOfPublicSecurity]),
    ("国家安全部", [.ministryOfStateSecurity]),
    ("司法部", [.ministryOfJusticeTransferOnly])]

@[legal_model, legal_organization_use] def competentOrgansOrgRef :
    OrganizationReferences competentOrgansMapping :=
  ⟨fun
    | .nationalSupervisionCommission => some (.organization nationalSupervisionCommissionOrgId)
    | .supremePeopleCourt => some (.organization supremeCourtOrgId)
    | .supremePeopleProcuratorate => some (.organization supremeProcuratorateOrgId)
    | .ministryOfPublicSecurity => none
    | .ministryOfStateSecurity => none
    | .ministryOfJusticeTransferOnly => none⟩

/-- 第 6 条主管机关适用范围校验：司法部仅在移管被判刑人案件中依第 6 条第 1 款后句担任主管机关。 -/
@[legal_model] def art6CompetentForCase :
    LegalModel (CompetentOrgan → FactStatus → FactStatus) :=
  ⟨{ competentOrgans.reading with
     conclusion := "五家一般主管机关覆盖常规刑事司法协助（仍受各自职责分工约束），司法部仅在移管被判刑人案件中承担相应主管机关职责。"
     externalFacts := ["案件是否属于移管被判刑人案件。"] },
   fun organ isSentencedPersonTransfer =>
     match organ with
     | .ministryOfJusticeTransferOnly => isSentencedPersonTransfer
     | _ => .established⟩

theorem art6_moj_competence_restricted_to_transfer (t : FactStatus) :
    art6CompetentForCase.expected .ministryOfJusticeTransferOnly t = t ∧
    art6CompetentForCase.expected .nationalSupervisionCommission t = .established ∧
    art6CompetentForCase.expected .supremePeopleCourt t = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem art6_competent_for_case_complete (o : CompetentOrgan) (t : FactStatus) :
    art6CompetentForCase.expected o t =
      if o = .ministryOfJusticeTransferOnly then t else .established := by
  cases o <;> rfl

/-! ## 第 7、8 条：国家经费保障与费用承担规则 -/

/-- 第 7 条：国家保障开展国际刑事司法协助所需经费。 -/
@[legal_model] def art7StateFundingGuaranteed : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 7 "1"
       "国家保障开展国际刑事司法协助所需经费。"
     methods := [.literal]
     conclusion := "确属开展国际刑事司法协助所需经费的，受国家保障义务覆盖。"
     scopeNote := "具体预算拨付标准由财政制度另行核定。"
     externalFacts := ["该项支出是否属于开展国际刑事司法协助所需经费。"] },
   fun isRequiredExpense => isRequiredExpense⟩

theorem art7_funding_iff (e : FactStatus) :
    art7StateFundingGuaranteed.expected e = .established ↔ e = .established := Iff.rfl

@[legal_model, legal_non_action] inductive CostAllocationMode where
  | byTreaty
  | byEqualityReciprocityConsultation
  deriving DecidableEq, Repr

@[legal_model] def costAllocationModes : LegalModel (List CostAllocationMode) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 8 "1"
       "中华人民共和国和外国相互执行刑事司法协助请求产生的费用，有条约规定的，按照条约承担；没有条约或者条约没有规定的，按照平等互惠原则通过协商解决。"
     methods := [.literal]
     conclusion := "相互执行请求费用优先按条约承担，无条约或条约未规定时按平等互惠原则协商解决。"
     scopeNote := "条约是否有规定未核定时返回 none。" },
   [.byTreaty, .byEqualityReciprocityConsultation]⟩

@[legal_model] def costAllocationModesMapping :
    LegalModel.EnumerationMapping costAllocationModes where
  entries := [
    ("按照条约承担", [.byTreaty]),
    ("按照平等互惠原则通过协商解决", [.byEqualityReciprocityConsultation])]

@[legal_model] def art8CostMode : LegalModel (FactStatus → Option CostAllocationMode) :=
  ⟨{ costAllocationModes.reading with
     conclusion := "条约有规定适用条约分担，确认无条约或条约无规定时适用平等互惠协商。"
     externalFacts := ["双方之间是否存在条约且条约对费用承担作出规定。"] },
   fun treatyProvidesCosts =>
     match treatyProvidesCosts with
     | .established => some .byTreaty
     | .negated => some .byEqualityReciprocityConsultation
     | .undetermined => none⟩

theorem art8_cost_mode_iff (t : FactStatus) :
    (art8CostMode.expected t = some .byTreaty ↔ t = .established) ∧
    (art8CostMode.expected t = some .byEqualityReciprocityConsultation ↔ t = .negated) ∧
    (art8CostMode.expected t = none ↔ t = .undetermined) := by
  cases t <;> decide

/-! ## 第 9、10、11、12 条：向外国请求程序、文书语言、附条件承诺职权与结果转交 -/

/-- 第 9 条：向外国请求刑事司法协助的三步审核提交链。 -/
@[legal_model] structure Art9OutboundChainFacts where
  preparedRequestAndMaterials : FactStatus
  approvedByParentCompetentOrgan : FactStatus
  submittedByLiaisonOrgan : FactStatus

@[legal_model] def art9OutboundChainValid : LegalModel (Art9OutboundChainFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 9 "1"
       "办案机关需要向外国请求刑事司法协助的，应当制作刑事司法协助请求书并附相关材料，经所属主管机关审核同意后，由对外联系机关及时向外国提出请求。"
     methods := [.literal]
     conclusion := "向外国提出刑事司法协助请求须依次完成办案机关制作请求书及附件、所属主管机关审核同意、对外联系机关及时对外提出三项环节。"
     scopeNote := "办案机关不得绕过所属主管机关审核或对外联系机关径行对外提出。"
     externalFacts := ["请求书及材料是否完备、所属主管机关是否审核同意、是否由对外联系机关提出。"] },
   fun f =>
     FactStatus.all
       [f.preparedRequestAndMaterials, f.approvedByParentCompetentOrgan, f.submittedByLiaisonOrgan]⟩

theorem art9_outbound_chain_iff (f : Art9OutboundChainFacts) :
    art9OutboundChainValid.expected f = .established ↔
      f.preparedRequestAndMaterials = .established ∧
      f.approvedByParentCompetentOrgan = .established ∧
      f.submittedByLiaisonOrgan = .established := by
  simp [art9OutboundChainValid, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 10 条：对外请求内容三层规则与双语要求（中文制作 + 被请求国官方文字译文）。 -/
@[legal_model] structure Art10OutboundFormFacts where
  treatyPrescribesContent : FactStatus
  compliesWithTreaty : FactStatus
  compliesWithArt13Reference : FactStatus
  specialReqApplies : FactStatus
  violatesBasicPrinciples : FactStatus
  compliesWithSpecialReq : FactStatus
  writtenInChinese : FactStatus
  hasRequestedStateOfficialTranslation : FactStatus

@[legal_model] def art10OutboundFormValid : LegalModel (Art10OutboundFormFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 10 "1"
       "向外国的刑事司法协助请求书，应当依照刑事司法协助条约的规定提出；没有条约或者条约没有规定的，可以参照本法第十三条的规定提出；被请求国有特殊要求的，在不违反中华人民共和国法律的基本原则的情况下，可以按照被请求国的特殊要求提出。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 10 "2"
         "请求书及所附材料应当以中文制作,并附有被请求国官方文字的译文。",
         .relatedProvision, "第2款规定中文制作并附被请求国官方文字译文。"⟩]
     methods := [.literal]
     conclusion := "内容依条约、参照第13条或不违基本原则的被请求国特殊要求确定，且请求书及附件须以中文制作并附被请求国官方文字译文。"
     scopeNote := "按第3条第3款双方另有特别语言安排的另核。"
     externalFacts := ["条约内容规定与合规、参照第13条合规、特殊要求及基本原则、中文文本及被请求国官方文字译文。"] },
   fun f =>
     let contentOk :=
       let base := match f.treatyPrescribesContent with
         | .established => f.compliesWithTreaty
         | .negated => f.compliesWithArt13Reference
         | .undetermined => .undetermined
       let special := FactStatus.all
         [f.specialReqApplies, f.violatesBasicPrinciples.not, f.compliesWithSpecialReq]
       base.or special
     FactStatus.all [contentOk, f.writtenInChinese, f.hasRequestedStateOfficialTranslation]⟩

theorem art10_requires_both_chinese_and_foreign_official_text (f : Art10OutboundFormFacts)
    (hno : f.hasRequestedStateOfficialTranslation = .negated) :
    art10OutboundFormValid.expected f = .negated := by
  simp only [art10OutboundFormValid, hno, FactStatus.all]
  generalize ((match f.treatyPrescribesContent with
    | .established => f.compliesWithTreaty
    | .negated => f.compliesWithArt13Reference
    | .undetermined => .undetermined).or
    (f.specialReqApplies.and
      (f.violatesBasicPrinciples.not.and (f.compliesWithSpecialReq.and .established)))) = c
  cases f.writtenInChinese <;> cases c <;> rfl

theorem art10_outbound_form_complete_iff (f : Art10OutboundFormFacts) :
    art10OutboundFormValid.expected f = .established ↔
      (((f.treatyPrescribesContent = .established ∧ f.compliesWithTreaty = .established) ∨
        (f.treatyPrescribesContent = .negated ∧ f.compliesWithArt13Reference = .established)) ∨
       (f.specialReqApplies = .established ∧
        f.violatesBasicPrinciples = .negated ∧
        f.compliesWithSpecialReq = .established)) ∧
      f.writtenInChinese = .established ∧
      f.hasRequestedStateOfficialTranslation = .established := by
  cases ht : f.treatyPrescribesContent <;>
    simp [art10OutboundFormValid, ht, FactStatus.all, FactStatus.and_eq_established_iff,
      or_eq_established_iff, not_eq_established_iff]

/-- 第 11 条附条件承诺类别与四机关分置（较《引渡法》第 50 条新增被请求国明示认可时的对外联系机关承诺路径）。 -/
@[legal_model, legal_non_action] inductive AssistanceAssuranceKind where
  | generalConditionByMfa
  | generalConditionByAcceptedLiaison
  | prosecutionRestrictionBySpp
  | sentencingBySpc
  deriving DecidableEq, Repr

@[legal_model] def assistanceAssuranceKinds : LegalModel (List AssistanceAssuranceKind) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 11 "1"
       "被请求国就执行刑事司法协助请求提出附加条件,不损害中华人民共和国的主权、安全和社会公共利益的,可以由外交部作出承诺。被请求国明确表示对外联系机关作出的承诺充分有效的,也可以由对外联系机关作出承诺。对于限制追诉的承诺,由最高人民检察院决定;对于量刑的承诺,由最高人民法院决定。"
     methods := [.literal]
     conclusion := "不损害主权、安全和社会公共利益的附加条件可由外交部承诺，被请求国明确表示充分有效时也可由对外联系机关承诺；限制追诉承诺由最高检决定，量刑承诺由最高法决定。"
     scopeNote := "第6条将国家监委列为主管机关，而第11条仅就限制追诉与量刑分别指定最高检与最高法，对监察调查阶段特殊附加条件未单列，模型忠实反映原文不擅自补加。" },
   [.generalConditionByMfa, .generalConditionByAcceptedLiaison,
    .prosecutionRestrictionBySpp, .sentencingBySpc]⟩

@[legal_model] def assistanceAssuranceKindsMapping :
    LegalModel.EnumerationMapping assistanceAssuranceKinds where
  entries := [
    ("可以由外交部作出承诺", [.generalConditionByMfa]),
    ("也可以由对外联系机关作出承诺", [.generalConditionByAcceptedLiaison]),
    ("限制追诉的承诺", [.prosecutionRestrictionBySpp]),
    ("量刑的承诺", [.sentencingBySpc])]

@[legal_model] structure Art11AssuranceFacts where
  kind : AssistanceAssuranceKind
  harmsSovereigntySecurityOrPublicInterest : FactStatus
  requestedStateExplicitlyAcceptsLiaison : FactStatus
  decidingOrgan : Option OrgId

/-- 第 11 条承诺权限与第 2 款约束力输出：`(承诺有效作出, 有关机关追责时受承诺约束)`。 -/
@[legal_model] def art11AssuranceAuthority :
    LegalModel (Art11AssuranceFacts → FactStatus × FactStatus) :=
  ⟨{ assistanceAssuranceKinds.reading with
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 11 "2"
         "在对涉案人员追究刑事责任时,有关机关应当受所作出的承诺的约束。",
         .relatedProvision, "第2款确立所作承诺对追责机关的刚性约束。"⟩]
     conclusion := "各类承诺均须以不损害主权、安全与社会公共利益为前提；对外联系机关作一般承诺须获被请求国明确表示充分有效；限制追诉须最高检决定，量刑须最高法决定。"
     externalFacts := ["承诺类别、是否损害三项核心利益、被请求国是否明示认可对外联系机关及实际决定机关。"] },
   fun f =>
     let safe := f.harmsSovereigntySecurityOrPublicInterest.not
     let auth := match f.kind with
       | .generalConditionByMfa => .established
       | .generalConditionByAcceptedLiaison => f.requestedStateExplicitlyAcceptsLiaison
       | .prosecutionRestrictionBySpp =>
         FactStatus.ofBool (f.decidingOrgan == some supremeProcuratorateOrgId)
       | .sentencingBySpc =>
         FactStatus.ofBool (f.decidingOrgan == some supremeCourtOrgId)
     let ok := safe.and auth
     (ok, ok)⟩

theorem art11_liaison_needs_explicit_acceptance_and_judicial_split :
    art11AssuranceAuthority.expected
      ⟨.generalConditionByAcceptedLiaison, .negated, .negated, none⟩ = (.negated, .negated) ∧
    art11AssuranceAuthority.expected
      ⟨.generalConditionByAcceptedLiaison, .negated, .established, none⟩ =
      (.established, .established) ∧
    art11AssuranceAuthority.expected
      ⟨.prosecutionRestrictionBySpp, .negated, .negated, some supremeProcuratorateOrgId⟩ =
      (.established, .established) ∧
    art11AssuranceAuthority.expected
      ⟨.prosecutionRestrictionBySpp, .negated, .negated, some nationalSupervisionCommissionOrgId⟩ =
      (.negated, .negated) ∧
    art11AssuranceAuthority.expected
      ⟨.sentencingBySpc, .negated, .negated, some supremeCourtOrgId⟩ =
      (.established, .established) := by
  decide

theorem art11_assurance_authority_complete_iff (f : Art11AssuranceFacts) :
    (art11AssuranceAuthority.expected f).2 = (art11AssuranceAuthority.expected f).1 ∧
    ((art11AssuranceAuthority.expected f).1 = .established ↔
      f.harmsSovereigntySecurityOrPublicInterest = .negated ∧
      match f.kind with
      | .generalConditionByMfa => True
      | .generalConditionByAcceptedLiaison => f.requestedStateExplicitlyAcceptsLiaison = .established
      | .prosecutionRestrictionBySpp => f.decidingOrgan = some supremeProcuratorateOrgId
      | .sentencingBySpc => f.decidingOrgan = some supremeCourtOrgId) ∧
    ((art11AssuranceAuthority.expected f).1 = .negated ↔
      f.harmsSovereigntySecurityOrPublicInterest = .established ∨
      match f.kind with
      | .generalConditionByMfa => False
      | .generalConditionByAcceptedLiaison => f.requestedStateExplicitlyAcceptsLiaison = .negated
      | .prosecutionRestrictionBySpp => f.decidingOrgan ≠ some supremeProcuratorateOrgId
      | .sentencingBySpc => f.decidingOrgan ≠ some supremeCourtOrgId) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases hk : f.kind with
    | generalConditionByMfa =>
      simp [art11AssuranceAuthority, hk, FactStatus.and_eq_established_iff, not_eq_established_iff]
    | generalConditionByAcceptedLiaison =>
      simp [art11AssuranceAuthority, hk, FactStatus.and_eq_established_iff, not_eq_established_iff]
    | prosecutionRestrictionBySpp =>
      by_cases ho : f.decidingOrgan = some supremeProcuratorateOrgId
      · simp [art11AssuranceAuthority, hk, ho, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
      · have hbeq : (f.decidingOrgan == some supremeProcuratorateOrgId) = false :=
          beq_false_of_ne ho
        simp [art11AssuranceAuthority, hk, ho, hbeq, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
    | sentencingBySpc =>
      by_cases ho : f.decidingOrgan = some supremeCourtOrgId
      · simp [art11AssuranceAuthority, hk, ho, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
      · have hbeq : (f.decidingOrgan == some supremeCourtOrgId) = false :=
          beq_false_of_ne ho
        simp [art11AssuranceAuthority, hk, ho, hbeq, FactStatus.and_eq_established_iff,
          not_eq_established_iff, FactStatus.ofBool]
  · cases hk : f.kind with
    | generalConditionByMfa =>
      simp [art11AssuranceAuthority, hk, and_eq_negated_iff, not_eq_negated_iff]
    | generalConditionByAcceptedLiaison =>
      simp [art11AssuranceAuthority, hk, and_eq_negated_iff, not_eq_negated_iff]
    | prosecutionRestrictionBySpp =>
      by_cases ho : f.decidingOrgan = some supremeProcuratorateOrgId
      · simp [art11AssuranceAuthority, hk, ho, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]
      · have hbeq : (f.decidingOrgan == some supremeProcuratorateOrgId) = false :=
          beq_false_of_ne ho
        simp [art11AssuranceAuthority, hk, ho, hbeq, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]
    | sentencingBySpc =>
      by_cases ho : f.decidingOrgan = some supremeCourtOrgId
      · simp [art11AssuranceAuthority, hk, ho, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]
      · have hbeq : (f.decidingOrgan == some supremeCourtOrgId) = false :=
          beq_false_of_ne ho
        simp [art11AssuranceAuthority, hk, ho, hbeq, and_eq_negated_iff, not_eq_negated_iff,
          FactStatus.ofBool]

/-- 第 12 条：对外联系机关收到外国通知、执行结果或诉讼结果通报要求后的转交义务。 -/
@[legal_model] def art12ForwardingDuties :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 12 "1"
       "对外联系机关收到外国的有关通知或者执行结果后，应当及时转交或者转告有关主管机关。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 12 "2"
         "外国就其提供刑事司法协助的案件要求通报诉讼结果的，对外联系机关转交有关主管机关办理。",
         .relatedProvision, "第2款外国要求通报诉讼结果时的转交义务。"⟩]
     methods := [.literal]
     conclusion := "对外联系机关分别就外国通知/执行结果与外国通报诉讼结果要求负有向有关主管机关转交的义务。"
     scopeNote := "两项转交义务独立触发。"
     externalFacts := ["是否收到外国通知或执行结果、外国是否要求通报诉讼结果。"] },
   fun receivedForeignNoticeOrResult foreignRequestsOutcomeReport =>
     (receivedForeignNoticeOrResult, foreignRequestsOutcomeReport)⟩

theorem art12_forwarding_iff (r q : FactStatus) :
    ((art12ForwardingDuties.expected r q).1 = .established ↔ r = .established) ∧
    ((art12ForwardingDuties.expected r q).2 = .established ↔ q = .established) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-! ## 第 17、18、19 条：办案机关执行保护、严格用途限定与涉及中国公民被追诉通知外交部 -/

/-- 第 17 条：办案机关收到交办请求后的依法执行、及时报告结果或妨碍情形、权益与个人信息保护。 -/
@[legal_model] structure Art17ExecutionFacts where
  executedLawfully : FactStatus
  timelyReportedResultOrImpediment : FactStatus
  protectedLawfulRights : FactStatus
  protectedPersonalInfo : FactStatus

@[legal_model] def art17ExecutionCompliant : LegalModel (Art17ExecutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 17 "1"
       "办案机关收到主管机关交办的外国刑事司法协助请求后,应当依法执行,并将执行结果或者妨碍执行的情形及时报告主管机关。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 17 "2"
         "办案机关在执行请求过程中,应当维护当事人和其他相关人员的合法权益,保护个人信息。",
         .relatedProvision, "第2款合法权益与个人信息保护义务。"⟩]
     methods := [.literal]
     conclusion := "办案机关执行交办请求须同时满足依法执行、及时报告结果或妨碍情形、维护相关人员合法权益与保护个人信息四项义务。"
     scopeNote := "四项缺一即不满足本条完整执行合规。"
     externalFacts := ["是否依法执行、是否及时报告结果或妨碍情形、是否维护权益、是否保护个人信息。"] },
   fun f =>
     FactStatus.all
       [f.executedLawfully, f.timelyReportedResultOrImpediment,
        f.protectedLawfulRights, f.protectedPersonalInfo]⟩

theorem art17_execution_iff (f : Art17ExecutionFacts) :
    art17ExecutionCompliant.expected f = .established ↔
      f.executedLawfully = .established ∧
      f.timelyReportedResultOrImpediment = .established ∧
      f.protectedLawfulRights = .established ∧
      f.protectedPersonalInfo = .established := by
  simp [art17ExecutionCompliant, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第 18 条：证据材料用途限定——用于请求针对的案件以外其他目的，须经对外联系机关转交并获主管机关同意。 -/
@[legal_model] structure Art18PurposeLimitationFacts where
  usedOutsideOriginalRequestedCase : FactStatus
  forwardedByLiaisonOrgan : FactStatus
  consentedByCompetentOrgan : FactStatus

@[legal_model] def art18EvidenceUsePermitted :
    LegalModel (Art18PurposeLimitationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 18 "1"
       "外国请求将通过刑事司法协助取得的证据材料用于请求针对的案件以外的其他目的的，对外联系机关应当转交主管机关，由主管机关作出是否同意的决定。"
     methods := [.literal]
     conclusion := "在原请求案件范围内使用不受本条另行审批约束；用于其他目的时须经对外联系机关转交并由主管机关同意。"
     scopeNote := "未经主管机关同意不得将协助取得证据转作他用。"
     externalFacts := ["是否用于原请求案件以外目的、是否经对外联系机关转交、主管机关是否同意。"] },
   fun f =>
     match f.usedOutsideOriginalRequestedCase with
     | .negated => .established
     | .established => f.forwardedByLiaisonOrgan.and f.consentedByCompetentOrgan
     | .undetermined => .undetermined⟩

theorem art18_purpose_limitation_iff (f : Art18PurposeLimitationFacts) :
    (f.usedOutsideOriginalRequestedCase = .negated →
      art18EvidenceUsePermitted.expected f = .established) ∧
    (f.usedOutsideOriginalRequestedCase = .established →
      (art18EvidenceUsePermitted.expected f = .established ↔
        f.forwardedByLiaisonOrgan = .established ∧ f.consentedByCompetentOrgan = .established)) := by
  constructor
  · intro h; simp [art18EvidenceUsePermitted, h]
  · intro h; simp [art18EvidenceUsePermitted, h, FactStatus.and_eq_established_iff]

/-- 第 19 条：执行结果转告请求国、要求外国通报诉讼结果，以及外国通报结果时转交主管机关并涉中国公民被追诉时通知外交部。 -/
@[legal_model] structure Art19OutcomeReportingFacts where
  receivedCompetentOrganResult : FactStatus
  receivedForeignOutcomeReport : FactStatus
  involvesCriminalProsecutionOfPrcCitizen : FactStatus

@[legal_model] structure Art19Duties where
  forwardResultToRequestingState : FactStatus
  forwardForeignReportToCompetentOrgan : FactStatus
  notifyMinistryOfForeignAffairs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19ReportingDuties : LegalModel (Art19OutcomeReportingFacts → Art19Duties) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 19 "3"
       "外国通报诉讼结果的,对外联系机关收到相关材料后,应当及时转交或者转告主管机关，涉及对中华人民共和国公民提起刑事诉讼的，还应当通知外交部。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 19 "1"
         "对外联系机关收到主管机关的有关通知或者执行结果后，应当及时转交或者转告请求国。",
         .relatedProvision, "第1款向请求国转交执行结果。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 19 "2"
         "对于中华人民共和国提供刑事司法协助的案件，主管机关可以通过对外联系机关要求外国通报诉讼结果。",
         .relatedProvision, "第2款要求外国通报诉讼结果权限。"⟩]
     methods := [.literal]
     conclusion := "对外联系机关收到主管机关结果应转告请求国；收到外国诉讼结果通报应转交主管机关，且涉及对中国公民提起刑事诉讼时还须通知外交部。"
     scopeNote := "仅在既收到外国通报且涉及对中国公民提起刑事诉讼时触发通知外交部义务。"
     externalFacts := ["是否收到主管机关执行结果、是否收到外国诉讼结果通报、是否涉及对中国公民提起刑事诉讼。"] },
   fun f =>
     { forwardResultToRequestingState := f.receivedCompetentOrganResult
       forwardForeignReportToCompetentOrgan := f.receivedForeignOutcomeReport
       notifyMinistryOfForeignAffairs :=
         f.receivedForeignOutcomeReport.and f.involvesCriminalProsecutionOfPrcCitizen }⟩

theorem art19_mfa_notice_for_prc_citizen_iff (f : Art19OutcomeReportingFacts) :
    (art19ReportingDuties.expected f).forwardResultToRequestingState = f.receivedCompetentOrganResult ∧
    (art19ReportingDuties.expected f).forwardForeignReportToCompetentOrgan = f.receivedForeignOutcomeReport ∧
    ((art19ReportingDuties.expected f).notifyMinistryOfForeignAffairs = .established ↔
      f.receivedForeignOutcomeReport = .established ∧
      f.involvesCriminalProsecutionOfPrcCitizen = .established) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [art19ReportingDuties, FactStatus.and_eq_established_iff]

example :
    competentOrgansOrgRef.referent .nationalSupervisionCommission =
      some (.organization nationalSupervisionCommissionOrgId) ∧
    competentOrgansOrgRef.referent .supremePeopleCourt =
      some (.organization supremeCourtIdentity.expected) ∧
    competentOrgansOrgRef.referent .supremePeopleProcuratorate =
      some (.organization supremeProcuratorateIdentity.expected) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 三态否定与完整刻画补充定理 -/

theorem art2_scope_tristate_iff (f : Art2ScopeFacts) :
    (art2WithinScope.expected f = .established ↔
      f.betweenPrcAndForeign = .established ∧
      f.inCriminalCaseStage = .established ∧
      f.kind.isSome = true) ∧
    (art2WithinScope.expected f = .negated ↔
      f.betweenPrcAndForeign = .negated ∨
      f.inCriminalCaseStage = .negated) := by
  rcases f with ⟨btw, crim, k⟩
  cases k with
  | none =>
    simp [art2WithinScope, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]
  | some kind =>
    cases kind <;>
      simp [art2WithinScope, assistanceKinds, FactStatus.all, FactStatus.and_eq_established_iff,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool]

theorem art3_override_negated_iff (f : Art3ProcedureOverrideFacts) :
    art3SpecialProcedurePermitted.expected f = .negated ↔
      f.isProceduralFlexibilityMatter = .negated ∨
      f.coveredByTreatyOrBilateralAgreement = .negated ∨
      f.violatesPrcBasicPrinciples = .established := by
  simp [art3SpecialProcedurePermitted, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art7_funding_negated_iff (e : FactStatus) :
    art7StateFundingGuaranteed.expected e = .negated ↔ e = .negated := by
  rfl

theorem art9_outbound_chain_negated_iff (f : Art9OutboundChainFacts) :
    art9OutboundChainValid.expected f = .negated ↔
      f.preparedRequestAndMaterials = .negated ∨
      f.approvedByParentCompetentOrgan = .negated ∨
      f.submittedByLiaisonOrgan = .negated := by
  simp [art9OutboundChainValid, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art10_outbound_form_negated_iff (f : Art10OutboundFormFacts) :
    art10OutboundFormValid.expected f = .negated ↔
      (((f.treatyPrescribesContent = .established ∧ f.compliesWithTreaty = .negated) ∨
        (f.treatyPrescribesContent = .negated ∧ f.compliesWithArt13Reference = .negated)) ∧
       (f.specialReqApplies = .negated ∨
        f.violatesBasicPrinciples = .established ∨
        f.compliesWithSpecialReq = .negated)) ∨
      f.writtenInChinese = .negated ∨
      f.hasRequestedStateOfficialTranslation = .negated := by
  rcases f with ⟨tPresc, compT, comp13, spApp, viol, compSp, zh, tr⟩
  cases tPresc <;>
    simp [art10OutboundFormValid, FactStatus.all, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art12_forwarding_negated_iff (r q : FactStatus) :
    ((art12ForwardingDuties.expected r q).1 = .negated ↔ r = .negated) ∧
    ((art12ForwardingDuties.expected r q).2 = .negated ↔ q = .negated) := by
  simp [art12ForwardingDuties]

theorem art17_execution_negated_iff (f : Art17ExecutionFacts) :
    art17ExecutionCompliant.expected f = .negated ↔
      f.executedLawfully = .negated ∨
      f.timelyReportedResultOrImpediment = .negated ∨
      f.protectedLawfulRights = .negated ∨
      f.protectedPersonalInfo = .negated := by
  simp [art17ExecutionCompliant, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art18_purpose_limitation_tristate_iff (f : Art18PurposeLimitationFacts) :
    (art18EvidenceUsePermitted.expected f = .established ↔
      f.usedOutsideOriginalRequestedCase = .negated ∨
      (f.usedOutsideOriginalRequestedCase = .established ∧
       f.forwardedByLiaisonOrgan = .established ∧
       f.consentedByCompetentOrgan = .established)) ∧
    (art18EvidenceUsePermitted.expected f = .negated ↔
      f.usedOutsideOriginalRequestedCase = .established ∧
      (f.forwardedByLiaisonOrgan = .negated ∨
       f.consentedByCompetentOrgan = .negated)) := by
  rcases f with ⟨outside, fwd, cons⟩
  cases outside <;>
    simp [art18EvidenceUsePermitted, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem art19_mfa_notice_for_prc_citizen_negated_iff (f : Art19OutcomeReportingFacts) :
    (art19ReportingDuties.expected f).notifyMinistryOfForeignAffairs = .negated ↔
      f.receivedForeignOutcomeReport = .negated ∨
      f.involvesCriminalProsecutionOfPrcCitizen = .negated := by
  simp [art19ReportingDuties, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.IntlAssistanceGeneralAndOutbound
