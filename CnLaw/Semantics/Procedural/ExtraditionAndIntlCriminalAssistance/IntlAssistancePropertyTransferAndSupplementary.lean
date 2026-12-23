import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国国际刑事司法协助法》财物查控、没收返还、移管被判刑人与附则（第 39 至 43、45 至 52、55、57 至 62、65 至 70 条）

法源：《中华人民共和国国际刑事司法协助法》，2018 年 10 月 26 日通过并公布施行（`cn_09_010`，`2018-10-26` 版）。
对应全国骨架 `CnLawNational.S.Procedural.S010` 的 `s_39` 至 `s_43`、`s_45` 至 `s_52`、`s_55`、`s_57` 至 `s_62`、`s_65` 至 `s_70`。

本文件覆盖第六章查封扣押冻结、第七章没收返还违法所得、第八章移管被判刑人及第九章附则中
全部尚未建模的 26 个条文（第 44、53、54、56、63、64 条已由既有 `IncomingRequests` / `TransferDetention` 建模）：
- 第 39 至 43、45 至 46 条：向外国及外国向中国请求查封、扣押、冻结涉案财物，五项载明事项（含金融机构信息），
  外方特殊要求由人民法院作司法决定，期限届满续请与解除通知，入境查控五项累积批准要件，
  **第 45 条利害关系人异议双轨分流**（不符合第 43 条条件报主管机关解除 vs 对案件处理异议转对外联系机关向请求国提出）
  及第 46 条因请求国原因不当查控索赔；
- 第 47 至 52 条：没收与返还请求（可一并或单独提出），六项载明事项，财物移交与分享协商，
  入境没收六项累积条件及四项可拒绝事由（精确建模**第 52 条第（二）项变卖物/转移后财物除外但书**）；
- 第 55、57 至 62、65 至 66 条：移管被判刑人双向国籍资格边界（**反隐藏冲突证明：无国籍被判刑人既不落入第 55 条外国籍移出，
  也不落入第 62 条中国籍移回**），六项请求载明事项，主管机关核实意愿与外方派员核实安排，
  会同相关主管部门决定及**同意外国请求后书面通知请求国与被判刑人双主体**，指定执行机关与移交协商，
  **第 61 条与第 66 条原判国专属申诉管辖对称规则**及移管回国后依中国法收监、减刑、假释、暂予监外执行（第 65 条）；
- 第 67 至 70 条：国际组织参照适用、公证认证（条约优先 → 互惠兜底）、刑事司法协助条约定义及 2018-10-26 公布施行边界。
-/

namespace CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.IntlAssistancePropertyTransferAndSupplementary

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取成立的纯逻辑刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的纯逻辑刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第六章（第 39 至 43、45 至 46 条）：查封、扣押、冻结涉案财物 -/

/-- 第 39 条：向外国请求查封、扣押、冻结及外方特殊要求的处理（不违基本原则、需司法机关决定由人民法院作出）。 -/
@[legal_model] structure Art39OutboundSeizureFacts where
  preparedRequestAndMaterials : FactStatus
  approvedByCompetentOrgan : FactStatus
  submittedByLiaisonOrgan : FactStatus
  foreignHasSpecialReq : FactStatus
  violatesBasicPrinciples : FactStatus
  requiresJudicialDecision : FactStatus
  decidedByPeopleCourt : FactStatus

@[legal_model] def art39OutboundSeizure :
    LegalModel (Art39OutboundSeizureFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 39 "1"
       "办案机关需要外国协助查封、扣押、冻结涉案财物的,应当制作刑事司法协助请求书并附相关材料,经所属主管机关审核同意后，由对外联系机关及时向外国提出请求。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 39 "2"
         "外国对于协助执行中华人民共和国查封、扣押、冻结涉案财物的请求有特殊要求的,在不违反中华人民共和国法律的基本原则的情况下,可以同意。需要由司法机关作出决定的,由人民法院作出。",
         .relatedProvision, "第2款外方特殊要求同意前提与人民法院专属司法决定权。"⟩]
     methods := [.literal]
     conclusion := "向外请求查封扣押冻结须经三步报批链；外方特殊要求须不违反中国法律基本原则方可同意，且需司法机关决定的由人民法院作出。"
     scopeNote := "分项输出请求发起合规性与特殊要求同意正当性。"
     externalFacts := ["三步报批状态、外方特殊要求是否违反基本原则、是否需司法决定及是否由人民法院作出。"] },
   fun f =>
     let reqOk := FactStatus.all
       [f.preparedRequestAndMaterials, f.approvedByCompetentOrgan, f.submittedByLiaisonOrgan]
     let specialOk := match f.foreignHasSpecialReq with
       | .negated => .established
       | .undetermined => .undetermined
       | .established =>
         let judCheck := match f.requiresJudicialDecision with
           | .established => f.decidedByPeopleCourt
           | .negated => .established
           | .undetermined => .undetermined
         f.violatesBasicPrinciples.not.and judCheck
     (reqOk, specialOk)⟩

theorem art39_special_req_court_decision_iff (f : Art39OutboundSeizureFacts)
    (hs : f.foreignHasSpecialReq = .established) (hj : f.requiresJudicialDecision = .established) :
    (art39OutboundSeizure.expected f).2 = .established ↔
      f.violatesBasicPrinciples = .negated ∧ f.decidedByPeopleCourt = .established := by
  simp [art39OutboundSeizure, hs, hj, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem art39_outbound_seizure_complete_iff (f : Art39OutboundSeizureFacts) :
    ((art39OutboundSeizure.expected f).1 = .established ↔
      f.preparedRequestAndMaterials = .established ∧
      f.approvedByCompetentOrgan = .established ∧
      f.submittedByLiaisonOrgan = .established) ∧
    ((art39OutboundSeizure.expected f).2 = .established ↔
      f.foreignHasSpecialReq = .negated ∨
      (f.foreignHasSpecialReq = .established ∧
       f.violatesBasicPrinciples = .negated ∧
       (f.requiresJudicialDecision = .negated ∨
        (f.requiresJudicialDecision = .established ∧ f.decidedByPeopleCourt = .established)))) := by
  refine ⟨by simp [art39OutboundSeizure, FactStatus.all, FactStatus.and_eq_established_iff], ?_⟩
  cases hs : f.foreignHasSpecialReq with
  | negated => simp [art39OutboundSeizure, hs]
  | undetermined => simp [art39OutboundSeizure, hs]
  | established =>
    cases hj : f.requiresJudicialDecision <;>
      simp [art39OutboundSeizure, hs, hj, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第 40 条查封、扣押、冻结请求书根据需要载明的五类事项。 -/
@[legal_model, legal_non_action] inductive SeizureContentItem where
  | ownershipNameNatureShapeQuantity
  | locationAndFinancialInstitutionInfo
  | relatedLegalInstrumentCopies
  | seizureAndThirdPartyRightsLaw
  | otherHelpfulMaterials
  deriving DecidableEq, Repr

@[legal_model] def seizureContentItems : LegalModel (List SeizureContentItem) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 40 "1"
       "向外国请求查封、扣押、冻结涉案财物的,请求书及所附材料应当根据需要载明下列事项:"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 40 "1.1" "（一）需要查封、扣押、冻结的涉案财物的权属证明、名称、特性、外形和数量等;", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 40 "1.2" "（二）需要查封、扣押、冻结的涉案财物的地点。资金或者其他金融资产存放在金融机构中的,应当载明金融机构的名称、地址和账户信息;", .relatedProvision, "第2项及金融资产特别载明。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 40 "1.3" "（三）相关法律文书的副本；", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 40 "1.4" "（四）有关查封、扣押、冻结以及利害关系人权利保障的法律规定;", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 40 "1.5" "（五）有助于执行请求的其他材料。", .relatedProvision, "第5项。"⟩]
     methods := [.literal]
     conclusion := "按“根据需要”原则核验五项查封扣押冻结请求内容，资金或其他金融资产存于金融机构的须载明金融机构名称、地址与账户信息。"
     scopeNote := "第42条第2款转致同一五项清单适用于外国向我国请求。" },
   [.ownershipNameNatureShapeQuantity, .locationAndFinancialInstitutionInfo,
    .relatedLegalInstrumentCopies, .seizureAndThirdPartyRightsLaw, .otherHelpfulMaterials]⟩

@[legal_model] def seizureContentItemsMapping :
    LegalModel.EnumerationMapping seizureContentItems where
  entries := [
    ("权属证明、名称、特性、外形和数量等", [.ownershipNameNatureShapeQuantity]),
    ("应当载明金融机构的名称、地址和账户信息", [.locationAndFinancialInstitutionInfo]),
    ("相关法律文书的副本", [.relatedLegalInstrumentCopies]),
    ("有关查封、扣押、冻结以及利害关系人权利保障的法律规定", [.seizureAndThirdPartyRightsLaw]),
    ("有助于执行请求的其他材料", [.otherHelpfulMaterials])]

@[legal_model] def art40SeizureContentMet :
    LegalModel ((SeizureContentItem → FactStatus) → (SeizureContentItem → FactStatus) →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ seizureContentItems.reading with
     conclusion := "凡本案需要之项均须载明，且资金或其他金融资产存于金融机构时强制要求载明金融机构名称、地址与账户信息。"
     externalFacts := ["各项是否需要及是否载明、是否涉金融机构存放资金/金融资产及是否载明机构账户信息。"] },
   fun needed included fundsInFinancialInst financialInstDetailsIncluded =>
     let base := FactStatus.all (seizureContentItems.expected.map fun i =>
       match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined)
     let fiCheck := match fundsInFinancialInst with
       | .established => financialInstDetailsIncluded
       | .negated => .established
       | .undetermined => .undetermined
     base.and fiCheck⟩

theorem art40_financial_institution_details_required (needed included : SeizureContentItem → FactStatus) :
    art40SeizureContentMet.expected needed included .established .negated = .negated := by
  simp only [art40SeizureContentMet]
  generalize FactStatus.all (List.map (fun i =>
    match needed i with
    | .established => included i
    | .negated => .established
    | .undetermined => .undetermined) seizureContentItems.expected) = b
  cases b <;> rfl

theorem art40_seizure_content_complete_iff (needed included : SeizureContentItem → FactStatus)
    (fundsInFI fiDetails : FactStatus) :
    art40SeizureContentMet.expected needed included fundsInFI fiDetails = .established ↔
      (∀ i : SeizureContentItem,
        needed i = .negated ∨ (needed i = .established ∧ included i = .established)) ∧
      (fundsInFI = .negated ∨ (fundsInFI = .established ∧ fiDetails = .established)) := by
  simp only [art40SeizureContentMet, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · rintro ⟨hall, hfi⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hmem : i ∈ seizureContentItems.expected := by cases i <;> decide
      have hi := hall _ ⟨i, hmem, rfl⟩
      cases hn : needed i <;> simp [hn] at hi ⊢
      exact hi
    · cases hf : fundsInFI <;> simp [hf] at hfi ⊢
      exact hfi
  · rintro ⟨hall, hfi⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      rcases hall i with hneg | ⟨hest, hinc⟩
      · simp [hneg]
      · simp [hest, hinc]
    · rcases hfi with hneg | ⟨hest, hdet⟩
      · simp [hneg]
      · simp [hest, hdet]

/-- 第 41 条：外国查控期限届满续请义务与办案机关决定解除时的及时通知义务。 -/
@[legal_model] def art41OutboundSeizureFollowUp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 41 "1"
       "外国确定的查封、扣押、冻结的期限届满，办案机关需要外国继续查封、扣押、冻结相关涉案财物的,应当再次向外国提出请求。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 41 "2"
         "办案机关决定解除查封、扣押、冻结的，应当及时通知被请求国。",
         .relatedProvision, "第2款解除时及时通知被请求国义务。"⟩]
     methods := [.literal]
     conclusion := "期限届满仍需继续的须再次提出请求；办案机关决定解除的须及时通知被请求国；同时既需继续又决定解除属事实冲突保持未决。"
     scopeNote := "镜像对应第44条（外方来请）。"
     externalFacts := ["外方期限是否届满、是否仍需继续查控、办案机关是否决定解除。"] },
   fun expired stillNeeded decidedRelease =>
     match stillNeeded, decidedRelease with
     | .established, .established => (.undetermined, .undetermined)
     | _, _ => (expired.and stillNeeded, decidedRelease)⟩

theorem art41_followup_conflict_and_triggers (e n r : FactStatus) :
    art41OutboundSeizureFollowUp.expected e .established .established = (.undetermined, .undetermined) ∧
    ((art41OutboundSeizureFollowUp.expected e n r).1 = .established ↔
      e = .established ∧ n = .established ∧ r ≠ .established) ∧
    ((art41OutboundSeizureFollowUp.expected e n r).2 = .established ↔
      r = .established ∧ n ≠ .established) := by
  cases e <;> cases n <;> cases r <;> decide

/-- 第 42 条：外国向我国请求查封、扣押、冻结境内涉案财物的适用范围与第 40 条内容转致。 -/
@[legal_model] def art42InboundSeizureRequestValid :
    LegalModel (FactStatus → (SeizureContentItem → FactStatus) →
      (SeizureContentItem → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 42 "1"
       "外国可以请求中华人民共和国协助查封、扣押、冻结在中华人民共和国境内的涉案财物。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 42 "2"
         "外国向中华人民共和国请求查封、扣押、冻结涉案财物的,请求书及所附材料应当根据需要载明本法第四十条规定的事项。",
         .relatedProvision, "第2款转致第40条载明事项。"⟩]
     methods := [.literal]
     conclusion := "外国请求协助查控的对象须位于中华人民共和国境内，并按第40条根据需要载明事项。"
     scopeNote := "仅核地域范围与申请内容要件，实体批准条件另见第43条。"
     externalFacts := ["涉案财物是否位于中国境内及第40条按需内容是否齐备。"] },
   fun assetInPrcTerritory needed included fundsInFI fiDetails =>
     assetInPrcTerritory.and (art40SeizureContentMet.expected needed included fundsInFI fiDetails)⟩

theorem art42_requires_prc_territory (needed included : SeizureContentItem → FactStatus)
    (fi det : FactStatus) :
    art42InboundSeizureRequestValid.expected .negated needed included fi det = .negated := by
  simp [art42InboundSeizureRequestValid, FactStatus.and]

theorem art42_inbound_seizure_request_complete_iff (inPrc : FactStatus)
    (needed included : SeizureContentItem → FactStatus) (fi det : FactStatus) :
    art42InboundSeizureRequestValid.expected inPrc needed included fi det = .established ↔
      inPrc = .established ∧ art40SeizureContentMet.expected needed included fi det = .established :=
  FactStatus.and_eq_established_iff _ _

/-- 第 43 条：入境查封、扣押、冻结五项累积批准要件。 -/
@[legal_model, legal_non_action] inductive InboundSeizureCondition where
  | meetsPrcLawConditions
  | relatedToForeignCriminalProceeding
  | assetEligibleForMeasure
  | noHarmToThirdPartyRights
  | noHarmToDomesticProceedings
  deriving DecidableEq, Repr

@[legal_model] def inboundSeizureConditions : LegalModel (List InboundSeizureCondition) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 43 "1"
       "主管机关经审查认为符合下列条件的,可以同意查封、扣押、冻结涉案财物，并安排有关办案机关执行:"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 43 "1.1" "（一）查封、扣押、冻结符合中华人民共和国法律规定的条件；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 43 "1.2" "（二）查封、扣押、冻结涉案财物与请求国正在进行的刑事案件的调查、侦查、起诉和审判活动相关；", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 43 "1.3" "（三）涉案财物可以被查封、扣押、冻结;", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 43 "1.4" "（四）执行请求不影响利害关系人的合法权益；", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 43 "1.5" "（五）执行请求不影响中华人民共和国有关机关正在进行的调查、侦查、起诉、审判和执行活动。", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 43 "2"
         "办案机关应当及时通过主管机关通知对外联系机关，由对外联系机关将查封、扣押、冻结的结果告知请求国。必要时,办案机关可以对被查封、扣押、冻结的涉案财物依法采取措施进行处理。",
         .relatedProvision, "第2款结果通知及必要时依法处理权限。"⟩]
     methods := [.literal]
     conclusion := "五项条件同时具备时主管机关可以同意查封、扣押、冻结并安排执行。"
     scopeNote := "第1款“可以”表示裁量批准入口；任一项条件否定即不得依本款批准。" },
   [.meetsPrcLawConditions, .relatedToForeignCriminalProceeding, .assetEligibleForMeasure,
    .noHarmToThirdPartyRights, .noHarmToDomesticProceedings]⟩

@[legal_model] def inboundSeizureConditionsMapping :
    LegalModel.EnumerationMapping inboundSeizureConditions where
  entries := [
    ("查封、扣押、冻结符合中华人民共和国法律规定的条件", [.meetsPrcLawConditions]),
    ("与请求国正在进行的刑事案件的调查、侦查、起诉和审判活动相关", [.relatedToForeignCriminalProceeding]),
    ("涉案财物可以被查封、扣押、冻结", [.assetEligibleForMeasure]),
    ("执行请求不影响利害关系人的合法权益", [.noHarmToThirdPartyRights]),
    ("执行请求不影响中华人民共和国有关机关正在进行的调查、侦查、起诉、审判和执行活动", [.noHarmToDomesticProceedings])]

@[legal_model] def art43SeizureApprovalPermitted :
    LegalModel ((InboundSeizureCondition → FactStatus) → FactStatus) :=
  ⟨{ inboundSeizureConditions.reading with
     conclusion := "五项条件全部成立方进入主管机关批准查控范围。" },
   fun check => FactStatus.all (inboundSeizureConditions.expected.map check)⟩

theorem art43_five_conditions_iff (check : InboundSeizureCondition → FactStatus) :
    art43SeizureApprovalPermitted.expected check = .established ↔
      ∀ c : InboundSeizureCondition, check c = .established := by
  simp only [art43SeizureApprovalPermitted, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro hall c
    apply hall (check c)
    refine ⟨c, ?_, rfl⟩
    cases c <;> decide
  · rintro hall _ ⟨c, _, rfl⟩
    exact hall c

/-- 第 45 条利害关系人异议双轨分流：
- 异议指向查控不符合第 43 条第 1 款条件且经办案机关审查认为确实不符合：报请主管机关决定解除并通知对外联系机关告知请求国；
- 异议指向外国案件实体处理：通过所属主管机关转送对外联系机关，由对外联系机关向请求国提出。 -/
@[legal_model, legal_non_action] inductive SeizureObjectionTrack where
  | challengeArt43Conditions
  | challengeForeignCaseHandling
  deriving DecidableEq, Repr

@[legal_model] def seizureObjectionTracks : LegalModel (List SeizureObjectionTrack) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 45 "1"
       "利害关系人对查封、扣押、冻结有异议,办案机关经审查认为查封、扣押、冻结不符合本法第四十三条第一款规定的条件的，应当报请主管机关决定解除查封、扣押、冻结并通知对外联系机关，由对外联系机关告知请求国；对案件处理提出异议的，办案机关可以通过所属主管机关转送对外联系机关,由对外联系机关向请求国提出。"
     methods := [.literal]
     conclusion := "第45条严格区分程序性查控条件异议（境内报请解除）与案件实体处理异议（转送请求国处理）两条救济路径。"
     scopeNote := "办案机关不得对实体案件处理异议径行解除查控，亦不得在审查确认不符合第43条第1款条件后拒绝报请解除。" },
   [.challengeArt43Conditions, .challengeForeignCaseHandling]⟩

@[legal_model] def seizureObjectionTracksMapping :
    LegalModel.EnumerationMapping seizureObjectionTracks where
  entries := [
    ("对查封、扣押、冻结有异议", [.challengeArt43Conditions]),
    ("对案件处理提出异议", [.challengeForeignCaseHandling])]

/-- 输出 `(应当报请主管机关解除并告知请求国, 可以转送对外联系机关向请求国提出)`。 -/
@[legal_model] def art45ObjectionRouting :
    LegalModel (SeizureObjectionTrack → FactStatus → FactStatus × FactStatus) :=
  ⟨{ seizureObjectionTracks.reading with
     conclusion := "针对查控本身异议且经审查确不符第43条第1款条件时，触发报请解除义务；针对案件处理异议时，触发转送请求国入口。"
     externalFacts := ["异议类型及办案机关审查是否认为不符合第43条第1款条件。"] },
   fun track foundNonCompliantWithArt43 =>
     match track with
     | .challengeArt43Conditions => (foundNonCompliantWithArt43, .negated)
     | .challengeForeignCaseHandling => (.negated, .established)⟩

theorem art45_two_track_objection_iff (found : FactStatus) :
    art45ObjectionRouting.expected .challengeArt43Conditions found = (found, .negated) ∧
    art45ObjectionRouting.expected .challengeForeignCaseHandling found = (.negated, .established) :=
  ⟨rfl, rfl⟩

/-- 第 46 条：因请求国原因导致查封、扣押、冻结不当并致利害关系人受损的，可经对外联系机关向请求国索赔。 -/
@[legal_model] def art46CompensationClaimPermitted :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 46 "1"
       "由于请求国的原因导致查封、扣押、冻结不当,对利害关系人的合法权益造成损害的,办案机关可以通过对外联系机关要求请求国承担赔偿责任。"
     methods := [.literal]
     conclusion := "须同时满足因请求国原因、查控不当与对利害关系人合法权益造成损害三要件，方可经对外联系机关要求请求国赔偿。"
     scopeNote := "“可以”表示索赔请求权限；因我方自身违法执行致损不在本条请求国赔责范围。"
     externalFacts := ["是否因请求国原因、查控是否不当、是否对利害关系人合法权益造成损害。"] },
   fun causedByRequestingState improperMeasure harmToInterestedParty =>
     FactStatus.all [causedByRequestingState, improperMeasure, harmToInterestedParty]⟩

theorem art46_compensation_iff (c i h : FactStatus) :
    art46CompensationClaimPermitted.expected c i h = .established ↔
      c = .established ∧ i = .established ∧ h = .established := by
  simp [art46CompensationClaimPermitted, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第七章（第 47 至 52 条）：没收、返还违法所得及其他涉案财物 -/

@[legal_model] structure Art47OutboundConfiscationFacts where
  preparedApprovedSubmitted : FactStatus
  restitutionJointWithConfiscation : FactStatus
  restitutionSubmittedSeparately : FactStatus
  foreignHasSpecialReqOnRestitution : FactStatus
  violatesBasicPrinciples : FactStatus
  requiresJudicialDecision : FactStatus
  decidedByPeopleCourt : FactStatus

/-- 第 47 条：向外请求没收，返还请求可一并或单独提出；外方对返还有特殊要求时不违基本原则可同意，需司法决定由人民法院作出。 -/
@[legal_model] def art47OutboundConfiscation :
    LegalModel (Art47OutboundConfiscationFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 47 "1"
       "办案机关需要外国协助没收违法所得及其他涉案财物的,应当制作刑事司法协助请求书并附相关材料，经所属主管机关审核同意后，由对外联系机关及时向外国提出请求。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 47 "2"
         "请求外国将违法所得及其他涉案财物返还中华人民共和国或者返还被害人的,可以在向外国提出没收请求时一并提出，也可以单独提出。",
         .relatedProvision, "第2款返还请求可一并或单独提出。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 47 "3"
         "外国对于返还被查封、扣押、冻结的违法所得及其他涉案财物有特殊要求的,在不违反中华人民共和国法律的基本原则的情况下,可以同意。需要由司法机关作出决定的,由人民法院作出决定。",
         .relatedProvision, "第3款返还特殊要求与人民法院决定权。"⟩]
     methods := [.literal]
     conclusion := "没收请求须走三步报批链；返还请求可与没收请求一并提出或单独提出；外方返还特殊要求受不违基本原则及人民法院司法决定约束。"
     scopeNote := "分别输出没收请求合规、返还提出方式合法、特殊要求同意正当三项结果。"
     externalFacts := ["三步报批状态、返还提出方式、外方特殊要求是否违背基本原则及是否需并已由人民法院决定。"] },
   fun f =>
     let restRouteOk := f.restitutionJointWithConfiscation.or f.restitutionSubmittedSeparately
     let specialOk := match f.foreignHasSpecialReqOnRestitution with
       | .negated => .established
       | .undetermined => .undetermined
       | .established =>
         let jud := match f.requiresJudicialDecision with
           | .established => f.decidedByPeopleCourt
           | .negated => .established
           | .undetermined => .undetermined
         f.violatesBasicPrinciples.not.and jud
     (f.preparedApprovedSubmitted, restRouteOk, specialOk)⟩

theorem art47_restitution_joint_or_separate_iff (f : Art47OutboundConfiscationFacts) :
    (art47OutboundConfiscation.expected f).2.1 = .established ↔
      f.restitutionJointWithConfiscation = .established ∨
      f.restitutionSubmittedSeparately = .established :=
  or_eq_established_iff _ _

theorem art47_outbound_confiscation_complete_iff (f : Art47OutboundConfiscationFacts) :
    (art47OutboundConfiscation.expected f).1 = f.preparedApprovedSubmitted ∧
    ((art47OutboundConfiscation.expected f).2.1 = .established ↔
      f.restitutionJointWithConfiscation = .established ∨
      f.restitutionSubmittedSeparately = .established) ∧
    ((art47OutboundConfiscation.expected f).2.2 = .established ↔
      f.foreignHasSpecialReqOnRestitution = .negated ∨
      (f.foreignHasSpecialReqOnRestitution = .established ∧
       f.violatesBasicPrinciples = .negated ∧
       (f.requiresJudicialDecision = .negated ∨
        (f.requiresJudicialDecision = .established ∧ f.decidedByPeopleCourt = .established)))) := by
  refine ⟨rfl, or_eq_established_iff _ _, ?_⟩
  cases hs : f.foreignHasSpecialReqOnRestitution with
  | negated => simp [art47OutboundConfiscation, hs]
  | undetermined => simp [art47OutboundConfiscation, hs]
  | established =>
    cases hj : f.requiresJudicialDecision <;>
      simp [art47OutboundConfiscation, hs, hj, FactStatus.and_eq_established_iff,
        not_eq_established_iff]

/-- 第 48 条没收、返还请求书根据需要载明的六项事项。 -/
@[legal_model, legal_non_action] inductive ConfiscationContentItem where
  | assetNameNatureShapeQuantity
  | locationAndFinancialInstitutionInfo
  | reasonAndOwnershipProof
  | relatedLegalInstrumentCopies
  | confiscationAndThirdPartyRightsLaw
  | otherHelpfulMaterials
  deriving DecidableEq, Repr

@[legal_model] def confiscationContentItems : LegalModel (List ConfiscationContentItem) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 48 "1"
       "向外国请求没收、返还违法所得及其他涉案财物的，请求书及所附材料应当根据需要载明下列事项："
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 48 "1.1" "（一）需要没收、返还的违法所得及其他涉案财物的名称、特性、外形和数量等；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 48 "1.2" "（二）需要没收、返还的违法所得及其他涉案财物的地点。资金或者其他金融资产存放在金融机构中的，应当载明金融机构的名称、地址和账户信息;", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 48 "1.3" "（三）没收、返还的理由和相关权属证明；", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 48 "1.4" "（四）相关法律文书的副本；", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 48 "1.5" "（五）有关没收、返还以及利害关系人权利保障的法律规定；", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 48 "1.6" "（六）有助于执行请求的其他材料。", .relatedProvision, "第6项。"⟩]
     methods := [.literal]
     conclusion := "按“根据需要”原则核验没收、返还请求书六项载明事项，资金存于金融机构时须载明金融机构名称、地址与账户信息。"
     scopeNote := "第50条第2款转致同一六项清单适用于外国向我国请求。" },
   [.assetNameNatureShapeQuantity, .locationAndFinancialInstitutionInfo, .reasonAndOwnershipProof,
    .relatedLegalInstrumentCopies, .confiscationAndThirdPartyRightsLaw, .otherHelpfulMaterials]⟩

@[legal_model] def confiscationContentItemsMapping :
    LegalModel.EnumerationMapping confiscationContentItems where
  entries := [
    ("名称、特性、外形和数量等", [.assetNameNatureShapeQuantity]),
    ("应当载明金融机构的名称、地址和账户信息", [.locationAndFinancialInstitutionInfo]),
    ("没收、返还的理由和相关权属证明", [.reasonAndOwnershipProof]),
    ("相关法律文书的副本", [.relatedLegalInstrumentCopies]),
    ("有关没收、返还以及利害关系人权利保障的法律规定", [.confiscationAndThirdPartyRightsLaw]),
    ("有助于执行请求的其他材料", [.otherHelpfulMaterials])]

@[legal_model] def art48ConfiscationContentMet :
    LegalModel ((ConfiscationContentItem → FactStatus) → (ConfiscationContentItem → FactStatus) →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ confiscationContentItems.reading with
     conclusion := "本案所需各项均须载明，资金或金融资产存于金融机构时须载明机构名称、地址和账户信息。" },
   fun needed included fundsInFI fiDetails =>
     let base := FactStatus.all (confiscationContentItems.expected.map fun i =>
       match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined)
     let fiCheck := match fundsInFI with
       | .established => fiDetails
       | .negated => .established
       | .undetermined => .undetermined
     base.and fiCheck⟩

theorem art48_content_requires_fi_info (needed included : ConfiscationContentItem → FactStatus) :
    art48ConfiscationContentMet.expected needed included .established .negated = .negated := by
  simp only [art48ConfiscationContentMet]
  generalize FactStatus.all (List.map (fun i =>
    match needed i with
    | .established => included i
    | .negated => .established
    | .undetermined => .undetermined) confiscationContentItems.expected) = b
  cases b <;> rfl

theorem art48_confiscation_content_complete_iff (needed included : ConfiscationContentItem → FactStatus)
    (fundsInFI fiDetails : FactStatus) :
    art48ConfiscationContentMet.expected needed included fundsInFI fiDetails = .established ↔
      (∀ i : ConfiscationContentItem,
        needed i = .negated ∨ (needed i = .established ∧ included i = .established)) ∧
      (fundsInFI = .negated ∨ (fundsInFI = .established ∧ fiDetails = .established)) := by
  simp only [art48ConfiscationContentMet, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · rintro ⟨hall, hfi⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hmem : i ∈ confiscationContentItems.expected := by cases i <;> decide
      have hi := hall _ ⟨i, hmem, rfl⟩
      cases hn : needed i <;> simp [hn] at hi ⊢
      exact hi
    · cases hf : fundsInFI <;> simp [hf] at hfi ⊢
      exact hfi
  · rintro ⟨hall, hfi⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      rcases hall i with hneg | ⟨hest, hinc⟩
      · simp [hneg]
      · simp [hest, hinc]
    · rcases hfi with hneg | ⟨hest, hdet⟩
      · simp [hneg]
      · simp [hest, hdet]

/-- 第 49 条：外国协助没收返还后的移交协商与外国提出分享请求时的数额/比例协商（均须对外联系机关会同主管机关与外国协商）。 -/
@[legal_model] def art49TransferAndSharingNegotiation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 49 "1"
       "外国协助没收、返还违法所得及其他涉案财物的,由对外联系机关会同主管机关就有关财物的移交问题与外国进行协商。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 49 "2"
         "对于请求外国协助没收、返还违法所得及其他涉案财物,外国提出分享请求的，分享的数额或者比例，由对外联系机关会同主管机关与外国协商确定。",
         .relatedProvision, "第2款外国提出分享请求时的数额或比例协商确定规则。"⟩]
     methods := [.literal]
     conclusion := "财物移交与外国分享请求的数额或比例均须由对外联系机关会同主管机关与外国协商确定，单方机关不得独自定夺。"
     scopeNote := "镜像对应第54条（中方就外方来请提出分享）。"
     externalFacts := ["移交是否会同与外国协商、外国是否提出分享请求、分享数额或比例是否会同与外国协商确定。"] },
   fun jointTransferNeg foreignRequestedShare jointShareAgreed =>
     (jointTransferNeg, foreignRequestedShare.and jointShareAgreed)⟩

theorem art49_sharing_iff (jt req js : FactStatus) :
    ((art49TransferAndSharingNegotiation.expected jt req js).1 = .established ↔ jt = .established) ∧
    ((art49TransferAndSharingNegotiation.expected jt req js).2 = .established ↔
      req = .established ∧ js = .established) := by
  simp [art49TransferAndSharingNegotiation, FactStatus.and_eq_established_iff]

/-- 第 50 条：外国向我国请求协助没收、返还适用第 48 条按需载明事项。 -/
@[legal_model] def art50InboundConfiscationRequest :
    LegalModel ((ConfiscationContentItem → FactStatus) → (ConfiscationContentItem → FactStatus) →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 50 "1"
       "外国可以请求中华人民共和国协助没收、返还违法所得及其他涉案财物。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 50 "2"
         "外国向中华人民共和国请求协助没收、返还违法所得及其他涉案财物的,请求书及所附材料应当根据需要载明本法第四十八条规定的事项。",
         .relatedProvision, "第2款转致第48条载明事项。"⟩]
     methods := [.literal]
     conclusion := "外国向我国请求没收、返还的申请材料须按第48条根据需要载明。"
     scopeNote := "实质批准与拒绝事由见第51、52、53条。" },
   fun needed included fundsInFI fiDetails =>
     art48ConfiscationContentMet.expected needed included fundsInFI fiDetails⟩

theorem art50_delegates_to_art48 (needed included : ConfiscationContentItem → FactStatus)
    (fi det : FactStatus) :
    art50InboundConfiscationRequest.expected needed included fi det =
      art48ConfiscationContentMet.expected needed included fi det := rfl

/-- 第 51 条：入境没收六项累积批准条件。 -/
@[legal_model, legal_non_action] inductive InboundConfiscationCondition where
  | meetsPrcLawConditions
  | foreignProtectedThirdPartyRights
  | executableAssetsInPrc
  | detailedAssetDescription
  | cannotFullyExecuteInRequestingState
  | otherConditionsByCompetentOrgan
  deriving DecidableEq, Repr

@[legal_model] def inboundConfiscationConditions : LegalModel (List InboundConfiscationCondition) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 51 "1"
       "主管机关经审查认为符合下列条件的,可以同意协助没收违法所得及其他涉案财物，并安排有关办案机关执行:"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 51 "1.1" "（一）没收违法所得及其他涉案财物符合中华人民共和国法律规定的条件；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 51 "1.2" "（二）外国充分保障了利害关系人的相关权利;", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 51 "1.3" "（三）在中华人民共和国有可供执行的财物;", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 51 "1.4" "（四）请求书及所附材料详细描述了请求针对的财物的权属、名称、特性、外形和数量等信息;", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 51 "1.5" "（五）没收在请求国不能执行或者不能完全执行;", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 51 "1.6" "（六）主管机关认为应当满足的其他条件。", .relatedProvision, "第6项。"⟩]
     methods := [.literal]
     conclusion := "六项条件全部具备时主管机关可以同意协助没收并安排办案机关执行。"
     scopeNote := "第6项保留主管机关裁量附加条件，任一项不满足即不得依本条批准。" },
   [.meetsPrcLawConditions, .foreignProtectedThirdPartyRights, .executableAssetsInPrc,
    .detailedAssetDescription, .cannotFullyExecuteInRequestingState,
    .otherConditionsByCompetentOrgan]⟩

@[legal_model] def inboundConfiscationConditionsMapping :
    LegalModel.EnumerationMapping inboundConfiscationConditions where
  entries := [
    ("没收违法所得及其他涉案财物符合中华人民共和国法律规定的条件", [.meetsPrcLawConditions]),
    ("外国充分保障了利害关系人的相关权利", [.foreignProtectedThirdPartyRights]),
    ("在中华人民共和国有可供执行的财物", [.executableAssetsInPrc]),
    ("详细描述了请求针对的财物的权属、名称、特性、外形和数量等信息", [.detailedAssetDescription]),
    ("没收在请求国不能执行或者不能完全执行", [.cannotFullyExecuteInRequestingState]),
    ("主管机关认为应当满足的其他条件", [.otherConditionsByCompetentOrgan])]

@[legal_model] def art51ConfiscationApprovalPermitted :
    LegalModel ((InboundConfiscationCondition → FactStatus) → FactStatus) :=
  ⟨{ inboundConfiscationConditions.reading with
     conclusion := "六项条件全部成立方进入主管机关批准协助没收范围。" },
   fun check => FactStatus.all (inboundConfiscationConditions.expected.map check)⟩

theorem art51_six_conditions_iff (check : InboundConfiscationCondition → FactStatus) :
    art51ConfiscationApprovalPermitted.expected check = .established ↔
      ∀ c : InboundConfiscationCondition, check c = .established := by
  simp only [art51ConfiscationApprovalPermitted, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro hall c
    apply hall (check c)
    refine ⟨c, ?_, rfl⟩
    cases c <;> decide
  · rintro hall _ ⟨c, _, rfl⟩
    exact hall c

/-- 第 52 条入境没收四项可拒绝事由（含第 2 项变卖物/转移后财物除外但书）。 -/
@[legal_model, legal_non_action] inductive ConfiscationRefusalGround where
  | priorJudgmentExecutedOrExecuting
  | assetMissingOrTransferredWithoutProceedsRequest
  | unpaidDomesticDebtOrPendingSuit
  | otherRefusalGround
  deriving DecidableEq, Repr

@[legal_model] def confiscationRefusalGrounds : LegalModel (List ConfiscationRefusalGround) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 52 "1"
       "外国请求协助没收违法所得及其他涉案财物，有下列情形之一的，可以拒绝提供协助，并说明理由："
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 52 "1.1"
         "（一）中华人民共和国或者第三国司法机关已经对请求针对的财物作出生效裁判，并且已经执行完毕或者正在执行；",
         .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 52 "1.2"
         "（二）请求针对的财物不存在，已经毁损、灭失、变卖或者已经转移导致无法执行，但请求没收变卖物或者转移后的财物的除外；",
         .relatedProvision, "第2项及变卖物/转移后财物除外但书。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 52 "1.3"
         "（三）请求针对的人员在中华人民共和国境内有尚未清偿的债务或者尚未了结的诉讼；",
         .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 52 "1.4"
         "（四）其他可以拒绝的情形。",
         .relatedProvision, "第4项。"⟩]
     methods := [.literal]
     conclusion := "四项裁量拒绝事由任一成立均可拒绝协助没收并应说明理由；但第2项中请求没收变卖物或转移后的财物构成明确除外，消除第2项拒绝事由。"
     scopeNote := "第2项但书仅排除第2项本身，不能消除第1、3、4项。" },
   [.priorJudgmentExecutedOrExecuting, .assetMissingOrTransferredWithoutProceedsRequest,
    .unpaidDomesticDebtOrPendingSuit, .otherRefusalGround]⟩

@[legal_model] def confiscationRefusalGroundsMapping :
    LegalModel.EnumerationMapping confiscationRefusalGrounds where
  entries := [
    ("已经对请求针对的财物作出生效裁判，并且已经执行完毕或者正在执行", [.priorJudgmentExecutedOrExecuting]),
    ("请求针对的财物不存在，已经毁损、灭失、变卖或者已经转移导致无法执行", [.assetMissingOrTransferredWithoutProceedsRequest]),
    ("在中华人民共和国境内有尚未清偿的债务或者尚未了结的诉讼", [.unpaidDomesticDebtOrPendingSuit]),
    ("其他可以拒绝的情形", [.otherRefusalGround])]

@[legal_model] structure Art52RefusalFacts where
  priorEffectiveJudgmentExecutingOrDone : FactStatus
  assetUnavailableDueToMissingOrTransferred : FactStatus
  requestsProceedsOrTransferredAsset : FactStatus
  unpaidDomesticDebt : FactStatus
  pendingDomesticSuit : FactStatus
  otherGround : FactStatus

@[legal_model] def art52MayRefuseConfiscation : LegalModel (Art52RefusalFacts → FactStatus) :=
  ⟨{ confiscationRefusalGrounds.reading with
     conclusion := "第1项生效裁判已执行或正在执行、第2项财物无法执行且非请求没收变卖物或转移后财物、第3项境内未清债务或未结诉讼、第4项其他事由，任一成立即具拒绝裁量依据。"
     externalFacts := ["既有裁判与执行状态、财物不可执行事实、是否请求没收变卖物或转移后财物、境内债务诉讼及其他事由。"] },
   fun f =>
     let g : ConfiscationRefusalGround → FactStatus
       | .priorJudgmentExecutedOrExecuting => f.priorEffectiveJudgmentExecutingOrDone
       | .assetMissingOrTransferredWithoutProceedsRequest =>
           f.assetUnavailableDueToMissingOrTransferred.and f.requestsProceedsOrTransferredAsset.not
       | .unpaidDomesticDebtOrPendingSuit => f.unpaidDomesticDebt.or f.pendingDomesticSuit
       | .otherRefusalGround => f.otherGround
     (confiscationRefusalGrounds.expected.map g).foldr FactStatus.or .negated⟩

theorem art52_proceeds_exception_and_refusal_iff (f : Art52RefusalFacts) :
    art52MayRefuseConfiscation.expected f = .established ↔
      f.priorEffectiveJudgmentExecutingOrDone = .established ∨
      (f.assetUnavailableDueToMissingOrTransferred = .established ∧
       f.requestsProceedsOrTransferredAsset = .negated) ∨
      f.unpaidDomesticDebt = .established ∨
      f.pendingDomesticSuit = .established ∨
      f.otherGround = .established := by
  simp [art52MayRefuseConfiscation, confiscationRefusalGrounds, or_eq_established_iff,
    FactStatus.and_eq_established_iff, not_eq_established_iff, or_assoc]

/-! ## 第八章（第 55、57 至 62、65 至 66 条）：移管被判刑人 -/

/-- 被判刑人法定列举国籍分类：中国籍与外国籍。输入为 `none` 时表示无国籍或非双方国民等范围外情形，
用于检验第 55、62 条双向移管主体的国籍边界。 -/
@[legal_model, legal_non_action] inductive SentencedPersonNationality where
  | prcNational
  | foreignNational
  deriving DecidableEq, Repr

/-- 第 55、62 条法定国籍范围（明确区隔外国籍与中国籍）。 -/
@[legal_model] def transferNationalities : LegalModel (List SentencedPersonNationality) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 55 "1"
       "外国可以向中华人民共和国请求移管外国籍被判刑人，中华人民共和国可以向外国请求移管外国籍被判刑人。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 62 "1"
         "中华人民共和国可以向外国请求移管中国籍被判刑人，外国可以请求中华人民共和国移管中国籍被判刑人。移管的具体条件和办理程序，参照本章第一节的有关规定执行。",
         .relatedProvision, "第62条规定移管中国籍被判刑人。"⟩]
     methods := [.literal]
     conclusion := "第55条仅覆盖向外国移管外国籍被判刑人，第62条仅覆盖向中国移管中国籍被判刑人；无国籍人（输入 none）不在两项条文明文列举范围内。"
     scopeNote := "此处仅刻画两项条文的国籍主体范围边界，不推定无国籍人绝对不能依据专门条约安排。" },
   [.foreignNational, .prcNational]⟩

@[legal_model] def transferNationalitiesMapping :
    LegalModel.EnumerationMapping transferNationalities where
  entries := [
    ("外国籍被判刑人", [.foreignNational]),
    ("中国籍被判刑人", [.prcNational])]

/-- 第 55 条向外国移管入口及第 62 条向中国移管入口：`(可依第55条移出, 可依第62条移回)`。
输入 `none` 表示无国籍被判刑人，两条款字面主体国籍要件均不成立。 -/
@[legal_model] def art55And62NationalityEligibility :
    LegalModel (Option SentencedPersonNationality → FactStatus × FactStatus) :=
  ⟨{ transferNationalities.reading with
     conclusion := "外国籍被判刑人进入第55条移出范围，中国籍被判刑人进入第62条移回范围，无国籍被判刑人（none）在两条款字面下均不满足主体国籍要件。"
     externalFacts := ["被判刑人的法定国籍状态（some .prcNational / some .foreignNational / none 无国籍）。"] },
   fun nat =>
     match nat with
     | some .foreignNational => (.established, .negated)
     | some .prcNational => (.negated, .established)
     | none => (.negated, .negated)⟩

/-- 反隐藏冲突边界定理（第 55 条 × 第 62 条）：
无国籍被判刑人（`none`）既不满足第 55 条向外国移管的“外国籍”主体要件，也不满足第 62 条向中国移管的“中国籍”主体要件，
呈现法定国籍封闭边界（具体定性留待法学复核区分有意留白或解释空白）。 -/
theorem art55_art62_nationality_symmetry_and_stateless_gap :
    art55And62NationalityEligibility.expected (some .foreignNational) = (.established, .negated) ∧
    art55And62NationalityEligibility.expected (some .prcNational) = (.negated, .established) ∧
    art55And62NationalityEligibility.expected none = (.negated, .negated) := by
  decide

/-- 第 62 条中国籍被判刑人移回入口的充分必要条件：当且仅当被判刑人为中国籍时成立。 -/
theorem art62_prc_national_return_transfer_iff (n : Option SentencedPersonNationality) :
    (art55And62NationalityEligibility.expected n).2 = .established ↔ n = some .prcNational := by
  cases n with
  | none => decide
  | some k => cases k <;> decide

/-- 第 57 条移管请求书根据需要载明的六类事项。 -/
@[legal_model, legal_non_action] inductive TransferContentItem where
  | requestingOrganName
  | personIdentityInfo
  | placeOfImprisonment
  | basisAndReasonsForTransfer
  | writtenConsentDeclaration
  | otherTransferMatters
  deriving DecidableEq, Repr

@[legal_model] def transferContentItems : LegalModel (List TransferContentItem) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 57 "1"
       "请求向外国移管被判刑人的，请求书及所附材料应当根据需要载明下列事项："
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 57 "1.1" "（一）请求机关的名称；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 57 "1.2" "（二）被请求移管的被判刑人的姓名、性别、国籍、身份信息和其他资料；", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 57 "1.3" "（三）被判刑人的服刑场所；", .relatedProvision, "第3项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 57 "1.4" "（四）请求移管的依据和理由；", .relatedProvision, "第4项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 57 "1.5" "（五）被判刑人或者其代理人同意移管的书面声明；", .relatedProvision, "第5项。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 57 "1.6" "（六）其他事项。", .relatedProvision, "第6项。"⟩]
     methods := [.literal]
     conclusion := "移管被判刑人请求书及所附材料按“根据需要”核验六项载明内容。"
     scopeNote := "第62条向中国移管参照适用本条清单。" },
   [.requestingOrganName, .personIdentityInfo, .placeOfImprisonment,
    .basisAndReasonsForTransfer, .writtenConsentDeclaration, .otherTransferMatters]⟩

@[legal_model] def transferContentItemsMapping :
    LegalModel.EnumerationMapping transferContentItems where
  entries := [
    ("请求机关的名称", [.requestingOrganName]),
    ("被请求移管的被判刑人的姓名、性别、国籍、身份信息和其他资料", [.personIdentityInfo]),
    ("被判刑人的服刑场所", [.placeOfImprisonment]),
    ("请求移管的依据和理由", [.basisAndReasonsForTransfer]),
    ("被判刑人或者其代理人同意移管的书面声明", [.writtenConsentDeclaration]),
    ("其他事项", [.otherTransferMatters])]

@[legal_model] def art57TransferContentMet :
    LegalModel ((TransferContentItem → FactStatus) → (TransferContentItem → FactStatus) → FactStatus) :=
  ⟨{ transferContentItems.reading with
     conclusion := "本案所需各项均须在移管请求书及附件中载明。" },
   fun needed included =>
     FactStatus.all (transferContentItems.expected.map fun i =>
       match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined)⟩

theorem art57_transfer_content_iff (needed included : TransferContentItem → FactStatus) :
    art57TransferContentMet.expected needed included = .established ↔
      ∀ i : TransferContentItem,
        needed i = .negated ∨ (needed i = .established ∧ included i = .established) := by
  simp only [art57TransferContentMet, FactStatus.all_eq_established_iff, List.mem_map]
  constructor
  · intro hall i
    have hmem : i ∈ transferContentItems.expected := by cases i <;> decide
    have hi := hall _ ⟨i, hmem, rfl⟩
    cases hn : needed i <;> simp [hn] at hi ⊢
    exact hi
  · rintro hall _ ⟨i, _, rfl⟩
    rcases hall i with hneg | ⟨hest, hinc⟩
    · simp [hneg]
    · simp [hest, hinc]

/-- 第 58 条：主管机关应当核实被判刑人移管意愿，外国请求派员核实的可以作出安排。 -/
@[legal_model] def art58ConsentVerification :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 58 "1"
       "主管机关应当对被判刑人的移管意愿进行核实。外国请求派员对被判刑人的移管意愿进行核实的，主管机关可以作出安排。"
     methods := [.literal]
     conclusion := "主管机关核实被判刑人意愿属强制义务；外方请求派员核实时主管机关可裁量安排。"
     scopeNote := "分项输出强制核实履职状态与外方派员核实安排许可。"
     externalFacts := ["主管机关是否已核实移管意愿、外国是否请求派员核实。"] },
   fun verifiedByCompetentOrgan foreignRequestedObserver =>
     (verifiedByCompetentOrgan, foreignRequestedObserver)⟩

theorem art58_verification_iff (v r : FactStatus) :
    ((art58ConsentVerification.expected v r).1 = .established ↔ v = .established) ∧
    ((art58ConsentVerification.expected v r).2 = .established ↔ r = .established) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- 第 59 条：主管机关会同相关主管部门决定移管；同意外国移管请求后，对外联系机关须书面通知请求国与被判刑人双主体。 -/
@[legal_model] structure Art59DecisionFacts where
  jointDecisionWithRelevantDepts : FactStatus
  approvedForeignRequest : FactStatus
  writtenNoticeToRequestingState : FactStatus
  writtenNoticeToSentencedPerson : FactStatus

@[legal_model] def art59DecisionAndDualWrittenNotice :
    LegalModel (Art59DecisionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 59 "1"
       "外国向中华人民共和国提出移管被判刑人的请求的，或者主管机关认为需要向外国提出移管被判刑人的请求的，主管机关应当会同相关主管部门，作出是否同意外国请求或者向外国提出请求的决定。作出同意外国移管请求的决定后，对外联系机关应当书面通知请求国和被判刑人。"
     methods := [.literal]
     conclusion := "移管决定须由主管机关会同相关主管部门作出；作出同意外国请求决定后，对外联系机关须同时书面通知请求国和被判刑人本人。"
     scopeNote := "仅通知请求国而漏书面通知被判刑人（或反之）均不满足第59条后句通知义务。"
     externalFacts := ["是否会同相关主管部门决定、是否同意外国移管请求、是否分别书面通知请求国与被判刑人。"] },
   fun f =>
     let noticeOk := match f.approvedForeignRequest with
       | .established => f.writtenNoticeToRequestingState.and f.writtenNoticeToSentencedPerson
       | .negated => .established
       | .undetermined => .undetermined
     (f.jointDecisionWithRelevantDepts, f.jointDecisionWithRelevantDepts.and noticeOk)⟩

theorem art59_dual_written_notice_iff (f : Art59DecisionFacts)
    (happ : f.approvedForeignRequest = .established) :
    (art59DecisionAndDualWrittenNotice.expected f).2 = .established ↔
      f.jointDecisionWithRelevantDepts = .established ∧
      f.writtenNoticeToRequestingState = .established ∧
      f.writtenNoticeToSentencedPerson = .established := by
  simp [art59DecisionAndDualWrittenNotice, happ, FactStatus.and_eq_established_iff]

theorem art59_decision_and_notice_complete_iff (f : Art59DecisionFacts) :
    (art59DecisionAndDualWrittenNotice.expected f).1 = f.jointDecisionWithRelevantDepts ∧
    ((art59DecisionAndDualWrittenNotice.expected f).2 = .established ↔
      f.jointDecisionWithRelevantDepts = .established ∧
      (f.approvedForeignRequest = .negated ∨
       (f.approvedForeignRequest = .established ∧
        f.writtenNoticeToRequestingState = .established ∧
        f.writtenNoticeToSentencedPerson = .established))) := by
  refine ⟨rfl, ?_⟩
  cases ha : f.approvedForeignRequest <;>
    simp [art59DecisionAndDualWrittenNotice, ha, FactStatus.and_eq_established_iff]

/-- 第 60 条：主管机关指定刑罚执行机关执行移管，并与外国协商确定移交时间、地点、方式等执行事项。 -/
@[legal_model] def art60TransferExecutionCompliant :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 60 "1"
       "移管被判刑人由主管机关指定刑罚执行机关执行。移交被判刑人的时间、地点、方式等执行事项，由主管机关与外国协商确定。"
     methods := [.literal]
     conclusion := "执行移管须满足指定刑罚执行机关以及主管机关与外国协商确定移交时间、地点、方式等执行事项两要件。"
     scopeNote := "条文未限定移交协商完成天数，具体执行安排待双方协商。"
     externalFacts := ["是否已由主管机关指定刑罚执行机关、移交事项是否经主管机关与外国协商确定。"] },
   fun organDesignated logisticsNegotiated => organDesignated.and logisticsNegotiated⟩

theorem art60_execution_iff (d l : FactStatus) :
    art60TransferExecutionCompliant.expected d l = .established ↔
      d = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff d l

/-- 第 61 条与第 66 条：移管后对原生效判决申诉的专属管辖国镜像对称规则。 -/
@[legal_model, legal_non_action] inductive AppealCourtJurisdiction where
  | prcCompetentCourt
  | foreignCompetentCourt
  deriving DecidableEq, Repr

@[legal_model] def appealCourtJurisdictions : LegalModel (List AppealCourtJurisdiction) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 61 "1"
       "被判刑人移管后对原生效判决提出申诉的，应当向中华人民共和国有管辖权的人民法院提出。"
     supporting := [
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 61 "2"
         "人民法院变更或者撤销原生效判决的，应当及时通知外国。", .relatedProvision,
         "第61条第2款变更撤销后及时通知外国义务。"⟩,
       ⟨.inEdition ⟨"cn_09_010", "2018-10-26"⟩ 66 "1"
         "被判刑人移管回国后对外国法院判决的申诉，应当向外国有管辖权的法院提出。",
         .relatedProvision, "第66条移管回国后对外国判决申诉由外国有管辖权法院专属管辖。"⟩]
     methods := [.literal]
     conclusion := "原判国保留对原生效判决申诉的专属管辖权：移出中国的向中国有管辖权法院申诉（变更撤销须及时通知外国），移回中国的向外国有管辖权法院申诉。"
     scopeNote := "两国法院申诉管辖严格互斥、镜像对称。" },
   [.prcCompetentCourt, .foreignCompetentCourt]⟩

@[legal_model] def appealCourtJurisdictionsMapping :
    LegalModel.EnumerationMapping appealCourtJurisdictions where
  entries := [
    ("中华人民共和国有管辖权的人民法院", [.prcCompetentCourt]),
    ("外国有管辖权的法院", [.foreignCompetentCourt])]

/-- 第 61 条移出后申诉：专属中国有管辖权法院，且若原判决变更或撤销须及时通知外国。 -/
@[legal_model] def art61OutboundAppealAndNotice :
    LegalModel (AppealCourtJurisdiction → FactStatus → FactStatus × FactStatus) :=
  ⟨{ appealCourtJurisdictions.reading with
     conclusion := "向外国移管后对我国原生效判决的申诉仅能向我国有管辖权法院提出；变更或撤销原判时须及时通知外国。"
     externalFacts := ["受理申诉法院归属、原生效判决是否被变更或撤销。"] },
   fun forum judgmentModifiedOrVacated =>
     (FactStatus.ofBool (forum == .prcCompetentCourt), judgmentModifiedOrVacated)⟩

/-- 第 66 条移回后申诉：专属外国有管辖权法院。 -/
@[legal_model] def art66InboundAppealForum : LegalModel (AppealCourtJurisdiction → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 66 "1"
       "被判刑人移管回国后对外国法院判决的申诉，应当向外国有管辖权的法院提出。"
     methods := [.literal]
     conclusion := "移管回国后对外国法院原判的申诉仅得向外国有管辖权法院提出，我国法院不受理对外国原判的申诉。"
     scopeNote := "区别于第64条刑罚转换裁定（我国终审裁定）及第65条回国后刑罚执行事务。" },
   fun forum => FactStatus.ofBool (forum == .foreignCompetentCourt)⟩

theorem art61_art66_exclusive_appeal_symmetry (j : AppealCourtJurisdiction) (m : FactStatus) :
    ((art61OutboundAppealAndNotice.expected j m).1 = .established ↔ j = .prcCompetentCourt) ∧
    ((art61OutboundAppealAndNotice.expected j m).2 = .established ↔ m = .established) ∧
    (art66InboundAppealForum.expected j = .established ↔ j = .foreignCompetentCourt) ∧
    ¬ ((art61OutboundAppealAndNotice.expected j m).1 = .established ∧
       art66InboundAppealForum.expected j = .established) := by
  cases j <;> simp [art61OutboundAppealAndNotice, art66InboundAppealForum, FactStatus.ofBool]
  all_goals decide

/-- 第 66 条移管回国后对外国原判申诉专属管辖的充分必要条件。 -/
theorem art66_foreign_judgment_appeal_exclusive_iff (j : AppealCourtJurisdiction) :
    art66InboundAppealForum.expected j = .established ↔ j = .foreignCompetentCourt := by
  cases j <;> decide

/-- 第 65 条：依刑罚转换裁定收监执行，以及减刑、假释、暂予监外执行均适用中华人民共和国法律。 -/
@[legal_model] def art65PostConversionExecution :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 65 "1"
       "刑罚执行机关根据刑罚转换裁定将移管回国的被判刑人收监执行刑罚。刑罚执行以及减刑、假释、暂予监外执行等，依照中华人民共和国法律办理。"
     methods := [.literal]
     conclusion := "须以法院已作出刑罚转换裁定为收监执行前提，后续刑罚执行及减刑、假释、暂予监外执行一律适用中华人民共和国法律。"
     scopeNote := "未作刑罚转换裁定前仍属第63条先行关押阶段，不进入本条正式收监执行。"
     externalFacts := ["法院是否已作出刑罚转换裁定、执行与减刑假释等是否依照中国法律办理。"] },
   fun hasConversionRuling followsPrcLaw => hasConversionRuling.and followsPrcLaw⟩

theorem art65_execution_iff (r p : FactStatus) :
    art65PostConversionExecution.expected r p = .established ↔
      r = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff r p

/-! ## 第九章（第 67 至 70 条）：附则 -/

/-- 第 67 条：中华人民共和国与有关国际组织开展刑事司法协助，参照本法规定。 -/
@[legal_model] def art67IntlOrgReferenceApplies : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 67 "1"
       "中华人民共和国与有关国际组织开展刑事司法协助,参照本法规定。"
     methods := [.literal]
     conclusion := "中国与有关国际组织开展刑事司法协助时，参照适用本法规定。"
     scopeNote := "“参照”区别于国家间直接适用，具体国际组织条约或特权豁免另核。"
     externalFacts := ["协助相对方是否为与我国开展刑事司法协助的有关国际组织。"] },
   fun withRelevantIntlOrg => withRelevantIntlOrg⟩

theorem art67_intl_org_iff (o : FactStatus) :
    art67IntlOrgReferenceApplies.expected o = .established ↔ o = .established := Iff.rfl

/-- 第 68 条：公证和认证事宜——有条约规定依条约，无条约或条约无规定按互惠原则办理。 -/
@[legal_model, legal_non_action] inductive AuthenticationRule where
  | byTreaty
  | byReciprocity
  deriving DecidableEq, Repr

@[legal_model] def authenticationRules : LegalModel (List AuthenticationRule) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 68 "1"
       "向中华人民共和国提出的刑事司法协助请求或者应中华人民共和国请求提供的文件和证据材料,按照条约的规定办理公证和认证事宜。没有条约或者条约没有规定的,按照互惠原则办理。"
     methods := [.literal]
     conclusion := "文件和证据材料的公证认证优先按条约办理，无条约或条约无规定时按互惠原则办理。"
     scopeNote := "条约是否有规定未核定时返回 none。" },
   [.byTreaty, .byReciprocity]⟩

@[legal_model] def authenticationRulesMapping :
    LegalModel.EnumerationMapping authenticationRules where
  entries := [
    ("按照条约的规定办理公证和认证事宜", [.byTreaty]),
    ("按照互惠原则办理", [.byReciprocity])]

@[legal_model] def art68SelectAuthenticationRule :
    LegalModel (FactStatus → Option AuthenticationRule) :=
  ⟨{ authenticationRules.reading with
     conclusion := "条约有公证认证规定时依条约，确认无条约或条约无规定时依互惠原则。"
     externalFacts := ["是否存在条约且条约对公证和认证作出规定。"] },
   fun treatyProvides =>
     match treatyProvides with
     | .established => some .byTreaty
     | .negated => some .byReciprocity
     | .undetermined => none⟩

theorem art68_authentication_iff (t : FactStatus) :
    (art68SelectAuthenticationRule.expected t = some .byTreaty ↔ t = .established) ∧
    (art68SelectAuthenticationRule.expected t = some .byReciprocity ↔ t = .negated) ∧
    (art68SelectAuthenticationRule.expected t = none ↔ t = .undetermined) := by
  cases t <;> decide

/-- 第 69 条：刑事司法协助条约法定外延（三类条约形态 × 缔结或共同参加）。 -/
@[legal_model] structure Art69TreatyDefFacts where
  concludedByPrcAndForeign : FactStatus
  jointlyAccededByPrcAndForeign : FactStatus
  isMutualLegalAssistanceTreaty : FactStatus
  isSentencedPersonTransferTreaty : FactStatus
  isOtherTreatyWithRelevantClause : FactStatus

@[legal_model] def art69QualifiesAsAssistanceTreaty : LegalModel (Art69TreatyDefFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 69 "1"
       "本法所称刑事司法协助条约，是指中华人民共和国与外国缔结或者共同参加的刑事司法协助条约、移管被判刑人条约或者载有刑事司法协助、移管被判刑人条款的其他条约。"
     methods := [.literal]
     conclusion := "须为中外国缔结或共同参加，且属于刑事司法协助条约、移管被判刑人条约或载有相应条款的其他条约之一。"
     scopeNote := "专用于本法内部条约定义，较《引渡法》第6条明确纳入移管被判刑人条约及相应条款。"
     externalFacts := ["缔结或共同参加关系，以及所属条约类别或是否载有相应条款。"] },
   fun f =>
     (f.concludedByPrcAndForeign.or f.jointlyAccededByPrcAndForeign).and
       (f.isMutualLegalAssistanceTreaty.or
         (f.isSentencedPersonTransferTreaty.or f.isOtherTreatyWithRelevantClause))⟩

theorem art69_treaty_def_iff (f : Art69TreatyDefFacts) :
    art69QualifiesAsAssistanceTreaty.expected f = .established ↔
      (f.concludedByPrcAndForeign = .established ∨ f.jointlyAccededByPrcAndForeign = .established) ∧
      (f.isMutualLegalAssistanceTreaty = .established ∨
       f.isSentencedPersonTransferTreaty = .established ∨
       f.isOtherTreatyWithRelevantClause = .established) := by
  simp [art69QualifiesAsAssistanceTreaty, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

/-- 第 70 条：本法自公布之日起施行（2018 年 10 月 26 日通过并公布施行）。
仅作生效公历日期边界校验，不构成统一登记的 `TemporalValidity.Directive`。 -/
@[legal_model] def art70EffectiveOnDate : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_010", "2018-10-26"⟩ 70 "1"
       "本法自公布之日起施行。"
     methods := [.literal]
     conclusion := "《中华人民共和国国际刑事司法协助法》自2018年10月26日起施行；有效公历日期不早于2018年10月26日即落入施行日起范围。"
     scopeNote := "无效日期保持未决；过渡适用与历史案件溯及力另核。"
     externalFacts := ["待核验的公历日期。"] },
   fun queryDay =>
     if !queryDay.valid then .undetermined
     else FactStatus.ofBool ((Ymd.mk 2018 10 26).le queryDay)⟩

theorem art70_effective_date_boundary :
    art70EffectiveOnDate.expected ⟨2018, 10, 25⟩ = .negated ∧
    art70EffectiveOnDate.expected ⟨2018, 10, 26⟩ = .established ∧
    art70EffectiveOnDate.expected ⟨2026, 12, 18⟩ = .established ∧
    art70EffectiveOnDate.expected ⟨2018, 2, 29⟩ = .undetermined := by
  decide

theorem art70_effective_on_date_iff (d : Ymd) :
    (d.valid = false → art70EffectiveOnDate.expected d = .undetermined) ∧
    (d.valid = true →
      (art70EffectiveOnDate.expected d = .established ↔ (Ymd.mk 2018 10 26).le d = true) ∧
      (art70EffectiveOnDate.expected d = .negated ↔ (Ymd.mk 2018 10 26).le d = false)) := by
  refine ⟨fun hv => by simp [art70EffectiveOnDate, hv], fun hv => ?_⟩
  cases hle : (Ymd.mk 2018 10 26).le d <;>
    simp [art70EffectiveOnDate, hv, hle, FactStatus.ofBool]

/-! ## 三态否定与完整刻画补充定理 -/

theorem art39_outbound_seizure_negated_iff (f : Art39OutboundSeizureFacts) :
    ((art39OutboundSeizure.expected f).1 = .negated ↔
      f.preparedRequestAndMaterials = .negated ∨
      f.approvedByCompetentOrgan = .negated ∨
      f.submittedByLiaisonOrgan = .negated) ∧
    ((art39OutboundSeizure.expected f).2 = .negated ↔
      f.foreignHasSpecialReq = .established ∧
      (f.violatesBasicPrinciples = .established ∨
       (f.requiresJudicialDecision = .established ∧ f.decidedByPeopleCourt = .negated))) := by
  constructor
  · simp [art39OutboundSeizure, FactStatus.all, FactStatus.and_eq_negated_iff]
  · rcases f with ⟨p, a, s, sp, viol, reqJ, decC⟩
    cases sp <;> cases reqJ <;>
      simp [art39OutboundSeizure, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art40_seizure_content_negated_iff
    (needed included : SeizureContentItem → FactStatus) (fundsInFI fiDetails : FactStatus) :
    art40SeizureContentMet.expected needed included fundsInFI fiDetails = .negated ↔
      (∃ i : SeizureContentItem, needed i = .established ∧ included i = .negated) ∨
      (fundsInFI = .established ∧ fiDetails = .negated) := by
  have item_neg : ∀ i : SeizureContentItem,
      (match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined) = .negated ↔
      needed i = .established ∧ included i = .negated := by
    intro i
    cases needed i <;> simp
  have fi_neg :
      (match fundsInFI with
       | .established => fiDetails
       | .negated => .established
       | .undetermined => .undetermined) = .negated ↔
      fundsInFI = .established ∧ fiDetails = .negated := by
    cases fundsInFI <;> simp
  simp only [art40SeizureContentMet, seizureContentItems, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, item_neg, fi_neg, reduceCtorEq, or_false]
  constructor
  · rintro ((h | h | h | h | h) | h)
    · exact Or.inl ⟨.ownershipNameNatureShapeQuantity, h⟩
    · exact Or.inl ⟨.locationAndFinancialInstitutionInfo, h⟩
    · exact Or.inl ⟨.relatedLegalInstrumentCopies, h⟩
    · exact Or.inl ⟨.seizureAndThirdPartyRightsLaw, h⟩
    · exact Or.inl ⟨.otherHelpfulMaterials, h⟩
    · exact Or.inr h
  · rintro (⟨i, hi⟩ | h)
    · cases i <;> simp [hi]
    · exact Or.inr h

theorem art41_followup_negated_iff (e n r : FactStatus) :
    ((art41OutboundSeizureFollowUp.expected e n r).1 = .negated ↔
      ¬ (n = .established ∧ r = .established) ∧ (e = .negated ∨ n = .negated)) ∧
    ((art41OutboundSeizureFollowUp.expected e n r).2 = .negated ↔
      r = .negated) := by
  cases e <;> cases n <;> cases r <;> decide

theorem art42_inbound_seizure_request_negated_iff (inPrc : FactStatus)
    (needed included : SeizureContentItem → FactStatus) (fi det : FactStatus) :
    art42InboundSeizureRequestValid.expected inPrc needed included fi det = .negated ↔
      inPrc = .negated ∨
      (∃ i : SeizureContentItem, needed i = .established ∧ included i = .negated) ∨
      (fi = .established ∧ det = .negated) := by
  simp [art42InboundSeizureRequestValid, FactStatus.and_eq_negated_iff,
    art40_seizure_content_negated_iff]

theorem art43_five_conditions_negated_iff (check : InboundSeizureCondition → FactStatus) :
    art43SeizureApprovalPermitted.expected check = .negated ↔
      ∃ c : InboundSeizureCondition, check c = .negated := by
  simp only [art43SeizureApprovalPermitted, inboundSeizureConditions, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨.meetsPrcLawConditions, h⟩
    · exact ⟨.relatedToForeignCriminalProceeding, h⟩
    · exact ⟨.assetEligibleForMeasure, h⟩
    · exact ⟨.noHarmToThirdPartyRights, h⟩
    · exact ⟨.noHarmToDomesticProceedings, h⟩
  · rintro ⟨c, hc⟩
    cases c <;> simp [hc]

theorem art46_compensation_negated_iff (c i h : FactStatus) :
    art46CompensationClaimPermitted.expected c i h = .negated ↔
      c = .negated ∨ i = .negated ∨ h = .negated := by
  simp [art46CompensationClaimPermitted, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art47_outbound_confiscation_negated_iff (f : Art47OutboundConfiscationFacts) :
    ((art47OutboundConfiscation.expected f).2.1 = .negated ↔
      f.restitutionJointWithConfiscation = .negated ∧
      f.restitutionSubmittedSeparately = .negated) ∧
    ((art47OutboundConfiscation.expected f).2.2 = .negated ↔
      f.foreignHasSpecialReqOnRestitution = .established ∧
      (f.violatesBasicPrinciples = .established ∨
       (f.requiresJudicialDecision = .established ∧ f.decidedByPeopleCourt = .negated))) := by
  constructor
  · simp [art47OutboundConfiscation, FactStatus.or_eq_negated_iff]
  · rcases f with ⟨pas, rj, rs, sp, viol, reqJ, decC⟩
    cases sp <;> cases reqJ <;>
      simp [art47OutboundConfiscation, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art48_confiscation_content_negated_iff
    (needed included : ConfiscationContentItem → FactStatus) (fundsInFI fiDetails : FactStatus) :
    art48ConfiscationContentMet.expected needed included fundsInFI fiDetails = .negated ↔
      (∃ i : ConfiscationContentItem, needed i = .established ∧ included i = .negated) ∨
      (fundsInFI = .established ∧ fiDetails = .negated) := by
  have item_neg : ∀ i : ConfiscationContentItem,
      (match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined) = .negated ↔
      needed i = .established ∧ included i = .negated := by
    intro i
    cases needed i <;> simp
  have fi_neg :
      (match fundsInFI with
       | .established => fiDetails
       | .negated => .established
       | .undetermined => .undetermined) = .negated ↔
      fundsInFI = .established ∧ fiDetails = .negated := by
    cases fundsInFI <;> simp
  simp only [art48ConfiscationContentMet, confiscationContentItems, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, item_neg, fi_neg, reduceCtorEq, or_false]
  constructor
  · rintro ((h | h | h | h | h | h) | h)
    · exact Or.inl ⟨.assetNameNatureShapeQuantity, h⟩
    · exact Or.inl ⟨.locationAndFinancialInstitutionInfo, h⟩
    · exact Or.inl ⟨.reasonAndOwnershipProof, h⟩
    · exact Or.inl ⟨.relatedLegalInstrumentCopies, h⟩
    · exact Or.inl ⟨.confiscationAndThirdPartyRightsLaw, h⟩
    · exact Or.inl ⟨.otherHelpfulMaterials, h⟩
    · exact Or.inr h
  · rintro (⟨i, hi⟩ | h)
    · cases i <;> simp [hi]
    · exact Or.inr h

theorem art49_sharing_negated_iff (jt req js : FactStatus) :
    ((art49TransferAndSharingNegotiation.expected jt req js).1 = .negated ↔ jt = .negated) ∧
    ((art49TransferAndSharingNegotiation.expected jt req js).2 = .negated ↔
      req = .negated ∨ js = .negated) := by
  simp [art49TransferAndSharingNegotiation, FactStatus.and_eq_negated_iff]

theorem art50_inbound_confiscation_negated_iff
    (needed included : ConfiscationContentItem → FactStatus) (fundsInFI fiDetails : FactStatus) :
    art50InboundConfiscationRequest.expected needed included fundsInFI fiDetails = .negated ↔
      (∃ i : ConfiscationContentItem, needed i = .established ∧ included i = .negated) ∨
      (fundsInFI = .established ∧ fiDetails = .negated) :=
  art48_confiscation_content_negated_iff needed included fundsInFI fiDetails

theorem art51_six_conditions_negated_iff (check : InboundConfiscationCondition → FactStatus) :
    art51ConfiscationApprovalPermitted.expected check = .negated ↔
      ∃ c : InboundConfiscationCondition, check c = .negated := by
  simp only [art51ConfiscationApprovalPermitted, inboundConfiscationConditions, List.map,
    FactStatus.all, FactStatus.and_eq_negated_iff, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨.meetsPrcLawConditions, h⟩
    · exact ⟨.foreignProtectedThirdPartyRights, h⟩
    · exact ⟨.executableAssetsInPrc, h⟩
    · exact ⟨.detailedAssetDescription, h⟩
    · exact ⟨.cannotFullyExecuteInRequestingState, h⟩
    · exact ⟨.otherConditionsByCompetentOrgan, h⟩
  · rintro ⟨c, hc⟩
    cases c <;> simp [hc]

theorem art52_proceeds_exception_and_refusal_negated_iff (f : Art52RefusalFacts) :
    art52MayRefuseConfiscation.expected f = .negated ↔
      f.priorEffectiveJudgmentExecutingOrDone = .negated ∧
      (f.assetUnavailableDueToMissingOrTransferred = .negated ∨
       f.requestsProceedsOrTransferredAsset = .established) ∧
      f.unpaidDomesticDebt = .negated ∧
      f.pendingDomesticSuit = .negated ∧
      f.otherGround = .negated := by
  simp [art52MayRefuseConfiscation, confiscationRefusalGrounds, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, and_assoc]

theorem art57_transfer_content_negated_iff
    (needed included : TransferContentItem → FactStatus) :
    art57TransferContentMet.expected needed included = .negated ↔
      ∃ i : TransferContentItem, needed i = .established ∧ included i = .negated := by
  have item_neg : ∀ i : TransferContentItem,
      (match needed i with
       | .established => included i
       | .negated => .established
       | .undetermined => .undetermined) = .negated ↔
      needed i = .established ∧ included i = .negated := by
    intro i
    cases needed i <;> simp
  simp only [art57TransferContentMet, transferContentItems, List.map, FactStatus.all,
    FactStatus.and_eq_negated_iff, item_neg, reduceCtorEq, or_false]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨.requestingOrganName, h⟩
    · exact ⟨.personIdentityInfo, h⟩
    · exact ⟨.placeOfImprisonment, h⟩
    · exact ⟨.basisAndReasonsForTransfer, h⟩
    · exact ⟨.writtenConsentDeclaration, h⟩
    · exact ⟨.otherTransferMatters, h⟩
  · rintro ⟨i, hi⟩
    cases i <;> simp [hi]

theorem art58_verification_negated_iff (v r : FactStatus) :
    ((art58ConsentVerification.expected v r).1 = .negated ↔ v = .negated) ∧
    ((art58ConsentVerification.expected v r).2 = .negated ↔ r = .negated) := by
  simp [art58ConsentVerification]

theorem art59_decision_and_notice_negated_iff (f : Art59DecisionFacts) :
    (art59DecisionAndDualWrittenNotice.expected f).2 = .negated ↔
      f.jointDecisionWithRelevantDepts = .negated ∨
      (f.approvedForeignRequest = .established ∧
       (f.writtenNoticeToRequestingState = .negated ∨
        f.writtenNoticeToSentencedPerson = .negated)) := by
  rcases f with ⟨joint, app, nReq, nPers⟩
  cases app <;>
    simp [art59DecisionAndDualWrittenNotice, FactStatus.and_eq_negated_iff]

theorem art60_execution_negated_iff (d l : FactStatus) :
    art60TransferExecutionCompliant.expected d l = .negated ↔
      d = .negated ∨ l = .negated := by
  simp [art60TransferExecutionCompliant, FactStatus.and_eq_negated_iff]

theorem art61_art66_exclusive_appeal_negated_iff
    (j : AppealCourtJurisdiction) (m : FactStatus) :
    ((art61OutboundAppealAndNotice.expected j m).1 = .negated ↔ j ≠ .prcCompetentCourt) ∧
    ((art61OutboundAppealAndNotice.expected j m).2 = .negated ↔ m = .negated) ∧
    (art66InboundAppealForum.expected j = .negated ↔ j ≠ .foreignCompetentCourt) := by
  cases j <;> cases m <;> decide

theorem art65_execution_negated_iff (r p : FactStatus) :
    art65PostConversionExecution.expected r p = .negated ↔
      r = .negated ∨ p = .negated := by
  simp [art65PostConversionExecution, FactStatus.and_eq_negated_iff]

theorem art67_intl_org_negated_iff (o : FactStatus) :
    art67IntlOrgReferenceApplies.expected o = .negated ↔ o = .negated := by
  rfl

theorem art69_treaty_def_negated_iff (f : Art69TreatyDefFacts) :
    art69QualifiesAsAssistanceTreaty.expected f = .negated ↔
      (f.concludedByPrcAndForeign = .negated ∧ f.jointlyAccededByPrcAndForeign = .negated) ∨
      (f.isMutualLegalAssistanceTreaty = .negated ∧
       f.isSentencedPersonTransferTreaty = .negated ∧
       f.isOtherTreatyWithRelevantClause = .negated) := by
  simp [art69QualifiesAsAssistanceTreaty, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Procedural.ExtraditionAndIntlCriminalAssistance.IntlAssistancePropertyTransferAndSupplementary
