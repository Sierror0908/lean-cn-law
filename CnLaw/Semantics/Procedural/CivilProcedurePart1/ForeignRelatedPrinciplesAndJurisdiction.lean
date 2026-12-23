import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第二十三章至第二十五章（涉外原则、管辖、送达取证与期间）语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第四编第二十三章至
第二十五章全部 18 条条款（第 270 条至第 287 条），完整建模 2023 年修正案核心涉外程序改革：
- **第二十三章（一般原则，第 270–275 条）**：涉外编优先适用与准用、国际条约优先及保留条款除外、外交特权与豁免、
  通用语言文字与当事人负担翻译费、涉外委托律师限于中国律师、以及域外授权委托书公证认证或条约证明手续；
- **第二十四章（管辖，第 276–282 条）**：六类连接点与其他适当联系管辖、涉外书面协议管辖、应诉答辩/反诉视为有管辖权、
  三类专属管辖、平行诉讼受理与排他性外国法院选择协议、先受理外国法院中止/恢复与已承认外国裁判既判力排除、
  以及五要件累积不方便法院原则与外国法院拒管/久拖后的应当受理兜底；
- **第二十五章（送达、调查取证、期间，第 283–287 条）**：十种涉外送达方式及邮寄满三个公历月与公告经六十日对比、
  域外取证（条约/外交及所在国不禁止时的三类方式）、无住所被告三十日答辩期、无住所当事人三十日上诉/答辩期，
  以及涉外审限豁免第 152 条与第 183 条限制。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.ForeignRelatedPrinciplesAndJurisdiction

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart2

/-! ## 第 270 条：涉外编适用范围与本法其他规定补充准用 -/

/-- 第 270 条：涉外民事诉讼法律适用输入。 -/
@[legal_model] structure Art270Facts where
  isForeignRelatedCivilLitigationInPrc : FactStatus
  bookFourHasProvision : FactStatus
  deriving DecidableEq, Repr

/-- 第 270 条输出：适用第四编与补充适用本法其他有关规定。 -/
@[legal_model] structure Art270Outcome where
  bookFourApplies : FactStatus
  fallbackToOtherProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art270ForeignRelatedScope : LegalModel (Art270Facts → Art270Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 270) "1"
      "在中华人民共和国领域内进行涉外民事诉讼，适用本编规定。本编没有规定的，适用本法其他有关规定。")
    "在中华人民共和国领域内进行的涉外民事诉讼优先适用第四编特别规定，本编无规定时适用本法其他有关规定。"
    "涉外因素认定标准见民诉法司法解释第520条。"
    (fun f =>
      ⟨f.isForeignRelatedCivilLitigationInPrc,
       f.isForeignRelatedCivilLitigationInPrc.and f.bookFourHasProvision.not⟩)
    (externalFacts := ["是否属在中华人民共和国领域内进行的涉外民事诉讼", "第四编是否已有规定"])

theorem art270_full_tristate_spec (f : Art270Facts) :
    ((art270ForeignRelatedScope.expected f).bookFourApplies = .established ↔
      f.isForeignRelatedCivilLitigationInPrc = .established) ∧
    ((art270ForeignRelatedScope.expected f).bookFourApplies = .negated ↔
      f.isForeignRelatedCivilLitigationInPrc = .negated) ∧
    ((art270ForeignRelatedScope.expected f).fallbackToOtherProvisions = .established ↔
      f.isForeignRelatedCivilLitigationInPrc = .established ∧ f.bookFourHasProvision = .negated) ∧
    ((art270ForeignRelatedScope.expected f).fallbackToOtherProvisions = .negated ↔
      f.isForeignRelatedCivilLitigationInPrc = .negated ∨ f.bookFourHasProvision = .established) := by
  simp [art270ForeignRelatedScope, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 271 条：国际条约优先与我国声明保留条款除外 -/

/-- 第 271 条：国际条约适用输入。 -/
@[legal_model] structure Art271Facts where
  treatyConcludedOrAccededByPrc : FactStatus
  treatyDiffersFromThisLaw : FactStatus
  prcDeclaredReservationOnClause : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art271TreatyPriority : LegalModel (Art271Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 271) "1"
      "中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用该国际条约的规定，但中华人民共和国声明保留的条款除外。")
    "我国缔结或参加的国际条约同本法有不同规定时优先适用条约规定，但我国声明保留的条款排除适用。"
    "对我国声明保留的条款仍适用本法国内规定。"
    (fun f => FactStatus.all [f.treatyConcludedOrAccededByPrc, f.treatyDiffersFromThisLaw,
      f.prcDeclaredReservationOnClause.not])
    (externalFacts := ["国际条约是否由我国缔结或参加", "条约条款是否同本法有不同规定", "我国是否对该条款声明保留"])

theorem art271_full_tristate_spec (f : Art271Facts) :
    (art271TreatyPriority.expected f = .established ↔
      f.treatyConcludedOrAccededByPrc = .established ∧ f.treatyDiffersFromThisLaw = .established ∧
      f.prcDeclaredReservationOnClause = .negated) ∧
    (art271TreatyPriority.expected f = .negated ↔
      f.treatyConcludedOrAccededByPrc = .negated ∨ f.treatyDiffersFromThisLaw = .negated ∨
      f.prcDeclaredReservationOnClause = .established) := by
  simp [art271TreatyPriority, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 272 条：外交特权与豁免主体民事诉讼 -/

/-- 第 272 条：外交特权与豁免输入。 -/
@[legal_model] structure Art272Facts where
  defendantEnjoysDiplomaticPrivilegeOrImmunity : FactStatus
  handledPerPrcLawsAndTreaties : FactStatus
  deriving DecidableEq, Repr

/-- 第 272 条输出：触发外交特权与豁免特别办理规则及办理合规。 -/
@[legal_model] structure Art272Outcome where
  specialImmunityRegimeApplies : FactStatus
  handlingCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art272DiplomaticImmunity : LegalModel (Art272Facts → Art272Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 272) "1"
      "对享有外交特权与豁免的外国人、外国组织或者国际组织提起的民事诉讼，应当依照中华人民共和国有关法律和中华人民共和国缔结或者参加的国际条约的规定办理。")
    "对享有外交特权与豁免的外国人、外国组织或国际组织提起民事诉讼，必须依照我国有关法律及缔结或参加的国际条约办理。"
    "涉及外国国家豁免的另依第305条适用《中华人民共和国外国国家豁免法》。"
    (fun f => ⟨f.defendantEnjoysDiplomaticPrivilegeOrImmunity,
      f.defendantEnjoysDiplomaticPrivilegeOrImmunity.not.or f.handledPerPrcLawsAndTreaties⟩)
    (externalFacts := ["被告是否享有外交特权与豁免", "是否依照我国有关法律和国际条约规定办理"])

theorem art272_full_tristate_spec (f : Art272Facts) :
    ((art272DiplomaticImmunity.expected f).specialImmunityRegimeApplies = .established ↔
      f.defendantEnjoysDiplomaticPrivilegeOrImmunity = .established) ∧
    ((art272DiplomaticImmunity.expected f).specialImmunityRegimeApplies = .negated ↔
      f.defendantEnjoysDiplomaticPrivilegeOrImmunity = .negated) ∧
    ((art272DiplomaticImmunity.expected f).handlingCompliant = .established ↔
      f.defendantEnjoysDiplomaticPrivilegeOrImmunity = .negated ∨
      f.handledPerPrcLawsAndTreaties = .established) ∧
    ((art272DiplomaticImmunity.expected f).handlingCompliant = .negated ↔
      f.defendantEnjoysDiplomaticPrivilegeOrImmunity = .established ∧
      f.handledPerPrcLawsAndTreaties = .negated) := by
  simp [art272DiplomaticImmunity, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 273 条：涉外审理通用语言文字与当事人负担翻译费 -/

/-- 第 273 条：通用语言文字与翻译费用承担输入。 -/
@[legal_model] structure Art273Facts where
  usesPrcCommonLanguage : FactStatus
  partyRequestsTranslation : FactStatus
  deriving DecidableEq, Repr

/-- 第 273 条输出：法庭语言合规与当事人申请翻译时费用由当事人承担。 -/
@[legal_model] structure Art273Outcome where
  courtLanguageCompliant : FactStatus
  translationAvailableAtPartyCost : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art273LanguageAndTranslation : LegalModel (Art273Facts → Art273Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 273) "1"
      "人民法院审理涉外民事案件，应当使用中华人民共和国通用的语言、文字。当事人要求提供翻译的，可以提供，费用由当事人承担。")
    "涉外民事审判应当使用我国通用语言文字；当事人要求提供翻译的可以提供，翻译费用由提出要求的当事人承担。"
    "民族自治地方诉讼语言保障仍适用总则第11条规定。"
    (fun f => ⟨f.usesPrcCommonLanguage, f.partyRequestsTranslation⟩)
    (externalFacts := ["审理是否使用我国通用语言文字", "当事人是否要求提供翻译"])

theorem art273_full_tristate_spec (f : Art273Facts) :
    ((art273LanguageAndTranslation.expected f).courtLanguageCompliant = .established ↔
      f.usesPrcCommonLanguage = .established) ∧
    ((art273LanguageAndTranslation.expected f).courtLanguageCompliant = .negated ↔
      f.usesPrcCommonLanguage = .negated) ∧
    ((art273LanguageAndTranslation.expected f).translationAvailableAtPartyCost = .established ↔
      f.partyRequestsTranslation = .established) ∧
    ((art273LanguageAndTranslation.expected f).translationAvailableAtPartyCost = .negated ↔
      f.partyRequestsTranslation = .negated) := by
  simp [art273LanguageAndTranslation, LegalModel.literal]

/-! ## 第 274 条：涉外诉讼委托律师必须委托中华人民共和国律师 -/

/-- 第 274 条：涉外诉讼律师代理资格输入。 -/
@[legal_model] structure Art274Facts where
  isForeignOrStatelessParty : FactStatus
  retainsLawyerForLitigation : FactStatus
  lawyerIsPrcLawyer : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art274PrcLawyerMandatory : LegalModel (Art274Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 274) "1"
      "外国人、无国籍人、外国企业和组织在人民法院起诉、应诉，需要委托律师代理诉讼的，必须委托中华人民共和国的律师。")
    "外国人、无国籍人、外国企业和组织在人民法院起诉、应诉而委托律师代理诉讼的，必须委托中华人民共和国律师。"
    "不委托律师（如委托非律师近亲属或工作人员）不受本条律师国籍限制，但外国律师不得以律师身份出庭代理。"
    (fun f => (f.isForeignOrStatelessParty.and f.retainsLawyerForLitigation).not.or f.lawyerIsPrcLawyer)
    (externalFacts := ["当事人是否为外国人、无国籍人、外国企业或组织", "是否需要委托律师代理诉讼", "受托律师是否为中华人民共和国律师"])

theorem art274_full_tristate_spec (f : Art274Facts) :
    (art274PrcLawyerMandatory.expected f = .established ↔
      (f.isForeignOrStatelessParty = .negated ∨ f.retainsLawyerForLitigation = .negated) ∨
      f.lawyerIsPrcLawyer = .established) ∧
    (art274PrcLawyerMandatory.expected f = .negated ↔
      (f.isForeignOrStatelessParty = .established ∧ f.retainsLawyerForLitigation = .established) ∧
      f.lawyerIsPrcLawyer = .negated) := by
  simp [art274PrcLawyerMandatory, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 275 条：域外寄交/托交授权委托书公证认证或条约证明手续 -/

/-- 第 275 条：域外授权委托书效力要件输入。 -/
@[legal_model] structure Art275Facts where
  nonDomiciledForeignPartyMailedFromAbroad : FactStatus
  notarizedByLocalNotary : FactStatus
  authenticatedByPrcEmbassyOrConsulate : FactStatus
  completedTreatyCertificationFormalities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art275OverseasPowerOfAttorney : LegalModel (Art275Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 275) "1"
      "在中华人民共和国领域内没有住所的外国人、无国籍人、外国企业和组织委托中华人民共和国律师或者其他人代理诉讼，从中华人民共和国领域外寄交或者托交的授权委托书，应当经所在国公证机关证明，并经中华人民共和国驻该国使领馆认证，或者履行中华人民共和国与该所在国订立的有关条约中规定的证明手续后，才具有效力。")
    "无住所涉外当事人从我国领域外寄交或托交的授权委托书，须经所在国公证且经我驻该国使领馆认证，或者履行中外条约规定的证明手续（如附加证明书），方发生效力。"
    "在人民法院法官见证下签署或经我国境内公证机构公证的情形不属“从领域外寄交或托交”。"
    (fun f =>
      f.nonDomiciledForeignPartyMailedFromAbroad.not.or
        ((f.notarizedByLocalNotary.and f.authenticatedByPrcEmbassyOrConsulate).or
          f.completedTreatyCertificationFormalities))
    (externalFacts := ["是否属无住所涉外主体从领域外寄交或托交授权委托书", "是否经所在国公证并经我驻外使领馆认证", "是否履行中外条约规定的证明手续"])

theorem art275_full_tristate_spec (f : Art275Facts) :
    (art275OverseasPowerOfAttorney.expected f = .established ↔
      f.nonDomiciledForeignPartyMailedFromAbroad = .negated ∨
      ((f.notarizedByLocalNotary = .established ∧ f.authenticatedByPrcEmbassyOrConsulate = .established) ∨
        f.completedTreatyCertificationFormalities = .established)) ∧
    (art275OverseasPowerOfAttorney.expected f = .negated ↔
      f.nonDomiciledForeignPartyMailedFromAbroad = .established ∧
      ((f.notarizedByLocalNotary = .negated ∨ f.authenticatedByPrcEmbassyOrConsulate = .negated) ∧
        f.completedTreatyCertificationFormalities = .negated)) := by
  simp [art275OverseasPowerOfAttorney, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 276 条：对无住所被告的涉外管辖（六类连接点与其他适当联系） -/

/-- 第 276 条第 1 款明列的六类涉外管辖地域连接点。 -/
@[legal_model, legal_non_action] inductive Art276ConnectingFactor where
  | contractSigningPlace
  | contractPerformancePlace
  | subjectMatterLocation
  | distrainablePropertyLocation
  | tortPlace
  | representativeOfficeDomicile
  deriving DecidableEq, Repr

@[legal_model] def art276ConnectingFactors : LegalModel (List Art276ConnectingFactor) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 276) "1"
      "因涉外民事纠纷，对在中华人民共和国领域内没有住所的被告提起除身份关系以外的诉讼，如果合同签订地、合同履行地、诉讼标的物所在地、可供扣押财产所在地、侵权行为地、代表机构住所地位于中华人民共和国领域内的，可以由合同签订地、合同履行地、诉讼标的物所在地、可供扣押财产所在地、侵权行为地、代表机构住所地人民法院管辖。")
    "第276条第1款将旧法仅限合同/财产权益纠纷扩展为除身份关系以外的全部涉外民事纠纷，明列六项境内地域连接点。"
    "第276条第2款另设“其他适当联系”兜底管辖基础。"
    [.contractSigningPlace, .contractPerformancePlace, .subjectMatterLocation,
     .distrainablePropertyLocation, .tortPlace, .representativeOfficeDomicile]

@[legal_model] def art276ConnectingFactorTerms : LegalModel.EnumerationMapping art276ConnectingFactors :=
  art276ConnectingFactors.mapAtoms [
    ("合同签订地", .contractSigningPlace),
    ("合同履行地", .contractPerformancePlace),
    ("诉讼标的物所在地", .subjectMatterLocation),
    ("可供扣押财产所在地", .distrainablePropertyLocation),
    ("侵权行为地", .tortPlace),
    ("代表机构住所地", .representativeOfficeDomicile)
  ]

/-- 第 276 条：涉外非身份纠纷连接点与其他适当联系管辖输入。 -/
@[legal_model] structure Art276Facts where
  isForeignRelatedCivilDispute : FactStatus
  defendantWithoutPrcDomicile : FactStatus
  isPersonalStatusDispute : FactStatus
  factorInPrc : Art276ConnectingFactor → FactStatus
  otherAppropriateConnectionWithPrc : FactStatus

/-- 第 276 条输出：第 1 款六连接点管辖、第 2 款其他适当联系管辖及总体管辖权。 -/
@[legal_model] structure Art276Outcome where
  listedFactorJurisdiction : FactStatus
  appropriateConnectionJurisdiction : FactStatus
  prcCourtMayExerciseJurisdiction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art276ForeignRelatedJurisdiction : LegalModel (Art276Facts → Art276Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 276) "2"
      "除前款规定外，涉外民事纠纷与中华人民共和国存在其他适当联系的，可以由人民法院管辖。")
    "涉外民事纠纷中，对境内无住所被告的非身份关系之诉具六项境内连接点之一的，或涉外民事纠纷与我国存在其他适当联系的，人民法院均可管辖。"
    "第2款“其他适当联系”不受第1款非身份关系之排除限制。"
    (fun f =>
      let anyFactor := fsAny (art276ConnectingFactors.expected.map f.factorInPrc)
      let p1 := FactStatus.all [f.isForeignRelatedCivilDispute, f.defendantWithoutPrcDomicile,
        f.isPersonalStatusDispute.not, anyFactor]
      let p2 := f.isForeignRelatedCivilDispute.and f.otherAppropriateConnectionWithPrc
      ⟨p1, p2, p1.or p2⟩)
    (supporting := [art276ConnectingFactors.asRelatedSupport "第276条第1款六项境内连接点。"])
    (externalFacts := ["是否属涉外民事纠纷", "被告是否无境内住所及是否属身份关系诉讼", "六项连接点是否位于我国境内", "是否与我国存在其他适当联系"])

theorem art276_full_tristate_spec (f : Art276Facts) :
    ((art276ForeignRelatedJurisdiction.expected f).listedFactorJurisdiction = .established ↔
      f.isForeignRelatedCivilDispute = .established ∧ f.defendantWithoutPrcDomicile = .established ∧
      f.isPersonalStatusDispute = .negated ∧
      ∃ cf : Art276ConnectingFactor, f.factorInPrc cf = .established) ∧
    ((art276ForeignRelatedJurisdiction.expected f).listedFactorJurisdiction = .negated ↔
      f.isForeignRelatedCivilDispute = .negated ∨ f.defendantWithoutPrcDomicile = .negated ∨
      f.isPersonalStatusDispute = .established ∨
      ∀ cf : Art276ConnectingFactor, f.factorInPrc cf = .negated) ∧
    ((art276ForeignRelatedJurisdiction.expected f).appropriateConnectionJurisdiction = .established ↔
      f.isForeignRelatedCivilDispute = .established ∧ f.otherAppropriateConnectionWithPrc = .established) ∧
    ((art276ForeignRelatedJurisdiction.expected f).appropriateConnectionJurisdiction = .negated ↔
      f.isForeignRelatedCivilDispute = .negated ∨ f.otherAppropriateConnectionWithPrc = .negated) ∧
    ((art276ForeignRelatedJurisdiction.expected f).prcCourtMayExerciseJurisdiction =
      (art276ForeignRelatedJurisdiction.expected f).listedFactorJurisdiction.or
        (art276ForeignRelatedJurisdiction.expected f).appropriateConnectionJurisdiction) := by
  have hmem : ∀ cf : Art276ConnectingFactor, cf ∈ art276ConnectingFactors.expected := by
    intro cf; cases cf <;> decide
  have hex : fsAny (art276ConnectingFactors.expected.map f.factorInPrc) = .established ↔
      ∃ cf : Art276ConnectingFactor, f.factorInPrc cf = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨cf, _, rfl⟩, hc⟩ => ⟨cf, hc⟩,
      fun ⟨cf, hc⟩ => ⟨f.factorInPrc cf, ⟨cf, hmem cf, rfl⟩, hc⟩⟩
  have hneg : fsAny (art276ConnectingFactors.expected.map f.factorInPrc) = .negated ↔
      ∀ cf : Art276ConnectingFactor, f.factorInPrc cf = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h cf => h (f.factorInPrc cf) ⟨cf, hmem cf, rfl⟩,
      fun h _ ⟨cf, _, heq⟩ => heq ▸ h cf⟩
  simp [art276ForeignRelatedJurisdiction, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, hex, hneg]

/-! ## 第 277 条：涉外书面协议选择人民法院管辖 -/

/-- 第 277 条：涉外书面协议选择中国法院管辖输入。 -/
@[legal_model] structure Art277Facts where
  isForeignRelatedCivilDispute : FactStatus
  writtenAgreementChoosingPrcCourt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art277ForeignChoiceOfPrcCourt : LegalModel (Art277Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 277) "1"
      "涉外民事纠纷的当事人书面协议选择人民法院管辖的，可以由人民法院管辖。")
    "涉外民事纠纷当事人书面协议选择人民法院管辖的，人民法院即可取得管辖权（2023年修正删除了旧法对涉外协议选择中国法院的“实际联系”前置限制）。"
    "是否违反级别管辖与专属管辖仍按国内总则及第279条衔接审查。"
    (fun f => f.isForeignRelatedCivilDispute.and f.writtenAgreementChoosingPrcCourt)
    (externalFacts := ["是否属于涉外民事纠纷", "当事人是否达成书面协议选择人民法院管辖"])

theorem art277_full_tristate_spec (f : Art277Facts) :
    (art277ForeignChoiceOfPrcCourt.expected f = .established ↔
      f.isForeignRelatedCivilDispute = .established ∧ f.writtenAgreementChoosingPrcCourt = .established) ∧
    (art277ForeignChoiceOfPrcCourt.expected f = .negated ↔
      f.isForeignRelatedCivilDispute = .negated ∨ f.writtenAgreementChoosingPrcCourt = .negated) := by
  simp [art277ForeignChoiceOfPrcCourt, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 278 条：涉外应诉管辖（未提管辖异议且应诉答辩或反诉） -/

/-- 第 278 条：涉外应诉管辖输入。 -/
@[legal_model] structure Art278Facts where
  jurisdictionObjectionRaised : FactStatus
  defendedInSuit : FactStatus
  filedCounterclaim : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art278ImpliedSubmissionJurisdiction : LegalModel (Art278Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 278) "1"
      "当事人未提出管辖异议，并应诉答辩或者提出反诉的，视为人民法院有管辖权。")
    "当事人未提出管辖异议且应诉答辩或者提出反诉的，视为人民法院对该涉外案件享有管辖权。"
    "2023年修正新增“或者提出反诉”作为默示接受管辖的独立情形。"
    (fun f => f.jurisdictionObjectionRaised.not.and (f.defendedInSuit.or f.filedCounterclaim))
    (externalFacts := ["当事人是否提出管辖异议", "是否应诉答辩", "是否提出反诉"])

theorem art278_full_tristate_spec (f : Art278Facts) :
    (art278ImpliedSubmissionJurisdiction.expected f = .established ↔
      f.jurisdictionObjectionRaised = .negated ∧
      (f.defendedInSuit = .established ∨ f.filedCounterclaim = .established)) ∧
    (art278ImpliedSubmissionJurisdiction.expected f = .negated ↔
      f.jurisdictionObjectionRaised = .established ∨
      (f.defendedInSuit = .negated ∧ f.filedCounterclaim = .negated)) := by
  simp [art278ImpliedSubmissionJurisdiction, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 279 条：涉外三类专属管辖 -/

/-- 第 279 条明列的三类涉外专属管辖案件。 -/
@[legal_model, legal_non_action] inductive Art279ExclusiveCategory where
  | prcOrgEstablishmentDissolutionLiquidationResolution
  | prcGrantedIpValidity
  | sinoForeignJointVentureAndResourceContracts
  deriving DecidableEq, Repr

@[legal_model] def art279ExclusiveCategories : LegalModel (List Art279ExclusiveCategory) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 279) "1"
      "下列民事案件，由人民法院专属管辖：\n（一）因在中华人民共和国领域内设立的法人或者其他组织的设立、解散、清算，以及该法人或者其他组织作出的决议的效力等纠纷提起的诉讼；\n（二）因与在中华人民共和国领域内审查授予的知识产权的有效性有关的纠纷提起的诉讼；\n（三）因在中华人民共和国领域内履行中外合资经营企业合同、中外合作经营企业合同、中外合作勘探开发自然资源合同发生纠纷提起的诉讼。")
    "第279条明列三类涉外案件由中华人民共和国人民法院专属管辖，其中第1、2项为2023年修正新增。"
    "违反本条专属管辖的外国排他协议（第280条）、不方便法院抗辩（第282条）及外国裁判承认（第301条）均受强行法阻断。"
    [.prcOrgEstablishmentDissolutionLiquidationResolution, .prcGrantedIpValidity,
     .sinoForeignJointVentureAndResourceContracts]

@[legal_model] def art279ExclusiveCategoryTerms : LegalModel.EnumerationMapping art279ExclusiveCategories :=
  art279ExclusiveCategories.mapAtoms [
    ("因在中华人民共和国领域内设立的法人或者其他组织的设立、解散、清算，以及该法人或者其他组织作出的决议的效力等纠纷提起的诉讼",
     .prcOrgEstablishmentDissolutionLiquidationResolution),
    ("因与在中华人民共和国领域内审查授予的知识产权的有效性有关的纠纷提起的诉讼",
     .prcGrantedIpValidity),
    ("因在中华人民共和国领域内履行中外合资经营企业合同、中外合作经营企业合同、中外合作勘探开发自然资源合同发生纠纷提起的诉讼",
     .sinoForeignJointVentureAndResourceContracts)
  ]

/-- 第 279 条：涉外专属管辖判定输入。 -/
@[legal_model] structure Art279Facts where
  categoryPresent : Art279ExclusiveCategory → FactStatus

@[legal_model] def art279ExclusiveJurisdiction : LegalModel (Art279Facts → FactStatus) :=
  art279ExclusiveCategories.withExpected
    (fun f => fsAny (art279ExclusiveCategories.expected.map f.categoryPresent))
    "只要涉外民事案件落入第279条三项之一，即归属中华人民共和国人民法院专属管辖。"
    "国内不动产等传统专属管辖另见第34条。"

theorem art279_full_tristate_spec (f : Art279Facts) :
    (art279ExclusiveJurisdiction.expected f = .established ↔
      ∃ c : Art279ExclusiveCategory, f.categoryPresent c = .established) ∧
    (art279ExclusiveJurisdiction.expected f = .negated ↔
      ∀ c : Art279ExclusiveCategory, f.categoryPresent c = .negated) := by
  have hmem : ∀ c : Art279ExclusiveCategory, c ∈ art279ExclusiveCategories.expected := by
    intro c; cases c <;> decide
  have hex : fsAny (art279ExclusiveCategories.expected.map f.categoryPresent) = .established ↔
      ∃ c : Art279ExclusiveCategory, f.categoryPresent c = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨c, _, rfl⟩, hc⟩ => ⟨c, hc⟩,
      fun ⟨c, hc⟩ => ⟨f.categoryPresent c, ⟨c, hmem c, rfl⟩, hc⟩⟩
  have hneg : fsAny (art279ExclusiveCategories.expected.map f.categoryPresent) = .negated ↔
      ∀ c : Art279ExclusiveCategory, f.categoryPresent c = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h c => h (f.categoryPresent c) ⟨c, hmem c, rfl⟩,
      fun h _ ⟨c, _, heq⟩ => heq ▸ h c⟩
  simp [art279ExclusiveJurisdiction, LegalModel.withExpected, hex, hneg]

/-! ## 第 280 条：平行诉讼受理及排他性外国法院管辖协议不予受理/驳回 -/

/-- 第 280 条：涉外平行诉讼输入。 -/
@[legal_model] structure Art280Facts where
  parallelSuitOnSameDispute : FactStatus
  prcCourtHasJurisdiction : FactStatus
  exclusiveForeignCourtAgreement : FactStatus
  violatesPrcExclusiveJurisdiction : FactStatus
  involvesPrcSovereigntySecurityOrPublicInterest : FactStatus
  alreadyAcceptedByPrcCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 280 条输出：中国法院可受理、满足排他外国协议可裁定不予受理、已受理可裁定驳回起诉。 -/
@[legal_model] structure Art280Outcome where
  prcAcceptancePermitted : FactStatus
  inadmissibleOnForeignExclusiveAgreement : FactStatus
  dismissOnForeignExclusiveAgreement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art280ParallelLitigation : LegalModel (Art280Facts → Art280Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 280) "1"
      "当事人之间的同一纠纷，一方当事人向外国法院起诉，另一方当事人向人民法院起诉，或者一方当事人既向外国法院起诉，又向人民法院起诉，人民法院依照本法有管辖权的，可以受理。当事人订立排他性管辖协议选择外国法院管辖且不违反本法对专属管辖的规定，不涉及中华人民共和国主权、安全或者社会公共利益的，人民法院可以裁定不予受理；已经受理的，裁定驳回起诉。")
    "平行诉讼中中国法院依法有管辖权的可以受理；但存在排他性选择外国法院管辖协议且不违反我国专属管辖、不涉我国主权安全或社会公共利益的，未受理的可裁定不予受理，已受理的可裁定驳回起诉。"
    "排他性外国法院管辖协议一旦触及我国专属管辖或主权安全公共利益，即不得据此排除中国法院管辖。"
    (fun f =>
      let declineGate := FactStatus.all [f.exclusiveForeignCourtAgreement,
        f.violatesPrcExclusiveJurisdiction.not, f.involvesPrcSovereigntySecurityOrPublicInterest.not]
      ⟨f.parallelSuitOnSameDispute.and f.prcCourtHasJurisdiction,
       declineGate.and f.alreadyAcceptedByPrcCourt.not,
       declineGate.and f.alreadyAcceptedByPrcCourt⟩)
    (externalFacts := ["是否构成同一纠纷平行诉讼", "中国法院是否依法有管辖权", "是否订立排他性外国法院管辖协议", "是否违反中国专属管辖或涉中国主权安全公共利益", "中国法院是否已受理"])

theorem art280_full_tristate_spec (f : Art280Facts) :
    ((art280ParallelLitigation.expected f).prcAcceptancePermitted = .established ↔
      f.parallelSuitOnSameDispute = .established ∧ f.prcCourtHasJurisdiction = .established) ∧
    ((art280ParallelLitigation.expected f).prcAcceptancePermitted = .negated ↔
      f.parallelSuitOnSameDispute = .negated ∨ f.prcCourtHasJurisdiction = .negated) ∧
    ((art280ParallelLitigation.expected f).inadmissibleOnForeignExclusiveAgreement = .established ↔
      (f.exclusiveForeignCourtAgreement = .established ∧ f.violatesPrcExclusiveJurisdiction = .negated ∧
        f.involvesPrcSovereigntySecurityOrPublicInterest = .negated) ∧
      f.alreadyAcceptedByPrcCourt = .negated) ∧
    ((art280ParallelLitigation.expected f).inadmissibleOnForeignExclusiveAgreement = .negated ↔
      (f.exclusiveForeignCourtAgreement = .negated ∨ f.violatesPrcExclusiveJurisdiction = .established ∨
        f.involvesPrcSovereigntySecurityOrPublicInterest = .established) ∨
      f.alreadyAcceptedByPrcCourt = .established) ∧
    ((art280ParallelLitigation.expected f).dismissOnForeignExclusiveAgreement = .established ↔
      (f.exclusiveForeignCourtAgreement = .established ∧ f.violatesPrcExclusiveJurisdiction = .negated ∧
        f.involvesPrcSovereigntySecurityOrPublicInterest = .negated) ∧
      f.alreadyAcceptedByPrcCourt = .established) ∧
    ((art280ParallelLitigation.expected f).dismissOnForeignExclusiveAgreement = .negated ↔
      (f.exclusiveForeignCourtAgreement = .negated ∨ f.violatesPrcExclusiveJurisdiction = .established ∨
        f.involvesPrcSovereigntySecurityOrPublicInterest = .established) ∨
      f.alreadyAcceptedByPrcCourt = .negated) := by
  simp [art280ParallelLitigation, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 281 条：先受理外国法院中止诉讼、久拖恢复诉讼与已承认外国裁判既判力排除 -/

/-- 第 281 条：涉外平行诉讼中止、恢复与既判力排除输入。 -/
@[legal_model] structure Art281Facts where
  foreignCourtAcceptedFirstAndWrittenStayApplied : FactStatus
  prcChoiceOrExclusiveJurisdiction : FactStatus
  prcCourtManifestlyMoreConvenient : FactStatus
  foreignCourtFailedNecessaryMeasuresOrReasonableTime : FactStatus
  partyWrittenApplicationToResume : FactStatus
  foreignDecisionAlreadyRecognizedByPrcCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 281 条输出：可裁定中止诉讼、应当恢复诉讼、以及对已获承认部分不得再诉（不予受理/驳回起诉）。 -/
@[legal_model] structure Art281Outcome where
  stayLitigationPermitted : FactStatus
  mandatoryResumeLitigation : FactStatus
  resJudicataBarTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art281ParallelStayResumeAndResJudicata : LegalModel (Art281Facts → Art281Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 281) "1-3"
      "人民法院依据前条规定受理案件后，当事人以外国法院已经先于人民法院受理为由，书面申请人民法院中止诉讼的，人民法院可以裁定中止诉讼，但是存在下列情形之一的除外：\n（一）当事人协议选择人民法院管辖，或者纠纷属于人民法院专属管辖；\n（二）由人民法院审理明显更为方便。\n外国法院未采取必要措施审理案件，或者未在合理期限内审结的，依当事人的书面申请，人民法院应当恢复诉讼。\n外国法院作出的发生法律效力的判决、裁定，已经被人民法院全部或者部分承认，当事人对已经获得承认的部分又向人民法院起诉的，裁定不予受理；已经受理的，裁定驳回起诉。")
    "先受理外国法院书面申请中止的，须同时排除中国协议/专属管辖及中国法院明显更方便两项例外方可中止；外国法院未采取必要措施或未在合理期限审结的依书面申请应当恢复；已获中国法院承认的外国裁判部分绝对禁止重诉。"
    "第1款中止属裁量（可以），第2款恢复与第3款既判力排除均属强制（应当/裁定不予受理或驳回）。"
    (fun f =>
      ⟨FactStatus.all [f.foreignCourtAcceptedFirstAndWrittenStayApplied,
        f.prcChoiceOrExclusiveJurisdiction.not, f.prcCourtManifestlyMoreConvenient.not],
       f.foreignCourtFailedNecessaryMeasuresOrReasonableTime.and f.partyWrittenApplicationToResume,
       f.foreignDecisionAlreadyRecognizedByPrcCourt⟩)
    (externalFacts := ["外国法院是否先受理且当事人书面申请中止", "是否存在中国协议/专属管辖或中国法院明显更方便", "外国法院是否怠于审理或超合理期限且当事人书面申请恢复", "外国裁判对应部分是否已获中国法院承认"])

theorem art281_full_tristate_spec (f : Art281Facts) :
    ((art281ParallelStayResumeAndResJudicata.expected f).stayLitigationPermitted = .established ↔
      f.foreignCourtAcceptedFirstAndWrittenStayApplied = .established ∧
      f.prcChoiceOrExclusiveJurisdiction = .negated ∧ f.prcCourtManifestlyMoreConvenient = .negated) ∧
    ((art281ParallelStayResumeAndResJudicata.expected f).stayLitigationPermitted = .negated ↔
      f.foreignCourtAcceptedFirstAndWrittenStayApplied = .negated ∨
      f.prcChoiceOrExclusiveJurisdiction = .established ∨ f.prcCourtManifestlyMoreConvenient = .established) ∧
    ((art281ParallelStayResumeAndResJudicata.expected f).mandatoryResumeLitigation = .established ↔
      f.foreignCourtFailedNecessaryMeasuresOrReasonableTime = .established ∧
      f.partyWrittenApplicationToResume = .established) ∧
    ((art281ParallelStayResumeAndResJudicata.expected f).mandatoryResumeLitigation = .negated ↔
      f.foreignCourtFailedNecessaryMeasuresOrReasonableTime = .negated ∨
      f.partyWrittenApplicationToResume = .negated) ∧
    ((art281ParallelStayResumeAndResJudicata.expected f).resJudicataBarTriggered = .established ↔
      f.foreignDecisionAlreadyRecognizedByPrcCourt = .established) ∧
    ((art281ParallelStayResumeAndResJudicata.expected f).resJudicataBarTriggered = .negated ↔
      f.foreignDecisionAlreadyRecognizedByPrcCourt = .negated) := by
  simp [art281ParallelStayResumeAndResJudicata, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 282 条：不方便法院原则（五项累积要件及外国法院拒管/久拖应当受理兜底） -/

/-- 第 282 条第 1 款明列的五项不方便法院累积要件。 -/
@[legal_model, legal_non_action] inductive Art282FncCondition where
  | basicFactsOutsidePrcAndManifestlyInconvenient
  | noPrcChoiceAgreement
  | notPrcExclusiveJurisdiction
  | noPrcSovereigntySecurityPublicInterest
  | foreignCourtMoreConvenient
  deriving DecidableEq, Repr

@[legal_model] def art282FncConditions : LegalModel (List Art282FncCondition) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 282) "1"
      "人民法院受理的涉外民事案件，被告提出管辖异议，且同时有下列情形的，可以裁定驳回起诉，告知原告向更为方便的外国法院提起诉讼：\n（一）案件争议的基本事实不是发生在中华人民共和国领域内，人民法院审理案件和当事人参加诉讼均明显不方便；\n（二）当事人之间不存在选择人民法院管辖的协议；\n（三）案件不属于人民法院专属管辖；\n（四）案件不涉及中华人民共和国主权、安全或者社会公共利益；\n（五）外国法院审理案件更为方便。")
    "第282条第1款要求在被告提出管辖异议前提下同时具备五项累积要件（缺一不可），方可裁定不方便法院驳回起诉。"
    "2023年修正将不方便法院正式上升为成文法典条款并删去旧司法解释“当事人均为外国人”限制。"
    [.basicFactsOutsidePrcAndManifestlyInconvenient, .noPrcChoiceAgreement,
     .notPrcExclusiveJurisdiction, .noPrcSovereigntySecurityPublicInterest, .foreignCourtMoreConvenient]

@[legal_model] def art282FncConditionTerms : LegalModel.EnumerationMapping art282FncConditions :=
  art282FncConditions.mapAtoms [
    ("案件争议的基本事实不是发生在中华人民共和国领域内，人民法院审理案件和当事人参加诉讼均明显不方便",
     .basicFactsOutsidePrcAndManifestlyInconvenient),
    ("当事人之间不存在选择人民法院管辖的协议", .noPrcChoiceAgreement),
    ("案件不属于人民法院专属管辖", .notPrcExclusiveJurisdiction),
    ("案件不涉及中华人民共和国主权、安全或者社会公共利益", .noPrcSovereigntySecurityPublicInterest),
    ("外国法院审理案件更为方便", .foreignCourtMoreConvenient)
  ]

/-- 第 282 条：不方便法院驳回与外国法院拒管/久拖再受理输入。 -/
@[legal_model] structure Art282Facts where
  defendantRaisedJurisdictionObjection : FactStatus
  conditionMet : Art282FncCondition → FactStatus
  previouslyDismissedUnderFnc : FactStatus
  foreignCourtRefusedOrFailedOrUnreasonableDelay : FactStatus
  partyRefiledInPrcCourt : FactStatus

/-- 第 282 条输出：可裁定不方便法院驳回起诉与外国法院拒管/久拖后人民法院应当受理。 -/
@[legal_model] structure Art282Outcome where
  fncDismissalPermitted : FactStatus
  mandatoryReacceptance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art282ForumNonConveniens : LegalModel (Art282Facts → Art282Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 282) "2"
      "裁定驳回起诉后，外国法院对纠纷拒绝行使管辖权，或者未采取必要措施审理案件，或者未在合理期限内审结，当事人又向人民法院起诉的，人民法院应当受理。")
    "须被告提出管辖异议且五项法定要件全部成立方可不方便法院驳回；驳回后外国法院拒绝管辖、未采取必要措施或未在合理期限审结且当事人再诉的，中国法院应当受理以防拒绝司法真空。"
    "五项要件采全称合取（`FactStatus.all`），任一项否定即不得适用不方便法院驳回。"
    (fun f =>
      let allFive := FactStatus.all (art282FncConditions.expected.map f.conditionMet)
      ⟨f.defendantRaisedJurisdictionObjection.and allFive,
       FactStatus.all [f.previouslyDismissedUnderFnc,
         f.foreignCourtRefusedOrFailedOrUnreasonableDelay, f.partyRefiledInPrcCourt]⟩)
    (supporting := [art282FncConditions.asRelatedSupport "第282条第1款五项累积要件。"])
    (externalFacts := ["被告是否提出管辖异议及五项不方便法院累积要件", "此前是否不方便法院驳回", "外国法院是否拒管/怠于审理/超合理期限且当事人再诉"])

theorem art282_full_tristate_spec (f : Art282Facts) :
    ((art282ForumNonConveniens.expected f).fncDismissalPermitted = .established ↔
      f.defendantRaisedJurisdictionObjection = .established ∧
      ∀ c : Art282FncCondition, f.conditionMet c = .established) ∧
    ((art282ForumNonConveniens.expected f).fncDismissalPermitted = .negated ↔
      f.defendantRaisedJurisdictionObjection = .negated ∨
      ∃ c : Art282FncCondition, f.conditionMet c = .negated) ∧
    ((art282ForumNonConveniens.expected f).mandatoryReacceptance = .established ↔
      f.previouslyDismissedUnderFnc = .established ∧
      f.foreignCourtRefusedOrFailedOrUnreasonableDelay = .established ∧
      f.partyRefiledInPrcCourt = .established) ∧
    ((art282ForumNonConveniens.expected f).mandatoryReacceptance = .negated ↔
      f.previouslyDismissedUnderFnc = .negated ∨
      f.foreignCourtRefusedOrFailedOrUnreasonableDelay = .negated ∨
      f.partyRefiledInPrcCourt = .negated) := by
  have hmem : ∀ c : Art282FncCondition, c ∈ art282FncConditions.expected := by
    intro c; cases c <;> decide
  have hall : FactStatus.all (art282FncConditions.expected.map f.conditionMet) = .established ↔
      ∀ c : Art282FncCondition, f.conditionMet c = .established := by
    simp only [FactStatus.all_eq_established_iff, List.mem_map]
    exact ⟨fun h c => h (f.conditionMet c) ⟨c, hmem c, rfl⟩,
      fun h _ ⟨c, _, heq⟩ => heq ▸ h c⟩
  have hneg : FactStatus.all (art282FncConditions.expected.map f.conditionMet) = .negated ↔
      ∃ c : Art282FncCondition, f.conditionMet c = .negated := by
    simp only [fs_all_eq_negated_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨c, _, rfl⟩, hc⟩ => ⟨c, hc⟩,
      fun ⟨c, hc⟩ => ⟨f.conditionMet c, ⟨c, hmem c, rfl⟩, hc⟩⟩
  simp [art282ForumNonConveniens, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    hall, hneg]

/-! ## 第 283 条：十种涉外送达方式、邮寄满三个公历月与公告经六十日 -/

/-- 第 283 条第 1 款明列的十种涉外送达方式。 -/
@[legal_model, legal_non_action] inductive Art283ServiceMethod where
  | treatyMethod
  | diplomaticChannel
  | prcEmbassyForPrcNational
  | litigationAgent
  | prcSoleEnterpriseRepBranchOrAgent
  | coDefendantPrcOrgOfForeignLegalRep
  | legalRepInPrcOfForeignOrg
  | postalService
  | electronicService
  | otherConsentedMethod
  deriving DecidableEq, Repr

@[legal_model] def art283ServiceMethods : LegalModel (List Art283ServiceMethod) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 283) "1"
      "人民法院对在中华人民共和国领域内没有住所的当事人送达诉讼文书，可以采用下列方式：\n（一）依照受送达人所在国与中华人民共和国缔结或者共同参加的国际条约中规定的方式送达；\n（二）通过外交途径送达；\n（三）对具有中华人民共和国国籍的受送达人，可以委托中华人民共和国驻受送达人所在国的使领馆代为送达；\n（四）向受送达人在本案中委托的诉讼代理人送达；\n（五）向受送达人在中华人民共和国领域内设立的独资企业、代表机构、分支机构或者有权接受送达的业务代办人送达；\n（六）受送达人为外国人、无国籍人，其在中华人民共和国领域内设立的法人或者其他组织担任法定代表人或者主要负责人，且与该法人或者其他组织为共同被告的，向该法人或者其他组织送达；\n（七）受送达人为外国法人或者其他组织，其法定代表人或者主要负责人在中华人民共和国领域内的，向其法定代表人或者主要负责人送达；\n（八）受送达人所在国的法律允许邮寄送达的，可以邮寄送达，自邮寄之日起满三个月，送达回证没有退回，但根据各种情况足以认定已经送达的，期间届满之日视为送达；\n（九）采用能够确认受送达人收悉的电子方式送达，但是受送达人所在国法律禁止的除外；\n（十）以受送达人同意的其他方式送达，但是受送达人所在国法律禁止的除外。")
    "第283条第1款明列十种涉外送达方式，涵盖2023年修正新增的独资企业、共同被告境内法人、入境法定代表人及受送达人同意方式等路径。"
    "邮寄送达推定满期采用精确公历月（3个月），公告送达兜底采用60日（第283条第2款）。"
    [.treatyMethod, .diplomaticChannel, .prcEmbassyForPrcNational, .litigationAgent,
     .prcSoleEnterpriseRepBranchOrAgent, .coDefendantPrcOrgOfForeignLegalRep,
     .legalRepInPrcOfForeignOrg, .postalService, .electronicService, .otherConsentedMethod]

@[legal_model] def art283ServiceMethodTerms : LegalModel.EnumerationMapping art283ServiceMethods :=
  art283ServiceMethods.mapAtoms [
    ("依照受送达人所在国与中华人民共和国缔结或者共同参加的国际条约中规定的方式送达", .treatyMethod),
    ("通过外交途径送达", .diplomaticChannel),
    ("委托中华人民共和国驻受送达人所在国的使领馆代为送达", .prcEmbassyForPrcNational),
    ("向受送达人在本案中委托的诉讼代理人送达", .litigationAgent),
    ("向受送达人在中华人民共和国领域内设立的独资企业、代表机构、分支机构或者有权接受送达的业务代办人送达", .prcSoleEnterpriseRepBranchOrAgent),
    ("向该法人或者其他组织送达", .coDefendantPrcOrgOfForeignLegalRep),
    ("向其法定代表人或者主要负责人送达", .legalRepInPrcOfForeignOrg),
    ("邮寄送达", .postalService),
    ("采用能够确认受送达人收悉的电子方式送达", .electronicService),
    ("以受送达人同意的其他方式送达", .otherConsentedMethod)
  ]

/-- 第 283 条：涉外邮寄满三个月推定送达与公告经六十日兜底送达输入。 -/
@[legal_model] structure Art283Facts where
  localLawAllowsPostalService : FactStatus
  mailingDate : Ymd
  postalCheckDate : Ymd
  circumstancesSufficeForDeemedPostalService : FactStatus
  allTenMethodsUnavailable : FactStatus
  announcementDate : Ymd
  announcementCheckDate : Ymd
  deriving DecidableEq, Repr

/-- 第 283 条输出：邮寄满三个公历月视为送达、以及十种方式均不能用时公告经六十日视为送达。 -/
@[legal_model] structure Art283Outcome where
  postalDeemedServedAfterThreeMonths : FactStatus
  publicNoticeDeemedServedAfterSixtyDays : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art283ForeignServicePeriods : LegalModel (Art283Facts → Art283Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 283) "2"
      "不能用上述方式送达的，公告送达，自发出公告之日起，经过六十日，即视为送达。")
    "涉外邮寄送达在所在国法律允许且情况足以认定时自邮寄起满三个公历月视为送达；十种方式均不能用时采用公告送达，自发出公告起经过60日视为送达（2023年修正由3个月缩减为60日）。"
    "精确区分公历3个月（`reachedCalendarMonths 3`）与60日（`reachedCalendarDays 60`）。"
    (fun f =>
      ⟨FactStatus.all [f.localLawAllowsPostalService,
         reachedCalendarMonths f.mailingDate f.postalCheckDate 3,
         f.circumstancesSufficeForDeemedPostalService],
       f.allTenMethodsUnavailable.and (reachedCalendarDays f.announcementDate f.announcementCheckDate 60)⟩)
    (supporting := [art283ServiceMethods.asRelatedSupport "第283条第1款十种涉外送达方式及第8项邮寄满三个月推定。"])
    (externalFacts := ["所在国法律是否允许邮寄送达及是否足以认定送达", "邮寄日与核查日", "十种方式是否均无法送达", "公告发出日与核查日"])

theorem art283_full_tristate_spec (f : Art283Facts) :
    ((art283ForeignServicePeriods.expected f).postalDeemedServedAfterThreeMonths = .established ↔
      f.localLawAllowsPostalService = .established ∧
      reachedCalendarMonths f.mailingDate f.postalCheckDate 3 = .established ∧
      f.circumstancesSufficeForDeemedPostalService = .established) ∧
    ((art283ForeignServicePeriods.expected f).postalDeemedServedAfterThreeMonths = .negated ↔
      f.localLawAllowsPostalService = .negated ∨
      reachedCalendarMonths f.mailingDate f.postalCheckDate 3 = .negated ∨
      f.circumstancesSufficeForDeemedPostalService = .negated) ∧
    ((art283ForeignServicePeriods.expected f).publicNoticeDeemedServedAfterSixtyDays = .established ↔
      f.allTenMethodsUnavailable = .established ∧
      reachedCalendarDays f.announcementDate f.announcementCheckDate 60 = .established) ∧
    ((art283ForeignServicePeriods.expected f).publicNoticeDeemedServedAfterSixtyDays = .negated ↔
      f.allTenMethodsUnavailable = .negated ∨
      reachedCalendarDays f.announcementDate f.announcementCheckDate 60 = .negated) := by
  simp [art283ForeignServicePeriods, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-- 第 283 条公历 3 个月邮寄推定与 60 日公告期精确对比见证（2024-01-31 发出：3 月 31 日公告已满 60 日而邮寄未满 3 个月，4 月 30 日邮寄满 3 个月）。 -/
theorem art283_three_months_vs_sixty_days_exact_contrast :
    (art283ForeignServicePeriods.expected
      ⟨.established, ⟨2024, 1, 31⟩, ⟨2024, 3, 31⟩, .established,
       .established, ⟨2024, 1, 31⟩, ⟨2024, 3, 31⟩⟩) = ⟨.negated, .established⟩ ∧
    (art283ForeignServicePeriods.expected
      ⟨.established, ⟨2024, 1, 31⟩, ⟨2024, 4, 30⟩, .established,
       .established, ⟨2024, 1, 31⟩, ⟨2024, 4, 30⟩⟩) = ⟨.established, .established⟩ := by
  decide

/-! ## 第 284 条：域外调查收集证据（条约/外交及所在国不禁止时的三类方式） -/

/-- 第 284 条第 2 款明列的所在国法律不禁止时的三类域外取证方式。 -/
@[legal_model, legal_non_action] inductive Art284NonProhibitedMethod where
  | prcEmbassyForPrcNational
  | instantMessagingWithBothConsent
  | otherMethodWithBothConsent
  deriving DecidableEq, Repr

@[legal_model] def art284NonProhibitedMethods : LegalModel (List Art284NonProhibitedMethod) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 284) "2"
      "在所在国法律不禁止的情况下，人民法院可以采用下列方式调查收集：\n（一）对具有中华人民共和国国籍的当事人、证人，可以委托中华人民共和国驻当事人、证人所在国的使领馆代为取证；\n（二）经双方当事人同意，通过即时通讯工具取证；\n（三）以双方当事人同意的其他方式取证。")
    "第284条第2款明列在所在国法律不禁止前提下的三类灵活域外取证方式（含2023年修正新增的双方同意即时通讯取证）。"
    "若所在国法律禁止，则只能通过第1款国际条约或外交途径取证。"
    [.prcEmbassyForPrcNational, .instantMessagingWithBothConsent, .otherMethodWithBothConsent]

@[legal_model] def art284NonProhibitedMethodTerms :
    LegalModel.EnumerationMapping art284NonProhibitedMethods :=
  art284NonProhibitedMethods.mapAtoms [
    ("委托中华人民共和国驻当事人、证人所在国的使领馆代为取证", .prcEmbassyForPrcNational),
    ("经双方当事人同意，通过即时通讯工具取证", .instantMessagingWithBothConsent),
    ("以双方当事人同意的其他方式取证", .otherMethodWithBothConsent)
  ]

/-- 第 284 条：域外取证方式合规输入。 -/
@[legal_model] structure Art284Facts where
  evidenceLocatedOutsidePrc : FactStatus
  usesTreatyOrDiplomaticChannel : FactStatus
  localLawProhibits : FactStatus
  targetIsPrcNationalForEmbassyMethod : FactStatus
  bothPartiesConsentedForImOrOther : FactStatus
  deriving DecidableEq, Repr

/-- 第 284 条输出：条约/外交途径合法、使领馆取证合法、双方同意通讯/其他方式合法及总体合法。 -/
@[legal_model] structure Art284Outcome where
  treatyOrDiplomaticPermitted : FactStatus
  embassyMethodPermitted : FactStatus
  consentedMethodPermitted : FactStatus
  overseasEvidenceTakingLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art284OverseasEvidenceTaking : LegalModel (Art284Facts → Art284Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 284) "1"
      "当事人申请人民法院调查收集的证据位于中华人民共和国领域外，人民法院可以依照证据所在国与中华人民共和国缔结或者共同参加的国际条约中规定的方式，或者通过外交途径调查收集。")
    "域外取证可通过条约或外交途径进行；在所在国法律不禁止时，亦可委托我驻外使领馆向中国籍当事人/证人取证，或经双方同意通过即时通讯工具或其他方式取证。"
    "所在国法律禁止直接阻断第2款全部三种灵活取证路径。"
    (fun f =>
      let p1 := f.evidenceLocatedOutsidePrc.and f.usesTreatyOrDiplomaticChannel
      let emb := FactStatus.all [f.evidenceLocatedOutsidePrc, f.localLawProhibits.not,
        f.targetIsPrcNationalForEmbassyMethod]
      let cons := FactStatus.all [f.evidenceLocatedOutsidePrc, f.localLawProhibits.not,
        f.bothPartiesConsentedForImOrOther]
      ⟨p1, emb, cons, p1.or (emb.or cons)⟩)
    (supporting := [art284NonProhibitedMethods.asRelatedSupport "第284条第2款所在国不禁止时的三类取证方式。"])
    (externalFacts := ["证据是否位于我国领域外", "是否走条约/外交途径", "所在国法律是否禁止", "取证对象是否具中国国籍或是否经双方当事人同意"])

theorem art284_full_tristate_spec (f : Art284Facts) :
    ((art284OverseasEvidenceTaking.expected f).treatyOrDiplomaticPermitted = .established ↔
      f.evidenceLocatedOutsidePrc = .established ∧ f.usesTreatyOrDiplomaticChannel = .established) ∧
    ((art284OverseasEvidenceTaking.expected f).treatyOrDiplomaticPermitted = .negated ↔
      f.evidenceLocatedOutsidePrc = .negated ∨ f.usesTreatyOrDiplomaticChannel = .negated) ∧
    ((art284OverseasEvidenceTaking.expected f).embassyMethodPermitted = .established ↔
      f.evidenceLocatedOutsidePrc = .established ∧ f.localLawProhibits = .negated ∧
      f.targetIsPrcNationalForEmbassyMethod = .established) ∧
    ((art284OverseasEvidenceTaking.expected f).embassyMethodPermitted = .negated ↔
      f.evidenceLocatedOutsidePrc = .negated ∨ f.localLawProhibits = .established ∨
      f.targetIsPrcNationalForEmbassyMethod = .negated) ∧
    ((art284OverseasEvidenceTaking.expected f).consentedMethodPermitted = .established ↔
      f.evidenceLocatedOutsidePrc = .established ∧ f.localLawProhibits = .negated ∧
      f.bothPartiesConsentedForImOrOther = .established) ∧
    ((art284OverseasEvidenceTaking.expected f).consentedMethodPermitted = .negated ↔
      f.evidenceLocatedOutsidePrc = .negated ∨ f.localLawProhibits = .established ∨
      f.bothPartiesConsentedForImOrOther = .negated) ∧
    ((art284OverseasEvidenceTaking.expected f).overseasEvidenceTakingLawful =
      (art284OverseasEvidenceTaking.expected f).treatyOrDiplomaticPermitted.or
        ((art284OverseasEvidenceTaking.expected f).embassyMethodPermitted.or
          (art284OverseasEvidenceTaking.expected f).consentedMethodPermitted)) := by
  simp [art284OverseasEvidenceTaking, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 285 条：无住所被告三十日答辩期 -/

/-- 第 285 条：无住所被告三十日答辩期输入。 -/
@[legal_model] structure Art285Facts where
  defendantWithoutPrcDomicile : FactStatus
  complaintReceivedDate : Ymd
  defenseSubmittedDate : Ymd
  courtGrantedExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第 285 条输出：三十日内答辩及经法院准许延期后总体按期。 -/
@[legal_model] structure Art285Outcome where
  withinThirtyDays : FactStatus
  defenseTimely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art285NonDomiciledDefensePeriod : LegalModel (Art285Facts → Art285Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 285) "1"
      "被告在中华人民共和国领域内没有住所的，人民法院应当将起诉状副本送达被告，并通知被告在收到起诉状副本后三十日内提出答辩状。被告申请延期的，是否准许，由人民法院决定。")
    "被告在中华人民共和国领域内没有住所的，答辩期为收到起诉状副本后30日（而非国内15日），申请延期由法院决定是否准许。"
    "采用精确公历加日（`Ymd.addDays? 30`）。"
    (fun f =>
      let w30 := f.defendantWithoutPrcDomicile.and (withinCalendarDays f.complaintReceivedDate f.defenseSubmittedDate 30)
      ⟨w30, w30.or (f.defendantWithoutPrcDomicile.and f.courtGrantedExtension)⟩)
    (externalFacts := ["被告是否在我国领域内没有住所", "收到起诉状副本公历日与提交答辩状日", "法院是否准许延期"])

theorem art285_full_tristate_spec (f : Art285Facts) :
    ((art285NonDomiciledDefensePeriod.expected f).withinThirtyDays = .established ↔
      f.defendantWithoutPrcDomicile = .established ∧
      withinCalendarDays f.complaintReceivedDate f.defenseSubmittedDate 30 = .established) ∧
    ((art285NonDomiciledDefensePeriod.expected f).withinThirtyDays = .negated ↔
      f.defendantWithoutPrcDomicile = .negated ∨
      withinCalendarDays f.complaintReceivedDate f.defenseSubmittedDate 30 = .negated) ∧
    ((art285NonDomiciledDefensePeriod.expected f).defenseTimely =
      (art285NonDomiciledDefensePeriod.expected f).withinThirtyDays.or
        (f.defendantWithoutPrcDomicile.and f.courtGrantedExtension)) := by
  simp [art285NonDomiciledDefensePeriod, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 286 条：无住所当事人三十日上诉期（判决裁定统一三十日）与三十日答辩期 -/

/-- 第 286 条：无住所当事人三十日上诉期与被上诉人三十日答辩期输入。 -/
@[legal_model] structure Art286Facts where
  partyWithoutPrcDomicile : FactStatus
  decisionServedDate : Ymd
  appealFiledDate : Ymd
  appealCopyReceivedDate : Ymd
  appellateDefenseDate : Ymd
  courtGrantedExtension : FactStatus
  deriving DecidableEq, Repr

/-- 第 286 条输出：三十日内上诉、三十日内二审答辩及含法院准许延期后的按期判定。 -/
@[legal_model] structure Art286Outcome where
  appealTimelyWithinThirtyDays : FactStatus
  appellateDefenseTimelyWithinThirtyDays : FactStatus
  appealTimelyWithExtension : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art286NonDomiciledAppealPeriod : LegalModel (Art286Facts → Art286Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 286) "1"
      "在中华人民共和国领域内没有住所的当事人，不服第一审人民法院判决、裁定的，有权在判决书、裁定书送达之日起三十日内提起上诉。被上诉人在收到上诉状副本后，应当在三十日内提出答辩状。当事人不能在法定期间提起上诉或者提出答辩状，申请延期的，是否准许，由人民法院决定。")
    "境内无住所当事人对一审判决、裁定的上诉期统一为送达起30日（不再区分国内15日/10日），被上诉人二审答辩期亦为30日，申请延期由法院决定。"
    "采用精确公历加日（`Ymd.addDays? 30`）。"
    (fun f =>
      let app30 := f.partyWithoutPrcDomicile.and (withinCalendarDays f.decisionServedDate f.appealFiledDate 30)
      let def30 := f.partyWithoutPrcDomicile.and (withinCalendarDays f.appealCopyReceivedDate f.appellateDefenseDate 30)
      ⟨app30, def30, app30.or (f.partyWithoutPrcDomicile.and f.courtGrantedExtension)⟩)
    (externalFacts := ["当事人是否在我国领域内没有住所", "裁判送达日、上诉日、上诉状副本收件日与答辩日", "法院是否准许延期"])

theorem art286_full_tristate_spec (f : Art286Facts) :
    ((art286NonDomiciledAppealPeriod.expected f).appealTimelyWithinThirtyDays = .established ↔
      f.partyWithoutPrcDomicile = .established ∧
      withinCalendarDays f.decisionServedDate f.appealFiledDate 30 = .established) ∧
    ((art286NonDomiciledAppealPeriod.expected f).appealTimelyWithinThirtyDays = .negated ↔
      f.partyWithoutPrcDomicile = .negated ∨
      withinCalendarDays f.decisionServedDate f.appealFiledDate 30 = .negated) ∧
    ((art286NonDomiciledAppealPeriod.expected f).appellateDefenseTimelyWithinThirtyDays = .established ↔
      f.partyWithoutPrcDomicile = .established ∧
      withinCalendarDays f.appealCopyReceivedDate f.appellateDefenseDate 30 = .established) ∧
    ((art286NonDomiciledAppealPeriod.expected f).appellateDefenseTimelyWithinThirtyDays = .negated ↔
      f.partyWithoutPrcDomicile = .negated ∨
      withinCalendarDays f.appealCopyReceivedDate f.appellateDefenseDate 30 = .negated) ∧
    ((art286NonDomiciledAppealPeriod.expected f).appealTimelyWithExtension =
      (art286NonDomiciledAppealPeriod.expected f).appealTimelyWithinThirtyDays.or
        (f.partyWithoutPrcDomicile.and f.courtGrantedExtension)) := by
  simp [art286NonDomiciledAppealPeriod, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 287 条：涉外民事案件审限不受第 152 条、第 183 条限制 -/

/-- 第 287 条：涉外审限豁免输入。 -/
@[legal_model] structure Art287Facts where
  isForeignRelatedCivilCase : FactStatus
  deriving DecidableEq, Repr

/-- 第 287 条输出：豁免第 152 条一审审限与豁免第 183 条二审审限。 -/
@[legal_model] structure Art287Outcome where
  exemptFromArt152FirstInstanceLimit : FactStatus
  exemptFromArt183SecondInstanceLimit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art287ForeignTrialPeriodExemption : LegalModel (Art287Facts → Art287Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 287) "1"
      "人民法院审理涉外民事案件的期间，不受本法第一百五十二条、第一百八十三条规定的限制。")
    "人民法院审理涉外民事案件的审限同时豁免国内一审普通程序审限（第152条）与二审审限（第183条）限制。"
    "审理涉外案件内部审限管理仍受司法行政考核约束，但不构成法定超审限程序违法。"
    (fun f => ⟨f.isForeignRelatedCivilCase, f.isForeignRelatedCivilCase⟩)
    (externalFacts := ["案件是否属于涉外民事案件"])

theorem art287_full_tristate_spec (f : Art287Facts) :
    ((art287ForeignTrialPeriodExemption.expected f).exemptFromArt152FirstInstanceLimit = .established ↔
      f.isForeignRelatedCivilCase = .established) ∧
    ((art287ForeignTrialPeriodExemption.expected f).exemptFromArt152FirstInstanceLimit = .negated ↔
      f.isForeignRelatedCivilCase = .negated) ∧
    ((art287ForeignTrialPeriodExemption.expected f).exemptFromArt183SecondInstanceLimit =
      (art287ForeignTrialPeriodExemption.expected f).exemptFromArt152FirstInstanceLimit) := by
  simp [art287ForeignTrialPeriodExemption, LegalModel.literal]

/-! ## 匿名临界回归样例 -/

example : (art271TreatyPriority.expected ⟨.established, .established, .established⟩) = .negated := by decide
example : (art274PrcLawyerMandatory.expected ⟨.established, .established, .negated⟩) = .negated := by decide
example : (art280ParallelLitigation.expected ⟨.established, .established, .established, .established, .negated, .negated⟩).inadmissibleOnForeignExclusiveAgreement = .negated := by decide
example : (art286NonDomiciledAppealPeriod.expected ⟨.established, ⟨2024, 3, 1⟩, ⟨2024, 3, 31⟩, ⟨2024, 4, 1⟩, ⟨2024, 5, 1⟩, .negated⟩).appealTimelyWithinThirtyDays = .established := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.ForeignRelatedPrinciplesAndJurisdiction
