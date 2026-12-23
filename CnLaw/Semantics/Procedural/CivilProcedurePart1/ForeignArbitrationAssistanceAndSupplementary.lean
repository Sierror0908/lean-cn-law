import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common
import CnLaw.Semantics.Procedural.CivilProcedurePart1.EnforcementGeneralAndApplication

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第二十六章、第二十七章与附则（第 288–306 条）语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第四编第二十六章、
第二十七章及第 306 条全部 19 条条款（第 288 条至第 306 条）：
- **第二十六章（涉外仲裁，第 288–292 条）**：涉外经贸运输海事仲裁排除起诉、涉外仲裁保全交中院裁定、
  裁决终局与中院执行、涉外仲裁裁决四项程序性不予执行事由（并与第 248 条国内仲裁六项事由构成跨条非对称定理）
  及不予执行后的重裁/起诉救济；
- **第二十七章（司法协助，第 293–305 条）**：条约/互惠协助与主权安全公益拒绝红线、条约/外交途径与外国使领馆对本国公民非强制取证送达、
  译本要求、特殊方式不得违反我国法律、中国裁判与境内依法作出仲裁裁决域外执行、外国裁判申请承认和执行及正面审查门、
  第 300 条五项强制不予承认事由与第 301 条三项外国法院无管辖权认定规则、第 302 条承认审查与正在审理同纠纷中止/恢复/驳回联动、
  第 303 条十日复议、第 304 条域外仲裁裁决中院管辖扩展、以及第 305 条外国国家豁免法优先衔接；
- **施行与废止历史留存条款（第 306 条）**：本法公布之日施行及《中华人民共和国民事诉讼法（试行）》同时废止。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.ForeignArbitrationAssistanceAndSupplementary

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart2
open CnLaw.Semantics.Procedural.CivilProcedurePart2.EnforcementGeneralAndApplication

/-! ## 第 288 条：涉外仲裁协议排除法院管辖 -/

/-- 第 288 条：涉外仲裁条款与起诉权输入。 -/
@[legal_model] structure Art288Facts where
  isForeignTradeTransportOrMaritimeDispute : FactStatus
  hasArbitrationClauseOrWrittenAgreement : FactStatus
  deriving DecidableEq, Repr

/-- 第 288 条输出：不得向法院起诉与可向法院起诉。 -/
@[legal_model] structure Art288Outcome where
  litigationBarred : FactStatus
  litigationPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art288ForeignArbitrationBar : LegalModel (Art288Facts → Art288Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 288) "1-2"
      "涉外经济贸易、运输和海事中发生的纠纷，当事人在合同中订有仲裁条款或者事后达成书面仲裁协议，提交中华人民共和国涉外仲裁机构或者其他仲裁机构仲裁的，当事人不得向人民法院起诉。\n当事人在合同中没有订有仲裁条款或者事后没有达成书面仲裁协议的，可以向人民法院起诉。")
    "涉外经贸、运输与海事纠纷中，存在有效仲裁条款或书面仲裁协议的排除法院起诉权；无仲裁条款且无事后书面仲裁协议的可以向人民法院起诉。"
    "仲裁协议效力审查另依《仲裁法》及涉外民事关系法律适用法核定。"
    (fun f =>
      ⟨f.isForeignTradeTransportOrMaritimeDispute.and f.hasArbitrationClauseOrWrittenAgreement,
       f.isForeignTradeTransportOrMaritimeDispute.and f.hasArbitrationClauseOrWrittenAgreement.not⟩)
    (externalFacts := ["是否属于涉外经济贸易、运输和海事纠纷", "合同中是否订有仲裁条款或事后是否达成书面仲裁协议"])

theorem art288_full_tristate_spec (f : Art288Facts) :
    ((art288ForeignArbitrationBar.expected f).litigationBarred = .established ↔
      f.isForeignTradeTransportOrMaritimeDispute = .established ∧
      f.hasArbitrationClauseOrWrittenAgreement = .established) ∧
    ((art288ForeignArbitrationBar.expected f).litigationBarred = .negated ↔
      f.isForeignTradeTransportOrMaritimeDispute = .negated ∨
      f.hasArbitrationClauseOrWrittenAgreement = .negated) ∧
    ((art288ForeignArbitrationBar.expected f).litigationPermitted = .established ↔
      f.isForeignTradeTransportOrMaritimeDispute = .established ∧
      f.hasArbitrationClauseOrWrittenAgreement = .negated) ∧
    ((art288ForeignArbitrationBar.expected f).litigationPermitted = .negated ↔
      f.isForeignTradeTransportOrMaritimeDispute = .negated ∨
      f.hasArbitrationClauseOrWrittenAgreement = .established) := by
  simp [art288ForeignArbitrationBar, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 289 条：涉外仲裁保全提交中级人民法院裁定 -/

/-- 第 289 条：涉外仲裁保全管辖输入。 -/
@[legal_model] structure Art289Facts where
  partyAppliedForPreservation : FactStatus
  submittedToIntermediateCourtAtRespondentDomicile : FactStatus
  submittedToIntermediateCourtAtPropertyLocation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art289ForeignArbitrationPreservation : LegalModel (Art289Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 289) "1"
      "当事人申请采取保全的，中华人民共和国的涉外仲裁机构应当将当事人的申请，提交被申请人住所地或者财产所在地的中级人民法院裁定。")
    "涉外仲裁中的保全申请须由我国涉外仲裁机构提交被申请人住所地或财产所在地的中级人民法院裁定。"
    "级别管辖限定为中级人民法院，有别于国内仲裁保全提交基层人民法院的常规分工。"
    (fun f => f.partyAppliedForPreservation.and
      (f.submittedToIntermediateCourtAtRespondentDomicile.or f.submittedToIntermediateCourtAtPropertyLocation))
    (externalFacts := ["当事人是否申请采取保全", "涉外仲裁机构是否提交至被申请人住所地或财产所在地的中级人民法院"])

theorem art289_full_tristate_spec (f : Art289Facts) :
    (art289ForeignArbitrationPreservation.expected f = .established ↔
      f.partyAppliedForPreservation = .established ∧
      (f.submittedToIntermediateCourtAtRespondentDomicile = .established ∨
        f.submittedToIntermediateCourtAtPropertyLocation = .established)) ∧
    (art289ForeignArbitrationPreservation.expected f = .negated ↔
      f.partyAppliedForPreservation = .negated ∨
      (f.submittedToIntermediateCourtAtRespondentDomicile = .negated ∧
        f.submittedToIntermediateCourtAtPropertyLocation = .negated)) := by
  simp [art289ForeignArbitrationPreservation, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第 290 条：我国涉外仲裁裁决终局性与中院执行管辖 -/

/-- 第 290 条：涉外仲裁裁决终局与执行输入。 -/
@[legal_model] structure Art290Facts where
  awardRenderedByPrcForeignArbitrationInstitution : FactStatus
  onePartyFailedToPerform : FactStatus
  appliedToProperIntermediateCourt : FactStatus
  deriving DecidableEq, Repr

/-- 第 290 条输出：不得向法院起诉与可向中级人民法院申请执行。 -/
@[legal_model] structure Art290Outcome where
  litigationBarred : FactStatus
  intermediateCourtEnforcementPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290ForeignArbitralAwardFinalityAndExecution : LegalModel (Art290Facts → Art290Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 290) "1"
      "经中华人民共和国涉外仲裁机构裁决的，当事人不得向人民法院起诉。一方当事人不履行仲裁裁决的，对方当事人可以向被申请人住所地或者财产所在地的中级人民法院申请执行。")
    "经我国涉外仲裁机构裁决的实行一裁终局、不得再行起诉；一方不履行的，对方可向被申请人住所地或财产所在地中级人民法院申请执行。"
    "裁决被依第291条裁定不予执行后的救济见第292条。"
    (fun f =>
      ⟨f.awardRenderedByPrcForeignArbitrationInstitution,
       FactStatus.all [f.awardRenderedByPrcForeignArbitrationInstitution,
         f.onePartyFailedToPerform, f.appliedToProperIntermediateCourt]⟩)
    (externalFacts := ["是否经我国涉外仲裁机构作出裁决", "是否有一方不履行", "是否向被申请人住所地或财产所在地中级法院申请执行"])

theorem art290_full_tristate_spec (f : Art290Facts) :
    ((art290ForeignArbitralAwardFinalityAndExecution.expected f).litigationBarred = .established ↔
      f.awardRenderedByPrcForeignArbitrationInstitution = .established) ∧
    ((art290ForeignArbitralAwardFinalityAndExecution.expected f).litigationBarred = .negated ↔
      f.awardRenderedByPrcForeignArbitrationInstitution = .negated) ∧
    ((art290ForeignArbitralAwardFinalityAndExecution.expected f).intermediateCourtEnforcementPermitted = .established ↔
      f.awardRenderedByPrcForeignArbitrationInstitution = .established ∧
      f.onePartyFailedToPerform = .established ∧ f.appliedToProperIntermediateCourt = .established) ∧
    ((art290ForeignArbitralAwardFinalityAndExecution.expected f).intermediateCourtEnforcementPermitted = .negated ↔
      f.awardRenderedByPrcForeignArbitrationInstitution = .negated ∨
      f.onePartyFailedToPerform = .negated ∨ f.appliedToProperIntermediateCourt = .negated) := by
  simp [art290ForeignArbitralAwardFinalityAndExecution, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 291 条：我国涉外仲裁裁决四项程序性不予执行事由及社会公共利益条款 -/

/-- 第 291 条第 1 款明列的四项涉外仲裁裁决不予执行程序性事由。 -/
@[legal_model, legal_non_action] inductive Art291NonEnforcementGround where
  | noArbitrationAgreement
  | noNoticeOrUnableToPresentCase
  | compositionOrProcedureNotPerRules
  | outsideScopeOrNoAuthority
  deriving DecidableEq, Repr

@[legal_model] def art291NonEnforcementGrounds : LegalModel (List Art291NonEnforcementGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 291) "1"
      "对中华人民共和国涉外仲裁机构作出的裁决，被申请人提出证据证明仲裁裁决有下列情形之一的，经人民法院组成合议庭审查核实，裁定不予执行：\n（一）当事人在合同中没有订有仲裁条款或者事后没有达成书面仲裁协议的；\n（二）被申请人没有得到指定仲裁员或者进行仲裁程序的通知，或者由于其他不属于被申请人负责的原因未能陈述意见的；\n（三）仲裁庭的组成或者仲裁的程序与仲裁规则不符的；\n（四）裁决的事项不属于仲裁协议的范围或者仲裁机构无权仲裁的。")
    "第291条第1款对涉外仲裁裁决仅限定四项程序性不予执行事由，有意不纳入第248条国内仲裁的伪造证据、隐瞒证据等实体审查事由。"
    "体现了我国涉外仲裁接轨国际商事仲裁（纽约公约第五条）的有限程序司法审查立法设计（`constructiveLeave`）。"
    [.noArbitrationAgreement, .noNoticeOrUnableToPresentCase,
     .compositionOrProcedureNotPerRules, .outsideScopeOrNoAuthority]

@[legal_model] def art291NonEnforcementGroundTerms :
    LegalModel.EnumerationMapping art291NonEnforcementGrounds :=
  art291NonEnforcementGrounds.mapAtoms [
    ("当事人在合同中没有订有仲裁条款或者事后没有达成书面仲裁协议的", .noArbitrationAgreement),
    ("被申请人没有得到指定仲裁员或者进行仲裁程序的通知，或者由于其他不属于被申请人负责的原因未能陈述意见的",
     .noNoticeOrUnableToPresentCase),
    ("仲裁庭的组成或者仲裁的程序与仲裁规则不符的", .compositionOrProcedureNotPerRules),
    ("裁决的事项不属于仲裁协议的范围或者仲裁机构无权仲裁的", .outsideScopeOrNoAuthority)
  ]

/-- 第 291 条：涉外仲裁裁决不予执行审查输入。 -/
@[legal_model] structure Art291Facts where
  collegialPanelVerifiedGround : Art291NonEnforcementGround → FactStatus
  violatesPublicInterest : FactStatus

@[legal_model] def art291ForeignArbitralNonEnforcement : LegalModel (Art291Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 291) "2"
      "人民法院认定执行该裁决违背社会公共利益的，裁定不予执行。")
    "对我国涉外仲裁机构裁决，经合议庭审查核实具四项程序事由之一或法院认定违背社会公共利益的，裁定不予执行。"
    "四项程序事由与社会公共利益均未成立时，不得裁定不予执行。"
    (fun f =>
      (fsAny (art291NonEnforcementGrounds.expected.map f.collegialPanelVerifiedGround)).or
        f.violatesPublicInterest)
    (supporting := [art291NonEnforcementGrounds.asRelatedSupport "第291条第1款四项程序性不予执行事由。"])
    (externalFacts := ["合议庭是否核实四项程序事由之一", "执行裁决是否违背社会公共利益"])

theorem art291_full_tristate_spec (f : Art291Facts) :
    (art291ForeignArbitralNonEnforcement.expected f = .established ↔
      (∃ g : Art291NonEnforcementGround, f.collegialPanelVerifiedGround g = .established) ∨
      f.violatesPublicInterest = .established) ∧
    (art291ForeignArbitralNonEnforcement.expected f = .negated ↔
      (∀ g : Art291NonEnforcementGround, f.collegialPanelVerifiedGround g = .negated) ∧
      f.violatesPublicInterest = .negated) := by
  have hmem : ∀ g : Art291NonEnforcementGround, g ∈ art291NonEnforcementGrounds.expected := by
    intro g; cases g <;> decide
  have hex : fsAny (art291NonEnforcementGrounds.expected.map f.collegialPanelVerifiedGround) = .established ↔
      ∃ g : Art291NonEnforcementGround, f.collegialPanelVerifiedGround g = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨g, _, rfl⟩, hg⟩ => ⟨g, hg⟩,
      fun ⟨g, hg⟩ => ⟨f.collegialPanelVerifiedGround g, ⟨g, hmem g, rfl⟩, hg⟩⟩
  have hneg : fsAny (art291NonEnforcementGrounds.expected.map f.collegialPanelVerifiedGround) = .negated ↔
      ∀ g : Art291NonEnforcementGround, f.collegialPanelVerifiedGround g = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h g => h (f.collegialPanelVerifiedGround g) ⟨g, hmem g, rfl⟩,
      fun h _ ⟨g, _, heq⟩ => heq ▸ h g⟩
  simp [art291ForeignArbitralNonEnforcement, LegalModel.literal,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff, hex, hneg]

/-! ## 第 292 条：涉外仲裁裁决被裁定不予执行后的重裁或起诉救济 -/

/-- 第 292 条：涉外裁决不予执行后救济输入。 -/
@[legal_model] structure Art292Facts where
  awardRuledNonEnforceable : FactStatus
  hasWrittenArbitrationAgreement : FactStatus
  deriving DecidableEq, Repr

/-- 第 292 条输出：可重新申请仲裁与可向人民法院起诉。 -/
@[legal_model] structure Art292Outcome where
  rearbitrationPermitted : FactStatus
  litigationPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art292PostNonEnforcementRemedy : LegalModel (Art292Facts → Art292Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 292) "1"
      "仲裁裁决被人民法院裁定不予执行的，当事人可以根据双方达成的书面仲裁协议重新申请仲裁，也可以向人民法院起诉。")
    "涉外仲裁裁决被裁定不予执行后，当事人可依双方达成的书面仲裁协议重新仲裁，也可向人民法院起诉。"
    "重裁须具备双方书面仲裁协议，起诉则直接恢复法院司法救济通道。"
    (fun f => ⟨f.awardRuledNonEnforceable.and f.hasWrittenArbitrationAgreement, f.awardRuledNonEnforceable⟩)
    (externalFacts := ["仲裁裁决是否已被法院裁定不予执行", "双方是否达成书面仲裁协议"])

theorem art292_full_tristate_spec (f : Art292Facts) :
    ((art292PostNonEnforcementRemedy.expected f).rearbitrationPermitted = .established ↔
      f.awardRuledNonEnforceable = .established ∧ f.hasWrittenArbitrationAgreement = .established) ∧
    ((art292PostNonEnforcementRemedy.expected f).rearbitrationPermitted = .negated ↔
      f.awardRuledNonEnforceable = .negated ∨ f.hasWrittenArbitrationAgreement = .negated) ∧
    ((art292PostNonEnforcementRemedy.expected f).litigationPermitted = .established ↔
      f.awardRuledNonEnforceable = .established) ∧
    ((art292PostNonEnforcementRemedy.expected f).litigationPermitted = .negated ↔
      f.awardRuledNonEnforceable = .negated) := by
  simp [art292PostNonEnforcementRemedy, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 293–297 条：国际司法协助基础规则、使领馆非强制送达取证、译本、特殊方式与我国文书域外执行 -/

/-- 第 293 条：国际司法协助前提与主权安全公益拒绝红线输入。 -/
@[legal_model] structure Art293Facts where
  hasTreatyBasis : FactStatus
  hasReciprocityBasis : FactStatus
  harmsPrcSovereigntySecurityOrPublicInterest : FactStatus
  deriving DecidableEq, Repr

/-- 第 293 条输出：可相互请求司法协助与因损害主权安全公益不予执行。 -/
@[legal_model] structure Art293Outcome where
  assistanceBasisMet : FactStatus
  assistanceExecutable : FactStatus
  mandatoryRefusal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art293MutualJudicialAssistance : LegalModel (Art293Facts → Art293Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 293) "1-2"
      "根据中华人民共和国缔结或者参加的国际条约，或者按照互惠原则，人民法院和外国法院可以相互请求，代为送达文书、调查取证以及进行其他诉讼行为。\n外国法院请求协助的事项有损于中华人民共和国的主权、安全或者社会公共利益的，人民法院不予执行。")
    "法院与外国法院依条约或互惠原则相互司法协助；但有损我国主权、安全或社会公共利益的协助请求，人民法院一律不予执行。"
    "主权安全公益红线为绝对拒绝事由。"
    (fun f =>
      let basis := f.hasTreatyBasis.or f.hasReciprocityBasis
      ⟨basis, basis.and f.harmsPrcSovereigntySecurityOrPublicInterest.not,
       f.harmsPrcSovereigntySecurityOrPublicInterest⟩)
    (externalFacts := ["是否存在国际条约依据或互惠原则基础", "请求协助事项是否有损我国主权、安全或社会公共利益"])

theorem art293_full_tristate_spec (f : Art293Facts) :
    ((art293MutualJudicialAssistance.expected f).assistanceBasisMet = .established ↔
      f.hasTreatyBasis = .established ∨ f.hasReciprocityBasis = .established) ∧
    ((art293MutualJudicialAssistance.expected f).assistanceBasisMet = .negated ↔
      f.hasTreatyBasis = .negated ∧ f.hasReciprocityBasis = .negated) ∧
    ((art293MutualJudicialAssistance.expected f).assistanceExecutable = .established ↔
      (f.hasTreatyBasis = .established ∨ f.hasReciprocityBasis = .established) ∧
      f.harmsPrcSovereigntySecurityOrPublicInterest = .negated) ∧
    ((art293MutualJudicialAssistance.expected f).assistanceExecutable = .negated ↔
      (f.hasTreatyBasis = .negated ∧ f.hasReciprocityBasis = .negated) ∨
      f.harmsPrcSovereigntySecurityOrPublicInterest = .established) ∧
    ((art293MutualJudicialAssistance.expected f).mandatoryRefusal = .established ↔
      f.harmsPrcSovereigntySecurityOrPublicInterest = .established) ∧
    ((art293MutualJudicialAssistance.expected f).mandatoryRefusal = .negated ↔
      f.harmsPrcSovereigntySecurityOrPublicInterest = .negated) := by
  simp [art293MutualJudicialAssistance, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 294 条：司法协助途径与外国驻华使领馆及他国机关个人在华取证送达限制输入。 -/
@[legal_model] structure Art294Facts where
  hasTreatyRelationship : FactStatus
  usesTreatyChannel : FactStatus
  usesDiplomaticChannel : FactStatus
  isForeignEmbassyActingOnOwnCitizen : FactStatus
  violatesPrcLaw : FactStatus
  usesCompulsoryMeasures : FactStatus
  permittedByPrcCompetentAuthority : FactStatus
  deriving DecidableEq, Repr

/-- 第 294 条输出：请求途径合规、外国使领馆例外合规、一般外国机关/个人境内送达取证合法。 -/
@[legal_model] structure Art294Outcome where
  assistanceChannelCompliant : FactStatus
  foreignEmbassyActLawful : FactStatus
  otherForeignActInPrcLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art294AssistanceChannelsAndSovereignty : LegalModel (Art294Facts → Art294Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 294) "1-3"
      "请求和提供司法协助，应当依照中华人民共和国缔结或者参加的国际条约所规定的途径进行；没有条约关系的，通过外交途径进行。\n外国驻中华人民共和国的使领馆可以向该国公民送达文书和调查取证，但不得违反中华人民共和国的法律，并不得采取强制措施。\n除前款规定的情况外，未经中华人民共和国主管机关准许，任何外国机关或者个人不得在中华人民共和国领域内送达文书、调查取证。")
    "有条约依条约途径、无条约依外交途径；外国驻华使领馆仅得在不违反中国法律且不采取强制措施前提下向本国公民送达取证；其余外国机关或个人未经中国主管机关准许一律禁止在华送达取证。"
    "严守司法主权原则，封堵外国域外证据开示（discovery）未经准许直接在华取证。"
    (fun f =>
      let chan := (f.hasTreatyRelationship.and f.usesTreatyChannel).or
        (f.hasTreatyRelationship.not.and f.usesDiplomaticChannel)
      let emb := FactStatus.all [f.isForeignEmbassyActingOnOwnCitizen,
        f.violatesPrcLaw.not, f.usesCompulsoryMeasures.not]
      ⟨chan, emb, emb.or f.permittedByPrcCompetentAuthority⟩)
    (externalFacts := ["是否有条约关系及所经途径", "是否为外国驻华使领馆向本国公民非强制守法行为", "是否经中国主管机关准许"])

theorem art294_full_tristate_spec (f : Art294Facts) :
    ((art294AssistanceChannelsAndSovereignty.expected f).assistanceChannelCompliant = .established ↔
      (f.hasTreatyRelationship = .established ∧ f.usesTreatyChannel = .established) ∨
      (f.hasTreatyRelationship = .negated ∧ f.usesDiplomaticChannel = .established)) ∧
    ((art294AssistanceChannelsAndSovereignty.expected f).assistanceChannelCompliant = .negated ↔
      (f.hasTreatyRelationship = .negated ∨ f.usesTreatyChannel = .negated) ∧
      (f.hasTreatyRelationship = .established ∨ f.usesDiplomaticChannel = .negated)) ∧
    ((art294AssistanceChannelsAndSovereignty.expected f).foreignEmbassyActLawful = .established ↔
      f.isForeignEmbassyActingOnOwnCitizen = .established ∧
      f.violatesPrcLaw = .negated ∧ f.usesCompulsoryMeasures = .negated) ∧
    ((art294AssistanceChannelsAndSovereignty.expected f).foreignEmbassyActLawful = .negated ↔
      f.isForeignEmbassyActingOnOwnCitizen = .negated ∨
      f.violatesPrcLaw = .established ∨ f.usesCompulsoryMeasures = .established) ∧
    ((art294AssistanceChannelsAndSovereignty.expected f).otherForeignActInPrcLawful =
      (art294AssistanceChannelsAndSovereignty.expected f).foreignEmbassyActLawful.or
        f.permittedByPrcCompetentAuthority) := by
  simp [art294AssistanceChannelsAndSovereignty, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 295 条：司法协助请求书译本要求输入。 -/
@[legal_model] structure Art295Facts where
  isIncomingForeignRequest : FactStatus
  attachedChineseOrTreatyText : FactStatus
  attachedTargetLanguageOrTreatyText : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art295TranslationRequirement : LegalModel (Art295Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 295) "1-2"
      "外国法院请求人民法院提供司法协助的请求书及其所附文件，应当附有中文译本或者国际条约规定的其他文字文本。\n人民法院请求外国法院提供司法协助的请求书及其所附文件，应当附有该国文字译本或者国际条约规定的其他文字文本。")
    "外国请求我国法院协助须附中文译本或条约规定文字文本；我国请求外国法院协助须附该国文字译本或条约规定文字文本。"
    "双向对等语言译本要求。"
    (fun f =>
      (f.isIncomingForeignRequest.and f.attachedChineseOrTreatyText).or
        (f.isIncomingForeignRequest.not.and f.attachedTargetLanguageOrTreatyText))
    (externalFacts := ["请求方向为外国请求我国（established）还是我国请求外国（negated）", "是否附具相应文字译本或条约规定文字文本"])

theorem art295_full_tristate_spec (f : Art295Facts) :
    (art295TranslationRequirement.expected f = .established ↔
      (f.isIncomingForeignRequest = .established ∧ f.attachedChineseOrTreatyText = .established) ∨
      (f.isIncomingForeignRequest = .negated ∧ f.attachedTargetLanguageOrTreatyText = .established)) ∧
    (art295TranslationRequirement.expected f = .negated ↔
      (f.isIncomingForeignRequest = .negated ∨ f.attachedChineseOrTreatyText = .negated) ∧
      (f.isIncomingForeignRequest = .established ∨ f.attachedTargetLanguageOrTreatyText = .negated)) := by
  simp [art295TranslationRequirement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 296 条：司法协助适用我国程序及请求特殊方式不违法例外输入。 -/
@[legal_model] structure Art296Facts where
  foreignCourtRequestedSpecialMethod : FactStatus
  specialMethodViolatesPrcLaw : FactStatus
  followsPrcProcedure : FactStatus
  deriving DecidableEq, Repr

/-- 第 296 条输出：可按请求的特殊方式办理及协助程序总体合规。 -/
@[legal_model] structure Art296Outcome where
  specialMethodPermitted : FactStatus
  assistanceProcedureCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art296AssistanceProcedureAndSpecialMethod : LegalModel (Art296Facts → Art296Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 296) "1"
      "人民法院提供司法协助，依照中华人民共和国法律规定的程序进行。外国法院请求采用特殊方式的，也可以按照其请求的特殊方式进行，但请求采用的特殊方式不得违反中华人民共和国法律。")
    "我国法院提供司法协助原则依我国法律程序；外国法院请求特殊方式的，在不违反我国法律前提下可予采用。"
    "违反我国法律的特殊方式请求必须拒绝，退回按我国程序执行。"
    (fun f =>
      let spec := f.foreignCourtRequestedSpecialMethod.and f.specialMethodViolatesPrcLaw.not
      ⟨spec, f.followsPrcProcedure.or spec⟩)
    (externalFacts := ["外国法院是否请求采用特殊方式", "该特殊方式是否违反我国法律", "是否依照我国法律程序进行"])

theorem art296_full_tristate_spec (f : Art296Facts) :
    ((art296AssistanceProcedureAndSpecialMethod.expected f).specialMethodPermitted = .established ↔
      f.foreignCourtRequestedSpecialMethod = .established ∧ f.specialMethodViolatesPrcLaw = .negated) ∧
    ((art296AssistanceProcedureAndSpecialMethod.expected f).specialMethodPermitted = .negated ↔
      f.foreignCourtRequestedSpecialMethod = .negated ∨ f.specialMethodViolatesPrcLaw = .established) ∧
    ((art296AssistanceProcedureAndSpecialMethod.expected f).assistanceProcedureCompliant =
      f.followsPrcProcedure.or (art296AssistanceProcedureAndSpecialMethod.expected f).specialMethodPermitted) := by
  simp [art296AssistanceProcedureAndSpecialMethod, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 297 条：我国生效裁判及境内依法作出仲裁裁决向外国申请承认和执行输入。 -/
@[legal_model] structure Art297Facts where
  debtorOrPropertyOutsidePrc : FactStatus
  isEffectivePrcCourtDecision : FactStatus
  hasTreatyOrReciprocityForCourtRequest : FactStatus
  isEffectiveArbitralAwardMadeInPrc : FactStatus
  deriving DecidableEq, Repr

/-- 第 297 条输出：当事人直接申请外国承认执行裁判、法院请求外国承认执行裁判、当事人直接申请外国承认执行境内仲裁裁决。 -/
@[legal_model] structure Art297Outcome where
  partyDirectApplicationForCourtDecision : FactStatus
  courtRequestForCourtDecision : FactStatus
  partyDirectApplicationForPrcAward : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art297OutboundRecognitionAndEnforcement : LegalModel (Art297Facts → Art297Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 297) "1-2"
      "人民法院作出的发生法律效力的判决、裁定，如果被执行人或者其财产不在中华人民共和国领域内，当事人请求执行的，可以由当事人直接向有管辖权的外国法院申请承认和执行，也可以由人民法院依照中华人民共和国缔结或者参加的国际条约的规定，或者按照互惠原则，请求外国法院承认和执行。\n在中华人民共和国领域内依法作出的发生法律效力的仲裁裁决，当事人请求执行的，如果被执行人或者其财产不在中华人民共和国领域内，当事人可以直接向有管辖权的外国法院申请承认和执行。")
    "被执行人或其财产不在我国领域内的，我国生效裁判可由当事人直接向有管辖权外国法院申请或由我国法院依条约/互惠请求承认执行；在我国领域内依法作出的生效仲裁裁决由当事人直接向外国法院申请承认执行。"
    "2023年修正将第2款由“我国涉外仲裁机构裁决”扩展为“在中华人民共和国领域内依法作出的发生法律效力的仲裁裁决”。"
    (fun f =>
      ⟨f.debtorOrPropertyOutsidePrc.and f.isEffectivePrcCourtDecision,
       FactStatus.all [f.debtorOrPropertyOutsidePrc, f.isEffectivePrcCourtDecision,
         f.hasTreatyOrReciprocityForCourtRequest],
       f.debtorOrPropertyOutsidePrc.and f.isEffectiveArbitralAwardMadeInPrc⟩)
    (externalFacts := ["被执行人或其财产是否在我国领域外", "是否属我国生效裁判或我国领域内依法作出的生效仲裁裁决", "是否存在条约或互惠基础"])

theorem art297_full_tristate_spec (f : Art297Facts) :
    ((art297OutboundRecognitionAndEnforcement.expected f).partyDirectApplicationForCourtDecision = .established ↔
      f.debtorOrPropertyOutsidePrc = .established ∧ f.isEffectivePrcCourtDecision = .established) ∧
    ((art297OutboundRecognitionAndEnforcement.expected f).partyDirectApplicationForCourtDecision = .negated ↔
      f.debtorOrPropertyOutsidePrc = .negated ∨ f.isEffectivePrcCourtDecision = .negated) ∧
    ((art297OutboundRecognitionAndEnforcement.expected f).courtRequestForCourtDecision = .established ↔
      f.debtorOrPropertyOutsidePrc = .established ∧ f.isEffectivePrcCourtDecision = .established ∧
      f.hasTreatyOrReciprocityForCourtRequest = .established) ∧
    ((art297OutboundRecognitionAndEnforcement.expected f).courtRequestForCourtDecision = .negated ↔
      f.debtorOrPropertyOutsidePrc = .negated ∨ f.isEffectivePrcCourtDecision = .negated ∨
      f.hasTreatyOrReciprocityForCourtRequest = .negated) ∧
    ((art297OutboundRecognitionAndEnforcement.expected f).partyDirectApplicationForPrcAward = .established ↔
      f.debtorOrPropertyOutsidePrc = .established ∧ f.isEffectiveArbitralAwardMadeInPrc = .established) ∧
    ((art297OutboundRecognitionAndEnforcement.expected f).partyDirectApplicationForPrcAward = .negated ↔
      f.debtorOrPropertyOutsidePrc = .negated ∨ f.isEffectiveArbitralAwardMadeInPrc = .negated) := by
  simp [art297OutboundRecognitionAndEnforcement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 298–303 条：外国法院生效裁判的承认和执行、五项不予承认事由、无管辖权认定与十日复议 -/

/-- 第 298 条：申请或请求中国法院承认和执行外国法院生效裁判输入。 -/
@[legal_model] structure Art298Facts where
  isEffectiveForeignCourtDecision : FactStatus
  partyAppliedDirectlyToCompetentIntermediateCourt : FactStatus
  foreignCourtRequestedUnderTreatyOrReciprocity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art298InboundRecognitionApplication : LegalModel (Art298Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 298) "1"
      "外国法院作出的发生法律效力的判决、裁定，需要人民法院承认和执行的，可以由当事人直接向有管辖权的中级人民法院申请承认和执行，也可以由外国法院依照该国与中华人民共和国缔结或者参加的国际条约的规定，或者按照互惠原则，请求人民法院承认和执行。")
    "外国法院生效判决、裁定须经当事人直接向有管辖权中级法院申请，或由外国法院依条约/互惠请求人民法院承认和执行。"
    "级别管辖集中于中级人民法院。"
    (fun f => f.isEffectiveForeignCourtDecision.and
      (f.partyAppliedDirectlyToCompetentIntermediateCourt.or f.foreignCourtRequestedUnderTreatyOrReciprocity))
    (externalFacts := ["是否属外国法院作出的发生法律效力的判决或裁定", "是否由当事人向有管辖权中级法院直接申请或外国法院依条约/互惠请求"])

theorem art298_full_tristate_spec (f : Art298Facts) :
    (art298InboundRecognitionApplication.expected f = .established ↔
      f.isEffectiveForeignCourtDecision = .established ∧
      (f.partyAppliedDirectlyToCompetentIntermediateCourt = .established ∨
        f.foreignCourtRequestedUnderTreatyOrReciprocity = .established)) ∧
    (art298InboundRecognitionApplication.expected f = .negated ↔
      f.isEffectiveForeignCourtDecision = .negated ∨
      (f.partyAppliedDirectlyToCompetentIntermediateCourt = .negated ∧
        f.foreignCourtRequestedUnderTreatyOrReciprocity = .negated)) := by
  simp [art298InboundRecognitionApplication, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 299 条：承认和执行外国法院生效裁判正面审查门输入。 -/
@[legal_model] structure Art299Facts where
  hasTreatyOrReciprocity : FactStatus
  violatesPrcBasicLegalPrinciples : FactStatus
  harmsSovereigntySecurityOrPublicInterest : FactStatus
  executionNeeded : FactStatus
  deriving DecidableEq, Repr

/-- 第 299 条输出：正面审查通过裁定承认效力、以及需要执行时发出执行令。 -/
@[legal_model] structure Art299Outcome where
  positiveRecognitionGatePassed : FactStatus
  issueExecutionOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art299ForeignDecisionPositiveReview : LegalModel (Art299Facts → Art299Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 299) "1"
      "人民法院对申请或者请求承认和执行的外国法院作出的发生法律效力的判决、裁定，依照中华人民共和国缔结或者参加的国际条约，或者按照互惠原则进行审查后，认为不违反中华人民共和国法律的基本原则且不损害国家主权、安全、社会公共利益的，裁定承认其效力；需要执行的，发出执行令，依照本法的有关规定执行。")
    "依条约或互惠原则审查，不违反我国法律基本原则且不损害国家主权、安全、社会公共利益的裁定承认其效力；需要执行的发出执行令。"
    "须同时结合第300条五项强制不予承认和执行事由及第301条无管辖权认定综合适用。"
    (fun f =>
      let pass := FactStatus.all [f.hasTreatyOrReciprocity,
        f.violatesPrcBasicLegalPrinciples.not, f.harmsSovereigntySecurityOrPublicInterest.not]
      ⟨pass, pass.and f.executionNeeded⟩)
    (externalFacts := ["是否具国际条约或互惠原则基础", "是否违反我国法律基本原则", "是否损害国家主权、安全、社会公共利益", "是否需要执行"])

theorem art299_full_tristate_spec (f : Art299Facts) :
    ((art299ForeignDecisionPositiveReview.expected f).positiveRecognitionGatePassed = .established ↔
      f.hasTreatyOrReciprocity = .established ∧ f.violatesPrcBasicLegalPrinciples = .negated ∧
      f.harmsSovereigntySecurityOrPublicInterest = .negated) ∧
    ((art299ForeignDecisionPositiveReview.expected f).positiveRecognitionGatePassed = .negated ↔
      f.hasTreatyOrReciprocity = .negated ∨ f.violatesPrcBasicLegalPrinciples = .established ∨
      f.harmsSovereigntySecurityOrPublicInterest = .established) ∧
    ((art299ForeignDecisionPositiveReview.expected f).issueExecutionOrder = .established ↔
      (art299ForeignDecisionPositiveReview.expected f).positiveRecognitionGatePassed = .established ∧
      f.executionNeeded = .established) ∧
    ((art299ForeignDecisionPositiveReview.expected f).issueExecutionOrder = .negated ↔
      (art299ForeignDecisionPositiveReview.expected f).positiveRecognitionGatePassed = .negated ∨
      f.executionNeeded = .negated) := by
  simp [art299ForeignDecisionPositiveReview, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 300 条明列的五项外国裁判强制不予承认和执行事由（2023 年修正新增系统化清单）。 -/
@[legal_model, legal_non_action] inductive Art300RefusalGround where
  | noForeignJurisdictionPerArt301
  | improperServiceNoHearingOrNoRepresentation
  | obtainedByFraud
  | prcOrThirdCountryResJudicataConflict
  | violatesBasicPrinciplesOrSovereigntySecurityPublicInterest
  deriving DecidableEq, Repr

@[legal_model] def art300RefusalGrounds : LegalModel (List Art300RefusalGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 300) "1"
      "对申请或者请求承认和执行的外国法院作出的发生法律效力的判决、裁定，人民法院经审查，有下列情形之一的，裁定不予承认和执行：\n（一）依据本法第三百零一条的规定，外国法院对案件无管辖权；\n（二）被申请人未得到合法传唤或者虽经合法传唤但未获得合理的陈述、辩论机会，或者无诉讼行为能力的当事人未得到适当代理；\n（三）判决、裁定是通过欺诈方式取得；\n（四）人民法院已对同一纠纷作出判决、裁定，或者已经承认第三国法院对同一纠纷作出的判决、裁定；\n（五）违反中华人民共和国法律的基本原则或者损害国家主权、安全、社会公共利益。")
    "第300条明列五项外国裁判强制不予承认和执行事由：依第301条无管辖权、程序正当性瑕疵、欺诈取得、既判力冲突及基本原则/主权安全公益红线。"
    "只要具备五项事由之一，即便满足第299条条约或互惠前提亦须裁定不予承认和执行。"
    [.noForeignJurisdictionPerArt301, .improperServiceNoHearingOrNoRepresentation,
     .obtainedByFraud, .prcOrThirdCountryResJudicataConflict,
     .violatesBasicPrinciplesOrSovereigntySecurityPublicInterest]

@[legal_model] def art300RefusalGroundTerms : LegalModel.EnumerationMapping art300RefusalGrounds :=
  art300RefusalGrounds.mapAtoms [
    ("依据本法第三百零一条的规定，外国法院对案件无管辖权", .noForeignJurisdictionPerArt301),
    ("被申请人未得到合法传唤或者虽经合法传唤但未获得合理的陈述、辩论机会，或者无诉讼行为能力的当事人未得到适当代理",
     .improperServiceNoHearingOrNoRepresentation),
    ("判决、裁定是通过欺诈方式取得", .obtainedByFraud),
    ("人民法院已对同一纠纷作出判决、裁定，或者已经承认第三国法院对同一纠纷作出的判决、裁定",
     .prcOrThirdCountryResJudicataConflict),
    ("违反中华人民共和国法律的基本原则或者损害国家主权、安全、社会公共利益",
     .violatesBasicPrinciplesOrSovereigntySecurityPublicInterest)
  ]

/-- 第 300 条：外国裁判强制不予承认和执行输入。 -/
@[legal_model] structure Art300Facts where
  groundPresent : Art300RefusalGround → FactStatus

@[legal_model] def art300ForeignDecisionRefusal : LegalModel (Art300Facts → FactStatus) :=
  art300RefusalGrounds.withExpected
    (fun f => fsAny (art300RefusalGrounds.expected.map f.groundPresent))
    "只要外国法院裁判存在第300条五项情形之一，人民法院经审查即应裁定不予承认和执行。"
    "五项情形全部否定时否定不予承认；任一项未查明且无成立项时保持未决。"

theorem art300_full_tristate_spec (f : Art300Facts) :
    (art300ForeignDecisionRefusal.expected f = .established ↔
      ∃ g : Art300RefusalGround, f.groundPresent g = .established) ∧
    (art300ForeignDecisionRefusal.expected f = .negated ↔
      ∀ g : Art300RefusalGround, f.groundPresent g = .negated) := by
  have hmem : ∀ g : Art300RefusalGround, g ∈ art300RefusalGrounds.expected := by
    intro g; cases g <;> decide
  have hex : fsAny (art300RefusalGrounds.expected.map f.groundPresent) = .established ↔
      ∃ g : Art300RefusalGround, f.groundPresent g = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨g, _, rfl⟩, hg⟩ => ⟨g, hg⟩,
      fun ⟨g, hg⟩ => ⟨f.groundPresent g, ⟨g, hmem g, rfl⟩, hg⟩⟩
  have hneg : fsAny (art300RefusalGrounds.expected.map f.groundPresent) = .negated ↔
      ∀ g : Art300RefusalGround, f.groundPresent g = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h g => h (f.groundPresent g) ⟨g, hmem g, rfl⟩,
      fun h _ ⟨g, _, heq⟩ => heq ▸ h g⟩
  simp [art300ForeignDecisionRefusal, LegalModel.withExpected, hex, hneg]

/-- 第 301 条明列的三项认定外国法院对案件无管辖权事由（2023 年修正新增间接管辖权审查规则）。 -/
@[legal_model, legal_non_action] inductive Art301NoJurisdictionGround where
  | noJurisdictionUnderForeignLawOrNoAppropriateConnection
  | violatesPrcExclusiveJurisdiction
  | violatesExclusiveChoiceOfCourtAgreement
  deriving DecidableEq, Repr

@[legal_model] def art301NoJurisdictionGrounds : LegalModel (List Art301NoJurisdictionGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 301) "1"
      "有下列情形之一的，人民法院应当认定该外国法院对案件无管辖权：\n（一）外国法院依照其法律对案件没有管辖权，或者虽然依照其法律有管辖权但与案件所涉纠纷无适当联系；\n（二）违反本法对专属管辖的规定；\n（三）违反当事人排他性选择法院管辖的协议。")
    "第301条明列三项认定外国法院无管辖权标准：依外国法无管辖权或虽有但与纠纷无适当联系、违反我国专属管辖、违反当事人排他性法院选择协议。"
    "直接为第300条第1项“依据本法第三百零一条的规定，外国法院对案件无管辖权”提供法定判定依据。"
    [.noJurisdictionUnderForeignLawOrNoAppropriateConnection,
     .violatesPrcExclusiveJurisdiction, .violatesExclusiveChoiceOfCourtAgreement]

@[legal_model] def art301NoJurisdictionGroundTerms :
    LegalModel.EnumerationMapping art301NoJurisdictionGrounds :=
  art301NoJurisdictionGrounds.mapAtoms [
    ("外国法院依照其法律对案件没有管辖权，或者虽然依照其法律有管辖权但与案件所涉纠纷无适当联系",
     .noJurisdictionUnderForeignLawOrNoAppropriateConnection),
    ("违反本法对专属管辖的规定", .violatesPrcExclusiveJurisdiction),
    ("违反当事人排他性选择法院管辖的协议", .violatesExclusiveChoiceOfCourtAgreement)
  ]

/-- 第 301 条：外国法院无管辖权认定输入。 -/
@[legal_model] structure Art301Facts where
  groundPresent : Art301NoJurisdictionGround → FactStatus

@[legal_model] def art301ForeignCourtLacksJurisdiction : LegalModel (Art301Facts → FactStatus) :=
  art301NoJurisdictionGrounds.withExpected
    (fun f => fsAny (art301NoJurisdictionGrounds.expected.map f.groundPresent))
    "只要具备第301条三项情形之一，人民法院即应当认定该外国法院对案件无管辖权。"
    "有效防范外国法院过度长臂管辖裁判在我国获得承认。"

theorem art301_full_tristate_spec (f : Art301Facts) :
    (art301ForeignCourtLacksJurisdiction.expected f = .established ↔
      ∃ g : Art301NoJurisdictionGround, f.groundPresent g = .established) ∧
    (art301ForeignCourtLacksJurisdiction.expected f = .negated ↔
      ∀ g : Art301NoJurisdictionGround, f.groundPresent g = .negated) := by
  have hmem : ∀ g : Art301NoJurisdictionGround, g ∈ art301NoJurisdictionGrounds.expected := by
    intro g; cases g <;> decide
  have hex : fsAny (art301NoJurisdictionGrounds.expected.map f.groundPresent) = .established ↔
      ∃ g : Art301NoJurisdictionGround, f.groundPresent g = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨g, _, rfl⟩, hg⟩ => ⟨g, hg⟩,
      fun ⟨g, hg⟩ => ⟨f.groundPresent g, ⟨g, hmem g, rfl⟩, hg⟩⟩
  have hneg : fsAny (art301NoJurisdictionGrounds.expected.map f.groundPresent) = .negated ↔
      ∀ g : Art301NoJurisdictionGround, f.groundPresent g = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h g => h (f.groundPresent g) ⟨g, hmem g, rfl⟩,
      fun h _ ⟨g, _, heq⟩ => heq ▸ h g⟩
  simp [art301ForeignCourtLacksJurisdiction, LegalModel.withExpected, hex, hneg]

/-- 第 302 条：申请承认外国裁判与我国法院正在审理同一纠纷的中止/恢复/驳回联动输入。 -/
@[legal_model] structure Art302Facts where
  sameDisputePendingInPrcCourt : FactStatus
  meetsRecognitionConditions : FactStatus
  executionNeeded : FactStatus
  deriving DecidableEq, Repr

/-- 第 302 条输出：可中止国内诉讼、不符合条件则不予承认并恢复诉讼、符合条件则承认（按需发执行令）并驳回已中止诉讼。 -/
@[legal_model] structure Art302Outcome where
  stayPendingPrcSuitPermitted : FactStatus
  refuseAndResumeStayedSuit : FactStatus
  recognizeAndDismissStayedSuit : FactStatus
  issueExecutionOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art302RecognitionAndPendingSuitCoordination : LegalModel (Art302Facts → Art302Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 302) "1-2"
      "当事人向人民法院申请承认和执行外国法院作出的发生法律效力的判决、裁定，该判决、裁定涉及的纠纷与人民法院正在审理的纠纷属于同一纠纷的，人民法院可以裁定中止诉讼。\n外国法院作出的发生法律效力的判决、裁定不符合本法规定的承认条件的，人民法院裁定不予承认和执行，并恢复已经中止的诉讼；符合本法规定的承认条件的，人民法院裁定承认其效力；需要执行的，发出执行令，依照本法的有关规定执行；对已经中止的诉讼，裁定驳回起诉。")
    "外国裁判承认审查与国内同纠纷未决诉讼联动：审查期间可中止诉讼；不符合承认条件的裁定不予承认并恢复中止的诉讼；符合承认条件的裁定承认（需要执行发执行令）并裁定驳回已中止的起诉。"
    "避免同一纠纷出现相互矛盾的生效裁判或程序悬空。"
    (fun f =>
      ⟨f.sameDisputePendingInPrcCourt,
       f.sameDisputePendingInPrcCourt.and f.meetsRecognitionConditions.not,
       f.sameDisputePendingInPrcCourt.and f.meetsRecognitionConditions,
       f.meetsRecognitionConditions.and f.executionNeeded⟩)
    (externalFacts := ["承认申请所涉纠纷是否与我国法院正在审理的纠纷属同一纠纷", "外国裁判是否符合本法规定的承认条件", "是否需要执行"])

theorem art302_full_tristate_spec (f : Art302Facts) :
    ((art302RecognitionAndPendingSuitCoordination.expected f).stayPendingPrcSuitPermitted = .established ↔
      f.sameDisputePendingInPrcCourt = .established) ∧
    ((art302RecognitionAndPendingSuitCoordination.expected f).stayPendingPrcSuitPermitted = .negated ↔
      f.sameDisputePendingInPrcCourt = .negated) ∧
    ((art302RecognitionAndPendingSuitCoordination.expected f).refuseAndResumeStayedSuit = .established ↔
      f.sameDisputePendingInPrcCourt = .established ∧ f.meetsRecognitionConditions = .negated) ∧
    ((art302RecognitionAndPendingSuitCoordination.expected f).refuseAndResumeStayedSuit = .negated ↔
      f.sameDisputePendingInPrcCourt = .negated ∨ f.meetsRecognitionConditions = .established) ∧
    ((art302RecognitionAndPendingSuitCoordination.expected f).recognizeAndDismissStayedSuit = .established ↔
      f.sameDisputePendingInPrcCourt = .established ∧ f.meetsRecognitionConditions = .established) ∧
    ((art302RecognitionAndPendingSuitCoordination.expected f).recognizeAndDismissStayedSuit = .negated ↔
      f.sameDisputePendingInPrcCourt = .negated ∨ f.meetsRecognitionConditions = .negated) ∧
    ((art302RecognitionAndPendingSuitCoordination.expected f).issueExecutionOrder = .established ↔
      f.meetsRecognitionConditions = .established ∧ f.executionNeeded = .established) ∧
    ((art302RecognitionAndPendingSuitCoordination.expected f).issueExecutionOrder = .negated ↔
      f.meetsRecognitionConditions = .negated ∨ f.executionNeeded = .negated) := by
  simp [art302RecognitionAndPendingSuitCoordination, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-- 第 303 条：承认/不予承认外国裁判裁定十日向上级院复议输入。 -/
@[legal_model] structure Art303Facts where
  isRecognitionOrRefusalRuling : FactStatus
  rulingServedDate : Ymd
  reconsiderationDate : Ymd
  appliedToNextHigherCourt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art303RecognitionReconsideration : LegalModel (Art303Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 303) "1"
      "当事人对承认和执行或者不予承认和执行的裁定不服的，可以自裁定送达之日起十日内向上一级人民法院申请复议。")
    "当事人不服承认和执行或者不予承认和执行裁定的，有权自裁定送达之日起10日内向上一级人民法院申请复议。"
    "2023年修正新增救济条款，采用精确公历加日（`Ymd.addDays? 10`）。"
    (fun f => FactStatus.all [f.isRecognitionOrRefusalRuling, f.appliedToNextHigherCourt,
      withinCalendarDays f.rulingServedDate f.reconsiderationDate 10])
    (externalFacts := ["是否为承认和执行或不予承认和执行裁定", "裁定送达日与申请复议日", "是否向上一级人民法院申请"])

theorem art303_full_tristate_spec (f : Art303Facts) :
    (art303RecognitionReconsideration.expected f = .established ↔
      f.isRecognitionOrRefusalRuling = .established ∧ f.appliedToNextHigherCourt = .established ∧
      withinCalendarDays f.rulingServedDate f.reconsiderationDate 10 = .established) ∧
    (art303RecognitionReconsideration.expected f = .negated ↔
      f.isRecognitionOrRefusalRuling = .negated ∨ f.appliedToNextHigherCourt = .negated ∨
      withinCalendarDays f.rulingServedDate f.reconsiderationDate 10 = .negated) := by
  simp [art303RecognitionReconsideration, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 304 条：域外仲裁裁决承认与执行的中院管辖扩展及条约/互惠办理 -/

/-- 第 304 条：域外仲裁裁决申请承认和执行输入。 -/
@[legal_model] structure Art304Facts where
  awardMadeOutsidePrcAndEffective : FactStatus
  debtorOrPropertyInPrc : FactStatus
  filedAtDebtorOrPropertyIntermediateCourt : FactStatus
  filedAtApplicantDomicileOrAppropriateConnectionIntermediateCourt : FactStatus
  hasTreatyOrReciprocityBasis : FactStatus
  deriving DecidableEq, Repr

/-- 第 304 条输出：中院管辖合规及满足条约/互惠办理条件。 -/
@[legal_model] structure Art304Outcome where
  jurisdictionProper : FactStatus
  handlingRequirementsMet : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art304ForeignArbitralAwardRecognition : LegalModel (Art304Facts → Art304Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 304) "1"
      "在中华人民共和国领域外作出的发生法律效力的仲裁裁决，需要人民法院承认和执行的，当事人可以直接向被执行人住所地或者其财产所在地的中级人民法院申请。被执行人住所地或者其财产不在中华人民共和国领域内的，当事人可以向申请人住所地或者与裁决的纠纷有适当联系的地点的中级人民法院申请。人民法院应当依照中华人民共和国缔结或者参加的国际条约，或者按照互惠原则办理。")
    "域外有效仲裁裁决原则向被执行人住所地或财产所在地中院申请；被执行人住所地与财产均不在境内时，可向申请人住所地或与纠纷有适当联系地点的中院申请；法院依条约（如纽约公约）或互惠原则办理。"
    "2023年修正将客体由“国外仲裁机构裁决”改为按仲裁地界定的“领域外作出的仲裁裁决”，并增设申请人住所地/适当联系地兜底管辖。"
    (fun f =>
      let juris :=
        (f.debtorOrPropertyInPrc.and f.filedAtDebtorOrPropertyIntermediateCourt).or
          (f.debtorOrPropertyInPrc.not.and f.filedAtApplicantDomicileOrAppropriateConnectionIntermediateCourt)
      ⟨juris, FactStatus.all [f.awardMadeOutsidePrcAndEffective, juris, f.hasTreatyOrReciprocityBasis]⟩)
    (externalFacts := ["裁决是否在我国领域外作出且已生效", "被执行人住所地或财产是否在我国境内及所选管辖中院", "是否具条约或互惠基础"])

theorem art304_full_tristate_spec (f : Art304Facts) :
    ((art304ForeignArbitralAwardRecognition.expected f).jurisdictionProper = .established ↔
      (f.debtorOrPropertyInPrc = .established ∧ f.filedAtDebtorOrPropertyIntermediateCourt = .established) ∨
      (f.debtorOrPropertyInPrc = .negated ∧
        f.filedAtApplicantDomicileOrAppropriateConnectionIntermediateCourt = .established)) ∧
    ((art304ForeignArbitralAwardRecognition.expected f).jurisdictionProper = .negated ↔
      (f.debtorOrPropertyInPrc = .negated ∨ f.filedAtDebtorOrPropertyIntermediateCourt = .negated) ∧
      (f.debtorOrPropertyInPrc = .established ∨
        f.filedAtApplicantDomicileOrAppropriateConnectionIntermediateCourt = .negated)) ∧
    ((art304ForeignArbitralAwardRecognition.expected f).handlingRequirementsMet = .established ↔
      f.awardMadeOutsidePrcAndEffective = .established ∧
      (art304ForeignArbitralAwardRecognition.expected f).jurisdictionProper = .established ∧
      f.hasTreatyOrReciprocityBasis = .established) ∧
    ((art304ForeignArbitralAwardRecognition.expected f).handlingRequirementsMet = .negated ↔
      f.awardMadeOutsidePrcAndEffective = .negated ∨
      (art304ForeignArbitralAwardRecognition.expected f).jurisdictionProper = .negated ∨
      f.hasTreatyOrReciprocityBasis = .negated) := by
  simp [art304ForeignArbitralAwardRecognition, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 305 条：涉及外国国家的民事诉讼与外国国家豁免法衔接 -/

/-- 第 305 条：涉及外国国家民事诉讼法律适用输入。 -/
@[legal_model] structure Art305Facts where
  involvesForeignState : FactStatus
  foreignStateImmunityLawHasProvision : FactStatus
  deriving DecidableEq, Repr

/-- 第 305 条输出：优先适用外国国家豁免法与无规定时补充适用本法。 -/
@[legal_model] structure Art305Outcome where
  applyForeignStateImmunityLaw : FactStatus
  fallbackToCivilProcedureLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art305ForeignStateImmunityLink : LegalModel (Art305Facts → Art305Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 305) "1"
      "涉及外国国家的民事诉讼，适用中华人民共和国有关外国国家豁免的法律规定；有关法律没有规定的，适用本法。")
    "涉及外国国家的民事诉讼优先适用《中华人民共和国外国国家豁免法》等专门法律规定，有关法律无规定的适用本法。"
    "2023年修正与同日通过、同日施行（2024-01-01）的《外国国家豁免法》直接衔接。"
    (fun f =>
      ⟨f.involvesForeignState.and f.foreignStateImmunityLawHasProvision,
       f.involvesForeignState.and f.foreignStateImmunityLawHasProvision.not⟩)
    (externalFacts := ["民事诉讼是否涉及外国国家", "我国有关外国国家豁免的法律对该事项是否有规定"])

theorem art305_full_tristate_spec (f : Art305Facts) :
    ((art305ForeignStateImmunityLink.expected f).applyForeignStateImmunityLaw = .established ↔
      f.involvesForeignState = .established ∧ f.foreignStateImmunityLawHasProvision = .established) ∧
    ((art305ForeignStateImmunityLink.expected f).applyForeignStateImmunityLaw = .negated ↔
      f.involvesForeignState = .negated ∨ f.foreignStateImmunityLawHasProvision = .negated) ∧
    ((art305ForeignStateImmunityLink.expected f).fallbackToCivilProcedureLaw = .established ↔
      f.involvesForeignState = .established ∧ f.foreignStateImmunityLawHasProvision = .negated) ∧
    ((art305ForeignStateImmunityLink.expected f).fallbackToCivilProcedureLaw = .negated ↔
      f.involvesForeignState = .negated ∨ f.foreignStateImmunityLawHasProvision = .established) := by
  simp [art305ForeignStateImmunityLink, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 306 条：原法公布日施行及 1982 年试行法同时废止（历史留存施行条款） -/

/-- 第 306 条：原法公布日施行及试行法废止输入。 -/
@[legal_model] structure Art306Facts where
  promulgationDate : Ymd
  checkDate : Ymd
  deriving DecidableEq, Repr

/-- 第 306 条输出：本法已依原公布日施行与 1982 年《民事诉讼法（试行）》同时废止。 -/
@[legal_model] structure Art306Outcome where
  originalLawInForce : FactStatus
  trialLawRepealed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art306OriginalCommencementAndRepeal : LegalModel (Art306Facts → Art306Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 306) "1"
      "本法自公布之日起施行，《中华人民共和国民事诉讼法（试行）》同时废止。")
    "本条系1991-04-09原法公布施行与同时废止1982年试行法的历史留存条款：自原法公布日（含）起本法施行且试行法同时废止。"
    "注意：2023-09-01第五次修正案的新增与修改条文依修正决定自2024-01-01施行，不依本条历史原公布日倒推溯及。"
    (fun f =>
      let inForce :=
        if !f.promulgationDate.valid || !f.checkDate.valid then .undetermined
        else FactStatus.ofBool (f.promulgationDate.le f.checkDate)
      ⟨inForce, inForce⟩)
    (externalFacts := ["1991年原法公布公历日（1991-04-09）与核查公历日"])

theorem art306_full_tristate_spec (f : Art306Facts) :
    ((art306OriginalCommencementAndRepeal.expected f).originalLawInForce = .established ↔
      f.promulgationDate.valid = true ∧ f.checkDate.valid = true ∧
      f.promulgationDate.le f.checkDate = true) ∧
    ((art306OriginalCommencementAndRepeal.expected f).originalLawInForce = .negated ↔
      f.promulgationDate.valid = true ∧ f.checkDate.valid = true ∧
      f.promulgationDate.le f.checkDate = false) ∧
    ((art306OriginalCommencementAndRepeal.expected f).trialLawRepealed =
      (art306OriginalCommencementAndRepeal.expected f).originalLawInForce) := by
  unfold art306OriginalCommencementAndRepeal
  simp only [LegalModel.literal]
  by_cases hp : f.promulgationDate.valid = true
  · by_cases hc : f.checkDate.valid = true
    · simp [hp, hc, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff]
    · have hc' : f.checkDate.valid = false := by cases h : f.checkDate.valid <;> simp_all
      simp [hp, hc']
  · have hp' : f.promulgationDate.valid = false := by cases h : f.promulgationDate.valid <;> simp_all
    simp [hp']

/-! ## 跨条深度结构定理（第 248 vs 291 条双轨仲裁审查非对称、第 299–301 条外国裁判承认/拒绝联锁） -/

/-- 第 248 条 vs 第 291 条双轨仲裁司法审查非对称（`constructiveLeave`）：
仅存在伪造证据（第 248 条第 4 项）而无其他程序瑕疵与公益违背时，国内仲裁裁决触发不予执行，而第 291 条四项程序清单均不命中。 -/
theorem art248_art291_domestic_vs_foreign_arbitration_asymmetry :
    (art248DomesticArbitralAwardEnforcement.expected
      { lawfullyEstablishedAwardAndDefault := .established
        collegialPanelVerifiedGround := fun g =>
          if g = .forgedEvidence then .established else .negated
        violatesPublicInterest := .negated
        hasWrittenArbitrationAgreementForRearbitration := .negated }).ruleNonEnforcement = .established ∧
    art291ForeignArbitralNonEnforcement.expected
      { collegialPanelVerifiedGround := fun _ => .negated
        violatesPublicInterest := .negated } = .negated := by
  decide

/-- 第 299、300、301 条外国裁判承认与拒绝联锁：即便通过第 299 条条约/互惠与基本原则/公益正面审查门，
只要依第 301 条认定外国法院无管辖权并触发第 300 条第 1 项，仍须裁定不予承认和执行。 -/
theorem art299_art300_art301_recognition_refusal_integration
    (f301 : Art301Facts) (hnoJuris : art301ForeignCourtLacksJurisdiction.expected f301 = .established) :
    (art299ForeignDecisionPositiveReview.expected ⟨.established, .negated, .negated, .established⟩).positiveRecognitionGatePassed = .established ∧
    art300ForeignDecisionRefusal.expected
      { groundPresent := fun g =>
          match g with
          | .noForeignJurisdictionPerArt301 => art301ForeignCourtLacksJurisdiction.expected f301
          | _ => .negated } = .established := by
  refine ⟨by decide, ?_⟩
  rw [ (art300_full_tristate_spec _).1 ]
  exact ⟨.noForeignJurisdictionPerArt301, hnoJuris⟩

/-! ## 匿名临界回归样例 -/

example : (art303RecognitionReconsideration.expected ⟨.established, ⟨2024, 5, 1⟩, ⟨2024, 5, 11⟩, .established⟩) = .established := by decide
example : (art303RecognitionReconsideration.expected ⟨.established, ⟨2024, 5, 1⟩, ⟨2024, 5, 12⟩, .established⟩) = .negated := by decide
example : (art304ForeignArbitralAwardRecognition.expected ⟨.established, .negated, .negated, .established, .established⟩).handlingRequirementsMet = .established := by decide
example : (art306OriginalCommencementAndRepeal.expected ⟨⟨1991, 4, 9⟩, ⟨1991, 4, 8⟩⟩).originalLawInForce = .negated := by decide
example : (art306OriginalCommencementAndRepeal.expected ⟨⟨1991, 4, 9⟩, ⟨1991, 4, 9⟩⟩).trialLawRepealed = .established := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.ForeignArbitrationAssistanceAndSupplementary
