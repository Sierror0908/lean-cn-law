import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农村集体经济组织法》会议记录、任职回避、禁止行为与担保无效责任

2024 年 6 月 28 日通过，2025 年 5 月 1 日起施行，现行有效（`cn_03_024`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c30834/202406/t20240628_437883.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农村集体经济组织法`。

本模块建模并证明第四章（第 33–35 条）与第七章（第 58 条）的治理廉洁与违法责任规则：
- 第 33 条：四类机构召开会议制作与保存会议记录义务；
- 第 34 条：交叉任职许可与监事任职回避（并显性证明“主要经营管理人员”未列入第 34 条第 2 款禁任监事名单的解释空白）；
- 第 35 条：诚实信用与勤勉谨慎忠实义务、十项绝对禁止行为（涵盖集体财产担保、违规替地方政府举债、成为合伙企业普通合伙人等）；
- 第 58 条：违反第 35 条第 2 款的分层行政/民事/刑事责任，以及第 58 条第 2 款“以集体财产提供担保无效”的绝对无效后果，
  并与第 57 条第 1 款但书“善意相对人保护”并列建模，严格证出善意债权人接受集体财产担保时的跨条文张力（待法学复核）。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectiveGovernanceIntegrity

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第 33 条：四类会议制作与保存会议记录义务 -/

/-- 第 33 条：须依法制作、保存会议记录的四类治理机构。 -/
@[legal_model, legal_non_action] inductive RecordedOrgan where
  | memberAssembly
  | representativeAssembly
  | council
  | supervisoryBody
  deriving DecidableEq, Repr

@[legal_model] def recordedOrgans : LegalModel (List RecordedOrgan) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 33 "1"
       "农村集体经济组织成员大会、成员代表大会、理事会、监事会或者监事召开会议，应当按照规定制作、保存会议记录。"
     methods := [.literal]
     conclusion := "成员大会、成员代表大会、理事会、监事会或者监事四类机构召开会议均负有制作并保存会议记录的法定义务。"
     scopeNote := "仅核会议记录义务的履行，不涉及会议记录保存年限或电子存档格式等细则。" },
   [.memberAssembly, .representativeAssembly, .council, .supervisoryBody]⟩

@[legal_model] def recordedOrgansMapping : LegalModel.EnumerationMapping recordedOrgans :=
  { entries := [
      ("成员大会", [.memberAssembly]),
      ("成员代表大会", [.representativeAssembly]),
      ("理事会", [.council]),
      ("监事会或者监事", [.supervisoryBody])] }

@[legal_model] def meetingMinutesCompliant :
    LegalModel (RecordedOrgan → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := recordedOrgans.reading.source
     methods := [.literal]
     conclusion := "会议实际召开时，按规定制作且保存会议记录二者缺一不可；未召开会议时不触发本条制作义务。"
     scopeNote := "未召开会议返回已否定（无违约触发），若已召开但制作或保存任一项未核定则保留未定。"
     externalFacts := ["是否召开会议、是否按规定制作会议记录、是否按规定保存会议记录。"] },
   fun _ meetingHeld created preserved =>
     match meetingHeld with
     | .established => created.and preserved
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem art33_minutes_required_when_held (o : RecordedOrgan) (c p : FactStatus) :
    meetingMinutesCompliant.expected o .established c p = .established ↔
      c = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff c p

theorem art33_missing_preservation_fails (o : RecordedOrgan) :
    meetingMinutesCompliant.expected o .established .established .negated = .negated := rfl

/-! ## 第 34 条：交叉任职许可与监事任职回避（含主要经营管理人员遗漏空白分析） -/

/-- 第 34 条第 2 款明列不得担任监事会成员或监事的三类职务身份（及其近亲属）。 -/
@[legal_model, legal_non_action] inductive BarredSupervisorSourceRole where
  | councilMember
  | financeStaff
  | accountingStaff
  deriving DecidableEq, Repr

@[legal_model] def barredSupervisorSourceRoles : LegalModel (List BarredSupervisorSourceRole) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 34 "2"
       "农村集体经济组织理事会成员、财务人员、会计人员及其近亲属不得担任监事会成员或者监事。"
     methods := [.literal]
     conclusion := "理事会成员、财务人员、会计人员及其近亲属均不得担任本组织监事会成员或者监事。"
     scopeNote := "近亲属的具体范围依《民法典》第1045条等外部法源认定；本表仅列第34条第2款明文身份。" },
   [.councilMember, .financeStaff, .accountingStaff]⟩

@[legal_model] def barredSupervisorSourceRolesMapping :
    LegalModel.EnumerationMapping barredSupervisorSourceRoles :=
  { entries := [
      ("理事会成员", [.councilMember]),
      ("财务人员", [.financeStaff]),
      ("会计人员", [.accountingStaff])] }

/-- 第 34 条第 1 款：允许的基层治理交叉任职关系。 -/
@[legal_model] def crossAppointmentPermitted :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 34 "1"
       "农村集体经济组织理事会成员、监事会成员或者监事与村党组织领导班子成员、村民委员会成员可以根据情况交叉任职。"
     methods := [.literal, .systematic]
     supporting := [⟨barredSupervisorSourceRoles.reading.source, .relatedProvision,
       "交叉任职仍不得违反第34条第2款关于理事会/财务/会计人员及其近亲属不得任监事的强制禁止。"⟩]
     conclusion := "理事会或监事成员与村党组织班子成员、村民委员会成员交叉任职在法律上获准，但须同时满足不触犯第2款任职回避。"
     scopeNote := "“根据情况”保留地方与章程裁量，仅判断法律上是否受允许而非强制要求交叉任职。"
     externalFacts := ["是否属于村党组织领导班子或村民委员会成员与集体经济组织理事/监事交叉任职、是否触发第2款回避。"] },
   fun isVillageCrossRole violatesArt34p2 => isVillageCrossRole.and violatesArt34p2.not⟩

/-- 第 34 条第 2 款任职审查输入，同时单独保留“非理事会成员的主要经营管理人员”字段以忠实暴露条文边界。 -/
@[legal_model] structure SupervisorCandidateFacts where
  isCouncilMemberOrRelative : FactStatus
  isFinanceStaffOrRelative : FactStatus
  isAccountingStaffOrRelative : FactStatus
  isNonCouncilSeniorManager : FactStatus

/-- 第 34 条第 2 款字面禁任判定：仅审查理事会成员、财务人员、会计人员及其近亲属。 -/
@[legal_model] def barredFromSupervisorLiteral :
    LegalModel (SupervisorCandidateFacts → FactStatus) :=
  ⟨{ source := barredSupervisorSourceRoles.reading.source
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2"
          "农村集体经济组织理事会成员、监事会成员或者监事、主要经营管理人员不得有下列行为：",
        .relatedProvision, "第35条第2款与第58、60条均将“主要经营管理人员”与理事、监事并列规制，但第34条第2款未将其列入监事禁任名单。"⟩]
     conclusion := "字面口径下，只要候选人属于理事会成员、财务人员、会计人员或其近亲属之一，即绝对禁止担任监事；非理事会成员的主要经营管理人员未落入字面禁任名单。"
     scopeNote := "忠实反映第34条第2款字面范围；主要经营管理人员能否兼任监事存在解释空白（interpretiveGap），需结合章程与监督独立性目的解释进一步复核。"
     externalFacts := ["候选人是否属于理事会成员、财务人员、会计人员或其近亲属；是否为非理事的主要经营管理人员。"] },
   fun f =>
     (f.isCouncilMemberOrRelative.or f.isFinanceStaffOrRelative).or
       f.isAccountingStaffOrRelative⟩

theorem art34_barred_iff (f : SupervisorCandidateFacts) :
    barredFromSupervisorLiteral.expected f = .established ↔
      f.isCouncilMemberOrRelative = .established ∨
      f.isFinanceStaffOrRelative = .established ∨
      f.isAccountingStaffOrRelative = .established := by
  simp only [barredFromSupervisorLiteral, or_eq_established_iff, or_assoc]

/-- 候选解释（体系/目的扩张）：将同受第35、58、60条规制的“主要经营管理人员”纳入监事禁任回避。
本定义仅作多解释对照，不代表有权解释结论。 -/
@[legal_auxiliary "第34条第2款体系扩张候选解释（将主要经营管理人员纳入禁任监事），待法学复核"]
def barredFromSupervisorSystematic (f : SupervisorCandidateFacts) : FactStatus :=
  (barredFromSupervisorLiteral.expected f).or f.isNonCouncilSeniorManager

/-- 反隐藏冲突证明（待复核解释空白）：一名既非理事、亦非财务或会计人员且无近亲属关系的
“主要经营管理人员”，在第 34 条第 2 款字面口径下不被禁止担任监事，但在体系/目的解释下被禁止。 -/
theorem art34_seniorManager_omission_gap :
    let mgr : SupervisorCandidateFacts :=
      ⟨.negated, .negated, .negated, .established⟩
    barredFromSupervisorLiteral.expected mgr = .negated ∧
    barredFromSupervisorSystematic mgr = .established := by
  decide

theorem art34_crossAppointment_blocked_by_para2 :
    crossAppointmentPermitted.expected .established .established = .negated ∧
    crossAppointmentPermitted.expected .established .negated = .established := by
  decide

/-! ## 第 35 条：忠实勤勉义务与十项禁止行为 -/

/-- 第 35 条第 2 款列举的十项禁止行为。 -/
@[legal_model, legal_non_action] inductive ProhibitedOfficerAct where
  | encroachOrDestroyProperty
  | borrowFromOrg
  | guaranteeWithCollectiveProperty
  | borrowForLocalGovernment
  | illegalFundraising
  | underpricedTransferOrLease
  | becomeGeneralPartner
  | acceptKickbackCommission
  | leakTradeSecrets
  | otherHarmfulAct
  deriving DecidableEq, Repr

@[legal_model] def prohibitedOfficerActs : LegalModel (List ProhibitedOfficerAct) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2"
       "农村集体经济组织理事会成员、监事会成员或者监事、主要经营管理人员不得有下列行为："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.1" "（一）侵占、挪用、截留、哄抢、私分、破坏集体财产；", .relatedProvision, "第1项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.2" "（二）直接或者间接向农村集体经济组织借款；", .relatedProvision, "第2项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.3" "（三）以集体财产为本人或者他人债务提供担保；", .relatedProvision, "第3项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.4" "（四）违反法律法规或者国家有关规定为地方政府举借债务；", .relatedProvision, "第4项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.5" "（五）以农村集体经济组织名义开展非法集资等非法金融活动；", .relatedProvision, "第5项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.6" "（六）将集体财产低价折股、转让、租赁；", .relatedProvision, "第6项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.7" "（七）以集体财产加入合伙企业成为普通合伙人；", .relatedProvision, "第7项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.8" "（八）接受他人与农村集体经济组织交易的佣金归为己有；", .relatedProvision, "第8项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.9" "（九）泄露农村集体经济组织的商业秘密；", .relatedProvision, "第9项"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "2.10" "（十）其他损害农村集体经济组织合法权益的行为。", .relatedProvision, "第10项"⟩]
     conclusion := "理事会成员、监事会成员或者监事、主要经营管理人员绝对禁止实施十类损害集体财产与权益的行为。"
     scopeNote := "第7项禁止成为承担无限连带责任的普通合伙人，与第6条第3款出资设立市场主体有限责任规则相呼应。" },
   [.encroachOrDestroyProperty, .borrowFromOrg, .guaranteeWithCollectiveProperty,
    .borrowForLocalGovernment, .illegalFundraising, .underpricedTransferOrLease,
    .becomeGeneralPartner, .acceptKickbackCommission, .leakTradeSecrets,
    .otherHarmfulAct]⟩

@[legal_model] def prohibitedOfficerActsMapping :
    LegalModel.EnumerationMapping prohibitedOfficerActs :=
  { entries := [
      ("侵占、挪用、截留、哄抢、私分、破坏集体财产", [.encroachOrDestroyProperty]),
      ("直接或者间接向农村集体经济组织借款", [.borrowFromOrg]),
      ("以集体财产为本人或者他人债务提供担保", [.guaranteeWithCollectiveProperty]),
      ("违反法律法规或者国家有关规定为地方政府举借债务", [.borrowForLocalGovernment]),
      ("以农村集体经济组织名义开展非法集资等非法金融活动", [.illegalFundraising]),
      ("将集体财产低价折股、转让、租赁", [.underpricedTransferOrLease]),
      ("以集体财产加入合伙企业成为普通合伙人", [.becomeGeneralPartner]),
      ("接受他人与农村集体经济组织交易的佣金归为己有", [.acceptKickbackCommission]),
      ("泄露农村集体经济组织的商业秘密", [.leakTradeSecrets]),
      ("其他损害农村集体经济组织合法权益的行为", [.otherHarmfulAct])] }

/-- 第 35 条第 1 款：理事会成员、监事会成员或者监事的忠实勤勉义务。 -/
@[legal_model] def officerFiduciaryDutyMet :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 35 "1"
       "农村集体经济组织理事会成员、监事会成员或者监事应当遵守法律法规和农村集体经济组织章程，履行诚实信用、勤勉谨慎的义务，为农村集体经济组织及其成员的利益管理集体财产，处理农村集体经济组织事务。"
     methods := [.literal]
     conclusion := "理事会成员与监事须同时遵守法律章程、履行诚实信用勤勉谨慎义务并为集体及成员利益行事。"
     scopeNote := "第1款主体未写明主要经营管理人员，第2款则明确纳入主要经营管理人员。"
     externalFacts := ["是否遵守法律法规和章程、是否诚实信用勤勉谨慎、是否为集体及其成员利益管理财产与事务。"] },
   fun obeysLawCharter diligentForCollective noProhibitedAct =>
     FactStatus.all [obeysLawCharter, diligentForCollective, noProhibitedAct]⟩

theorem art35_fiduciary_iff (a b c : FactStatus) :
    officerFiduciaryDutyMet.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp [officerFiduciaryDutyMet, FactStatus.all_eq_established_iff]

/-! ## 第 58 条：违反第 35 条第 2 款的分层法律责任与集体财产担保绝对无效 -/

/-- 第 58 条第 1 款的分层责任判定输入。 -/
@[legal_model] structure OfficerViolationFacts where
  isCoveredOfficer : FactStatus
  committedArt35p2Act : FactStatus
  actKind : ProhibitedOfficerAct
  seriousCircumstance : FactStatus
  causedCollectiveLoss : FactStatus
  constitutesCrime : FactStatus

/-- 第 58 条第 1–2 款的分层责任与担保效力输出。 -/
@[legal_model] structure OfficerViolationConsequence where
  rectificationOrderTriggered : FactStatus
  disciplineOrAdminPenaltyTriggered : FactStatus
  civilCompensationTriggered : FactStatus
  criminalLiabilityTriggered : FactStatus
  guaranteeInvalid : FactStatus

/-- 第 58 条第 1–2 款：分层行政责令改正、处分/行政处罚、民事赔偿、刑事追责与担保无效规则。 -/
@[legal_model] def officerViolationConsequence :
    LegalModel (OfficerViolationFacts → OfficerViolationConsequence) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 58 "1"
       "农村集体经济组织理事会成员、监事会成员或者监事、主要经营管理人员有本法第三十五条第二款规定行为的，由乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门责令限期改正；情节严重的，依法给予处分或者行政处罚；造成集体财产损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 58 "2"
          "前款规定的人员违反本法规定，以集体财产为本人或者他人债务提供担保的，该担保无效。",
        .relatedProvision, "第58条第2款明定以集体财产为本人或他人债务提供担保一律无效。"⟩,
       ⟨prohibitedOfficerActs.reading.source, .relatedProvision, "第35条第2款十项禁止行为。"⟩]
     conclusion := "责任分层触发：有违规即触发责令限期改正；叠加情节严重触发处分或行政处罚；叠加财产损失触发赔偿；构成犯罪触发刑责；属第3项集体财产担保的，该担保绝对无效。"
     scopeNote := "第58条第2款未设置善意相对人例外，与第57条第1款但书形成跨条文张力（见下方对照定理）。"
     externalFacts := ["责任人员身份、实施第35条第2款行为、是否情节严重、是否造成集体财产损失、是否构成犯罪。"] },
   fun f =>
     let baseViolation := f.isCoveredOfficer.and f.committedArt35p2Act
     let isGuarantee := FactStatus.ofBool (decide (f.actKind = .guaranteeWithCollectiveProperty))
     { rectificationOrderTriggered := baseViolation
       disciplineOrAdminPenaltyTriggered := baseViolation.and f.seriousCircumstance
       civilCompensationTriggered := baseViolation.and f.causedCollectiveLoss
       criminalLiabilityTriggered := baseViolation.and f.constitutesCrime
       guaranteeInvalid := baseViolation.and isGuarantee }⟩

theorem art58_rectification_iff (f : OfficerViolationFacts) :
    (officerViolationConsequence.expected f).rectificationOrderTriggered = .established ↔
      f.isCoveredOfficer = .established ∧ f.committedArt35p2Act = .established :=
  FactStatus.and_eq_established_iff _ _

theorem art58_guarantee_unconditionally_invalid (f : OfficerViolationFacts)
    (hOff : f.isCoveredOfficer = .established)
    (hAct : f.committedArt35p2Act = .established)
    (hKind : f.actKind = .guaranteeWithCollectiveProperty) :
    (officerViolationConsequence.expected f).guaranteeInvalid = .established := by
  simp [officerViolationConsequence, hOff, hAct, hKind, FactStatus.ofBool, FactStatus.and]

theorem art58_non_guarantee_does_not_trigger_para2 (f : OfficerViolationFacts)
    (hKind : f.actKind ≠ .guaranteeWithCollectiveProperty) :
    (officerViolationConsequence.expected f).guaranteeInvalid = .negated := by
  simp only [officerViolationConsequence, hKind, decide_false, FactStatus.ofBool]
  cases f.isCoveredOfficer.and f.committedArt35p2Act <;> rfl

/-- 第 58 条第 2 款与第 57 条第 1 款但书的跨条文张力场景：
组织负责人/理事会作出决定并以集体财产为他人提供担保，且相对人为善意相对人。 -/
@[legal_model] structure GuaranteeCounterpartyCase where
  officerGuaranteeBreach : FactStatus
  counterpartyGoodFaith : FactStatus

/-- 第 58 条第 2 款字面适用：即使相对人善意，违反第 35 条第 2 款第 3 项以集体财产提供的担保仍然无效。 -/
@[legal_model] def guaranteeEffectiveUnderArt58p2 :
    LegalModel (GuaranteeCounterpartyCase → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 58 "2"
       "前款规定的人员违反本法规定，以集体财产为本人或者他人债务提供担保的，该担保无效。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 57 "1"
          "农村集体经济组织成员大会、成员代表大会、理事会或者农村集体经济组织负责人作出的决定侵害农村集体经济组织成员合法权益的，受侵害的农村集体经济组织成员可以请求人民法院予以撤销。但是，农村集体经济组织按照该决定与善意相对人形成的民事法律关系不受影响。",
        .relatedProvision, "第57条第1款但书保护按照被撤销决定与善意相对人形成的民事法律关系。"⟩]
     conclusion := "第58条第2款以强行法直接否定集体财产担保的效力，不因相对人善意而使担保合同有效。"
     scopeNote := "仅判定担保合同本身是否有效；善意相对人能否依《民法典》担保制度司法解释请求缔约过失赔偿另属外部规则。"
     externalFacts := ["人员是否违规以集体财产提供担保、相对人是否善意。"] },
   fun c => c.officerGuaranteeBreach.not⟩

/-- 候选对照读法（按第 57 条第 1 款但书善意保护路径）：若仅援引第 57 条第 1 款但书，善意相对人关系不受决定撤销影响。 -/
@[legal_auxiliary "第57条第1款但书善意相对人保护路径对照函数，用于证出与第58条第2款的跨条文张力"]
def relationUnaffectedUnderArt57p1Proviso (c : GuaranteeCounterpartyCase) : FactStatus :=
  c.counterpartyGoodFaith

/-- 跨条文张力证明：当集体经济组织负责人违规以集体财产为他人提供担保且相对人为善意相对人时，
第 58 条第 2 款直接导出担保无效（`.negated`），而第 57 条第 1 款但书字面保护善意相对人的民事法律关系（`.established`），
二者在同一事实上得出相反结论（`Interpretation.DisagreeOn`，构成待法学复核的特别法优先/善意边界分歧）。 -/
theorem art58p2_vs_art57p1_bonaFide_divergence :
    Interpretation.DisagreeOn
      (fun c : GuaranteeCounterpartyCase =>
        c.officerGuaranteeBreach = .established ∧ c.counterpartyGoodFaith = .established)
      (fun c => guaranteeEffectiveUnderArt58p2.expected c = .established)
      (fun c => relationUnaffectedUnderArt57p1Proviso c = .established) := by
  refine ⟨⟨.established, .established⟩, ⟨rfl, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
  decide

/-! ### 匿名纯内核回归例 -/

example :
    meetingMinutesCompliant.expected .council .established .established .established = .established ∧
    meetingMinutesCompliant.expected .supervisoryBody .established .established .undetermined = .undetermined ∧
    (officerViolationConsequence.expected
      ⟨.established, .established, .guaranteeWithCollectiveProperty,
       .negated, .established, .negated⟩).guaranteeInvalid = .established ∧
    (officerViolationConsequence.expected
      ⟨.established, .established, .borrowFromOrg,
       .established, .established, .negated⟩).disciplineOrAdminPenaltyTriggered = .established := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art33_minutes_tristate_iff (o : RecordedOrgan) (held c p : FactStatus) :
    (meetingMinutesCompliant.expected o held c p = .established ↔
      held = .negated ∨ (held = .established ∧ c = .established ∧ p = .established)) ∧
    (meetingMinutesCompliant.expected o held c p = .negated ↔
      held = .established ∧ (c = .negated ∨ p = .negated)) := by
  cases held <;>
    simp [meetingMinutesCompliant, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art34_crossAppointment_tristate_iff (v b : FactStatus) :
    (crossAppointmentPermitted.expected v b = .established ↔
      v = .established ∧ b = .negated) ∧
    (crossAppointmentPermitted.expected v b = .negated ↔
      v = .negated ∨ b = .established) := by
  simp [crossAppointmentPermitted, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art34_barred_negated_iff (f : SupervisorCandidateFacts) :
    barredFromSupervisorLiteral.expected f = .negated ↔
      f.isCouncilMemberOrRelative = .negated ∧
      f.isFinanceStaffOrRelative = .negated ∧
      f.isAccountingStaffOrRelative = .negated := by
  simp [barredFromSupervisorLiteral, FactStatus.or_eq_negated_iff, and_assoc]

theorem art35_fiduciary_negated_iff (a b c : FactStatus) :
    officerFiduciaryDutyMet.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [officerFiduciaryDutyMet, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art58_officerViolationConsequence_tristate_iff (f : OfficerViolationFacts) :
    ((officerViolationConsequence.expected f).rectificationOrderTriggered = .negated ↔
      f.isCoveredOfficer = .negated ∨ f.committedArt35p2Act = .negated) ∧
    ((officerViolationConsequence.expected f).disciplineOrAdminPenaltyTriggered = .established ↔
      f.isCoveredOfficer = .established ∧ f.committedArt35p2Act = .established ∧
      f.seriousCircumstance = .established) ∧
    ((officerViolationConsequence.expected f).disciplineOrAdminPenaltyTriggered = .negated ↔
      f.isCoveredOfficer = .negated ∨ f.committedArt35p2Act = .negated ∨
      f.seriousCircumstance = .negated) ∧
    ((officerViolationConsequence.expected f).civilCompensationTriggered = .established ↔
      f.isCoveredOfficer = .established ∧ f.committedArt35p2Act = .established ∧
      f.causedCollectiveLoss = .established) ∧
    ((officerViolationConsequence.expected f).civilCompensationTriggered = .negated ↔
      f.isCoveredOfficer = .negated ∨ f.committedArt35p2Act = .negated ∨
      f.causedCollectiveLoss = .negated) ∧
    ((officerViolationConsequence.expected f).criminalLiabilityTriggered = .established ↔
      f.isCoveredOfficer = .established ∧ f.committedArt35p2Act = .established ∧
      f.constitutesCrime = .established) ∧
    ((officerViolationConsequence.expected f).criminalLiabilityTriggered = .negated ↔
      f.isCoveredOfficer = .negated ∨ f.committedArt35p2Act = .negated ∨
      f.constitutesCrime = .negated) ∧
    ((officerViolationConsequence.expected f).guaranteeInvalid = .established ↔
      f.isCoveredOfficer = .established ∧ f.committedArt35p2Act = .established ∧
      f.actKind = .guaranteeWithCollectiveProperty) ∧
    ((officerViolationConsequence.expected f).guaranteeInvalid = .negated ↔
      f.isCoveredOfficer = .negated ∨ f.committedArt35p2Act = .negated ∨
      f.actKind ≠ .guaranteeWithCollectiveProperty) := by
  simp [officerViolationConsequence, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, and_assoc, or_assoc]

theorem art58p2_guaranteeEffective_tristate_iff (c : GuaranteeCounterpartyCase) :
    (guaranteeEffectiveUnderArt58p2.expected c = .established ↔
      c.officerGuaranteeBreach = .negated) ∧
    (guaranteeEffectiveUnderArt58p2.expected c = .negated ↔
      c.officerGuaranteeBreach = .established) := by
  simp [guaranteeEffectiveUnderArt58p2, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectiveGovernanceIntegrity
