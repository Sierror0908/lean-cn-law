import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Economic.AgriculturalMechanization.GeneralAndResearch

/-!
# 《中华人民共和国农业机械化促进法》法律责任与附则施行边界（第30、31、33、35条）

- **正式法名与标识**：《中华人民共和国农业机械化促进法》（`cn_05_036`）
- **文本版别**：2004-11-01 起施行，依据 2018-10-26 修正并施行文本（核对镜像 `lexifina/china-law@8cfb75cfc5/法律/农业机械化促进法`）
- **本模块覆盖条款**：第30条、第31条、第33条、第35条（第32条鉴定致损已见 `QualityAndUse`；第34条补贴截留挪用已见 `Subsidies`）
- **核心边界与对照**：
  1. **第30条联动第15条全部三款**：涵盖强制认证出厂/销售/进口违规（第15条第1款）、不符合国家技术规范强制性要求（第15条第2款）以及利用残次零配件和报废机具部件拼装农机（第15条第3款），统一转致产品质量法处罚并分层判断刑事追责；
  2. **第31条驾驶/操作人员违章作业责任**：须同时具备农机驾驶或操作人员身份、违反国家安全操作规程且实际违章作业；
  3. **第33条行政强制/变相强制鉴定责任**：处罚实施机关限定为“上级主管机关或者监察机关”（不含第34条的“所在单位”），且本条未设刑事责任转致句；
  4. **第35条施行日期精确日历边界**：使用 `CnLaw.TimePeriod.Ymd` 精确区分原法施行日 `2004-11-01`（附则原文留存）与 2018 年修正生效日 `2018-10-26`，对无效公历日期实行失败关闭（返回 `.undetermined`）。
-/

namespace CnLaw.Semantics.Economic.AgriculturalMechanization.LiabilityAndCommencement

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.Economic.AgriculturalMechanization.GeneralAndResearch

/-! ## 第三十条：违反第十五条规定的行政处罚与刑事责任转致 -/

/-- 第十五条第一至三款所列三类禁止行为事由（构成第三十条“违反本法第十五条规定”的完整入口）。 -/
@[legal_model, legal_non_action] inductive Art15ViolationGround where
  | uncertifiedOrUnmarked
  | nonCompliantMandatorySpec
  | assembledFromDefectiveOrScrapped
  deriving DecidableEq, Repr

@[legal_model] def art30ViolationGrounds : LegalModel (List Art15ViolationGround) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 30, "1"⟩, "违反本法第十五条规定的，依照产品质量法的有关规定予以处罚；构成犯罪的，依法追究刑事责任。"⟩ : SourceText).literalModel
    "第三十条所称“违反本法第十五条规定”完整涵盖第十五条第一款（强制认证及标志）、第二款（国家技术规范强制性要求）与第三款（残次零配件及报废机具部件拼装）。"
    "强制认证目录及具体罚则与产品质量法、认证认可条例的跨法竞合关系由实务与法学复核界定，本模型仅表达本法转致触发条件。"
    [.uncertifiedOrUnmarked, .nonCompliantMandatorySpec, .assembledFromDefectiveOrScrapped]
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 15, "1"⟩, "列入依法必须经过认证的产品目录的农业机械产品，未经认证并标注认证标志，禁止出厂、销售和进口。"⟩ : SourceText)
         "第十五条第一款强制认证与标志禁止规定。",
       .related (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 15, "2"⟩, "禁止生产、销售不符合国家技术规范强制性要求的农业机械产品。"⟩ : SourceText)
         "第十五条第二款强制性技术规范禁止规定。",
       .related (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 15, "3"⟩, "禁止利用残次零配件和报废机具的部件拼装农业机械产品。"⟩ : SourceText)
         "第十五条第三款残次及报废部件拼装禁止规定。"])

@[legal_model] def art30ViolationGroundsMapping : EnumerationMapping art30ViolationGrounds :=
  art30ViolationGrounds.mapAtoms
    [("未经认证并标注认证标志", .uncertifiedOrUnmarked),
     ("不符合国家技术规范强制性要求", .nonCompliantMandatorySpec),
     ("利用残次零配件和报废机具的部件拼装农业机械产品", .assembledFromDefectiveOrScrapped)]

/-- 第三十条：核验违反第十五条任一款后触发产品质量法行政处罚转致及刑事责任转致。
返回二元组 `(productQualityLawPenalty, criminalLiabilityReferral)`。 -/
@[legal_model] def art30Art15Liability :
    LegalModel ((Art15ViolationGround → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  art30ViolationGrounds.withExpected
    (fun ground constitutesCrime =>
      let violated := anyFact (art30ViolationGrounds.expected.map ground)
      (violated, violated.and constitutesCrime))
    "触犯第十五条三款禁止事由中任一项即触发依照产品质量法处罚转致；同时构成犯罪的，另触发依法追究刑事责任。"
    "未违反第十五条时不能经本条转致产品质量法处罚或刑事责任；具体罚款倍数与刑法罪名依转致法律另核。"

theorem art30_liability_iff (g : Art15ViolationGround → FactStatus) (crime : FactStatus) :
    ((art30Art15Liability.expected g crime).1 = .established ↔
      g .uncertifiedOrUnmarked = .established ∨
      g .nonCompliantMandatorySpec = .established ∨
      g .assembledFromDefectiveOrScrapped = .established) ∧
    ((art30Art15Liability.expected g crime).1 = .negated ↔
      g .uncertifiedOrUnmarked = .negated ∧
      g .nonCompliantMandatorySpec = .negated ∧
      g .assembledFromDefectiveOrScrapped = .negated) ∧
    ((art30Art15Liability.expected g crime).2 = .established ↔
      (g .uncertifiedOrUnmarked = .established ∨
        g .nonCompliantMandatorySpec = .established ∨
        g .assembledFromDefectiveOrScrapped = .established) ∧ crime = .established) ∧
    ((art30Art15Liability.expected g crime).2 = .negated ↔
      (g .uncertifiedOrUnmarked = .negated ∧
        g .nonCompliantMandatorySpec = .negated ∧
        g .assembledFromDefectiveOrScrapped = .negated) ∨ crime = .negated) := by
  simp [art30Art15Liability, art30ViolationGrounds,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第30条边界：仅触发第15条第3款报废件拼装禁令（前两款均否定）即可触发产品质量法处罚转致，而刑事责任仍随犯罪事实独立判定。 -/
theorem art30_scrapped_assembly_alone_triggers (c : FactStatus) :
    art30Art15Liability.expected
      (fun k => if k = .assembledFromDefectiveOrScrapped then .established else .negated)
      c = (.established, c) := by
  cases c <;> decide

/-- 第30条三值保真：仅一项第15条事由未定且其余否定时，行政处罚转致保持未定；犯罪未定时两项均保持未定。 -/
theorem art30_undetermined_preserved (c : FactStatus) :
    art30Art15Liability.expected
      (fun k => if k = .uncertifiedOrUnmarked then .undetermined else .negated) c =
      (.undetermined, if c = .negated then .negated else .undetermined) := by
  cases c <;> decide

/-! ## 第三十一条：农机驾驶、操作人员违章作业法律责任 -/

/-- 第三十一条明列的违章作业责任主体身份（驾驶人员、操作人员）。 -/
@[legal_model, legal_non_action] inductive Art31OperatorRole where
  | driver
  | operator
  deriving DecidableEq, Repr

@[legal_model] def art31OperatorRoles : LegalModel (List Art31OperatorRole) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 31, "1"⟩, "农业机械驾驶、操作人员违反国家规定的安全操作规程，违章作业的，责令改正，依照有关法律、行政法规的规定予以处罚；构成犯罪的，依法追究刑事责任。"⟩ : SourceText).literalModel
    "第三十一条责任主体限定为农业机械驾驶人员与操作人员。"
    "非驾驶、操作人员（例如纯旁观第三人）不属本条处罚主体。"
    [.driver, .operator]

@[legal_model] def art31OperatorRolesMapping : EnumerationMapping art31OperatorRoles :=
  art31OperatorRoles.mapAtoms [("驾驶", .driver), ("操作人员", .operator)]

/-- 第三十一条三项分层法律后果（责令改正、行政处罚转致、刑事责任转致）。 -/
@[legal_model] structure Art31Consequence where
  orderRectification : FactStatus
  adminPenaltyReferral : FactStatus
  criminalLiabilityReferral : FactStatus
  deriving DecidableEq, Repr

/-- 第三十一条：核验农机驾驶或操作人员违反国家安全操作规程并违章作业时的三层法律后果。 -/
@[legal_model] def art31ViolationLiability :
    LegalModel ((Art31OperatorRole → FactStatus) → FactStatus → FactStatus → FactStatus → Art31Consequence) :=
  art31OperatorRoles.withExpected
    (fun role violatesNationalRules improperOperation constitutesCrime =>
      let trigger := FactStatus.all
        [anyFact (art31OperatorRoles.expected.map role), violatesNationalRules, improperOperation]
      ⟨trigger, trigger, trigger.and constitutesCrime⟩)
    "农机驾驶或操作人员违反国家规定的安全操作规程且实际违章作业的，触发责令改正与依法行政处罚转致；构成犯罪的，并触发刑事追责。"
    "仅有一般违规意图而无违章作业事实，或主体非驾驶/操作人员时，不触发本条后果；具体处罚依据转致农业机械安全监督管理条例等行政法规。"

theorem art31_liability_iff (r : Art31OperatorRole → FactStatus) (vn io cr : FactStatus) :
    let res := art31ViolationLiability.expected r vn io cr
    (res.orderRectification = .established ↔
      (r .driver = .established ∨ r .operator = .established) ∧
      vn = .established ∧ io = .established) ∧
    (res.orderRectification = .negated ↔
      (r .driver = .negated ∧ r .operator = .negated) ∨
      vn = .negated ∨ io = .negated) ∧
    (res.adminPenaltyReferral = res.orderRectification) ∧
    (res.criminalLiabilityReferral = .established ↔
      (r .driver = .established ∨ r .operator = .established) ∧
      vn = .established ∧ io = .established ∧ cr = .established) ∧
    (res.criminalLiabilityReferral = .negated ↔
      ((r .driver = .negated ∧ r .operator = .negated) ∨
        vn = .negated ∨ io = .negated) ∨ cr = .negated) := by
  simp [art31ViolationLiability, art31OperatorRoles,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff, and_assoc]

theorem art31_non_operator_and_undetermined_crime :
    art31ViolationLiability.expected (fun _ => .negated) .established .established .established =
      ⟨.negated, .negated, .negated⟩ ∧
    art31ViolationLiability.expected
      (fun k => if k = .driver then .established else .negated)
      .established .established .undetermined =
      ⟨.established, .established, .undetermined⟩ := by
  decide

/-- 第31条三值保真：驾驶/操作人员违反规程但违章作业事实未定时，改正与处罚均保持未定而不折叠为否定。 -/
theorem art31_undetermined_operation_preserved (cr : FactStatus) :
    art31ViolationLiability.expected
      (fun k => if k = .operator then .established else .negated)
      .established .undetermined cr =
      ⟨.undetermined, .undetermined, if cr = .negated then .negated else .undetermined⟩ := by
  cases cr <;> decide

/-! ## 第三十三条：行政机关强制或变相强制农机产品鉴定的法律责任 -/

/-- 第三十三条明列可能实施违法强制鉴定的两类行政机关主体。 -/
@[legal_model, legal_non_action] inductive CoercingAuthority where
  | stateCouncilAgriDept
  | countyAboveLocalAgriMechDept
  deriving DecidableEq, Repr

/-- 第三十三条明列的两种违法强制方式（强制、变相强制）。 -/
@[legal_model, legal_non_action] inductive CoercionMode where
  | directCoercion
  | disguisedCoercion
  deriving DecidableEq, Repr

/-- 第三十三条明列受强制鉴定的相对人类别（农业机械生产者、销售者）。 -/
@[legal_model, legal_non_action] inductive AppraisalTarget where
  | producer
  | seller
  deriving DecidableEq, Repr

/-- 第三十三条明列有权责令限期改正并给予行政处分的两类处理机关（不含第34条之“所在单位”）。 -/
@[legal_model, legal_non_action] inductive SanctioningOrgan where
  | superiorCompetentOrgan
  | supervisoryOrgan
  deriving DecidableEq, Repr

/-- 第三十三条明列应受行政处分的两类直接责任人员。 -/
@[legal_model, legal_non_action] inductive ResponsiblePersonRole where
  | responsibleHead
  | otherDirectResponsible
  deriving DecidableEq, Repr

@[legal_model] def art33CoercingAuthorities : LegalModel (List CoercingAuthority) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 33, "1"⟩, "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门违反本法规定，强制或者变相强制农业机械生产者、销售者对其生产、销售的农业机械产品进行鉴定的，由上级主管机关或者监察机关责令限期改正，并对直接负责的主管人员和其他直接责任人员给予行政处分。"⟩ : SourceText).literalModel
    "第三十三条违法主体涵盖国务院农业行政主管部门与县级以上地方人民政府主管农业机械化工作的部门。"
    "与第十六条第二款、第十八条第二款自愿鉴定原则相衔接。"
    [.stateCouncilAgriDept, .countyAboveLocalAgriMechDept]

@[legal_model] def art33CoercingAuthoritiesMapping : EnumerationMapping art33CoercingAuthorities :=
  art33CoercingAuthorities.mapAtoms
    [("国务院农业行政主管部门", .stateCouncilAgriDept),
     ("县级以上地方人民政府主管农业机械化工作的部门", .countyAboveLocalAgriMechDept)]

@[legal_model] def art33CoercionModes : LegalModel (List CoercionMode) :=
  art33CoercingAuthorities.withExpected
    [.directCoercion, .disguisedCoercion]
    "第三十三条将直接强制与变相强制同等纳入违法事由。"
    "变相强制（如将非强制鉴定违法捆绑为市场准入前置）的事实认定由外部提供。"

@[legal_model] def art33CoercionModesMapping : EnumerationMapping art33CoercionModes :=
  art33CoercionModes.mapAtoms [("强制", .directCoercion), ("变相强制", .disguisedCoercion)]

@[legal_model] def art33AppraisalTargets : LegalModel (List AppraisalTarget) :=
  art33CoercingAuthorities.withExpected
    [.producer, .seller]
    "第三十三条保护农业机械生产者与销售者免受违法强制鉴定。"
    "对应第十六条第二款生产者或销售者自愿委托检测及第十八条第二款生产者自愿申请鉴定。"

@[legal_model] def art33AppraisalTargetsMapping : EnumerationMapping art33AppraisalTargets :=
  art33AppraisalTargets.mapAtoms [("农业机械生产者", .producer), ("销售者", .seller)]

@[legal_model] def art33SanctioningOrgans : LegalModel (List SanctioningOrgan) :=
  art33CoercingAuthorities.withExpected
    [.superiorCompetentOrgan, .supervisoryOrgan]
    "第三十三条将责令限期改正与给予行政处分的实施机关限定为上级主管机关或者监察机关。"
    "与第三十四条不同，本条未将“所在单位”列为行政处分实施主体；且本条未规定刑事责任转致句。"

@[legal_model] def art33SanctioningOrgansMapping : EnumerationMapping art33SanctioningOrgans :=
  art33SanctioningOrgans.mapAtoms
    [("上级主管机关", .superiorCompetentOrgan), ("监察机关", .supervisoryOrgan)]

@[legal_model, legal_organization_use] def art33SanctioningOrgansRefs :
    OrganizationReferences art33SanctioningOrgansMapping :=
  art33SanctioningOrgansMapping.orgRefs fun
    | .superiorCompetentOrgan => none
    | .supervisoryOrgan => some (.organizationType CnLaw.Semantics.OrganizationAuthority.supervisionType)

@[legal_model] def art33ResponsibleRoles : LegalModel (List ResponsiblePersonRole) :=
  art33CoercingAuthorities.withExpected
    [.responsibleHead, .otherDirectResponsible]
    "第三十三条行政处分对象涵盖直接负责的主管人员与其他直接责任人员。"
    "非直接责任人员不因本条受处分。"

@[legal_model] def art33ResponsibleRolesMapping : EnumerationMapping art33ResponsibleRoles :=
  art33ResponsibleRoles.mapAtoms
    [("直接负责的主管人员", .responsibleHead), ("其他直接责任人员", .otherDirectResponsible)]

/-- 第三十三条三项分层输出：违法触发、有权机关责令限期改正、对特定直接责任人员行政处分。 -/
@[legal_model] structure Art33Consequence where
  violationTriggered : FactStatus
  orderRectificationWithinDeadline : FactStatus
  personalAdminSanction : FactStatus
  deriving DecidableEq, Repr

/-- 第三十三条：核验行政机关违法强制或变相强制农机产品鉴定的责任触发、有权处理机关与人员行政处分。 -/
@[legal_model] def art33CoercedAppraisalLiability :
    LegalModel ((CoercingAuthority → FactStatus) → FactStatus →
      (CoercionMode → FactStatus) → (AppraisalTarget → FactStatus) → FactStatus →
      (SanctioningOrgan → FactStatus) → (ResponsiblePersonRole → FactStatus) → Art33Consequence) :=
  art33CoercingAuthorities.withExpected
    (fun authority violatesLaw mode target forcesAppraisal organ personRole =>
      let trigger := FactStatus.all
        [anyFact (art33CoercingAuthorities.expected.map authority),
         violatesLaw,
         anyFact (art33CoercionModes.expected.map mode),
         anyFact (art33AppraisalTargets.expected.map target),
         forcesAppraisal]
      let organOk := anyFact (art33SanctioningOrgans.expected.map organ)
      let roleOk := anyFact (art33ResponsibleRoles.expected.map personRole)
      ⟨trigger, trigger.and organOk, (trigger.and organOk).and roleOk⟩)
    "国务院农业行政主管部门或县级以上地方农机主管部门违法强制或变相强制生产者、销售者进行产品鉴定的，触发违法责任；由上级主管机关或监察机关责令限期改正，并对直接负责的主管人员和其他直接责任人员给予行政处分。"
    "未规定责令改正的具体期限天数，亦不涵盖依法必须经过认证的第十五条第一款强制认证情形（须核对“违反本法规定”要件）。"

theorem art33_liability_iff (auth : CoercingAuthority → FactStatus) (vl fa : FactStatus)
    (mode : CoercionMode → FactStatus) (tgt : AppraisalTarget → FactStatus)
    (org : SanctioningOrgan → FactStatus) (pr : ResponsiblePersonRole → FactStatus) :
    let res := art33CoercedAppraisalLiability.expected auth vl mode tgt fa org pr
    (res.violationTriggered = .established ↔
      (auth .stateCouncilAgriDept = .established ∨ auth .countyAboveLocalAgriMechDept = .established) ∧
      vl = .established ∧
      (mode .directCoercion = .established ∨ mode .disguisedCoercion = .established) ∧
      (tgt .producer = .established ∨ tgt .seller = .established) ∧
      fa = .established) ∧
    (res.violationTriggered = .negated ↔
      (auth .stateCouncilAgriDept = .negated ∧ auth .countyAboveLocalAgriMechDept = .negated) ∨
      vl = .negated ∨
      (mode .directCoercion = .negated ∧ mode .disguisedCoercion = .negated) ∨
      (tgt .producer = .negated ∧ tgt .seller = .negated) ∨
      fa = .negated) ∧
    (res.orderRectificationWithinDeadline = .established ↔
      res.violationTriggered = .established ∧
      (org .superiorCompetentOrgan = .established ∨ org .supervisoryOrgan = .established)) ∧
    (res.orderRectificationWithinDeadline = .negated ↔
      res.violationTriggered = .negated ∨
      (org .superiorCompetentOrgan = .negated ∧ org .supervisoryOrgan = .negated)) ∧
    (res.personalAdminSanction = .established ↔
      res.orderRectificationWithinDeadline = .established ∧
      (pr .responsibleHead = .established ∨ pr .otherDirectResponsible = .established)) ∧
    (res.personalAdminSanction = .negated ↔
      res.orderRectificationWithinDeadline = .negated ∨
      (pr .responsibleHead = .negated ∧ pr .otherDirectResponsible = .negated)) := by
  simp [art33CoercedAppraisalLiability, art33CoercingAuthorities, art33CoercionModes,
    art33AppraisalTargets, art33SanctioningOrgans, art33ResponsibleRoles,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第33条边界：变相强制同样触发责任；但非上级主管机关亦非监察机关（如仅由所在单位自行处分）时，不满足本条法定处理机关要件。 -/
theorem art33_disguised_coercion_and_organ_boundary :
    let auth : CoercingAuthority → FactStatus :=
      fun a => if a = .countyAboveLocalAgriMechDept then .established else .negated
    let mode : CoercionMode → FactStatus :=
      fun m => if m = .disguisedCoercion then .established else .negated
    let tgt : AppraisalTarget → FactStatus :=
      fun t => if t = .seller then .established else .negated
    let pr : ResponsiblePersonRole → FactStatus :=
      fun p => if p = .otherDirectResponsible then .established else .negated
    art33CoercedAppraisalLiability.expected auth .established mode tgt .established
      (fun _ => .negated) pr = ⟨.established, .negated, .negated⟩ ∧
    art33CoercedAppraisalLiability.expected auth .established mode tgt .established
      (fun o => if o = .supervisoryOrgan then .established else .negated) pr =
      ⟨.established, .established, .established⟩ := by
  decide

/-- 第33条三值保真：行政机关违法强制鉴定中违法性事实未定时，三项输出均保持 `.undetermined`（其余确立）。 -/
theorem art33_undetermined_illegality_preserved :
    let auth : CoercingAuthority → FactStatus :=
      fun a => if a = .stateCouncilAgriDept then .established else .negated
    let mode : CoercionMode → FactStatus :=
      fun m => if m = .directCoercion then .established else .negated
    let tgt : AppraisalTarget → FactStatus :=
      fun t => if t = .producer then .established else .negated
    let org : SanctioningOrgan → FactStatus :=
      fun o => if o = .superiorCompetentOrgan then .established else .negated
    let pr : ResponsiblePersonRole → FactStatus :=
      fun p => if p = .responsibleHead then .established else .negated
    art33CoercedAppraisalLiability.expected auth .undetermined mode tgt .established org pr =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by
  decide

/-! ## 第三十五条：施行日期与 2018 修正文本时间适用边界 -/

/-- 第三十五条施行日期与 2018 年修正版生效日期的双时间锚点。 -/
@[legal_model] structure Art35DateAnchors where
  originalCommencement : Ymd
  amendment2018 : Ymd
  deriving DecidableEq, Repr

/-- 第三十五条：原文载明本法初始施行日期（2004-11-01），并列记录 2018 年修正版生效日期（2018-10-26）。 -/
@[legal_model] def art35DateAnchors : LegalModel Art35DateAnchors :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 35, "1"⟩, "本法自2004年11月1日起施行。"⟩ : SourceText).literalModel
    "第三十五条明文规定本法自2004年11月1日起施行；2018年10月26日修正版本保留该原施行日文字（历史留存现象），同时其修正内容（如第十二条第一款市场监督管理部门名称调整）自2018年10月26日起施行。"
    "并列记录初始施行日与2018修正生效日，个案溯及力与跨修正期过渡适用依立法法及相关决定另行核定。"
    ⟨⟨2004, 11, 1⟩, ⟨2018, 10, 26⟩⟩
    (methods := [.literal, .historical])

/-- 第三十五条：按公历日期 `Ymd` 精确核验（1）是否已达2004-11-01本法初始施行日；（2）是否已达2018-10-26修正文本生效日。
对非法公历日期（如 `2004-11-31`）实行失败关闭，两项均返回 `.undetermined`。 -/
@[legal_model] def art35TemporalApplicability : LegalModel (Ymd → FactStatus × FactStatus) :=
  art35DateAnchors.withExpected
    (fun queryDate =>
      if !queryDate.valid then (.undetermined, .undetermined)
      else
        (FactStatus.ofBool (art35DateAnchors.expected.originalCommencement.le queryDate),
         FactStatus.ofBool (art35DateAnchors.expected.amendment2018.le queryDate)))
    "合法公历日期落于2004-11-01及之后确立本法已施行；落于2018-10-26及之后确立2018修正版已生效；非法日历日期返回未定。"
    "仅核验公历日期门槛，不替代对已废止旧条文或跨修正期过渡案件的具体溯及力判断。"

/-- 第35条公历日界精确核验（含施行前一日、施行当日、2018修正前一日、修正当日及非法日期失败关闭）。 -/
theorem art35_commencement_and_amendment_boundaries :
    art35TemporalApplicability.expected ⟨2004, 10, 31⟩ = (.negated, .negated) ∧
    art35TemporalApplicability.expected ⟨2004, 11, 1⟩ = (.established, .negated) ∧
    art35TemporalApplicability.expected ⟨2018, 10, 25⟩ = (.established, .negated) ∧
    art35TemporalApplicability.expected ⟨2018, 10, 26⟩ = (.established, .established) ∧
    art35TemporalApplicability.expected ⟨2004, 11, 31⟩ = (.undetermined, .undetermined) := by
  decide

/-- 全称公历适用刻画：任意合法公历日期均精确按 `2004-11-01` 与 `2018-10-26` 双门槛输出，
达到2018修正版生效日必已达到2004初始施行日，非法公历日期恒失败关闭为 `.undetermined`。 -/
theorem art35_amendment_implies_original_and_invalid_fails_closed (d : Ymd) :
    (d.valid = true →
      art35TemporalApplicability.expected d =
        (FactStatus.ofBool (art35DateAnchors.expected.originalCommencement.le d),
         FactStatus.ofBool (art35DateAnchors.expected.amendment2018.le d))) ∧
    ((!d.valid) → art35TemporalApplicability.expected d = (.undetermined, .undetermined)) ∧
    ((art35TemporalApplicability.expected d).2 = .established →
      (art35TemporalApplicability.expected d).1 = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    simp [art35TemporalApplicability, LegalModel.withExpected, hv]
  · intro hinv
    have hfalse : d.valid = false := by cases h : d.valid <;> simp [h] at hinv ⊢
    simp [art35TemporalApplicability, LegalModel.withExpected, hfalse]
  · intro h2018
    by_cases hv : d.valid
    · simp only [art35TemporalApplicability, LegalModel.withExpected, hv,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2018 ⊢
      have hle2018 : art35DateAnchors.expected.amendment2018.le d = true := by
        cases hcmp : art35DateAnchors.expected.amendment2018.le d <;> simp [hcmp, FactStatus.ofBool] at h2018 ⊢
      have hv2004 : art35DateAnchors.expected.originalCommencement.valid = true := by decide
      have hv2018 : art35DateAnchors.expected.amendment2018.valid = true := by decide
      have hlt2004_2018 :
          art35DateAnchors.expected.originalCommencement.toDay <
            art35DateAnchors.expected.amendment2018.toDay := by decide
      have hle2004 : art35DateAnchors.expected.originalCommencement.le d = true := by
        simp only [Ymd.le, Bool.or_eq_true, beq_iff_eq] at hle2018 ⊢
        rcases hle2018 with heq | hlt
        · subst heq; decide
        · right
          have h2018lt : art35DateAnchors.expected.amendment2018.toDay < d.toDay :=
            (toDay_lt_iff hv2018 hv).2 hlt
          exact (toDay_lt_iff hv2004 hv).1 (Nat.lt_trans hlt2004_2018 h2018lt)
      simp [hle2004, FactStatus.ofBool]
    · simp [art35TemporalApplicability, LegalModel.withExpected, hv] at h2018

/-! ## 逐条原文—规则机器核验（NormVerify）完整原文映射 -/

/-- 第 30 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt30P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt30P1Scope : LegalModel (List NVArt30P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 30) "1" "违反本法第十五条规定的，依照产品质量法的有关规定予以处罚；构成犯罪的，依法追究刑事责任。")
    "第 30 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 30 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt30P1Mapping : LegalModel.EnumerationMapping nvArt30P1Scope :=
  nvArt30P1Scope.mapSingle "违反本法第十五条规定的，依照产品质量法的有关规定予以处罚；构成犯罪的，依法追究刑事责任。"

/-- 第 31 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt31P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt31P1Scope : LegalModel (List NVArt31P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 31) "1" "农业机械驾驶、操作人员违反国家规定的安全操作规程，违章作业的，责令改正，依照有关法律、行政法规的规定予以处罚；构成犯罪的，依法追究刑事责任。")
    "第 31 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 31 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt31P1Mapping : LegalModel.EnumerationMapping nvArt31P1Scope :=
  nvArt31P1Scope.mapSingle "农业机械驾驶、操作人员违反国家规定的安全操作规程，违章作业的，责令改正，依照有关法律、行政法规的规定予以处罚；构成犯罪的，依法追究刑事责任。"

/-- 第 33 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt33P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt33P1Scope : LegalModel (List NVArt33P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 33) "1" "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门违反本法规定，强制或者变相强制农业机械生产者、销售者对其生产、销售的农业机械产品进行鉴定的，由上级主管机关或者监察机关责令限期改正，并对直接负责的主管人员和其他直接责任人员给予行政处分。")
    "第 33 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 33 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt33P1Mapping : LegalModel.EnumerationMapping nvArt33P1Scope :=
  nvArt33P1Scope.mapSingle "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门违反本法规定，强制或者变相强制农业机械生产者、销售者对其生产、销售的农业机械产品进行鉴定的，由上级主管机关或者监察机关责令限期改正，并对直接负责的主管人员和其他直接责任人员给予行政处分。"

/-- 第 35 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt35P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt35P1Scope : LegalModel (List NVArt35P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 35) "1" "本法自2004年11月1日起施行。")
    "第 35 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 35 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt35P1Mapping : LegalModel.EnumerationMapping nvArt35P1Scope :=
  nvArt35P1Scope.mapSingle "本法自2004年11月1日起施行。"

/-! ## 责任条款的主体、触发事由与后果，以及附则日期

第30、31条将“构成犯罪的”保留在刑事追责分句中。第31、33条另用责任模型实际枚举的
人员、机关解码主体，分别检查少列一类主体和混淆处理机关的情形。 -/

@[norm_projection] def art30PenaltyProjection : EnumerationProjection nvArt30P1Scope :=
  nvArt30P1Mapping.statement .penalty "违反本法第十五条规定的行为人"
    (decode := nvArt30P1Mapping.decodeWrapped "违反本法第十五条规定的，" "。")
    (prerequisites := ["违反本法第十五条规定"])
    (variants := [(fun s => s.replace "构成犯罪的，" "", none)])
    (wrongActors := ["农业机械驾驶、操作人员"])

@[norm_projection] def art31PenaltyProjection : EnumerationProjection nvArt31P1Scope :=
  nvArt31P1Mapping.statement .penalty "农业机械驾驶、操作人员"
    (decode := nvArt31P1Mapping.decodeWrapped "农业机械驾驶、操作人员违反国家规定的安全操作规程，违章作业的，" "。")
    (prerequisites := ["违反国家规定的安全操作规程，违章作业"])
    (variants := [(fun s => s.replace "责令改正，" "", none),
                  (fun s => s.replace "构成犯罪的，" "", none)])
    (wrongActors := ["农业机械生产者、销售者"])

@[norm_projection] def art31OperatorProjection : EnumerationProjection art31OperatorRoles :=
  art31OperatorRolesMapping.subject .penalty
    "责令改正，依照有关法律、行政法规的规定予以处罚；构成犯罪的，依法追究刑事责任"
    (decode := art31OperatorRolesMapping.decodeStrippedSplit "、" "农业机械")
    (prerequisites := ["违反国家规定的安全操作规程，违章作业"])
    (variants := [(fun _ => "农业机械操作人员", some false),
                  (fun _ => "农业机械使用者", none)])

@[norm_projection] def art33PenaltyProjection : EnumerationProjection nvArt33P1Scope :=
  nvArt33P1Mapping.statement .penalty "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门"
    (decode := nvArt33P1Mapping.decodeWrapped
      "国务院农业行政主管部门和县级以上地方人民政府主管农业机械化工作的部门违反本法规定，强制或者变相强制农业机械生产者、销售者对其生产、销售的农业机械产品进行鉴定的，" "。")
    (prerequisites := ["违反本法规定，强制或者变相强制农业机械生产者、销售者对其生产、销售的农业机械产品进行鉴定"])
    (variants := [(fun s => s.replace "监察机关" "所在单位", none),
                  (fun s => s.replace "和其他直接责任人员" "", none)])
    (wrongActors := ["上级主管机关或者监察机关"])

@[norm_projection] def art33AuthorityProjection : EnumerationProjection art33CoercingAuthorities :=
  art33CoercingAuthoritiesMapping.subject .penalty
    "由上级主管机关或者监察机关责令限期改正，并对直接负责的主管人员和其他直接责任人员给予行政处分"
    (decode := art33CoercingAuthoritiesMapping.decodeSplit "和")
    (prerequisites := ["违反本法规定，强制或者变相强制农业机械生产者、销售者对其生产、销售的农业机械产品进行鉴定"])
    (variants := [(fun _ => "国务院农业行政主管部门", some false),
                  (fun _ => "县级以上地方人民政府主管农业机械化工作的部门", some false)])

/-- 条文中的施行日由公历模型的原施行日生成，与法源版别各自核验。 -/
@[norm_projection] def art35CommencementProjection : EnumerationProjection nvArt35P1Scope :=
  let d := art35DateAnchors.expected.originalCommencement
  nvArt35P1Mapping.statement .effect "本法"
    (decode := nvArt35P1Mapping.decodeWrapped "本法" "。")
    (proceduralTiming := some s!"{d.year}年{d.month}月{d.day}日")
    (variants := [(fun _ => "自2018年10月26日起施行", none)])

end CnLaw.Semantics.Economic.AgriculturalMechanization.LiabilityAndCommencement
