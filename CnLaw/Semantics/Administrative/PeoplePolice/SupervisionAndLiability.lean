import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国人民警察法》第六章执法监督、第七章法律责任与第八章附则（第42–47、49–52条）

本模块对应《中华人民共和国人民警察法》（`cn_04_023`，1995 年 2 月 28 日通过并施行，
2012 年 10 月 26 日修正，2013 年 1 月 1 日施行；版本号 `2013-01-01`），在不修改既有
`Powers.lean`（已建模第 48 条）的前提下，补齐第六章至第八章全部 10 条尚未建模的条文：
- 第六章执法监督：第 42 条（人民检察院与行政监察机关外部监督）、第 43 条（上级机关监督及错误决定必予撤销或变更）、第 44 条（社会公民监督与涉公众利益规定公布义务）、第 45 条（治安案件三项回避事由及公安机关决定 vs 刑事案件转致刑事诉讼法）、第 46 条（检举控告受理三机关、及时查处告知义务与禁止压制打击报复）、第 47 条（公安机关督察制度）；
- 第七章法律责任：第 49 条（违规使用武器警械之构罪追刑与尚不构成犯罪必予行政处分二分，严格三值不塌陷）、第 50 条（执行职务侵权致损转致国家赔偿法）；
- 第八章附则：第 51 条（中国人民武装警察部队执行安全保卫任务）、第 52 条（1995-02-28 公布施行、同时废止 1957 年条例与 2013-01-01 修正施行精确公历时间轴）。

## 关键边界与跨条文对照
1. **第 45 条治安案件与刑事案件回避分轨**：第 45 条第 1–2 款三项法定回避事由及“由有关的公安机关决定”仅适用于办理治安案件；办理刑事案件回避由第 3 款显式转致《刑事诉讼法》（`art45_case_track_bifurcation`）。
2. **第 46 条结果告知刚性义务**：受理检举、控告的机关仅查处而未将查处结果告知检举人、控告人的，明确违反第 46 条第 1 款程序义务。
3. **第 47 条督察制度分支限定**：第 47 条原文将督察制度建于“公安机关”且监督对象为“公安机关的人民警察”，不自动扩展至国家安全机关、监狱或两院司法警察。
4. **第 49 条三值严守边界**：“尚不构成犯罪”以 `constitutesCrime.not` 建模，当是否构成犯罪处于 `.undetermined` 时，刑事责任与尚不构成犯罪之行政处分两项均保持 `.undetermined`，绝不将未决状态塌陷为“尚不构成犯罪”。
5. **历史文本与机构沿革说明**：第 42 条、第 46 条原文保留 2012 年修正版“行政监察机关”称谓（2018 年宪法修正案与《监察法》已整合为监察委员会），本模块忠实原文建模并在双语映射文档注明衔接。
-/

namespace CnLaw.Semantics.Administrative.PeoplePolice.SupervisionAndLiability
open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel CnLaw.TimePeriod

@[legal_auxiliary "三值合取确证展开引理"]
private theorem fs_and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取确证展开引理"]
private theorem fs_or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定确证展开引理"]
private theorem fs_not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取列表求值，无元素时为否定"]
private def fsAny (xs : List FactStatus) : FactStatus :=
  xs.foldr FactStatus.or .negated

@[legal_auxiliary "三值析取列表确证展开引理"]
private theorem fsAny_est (xs : List FactStatus) :
    fsAny xs = .established ↔ FactStatus.established ∈ xs := by
  induction xs with
  | nil => simp [fsAny]
  | cons a tl ih =>
    simp only [fsAny, List.foldr, fs_or_est, List.mem_cons] at ih ⊢
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

@[legal_auxiliary "三值合取否定展开引理"]
private theorem fs_and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定展开引理"]
private theorem fs_or_neg (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定之否定展开引理"]
private theorem fs_not_neg (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值列表合取否定展开引理"]
private theorem fs_all_neg (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  have step (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  induction xs with
  | nil => simp [FactStatus.all]
  | cons a tl ih =>
    simp only [FactStatus.all, step, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨x, hx, hneg⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨x, Or.inr hx, hneg⟩
    · rintro ⟨x, rfl | hx, hneg⟩
      · exact Or.inl hneg
      · exact Or.inr ⟨x, hx, hneg⟩

@[legal_auxiliary "三值析取列表否定展开引理"]
private theorem fsAny_neg (xs : List FactStatus) :
    fsAny xs = .negated ↔ ∀ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [fsAny]
  | cons a tl ih =>
    simp only [fsAny, List.foldr, fs_or_neg, List.mem_cons] at ih ⊢
    constructor
    · intro ⟨ha, htl⟩ x hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih.mp htl x hx
    · intro hall
      exact ⟨hall a (Or.inl rfl), ih.mpr (fun x hx => hall x (Or.inr hx))⟩

/-! ## 第四十二条：人民检察院与行政监察机关外部监督 -/

/-- 第 42 条外部监督机关列举。 -/
@[legal_model, legal_non_action] inductive ExternalSupervisor where
  | peoplesProcuratorate       -- 人民检察院
  | administrativeSupervision  -- 行政监察机关（2018 年修宪与《监察法》后职能转归监察委员会）
  deriving DecidableEq, Repr

@[legal_model] def art42Supervisors : LegalModel (List ExternalSupervisor) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 42) "1" "人民警察执行职务，依法接受人民检察院和行政监察机关的监督。")
    "第 42 条明列人民检察院与行政监察机关两类外部法定监督机关。"
    "2018 年宪法修正案与《监察法》施行后原行政监察机关职能整合入监察委员会，本模型忠实按 2012 年修正版文本登记。"
    [.peoplesProcuratorate, .administrativeSupervision]

@[legal_model] def art42SupervisorTerms : EnumerationMapping art42Supervisors :=
  art42Supervisors.mapAtoms
    [("人民检察院", .peoplesProcuratorate),
     ("行政监察机关", .administrativeSupervision)]

@[legal_model, legal_organization_use] def art42SupervisorOrgRefs :=
  art42SupervisorTerms.orgRefs fun
    | .peoplesProcuratorate =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | .administrativeSupervision => none

/-- 第 42 条接受外部监督核验输入。 -/
@[legal_model] structure Art42SupervisionCase where
  executingPoliceDuty : FactStatus
  acceptsSupervisor : ExternalSupervisor → FactStatus

/-- 第 42 条监督合规模型：须同时依法接受两类外部监督机关监督。 -/
@[legal_model] def art42ExternalSupervision : LegalModel (Art42SupervisionCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 42) "1" "人民警察执行职务，依法接受人民检察院和行政监察机关的监督。")
    "人民警察执行职务时须同时依法接受人民检察院与行政监察机关（现衔接监察机关）的监督。"
    "仅核对第 42 条接受监督义务，不替代具体检察监督或监察调查程序。"
    (fun c =>
      c.executingPoliceDuty.and
        (FactStatus.all (art42Supervisors.expected.map c.acceptsSupervisor)))
    (externalFacts := ["是否正在执行职务以及是否依法接受两类监督机关监督。"])

/-- 第 42 条充要与否定保真定理。 -/
theorem art42_supervision_iff (c : Art42SupervisionCase) :
    (art42ExternalSupervision.expected c = .established ↔
      c.executingPoliceDuty = .established ∧
      c.acceptsSupervisor .peoplesProcuratorate = .established ∧
      c.acceptsSupervisor .administrativeSupervision = .established) ∧
    (art42ExternalSupervision.expected c = .negated ↔
      c.executingPoliceDuty = .negated ∨
      c.acceptsSupervisor .peoplesProcuratorate = .negated ∨
      c.acceptsSupervisor .administrativeSupervision = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art42ExternalSupervision, art42Supervisors, LegalModel.literal,
      fs_and_est, FactStatus.all_eq_established_iff]
  · simp [art42ExternalSupervision, art42Supervisors, LegalModel.literal,
      FactStatus.all, fs_and_neg]

/-! ## 第四十三条：上级机关层级监督与错误决定必予撤销或变更 -/

/-- 第 43 条层级执法监督纠错核验输入。 -/
@[legal_model] structure Art43HierarchyCase where
  isSuperiorPoliceOrgan : FactStatus
  subordinateDecisionErroneous : FactStatus
  revokedDecision : FactStatus
  modifiedDecision : FactStatus

/-- 第 43 条结果：触发必予撤销或变更义务、实际履行纠错义务状态。 -/
@[legal_model] structure Art43Result where
  mustRevokeOrModify : FactStatus
  correctionDutyFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第 43 条上级机关监督纠错模型。 -/
@[legal_model] def art43HierarchicalSupervision : LegalModel (Art43HierarchyCase → Art43Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 43) "1" "人民警察的上级机关对下级机关的执法活动进行监督，发现其作出的处理或者决定有错误的，应当予以撤销或者变更。")
    "上级人民警察机关发现下级机关作出的处理或者决定有错误时，触发必予撤销或变更的法定义务；仅当实际予以撤销或变更二者之一时方履行该义务。"
    "仅刻画层级纠错触发与履行条件，不替代行政复议或国家赔偿后续救济。"
    (fun c =>
      let duty := c.isSuperiorPoliceOrgan.and c.subordinateDecisionErroneous
      ⟨duty, duty.and (c.revokedDecision.or c.modifiedDecision)⟩)
    (externalFacts := ["上下级人民警察机关隶属关系、下级处理或决定是否存在错误以及撤销/变更落实事实。"])

/-- 第 43 条充要与否定保真定理：发现错误而既不撤销又不变更时明确否定，未查明时保持未定。 -/
theorem art43_correction_iff (c : Art43HierarchyCase) :
    ((art43HierarchicalSupervision.expected c).mustRevokeOrModify = .established ↔
      c.isSuperiorPoliceOrgan = .established ∧ c.subordinateDecisionErroneous = .established) ∧
    ((art43HierarchicalSupervision.expected c).mustRevokeOrModify = .negated ↔
      c.isSuperiorPoliceOrgan = .negated ∨ c.subordinateDecisionErroneous = .negated) ∧
    ((art43HierarchicalSupervision.expected c).correctionDutyFulfilled = .established ↔
      c.isSuperiorPoliceOrgan = .established ∧ c.subordinateDecisionErroneous = .established ∧
      (c.revokedDecision = .established ∨ c.modifiedDecision = .established)) ∧
    ((art43HierarchicalSupervision.expected c).correctionDutyFulfilled = .negated ↔
      c.isSuperiorPoliceOrgan = .negated ∨ c.subordinateDecisionErroneous = .negated ∨
      (c.revokedDecision = .negated ∧ c.modifiedDecision = .negated)) := by
  simp [art43HierarchicalSupervision, LegalModel.literal, fs_and_est, fs_or_est, fs_and_neg, fs_or_neg, and_assoc, or_assoc]

/-! ## 第四十四条：社会公民监督与涉公众利益规定向公众公布 -/

/-- 第 44 条社会监督与规范公开核验输入。 -/
@[legal_model] structure Art44TransparencyCase where
  executingPoliceDuty : FactStatus
  acceptsSocietySupervision : FactStatus
  acceptsCitizenSupervision : FactStatus
  policeOrganMadeRule : FactStatus
  directlyAffectsPublicInterest : FactStatus
  publishedToPublic : FactStatus

/-- 第 44 条双句结果：自觉接受社会与公民监督合规性、涉公众利益规定触发公布义务及履行状态。 -/
@[legal_model] structure Art44Result where
  publicSupervisionAccepted : FactStatus
  mustPublishRule : FactStatus
  publicationDutyFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第 44 条两句并列模型。 -/
@[legal_model] def art44PublicSupervisionAndPublication : LegalModel (Art44TransparencyCase → Art44Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 44) "1" "人民警察执行职务，必须自觉地接受社会和公民的监督。人民警察机关作出的与公众利益直接有关的规定，应当向公众公布。")
    "民警执行职务须自觉接受社会和公民双重监督；人民警察机关作出与公众利益直接有关的规定时，触发向公众公布的必履义务。"
    "不涵盖涉密内部警务工作规范，仅规制与公众利益直接有关的规定。"
    (fun c =>
      let sup := FactStatus.all [c.executingPoliceDuty, c.acceptsSocietySupervision, c.acceptsCitizenSupervision]
      let pubDuty := c.policeOrganMadeRule.and c.directlyAffectsPublicInterest
      ⟨sup, pubDuty, pubDuty.and c.publishedToPublic⟩)
    (externalFacts := ["执勤事实、接受社会与公民监督情况、规定是否与公众利益直接有关及是否向公众公布。"])

/-- 第 44 条全三字段充要与否定保真定理。 -/
theorem art44_transparency_iff (c : Art44TransparencyCase) :
    ((art44PublicSupervisionAndPublication.expected c).publicSupervisionAccepted = .established ↔
      c.executingPoliceDuty = .established ∧ c.acceptsSocietySupervision = .established ∧
      c.acceptsCitizenSupervision = .established) ∧
    ((art44PublicSupervisionAndPublication.expected c).publicSupervisionAccepted = .negated ↔
      c.executingPoliceDuty = .negated ∨ c.acceptsSocietySupervision = .negated ∨
      c.acceptsCitizenSupervision = .negated) ∧
    ((art44PublicSupervisionAndPublication.expected c).mustPublishRule = .established ↔
      c.policeOrganMadeRule = .established ∧ c.directlyAffectsPublicInterest = .established) ∧
    ((art44PublicSupervisionAndPublication.expected c).mustPublishRule = .negated ↔
      c.policeOrganMadeRule = .negated ∨ c.directlyAffectsPublicInterest = .negated) ∧
    ((art44PublicSupervisionAndPublication.expected c).publicationDutyFulfilled = .established ↔
      c.policeOrganMadeRule = .established ∧ c.directlyAffectsPublicInterest = .established ∧
      c.publishedToPublic = .established) ∧
    ((art44PublicSupervisionAndPublication.expected c).publicationDutyFulfilled = .negated ↔
      c.policeOrganMadeRule = .negated ∨ c.directlyAffectsPublicInterest = .negated ∨
      c.publishedToPublic = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art44PublicSupervisionAndPublication, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art44PublicSupervisionAndPublication, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art44PublicSupervisionAndPublication, LegalModel.literal, fs_and_est]
  · simp [art44PublicSupervisionAndPublication, LegalModel.literal, fs_and_neg]
  · simp [art44PublicSupervisionAndPublication, LegalModel.literal, fs_and_est, and_assoc]
  · simp [art44PublicSupervisionAndPublication, LegalModel.literal, fs_and_neg, or_assoc]

/-! ## 第四十五条：治安案件三项回避事由及公安机关决定 vs 刑事案件转致刑诉法 -/

/-- 第 45 条第 1 款明列的办理治安案件三项法定回避事由。 -/
@[legal_model, legal_non_action] inductive RecusalGround where
  | partyOrCloseRelative  -- （一）是本案的当事人或者是当事人的近亲属的
  | personalOrKinInterest -- （二）本人或者其近亲属与本案有利害关系的
  | otherFairnessRelation -- （三）与本案当事人有其他关系，可能影响案件公正处理的
  deriving DecidableEq, Repr

@[legal_model] def art45RecusalGrounds : LegalModel (List RecusalGround) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 45) "1" "人民警察在办理治安案件过程中，遇有下列情形之一的，应当回避，当事人或者其法定代理人也有权要求他们回避：\n（一）是本案的当事人或者是当事人的近亲属的；\n（二）本人或者其近亲属与本案有利害关系的；\n（三）与本案当事人有其他关系，可能影响案件公正处理的。")
    "第 45 条第 1 款规定治安案件三项独立回避事由，具备任一项即应回避且当事人或其法定代理人有权申请回避。"
    "第（三）项须同时核实“其他关系”与“可能影响案件公正处理”；刑事案件回避由第 3 款转致《刑事诉讼法》。"
    [.partyOrCloseRelative, .personalOrKinInterest, .otherFairnessRelation]

@[legal_model] def art45RecusalTerms : EnumerationMapping art45RecusalGrounds :=
  art45RecusalGrounds.mapAtoms
    [("是本案的当事人或者是当事人的近亲属的", .partyOrCloseRelative),
     ("本人或者其近亲属与本案有利害关系的", .personalOrKinInterest),
     ("与本案当事人有其他关系，可能影响案件公正处理的", .otherFairnessRelation)]

/-- 第 45 条三款案件回避核验输入。 -/
@[legal_model] structure Art45RecusalCase where
  isPeoplePolice : FactStatus
  isPublicOrderCase : FactStatus
  isCriminalCase : FactStatus
  groundPresent : RecusalGround → FactStatus
  decidedByRelevantPublicSecurityOrgan : FactStatus

/-- 第 45 条三款结果：治安案件必回避与当事人申请权、公安机关决定权满足状态、刑事案件转致刑诉法标志。 -/
@[legal_model] structure Art45Result where
  publicOrderRecusalRequired : FactStatus
  publicOrderRecusalProperlyDecided : FactStatus
  governedByCriminalProcedureLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 45 条三款分轨回避模型。 -/
@[legal_model] def art45Recusal : LegalModel (Art45RecusalCase → Art45Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 45) "1" "人民警察在办理治安案件过程中，遇有下列情形之一的，应当回避，当事人或者其法定代理人也有权要求他们回避：\n（一）是本案的当事人或者是当事人的近亲属的；\n（二）本人或者其近亲属与本案有利害关系的；\n（三）与本案当事人有其他关系，可能影响案件公正处理的。")
    "办理治安案件具备三项事由之一时，民警应当回避（当事人或法定代理人亦有权要求回避），并由有关的公安机关决定；办理刑事案件的回避不直接适用本条前两款，而转致《刑事诉讼法》。"
    "仅核对第 45 条治安/刑事双轨分流与决定主体，不替代《刑事诉讼法》具体回避审批层级（如公安机关负责人由同级检察院检委会决定）。"
    (fun c =>
      let anyGround := fsAny (art45RecusalGrounds.expected.map c.groundPresent)
      let poReq := FactStatus.all [c.isPeoplePolice, c.isPublicOrderCase, anyGround]
      ⟨poReq, poReq.and c.decidedByRelevantPublicSecurityOrgan, c.isPeoplePolice.and c.isCriminalCase⟩)
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 45) "2" "前款规定的回避，由有关的公安机关决定。")
        "第二款指定前款治安案件回避的决定主体为有关的公安机关。",
       .related (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 45) "3" "人民警察在办理刑事案件过程中的回避，适用刑事诉讼法的规定。")
        "第三款将刑事案件中的人民警察回避显式转致《刑事诉讼法》。"])
    (externalFacts := ["人民警察身份、案件属治安案件抑或刑事案件、三项回避事由事实及是否由有关公安机关决定。"])

/-- 第 45 条全三字段双轨分流充要与否定保真定理。 -/
theorem art45_case_track_bifurcation (c : Art45RecusalCase) :
    ((art45Recusal.expected c).publicOrderRecusalRequired = .established ↔
      c.isPeoplePolice = .established ∧ c.isPublicOrderCase = .established ∧
      ∃ g ∈ art45RecusalGrounds.expected, c.groundPresent g = .established) ∧
    ((art45Recusal.expected c).publicOrderRecusalRequired = .negated ↔
      c.isPeoplePolice = .negated ∨ c.isPublicOrderCase = .negated ∨
      ∀ g ∈ art45RecusalGrounds.expected, c.groundPresent g = .negated) ∧
    ((art45Recusal.expected c).publicOrderRecusalProperlyDecided = .established ↔
      (art45Recusal.expected c).publicOrderRecusalRequired = .established ∧
      c.decidedByRelevantPublicSecurityOrgan = .established) ∧
    ((art45Recusal.expected c).publicOrderRecusalProperlyDecided = .negated ↔
      (art45Recusal.expected c).publicOrderRecusalRequired = .negated ∨
      c.decidedByRelevantPublicSecurityOrgan = .negated) ∧
    ((art45Recusal.expected c).governedByCriminalProcedureLaw = .established ↔
      c.isPeoplePolice = .established ∧ c.isCriminalCase = .established) ∧
    ((art45Recusal.expected c).governedByCriminalProcedureLaw = .negated ↔
      c.isPeoplePolice = .negated ∨ c.isCriminalCase = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art45Recusal, LegalModel.literal, FactStatus.all_eq_established_iff, fsAny_est]
  · simp [art45Recusal, LegalModel.literal, FactStatus.all, fs_and_neg, fsAny_neg]
  · simp [art45Recusal, LegalModel.literal, fs_and_est]
  · simp [art45Recusal, LegalModel.literal, fs_and_neg]
  · simp [art45Recusal, LegalModel.literal, fs_and_est]
  · simp [art45Recusal, LegalModel.literal, fs_and_neg]

/-! ## 第四十六条：检举控告受理三机关、查处告知义务与禁止打击报复 -/

/-- 第 46 条第 1 款明列的三类检举、控告受理机关。 -/
@[legal_model, legal_non_action] inductive ReportingOrgan where
  | policeOrgan               -- 人民警察机关
  | peoplesProcuratorate      -- 人民检察院
  | administrativeSupervision -- 行政监察机关（2018 年修宪与《监察法》后职能转归监察委员会）
  deriving DecidableEq, Repr

@[legal_model] def art46ReportingOrgans : LegalModel (List ReportingOrgan) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 46) "1" "公民或者组织对人民警察的违法、违纪行为，有权向人民警察机关或者人民检察院、行政监察机关检举、控告。受理检举、控告的机关应当及时查处，并将查处结果告知检举人、控告人。")
    "第 46 条第 1 款赋予公民或组织向三类机关检举、控告人民警察违法违纪行为的权利。"
    "三类机关均可独立受理；受理机关须同时完成及时查处与结果告知。"
    [.policeOrgan, .peoplesProcuratorate, .administrativeSupervision]

@[legal_model] def art46ReportingOrganTerms : EnumerationMapping art46ReportingOrgans :=
  art46ReportingOrgans.mapAtoms
    [("人民警察机关", .policeOrgan),
     ("人民检察院", .peoplesProcuratorate),
     ("行政监察机关", .administrativeSupervision)]

@[legal_model, legal_organization_use] def art46ReportingOrganOrgRefs :=
  art46ReportingOrganTerms.orgRefs fun
    | .peoplesProcuratorate =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | _ => none

/-- 第 46 条检举控告与反打击报复核验输入。 -/
@[legal_model] structure Art46ReportingCase where
  isCitizenOrOrg : FactStatus
  allegedPoliceIllegalOrDisciplinaryAct : FactStatus
  targetOrgan : ReportingOrgan
  timelyInvestigated : FactStatus
  resultNotifiedToReporter : FactStatus
  lawfulReportOrAccusation : FactStatus
  suppressionOrRetaliationCommitted : FactStatus

/-- 第 46 条两款结果：检举控告权成立、受理机关履行查处并告知全项义务、构成禁止性压制或打击报复。 -/
@[legal_model] structure Art46Result where
  rightToReportEstablished : FactStatus
  organHandlingCompliant : FactStatus
  unlawfulRetaliationViolation : FactStatus
  deriving DecidableEq, Repr

/-- 第 46 条两款模型。 -/
@[legal_model] def art46ReportingAndAntiRetaliation : LegalModel (Art46ReportingCase → Art46Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 46) "1" "公民或者组织对人民警察的违法、违纪行为，有权向人民警察机关或者人民检察院、行政监察机关检举、控告。受理检举、控告的机关应当及时查处，并将查处结果告知检举人、控告人。")
    "公民或组织对人民警察违法违纪行为有权向三类明列机关检举控告；受理机关须同时及时查处并将查处结果告知检举人、控告人；任何人不得对依法检举控告者压制和打击报复。"
    "对照《国家情报法》第 27 条第 3 款可见，本条未单列“提供便利渠道”及“为检举人、控告人保密”的专款义务。"
    (fun c =>
      let organValid := FactStatus.ofBool (decide (c.targetOrgan ∈ art46ReportingOrgans.expected))
      let right := FactStatus.all [c.isCitizenOrOrg, c.allegedPoliceIllegalOrDisciplinaryAct, organValid]
      let handling := FactStatus.all [right, c.timelyInvestigated, c.resultNotifiedToReporter]
      let retaliation := c.lawfulReportOrAccusation.and c.suppressionOrRetaliationCommitted
      ⟨right, handling, retaliation⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 46) "2" "对依法检举、控告的公民或者组织，任何人不得压制和打击报复。")
      "第二款绝对禁止任何人对依法检举、控告的公民或组织实施压制和打击报复。"])
    (externalFacts := ["检举人主体、涉嫌违法违纪事由、受理机关、及时查处与告知结果事实、是否依法检举及是否存在压制打击报复。"])

/-- 第 46 条全三字段充要与否定保真定理。 -/
theorem art46_handling_requires_notification (c : Art46ReportingCase) :
    ((art46ReportingAndAntiRetaliation.expected c).rightToReportEstablished = .established ↔
      c.isCitizenOrOrg = .established ∧ c.allegedPoliceIllegalOrDisciplinaryAct = .established) ∧
    ((art46ReportingAndAntiRetaliation.expected c).rightToReportEstablished = .negated ↔
      c.isCitizenOrOrg = .negated ∨ c.allegedPoliceIllegalOrDisciplinaryAct = .negated) ∧
    ((art46ReportingAndAntiRetaliation.expected c).organHandlingCompliant = .established ↔
      c.isCitizenOrOrg = .established ∧ c.allegedPoliceIllegalOrDisciplinaryAct = .established ∧
      c.timelyInvestigated = .established ∧ c.resultNotifiedToReporter = .established) ∧
    ((art46ReportingAndAntiRetaliation.expected c).organHandlingCompliant = .negated ↔
      c.isCitizenOrOrg = .negated ∨ c.allegedPoliceIllegalOrDisciplinaryAct = .negated ∨
      c.timelyInvestigated = .negated ∨ c.resultNotifiedToReporter = .negated) ∧
    ((art46ReportingAndAntiRetaliation.expected c).unlawfulRetaliationViolation = .established ↔
      c.lawfulReportOrAccusation = .established ∧ c.suppressionOrRetaliationCommitted = .established) ∧
    ((art46ReportingAndAntiRetaliation.expected c).unlawfulRetaliationViolation = .negated ↔
      c.lawfulReportOrAccusation = .negated ∨ c.suppressionOrRetaliationCommitted = .negated) := by
  cases ho : c.targetOrgan <;>
    simp [art46ReportingAndAntiRetaliation, art46ReportingOrgans, LegalModel.literal,
      ho, FactStatus.ofBool, FactStatus.all, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-! ## 第四十七条：公安机关督察制度 -/

/-- 第 47 条公安机关督察制度核验输入。 -/
@[legal_model] structure Art47InspectorateCase where
  isPublicSecurityOrgan : FactStatus
  targetIsPublicSecurityPolice : FactStatus
  supervisesLawEnforcement : FactStatus
  supervisesDisciplineCompliance : FactStatus

/-- 第 47 条督察制度范围模型：主体与监督对象均限定于公安机关及其人民警察。 -/
@[legal_model] def art47PoliceInspectorate : LegalModel (Art47InspectorateCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 47) "1" "公安机关建立督察制度，对公安机关的人民警察执行法律、法规、遵守纪律的情况进行监督。")
    "督察制度由公安机关建立，监督对象为公安机关的人民警察，监督内容涵盖执行法律法规与遵守纪律两方面。"
    "第 47 条未将公安机关督察权限扩及国家安全机关、监狱或两院司法警察；具体督察手段另依《公安机关督察条例》。"
    (fun c =>
      FactStatus.all
        [c.isPublicSecurityOrgan, c.targetIsPublicSecurityPolice,
         c.supervisesLawEnforcement, c.supervisesDisciplineCompliance])
    (externalFacts := ["建制机关是否公安机关、被监督者是否公安机关人民警察及两项监督内容落实情况。"])

/-- 第 47 条充要与否定保真定理。 -/
theorem art47_inspectorate_iff (c : Art47InspectorateCase) :
    (art47PoliceInspectorate.expected c = .established ↔
      c.isPublicSecurityOrgan = .established ∧ c.targetIsPublicSecurityPolice = .established ∧
      c.supervisesLawEnforcement = .established ∧ c.supervisesDisciplineCompliance = .established) ∧
    (art47PoliceInspectorate.expected c = .negated ↔
      c.isPublicSecurityOrgan = .negated ∨ c.targetIsPublicSecurityPolice = .negated ∨
      c.supervisesLawEnforcement = .negated ∨ c.supervisesDisciplineCompliance = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art47PoliceInspectorate, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art47PoliceInspectorate, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第四十九条：违规使用武器、警械责任二分（三值严格保真） -/

/-- 第 49 条违规使用武器、警械核验输入。 -/
@[legal_model] structure Art49WeaponMisuseCase where
  isPeoplePolice : FactStatus
  violatedWeaponRules : FactStatus
  violatedEquipmentRules : FactStatus
  constitutesCrime : FactStatus

/-- 第 49 条责任二分结果：依法追究刑事责任、尚不构成犯罪依法给予行政处分。 -/
@[legal_model] structure Art49Result where
  triggersCriminalLiability : FactStatus
  triggersNonCriminalDisciplinarySanction : FactStatus
  deriving DecidableEq, Repr

/-- 第 49 条违规使用武器警械责任二分模型：以 `constitutesCrime.not` 严守三值，不把未决构罪塌陷为尚不构成犯罪。 -/
@[legal_model] def art49WeaponOrEquipmentMisuse : LegalModel (Art49WeaponMisuseCase → Art49Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 49) "1" "人民警察违反规定使用武器、警械，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，应当依法给予行政处分。")
    "人民警察违反规定使用武器或者警械，构成犯罪的依法追究刑事责任；明确尚不构成犯罪（即构成犯罪被否定）的，应当依法给予行政处分；是否构成犯罪未核定时两路结论均保持未定。"
    "对照第 48 条第 1 款（第 22 条违纪先必予行政处分、构罪再追刑），第 49 条采取显式构罪/尚不构成犯罪二分措辞。"
    (fun c =>
      let misuse := c.isPeoplePolice.and (c.violatedWeaponRules.or c.violatedEquipmentRules)
      ⟨misuse.and c.constitutesCrime, misuse.and c.constitutesCrime.not⟩)
    (externalFacts := ["人民警察身份、违反武器或警械使用规定事实以及是否构成犯罪的司法/前置认定状态。"])

/-- 第 49 条全字段充要、否定与三值防塌陷定理：两路责任均同时锁定 `.established` 与 `.negated`，构罪未定时严格保持 `.undetermined`。 -/
theorem art49_misuse_bifurcation_and_tristate (c : Art49WeaponMisuseCase) :
    ((art49WeaponOrEquipmentMisuse.expected c).triggersCriminalLiability = .established ↔
      c.isPeoplePolice = .established ∧
      (c.violatedWeaponRules = .established ∨ c.violatedEquipmentRules = .established) ∧
      c.constitutesCrime = .established) ∧
    ((art49WeaponOrEquipmentMisuse.expected c).triggersCriminalLiability = .negated ↔
      c.isPeoplePolice = .negated ∨
      (c.violatedWeaponRules = .negated ∧ c.violatedEquipmentRules = .negated) ∨
      c.constitutesCrime = .negated) ∧
    ((art49WeaponOrEquipmentMisuse.expected c).triggersNonCriminalDisciplinarySanction = .established ↔
      c.isPeoplePolice = .established ∧
      (c.violatedWeaponRules = .established ∨ c.violatedEquipmentRules = .established) ∧
      c.constitutesCrime = .negated) ∧
    ((art49WeaponOrEquipmentMisuse.expected c).triggersNonCriminalDisciplinarySanction = .negated ↔
      c.isPeoplePolice = .negated ∨
      (c.violatedWeaponRules = .negated ∧ c.violatedEquipmentRules = .negated) ∨
      c.constitutesCrime = .established) ∧
    (c.isPeoplePolice = .established →
      (c.violatedWeaponRules = .established ∨ c.violatedEquipmentRules = .established) →
      c.constitutesCrime = .undetermined →
      art49WeaponOrEquipmentMisuse.expected c = ⟨.undetermined, .undetermined⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [art49WeaponOrEquipmentMisuse, LegalModel.literal, fs_and_est, fs_or_est, and_assoc]
  · simp [art49WeaponOrEquipmentMisuse, LegalModel.literal, fs_and_neg, fs_or_neg, or_assoc]
  · simp [art49WeaponOrEquipmentMisuse, LegalModel.literal, fs_and_est, fs_or_est, fs_not_est, and_assoc]
  · simp [art49WeaponOrEquipmentMisuse, LegalModel.literal, fs_and_neg, fs_or_neg, fs_not_neg, or_assoc]
  · intro hp hor hu
    rcases hor with hw | he
    · cases he2 : c.violatedEquipmentRules <;>
        simp [art49WeaponOrEquipmentMisuse, LegalModel.literal, hp, hw, hu, he2,
          FactStatus.or, FactStatus.and, FactStatus.not]
    · cases hw2 : c.violatedWeaponRules <;>
        simp [art49WeaponOrEquipmentMisuse, LegalModel.literal, hp, he, hu, hw2,
          FactStatus.or, FactStatus.and, FactStatus.not]

/-! ## 第五十条：执行职务侵权国家赔偿 -/

/-- 第 50 条职务侵权国家赔偿核验输入。 -/
@[legal_model] structure Art50StateCompCase where
  isPeoplePolice : FactStatus
  actingInCourseOfDuty : FactStatus
  infringedLawfulRights : FactStatus
  causedDamage : FactStatus

/-- 第 50 条国家赔偿触发模型：四要件全部确证时触发依《国家赔偿法》及相关法律法规赔偿。 -/
@[legal_model] def art50StateCompensation : LegalModel (Art50StateCompCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 50) "1" "人民警察在执行职务中，侵犯公民或者组织的合法权益造成损害的，应当依照《中华人民共和国国家赔偿法》和其他有关法律、法规的规定给予赔偿。")
    "人民警察在执行职务中侵犯公民或组织合法权益并造成损害的，触发国家赔偿责任；非执行职务的个人侵权不适用本条国家赔偿路径。"
    "具体赔偿范围、免责事由（如《国家赔偿法》第 5 条、第 19 条）与赔偿计算标准另依《国家赔偿法》确定。"
    (fun c =>
      FactStatus.all [c.isPeoplePolice, c.actingInCourseOfDuty, c.infringedLawfulRights, c.causedDamage])
    (externalFacts := ["人民警察身份、职务行为属性、侵犯合法权益事实及实际损害结果。"])

/-- 第 50 条充要与否定保真定理。 -/
theorem art50_state_comp_iff (c : Art50StateCompCase) :
    (art50StateCompensation.expected c = .established ↔
      c.isPeoplePolice = .established ∧ c.actingInCourseOfDuty = .established ∧
      c.infringedLawfulRights = .established ∧ c.causedDamage = .established) ∧
    (art50StateCompensation.expected c = .negated ↔
      c.isPeoplePolice = .negated ∨ c.actingInCourseOfDuty = .negated ∨
      c.infringedLawfulRights = .negated ∨ c.causedDamage = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art50StateCompensation, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art50StateCompensation, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第五十一条：中国人民武装警察部队安全保卫任务 -/

/-- 第 51 条武警部队任务核验输入。 -/
@[legal_model] structure Art51PapCase where
  isPeoplesArmedPoliceForce : FactStatus
  assignedByState : FactStatus
  isSecurityGuardingTask : FactStatus

/-- 第 51 条武警部队任务授权模型（与第 2 条五类人民警察机构体系分立）。 -/
@[legal_model] def art51ArmedPoliceTask : LegalModel (Art51PapCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 51) "1" "中国人民武装警察部队执行国家赋予的安全保卫任务。")
    "中国人民武装警察部队执行国家赋予的安全保卫任务，其组织领导与具体职权另依《中华人民共和国人民武装警察法》确定，不归入第 2 条人民警察行政编制。"
    "仅刻画第 51 条衔接定位，不涵盖武警部队具体防卫作战与处突规则。"
    (fun c => FactStatus.all [c.isPeoplesArmedPoliceForce, c.assignedByState, c.isSecurityGuardingTask])
    (externalFacts := ["主体是否中国人民武装警察部队、是否国家赋予以及是否属安全保卫任务。"])

/-- 第 51 条充要与否定保真定理。 -/
theorem art51_armed_police_iff (c : Art51PapCase) :
    (art51ArmedPoliceTask.expected c = .established ↔
      c.isPeoplesArmedPoliceForce = .established ∧ c.assignedByState = .established ∧
      c.isSecurityGuardingTask = .established) ∧
    (art51ArmedPoliceTask.expected c = .negated ↔
      c.isPeoplesArmedPoliceForce = .negated ∨ c.assignedByState = .negated ∨
      c.isSecurityGuardingTask = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art51ArmedPoliceTask, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art51ArmedPoliceTask, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第五十二条：施行日期、1957 年条例废止与 2012 修正施行公历边界 -/

/-- 原法公布并施行日：1995 年 2 月 28 日（同时废止 1957 年 6 月 25 日公布的《中华人民共和国人民警察条例》）。 -/
@[legal_model] def originalEffectiveDay : Nat := 19950228

/-- 2012 年 10 月 26 日全国人大常委会修正决定施行日：2013 年 1 月 1 日。 -/
@[legal_model] def amended2012EffectiveDay : Nat := 20130101

/-- 第 52 条按精确公历 `YYYYMMDD` 输出的效力状态：日期合法性、本法已施行、1957 条例已废止、2012 修正版已施行。 -/
@[legal_model] structure Art52TimelineResult where
  validCalendarDate : Bool
  lawInForce : Bool
  ordinance1957Repealed : Bool
  amended2012InForce : Bool
  deriving DecidableEq, Repr

/-- 第 52 条施行与旧条例废止时间轴模型（使用 `Ymd.ofDay?` 严格拒绝非法公历日期）。 -/
@[legal_model] def art52EffectiveTimeline :
    LegalModel (Nat × Nat × (Nat → Art52TimelineResult)) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 52) "1" "本法自公布之日起施行。1957年6月25日公布的《中华人民共和国人民警察条例》同时废止。")
    "本法自 1995 年 2 月 28 日公布之日起施行并同时废止 1957 年 6 月 25 日《中华人民共和国人民警察条例》；2012 年 10 月 26 日修正决定自 2013 年 1 月 1 日起施行；非法公历日期一律返回 false。"
    "仅刻画整法施行、旧条例废止与 2012 修正版生效公历起点，不涉及个案溯及力。"
    (originalEffectiveDay, amended2012EffectiveDay, fun ymd =>
      let valid := (Ymd.ofDay? ymd).isSome
      let inForce := valid && decide (originalEffectiveDay ≤ ymd)
      let in2012 := valid && decide (amended2012EffectiveDay ≤ ymd)
      ⟨valid, inForce, inForce, in2012⟩)
    (methods := [.literal, .historical])
    (supporting := [.historical
      (SourceText.inEdition ⟨"npc_20121026_police_amendment", "2013-01-01"⟩ (.ordinary 1) "1"
        "本决定自2013年1月1日起施行。")
      "2012 年 10 月 26 日全国人大常委会关于修改《中华人民共和国人民警察法》的决定明确自 2013 年 1 月 1 日起施行。"])
    (assumptions := ["日期输入为 YYYYMMDD 整数并经 `CnLaw.TimePeriod.Ymd.ofDay?` 公历校验。"])

/-- 第 52 条全四字段充要与同步废止定理：日期合法性、本法施行、1957 条例同步废止与 2012 修正版生效全部普遍刻画。 -/
theorem art52_effective_and_repeal_iff (ymd : Nat) :
    ((art52EffectiveTimeline.expected.2.2 ymd).validCalendarDate = (Ymd.ofDay? ymd).isSome) ∧
    ((art52EffectiveTimeline.expected.2.2 ymd).lawInForce = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 19950228 ≤ ymd) ∧
    ((art52EffectiveTimeline.expected.2.2 ymd).ordinance1957Repealed =
      (art52EffectiveTimeline.expected.2.2 ymd).lawInForce) ∧
    ((art52EffectiveTimeline.expected.2.2 ymd).amended2012InForce = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 20130101 ≤ ymd) ∧
    ((art52EffectiveTimeline.expected.2.2 ymd).amended2012InForce = true →
      (art52EffectiveTimeline.expected.2.2 ymd).lawInForce = true) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · simp [art52EffectiveTimeline, LegalModel.literal, originalEffectiveDay]
    exact fun _ => decide_eq_true_iff
  · simp [art52EffectiveTimeline, LegalModel.literal, amended2012EffectiveDay]
    exact fun _ => decide_eq_true_iff
  · intro h
    simp only [art52EffectiveTimeline, LegalModel.literal, amended2012EffectiveDay, originalEffectiveDay,
      Bool.and_eq_true] at h ⊢
    exact ⟨h.1, decide_eq_true (Nat.le_trans (by decide : 19950228 ≤ 20130101) (of_decide_eq_true h.2))⟩

/-- 第 52 条临界日期与非法公历日锚点验证（1995-02-27、1995-02-28、1995-02-29 非闰日、2012-12-31、2013-01-01）。 -/
example :
    (art52EffectiveTimeline.expected.2.2 19950227).lawInForce = false ∧
    (art52EffectiveTimeline.expected.2.2 19950228).lawInForce = true ∧
    (art52EffectiveTimeline.expected.2.2 19950228).ordinance1957Repealed = true ∧
    (art52EffectiveTimeline.expected.2.2 19950229).validCalendarDate = false ∧
    (art52EffectiveTimeline.expected.2.2 20121231).amended2012InForce = false ∧
    (art52EffectiveTimeline.expected.2.2 20130101).amended2012InForce = true := by
  decide

end CnLaw.Semantics.Administrative.PeoplePolice.SupervisionAndLiability
