import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国反外国制裁法》其余全部条款及双候选解释对照（第1、2、7、9、10、13至16条）

对应全国目录 `cn_02_048`（2021年6月10日第十三届全国人民代表大会常务委员会第二十九次会议通过、
同日公布并自公布之日起施行）。全部引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/反外国制裁法`。

既有模块 `CnLaw.Semantics.AntiForeignSanctions`（`Countermeasures.lean`）已覆盖第3、4、5、6、8、11、12条。
本模块在不修改任何既有文件的前提下，补齐其余全部 9 条未覆盖条款（第1、2、7、9、10、13、14、15、16条），
使《反外国制裁法》达到 16/16 条 100% 全覆盖，并以 `.companionNorm` 如实参照配套行政法规
《实施〈中华人民共和国反外国制裁法〉的规定》（国务院令第803号，2025-03-23 公布施行），
不将配套规定的扩展要件静默混入法律原文。

## 重点法定边界与显性分歧证明
1. **第7条终局决定范围边界**：字面仅将“依据本法第四条至第六条规定作出的决定”定性为最终决定，
   第8条暂停/变更/取消决定与第11条第2款境内不执行处理措施均不在第7条字面终局范围内。
2. **第13条授权规范层级红线**：除本法外仅法律、行政法规、部门规章可以规定其他必要反制措施，
   地方性法规与地方政府规章不在本条授权层级内。
3. **第14条与第11条第1款属地范围张力（双 `.unverified` 候选解释）**：第11条第1款将执行反制措施义务限定于
   “我国境内的组织和个人”，而第14条字面面向“任何组织和个人不执行、不配合实施反制措施”；
   并列建模字面普遍适用读法与体系属地锚定读法并证出 `DisagreeOn`。
4. **第15条“参照本法有关规定执行”是否包含第7条终局效力（双 `.unverified` 候选解释）**：
   完整建模第15条外国主体 × 实施/协助/支持 × 三项核心利益触发条件，并就第7条终局性是否随“参照执行”
   自动传导并列登记两个 `.unverified` `Interpretation.Candidate` 并证出 `DisagreeOn`。
5. **第16条施行日期精确公历边界**：基于 `CnLaw.Kernel.TimePeriod.Ymd`（`2021-06-10`），非法日期失败关闭返回 `.undetermined`。
-/

namespace CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.AntiForeignSanctionsComplement

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

/-! ## 第1条与第2条：立法目的、宪法依据与基本外交原则 -/

/-- 第1条立法目的与宪法依据核对输入。 -/
@[legal_model] structure Art1PurposeFacts where
  safeguardsCoreNationalInterests : FactStatus
  protectsChineseCitizensAndOrgsRights : FactStatus
  constitutionalBasis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1PurposeAligned (f : Art1PurposeFacts) : FactStatus :=
  FactStatus.all
    [f.safeguardsCoreNationalInterests, f.protectsChineseCitizensAndOrgsRights, f.constitutionalBasis]

@[legal_model] def art1PurposeModel : LegalModel (Art1PurposeFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 1, "1"⟩,
     "为了维护国家主权、安全、发展利益，保护我国公民、组织的合法权益，根据宪法，制定本法。"⟩
    "第1条确立维护国家主权安全发展利益、保护我国公民和组织合法权益与宪法依据三项立法基础。"
    "属立法目的总括条款，具体列单与反制措施授权仍须满足第3至6条或第15条要件。"
    art1PurposeAligned
    (externalFacts := ["待核措施是否服务第1条立法目的并符合宪法依据。"])

theorem art1_purpose_iff (f : Art1PurposeFacts) :
    (art1PurposeAligned f = .established ↔
      f.safeguardsCoreNationalInterests = .established ∧
      f.protectsChineseCitizensAndOrgsRights = .established ∧
      f.constitutionalBasis = .established) ∧
    (art1PurposeAligned f = .negated ↔
      f.safeguardsCoreNationalInterests = .negated ∨
      f.protectsChineseCitizensAndOrgsRights = .negated ∨
      f.constitutionalBasis = .negated) := by
  constructor
  · simp only [art1PurposeAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art1PurposeAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第2条外交政策与国际秩序原则核对输入。 -/
@[legal_model] structure Art2PrincipleFacts where
  independentPeacefulPolicy : FactStatus
  fivePrinciplesOfPeacefulCoexistence : FactStatus
  unCenteredSystemAndIntlLawOrder : FactStatus
  friendlyCooperationAndSharedFuture : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2PrincipleAligned (f : Art2PrincipleFacts) : FactStatus :=
  FactStatus.all
    [f.independentPeacefulPolicy, f.fivePrinciplesOfPeacefulCoexistence,
     f.unCenteredSystemAndIntlLawOrder, f.friendlyCooperationAndSharedFuture]

@[legal_model] def art2PrincipleModel : LegalModel (Art2PrincipleFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 2, "1"⟩,
     "中华人民共和国坚持独立自主的和平外交政策，坚持互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则，维护以联合国为核心的国际体系和以国际法为基础的国际秩序，发展同世界各国的友好合作，推动构建人类命运共同体。"⟩
    "第2条确立反外国制裁工作遵循的独立自主和平外交政策、和平共处五项原则、以联合国为核心的国际体系和以国际法为基础的国际秩序以及友好合作与人类命运共同体目标。"
    "属基本原则条款，不直接替代第3至6条具体反制条件。"
    art2PrincipleAligned
    (externalFacts := ["各项外交与国际秩序原则要素的核定结果。"])

theorem art2_principle_iff (f : Art2PrincipleFacts) :
    (art2PrincipleAligned f = .established ↔
      f.independentPeacefulPolicy = .established ∧
      f.fivePrinciplesOfPeacefulCoexistence = .established ∧
      f.unCenteredSystemAndIntlLawOrder = .established ∧
      f.friendlyCooperationAndSharedFuture = .established) ∧
    (art2PrincipleAligned f = .negated ↔
      f.independentPeacefulPolicy = .negated ∨
      f.fivePrinciplesOfPeacefulCoexistence = .negated ∨
      f.unCenteredSystemAndIntlLawOrder = .negated ∨
      f.friendlyCooperationAndSharedFuture = .negated) := by
  constructor
  · simp only [art2PrincipleAligned, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art2PrincipleAligned, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第7条：第四条至第六条决定的终局效力边界 -/

/-- 第7条所涉决定依据条款分类：仅第4、5、6条落入第7条字面“第四条至第六条”范围，
其余条款（第8条暂停变更取消、第11条第2款境内不执行处理、第15条参照执行）用于检验终局性边界。 -/
@[legal_model, legal_non_action] inductive Art7DecisionBasis where
  | art4Listing
  | art5ExtendedCountermeasure
  | art6MeasureSelection
  | art8Disposition
  | art11Para2DomesticHandling
  | art15ReferenceCountermeasure
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第8条暂停、变更或取消反制措施决定，用于验证第7条字面仅限于第4至6条的边界"]
  Art7DecisionBasis.art8Disposition
attribute [legal_auxiliary "第11条第2款对我国境内不执行反制措施主体的处理决定，用于验证其不在第7条字面终局范围内"]
  Art7DecisionBasis.art11Para2DomesticHandling
attribute [legal_auxiliary "第15条参照本法有关规定作出的反制决定，其终局性传导另见第15条双候选解释"]
  Art7DecisionBasis.art15ReferenceCountermeasure

@[legal_model] def art7CoveredBases : LegalModel (List Art7DecisionBasis) :=
  LegalModel.ofEntries
    (Reading.literal
      ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 7, "1"⟩,
       "国务院有关部门依据本法第四条至第六条规定作出的决定为最终决定。"⟩
      "第7条将最终决定效力明确限定于国务院有关部门依据本法第四条、第五条、第六条作出的决定。"
      "第8条处置决定与第11条第2款对境内主体处理决定不在第7条字面列举范围内；第15条参照适用是否传导终局效力另见双候选解释。")
    [("本法第四条至第六条规定", [.art4Listing, .art5ExtendedCountermeasure, .art6MeasureSelection])]

@[legal_model] def art7CoveredBasisMapping : LegalModel.EnumerationMapping art7CoveredBases :=
  art7CoveredBases.mapEntries
    [("本法第四条至第六条规定", [.art4Listing, .art5ExtendedCountermeasure, .art6MeasureSelection])]

/-- 第7条终局决定判定输入。 -/
@[legal_model] structure Art7FinalityCase where
  madeByRelevantStateCouncilDept : FactStatus
  basis : Art7DecisionBasis
  decidedPursuantToBasis : FactStatus
  deriving DecidableEq, Repr

/-- 第7条严格字面规则：须由国务院有关部门作出、确系依据所列条款且该条款属于第4、5、6条之一，方具第7条终局决定效力。 -/
@[legal_model] def art7FinalDecisionLiteral (c : Art7FinalityCase) : FactStatus :=
  let basisInArt4To6 : FactStatus :=
    match c.basis with
    | .art4Listing | .art5ExtendedCountermeasure | .art6MeasureSelection => .established
    | .art8Disposition | .art11Para2DomesticHandling | .art15ReferenceCountermeasure => .negated
  FactStatus.all [c.madeByRelevantStateCouncilDept, basisInArt4To6, c.decidedPursuantToBasis]

@[legal_model] def art7FinalityModel : LegalModel (Art7FinalityCase → FactStatus) :=
  art7CoveredBases.withExpected art7FinalDecisionLiteral
    "仅国务院有关部门依据本法第4、5、6条作出的决定直接满足第7条最终决定条件；第8条及第11条第2款决定不落入第7条字面终局范围。"
    "本规则不替代《对外关系法》第33条第3款项下决定的终局效力审查。"

theorem art7_finality_iff (c : Art7FinalityCase) :
    (art7FinalDecisionLiteral c = .established ↔
      c.madeByRelevantStateCouncilDept = .established ∧
      (c.basis = .art4Listing ∨ c.basis = .art5ExtendedCountermeasure ∨ c.basis = .art6MeasureSelection) ∧
      c.decidedPursuantToBasis = .established) ∧
    (art7FinalDecisionLiteral c = .negated ↔
      c.madeByRelevantStateCouncilDept = .negated ∨
      (c.basis = .art8Disposition ∨ c.basis = .art11Para2DomesticHandling ∨ c.basis = .art15ReferenceCountermeasure) ∨
      c.decidedPursuantToBasis = .negated) := by
  cases c with
  | mk dept b pur =>
    cases dept <;> cases b <;> cases pur <;> decide

/-- 显性边界定理：第8条暂停/变更/取消决定与第11条第2款境内不执行处理措施均不在第7条字面终局决定范围内；
对第4至6条依据而言，主体或依据核定未决时整体保持 `.undetermined`。 -/
theorem art7_excludes_art8_and_art11p2 (dept pur : FactStatus) :
    art7FinalDecisionLiteral ⟨dept, .art8Disposition, pur⟩ = .negated ∧
    art7FinalDecisionLiteral ⟨dept, .art11Para2DomesticHandling, pur⟩ = .negated ∧
    art7FinalDecisionLiteral ⟨.undetermined, .art4Listing, .established⟩ = .undetermined ∧
    art7FinalDecisionLiteral ⟨.established, .art6MeasureSelection, .undetermined⟩ = .undetermined := by
  cases dept <;> cases pur <;> decide

/-! ## 第9条与第10条：命令公布与反外国制裁工作协调机制 -/

/-- 第9条明列的四项反制清单与反制措施状态变动动作。 -/
@[legal_model, legal_action] inductive Art9LifecycleAction where
  | determine
  | suspend
  | change
  | cancel
  deriving DecidableEq, Repr

@[legal_model] def art9LifecycleActions : LegalModel (List Art9LifecycleAction) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 9, "1"⟩,
       "反制清单和反制措施的确定、暂停、变更或者取消，由外交部或者国务院其他有关部门发布命令予以公布。"⟩
      "第9条明列确定、暂停、变更、取消四项须发布命令予以公布的变动事项。"
      "配套《实施〈反外国制裁法〉的规定》第11条另规定通过官方网站等途径发布并及时更新。"
      (supporting :=
        [.companion
          ⟨⟨.pending "impl-anti-foreign-sanctions-2025" "实施《中华人民共和国反外国制裁法》的规定", "2025-03-23", .ordinary 11, "1"⟩,
           "国务院有关部门作出采取、暂停、变更或者取消有关反制措施决定的，应当通过其官方网站等途径发布并及时更新。"⟩
          "配套规定第11条细化官网公布与及时更新要求，不替代第9条发布命令公布形式。"]))
    [("确定", .determine), ("暂停", .suspend), ("变更", .change), ("取消", .cancel)]

@[legal_model] def art9LifecycleActionMapping :
    LegalModel.EnumerationMapping art9LifecycleActions :=
  art9LifecycleActions.mapAtoms
    [("确定", .determine), ("暂停", .suspend), ("变更", .change), ("取消", .cancel)]

@[legal_model] def art9LifecycleActionConcepts :
    LegalModel (Art9LifecycleAction → List Shared.ActionVocabulary.Action) :=
  art9LifecycleActions.withExpected
    (fun
      | .determine => [.decide]
      | .suspend => [.change]
      | .change => [.change]
      | .cancel => [.revoke])
    "将第9条确定、暂停、变更、取消四项反制清单与措施变动映射至共享动作概念。"
    "公布主体与发布命令形式要求由 art9PublicationCompliant 判定。"

/-- 第9条明列的公布机关类别。 -/
@[legal_model, legal_non_action] inductive Art9PublishingOrgan where
  | ministryOfForeignAffairs
  | otherRelevantStateCouncilDept
  | otherBody
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第9条未授权发布反制命令予以公布的其他机关或主体，用于检验越权公布反例"]
  Art9PublishingOrgan.otherBody

@[legal_model] def art9PublishingOrgans : LegalModel (List Art9PublishingOrgan) :=
  LegalModel.ofAtoms
    (Reading.literal
      art9LifecycleActions.reading.source
      "第9条将公布权限限定于外交部或者国务院其他有关部门。"
      "地方政府或非国务院部门不得以本条名义发布反制公布命令。")
    [("外交部", .ministryOfForeignAffairs), ("国务院其他有关部门", .otherRelevantStateCouncilDept)]

@[legal_model] def art9PublishingOrganMapping :
    LegalModel.EnumerationMapping art9PublishingOrgans :=
  art9PublishingOrgans.mapAtoms
    [("外交部", .ministryOfForeignAffairs), ("国务院其他有关部门", .otherRelevantStateCouncilDept)]

/-- 第9条公布合规审查输入。 -/
@[legal_model] structure Art9PublicationFacts where
  action : Art9LifecycleAction
  organ : Art9PublishingOrgan
  issuedByOrderAndPublished : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：确定、暂停、变更或取消反制清单和反制措施，须由外交部或国务院其他有关部门发布命令予以公布。 -/
@[legal_model] def art9PublicationCompliant (f : Art9PublicationFacts) : FactStatus :=
  let _ := f.action
  let organOk : FactStatus :=
    match f.organ with
    | .ministryOfForeignAffairs | .otherRelevantStateCouncilDept => .established
    | .otherBody => .negated
  organOk.and f.issuedByOrderAndPublished

@[legal_model] def art9PublicationModel : LegalModel (Art9PublicationFacts → FactStatus) :=
  art9LifecycleActions.withExpected art9PublicationCompliant
    "第9条全部四类清单与措施变动均须由外交部或国务院其他有关部门以发布命令方式公布。"
    "不判断内部报批与涉密信息脱敏流程。"

theorem art9_publication_iff (f : Art9PublicationFacts) :
    (art9PublicationCompliant f = .established ↔
      (f.organ = .ministryOfForeignAffairs ∨ f.organ = .otherRelevantStateCouncilDept) ∧
      f.issuedByOrderAndPublished = .established) ∧
    (art9PublicationCompliant f = .negated ↔
      f.organ = .otherBody ∨ f.issuedByOrderAndPublished = .negated) := by
  cases f with
  | mk act org pub =>
    cases act <;> cases org <;> cases pub <;> decide

/-- 第10条协调机制与部门协同分工核对输入。 -/
@[legal_model] structure Art10CoordinationFacts where
  coordinationMechanismEstablished : FactStatus
  interDepartmentCoordinationAndSharing : FactStatus
  withinOwnDutyAndTaskDivision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10CoordinationCompliant (f : Art10CoordinationFacts) : FactStatus :=
  FactStatus.all
    [f.coordinationMechanismEstablished, f.interDepartmentCoordinationAndSharing, f.withinOwnDutyAndTaskDivision]

@[legal_model] def art10Model : LegalModel (Art10CoordinationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 10, "1"⟩,
     "国家设立反外国制裁工作协调机制，负责统筹协调相关工作。"⟩
    "第10条要求设立国家反外国制裁工作协调机制，且国务院有关部门加强协同配合和信息共享，按各自职责和任务分工确定和实施有关反制措施。"
    "配套规定第10、12条另明确外交、商务、发改、司法行政等部门分工与部门间通报实施机制。"
    art10CoordinationCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 10, "2"⟩,
        "国务院有关部门应当加强协同配合和信息共享，按照各自职责和任务分工确定和实施有关反制措施。"⟩
        "第10条第2款规定部门协同配合、信息共享与按分工确定实施反制措施。",
       .companion
        ⟨⟨.pending "impl-anti-foreign-sanctions-2025" "实施《中华人民共和国反外国制裁法》的规定", "2025-03-23", .ordinary 10, "1"⟩,
         "国务院外交、商务、发展改革、司法行政等部门按照各自职责和任务分工，负责承担反外国制裁工作协调机制相关工作。国务院有关部门加强对反制措施确定和实施的协同配合和信息共享。"⟩
        "配套规定第10条具体列明承担协调机制工作的代表部门。"])
    (externalFacts := ["协调机制运作状态、部门协同信息共享情况及是否处于法定职责和任务分工内。"])

theorem art10_coordination_iff (f : Art10CoordinationFacts) :
    (art10CoordinationCompliant f = .established ↔
      f.coordinationMechanismEstablished = .established ∧
      f.interDepartmentCoordinationAndSharing = .established ∧
      f.withinOwnDutyAndTaskDivision = .established) ∧
    (art10CoordinationCompliant f = .negated ↔
      f.coordinationMechanismEstablished = .negated ∨
      f.interDepartmentCoordinationAndSharing = .negated ∨
      f.withinOwnDutyAndTaskDivision = .negated) := by
  constructor
  · simp only [art10CoordinationCompliant, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art10CoordinationCompliant, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第13条：其他规范规定必要反制措施的层级红线 -/

/-- 第13条明列的可规定其他必要反制措施的三类中央规范层级。 -/
@[legal_model, legal_non_action] inductive Art13NormTier where
  | nationalLaw
  | administrativeRegulation
  | departmentalRule
  | localOrLowerNorm
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第13条未授权的地方性法规、地方政府规章或其他规范性文件，用于检验层级红线"]
  Art13NormTier.localOrLowerNorm

@[legal_model] def art13NormTiers : LegalModel (List Art13NormTier) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 13, "1"⟩,
       "对于危害我国主权、安全、发展利益的行为，除本法规定外，有关法律、行政法规、部门规章可以规定采取其他必要的反制措施。"⟩
      "第13条将创设本法之外其他必要反制措施的规范层级限定于法律、行政法规与部门规章三类。"
      "地方性法规与地方政府规章不在本条明列授权范围内。")
    [("法律", .nationalLaw), ("行政法规", .administrativeRegulation), ("部门规章", .departmentalRule)]

@[legal_model] def art13NormTierMapping : LegalModel.EnumerationMapping art13NormTiers :=
  art13NormTiers.mapAtoms
    [("法律", .nationalLaw), ("行政法规", .administrativeRegulation), ("部门规章", .departmentalRule)]

/-- 第13条补充反制措施合法性审查输入。 -/
@[legal_model] structure Art13SavingFacts where
  endangersCoreNationalInterests : FactStatus
  normTier : Art13NormTier
  measureIsNecessary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13OtherMeasureAuthorized (f : Art13SavingFacts) : FactStatus :=
  let tierOk : FactStatus :=
    match f.normTier with
    | .nationalLaw | .administrativeRegulation | .departmentalRule => .established
    | .localOrLowerNorm => .negated
  FactStatus.all [f.endangersCoreNationalInterests, tierOk, f.measureIsNecessary]

@[legal_model] def art13Model : LegalModel (Art13SavingFacts → FactStatus) :=
  art13NormTiers.withExpected art13OtherMeasureAuthorized
    "仅法律、行政法规和部门规章可在危害国家主权、安全、发展利益情形下规定其他必要反制措施；地方规范无本条授权。"
    "部门规章制定仍须遵守《立法法》第91条关于权限依据的一般边界。"

theorem art13_local_norm_barred (harm nec : FactStatus) :
    art13OtherMeasureAuthorized ⟨harm, .localOrLowerNorm, nec⟩ = .negated := by
  cases harm <;> cases nec <;> decide

theorem art13_authorized_iff (f : Art13SavingFacts) :
    (art13OtherMeasureAuthorized f = .established ↔
      f.endangersCoreNationalInterests = .established ∧
      f.normTier ≠ .localOrLowerNorm ∧
      f.measureIsNecessary = .established) ∧
    (art13OtherMeasureAuthorized f = .negated ↔
      f.endangersCoreNationalInterests = .negated ∨
      f.normTier = .localOrLowerNorm ∨
      f.measureIsNecessary = .negated) := by
  cases f with
  | mk harm tier nec =>
    cases harm <;> cases tier <;> cases nec <;> decide

/-! ## 第14条：不执行、不配合实施反制措施的法律责任（与第11条第1款属地张力双候选解释） -/

/-- 第14条“任何组织和个人不执行、不配合实施反制措施”与第11条第1款“我国境内的组织和个人应当执行”
的两种待法学复核解释路径：
- `literalUniversal`：严格按第14条字面，“任何组织和个人”不以位于我国境内为前提，且“不配合实施”构成与“不执行”并列的独立追责事由；
- `systematicTerritorialAnchor`：将第14条责任主体体系锚定于第11条第1款“我国境内的组织和个人”。 -/
@[legal_auxiliary "用于并列对照第14条“任何组织和个人”与第11条第1款“我国境内的组织和个人”属地范围张力的两种法学读法"]
inductive Art14ScopeReading where
  | literalUniversal
  | systematicTerritorialAnchor
  deriving DecidableEq, Repr

/-- 第14条追责事实输入。 -/
@[legal_model] structure Art14LiabilityFacts where
  countermeasureInForce : FactStatus
  actorInChinaTerritory : FactStatus
  failedToExecute : FactStatus
  failedToCooperateInImplementation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14LiabilityTriggered (r : Art14ScopeReading) (f : Art14LiabilityFacts) :
    FactStatus :=
  let breach := f.failedToExecute.or f.failedToCooperateInImplementation
  match r with
  | .literalUniversal => f.countermeasureInForce.and breach
  | .systematicTerritorialAnchor =>
      FactStatus.all [f.countermeasureInForce, f.actorInChinaTerritory, breach]

@[legal_model] def art14Model :
    LegalModel (Art14ScopeReading → Art14LiabilityFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 14, "1"⟩,
     "任何组织和个人不执行、不配合实施反制措施的，依法追究法律责任。"⟩
    "第14条字面面向“任何组织和个人”且涵盖“不执行”与“不配合实施”两种行为；与第11条第1款“我国境内的组织和个人应当执行”之间存在属地范围张力，并列保留字面普遍读法与体系属地读法。"
    "配套规定第13条细化对不依法执行反制措施者的责令改正与限制禁止措施，但亦未写明“我国境内”字样；具体域外执法管辖留交法学复核。"
    art14LiabilityTriggered
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 11, "1"⟩,
        "我国境内的组织和个人应当执行国务院有关部门采取的反制措施。"⟩
        "第11条第1款将执行反制措施的正面义务主体限定为“我国境内的组织和个人”。",
       .companion
        ⟨⟨.pending "impl-anti-foreign-sanctions-2025" "实施《中华人民共和国反外国制裁法》的规定", "2025-03-23", .ordinary 13, "1"⟩,
         "国务院有关部门对不依法执行反制措施的，有权责令改正，禁止或者限制其从事政府采购、招标投标以及有关货物、技术的进出口或者国际服务贸易等活动，禁止或者限制其从境外接收或者向境外提供数据、个人信息，禁止或者限制其出境、在我国境内停留居留等。"⟩
        "配套规定第13条列举不依法执行反制措施的处理手段。"])
    (externalFacts := ["反制措施是否已生效、行为人是否位于我国境内、是否不执行或不配合实施。"])

/-- 第14条双候选解释登记（均标为 `.unverified`）。 -/
@[legal_model] def art14ScopeCandidate (r : Art14ScopeReading) :
    Interpretation.Candidate Art14LiabilityFacts where
  id := match r with
    | .literalUniversal => "anti_foreign_sanctions.art14.literalUniversal"
    | .systematicTerritorialAnchor => "anti_foreign_sanctions.art14.systematicTerritorialAnchor"
  provisionId := "cn_02_048#14.1"
  methods := match r with
    | .literalUniversal => [.literal]
    | .systematicTerritorialAnchor => [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《反外国制裁法》第14条与第11条第1款属地范围对照（待法学复核）"
    scopeNote := "检验境外组织或个人不执行或不配合实施我国反制措施时两读法的分歧"
  }
  status := .unverified
  applies := fun f => f.countermeasureInForce = .established
  holds := fun f => art14LiabilityTriggered r f = .established

@[legal_model] def art14CandidateModel :
    LegalModel (Art14ScopeReading → Interpretation.Candidate Art14LiabilityFacts) :=
  art14Model.withExpected art14ScopeCandidate
    "将第14条字面普遍读法与第11条第1款体系属地读法并列登记为未核验候选解释。"
    "不预设任一口径为有权解释。"

/-- 全分支与精确分歧域刻画定理：完整刻画第14条两种读法的充要条件、体系属地读法在属地未决时保持
`.undetermined`，并证明两读法结论一致，当且仅当不存在“反制措施生效且存在不执行或不配合行为，但行为人并非明确位于我国境内”的情形。 -/
theorem art14_full_iff_and_exact_disagreement (f : Art14LiabilityFacts) :
    (art14LiabilityTriggered .literalUniversal f = .established ↔
      f.countermeasureInForce = .established ∧
      (f.failedToExecute = .established ∨ f.failedToCooperateInImplementation = .established)) ∧
    (art14LiabilityTriggered .literalUniversal f = .negated ↔
      f.countermeasureInForce = .negated ∨
      (f.failedToExecute = .negated ∧ f.failedToCooperateInImplementation = .negated)) ∧
    (art14LiabilityTriggered .systematicTerritorialAnchor f = .established ↔
      f.countermeasureInForce = .established ∧
      f.actorInChinaTerritory = .established ∧
      (f.failedToExecute = .established ∨ f.failedToCooperateInImplementation = .established)) ∧
    (art14LiabilityTriggered .systematicTerritorialAnchor f = .negated ↔
      f.countermeasureInForce = .negated ∨
      f.actorInChinaTerritory = .negated ∨
      (f.failedToExecute = .negated ∧ f.failedToCooperateInImplementation = .negated)) ∧
    ((art14LiabilityTriggered .literalUniversal f = .established ↔
      art14LiabilityTriggered .systematicTerritorialAnchor f = .established) ↔
      ¬ (f.countermeasureInForce = .established ∧
         (f.failedToExecute = .established ∨ f.failedToCooperateInImplementation = .established) ∧
         f.actorInChinaTerritory ≠ .established)) := by
  cases f with
  | mk inf terr failExec failCoop =>
    cases inf <;> cases terr <;> cases failExec <;> cases failCoop <;> decide

/-- 非空真分歧定理：境外主体（`actorInChinaTerritory = .negated`）不配合实施已生效反制措施时，
第14条字面普遍读法与体系属地读法给出相反结论。 -/
theorem art14_territorial_reading_disagree :
    Interpretation.DisagreeOn
      (fun f : Art14LiabilityFacts => f.countermeasureInForce = .established)
      (art14ScopeCandidate .literalUniversal).holds
      (art14ScopeCandidate .systematicTerritorialAnchor).holds := by
  refine ⟨⟨.established, .negated, .negated, .established⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [art14ScopeCandidate, art14LiabilityTriggered, FactStatus.and, FactStatus.or]
  · simp [art14ScopeCandidate, art14LiabilityTriggered, FactStatus.all, FactStatus.and, FactStatus.or]

/-! ## 第15条：危害核心利益行为的参照适用及第7条终局性传导分歧 -/

/-- 第15条明列的三类外国行为主体。 -/
@[legal_model, legal_non_action] inductive Art15ForeignActor where
  | foreignState
  | foreignOrganization
  | foreignIndividual
  deriving DecidableEq, Repr

@[legal_model] def art15ForeignActors : LegalModel (List Art15ForeignActor) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 15, "1"⟩,
       "对于外国国家、组织或者个人实施、协助、支持危害我国主权、安全、发展利益的行为，需要采取必要反制措施的，参照本法有关规定执行。"⟩
      "第15条明列外国国家、组织、个人三类外国行为主体。"
      "区别于第3条第2款以“外国国家”采取歧视性限制措施为前提，第15条直接涵盖外国组织与外国个人。")
    [("外国国家", .foreignState), ("组织", .foreignOrganization), ("个人", .foreignIndividual)]

@[legal_model] def art15ForeignActorMapping : LegalModel.EnumerationMapping art15ForeignActors :=
  art15ForeignActors.mapAtoms
    [("外国国家", .foreignState), ("组织", .foreignOrganization), ("个人", .foreignIndividual)]

/-- 第15条明列的三种参与方式：实施、协助、支持。 -/
@[legal_model, legal_action] inductive Art15ConductMode where
  | commit
  | assist
  | support
  deriving DecidableEq, Repr

@[legal_model] def art15ConductModes : LegalModel (List Art15ConductMode) :=
  LegalModel.ofAtoms
    (Reading.literal
      art15ForeignActors.reading.source
      "第15条明列实施、协助、支持三种危害行为参与方式。"
      "三者具备其一即满足行为方式要件。")
    [("实施", .commit), ("协助", .assist), ("支持", .support)]

@[legal_model] def art15ConductModeMapping : LegalModel.EnumerationMapping art15ConductModes :=
  art15ConductModes.mapAtoms [("实施", .commit), ("协助", .assist), ("支持", .support)]

@[legal_model] def art15ConductModeConcepts :
    LegalModel (Art15ConductMode → List Shared.ActionVocabulary.Action) :=
  art15ConductModes.withExpected
    (fun
      | .commit => [.implement]
      | .assist => [.assist]
      | .support => [.assist])
    "将第15条实施、协助、支持映射至共享动作概念。"
    "具体触发要件由 art15Evaluate 判定。"

/-- 第15条“参照本法有关规定执行”是否自动适用第7条终局效力的两种未核验候选读法。 -/
@[legal_auxiliary "用于并列对照第15条“参照本法有关规定执行”是否包含第7条终局决定效力的两种法学读法"]
inductive Art15FinalityReading where
  | referenceIncludesArt7Finality
  | strictArt7OnlyArt4To6
  deriving DecidableEq, Repr

/-- 第7条与第15条终局决定范围对照规则：对任意 `Art7FinalityCase`，
- `strictArt7OnlyArt4To6` 严格按第7条字面仅覆盖第4、5、6条；
- `referenceIncludesArt7Finality` 将第15条参照执行决定与第4至6条一并纳入终局范围，同时仍排除第8条与第11条第2款。
两种读法在适用域上均非恒真亦非恒假。 -/
@[legal_model] def art7Art15Finality (r : Art15FinalityReading) (c : Art7FinalityCase) : FactStatus :=
  match r with
  | .strictArt7OnlyArt4To6 => art7FinalDecisionLiteral c
  | .referenceIncludesArt7Finality =>
      let basisInScope : FactStatus :=
        match c.basis with
        | .art4Listing | .art5ExtendedCountermeasure | .art6MeasureSelection
        | .art15ReferenceCountermeasure => .established
        | .art8Disposition | .art11Para2DomesticHandling => .negated
      FactStatus.all [c.madeByRelevantStateCouncilDept, basisInScope, c.decidedPursuantToBasis]

/-- 第15条参照适用与终局性审查输入。 -/
@[legal_model] structure Art15Facts where
  actor : Art15ForeignActor
  conductMode : Art15ConductMode
  conductEstablished : FactStatus
  endangersSovereignty : FactStatus
  endangersSecurity : FactStatus
  endangersDevelopmentInterest : FactStatus
  necessaryCountermeasureNeeded : FactStatus
  decidedByRelevantStateCouncilDept : FactStatus
  deriving DecidableEq, Repr

/-- 第15条触发输出：分别返回参照采取反制措施资格与在给定读法下是否具备第7条终局决定效力。 -/
@[legal_model] structure Art15Outcome where
  referenceCountermeasureEligible : FactStatus
  carriesArt7Finality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15Evaluate (r : Art15FinalityReading) (f : Art15Facts) : Art15Outcome :=
  let _ := (f.actor, f.conductMode)
  let harmAny := f.endangersSovereignty.or (f.endangersSecurity.or f.endangersDevelopmentInterest)
  let eligible := FactStatus.all [f.conductEstablished, harmAny, f.necessaryCountermeasureNeeded]
  let finality :=
    art7Art15Finality r ⟨f.decidedByRelevantStateCouncilDept, .art15ReferenceCountermeasure, eligible⟩
  { referenceCountermeasureEligible := eligible
    carriesArt7Finality := finality }

@[legal_model] def art7Art15FinalityModel :
    LegalModel (Art15FinalityReading → Art7FinalityCase → FactStatus) :=
  art7CoveredBases.withExpected art7Art15Finality
    "并列刻画第7条字面限于第4至6条与第15条参照执行纳入终局效力两种口径；两种口径对第4至6条均成立、对第8条及第11条第2款均否定，仅在第15条参照决定上分歧。"
    "两项口径均标为未核验候选，留交法学专家复核。"

@[legal_model] def art15Model :
    LegalModel (Art15FinalityReading → Art15Facts → Art15Outcome) :=
  LegalModel.literal
    art15ForeignActors.reading.source
    "第15条对外国国家、组织或个人实施、协助、支持危害我国主权、安全、发展利益且需采取必要反制措施的行为规定参照本法有关规定执行；第7条终局效力是否随“参照执行”自动传导存在字面限定与体系参照两种读法。"
    "配套规定第3条与第19条明确将第15条及涉诉危害行为纳入国务院有关部门列单反制范围，但未明文重申第7条终局效力，故将两种读法并列留交法学复核。"
    art15Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related art7CoveredBases.reading.source "第7条字面限定终局决定范围为“本法第四条至第六条规定”。",
       .companion
        ⟨⟨.pending "impl-anti-foreign-sanctions-2025" "实施《中华人民共和国反外国制裁法》的规定", "2025-03-23", .ordinary 3, "1"⟩,
         "或者外国国家、组织、个人实施、协助、支持危害我国主权、安全、发展利益的行为的，国务院有关部门根据反外国制裁法和本规定，有权决定将有关组织、个人及与其相关的组织、个人列入反制清单、采取反制措施。"⟩
        "配套规定第3条衔接第15条与列单措施决定。",
       .companion
        ⟨⟨.pending "impl-anti-foreign-sanctions-2025" "实施《中华人民共和国反外国制裁法》的规定", "2025-03-23", .ordinary 19, "1"⟩,
         "外国国家、组织或者个人通过推动、实施诉讼等手段危害我国主权、安全、发展利益的，国务院有关部门有权决定将参与诉讼和判决执行等活动的上述主体及与其相关的组织、个人列入反制清单，采取限制入境，查封、扣押、冻结在我国境内的财产，禁止或者限制与其进行有关交易、合作等反制措施，并保留采取强制执行财产以及其他更严厉反制措施的权利。"⟩
        "配套规定第19条列举通过推动实施诉讼危害核心利益的典型参照情形。"])
    (externalFacts := ["外国主体身份、实施/协助/支持行为事实、危害核心利益事实、采取反制措施必要性及作出决定机关。"])

/-- 第7条与第15条终局决定范围双候选解释（均标为 `.unverified`，在共同适用域 `Art7FinalityCase` 上两候选均非恒真亦非恒假）。 -/
@[legal_model] def art15FinalityCandidate (r : Art15FinalityReading) :
    Interpretation.Candidate Art7FinalityCase where
  id := match r with
    | .referenceIncludesArt7Finality => "anti_foreign_sanctions.art15.referenceIncludesArt7Finality"
    | .strictArt7OnlyArt4To6 => "anti_foreign_sanctions.art15.strictArt7OnlyArt4To6"
  provisionId := "cn_02_048#15.1"
  methods := match r with
    | .referenceIncludesArt7Finality => [.systematic, .purposive]
    | .strictArt7OnlyArt4To6 => [.literal]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《反外国制裁法》第15条“参照本法有关规定执行”与第7条终局效力衔接对照（待法学复核）"
    scopeNote := "在国务院有关部门依法作出决定全集上对照两读法：第4至6条一致成立、第8条与第11条第2款一致否定、仅第15条参照决定分歧"
  }
  status := .unverified
  applies := fun c =>
    c.madeByRelevantStateCouncilDept = .established ∧ c.decidedPursuantToBasis = .established
  holds := fun c => art7Art15Finality r c = .established

@[legal_model] def art15CandidateModel :
    LegalModel (Art15FinalityReading → Interpretation.Candidate Art7FinalityCase) :=
  art15Model.withExpected art15FinalityCandidate
    "并列登记第7条与第15条终局决定范围的两种未核验候选解释（在适用域上均非恒真亦非恒假）。"
    "不预断最终法学或司法审查口径。"

/-- 第7/15条双候选全分支、非恒真与精确分歧域定理：两读法在第4至6条上均成立、在第8条及第11条第2款上均否定，
且在适用域内产生分歧当且仅当决定依据为第15条参照执行；同时刻画三态 `= .established` 与 `= .negated`。 -/
theorem art7_art15_candidate_exact_disagreement (c : Art7FinalityCase) :
    (art7Art15Finality .referenceIncludesArt7Finality c = .established ↔
      c.madeByRelevantStateCouncilDept = .established ∧
      (c.basis = .art4Listing ∨ c.basis = .art5ExtendedCountermeasure ∨
       c.basis = .art6MeasureSelection ∨ c.basis = .art15ReferenceCountermeasure) ∧
      c.decidedPursuantToBasis = .established) ∧
    (art7Art15Finality .referenceIncludesArt7Finality c = .negated ↔
      c.madeByRelevantStateCouncilDept = .negated ∨
      (c.basis = .art8Disposition ∨ c.basis = .art11Para2DomesticHandling) ∨
      c.decidedPursuantToBasis = .negated) ∧
    ((c.madeByRelevantStateCouncilDept = .established ∧ c.decidedPursuantToBasis = .established) →
      ((art7Art15Finality .referenceIncludesArt7Finality c = .established ↔
        art7Art15Finality .strictArt7OnlyArt4To6 c = .established) ↔
        c.basis ≠ .art15ReferenceCountermeasure)) := by
  cases c with
  | mk dept b pur =>
    cases dept <;> cases b <;> cases pur <;> decide

/-- 全输出与三态刻画定理：完整刻画第15条两项输出字段的 `= .established` 与 `= .negated` 充要条件。 -/
theorem art15_full_outcome_and_exact_disagreement (f : Art15Facts) :
    ((art15Evaluate .referenceIncludesArt7Finality f).referenceCountermeasureEligible = .established ↔
      f.conductEstablished = .established ∧
      (f.endangersSovereignty = .established ∨ f.endangersSecurity = .established ∨
       f.endangersDevelopmentInterest = .established) ∧
      f.necessaryCountermeasureNeeded = .established) ∧
    ((art15Evaluate .referenceIncludesArt7Finality f).referenceCountermeasureEligible = .negated ↔
      f.conductEstablished = .negated ∨
      (f.endangersSovereignty = .negated ∧ f.endangersSecurity = .negated ∧
       f.endangersDevelopmentInterest = .negated) ∨
      f.necessaryCountermeasureNeeded = .negated) ∧
    ((art15Evaluate .strictArt7OnlyArt4To6 f).referenceCountermeasureEligible =
      (art15Evaluate .referenceIncludesArt7Finality f).referenceCountermeasureEligible) ∧
    ((art15Evaluate .referenceIncludesArt7Finality f).carriesArt7Finality = .established ↔
      (art15Evaluate .referenceIncludesArt7Finality f).referenceCountermeasureEligible = .established ∧
      f.decidedByRelevantStateCouncilDept = .established) ∧
    ((art15Evaluate .referenceIncludesArt7Finality f).carriesArt7Finality = .negated ↔
      (art15Evaluate .referenceIncludesArt7Finality f).referenceCountermeasureEligible = .negated ∨
      f.decidedByRelevantStateCouncilDept = .negated) ∧
    ((art15Evaluate .strictArt7OnlyArt4To6 f).carriesArt7Finality = .negated) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · unfold art15Evaluate
    simp only
    cases f.conductEstablished <;> cases f.endangersSovereignty <;>
      cases f.endangersSecurity <;> cases f.endangersDevelopmentInterest <;>
      cases f.necessaryCountermeasureNeeded <;> decide
  · unfold art15Evaluate
    simp only
    cases f.conductEstablished <;> cases f.endangersSovereignty <;>
      cases f.endangersSecurity <;> cases f.endangersDevelopmentInterest <;>
      cases f.necessaryCountermeasureNeeded <;> decide
  · unfold art15Evaluate art7Art15Finality
    simp only
    cases (FactStatus.all
      [f.conductEstablished,
       f.endangersSovereignty.or (f.endangersSecurity.or f.endangersDevelopmentInterest),
       f.necessaryCountermeasureNeeded]) <;>
      cases f.decidedByRelevantStateCouncilDept <;> decide
  · unfold art15Evaluate art7Art15Finality
    simp only
    cases (FactStatus.all
      [f.conductEstablished,
       f.endangersSovereignty.or (f.endangersSecurity.or f.endangersDevelopmentInterest),
       f.necessaryCountermeasureNeeded]) <;>
      cases f.decidedByRelevantStateCouncilDept <;> decide
  · unfold art15Evaluate art7Art15Finality art7FinalDecisionLiteral
    simp only
    cases (FactStatus.all
      [f.conductEstablished,
       f.endangersSovereignty.or (f.endangersSecurity.or f.endangersDevelopmentInterest),
       f.necessaryCountermeasureNeeded]) <;>
      cases f.decidedByRelevantStateCouncilDept <;> decide

/-- 非空真分歧定理（且证成两候选均非恒真非恒假）：在第4条上均成立、在第8条上均否定、在第15条参照决定上分歧。 -/
theorem art15_finality_reading_disagree :
    ((art15FinalityCandidate .referenceIncludesArt7Finality).holds ⟨.established, .art4Listing, .established⟩ ∧
     (art15FinalityCandidate .strictArt7OnlyArt4To6).holds ⟨.established, .art4Listing, .established⟩) ∧
    (¬ (art15FinalityCandidate .referenceIncludesArt7Finality).holds ⟨.established, .art8Disposition, .established⟩ ∧
     ¬ (art15FinalityCandidate .strictArt7OnlyArt4To6).holds ⟨.established, .art8Disposition, .established⟩) ∧
    Interpretation.DisagreeOn
      (fun c : Art7FinalityCase =>
        c.madeByRelevantStateCouncilDept = .established ∧ c.decidedPursuantToBasis = .established)
      (art15FinalityCandidate .referenceIncludesArt7Finality).holds
      (art15FinalityCandidate .strictArt7OnlyArt4To6).holds := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨⟨.established, .art15ReferenceCountermeasure, .established⟩, ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩⟩
  · simp [art15FinalityCandidate, art7Art15Finality, FactStatus.all, FactStatus.and]
  · simp [art15FinalityCandidate, art7Art15Finality, art7FinalDecisionLiteral, FactStatus.all, FactStatus.and]
  · simp [art15FinalityCandidate, art7Art15Finality, FactStatus.all, FactStatus.and]
  · simp [art15FinalityCandidate, art7Art15Finality, art7FinalDecisionLiteral, FactStatus.all, FactStatus.and]
  · simp [art15FinalityCandidate, art7Art15Finality, FactStatus.all, FactStatus.and]
  · simp [art15FinalityCandidate, art7Art15Finality, art7FinalDecisionLiteral, FactStatus.all, FactStatus.and]

/-! ## 第16条：施行日期精确公历边界 -/

/-- 第16条规定的公布兼施行日期（2021年6月10日）。 -/
@[legal_model] def antiForeignSanctionsEffectiveYmd : Ymd :=
  ⟨2021, 6, 10⟩

/-- 第16条施行时间边界判定（`CnLaw.Kernel.TimePeriod.Ymd` 精确公历，非法日期返回 `.undetermined`）。 -/
@[legal_model] def art16InForceOn (queryDate : Ymd) : FactStatus :=
  if !queryDate.valid then .undetermined
  else FactStatus.ofBool (antiForeignSanctionsEffectiveYmd.le queryDate)

@[legal_model] def art16Model : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_048", "2021-06-10", .ordinary 16, "1"⟩,
     "本法自公布之日起施行。"⟩
    "本法于2021年6月10日通过并同日公布，自公布之日起即行生效（零缓冲期）；非法公历日期返回未决。"
    "仅表达本法生效起算日期，不推定对2021年6月10日前既成行为的溯及力。"
    art16InForceOn
    (assumptions := ["公布日期核对为2021年6月10日（中华人民共和国主席令第九十号）。"])
    (externalFacts := ["待审查涉外行为或决定作出的实际公历日期。"])

theorem art16_in_force_full_characterization (d : Ymd) :
    (art16InForceOn d = .established ↔ d.valid = true ∧ antiForeignSanctionsEffectiveYmd.le d = true) ∧
    (art16InForceOn d = .negated ↔ d.valid = true ∧ antiForeignSanctionsEffectiveYmd.le d = false) ∧
    (art16InForceOn d = .undetermined ↔ d.valid = false) := by
  unfold art16InForceOn
  cases d.valid <;> cases antiForeignSanctionsEffectiveYmd.le d <;> decide

theorem art16_effective_boundary :
    art16InForceOn ⟨2021, 6, 9⟩ = .negated ∧
    art16InForceOn ⟨2021, 6, 10⟩ = .established ∧
    art16InForceOn ⟨2021, 2, 29⟩ = .undetermined := by
  decide

/-! ## 匿名边界与三态回归 -/

example :
    art14LiabilityTriggered .literalUniversal ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art14LiabilityTriggered .systematicTerritorialAnchor ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art14LiabilityTriggered .systematicTerritorialAnchor ⟨.established, .undetermined, .negated, .established⟩ = .undetermined := by
  decide

example :
    (art15Evaluate .referenceIncludesArt7Finality
      ⟨.foreignIndividual, .assist, .established, .undetermined, .negated, .negated, .established, .established⟩).referenceCountermeasureEligible = .undetermined := by
  decide

/-! ## 逐条原文—规则机器核验（NormVerify）完整原文映射 -/

/-- 第 1 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt1P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt1P1Scope : LegalModel (List NVArt1P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 1) "1" "为了维护国家主权、安全、发展利益，保护我国公民、组织的合法权益，根据宪法，制定本法。")
    "第 1 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 1 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt1P1Mapping : LegalModel.EnumerationMapping nvArt1P1Scope :=
  nvArt1P1Scope.mapSingle "为了维护国家主权、安全、发展利益，保护我国公民、组织的合法权益，根据宪法，制定本法。"

/-- 第 2 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt2P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt2P1Scope : LegalModel (List NVArt2P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 2) "1" "中华人民共和国坚持独立自主的和平外交政策，坚持互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则，维护以联合国为核心的国际体系和以国际法为基础的国际秩序，发展同世界各国的友好合作，推动构建人类命运共同体。")
    "第 2 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 2 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt2P1Mapping : LegalModel.EnumerationMapping nvArt2P1Scope :=
  nvArt2P1Scope.mapSingle "中华人民共和国坚持独立自主的和平外交政策，坚持互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则，维护以联合国为核心的国际体系和以国际法为基础的国际秩序，发展同世界各国的友好合作，推动构建人类命运共同体。"

/-- 第 7 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt7P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt7P1Scope : LegalModel (List NVArt7P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 7) "1" "国务院有关部门依据本法第四条至第六条规定作出的决定为最终决定。")
    "第 7 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 7 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt7P1Mapping : LegalModel.EnumerationMapping nvArt7P1Scope :=
  nvArt7P1Scope.mapSingle "国务院有关部门依据本法第四条至第六条规定作出的决定为最终决定。"

/-- 第 9 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt9P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt9P1Scope : LegalModel (List NVArt9P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 9) "1" "反制清单和反制措施的确定、暂停、变更或者取消，由外交部或者国务院其他有关部门发布命令予以公布。")
    "第 9 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 9 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt9P1Mapping : LegalModel.EnumerationMapping nvArt9P1Scope :=
  nvArt9P1Scope.mapSingle "反制清单和反制措施的确定、暂停、变更或者取消，由外交部或者国务院其他有关部门发布命令予以公布。"

/-- 第 10 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt10P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt10P1Scope : LegalModel (List NVArt10P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 10) "1" "国家设立反外国制裁工作协调机制，负责统筹协调相关工作。")
    "第 10 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 10 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt10P1Mapping : LegalModel.EnumerationMapping nvArt10P1Scope :=
  nvArt10P1Scope.mapSingle "国家设立反外国制裁工作协调机制，负责统筹协调相关工作。"

/-- 第 10 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt10P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt10P2Scope : LegalModel (List NVArt10P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 10) "2" "国务院有关部门应当加强协同配合和信息共享，按照各自职责和任务分工确定和实施有关反制措施。")
    "第 10 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 10 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt10P2Mapping : LegalModel.EnumerationMapping nvArt10P2Scope :=
  nvArt10P2Scope.mapSingle "国务院有关部门应当加强协同配合和信息共享，按照各自职责和任务分工确定和实施有关反制措施。"

/-- 第 13 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt13P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt13P1Scope : LegalModel (List NVArt13P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 13) "1" "对于危害我国主权、安全、发展利益的行为，除本法规定外，有关法律、行政法规、部门规章可以规定采取其他必要的反制措施。")
    "第 13 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 13 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt13P1Mapping : LegalModel.EnumerationMapping nvArt13P1Scope :=
  nvArt13P1Scope.mapSingle "对于危害我国主权、安全、发展利益的行为，除本法规定外，有关法律、行政法规、部门规章可以规定采取其他必要的反制措施。"

/-- 第 14 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt14P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt14P1Scope : LegalModel (List NVArt14P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 14) "1" "任何组织和个人不执行、不配合实施反制措施的，依法追究法律责任。")
    "第 14 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 14 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt14P1Mapping : LegalModel.EnumerationMapping nvArt14P1Scope :=
  nvArt14P1Scope.mapSingle "任何组织和个人不执行、不配合实施反制措施的，依法追究法律责任。"

/-- 第 15 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt15P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt15P1Scope : LegalModel (List NVArt15P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 15) "1" "对于外国国家、组织或者个人实施、协助、支持危害我国主权、安全、发展利益的行为，需要采取必要反制措施的，参照本法有关规定执行。")
    "第 15 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 15 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt15P1Mapping : LegalModel.EnumerationMapping nvArt15P1Scope :=
  nvArt15P1Scope.mapSingle "对于外国国家、组织或者个人实施、协助、支持危害我国主权、安全、发展利益的行为，需要采取必要反制措施的，参照本法有关规定执行。"

/-- 第 16 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt16P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt16P1Scope : LegalModel (List NVArt16P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_048", "2021-06-10"⟩ (.ordinary 16) "1" "本法自公布之日起施行。")
    "第 16 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 16 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt16P1Mapping : LegalModel.EnumerationMapping nvArt16P1Scope :=
  nvArt16P1Scope.mapSingle "本法自公布之日起施行。"

end CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.AntiForeignSanctionsComplement
