import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国监狱法》总则、监狱设置保障与安全警戒（第1–18条）

2026 年 4 月 30 日十四届全国人大常委会第二十二次会议修订，自 2026 年 11 月 1 日起施行
（全国目录 `cn_04_022`，官方文本锚点 `lexifina/china-law@8cfb75cfc5/法律/监狱法`）。

## 已建模条款与阅读导航
1. **第1–4条（立法目的、刑罚执行机关与适用刑种、领导体制与改造宗旨）**：
   刻画监狱执行的死缓、无期徒刑、有期徒刑三类刑种，以及“惩罚和改造相结合、教育和劳动相结合”等核心工作准则。
2. **第5–10条（三级主管管理体制、检察监督、经费保障、狱务公开与不予公开例外、科研交流与表彰奖励）**：
   明确国务院司法行政部门、省级司法行政部门与省级监狱管理机关职责边界，并在第8条建立狱务公开与五类法定不予公开例外的互斥双输出规则。
3. **第11–14条（监狱设置撤销迁移审批、分类设置、财产资源保护与信息化建设）**：
   限定监狱设置、撤销、迁移唯一审批主体为国务院司法行政部门，并按性别/年龄、犯罪类型/刑期/人身危险程度、健康状况/改造需要三轴分设监狱与监区。
4. **第15–18条（外围武装警戒、警戒隔离带、周边协助与禁拍禁飞、安全工作体系协同处置）**：
   重点建模第16条警戒隔离带未经准许禁入、第17条第2款未经批准摄录勘测及管制空域无人机违规飞行禁令（供第118条第6项直接衔接调用）与第18条多单位协同处置。

## 共用计算口径与模型边界
- 全部事实前提采用三态 `FactStatus`，未知事实严格保持 `.undetermined`，不塌缩为否定。
- 全部规则均提供覆盖全输入与全输出字段的全称双向充要定理（成立与否定双刻画）。
- 既有第31–34、36–37、39–40条（`Prison.Intake`）与第85–86、111条（`Prison.Leave`）不在本模块重复登记。
-/

namespace CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance

open CnLaw CnLaw.Organization CnLaw.LegalModel

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_negated (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_negated_iff]

@[legal_auxiliary "三态布尔转换肯定充要引理"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三态布尔转换否定充要引理"]
private theorem ofBool_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide


/-! ## 第1条：立法目的与宪法依据 -/

/-- 第1条立法目的核查输入。 -/
@[legal_model] structure Art1PurposeFacts where
  normCorrectExecution : FactStatus
  punishAndReformLawfully : FactStatus
  preventAndReduceCrime : FactStatus
  promoteSafeAndRuleOfLawChina : FactStatus
  groundedInConstitution : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：核查监狱执法措施是否符合本法立法目的与宪法依据。 -/
@[legal_model] def art1PurposeModel : LegalModel (Art1PurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 1) "1"
    "为了规范和保障监狱正确执行刑罚，依法惩罚和改造罪犯，预防和减少犯罪，促进更高水平的平安中国和法治中国建设，根据宪法，制定本法。").literalModel
    "本法以宪法为依据，以规范保障正确执行刑罚、依法惩罚改造罪犯、预防减少犯罪、促进平安中国和法治中国建设为立法目的。"
    "目的条款用于体系解释与合规评估，不替代具体执法权限条款。"
    (fun f => FactStatus.all
      [f.normCorrectExecution, f.punishAndReformLawfully, f.preventAndReduceCrime,
       f.promoteSafeAndRuleOfLawChina, f.groundedInConstitution])
    (externalFacts := ["拟评估制度或措施在五项目标与合宪性维度的核定状态。"])

theorem art1_purpose_iff (f : Art1PurposeFacts) :
    (art1PurposeModel.expected f = .established ↔
      f.normCorrectExecution = .established ∧
      f.punishAndReformLawfully = .established ∧
      f.preventAndReduceCrime = .established ∧
      f.promoteSafeAndRuleOfLawChina = .established ∧
      f.groundedInConstitution = .established) ∧
    (art1PurposeModel.expected f = .negated ↔
      f.normCorrectExecution = .negated ∨
      f.punishAndReformLawfully = .negated ∨
      f.preventAndReduceCrime = .negated ∨
      f.promoteSafeAndRuleOfLawChina = .negated ∨
      f.groundedInConstitution = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art1PurposeModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第2条：监狱的性质与在监狱内执行刑罚的刑种范围 -/

/-- 第2条第2款明列在监狱内执行刑罚的三类主刑。 -/
@[legal_model, legal_non_action] inductive PrisonSentenceKind where
  | deathSentenceTwoYearReprieve
  | lifeImprisonment
  | fixedTermImprisonment
  deriving DecidableEq, Repr

@[legal_model] def art2PrisonSentences : LegalModel (List PrisonSentenceKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 2) "2"
    "依照《中华人民共和国刑法》和《中华人民共和国刑事诉讼法》的规定，被判处死刑缓期二年执行、无期徒刑、有期徒刑的罪犯，在监狱内执行刑罚。").literalModel
    "在监狱内执行刑罚的法定刑种为死刑缓期二年执行、无期徒刑与有期徒刑。"
    "是否属于第31条第3款剩余刑期三个月以下由看守所代执行等例外，须结合外部事实另核。"
    [.deathSentenceTwoYearReprieve, .lifeImprisonment, .fixedTermImprisonment]

@[legal_model] def art2PrisonSentencesMap : EnumerationMapping art2PrisonSentences :=
  art2PrisonSentences.mapAtoms
    [("死刑缓期二年执行", .deathSentenceTwoYearReprieve),
     ("无期徒刑", .lifeImprisonment),
     ("有期徒刑", .fixedTermImprisonment)]

/-- 第2条刑罚执行机关与入监执行资格核查输入。 -/
@[legal_model] structure Art2ExecutionScopeFacts where
  isPrisonOrgan : FactStatus
  sentenceKind : Option PrisonSentenceKind
  otherNonPrisonSentence : FactStatus
  compliesWithCriminalAndCpl : FactStatus
  notCoveredByDetentionCentreException : FactStatus
  deriving DecidableEq, Repr

/-- 第2条双输出：`(是否属于国家刑罚执行机关, 是否属于应当在监狱内执行的范围)`。 -/
@[legal_model] structure Art2ExecutionScopeResult where
  isStateExecutionOrgan : FactStatus
  inPrisonExecutionScope : FactStatus
  deriving DecidableEq, Repr

/-- 第2条：核查监狱作为国家刑罚执行机关的地位及三类刑种在监狱内执行的条件。 -/
@[legal_model] def art2ExecutionScopeModel :
    LegalModel (Art2ExecutionScopeFacts → Art2ExecutionScopeResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 2) "1" "监狱是国家的刑罚执行机关。").literalModel
    "监狱是国家刑罚执行机关；依照刑法、刑诉法被判处死缓、无期徒刑或有期徒刑且不适用看守所代执行等法定例外的罪犯，在监狱内执行刑罚。"
    "当 `sentenceKind = none` 且 `otherNonPrisonSentence = .established` 时明确排除出监狱执行范围；两者均未核定时保持 `.undetermined`；若同时声明属于三类刑种之一又声明属于非监狱刑种则视为事实冲突返回 `.undetermined`。"
    (fun f =>
      let sentenceEligible : FactStatus :=
        match f.sentenceKind, f.otherNonPrisonSentence with
        | some _, .negated => .established
        | some _, .established => .undetermined
        | some _, .undetermined => .undetermined
        | none, .established => .negated
        | none, .negated => .undetermined
        | none, .undetermined => .undetermined
      { isStateExecutionOrgan := f.isPrisonOrgan
        inPrisonExecutionScope := FactStatus.all
          [f.isPrisonOrgan, sentenceEligible, f.compliesWithCriminalAndCpl,
           f.notCoveredByDetentionCentreException] })
    (methods := [.literal, .systematic])
    (supporting := [.related art2PrisonSentences.reading.source "第2条第2款明列死缓、无期徒刑、有期徒刑三类在监狱内执行的刑种。"])
    (externalFacts := ["执行机关是否监狱、生效裁判刑种、是否符合刑法及刑诉法规定、是否排除看守所代执行等例外。"])

theorem art2_execution_scope_iff (f : Art2ExecutionScopeFacts) :
    ((art2ExecutionScopeModel.expected f).isStateExecutionOrgan = .established ↔
      f.isPrisonOrgan = .established) ∧
    ((art2ExecutionScopeModel.expected f).isStateExecutionOrgan = .negated ↔
      f.isPrisonOrgan = .negated) ∧
    ((art2ExecutionScopeModel.expected f).inPrisonExecutionScope = .established ↔
      f.isPrisonOrgan = .established ∧
      f.sentenceKind.isSome = true ∧
      f.otherNonPrisonSentence = .negated ∧
      f.compliesWithCriminalAndCpl = .established ∧
      f.notCoveredByDetentionCentreException = .established) ∧
    ((art2ExecutionScopeModel.expected f).inPrisonExecutionScope = .negated ↔
      f.isPrisonOrgan = .negated ∨
      (f.sentenceKind = none ∧ f.otherNonPrisonSentence = .established) ∨
      f.compliesWithCriminalAndCpl = .negated ∨
      f.notCoveredByDetentionCentreException = .negated) := by
  rcases f with ⟨org, sk, other, cpl, noEx⟩
  cases sk <;> cases other <;>
    simp [art2ExecutionScopeModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
      FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第3条：监狱工作领导体制与刑罚执行体制要求 -/

/-- 第3条明列的监狱刑罚执行体制五项特征。 -/
@[legal_model, legal_non_action] inductive ExecutionSystemAttribute where
  | impartial
  | ruleOfLaw
  | civilized
  | clean
  | efficient
  deriving DecidableEq, Repr

@[legal_model] def art3SystemAttributes : LegalModel (List ExecutionSystemAttribute) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 3) "1"
    "监狱工作坚持中国共产党的领导，坚持总体国家安全观，建立公正、法治、文明、廉洁、高效的监狱刑罚执行体制。").literalModel
    "监狱工作坚持党的领导和总体国家安全观，建立公正、法治、文明、廉洁、高效的监狱刑罚执行体制。"
    "体制建设准则，具体制度要求见后续章节。"
    [.impartial, .ruleOfLaw, .civilized, .clean, .efficient]

@[legal_model] def art3SystemAttributesMap : EnumerationMapping art3SystemAttributes :=
  art3SystemAttributes.mapAtoms
    [("公正", .impartial), ("法治", .ruleOfLaw), ("文明", .civilized),
     ("廉洁", .clean), ("高效", .efficient)]

/-- 第3条体制合规核查输入。 -/
@[legal_model] structure Art3SystemFacts where
  upholdsPartyLeadership : FactStatus
  upholdsHolisticNationalSecurity : FactStatus
  attrSatisfied : ExecutionSystemAttribute → FactStatus

/-- 第3条：核查监狱工作是否同时坚持两项根本原则并满足五项执行体制要求。 -/
@[legal_model] def art3SystemModel : LegalModel (Art3SystemFacts → FactStatus) :=
  art3SystemAttributes.withExpected
    (fun f => FactStatus.all
      [f.upholdsPartyLeadership, f.upholdsHolisticNationalSecurity,
       f.attrSatisfied .impartial, f.attrSatisfied .ruleOfLaw,
       f.attrSatisfied .civilized, f.attrSatisfied .clean,
       f.attrSatisfied .efficient])

theorem art3_system_iff (f : Art3SystemFacts) :
    (art3SystemModel.expected f = .established ↔
      f.upholdsPartyLeadership = .established ∧
      f.upholdsHolisticNationalSecurity = .established ∧
      ∀ a : ExecutionSystemAttribute, f.attrSatisfied a = .established) ∧
    (art3SystemModel.expected f = .negated ↔
      f.upholdsPartyLeadership = .negated ∨
      f.upholdsHolisticNationalSecurity = .negated ∨
      ∃ a : ExecutionSystemAttribute, f.attrSatisfied a = .negated) := by
  rcases f with ⟨pl, ns, sat⟩
  constructor
  · simp only [art3SystemModel, LegalModel.withExpected, FactStatus.all,
      FactStatus.and_eq_established_iff, and_true]
    constructor
    · intro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨h1, h2, fun a => ?_⟩
      cases a <;> assumption
    · intro ⟨h1, h2, hall⟩
      exact ⟨h1, h2, hall .impartial, hall .ruleOfLaw, hall .civilized, hall .clean, hall .efficient⟩
  · simp only [art3SystemModel, LegalModel.withExpected, FactStatus.all,
      and_negated_iff]
    constructor
    · intro h
      rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨.impartial, h3⟩)
      · exact Or.inr (Or.inr ⟨.ruleOfLaw, h4⟩)
      · exact Or.inr (Or.inr ⟨.civilized, h5⟩)
      · exact Or.inr (Or.inr ⟨.clean, h6⟩)
      · exact Or.inr (Or.inr ⟨.efficient, h7⟩)
      · cases h8
    · intro h
      rcases h with h1 | h2 | ⟨a, ha⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · cases a
        · exact Or.inr (Or.inr (Or.inl ha))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))

/-! ## 第4条：监狱工作方针与改造宗旨 -/

/-- 第4条监狱工作方针与人权保障核查输入。 -/
@[legal_model] structure Art4PolicyFacts where
  combinesPunishmentAndReform : FactStatus
  combinesEducationAndLabor : FactStatus
  orientedToReform : FactStatus
  lawfulManagement : FactStatus
  respectsHumanRights : FactStatus
  deriving DecidableEq, Repr

/-- 第4条：核查监狱工作是否符合两结合、改造宗旨、依法管理及尊重保障人权原则。 -/
@[legal_model] def art4PolicyModel : LegalModel (Art4PolicyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 4) "1"
    "监狱工作应当坚持惩罚和改造相结合、教育和劳动相结合，以改造人为宗旨，坚持依法管理，尊重和保障人权，将罪犯改造成为守法公民，促进其重新融入社会。").literalModel
    "监狱工作应当同时坚持惩罚与改造结合、教育与劳动结合、以改造人为宗旨、依法管理及尊重保障人权。"
    "基本原则条款，用于规范狱政与教育改造活动。"
    (fun f => FactStatus.all
      [f.combinesPunishmentAndReform, f.combinesEducationAndLabor,
       f.orientedToReform, f.lawfulManagement, f.respectsHumanRights])

theorem art4_policy_iff (f : Art4PolicyFacts) :
    (art4PolicyModel.expected f = .established ↔
      f.combinesPunishmentAndReform = .established ∧
      f.combinesEducationAndLabor = .established ∧
      f.orientedToReform = .established ∧
      f.lawfulManagement = .established ∧
      f.respectsHumanRights = .established) ∧
    (art4PolicyModel.expected f = .negated ↔
      f.combinesPunishmentAndReform = .negated ∨
      f.combinesEducationAndLabor = .negated ∨
      f.orientedToReform = .negated ∨
      f.lawfulManagement = .negated ∨
      f.respectsHumanRights = .negated) := by
  rcases f with ⟨a, b, c, d, e⟩
  simp [art4PolicyModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第5条：三级监狱主管与具体管理体制 -/

/-- 第5条明列的三类监狱主管与管理机关。 -/
@[legal_model, legal_non_action] inductive PrisonGovernanceOrgan where
  | stateCouncilJusticeDept
  | provincialJusticeDept
  | provincialPrisonAdmin
  deriving DecidableEq, Repr

/-- 第5条明列的三类管理职权。 -/
@[legal_model, legal_non_action] inductive PrisonGovernanceDuty where
  | nationalPrisonWork
  | regionalPrisonWork
  | regionalConcretePrisonManagement
  deriving DecidableEq, Repr

@[legal_model] def art5GovernanceOrgans : LegalModel (List PrisonGovernanceOrgan) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 5) "2"
    "省、自治区、直辖市人民政府司法行政部门主管本辖区的监狱工作。监狱管理机关由省、自治区、直辖市人民政府司法行政部门管理，负责本辖区监狱具体管理工作。").literalModel
    "全国监狱工作由国务院司法行政部门主管；省级司法行政部门主管本辖区监狱工作并管理监狱管理机关；监狱管理机关负责本辖区监狱具体管理工作。"
    "三类机关职责一一对应，不混同主管与具体管理。"
    [.stateCouncilJusticeDept, .provincialJusticeDept, .provincialPrisonAdmin]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 5) "1" "国务院司法行政部门主管全国的监狱工作。")
      "第5条第1款明确国务院司法行政部门主管全国监狱工作。"])

@[legal_model] def art5GovernanceOrgansMap : EnumerationMapping art5GovernanceOrgans :=
  art5GovernanceOrgans.mapAtoms
    [("国务院司法行政部门", .stateCouncilJusticeDept),
     ("省、自治区、直辖市人民政府司法行政部门", .provincialJusticeDept),
     ("监狱管理机关", .provincialPrisonAdmin)]

@[legal_model] def art5GovernanceDuties : LegalModel (List PrisonGovernanceDuty) :=
  art5GovernanceOrgans.withExpected
    [.nationalPrisonWork, .regionalPrisonWork, .regionalConcretePrisonManagement]

@[legal_model] def art5GovernanceDutiesMap : EnumerationMapping art5GovernanceDuties :=
  art5GovernanceDuties.mapAtoms
    [("全国的监狱工作", .nationalPrisonWork),
     ("本辖区的监狱工作", .regionalPrisonWork),
     ("本辖区监狱具体管理工作", .regionalConcretePrisonManagement)]

/-- 第5条机关与职权匹配核查输入。 -/
@[legal_model] structure Art5GovernanceFacts where
  organ : Option PrisonGovernanceOrgan
  duty : PrisonGovernanceDuty
  withinJurisdiction : FactStatus
  deriving DecidableEq, Repr

/-- 第5条双输出：`(机关对该职责是否具有法定职权, 该机关是否受省级司法行政部门管理)`。 -/
@[legal_model] structure Art5GovernanceResult where
  competentForDuty : FactStatus
  managedByProvincialJusticeDept : FactStatus
  deriving DecidableEq, Repr

/-- 第5条：核查三类机关与三项职权的精确对应及省级司法行政部门对监狱管理机关的隶属管理关系。 -/
@[legal_model] def art5GovernanceModel : LegalModel (Art5GovernanceFacts → Art5GovernanceResult) :=
  art5GovernanceOrgans.withExpected
    (fun f =>
      match f.organ with
      | none => { competentForDuty := .undetermined, managedByProvincialJusticeDept := .undetermined }
      | some o =>
        let dutyMatch : Bool :=
          match o, f.duty with
          | .stateCouncilJusticeDept, .nationalPrisonWork => true
          | .provincialJusticeDept, .regionalPrisonWork => true
          | .provincialPrisonAdmin, .regionalConcretePrisonManagement => true
          | _, _ => false
        let scopeReq : FactStatus :=
          match f.duty with
          | .nationalPrisonWork => .established
          | .regionalPrisonWork | .regionalConcretePrisonManagement => f.withinJurisdiction
        { competentForDuty := (FactStatus.ofBool dutyMatch).and scopeReq
          managedByProvincialJusticeDept := FactStatus.ofBool (o == .provincialPrisonAdmin) })

theorem art5_governance_iff (f : Art5GovernanceFacts) :
    ((art5GovernanceModel.expected f).competentForDuty = .established ↔
      (f.organ = some .stateCouncilJusticeDept ∧ f.duty = .nationalPrisonWork) ∨
      (f.organ = some .provincialJusticeDept ∧ f.duty = .regionalPrisonWork ∧ f.withinJurisdiction = .established) ∨
      (f.organ = some .provincialPrisonAdmin ∧ f.duty = .regionalConcretePrisonManagement ∧ f.withinJurisdiction = .established)) ∧
    ((art5GovernanceModel.expected f).competentForDuty = .negated ↔
      (f.organ = some .stateCouncilJusticeDept ∧ f.duty ≠ .nationalPrisonWork) ∨
      (f.organ = some .provincialJusticeDept ∧ (f.duty ≠ .regionalPrisonWork ∨ f.withinJurisdiction = .negated)) ∨
      (f.organ = some .provincialPrisonAdmin ∧ (f.duty ≠ .regionalConcretePrisonManagement ∨ f.withinJurisdiction = .negated))) ∧
    ((art5GovernanceModel.expected f).managedByProvincialJusticeDept = .established ↔
      f.organ = some .provincialPrisonAdmin) ∧
    ((art5GovernanceModel.expected f).managedByProvincialJusticeDept = .negated ↔
      f.organ = some .stateCouncilJusticeDept ∨ f.organ = some .provincialJusticeDept) := by
  rcases f with ⟨org, duty, jur⟩
  cases org with
  | none => cases duty <;> cases jur <;> decide
  | some o => cases o <;> cases duty <;> cases jur <;> decide

/-! ## 第6条：人民检察院法律监督 -/

/-- 第6条检察监督核查输入。 -/
@[legal_model] structure Art6ProcuratorialFacts where
  isProcuratorate : FactStatus
  isPenaltyExecutionActivity : FactStatus
  conductedLawfully : FactStatus
  deriving DecidableEq, Repr

/-- 第6条：核查人民检察院依法对监狱执行刑罚活动实行监督的主体与范围条件。 -/
@[legal_model] def art6SupervisionModel : LegalModel (Art6ProcuratorialFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 6) "1" "人民检察院对监狱执行刑罚的活动，依法实行监督。").literalModel
    "人民检察院对监狱执行刑罚的活动依法实行监督。"
    "仅核监督主体、对象范围与依法监督前提，具体纠正程序见第32、46、56、81条等。"
    (fun f => FactStatus.all [f.isProcuratorate, f.isPenaltyExecutionActivity, f.conductedLawfully])

theorem art6_supervision_iff (f : Art6ProcuratorialFacts) :
    (art6SupervisionModel.expected f = .established ↔
      f.isProcuratorate = .established ∧
      f.isPenaltyExecutionActivity = .established ∧
      f.conductedLawfully = .established) ∧
    (art6SupervisionModel.expected f = .negated ↔
      f.isProcuratorate = .negated ∨
      f.isPenaltyExecutionActivity = .negated ∨
      f.conductedLawfully = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art6SupervisionModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第7条：监狱经费预算与罪犯劳动改造保障 -/

/-- 第7条经费与条件保障核查输入。 -/
@[legal_model] structure Art7BudgetFacts where
  constructionAndOperationGuaranteed : FactStatus
  prisonFundsInBudget : FactStatus
  laborFacilitiesAndFundsProvided : FactStatus
  reformConditionsProvided : FactStatus
  deriving DecidableEq, Repr

/-- 第7条双输出：`(第1款监狱建设运行与预算保障, 第2款劳动设施经费与改造条件保障)`。 -/
@[legal_model] structure Art7BudgetResult where
  budgetGuaranteeMet : FactStatus
  laborAndReformGuaranteeMet : FactStatus
  deriving DecidableEq, Repr

/-- 第7条：分别核查国家对监狱建设运行预算的保障与对罪犯劳动设施经费及改造条件的保障。 -/
@[legal_model] def art7BudgetModel : LegalModel (Art7BudgetFacts → Art7BudgetResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 7) "1" "国家保障监狱的建设和运行，监狱经费按照规定列入预算。").literalModel
    "国家保障监狱建设和运行并将监狱经费按规定列入预算；同时提供罪犯劳动必需的设施和经费，为改造活动提供条件。"
    "两款义务独立记账，不以经费入预算代替劳动设施保障。"
    (fun f =>
      { budgetGuaranteeMet := f.constructionAndOperationGuaranteed.and f.prisonFundsInBudget
        laborAndReformGuaranteeMet := f.laborFacilitiesAndFundsProvided.and f.reformConditionsProvided })
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 7) "2" "国家提供罪犯劳动必需的设施和经费，为罪犯改造活动提供条件。")
      "第7条第2款规定罪犯劳动必需设施经费及改造条件保障。"])

theorem art7_budget_iff (f : Art7BudgetFacts) :
    ((art7BudgetModel.expected f).budgetGuaranteeMet = .established ↔
      f.constructionAndOperationGuaranteed = .established ∧ f.prisonFundsInBudget = .established) ∧
    ((art7BudgetModel.expected f).budgetGuaranteeMet = .negated ↔
      f.constructionAndOperationGuaranteed = .negated ∨ f.prisonFundsInBudget = .negated) ∧
    ((art7BudgetModel.expected f).laborAndReformGuaranteeMet = .established ↔
      f.laborFacilitiesAndFundsProvided = .established ∧ f.reformConditionsProvided = .established) ∧
    ((art7BudgetModel.expected f).laborAndReformGuaranteeMet = .negated ↔
      f.laborFacilitiesAndFundsProvided = .negated ∨ f.reformConditionsProvided = .negated) := by
  rcases f with ⟨a, b, c, d⟩
  simp [art7BudgetModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第8条：狱务公开及五类法定不予公开例外 -/

/-- 第8条明列的三类狱务公开事项。 -/
@[legal_model, legal_non_action] inductive PrisonOpennessItem where
  | legalBasis
  | procedure
  | result
  deriving DecidableEq, Repr

@[legal_model] def art8OpennessItems : LegalModel (List PrisonOpennessItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 8) "1"
    "监狱实行狱务公开，依法及时准确公开执行刑罚的法律依据、程序、结果，主动接受监督。涉及国家秘密、个人隐私的信息，以及公开后可能危及国家安全、社会稳定和监狱秩序的信息，不予公开。").literalModel
    "狱务公开涵盖执行刑罚的法律依据、程序与结果三类信息，但涉及国家秘密、个人隐私或可能危及国家安全、社会稳定、监狱秩序的信息依法不予公开。"
    "公开范围与五项不予公开例外分别独立核定。"
    [.legalBasis, .procedure, .result]

@[legal_model] def art8OpennessItemsMap : EnumerationMapping art8OpennessItems :=
  art8OpennessItems.mapAtoms
    [("法律依据", .legalBasis), ("程序", .procedure), ("结果", .result)]

/-- 第8条狱务公开与不予公开核查输入。 -/
@[legal_model] structure Art8OpennessFacts where
  itemInExecutionScope : FactStatus
  involvesStateSecret : FactStatus
  involvesPersonalPrivacy : FactStatus
  mayEndangerNationalSecurity : FactStatus
  mayEndangerSocialStability : FactStatus
  mayEndangerPrisonOrder : FactStatus
  deriving DecidableEq, Repr

/-- 第8条双输出：`(应当依法及时准确公开, 应当不予公开)`。 -/
@[legal_model] structure Art8OpennessResult where
  mustDisclose : FactStatus
  mustWithhold : FactStatus
  deriving DecidableEq, Repr

/-- 第8条：狱务公开义务与五类法定不予公开禁令的互斥双输出规则。 -/
@[legal_model] def art8OpennessModel : LegalModel (Art8OpennessFacts → Art8OpennessResult) :=
  art8OpennessItems.withExpected
    (fun f =>
      let withheld :=
        f.involvesStateSecret.or
          (f.involvesPersonalPrivacy.or
            (f.mayEndangerNationalSecurity.or
              (f.mayEndangerSocialStability.or f.mayEndangerPrisonOrder)))
      { mustDisclose := f.itemInExecutionScope.and withheld.not
        mustWithhold := withheld })

theorem art8_openness_iff (f : Art8OpennessFacts) :
    ((art8OpennessModel.expected f).mustWithhold = .established ↔
      f.involvesStateSecret = .established ∨
      f.involvesPersonalPrivacy = .established ∨
      f.mayEndangerNationalSecurity = .established ∨
      f.mayEndangerSocialStability = .established ∨
      f.mayEndangerPrisonOrder = .established) ∧
    ((art8OpennessModel.expected f).mustWithhold = .negated ↔
      f.involvesStateSecret = .negated ∧
      f.involvesPersonalPrivacy = .negated ∧
      f.mayEndangerNationalSecurity = .negated ∧
      f.mayEndangerSocialStability = .negated ∧
      f.mayEndangerPrisonOrder = .negated) ∧
    ((art8OpennessModel.expected f).mustDisclose = .established ↔
      f.itemInExecutionScope = .established ∧
      f.involvesStateSecret = .negated ∧
      f.involvesPersonalPrivacy = .negated ∧
      f.mayEndangerNationalSecurity = .negated ∧
      f.mayEndangerSocialStability = .negated ∧
      f.mayEndangerPrisonOrder = .negated) ∧
    ((art8OpennessModel.expected f).mustDisclose = .negated ↔
      f.itemInExecutionScope = .negated ∨
      f.involvesStateSecret = .established ∨
      f.involvesPersonalPrivacy = .established ∨
      f.mayEndangerNationalSecurity = .established ∨
      f.mayEndangerSocialStability = .established ∨
      f.mayEndangerPrisonOrder = .established) ∧
    ¬ ((art8OpennessModel.expected f).mustDisclose = .established ∧
       (art8OpennessModel.expected f).mustWithhold = .established) := by
  rcases f with ⟨sc, sec, priv, ns, stab, ord⟩
  simp [art8OpennessModel, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    and_negated_iff, or_established_iff, FactStatus.or_eq_negated_iff,
    not_established_iff, not_negated_iff]
  intro _ h2 h3 h4 h5 h6
  simp [h2, h3, h4, h5, h6]

/-! ## 第9条：理论研究、人才培养与国际交流 -/

/-- 第9条国家鼓励支持的两大领域。 -/
@[legal_model, legal_non_action] inductive Art9EncouragementTrack where
  | researchAndTalent
  | internationalExchange
  deriving DecidableEq, Repr

@[legal_model] def art9Tracks : LegalModel (List Art9EncouragementTrack) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 9) "1"
    "国家鼓励、支持监狱和刑罚执行的理论研究和人才培养，为监狱工作高质量发展提供理论支撑、人才保障。").literalModel
    "国家鼓励、支持监狱和刑罚执行的理论研究与人才培养，以及预防犯罪、刑罚执行领域的国际交流。"
    "两款分列国内理论人才培养与国际司法交流合作。"
    [.researchAndTalent, .internationalExchange]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 9) "2"
      "国家鼓励、支持开展预防犯罪、刑罚执行领域的国际交流，增进司法互信与合作。")
      "第9条第2款规定国际交流合作。"])

@[legal_model] def art9TracksMap : EnumerationMapping art9Tracks :=
  art9Tracks.mapAtoms
    [("理论研究和人才培养", .researchAndTalent),
     ("国际交流", .internationalExchange)]

/-- 第9条鼓励支持核查输入。 -/
@[legal_model] structure Art9EncouragementFacts where
  track : Art9EncouragementTrack
  inPrisonOrExecutionField : FactStatus
  crimePreventionOrExecutionExchange : FactStatus
  lawfulAndCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：按条款分支核查活动是否落入国家鼓励支持范围。 -/
@[legal_model] def art9EncouragementModel : LegalModel (Art9EncouragementFacts → FactStatus) :=
  art9Tracks.withExpected
    (fun f =>
      match f.track with
      | .researchAndTalent => f.inPrisonOrExecutionField.and f.lawfulAndCompliant
      | .internationalExchange => f.crimePreventionOrExecutionExchange.and f.lawfulAndCompliant)

theorem art9_encouragement_iff (f : Art9EncouragementFacts) :
    (art9EncouragementModel.expected f = .established ↔
      f.lawfulAndCompliant = .established ∧
      match f.track with
      | .researchAndTalent => f.inPrisonOrExecutionField = .established
      | .internationalExchange => f.crimePreventionOrExecutionExchange = .established) ∧
    (art9EncouragementModel.expected f = .negated ↔
      f.lawfulAndCompliant = .negated ∨
      match f.track with
      | .researchAndTalent => f.inPrisonOrExecutionField = .negated
      | .internationalExchange => f.crimePreventionOrExecutionExchange = .negated) := by
  rcases f with ⟨tr, r1, r2, law⟩
  cases tr <;>
    simp [art9EncouragementModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff, and_negated_iff, and_comm, or_comm]

/-! ## 第10条：表彰奖励 -/

/-- 第10条表彰奖励核查输入。 -/
@[legal_model] structure Art10CommendationFacts where
  isUnitOrIndividual : FactStatus
  outstandingContributionInPrisonWork : FactStatus
  meetsStateRegulations : FactStatus
  deriving DecidableEq, Repr

/-- 第10条：核查单位或个人在监狱工作中做出突出贡献获表彰奖励的条件。 -/
@[legal_model] def art10CommendationModel : LegalModel (Art10CommendationFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 10) "1"
    "对在监狱工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。").literalModel
    "单位或个人在监狱工作中做出突出贡献且符合国家有关规定的，给予表彰、奖励。"
    "突出贡献及具体奖励档次依国家有关规定核定。"
    (fun f => FactStatus.all
      [f.isUnitOrIndividual, f.outstandingContributionInPrisonWork, f.meetsStateRegulations])

theorem art10_commendation_iff (f : Art10CommendationFacts) :
    (art10CommendationModel.expected f = .established ↔
      f.isUnitOrIndividual = .established ∧
      f.outstandingContributionInPrisonWork = .established ∧
      f.meetsStateRegulations = .established) ∧
    (art10CommendationModel.expected f = .negated ↔
      f.isUnitOrIndividual = .negated ∨
      f.outstandingContributionInPrisonWork = .negated ∨
      f.meetsStateRegulations = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art10CommendationModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第11条：监狱设置、撤销、迁移的唯一审批权 -/

/-- 第11条明列的三类监狱变动事项。 -/
@[legal_model, legal_non_action] inductive PrisonLifecycleAction where
  | establishment
  | abolition
  | relocation
  deriving DecidableEq, Repr

@[legal_model] def art11LifecycleActions : LegalModel (List PrisonLifecycleAction) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 11) "1" "监狱的设置、撤销、迁移，由国务院司法行政部门批准。").literalModel
    "监狱的设置、撤销、迁移一律由国务院司法行政部门批准，省级机关或地方政府无独立终审批准权。"
    "仅核批准主体与程序，不替代规划布局实体条件。"
    [.establishment, .abolition, .relocation]

@[legal_model] def art11LifecycleActionsMap : EnumerationMapping art11LifecycleActions :=
  art11LifecycleActions.mapAtoms
    [("设置", .establishment), ("撤销", .abolition), ("迁移", .relocation)]

/-- 第11条审批核查输入。 -/
@[legal_model] structure Art11ApprovalFacts where
  action : PrisonLifecycleAction
  approvingOrgan : Option PrisonGovernanceOrgan
  approvalGranted : FactStatus
  deriving DecidableEq, Repr

/-- 第11条：仅国务院司法行政部门批准有效；省级司法行政部门或监狱管理机关单方批准恒否定，未知机关保持未定。 -/
@[legal_model] def art11ApprovalModel : LegalModel (Art11ApprovalFacts → FactStatus) :=
  art11LifecycleActions.withExpected
    (fun f =>
      let organOk : FactStatus :=
        match f.approvingOrgan with
        | none => .undetermined
        | some .stateCouncilJusticeDept => .established
        | some .provincialJusticeDept | some .provincialPrisonAdmin => .negated
      organOk.and f.approvalGranted)

theorem art11_approval_iff (f : Art11ApprovalFacts) :
    (art11ApprovalModel.expected f = .established ↔
      f.approvingOrgan = some .stateCouncilJusticeDept ∧ f.approvalGranted = .established) ∧
    (art11ApprovalModel.expected f = .negated ↔
      f.approvingOrgan = some .provincialJusticeDept ∨
      f.approvingOrgan = some .provincialPrisonAdmin ∨
      f.approvalGranted = .negated) := by
  rcases f with ⟨act, org, gr⟩
  cases act <;> cases org with
  | none => cases gr <;> decide
  | some o => cases o <;> cases gr <;> decide

/-! ## 第12条：监狱建设规划与三轴分类设置 -/

/-- 第12条第2款按性别年龄、戒备等级、功能类型设置的监狱/监区类别。 -/
@[legal_model, legal_non_action] inductive PrisonFacilityType where
  | malePrison
  | femalePrison
  | juvenileCorrectionalFacility
  | securityLevelUnit
  | functionalUnit
  deriving DecidableEq, Repr

@[legal_model] def art12FacilityTypes : LegalModel (List PrisonFacilityType) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 12) "2"
    "根据罪犯性别、年龄，设置男犯监狱、女犯监狱和未成年犯管教所。根据罪犯的犯罪类型、刑期和人身危险程度，设置不同戒备等级监狱、监区。根据罪犯健康状况和改造需要，设置不同功能类型监区。").literalModel
    "按性别年龄设置男犯监狱、女犯监狱、未成年犯管教所；按犯罪类型、刑期和人身危险程度设置不同戒备等级监狱、监区；按健康状况和改造需要设置不同功能类型监区。"
    "规划布局要求另见第12条第1款。"
    [.malePrison, .femalePrison, .juvenileCorrectionalFacility, .securityLevelUnit, .functionalUnit]

@[legal_model] def art12FacilityTypesMap : EnumerationMapping art12FacilityTypes :=
  art12FacilityTypes.mapAtoms
    [("男犯监狱", .malePrison),
     ("女犯监狱", .femalePrison),
     ("未成年犯管教所", .juvenileCorrectionalFacility),
     ("不同戒备等级监狱、监区", .securityLevelUnit),
     ("不同功能类型监区", .functionalUnit)]

/-- 第12条建设与设置合规核查输入。 -/
@[legal_model] structure Art12ConstructionFacts where
  plannedAndReasonableLayout : FactStatus
  completeFunctionAndModerateScale : FactStatus
  facilityType : PrisonFacilityType
  sexAgeBasisMatched : FactStatus
  crimeTermRiskBasisMatched : FactStatus
  healthReformBasisMatched : FactStatus
  deriving DecidableEq, Repr

/-- 第12条双输出：`(第1款建设规划合规, 第2款分类设置依据匹配)`。 -/
@[legal_model] structure Art12ConstructionResult where
  constructionStandardMet : FactStatus
  classificationBasisMatched : FactStatus
  deriving DecidableEq, Repr

/-- 第12条：分别核查第1款统筹规划建设要求与第2款按对应法定维度设置监狱/监区的匹配度。 -/
@[legal_model] def art12ConstructionModel :
    LegalModel (Art12ConstructionFacts → Art12ConstructionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 12) "1"
    "监狱建设应当根据改造罪犯工作的需要，按照国家有关规定，坚持统筹规划、合理布局，做到功能完善、规模适度。").literalModel
    "监狱建设须满足统筹规划合理布局、功能完善规模适度；分类设置须分别按性别年龄（男犯/女犯/未成年犯）、犯罪类型刑期人身危险程度（戒备等级）或健康状况改造需要（功能类型）对应核定。"
    "两款结果独立输出，三轴依据按设施类别严格对应，不以建设规划替代分类设置核验。"
    (fun f =>
      let axisMatched : FactStatus :=
        match f.facilityType with
        | .malePrison | .femalePrison | .juvenileCorrectionalFacility => f.sexAgeBasisMatched
        | .securityLevelUnit => f.crimeTermRiskBasisMatched
        | .functionalUnit => f.healthReformBasisMatched
      { constructionStandardMet := f.plannedAndReasonableLayout.and f.completeFunctionAndModerateScale
        classificationBasisMatched := axisMatched })
    (supporting := [.related art12FacilityTypes.reading.source "第12条第2款明列三轴分类设置维度。"])

theorem art12_construction_iff (f : Art12ConstructionFacts) :
    ((art12ConstructionModel.expected f).constructionStandardMet = .established ↔
      f.plannedAndReasonableLayout = .established ∧ f.completeFunctionAndModerateScale = .established) ∧
    ((art12ConstructionModel.expected f).constructionStandardMet = .negated ↔
      f.plannedAndReasonableLayout = .negated ∨ f.completeFunctionAndModerateScale = .negated) ∧
    ((art12ConstructionModel.expected f).classificationBasisMatched = .established ↔
      match f.facilityType with
      | .malePrison | .femalePrison | .juvenileCorrectionalFacility => f.sexAgeBasisMatched = .established
      | .securityLevelUnit => f.crimeTermRiskBasisMatched = .established
      | .functionalUnit => f.healthReformBasisMatched = .established) ∧
    ((art12ConstructionModel.expected f).classificationBasisMatched = .negated ↔
      match f.facilityType with
      | .malePrison | .femalePrison | .juvenileCorrectionalFacility => f.sexAgeBasisMatched = .negated
      | .securityLevelUnit => f.crimeTermRiskBasisMatched = .negated
      | .functionalUnit => f.healthReformBasisMatched = .negated) := by
  rcases f with ⟨a, b, ft, sa, ctr, hr⟩
  cases ft <;>
    simp [art12ConstructionModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第13条：监狱土地、自然资源与财产受法律保护 -/

/-- 第13条明列受保护的四类监狱资产与资源。 -/
@[legal_model, legal_non_action] inductive PrisonProtectedAsset where
  | land
  | mineralResources
  | otherNaturalResources
  | prisonProperty
  deriving DecidableEq, Repr

@[legal_model] def art13ProtectedAssets : LegalModel (List PrisonProtectedAsset) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 13) "1"
    "监狱依法使用的土地、矿产资源和其他自然资源以及监狱的财产，受法律保护，任何组织或者个人不得侵占、破坏。").literalModel
    "监狱依法使用的土地、矿产资源、其他自然资源及监狱财产均受法律保护，禁止任何组织或个人侵占、破坏。"
    "前三类以“依法使用”为前提，财产须属监狱所有或合法管领。"
    [.land, .mineralResources, .otherNaturalResources, .prisonProperty]

@[legal_model] def art13ProtectedAssetsMap : EnumerationMapping art13ProtectedAssets :=
  art13ProtectedAssets.mapAtoms
    [("土地", .land), ("矿产资源", .mineralResources),
     ("其他自然资源", .otherNaturalResources), ("监狱的财产", .prisonProperty)]

/-- 第13条侵权违法核查输入。 -/
@[legal_model] structure Art13AssetFacts where
  asset : PrisonProtectedAsset
  lawfullyUsedByPrison : FactStatus
  isPrisonProperty : FactStatus
  encroached : FactStatus
  destroyed : FactStatus
  deriving DecidableEq, Repr

/-- 第13条：土地、矿产与其他自然资源须“依法使用”，监狱财产须属监狱所有或管领；侵占或破坏任一即违法。 -/
@[legal_model] def art13AssetProtectionModel : LegalModel (Art13AssetFacts → FactStatus) :=
  art13ProtectedAssets.withExpected
    (fun f =>
      let protectedTarget : FactStatus :=
        match f.asset with
        | .land | .mineralResources | .otherNaturalResources => f.lawfullyUsedByPrison
        | .prisonProperty => f.isPrisonProperty
      protectedTarget.and (f.encroached.or f.destroyed))

theorem art13_asset_protection_iff (f : Art13AssetFacts) :
    (art13AssetProtectionModel.expected f = .established ↔
      (match f.asset with
        | .land | .mineralResources | .otherNaturalResources => f.lawfullyUsedByPrison = .established
        | .prisonProperty => f.isPrisonProperty = .established) ∧
      (f.encroached = .established ∨ f.destroyed = .established)) ∧
    (art13AssetProtectionModel.expected f = .negated ↔
      (match f.asset with
        | .land | .mineralResources | .otherNaturalResources => f.lawfullyUsedByPrison = .negated
        | .prisonProperty => f.isPrisonProperty = .negated) ∨
      (f.encroached = .negated ∧ f.destroyed = .negated)) := by
  rcases f with ⟨a, law, prop, enc, des⟩
  cases a <;>
    simp [art13AssetProtectionModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff, and_negated_iff,
      or_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第14条：监狱信息化建设 -/

/-- 第14条信息化建设核查输入。 -/
@[legal_model] structure Art14InformatizationFacts where
  strengthensInformatization : FactStatus
  appliesModernScienceTech : FactStatus
  servesManagementAndReformQuality : FactStatus
  deriving DecidableEq, Repr

/-- 第14条：核查监狱信息化与现代科技应用职责履行。 -/
@[legal_model] def art14InformatizationModel : LegalModel (Art14InformatizationFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 14) "1"
    "监狱应当加强信息化建设，运用现代科学技术，提高监狱管理水平和罪犯改造工作质量。").literalModel
    "监狱应当加强信息化建设、运用现代科学技术，服务于提高管理水平和改造工作质量。"
    "原则性建设义务，具体技术标准由国家或行业规范另核。"
    (fun f => FactStatus.all
      [f.strengthensInformatization, f.appliesModernScienceTech, f.servesManagementAndReformQuality])

theorem art14_informatization_iff (f : Art14InformatizationFacts) :
    (art14InformatizationModel.expected f = .established ↔
      f.strengthensInformatization = .established ∧
      f.appliesModernScienceTech = .established ∧
      f.servesManagementAndReformQuality = .established) ∧
    (art14InformatizationModel.expected f = .negated ↔
      f.strengthensInformatization = .negated ∨
      f.appliesModernScienceTech = .negated ∨
      f.servesManagementAndReformQuality = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art14InformatizationModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第15条：外围武装警戒主体 -/

/-- 第15条外围武装警戒核查输入。 -/
@[legal_model] structure Art15PerimeterGuardFacts where
  isOuterArmedGuardTask : FactStatus
  performedByArmedPolice : FactStatus
  withinStatePrescribedTaskScope : FactStatus
  deriving DecidableEq, Repr

/-- 第15条：核查监狱外围武装警戒是否依法由人民武装警察部队按国家有关规定执行。 -/
@[legal_model] def art15PerimeterGuardModel : LegalModel (Art15PerimeterGuardFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 15) "1"
    "监狱的外围武装警戒由人民武装警察部队负责，具体任务范围依照国家有关规定执行。").literalModel
    "监狱外围武装警戒专属人民武装警察部队负责，并须符合国家有关规定的具体任务范围。"
    "非外围武装警戒任务不适用本条专属归属判断。"
    (fun f => FactStatus.all
      [f.isOuterArmedGuardTask, f.performedByArmedPolice, f.withinStatePrescribedTaskScope])

theorem art15_perimeter_guard_iff (f : Art15PerimeterGuardFacts) :
    (art15PerimeterGuardModel.expected f = .established ↔
      f.isOuterArmedGuardTask = .established ∧
      f.performedByArmedPolice = .established ∧
      f.withinStatePrescribedTaskScope = .established) ∧
    (art15PerimeterGuardModel.expected f = .negated ↔
      f.isOuterArmedGuardTask = .negated ∨
      f.performedByArmedPolice = .negated ∨
      f.withinStatePrescribedTaskScope = .negated) := by
  rcases f with ⟨a, b, c⟩
  simp [art15PerimeterGuardModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff]

/-! ## 第16条：警戒设施与警戒隔离带禁入规则 -/

/-- 第16条警戒隔离带准入核查输入。 -/
@[legal_model] structure Art16CordonFacts where
  insideCordonZone : FactStatus
  hasPriorPermission : FactStatus
  deriving DecidableEq, Repr

/-- 第16条双输出：`(进入行为是否被禁止, 隔离带内进入是否获准合法)`。 -/
@[legal_model] structure Art16CordonResult where
  entryProhibited : FactStatus
  entryAuthorizedInCordon : FactStatus
  deriving DecidableEq, Repr

/-- 第16条：警戒隔离带内未经准许任何人不得进入；两输出严格互斥。 -/
@[legal_model] def art16CordonModel : LegalModel (Art16CordonFacts → Art16CordonResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 16) "1"
    "监狱根据监管需要，设立警戒设施。监狱周围设警戒隔离带，未经准许，任何人不得进入。").literalModel
    "进入监狱周围警戒隔离带须经准许，未经准许一律禁止进入。"
    "仅核进入警戒隔离带的准许要件，不替代警戒设施设置标准。"
    (fun f =>
      { entryProhibited := f.insideCordonZone.and f.hasPriorPermission.not
        entryAuthorizedInCordon := f.insideCordonZone.and f.hasPriorPermission })

theorem art16_cordon_iff (f : Art16CordonFacts) :
    ((art16CordonModel.expected f).entryProhibited = .established ↔
      f.insideCordonZone = .established ∧ f.hasPriorPermission = .negated) ∧
    ((art16CordonModel.expected f).entryProhibited = .negated ↔
      f.insideCordonZone = .negated ∨ f.hasPriorPermission = .established) ∧
    ((art16CordonModel.expected f).entryAuthorizedInCordon = .established ↔
      f.insideCordonZone = .established ∧ f.hasPriorPermission = .established) ∧
    ((art16CordonModel.expected f).entryAuthorizedInCordon = .negated ↔
      f.insideCordonZone = .negated ∨ f.hasPriorPermission = .negated) ∧
    ¬ ((art16CordonModel.expected f).entryProhibited = .established ∧
       (art16CordonModel.expected f).entryAuthorizedInCordon = .established) := by
  rcases f with ⟨z, p⟩
  cases z <;> cases p <;> decide

/-! ## 第17条：周边协助警戒义务与禁拍、禁飞红线 -/

/-- 第17条第1款周边协助安全警戒义务核查输入（分别记录四类周边法定主体身份及区位事实）。 -/
@[legal_model] structure Art17AssistDutyFacts where
  isStateOrgan : FactStatus
  isSocialOrganization : FactStatus
  isEnterpriseOrInstitution : FactStatus
  isGrassrootsOrganization : FactStatus
  locatedAroundPrison : FactStatus
  deriving DecidableEq, Repr

/-- 第17条第1款：监狱周围的国家机关、社会团体、企业事业单位和基层组织，应当协助监狱做好安全警戒工作。 -/
@[legal_model] def art17AssistDutyModel : LegalModel (Art17AssistDutyFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 17) "1"
    "监狱周围的国家机关、社会团体、企业事业单位和基层组织，应当协助监狱做好安全警戒工作。").literalModel
    "位于监狱周围的国家机关、社会团体、企业事业单位和基层组织四类主体任一成立时，均负有协助监狱做好安全警戒工作的法定义务。"
    "限于位于监狱周围的上述四类组织；不属于四类主体且不位于监狱周围时不触发本条义务。"
    (fun f =>
      let entityOk := f.isStateOrgan.or
        (f.isSocialOrganization.or (f.isEnterpriseOrInstitution.or f.isGrassrootsOrganization))
      entityOk.and f.locatedAroundPrison)

theorem art17_assist_duty_iff (f : Art17AssistDutyFacts) :
    (art17AssistDutyModel.expected f = .established ↔
      (f.isStateOrgan = .established ∨
       f.isSocialOrganization = .established ∨
       f.isEnterpriseOrInstitution = .established ∨
       f.isGrassrootsOrganization = .established) ∧
      f.locatedAroundPrison = .established) ∧
    (art17AssistDutyModel.expected f = .negated ↔
      (f.isStateOrgan = .negated ∧
       f.isSocialOrganization = .negated ∧
       f.isEnterpriseOrInstitution = .negated ∧
       f.isGrassrootsOrganization = .negated) ∨
      f.locatedAroundPrison = .negated) := by
  rcases f with ⟨a, b, c, d, loc⟩
  simp [art17AssistDutyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第17条第2款禁止的未经批准摄录勘测及违规飞行活动核查输入（供第118条第6项直接衔接）。 -/
@[legal_model] structure Art17ProhibitionFacts where
  targetsGuardOrReformSite : FactStatus
  performsPhotoVideoAudioOrSurvey : FactStatus
  hasApprovalForRecording : FactStatus
  inControlledAirspaceOverOrNearPrison : FactStatus
  performsUavOrSimilarFlight : FactStatus
  violatesFlightRegulations : FactStatus
  deriving DecidableEq, Repr

/-- 第17条第2款三输出：`(未经批准摄录勘测违法, 管制空域违规飞行违法, 总体违反第17条第2款)`。 -/
@[legal_model] structure Art17ProhibitionResult where
  unapprovedRecordingViolation : FactStatus
  unlawfulAirspaceFlightViolation : FactStatus
  violatesArt17p2 : FactStatus
  deriving DecidableEq, Repr

/-- 第17条第2款：未经批准对警戒设施或改造场所摄录勘测，或违规在管制空域实施无人机等飞行活动，任一即构成违法。 -/
@[legal_model] def art17ProhibitionModel :
    LegalModel (Art17ProhibitionFacts → Art17ProhibitionResult) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 17) "2"
    "未经批准，不得对监狱警戒设施、罪犯改造等场所进行摄影、摄像、录音、勘测等活动；不得违反规定在监狱及周边一定范围的区域上方管制空域内实施无人驾驶航空器等飞行活动。").literalModel
    "第17条第2款并列禁止两类行为：未经批准对监狱警戒设施及罪犯改造等场所实施摄影、摄像、录音、勘测等活动；违反规定在监狱及周边管制空域内实施无人驾驶航空器等飞行活动。"
    "两支各自独立判定，任一支成立即构成违反第17条第2款（直接衔接第118条第6项法律责任）。"
    (fun f =>
      let recViol := FactStatus.all
        [f.targetsGuardOrReformSite, f.performsPhotoVideoAudioOrSurvey, f.hasApprovalForRecording.not]
      let flyViol := FactStatus.all
        [f.inControlledAirspaceOverOrNearPrison, f.performsUavOrSimilarFlight, f.violatesFlightRegulations]
      { unapprovedRecordingViolation := recViol
        unlawfulAirspaceFlightViolation := flyViol
        violatesArt17p2 := recViol.or flyViol })
    (externalFacts := ["目标是否属警戒设施或改造场所、是否摄录勘测、是否获批、是否处于管制空域、是否实施无人机等飞行、是否违反规定。"])

theorem art17_prohibition_iff (f : Art17ProhibitionFacts) :
    ((art17ProhibitionModel.expected f).unapprovedRecordingViolation = .established ↔
      f.targetsGuardOrReformSite = .established ∧
      f.performsPhotoVideoAudioOrSurvey = .established ∧
      f.hasApprovalForRecording = .negated) ∧
    ((art17ProhibitionModel.expected f).unapprovedRecordingViolation = .negated ↔
      f.targetsGuardOrReformSite = .negated ∨
      f.performsPhotoVideoAudioOrSurvey = .negated ∨
      f.hasApprovalForRecording = .established) ∧
    ((art17ProhibitionModel.expected f).unlawfulAirspaceFlightViolation = .established ↔
      f.inControlledAirspaceOverOrNearPrison = .established ∧
      f.performsUavOrSimilarFlight = .established ∧
      f.violatesFlightRegulations = .established) ∧
    ((art17ProhibitionModel.expected f).unlawfulAirspaceFlightViolation = .negated ↔
      f.inControlledAirspaceOverOrNearPrison = .negated ∨
      f.performsUavOrSimilarFlight = .negated ∨
      f.violatesFlightRegulations = .negated) ∧
    ((art17ProhibitionModel.expected f).violatesArt17p2 = .established ↔
      (f.targetsGuardOrReformSite = .established ∧
       f.performsPhotoVideoAudioOrSurvey = .established ∧
       f.hasApprovalForRecording = .negated) ∨
      (f.inControlledAirspaceOverOrNearPrison = .established ∧
       f.performsUavOrSimilarFlight = .established ∧
       f.violatesFlightRegulations = .established)) ∧
    ((art17ProhibitionModel.expected f).violatesArt17p2 = .negated ↔
      (f.targetsGuardOrReformSite = .negated ∨
       f.performsPhotoVideoAudioOrSurvey = .negated ∨
       f.hasApprovalForRecording = .established) ∧
      (f.inControlledAirspaceOverOrNearPrison = .negated ∨
       f.performsUavOrSimilarFlight = .negated ∨
       f.violatesFlightRegulations = .negated)) := by
  rcases f with ⟨t, p, a, c, u, v⟩
  simp [art17ProhibitionModel, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, and_negated_iff,
    or_established_iff, FactStatus.or_eq_negated_iff,
    not_established_iff, not_negated_iff]

/-! ## 第18条：监狱安全纳入地方安全体系与多单位协同处置 -/

/-- 第18条明列参与协同处置的六类单位。 -/
@[legal_model, legal_non_action] inductive SafetyCoopUnit where
  | prison
  | armedPolice
  | publicSecurity
  | healthAuthority
  | diseaseControlAuthority
  | emergencyManagementAuthority
  deriving DecidableEq, Repr

/-- 第18条明列的四类协同应急工作领域。 -/
@[legal_model, legal_non_action] inductive SafetyCoopDomain where
  | counterTerrorismAndAntiViolence
  | prisonerEscort
  | diseasePreventionAndControl
  | disasterPreventionAndRelief
  deriving DecidableEq, Repr

@[legal_model] def art18CoopUnits : LegalModel (List SafetyCoopUnit) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_022", "2026-11-01"⟩ (.ordinary 18) "1"
    "监狱安全纳入所在地人民政府安全工作体系。监狱、人民武装警察部队、公安机关、卫生健康、疾病预防控制和应急管理等有关单位在监狱反恐防暴、押解罪犯、疾病防治、防灾减灾救灾等工作中，应当分工负责、协同处置。").literalModel
    "监狱安全纳入所在地人民政府安全工作体系；六类明列单位及相关单位在四类安全应急工作中分工负责、协同处置。"
    "“等有关单位”“等工作”保留法定开放性。"
    [.prison, .armedPolice, .publicSecurity, .healthAuthority, .diseaseControlAuthority, .emergencyManagementAuthority]

@[legal_model] def art18CoopUnitsMap : EnumerationMapping art18CoopUnits :=
  art18CoopUnits.mapAtoms
    [("监狱", .prison), ("人民武装警察部队", .armedPolice), ("公安机关", .publicSecurity),
     ("卫生健康", .healthAuthority), ("疾病预防控制", .diseaseControlAuthority),
     ("应急管理", .emergencyManagementAuthority)]

@[legal_model, legal_organization_use] def art18CoopUnitsOrgRefs :
    OrganizationReferences art18CoopUnitsMap :=
  art18CoopUnitsMap.orgRefs fun
    | .publicSecurity => some (.organizationType CnLaw.Semantics.OrganizationAuthority.publicSecurityType)
    | _ => none

@[legal_model] def art18CoopDomains : LegalModel (List SafetyCoopDomain) :=
  art18CoopUnits.withExpected
    [.counterTerrorismAndAntiViolence, .prisonerEscort,
     .diseasePreventionAndControl, .disasterPreventionAndRelief]

@[legal_model] def art18CoopDomainsMap : EnumerationMapping art18CoopDomains :=
  art18CoopDomains.mapAtoms
    [("反恐防暴", .counterTerrorismAndAntiViolence), ("押解罪犯", .prisonerEscort),
     ("疾病防治", .diseasePreventionAndControl), ("防灾减灾救灾", .disasterPreventionAndRelief)]

/-- 第18条安全体系纳入与协同处置核查输入。 -/
@[legal_model] structure Art18SafetyCoopFacts where
  includedInLocalGovSafetySystem : FactStatus
  unit : SafetyCoopUnit
  domain : SafetyCoopDomain
  clearDivisionOfLabor : FactStatus
  coordinatedResponse : FactStatus
  deriving DecidableEq, Repr

/-- 第18条双输出：`(纳入所在地政府安全工作体系, 分工负责协同处置到位)`。 -/
@[legal_model] structure Art18SafetyCoopResult where
  systemIntegrated : FactStatus
  collaborativeHandlingMet : FactStatus
  deriving DecidableEq, Repr

/-- 第18条：分别核查地方安全体系纳入与多单位分工负责协同处置履行情况。 -/
@[legal_model] def art18SafetyCoopModel : LegalModel (Art18SafetyCoopFacts → Art18SafetyCoopResult) :=
  art18CoopUnits.withExpected
    (fun f =>
      { systemIntegrated := f.includedInLocalGovSafetySystem
        collaborativeHandlingMet := f.clearDivisionOfLabor.and f.coordinatedResponse })

theorem art18_safety_coop_iff (f : Art18SafetyCoopFacts) :
    ((art18SafetyCoopModel.expected f).systemIntegrated = .established ↔
      f.includedInLocalGovSafetySystem = .established) ∧
    ((art18SafetyCoopModel.expected f).systemIntegrated = .negated ↔
      f.includedInLocalGovSafetySystem = .negated) ∧
    ((art18SafetyCoopModel.expected f).collaborativeHandlingMet = .established ↔
      f.clearDivisionOfLabor = .established ∧ f.coordinatedResponse = .established) ∧
    ((art18SafetyCoopModel.expected f).collaborativeHandlingMet = .negated ↔
      f.clearDivisionOfLabor = .negated ∨ f.coordinatedResponse = .negated) := by
  rcases f with ⟨inc, u, d, div, coord⟩
  cases u <;> cases d <;>
    simp [art18SafetyCoopModel, LegalModel.withExpected,
      FactStatus.and_eq_established_iff, and_negated_iff]

end CnLaw.Semantics.Administrative.PrisonLaw.GeneralAndGovernance
