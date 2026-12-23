import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国资产评估法》总则、行政监管层级、考试资格与五年从业禁止
2016-07-02 第十二届全国人大常委会第二十一次会议通过，2016-12-01 施行。
全国目录编号 `cn_05_047`；条文逐字核对自固定官方镜像 `法律/资产评估法`（`lexifina/china-law@8cfb75cfc5`）。

## 模块范围与阅读导航
- **第 1–4 条**：立法目的、资产评估法定定义与六类客体枚举、自愿委托与法定评估的强制区分、执业原则与受法律保护前提；
- **第 6–7 条**：行业协会自律管理与双层行政监管权限（国务院层面与设区的市级以上地方政府层面，县级及以下不具本条监管职权）；
- **第 9–10 条**：评估师全国统一考试的学历与公民身份门槛（高等院校专科以上学历的公民）、评估师名单网站公布与实时更新义务；
- **第 11 条**：刑罚执行完毕后不满五年的从业禁止（区分任意领域故意犯罪与仅限评估/财务/会计/审计活动的过失犯罪，采用 `CnLaw.Kernel.TimePeriod` 精确公历五年算法，证出闰年下相对固定 1825 日近似的精确分歧）；
- **第 12–13 条**：评估专业人员的五项法定权利与八项法定义务（含保密、回避、核查验证及与第 24 条回避请求权的衔接）。

## 模型边界与共用口径
- 所有事实前提使用 `CnLaw.Organization.FactStatus` 三值状态，未核实事实保持 `.undetermined`，绝不静默推定成立或否定；
- 日期使用 `CnLaw.TimePeriod.Ymd`，非法公历日期一律返回 `.undetermined`；
- 与既有模块 `CnLaw.Semantics.Economic.AssetAppraisal.{Practice,ReportSafeguards}` 互补，不重复修改第 5、8、14、15、18–20、24、26–30 条既有模型。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGeneral

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值核验门控：仅当前置主体或场景事实成立时才输出内层判断，否则保持未定"]
def gated (valid result : FactStatus) : FactStatus :=
  match valid with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值合取列表折算，供多要件法条复用"]
def allEstablished : List FactStatus → FactStatus
  | [] => .established
  | x :: xs => x.and (allEstablished xs)

@[legal_auxiliary "三值析取列表折算，供选择性要件法条复用"]
def anyEstablished : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (anyEstablished xs)

@[legal_auxiliary "三值析取成立的等价刻画，供性质定理复用"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价刻画，供例外与禁止定理复用"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 1 条：立法目的与保护法益 -/

/-- 第 1 条明列的四项立法目的要素。 -/
@[legal_model, legal_non_action] inductive LegislativePurpose where
  | regulateAppraisalConduct
  | protectRightsAndPublicInterest
  | promoteIndustryDevelopment
  | maintainMarketOrder
  deriving DecidableEq, Repr

@[legal_model] def legislativePurposes : LegalModel (List LegislativePurpose) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 1, "1"⟩,
        "为了规范资产评估行为，保护资产评估当事人合法权益和公共利益，促进资产评估行业健康发展，维护社会主义市场经济秩序，制定本法。"⟩
     methods := [.literal]
     conclusion := "第 1 条同时确立规范评估行为、保护当事人合法权益与公共利益、促进行业健康发展与维护市场经济秩序四项立法目的。"
     scopeNote := "仅记录条文明列立法目的，用于体系解释参照，不直接创设具体权利义务或处罚权限。" },
   [.regulateAppraisalConduct, .protectRightsAndPublicInterest,
    .promoteIndustryDevelopment, .maintainMarketOrder]⟩

@[legal_model] def legislativePurposeTerms :
    LegalModel.EnumerationMapping legislativePurposes :=
  { entries := [
      ("规范资产评估行为", [.regulateAppraisalConduct]),
      ("保护资产评估当事人合法权益和公共利益", [.protectRightsAndPublicInterest]),
      ("促进资产评估行业健康发展", [.promoteIndustryDevelopment]),
      ("维护社会主义市场经济秩序", [.maintainMarketOrder])
    ] }

/-- 核查一项措施或解释主张是否与第 1 条明列立法目的相容（目的要素须逐项由外部评估）。 -/
@[legal_model] def purposeAlignment :
    LegalModel (LegislativePurpose → FactStatus → FactStatus) :=
  ⟨{ source := legislativePurposes.reading.source
     methods := [.literal, .purposive]
     conclusion := "所援引的目的须属于第 1 条明列四项之一，且须经外部核实实质符合该目的。"
     scopeNote := "仅核对目的归属与外部核验状态，不自动推出个案合法性。"
     externalFacts := ["拟审查制度或行为是否实质符合对应立法目的。"] },
   fun purpose aligned =>
     (FactStatus.ofBool (decide (purpose ∈ legislativePurposes.expected))).and aligned⟩

theorem art1_purpose_alignment_iff (p : LegislativePurpose) (a : FactStatus) :
    purposeAlignment.expected p a = .established ↔ a = .established := by
  cases p <;> cases a <;> decide

/-! ## 第 2 条：资产评估法定定义与六类客体 -/

/-- 第 2 条明列的六类资产评估对象（含“其他经济权益”开放兜底）。 -/
@[legal_model, legal_non_action] inductive AppraisalObject where
  | realEstate
  | movableProperty
  | intangibleAsset
  | enterpriseValue
  | assetLoss
  | otherEconomicInterest
  deriving DecidableEq, Repr

@[legal_model] def appraisalObjects : LegalModel (List AppraisalObject) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 2, "1"⟩,
        "本法所称资产评估（以下称评估），是指评估机构及其评估专业人员根据委托对不动产、动产、无形资产、企业价值、资产损失或者其他经济权益进行评定、估算，并出具评估报告的专业服务行为。"⟩
     methods := [.literal]
     conclusion := "评估客体涵盖不动产、动产、无形资产、企业价值、资产损失及其他经济权益六类。"
     scopeNote := "仅界定本法所称评估的客体范围；其他经济权益须结合个案外部认定。" },
   [.realEstate, .movableProperty, .intangibleAsset,
    .enterpriseValue, .assetLoss, .otherEconomicInterest]⟩

@[legal_model] def appraisalObjectTerms : LegalModel.EnumerationMapping appraisalObjects :=
  { entries := [
      ("不动产", [.realEstate]),
      ("动产", [.movableProperty]),
      ("无形资产", [.intangibleAsset]),
      ("企业价值", [.enterpriseValue]),
      ("资产损失", [.assetLoss]),
      ("其他经济权益", [.otherEconomicInterest])
    ] }

/-- 第 2 条界定资产评估行为的四项构成事实。 -/
@[legal_model] structure AppraisalActivity where
  byInstitutionAndProfessionals : FactStatus
  basedOnEntrustment : FactStatus
  objectKind : Option AppraisalObject
  appraisedAndEstimated : FactStatus
  reportIssued : FactStatus

/-- 判断一项服务行为是否符合第 2 条关于“资产评估”的法定定义。 -/
@[legal_model] def isStatutoryAssetAppraisal : LegalModel (AppraisalActivity → FactStatus) :=
  ⟨{ source := appraisalObjects.reading.source
     methods := [.literal]
     conclusion := "须同时具备评估机构及其评估专业人员主体、根据委托、属于六类客体之一、进行评定估算并出具评估报告五项要件。"
     scopeNote := "仅核对第 2 条定义要件；未出具评估报告的单纯内部测算或非受托估值不满足本条完整定义。"
     externalFacts := ["实施主体身份、委托事实、评估客体类别、评定估算及出具评估报告事实。"] },
   fun act =>
     let objOk := match act.objectKind with
       | none => FactStatus.undetermined
       | some k => FactStatus.ofBool (decide (k ∈ appraisalObjects.expected))
     allEstablished [act.byInstitutionAndProfessionals, act.basedOnEntrustment,
       objOk, act.appraisedAndEstimated, act.reportIssued]⟩

theorem art2_definition_iff (act : AppraisalActivity) :
    isStatutoryAssetAppraisal.expected act = .established ↔
      act.byInstitutionAndProfessionals = .established ∧
      act.basedOnEntrustment = .established ∧
      act.objectKind.isSome = true ∧
      act.appraisedAndEstimated = .established ∧
      act.reportIssued = .established := by
  cases act with
  | mk subj ent obj est rep =>
    cases obj with
    | none =>
      simp [isStatutoryAssetAppraisal, allEstablished, FactStatus.and_eq_established_iff]
    | some k =>
      cases k <;> simp [isStatutoryAssetAppraisal, allEstablished, appraisalObjects,
        FactStatus.ofBool, FactStatus.and_eq_established_iff]

theorem art2_without_report_not_statutory_appraisal
    (subj ent est : FactStatus) (k : Option AppraisalObject) :
    isStatutoryAssetAppraisal.expected ⟨subj, ent, k, est, .negated⟩ = .negated := by
  cases subj <;> cases ent <;> cases est <;> cases k with
  | none => decide
  | some obj => cases obj <;> decide

/-! ## 第 3 条：自愿委托评估与法定评估义务的区分 -/

/-- 第 3 条第 1 款明列的委托主体类别。 -/
@[legal_model, legal_non_action] inductive ClientCategory where
  | naturalPerson
  | legalPerson
  | otherOrganization
  deriving DecidableEq, Repr

@[legal_model] def clientCategories : LegalModel (List ClientCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 3, "1"⟩,
        "自然人、法人或者其他组织需要确定评估对象价值的，可以自愿委托评估机构评估。"⟩
     methods := [.literal]
     conclusion := "自然人、法人和其他组织均享有在需要确定评估对象价值时自愿委托评估机构的许可。"
     scopeNote := "仅限第 3 条第 1 款一般自愿委托，不排斥第 2 款法定评估的强制义务。" },
   [.naturalPerson, .legalPerson, .otherOrganization]⟩

@[legal_model] def clientCategoryTerms : LegalModel.EnumerationMapping clientCategories :=
  { entries := [
      ("自然人", [.naturalPerson]),
      ("法人", [.legalPerson]),
      ("其他组织", [.otherOrganization])
    ] }

/-- 第 3 条两款并行输出：第 1 款自愿委托许可，与第 2 款法定评估强制委托义务。 -/
@[legal_model] structure EntrustmentRegime where
  voluntaryPermitted : FactStatus
  statutoryMandatory : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条两款要件事实。 -/
@[legal_model] structure EntrustmentFacts where
  clientKind : Option ClientCategory
  needsValuation : FactStatus
  involvesStateAssetsOrPublicInterest : FactStatus
  requiredByLawOrAdminReg : FactStatus

@[legal_model] def assessEntrustmentRegime :
    LegalModel (EntrustmentFacts → EntrustmentRegime) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 3, "2"⟩,
        "涉及国有资产或者公共利益等事项，法律、行政法规规定需要评估的（以下称法定评估），应当依法委托评估机构评估。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨clientCategories.reading.source, .relatedProvision,
       "第 3 条第 1 款规定一般情形的自愿委托。"⟩]
     conclusion := "法定评估须同时具备涉国有资产或公共利益等事项以及法律、行政法规规定需要评估两个条件；仅有行政规范性文件或仅涉国有资产而无法律、行政法规规定，不构成第 3 条第 2 款所称法定评估。"
     scopeNote := "不替代具体法律、行政法规对评估范围的界定；部门规章本身不等于本款所称法律、行政法规。"
     externalFacts := ["委托主体类别、确定价值需要、是否涉及国有资产或公共利益等事项、是否存在法律或行政法规要求评估的规定。"] },
   fun f =>
     let subjOk := match f.clientKind with
       | none => FactStatus.undetermined
       | some c => FactStatus.ofBool (decide (c ∈ clientCategories.expected))
     ⟨subjOk.and f.needsValuation,
      f.involvesStateAssetsOrPublicInterest.and f.requiredByLawOrAdminReg⟩⟩

theorem art3_statutory_appraisal_iff (f : EntrustmentFacts) :
    (assessEntrustmentRegime.expected f).statutoryMandatory = .established ↔
      f.involvesStateAssetsOrPublicInterest = .established ∧
      f.requiredByLawOrAdminReg = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem art3_state_asset_without_law_not_statutory
    (c : Option ClientCategory) (need : FactStatus) :
    (assessEntrustmentRegime.expected ⟨c, need, .established, .negated⟩).statutoryMandatory =
      .negated := rfl

theorem art3_voluntary_permitted_iff (c : ClientCategory) (need s l : FactStatus) :
    (assessEntrustmentRegime.expected ⟨some c, need, s, l⟩).voluntaryPermitted = .established ↔
      need = .established := by
  cases c <;> cases need <;>
    simp [assessEntrustmentRegime, clientCategories, FactStatus.ofBool, FactStatus.and]

/-! ## 第 4 条：执业合规原则与依法执业受法律保护 -/

/-- 第 4 条第 1 款与第 2 款所需的核查事实。 -/
@[legal_model] structure PracticePrinciplesFacts where
  subjectVerified : FactStatus
  compliesWithLaw : FactStatus
  compliesWithAdminReg : FactStatus
  compliesWithStandards : FactStatus
  independent : FactStatus
  objective : FactStatus
  impartial : FactStatus

/-- 输出两项状态：满足第 1 款执业原则要求、依法开展业务受第 2 款法律保护。 -/
@[legal_model] structure PracticePrinciplesResult where
  principlesSatisfied : FactStatus
  lawfullyProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessPracticePrinciples :
    LegalModel (PracticePrinciplesFacts → PracticePrinciplesResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 4, "1"⟩,
        "评估机构及其评估专业人员开展业务应当遵守法律、行政法规和评估准则，遵循独立、客观、公正的原则。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_047", "2016-12-01", 4, "2"⟩,
        "评估机构及其评估专业人员依法开展业务，受法律保护。"⟩,
       .relatedProvision, "第 4 条第 2 款以依法开展业务为受法律保护的前提。"⟩]
     conclusion := "开展业务须同时遵守法律、行政法规与评估准则，并遵循独立、客观、公正三项原则；依法开展业务受法律保护。"
     scopeNote := "仅判断原则要件与依法执业保护前提；违法开展业务不受本条第 2 款保护，但不据此自动推断免除其他法定程序保障。"
     externalFacts := ["主体身份与开展业务事实、遵守法律/行政法规/评估准则及独立/客观/公正各要素。"] },
   fun f =>
     let normCompliance := allEstablished
       [f.compliesWithLaw, f.compliesWithAdminReg, f.compliesWithStandards]
     let ethicalPrinciples := allEstablished [f.independent, f.objective, f.impartial]
     ⟨gated f.subjectVerified (normCompliance.and ethicalPrinciples),
      gated f.subjectVerified (f.compliesWithLaw.and f.compliesWithAdminReg)⟩⟩

theorem art4_principles_iff (f : PracticePrinciplesFacts) :
    (assessPracticePrinciples.expected f).principlesSatisfied = .established ↔
      f.subjectVerified = .established ∧
      f.compliesWithLaw = .established ∧ f.compliesWithAdminReg = .established ∧
      f.compliesWithStandards = .established ∧ f.independent = .established ∧
      f.objective = .established ∧ f.impartial = .established := by
  cases f with
  | mk s l r st i o im =>
    cases s <;>
      simp [assessPracticePrinciples, gated, allEstablished,
        FactStatus.and_eq_established_iff, and_assoc]

theorem art4_unlawful_loses_protection (f : PracticePrinciplesFacts)
    (hs : f.subjectVerified = .established) (hl : f.compliesWithLaw = .negated) :
    (assessPracticePrinciples.expected f).principlesSatisfied = .negated ∧
    (assessPracticePrinciples.expected f).lawfullyProtected = .negated := by
  cases f with
  | mk s l r st i o im =>
    simp only at hs hl
    subst hs; subst hl
    cases r <;> cases st <;> cases i <;> cases o <;> cases im <;> decide

/-! ## 第 6 条：评估行业协会设立与双重监督 -/

@[legal_model] structure AssociationSetupFacts where
  byProfessionalField : FactStatus
  lawfullyEstablished : FactStatus
  selfRegulated : FactStatus
  acceptsAdminSupervision : FactStatus
  acceptsPublicSupervision : FactStatus

@[legal_model] def associationCompliance : LegalModel (AssociationSetupFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 6, "1"⟩,
        "评估行业可以按照专业领域依法设立行业协会，实行自律管理，并接受有关评估行政管理部门的监督和社会监督。"⟩
     methods := [.literal]
     conclusion := "行业协会须按专业领域依法设立，实行自律管理，并同时接受有关评估行政管理部门监督和社会监督。"
     scopeNote := "仅核对第 6 条设立与监督基本框架；具体章程核准备案与职责见第 33–38 条。"
     externalFacts := ["按专业领域设立、依法登记成立、实行自律管理、接受行政监督与社会监督事实。"] },
   fun f =>
     allEstablished [f.byProfessionalField, f.lawfullyEstablished, f.selfRegulated,
       f.acceptsAdminSupervision, f.acceptsPublicSupervision]⟩

theorem art6_association_compliance_iff (f : AssociationSetupFacts) :
    associationCompliance.expected f = .established ↔
      f.byProfessionalField = .established ∧ f.lawfullyEstablished = .established ∧
      f.selfRegulated = .established ∧ f.acceptsAdminSupervision = .established ∧
      f.acceptsPublicSupervision = .established := by
  cases f with
  | mk p l s a pub =>
    simp [associationCompliance, allEstablished, FactStatus.and_eq_established_iff]

/-! ## 第 7 条：双层行政监管层级门槛（国务院与设区的市级以上） -/

/-- 第 7 条监管层级纯序数编码（用于刻画“设区的市级以上”门槛，县级及乡级不具本条监管权）。 -/
@[legal_auxiliary "行政层级序数编码，用于比较是否达到设区的市级以上门槛，非第 7 条原文明列枚举"]
inductive SupervisionLevel where
  | stateCouncil
  | provincial
  | prefecturalCity
  | county
  | township
  deriving DecidableEq, Repr

/-- 第 7 条第 1、2 款行政监管权限判断：
- 国务院有关评估行政管理部门按职责分工监管全国评估行业；
- 设区的市级以上地方人民政府有关评估行政管理部门按职责分工监管本行政区域内评估行业；
- 县级及乡级政府部门低于“设区的市级以上”法定门槛。 -/
@[legal_model] def administrativeSupervisionCompetence :
    LegalModel (SupervisionLevel → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 7, "2"⟩,
        "设区的市级以上地方人民政府有关评估行政管理部门按照各自职责分工，对本行政区域内的评估行业进行监督管理。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_047", "2016-12-01", 7, "1"⟩,
        "国务院有关评估行政管理部门按照各自职责分工，对评估行业进行监督管理。"⟩,
       .relatedProvision, "第 7 条第 1 款赋予国务院有关评估行政管理部门全国层面监管职权。"⟩]
     conclusion := "监管主体须为国务院部门或设区的市级以上（含省级、设区的市级）地方政府有关评估行政管理部门，并符合职责分工；地方层面另受本行政区域限制，县级及以下不具本条法定监管权。"
     scopeNote := "仅核对本条法定监管层级、职责分工与地域边界，不判断具体某部委对特定评估专业领域的分工归属。"
     externalFacts := ["监管机关行政层级、是否属于职责分工范围、地方监管对象是否位于本行政区域内。"] },
   fun lvl withinDivision withinTerritory =>
     match lvl with
     | .stateCouncil => withinDivision
     | .provincial | .prefecturalCity => withinDivision.and withinTerritory
     | .county | .township => .negated⟩

theorem art7_county_lacks_supervision_competence (d t : FactStatus) :
    administrativeSupervisionCompetence.expected .county d t = .negated ∧
    administrativeSupervisionCompetence.expected .township d t = .negated := ⟨rfl, rfl⟩

theorem art7_prefectural_and_above_iff (d t : FactStatus) :
    (administrativeSupervisionCompetence.expected .prefecturalCity d t = .established ↔
      d = .established ∧ t = .established) ∧
    (administrativeSupervisionCompetence.expected .provincial d t = .established ↔
      d = .established ∧ t = .established) ∧
    (administrativeSupervisionCompetence.expected .stateCouncil d t = .established ↔
      d = .established) := by
  refine ⟨FactStatus.and_eq_established_iff d t, FactStatus.and_eq_established_iff d t, Iff.rfl⟩

/-! ## 第 9–10 条：评估师资格全国统一考试与名单实时公开 -/

/-- 第 9 条第 1 款（全国性协会组织实施）与第 2 款（高等院校专科以上学历的公民可报考）。 -/
@[legal_model] def examOrganizationValid :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 9, "1"⟩,
        "有关全国性评估行业协会按照国家规定组织实施评估师资格全国统一考试。"⟩
     methods := [.literal]
     conclusion := "评估师资格全国统一考试须由有关全国性评估行业协会按照国家规定组织实施。"
     scopeNote := "地方性评估行业协会不具备本款组织实施全国统一考试的主体资格。"
     externalFacts := ["组织者是否为有关全国性评估行业协会、是否按照国家规定组织实施。"] },
   fun isNationalAssoc followsStateRules => isNationalAssoc.and followsStateRules⟩

@[legal_model] def examEligibility :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 9, "2"⟩,
        "具有高等院校专科以上学历的公民，可以参加评估师资格全国统一考试。"⟩
     methods := [.literal]
     conclusion := "同时具备中国公民身份与高等院校专科以上（含专科）学历，方可依本款参加全国统一考试。"
     scopeNote := "仅核对本款明示的学历与公民身份门槛；其他报考纪律或禁考规则另依国家规定核查。"
     externalFacts := ["报考人是否具有公民身份、是否具有高等院校专科以上学历。"] },
   fun isCitizen hasCollegeDiplomaOrAbove => isCitizen.and hasCollegeDiplomaOrAbove⟩

theorem art9_exam_eligibility_iff (c e : FactStatus) :
    examEligibility.expected c e = .established ↔ c = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff c e

theorem art9_exam_organization_iff (n r : FactStatus) :
    examOrganizationValid.expected n r = .established ↔ n = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff n r

@[legal_model] def appraiserRosterDisclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 10, "1"⟩,
        "有关全国性评估行业协会应当在其网站上公布评估师名单，并实时更新。"⟩
     methods := [.literal]
     conclusion := "有关全国性评估行业协会须在其网站公布评估师名单并保持实时更新，缺一不可。"
     scopeNote := "仅核对名单网站公布与实时更新两项义务，不判断具体名单录入审核程序。"
     externalFacts := ["主体为有关全国性评估行业协会、已在官网公布名单、已实时更新。"] },
   fun isNationalAssoc publishedOnWebsite updatedRealtime =>
     gated isNationalAssoc (publishedOnWebsite.and updatedRealtime)⟩

theorem art10_roster_disclosure_iff (n p u : FactStatus) :
    appraiserRosterDisclosure.expected n p u = .established ↔
      n = .established ∧ p = .established ∧ u = .established := by
  cases n <;> cases p <;> cases u <;> decide

/-! ## 第 11 条：刑罚执行完毕后不满五年的从业禁止（精确公历五年算法） -/

/-- 第 11 条限定的四类过失犯罪职业活动领域。 -/
@[legal_model, legal_non_action] inductive NegligentCrimeDomain where
  | appraisal
  | finance
  | accounting
  | audit
  deriving DecidableEq, Repr

@[legal_model] def negligentCrimeDomains : LegalModel (List NegligentCrimeDomain) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 11, "1"⟩,
        "因故意犯罪或者在从事评估、财务、会计、审计活动中因过失犯罪而受刑事处罚，自刑罚执行完毕之日起不满五年的人员，不得从事评估业务。"⟩
     methods := [.literal]
     conclusion := "过失犯罪仅限从事评估、财务、会计、审计四类活动所犯才触发第 11 条五年从业禁止；其他领域过失犯罪不落入本条。"
     scopeNote := "故意犯罪不限活动领域；本枚举仅限定过失犯罪分支。" },
   [.appraisal, .finance, .accounting, .audit]⟩

@[legal_model] def negligentCrimeDomainTerms :
    LegalModel.EnumerationMapping negligentCrimeDomains :=
  { entries := [
      ("评估", [.appraisal]),
      ("财务", [.finance]),
      ("会计", [.accounting]),
      ("审计", [.audit])
    ] }

/-- 第 11 条从业禁止核验输入。
`sentenceEndDate` 为刑罚执行完毕之日，`checkDate` 为拟从事评估业务之日；
采用 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 按精确公历 5 年（`PeriodSpec.years 5`，
`.excludeStartDay`，`.noRollover`）推算满五年届满日。 -/
@[legal_model] structure CriminalBarInput where
  criminalPunishment : FactStatus
  intentionalCrime : FactStatus
  negligentCrime : FactStatus
  negligentDomain : Option NegligentCrimeDomain
  sentenceEndDate : Option Ymd
  checkDate : Ymd

/-- 计算第 11 条精确公历五年届满日（满五年当日即不再“不满五年”）。 -/
@[legal_model] def art11FiveYearExpiry : LegalModel (Ymd → TimeOutcome Ymd) :=
  ⟨{ source := negligentCrimeDomains.reading.source
     methods := [.literal]
     conclusion := "自刑罚执行完毕之日起满五年采用精确公历五年计算（跨闰年为 1826 或 1827 日），不得以固定 1825 日近似替代。"
     scopeNote := "仅计算“自刑罚执行完毕之日起满五年”的公历对应日，不顺延法定节假日。"
     assumptions := ["起算日不含刑罚执行完毕当日（与《民法典》第 201–202 条公历年周年口径一致），届满日即满五年整。"]
     externalFacts := ["刑罚执行完毕的真实公历日期。"] },
   fun endDay =>
     computePeriodEnd endDay (.years 5) .excludeStartDay .noRollover (fun _ => .workday)⟩

/-- 第 11 条从业禁止判断：返回 `.established` 表示依法不得从事评估业务，
`.negated` 表示未触发本条禁止，`.undetermined` 表示日期无效、时序倒置或关键事实未决。 -/
@[legal_model] def criminalPracticeBar : LegalModel (CriminalBarInput → FactStatus) :=
  ⟨{ source := negligentCrimeDomains.reading.source
     methods := [.literal]
     conclusion := "受刑事处罚且属于（任一故意犯罪，或从事评估/财务/会计/审计活动中的过失犯罪），且拟执业日在刑罚执行完毕日起精确公历五年届满日之前（严格早于届满日），则不得从事评估业务。"
     scopeNote := "仅判断第 11 条五年从业禁止；第 45 条签署虚假评估报告构成犯罪的终身禁业另在责任模块叠加核查。"
     assumptions := ["刑罚执行完毕日早于或等于核查日才进入期间比较；核查日早于刑罚执行完毕日（尚在服刑或数据倒置）返回未定。"]
     externalFacts := ["是否受刑事处罚、犯罪主观罪过形态、过失犯罪所涉活动领域、刑罚执行完毕公历日期及核查公历日期。"] },
   fun inp =>
     let negligentQualifies :=
       match inp.negligentDomain with
       | none => FactStatus.negated
       | some d => FactStatus.ofBool (decide (d ∈ negligentCrimeDomains.expected))
     let crimeQualifies :=
       inp.criminalPunishment.and
         (inp.intentionalCrime.or (inp.negligentCrime.and negligentQualifies))
     match crimeQualifies with
     | .negated => .negated
     | .undetermined => .undetermined
     | .established =>
       match inp.sentenceEndDate with
       | none => .undetermined
       | some startDay =>
         if !startDay.valid || !inp.checkDate.valid || inp.checkDate.lt startDay then
           .undetermined
         else
           match art11FiveYearExpiry.expected startDay with
           | .unknown _ => .undetermined
           | .determined expiryDay => FactStatus.ofBool (inp.checkDate.lt expiryDay)⟩

theorem art11_non_covered_negligent_crime_not_barred
    (endDay : Option Ymd) (chk : Ymd) :
    criminalPracticeBar.expected
      ⟨.established, .negated, .established, none, endDay, chk⟩ = .negated := rfl

theorem art11_calendar_five_year_leap_divergence :
    let startDay : Ymd := { year := 2021, month := 3, day := 1 }
    let day1825 : Ymd := { year := 2026, month := 2, day := 28 }
    let exactFiveYears : Ymd := { year := 2026, month := 3, day := 1 }
    day1825.toOrdinal - startDay.toOrdinal = 1825 ∧
    exactFiveYears.toOrdinal - startDay.toOrdinal = 1826 ∧
    criminalPracticeBar.expected
      ⟨.established, .established, .negated, none, some startDay, day1825⟩ = .established ∧
    criminalPracticeBar.expected
      ⟨.established, .established, .negated, none, some startDay, exactFiveYears⟩ = .negated := by
  decide

theorem art11_audit_negligence_barred_exact_boundary :
    let startDay : Ymd := { year := 2020, month := 6, day := 15 }
    let beforeExpiry : Ymd := { year := 2025, month := 6, day := 14 }
    let onExpiry : Ymd := { year := 2025, month := 6, day := 15 }
    criminalPracticeBar.expected
      ⟨.established, .negated, .established, some .audit, some startDay, beforeExpiry⟩ =
        .established ∧
    criminalPracticeBar.expected
      ⟨.established, .negated, .established, some .audit, some startDay, onExpiry⟩ =
        .negated := by
  decide

/-! ## 第 12 条：评估专业人员的五项法定权利 -/

/-- 第 12 条明列的评估专业人员五项权利。 -/
@[legal_model, legal_non_action] inductive ProfessionalRight where
  | demandMaterialsAndAssistance
  | inspectPublicAndOrgRecords
  | refuseIllegalInterference
  | lawfullySignReport
  | otherStatutoryRights
  deriving DecidableEq, Repr

@[legal_model] def professionalRights : LegalModel (List ProfessionalRight) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 12, "1"⟩,
        "评估专业人员享有下列权利："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 12, "1.1"⟩,
         "（一）要求委托人提供相关的权属证明、财务会计信息和其他资料，以及为执行公允的评估程序所需的必要协助；"⟩,
        .relatedProvision, "第 12 条第 1 项权利。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 12, "1.2"⟩,
         "（二）依法向有关国家机关或者其他组织查阅从事业务所需的文件、证明和资料；"⟩,
        .relatedProvision, "第 12 条第 2 项权利。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 12, "1.3"⟩,
         "（三）拒绝委托人或者其他组织、个人对评估行为和评估结果的非法干预；"⟩,
        .relatedProvision, "第 12 条第 3 项权利。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 12, "1.4"⟩,
         "（四）依法签署评估报告；"⟩,
        .relatedProvision, "第 12 条第 4 项权利。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 12, "1.5"⟩,
         "（五）法律、行政法规规定的其他权利。"⟩,
        .relatedProvision, "第 12 条第 5 项开放兜底权利。"⟩]
     conclusion := "评估专业人员享有要求提供资料与必要协助、依法查阅档案资料、拒绝非法干预、依法签署报告及法律行政法规规定的其他权利。"
     scopeNote := "第 5 项“其他权利”须另有明确法律或行政法规依据，不得凭兜底项虚构权利。" },
   [.demandMaterialsAndAssistance, .inspectPublicAndOrgRecords,
    .refuseIllegalInterference, .lawfullySignReport, .otherStatutoryRights]⟩

@[legal_model] def professionalRightTerms :
    LegalModel.EnumerationMapping professionalRights :=
  { entries := [
      ("要求委托人提供相关的权属证明", [.demandMaterialsAndAssistance]),
      ("依法向有关国家机关或者其他组织查阅", [.inspectPublicAndOrgRecords]),
      ("拒绝委托人或者其他组织、个人对评估行为和评估结果的非法干预",
        [.refuseIllegalInterference]),
      ("依法签署评估报告", [.lawfullySignReport]),
      ("法律、行政法规规定的其他权利", [.otherStatutoryRights])
    ] }

/-- 核查评估专业人员行使第 12 条具体权利的前提条件。 -/
@[legal_model] def professionalRightExercise :
    LegalModel (FactStatus → ProfessionalRight → FactStatus → FactStatus) :=
  ⟨{ source := professionalRights.reading.source
     methods := [.literal, .systematic]
     supporting := professionalRights.reading.supporting
     conclusion := "已核实评估专业人员身份且个案前提（如资料与业务相关、存在非法干预或另有法律行政法规规定）成立时，方确认享有对应权利。"
     scopeNote := "第 4 项“依法签署评估报告”仍须满足第 14 条实际承办及第 27、28 条法定签章要求。"
     externalFacts := ["评估专业人员身份、所主张具体权利对应的个案前提条件。"] },
   fun isProf right premise =>
     gated isProf ((FactStatus.ofBool (decide (right ∈ professionalRights.expected))).and premise)⟩

theorem art12_right_exercise_iff (isProf premise : FactStatus) (r : ProfessionalRight) :
    professionalRightExercise.expected isProf r premise = .established ↔
      isProf = .established ∧ premise = .established := by
  cases isProf <;> cases r <;> cases premise <;> decide

/-! ## 第 13 条：评估专业人员的八项法定义务 -/

/-- 第 13 条明列的评估专业人员八项法定义务。 -/
@[legal_model, legal_non_action] inductive ProfessionalDuty where
  | honestyAndIndependence
  | standardsAndDiligence
  | continuingEducation
  | verifyMaterials
  | confidentiality
  | recusalForConflict
  | selfRegulationCompliance
  | otherStatutoryDuties
  deriving DecidableEq, Repr

@[legal_model] def professionalDuties : LegalModel (List ProfessionalDuty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1"⟩,
        "评估专业人员应当履行下列义务："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.1"⟩,
         "（一）诚实守信，依法独立、客观、公正从事业务；"⟩,
        .relatedProvision, "第 13 条第 1 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.2"⟩,
         "（二）遵守评估准则，履行调查职责，独立分析估算，勤勉谨慎从事业务；"⟩,
        .relatedProvision, "第 13 条第 2 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.3"⟩,
         "（三）完成规定的继续教育，保持和提高专业能力；"⟩,
        .relatedProvision, "第 13 条第 3 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.4"⟩,
         "（四）对评估活动中使用的有关文件、证明和资料的真实性、准确性、完整性进行核查和验证；"⟩,
        .relatedProvision, "第 13 条第 4 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.5"⟩,
         "（五）对评估活动中知悉的国家秘密、商业秘密和个人隐私予以保密；"⟩,
        .relatedProvision, "第 13 条第 5 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.6"⟩,
         "（六）与委托人或者其他相关当事人及评估对象有利害关系的，应当回避；"⟩,
        .relatedProvision, "第 13 条第 6 项回避义务。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.7"⟩,
         "（七）接受行业协会的自律管理，履行行业协会章程规定的义务；"⟩,
        .relatedProvision, "第 13 条第 7 项。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.8"⟩,
         "（八）法律、行政法规规定的其他义务。"⟩,
        .relatedProvision, "第 13 条第 8 项兜底义务。"⟩]
     conclusion := "评估专业人员须履行诚实独立、遵守准则勤勉调查、继续教育、资料核查验证、三类秘密保密、利害关系回避、接受自律管理及其他法定义务。"
     scopeNote := "第 13 条第 5 项明列国家秘密、商业秘密和个人隐私三类保密客体；第 6 项利害关系涵括与委托人、其他相关当事人及评估对象任一存在利害关系的情形。" },
   [.honestyAndIndependence, .standardsAndDiligence, .continuingEducation,
    .verifyMaterials, .confidentiality, .recusalForConflict,
    .selfRegulationCompliance, .otherStatutoryDuties]⟩

@[legal_model] def professionalDutyTerms :
    LegalModel.EnumerationMapping professionalDuties :=
  { entries := [
      ("诚实守信", [.honestyAndIndependence]),
      ("遵守评估准则", [.standardsAndDiligence]),
      ("完成规定的继续教育", [.continuingEducation]),
      ("核查和验证", [.verifyMaterials]),
      ("国家秘密、商业秘密和个人隐私", [.confidentiality]),
      ("应当回避", [.recusalForConflict]),
      ("接受行业协会的自律管理", [.selfRegulationCompliance]),
      ("法律、行政法规规定的其他义务", [.otherStatutoryDuties])
    ] }

/-- 第 13 条第 6 项利害关系回避与第 5 项保密义务的专项要件核查。 -/
@[legal_model] structure ProfessionalDutyCheck where
  recusalTriggered : FactStatus
  confidentialityApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessRecusalAndConfidentiality :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → ProfessionalDutyCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.6"⟩,
        "（六）与委托人或者其他相关当事人及评估对象有利害关系的，应当回避；"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 13, "1.5"⟩,
         "（五）对评估活动中知悉的国家秘密、商业秘密和个人隐私予以保密；"⟩,
        .relatedProvision, "第 13 条第 5 项三类保密客体。"⟩,
       ⟨⟨⟨.registered "cn_05_047", "2016-12-01", 24, "2"⟩,
         "委托人有权要求与相关当事人及评估对象有利害关系的评估专业人员回避。"⟩,
        .relatedProvision, "第 24 条第 2 款赋予委托人对应的回避请求权。"⟩]
     conclusion := "评估专业人员与委托人、其他相关当事人或评估对象任一方存在利害关系即应主动回避；评估活动中知悉国家秘密、商业秘密或个人隐私任一类别均须保密。"
     scopeNote := "仅核对第 13 条第 5、6 项触发条件，不认定具体利害关系或秘密密级。"
     externalFacts := ["专业人员身份、与委托人/其他相关当事人/评估对象的利害关系、评估活动中是否知悉国家秘密/商业秘密/个人隐私。"] },
   fun isProf conflictClient conflictOtherParty conflictObject
       stateSecret tradeSecret personalPrivacy =>
     ⟨gated isProf (anyEstablished [conflictClient, conflictOtherParty, conflictObject]),
      gated isProf (anyEstablished [stateSecret, tradeSecret, personalPrivacy])⟩⟩

theorem art13_recusal_iff (p c o a s t pr : FactStatus) :
    (assessRecusalAndConfidentiality.expected p c o a s t pr).recusalTriggered = .established ↔
      p = .established ∧ (c = .established ∨ o = .established ∨ a = .established) := by
  cases p <;>
    simp [assessRecusalAndConfidentiality, gated, anyEstablished, or_eq_established_iff]

theorem art13_confidentiality_iff (p c o a s t pr : FactStatus) :
    (assessRecusalAndConfidentiality.expected p c o a s t pr).confidentialityApplies =
        .established ↔
      p = .established ∧ (s = .established ∨ t = .established ∨ pr = .established) := by
  cases p <;>
    simp [assessRecusalAndConfidentiality, gated, anyEstablished, or_eq_established_iff]

-- 条文编号与款项逐项核对回归
example :
    [legislativePurposes.reading.source, appraisalObjects.reading.source,
     clientCategories.reading.source, assessEntrustmentRegime.reading.source,
     assessPracticePrinciples.reading.source, associationCompliance.reading.source,
     administrativeSupervisionCompetence.reading.source, examOrganizationValid.reading.source,
     examEligibility.reading.source, appraiserRosterDisclosure.reading.source,
     negligentCrimeDomains.reading.source, professionalRights.reading.source,
     professionalDuties.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(1, "1"), (2, "1"), (3, "1"), (3, "2"), (4, "1"), (6, "1"),
     (7, "2"), (9, "1"), (9, "2"), (10, "1"), (11, "1"), (12, "1"), (13, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art1_purpose_alignment_negated_iff (p : LegislativePurpose) (a : FactStatus) :
    purposeAlignment.expected p a = .negated ↔ a = .negated := by
  cases p <;>
    simp [purposeAlignment, legislativePurposes, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art2_definition_negated_iff (act : AppraisalActivity) :
    isStatutoryAssetAppraisal.expected act = .negated ↔
      act.byInstitutionAndProfessionals = .negated ∨
      act.basedOnEntrustment = .negated ∨
      act.appraisedAndEstimated = .negated ∨
      act.reportIssued = .negated := by
  cases hk : act.objectKind with
  | none =>
    simp [isStatutoryAssetAppraisal, allEstablished, hk, FactStatus.and_eq_negated_iff]
  | some k =>
    cases k <;>
      simp [isStatutoryAssetAppraisal, appraisalObjects, allEstablished, hk,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art3_entrustment_regime_tristate_iff (f : EntrustmentFacts) :
    ((assessEntrustmentRegime.expected f).voluntaryPermitted = .established ↔
      f.clientKind.isSome = true ∧ f.needsValuation = .established) ∧
    ((assessEntrustmentRegime.expected f).voluntaryPermitted = .negated ↔
      f.needsValuation = .negated) ∧
    ((assessEntrustmentRegime.expected f).statutoryMandatory = .negated ↔
      f.involvesStateAssetsOrPublicInterest = .negated ∨
      f.requiredByLawOrAdminReg = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hc : f.clientKind with
    | none => simp [assessEntrustmentRegime, hc, FactStatus.and_eq_established_iff]
    | some c =>
      cases c <;>
        simp [assessEntrustmentRegime, clientCategories, hc,
          FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]
  · cases hc : f.clientKind with
    | none => simp [assessEntrustmentRegime, hc, FactStatus.and_eq_negated_iff]
    | some c =>
      cases c <;>
        simp [assessEntrustmentRegime, clientCategories, hc,
          FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  · simp [assessEntrustmentRegime, FactStatus.and_eq_negated_iff]

theorem art4_principles_tristate_iff (f : PracticePrinciplesFacts) :
    (f.subjectVerified ≠ .established →
      assessPracticePrinciples.expected f = ⟨.undetermined, .undetermined⟩) ∧
    ((assessPracticePrinciples.expected f).principlesSatisfied = .negated ↔
      f.subjectVerified = .established ∧
      (f.compliesWithLaw = .negated ∨ f.compliesWithAdminReg = .negated ∨
       f.compliesWithStandards = .negated ∨ f.independent = .negated ∨
       f.objective = .negated ∨ f.impartial = .negated)) ∧
    ((assessPracticePrinciples.expected f).lawfullyProtected = .established ↔
      f.subjectVerified = .established ∧
      f.compliesWithLaw = .established ∧ f.compliesWithAdminReg = .established) ∧
    ((assessPracticePrinciples.expected f).lawfullyProtected = .negated ↔
      f.subjectVerified = .established ∧
      (f.compliesWithLaw = .negated ∨ f.compliesWithAdminReg = .negated)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases hs : f.subjectVerified
    · exact absurd hs hne
    · simp [assessPracticePrinciples, gated, hs]
    · simp [assessPracticePrinciples, gated, hs]
  · cases hs : f.subjectVerified <;>
      simp [assessPracticePrinciples, gated, allEstablished, hs,
        FactStatus.and_eq_negated_iff, or_assoc]
  · cases hs : f.subjectVerified <;>
      simp [assessPracticePrinciples, gated, hs, FactStatus.and_eq_established_iff]
  · cases hs : f.subjectVerified <;>
      simp [assessPracticePrinciples, gated, hs, FactStatus.and_eq_negated_iff]

theorem art6_association_compliance_negated_iff (f : AssociationSetupFacts) :
    associationCompliance.expected f = .negated ↔
      f.byProfessionalField = .negated ∨
      f.lawfullyEstablished = .negated ∨
      f.selfRegulated = .negated ∨
      f.acceptsAdminSupervision = .negated ∨
      f.acceptsPublicSupervision = .negated := by
  simp [associationCompliance, allEstablished, FactStatus.and_eq_negated_iff]

theorem art7_supervision_competence_tristate_iff (lvl : SupervisionLevel) (d t : FactStatus) :
    (administrativeSupervisionCompetence.expected lvl d t = .established ↔
      match lvl with
      | .stateCouncil => d = .established
      | .provincial | .prefecturalCity => d = .established ∧ t = .established
      | .county | .township => False) ∧
    (administrativeSupervisionCompetence.expected lvl d t = .negated ↔
      match lvl with
      | .stateCouncil => d = .negated
      | .provincial | .prefecturalCity => d = .negated ∨ t = .negated
      | .county | .township => True) := by
  constructor
  · cases lvl <;>
      simp [administrativeSupervisionCompetence, FactStatus.and_eq_established_iff]
  · cases lvl <;>
      simp [administrativeSupervisionCompetence, FactStatus.and_eq_negated_iff]

theorem art9_exam_eligibility_negated_iff (c e : FactStatus) :
    examEligibility.expected c e = .negated ↔ c = .negated ∨ e = .negated := by
  simp [examEligibility, FactStatus.and_eq_negated_iff]

theorem art9_exam_eligibility_tristate_iff (c e : FactStatus) :
    (examEligibility.expected c e = .established ↔ c = .established ∧ e = .established) ∧
    (examEligibility.expected c e = .negated ↔ c = .negated ∨ e = .negated) ∧
    (examEligibility.expected .established e = e) := by
  refine ⟨art9_exam_eligibility_iff c e, art9_exam_eligibility_negated_iff c e, ?_⟩
  cases e <;> decide

theorem art9_exam_organization_negated_iff (n r : FactStatus) :
    examOrganizationValid.expected n r = .negated ↔ n = .negated ∨ r = .negated := by
  simp [examOrganizationValid, FactStatus.and_eq_negated_iff]

theorem art10_roster_disclosure_negated_iff (n p u : FactStatus) :
    (appraiserRosterDisclosure.expected n p u = .negated ↔
      n = .established ∧ (p = .negated ∨ u = .negated)) ∧
    (n ≠ .established → appraiserRosterDisclosure.expected n p u = .undetermined) := by
  constructor
  · cases n <;> simp [appraiserRosterDisclosure, gated, FactStatus.and_eq_negated_iff]
  · intro hne
    cases n
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art11_criminal_practice_bar_tristate_iff (inp : CriminalBarInput) (startDay expiryDay : Ymd)
    (hs : inp.sentenceEndDate = some startDay)
    (hvalid : startDay.valid = true ∧ inp.checkDate.valid = true ∧ inp.checkDate.lt startDay = false)
    (hexp : art11FiveYearExpiry.expected startDay = .determined expiryDay) :
    (criminalPracticeBar.expected inp = .established ↔
      inp.criminalPunishment = .established ∧
      (inp.intentionalCrime = .established ∨
        (inp.negligentCrime = .established ∧ inp.negligentDomain.isSome = true)) ∧
      inp.checkDate.lt expiryDay = true) ∧
    (criminalPracticeBar.expected inp = .negated ↔
      inp.criminalPunishment = .negated ∨
      (inp.intentionalCrime = .negated ∧
        (inp.negligentCrime = .negated ∨ inp.negligentDomain = none)) ∨
      (inp.criminalPunishment = .established ∧
        (inp.intentionalCrime = .established ∨
          (inp.negligentCrime = .established ∧ inp.negligentDomain.isSome = true)) ∧
        inp.checkDate.lt expiryDay = false)) := by
  rcases hvalid with ⟨hsv, hcv, hord⟩
  cases hnd : inp.negligentDomain with
  | none =>
    cases hcp : inp.criminalPunishment <;>
    cases hi : inp.intentionalCrime <;>
    cases hn : inp.negligentCrime <;>
      simp [criminalPracticeBar, hs, hnd, hcp, hi, hn, hsv, hcv, hord, hexp,
        FactStatus.and, FactStatus.or, FactStatus.ofBool_eq_established_iff,
        FactStatus.ofBool_eq_negated_iff]
  | some d =>
    have hmem : FactStatus.ofBool (decide (d ∈ negligentCrimeDomains.expected)) = .established := by
      cases d <;> decide
    cases hcp : inp.criminalPunishment <;>
    cases hi : inp.intentionalCrime <;>
    cases hn : inp.negligentCrime <;>
      simp [criminalPracticeBar, hs, hnd, hmem, hcp, hi, hn, hsv, hcv, hord, hexp,
        FactStatus.and, FactStatus.or, FactStatus.ofBool_eq_established_iff,
        FactStatus.ofBool_eq_negated_iff]

theorem art12_right_exercise_negated_iff (isProf premise : FactStatus) (r : ProfessionalRight) :
    (professionalRightExercise.expected isProf r premise = .negated ↔
      isProf = .established ∧ premise = .negated) ∧
    (isProf ≠ .established → professionalRightExercise.expected isProf r premise = .undetermined) := by
  constructor
  · cases isProf <;> cases r <;>
      simp [professionalRightExercise, professionalRights, gated,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  · intro hne
    cases isProf
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art13_recusal_and_confidentiality_negated_iff (p c o a s t pr : FactStatus) :
    (p ≠ .established →
      assessRecusalAndConfidentiality.expected p c o a s t pr = ⟨.undetermined, .undetermined⟩) ∧
    ((assessRecusalAndConfidentiality.expected p c o a s t pr).recusalTriggered = .negated ↔
      p = .established ∧ c = .negated ∧ o = .negated ∧ a = .negated) ∧
    ((assessRecusalAndConfidentiality.expected p c o a s t pr).confidentialityApplies = .negated ↔
      p = .established ∧ s = .negated ∧ t = .negated ∧ pr = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases p
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases p <;>
      simp [assessRecusalAndConfidentiality, gated, anyEstablished, FactStatus.or_eq_negated_iff]
  · cases p <;>
      simp [assessRecusalAndConfidentiality, gated, anyEstablished, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalGeneral
