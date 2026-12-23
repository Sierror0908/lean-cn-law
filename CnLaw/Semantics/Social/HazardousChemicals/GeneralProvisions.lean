import CnLaw.Semantics.Social.HazardousChemicals.Common
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国危险化学品安全法》第一章 总则（第 1–15 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，对第一章总则全部 15 条进行纯内核三态形式化建模与全称双向性质证明。

## 规则覆盖与关键边界
- 第 1–4 条：立法目的与四重法益目标、生产/储存/使用/经营/运输五环节适用范围与废弃危化品处置环保法转致、危险化学品五类危险特性及三类危害对象定义与目录管理制度、党的领导/三管三必须及五方共治机制。
- 第 5–6 条：危险化学品单位全员安全责任制、双重预防机制、主要负责人全面负责及从业人员考核/持证资格硬门槛；国家禁止生产使用经营的绝对禁令与限制性使用禁令。
- 第 7–9 条：应急管理、公安、市场监管、生态环境、交通运输/铁路/民航/邮政、卫生健康、自然资源、工业和信息化、海关及其他部门十类法定监管职责分工与新兴行业县级以上政府指定兜底；六项监督检查权、主要负责人批准查封扣押要件、检查人员不少于 2 人及亮证义务与配合义务；县级以上政府协调机制与部门信息共享、违法线索移交义务。
- 第 10–15 条：违法行为与事故隐患举报权、有功奖励及严格保密义务；电子标识全生命周期信息化监管与化工园区安全机构及互联互通；先进技术与专门储存统一配送集中销售鼓励；重大危险源登记建档评估监控预案责任制、港区内外双轨备案与“数量等于或者超过临界量”精确定义；多主体安全宣传与舆论监督；突出贡献表彰奖励。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.GeneralProvisions

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第一条至第四条：立法宗旨、适用范围、定义与管理原则 -/

/-- 第一条：立法目的涵盖加强安全管理、预防减少事故、保障健康生命财产安全与保护生态环境。 -/
@[legal_model] def art1PurposeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 1, "1"⟩
      "为了加强危险化学品的安全管理，预防和减少危险化学品事故，保障人民群众身体健康、生命安全和财产安全，保护生态环境，制定本法。")
    "判断涉危化品安全管理措施或解释口径是否同时契合安全管理预防事故、健康生命安全、财产安全及生态环境保护四项立法目标。"
    "立法目的条款用于体系解释与目的解释指引，不单独创设具体行政处罚。"
    (fun safetyPrevention healthAndLife propertySafety ecoProtection =>
      safetyPrevention.and (healthAndLife.and (propertySafety.and ecoProtection)))
    (externalFacts := ["措施是否服务于危化品安全管理与事故预防、人民健康生命安全、财产安全及生态环境保护。"])

/-- 第一条：立法目的四目标合取全称充要条件。 -/
theorem art1_purpose_iff (s h p e : FactStatus) :
    (art1PurposeModel.expected s h p e = .established ↔
      s = .established ∧ h = .established ∧ p = .established ∧ e = .established) ∧
    (art1PurposeModel.expected s h p e = .negated ↔
      s = .negated ∨ h = .negated ∨ p = .negated ∨ e = .negated) := by
  simp [art1PurposeModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二条：五环节安全管理适用本法；废弃危险化学品处置适用生态环境保护有关法律行政法规。 -/
@[legal_model] def art2ScopeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 2, "1"⟩ "危险化学品生产、储存、使用、经营和运输的安全管理，适用本法。")
    "生产、储存、使用、经营或运输任一环节的安全管理落入本法一般适用范围；废弃危险化学品处置分流适用生态环境保护法及国家有关规定。"
    "两项输出分别刻画第一款五环节适用触发与第二款废弃危化品处置专门法转致；附则例外见第 121–122 条。"
    (fun prod stor use op trans wasteDisposal =>
      (prod.or (stor.or (use.or (op.or trans))), wasteDisposal))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 2, "2"⟩ "废弃危险化学品的处置，依照有关生态环境保护的法律、行政法规和国家有关规定执行。")
        "第二款：废弃危险化学品处置的生态环境法转致。"])
    (externalFacts := ["涉案活动是否属于危险化学品生产、储存、使用、经营、运输，或是否属于废弃危险化学品处置。"])

/-- 第二条：五环节适用与废弃危化品处置分流双输出全称充要条件。 -/
theorem art2_scope_iff (pr st u op tr w : FactStatus) :
    ((art2ScopeModel.expected pr st u op tr w).1 = .established ↔
      pr = .established ∨ st = .established ∨ u = .established ∨ op = .established ∨ tr = .established) ∧
    ((art2ScopeModel.expected pr st u op tr w).1 = .negated ↔
      pr = .negated ∧ st = .negated ∧ u = .negated ∧ op = .negated ∧ tr = .negated) ∧
    ((art2ScopeModel.expected pr st u op tr w).2 = .established ↔ w = .established) ∧
    ((art2ScopeModel.expected pr st u op tr w).2 = .negated ↔ w = .negated) := by
  simp [art2ScopeModel, LegalModel.literal, or_est_iff, or_neg_iff]

/-- 第三条：危险化学品法定实质界定及国家目录管理制度。 -/
@[legal_model] def art3DefinitionAndCatalogueModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 3, "1"⟩
      "本法所称危险化学品，是指具有毒害、腐蚀、爆炸、燃烧、助燃等性质，对人体、设施、生态环境具有危害的剧毒化学品和其他化学品。")
    "危险化学品须同时具备毒害/腐蚀/爆炸/燃烧/助燃等危险性质且对人体、设施或生态环境具有危害；国家实行由国务院应急管理部门会同多部门确定、公布并适时调整的目录管理制度。"
    "两项输出分别刻画实质危险属性要件与第二款目录管理制度合规（是否依据鉴定分类标准并由法定部门协同公布调整）。"
    (fun hasHazardProperty harmsTarget inOfficialCatalogue jointStandardProcedure =>
      (hasHazardProperty.and harmsTarget, inOfficialCatalogue.and jointStandardProcedure))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 3, "2"⟩
        "国家建立健全危险化学品目录管理制度。危险化学品目录，由国务院应急管理部门会同工业和信息化、公安、生态环境、交通运输、农业农村、卫生健康、海关、市场监督管理、铁路、民用航空等部门，根据化学品危险特性的鉴定和分类标准确定、公布，并适时调整。")
        "第二款：危险化学品目录由国务院应急管理部门会同十部门制定公布与动态调整。"])
    (externalFacts := ["化学品是否具毒害/腐蚀/爆炸/燃烧/助燃等性质、是否对人体/设施/生态环境具危害、是否列入官方目录及目录制定程序是否合规。"])

/-- 第三条：危险化学品界定与目录程序双输出全称充要条件。 -/
theorem art3_definition_and_catalogue_iff (hp ht cat proc : FactStatus) :
    ((art3DefinitionAndCatalogueModel.expected hp ht cat proc).1 = .established ↔
      hp = .established ∧ ht = .established) ∧
    ((art3DefinitionAndCatalogueModel.expected hp ht cat proc).1 = .negated ↔
      hp = .negated ∨ ht = .negated) ∧
    ((art3DefinitionAndCatalogueModel.expected hp ht cat proc).2 = .established ↔
      cat = .established ∧ proc = .established) ∧
    ((art3DefinitionAndCatalogueModel.expected hp ht cat proc).2 = .negated ↔
      cat = .negated ∨ proc = .negated) := by
  simp [art3DefinitionAndCatalogueModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第四条：党的领导、安全方针、“三管三必须”及五方共治机制。 -/
@[legal_model] def art4GovernancePrinciplesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 4, "3"⟩
      "危险化学品安全管理工作实行管行业必须管安全、管业务必须管安全、管生产经营必须管安全，强化和落实单位主体责任与政府监管责任，建立单位负责、职工参与、政府监管、行业自律、社会监督的机制。")
    "危险化学品安全管理须统筹坚持党的领导、安全第一预防为主综合治理方针、三管三必须责任落实及五方共治机制。"
    "将三款原则整合为治理合规四要素合取，保留未决事实状态。"
    (fun partyLeadership safetyPolicy threeMustResponsibilities fivePartyMechanism =>
      partyLeadership.and (safetyPolicy.and (threeMustResponsibilities.and fivePartyMechanism)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 4, "1"⟩ "危险化学品安全管理工作坚持中国共产党的领导。")
        "第一款：坚持中国共产党的领导。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 4, "2"⟩
        "危险化学品安全管理工作应当坚持人民至上、生命至上，贯彻总体国家安全观，统筹发展和安全，坚持安全第一、预防为主、综合治理的方针，从源头上防范化解重大安全风险。")
        "第二款：人民至上生命至上与源头防范方针。"])
    (externalFacts := ["管理工作是否坚持党的领导、贯彻安全方针、落实三管三必须主体/监管责任及建立五方共治机制。"])

/-- 第四条：安全管理治理原则四要素全称充要条件。 -/
theorem art4_governance_principles_iff (pl sp tm fm : FactStatus) :
    (art4GovernancePrinciplesModel.expected pl sp tm fm = .established ↔
      pl = .established ∧ sp = .established ∧ tm = .established ∧ fm = .established) ∧
    (art4GovernancePrinciplesModel.expected pl sp tm fm = .negated ↔
      pl = .negated ∨ sp = .negated ∨ tm = .negated ∨ fm = .negated) := by
  simp [art4GovernancePrinciplesModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第五条至第六条：单位主体责任与禁止限制目录 -/

/-- 第五条：危险化学品单位主体责任、安全条件及从业人员培训考核与岗位资格。 -/
@[legal_model] structure UnitComplianceFacts where
  isHazardousUnit : FactStatus
  allStaffRespAndDualPrevention : FactStatus
  leaderAccountable : FactStatus
  statutoryConditionsAndRules : FactStatus
  ppeAndWorkInjuryInsurance : FactStatus
  trainedAndPassedExam : FactStatus
  postRequiresQualification : FactStatus
  holdsRequiredQualification : FactStatus

/-- 第五条：非危险化学品单位不触发本条义务；属于危险化学品单位时，须同时满足全员责任制与双重预防、
主要负责人负责、安全条件与规章、劳防用品与工伤保险、培训考核合格上岗；对有资格要求的岗位还须配备持证人员。 -/
@[legal_model] def art5UnitResponsibilityModel :
    LegalModel (UnitComplianceFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 5, "1"⟩
      "生产、储存、使用、经营、运输危险化学品的企业、学校、科研机构、医疗机构、检测机构、检验机构等单位（以下统称危险化学品单位）应当实行全员安全生产责任制，构建安全风险分级管控和隐患排查治理双重预防机制，加强安全生产标准化、信息化建设，其主要负责人对本单位的危险化学品安全生产工作全面负责。")
    "危险化学品单位须落实第一款全员责任制、双重预防机制与主要负责人全面负责，并满足第二款安全条件、规章制度、劳防与工伤保险、从业人员考核合格及有资格要求岗位持证配备。"
    "输出二元组分别核验（1）单位组织制度与安全保障合规；（2）从业人员考核合格及特岗资格合规。"
    (fun f =>
      let orgOk :=
        f.isHazardousUnit.not.or
          (f.allStaffRespAndDualPrevention.and
            (f.leaderAccountable.and
              (f.statutoryConditionsAndRules.and f.ppeAndWorkInjuryInsurance)))
      let staffOk :=
        f.isHazardousUnit.not.or
          (f.trainedAndPassedExam.and
            (f.postRequiresQualification.not.or f.holdsRequiredQualification))
      (orgOk, staffOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 5, "2"⟩
        "危险化学品单位应当具备法律、行政法规规定和国家标准、行业标准要求的安全条件，建立健全安全管理规章制度和岗位安全责任制度，对从业人员进行安全生产教育和培训，为从业人员提供符合国家标准或者行业标准的劳动防护用品，依法参加工伤保险。从业人员应当接受教育和培训，考核合格后上岗作业；对有资格要求的岗位，应当配备依法取得相应资格的人员。")
        "第二款：安全条件、培训考核上岗与有资格要求岗位持证配备。"])
    (externalFacts := ["是否属于危险化学品单位、全员责任制与双重预防建设、主要负责人履职、安全条件、劳防用品与工伤保险、从业人员培训考核及岗位法定资格要求。"])

/-- 第五条：危险化学品单位组织保障与人员资格双输出全称充要条件。 -/
theorem art5_unit_responsibility_iff (f : UnitComplianceFacts) :
    ((art5UnitResponsibilityModel.expected f).1 = .established ↔
      f.isHazardousUnit = .negated ∨
        (f.allStaffRespAndDualPrevention = .established ∧
         f.leaderAccountable = .established ∧
         f.statutoryConditionsAndRules = .established ∧
         f.ppeAndWorkInjuryInsurance = .established)) ∧
    ((art5UnitResponsibilityModel.expected f).1 = .negated ↔
      f.isHazardousUnit = .established ∧
        (f.allStaffRespAndDualPrevention = .negated ∨
         f.leaderAccountable = .negated ∨
         f.statutoryConditionsAndRules = .negated ∨
         f.ppeAndWorkInjuryInsurance = .negated)) ∧
    ((art5UnitResponsibilityModel.expected f).2 = .established ↔
      f.isHazardousUnit = .negated ∨
        (f.trainedAndPassedExam = .established ∧
         (f.postRequiresQualification = .negated ∨ f.holdsRequiredQualification = .established))) ∧
    ((art5UnitResponsibilityModel.expected f).2 = .negated ↔
      f.isHazardousUnit = .established ∧
        (f.trainedAndPassedExam = .negated ∨
         (f.postRequiresQualification = .established ∧ f.holdsRequiredQualification = .negated))) := by
  simp [art5UnitResponsibilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第六条：禁止生产使用经营国家明令禁止的危险化学品，禁止违反国家限制性规定使用危险化学品。 -/
@[legal_model] def art6ProhibitedAndRestrictedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 6, "1"⟩ "任何单位和个人不得生产、使用、经营国家禁止生产、使用、经营的危险化学品。")
    "第一款绝对禁止任何单位和个人生产、使用、经营国家禁止目录内的危险化学品；第二款禁止违反国家限制性规定使用危险化学品。"
    "输出二元组分别表征（1）是否触犯第一款禁止行为；（2）是否触犯第二款违反限制性使用行为（衔接第 98 条法律责任）。"
    (fun isStateProhibited engagesProdUseOrOp hasUseRestriction violatesRestriction =>
      (isStateProhibited.and engagesProdUseOrOp, hasUseRestriction.and violatesRestriction))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 6, "2"⟩ "国家对危险化学品的使用有限制性规定的，任何单位和个人不得违反限制性规定使用危险化学品。")
        "第二款：禁止违反国家限制性规定使用危险化学品。"])
    (externalFacts := ["化学品是否属于国家禁止生产使用经营类别、行为人是否实施生产使用经营、是否存在国家限制性使用规定及行为人是否违反该规定。"])

/-- 第六条：禁止类与限制性使用违规双输出全称充要条件。 -/
theorem art6_prohibited_and_restricted_iff (proh act restr viol : FactStatus) :
    ((art6ProhibitedAndRestrictedModel.expected proh act restr viol).1 = .established ↔
      proh = .established ∧ act = .established) ∧
    ((art6ProhibitedAndRestrictedModel.expected proh act restr viol).1 = .negated ↔
      proh = .negated ∨ act = .negated) ∧
    ((art6ProhibitedAndRestrictedModel.expected proh act restr viol).2 = .established ↔
      restr = .established ∧ viol = .established) ∧
    ((art6ProhibitedAndRestrictedModel.expected proh act restr viol).2 = .negated ↔
      restr = .negated ∨ viol = .negated) := by
  simp [art6ProhibitedAndRestrictedModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-! ## 第七条至第九条：部门监管分工、监督检查权与协作机制 -/

/-- 第七条第一款所列危险化学品安全监督管理事项分类。 -/
@[legal_model, legal_non_action] inductive SupervisionMatter where
  | safetyComprehensiveAndPermits  -- 应急管理：综合监管、目录、建设项目审查、安全生产/使用/经营许可、登记、应急处置
  | publicSecurityAndToxicPermit   -- 公安：公共安全、剧毒购买/道路通行证、限行区许可、道路交通安全
  | industrialPermitAndLicense     -- 市场监管：工业产品生产许可（不含固定式大型储罐）、质量监督、营业执照
  | wasteAndEcoMonitoring          -- 生态环境：废弃处置、生态风险评估、新化学物质登记、污染调查、应急监测
  | roadWaterwayTransport          -- 交通运输：道路水路运输许可备案、运输工具及六类从业资格
  | railwayTransport               -- 铁路监管：铁路运输及运输工具
  | civilAviationTransport         -- 民用航空：航空运输及航空器
  | postalDelivery                 -- 邮政管理：查处寄递危险化学品
  | toxicityAndOccupationalHealth  -- 卫生健康：毒性鉴定、职业健康、医疗救援
  | territorialSpatialPlanning     -- 自然资源：国土空间规划及安全控制距离
  | industryPlanningAndParks       -- 工业和信息化：行业规划、化工园区建设标准与认定、淘汰落后产能
  | importExportInspection         -- 海关：进出口危险化学品及包装检验
  | otherAssignedDomain            -- 其他部门：依各自职责
  | emergingUnclearDomain          -- 新兴行业领域职责不明确：县级以上人民政府按业务相近原则确定
  deriving DecidableEq, Repr

/-- 第七条法定主管部门归属结果。 -/
@[legal_model, legal_non_action] inductive CompetentRegulator where
  | emergencyManagement
  | publicSecurity
  | marketRegulation
  | ecologyEnvironment
  | transport
  | railwayRegulator
  | civilAviation
  | postalAdministration
  | healthAuthority
  | naturalResources
  | industryAndIT
  | customs
  | otherSectorDepartment
  | countyPlusGovtDesignated
  deriving DecidableEq, Repr

@[legal_model] def art7Item1MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.1"⟩
    "（一）应急管理部门负责危险化学品安全生产监督管理工作和危险化学品安全监督管理综合工作，组织确定、公布、调整危险化学品目录，依法对新建、改建、扩建生产、储存危险化学品（包括使用长输管道输送危险化学品，下同）的建设项目（以下统称危险化学品建设项目）进行安全条件审查和安全设施设计审查，核发危险化学品安全生产许可证、危险化学品安全使用许可证和危险化学品经营许可证，并负责危险化学品登记工作，组织危险化学品事故应急处置。")
    "第一项明列应急管理部门监管事项。" "锚定第 7 条第 1 款第 1 项。" [.safetyComprehensiveAndPermits]
@[legal_model] def art7Item1MatterMap : LegalModel.EnumerationMapping art7Item1MatterModel :=
  art7Item1MatterModel.mapSingle "危险化学品安全生产监督管理工作和危险化学品安全监督管理综合工作"
@[legal_model] def art7Item1RegModel : LegalModel (List CompetentRegulator) :=
  art7Item1MatterModel.withExpected [.emergencyManagement] "第一项明列应急管理部门。"
@[legal_model] def art7Item1RegMap : LegalModel.EnumerationMapping art7Item1RegModel :=
  art7Item1RegModel.mapSingle "应急管理部门"

@[legal_model] def art7Item2MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.2"⟩
    "（二）公安机关负责危险化学品的公共安全管理，核发剧毒化学品购买许可证、剧毒化学品道路运输通行证，负责运输危险化学品的车辆进入危险化学品运输车辆限制通行区域的许可，并负责危险化学品运输车辆的道路交通安全管理。")
    "第二项明列公安机关公共安全管理事项。" "锚定第 7 条第 1 款第 2 项。" [.publicSecurityAndToxicPermit]
@[legal_model] def art7Item2MatterMap : LegalModel.EnumerationMapping art7Item2MatterModel :=
  art7Item2MatterModel.mapSingle "危险化学品的公共安全管理"
@[legal_model] def art7Item2RegModel : LegalModel (List CompetentRegulator) :=
  art7Item2MatterModel.withExpected [.publicSecurity] "第二项明列公安机关。"
@[legal_model] def art7Item2RegMap : LegalModel.EnumerationMapping art7Item2RegModel :=
  art7Item2RegModel.mapSingle "公安机关"
@[legal_model, legal_organization_use] def art7Item2RegOrgRefs :
    Organization.OrganizationReferences art7Item2RegMap :=
  art7Item2RegMap.uniformOrgType CnLaw.Semantics.OrganizationAuthority.publicSecurityType

@[legal_model] def art7Item3MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.3"⟩
    "（三）市场监督管理部门负责对纳入工业产品生产许可证管理目录的危险化学品及其包装物、容器（包括罐体，不包括储存危险化学品的固定式大型储罐，下同）实施工业产品生产许可证管理和产品质量监督，签发危险化学品生产、储存、经营、运输企业营业执照。")
    "第三项明列市场监督管理部门许可与执照事项。" "锚定第 7 条第 1 款第 3 项。" [.industrialPermitAndLicense]
@[legal_model] def art7Item3MatterMap : LegalModel.EnumerationMapping art7Item3MatterModel :=
  art7Item3MatterModel.mapSingle "工业产品生产许可证管理和产品质量监督"
@[legal_model] def art7Item3RegModel : LegalModel (List CompetentRegulator) :=
  art7Item3MatterModel.withExpected [.marketRegulation] "第三项明列市场监督管理部门。"
@[legal_model] def art7Item3RegMap : LegalModel.EnumerationMapping art7Item3RegModel :=
  art7Item3RegModel.mapSingle "市场监督管理部门"

@[legal_model] def art7Item4MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.4"⟩
    "（四）生态环境主管部门负责废弃危险化学品处置的监督管理，组织危险化学品的生态环境危害性鉴定和生态环境风险程度评估，负责新化学物质环境管理登记，依照职责分工调查相关危险化学品环境污染事故和生态破坏事件，负责危险化学品事故现场的生态环境应急监测。")
    "第四项明列生态环境主管部门处置与监测事项。" "锚定第 7 条第 1 款第 4 项。" [.wasteAndEcoMonitoring]
@[legal_model] def art7Item4MatterMap : LegalModel.EnumerationMapping art7Item4MatterModel :=
  art7Item4MatterModel.mapSingle "废弃危险化学品处置的监督管理"
@[legal_model] def art7Item4RegModel : LegalModel (List CompetentRegulator) :=
  art7Item4MatterModel.withExpected [.ecologyEnvironment] "第四项明列生态环境主管部门。"
@[legal_model] def art7Item4RegMap : LegalModel.EnumerationMapping art7Item4RegModel :=
  art7Item4RegModel.mapSingle "生态环境主管部门"

@[legal_model] def art7Item5MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.5"⟩
    "（五）交通运输主管部门负责危险化学品道路、水路运输活动安全监督管理，负责危险化学品道路运输、水路运输的许可或者备案，以及运输工具的安全监督管理，负责危险化学品道路运输企业、水路运输企业驾驶人员、船员、装卸管理人员、押运人员、申报人员、集装箱装箱现场检查员的资格认定。铁路监管部门负责危险化学品铁路运输及其运输工具的安全监督管理。民用航空主管部门负责危险化学品航空运输以及航空运输企业及其运输工具的安全监督管理。邮政管理部门负责依法查处寄递危险化学品的行为。")
    "第五项明列道路水路、铁路、航空及寄递四类运输事项。" "锚定第 7 条第 1 款第 5 项。"
    [.roadWaterwayTransport, .railwayTransport, .civilAviationTransport, .postalDelivery]
@[legal_model] def art7Item5MatterMap : LegalModel.EnumerationMapping art7Item5MatterModel :=
  art7Item5MatterModel.mapAtoms
    [("危险化学品道路、水路运输活动安全监督管理", .roadWaterwayTransport),
     ("危险化学品铁路运输及其运输工具的安全监督管理", .railwayTransport),
     ("危险化学品航空运输以及航空运输企业及其运输工具的安全监督管理", .civilAviationTransport),
     ("查处寄递危险化学品的行为", .postalDelivery)]
@[legal_model] def art7Item5RegModel : LegalModel (List CompetentRegulator) :=
  art7Item5MatterModel.withExpected [.transport, .railwayRegulator, .civilAviation, .postalAdministration]
    "第五项明列交通、铁路、民航及邮政四类主管部门。"
@[legal_model] def art7Item5RegMap : LegalModel.EnumerationMapping art7Item5RegModel :=
  art7Item5RegModel.mapAtoms
    [("交通运输主管部门", .transport),
     ("铁路监管部门", .railwayRegulator),
     ("民用航空主管部门", .civilAviation),
     ("邮政管理部门", .postalAdministration)]

@[legal_model] def art7Item6MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.6"⟩
    "（六）卫生健康主管部门负责危险化学品毒性鉴定的管理，负责危险化学品单位职业健康的监督管理，负责组织、协调危险化学品事故受伤人员的医疗卫生救援工作。")
    "第六项明列毒性鉴定、职业健康与医疗救援事项。" "锚定第 7 条第 1 款第 6 项。" [.toxicityAndOccupationalHealth]
@[legal_model] def art7Item6MatterMap : LegalModel.EnumerationMapping art7Item6MatterModel :=
  art7Item6MatterModel.mapSingle "危险化学品毒性鉴定的管理"
@[legal_model] def art7Item6RegModel : LegalModel (List CompetentRegulator) :=
  art7Item6MatterModel.withExpected [.healthAuthority] "第六项明列卫生健康主管部门。"
@[legal_model] def art7Item6RegMap : LegalModel.EnumerationMapping art7Item6RegModel :=
  art7Item6RegModel.mapSingle "卫生健康主管部门"

@[legal_model] def art7Item7MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.7"⟩
    "（七）自然资源主管部门负责在编制国土空间规划时，将危险化学品建设项目及化工园区、储存危险化学品的专门区域和周边安全控制距离等有关内容按照程序纳入当地国土空间规划，并做好规划监督实施。")
    "第七项明列国土空间规划与安全控制距离事项。" "锚定第 7 条第 1 款第 7 项。" [.territorialSpatialPlanning]
@[legal_model] def art7Item7MatterMap : LegalModel.EnumerationMapping art7Item7MatterModel :=
  art7Item7MatterModel.mapSingle "国土空间规划"
@[legal_model] def art7Item7RegModel : LegalModel (List CompetentRegulator) :=
  art7Item7MatterModel.withExpected [.naturalResources] "第七项明列自然资源主管部门。"
@[legal_model] def art7Item7RegMap : LegalModel.EnumerationMapping art7Item7RegModel :=
  art7Item7RegModel.mapSingle "自然资源主管部门"

@[legal_model] def art7Item8MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.8"⟩
    "（八）工业和信息化主管部门依照职责负责危险化学品生产、储存的相关行业规划和布局，组织制定化工园区的建设标准和认定管理办法，并推动落后工艺、产能退出。")
    "第八项明列行业规划布局与化工园区标准事项。" "锚定第 7 条第 1 款第 8 项。" [.industryPlanningAndParks]
@[legal_model] def art7Item8MatterMap : LegalModel.EnumerationMapping art7Item8MatterModel :=
  art7Item8MatterModel.mapSingle "危险化学品生产、储存的相关行业规划和布局"
@[legal_model] def art7Item8RegModel : LegalModel (List CompetentRegulator) :=
  art7Item8MatterModel.withExpected [.industryAndIT] "第八项明列工业和信息化主管部门。"
@[legal_model] def art7Item8RegMap : LegalModel.EnumerationMapping art7Item8RegModel :=
  art7Item8RegModel.mapSingle "工业和信息化主管部门"

@[legal_model] def art7Item9MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.9"⟩ "（九）海关负责依法对进出口危险化学品及其包装实施检验。")
    "第九项明列进出口危险化学品及其包装检验事项。" "锚定第 7 条第 1 款第 9 项。" [.importExportInspection]
@[legal_model] def art7Item9MatterMap : LegalModel.EnumerationMapping art7Item9MatterModel :=
  art7Item9MatterModel.mapSingle "进出口危险化学品及其包装实施检验"
@[legal_model] def art7Item9RegModel : LegalModel (List CompetentRegulator) :=
  art7Item9MatterModel.withExpected [.customs] "第九项明列海关。"
@[legal_model] def art7Item9RegMap : LegalModel.EnumerationMapping art7Item9RegModel :=
  art7Item9RegModel.mapSingle "海关"

@[legal_model] def art7Item10MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.10"⟩ "（十）其他部门依照各自职责履行危险化学品安全监督管理职责。")
    "第十项明列其他部门各自职责事项。" "锚定第 7 条第 1 款第 10 项。" [.otherAssignedDomain]
@[legal_model] def art7Item10MatterMap : LegalModel.EnumerationMapping art7Item10MatterModel :=
  art7Item10MatterModel.mapSingle "履行危险化学品安全监督管理职责"
@[legal_model] def art7Item10RegModel : LegalModel (List CompetentRegulator) :=
  art7Item10MatterModel.withExpected [.otherSectorDepartment] "第十项明列其他部门。"
@[legal_model] def art7Item10RegMap : LegalModel.EnumerationMapping art7Item10RegModel :=
  art7Item10RegModel.mapSingle "其他部门"

@[legal_model] def art7Para2MatterModel : LegalModel (List SupervisionMatter) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "2"⟩
    "对因涉及新兴行业、领域，危险化学品安全监督管理职责不明确的，由县级以上人民政府按照业务相近的原则及时确定监督管理部门。")
    "第二款明列新兴行业领域职责不明确事项。" "锚定第 7 条第 2 款。" [.emergingUnclearDomain]
@[legal_model] def art7Para2MatterMap : LegalModel.EnumerationMapping art7Para2MatterModel :=
  art7Para2MatterModel.mapSingle "涉及新兴行业、领域，危险化学品安全监督管理职责不明确"
@[legal_model] def art7Para2RegModel : LegalModel (List CompetentRegulator) :=
  art7Para2MatterModel.withExpected [.countyPlusGovtDesignated] "第二款明列县级以上人民政府确定监督管理部门。"
@[legal_model] def art7Para2RegMap : LegalModel.EnumerationMapping art7Para2RegModel :=
  art7Para2RegModel.mapSingle "县级以上人民政府按照业务相近的原则及时确定监督管理部门"

/-- 第七条：负有危险化学品安全监督管理职责的各部门职责分工与新兴行业指定兜底规则。 -/
@[legal_model] def art7DepartmentCompetenceModel :
    LegalModel (SupervisionMatter → CompetentRegulator) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1"⟩
      "对危险化学品的生产、储存、使用、经营、运输实施安全监督管理的有关部门（以下统称负有危险化学品安全监督管理职责的部门），依照下列规定履行职责：")
    "将危险化学品全链条十项专门监管事项精准分派至应急管理、公安、市场监管、生态环境、交通运输/铁路/民航/邮政、卫生健康、自然资源、工业和信息化、海关及其他部门；对新兴行业职责不明确事项由县级以上人民政府按业务相近原则及时确定。"
    "全函数精确映射第 7 条十项列举及第二款兜底规则；港口特殊储罐边界另见第 125 条。"
    (fun
      | .safetyComprehensiveAndPermits => .emergencyManagement
      | .publicSecurityAndToxicPermit => .publicSecurity
      | .industrialPermitAndLicense => .marketRegulation
      | .wasteAndEcoMonitoring => .ecologyEnvironment
      | .roadWaterwayTransport => .transport
      | .railwayTransport => .railwayRegulator
      | .civilAviationTransport => .civilAviation
      | .postalDelivery => .postalAdministration
      | .toxicityAndOccupationalHealth => .healthAuthority
      | .territorialSpatialPlanning => .naturalResources
      | .industryPlanningAndParks => .industryAndIT
      | .importExportInspection => .customs
      | .otherAssignedDomain => .otherSectorDepartment
      | .emergingUnclearDomain => .countyPlusGovtDesignated)
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.1"⟩
        "（一）应急管理部门负责危险化学品安全生产监督管理工作和危险化学品安全监督管理综合工作，组织确定、公布、调整危险化学品目录，依法对新建、改建、扩建生产、储存危险化学品（包括使用长输管道输送危险化学品，下同）的建设项目（以下统称危险化学品建设项目）进行安全条件审查和安全设施设计审查，核发危险化学品安全生产许可证、危险化学品安全使用许可证和危险化学品经营许可证，并负责危险化学品登记工作，组织危险化学品事故应急处置。")
        "第一款第一项：应急管理部门职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.2"⟩
        "（二）公安机关负责危险化学品的公共安全管理，核发剧毒化学品购买许可证、剧毒化学品道路运输通行证，负责运输危险化学品的车辆进入危险化学品运输车辆限制通行区域的许可，并负责危险化学品运输车辆的道路交通安全管理。")
        "第一款第二项：公安机关职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.3"⟩
        "（三）市场监督管理部门负责对纳入工业产品生产许可证管理目录的危险化学品及其包装物、容器（包括罐体，不包括储存危险化学品的固定式大型储罐，下同）实施工业产品生产许可证管理和产品质量监督，签发危险化学品生产、储存、经营、运输企业营业执照。")
        "第一款第三项：市场监督管理部门职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.4"⟩
        "（四）生态环境主管部门负责废弃危险化学品处置的监督管理，组织危险化学品的生态环境危害性鉴定和生态环境风险程度评估，负责新化学物质环境管理登记，依照职责分工调查相关危险化学品环境污染事故和生态破坏事件，负责危险化学品事故现场的生态环境应急监测。")
        "第一款第四项：生态环境主管部门职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.5"⟩
        "（五）交通运输主管部门负责危险化学品道路、水路运输活动安全监督管理，负责危险化学品道路运输、水路运输的许可或者备案，以及运输工具的安全监督管理，负责危险化学品道路运输企业、水路运输企业驾驶人员、船员、装卸管理人员、押运人员、申报人员、集装箱装箱现场检查员的资格认定。铁路监管部门负责危险化学品铁路运输及其运输工具的安全监督管理。民用航空主管部门负责危险化学品航空运输以及航空运输企业及其运输工具的安全监督管理。邮政管理部门负责依法查处寄递危险化学品的行为。")
        "第一款第五项：交通运输、铁路、民航及邮政部门职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.6"⟩
        "（六）卫生健康主管部门负责危险化学品毒性鉴定的管理，负责危险化学品单位职业健康的监督管理，负责组织、协调危险化学品事故受伤人员的医疗卫生救援工作。")
        "第一款第六项：卫生健康主管部门职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.7"⟩
        "（七）自然资源主管部门负责在编制国土空间规划时，将危险化学品建设项目及化工园区、储存危险化学品的专门区域和周边安全控制距离等有关内容按照程序纳入当地国土空间规划，并做好规划监督实施。")
        "第一款第七项：自然资源主管部门职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.8"⟩
        "（八）工业和信息化主管部门依照职责负责危险化学品生产、储存的相关行业规划和布局，组织制定化工园区的建设标准和认定管理办法，并推动落后工艺、产能退出。")
        "第一款第八项：工业和信息化主管部门职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.9"⟩
        "（九）海关负责依法对进出口危险化学品及其包装实施检验。")
        "第一款第九项：海关职责。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "1.10"⟩ "（十）其他部门依照各自职责履行危险化学品安全监督管理职责。")
        "第一款第十项：其他部门兜底。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 7, "2"⟩
        "对因涉及新兴行业、领域，危险化学品安全监督管理职责不明确的，由县级以上人民政府按照业务相近的原则及时确定监督管理部门。")
        "第二款：新兴行业领域职责不明确时由县级以上人民政府按业务相近原则及时确定。"])
    (externalFacts := ["具体监管事项归属的法定类别。"])

/-- 第七条：十四类监管事项到法定主管机关的精确一一对应与单射性（逐项锁定全部 14 个构造子，防任意置换篡改）。 -/
theorem art7_department_competence_injective (m1 m2 : SupervisionMatter) :
    (art7DepartmentCompetenceModel.expected m1 = art7DepartmentCompetenceModel.expected m2 ↔ m1 = m2) ∧
    art7DepartmentCompetenceModel.expected .safetyComprehensiveAndPermits = .emergencyManagement ∧
    art7DepartmentCompetenceModel.expected .publicSecurityAndToxicPermit = .publicSecurity ∧
    art7DepartmentCompetenceModel.expected .industrialPermitAndLicense = .marketRegulation ∧
    art7DepartmentCompetenceModel.expected .wasteAndEcoMonitoring = .ecologyEnvironment ∧
    art7DepartmentCompetenceModel.expected .roadWaterwayTransport = .transport ∧
    art7DepartmentCompetenceModel.expected .railwayTransport = .railwayRegulator ∧
    art7DepartmentCompetenceModel.expected .civilAviationTransport = .civilAviation ∧
    art7DepartmentCompetenceModel.expected .postalDelivery = .postalAdministration ∧
    art7DepartmentCompetenceModel.expected .toxicityAndOccupationalHealth = .healthAuthority ∧
    art7DepartmentCompetenceModel.expected .territorialSpatialPlanning = .naturalResources ∧
    art7DepartmentCompetenceModel.expected .industryPlanningAndParks = .industryAndIT ∧
    art7DepartmentCompetenceModel.expected .importExportInspection = .customs ∧
    art7DepartmentCompetenceModel.expected .otherAssignedDomain = .otherSectorDepartment ∧
    art7DepartmentCompetenceModel.expected .emergingUnclearDomain = .countyPlusGovtDesignated := by
  cases m1 <;> cases m2 <;> decide

/-- 第八条：六项监督检查措施类型。 -/
@[legal_model, legal_non_action] inductive InspectionMeasure where
  | onsiteCheckAndSampling   -- （一）现场检查、了解情况、查阅复制、抽样检测
  | onlineHazardPatrol       -- （二）信息化在线巡查抽查重大危险源
  | orderHazardElimination   -- （三）责令立即或限期消除隐患
  | orderStopNonCompliantEq  -- （四）责令立即停止使用不合格设施设备运输工具
  | sealOrSeizeIllegal       -- （五）经本部门主要负责人批准查封扣押
  | correctOrOrderFix        -- （六）当场纠正或者责令限期改正
  deriving DecidableEq, Repr

@[legal_model] def art8Item1Model : LegalModel (List InspectionMeasure) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.1"⟩
    "（一）进入危险化学品作业场所实施现场检查，向有关单位和人员了解情况，查阅、复制有关文件、资料，必要时可以对危险化学品实施抽样检测；")
    "第一项现场检查与抽样检测。" "锚定第 8 条第 1 款第 1 项。" [.onsiteCheckAndSampling]
@[legal_model] def art8Item1Map : LegalModel.EnumerationMapping art8Item1Model :=
  art8Item1Model.mapSingle "进入危险化学品作业场所实施现场检查"

@[legal_model] def art8Item2Model : LegalModel (List InspectionMeasure) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.2"⟩ "（二）运用信息化手段对危险化学品单位的重大危险源开展在线巡查抽查；")
    "第二项重大危险源在线巡查抽查。" "锚定第 8 条第 1 款第 2 项。" [.onlineHazardPatrol]
@[legal_model] def art8Item2Map : LegalModel.EnumerationMapping art8Item2Model :=
  art8Item2Model.mapSingle "对危险化学品单位的重大危险源开展在线巡查抽查"

@[legal_model] def art8Item3Model : LegalModel (List InspectionMeasure) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.3"⟩ "（三）发现危险化学品事故隐患，责令立即消除或者限期消除；")
    "第三项责令消除事故隐患。" "锚定第 8 条第 1 款第 3 项。" [.orderHazardElimination]
@[legal_model] def art8Item3Map : LegalModel.EnumerationMapping art8Item3Model :=
  art8Item3Model.mapSingle "责令立即消除或者限期消除"

@[legal_model] def art8Item4Model : LegalModel (List InspectionMeasure) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.4"⟩
    "（四）对不符合法律、行政法规、规章规定或者国家标准、行业标准要求的设施、设备、装置、器材、运输工具等，责令立即停止使用；")
    "第四项责令立即停止使用不合格设备工具。" "锚定第 8 条第 1 款第 4 项。" [.orderStopNonCompliantEq]
@[legal_model] def art8Item4Map : LegalModel.EnumerationMapping art8Item4Model :=
  art8Item4Model.mapSingle "责令立即停止使用"

@[legal_model] def art8Item5Model : LegalModel (List InspectionMeasure) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.5"⟩
    "（五）经本部门主要负责人批准，查封违法生产、储存、使用、经营危险化学品的场所，扣押违法生产、储存、使用、经营、运输的危险化学品以及用于违法生产、使用、运输危险化学品的原材料、设备、运输工具；")
    "第五项经本部门主要负责人批准查封扣押。" "锚定第 8 条第 1 款第 5 项。" [.sealOrSeizeIllegal]
@[legal_model] def art8Item5Map : LegalModel.EnumerationMapping art8Item5Model :=
  art8Item5Model.mapSingle "经本部门主要负责人批准，查封违法生产、储存、使用、经营危险化学品的场所"

@[legal_model] def art8Item6Model : LegalModel (List InspectionMeasure) :=
  LegalModel.literal (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.6"⟩ "（六）发现影响危险化学品安全的违法行为，当场予以纠正或者责令限期改正。")
    "第六项当场纠正或者责令限期改正。" "锚定第 8 条第 1 款第 6 项。" [.correctOrOrderFix]
@[legal_model] def art8Item6Map : LegalModel.EnumerationMapping art8Item6Model :=
  art8Item6Model.mapSingle "当场予以纠正或者责令限期改正"

/-- 第八条：监督检查程序合法性（检查人员不少于 2 人、出示执法证件、第（五）项查封扣押须本部门主要负责人批准）
与被检查方配合义务。 -/
@[legal_model] def art8InspectionAuthorityModel :
    LegalModel (InspectionMeasure → Option Nat → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "2"⟩
      "负有危险化学品安全监督管理职责的部门依法进行监督检查，监督检查人员不得少于二人，并应当出示执法证件；有关单位和个人对依法进行的监督检查应当予以配合，不得拒绝、阻挠。")
    "监督检查须同时满足执法人员不少于二人、出示执法证件，若采取第（五）项查封扣押措施还须经本部门主要负责人批准；对依法进行的监督检查，有关单位和个人负有配合且不得拒绝阻挠的义务。"
    "两项输出分别核验（1）执法措施程序合法性；（2）被检查方对依法检查的配合合规性。"
    (fun measure inspectorCount showedCredentials headApproved cooperated =>
      let headReq :=
        match measure with
        | .sealOrSeizeIllegal => headApproved
        | _ => .established
      let lawful := (atLeastLimit 2 inspectorCount).and (showedCredentials.and headReq)
      (lawful, lawful.not.or cooperated))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1"⟩ "负有危险化学品安全监督管理职责的部门依法进行监督检查，可以采取下列措施：")
        "第一款：六项监督检查法定措施总起。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.1"⟩
        "（一）进入危险化学品作业场所实施现场检查，向有关单位和人员了解情况，查阅、复制有关文件、资料，必要时可以对危险化学品实施抽样检测；")
        "第一款第一项：现场检查与抽样检测。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.2"⟩ "（二）运用信息化手段对危险化学品单位的重大危险源开展在线巡查抽查；")
        "第一款第二项：重大危险源在线巡查抽查。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.3"⟩ "（三）发现危险化学品事故隐患，责令立即消除或者限期消除；")
        "第一款第三项：责令消除事故隐患。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.4"⟩
        "（四）对不符合法律、行政法规、规章规定或者国家标准、行业标准要求的设施、设备、装置、器材、运输工具等，责令立即停止使用；")
        "第一款第四项：责令立即停止使用不合格设备工具。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.5"⟩
        "（五）经本部门主要负责人批准，查封违法生产、储存、使用、经营危险化学品的场所，扣押违法生产、储存、使用、经营、运输的危险化学品以及用于违法生产、使用、运输危险化学品的原材料、设备、运输工具；")
        "第一款第五项：查封扣押须经本部门主要负责人批准。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 8, "1.6"⟩ "（六）发现影响危险化学品安全的违法行为，当场予以纠正或者责令限期改正。")
        "第一款第六项：当场纠正或责令限期改正。"])
    (externalFacts := ["采取的检查措施类型、到场监督检查人数、是否出示执法证件、查封扣押是否经本部门主要负责人批准、有关单位个人是否配合检查。"])

/-- 第八条：一般检查措施与查封扣押措施的程序合法性及配合义务全称充要条件。 -/
theorem art8_inspection_authority_iff
    (m : InspectionMeasure) (cnt : Option Nat) (cred head coop : FactStatus) :
    let r := art8InspectionAuthorityModel.expected m cnt cred head coop
    (r.1 = .established ↔
      (∃ n, cnt = some n ∧ 2 ≤ n) ∧ cred = .established ∧
      (m = .sealOrSeizeIllegal → head = .established)) ∧
    (r.1 = .negated ↔
      (∃ n, cnt = some n ∧ n < 2) ∨ cred = .negated ∨
      (m = .sealOrSeizeIllegal ∧ head = .negated)) ∧
    (r.2 = .established ↔ r.1 = .negated ∨ coop = .established) ∧
    (r.2 = .negated ↔ r.1 = .established ∧ coop = .negated) := by
  cases m <;>
    simp [art8InspectionAuthorityModel, LegalModel.literal, and_est_iff, and_neg_iff,
      or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, atLeastLimit_est_iff, atLeastLimit_neg_iff]

/-- 第九条：县级以上政府协调机制与部门监管协作、信息共享、跨部门违法移交义务。 -/
@[legal_model] def art9CoordinationAndTransferModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 9, "2"⟩
      "负有危险化学品安全监督管理职责的部门应当加强监管协作和联合执法，密切协调配合，实现信息及时、充分、有效共享，依法加强对危险化学品的安全监督管理。发现依法应当由其他部门处理的违法行为，及时移交其他部门处理。")
    "县级以上人民政府应当建立协调机制解决重大问题；负有监管职责的部门须落实联合执法与信息共享，并在发现属他部门管辖的违法行为时及时移交。"
    "两项输出分别核验（1）政府协调机制与部门信息共享协作；（2）发现他部门管辖违法行为时的及时移交合规。"
    (fun govtCoordMech jointShare belongsToOtherDept timelyTransferred =>
      (govtCoordMech.and jointShare, belongsToOtherDept.not.or timelyTransferred))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 9, "1"⟩
        "县级以上人民政府应当建立危险化学品安全监督管理工作协调机制，支持、督促负有危险化学品安全监督管理职责的部门依法履行职责，协调、解决危险化学品安全监督管理工作中的重大问题。")
        "第一款：县级以上人民政府安全监管协调机制。"])
    (externalFacts := ["县级以上政府是否建立协调机制、部门间是否开展联合执法与信息共享、违法行为是否属他部门管辖及是否及时移交。"])

/-- 第九条：协调共享与跨部门移交双输出全称充要条件。 -/
theorem art9_coordination_and_transfer_iff (gc js other tr : FactStatus) :
    ((art9CoordinationAndTransferModel.expected gc js other tr).1 = .established ↔
      gc = .established ∧ js = .established) ∧
    ((art9CoordinationAndTransferModel.expected gc js other tr).1 = .negated ↔
      gc = .negated ∨ js = .negated) ∧
    ((art9CoordinationAndTransferModel.expected gc js other tr).2 = .established ↔
      other = .negated ∨ tr = .established) ∧
    ((art9CoordinationAndTransferModel.expected gc js other tr).2 = .negated ↔
      other = .established ∧ tr = .negated) := by
  simp [art9CoordinationAndTransferModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第十条至第十五条：举报保密、信息化、重大危险源、宣传与奖励 -/

/-- 第十条：违法行为与事故隐患举报权、有功人员奖励与举报人信息严格保密。 -/
@[legal_model] def art10ReportingAndConfidentialityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 10, "1"⟩
      "任何单位和个人对违反本法规定的行为或者事故隐患，有权向负有危险化学品安全监督管理职责的部门举报或者报告。县级以上人民政府及其有关部门对举报违法行为或者报告重大事故隐患的有功人员依法给予奖励，并对举报人、报告人的信息进行严格保密。")
    "任何单位和个人对违法行为或事故隐患享有举报报告权；对举报违法行为或报告重大事故隐患的有功人员应当依法奖励，且对一切举报人、报告人信息严格保密。"
    "注意奖励对象限于举报违法行为或报告重大事故隐患的有功人员，而保密义务适用于全部举报人与报告人。"
    (fun isViolationOrHazard meritoriousReport rewarded keptConfidential =>
      (isViolationOrHazard.not.or keptConfidential,
       (isViolationOrHazard.and meritoriousReport).not.or rewarded))
    (externalFacts := ["是否存在举报违法行为或报告事故隐患情形、是否属举报违法或报告重大隐患有功人员、是否依法奖励、是否严格保密。"])

/-- 第十条：举报保密与有功奖励双输出全称充要条件。 -/
theorem art10_reporting_and_confidentiality_iff (vh mer rew conf : FactStatus) :
    ((art10ReportingAndConfidentialityModel.expected vh mer rew conf).1 = .established ↔
      vh = .negated ∨ conf = .established) ∧
    ((art10ReportingAndConfidentialityModel.expected vh mer rew conf).1 = .negated ↔
      vh = .established ∧ conf = .negated) ∧
    ((art10ReportingAndConfidentialityModel.expected vh mer rew conf).2 = .established ↔
      vh = .negated ∨ mer = .negated ∨ rew = .established) ∧
    ((art10ReportingAndConfidentialityModel.expected vh mer rew conf).2 = .negated ↔
      vh = .established ∧ mer = .established ∧ rew = .negated) := by
  simp [art10ReportingAndConfidentialityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第十一条：全生命周期电子标识信息化监管与化工园区安全工作机构及互联互通。 -/
@[legal_model] def art11InformatizationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 11, "1"⟩
      "县级以上人民政府负有危险化学品安全监督管理职责的部门应当加强危险化学品信息化监管，对危险化学品实行电子标识和全生命周期信息化管理和监控。")
    "县级以上监管部门须实行电子标识与全生命周期信息化监管；化工园区须明确安全监管机构职责、建设监测预警系统并与政府有关部门互联互通。"
    "两项输出分别核验（1）政府监管部门信息化义务；（2）化工园区机构与互联互通义务。"
    (fun eIdLifecycle isChemicalPark parkAgencyDefined parkMonitoringInterconnected =>
      (eIdLifecycle,
       isChemicalPark.not.or (parkAgencyDefined.and parkMonitoringInterconnected)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 11, "2"⟩
        "化工园区应当明确负责安全生产监督管理的有关工作机构及其职责，加强危险化学品信息化建设，实现信息化安全监测、监控和预警，并与政府有关部门实现互联互通。")
        "第二款：化工园区安全监管工作机构、监测预警与政府部门互联互通。"])
    (externalFacts := ["监管部门是否实行电子标识与全生命周期信息化管理、是否属化工园区、园区是否明确安全监管机构及实现监测预警互联互通。"])

/-- 第十一条：政府信息化与化工园区监测互联双输出全称充要条件。 -/
theorem art11_informatization_iff (eid park ag inter : FactStatus) :
    ((art11InformatizationModel.expected eid park ag inter).1 = .established ↔ eid = .established) ∧
    ((art11InformatizationModel.expected eid park ag inter).1 = .negated ↔ eid = .negated) ∧
    ((art11InformatizationModel.expected eid park ag inter).2 = .established ↔
      park = .negated ∨ (ag = .established ∧ inter = .established)) ∧
    ((art11InformatizationModel.expected eid park ag inter).2 = .negated ↔
      park = .established ∧ (ag = .negated ∨ inter = .negated)) := by
  simp [art11InformatizationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第十二条：国家鼓励先进安全技术自动化及专门储存、统一配送、集中销售。 -/
@[legal_model] def art12TechEncouragementModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 12, "1"⟩
      "国家鼓励危险化学品单位采用有利于提高安全保障水平的先进技术、工艺、设备以及自动控制系统，鼓励对危险化学品实行专门储存、统一配送、集中销售。")
    "危险化学品单位采用先进安全技术工艺设备/自控系统，或实行专门储存、统一配送、集中销售的，属于国家鼓励支持的政策导向对象。"
    "鼓励性条款以任一符合情形即进入国家鼓励范围，不设强制罚则。"
    (fun adoptsAdvancedAutoTech adoptsSpecializedLogistics =>
      adoptsAdvancedAutoTech.or adoptsSpecializedLogistics)
    (externalFacts := ["单位是否采用有利于提高安全保障水平的先进技术工艺设备及自控系统，或实行专门储存、统一配送、集中销售。"])

/-- 第十二条：国家鼓励范围析取全称充要条件。 -/
theorem art12_tech_encouragement_iff (tech logi : FactStatus) :
    (art12TechEncouragementModel.expected tech logi = .established ↔
      tech = .established ∨ logi = .established) ∧
    (art12TechEncouragementModel.expected tech logi = .negated ↔
      tech = .negated ∧ logi = .negated) := by
  simp [art12TechEncouragementModel, LegalModel.literal, or_est_iff, or_neg_iff]

/-- 第十三条：重大危险源构成要件（数量等于或者超过临界量）及港区内外双轨备案与管理义务。 -/
@[legal_model] structure MajorHazardFacts where
  engagesProdStorUseOrOp : FactStatus
  /-- 同一计量口径下的 `(实际数量, 临界量)`；未核或不可比传 `none`。 -/
  quantityAndCritical : Option (Nat × Nat)
  registeredAndManaged : FactStatus
  inPortArea : FactStatus
  filedWithCountyEmFireAndDepts : FactStatus
  filedWithPortAdminFireAndDepts : FactStatus

/-- 第十三条：数量达到或超过临界量即构成重大危险源；构成重大危险源时须登记建档、定期检测评估监控、
制定预案、建立责任制，并按是否在港区内分别向县级应急管理或港口行政管理部门及消防救援等机构备案。 -/
@[legal_model] def art13MajorHazardSourceModel :
    LegalModel (MajorHazardFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 13, "3"⟩
      "本法所称重大危险源，是指长期或者临时生产、储存、使用和经营危险化学品，且危险化学品的数量等于或者超过临界量的单元（包括场所和设施）。")
    "单元从事生产、储存、使用或经营危险化学品且数量等于或者超过临界量的，构成重大危险源；构成重大危险源的须履行登记建档监控预案责任制，并按港区外报县级应急管理及消防等部门、港区内报港口行政管理及消防等部门的双轨规则备案。"
    "输出二元组分别刻画（1）是否构成法定重大危险源；（2）重大危险源管理及双轨备案是否合规。数量与临界量采用精确整数比较，缺失时保留 `.undetermined`。"
    (fun f =>
      let isMajor := f.engagesProdStorUseOrOp.and (pairGe f.quantityAndCritical)
      let filingOk :=
        (f.inPortArea.not.and f.filedWithCountyEmFireAndDepts).or
          (f.inPortArea.and f.filedWithPortAdminFireAndDepts)
      let compliance := isMajor.not.or (f.registeredAndManaged.and filingOk)
      (isMajor, compliance))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 13, "1"⟩
        "生产、储存、使用、经营危险化学品的单位应当按照国家有关规定对危险化学品重大危险源登记建档，进行定期检测、评估、监控，制定应急预案，建立重大危险源安全责任制，并将重大危险源的储存数量、储存地点、管理人员的情况及有关安全措施、应急措施报所在地县级人民政府应急管理部门、消防救援机构和有关部门备案；在港区内储存的，报港口行政管理部门、消防救援机构和有关部门备案。")
        "第一款：重大危险源管理义务与港区内外双轨备案。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 13, "2"⟩
        "负有危险化学品安全监督管理职责的部门应当分级分类定期对危险化学品重大危险源开展专项监督检查，督促危险化学品单位及时消除事故隐患，防范重特大事故发生。")
        "第二款：监管部门分级分类定期专项监督检查职责。"])
    (externalFacts := ["单元是否长期或临时生产储存使用经营危化品、同口径危化品数量与临界量、登记建档检测评估监控预案责任制落实情况、是否在港区内及对应部门备案情况。"])

/-- 第十三条：重大危险源构成（含等于临界量边界）与双轨备案合规全称充要条件。 -/
theorem art13_major_hazard_source_iff (f : MajorHazardFacts) :
    let r := art13MajorHazardSourceModel.expected f
    (r.1 = .established ↔
      f.engagesProdStorUseOrOp = .established ∧
      ∃ q crit, f.quantityAndCritical = some (q, crit) ∧ crit ≤ q) ∧
    (r.1 = .negated ↔
      f.engagesProdStorUseOrOp = .negated ∨
      ∃ q crit, f.quantityAndCritical = some (q, crit) ∧ q < crit) ∧
    (r.2 = .established ↔
      r.1 = .negated ∨
      (f.registeredAndManaged = .established ∧
       ((f.inPortArea = .negated ∧ f.filedWithCountyEmFireAndDepts = .established) ∨
        (f.inPortArea = .established ∧ f.filedWithPortAdminFireAndDepts = .established)))) ∧
    (r.2 = .negated ↔
      r.1 = .established ∧
      (f.registeredAndManaged = .negated ∨
       ((f.inPortArea = .established ∨ f.filedWithCountyEmFireAndDepts = .negated) ∧
        (f.inPortArea = .negated ∨ f.filedWithPortAdminFireAndDepts = .negated)))) := by
  simp [art13MajorHazardSourceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, pairGe_est_iff, pairGe_neg_iff]

/-- 第十四条：各级政府、化工园区及危险化学品单位、新闻媒体的安全法治与知识宣传及舆论监督职责。 -/
@[legal_model] def art14PublicityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 14, "2"⟩
      "化工园区、危险化学品单位应当对周边群众和其他生产经营单位进行危险化学品安全法律法规和危险化学品安全知识宣传。")
    "各级政府及有关部门须开展社会宣传普及，化工园区与危险化学品单位须向周边群众及其他生产经营单位开展安全宣传，新闻媒体须开展公益宣传与舆论监督。"
    "三类主体履行各自法定宣传及舆论监督职责的合取评估。"
    (fun govtPublicity parkUnitOutreach mediaPublicityAndOversight =>
      govtPublicity.and (parkUnitOutreach.and mediaPublicityAndOversight))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 14, "1"⟩
        "各级人民政府及其有关部门应当采取多种形式，加强危险化学品安全法律法规和危险化学品安全知识宣传普及工作，促进全社会危险化学品安全意识的提升。")
        "第一款：各级政府及有关部门安全宣传普及。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 14, "3"⟩
        "新闻媒体应当开展危险化学品安全法律法规和危险化学品安全知识公益宣传，对危险化学品安全违法行为进行舆论监督。")
        "第三款：新闻媒体公益宣传与舆论监督。"])
    (externalFacts := ["政府部门是否开展宣传普及、园区与单位是否向周边群众和其他单位宣传、新闻媒体是否开展公益宣传与舆论监督。"])

/-- 第十四条：三类主体安全宣传职责全称充要条件。 -/
theorem art14_publicity_iff (g u m : FactStatus) :
    (art14PublicityModel.expected g u m = .established ↔
      g = .established ∧ u = .established ∧ m = .established) ∧
    (art14PublicityModel.expected g u m = .negated ↔
      g = .negated ∨ u = .negated ∨ m = .negated) := by
  simp [art14PublicityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第十五条：对在危险化学品安全工作中做出突出贡献的单位和个人给予表彰奖励。 -/
@[legal_model] def art15CommendationModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 15, "1"⟩ "对在危险化学品安全工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。")
    "在危险化学品安全工作中做出突出贡献且符合国家有关规定条件的单位或个人，属于法定表彰奖励对象。"
    "同时要求突出贡献与符合国家有关规定两项前提，缺项保留 `.undetermined`。"
    (fun madeOutstandingContribution meetsStateRules =>
      madeOutstandingContribution.and meetsStateRules)
    (externalFacts := ["单位或个人是否在危险化学品安全工作中做出突出贡献、是否符合国家有关表彰奖励规定。"])

/-- 第十五条：突出贡献表彰奖励资格全称充要条件。 -/
theorem art15_commendation_iff (c r : FactStatus) :
    (art15CommendationModel.expected c r = .established ↔
      c = .established ∧ r = .established) ∧
    (art15CommendationModel.expected c r = .negated ↔
      c = .negated ∨ r = .negated) := by
  simp [art15CommendationModel, LegalModel.literal, and_est_iff, and_neg_iff]

end CnLaw.Semantics.Social.HazardousChemicals.GeneralProvisions
