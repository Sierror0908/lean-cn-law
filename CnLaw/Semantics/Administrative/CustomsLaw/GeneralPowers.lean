import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国海关法》第一章 总则：海关体制、查缉权界与报关代理

版本：`cn_04_010`（2021-04-29 第六次修正并施行，全国人大常委会公报 2021 年第 4 号；
仓库镜像 `法律/海关法`）。

## 模块范围与阅读导航
本模块对《海关法》第一章总则第 1 条至第 13 条建立实质多要件形式化模型，补充既有
`CnLaw.Semantics.Administrative.Customs.Clearance` 中未覆盖的第 6 条其余各项各款：
1. **立法宗旨、海关职能与垂直独立体制（第 1–3 条）**：立法目的四项要素、进出境五类监管对象与
   依法履职要求、海关总署统一管理及不受行政区划限制的独立垂直隶属体制。
2. **缉私公安与联合缉私移送分工（第 4–5 条）**：海关侦查走私犯罪公安机构的四项刑事侦查职权
   及刑诉法约束、分支机构向有管辖权检察院移送起诉、地方公安配合义务、行政执法部门查获走私
   案件的行政处罚与涉嫌犯罪双轨移送。
3. **海关查缉权力体系与监管区内外保护边界（第 6 条第 1 款第 1–3 项、第 2 款、第 3 款及第 5–8 项）**：
   日常查验与违法扣留、证件查问、单证资料查阅复制与牵连扣留；监管区及沿海沿边规定地区以外的
   走私调查严格门槛（排除公民住处、须关长批准、须当事人到场或见证人在场、扣留须“有证据证明
   有走私嫌疑”且无搜身及人身扣留权），并与区内标准作不对称性定理证明；存款汇款查询、违抗逃逸
   连续追缉、武器配备规则与法定兜底职权。
4. **反干预、设关地进出境与报关代理秩序（第 7–13 条）**：地方和部门支持与反非法干预、设关地
   原则与非设关地临时进出境三要件例外、货物与物品委托报关主体的法定差异（第 9 条）、直接代理
   与间接代理的授权书及责任承担分化与双向如实/合理审查义务（第 10 条）、报关备案与禁非法代理
   （第 11 条）、配合义务与暴力抗拒协助（第 12 条）、举报权利、奖励与保密四项规则（第 13 条）。

## 共同计算口径与边界
- 未核实事实统一以 `CnLaw.Organization.FactStatus` 三值逻辑保留 `.undetermined`，绝不将缺证
  坍缩为肯定或否定。
- 本模块不修改也不重复既有 `CnLaw.Semantics.Administrative.Customs.Clearance` 第 6 条第 1 款
  第 4 项的人身检查与 24/48 小时扣留模型。
-/

namespace CnLaw.Semantics.Administrative.CustomsLaw.GeneralPowers

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑中否定成立的等价条件，不承载具体法条判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑中否定为否定的等价条件，不承载具体法条判断"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑中合取否定的等价条件，不承载具体法条判断"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑中析取成立的等价条件，不承载具体法条判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第一条至第三条：立法宗旨、海关法定职权与垂直领导体制 -/

/-- 第 1 条立法目的核验输入：对应维护国家主权和利益、加强海关监管、促进对外交往与保障建设四项宗旨。 -/
@[legal_model] structure LegislativePurposeInput where
  protectsSovereigntyAndInterests : FactStatus
  strengthensCustomsSupervision : FactStatus
  promotesForeignExchange : FactStatus
  safeguardsModernization : FactStatus

/-- 第 1 条：四项法定立法宗旨须同时满足方构成完整的本法宗旨契合；任一项被否定则整体不契合。 -/
@[legal_model] def legislativePurposeRule : LegalModel (LegislativePurposeInput → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_010", "2021-04-29"⟩ 1 "1"
       "为了维护国家的主权和利益，加强海关监督管理，促进对外经济贸易和科技文化交往，保障社会主义现代化建设，特制定本法。"
     methods := [.literal]
     conclusion := "第1条并列确立四项立法宗旨，合取反映措施与本法完整立法目的的一致性。"
     scopeNote := "仅作第1条立法目的层面的规范核验，不直接创设具体行政许可或处罚权。"
     externalFacts := ["待评估制度或执法措施是否分别契合四项立法目的。"] },
   fun i =>
     i.protectsSovereigntyAndInterests.and
       (i.strengthensCustomsSupervision.and
         (i.promotesForeignExchange.and i.safeguardsModernization))⟩

theorem art1_legislativePurpose_iff (i : LegislativePurposeInput) :
    legislativePurposeRule.expected i = .established ↔
      i.protectsSovereigntyAndInterests = .established ∧
      i.strengthensCustomsSupervision = .established ∧
      i.promotesForeignExchange = .established ∧
      i.safeguardsModernization = .established := by
  simp [legislativePurposeRule, FactStatus.and_eq_established_iff]

/-- 第 2 条海关基本职能范围与依法行使条件。 -/
@[legal_model, legal_non_action] inductive CustomsCoreFunction where
  | superviseInboundOutbound
  | collectTariffsAndFees
  | combatSmuggling
  | compileCustomsStatistics
  | otherCustomsBusiness
  deriving DecidableEq, Repr

@[legal_model] def customsCoreFunctions : LegalModel (List CustomsCoreFunction) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 2 "1"
       "中华人民共和国海关是国家的进出关境（以下简称进出境）监督管理机关。海关依照本法和其他有关法律、行政法规，监管进出境的运输工具、货物、行李物品、邮递物品和其他物品（以下简称进出境运输工具、货物、物品），征收关税和其他税、费，查缉走私，并编制海关统计和办理其他海关业务。"
     methods := [.literal]
     conclusion := "海关作为国家进出关境监督管理机关，法定职能涵盖监管进出境运输工具货物物品、征税费、查缉走私、编制海关统计及办理其他海关业务。"
     scopeNote := "列举海关总括职能类别，具体个案职权仍须依对应专条核验。" },
   [.superviseInboundOutbound, .collectTariffsAndFees, .combatSmuggling,
    .compileCustomsStatistics, .otherCustomsBusiness]⟩

@[legal_model] def customsCoreFunctionTerms : LegalModel.EnumerationMapping customsCoreFunctions where
  entries :=
    [("监管进出境的运输工具、货物、行李物品、邮递物品和其他物品", [.superviseInboundOutbound]),
     ("征收关税和其他税、费", [.collectTariffsAndFees]),
     ("查缉走私", [.combatSmuggling]),
     ("编制海关统计", [.compileCustomsStatistics]),
     ("办理其他海关业务", [.otherCustomsBusiness])]

/-- 第 2 条海关履职合法性输入：须具备海关机关身份、落入本法或其他有关法律行政法规依据，且属于法定业务。 -/
@[legal_model] structure CustomsMandateInput where
  isCustomsOrgan : FactStatus
  hasStatutoryOrRegBasis : FactStatus
  isInboundOutboundScope : FactStatus
  targetFunction : CustomsCoreFunction

/-- 第 2 条：海关行使五类核心职能须以“依照本法和其他有关法律、行政法规”为前提；监管类职能另须属于进出关境范围。 -/
@[legal_model] def customsMandateRule : LegalModel (CustomsMandateInput → FactStatus) :=
  ⟨{ customsCoreFunctions.reading with
     conclusion := "任何海关核心职能的合法行使均须以海关身份与法律或行政法规依据为前提；进出境监管职能另须指向进出关境对象。"
     scopeNote := "判断第2条总括职权基础，不替代第6条等具体强制措施的审批要件。"
     externalFacts := ["实施主体是否为海关、是否具有法律或行政法规依据、监管对象是否涉进出关境。"] },
   fun i =>
     let base := i.isCustomsOrgan.and i.hasStatutoryOrRegBasis
     match i.targetFunction with
     | .superviseInboundOutbound => base.and i.isInboundOutboundScope
     | _ => base⟩

theorem art2_customsMandate_iff (i : CustomsMandateInput) :
    customsMandateRule.expected i = .established ↔
      i.isCustomsOrgan = .established ∧
      i.hasStatutoryOrRegBasis = .established ∧
      (i.targetFunction = .superviseInboundOutbound → i.isInboundOutboundScope = .established) := by
  cases h : i.targetFunction <;>
    simp [customsMandateRule, h, FactStatus.and_eq_established_iff, and_assoc]

/-- 第 3 条海关设立与垂直独立体制输入。 -/
@[legal_model] structure VerticalSystemInput where
  atOpenPort : FactStatus
  atConcentratedSupervisionSite : FactStatus
  lawfullyExercising : FactStatus
  reportsToGacc : FactStatus
  subordinateToLocalDivision : FactStatus

/-- 第 3 条：依次返回（1）符合法定设关地点条件、（2）符合垂直隶属且依法独立向海关总署负责要求。 -/
@[legal_model] def verticalSystemRule : LegalModel (VerticalSystemInput → FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 3 "2"
       "国家在对外开放的口岸和海关监管业务集中的地点设立海关。海关的隶属关系，不受行政区划的限制。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 3 "1"
          "国务院设立海关总署，统一管理全国海关。", .relatedProvision, "第3条第1款确立海关总署全国统一管理体制。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 3 "3"
          "海关依法独立行使职权，向海关总署负责。", .relatedProvision, "第3条第3款确立依法独立履职并向海关总署负责。"⟩]
     methods := [.literal, .systematic]
     conclusion := "设立海关以对外开放口岸或监管业务集中地点为法定条件；海关隶属不受行政区划限制，须依法独立行使职权并向海关总署负责。"
     scopeNote := "反映海关垂直独立原则，不评价具体口岸开放审批程序。"
     externalFacts := ["设立地点是否属对外开放口岸或监管业务集中地、是否依法独立履职、是否向海关总署负责、是否存在按地方行政区划归属的隶属安排。"] },
   fun i =>
     (i.atOpenPort.or i.atConcentratedSupervisionSite,
      i.lawfullyExercising.and (i.reportsToGacc.and i.subordinateToLocalDivision.not))⟩

theorem art3_verticalSystem_iff (i : VerticalSystemInput) :
    (verticalSystemRule.expected i).1 = .established ↔
      (i.atOpenPort = .established ∨ i.atConcentratedSupervisionSite = .established) := by
  simp [verticalSystemRule, or_eq_established_iff]

theorem art3_verticalIndependence_iff (i : VerticalSystemInput) :
    (verticalSystemRule.expected i).2 = .established ↔
      i.lawfullyExercising = .established ∧
      i.reportsToGacc = .established ∧
      i.subordinateToLocalDivision = .negated := by
  simp [verticalSystemRule, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-! ## 第四条至第五条：缉私公安刑事职权与联合缉私移送分工 -/

/-- 第 4 条缉私公安机构刑事侦查职权类别。 -/
@[legal_model, legal_action] inductive AntiSmugglingPoliceDuty where
  | investigate
  | detainCriminally
  | executeArrest
  | preliminaryExamination
  deriving DecidableEq, Repr

@[legal_model] def antiSmugglingPoliceDuties : LegalModel (List AntiSmugglingPoliceDuty) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 4 "1"
       "国家在海关总署设立专门侦查走私犯罪的公安机构，配备专职缉私警察，负责对其管辖的走私犯罪案件的侦查、拘留、执行逮捕、预审。"
     methods := [.literal]
     conclusion := "专职缉私警察对管辖走私犯罪案件依法履行侦查、拘留、执行逮捕、预审四项职责。"
     scopeNote := "仅限本条第1款明列的四项刑事诉讼职责，不包含审查起诉或审判。" },
   [.investigate, .detainCriminally, .executeArrest, .preliminaryExamination]⟩

@[legal_model] def antiSmugglingPoliceDutyTerms :
    LegalModel.EnumerationMapping antiSmugglingPoliceDuties where
  entries :=
    [("侦查", [.investigate]),
     ("拘留", [.detainCriminally]),
     ("执行逮捕", [.executeArrest]),
     ("预审", [.preliminaryExamination])]

@[legal_model] def antiSmugglingPoliceDutyActions :
    LegalModel (AntiSmugglingPoliceDuty → List Shared.ActionVocabulary.Action) :=
  ⟨antiSmugglingPoliceDuties.reading, fun
    | .investigate | .preliminaryExamination => [.examine]
    | .detainCriminally => [.takeMeasure]
    | .executeArrest => [.execute]⟩

/-- 第 4 条完整程序与配合核验输入。 -/
@[legal_model] structure AntiSmugglingPoliceInput where
  withinSmugglingCrimeJurisdiction : FactStatus
  followsCriminalProcedureLaw : FactStatus
  handledByBranch : FactStatus
  transferredToCompetentProcuratorate : FactStatus
  localPoliceCooperationRequested : FactStatus

/-- 第 4 条：依次输出（1）缉私公安履行四项职责合法性、（2）分支机构办理案件须移送有管辖权检察院起诉的合规性、
（3）地方各级公安机关的法定配合义务。 -/
@[legal_model] def antiSmugglingPoliceRule :
    LegalModel (AntiSmugglingPoliceInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := antiSmugglingPoliceDuties.reading.source
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 4 "2"
          "海关侦查走私犯罪公安机构履行侦查、拘留、执行逮捕、预审职责，应当按照《中华人民共和国刑事诉讼法》的规定办理。",
          .relatedProvision, "第4条第2款强制适用刑事诉讼法程序。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 4 "3"
          "海关侦查走私犯罪公安机构根据国家有关规定，可以设立分支机构。各分支机构办理其管辖的走私犯罪案件，应当依法向有管辖权的人民检察院移送起诉。",
          .relatedProvision, "第4条第3款规定分支机构移送起诉义务。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 4 "4"
          "地方各级公安机关应当配合海关侦查走私犯罪公安机构依法履行职责。",
          .relatedProvision, "第4条第4款确立地方公安配合义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "缉私公安须在走私犯罪管辖范围内严格依《刑事诉讼法》履职；分支机构办案须向有管辖权的人民检察院移送起诉；地方公安对依法履职负配合义务。"
     scopeNote := "仅核查第4条四款之间的程序要件衔接，不替代《刑事诉讼法》具体强制措施条件。"
     externalFacts := ["案件是否属缉私公安管辖的走私犯罪、是否依刑诉法办理、是否由分支机构办理并移送有管辖权检察院、是否请求地方公安配合依法履职。"] },
   fun i =>
     let lawfulDuty := i.withinSmugglingCrimeJurisdiction.and i.followsCriminalProcedureLaw
     let branchTransfer := (i.handledByBranch.and i.withinSmugglingCrimeJurisdiction).and
       i.transferredToCompetentProcuratorate
     let localCoop := lawfulDuty.and i.localPoliceCooperationRequested
     (lawfulDuty, branchTransfer, localCoop)⟩

theorem art4_antiSmugglingPolice_iff (i : AntiSmugglingPoliceInput) :
    (antiSmugglingPoliceRule.expected i).1 = .established ↔
      i.withinSmugglingCrimeJurisdiction = .established ∧
      i.followsCriminalProcedureLaw = .established := by
  simp [antiSmugglingPoliceRule, FactStatus.and_eq_established_iff]

theorem art4_branchTransfer_iff (i : AntiSmugglingPoliceInput) :
    (antiSmugglingPoliceRule.expected i).2.1 = .established ↔
      i.handledByBranch = .established ∧
      i.withinSmugglingCrimeJurisdiction = .established ∧
      i.transferredToCompetentProcuratorate = .established := by
  simp [antiSmugglingPoliceRule, FactStatus.and_eq_established_iff, and_assoc]

/-- 第 5 条联合缉私案件双轨移送输入。 -/
@[legal_model] structure SeizedSmugglingTransferInput where
  seizedByOtherAdminDept : FactStatus
  warrantsAdminPenalty : FactStatus
  suspectedCrime : FactStatus

/-- 第 5 条第 2 款：输出（1）须移送海关依法作行政处理、（2）须移送缉私公安或地方公安按管辖分工办理。
注意：行政执法部门不得截留走私案件自行行政处罚，也不得以行政处罚代替涉嫌犯罪移送。 -/
@[legal_model] def seizedSmugglingTransferRule :
    LegalModel (SeizedSmugglingTransferInput → FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 5 "2"
       "各有关行政执法部门查获的走私案件，应当给予行政处罚的，移送海关依法处理；涉嫌犯罪的，应当移送海关侦查走私犯罪公安机构、地方公安机关依据案件管辖分工和法定程序办理。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 5 "1"
          "国家实行联合缉私、统一处理、综合治理的缉私体制。海关负责组织、协调、管理查缉走私工作。有关规定由国务院另行制定。",
          .relatedProvision, "第5条第1款确立统一处理原则及海关组织协调职责。"⟩]
     methods := [.literal, .systematic]
     conclusion := "其他行政执法部门查获的走私案件，应予行政处罚的须统一移送海关处理，涉嫌犯罪的须移送缉私公安或地方公安机关，两条移送义务分别依案情触发。"
     scopeNote := "仅判定第5条第2款规定的法定移送触发，不裁定缉私公安与地方公安之间的具体案件管辖划分。"
     externalFacts := ["是否由其他有关行政执法部门查获走私案件、是否应予行政处罚、是否涉嫌犯罪。"] },
   fun i =>
     (i.seizedByOtherAdminDept.and i.warrantsAdminPenalty,
      i.seizedByOtherAdminDept.and i.suspectedCrime)⟩

theorem art5_seizedSmugglingTransfer_iff (i : SeizedSmugglingTransferInput) :
    ((seizedSmugglingTransferRule.expected i).1 = .established ↔
      i.seizedByOtherAdminDept = .established ∧ i.warrantsAdminPenalty = .established) ∧
    ((seizedSmugglingTransferRule.expected i).2 = .established ↔
      i.seizedByOtherAdminDept = .established ∧ i.suspectedCrime = .established) := by
  simp [seizedSmugglingTransferRule, FactStatus.and_eq_established_iff]

/-! ## 第六条（其余各项与第 2、3 款）：日常查验扣留、区外严控门槛与连续追缉 -/

/-- 第 6 条批准权审批人身份（复现本法“直属海关关长或者其授权的隶属海关关长”共同结构）。 -/
@[legal_model] structure DirectorApprovalInput where
  directDirectorApproves : FactStatus
  directDirectorAuthorizesSubordinate : FactStatus
  subordinateDirectorApproves : FactStatus

@[legal_model] def directorApprovalRule : LegalModel (DirectorApprovalInput → FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 6 "2"
       "经直属海关关长或者其授权的隶属海关关长批准"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 6 "3.5"
          "（五）在调查走私案件时，经直属海关关长或者其授权的隶属海关关长批准，可以查询案件涉嫌单位和涉嫌人员在金融机构、邮政企业的存款、汇款。",
          .relatedProvision, "第6条第3款第5项采用相同的关长批准结构。"⟩]
     methods := [.literal]
     conclusion := "直属海关关长可直接批准，隶属海关关长须同时具备直属海关关长授权与本人批准。"
     scopeNote := "仅核查关长批准链条，不替代具体措施的实质前提条件。"
     externalFacts := ["直属海关关长是否批准、是否已授权隶属海关关长、获授权隶属海关关长是否批准。"] },
   fun a => a.directDirectorApproves.or
     (a.directDirectorAuthorizesSubordinate.and a.subordinateDirectorApproves)⟩

theorem art6_directorApproval_iff (a : DirectorApprovalInput) :
    directorApprovalRule.expected a = .established ↔
      a.directDirectorApproves = .established ∨
      (a.directDirectorAuthorizesSubordinate = .established ∧
       a.subordinateDirectorApproves = .established) := by
  simp [directorApprovalRule, or_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第 6 条第 1 款第 1–3 项：常规检查查验与违法扣留、证件查问、单证资料查阅复制与牵连扣留。 -/
@[legal_model] structure RoutineEnforcementInput where
  isInboundOutboundTarget : FactStatus
  violatesCustomsOrOtherLaw : FactStatus
  isInboundOutboundPerson : FactStatus
  suspectedViolation : FactStatus
  materialRelatedToTarget : FactStatus
  materialImplicatedInViolation : FactStatus

/-- 第 6 条第 1 款第 1–3 项依次输出：
1. 常规检查查验权（第 1 项前段）；
2. 违法扣留权（第 1 项后段）；
3. 查问嫌疑人及调查违法行为权（第 2 项后段）；
4. 单证资料查阅复制权（第 3 项前段）；
5. 牵连单证资料扣留权（第 3 项后段）。 -/
@[legal_model] def routineEnforcementRule :
    LegalModel (RoutineEnforcementInput →
      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 6 "1.1"
       "（一）检查进出境运输工具，查验进出境货物、物品；对违反本法或者其他有关法律、行政法规的，可以扣留。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 6 "1.2"
          "（二）查阅进出境人员的证件；查问违反本法或者其他有关法律、行政法规的嫌疑人，调查其违法行为。",
          .relatedProvision, "第6条第1款第2项查验人员证件与查问嫌疑人。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 6 "1.3"
          "（三）查阅、复制与进出境运输工具、货物、物品有关的合同、发票、帐册、单据、记录、文件、业务函电、录音录像制品和其他资料；对其中与违反本法或者其他有关法律、行政法规的进出境运输工具、货物、物品有牵连的，可以扣留。",
          .relatedProvision, "第6条第1款第3项资料查阅复制与牵连扣留。"⟩]
     methods := [.literal]
     conclusion := "常规检查查验与资料查阅复制只需关联进出境对象；扣留运输工具、货物、物品须确认违反本法或其他有关法律行政法规，扣留资料须另具牵连关系。"
     scopeNote := "限第6条第1款第1至3项常规监管查缉权限，不涵盖第4项及第2款的走私嫌疑扣留。"
     externalFacts := ["对象是否涉进出境、是否违反有关法律法规、人员是否属违法的嫌疑人、资料是否与对象有关且与违法对象有牵连。"] },
   fun i =>
     (i.isInboundOutboundTarget,
      i.isInboundOutboundTarget.and i.violatesCustomsOrOtherLaw,
      i.isInboundOutboundPerson.and i.suspectedViolation,
      i.materialRelatedToTarget,
      i.materialRelatedToTarget.and i.materialImplicatedInViolation)⟩

theorem art6_routineDetention_requires_violation (i : RoutineEnforcementInput) :
    (routineEnforcementRule.expected i).2.1 = .established ↔
      i.isInboundOutboundTarget = .established ∧ i.violatesCustomsOrOtherLaw = .established := by
  simp [routineEnforcementRule, FactStatus.and_eq_established_iff]

theorem art6_materialDetention_requires_implication (i : RoutineEnforcementInput) :
    (routineEnforcementRule.expected i).2.2.2.2 = .established ↔
      i.materialRelatedToTarget = .established ∧
      i.materialImplicatedInViolation = .established := by
  simp [routineEnforcementRule, FactStatus.and_eq_established_iff]

/-- 第 6 条第 2 款：监管区与沿海沿边规定地区以外的走私案件调查检查与扣留输入。 -/
@[legal_model] structure OutsideZoneSearchInput where
  outsideZone : FactStatus
  investigatingSmugglingCase : FactStatus
  isCitizenResidence : FactStatus
  hasSmugglingSuspicion : FactStatus
  hasEvidenceProvingSuspicion : FactStatus
  approval : DirectorApprovalInput
  partyPresent : FactStatus
  witnessPresent : FactStatus

/-- 第 6 条第 2 款：区外场所/运输工具检查与财产扣留规则。
依次输出：（1）区外场所检查权（绝对排除公民住处，且须关长批准并满足当事人到场或见证人在场）、
（2）区外运输工具/货物/物品扣留权（须在区外查案、关长批准且达到“有证据证明有走私嫌疑”的较高证明标准）。
若否定一般走私嫌疑却肯定“有证据证明有走私嫌疑”，因逻辑自相矛盾返回 `.undetermined`。 -/
@[legal_model] def outsideZoneSearchRule :
    LegalModel (OutsideZoneSearchInput → FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 6 "2"
       "在海关监管区和海关附近沿海沿边规定地区以外，海关在调查走私案件时，对有走私嫌疑的运输工具和除公民住处以外的有藏匿走私货物、物品嫌疑的场所，经直属海关关长或者其授权的隶属海关关长批准，可以进行检查，有关当事人应当到场；当事人未到场的，在有见证人在场的情况下，可以径行检查；对其中有证据证明有走私嫌疑的运输工具、货物、物品，可以扣留。"
     methods := [.literal]
     conclusion := "监管区及规定地区以外的走私检查严禁进入公民住处，必须处于走私案件调查中且经关长批准并有当事人或见证人在场；扣留另须满足“有证据证明有走私嫌疑”的增强证据门槛，且本款未赋予检查身体或扣留人身权。"
     scopeNote := "仅判断第6条第2款区外场所检查与财产扣留依据，不涵盖第1款第6项连续追缉逃逸情形。"
     externalFacts := ["是否位于监管区及规定地区以外、是否在调查走私案件、场所是否为公民住处、走私嫌疑与证据情况、关长批准及当事人或见证人在场情况。"] },
   fun i =>
     if i.hasSmugglingSuspicion = .negated ∧ i.hasEvidenceProvingSuspicion = .established then
       (.undetermined, .undetermined)
     else
       let approved := directorApprovalRule.expected i.approval
       let presence := i.partyPresent.or i.witnessPresent
       let inspectPlace :=
         i.outsideZone.and
           (i.investigatingSmugglingCase.and
             (i.isCitizenResidence.not.and
               (i.hasSmugglingSuspicion.and (approved.and presence))))
       let detainProperty :=
         i.outsideZone.and
           (i.investigatingSmugglingCase.and
             (approved.and i.hasEvidenceProvingSuspicion))
       (inspectPlace, detainProperty)⟩

/-- 第 6 条第 2 款公民住处绝对排除定理：在监管区及沿海沿边规定地区以外，即使具备走私嫌疑、
关长批准和当事人到场，海关亦不得依据本款检查公民住处。 -/
theorem art6p2_citizenResidence_absolutely_barred (i : OutsideZoneSearchInput)
    (hRes : i.isCitizenResidence = .established)
    (hConsistent : ¬ (i.hasSmugglingSuspicion = .negated ∧ i.hasEvidenceProvingSuspicion = .established)) :
    (outsideZoneSearchRule.expected i).1 = .negated := by
  simp only [outsideZoneSearchRule, hConsistent, ite_false, hRes, FactStatus.not]
  cases i.outsideZone <;> cases i.investigatingSmugglingCase <;> rfl

/-- 第 6 条第 2 款矛盾输入保未定定理：若一般走私嫌疑已被否定却同时肯定“有证据证明有走私嫌疑”，
检查与扣留两项输出均保留 `.undetermined`。 -/
theorem art6p2_contradictory_suspicion_undetermined (i : OutsideZoneSearchInput)
    (hContra : i.hasSmugglingSuspicion = .negated ∧ i.hasEvidenceProvingSuspicion = .established) :
    outsideZoneSearchRule.expected i = (.undetermined, .undetermined) := by
  simp [outsideZoneSearchRule, hContra]

/-- 第 6 条第 2 款区外场所检查全称三态刻画定理：对任意非矛盾输入，
独立刻画区外检查权成立与否定的充要条件（涵盖当事人到场或见证人在场双通道，且未定输入不坍缩为否定）。 -/
theorem art6p2_inspectPlace_iff (i : OutsideZoneSearchInput)
    (hConsistent : ¬ (i.hasSmugglingSuspicion = .negated ∧ i.hasEvidenceProvingSuspicion = .established)) :
    ((outsideZoneSearchRule.expected i).1 = .established ↔
      i.outsideZone = .established ∧
      i.investigatingSmugglingCase = .established ∧
      i.isCitizenResidence = .negated ∧
      i.hasSmugglingSuspicion = .established ∧
      directorApprovalRule.expected i.approval = .established ∧
      (i.partyPresent = .established ∨ i.witnessPresent = .established)) ∧
    ((outsideZoneSearchRule.expected i).1 = .negated ↔
      i.outsideZone = .negated ∨
      i.investigatingSmugglingCase = .negated ∨
      i.isCitizenResidence = .established ∨
      i.hasSmugglingSuspicion = .negated ∨
      directorApprovalRule.expected i.approval = .negated ∨
      (i.partyPresent = .negated ∧ i.witnessPresent = .negated)) := by
  simp [outsideZoneSearchRule, hConsistent,
    FactStatus.and_eq_established_iff, not_eq_established_iff, or_eq_established_iff,
    and_eq_negated_iff, not_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 第 6 条第 2 款区外财物扣留全称三态刻画定理：对任意非矛盾输入，
独立刻画区外运输工具、货物、物品扣留权成立与否定的充要条件（须达到“有证据证明有走私嫌疑”增强门槛）。 -/
theorem art6p2_detainProperty_iff (i : OutsideZoneSearchInput)
    (hConsistent : ¬ (i.hasSmugglingSuspicion = .negated ∧ i.hasEvidenceProvingSuspicion = .established)) :
    ((outsideZoneSearchRule.expected i).2 = .established ↔
      i.outsideZone = .established ∧
      i.investigatingSmugglingCase = .established ∧
      directorApprovalRule.expected i.approval = .established ∧
      i.hasEvidenceProvingSuspicion = .established) ∧
    ((outsideZoneSearchRule.expected i).2 = .negated ↔
      i.outsideZone = .negated ∨
      i.investigatingSmugglingCase = .negated ∨
      directorApprovalRule.expected i.approval = .negated ∨
      i.hasEvidenceProvingSuspicion = .negated) := by
  simp [outsideZoneSearchRule, hConsistent,
    FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第 6 条第 2 款区外证据门槛与程序保护对照定理：对任意有效关长批准（含直属海关关长直接批准），
分别复验：
1. 当事人在场、仅有普通走私嫌疑而无增强证据时可检查不可扣留；
2. 当事人未到但有见证人在场、无增强证据时仍可径行检查且不可扣留；
3. 当事人未到且无见证人在场、无增强证据时既不得检查亦不得扣留；
4. 当事人在场且具备增强证据时检查与扣留均成立；
5. 当事人未到且无见证人在场时即便具备增强证据亦不得依该段径行检查。 -/
theorem art6p2_outsideZone_higher_threshold_asymmetry (a : DirectorApprovalInput)
    (hApp : directorApprovalRule.expected a = .established) :
    directorApprovalRule.expected ⟨.established, .negated, .negated⟩ = .established ∧
    outsideZoneSearchRule.expected
      ⟨.established, .established, .negated, .established, .negated, a, .established, .negated⟩ =
      (.established, .negated) ∧
    outsideZoneSearchRule.expected
      ⟨.established, .established, .negated, .established, .negated, a, .negated, .established⟩ =
      (.established, .negated) ∧
    outsideZoneSearchRule.expected
      ⟨.established, .established, .negated, .established, .negated, a, .negated, .negated⟩ =
      (.negated, .negated) ∧
    outsideZoneSearchRule.expected
      ⟨.established, .established, .negated, .established, .established, a, .established, .negated⟩ =
      (.established, .established) ∧
    (outsideZoneSearchRule.expected
      ⟨.established, .established, .negated, .established, .established, a, .negated, .negated⟩).1 =
      .negated := by
  refine ⟨rfl, ?_⟩
  simp [outsideZoneSearchRule, hApp, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 第 6 条第 3 款及第 5–8 项：规定地区划定、金融邮政查询、连续追缉、配备武器与法定其他权力。 -/
@[legal_model] structure ExtendedPowersInput where
  investigatingSmugglingCase : FactStatus
  approval : DirectorApprovalInput
  targetIsSuspectedEntityOrPerson : FactStatus
  defiedSupervisionAndFled : FactStatus
  forDutyFulfillment : FactStatus
  hasLawOrAdminRegGrant : FactStatus

/-- 第 6 条第 3 款第 5–8 项依次输出：（1）金融机构/邮政企业存款汇款查询权（第 5 项）、
（2）跨出监管区及规定地区的连续追缉带回权（第 6 项）、（3）履职配备武器权（第 7 项前段）、
（4）依据法律或行政法规行使的其他权力（第 8 项）。 -/
@[legal_model] def extendedPowersRule :
    LegalModel (ExtendedPowersInput → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 6 "3.5"
       "（五）在调查走私案件时，经直属海关关长或者其授权的隶属海关关长批准，可以查询案件涉嫌单位和涉嫌人员在金融机构、邮政企业的存款、汇款。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 6 "3"
          "海关附近沿海沿边规定地区的范围，由海关总署和国务院公安部门会同有关省级人民政府确定。",
          .relatedProvision, "第6条第3款导语规定沿海沿边规定地区的会同划定主体。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 6 "3.6"
          "（六）进出境运输工具或者个人违抗海关监管逃逸的，海关可以连续追至海关监管区和海关附近沿海沿边规定地区以外，将其带回处理。",
          .relatedProvision, "第6条第3款第6项确立违抗监管逃逸时的连续追缉权。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 6 "3.7"
          "（七）海关为履行职责，可以配备武器。海关工作人员佩带和使用武器的规则，由海关总署会同国务院公安部门制定，报国务院批准。",
          .relatedProvision, "第6条第3款第7项确立武器配备权与规则审批层级。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 6 "3.8"
          "（八）法律、行政法规规定由海关行使的其他权力。",
          .relatedProvision, "第6条第3款第8项将其他权力严格限定于法律与行政法规授权。"⟩]
     methods := [.literal]
     conclusion := "金融邮政存款汇款查询须处于走私调查中、经关长批准且指向涉嫌单位或人员；连续追缉限于违抗监管逃逸；其他权力须有法律或行政法规明文授权。"
     scopeNote := "第6项仅确认连续追缉并带回处理的权限，不含冻结、划拨存款（另见第60、61条）。"
     externalFacts := ["是否在调查走私案件、关长批准、被查询人是否涉嫌、是否存在违抗监管逃逸、是否因履职需要及是否存在法律或行政法规授权。"] },
   fun i =>
     let approved := directorApprovalRule.expected i.approval
     (i.investigatingSmugglingCase.and (approved.and i.targetIsSuspectedEntityOrPerson),
      i.defiedSupervisionAndFled,
      i.forDutyFulfillment,
      i.hasLawOrAdminRegGrant)⟩

theorem art6p3_financialInquiry_iff (i : ExtendedPowersInput) :
    (extendedPowersRule.expected i).1 = .established ↔
      i.investigatingSmugglingCase = .established ∧
      directorApprovalRule.expected i.approval = .established ∧
      i.targetIsSuspectedEntityOrPerson = .established := by
  simp [extendedPowersRule, FactStatus.and_eq_established_iff]

theorem art6p3_hotPursuit_and_otherPowers (i : ExtendedPowersInput) :
    (extendedPowersRule.expected i).2.1 = i.defiedSupervisionAndFled ∧
    (extendedPowersRule.expected i).2.2.2 = i.hasLawOrAdminRegGrant := by
  exact ⟨rfl, rfl⟩

/-! ## 第七条至第十三条：反干预、设关地原则、报关代理、备案配合与举报保护 -/

/-- 第 7 条：各地方、各部门对海关依法行使职权负支持义务，且绝对禁止非法干预。 -/
@[legal_model] def nonInterferenceRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 7 "1"
       "各地方、各部门应当支持海关依法行使职权，不得非法干预海关的执法活动。"
     methods := [.literal]
     conclusion := "海关依法行使职权触发地方与部门的支持义务；任何非法干预海关执法活动均构成禁止行为。"
     scopeNote := "不排斥第75、76条规定的监察、检察、审计等依法监督。"
     externalFacts := ["海关是否正在依法行使职权、地方或部门行为是否构成非法干预。"] },
   fun lawfulCustomsExercise unlawfulInterference =>
     (lawfulCustomsExercise, unlawfulInterference)⟩

theorem art7_nonInterference_iff (l u : FactStatus) :
    nonInterferenceRule.expected l u = (.established, .established) ↔
      l = .established ∧ u = .established := by
  simp [nonInterferenceRule]

/-- 第 8 条设关地进出境与临时非设关地例外输入。 -/
@[legal_model] structure PortEntryInput where
  throughCustomsPort : FactStatus
  specialCircumstances : FactStatus
  stateCouncilOrAuthorizedApproval : FactStatus
  compliesWithCustomsFormalities : FactStatus

/-- 第 8 条：进出境运输工具、货物、物品须经设关地点进出境；仅在“特殊情况 + 国务院或其授权机关批准 +
依本法办理海关手续”三项同时具备时，方允许经未设关地点临时进出境。 -/
@[legal_model] def portEntryRule : LegalModel (PortEntryInput → FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 8 "1"
       "进出境运输工具、货物、物品，必须通过设立海关的地点进境或者出境。在特殊情况下，需要经过未设立海关的地点临时进境或者出境的，必须经国务院或者国务院授权的机关批准，并依照本法规定办理海关手续。"
     methods := [.literal]
     conclusion := "经设关地点进出境符合主规则；未经设关地点时，须同时满足特殊情况、国务院或其授权机关批准以及依法办理海关手续三项要件。"
     scopeNote := "不包含第22条因不可抗力被迫在未设关地点停泊降落的紧急报告路径。"
     externalFacts := ["是否通过设立海关的地点、是否属特殊情况、是否经国务院或其授权机关批准、是否依本法办理海关手续。"] },
   fun i =>
     i.throughCustomsPort.or
       (i.specialCircumstances.and
         (i.stateCouncilOrAuthorizedApproval.and i.compliesWithCustomsFormalities))⟩

theorem art8_portEntry_iff (i : PortEntryInput) :
    portEntryRule.expected i = .established ↔
      i.throughCustomsPort = .established ∨
      (i.specialCircumstances = .established ∧
       i.stateCouncilOrAuthorizedApproval = .established ∧
       i.compliesWithCustomsFormalities = .established) := by
  simp [portEntryRule, or_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第 9 条申报纳税办理方式分类。 -/
@[legal_model, legal_non_action] inductive DeclarationChannel where
  | selfHandled
  | customsBrokerEnterprise
  | otherEntrustedPerson
  deriving DecidableEq, Repr

@[legal_model] def declarationChannels : LegalModel (List DeclarationChannel) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 9 "1"
       "进出口货物，除另有规定的外，可以由进出口货物收发货人自行办理报关纳税手续，也可以由进出口货物收发货人委托报关企业办理报关纳税手续。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 9 "2"
          "进出境物品的所有人可以自行办理报关纳税手续，也可以委托他人办理报关纳税手续。",
          .relatedProvision, "第9条第2款规定进出境物品所有人可委托他人办理。"⟩]
     methods := [.literal]
     conclusion := "第9条区分自行办理、委托报关企业与委托他人三种办理渠道。"
     scopeNote := "仅刻画第9条两款规定的办理渠道类别。" },
   [.selfHandled, .customsBrokerEnterprise, .otherEntrustedPerson]⟩

@[legal_model] def declarationChannelTerms :
    LegalModel.EnumerationMapping declarationChannels where
  entries :=
    [("自行办理报关纳税手续", [.selfHandled]),
     ("委托报关企业办理报关纳税手续", [.customsBrokerEnterprise]),
     ("委托他人办理报关纳税手续", [.otherEntrustedPerson])]

/-- 第 9 条：进出口货物（无另有规定时）仅限自行办理或委托报关企业；进出境物品所有人可自行或委托他人办理。
输出 `(goodsPermitted, articlesPermitted)`。 -/
@[legal_model] def declarationEntrustmentRule :
    LegalModel (DeclarationChannel → FactStatus → FactStatus × FactStatus) :=
  ⟨{ declarationChannels.reading with
     conclusion := "无另有规定时，进出口货物仅允许收发货人自行办理或委托报关企业办理，不包含委托一般非报关企业个人；进出境物品则允许所有人自行或委托任意他人办理。"
     scopeNote := "当货物存在“另有规定”或该事实未明时，货物路径返回未定。"
     externalFacts := ["拟采用的办理渠道、进出口货物是否存在另有规定。"] },
   fun ch otherwisePrescribed =>
     let goodsPerm : FactStatus :=
       if otherwisePrescribed = .negated then
         match ch with
         | .selfHandled | .customsBrokerEnterprise => .established
         | .otherEntrustedPerson => .negated
       else .undetermined
     let articlesPerm : FactStatus := .established
     (goodsPerm, articlesPerm)⟩

/-- 第 9 条货物与物品委托代理主体不对称定理：委托非报关企业的一般他人办理报关纳税手续，
对进出境物品合法，但对无特别规定的进出口货物被排除。 -/
theorem art9_goods_vs_articles_entrustment_asymmetry :
    declarationEntrustmentRule.expected .otherEntrustedPerson .negated = (.negated, .established) ∧
    declarationEntrustmentRule.expected .customsBrokerEnterprise .negated = (.established, .established) := by
  exact ⟨rfl, rfl⟩

/-- 第 10 条报关代理模式：以委托人名义（直接代理）或以报关企业自己名义（间接代理）。 -/
@[legal_model, legal_non_action] inductive AgencyMode where
  | inPrincipalName
  | inBrokerOwnName
  deriving DecidableEq, Repr

@[legal_model] def agencyModes : LegalModel (List AgencyMode) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 10 "1"
       "报关企业接受进出口货物收发货人的委托，以委托人的名义办理报关手续的，应当向海关提交由委托人签署的授权委托书，遵守本法对委托人的各项规定。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 10 "2"
          "报关企业接受进出口货物收发货人的委托，以自己的名义办理报关手续的，应当承担与收发货人相同的法律责任。",
          .relatedProvision, "第10条第2款规定以自己名义报关的等同责任规则。"⟩]
     methods := [.literal]
     conclusion := "第10条将委托报关区分为以委托人名义办理与以报关企业自己名义办理两种代理模式。"
     scopeNote := "限于报关企业接受进出口货物收发货人委托的货物报关场景。" },
   [.inPrincipalName, .inBrokerOwnName]⟩

@[legal_model] def agencyModeTerms : LegalModel.EnumerationMapping agencyModes where
  entries :=
    [("以委托人的名义办理报关手续", [.inPrincipalName]),
     ("以自己的名义办理报关手续", [.inBrokerOwnName])]

/-- 第 10 条代理合规与双向如实/合理审查输入。 -/
@[legal_model] structure BrokerageAgencyInput where
  mode : AgencyMode
  signedPowerOfAttorneySubmitted : FactStatus
  observesPrincipalRules : FactStatus
  principalProvidedTruthfulFacts : FactStatus
  brokerReasonablyReviewedTruthfulness : FactStatus

/-- 第 10 条：依次输出（1）直接代理形式及守法合规、（2）是否触发与收发货人相同的法律责任（间接代理）、
（3）委托人如实提供义务与报关企业合理审查义务的双向履行状态。 -/
@[legal_model] def brokerageAgencyRule :
    LegalModel (BrokerageAgencyInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ agencyModes.reading with
     supporting := agencyModes.reading.supporting ++
       [⟨legislativePurposeRule.reading.source.atPosition 10 "3"
          "委托人委托报关企业办理报关手续的，应当向报关企业提供所委托报关事项的真实情况；报关企业接受委托人的委托办理报关手续的，应当对委托人所提供情况的真实性进行合理审查。",
          .relatedProvision, "第10条第3款规定委托人如实提供与报关企业合理审查的双向义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以委托人名义代理须提交签署授权委托书并遵守对委托人的各项规定；以自己名义代理直接承担与收发货人相同的法律责任；无论何种代理模式，均适用双向如实提供与合理审查义务。"
     scopeNote := "合理审查的实务边界由个案外部事实输入，本模型不以结果错误反推未尽合理审查。"
     externalFacts := ["代理模式、是否提交委托人签署授权委托书、是否遵守对委托人规定、委托人是否提供真实情况、报关企业是否进行合理审查。"] },
   fun i =>
     let directCompliant : FactStatus :=
       match i.mode with
       | .inPrincipalName => i.signedPowerOfAttorneySubmitted.and i.observesPrincipalRules
       | .inBrokerOwnName => .established
     let sameLiabilityAsConsignor : FactStatus :=
       match i.mode with
       | .inPrincipalName => .negated
       | .inBrokerOwnName => .established
     let mutualDuty := i.principalProvidedTruthfulFacts.and i.brokerReasonablyReviewedTruthfulness
     (directCompliant, sameLiabilityAsConsignor, mutualDuty)⟩

theorem art10_agency_differentiation (i : BrokerageAgencyInput) :
    (i.mode = .inPrincipalName →
      (brokerageAgencyRule.expected i).2.1 = .negated ∧
      ((brokerageAgencyRule.expected i).1 = .established ↔
        i.signedPowerOfAttorneySubmitted = .established ∧ i.observesPrincipalRules = .established)) ∧
    (i.mode = .inBrokerOwnName →
      (brokerageAgencyRule.expected i).2.1 = .established) ∧
    ((brokerageAgencyRule.expected i).2.2 = .established ↔
      i.principalProvidedTruthfulFacts = .established ∧
      i.brokerReasonablyReviewedTruthfulness = .established) := by
  cases h : i.mode <;>
    simp [brokerageAgencyRule, h, FactStatus.and_eq_established_iff]

/-- 第 11 条报关备案与禁止非法代理：依次输出（1）办理报关手续的备案合规、（2）非法代理他人报关的禁令触发。 -/
@[legal_model] def customsFilingRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 11 "1"
       "进出口货物收发货人、报关企业办理报关手续，应当依法向海关备案。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 11 "2"
          "报关企业和报关人员不得非法代理他人报关。",
          .relatedProvision, "第11条第2款明令禁止报关企业和报关人员非法代理他人报关。"⟩]
     methods := [.literal]
     conclusion := "收发货人和报关企业办理报关须先依法向海关备案；报关企业和报关人员严禁非法代理他人报关。"
     scopeNote := "2021年修正已将原注册登记改为备案制；相应罚则见第88、89条。"
     externalFacts := ["是否办理货物报关手续、是否依法向海关备案、是否存在非法代理他人报关行为。"] },
   fun conductingDeclaration filedWithCustoms illegalAgency =>
     (conductingDeclaration.not.or filedWithCustoms, illegalAgency)⟩

theorem art11_filing_required_when_declaring (f a : FactStatus) :
    (customsFilingRule.expected .established f a).1 = .established ↔ f = .established := by
  simp [customsFilingRule, FactStatus.not, or_eq_established_iff]

/-- 第 12 条配合海关履职与暴力抗拒协助义务：依次输出（1）有关单位和个人如实回答并配合且不阻挠的合规性、
（2）受暴力抗拒时公安机关和人民武装警察部队的法定协助义务。 -/
@[legal_model] def cooperationAndPoliceAssistRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 12 "1"
       "海关依法执行职务，有关单位和个人应当如实回答询问，并予以配合，任何单位和个人不得阻挠。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 12 "2"
          "海关执行职务受到暴力抗拒时，执行有关任务的公安机关和人民武装警察部队应当予以协助。",
          .relatedProvision, "第12条第2款规定受暴力抗拒时的武装与警务协助义务。"⟩]
     methods := [.literal]
     conclusion := "海关依法履职时，有关单位和个人须如实回答、予以配合且不得阻挠；受暴力抗拒触发有关公安机关和武警部队的法定协助义务。"
     scopeNote := "协助义务以海关执行职务受到暴力抗拒为法定触发条件。"
     externalFacts := ["海关是否依法执行职务、是否如实回答并配合、是否阻挠、是否受到暴力抗拒。"] },
   fun lawfulDuty truthfulAnswer cooperated obstructed violentResistance =>
     (lawfulDuty.not.or (truthfulAnswer.and (cooperated.and obstructed.not)),
      lawfulDuty.and violentResistance)⟩

theorem art12_cooperation_and_assist_iff (t c o v : FactStatus) :
    (cooperationAndPoliceAssistRule.expected .established t c o v).1 = .established ↔
      t = .established ∧ c = .established ∧ o = .negated := by
  simp only [cooperationAndPoliceAssistRule]
  rw [show FactStatus.established.not = .negated from rfl]
  simp [or_eq_established_iff, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem art12_violentResistance_triggers_assist (l t c o v : FactStatus) :
    (cooperationAndPoliceAssistRule.expected l t c o v).2 = .established ↔
      l = .established ∧ v = .established := by
  simp [cooperationAndPoliceAssistRule, FactStatus.and_eq_established_iff]

/-- 第 13 条举报制度四项规则输入。 -/
@[legal_model] structure WhistleblowerInput where
  reportsEvasionOfSupervision : FactStatus
  meritoriousContribution : FactStatus
  isInformant : FactStatus

/-- 第 13 条：依次输出（1）任何单位或个人享有举报权、（2）有功举报或协助查获触发海关精神或物质奖励义务、
（3）海关对举报人负法定保密义务。 -/
@[legal_model] def whistleblowerRule :
    LegalModel (WhistleblowerInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := legislativePurposeRule.reading.source.atPosition 13 "2"
       "任何单位和个人均有权对违反本法规定逃避海关监管的行为进行举报。"
     supporting :=
       [⟨legislativePurposeRule.reading.source.atPosition 13 "1"
          "海关建立对违反本法规定逃避海关监管行为的举报制度。",
          .relatedProvision, "第13条第1款确立举报制度建立义务。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 13 "3"
          "海关对举报或者协助查获违反本法案件的有功单位和个人，应当给予精神的或者物质的奖励。",
          .relatedProvision, "第13条第3款确立有功奖励义务。"⟩,
        ⟨legislativePurposeRule.reading.source.atPosition 13 "4"
          "海关应当为举报人保密。",
          .relatedProvision, "第13条第4款确立举报人保密义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "任何单位和个人均享有举报逃避海关监管行为的权利；举报或协助查获有功的应当给予精神或物质奖励；只要属于举报人，海关即负保密义务，不以查证有功为保密前提。"
     scopeNote := "未履行保密义务的处分责任另见第98条。"
     externalFacts := ["举报内容是否指向违反本法逃避海关监管行为、是否属于有功单位或个人、是否具有举报人身份。"] },
   fun i => (i.reportsEvasionOfSupervision, i.meritoriousContribution, i.isInformant)⟩

/-- 第 13 条保密独立于有功奖励定理：即使举报尚未构成立功奖励条件，海关仍须为举报人保密。 -/
theorem art13_confidentiality_independent_of_reward :
    whistleblowerRule.expected ⟨.established, .negated, .established⟩ =
      (.established, .negated, .established) := by
  rfl

-- 条款定位回归检验
example :
    [legislativePurposeRule.reading.source, customsCoreFunctions.reading.source,
     verticalSystemRule.reading.source, antiSmugglingPoliceDuties.reading.source,
     seizedSmugglingTransferRule.reading.source, routineEnforcementRule.reading.source,
     outsideZoneSearchRule.reading.source, extendedPowersRule.reading.source,
     nonInterferenceRule.reading.source, portEntryRule.reading.source,
     declarationChannels.reading.source, agencyModes.reading.source,
     customsFilingRule.reading.source, cooperationAndPoliceAssistRule.reading.source,
     whistleblowerRule.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(1, "1"), (2, "1"), (3, "2"), (4, "1"), (5, "2"), (6, "1.1"), (6, "2"), (6, "3.5"),
     (7, "1"), (8, "1"), (9, "1"), (10, "1"), (11, "1"), (12, "1"), (13, "2")] := by rfl

/-! ## 三态否定与完整刻画补充定理 -/

theorem art1_legislativePurpose_negated_iff (i : LegislativePurposeInput) :
    legislativePurposeRule.expected i = .negated ↔
      i.protectsSovereigntyAndInterests = .negated ∨
      i.strengthensCustomsSupervision = .negated ∨
      i.promotesForeignExchange = .negated ∨
      i.safeguardsModernization = .negated := by
  simp [legislativePurposeRule, FactStatus.and_eq_negated_iff]

theorem art2_customsMandate_negated_iff (i : CustomsMandateInput) :
    customsMandateRule.expected i = .negated ↔
      i.isCustomsOrgan = .negated ∨
      i.hasStatutoryOrRegBasis = .negated ∨
      (i.targetFunction = .superviseInboundOutbound ∧ i.isInboundOutboundScope = .negated) := by
  cases h : i.targetFunction <;>
    simp [customsMandateRule, h, FactStatus.and_eq_negated_iff, or_assoc]

theorem art3_verticalSystem_negated_iff (i : VerticalSystemInput) :
    ((verticalSystemRule.expected i).1 = .negated ↔
      i.atOpenPort = .negated ∧ i.atConcentratedSupervisionSite = .negated) ∧
    ((verticalSystemRule.expected i).2 = .negated ↔
      i.lawfullyExercising = .negated ∨
      i.reportsToGacc = .negated ∨
      i.subordinateToLocalDivision = .established) := by
  simp [verticalSystemRule, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art4_antiSmugglingPolice_tristate_iff (i : AntiSmugglingPoliceInput) :
    ((antiSmugglingPoliceRule.expected i).1 = .negated ↔
      i.withinSmugglingCrimeJurisdiction = .negated ∨
      i.followsCriminalProcedureLaw = .negated) ∧
    ((antiSmugglingPoliceRule.expected i).2.1 = .negated ↔
      i.handledByBranch = .negated ∨
      i.withinSmugglingCrimeJurisdiction = .negated ∨
      i.transferredToCompetentProcuratorate = .negated) ∧
    ((antiSmugglingPoliceRule.expected i).2.2 = .established ↔
      i.withinSmugglingCrimeJurisdiction = .established ∧
      i.followsCriminalProcedureLaw = .established ∧
      i.localPoliceCooperationRequested = .established) ∧
    ((antiSmugglingPoliceRule.expected i).2.2 = .negated ↔
      i.withinSmugglingCrimeJurisdiction = .negated ∨
      i.followsCriminalProcedureLaw = .negated ∨
      i.localPoliceCooperationRequested = .negated) := by
  simp [antiSmugglingPoliceRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    and_assoc, or_assoc]

theorem art5_seizedSmugglingTransfer_negated_iff (i : SeizedSmugglingTransferInput) :
    ((seizedSmugglingTransferRule.expected i).1 = .negated ↔
      i.seizedByOtherAdminDept = .negated ∨ i.warrantsAdminPenalty = .negated) ∧
    ((seizedSmugglingTransferRule.expected i).2 = .negated ↔
      i.seizedByOtherAdminDept = .negated ∨ i.suspectedCrime = .negated) := by
  simp [seizedSmugglingTransferRule, FactStatus.and_eq_negated_iff]

theorem art6_directorApproval_negated_iff (a : DirectorApprovalInput) :
    directorApprovalRule.expected a = .negated ↔
      a.directDirectorApproves = .negated ∧
      (a.directDirectorAuthorizesSubordinate = .negated ∨
       a.subordinateDirectorApproves = .negated) := by
  simp [directorApprovalRule, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art6_routineEnforcement_tristate_iff (i : RoutineEnforcementInput) :
    (routineEnforcementRule.expected i).1 = i.isInboundOutboundTarget ∧
    ((routineEnforcementRule.expected i).2.1 = .negated ↔
      i.isInboundOutboundTarget = .negated ∨ i.violatesCustomsOrOtherLaw = .negated) ∧
    ((routineEnforcementRule.expected i).2.2.1 = .established ↔
      i.isInboundOutboundPerson = .established ∧ i.suspectedViolation = .established) ∧
    ((routineEnforcementRule.expected i).2.2.1 = .negated ↔
      i.isInboundOutboundPerson = .negated ∨ i.suspectedViolation = .negated) ∧
    (routineEnforcementRule.expected i).2.2.2.1 = i.materialRelatedToTarget ∧
    ((routineEnforcementRule.expected i).2.2.2.2 = .negated ↔
      i.materialRelatedToTarget = .negated ∨ i.materialImplicatedInViolation = .negated) := by
  simp [routineEnforcementRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art6p3_extendedPowers_tristate_iff (i : ExtendedPowersInput) :
    ((extendedPowersRule.expected i).1 = .negated ↔
      i.investigatingSmugglingCase = .negated ∨
      (i.approval.directDirectorApproves = .negated ∧
       (i.approval.directDirectorAuthorizesSubordinate = .negated ∨
        i.approval.subordinateDirectorApproves = .negated)) ∨
      i.targetIsSuspectedEntityOrPerson = .negated) ∧
    (extendedPowersRule.expected i).2.2.1 = i.forDutyFulfillment := by
  simp [extendedPowersRule, directorApprovalRule, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

theorem art7_nonInterference_eq (l u : FactStatus) :
    nonInterferenceRule.expected l u = (l, u) :=
  rfl

theorem art8_portEntry_negated_iff (i : PortEntryInput) :
    portEntryRule.expected i = .negated ↔
      i.throughCustomsPort = .negated ∧
      (i.specialCircumstances = .negated ∨
       i.stateCouncilOrAuthorizedApproval = .negated ∨
       i.compliesWithCustomsFormalities = .negated) := by
  simp [portEntryRule, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art9_declarationEntrustment_tristate_iff (ch : DeclarationChannel) (oth : FactStatus) :
    ((declarationEntrustmentRule.expected ch oth).1 = .established ↔
      oth = .negated ∧ (ch = .selfHandled ∨ ch = .customsBrokerEnterprise)) ∧
    ((declarationEntrustmentRule.expected ch oth).1 = .negated ↔
      oth = .negated ∧ ch = .otherEntrustedPerson) ∧
    (declarationEntrustmentRule.expected ch oth).2 = .established := by
  cases ch <;> cases oth <;> decide

theorem art10_brokerageAgency_tristate_iff (i : BrokerageAgencyInput) :
    ((brokerageAgencyRule.expected i).1 = .established ↔
      i.mode = .inBrokerOwnName ∨
      (i.mode = .inPrincipalName ∧ i.signedPowerOfAttorneySubmitted = .established ∧
       i.observesPrincipalRules = .established)) ∧
    ((brokerageAgencyRule.expected i).1 = .negated ↔
      i.mode = .inPrincipalName ∧
      (i.signedPowerOfAttorneySubmitted = .negated ∨ i.observesPrincipalRules = .negated)) ∧
    ((brokerageAgencyRule.expected i).2.2 = .negated ↔
      i.principalProvidedTruthfulFacts = .negated ∨
      i.brokerReasonablyReviewedTruthfulness = .negated) := by
  cases h : i.mode <;>
    simp [brokerageAgencyRule, h, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art11_customsFiling_tristate_iff (d f a : FactStatus) :
    ((customsFilingRule.expected d f a).1 = .established ↔
      d = .negated ∨ f = .established) ∧
    ((customsFilingRule.expected d f a).1 = .negated ↔
      d = .established ∧ f = .negated) ∧
    (customsFilingRule.expected d f a).2 = a := by
  simp [customsFilingRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art12_cooperationAndPoliceAssist_tristate_iff (l t c o v : FactStatus) :
    ((cooperationAndPoliceAssistRule.expected l t c o v).1 = .established ↔
      l = .negated ∨ (t = .established ∧ c = .established ∧ o = .negated)) ∧
    ((cooperationAndPoliceAssistRule.expected l t c o v).1 = .negated ↔
      l = .established ∧ (t = .negated ∨ c = .negated ∨ o = .established)) ∧
    ((cooperationAndPoliceAssistRule.expected l t c o v).2 = .negated ↔
      l = .negated ∨ v = .negated) := by
  simp [cooperationAndPoliceAssistRule, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art13_whistleblower_eq (i : WhistleblowerInput) :
    whistleblowerRule.expected i =
      (i.reportsEvasionOfSupervision, i.meritoriousContribution, i.isInformant) :=
  rfl

end CnLaw.Semantics.Administrative.CustomsLaw.GeneralPowers
