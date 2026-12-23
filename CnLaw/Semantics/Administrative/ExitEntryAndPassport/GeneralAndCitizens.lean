import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国出境入境管理法》总则、中国公民出境入境与附则（第1–14、89–93条）

2012年6月30日通过，2013年7月1日施行，现行有效（全国法律骨架 `cn_04_058`）。
官方文本核对自国家法律法规数据库与固定镜像 `lexifina/china-law@8cfb75cf/法律/出境入境管理法`。

本模块覆盖《出境入境管理法》第一章（第1–8条）、第二章（第9–14条）与第八章（第89–93条），
共19个尚未纳入已有专题的条文：
1. 第一章：立法目的与四类适用范围、中国公民与外国人权益保护及义务、公安部/外交部/边检/地方公安
   分工与委托、统一信息平台、开放口岸与特批地点出入境、口岸限定区域与物品/货物边检（通知海关）、
   生物识别留存（国务院批准）与对等措施、服务执法要求；
2. 第二章：中国公民护照/签证（互免协议与两部另规例外）/海员证义务、往来港澳台通行证、
   边检查验与专用通道、第12条六项不准出境情形、华侨回国定居双渠道申请与护照在境内七类事务中
   的身份证明效力；
3. 第八章：第89条“出境”“入境”“外国人”法定定义（严格限定本法作用域）、第90条边境省区地方性规范
   （国务院批准 + 边界协定）、第91条外交领事特权豁免特别法优先、第92条外国人证件缴费义务、
   第93条2013年7月1日施行及废止1985年两法的时间边界。

未核定事实一律采用三值 `FactStatus`，缺失日期或年龄用 `none` 保留未决，不静默补加原文外前提。
-/

namespace CnLaw.Semantics.Administrative.ExitEntryAndPassport.GeneralAndCitizens
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值前提未确证时保留未定，避免越域推出肯定或否定结论"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

@[legal_auxiliary "三值前提门控展开辅助定理，不含独立法律判断"]
private theorem whenConfirmed_iff (c r : FactStatus) :
    whenConfirmed c r = .established ↔ c = .established ∧ r = .established := by
  cases c <;> cases r <;> decide

@[legal_auxiliary "三值逻辑合取展开辅助定理，不含独立法律判断"]
private theorem both_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取展开辅助定理，不含独立法律判断"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定展开辅助定理，不含独立法律判断"]
private theorem not_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值布尔提升还原辅助定理，不含独立法律判断"]
private theorem ofBool_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 第一章 总则（第1–8条） -/

/-- 第1条立法目的评估记录。 -/
@[legal_model] structure LegislativePurposeInput where
  regulatesExitEntry : FactStatus
  safeguardsSovereigntySecurityOrder : FactStatus
  promotesExternalExchangeAndOpening : FactStatus

/-- 第1条：规范出境入境管理、维护主权安全秩序、促进对外交往开放。 -/
@[legal_model] def art1Purpose : LegalModel (LegislativePurposeInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 1, "1"⟩,
        "为了规范出境入境管理，维护中华人民共和国的主权、安全和社会秩序，促进对外交往和对外开放，制定本法。"⟩
     methods := [.literal]
     conclusion := "第1条确立规范出境入境管理、维护国家主权安全和社会秩序以及促进对外交往开放三项并行立法宗旨，作为体系与目的解释基准。"
     scopeNote := "仅刻画三项目标齐备与否的核对结构，不独立创设具体行政处罚或行政许可要件。"
     externalFacts := ["待评估措施是否符合规范管理、维护主权安全秩序与促进对外交往开放三项宗旨。"] },
   fun r => FactStatus.all
     [r.regulatesExitEntry, r.safeguardsSovereigntySecurityOrder, r.promotesExternalExchangeAndOpening]⟩

/-- 三项立法宗旨全部成立时整体宗旨核对成立；任一项未确证时不成立。 -/
theorem art1Purpose_iff (r : LegislativePurposeInput) :
    (art1Purpose.expected r = .established ↔
      r.regulatesExitEntry = .established ∧
      r.safeguardsSovereigntySecurityOrder = .established ∧
      r.promotesExternalExchangeAndOpening = .established) ∧
    (art1Purpose.expected r = .negated ↔
      r.regulatesExitEntry = .negated ∨
      r.safeguardsSovereigntySecurityOrder = .negated ∨
      r.promotesExternalExchangeAndOpening = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art1Purpose, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第2条本法适用的四类事项范围。 -/
@[legal_model, legal_non_action] inductive ScopeDomain where
  | citizenExitEntry
  | foreignerEntryExit
  | foreignerStayResidence
  | transportBorderInspection
  deriving DecidableEq, Repr

@[legal_model] def art2Domains : LegalModel (List ScopeDomain) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 2, "1"⟩,
        "中国公民出境入境、外国人入境出境、外国人在中国境内停留居留的管理，以及交通运输工具出境入境的边防检查，适用本法。"⟩
     methods := [.literal]
     conclusion := "本法适用范围涵盖中国公民出境入境、外国人入境出境、外国人在华停留居留管理及交通运输工具出境入境边防检查四类事项。"
     scopeNote := "本枚举仅对应第2条明列四类事项；外交特权豁免等特别规则另依第91条核查。"
     externalFacts := ["争议事项所属管理领域。"] },
   [.citizenExitEntry, .foreignerEntryExit, .foreignerStayResidence, .transportBorderInspection]⟩

@[legal_model] def art2DomainTerms : LegalModel.EnumerationMapping art2Domains where
  entries := [
    ("中国公民出境入境", [.citizenExitEntry]),
    ("外国人入境出境", [.foreignerEntryExit]),
    ("外国人在中国境内停留居留的管理", [.foreignerStayResidence]),
    ("交通运输工具出境入境的边防检查", [.transportBorderInspection])
  ]

/-- 第2条适用性输入。 -/
@[legal_model] structure LawScopeInput where
  citizenExitEntry : FactStatus
  foreignerEntryExit : FactStatus
  foreignerStayResidence : FactStatus
  transportBorderInspection : FactStatus

/-- 任一法定事项领域成立即落入本法调整范围。 -/
@[legal_model] def art2Applicability : LegalModel (LawScopeInput → FactStatus) :=
  ⟨{ source := art2Domains.reading.source
     methods := [.literal]
     conclusion := "四类法定管理事项中任一成立即触发本法适用；四类均排除时本条不适用。"
     scopeNote := "仅判断是否落入第2条四类调整对象，不排除第90、91条特别规范的优先适用。"
     externalFacts := ["事项是否属于中国公民出境入境、外国人入境出境、外国人停留居留或交通运输工具边防检查。"] },
   fun r => (r.citizenExitEntry.or r.foreignerEntryExit).or
     (r.foreignerStayResidence.or r.transportBorderInspection)⟩

theorem art2Applicability_iff (r : LawScopeInput) :
    (art2Applicability.expected r = .established ↔
      r.citizenExitEntry = .established ∨ r.foreignerEntryExit = .established ∨
      r.foreignerStayResidence = .established ∨ r.transportBorderInspection = .established) ∧
    (art2Applicability.expected r = .negated ↔
      r.citizenExitEntry = .negated ∧ r.foreignerEntryExit = .negated ∧
      r.foreignerStayResidence = .negated ∧ r.transportBorderInspection = .negated) := by
  simp [art2Applicability, either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

/-- 第3条：中国公民与外国人权益保护及在华外国人行为底线。 -/
@[legal_model] structure RightsAndDutiesInput where
  chineseCitizenExitEntry : FactStatus
  foreignerInChina : FactStatus
  obeysChineseLaw : FactStatus
  endangersNationalSecurity : FactStatus
  harmsPublicInterest : FactStatus
  disruptsPublicOrder : FactStatus

@[legal_model] structure RightsAndDutiesOutcome where
  citizenRightsProtected : FactStatus
  foreignerRightsProtected : FactStatus
  foreignerDutyCompliant : FactStatus

@[legal_model] def art3RightsAndDuties : LegalModel (RightsAndDutiesInput → RightsAndDutiesOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 3, "2"⟩,
        "在中国境内的外国人的合法权益受法律保护。在中国境内的外国人应当遵守中国法律，不得危害中国国家安全、损害社会公共利益、破坏社会公共秩序。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 3, "1"⟩,
         "国家保护中国公民出境入境合法权益。"⟩,
        .relatedProvision, "第3条第1款确立国家对中国公民出境入境合法权益的保护义务。"⟩
     ]
     conclusion := "中国公民出境入境合法权益受国家保护；在华外国人合法权益受保护，同时负有遵守中国法律且不危害国家安全、不损害社会公共利益、不破坏社会公共秩序四项并列义务。"
     scopeNote := "仅核在华外国人的合规义务结构与两类主体权益保护触发，不替个案裁断具体违法事实。"
     externalFacts := ["主体身份（中国公民或境内外国人）、遵守中国法律及三项禁止行为事实。"] },
   fun r =>
     { citizenRightsProtected := r.chineseCitizenExitEntry
       foreignerRightsProtected := r.foreignerInChina
       foreignerDutyCompliant := whenConfirmed r.foreignerInChina
         (FactStatus.all
           [r.obeysChineseLaw, r.endangersNationalSecurity.not,
            r.harmsPublicInterest.not, r.disruptsPublicOrder.not]) }⟩

theorem art3ForeignerDuty_iff (r : RightsAndDutiesInput) :
    (art3RightsAndDuties.expected r).foreignerDutyCompliant = .established ↔
      r.foreignerInChina = .established ∧
      r.obeysChineseLaw = .established ∧
      r.endangersNationalSecurity = .negated ∧
      r.harmsPublicInterest = .negated ∧
      r.disruptsPublicOrder = .negated := by
  by_cases h : r.foreignerInChina = .established
  · simp [art3RightsAndDuties, whenConfirmed, h, FactStatus.all_eq_established_iff, not_iff]
  · simp [art3RightsAndDuties, whenConfirmed, h]

/-- 第4条出境入境管理职能分配与委托受理输入。 -/
@[legal_model] structure OrganCompetenceInput where
  isOverseasEmbassyOrConsulate : FactStatus
  isMfaDelegatedOverseasPost : FactStatus
  isBorderInspectionOrgan : FactStatus
  isCountyPlusLocalPoliceOrExitEntry : FactStatus
  isCountyPlusLocalPoliceExitEntry : FactStatus
  isCountyPlusLocalForeignAffairs : FactStatus
  delegatedByMps : FactStatus
  delegatedByMfa : FactStatus
  withinDelegatorScope : FactStatus

@[legal_model] structure OrganCompetenceOutcome where
  overseasVisaAuthority : FactStatus
  borderInspectionAuthority : FactStatus
  stayResidenceAuthority : FactStatus
  delegatedIntakeAuthority : FactStatus

@[legal_model] def art4OrganCompetence : LegalModel (OrganCompetenceInput → OrganCompetenceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 4, "2"⟩,
        "中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构（以下称驻外签证机关）负责在境外签发外国人入境签证。出入境边防检查机关负责实施出境入境边防检查。县级以上地方人民政府公安机关及其出入境管理机构负责外国人停留居留管理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 4, "1"⟩,
         "公安部、外交部按照各自职责负责有关出境入境事务的管理。"⟩,
        .relatedProvision, "第4条第1款确立公安部、外交部各自职责分工。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 4, "3"⟩,
         "公安部、外交部可以在各自职责范围内委托县级以上地方人民政府公安机关出入境管理机构、县级以上地方人民政府外事部门受理外国人入境、停留居留申请。"⟩,
        .relatedProvision, "第4条第3款规定两部在各自职责范围内委托地方机关受理申请的授权链。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 4, "4"⟩,
         "公安部、外交部在出境入境事务管理中，应当加强沟通配合，并与国务院有关部门密切合作，按照各自职责分工，依法行使职权，承担责任。"⟩,
        .relatedProvision, "第4条第4款规定部门协作与权责一致原则。"⟩
     ]
     conclusion := "驻外使领馆或外交部委托的其他驻外机构为驻外签证机关；边检机关负责边防检查；县级以上地方公安及其出入境管理机构负责外国人停留居留管理；受托受理须符合机关类别、相应部委委托及委托人职责范围三要件。"
     scopeNote := "仅核机关职责类别与委托受理前提，不判断具体地域管辖或个案审批结果。"
     externalFacts := ["机关身份、层级、是否获公安部或外交部委托及委托事项是否在其职责范围内。"] },
   fun r =>
     { overseasVisaAuthority := r.isOverseasEmbassyOrConsulate.or r.isMfaDelegatedOverseasPost
       borderInspectionAuthority := r.isBorderInspectionOrgan
       stayResidenceAuthority := r.isCountyPlusLocalPoliceOrExitEntry
       delegatedIntakeAuthority := r.withinDelegatorScope.and
         ((r.isCountyPlusLocalPoliceExitEntry.and r.delegatedByMps).or
          (r.isCountyPlusLocalForeignAffairs.and r.delegatedByMfa)) }⟩

theorem art4DelegatedIntake_iff (r : OrganCompetenceInput) :
    ((art4OrganCompetence.expected r).delegatedIntakeAuthority = .established ↔
      r.withinDelegatorScope = .established ∧
      ((r.isCountyPlusLocalPoliceExitEntry = .established ∧ r.delegatedByMps = .established) ∨
       (r.isCountyPlusLocalForeignAffairs = .established ∧ r.delegatedByMfa = .established))) ∧
    ((art4OrganCompetence.expected r).delegatedIntakeAuthority = .negated ↔
      r.withinDelegatorScope = .negated ∨
      ((r.isCountyPlusLocalPoliceExitEntry = .negated ∨ r.delegatedByMps = .negated) ∧
       (r.isCountyPlusLocalForeignAffairs = .negated ∨ r.delegatedByMfa = .negated))) := by
  simp [art4OrganCompetence, both_iff, FactStatus.and_eq_negated_iff,
    either_iff, FactStatus.or_eq_negated_iff]

/-- 第5条：统一出境入境管理信息平台与部门信息共享。 -/
@[legal_model] def art5InfoPlatform : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 5, "1"⟩,
        "国家建立统一的出境入境管理信息平台，实现有关管理部门信息共享。"⟩
     methods := [.literal]
     conclusion := "信息平台义务包含建立统一平台与实现有关管理部门信息共享两项联动要件。"
     scopeNote := "仅核平台建立与跨部门共享机制是否同时到位，不设定具体数据接口或技术标准。"
     externalFacts := ["统一出境入境管理信息平台是否建成及有关管理部门是否实现信息共享。"] },
   fun unifiedBuilt interDeptShared => unifiedBuilt.and interDeptShared⟩

theorem art5InfoPlatform_iff (u s : FactStatus) :
    (art5InfoPlatform.expected u s = .established ↔ u = .established ∧ s = .established) ∧
    (art5InfoPlatform.expected u s = .negated ↔ u = .negated ∨ s = .negated) :=
  ⟨both_iff u s, FactStatus.and_eq_negated_iff u s⟩

/-- 第6条口岸出入境通道、边防检查及物品货物查验输入。 -/
@[legal_model] structure PortBorderControlInput where
  atOpenPort : FactStatus
  specialCircumstances : FactStatus
  approvedByStateCouncilOrAuthorized : FactStatus
  acceptedBorderInspection : FactStatus
  securityOrOrderNeedForLuggage : FactStatus
  necessityForCargo : FactStatus
  notifiedCustoms : FactStatus

@[legal_model] structure PortBorderControlOutcome where
  lawfulCrossingPoint : FactStatus
  crossingCompliant : FactStatus
  luggageInspectionAuthorized : FactStatus
  cargoInspectionCompliant : FactStatus

@[legal_model] def art6PortBorderControl : LegalModel (PortBorderControlInput → PortBorderControlOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 6, "2"⟩,
        "中国公民、外国人以及交通运输工具应当从对外开放的口岸出境入境，特殊情况下，可以从国务院或者国务院授权的部门批准的地点出境入境。出境入境人员和交通运输工具应当接受出境入境边防检查。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 6, "1"⟩,
         "国家在对外开放的口岸设立出入境边防检查机关。"⟩,
        .relatedProvision, "第6条第1款确立对外开放口岸设立边检机关。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 6, "3"⟩,
         "出入境边防检查机关负责对口岸限定区域实施管理。根据维护国家安全和出境入境管理秩序的需要，出入境边防检查机关可以对出境入境人员携带的物品实施边防检查。必要时，出入境边防检查机关可以对出境入境交通运输工具载运的货物实施边防检查，但是应当通知海关。"⟩,
        .relatedProvision, "第6条第3款规定口岸限定区域管理、随身物品边检及货物边检时通知海关义务。"⟩
     ]
     conclusion := "出入境原则上须经对外开放口岸，特殊情况下须经国务院或其授权部门批准，且均须接受边防检查；对载运货物实施边检须同时具备必要性并通知海关。"
     scopeNote := "仅核通行地点合法性、接受边检及货物查验通知海关的程序要件，不替代海关缉私或检疫规范。"
     externalFacts := ["是否对外开放口岸、是否属特殊情况并获批准、是否接受边检、查验必要性及是否通知海关。"] },
   fun r =>
     let pointOk := r.atOpenPort.or (r.specialCircumstances.and r.approvedByStateCouncilOrAuthorized)
     { lawfulCrossingPoint := pointOk
       crossingCompliant := pointOk.and r.acceptedBorderInspection
       luggageInspectionAuthorized := r.securityOrOrderNeedForLuggage
       cargoInspectionCompliant := r.necessityForCargo.and r.notifiedCustoms }⟩

/-- 非对外开放口岸仅在同时具备特殊情况与国务院或其授权部门批准时才合法；货物边检须通知海关。 -/
theorem art6PortBorderControl_spec (r : PortBorderControlInput) :
    ((art6PortBorderControl.expected r).crossingCompliant = .established ↔
      (r.atOpenPort = .established ∨
        (r.specialCircumstances = .established ∧ r.approvedByStateCouncilOrAuthorized = .established)) ∧
      r.acceptedBorderInspection = .established) ∧
    ((art6PortBorderControl.expected r).crossingCompliant = .negated ↔
      (r.atOpenPort = .negated ∧
        (r.specialCircumstances = .negated ∨ r.approvedByStateCouncilOrAuthorized = .negated)) ∨
      r.acceptedBorderInspection = .negated) ∧
    ((art6PortBorderControl.expected r).cargoInspectionCompliant = .established ↔
      r.necessityForCargo = .established ∧ r.notifiedCustoms = .established) ∧
    ((art6PortBorderControl.expected r).cargoInspectionCompliant = .negated ↔
      r.necessityForCargo = .negated ∨ r.notifiedCustoms = .negated) := by
  simp [art6PortBorderControl, both_iff, FactStatus.and_eq_negated_iff,
    either_iff, FactStatus.or_eq_negated_iff]

/-- 第7条：生物识别信息留存规则制定前提（国务院批准）与对等措施。 -/
@[legal_model] structure BiometricAndReciprocityInput where
  stateCouncilApproved : FactStatus
  issuedByMpsOrMfa : FactStatus
  managementNeed : FactStatus
  foreignSpecialRuleOnChineseCitizens : FactStatus

@[legal_model] structure BiometricAndReciprocityOutcome where
  biometricRuleAuthorized : FactStatus
  reciprocityTriggered : FactStatus

@[legal_model] def art7BiometricAndReciprocity :
    LegalModel (BiometricAndReciprocityInput → BiometricAndReciprocityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 7, "1"⟩,
        "经国务院批准，公安部、外交部根据出境入境管理的需要，可以对留存出境入境人员的指纹等人体生物识别信息作出规定。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 7, "2"⟩,
         "外国政府对中国公民签发签证、出境入境管理有特别规定的，中国政府可以根据情况采取相应的对等措施。"⟩,
        .relatedProvision, "第7条第2款规定涉外签证与出入境管理的对等措施授权。"⟩
     ]
     conclusion := "制定指纹等生物识别信息留存规定须同时满足国务院批准、公安部或外交部依职责作出及存在管理需要；外国政府对中国公民作特别规定时触发对等措施裁量前提。"
     scopeNote := "第2款“可以根据情况”属政策裁量授权，模型仅判对等前提是否触发，不自动推定必采措施。"
     externalFacts := ["是否经国务院批准、发文主体、管理需要及外国政府特别规定事实。"] },
   fun r =>
     { biometricRuleAuthorized := FactStatus.all
         [r.stateCouncilApproved, r.issuedByMpsOrMfa, r.managementNeed]
       reciprocityTriggered := r.foreignSpecialRuleOnChineseCitizens }⟩

theorem art7Biometric_iff (r : BiometricAndReciprocityInput) :
    ((art7BiometricAndReciprocity.expected r).biometricRuleAuthorized = .established ↔
      r.stateCouncilApproved = .established ∧
      r.issuedByMpsOrMfa = .established ∧
      r.managementNeed = .established) ∧
    ((art7BiometricAndReciprocity.expected r).biometricRuleAuthorized = .negated ↔
      r.stateCouncilApproved = .negated ∨
      r.issuedByMpsOrMfa = .negated ∨
      r.managementNeed = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art7BiometricAndReciprocity, FactStatus.all_eq_established_iff,
    FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第8条：执法服务要求。 -/
@[legal_model] def art8ServiceDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 8, "1"⟩,
        "履行出境入境管理职责的部门和机构应当切实采取措施，不断提升服务和管理水平，公正执法，便民高效，维护安全、便捷的出境入境秩序。"⟩
     methods := [.literal]
     conclusion := "履行出境入境管理职责的部门和机构负有公正执法、便民高效与维护安全便捷秩序三项综合履职标准。"
     scopeNote := "属行政机关内部履职原则条款，不直接替代具体许可或处罚构成要件。"
     externalFacts := ["机关是否属于履职部门及各项执法服务标准的实际履职评价。"] },
   fun impartial convenient safeOrder => FactStatus.all [impartial, convenient, safeOrder]⟩

theorem art8ServiceDuty_iff (i c s : FactStatus) :
    (art8ServiceDuty.expected i c s = .established ↔
      i = .established ∧ c = .established ∧ s = .established) ∧
    (art8ServiceDuty.expected i c s = .negated ↔
      i = .negated ∨ c = .negated ∨ s = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art8ServiceDuty, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-! ## 第二章 中国公民出境入境（第9–14条） -/

/-- 第9条中国公民出境入境证件与签证义务输入。 -/
@[legal_model] structure CitizenTravelDocsInput where
  isChineseCitizen : FactStatus
  holdsPassportOrTravelDoc : FactStatus
  goingToOtherCountryOrRegion : FactStatus
  holdsDestinationVisaOrPermit : FactStatus
  mutualVisaExemptionAgreement : FactStatus
  mpsOrMfaSpecialExemption : FactStatus
  exitingAsSeafarerForForeignShip : FactStatus
  holdsSeafarerCert : FactStatus

@[legal_model] structure CitizenTravelDocsOutcome where
  baseDocCompliant : FactStatus
  destinationPermitCompliant : FactStatus
  seafarerDocCompliant : FactStatus

@[legal_model] def art9CitizenTravelDocs :
    LegalModel (CitizenTravelDocsInput → CitizenTravelDocsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 9, "2"⟩,
        "中国公民前往其他国家或者地区，还需要取得前往国签证或者其他入境许可证明。但是，中国政府与其他国家政府签订互免签证协议或者公安部、外交部另有规定的除外。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 9, "1"⟩,
         "中国公民出境入境，应当依法申请办理护照或者其他旅行证件。"⟩,
        .relatedProvision, "第9条第1款确立中国公民办理护照或其他旅行证件的一般义务。"⟩,
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 9, "3"⟩,
         "中国公民以海员身份出境入境和在国外船舶上从事工作的，应当依法申请办理海员证。"⟩,
        .relatedProvision, "第9条第3款确立海员证义务，与《护照法》第25条衔接。"⟩
     ]
     conclusion := "中国公民出境入境须持护照或其他旅行证件；前往他国或地区须另持前往国签证或入境许可，但存在互免签证协议或公安部、外交部另有规定的除外；以海员身份在国外船舶工作须办海员证。"
     scopeNote := "仅核三类证件要求与两项但书豁免，不判断他国入境实体标准或往来港澳台通行证（另见第10条）。"
     externalFacts := ["中国公民身份、所持证件、是否前往他国/地区、互免协议与两部规定及海员工作身份。"] },
   fun r =>
     { baseDocCompliant := whenConfirmed r.isChineseCitizen r.holdsPassportOrTravelDoc
       destinationPermitCompliant :=
         whenConfirmed (r.isChineseCitizen.and r.goingToOtherCountryOrRegion)
           (r.holdsDestinationVisaOrPermit.or
             (r.mutualVisaExemptionAgreement.or r.mpsOrMfaSpecialExemption))
       seafarerDocCompliant :=
         whenConfirmed (r.isChineseCitizen.and r.exitingAsSeafarerForForeignShip)
           r.holdsSeafarerCert }⟩

/-- 无前往国签证时，仅凭互免签证协议或公安部、外交部另有规定之一方可免除前往国许可要求。 -/
theorem art9DestinationPermit_iff (r : CitizenTravelDocsInput) :
    ((art9CitizenTravelDocs.expected r).destinationPermitCompliant = .established ↔
      r.isChineseCitizen = .established ∧
      r.goingToOtherCountryOrRegion = .established ∧
      (r.holdsDestinationVisaOrPermit = .established ∨
       r.mutualVisaExemptionAgreement = .established ∨
       r.mpsOrMfaSpecialExemption = .established)) ∧
    ((art9CitizenTravelDocs.expected r).destinationPermitCompliant = .negated ↔
      r.isChineseCitizen = .established ∧
      r.goingToOtherCountryOrRegion = .established ∧
      r.holdsDestinationVisaOrPermit = .negated ∧
      r.mutualVisaExemptionAgreement = .negated ∧
      r.mpsOrMfaSpecialExemption = .negated) := by
  have whenConfirmed_neg_iff : ∀ c r : FactStatus,
      whenConfirmed c r = .negated ↔ c = .established ∧ r = .negated :=
    fun c r => by cases c <;> cases r <;> decide
  simp [art9CitizenTravelDocs, whenConfirmed_iff, whenConfirmed_neg_iff,
    both_iff, either_iff, FactStatus.or_eq_negated_iff, and_assoc]

/-- 第10条：往来港澳台地区通行证义务。 -/
@[legal_model] def art10HkMacaoTaiwanPass :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 10, "1"⟩,
        "中国公民往来内地与香港特别行政区、澳门特别行政区，中国公民往来大陆与台湾地区，应当依法申请办理通行证件，并遵守本法有关规定。具体管理办法由国务院规定。"⟩
     methods := [.literal]
     conclusion := "中国公民往来内地与港澳或往来大陆与台湾，均须依法办理通行证件并遵守本法有关规定。"
     scopeNote := "具体签注种类与办理条件转致国务院规定，不在此替代国务院行政法规。"
     externalFacts := ["中国公民身份、是否属往来港澳或往来台湾行程、是否持有效通行证件及是否遵守本法规定。"] },
   fun citizen toHkMacaoOrTaiwan holdsPass compliesLaw =>
     whenConfirmed (citizen.and toHkMacaoOrTaiwan) (holdsPass.and compliesLaw)⟩

theorem art10HkMacaoTaiwanPass_iff (p c : FactStatus) :
    (art10HkMacaoTaiwanPass.expected .established .established p c = .established ↔
      p = .established ∧ c = .established) ∧
    (art10HkMacaoTaiwanPass.expected .established .established p c = .negated ↔
      p = .negated ∨ c = .negated) := by
  simp [art10HkMacaoTaiwanPass, whenConfirmed, both_iff, FactStatus.and_eq_negated_iff]

/-- 第11条：中国公民口岸交验准许与专用通道便利。 -/
@[legal_model] structure CitizenClearanceInput where
  isChineseCitizen : FactStatus
  presentedValidTravelDoc : FactStatus
  completedProcedures : FactStatus
  clearedByBorderInspection : FactStatus
  portHasConditions : FactStatus
  dedicatedLaneProvided : FactStatus

@[legal_model] structure CitizenClearanceOutcome where
  permittedToCross : FactStatus
  convenienceDutyMet : FactStatus

@[legal_model] def art11CitizenClearance :
    LegalModel (CitizenClearanceInput → CitizenClearanceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 11, "1"⟩,
        "中国公民出境入境，应当向出入境边防检查机关交验本人的护照或者其他旅行证件等出境入境证件，履行规定的手续，经查验准许，方可出境入境。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 11, "2"⟩,
         "具备条件的口岸，出入境边防检查机关应当为中国公民出境入境提供专用通道等便利措施。"⟩,
        .relatedProvision, "第11条第2款规定具备条件口岸的专用通道便利义务。"⟩
     ]
     conclusion := "中国公民出境入境须同时满足交验本人出境入境证件、履行规定手续并经边检机关查验准许；具备条件的口岸应提供专用通道等便利。"
     scopeNote := "仅核口岸通关三要件及便利义务触发条件，不替代第12条不准出境实体审查。"
     externalFacts := ["公民身份、交验本人证件、履行手续、边检查验准许、口岸条件及专用通道设置。"] },
   fun r =>
     { permittedToCross := whenConfirmed r.isChineseCitizen
         (FactStatus.all [r.presentedValidTravelDoc, r.completedProcedures, r.clearedByBorderInspection])
       convenienceDutyMet := whenConfirmed r.portHasConditions r.dedicatedLaneProvided }⟩

theorem art11CitizenClearance_iff (r : CitizenClearanceInput) :
    ((art11CitizenClearance.expected r).permittedToCross = .established ↔
      r.isChineseCitizen = .established ∧
      r.presentedValidTravelDoc = .established ∧
      r.completedProcedures = .established ∧
      r.clearedByBorderInspection = .established) ∧
    ((art11CitizenClearance.expected r).permittedToCross = .negated ↔
      r.isChineseCitizen = .established ∧
      (r.presentedValidTravelDoc = .negated ∨
       r.completedProcedures = .negated ∨
       r.clearedByBorderInspection = .negated)) := by
  by_cases h : r.isChineseCitizen = .established
  · have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
    simp [art11CitizenClearance, whenConfirmed, h,
      FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]
  · simp [art11CitizenClearance, whenConfirmed, h]

/-- 第12条中国公民不准出境的六项情形。
注意第（四）项将“妨害国（边）境管理受刑事处罚”与“因非法出境、非法居留、非法就业被他国/地区遣返”
均附带“未满不准出境规定年限”，该年限具体期间在《出境入境管理法》正文仅于第75条针对遣返规定6个月至3年，
而《护照法》第14条覆盖全部两类情形；本结构显式拆出各项事实以保持条款原貌。 -/
@[legal_model] structure CitizenExitBanInput where
  isChineseCitizen : FactStatus
  noValidDocOrEvadesInspection : FactStatus
  uncompletedCriminalSentenceOrSuspect : FactStatus
  pendingCivilCaseWithCourtBan : FactStatus
  borderCrimeWithinBanPeriod : FactStatus
  repatriatedForIllegalExitStayWorkWithinBanPeriod : FactStatus
  nationalSecurityInterestDeptBan : FactStatus
  otherLawOrAdminRegBan : FactStatus

@[legal_model] def art12CitizenExitBan : LegalModel (CitizenExitBanInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 12, "1"⟩,
        "中国公民有下列情形之一的，不准出境：\n（一）未持有效出境入境证件或者拒绝、逃避接受边防检查的；\n（二）被判处刑罚尚未执行完毕或者属于刑事案件被告人、犯罪嫌疑人的；\n（三）有未了结的民事案件，人民法院决定不准出境的；\n（四）因妨害国（边）境管理受到刑事处罚或者因非法出境、非法居留、非法就业被其他国家或者地区遣返，未满不准出境规定年限的；\n（五）可能危害国家安全和利益，国务院有关主管部门决定不准出境的；\n（六）法律、行政法规规定不准出境的其他情形。"⟩
     methods := [.literal]
     conclusion := "中国公民具有六项情形之一的，不准出境；第六项转致其他法律、行政法规。第四项同时涵盖妨害国（边）境管理刑事处罚与三类非法事由被遣返且未满规定年限的情形。"
     scopeNote := "不准出境规定年限在本法仅于第75条见于被遣返拒发证件（6个月至3年），刑满释放情形需衔接《护照法》第14条核实；模型不擅自以第75条替补本法未明文的直接出境禁令年限。"
     externalFacts := ["中国公民身份及六项不准出境情形各自的决定文书与期限核定。"] },
   fun r =>
     whenConfirmed r.isChineseCitizen
       ((r.noValidDocOrEvadesInspection.or r.uncompletedCriminalSentenceOrSuspect).or
        ((r.pendingCivilCaseWithCourtBan.or
          (r.borderCrimeWithinBanPeriod.or r.repatriatedForIllegalExitStayWorkWithinBanPeriod)).or
         (r.nationalSecurityInterestDeptBan.or r.otherLawOrAdminRegBan)))⟩

theorem art12CitizenExitBan_iff (r : CitizenExitBanInput) :
    (art12CitizenExitBan.expected r = .established ↔
      r.isChineseCitizen = .established ∧
      (r.noValidDocOrEvadesInspection = .established ∨
       r.uncompletedCriminalSentenceOrSuspect = .established ∨
       r.pendingCivilCaseWithCourtBan = .established ∨
       r.borderCrimeWithinBanPeriod = .established ∨
       r.repatriatedForIllegalExitStayWorkWithinBanPeriod = .established ∨
       r.nationalSecurityInterestDeptBan = .established ∨
       r.otherLawOrAdminRegBan = .established)) ∧
    (art12CitizenExitBan.expected r = .negated ↔
      r.isChineseCitizen = .established ∧
      r.noValidDocOrEvadesInspection = .negated ∧
      r.uncompletedCriminalSentenceOrSuspect = .negated ∧
      r.pendingCivilCaseWithCourtBan = .negated ∧
      r.borderCrimeWithinBanPeriod = .negated ∧
      r.repatriatedForIllegalExitStayWorkWithinBanPeriod = .negated ∧
      r.nationalSecurityInterestDeptBan = .negated ∧
      r.otherLawOrAdminRegBan = .negated) := by
  by_cases h : r.isChineseCitizen = .established
  · simp [art12CitizenExitBan, whenConfirmed, h,
      either_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]
  · simp [art12CitizenExitBan, whenConfirmed, h]

/-- 第13条：定居国外的中国公民回国定居双渠道申请。 -/
@[legal_model] structure ReturnSettlementInput where
  isOverseasSettledCitizen : FactStatus
  beforeEntry : FactStatus
  appliedToOverseasMission : FactStatus
  filedBySelfOrDomesticRelative : FactStatus
  appliedToIntendedCountyPlusOverseasChineseDept : FactStatus

@[legal_model] def art13ReturnSettlement : LegalModel (ReturnSettlementInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 13, "1"⟩,
        "定居国外的中国公民要求回国定居的，应当在入境前向中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构提出申请，也可以由本人或者经由国内亲属向拟定居地的县级以上地方人民政府侨务部门提出申请。"⟩
     methods := [.literal]
     conclusion := "定居国外的中国公民申请回国定居有两条法定渠道：入境前向驻外使领馆或外交部委托驻外机构申请，或者由本人或国内亲属向拟定居地县级以上地方政府侨务部门申请。"
     scopeNote := "仅核申请渠道与主体是否合法，不预断回国定居审批结果。"
     externalFacts := ["定居国外的中国公民身份、是否在入境前、受理机构及是否经本人或国内亲属申请。"] },
   fun r =>
     whenConfirmed r.isOverseasSettledCitizen
       ((r.beforeEntry.and r.appliedToOverseasMission).or
        (r.filedBySelfOrDomesticRelative.and r.appliedToIntendedCountyPlusOverseasChineseDept))⟩

theorem art13ReturnSettlement_iff (r : ReturnSettlementInput) :
    (art13ReturnSettlement.expected r = .established ↔
      r.isOverseasSettledCitizen = .established ∧
      ((r.beforeEntry = .established ∧ r.appliedToOverseasMission = .established) ∨
       (r.filedBySelfOrDomesticRelative = .established ∧
        r.appliedToIntendedCountyPlusOverseasChineseDept = .established))) ∧
    (art13ReturnSettlement.expected r = .negated ↔
      r.isOverseasSettledCitizen = .established ∧
      (r.beforeEntry = .negated ∨ r.appliedToOverseasMission = .negated) ∧
      (r.filedBySelfOrDomesticRelative = .negated ∨
       r.appliedToIntendedCountyPlusOverseasChineseDept = .negated)) := by
  by_cases h : r.isOverseasSettledCitizen = .established
  · simp [art13ReturnSettlement, whenConfirmed, h,
      both_iff, FactStatus.and_eq_negated_iff, either_iff, FactStatus.or_eq_negated_iff]
  · simp [art13ReturnSettlement, whenConfirmed, h]

/-- 第14条明列的七类境内事务（原文带“等事务”开放尾项）。 -/
@[legal_model, legal_non_action] inductive OverseasCitizenDomesticAffair where
  | finance
  | education
  | medical
  | transport
  | telecom
  | socialInsurance
  | propertyRegistration
  deriving DecidableEq, Repr

@[legal_model] def art14ListedAffairs : LegalModel (List OverseasCitizenDomesticAffair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 14, "1"⟩,
        "定居国外的中国公民在中国境内办理金融、教育、医疗、交通、电信、社会保险、财产登记等事务需要提供身份证明的，可以凭本人的护照证明其身份。"⟩
     methods := [.literal]
     conclusion := "第14条明列金融、教育、医疗、交通、电信、社会保险、财产登记七类事务，并以“等事务”开放涵盖其他须证身份的境内事务。"
     scopeNote := "本枚举仅列出明文七类；未列举的“等事务”须由外部事实另核是否属同类事务。"
     externalFacts := ["所办境内事务类别。"] },
   [.finance, .education, .medical, .transport, .telecom, .socialInsurance, .propertyRegistration]⟩

@[legal_model] def art14AffairTerms : LegalModel.EnumerationMapping art14ListedAffairs where
  entries := [
    ("金融", [.finance]),
    ("教育", [.education]),
    ("医疗", [.medical]),
    ("交通", [.transport]),
    ("电信", [.telecom]),
    ("社会保险", [.socialInsurance]),
    ("财产登记", [.propertyRegistration])
  ]

/-- 第14条：定居国外的中国公民在境内凭本人护照证明身份的要件。 -/
@[legal_model] def art14PassportAsId :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14ListedAffairs.reading.source
     methods := [.literal]
     conclusion := "定居国外的中国公民在境内办理明列七类或同类事务且需要提供身份证明时，持本人有效护照可证明其身份。"
     scopeNote := "不推出境内常住居民可一律以护照替代居民身份证，仅限于定居国外的中国公民。"
     externalFacts := ["定居国外的中国公民身份、在境内办理须证身份的事务、属明列或同类事务、持本人护照。"] },
   fun overseasSettled inChinaNeedsId listedOrSimilarAffair presentsOwnPassport =>
     FactStatus.all [overseasSettled, inChinaNeedsId, listedOrSimilarAffair, presentsOwnPassport]⟩

theorem art14PassportAsId_iff (o i a p : FactStatus) :
    (art14PassportAsId.expected o i a p = .established ↔
      o = .established ∧ i = .established ∧ a = .established ∧ p = .established) ∧
    (art14PassportAsId.expected o i a p = .negated ↔
      o = .negated ∨ i = .negated ∨ a = .negated ∨ p = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art14PassportAsId, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-! ## 第八章 附则（第89–93条） -/

/-- 第89条法定用语“出境”“入境”“外国人”的界定输入（严守法律术语相对性，仅限本法作用域）。 -/
@[legal_model] structure StatutoryTermsInput where
  mainlandToForeign : FactStatus
  mainlandToHkOrMacao : FactStatus
  mainlandToTaiwan : FactStatus
  foreignToMainland : FactStatus
  hkOrMacaoToMainland : FactStatus
  taiwanToMainland : FactStatus
  hasChineseNationality : FactStatus

@[legal_model] structure StatutoryTermsOutcome where
  isExit : FactStatus
  isEntry : FactStatus
  isForeigner : FactStatus

@[legal_model] def art89StatutoryTerms : LegalModel (StatutoryTermsInput → StatutoryTermsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 89, "0"⟩,
        "本法下列用语的含义：\n出境，是指由中国内地前往其他国家或者地区，由中国内地前往香港特别行政区、澳门特别行政区，由中国大陆前往台湾地区。\n入境，是指由其他国家或者地区进入中国内地，由香港特别行政区、澳门特别行政区进入中国内地，由台湾地区进入中国大陆。\n外国人，是指不具有中国国籍的人。"⟩
     methods := [.literal]
     conclusion := "本法项下“出境”“入境”均三路涵盖往来他国/地区、港澳特区与台湾地区；“外国人”严格界定为不具有中国国籍的人（含无国籍人）。"
     scopeNote := "严格遵循法律术语相对性：本定义仅用于《出境入境管理法》，不自动外推至其他法律中“国境”“境外”或“外国人”概念。"
     externalFacts := ["人员起讫地与中国国籍归属（依《国籍法》外部核定）。"] },
   fun r =>
     { isExit := r.mainlandToForeign.or (r.mainlandToHkOrMacao.or r.mainlandToTaiwan)
       isEntry := r.foreignToMainland.or (r.hkOrMacaoToMainland.or r.taiwanToMainland)
       isForeigner := r.hasChineseNationality.not }⟩

theorem art89StatutoryTerms_spec (r : StatutoryTermsInput) :
    ((art89StatutoryTerms.expected r).isExit = .established ↔
      r.mainlandToForeign = .established ∨ r.mainlandToHkOrMacao = .established ∨
      r.mainlandToTaiwan = .established) ∧
    ((art89StatutoryTerms.expected r).isEntry = .established ↔
      r.foreignToMainland = .established ∨ r.hkOrMacaoToMainland = .established ∨
      r.taiwanToMainland = .established) ∧
    ((art89StatutoryTerms.expected r).isForeigner = .established ↔
      r.hasChineseNationality = .negated) := by
  simp [art89StatutoryTerms, either_iff, not_iff]

/-- 第90条：边境省、自治区制定边境居民往来地方规范的授权要件。 -/
@[legal_model] def art90BorderResidentRules :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 90, "1"⟩,
        "经国务院批准，同毗邻国家接壤的省、自治区可以根据中国与有关国家签订的边界管理协定制定地方性法规、地方政府规章，对两国边境接壤地区的居民往来作出规定。"⟩
     methods := [.literal]
     conclusion := "边境居民往来地方性法规或地方政府规章须同时具备国务院批准、制定主体为同毗邻国家接壤的省或自治区及依据双边边界管理协定三项前提。"
     scopeNote := "仅核制定权限前置要件，不评价具体地方规范内容合法性。"
     externalFacts := ["是否经国务院批准、是否属接壤省/自治区以及是否存在相应边界管理协定。"] },
   fun stateCouncilApproved borderingProvinceOrRegion bilateralAgreement =>
     FactStatus.all [stateCouncilApproved, borderingProvinceOrRegion, bilateralAgreement]⟩

theorem art90BorderResidentRules_iff (a b c : FactStatus) :
    (art90BorderResidentRules.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (art90BorderResidentRules.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art90BorderResidentRules, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第91条：外交领事成员及特权豁免外国人的特别法优先规则。 -/
@[legal_model] structure DiplomaticPrecedenceInput where
  isDiplomaticOrConsularMember : FactStatus
  enjoysPrivilegesAndImmunities : FactStatus
  otherLawProvidesSpecifically : FactStatus

@[legal_model] structure DiplomaticPrecedenceOutcome where
  specialLawGoverns : FactStatus
  generalExitEntryLawFallback : FactStatus

@[legal_model] def art91DiplomaticPrecedence :
    LegalModel (DiplomaticPrecedenceInput → DiplomaticPrecedenceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 91, "1"⟩,
        "外国驻中国的外交代表机构、领事机构成员以及享有特权和豁免的其他外国人，其入境出境及停留居留管理，其他法律另有规定的，依照其规定。"⟩
     methods := [.literal]
     conclusion := "外国驻华外交、领事机构成员或享有特权豁免的其他外国人，在其他法律另有规定时优先适用该特别法律；无其他法律特别规定时仍回落适用本法。"
     scopeNote := "仅核特别法优先的触发条件；如涉及外交/礼遇/公务签证与第21条拒签条款的衔接，须先核本条特别法是否存在另有规定。"
     externalFacts := ["外交/领事成员身份或特权豁免资格、其他法律是否另有特别规定。"] },
   fun r =>
     let covered := r.isDiplomaticOrConsularMember.or r.enjoysPrivilegesAndImmunities
     { specialLawGoverns := covered.and r.otherLawProvidesSpecifically
       generalExitEntryLawFallback := covered.not.or r.otherLawProvidesSpecifically.not }⟩

theorem art91DiplomaticPrecedence_iff (r : DiplomaticPrecedenceInput) :
    ((art91DiplomaticPrecedence.expected r).specialLawGoverns = .established ↔
      (r.isDiplomaticOrConsularMember = .established ∨
       r.enjoysPrivilegesAndImmunities = .established) ∧
      r.otherLawProvidesSpecifically = .established) ∧
    ((art91DiplomaticPrecedence.expected r).specialLawGoverns = .negated ↔
      (r.isDiplomaticOrConsularMember = .negated ∧
       r.enjoysPrivilegesAndImmunities = .negated) ∨
      r.otherLawProvidesSpecifically = .negated) := by
  simp [art91DiplomaticPrecedence, both_iff, FactStatus.and_eq_negated_iff,
    either_iff, FactStatus.or_eq_negated_iff]

/-- 第92条：外国人办理签证、停留居留证件及延期变更的缴费义务。 -/
@[legal_model] def art92DocumentFees :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 92, "1"⟩,
        "外国人申请办理签证、外国人停留居留证件等出境入境证件或者申请办理证件延期、变更的，应当按照规定缴纳签证费、证件费。"⟩
     methods := [.literal]
     conclusion := "外国人申请办理签证、停留居留证件等出境入境证件，或者申请证件延期、变更的，负有按规定缴费义务。"
     scopeNote := "具体收费标准与免收情形依据国家另行规定的收费文件核定。"
     externalFacts := ["外国人身份、是否申请发证或延期/变更及是否按规定缴费。"] },
   fun foreigner appliesIssuanceOrRenewalChange paidFee =>
     whenConfirmed (foreigner.and appliesIssuanceOrRenewalChange) paidFee⟩

theorem art92DocumentFees_iff (p : FactStatus) :
    (art92DocumentFees.expected .established .established p = .established ↔ p = .established) ∧
    (art92DocumentFees.expected .established .established p = .negated ↔ p = .negated) := by
  simp [art92DocumentFees, whenConfirmed, FactStatus.and]

/-- 第93条施行日（2013年7月1日）与同时废止1985年两法的日历边界。 -/
@[legal_model] structure Commencement2013Outcome where
  newLawInForce : FactStatus
  two1985LawsRepealed : FactStatus

@[legal_model] def art93CommencementAndRepeal : LegalModel (Ymd → Commencement2013Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_058", "2013-07-01", ArticleId.ordinary 93, "1"⟩,
        "本法自2013年7月1日起施行。《中华人民共和国外国人入境出境管理法》和《中华人民共和国公民出境入境管理法》同时废止。"⟩
     methods := [.literal]
     conclusion := "自2013年7月1日（含当日）起本法施行，同时《外国人入境出境管理法》与《公民出境入境管理法》废止；2013年6月30日及以前本法尚未施行；无效公历日期保留未决。"
     scopeNote := "仅刻画文本施行与同时废止的日期分界，不预断跨施行日个案的溯及力或过渡适用规则；待全国法律效力事件统一登记完成后可衔接集中登记。"
     assumptions := ["以公历有效日期 `Ymd` 比较，2013年7月1日含本数。"]
     externalFacts := ["查询日对应的有效公历日期。"] },
   fun day =>
     if !day.valid then { newLawInForce := .undetermined, two1985LawsRepealed := .undetermined }
     else
       let active := FactStatus.ofBool (Ymd.le ⟨2013, 7, 1⟩ day)
       { newLawInForce := active, two1985LawsRepealed := active }⟩

/-- 2013年6月30日尚未施行，2013年7月1日施行并同时废止1985年两法，无效日期保持未决。 -/
theorem art93Commencement_boundary :
    (art93CommencementAndRepeal.expected ⟨2013, 6, 30⟩).newLawInForce = .negated ∧
    (art93CommencementAndRepeal.expected ⟨2013, 6, 30⟩).two1985LawsRepealed = .negated ∧
    (art93CommencementAndRepeal.expected ⟨2013, 7, 1⟩).newLawInForce = .established ∧
    (art93CommencementAndRepeal.expected ⟨2013, 7, 1⟩).two1985LawsRepealed = .established ∧
    (art93CommencementAndRepeal.expected ⟨2013, 2, 29⟩).newLawInForce = .undetermined := by
  decide

theorem art93Commencement_inForce_iff (d : Ymd) (hv : d.valid = true) :
    ((art93CommencementAndRepeal.expected d).newLawInForce = .established ↔
      Ymd.le ⟨2013, 7, 1⟩ d = true) ∧
    ((art93CommencementAndRepeal.expected d).newLawInForce = .negated ↔
      Ymd.le ⟨2013, 7, 1⟩ d = false) := by
  simp [art93CommencementAndRepeal, hv, ofBool_iff, FactStatus.ofBool_eq_negated_iff]

-- 回归检验：核对第1–14、89–93条全部19条法源定位与关键边界。
example :
    [art1Purpose.reading.source, art2Domains.reading.source, art3RightsAndDuties.reading.source,
     art4OrganCompetence.reading.source, art5InfoPlatform.reading.source,
     art6PortBorderControl.reading.source, art7BiometricAndReciprocity.reading.source,
     art8ServiceDuty.reading.source, art9CitizenTravelDocs.reading.source,
     art10HkMacaoTaiwanPass.reading.source, art11CitizenClearance.reading.source,
     art12CitizenExitBan.reading.source, art13ReturnSettlement.reading.source,
     art14ListedAffairs.reading.source, art89StatutoryTerms.reading.source,
     art90BorderResidentRules.reading.source, art91DiplomaticPrecedence.reading.source,
     art92DocumentFees.reading.source, art93CommencementAndRepeal.reading.source].map
      (fun s => s.provision.article) =
    [ArticleId.ordinary 1, ArticleId.ordinary 2, ArticleId.ordinary 3, ArticleId.ordinary 4,
     ArticleId.ordinary 5, ArticleId.ordinary 6, ArticleId.ordinary 7, ArticleId.ordinary 8,
     ArticleId.ordinary 9, ArticleId.ordinary 10, ArticleId.ordinary 11, ArticleId.ordinary 12,
     ArticleId.ordinary 13, ArticleId.ordinary 14, ArticleId.ordinary 89, ArticleId.ordinary 90,
     ArticleId.ordinary 91, ArticleId.ordinary 92, ArticleId.ordinary 93] := by
  decide

end CnLaw.Semantics.Administrative.ExitEntryAndPassport.GeneralAndCitizens
