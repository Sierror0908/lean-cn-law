import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 中华人民共和国海岛保护法（2009-12-26 通过，2010-03-01 施行）· 无居民海岛保护、开发利用审批、使用金与法律责任

官方法源：生态环境部发布文本 https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml
（与仓库固定镜像 `lexifina/china-law@8cfb75cf` `法律/海岛保护法` 逐字核对一致，无异文）。

## 阅读导航与建模范围
本模块按第三章第三节（无居民海岛的保护）与第五章对应法律责任合批建模：
1. **第28条、第29条**：未经批准利用的无居民海岛维持现状与六项明列禁止活动，以及教学、科学研究确需采集样本的县级以上地方海洋主管部门审批例外；
2. **第30条第2—3款、第53条**：可利用无居民海岛的省级政府与国务院两级审批权限划分，以及无权批准、越权批准、违反海岛保护规划批准导致批准文件无效的判定；
3. **第31条第1款**：经批准开发利用无居民海岛的使用金缴纳义务、七项明列公益事业免缴例外，以及“等公益事业”开放条款的未决边界；
4. **第47条第1—2款、第48条**：无居民海岛违法活动三档罚款区间（精确整数“分”，1元 = 100分）、“可以并处”与“并处/处以”零元边界差异，以及按“反隐藏冲突铁律”显性证出的两项文本边界：
   - 第28条禁止“旅游”与第47条第2款仅罚“组织开展旅游活动”的对照边界；
   - 第47条均明列“没收违法所得”而第48条未明列“没收违法所得”导致的单法条文层面财产剥夺上限倒挂阈值（30万元 / 48万元；2021年修订《行政处罚法》第28条第2款施行后的跨法衔接在注释与双语映射中显式标注待法学复核）。

## 术语作用域与建模边界
- 本模块所称“无居民海岛”严格限定于《海岛保护法》第57条第2项（不属于居民户籍管理的住址登记地的海岛），不外推至其他法律。
- 第28条“等活动”、第31条第1款“等公益事业”的未列举情形均不从“等”字自动扩张或否定，须结合配套规范与外部事实核定。
- 不代替《无居民海岛开发利用审批办法》《无居民海岛使用金征收使用管理办法》的具体程序审查、裁量基准、行政处分、民事生态修复或刑事责任认定。
-/

namespace CnLaw.Semantics.IslandProtection
open CnLaw CnLaw.Organization

/-! ## 基础法源（供关联条款引用） -/

@[legal_source] def art4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 4, "1"⟩
  quotation := "无居民海岛属于国家所有，国务院代表国家行使无居民海岛所有权。"

@[legal_source] def art57item2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 57, "1"⟩
  quotation := "（二）无居民海岛，是指不属于居民户籍管理的住址登记地的海岛。"

/-! ## 第一部分：第28条、第29条 — 未经批准利用的无居民海岛禁令与样本采集例外 -/

@[legal_source] def art28 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 28, "1"⟩
  quotation := "未经批准利用的无居民海岛，应当维持现状；禁止采石、挖海砂、采伐林木以及进行生产、建设、旅游等活动。"

/-- 第28条明列禁止在未经批准利用的无居民海岛从事的六类具体活动（不含开放性“等活动”）。 -/
@[legal_model, legal_non_action] inductive UnapprovedActivity where
  | quarrying
  | sandDigging
  | logging
  | production
  | construction
  | tourism
  deriving DecidableEq, Repr

@[legal_model] def art28ListedActivities : LegalModel (List UnapprovedActivity) :=
  ⟨{ source := art28
     methods := [.literal]
     conclusion := "第28条明列采石、挖海砂、采伐林木、生产、建设、旅游六类禁止活动。"
     scopeNote := "仅限明列六类活动；“等活动”须另行核定，不自动纳入本清单。"
     supporting := [⟨art57item2, .relatedProvision, "限定本法无居民海岛的法定外延。"⟩] },
   [.quarrying, .sandDigging, .logging, .production, .construction, .tourism]⟩

@[legal_model] def art28ActivityMapping : LegalModel.EnumerationMapping art28ListedActivities :=
  { entries :=
      [("采石", [.quarrying]),
       ("挖海砂", [.sandDigging]),
       ("采伐林木", [.logging]),
       ("生产", [.production]),
       ("建设", [.construction]),
       ("旅游", [.tourism])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断在特定海岛上从事第28条明列活动是否触及第28条禁令。
`uninhabited` 表示是否属于第57条第2项无居民海岛；`approvedUse` 表示该海岛是否经批准利用。
仅当同时确认为无居民海岛且未经批准利用时，禁令成立；任一事实未核定时保持待定。 -/
@[legal_model] def art28Trigger (uninhabited approvedUse : FactStatus) (_activity : UnapprovedActivity) : FactStatus :=
  uninhabited.and approvedUse.not

@[legal_model] def art28Model : LegalModel (FactStatus → FactStatus → UnapprovedActivity → FactStatus) :=
  ⟨{ source := art28
     methods := [.literal, .systematic]
     conclusion := "无居民海岛未经批准利用时，禁止从事六项明列活动；经批准利用后脱离第28条维持现状禁令而转入批准范围规制。"
     scopeNote := "仅判断第28条对明列六类活动的禁止状态，不涵盖第57条第5项临时性利用或第29条样本采集的特别规则。"
     supporting := [⟨art57item2, .relatedProvision, "无居民海岛法定定义。"⟩]
     externalFacts := ["对象是否属于无居民海岛、是否已获依法批准利用以及实际从事的活动类别。"] },
   art28Trigger⟩

/-- 第28条禁令触发的充要条件：确属无居民海岛且确属未经批准利用。 -/
theorem art28_prohibited_iff (u a : FactStatus) (act : UnapprovedActivity) :
    art28Model.expected u a act = .established ↔ u = .established ∧ a = .negated := by
  change u.and a.not = .established ↔ _
  cases u <;> cases a <;> decide

/-- 第28条回归：已批准利用不触发第28条禁令，批准状态未核定时保持待定。 -/
example : art28Model.expected .established .established .quarrying = .negated ∧
    art28Model.expected .established .undetermined .tourism = .undetermined ∧
    art28Model.expected .negated .negated .logging = .negated := by decide

@[legal_source] def art29 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 29, "1"⟩
  quotation := "严格限制在无居民海岛采集生物和非生物样本；因教学、科学研究确需采集的，应当报经海岛所在县级以上地方人民政府海洋主管部门批准。"

/-- 第29条在无居民海岛采集生物或非生物样本的目的分类。 -/
@[legal_model, legal_non_action] inductive SpecimenPurpose where
  | teaching
  | scientificResearch
  | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不属于第29条明列教学或科学研究目的的其他采集目的，用于刻画严格限制边界"] SpecimenPurpose.other

@[legal_model] def art29AllowedPurposes : LegalModel (List SpecimenPurpose) :=
  ⟨{ source := art29
     methods := [.literal]
     conclusion := "第29条仅就教学、科学研究两类目的设定经批准采集样本的法定例外通道。"
     scopeNote := "不将商业开发或其他非教学科研目的纳入本条例外。" },
   [.teaching, .scientificResearch]⟩

@[legal_model] def art29PurposeMapping : LegalModel.EnumerationMapping art29AllowedPurposes :=
  { entries := [("教学", [.teaching]), ("科学研究", [.scientificResearch])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断在无居民海岛采集生物或非生物样本是否符合第29条法定例外条件。
须同时满足：目的为教学或科学研究、`genuinelyNecessary`（确需采集）成立、且 `countyOrAboveMarineApproval`（海岛所在县级以上地方人民政府海洋主管部门批准）成立。 -/
@[legal_model] def specimenCollectionPermitted (purpose : SpecimenPurpose)
    (genuinelyNecessary countyOrAboveMarineApproval : FactStatus) : FactStatus :=
  match purpose with
  | .teaching | .scientificResearch => genuinelyNecessary.and countyOrAboveMarineApproval
  | .other => .negated

@[legal_model] def art29Model : LegalModel (SpecimenPurpose → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art29
     methods := [.literal]
     conclusion := "在无居民海岛采集生物或非生物样本，仅因教学或科学研究确需采集并经海岛所在县级以上地方海洋主管部门批准时方获许可。"
     scopeNote := "仅判断第29条本体例外，不代替野生动植物保护或人类遗传资源等其他特别法许可。"
     supporting := [⟨art57item2, .relatedProvision, "无居民海岛法定定义。"⟩]
     externalFacts := ["采集目的是否属教学或科研、是否确需采集以及是否获海岛所在县级以上地方海洋主管部门批准。"] },
   specimenCollectionPermitted⟩

/-- 第29条样本采集合法性的充要条件。 -/
theorem art29_specimen_permitted_iff (p : SpecimenPurpose) (n a : FactStatus) :
    art29Model.expected p n a = .established ↔
      (p = .teaching ∨ p = .scientificResearch) ∧ n = .established ∧ a = .established := by
  change specimenCollectionPermitted p n a = .established ↔ _
  cases p <;> cases n <;> cases a <;> decide

/-- 第29条目的限制边界：非教学或科研目的即使形式上取得地方批准也不属于本条例外。 -/
theorem art29_other_purpose_denied (n a : FactStatus) :
    art29Model.expected .other n a = .negated := by
  rfl

/-- 第29条回归：缺批准或批准状态未核定时不得认定合法。 -/
example : art29Model.expected .teaching .established .negated = .negated ∧
    art29Model.expected .scientificResearch .established .undetermined = .undetermined ∧
    art29Model.expected .scientificResearch .negated .established = .negated := by decide

/-! ## 第二部分：第30条第2—3款、第53条 — 无居民海岛开发利用两级审批权限与批准文件无效 -/

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 30, "1"⟩
  quotation := "从事全国海岛保护规划确定的可利用无居民海岛的开发利用活动，应当遵守可利用无居民海岛保护和利用规划，采取严格的生态保护措施，避免造成海岛及其周边海域生态系统破坏。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 30, "2"⟩
  quotation := "开发利用前款规定的可利用无居民海岛，应当向省、自治区、直辖市人民政府海洋主管部门提出申请，并提交项目论证报告、开发利用具体方案等申请文件，由海洋主管部门组织有关部门和专家审查，提出审查意见，报省、自治区、直辖市人民政府审批。"

@[legal_source] def art30p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 30, "3"⟩
  quotation := "无居民海岛的开发利用涉及利用特殊用途海岛，或者确需填海连岛以及其他严重改变海岛自然地形、地貌的，由国务院审批。"

@[legal_source] def art53 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 53, "1"⟩
  quotation := "无权批准开发利用无居民海岛而批准，超越批准权限批准开发利用无居民海岛，或者违反海岛保护规划批准开发利用无居民海岛的，批准文件无效；对直接负责的主管人员和其他直接责任人员依法给予处分。"

/-- 第30条规定的两级无居民海岛开发利用审批机关及无权审批主体对照标签。 -/
@[legal_model, legal_non_action] inductive ApprovalOrgan where
  | provincialGovernment
  | stateCouncil
  | unauthorizedOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非第30条规定的无居民海岛开发利用审批主体（如设区的市、县级政府或仅负审查职责的海洋主管部门），用于刻画第53条无权批准情形"] ApprovalOrgan.unauthorizedOrgan

@[legal_model] def art30ApprovalOrgans : LegalModel (List ApprovalOrgan) :=
  ⟨{ source := art30p2
     methods := [.literal, .systematic]
     conclusion := "第30条第2款和第3款分别规定省、自治区、直辖市人民政府与国务院两级审批主体。"
     scopeNote := "仅限法定审批主体；海洋主管部门负责受理与组织审查，本身不享有开发利用审批权。"
     supporting := [⟨art30p3, .relatedProvision, "国务院审批的升级情形。"⟩] },
   [.provincialGovernment, .stateCouncil]⟩

@[legal_model] def art30OrganMapping : LegalModel.EnumerationMapping art30ApprovalOrgans :=
  { entries :=
      [("省、自治区、直辖市人民政府", [.provincialGovernment]),
       ("国务院", [.stateCouncil])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第30条第3款触发国务院专属审批的三类法定情形。 -/
@[legal_model, legal_non_action] inductive EscalationTrigger where
  | specialPurposeIsland
  | landReclamationBridge
  | severeTopographyChange
  deriving DecidableEq, Repr

@[legal_model] def art30EscalationTriggers : LegalModel (List EscalationTrigger) :=
  ⟨{ source := art30p3
     methods := [.literal]
     conclusion := "涉及利用特殊用途海岛、确需填海连岛或严重改变海岛自然地形地貌，任一成立即由国务院审批。"
     scopeNote := "具体何为严重改变海岛自然地形地貌，需结合经国务院同意、原国家海洋局印发的《无居民海岛开发利用审批办法》（国海发〔2016〕25号，现由自然资源部承接）及项目论证认定。" },
   [.specialPurposeIsland, .landReclamationBridge, .severeTopographyChange]⟩

@[legal_model] def art30EscalationMapping : LegalModel.EnumerationMapping art30EscalationTriggers :=
  { entries :=
      [("利用特殊用途海岛", [.specialPurposeIsland]),
       ("填海连岛", [.landReclamationBridge]),
       ("严重改变海岛自然地形、地貌", [.severeTopographyChange])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第53条明列导致无居民海岛开发利用批准文件无效的三类法定事由。 -/
@[legal_model, legal_non_action] inductive InvalidityGround where
  | noAuthority
  | exceededAuthority
  | violatedPlan
  deriving DecidableEq, Repr

@[legal_model] def art53InvalidityGrounds : LegalModel (List InvalidityGround) :=
  ⟨{ source := art53
     methods := [.literal]
     conclusion := "第53条明列无权批准、超越批准权限批准、违反海岛保护规划批准三项批准文件无效事由。"
     scopeNote := "不排除依据行政许可法等一般法对其他程序违法撤回或撤销批准文件的可能。" },
   [.noAuthority, .exceededAuthority, .violatedPlan]⟩

@[legal_model] def art53InvalidityMapping : LegalModel.EnumerationMapping art53InvalidityGrounds :=
  { entries :=
      [("无权批准开发利用无居民海岛而批准", [.noAuthority]),
       ("超越批准权限批准开发利用无居民海岛", [.exceededAuthority]),
       ("违反海岛保护规划批准开发利用无居民海岛", [.violatedPlan])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 按第30条第2—3款确定可利用无居民海岛开发利用项目的法定审批机关。
存在任一第30条第3款升级情形时由国务院审批，否则由省、自治区、直辖市人民政府审批。 -/
@[legal_model] def requiredApprovalOrgan (triggers : List EscalationTrigger) : ApprovalOrgan :=
  if triggers.isEmpty then .provincialGovernment else .stateCouncil

@[legal_model] def art30ApprovalModel : LegalModel (List EscalationTrigger → ApprovalOrgan) :=
  ⟨{ source := art30p2
     methods := [.literal, .systematic]
     conclusion := "一般可利用无居民海岛报省级政府审批；触发第30条第3款任一情形时升级由国务院审批。"
     scopeNote := "前提为全国海岛保护规划确定的可利用无居民海岛或依法需报国务院审批的特殊情形，不替代前置论证与专家审查程序。"
     supporting :=
       [⟨art30p1, .relatedProvision, "可利用无居民海岛规划遵守要求。"⟩,
        ⟨art30p3, .relatedProvision, "国务院审批的三类升级情形。"⟩]
     externalFacts := ["项目是否涉及特殊用途海岛、填海连岛或严重改变海岛自然地形地貌。"] },
   requiredApprovalOrgan⟩

/-- 第30条审批层级划分定理：存在任一第3款触发情形当且仅当法定审批机关为国务院。 -/
theorem art30_requiredOrgan_escalated_iff (triggers : List EscalationTrigger) :
    art30ApprovalModel.expected triggers = .stateCouncil ↔ triggers ≠ [] := by
  change (if triggers.isEmpty then ApprovalOrgan.provincialGovernment else .stateCouncil) = .stateCouncil ↔ _
  cases triggers <;> simp [List.isEmpty]

/-- 逐项判定第53条三类无效事由是否成立：
- `noAuthority`：作出批准的主体为无权批准主体；
- `exceededAuthority`：省级政府批准触发第30条第3款情形的项目（国务院直接批准无升级情形的普通项目保留 `.undetermined`）；
- `violatedPlan`：批准行为违反海岛保护规划（`compliesWithPlan = .negated`）。 -/
@[legal_model] def art53GroundTriggered (g : InvalidityGround) (organ : ApprovalOrgan)
    (triggers : List EscalationTrigger) (compliesWithPlan : FactStatus) : FactStatus :=
  match g with
  | .noAuthority => FactStatus.ofBool (organ == .unauthorizedOrgan)
  | .exceededAuthority =>
    match organ with
    | .provincialGovernment => FactStatus.ofBool (!triggers.isEmpty)
    | .stateCouncil => if triggers.isEmpty then .undetermined else .negated
    | .unauthorizedOrgan => .negated
  | .violatedPlan => compliesWithPlan.not

/-- 按第53条综合判断无居民海岛开发利用批准文件是否无效（`.established` 表示依法无效），
由第53条明列三项无效事由按强 Kleene 析取组合而成。
1. 无权批准主体作出批准 → `.established`（无权批准）；
2. 省级政府批准存在第30条第3款升级情形的项目 → `.established`（超越批准权限）；
3. 违反海岛保护规划（`compliesWithPlan = .negated`）→ `.established`（违反规划）；
4. 国务院直接批准无升级情形的普通项目且未违反规划时，因第4条（国务院代表国家行使所有权）与第30条第2款（省级审批）之间的职权边界存在解释空间，模型诚实保留 `.undetermined`，不擅自推定有效或无效。 -/
@[legal_model] def approvalInvalidityStatus (organ : ApprovalOrgan)
    (triggers : List EscalationTrigger) (compliesWithPlan : FactStatus) : FactStatus :=
  ((art53GroundTriggered .noAuthority organ triggers compliesWithPlan).or
    (art53GroundTriggered .exceededAuthority organ triggers compliesWithPlan)).or
    (art53GroundTriggered .violatedPlan organ triggers compliesWithPlan)

@[legal_model] def art53Model : LegalModel (ApprovalOrgan → List EscalationTrigger → FactStatus → FactStatus) :=
  ⟨{ source := art53
     methods := [.literal, .systematic]
     conclusion := "无权批准、省级政府越权批准应由国务院审批项目，以及任何机关违反海岛保护规划批准，均致批准文件无效；国务院直接审批一般项目且符合规划时保留待法学解释状态。"
     scopeNote := "仅判定第53条明列三项事由下的批准文件效力，不涵盖未履行专家审查等程序瑕疵的效力后果，也不裁量处分轻重。"
     supporting :=
       [⟨art4, .relatedProvision, "国务院代表国家行使无居民海岛所有权，系国务院直接审批一般项目是否构成越权的体系参照。"⟩,
        ⟨art30p2, .relatedProvision, "一般可利用无居民海岛的省级政府审批权限。"⟩,
        ⟨art30p3, .relatedProvision, "特殊用途海岛、填海连岛与严重改变地形地貌的国务院审批权限。"⟩]
     externalFacts := ["实际批准机关身份、是否触发第30条第3款情形以及是否符合海岛保护规划。"] },
   approvalInvalidityStatus⟩

/-- 第53条：无权批准主体作出的批准文件恒定无效。 -/
theorem art53_unauthorized_always_void (triggers : List EscalationTrigger) (plan : FactStatus) :
    art53Model.expected .unauthorizedOrgan triggers plan = .established := by
  change approvalInvalidityStatus .unauthorizedOrgan triggers plan = .established
  cases triggers <;> cases plan <;> rfl

/-- 第53条：省级政府超越权限批准涉及第30条第3款情形的项目，即使符合规划亦恒定无效。 -/
theorem art53_provincial_exceeding_void (triggers : List EscalationTrigger)
    (h : triggers ≠ []) (plan : FactStatus) :
    art53Model.expected .provincialGovernment triggers plan = .established := by
  change approvalInvalidityStatus .provincialGovernment triggers plan = .established
  cases triggers with
  | nil => exact absurd rfl h
  | cons _ _ => cases plan <;> rfl

/-- 第53条：违反海岛保护规划的批准文件恒定无效，不因批准机关层级较高而豁免。 -/
theorem art53_plan_violation_always_void (organ : ApprovalOrgan) (triggers : List EscalationTrigger) :
    art53Model.expected organ triggers .negated = .established := by
  change approvalInvalidityStatus organ triggers .negated = .established
  cases organ <;> cases triggers <;> rfl

/-- 第53条：由法定有权机关作出且符合海岛保护规划的批准，不触发第53条无效事由。 -/
theorem art53_competent_compliant_not_void (triggers : List EscalationTrigger) :
    art53Model.expected (requiredApprovalOrgan triggers) triggers .established = .negated := by
  change approvalInvalidityStatus (requiredApprovalOrgan triggers) triggers .established = .negated
  cases triggers <;> rfl

/-- 第53条与第4条/第30条第2款的体系解释边界：国务院直接审批无升级情形且符合规划的一般项目，效力保持待定。 -/
theorem art53_stateCouncil_ordinary_open :
    art53Model.expected .stateCouncil [] .established = .undetermined := by
  rfl

/-- 第53条回归：三类升级触发项均使省级审批无效，而规划合规未核定时保持待定。 -/
example : art53Model.expected .provincialGovernment [.specialPurposeIsland] .established = .established ∧
    art53Model.expected .provincialGovernment [.landReclamationBridge] .established = .established ∧
    art53Model.expected .provincialGovernment [.severeTopographyChange] .established = .established ∧
    art53Model.expected .provincialGovernment [] .undetermined = .undetermined := by decide

/-- 复用共同机关定义中的“国务院”身份，对应 `art30OrganMapping` 中的 `.stateCouncil`。 -/
@[legal_model, legal_organization_use] def art30OrganRefs :
    OrganizationReferences art30OrganMapping :=
  ⟨fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .provincialGovernment | .unauthorizedOrgan => none⟩

/-! ## 第三部分：第31条第1款 — 无居民海岛使用金缴纳义务与公益事业免缴例外 -/

@[legal_source] def art31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 31, "1"⟩
  quotation := "经批准开发利用无居民海岛的，应当依法缴纳使用金。但是，因国防、公务、教学、防灾减灾、非经营性公用基础设施建设和基础测绘、气象观测等公益事业使用无居民海岛的除外。"

/-- 第31条第1款明列免缴无居民海岛使用金的七类公益事业用途。 -/
@[legal_model, legal_non_action] inductive FeeExemptPurpose where
  | nationalDefense
  | officialBusiness
  | teaching
  | disasterPrevention
  | nonCommercialPublicInfra
  | basicSurveying
  | meteorologicalObservation
  deriving DecidableEq, Repr

@[legal_model] def art31ListedExemptPurposes : LegalModel (List FeeExemptPurpose) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "第31条第1款明列国防、公务、教学、防灾减灾、非经营性公用基础设施建设、基础测绘、气象观测七项免缴使用金的公益事业用途。"
     scopeNote := "仅含《海岛保护法》第31条第1款明列七项法定用途；配套《无居民海岛使用金征收使用管理办法》（财综〔2010〕44号）第14条第3项已将非经营性科研项目用岛归入“教学用岛”，海洋监测等未明列公益事业用岛须依该办法第14条第7项由国务院财政部门、海洋主管部门认定，且依第15条所有免缴均须依法书面申请并经核准。" },
   [.nationalDefense, .officialBusiness, .teaching, .disasterPrevention,
    .nonCommercialPublicInfra, .basicSurveying, .meteorologicalObservation]⟩

@[legal_model] def art31ExemptMapping : LegalModel.EnumerationMapping art31ListedExemptPurposes :=
  { entries :=
      [("国防", [.nationalDefense]),
       ("公务", [.officialBusiness]),
       ("教学", [.teaching]),
       ("防灾减灾", [.disasterPrevention]),
       ("非经营性公用基础设施建设", [.nonCommercialPublicInfra]),
       ("基础测绘", [.basicSurveying]),
       ("气象观测", [.meteorologicalObservation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第31条第1款使用金缴纳义务判定的事实输入。
- `approvedUse`：是否属于经批准开发利用无居民海岛；
- `listedExempt`：是否属于第31条第1款明列七类公益事业用途之一；
- `otherPublicWelfareClaim`：不属于明列七项时，是否主张属于“等公益事业”（`.negated` 表示已核定为经营性或非公益用途）。 -/
@[legal_model] structure FeeCase where
  approvedUse : FactStatus
  listedExempt : Option FeeExemptPurpose
  otherPublicWelfareClaim : FactStatus
  deriving DecidableEq, Repr

/-- 按第31条第1款判断经批准用岛在法定用途层面是否落入无居民海岛使用金缴纳义务或法定免缴范围。
- 属于明列七类公益用途时，落入第31条第1款法定免缴用途范围（返回 `.negated`）；
- 非明列用途且核定不属公益事业时，应当缴纳使用金（返回 `.established`）；
- 非明列用途但主张属“等公益事业”或性质未核定时，保持 `.undetermined`，不得仅凭“等”字自动免缴或自动征缴。
注意：本函数仅判断《海岛保护法》第31条第1款法定用途边界，不代替免缴核准程序。依《无居民海岛使用金征收使用管理办法》（财综〔2010〕44号）第14条第3项、第15条，非经营性科研项目用岛归入教学用岛，且符合第14条免缴情形的项目用岛均须在收到缴款通知书之日起30日内依法书面申请并经省级以上财政、海洋主管部门核准，不得将批准用岛直接读作已获准免缴。 -/
@[legal_model] def usageFeeRequired (c : FeeCase) : FactStatus :=
  match c.approvedUse with
  | .negated => .negated
  | .undetermined => .undetermined
  | .established =>
    match c.listedExempt with
    | some _ => .negated
    | none =>
      match c.otherPublicWelfareClaim with
      | .negated => .established
      | .established | .undetermined => .undetermined

@[legal_model] def art31Model : LegalModel (FeeCase → FactStatus) :=
  ⟨{ source := art31p1
     methods := [.literal]
     conclusion := "经批准开发利用无居民海岛原则上缴纳使用金，明列七项公益事业落入第31条第1款法定免缴用途范围；未明列的公益事业主张在配套征收使用管理办法核验前保持待定。"
     scopeNote := "仅判定《海岛保护法》第31条第1款法定用途层面的缴纳义务与免缴范围，不计算具体征收标准或财政分成，也不代替免缴核准程序。依《无居民海岛使用金征收使用管理办法》（财综〔2010〕44号）第14条第3项、第15条，非经营性科研项目用岛归入教学用岛，且所有免缴均须依法书面申请并经核准，不得将批准用岛直接读作已获准免缴。"
     externalFacts := ["用岛是否经依法批准、是否属于七项明列公益事业（含配套使用金办法第14条第3项归入教学用岛的非经营性科研项目）、未明列用途是否属经营性用途，以及是否依使用金办法第15条另行书面申请并获准免缴。"] },
   usageFeeRequired⟩

/-- 第31条第1款：属于七项明列公益事业用途之一的经批准用岛，落入法定免缴用途范围（实务免缴仍须依使用金办法第15条申请核准）。 -/
theorem art31_listed_purpose_exempt (p : FeeExemptPurpose) (other : FactStatus) :
    art31Model.expected ⟨.established, some p, other⟩ = .negated := by
  rfl

/-- 第31条第1款：经批准且已核定不属于公益事业的经营性用岛，应当缴纳使用金。 -/
theorem art31_commercial_use_requires_fee :
    art31Model.expected ⟨.established, none, .negated⟩ = .established := by
  rfl

/-- 第31条第1款开放兜底边界：非明列七项但主张属“等公益事业”或性质未核定时，缴纳与免缴均保持待定。 -/
theorem art31_open_clause_remains_undetermined (other : FactStatus)
    (h : other ≠ .negated) :
    art31Model.expected ⟨.established, none, other⟩ = .undetermined := by
  cases other with
  | negated => exact absurd rfl h
  | established | undetermined => rfl

/-- 第31条回归：未经批准用岛不落入第31条合法用岛使用金义务（而转入第47条违法追责）。 -/
example : art31Model.expected ⟨.negated, none, .negated⟩ = .negated ∧
    art31Model.expected ⟨.undetermined, some .nationalDefense, .negated⟩ = .undetermined := by decide

/-! ## 第四部分：第47条第1—2款、第48条 — 无居民海岛违法活动三档罚则与反隐藏边界证明 -/

@[legal_source] def art47p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 47, "1"⟩
  quotation := "违反本法规定，在无居民海岛采石、挖海砂、采伐林木或者采集生物、非生物样本的，由县级以上人民政府海洋主管部门责令停止违法行为，没收违法所得，可以并处二万元以下的罚款。"

@[legal_source] def art47p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 47, "2"⟩
  quotation := "违反本法规定，在无居民海岛进行生产、建设活动或者组织开展旅游活动的，由县级以上人民政府海洋主管部门责令停止违法行为，没收违法所得，并处二万元以上二十万元以下的罚款。"

@[legal_source] def art48 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_016", "2009-12-26", 48, "1"⟩
  quotation := "违反本法规定，进行严重改变无居民海岛自然地形、地貌的活动的，由县级以上人民政府海洋主管部门责令停止违法行为，处以五万元以上五十万元以下的罚款。"

/-- 第47条第1款明列的四类无居民海岛违法采掘与样本采集行为。 -/
@[legal_model, legal_non_action] inductive Art47p1Violation where
  | quarrying
  | sandDigging
  | logging
  | specimenCollection
  deriving DecidableEq, Repr

@[legal_model] def art47p1Violations : LegalModel (List Art47p1Violation) :=
  ⟨{ source := art47p1
     methods := [.literal]
     conclusion := "第47条第1款覆盖在无居民海岛采石、挖海砂、采伐林木、采集生物和非生物样本四类违法行为。"
     scopeNote := "仅限无居民海岛陆域范围，不自动涵盖周边海域。" },
   [.quarrying, .sandDigging, .logging, .specimenCollection]⟩

@[legal_model] def art47p1ViolationMapping : LegalModel.EnumerationMapping art47p1Violations :=
  { entries :=
      [("采石", [.quarrying]),
       ("挖海砂", [.sandDigging]),
       ("采伐林木", [.logging]),
       ("采集生物、非生物样本", [.specimenCollection])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第47条第2款明列的三类无居民海岛违法生产、建设与组织旅游行为。 -/
@[legal_model, legal_non_action] inductive Art47p2Violation where
  | production
  | construction
  | organizedTourism
  deriving DecidableEq, Repr

@[legal_model] def art47p2Violations : LegalModel (List Art47p2Violation) :=
  ⟨{ source := art47p2
     methods := [.literal]
     conclusion := "第47条第2款覆盖在无居民海岛进行生产、建设活动或者组织开展旅游活动三类违法行为。"
     scopeNote := "旅游项明确限定为“组织开展旅游活动”，与第28条“旅游”表述存在文本差异。" },
   [.production, .construction, .organizedTourism]⟩

@[legal_model] def art47p2ViolationMapping : LegalModel.EnumerationMapping art47p2Violations :=
  { entries :=
      [("生产", [.production]),
       ("建设活动", [.construction]),
       ("组织开展旅游活动", [.organizedTourism])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第47条第1款、第47条第2款与第48条对应的三档无居民海岛行政罚款档次。 -/
@[legal_model, legal_non_action] inductive PenaltyTier where
  | art47p1
  | art47p2
  | art48
  deriving DecidableEq, Repr

@[legal_model] def penaltyTiers : LegalModel (List PenaltyTier) :=
  ⟨{ source := art47p1
     methods := [.literal, .systematic]
     conclusion := "第47条第1款（可以并处二万元以下）、第47条第2款（并处二万元以上二十万元以下）与第48条（处以五万元以上五十万元以下）构成无居民海岛违法活动三档罚款体系。"
     scopeNote := "第50条的二万元以上二十万元以下定额罚款已在固定罚款模块独立建模，不在此重复。"
     supporting :=
       [⟨art47p2, .relatedProvision, "第47条第2款中档必处罚款。"⟩,
        ⟨art48, .relatedProvision, "第48条高档必处罚款。"⟩] },
   [.art47p1, .art47p2, .art48]⟩

@[legal_model] def penaltyTierMapping : LegalModel.EnumerationMapping penaltyTiers :=
  { entries :=
      [("可以并处二万元以下的罚款", [.art47p1]),
       ("并处二万元以上二十万元以下的罚款", [.art47p2]),
       ("处以五万元以上五十万元以下的罚款", [.art48])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断给定罚款金额（单位：整数分，1元 = 100分）是否落入各档法定区间。
- 第47条第1款：“可以并处二万元以下”，故 `0` 分（裁量不并处）至 `2_000_000` 分均合法；
- 第47条第2款：“并处二万元以上二十万元以下”，必处，故 `2_000_000 ≤ n ≤ 20_000_000`；
- 第48条：“处以五万元以上五十万元以下”，必处，故 `5_000_000 ≤ n ≤ 50_000_000`。 -/
@[legal_model] def fineAdmissibleFen (tier : PenaltyTier) (fineFen : Nat) : Bool :=
  match tier with
  | .art47p1 => decide (fineFen ≤ 2_000_000)
  | .art47p2 => decide (2_000_000 ≤ fineFen ∧ fineFen ≤ 20_000_000)
  | .art48 => decide (5_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000)

@[legal_model] def fineRangeModel : LegalModel (PenaltyTier → Nat → Bool) :=
  ⟨{ source := art47p1
     methods := [.literal, .systematic]
     conclusion := "第47条第1款为裁量并处（含0分，上限2000000分），第47条第2款与第48条均为必处罚款（分别为2000000—20000000分、5000000—50000000分），端点“以上/以下”按闭区间处理。"
     scopeNote := "仅核验本法罚则条文设定之法定金额区间，不代替行政处罚法从轻、减轻或不予处罚事由。"
     supporting :=
       [⟨art47p2, .relatedProvision, "第47条第2款必处罚款区间。"⟩,
        ⟨art48, .relatedProvision, "第48条必处罚款区间。"⟩]
     assumptions := ["金额统一以整数分（Nat）表示，1元 = 100分；中文立法技术中“以上”“以下”包含本数。"] },
   fineAdmissibleFen⟩

/-- 第47条第1款罚款区间精确刻画（单位：分；含0分裁量不并处）。 -/
theorem art47p1_fine_iff (n : Nat) :
    fineRangeModel.expected .art47p1 n = true ↔ n ≤ 2_000_000 := by
  simp [fineRangeModel, fineAdmissibleFen]

/-- 第47条第2款罚款区间精确刻画（单位：分；必处，排除0分）。 -/
theorem art47p2_fine_iff (n : Nat) :
    fineRangeModel.expected .art47p2 n = true ↔ 2_000_000 ≤ n ∧ n ≤ 20_000_000 := by
  simp [fineRangeModel, fineAdmissibleFen]

/-- 第48条罚款区间精确刻画（单位：分；必处，排除0分）。 -/
theorem art48_fine_iff (n : Nat) :
    fineRangeModel.expected .art48 n = true ↔ 5_000_000 ≤ n ∧ n ≤ 50_000_000 := by
  simp [fineRangeModel, fineAdmissibleFen]

/-- 三档罚款临界点总检验：
0分仅第47条第1款允许；2000000分（2万元）为第47条第1款与第2款共同闭端点；
1999999分、2000001分、4999999分、5000000分、20000000分、20000001分、50000000分、50000001分严格区分各档边界。 -/
theorem tier_boundary_endpoints :
    fineRangeModel.expected .art47p1 0 = true ∧
    fineRangeModel.expected .art47p2 0 = false ∧
    fineRangeModel.expected .art48 0 = false ∧
    fineRangeModel.expected .art47p1 1_999_999 = true ∧
    fineRangeModel.expected .art47p2 1_999_999 = false ∧
    fineRangeModel.expected .art47p1 2_000_000 = true ∧
    fineRangeModel.expected .art47p2 2_000_000 = true ∧
    fineRangeModel.expected .art47p1 2_000_001 = false ∧
    fineRangeModel.expected .art47p2 2_000_001 = true ∧
    fineRangeModel.expected .art48 4_999_999 = false ∧
    fineRangeModel.expected .art48 5_000_000 = true ∧
    fineRangeModel.expected .art47p2 20_000_000 = true ∧
    fineRangeModel.expected .art47p2 20_000_001 = false ∧
    fineRangeModel.expected .art48 50_000_000 = true ∧
    fineRangeModel.expected .art48 50_000_001 = false := by
  decide

/-! ### 反隐藏边界证明一：第28条“旅游”禁令与第47条第2款“组织开展旅游活动”罚则的文本落差 -/

/-- 将第28条六项明列禁止活动对照至第47条罚则档次。
对于 `.tourism`，仅当 `organizedTourism = true`（符合第47条第2款“组织开展旅游活动”）时才落入第47条第2款；
非组织化的个人自行登岛旅游不满足第47条第2款文义要件，返回 `none`。 -/
@[legal_model] def art47PenalizesUnapprovedActivity (act : UnapprovedActivity)
    (organizedTourism : Bool) : Option PenaltyTier :=
  match act with
  | .quarrying | .sandDigging | .logging => some .art47p1
  | .production | .construction => some .art47p2
  | .tourism => if organizedTourism then some .art47p2 else none

@[legal_model] def art28ToArt47BridgeModel : LegalModel (UnapprovedActivity → Bool → Option PenaltyTier) :=
  ⟨{ source := art28
     methods := [.literal, .systematic]
     conclusion := "第28条前五项禁止行为均对应第47条第1款或第2款罚则，而第28条禁止的“旅游”在第47条第2款中限定为“组织开展旅游活动”，个人非组织登岛旅游未直接落入第47条罚款。"
     scopeNote := "揭示第28条与第47条第2款的文义不对称，不自动定性为立法缺陷（可能属有意仅罚组织者的立法留白，待法学复核）。"
     supporting :=
       [⟨art47p1, .relatedProvision, "对应采石、挖海砂、采伐林木的轻档罚则。"⟩,
        ⟨art47p2, .relatedProvision, "对应生产、建设与组织开展旅游活动的中档罚则。"⟩] },
   art47PenalizesUnapprovedActivity⟩

/-- 反隐藏边界定理：未经批准的无居民海岛上，个人非组织登岛旅游触发第28条禁令，但无第47条直接罚款档次；
若改为组织开展旅游活动，则落入第47条第2款。 -/
theorem art28_individual_tourism_outside_art47 :
    art28Model.expected .established .negated .tourism = .established ∧
    art28ToArt47BridgeModel.expected .tourism false = none ∧
    art28ToArt47BridgeModel.expected .tourism true = some .art47p2 := by
  decide

/-! ### 反隐藏边界证明二：第47条与第48条“没收违法所得”明文配置不对称及单法上限倒挂阈值 -/

/-- 本法各档罚则条文自身是否明文规定“没收违法所得”：
第47条第1款、第2款均明文规定“没收违法所得”，第48条未明文规定。 -/
@[legal_model] def expressConfiscationInArticle : PenaltyTier → Bool
  | .art47p1 => true
  | .art47p2 => true
  | .art48 => false

/-- 仅依《海岛保护法》本法对应条文字面规定可达到的最高财产剥夺总额（单位：分，含明文没收违法所得 + 最高罚款）。
注意：本函数刻意只反映《海岛保护法》第47、48条自身文本，不静默补入2021年修订《行政处罚法》第28条第2款一般没收规则，以便精确揭示本法条文不对称。 -/
@[legal_model] def maxStatutoryPecuniaryDeprivationFen (tier : PenaltyTier) (unlawfulProceedsFen : Nat) : Nat :=
  let maxFineFen := match tier with
    | .art47p1 => 2_000_000
    | .art47p2 => 20_000_000
    | .art48 => 50_000_000
  if expressConfiscationInArticle tier then unlawfulProceedsFen + maxFineFen else maxFineFen

@[legal_model] def confiscationAsymmetryModel : LegalModel (PenaltyTier → Nat → Nat) :=
  ⟨{ source := art48
     methods := [.literal, .systematic]
     conclusion := "仅依《海岛保护法》条文字面，第48条针对最重的严重改变地形地貌违法却未写“没收违法所得”，致使违法所得超过30万元时其单法财产剥夺上限低于第47条第2款，超过48万元时甚至低于第47条第1款。"
     scopeNote := "仅反映《海岛保护法》第47、48条自身文本；2021-07-15 施行的《行政处罚法》（2021修订）第28条第2款确立一般违法所得没收规则后的实务衔接，留待法学复核定性。"
     supporting :=
       [⟨art47p1, .relatedProvision, "明文规定没收违法所得并可并处2万元以下罚款。"⟩,
        ⟨art47p2, .relatedProvision, "明文规定没收违法所得并处2万至20万元罚款。"⟩]
     assumptions := ["金额以整数分计；假设行为人存在可查实的违法所得且仅援引《海岛保护法》对应单条文本。"] },
   maxStatutoryPecuniaryDeprivationFen⟩

/-- 反隐藏倒挂阈值定理（全称充要）：
仅依《海岛保护法》单条文本：
1. 违法所得严格高于 30,000,000 分（30万元）当且仅当第48条最高财产剥夺低于第47条第2款；
2. 违法所得严格高于 48,000,000 分（48万元）当且仅当第48条最高财产剥夺低于第47条第1款。 -/
theorem art48_confiscation_asymmetry_inversion_iff (proceedsFen : Nat) :
    (confiscationAsymmetryModel.expected .art48 proceedsFen <
      confiscationAsymmetryModel.expected .art47p2 proceedsFen ↔ proceedsFen > 30_000_000) ∧
    (confiscationAsymmetryModel.expected .art48 proceedsFen <
      confiscationAsymmetryModel.expected .art47p1 proceedsFen ↔ proceedsFen > 48_000_000) := by
  simp [confiscationAsymmetryModel, maxStatutoryPecuniaryDeprivationFen, expressConfiscationInArticle]
  omega

/-- 倒挂临界值回归：30万元整（30000000分）持平，30000001分起第48条单法上限严格低于第47条第2款；
48万元整（48000000分）持平，48000001分起甚至低于第47条第1款。 -/
example :
    confiscationAsymmetryModel.expected .art48 30_000_000 =
      confiscationAsymmetryModel.expected .art47p2 30_000_000 ∧
    confiscationAsymmetryModel.expected .art48 30_000_001 <
      confiscationAsymmetryModel.expected .art47p2 30_000_001 ∧
    confiscationAsymmetryModel.expected .art48 48_000_000 =
      confiscationAsymmetryModel.expected .art47p1 48_000_000 ∧
    confiscationAsymmetryModel.expected .art48 48_000_001 <
      confiscationAsymmetryModel.expected .art47p1 48_000_001 := by decide

end CnLaw.Semantics.IslandProtection
