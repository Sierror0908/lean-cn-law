import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国政府采购法》总则、当事人、单一来源原则与实施授权补齐建模

本模块在零修改仓库既有 `GovernmentProcurement` 模块的前提下，补齐《中华人民共和国政府采购法》
（`cn_05_032`，2002 年 6 月 29 日通过，2003 年 1 月 1 日施行，2014 年 8 月 31 日修正）此前尚未在
全国语义覆盖分片中登记的最后 7 条条款（第 1、3、9、13、14、39、87 条），使全法 88 条在仓库语义覆盖中
实现 88/88 完整覆盖，并按纯内核三态（`FactStatus`）与精确公历（`TimePeriod.Ymd`）刻画各条规范边界：

1. **第 1 条（立法宗旨）**：五项法定立法目标枚举映射，及五项目标合取一致与目的冲突的双字段三态判定；
2. **第 3 条（四项基本原则）**：公开透明、公平竞争、公正、诚实信用四项强制性原则枚举映射，以及适用范围
   门控下的合规与违规三字段三态判定；
3. **第 9 条（国家政策目标与开放列举）**：保护环境、扶持不发达地区和少数民族地区、促进中小企业发展三组明列
   目标及“等”字开放兜底，并对照《政府采购法实施条例》第 6 条登记“直接目标对齐”与“政策工具中介”两项
   `.unverified` 候选解释，证明全称精确分歧域与非空真 `DisagreeOn`；
4. **第 13 条（两款监督管理主体分工）**：各级人民政府财政部门（专门监管部门）与各级人民政府其他有关部门
   （相关监管职责）的非对称四字段职权矩阵，排斥非政府部门行使第 13 条法定行政监管权；
5. **第 14 条（政府采购当事人定义与开放列举）**：采购人、供应商、采购代理机构三类明列主体与“等”字开放项，
   结合“在政府采购活动中享有权利和承担义务”的实质构成要件，并列登记“等外等开放定义读法”与“等内等三类主体
   闭合读法”两项 `.unverified` 候选解释，证明全称精确分歧域与非空真 `DisagreeOn`；
6. **第 39 条（单一来源采购行为准则）**：直连第 3 条四项原则，并将“保证采购项目质量和双方商定合理价格”拆分为
   质量保证、双方合意与价格合理三项独立要件；显性揭示第 39 条“遵循本法规定的原则”与第 3 条“公平竞争原则”
   在单一来源场景下的文本张力，登记两项 `.unverified` 候选解释并证出全称精确分歧域与 `DisagreeOn`；
7. **第 87 条（国务院实施步骤与办法专属授权）**：国务院专属授权主体与具体步骤/办法两项授权事项枚举映射，
   以及基于 `CnLaw.Kernel.TimePeriod.Ymd` 的《政府采购法》（2003-01-01 施行）与《政府采购法实施条例》
   （2015-03-01 施行）4,442 日实施条例空窗期全称公历边界与跨条联动证明。
-/

namespace CnLaw.Semantics.Economic.GovernmentProcurementCompletion.GeneralPrinciplesAndOversight

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod
open CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "三值强克莱尼合取取否定的纯逻辑刻画，供各条全分支证明复用。"]
private theorem fs_and_neg_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克莱尼合取取成立的纯逻辑刻画，供各条全分支证明复用。"]
private theorem fs_and_est_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第 1 条：立法宗旨与五项目标合取校验 -/

/-- 第 1 条明列的五项立法宗旨。 -/
@[legal_model, legal_non_action] inductive Art1LegislativePurpose where
  | regulateProcurementBehavior
  | improveFundEfficiency
  | safeguardStateAndPublicInterest
  | protectPartyLawfulRights
  | promoteCleanGovernance
  deriving DecidableEq, Repr

@[legal_model] def art1PurposesModel : LegalModel (List Art1LegislativePurpose) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 1, "1"⟩,
       "为了规范政府采购行为，提高政府采购资金的使用效益，维护国家利益和社会公共利益，保护政府采购当事人的合法权益，促进廉政建设，制定本法。"⟩
      "第1条完整列举五项立法宗旨，作为解释和检视政府采购制度与行为的目的基准。"
      "本枚举反映第1条明列五项宗旨；单条立法宗旨不直接创设独立罚则，具体违责由分则条款判定。")
    [("规范政府采购行为", .regulateProcurementBehavior),
     ("提高政府采购资金的使用效益", .improveFundEfficiency),
     ("维护国家利益和社会公共利益", .safeguardStateAndPublicInterest),
     ("保护政府采购当事人的合法权益", .protectPartyLawfulRights),
     ("促进廉政建设", .promoteCleanGovernance)]

@[legal_model] def art1PurposesMapping : LegalModel.EnumerationMapping art1PurposesModel :=
  art1PurposesModel.mapAtoms
    [("规范政府采购行为", .regulateProcurementBehavior),
     ("提高政府采购资金的使用效益", .improveFundEfficiency),
     ("维护国家利益和社会公共利益", .safeguardStateAndPublicInterest),
     ("保护政府采购当事人的合法权益", .protectPartyLawfulRights),
     ("促进廉政建设", .promoteCleanGovernance)]

/-- 针对具体政府采购制度或行为核验第 1 条五项立法宗旨的事实输入。 -/
@[legal_model] structure Art1PurposeCheck where
  regulatedBehavior : FactStatus
  fundEfficiencyProtected : FactStatus
  stateAndPublicInterestSafeguarded : FactStatus
  partyLawfulRightsProtected : FactStatus
  cleanGovernanceUpheld : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条单项宗旨状态投影。 -/
@[legal_model] def art1PurposeStatus (c : Art1PurposeCheck) : Art1LegislativePurpose → FactStatus
  | .regulateProcurementBehavior => c.regulatedBehavior
  | .improveFundEfficiency => c.fundEfficiencyProtected
  | .safeguardStateAndPublicInterest => c.stateAndPublicInterestSafeguarded
  | .protectPartyLawfulRights => c.partyLawfulRightsProtected
  | .promoteCleanGovernance => c.cleanGovernanceUpheld

/-- 第 1 条目的检视的双字段三态结论：
- `allFiveObjectivesAligned`：五项法定宗旨全部获得满足；
- `conflictsWithStatutoryPurpose`：至少一项法定宗旨明确受背离（强克莱尼否定，未决不塌缩为肯定或否定）。 -/
@[legal_model] structure Art1Evaluation where
  allFiveObjectivesAligned : FactStatus
  conflictsWithStatutoryPurpose : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条五项立法宗旨综合评估。 -/
@[legal_model] def art1Evaluate (c : Art1PurposeCheck) : Art1Evaluation :=
  let aligned := FactStatus.all (art1PurposesModel.expected.map (art1PurposeStatus c))
  { allFiveObjectivesAligned := aligned
    conflictsWithStatutoryPurpose := aligned.not }

@[legal_model] def art1EvaluateModel : LegalModel (Art1PurposeCheck → Art1Evaluation) :=
  art1PurposesModel.withExpected art1Evaluate
    "五项立法宗旨按强克莱尼合取汇总：全部成立则完全契合、任一否定则构成与立法宗旨冲突、其余保留未决。"
    "目的评估用于合目的性解释与制度检视，不能替代具体行为条款或法律责任条款的构成要件审查。"

/-- 第 1 条全分支充要刻画定理：对全部 5 项三态输入与全部 2 个输出字段同时锁定成立、否定与未决边界，
并证明两输出字段严格互为强克莱尼否定。 -/
theorem art1_purpose_full_characterization (c : Art1PurposeCheck) :
    ((art1Evaluate c).allFiveObjectivesAligned = .established ↔
      c.regulatedBehavior = .established ∧
      c.fundEfficiencyProtected = .established ∧
      c.stateAndPublicInterestSafeguarded = .established ∧
      c.partyLawfulRightsProtected = .established ∧
      c.cleanGovernanceUpheld = .established) ∧
    ((art1Evaluate c).allFiveObjectivesAligned = .negated ↔
      c.regulatedBehavior = .negated ∨
      c.fundEfficiencyProtected = .negated ∨
      c.stateAndPublicInterestSafeguarded = .negated ∨
      c.partyLawfulRightsProtected = .negated ∨
      c.cleanGovernanceUpheld = .negated) ∧
    ((art1Evaluate c).conflictsWithStatutoryPurpose = .established ↔
      (art1Evaluate c).allFiveObjectivesAligned = .negated) ∧
    ((art1Evaluate c).conflictsWithStatutoryPurpose = .negated ↔
      (art1Evaluate c).allFiveObjectivesAligned = .established) ∧
    ((art1Evaluate c).allFiveObjectivesAligned = .undetermined ↔
      (art1Evaluate c).conflictsWithStatutoryPurpose = .undetermined) := by
  cases c with
  | mk r f s p g =>
    cases r <;> cases f <;> cases s <;> cases p <;> cases g <;> decide

/-! ## 第 3 条：政府采购四项基本原则 -/

/-- 第 3 条明列的四项政府采购基本原则。 -/
@[legal_model, legal_non_action] inductive Art3Principle where
  | openTransparency
  | fairCompetition
  | impartiality
  | goodFaith
  deriving DecidableEq, Repr

@[legal_model] def art3PrinciplesModel : LegalModel (List Art3Principle) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 3, "1"⟩,
       "政府采购应当遵循公开透明原则、公平竞争原则、公正原则和诚实信用原则。"⟩
      "第3条规定政府采购活动必须同时遵循公开透明、公平竞争、公正与诚实信用四项基本原则。"
      "四项原则为强行性规范基准，但须以活动落入本法政府采购适用范围为前提；具体程序与罚则由后续章节细化。")
    [("公开透明原则", .openTransparency),
     ("公平竞争原则", .fairCompetition),
     ("公正原则", .impartiality),
     ("诚实信用原则", .goodFaith)]

@[legal_model] def art3PrinciplesMapping : LegalModel.EnumerationMapping art3PrinciplesModel :=
  art3PrinciplesModel.mapAtoms
    [("公开透明原则", .openTransparency),
     ("公平竞争原则", .fairCompetition),
     ("公正原则", .impartiality),
     ("诚实信用原则", .goodFaith)]

/-- 四项基本原则的纯合取三态核验（直接复用于第 39 条单一来源采购原则核验）。 -/
@[legal_model] def art3PrinciplesObserved
    (openTransparency fairCompetition impartiality goodFaith : FactStatus) : FactStatus :=
  FactStatus.all [openTransparency, fairCompetition, impartiality, goodFaith]

/-- 第 3 条合规核验输入：区分是否落入本法政府采购适用范围及四项原则各自的履行事实。 -/
@[legal_model] structure Art3ComplianceCase where
  withinProcurementScope : FactStatus
  openTransparencyMet : FactStatus
  fairCompetitionMet : FactStatus
  impartialityMet : FactStatus
  goodFaithMet : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条三字段三态结论：
- `art3DutyApplies`：第 3 条法定原则义务是否因落入本法范围而适用；
- `allPrinciplesComplied`：在适用本法前提下四项原则是否全部满足；
- `violatesArt3Duty`：在适用本法前提下是否明确违反至少一项原则（不适用本法时既不构成合规亦不构成违反第 3 条）。 -/
@[legal_model] structure Art3Verdict where
  art3DutyApplies : FactStatus
  allPrinciplesComplied : FactStatus
  violatesArt3Duty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Evaluate (c : Art3ComplianceCase) : Art3Verdict :=
  let observed :=
    art3PrinciplesObserved c.openTransparencyMet c.fairCompetitionMet
      c.impartialityMet c.goodFaithMet
  { art3DutyApplies := c.withinProcurementScope
    allPrinciplesComplied := c.withinProcurementScope.and observed
    violatesArt3Duty := c.withinProcurementScope.and observed.not }

@[legal_model] def art3EvaluateModel : LegalModel (Art3ComplianceCase → Art3Verdict) :=
  art3PrinciplesModel.withExpected art3Evaluate
    "仅对落入本法范围的政府采购活动施加第3条义务；四项原则全部满足为合规，任一项明确违背即构成违反第3条，未查明事实保留未决。"
    "是否落入政府采购范围由第2、85、86条外部核定；各原则在具体采购程序中的细化标准仍依分则及实施条例判定。"

/-- 第 3 条四项原则纯合取全称刻画定理。 -/
theorem art3_principles_observed_full_characterization (o f i g : FactStatus) :
    (art3PrinciplesObserved o f i g = .established ↔
      o = .established ∧ f = .established ∧ i = .established ∧ g = .established) ∧
    (art3PrinciplesObserved o f i g = .negated ↔
      o = .negated ∨ f = .negated ∨ i = .negated ∨ g = .negated) ∧
    (art3PrinciplesObserved o f i g = .undetermined ↔
      o ≠ .negated ∧ f ≠ .negated ∧ i ≠ .negated ∧ g ≠ .negated ∧
      (o = .undetermined ∨ f = .undetermined ∨ i = .undetermined ∨ g = .undetermined)) := by
  cases o <;> cases f <;> cases i <;> cases g <;> decide

/-- 第 3 条全分支三字段充要刻画定理：完整刻画 `art3DutyApplies`、`allPrinciplesComplied` 与
`violatesArt3Duty` 的成立、否定与未决边界，并确保不适用本法时不产生误判违规。 -/
theorem art3_duty_full_characterization (c : Art3ComplianceCase) :
    ((art3Evaluate c).art3DutyApplies = c.withinProcurementScope) ∧
    ((art3Evaluate c).allPrinciplesComplied = .established ↔
      c.withinProcurementScope = .established ∧
      c.openTransparencyMet = .established ∧
      c.fairCompetitionMet = .established ∧
      c.impartialityMet = .established ∧
      c.goodFaithMet = .established) ∧
    ((art3Evaluate c).allPrinciplesComplied = .negated ↔
      c.withinProcurementScope = .negated ∨
      c.openTransparencyMet = .negated ∨
      c.fairCompetitionMet = .negated ∨
      c.impartialityMet = .negated ∨
      c.goodFaithMet = .negated) ∧
    ((art3Evaluate c).violatesArt3Duty = .established ↔
      c.withinProcurementScope = .established ∧
      (c.openTransparencyMet = .negated ∨
       c.fairCompetitionMet = .negated ∨
       c.impartialityMet = .negated ∨
       c.goodFaithMet = .negated)) ∧
    ((art3Evaluate c).violatesArt3Duty = .negated ↔
      c.withinProcurementScope = .negated ∨
      (c.openTransparencyMet = .established ∧
       c.fairCompetitionMet = .established ∧
       c.impartialityMet = .established ∧
       c.goodFaithMet = .established)) := by
  cases c with
  | mk sc o f i g =>
    cases sc <;> cases o <;> cases f <;> cases i <;> cases g <;> decide

/-! ## 第 9 条：国家经济和社会发展政策目标与开放列举（含实施条例第 6 条双候选分歧） -/

/-- 第 9 条明列的国家经济和社会发展政策目标，另以 `otherNationalPolicyGoal` 承接“等”字开放列举。 -/
@[legal_model, legal_non_action] inductive Art9PolicyGoal where
  | environmentalProtection
  | supportUnderdevelopedRegions
  | supportEthnicMinorityRegions
  | promoteSmeDevelopment
  | otherNationalPolicyGoal
  deriving DecidableEq, Repr

attribute [legal_auxiliary "承接第9条“等”字开放列举中由国家经济和社会发展政策确认的其他目标（如实施条例第6条增列的“节约能源”），不闭合开放条款。"]
  Art9PolicyGoal.otherNationalPolicyGoal

@[legal_model] def art9EnumeratedGoalsModel : LegalModel (List Art9PolicyGoal) :=
  LegalModel.ofEntries
    (Reading.literal
      ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 9, "1"⟩,
       "政府采购应当有助于实现国家的经济和社会发展政策目标，包括保护环境，扶持不发达地区和少数民族地区，促进中小企业发展等。"⟩
      "第9条明列保护环境、扶持不发达地区、扶持少数民族地区、促进中小企业发展四类具体政策目标，并以“等”字保持开放。"
      "“扶持不发达地区和少数民族地区”同时涵盖不发达地区与少数民族地区两类独立政策指向；未明列目标须核验国家经济和社会发展政策依据。")
    [("保护环境", [.environmentalProtection]),
     ("扶持不发达地区和少数民族地区", [.supportUnderdevelopedRegions, .supportEthnicMinorityRegions]),
     ("促进中小企业发展", [.promoteSmeDevelopment])]

@[legal_model] def art9EnumeratedGoalsMapping :
    LegalModel.EnumerationMapping art9EnumeratedGoalsModel :=
  art9EnumeratedGoalsModel.mapEntries
    [("保护环境", [.environmentalProtection]),
     ("扶持不发达地区和少数民族地区", [.supportUnderdevelopedRegions, .supportEthnicMinorityRegions]),
     ("促进中小企业发展", [.promoteSmeDevelopment])]

/-- 第 9 条“应当有助于实现”与《政府采购法实施条例》第 6 条“国务院财政部门会同有关部门制定政府采购政策”
之间的两种待法学复核读法：
- `directObjective`：严格按第 9 条文义，只要目标属于第 9 条明列或国家政策确认范围且采购实质有助于实现该目标，即满足第 9 条要求，不以已出台专门部委政策工具为前提（尤适用于 2003–2015 年实施条例施行前窗口）；
- `instrumentMediated`：结合实施条例第 6 条体系解释，落实第 9 条政策功能须同时依托国务院财政部门会同有关部门制定的具体政府采购政策措施（如需求标准、预留份额、价格评审优惠、优先采购）。 -/
@[legal_auxiliary "用于并列对照第9条文义直接目标读法与结合实施条例第6条政策工具中介读法的两种法学解释"]
inductive Art9ReadingMode where
  | directObjective
  | instrumentMediated
  deriving DecidableEq, Repr

/-- 第 9 条政策目标核验输入。 -/
@[legal_model] structure Art9PolicyCase where
  goal : Art9PolicyGoal
  withinProcurementScope : FactStatus
  contributesToGoal : FactStatus
  recognizedNationalPolicy : FactStatus
  hasFormulatedPolicyMeasure : FactStatus
  deriving DecidableEq, Repr

/-- 判断给定目标是否属于第 9 条法定国家政策目标范围：四类明列目标由本条直接确认，
`otherNationalPolicyGoal` 须依据外部核定的 `recognizedNationalPolicy` 判断，不自动认可。 -/
@[legal_model] def art9GoalRecognized
    (goal : Art9PolicyGoal) (recognizedNationalPolicy : FactStatus) : FactStatus :=
  match goal with
  | .otherNationalPolicyGoal => recognizedNationalPolicy
  | _ => .established

/-- 第 9 条双字段三态结论：区分目标是否落入第 9 条政策范围与整体政策功能义务是否满足。 -/
@[legal_model] structure Art9Verdict where
  goalWithinArt9Scope : FactStatus
  policyDutySatisfied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9Evaluate (mode : Art9ReadingMode) (c : Art9PolicyCase) : Art9Verdict :=
  let recognized := art9GoalRecognized c.goal c.recognizedNationalPolicy
  let satisfied :=
    match mode with
    | .directObjective =>
        FactStatus.all [c.withinProcurementScope, recognized, c.contributesToGoal]
    | .instrumentMediated =>
        FactStatus.all
          [c.withinProcurementScope, recognized, c.contributesToGoal, c.hasFormulatedPolicyMeasure]
  { goalWithinArt9Scope := recognized
    policyDutySatisfied := satisfied }

@[legal_model] def art9EvaluateModel :
    LegalModel (Art9ReadingMode → Art9PolicyCase → Art9Verdict) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 9, "1"⟩,
     "政府采购应当有助于实现国家的经济和社会发展政策目标，包括保护环境，扶持不发达地区和少数民族地区，促进中小企业发展等。"⟩
    "第9条区分明列政策目标与“等”字开放目标；在直接目标读法与结合实施条例第6条的政策工具中介读法之间存在可证明的分歧域。"
    "仅核验第9条法定政策功能框架与两读法分歧；具体价格扣除比例与预留份额由财库〔2020〕46号等配套规则在既有 Policy 模块判定。"
    art9Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.companion
        ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", .ordinary 6, "1"⟩,
         "国务院财政部门应当根据国家的经济和社会发展政策，会同国务院有关部门制定政府采购政策，通过制定采购需求标准、预留采购份额、价格评审优惠、优先采购等措施，实现节约能源、保护环境、扶持不发达地区和少数民族地区、促进中小企业发展等目标。"⟩
        "实施条例第6条增列“节约能源”并明确通过国务院财政部门会同有关部门制定具体政策措施实现第9条目标。"])
    (externalFacts :=
      ["项目是否落入本法政府采购范围、是否实质有助于实现目标、非明列目标是否确属国家经济和社会发展政策目标、是否具备已制定的政府采购政策措施。"])

/-- 第 9 条两项候选解释登记（均标为 `.unverified`，交由法学专家定性）。 -/
@[legal_model] def art9PolicyCandidate (mode : Art9ReadingMode) :
    Interpretation.Candidate Art9PolicyCase where
  id := match mode with
    | .directObjective => "gov_procurement.art9.directObjective"
    | .instrumentMediated => "gov_procurement.art9.instrumentMediated"
  provisionId := "cn_05_032#9.1"
  methods := match mode with
    | .directObjective => [.literal, .purposive]
    | .instrumentMediated => [.systematic]
  basis := {
    kind := match mode with
      | .directObjective => .statutoryText
      | .instrumentMediated => .adminRegulation
    sourceTitle := match mode with
      | .directObjective => "《政府采购法》第9条文义直接目标路径（待法学复核）"
      | .instrumentMediated => "《政府采购法》第9条衔接《政府采购法实施条例》第6条政策工具路径（待法学复核）"
    effectiveDate := match mode with
      | .directObjective => some 20030101
      | .instrumentMediated => some 20150301
    scopeNote := "对照缺少部委专门政策工具文件时采购项目实质促进明列政策目标是否满足第9条要求"
  }
  status := .unverified
  applies := fun c => c.withinProcurementScope = .established
  holds := fun c => (art9Evaluate mode c).policyDutySatisfied = .established

@[legal_model] def art9CandidateModel :
    LegalModel (Art9ReadingMode → Interpretation.Candidate Art9PolicyCase) :=
  art9EvaluateModel.withExpected art9PolicyCandidate
    "将第9条直接目标读法与实施条例第6条政策工具中介读法并列登记为未核验候选解释。"
    "不预设任一口径为有权解释；保留两读法在缺乏已制定政策措施情形下的精确分歧。"

/-- 第 9 条全分支与精确分歧域刻画定理：按目标类别直接锁定两种读法入口的 `goalWithinArt9Scope`
（四类明列目标恒为 `.established`，开放列举目标 `otherNationalPolicyGoal` 严格等于外部核定字段 `c.recognizedNationalPolicy`），
再与范围、贡献及政策措施要件组合刻画 `policyDutySatisfied` 的三态充要条件与两读法精确分歧域。 -/
theorem art9_full_characterization_and_exact_disagreement (c : Art9PolicyCase) :
    (c.goal = .otherNationalPolicyGoal →
      (art9EvaluateModel.expected .directObjective c).goalWithinArt9Scope = c.recognizedNationalPolicy ∧
      (art9EvaluateModel.expected .instrumentMediated c).goalWithinArt9Scope = c.recognizedNationalPolicy) ∧
    (c.goal ≠ .otherNationalPolicyGoal →
      (art9EvaluateModel.expected .directObjective c).goalWithinArt9Scope = .established ∧
      (art9EvaluateModel.expected .instrumentMediated c).goalWithinArt9Scope = .established) ∧
    ((art9EvaluateModel.expected .directObjective c).policyDutySatisfied = .established ↔
      c.withinProcurementScope = .established ∧
      (c.goal ≠ .otherNationalPolicyGoal ∨ c.recognizedNationalPolicy = .established) ∧
      c.contributesToGoal = .established) ∧
    ((art9EvaluateModel.expected .directObjective c).policyDutySatisfied = .negated ↔
      c.withinProcurementScope = .negated ∨
      (c.goal = .otherNationalPolicyGoal ∧ c.recognizedNationalPolicy = .negated) ∨
      c.contributesToGoal = .negated) ∧
    ((art9EvaluateModel.expected .instrumentMediated c).policyDutySatisfied = .established ↔
      c.withinProcurementScope = .established ∧
      (c.goal ≠ .otherNationalPolicyGoal ∨ c.recognizedNationalPolicy = .established) ∧
      c.contributesToGoal = .established ∧
      c.hasFormulatedPolicyMeasure = .established) ∧
    ((art9EvaluateModel.expected .instrumentMediated c).policyDutySatisfied = .negated ↔
      c.withinProcurementScope = .negated ∨
      (c.goal = .otherNationalPolicyGoal ∧ c.recognizedNationalPolicy = .negated) ∨
      c.contributesToGoal = .negated ∨
      c.hasFormulatedPolicyMeasure = .negated) ∧
    (((art9EvaluateModel.expected .directObjective c).policyDutySatisfied = .established ↔
      (art9EvaluateModel.expected .instrumentMediated c).policyDutySatisfied = .established) ↔
      ¬ (c.withinProcurementScope = .established ∧
         (c.goal ≠ .otherNationalPolicyGoal ∨ c.recognizedNationalPolicy = .established) ∧
         c.contributesToGoal = .established ∧
         c.hasFormulatedPolicyMeasure ≠ .established)) := by
  cases c with
  | mk g sc contrib rec meas =>
    cases g <;> cases sc <;> cases contrib <;> cases rec <;> cases meas <;> decide

/-- 第 9 条开放目标外部核定对照定理：对非明列目标 `otherNationalPolicyGoal`，即使范围、贡献与政策措施均已确立，
外部认定为否定或未核定时，两种读法的范围判定与政策功能满足结论仍相应保持否定或未核定；明列目标则不依赖外部认定。 -/
theorem art9_open_goal_requires_external_recognition :
    art9EvaluateModel.expected .directObjective
      ⟨.otherNationalPolicyGoal, .established, .established, .negated, .established⟩ = ⟨.negated, .negated⟩ ∧
    art9EvaluateModel.expected .instrumentMediated
      ⟨.otherNationalPolicyGoal, .established, .established, .negated, .established⟩ = ⟨.negated, .negated⟩ ∧
    art9EvaluateModel.expected .directObjective
      ⟨.otherNationalPolicyGoal, .established, .established, .undetermined, .established⟩ = ⟨.undetermined, .undetermined⟩ ∧
    art9EvaluateModel.expected .instrumentMediated
      ⟨.otherNationalPolicyGoal, .established, .established, .undetermined, .established⟩ = ⟨.undetermined, .undetermined⟩ ∧
    art9EvaluateModel.expected .directObjective
      ⟨.environmentalProtection, .established, .established, .negated, .established⟩ = ⟨.established, .established⟩ ∧
    art9EvaluateModel.expected .instrumentMediated
      ⟨.environmentalProtection, .established, .established, .negated, .established⟩ = ⟨.established, .established⟩ := by
  decide

/-- 第 9 条非空真分歧见证定理：对明列“保护环境”目标，采购活动实质有助于环保但尚无专门制定政策工具时，
直接目标读法与政策工具中介读法给出相反结论。 -/
theorem art9_policy_reading_disagree :
    Interpretation.DisagreeOn
      (fun c : Art9PolicyCase => c.withinProcurementScope = .established)
      (art9PolicyCandidate .directObjective).holds
      (art9PolicyCandidate .instrumentMediated).holds := by
  refine ⟨⟨.environmentalProtection, .established, .established, .established, .negated⟩,
    rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [art9PolicyCandidate, art9Evaluate, art9GoalRecognized, FactStatus.all, FactStatus.and]
  · simp [art9PolicyCandidate, art9Evaluate, art9GoalRecognized, FactStatus.all, FactStatus.and]

/-! ## 第 13 条：政府采购监督管理部门与其他有关部门两款分工 -/

/-- 第 13 条两款规定的行政监督管理主体，另以 `nonGovEntity` 检验非政府部门的法定边界。 -/
@[legal_model, legal_non_action] inductive Art13SupervisoryBody where
  | financeDepartment
  | otherRelevantGovDept
  | nonGovEntity
  deriving DecidableEq, Repr

attribute [legal_auxiliary "承接非各级人民政府部门的组织（如采购人、代理机构或社会组织），用于检验第13条法定行政监督主体边界。"]
  Art13SupervisoryBody.nonGovEntity

@[legal_model] def art13BodiesModel : LegalModel (List Art13SupervisoryBody) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 13, "1"⟩,
       "各级人民政府财政部门是负责政府采购监督管理的部门，依法履行对政府采购活动的监督管理职责。"⟩
      "第13条分两款确立各级人民政府财政部门为负责政府采购监督管理的专门部门，并由各级人民政府其他有关部门依法履行与政府采购活动有关的监督管理职责。"
      "两款均限于各级人民政府部门，且各自职责边界不同；具体审批、检查、审计与监察职权见第59至70条。"
      (supporting :=
        [.related
          ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 13, "2"⟩,
           "各级人民政府其他有关部门依法履行与政府采购活动有关的监督管理职责。"⟩
          "第13条第2款赋予各级人民政府其他有关部门与政府采购活动有关的法定监管职责。"]))
    [("各级人民政府财政部门", .financeDepartment),
     ("各级人民政府其他有关部门", .otherRelevantGovDept)]

@[legal_model] def art13BodiesMapping : LegalModel.EnumerationMapping art13BodiesModel :=
  art13BodiesModel.mapAtoms
    [("各级人民政府财政部门", .financeDepartment),
     ("各级人民政府其他有关部门", .otherRelevantGovDept)]

/-- 第 13 条行政监督管理权核验输入。 -/
@[legal_model] structure Art13SupervisionCase where
  body : Art13SupervisoryBody
  isProcurementActivity : FactStatus
  withinLawfulMandate : FactStatus
  deriving DecidableEq, Repr

/-- 第 13 条四字段非对称职权结论：
- `isDesignatedProcurementRegulator`：是否具备第 13 条第 1 款“负责政府采购监督管理的部门”法定身份（仅财政部门）；
- `mayExerciseGeneralProcurementSupervision`：能否依第 13 条第 1 款履行对政府采购活动的专门监督管理职责；
- `mayExerciseRelatedSupervision`：能否依第 13 条第 2 款依法履行与政府采购活动有关的监督管理职责；
- `hasArt13SupervisoryCompetence`：是否具有第 13 条任一款下的法定监督管理权限。 -/
@[legal_model] structure Art13Verdict where
  isDesignatedProcurementRegulator : FactStatus
  mayExerciseGeneralProcurementSupervision : FactStatus
  mayExerciseRelatedSupervision : FactStatus
  hasArt13SupervisoryCompetence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13Evaluate (c : Art13SupervisionCase) : Art13Verdict :=
  let lawfulProcurement := c.isProcurementActivity.and c.withinLawfulMandate
  let designated := FactStatus.ofBool (c.body == .financeDepartment)
  let generalSup :=
    match c.body with
    | .financeDepartment => lawfulProcurement
    | .otherRelevantGovDept | .nonGovEntity => .negated
  let relatedSup :=
    match c.body with
    | .otherRelevantGovDept => lawfulProcurement
    | .financeDepartment | .nonGovEntity => .negated
  { isDesignatedProcurementRegulator := designated
    mayExerciseGeneralProcurementSupervision := generalSup
    mayExerciseRelatedSupervision := relatedSup
    hasArt13SupervisoryCompetence := generalSup.or relatedSup }

@[legal_model] def art13EvaluateModel : LegalModel (Art13SupervisionCase → Art13Verdict) :=
  art13BodiesModel.withExpected art13Evaluate
    "财政部门专享第13条第1款政府采购专门监管部门身份与职责，其他有关部门依第2款仅在其法定职责内履行有关监管职责，非政府部门不享有第13条监管权。"
    "两款监督权均以“依法履行”及针对政府采购（或与之有关）活动为前提，未核定事实时保留未决；本模型不替代第67至69条具体部门分权。"

/-- 第 13 条全分支四字段充要刻画定理：锁定财政部门与其他有关部门的两款非对称分工、
未决三态保留以及非政府主体全面排除。 -/
theorem art13_supervision_full_characterization (c : Art13SupervisionCase) :
    ((art13Evaluate c).isDesignatedProcurementRegulator = .established ↔
      c.body = .financeDepartment) ∧
    ((art13Evaluate c).isDesignatedProcurementRegulator = .negated ↔
      c.body ≠ .financeDepartment) ∧
    ((art13Evaluate c).mayExerciseGeneralProcurementSupervision = .established ↔
      c.body = .financeDepartment ∧
      c.isProcurementActivity = .established ∧
      c.withinLawfulMandate = .established) ∧
    ((art13Evaluate c).mayExerciseGeneralProcurementSupervision = .negated ↔
      c.body ≠ .financeDepartment ∨
      c.isProcurementActivity = .negated ∨
      c.withinLawfulMandate = .negated) ∧
    ((art13Evaluate c).mayExerciseRelatedSupervision = .established ↔
      c.body = .otherRelevantGovDept ∧
      c.isProcurementActivity = .established ∧
      c.withinLawfulMandate = .established) ∧
    ((art13Evaluate c).mayExerciseRelatedSupervision = .negated ↔
      c.body ≠ .otherRelevantGovDept ∨
      c.isProcurementActivity = .negated ∨
      c.withinLawfulMandate = .negated) ∧
    ((art13Evaluate c).hasArt13SupervisoryCompetence = .established ↔
      (c.body = .financeDepartment ∨ c.body = .otherRelevantGovDept) ∧
      c.isProcurementActivity = .established ∧
      c.withinLawfulMandate = .established) ∧
    ((art13Evaluate c).hasArt13SupervisoryCompetence = .negated ↔
      c.body = .nonGovEntity ∨
      c.isProcurementActivity = .negated ∨
      c.withinLawfulMandate = .negated) := by
  cases c with
  | mk b act mand =>
    cases b <;> cases act <;> cases mand <;> decide

/-- 第 13 条专门监管与相关监管通道分离定理：财政部门与其他有关部门的两款监管输出严格互不混同，
防止两款职权列错位或互换。 -/
theorem art13_finance_vs_other_dept_distinct :
    (art13Evaluate ⟨.financeDepartment, .established, .established⟩).mayExerciseGeneralProcurementSupervision = .established ∧
    (art13Evaluate ⟨.financeDepartment, .established, .established⟩).mayExerciseRelatedSupervision = .negated ∧
    (art13Evaluate ⟨.otherRelevantGovDept, .established, .established⟩).isDesignatedProcurementRegulator = .negated ∧
    (art13Evaluate ⟨.otherRelevantGovDept, .established, .established⟩).mayExerciseGeneralProcurementSupervision = .negated ∧
    (art13Evaluate ⟨.otherRelevantGovDept, .established, .established⟩).mayExerciseRelatedSupervision = .established := by
  decide

/-! ## 第 14 条：政府采购当事人定义与“等”字开放范围双候选分歧 -/

/-- 第 14 条明列的三类政府采购当事人及“等”字未列名主体。 -/
@[legal_model, legal_non_action] inductive Art14PartyCategory where
  | purchaser
  | supplier
  | procurementAgency
  | otherUnenumeratedSubject
  deriving DecidableEq, Repr

attribute [legal_auxiliary "承接第14条“包括采购人、供应商和采购代理机构等”中未被具名的其他参与主体（如评审专家等），不闭合开放列举。"]
  Art14PartyCategory.otherUnenumeratedSubject

@[legal_model] def art14NamedPartiesModel : LegalModel (List Art14PartyCategory) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 14, "1"⟩,
       "政府采购当事人是指在政府采购活动中享有权利和承担义务的各类主体，包括采购人、供应商和采购代理机构等。"⟩
      "第14条以“在政府采购活动中享有权利和承担义务的各类主体”界定当事人属概念，并明列采购人、供应商和采购代理机构三类主体。"
      "三类明列主体的具体资格要件分别由第15、16至20、21至24条规定；“等”字是否涵盖未列名主体存在法学口径分歧。")
    [("采购人", .purchaser),
     ("供应商", .supplier),
     ("采购代理机构", .procurementAgency)]

@[legal_model] def art14NamedPartiesMapping : LegalModel.EnumerationMapping art14NamedPartiesModel :=
  art14NamedPartiesModel.mapAtoms
    [("采购人", .purchaser),
     ("供应商", .supplier),
     ("采购代理机构", .procurementAgency)]

/-- 第 14 条“包括采购人、供应商和采购代理机构等”的两种法学读法：
- `openDefinitional`（“等外等”开放属概念读法）：凡在政府采购活动中享有权利并承担义务的各类主体均可依第 14 条属概念构成当事人；
- `closedThreeParty`（“等内等”三类主体闭合读法）：结合第二章第 15–25 条及实施条例第 11–22 条仅规范采购人、采购代理机构与供应商的体系结构，当事人仅限于三类法定明列主体。 -/
@[legal_auxiliary "用于并列对照第14条“等外等”开放定义读法与“等内等”三类主体闭合读法的两种法学解释"]
inductive Art14ReadingMode where
  | openDefinitional
  | closedThreeParty
  deriving DecidableEq, Repr

/-- 第 14 条政府采购当事人资格核验输入。 -/
@[legal_model] structure Art14PartyCase where
  category : Art14PartyCategory
  inProcurementActivity : FactStatus
  enjoysRights : FactStatus
  bearsObligations : FactStatus
  deriving DecidableEq, Repr

/-- 第 14 条三字段三态结论：区分是否属三类明列主体、是否满足权利义务属概念要件及最终是否构成当事人。 -/
@[legal_model] structure Art14Verdict where
  isNamedCategory : FactStatus
  meetsDefinitionalElements : FactStatus
  qualifiesAsParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14Evaluate (mode : Art14ReadingMode) (c : Art14PartyCase) : Art14Verdict :=
  let named := FactStatus.ofBool (c.category != .otherUnenumeratedSubject)
  let definitional := FactStatus.all [c.inProcurementActivity, c.enjoysRights, c.bearsObligations]
  let qualifies :=
    match mode with
    | .openDefinitional => definitional
    | .closedThreeParty => named.and definitional
  { isNamedCategory := named
    meetsDefinitionalElements := definitional
    qualifiesAsParty := qualifies }

@[legal_model] def art14EvaluateModel : LegalModel (Art14ReadingMode → Art14PartyCase → Art14Verdict) :=
  art14NamedPartiesModel.withExpected art14Evaluate
    "三类明列主体须在政府采购活动中同时享有权利和承担义务方构成当事人；对“等”字涵盖的未列名主体，开放定义读法与三类闭合读法存在精确分歧。"
    "本模型核验第14条一般定义及“等”字开放边界；具体采购人、供应商和代理机构的法定条件仍由第15至24条独立核定。"

/-- 第 14 条双候选解释登记（均标为 `.unverified`）。 -/
@[legal_model] def art14PartyCandidate (mode : Art14ReadingMode) :
    Interpretation.Candidate Art14PartyCase where
  id := match mode with
    | .openDefinitional => "gov_procurement.art14.openDefinitional"
    | .closedThreeParty => "gov_procurement.art14.closedThreeParty"
  provisionId := "cn_05_032#14.1"
  methods := match mode with
    | .openDefinitional => [.literal]
    | .closedThreeParty => [.systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := match mode with
      | .openDefinitional => "《政府采购法》第14条“等外等”开放属概念读法（待法学复核）"
      | .closedThreeParty => "《政府采购法》第14条结合第二章第15至25条“等内等”三类主体读法（待法学复核）"
    scopeNote := "检验评审专家等未明列但享有权利并承担义务的参与主体是否属于第14条政府采购当事人"
  }
  status := .unverified
  applies := fun c => c.inProcurementActivity = .established
  holds := fun c => (art14Evaluate mode c).qualifiesAsParty = .established

@[legal_model] def art14CandidateModel :
    LegalModel (Art14ReadingMode → Interpretation.Candidate Art14PartyCase) :=
  art14EvaluateModel.withExpected art14PartyCandidate
    "将第14条“等外等”开放定义读法与“等内等”三类主体闭合读法并列登记为未核验候选解释。"
    "不预断“等”字外延，精确分歧域与见证留交法学复核。"

/-- 第 14 条全分支与精确分歧域刻画定理：完整刻画两读法下全部 3 个输出字段的三态条件，
并证明两读法在 `qualifiesAsParty = .established` 上一致，当且仅当不存在
“主体属未列名主体且在政府采购活动中同时享有权利并承担义务”的情形。 -/
theorem art14_full_characterization_and_exact_disagreement (c : Art14PartyCase) :
    ((art14Evaluate .openDefinitional c).isNamedCategory =
      FactStatus.ofBool (c.category != .otherUnenumeratedSubject)) ∧
    ((art14Evaluate .closedThreeParty c).isNamedCategory =
      FactStatus.ofBool (c.category != .otherUnenumeratedSubject)) ∧
    ((art14Evaluate .openDefinitional c).meetsDefinitionalElements = .established ↔
      c.inProcurementActivity = .established ∧
      c.enjoysRights = .established ∧
      c.bearsObligations = .established) ∧
    ((art14Evaluate .openDefinitional c).meetsDefinitionalElements = .negated ↔
      c.inProcurementActivity = .negated ∨
      c.enjoysRights = .negated ∨
      c.bearsObligations = .negated) ∧
    ((art14Evaluate .openDefinitional c).qualifiesAsParty =
      (art14Evaluate .openDefinitional c).meetsDefinitionalElements) ∧
    ((art14Evaluate .closedThreeParty c).qualifiesAsParty = .established ↔
      c.category ≠ .otherUnenumeratedSubject ∧
      c.inProcurementActivity = .established ∧
      c.enjoysRights = .established ∧
      c.bearsObligations = .established) ∧
    ((art14Evaluate .closedThreeParty c).qualifiesAsParty = .negated ↔
      c.category = .otherUnenumeratedSubject ∨
      c.inProcurementActivity = .negated ∨
      c.enjoysRights = .negated ∨
      c.bearsObligations = .negated) ∧
    (((art14Evaluate .openDefinitional c).qualifiesAsParty = .established ↔
      (art14Evaluate .closedThreeParty c).qualifiesAsParty = .established) ↔
      ¬ (c.category = .otherUnenumeratedSubject ∧
         c.inProcurementActivity = .established ∧
         c.enjoysRights = .established ∧
         c.bearsObligations = .established)) := by
  cases c with
  | mk cat act r o =>
    cases cat <;> cases act <;> cases r <;> cases o <;> decide

/-- 第 14 条非空真分歧见证定理：未明列主体在政府采购活动中享有权利并承担义务时，
“等外等”开放定义读法与“等内等”三类主体闭合读法给出相反结论。 -/
theorem art14_party_reading_disagree :
    Interpretation.DisagreeOn
      (fun c : Art14PartyCase => c.inProcurementActivity = .established)
      (art14PartyCandidate .openDefinitional).holds
      (art14PartyCandidate .closedThreeParty).holds := by
  refine ⟨⟨.otherUnenumeratedSubject, .established, .established, .established⟩,
    rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [art14PartyCandidate, art14Evaluate, FactStatus.all, FactStatus.and]
  · simp [art14PartyCandidate, art14Evaluate, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-! ## 第 39 条：单一来源采购行为准则（直连第 3 条四项原则与公平竞争原则张力） -/

/-- 第 39 条“遵循本法规定的原则”与第 3 条“公平竞争原则”之间的两种待法学复核读法：
- `allFourPrinciplesStrict`：严格按第 3 条列明全部四项原则合取核验（将公平竞争理解为不排斥潜在合法竞争或通过第 31 条事由及实施条例第 38 条公示予以落实）；
- `nonCompetitiveAdapted`：因单一来源采购依法系向唯一供应商采购、实质排除多供应商竞价，故第 39 条项下“本法规定的原则”适用于公开透明、公正、诚实信用三项原则，不以多主体现场公平竞争为谈判自身要件。 -/
@[legal_auxiliary "用于并列对照第39条“遵循本法规定的原则”在单一来源采购中是否包含第3条“公平竞争原则”的两种法学解释"]
inductive Art39ReadingMode where
  | allFourPrinciplesStrict
  | nonCompetitiveAdapted
  deriving DecidableEq, Repr

/-- 第 39 条单一来源采购实施核验输入：
将“本法规定的原则”拆分为第 3 条四项具体原则，并将“保证采购项目质量和双方商定合理价格”
拆分为质量保证、双方商定（排斥单方定价）与价格合理（排斥虚高合意定价）三项独立要件。 -/
@[legal_model] structure Art39SingleSourceCase where
  singleSourceAdopted : FactStatus
  openTransparencyMet : FactStatus
  fairCompetitionMet : FactStatus
  impartialityMet : FactStatus
  goodFaithMet : FactStatus
  projectQualityGuaranteed : FactStatus
  mutuallyAgreedByBothParties : FactStatus
  priceIsReasonable : FactStatus
  deriving DecidableEq, Repr

/-- 第 39 条四字段三态结论：
- `art39Applies`：是否因采取单一来源方式采购而触发第 39 条；
- `principlesSatisfied`：是否满足对应读法下的“本法规定的原则”；
- `qualityAndPriceBasisMet`：是否同时保证项目质量、经双方商定且价格合理；
- `singleSourceCompliant`：在采取单一来源方式前提下是否全面符合第 39 条行为准则。 -/
@[legal_model] structure Art39Verdict where
  art39Applies : FactStatus
  principlesSatisfied : FactStatus
  qualityAndPriceBasisMet : FactStatus
  singleSourceCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39Evaluate (mode : Art39ReadingMode) (c : Art39SingleSourceCase) : Art39Verdict :=
  let principles :=
    match mode with
    | .allFourPrinciplesStrict =>
        art3PrinciplesObserved c.openTransparencyMet c.fairCompetitionMet
          c.impartialityMet c.goodFaithMet
    | .nonCompetitiveAdapted =>
        FactStatus.all [c.openTransparencyMet, c.impartialityMet, c.goodFaithMet]
  let basis :=
    FactStatus.all
      [c.projectQualityGuaranteed, c.mutuallyAgreedByBothParties, c.priceIsReasonable]
  { art39Applies := c.singleSourceAdopted
    principlesSatisfied := principles
    qualityAndPriceBasisMet := basis
    singleSourceCompliant := FactStatus.all [c.singleSourceAdopted, principles, basis] }

@[legal_model] def art39EvaluateModel :
    LegalModel (Art39ReadingMode → Art39SingleSourceCase → Art39Verdict) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 39, "1"⟩,
     "采取单一来源方式采购的，采购人与供应商应当遵循本法规定的原则，在保证采购项目质量和双方商定合理价格的基础上进行采购。"⟩
    "第39条同时约束采购人与供应商双方，须遵循本法原则、保证项目质量并经双方商定合理价格；在单一来源无多供应商竞争情形下，“遵循本法规定的原则”与第3条“公平竞争原则”存在两读法分歧。"
    "第31条单一来源适用事由（含10%添购上限）由既有 MethodGrounds.soleSource 核验，实施条例第38条达公开招标标准时至少5个工作日公示由既有 Fulfil.solePublicityOK 核验；本模型专注第39条实施行为准则与原则衔接。"
    art39Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related
        ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 3, "1"⟩,
         "政府采购应当遵循公开透明原则、公平竞争原则、公正原则和诚实信用原则。"⟩
        "第3条界定“本法规定的原则”包含公开透明、公平竞争、公正和诚实信用四项原则。",
       .companion
        ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", .ordinary 38, "1"⟩,
         "达到公开招标数额标准，符合政府采购法第三十一条第一项规定情形，只能从唯一供应商处采购的，采购人应当将采购项目信息和唯一供应商名称在省级以上人民政府财政部门指定的媒体上公示，公示期不得少于5个工作日。"⟩
        "实施条例第38条通过达标唯一来源事前公示制度具体落实第39条下的公开透明与潜在竞争监督。"])
    (externalFacts :=
      ["是否采取单一来源方式、四项基本原则各自履行事实、项目质量保障事实、价格是否由双方商定且合理。"])

/-- 第 39 条双候选解释登记（均标为 `.unverified`）。 -/
@[legal_model] def art39PrinciplesCandidate (mode : Art39ReadingMode) :
    Interpretation.Candidate Art39SingleSourceCase where
  id := match mode with
    | .allFourPrinciplesStrict => "gov_procurement.art39.allFourPrinciplesStrict"
    | .nonCompetitiveAdapted => "gov_procurement.art39.nonCompetitiveAdapted"
  provisionId := "cn_05_032#39.1"
  methods := match mode with
    | .allFourPrinciplesStrict => [.literal]
    | .nonCompetitiveAdapted => [.systematic, .purposive]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := match mode with
      | .allFourPrinciplesStrict => "《政府采购法》第39条严格并入第3条全部四项原则读法（待法学复核）"
      | .nonCompetitiveAdapted => "《政府采购法》第39条单一来源非竞价场景适配三项原则读法（待法学复核）"
    scopeNote := "对照单一来源采购因无多供应商竞价致公平竞争要素缺失时第39条合规结论的差异"
  }
  status := .unverified
  applies := fun c => c.singleSourceAdopted = .established
  holds := fun c => (art39Evaluate mode c).singleSourceCompliant = .established

@[legal_model] def art39CandidateModel :
    LegalModel (Art39ReadingMode → Interpretation.Candidate Art39SingleSourceCase) :=
  art39EvaluateModel.withExpected art39PrinciplesCandidate
    "将第39条严格四原则读法与单一来源适配三原则读法并列登记为未核验候选解释。"
    "不预设任一口径为有权解释；保留单一来源与公平竞争原则的规范张力交法学复核。"

/-- 第 39 条 `qualityAndPriceBasisMet` 与 `principlesSatisfied` 独立全称刻画定理。 -/
theorem art39_components_full_characterization (c : Art39SingleSourceCase) :
    ((art39Evaluate .allFourPrinciplesStrict c).art39Applies = c.singleSourceAdopted) ∧
    ((art39Evaluate .nonCompetitiveAdapted c).art39Applies = c.singleSourceAdopted) ∧
    ((art39Evaluate .allFourPrinciplesStrict c).qualityAndPriceBasisMet = .established ↔
      c.projectQualityGuaranteed = .established ∧
      c.mutuallyAgreedByBothParties = .established ∧
      c.priceIsReasonable = .established) ∧
    ((art39Evaluate .allFourPrinciplesStrict c).qualityAndPriceBasisMet = .negated ↔
      c.projectQualityGuaranteed = .negated ∨
      c.mutuallyAgreedByBothParties = .negated ∨
      c.priceIsReasonable = .negated) ∧
    ((art39Evaluate .nonCompetitiveAdapted c).qualityAndPriceBasisMet =
      (art39Evaluate .allFourPrinciplesStrict c).qualityAndPriceBasisMet) ∧
    ((art39Evaluate .allFourPrinciplesStrict c).principlesSatisfied = .established ↔
      c.openTransparencyMet = .established ∧
      c.fairCompetitionMet = .established ∧
      c.impartialityMet = .established ∧
      c.goodFaithMet = .established) ∧
    ((art39Evaluate .allFourPrinciplesStrict c).principlesSatisfied = .negated ↔
      c.openTransparencyMet = .negated ∨
      c.fairCompetitionMet = .negated ∨
      c.impartialityMet = .negated ∨
      c.goodFaithMet = .negated) ∧
    ((art39Evaluate .nonCompetitiveAdapted c).principlesSatisfied = .established ↔
      c.openTransparencyMet = .established ∧
      c.impartialityMet = .established ∧
      c.goodFaithMet = .established) ∧
    ((art39Evaluate .nonCompetitiveAdapted c).principlesSatisfied = .negated ↔
      c.openTransparencyMet = .negated ∨
      c.impartialityMet = .negated ∨
      c.goodFaithMet = .negated) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [art39Evaluate, FactStatus.all, FactStatus.and_established, fs_and_est_iff]
  · simp [art39Evaluate, FactStatus.all, FactStatus.and_established, fs_and_neg_iff]
  · simp [art39Evaluate, art3PrinciplesObserved, FactStatus.all, FactStatus.and_established,
      fs_and_est_iff]
  · simp [art39Evaluate, art3PrinciplesObserved, FactStatus.all, FactStatus.and_established,
      fs_and_neg_iff]
  · simp [art39Evaluate, FactStatus.all, FactStatus.and_established, fs_and_est_iff]
  · simp [art39Evaluate, FactStatus.all, FactStatus.and_established, fs_and_neg_iff]

/-- 第 39 条全分支综合合规与精确分歧域刻画定理：对全部 8 项三态输入证明两种读法下
`singleSourceCompliant` 的成立与否定充要条件，并证明两读法结论一致，当且仅当不存在
“其余七项均已确立，唯独 `fairCompetitionMet ≠ .established`”的情形。 -/
theorem art39_compliant_full_and_exact_disagreement (c : Art39SingleSourceCase) :
    ((art39Evaluate .allFourPrinciplesStrict c).singleSourceCompliant = .established ↔
      c.singleSourceAdopted = .established ∧
      c.openTransparencyMet = .established ∧
      c.fairCompetitionMet = .established ∧
      c.impartialityMet = .established ∧
      c.goodFaithMet = .established ∧
      c.projectQualityGuaranteed = .established ∧
      c.mutuallyAgreedByBothParties = .established ∧
      c.priceIsReasonable = .established) ∧
    ((art39Evaluate .allFourPrinciplesStrict c).singleSourceCompliant = .negated ↔
      c.singleSourceAdopted = .negated ∨
      c.openTransparencyMet = .negated ∨
      c.fairCompetitionMet = .negated ∨
      c.impartialityMet = .negated ∨
      c.goodFaithMet = .negated ∨
      c.projectQualityGuaranteed = .negated ∨
      c.mutuallyAgreedByBothParties = .negated ∨
      c.priceIsReasonable = .negated) ∧
    ((art39Evaluate .nonCompetitiveAdapted c).singleSourceCompliant = .established ↔
      c.singleSourceAdopted = .established ∧
      c.openTransparencyMet = .established ∧
      c.impartialityMet = .established ∧
      c.goodFaithMet = .established ∧
      c.projectQualityGuaranteed = .established ∧
      c.mutuallyAgreedByBothParties = .established ∧
      c.priceIsReasonable = .established) ∧
    ((art39Evaluate .nonCompetitiveAdapted c).singleSourceCompliant = .negated ↔
      c.singleSourceAdopted = .negated ∨
      c.openTransparencyMet = .negated ∨
      c.impartialityMet = .negated ∨
      c.goodFaithMet = .negated ∨
      c.projectQualityGuaranteed = .negated ∨
      c.mutuallyAgreedByBothParties = .negated ∨
      c.priceIsReasonable = .negated) ∧
    (((art39Evaluate .allFourPrinciplesStrict c).singleSourceCompliant = .established ↔
      (art39Evaluate .nonCompetitiveAdapted c).singleSourceCompliant = .established) ↔
      ¬ (c.singleSourceAdopted = .established ∧
         c.openTransparencyMet = .established ∧
         c.impartialityMet = .established ∧
         c.goodFaithMet = .established ∧
         c.projectQualityGuaranteed = .established ∧
         c.mutuallyAgreedByBothParties = .established ∧
         c.priceIsReasonable = .established ∧
         c.fairCompetitionMet ≠ .established)) := by
  have h1 : (art39Evaluate .allFourPrinciplesStrict c).singleSourceCompliant = .established ↔
      c.singleSourceAdopted = .established ∧
      c.openTransparencyMet = .established ∧
      c.fairCompetitionMet = .established ∧
      c.impartialityMet = .established ∧
      c.goodFaithMet = .established ∧
      c.projectQualityGuaranteed = .established ∧
      c.mutuallyAgreedByBothParties = .established ∧
      c.priceIsReasonable = .established := by
    simp [art39Evaluate, art3PrinciplesObserved, FactStatus.all, FactStatus.and_established,
      fs_and_est_iff, and_assoc]
  have h2 : (art39Evaluate .allFourPrinciplesStrict c).singleSourceCompliant = .negated ↔
      c.singleSourceAdopted = .negated ∨
      c.openTransparencyMet = .negated ∨
      c.fairCompetitionMet = .negated ∨
      c.impartialityMet = .negated ∨
      c.goodFaithMet = .negated ∨
      c.projectQualityGuaranteed = .negated ∨
      c.mutuallyAgreedByBothParties = .negated ∨
      c.priceIsReasonable = .negated := by
    simp [art39Evaluate, art3PrinciplesObserved, FactStatus.all, FactStatus.and_established,
      fs_and_neg_iff, or_assoc]
  have h3 : (art39Evaluate .nonCompetitiveAdapted c).singleSourceCompliant = .established ↔
      c.singleSourceAdopted = .established ∧
      c.openTransparencyMet = .established ∧
      c.impartialityMet = .established ∧
      c.goodFaithMet = .established ∧
      c.projectQualityGuaranteed = .established ∧
      c.mutuallyAgreedByBothParties = .established ∧
      c.priceIsReasonable = .established := by
    simp [art39Evaluate, FactStatus.all, FactStatus.and_established, fs_and_est_iff, and_assoc]
  have h4 : (art39Evaluate .nonCompetitiveAdapted c).singleSourceCompliant = .negated ↔
      c.singleSourceAdopted = .negated ∨
      c.openTransparencyMet = .negated ∨
      c.impartialityMet = .negated ∨
      c.goodFaithMet = .negated ∨
      c.projectQualityGuaranteed = .negated ∨
      c.mutuallyAgreedByBothParties = .negated ∨
      c.priceIsReasonable = .negated := by
    simp [art39Evaluate, FactStatus.all, FactStatus.and_established, fs_and_neg_iff, or_assoc]
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h1, h3]
  constructor
  · intro heq ⟨hss, ho, hi, hg, hq, hm, hp, hne⟩
    have := heq.mpr ⟨hss, ho, hi, hg, hq, hm, hp⟩
    exact hne this.2.2.1
  · intro hnot
    constructor
    · rintro ⟨hss, ho, _, hi, hg, hq, hm, hp⟩
      exact ⟨hss, ho, hi, hg, hq, hm, hp⟩
    · rintro ⟨hss, ho, hi, hg, hq, hm, hp⟩
      have hf : c.fairCompetitionMet = .established := by
        cases hfc : c.fairCompetitionMet
        · rfl
        · exact absurd ⟨hss, ho, hi, hg, hq, hm, hp, by simp [hfc]⟩ hnot
        · exact absurd ⟨hss, ho, hi, hg, hq, hm, hp, by simp [hfc]⟩ hnot
      exact ⟨hss, ho, hf, hi, hg, hq, hm, hp⟩

/-- 第 39 条非空真分歧见证定理：在单一来源采购满足公开透明、公正、诚实信用、质量保证、
双方商定与合理价格但不存在多供应商公平竞争时，严格四原则读法与适配三原则读法给出相反结论。 -/
theorem art39_principles_reading_disagree :
    Interpretation.DisagreeOn
      (fun c : Art39SingleSourceCase => c.singleSourceAdopted = .established)
      (art39PrinciplesCandidate .allFourPrinciplesStrict).holds
      (art39PrinciplesCandidate .nonCompetitiveAdapted).holds := by
  refine ⟨⟨.established, .established, .negated, .established, .established,
      .established, .established, .established⟩,
    rfl, Or.inr ⟨?_, ?_⟩⟩
  · simp [art39PrinciplesCandidate, art39Evaluate, FactStatus.all, FactStatus.and]
  · simp [art39PrinciplesCandidate, art39Evaluate, art3PrinciplesObserved, FactStatus.all, FactStatus.and]

/-! ## 第 87 条：国务院规定实施步骤和办法专属授权与实施条例公历空窗期 -/

/-- 第 87 条制定主体枚举：仅国务院获专属授权，财政部等部门规章制定机关、地方政府及其他主体均不具本条授权身份。 -/
@[legal_model, legal_non_action] inductive Art87RulemakingBody where
  | stateCouncil
  | mofOrDepartment
  | localGovernment
  | otherBody
  deriving DecidableEq, Repr

attribute [legal_auxiliary "承接国务院财政部门等部委，用于区分第87条专属于国务院的实施步骤和办法制定权与部门规章权限。"]
  Art87RulemakingBody.mofOrDepartment
attribute [legal_auxiliary "承接地方各级人民政府，用于检验第87条排斥地方政府代行全国实施办法制定权。"]
  Art87RulemakingBody.localGovernment
attribute [legal_auxiliary "承接其他非授权主体，用于检验第87条授权主体排他边界。"]
  Art87RulemakingBody.otherBody

@[legal_model] def art87AuthorizedOrganModel : LegalModel (List Art87RulemakingBody) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 87, "1"⟩,
       "本法实施的具体步骤和办法由国务院规定。"⟩
      "第87条将制定本法实施具体步骤和办法的立法授权专属赋予国务院。"
      "本条不否认财政部等部门依据其他条款或实施条例制定配套部门规章的职权，但部门与地方规范不得冒充第87条国务院实施步骤和办法。")
    [("国务院", .stateCouncil)]

@[legal_model] def art87AuthorizedOrganMapping :
    LegalModel.EnumerationMapping art87AuthorizedOrganModel :=
  art87AuthorizedOrganModel.mapAtoms [("国务院", .stateCouncil)]

@[legal_model, legal_organization_use] def art87AuthorizedOrganRefs :
    OrganizationReferences art87AuthorizedOrganMapping :=
  art87AuthorizedOrganMapping.uniformOrgId stateCouncilOrgId

/-- 第 87 条明列的两类授权事项（具体步骤、办法）及超出授权范围的其他事项。 -/
@[legal_model, legal_non_action] inductive Art87DelegatedMatter where
  | concreteImplementationSteps
  | concreteImplementationMeasures
  | unrelatedMatter
  deriving DecidableEq, Repr

attribute [legal_auxiliary "承接超出本法实施具体步骤和办法范围的其他事项，用于检验第87条授权事项边界。"]
  Art87DelegatedMatter.unrelatedMatter

@[legal_model] def art87DelegatedMattersModel : LegalModel (List Art87DelegatedMatter) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 87, "1"⟩,
       "本法实施的具体步骤和办法由国务院规定。"⟩
      "第87条授权事项涵盖本法实施的“具体步骤”与“办法”两项。"
      "超出本法实施范围或抵触上位法的事项不在第87条授权之内。")
    [("具体步骤", .concreteImplementationSteps),
     ("办法", .concreteImplementationMeasures)]

@[legal_model] def art87DelegatedMattersMapping :
    LegalModel.EnumerationMapping art87DelegatedMattersModel :=
  art87DelegatedMattersModel.mapAtoms
    [("具体步骤", .concreteImplementationSteps),
     ("办法", .concreteImplementationMeasures)]

/-- 第 87 条授权立法有效性核验输入。 -/
@[legal_model] structure Art87DelegationCase where
  issuer : Art87RulemakingBody
  matter : Art87DelegatedMatter
  withinStatutoryScope : FactStatus
  lawfullyPromulgated : FactStatus
  deriving DecidableEq, Repr

/-- 第 87 条三字段三态结论：
- `issuerAuthorized`：制定机关是否为国务院；
- `matterWithinDelegation`：规范事项是否属于本法实施的具体步骤或办法；
- `art87DelegationValid`：综合主体、事项、不抵触上位法与依法公布四要件的授权效力判定。 -/
@[legal_model] structure Art87Verdict where
  issuerAuthorized : FactStatus
  matterWithinDelegation : FactStatus
  art87DelegationValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87Evaluate (c : Art87DelegationCase) : Art87Verdict :=
  let auth := FactStatus.ofBool (c.issuer == .stateCouncil)
  let inMat := FactStatus.ofBool (c.matter != .unrelatedMatter)
  { issuerAuthorized := auth
    matterWithinDelegation := inMat
    art87DelegationValid := FactStatus.all [auth, inMat, c.withinStatutoryScope, c.lawfullyPromulgated] }

@[legal_model] def art87EvaluateModel : LegalModel (Art87DelegationCase → Art87Verdict) :=
  art87AuthorizedOrganModel.withExpected art87Evaluate
    "仅国务院就本法实施的具体步骤或办法且在不超出法律授权、依法公布的前提下构成第87条有效授权立法。"
    "财政部等部委规章与地方性法规不属第87条国务院授权范围；是否抵触上位法与是否依法公布由外部核定。"

/-- 第 87 条授权主体与事项全分支三字段充要刻画定理。 -/
theorem art87_delegation_full_characterization (c : Art87DelegationCase) :
    ((art87Evaluate c).issuerAuthorized = .established ↔ c.issuer = .stateCouncil) ∧
    ((art87Evaluate c).issuerAuthorized = .negated ↔ c.issuer ≠ .stateCouncil) ∧
    ((art87Evaluate c).matterWithinDelegation = .established ↔ c.matter ≠ .unrelatedMatter) ∧
    ((art87Evaluate c).matterWithinDelegation = .negated ↔ c.matter = .unrelatedMatter) ∧
    ((art87Evaluate c).art87DelegationValid = .established ↔
      c.issuer = .stateCouncil ∧
      c.matter ≠ .unrelatedMatter ∧
      c.withinStatutoryScope = .established ∧
      c.lawfullyPromulgated = .established) ∧
    ((art87Evaluate c).art87DelegationValid = .negated ↔
      c.issuer ≠ .stateCouncil ∨
      c.matter = .unrelatedMatter ∨
      c.withinStatutoryScope = .negated ∨
      c.lawfullyPromulgated = .negated) := by
  cases c with
  | mk iss mat sc prom =>
    cases iss <;> cases mat <;> cases sc <;> cases prom <;> decide

/-- 《政府采购法》第 88 条规定的施行日（2003 年 1 月 1 日）。 -/
@[legal_model] def gplEffectiveYmd : Ymd := ⟨2003, 1, 1⟩

/-- 国务院依第 87 条制定的《政府采购法实施条例》（国务院令第 658 号）第 79 条规定的施行日（2015 年 3 月 1 日）。 -/
@[legal_model] def gprEffectiveYmd : Ymd := ⟨2015, 3, 1⟩

/-- 第 87 条授权实施条例公历时间窗口三字段三态结论（非法公历日期一律失败关闭返回 `.undetermined`）。 -/
@[legal_model] structure Art87TemporalVerdict where
  gplInForce : FactStatus
  gprInForce : FactStatus
  inPreRegulationStatutoryGap : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art87TemporalWindowOn (queryDate : Ymd) : Art87TemporalVerdict :=
  if !queryDate.valid then
    { gplInForce := .undetermined
      gprInForce := .undetermined
      inPreRegulationStatutoryGap := .undetermined }
  else
    let gpl := FactStatus.ofBool (gplEffectiveYmd.le queryDate)
    let gpr := FactStatus.ofBool (gprEffectiveYmd.le queryDate)
    { gplInForce := gpl
      gprInForce := gpr
      inPreRegulationStatutoryGap := gpl.and gpr.not }

@[legal_model] def art87TemporalWindowModel : LegalModel (Ymd → Art87TemporalVerdict) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 87, "1"⟩,
     "本法实施的具体步骤和办法由国务院规定。"⟩
    "以精确公历 Ymd 刻画《政府采购法》施行（2003-01-01）至国务院依第87条制定的《政府采购法实施条例》施行（2015-03-01）之间历时 4,442 日的实施条例空窗期，并对非法公历日期失败关闭返回未决。"
    "本时间窗口仅刻画全国统一施行日期边界；2003–2015 年间财政部等部门规章（如原18号令、19号令、20号令）的局部衔接另行核查。"
    art87TemporalWindowOn
    (methods := [.literal, .systematic])
    (supporting :=
      [.related
        ⟨⟨.registered "cn_05_032", "2014-08-31", .ordinary 88, "1"⟩,
         "本法自2003年1月1日起施行。"⟩
        "第88条确定《政府采购法》施行起点为2003年1月1日。",
       .companion
        ⟨⟨.pending "procurement-gpr" "中华人民共和国政府采购法实施条例", "2015-03-01", .ordinary 79, "1"⟩,
         "本条例自2015年3月1日起施行。"⟩
        "国务院依第87条制定的实施条例自2015年3月1日起施行。"])
    (externalFacts := ["待核查政府采购行为或争议发生的实际公历日期。"])

/-- 第 87 条公历时间窗口全称三态刻画定理：对任意公历输入 `d : Ymd`，同时刻画三个输出字段的
`.established`、`.negated` 与 `.undetermined` 充要条件。 -/
theorem art87_temporal_window_full_characterization (d : Ymd) :
    ((art87TemporalWindowOn d).gplInForce = .established ↔
      d.valid = true ∧ gplEffectiveYmd.le d = true) ∧
    ((art87TemporalWindowOn d).gplInForce = .negated ↔
      d.valid = true ∧ gplEffectiveYmd.le d = false) ∧
    ((art87TemporalWindowOn d).gplInForce = .undetermined ↔ d.valid = false) ∧
    ((art87TemporalWindowOn d).gprInForce = .established ↔
      d.valid = true ∧ gprEffectiveYmd.le d = true) ∧
    ((art87TemporalWindowOn d).gprInForce = .negated ↔
      d.valid = true ∧ gprEffectiveYmd.le d = false) ∧
    ((art87TemporalWindowOn d).gprInForce = .undetermined ↔ d.valid = false) ∧
    ((art87TemporalWindowOn d).inPreRegulationStatutoryGap = .established ↔
      d.valid = true ∧ gplEffectiveYmd.le d = true ∧ gprEffectiveYmd.le d = false) ∧
    ((art87TemporalWindowOn d).inPreRegulationStatutoryGap = .negated ↔
      d.valid = true ∧ (gplEffectiveYmd.le d = false ∨ gprEffectiveYmd.le d = true)) ∧
    ((art87TemporalWindowOn d).inPreRegulationStatutoryGap = .undetermined ↔
      d.valid = false) := by
  unfold art87TemporalWindowOn
  cases d.valid <;> cases gplEffectiveYmd.le d <;> cases gprEffectiveYmd.le d <;> decide

/-- 第 87 条实施条例 4,442 日精确公历空窗期与非法闰日失败关闭定理。 -/
theorem art87_pre_regulation_gap_exact_days_and_boundaries :
    gprEffectiveYmd.toOrdinal - gplEffectiveYmd.toOrdinal = 4442 ∧
    art87TemporalWindowOn ⟨2002, 12, 31⟩ = ⟨.negated, .negated, .negated⟩ ∧
    art87TemporalWindowOn ⟨2003, 1, 1⟩ = ⟨.established, .negated, .established⟩ ∧
    art87TemporalWindowOn ⟨2015, 2, 28⟩ = ⟨.established, .negated, .established⟩ ∧
    art87TemporalWindowOn ⟨2015, 3, 1⟩ = ⟨.established, .established, .negated⟩ ∧
    art87TemporalWindowOn ⟨2015, 2, 29⟩ = ⟨.undetermined, .undetermined, .undetermined⟩ := by
  decide

/-! ## 跨条结构联动定理（第 3↔39 条、第 13↔14 条、第 87↔9 条） -/

/-- 跨条定理一（第 3 条 ↔ 第 39 条）：当采取单一来源采购且第 3 条全部四项原则均已满足、
质量保证与双方商定合理价格亦成立时，第 3 条合规且第 39 条两种读法完全一致成立；
而一旦公平竞争原则否定且其余要件满足，第 3 条触发违规、第 39 条两读法即发生分化。 -/
theorem cross_art3_art39_alignment_and_divergence (fairComp : FactStatus) :
    let c3 : Art3ComplianceCase := ⟨.established, .established, fairComp, .established, .established⟩
    let c39 : Art39SingleSourceCase :=
      ⟨.established, .established, fairComp, .established, .established,
       .established, .established, .established⟩
    (art3Evaluate c3).allPrinciplesComplied =
      (art3Evaluate c3).art3DutyApplies.and
        (art3Evaluate c3).allPrinciplesComplied ∧
    (art3Evaluate c3).allPrinciplesComplied =
      (art39Evaluate .allFourPrinciplesStrict c39).singleSourceCompliant ∧
    (art39Evaluate .nonCompetitiveAdapted c39).singleSourceCompliant = .established ∧
    (fairComp = .negated →
      (art3Evaluate c3).violatesArt3Duty = .established ∧
      (art39Evaluate .allFourPrinciplesStrict c39).singleSourceCompliant = .negated ∧
      (art39Evaluate .nonCompetitiveAdapted c39).singleSourceCompliant = .established) := by
  cases fairComp <;> decide

/-- 跨条定理二（第 13 条 ↔ 第 14 条）：采购当事人（如非政府主体的供应商或社会代理机构）
即使完全符合第 14 条当事人资格要件，亦不得行使第 13 条专属各级人民政府财政部门及其他有关部门的行政监督管理职权。 -/
theorem cross_art13_art14_party_cannot_exercise_gov_supervision
    (cat : Art14PartyCategory) (hcat : cat ≠ .otherUnenumeratedSubject)
    (act mand : FactStatus) :
    (art14Evaluate .openDefinitional ⟨cat, .established, .established, .established⟩).qualifiesAsParty = .established ∧
    (art14Evaluate .closedThreeParty ⟨cat, .established, .established, .established⟩).qualifiesAsParty = .established ∧
    (art13Evaluate ⟨.nonGovEntity, act, mand⟩).hasArt13SupervisoryCompetence = .negated := by
  cases cat <;> cases act <;> cases mand <;> simp_all [art14Evaluate, art13Evaluate] <;> decide

/-- 跨条定理三（第 87 条 ↔ 第 9 条）：在 2014 年 8 月 31 日《政府采购法》修正当日，
国务院依第 87 条制定的实施条例尚未施行（仍处于 4,442 日空窗期内，实施条例第 6 条的
`instrumentMediated` 候选尚未生效），而第 9 条 `directObjective` 候选已生效且满足明列目标时两读法给出相反结论。 -/
theorem cross_art87_art9_2014_amendment_window :
    (art87TemporalWindowOn ⟨2014, 8, 31⟩).inPreRegulationStatutoryGap = .established ∧
    (art9PolicyCandidate .directObjective).basis.activeOn 20140831 = true ∧
    (art9PolicyCandidate .instrumentMediated).basis.activeOn 20140831 = false ∧
    (art9Evaluate .directObjective ⟨.promoteSmeDevelopment, .established, .established, .established, .negated⟩).policyDutySatisfied = .established ∧
    (art9Evaluate .instrumentMediated ⟨.promoteSmeDevelopment, .established, .established, .established, .negated⟩).policyDutySatisfied = .negated := by
  decide

/-! ## 匿名边界回归 -/

example :
    (art1Evaluate ⟨.established, .established, .undetermined, .established, .established⟩).allFiveObjectivesAligned = .undetermined ∧
    (art1Evaluate ⟨.established, .established, .undetermined, .established, .established⟩).conflictsWithStatutoryPurpose = .undetermined ∧
    (art3Evaluate ⟨.negated, .negated, .negated, .negated, .negated⟩).violatesArt3Duty = .negated ∧
    (art13Evaluate ⟨.financeDepartment, .established, .undetermined⟩).mayExerciseGeneralProcurementSupervision = .undetermined ∧
    (art87Evaluate ⟨.mofOrDepartment, .concreteImplementationMeasures, .established, .established⟩).art87DelegationValid = .negated := by
  decide

end CnLaw.Semantics.Economic.GovernmentProcurementCompletion.GeneralPrinciplesAndOversight
