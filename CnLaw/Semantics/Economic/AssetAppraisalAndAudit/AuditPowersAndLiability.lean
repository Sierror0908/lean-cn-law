import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Economic.Audit.Organization
import CnLaw.Semantics.Economic.Audit.Procedure
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditInstitutions

/-!
# 《中华人民共和国审计法》权限衔接、决定监督、法律责任体系与附则
2021-10-23 修正，2022-01-01 施行。全国目录编号 `cn_05_021`；
复用 `auditFamily`、`Audit.Procedure.remedy` 与 `AuditInstitutions`；
条文逐字核对自固定官方镜像 `法律/审计法`（`lexifina/china-law@8cfb75cfc5`）。

## 模块范围与关键形式化证明（第 39–41、46、48–50、52、54–60 条）
- **第 39 条（两步规范冲突提请程序）**：发现上级主管机关、单位财政财务规定与法律行政法规相抵触，必先建议有关主管机关纠正；仅在对方不予纠正时方可提请有权机关依法处理，不得越级跳过第一步；
- **第 40–41 条**：审计结果通报与向社会公布（受五类保密客体与法律法规/国务院规定硬约束）、向七类明列协助机关及兜底机关提请协助与依法配合义务；
- **线索 `07b254a5983e` 跨条文对照证明（第 37 条第 1 款 vs 第 47 条 vs 第 41 条）**：证出非被审计单位的第三方（“有关单位和个人”）负有第 37 条第 1 款协助作证义务，但其拒绝配合不触发第 47 条仅面向“被审计单位”的审计机关直接责令改正与警告权限，审计机关可依第 41 条提请公安等有关机关协助处理（属立法权限配置留白，非本法内部逻辑矛盾）；
- **第 46 条**：上级审计机关对违法下级审计决定的层级纠错（责成变更撤销 / 必要时直接变更撤销）；
- **第 48–50 条与线索 `3951ed5c411f` 跨条文不对称证明**：
  - 第 48 条：转移隐匿毁损资料/资产的处分建议或移送监察/主管机关与书面告知反馈；
  - 第 49 条：违反预算/财政收支的五类处理措施枚举（**不含行政处罚授权**）；
  - 第 50 条：违反财务收支适用第 49 条处理措施**并可以依法给予处罚**；
  - 衔接既有 `Audit.Procedure.remedy`（第 53 条），显性证出财政收支（仅处理措施、救济走本级政府最终裁决）与财务收支（处理措施叠加行政处罚、救济走行政复议或行政诉讼）的结构分流；
- **第 52、54–57 条**：审计整改三层闭环（被审计单位整改报告公开、政府督促与审计跟踪检查、领导干部考核参考及拒不整改/弄虚作假追责）、财政财务违规移送处分与书面告知、构罪追刑、报复陷害审计人员追责、审计人员滥用职权或泄露五类秘密追责；
- **第 58–60 条**：领导干部经济责任审计与自然资源资产离任审计、中央军委军队武警审计规定与军地联合审计协作、以及第 60 条保留原 1995-01-01 施行日及废止 1988 年《审计条例》条文与 2021 修正版 2022-01-01 施行日的精确界分。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditPowersAndLiability

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Economic.Audit
open CnLaw.Semantics.Economic.Audit.Procedure
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditInstitutions

@[legal_auxiliary "三值析取成立的等价刻画"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价刻画"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 39 条：规范冲突两步处理程序（先建议纠正，不予纠正再提请有权机关） -/

@[legal_model] structure Art39NormConflictResult where
  mustRecommendCorrection : FactStatus
  mustEscalateToCompetentOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39NormativeConflictProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → Art39NormConflictResult) :=
  ⟨{ source := auditFamily.source .amended2021 39 "1"
        "审计机关认为被审计单位所执行的上级主管机关、单位有关财政收支、财务收支的规定与法律、行政法规相抵触的，应当建议有关主管机关、单位纠正；有关主管机关、单位不予纠正的，审计机关应当提请有权处理的机关、单位依法处理。"
     methods := [.literal]
     conclusion := "发现下位规定与法律、行政法规相抵触时，审计机关必先建议有关主管机关纠正；仅在对方不予纠正成立时，才触发向有权处理机关提请依法处理的第二步义务。"
     scopeNote := "审计机关本身无权直接撤销或宣布其他行政主管机关的规范性文件无效。"
     externalFacts := ["审计机关主体、认定上级主管机关财政财务规定与法律行政法规相抵触、有关主管机关是否不予纠正。"] },
   fun isAuditOrgan conflictIdentified refusedToCorrect =>
     let step1 := gated isAuditOrgan conflictIdentified
     ⟨step1, step1.and refusedToCorrect⟩⟩

theorem art39_two_step_escalation_iff (c r : FactStatus) :
    ((art39NormativeConflictProcedure.expected .established c r).mustRecommendCorrection =
        .established ↔ c = .established) ∧
    ((art39NormativeConflictProcedure.expected .established c r).mustEscalateToCompetentOrgan =
        .established ↔ c = .established ∧ r = .established) := by
  constructor
  · cases c <;> simp [art39NormativeConflictProcedure, gated]
  · cases c <;> cases r <;> simp [art39NormativeConflictProcedure, gated, FactStatus.and]

theorem art39_cannot_skip_first_step :
    (art39NormativeConflictProcedure.expected .established .established .negated).mustRecommendCorrection =
      .established ∧
    (art39NormativeConflictProcedure.expected .established .established .negated).mustEscalateToCompetentOrgan =
      .negated := ⟨rfl, rfl⟩

/-! ## 第 40–41 条：审计结果公开保密约束、七类协助机关与第三方拒绝协作边界（线索 `07b254a5983e`） -/

@[legal_model] def art40ResultDisclosureLawful :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 40 "2"
        "审计机关通报或者公布审计结果，应当保守国家秘密、工作秘密、商业秘密、个人隐私和个人信息，遵守法律、行政法规和国务院的有关规定。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 40 "1"
         "审计机关可以向政府有关部门通报或者向社会公布审计结果。",
        .relatedProvision, "第 40 条第 1 款通报或公开审计结果的许可权。"⟩,
       ⟨protectedInfoKinds.reading.source, .relatedProvision,
         "第 16 条界定五类受保护秘密与信息客体。"⟩]
     conclusion := "通报或向社会公布审计结果须同时保守五类受保护秘密与信息，并遵守法律、行政法规和国务院有关规定，缺一不可。"
     scopeNote := "第 1 款为“可以”之裁量权，第 2 款为公开时的强制底线约束。"
     externalFacts := ["审计机关拟通报或公开结果、已保守五类秘密和信息、遵守法律与行政法规、遵守国务院有关规定。"] },
   fun isDisclosing preservesAllFiveSecrets followsLawAndAdminReg followsStateCouncilRules =>
     gated isDisclosing (allEstablished
       [preservesAllFiveSecrets, followsLawAndAdminReg, followsStateCouncilRules])⟩

theorem art40_disclosure_iff (d s l sc : FactStatus) :
    art40ResultDisclosureLawful.expected d s l sc = .established ↔
      d = .established ∧ s = .established ∧ l = .established ∧ sc = .established := by
  cases d <;>
    simp [art40ResultDisclosureLawful, gated, allEstablished, FactStatus.and_eq_established_iff]

/-- 第 41 条明列的七类可提请协助的国家机关（原文另带“等机关”开放表述）。 -/
@[legal_model, legal_non_action] inductive AssistingOrgan where
  | publicSecurity
  | finance
  | naturalResources
  | ecologyAndEnvironment
  | customs
  | taxation
  | marketRegulation
  deriving DecidableEq, Repr

@[legal_model] def assistingOrgans : LegalModel (List AssistingOrgan) :=
  ⟨{ source := auditFamily.source .amended2021 41 "1"
        "审计机关履行审计监督职责，可以提请公安、财政、自然资源、生态环境、海关、税务、市场监督管理等机关予以协助。有关机关应当依法予以配合。"
     methods := [.literal]
     conclusion := "第 41 条明列公安、财政、自然资源、生态环境、海关、税务、市场监督管理七类协助机关，并保留“等机关”开放表述。"
     scopeNote := "“等机关”不自动赋予未列明机关超出其法定职权的强制力，须结合个案法定职责外部核实。" },
   [.publicSecurity, .finance, .naturalResources, .ecologyAndEnvironment,
    .customs, .taxation, .marketRegulation]⟩

@[legal_model] def assistingOrganTerms : LegalModel.EnumerationMapping assistingOrgans :=
  { entries := [
      ("公安", [.publicSecurity]),
      ("财政", [.finance]),
      ("自然资源", [.naturalResources]),
      ("生态环境", [.ecologyAndEnvironment]),
      ("海关", [.customs]),
      ("税务", [.taxation]),
      ("市场监督管理", [.marketRegulation])
    ] }

@[legal_model] def art41AssistanceCooperationDuty :
    LegalModel (FactStatus → Option AssistingOrgan → FactStatus → FactStatus) :=
  ⟨{ source := assistingOrgans.reading.source
     methods := [.literal]
     conclusion := "审计机关履行职责并向明列协助机关（或其他依法负有配合职责的有关机关）提请协助时，有关机关负有依法配合义务。"
     scopeNote := "仅核对提请协助与依法配合义务触发条件。"
     externalFacts := ["审计机关依法履职、受请机关类别、实际提请协助事实。"] },
   fun inAuditDuty organ requested =>
     let organOk := match organ with
       | none => FactStatus.undetermined
       | some o => FactStatus.ofBool (decide (o ∈ assistingOrgans.expected))
     gated inAuditDuty (organOk.and requested)⟩

theorem art41_cooperation_duty_iff (o : AssistingOrgan) (d r : FactStatus) :
    art41AssistanceCooperationDuty.expected d (some o) r = .established ↔
      d = .established ∧ r = .established := by
  cases o <;> cases d <;> cases r <;> decide

/-- 线索 `07b254a5983e` 跨条文对照模型（第 37 条第 1 款 vs 第 47 条 vs 第 41 条）：
区分被审计单位与非被审计单位第三方（如银行、供应商等“有关单位和个人”）在拒绝协助调查时的法定后果轨道。 -/
@[legal_model] structure ThirdPartyRefusalAnalysis where
  art37AssistanceDutyApplies : FactStatus
  art47DirectAuditSanctionApplies : FactStatus
  art41InterAgencyAssistanceAvailable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37vs47ThirdPartyAsymmetry :
    LegalModel (FactStatus → FactStatus → FactStatus → ThirdPartyRefusalAnalysis) :=
  ⟨{ source := auditFamily.source .amended2021 37 "1"
        "审计机关进行审计时，有权就审计事项的有关问题向有关单位和个人进行调查，并取得有关证明材料。有关单位和个人应当支持、协助审计机关工作，如实向审计机关反映情况，提供有关证明材料。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 47 "1"
         "被审计单位违反本法规定，拒绝、拖延提供与审计事项有关的资料的，或者提供的资料不真实、不完整的，或者拒绝、阻碍检查、调查、核实有关情况的，由审计机关责令改正，可以通报批评，给予警告；拒不改正的，依法追究法律责任。",
        .relatedProvision, "第 47 条直接制裁主体严格限于“被审计单位”。"⟩,
       ⟨assistingOrgans.reading.source, .relatedProvision,
         "第 41 条提供提请公安、税务、市场监管等有关机关协助的制度出口。"⟩]
     conclusion := "非被审计单位第三方负有第 37 条第 1 款支持协助与如实提供证明材料义务，但拒绝履行时不触发第 47 条仅面向被审计单位的审计机关直接处罚；审计机关可通过第 41 条提请公安等机关依法协助处理。"
     scopeNote := "此为主体权限分工留白（审计机关不对非被审计第三方直接行使行政处罚权，需联动公安等部门依《治安管理处罚法》等处理），诚实区分于逻辑矛盾。"
     externalFacts := ["正在依法审计调查、对象是否为被审计单位、是否存在拒绝协助或虚假反映行为。"] },
   fun auditing isAuditee refusedOrFalse =>
     ⟨gated auditing .established,
      gated auditing (isAuditee.and refusedOrFalse),
      gated auditing refusedOrFalse⟩⟩

/-- 线索 `07b254a5983e` 形式化证明：对任意三态输入全称锁定三项输出，并复验第三方（`isAuditee = .negated`）拒绝配合时，
第 37 条协助义务成立、第 47 条直接审计处罚不成立（`.negated`），而第 41 条跨机关协助通道开启。 -/
theorem art37_art47_third_party_asymmetry_theorem :
    art37vs47ThirdPartyAsymmetry.expected .established .negated .established =
      ⟨.established, .negated, .established⟩ ∧
    art37vs47ThirdPartyAsymmetry.expected .established .established .established =
      ⟨.established, .established, .established⟩ ∧
    (∀ (auditing isAuditee refused : FactStatus),
      art37vs47ThirdPartyAsymmetry.expected auditing isAuditee refused =
        ⟨gated auditing .established,
         gated auditing (isAuditee.and refused),
         gated auditing refused⟩) := by
  exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-! ## 第 46 条：上级审计机关对下级违法审计决定的变更与撤销监督 -/

@[legal_model] structure Art46ReviewResult where
  mayOrderLowerModifyOrRevoke : FactStatus
  mayDirectlyModifyOrRevoke : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46SuperiorDecisionSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → Art46ReviewResult) :=
  ⟨{ source := auditFamily.source .amended2021 46 "1"
        "上级审计机关认为下级审计机关作出的审计决定违反国家有关规定的，可以责成下级审计机关予以变更或者撤销，必要时也可以直接作出变更或者撤销的决定。"
     methods := [.literal]
     conclusion := "上级审计机关认定下级审计决定违反国家有关规定的，可责成下级变更或撤销；仅当同时满足“必要时”条件，方可由上级直接作出变更或撤销决定。"
     scopeNote := "仅核对上下级审计机关内部层级纠错权限，不取代第 53 条被审计单位的法定救济程序。"
     externalFacts := ["上下级审计机关关系、认定下级审计决定违反国家有关规定、存在直接变更撤销之必要性。"] },
   fun isSuperior decisionViolatesNorms directActionNecessary =>
     let base := gated isSuperior decisionViolatesNorms
     ⟨base, base.and directActionNecessary⟩⟩

theorem art46_superior_supervision_iff (v n : FactStatus) :
    ((art46SuperiorDecisionSupervision.expected .established v n).mayOrderLowerModifyOrRevoke =
        .established ↔ v = .established) ∧
    ((art46SuperiorDecisionSupervision.expected .established v n).mayDirectlyModifyOrRevoke =
        .established ↔ v = .established ∧ n = .established) := by
  constructor
  · cases v <;> simp [art46SuperiorDecisionSupervision, gated]
  · cases v <;> cases n <;> simp [art46SuperiorDecisionSupervision, gated, FactStatus.and]

/-! ## 第 48–50 条：毁损资料资产追责、财政五类处理措施与财务收支处罚不对称（线索 `3951ed5c411f`） -/

@[legal_model] structure Art48ReferralResult where
  mustProposeOrTransfer : FactStatus
  writtenFeedbackRequired : FactStatus
  criminalReferral : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48TamperingLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art48ReferralResult) :=
  ⟨{ source := auditFamily.source .amended2021 48 "1"
        "被审计单位违反本法规定，转移、隐匿、篡改、毁弃财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料，或者转移、隐匿、故意毁损所持有的违反国家规定取得的资产，审计机关认为对直接负责的主管人员和其他直接责任人员依法应当给予处分的，应当向被审计单位提出处理建议，或者移送监察机关和有关主管机关、单位处理，有关机关、单位应当将处理结果书面告知审计机关；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "被审计单位实施第 38 条第 1 款所禁资料或资产毁损转移行为且审计机关认为应予处分时，须提出处理建议或移送监察/主管机关处理，受移送机关须书面告知处理结果；构罪追刑。"
     scopeNote := "刑事责任分支直接依构成犯罪事实触发，不以先完成行政处分移送为前提。"
     externalFacts := ["转移隐匿篡改毁弃资料或违规资产事实、应予处分判断、已实施移送、构成犯罪事实。"] },
   fun tamperedOrDestroyed disciplinaryWarranted transferred crime =>
     let referral := tamperedOrDestroyed.and disciplinaryWarranted
     ⟨referral, referral.and transferred, tamperedOrDestroyed.and crime⟩⟩

theorem art48_tampering_iff (t d tr c : FactStatus) :
    ((art48TamperingLiability.expected t d tr c).mustProposeOrTransfer = .established ↔
      t = .established ∧ d = .established) ∧
    ((art48TamperingLiability.expected t d tr c).writtenFeedbackRequired = .established ↔
      (t = .established ∧ d = .established) ∧ tr = .established) ∧
    ((art48TamperingLiability.expected t d tr c).criminalReferral = .established ↔
      t = .established ∧ c = .established) := by
  simp [art48TamperingLiability, FactStatus.and_eq_established_iff]

/-- 第 49 条明列的五类财政收支违法处理措施。 -/
@[legal_model, legal_non_action] inductive FiscalHandlingMeasure where
  | remitDueAmountsWithinLimit
  | returnEncroachedStateAssetsWithinLimit
  | returnIllegalGainsWithinLimit
  | processPerUnifiedAccountingRules
  | otherHandlingMeasures
  deriving DecidableEq, Repr

@[legal_model] def fiscalHandlingMeasures : LegalModel (List FiscalHandlingMeasure) :=
  ⟨{ source := auditFamily.source .amended2021 49 "1"
        "对本级各部门（含直属单位）和下级政府违反预算的行为或者其他违反国家规定的财政收支行为，审计机关、人民政府或者有关主管机关、单位在法定职权范围内，依照法律、行政法规的规定，区别情况采取下列处理措施："
     methods := [.literal]
     supporting := [
       ⟨auditFamily.source .amended2021 49 "1.1" "（一）责令限期缴纳应当上缴的款项；",
        .relatedProvision, "第 49 条第 1 项。"⟩,
       ⟨auditFamily.source .amended2021 49 "1.2" "（二）责令限期退还被侵占的国有资产；",
        .relatedProvision, "第 49 条第 2 项。"⟩,
       ⟨auditFamily.source .amended2021 49 "1.3" "（三）责令限期退还违法所得；",
        .relatedProvision, "第 49 条第 3 项。"⟩,
       ⟨auditFamily.source .amended2021 49 "1.4" "（四）责令按照国家统一的财务、会计制度的有关规定进行处理；",
        .relatedProvision, "第 49 条第 4 项。"⟩,
       ⟨auditFamily.source .amended2021 49 "1.5" "（五）其他处理措施。",
        .relatedProvision, "第 49 条第 5 项兜底处理措施。"⟩]
     conclusion := "第 49 条仅授权在法定职权范围内采取五类纠正/追缴型处理措施，不授权对财政收支违法直接施加行政处罚。"
     scopeNote := "第 5 项其他处理措施须另有法律、行政法规依据。" },
   [.remitDueAmountsWithinLimit, .returnEncroachedStateAssetsWithinLimit,
    .returnIllegalGainsWithinLimit, .processPerUnifiedAccountingRules,
    .otherHandlingMeasures]⟩

@[legal_model] def fiscalHandlingMeasureTerms :
    LegalModel.EnumerationMapping fiscalHandlingMeasures :=
  { entries := [
      ("缴纳应当上缴的款项", [.remitDueAmountsWithinLimit]),
      ("退还被侵占的国有资产", [.returnEncroachedStateAssetsWithinLimit]),
      ("退还违法所得", [.returnIllegalGainsWithinLimit]),
      ("财务、会计制度的有关规定", [.processPerUnifiedAccountingRules]),
      ("其他处理措施", [.otherHandlingMeasures])
    ] }

@[legal_model] structure FiscalVsFinancialSanction where
  handlingMeasuresAuthorized : FactStatus
  administrativePenaltyAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 第 49 条（财政收支违法：仅处理措施）与第 50 条（财务收支违法：处理措施 + 可以依法给予处罚）并列模型。 -/
@[legal_model] def art49FiscalSanction :
    LegalModel (FactStatus → FactStatus → FiscalHandlingMeasure → FiscalVsFinancialSanction) :=
  ⟨{ source := fiscalHandlingMeasures.reading.source
     methods := [.literal]
     supporting := fiscalHandlingMeasures.reading.supporting
     conclusion := "财政收支违法在法定职权范围内可采取第 49 条五类处理措施，本条不赋予行政处罚权。"
     scopeNote := "对比第 50 条财务收支违法的“并可以依法给予处罚”。"
     externalFacts := ["法定职权范围、存在违反预算或违反国家规定的财政收支行为、拟采处理措施类别。"] },
   fun withinCompetence fiscalViolation m =>
     let ok := withinCompetence.and (fiscalViolation.and
       (FactStatus.ofBool (decide (m ∈ fiscalHandlingMeasures.expected))))
     ⟨ok, .negated⟩⟩

@[legal_model] def art50FinancialSanction :
    LegalModel (FactStatus → FactStatus → FiscalHandlingMeasure → FiscalVsFinancialSanction) :=
  ⟨{ source := auditFamily.source .amended2021 50 "1"
        "对被审计单位违反国家规定的财务收支行为，审计机关、人民政府或者有关主管机关、单位在法定职权范围内，依照法律、行政法规的规定，区别情况采取前条规定的处理措施，并可以依法给予处罚。"
     methods := [.literal, .systematic]
     supporting := [⟨fiscalHandlingMeasures.reading.source, .relatedProvision,
       "准用第 49 条五类处理措施。"⟩]
     conclusion := "财务收支违法在法定职权范围内既可采取第 49 条处理措施，又可依法给予行政处罚。"
     scopeNote := "处罚具体种类与幅度须另依有关法律、行政法规规定。"
     externalFacts := ["法定职权范围、存在违反国家规定的财务收支行为、拟采处理措施类别。"] },
   fun withinCompetence financialViolation m =>
     let ok := withinCompetence.and (financialViolation.and
       (FactStatus.ofBool (decide (m ∈ fiscalHandlingMeasures.expected))))
     ⟨ok, ok⟩⟩

theorem art49_fiscal_no_penalty_iff (c v : FactStatus) (m : FiscalHandlingMeasure) :
    (art49FiscalSanction.expected c v m).handlingMeasuresAuthorized = .established ↔
      c = .established ∧ v = .established := by
  cases m <;> cases c <;> cases v <;> decide

theorem art50_financial_penalty_iff (c v : FactStatus) (m : FiscalHandlingMeasure) :
    (art50FinancialSanction.expected c v m).administrativePenaltyAuthorized = .established ↔
      c = .established ∧ v = .established := by
  cases m <;> cases c <;> cases v <;> decide

/-- 线索 `3951ed5c411f` 跨条文对照定理（第 49、50、53 条）：
1. 第 49 条财政收支违法仅授权处理措施、不授权处罚（`administrativePenaltyAuthorized = .negated`），
   第 50 条财务收支违法同时授权处理措施与依法处罚；
2. 衔接 `Audit.Procedure.remedy`（第 53 条）：同一决定若同时涵盖第 49 条财政处理与第 50 条财务处罚，
   按原文两款文字条件均成立（`.established, .established`），须依据《审计法实施条例》第 58–59 条按监督依据分流救济路径。 -/
theorem art49_art50_asymmetry_and_art53_remedy_split
    (m : FiscalHandlingMeasure) (basis : FactStatus) :
    (art49FiscalSanction.expected .established .established m).handlingMeasuresAuthorized =
      .established ∧
    (art49FiscalSanction.expected .established .established m).administrativePenaltyAuthorized =
      .negated ∧
    (art50FinancialSanction.expected .established .established m).handlingMeasuresAuthorized =
      .established ∧
    (art50FinancialSanction.expected .established .established m).administrativePenaltyAuthorized =
      .established ∧
    remedy.expected .established .established .established .established basis =
      ⟨.established, .established, basis.not, basis⟩ := by
  cases m <;> cases basis <;> decide

/-! ## 第 52、54–57 条：整改三层闭环、移送处分、构罪追刑、反报复与审计人员违纪追责 -/

@[legal_model] structure Art52RectificationInput where
  issuesIdentified : FactStatus
  rectifiedWithinPrescribedTime : FactStatus
  reportedToAuditOrgan : FactStatus
  reportedToGovOrCompetentAuthority : FactStatus
  disclosedPubliclyPerRules : FactStatus
  govSupervisedRectification : FactStatus
  auditOrganTrackedInspection : FactStatus
  refusedOrFalsifiedRectification : FactStatus

@[legal_model] structure Art52RectificationResult where
  auditeeRectificationDutyMet : FactStatus
  oversightAndTrackingDutyMet : FactStatus
  rectificationLiabilityTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assessArt52Rectification :
    LegalModel (Art52RectificationInput → Art52RectificationResult) :=
  ⟨{ source := auditFamily.source .amended2021 52 "1"
        "被审计单位应当按照规定时间整改审计查出的问题，将整改情况报告审计机关，同时向本级人民政府或者有关主管机关、单位报告，并按照规定向社会公布。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 52 "2"
         "各级人民政府和有关主管机关、单位应当督促被审计单位整改审计查出的问题。审计机关应当对被审计单位整改情况进行跟踪检查。",
        .relatedProvision, "第 52 条第 2 款政府督促与审计机关跟踪检查双义务。"⟩,
       ⟨auditFamily.source .amended2021 52 "3"
         "审计结果以及整改情况应当作为考核、任免、奖惩领导干部和制定政策、完善制度的重要参考；拒不整改或者整改时弄虚作假的，依法追究法律责任。",
        .relatedProvision, "第 52 条第 3 款考核任免参考及拒不整改/弄虚作假法律责任。"⟩]
     conclusion := "审计查出问题后，被审计单位须按时整改、双线报告并按规定公开；政府和主管机关须督促、审计机关须跟踪检查；拒不整改或整改弄虚作假依法追责。"
     scopeNote := "第 3 款“规定时间”与具体追责形式由配套实施条例及相关法律确定。"
     externalFacts := ["查出问题事实、按时整改、报告审计机关、报告本级政府或主管机关、按规定公开、政府督促、审计跟踪检查及拒不整改或弄虚作假事实。"] },
   fun inp =>
     ⟨gated inp.issuesIdentified (allEstablished
        [inp.rectifiedWithinPrescribedTime, inp.reportedToAuditOrgan,
         inp.reportedToGovOrCompetentAuthority, inp.disclosedPubliclyPerRules]),
      gated inp.issuesIdentified
        (inp.govSupervisedRectification.and inp.auditOrganTrackedInspection),
      gated inp.issuesIdentified inp.refusedOrFalsifiedRectification⟩⟩

theorem art52_rectification_iff (inp : Art52RectificationInput)
    (hi : inp.issuesIdentified = .established) :
    ((assessArt52Rectification.expected inp).auditeeRectificationDutyMet = .established ↔
      inp.rectifiedWithinPrescribedTime = .established ∧
      inp.reportedToAuditOrgan = .established ∧
      inp.reportedToGovOrCompetentAuthority = .established ∧
      inp.disclosedPubliclyPerRules = .established) ∧
    ((assessArt52Rectification.expected inp).oversightAndTrackingDutyMet = .established ↔
      inp.govSupervisedRectification = .established ∧
      inp.auditOrganTrackedInspection = .established) ∧
    ((assessArt52Rectification.expected inp).rectificationLiabilityTriggered = .established ↔
      inp.refusedOrFalsifiedRectification = .established) := by
  cases inp with
  | mk iss t r1 r2 pub gs atrk ref =>
    simp only at hi; subst hi
    simp [assessArt52Rectification, gated, allEstablished, FactStatus.and_eq_established_iff]

@[legal_model] def art54DisciplinaryReferral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 54 "1"
        "被审计单位的财政收支、财务收支违反国家规定，审计机关认为对直接负责的主管人员和其他直接责任人员依法应当给予处分的，应当向被审计单位提出处理建议，或者移送监察机关和有关主管机关、单位处理，有关机关、单位应当将处理结果书面告知审计机关。"
     methods := [.literal]
     conclusion := "财政或财务收支违反国家规定且审计机关认为应予处分时，须提出处理建议或移送监察/主管机关；受移送机关负有书面告知处理结果义务。"
     scopeNote := "审计机关本身不直接对被审计单位人员作出政务处分。"
     externalFacts := ["财政或财务收支违反国家规定、审计机关认为应予处分、已移送有关机关单位处理。"] },
   fun violation disciplinaryWarranted transferred =>
     let duty := violation.and disciplinaryWarranted
     (duty, duty.and transferred)⟩

theorem art54_referral_iff (v d t : FactStatus) :
    ((art54DisciplinaryReferral.expected v d t).1 = .established ↔
      v = .established ∧ d = .established) ∧
    ((art54DisciplinaryReferral.expected v d t).2 = .established ↔
      (v = .established ∧ d = .established) ∧ t = .established) := by
  simp [art54DisciplinaryReferral, FactStatus.and_eq_established_iff]

@[legal_model] def art55CriminalLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 55 "1"
        "被审计单位的财政收支、财务收支违反法律、行政法规的规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "财政或财务收支违反法律、行政法规且构成犯罪的，依法追究刑事责任。"
     scopeNote := "是否构成犯罪须依《刑法》经司法程序认定。"
     externalFacts := ["财政或财务收支违反法律行政法规、构成犯罪。"] },
   fun violatesLawOrAdminReg constitutesCrime => violatesLawOrAdminReg.and constitutesCrime⟩

theorem art55_criminal_iff (v c : FactStatus) :
    art55CriminalLiability.expected v c = .established ↔
      v = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff v c

@[legal_model] def art56RetaliationLiability :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 56 "1"
        "报复陷害审计人员的，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "报复陷害审计人员的依法给予处分；构成犯罪的同时追究刑事责任。"
     scopeNote := "不限于被审计单位内部人员，适用一切实施报复陷害行为的主体。"
     externalFacts := ["报复陷害审计人员事实、构成犯罪事实。"] },
   fun retaliatedOrFramed constitutesCrime =>
     (retaliatedOrFramed, retaliatedOrFramed.and constitutesCrime)⟩

theorem art56_retaliation_iff (r c : FactStatus) :
    ((art56RetaliationLiability.expected r c).1 = .established ↔ r = .established) ∧
    ((art56RetaliationLiability.expected r c).2 = .established ↔
      r = .established ∧ c = .established) := by
  exact ⟨Iff.rfl, FactStatus.and_eq_established_iff r c⟩

@[legal_model] structure Art57AuditorMisconductInput where
  isAuditor : FactStatus
  abuseOfPower : FactStatus
  favoritismMalpractice : FactStatus
  derelictionOfDuty : FactStatus
  leakedOrUnlawfullyProvidedProtectedInfo : FactStatus
  constitutesCrime : FactStatus

@[legal_model] def art57AuditorMisconduct :
    LegalModel (Art57AuditorMisconductInput → FactStatus × FactStatus) :=
  ⟨{ source := auditFamily.source .amended2021 57 "1"
        "审计人员滥用职权、徇私舞弊、玩忽职守或者泄露、向他人非法提供所知悉的国家秘密、工作秘密、商业秘密、个人隐私和个人信息的，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     supporting := [⟨protectedInfoKinds.reading.source, .relatedProvision,
       "衔接第 16 条五类受保护秘密与信息范围。"⟩]
     conclusion := "审计人员滥用职权、徇私舞弊、玩忽职守，或泄露/非法提供五类受保护信息之一的，依法给予处分；构成犯罪的追究刑事责任。"
     scopeNote := "四项违纪违法行为为析取关系，任一成立即触发处分。"
     externalFacts := ["审计人员身份、滥用职权/徇私舞弊/玩忽职守/泄露非法提供五类受保护信息及构成犯罪事实。"] },
   fun inp =>
     let breach := gated inp.isAuditor (anyEstablished
       [inp.abuseOfPower, inp.favoritismMalpractice, inp.derelictionOfDuty,
        inp.leakedOrUnlawfullyProvidedProtectedInfo])
     (breach, breach.and inp.constitutesCrime)⟩

theorem art57_auditor_misconduct_iff (inp : Art57AuditorMisconductInput) :
    (art57AuditorMisconduct.expected inp).1 = .established ↔
      inp.isAuditor = .established ∧
      (inp.abuseOfPower = .established ∨ inp.favoritismMalpractice = .established ∨
       inp.derelictionOfDuty = .established ∨
       inp.leakedOrUnlawfullyProvidedProtectedInfo = .established) := by
  cases inp with
  | mk a ab f d l c =>
    cases a <;> simp [art57AuditorMisconduct, gated, anyEstablished, or_eq_established_iff]

/-! ## 第 58–60 条：经济责任与自然资源资产离任审计、军队审计协作与历史施行日界分 -/

/-- 第 58 条明列的两类专项领导干部审计制度。 -/
@[legal_model, legal_non_action] inductive CadreAuditKind where
  | economicResponsibilityAudit
  | outgoingNaturalResourceAssetAudit
  deriving DecidableEq, Repr

@[legal_model] def cadreAuditKinds : LegalModel (List CadreAuditKind) :=
  ⟨{ source := auditFamily.source .amended2021 58 "1"
        "领导干部经济责任审计和自然资源资产离任审计，依照本法和国家有关规定执行。"
     methods := [.literal]
     conclusion := "领导干部经济责任审计和自然资源资产离任审计共同受本法与国家有关规定调整。"
     scopeNote := "具体任中/离任审计程序另须核对国家有关专门规定。" },
   [.economicResponsibilityAudit, .outgoingNaturalResourceAssetAudit]⟩

@[legal_model] def cadreAuditKindTerms : LegalModel.EnumerationMapping cadreAuditKinds :=
  { entries := [
      ("领导干部经济责任审计", [.economicResponsibilityAudit]),
      ("自然资源资产离任审计", [.outgoingNaturalResourceAssetAudit])
    ] }

@[legal_model] def art58CadreAuditGovernance :
    LegalModel (CadreAuditKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := cadreAuditKinds.reading.source
     methods := [.literal]
     conclusion := "两类领导干部审计须同时符合本法与国家有关规定。"
     scopeNote := "仅核对双重规范遵循前提。"
     externalFacts := ["符合本法规定、符合国家有关专门规定。"] },
   fun k followsThisLaw followsStateProvisions =>
     (FactStatus.ofBool (decide (k ∈ cadreAuditKinds.expected))).and
       (followsThisLaw.and followsStateProvisions)⟩

theorem art58_cadre_audit_iff (k : CadreAuditKind) (a b : FactStatus) :
    art58CadreAuditGovernance.expected k a b = .established ↔
      a = .established ∧ b = .established := by
  cases k <;> cases a <;> cases b <;> decide

@[legal_model] structure Art59MilitaryAuditResult where
  cmcRulemakingCompetent : FactStatus
  jointAuditMechanismRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59MilitaryAndJointAudit :
    LegalModel (OrgId → FactStatus → FactStatus → FactStatus → Art59MilitaryAuditResult) :=
  ⟨{ source := auditFamily.source .amended2021 59 "1"
        "中国人民解放军和中国人民武装警察部队审计工作的规定，由中央军事委员会根据本法制定。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨auditFamily.source .amended2021 59 "2"
         "审计机关和军队审计机构应当建立健全协作配合机制，按照国家有关规定对涉及军地经济事项实施联合审计。",
        .relatedProvision, "第 59 条第 2 款军地审计协作配合与联合审计义务。"⟩,
       ⟨centralMilitaryCommissionIdentity.reading.source, .relatedProvision,
         "复用宪法第 93 条中央军事委员会稳定组织标识。"⟩]
     conclusion := "解放军和武警部队审计规定专属由中央军事委员会根据本法制定；涉及军地经济事项时，审计机关与军队审计机构须建制协作并按国家规定实施联合审计。"
     scopeNote := "普通地方或中央行政审计机关无权制定军队内部审计规章。"
     externalFacts := ["制定主体组织标识、是否根据本法制定、涉及军地经济事项、已建立协作配合机制并按国家规定联合审计。"] },
   fun rulemaker basedOnThisLaw involvesCivilMilitaryMatter jointMechanismAndRules =>
     ⟨(FactStatus.ofBool (decide (rulemaker = centralMilitaryCommissionIdentity.expected))).and
        basedOnThisLaw,
      gated involvesCivilMilitaryMatter jointMechanismAndRules⟩⟩

theorem art59_military_audit_iff (org : OrgId) (b cm j : FactStatus) :
    ((art59MilitaryAndJointAudit.expected org b cm j).cmcRulemakingCompetent = .established ↔
      org = centralMilitaryCommissionOrgId ∧ b = .established) ∧
    ((art59MilitaryAndJointAudit.expected org b cm j).jointAuditMechanismRequired = .established ↔
      cm = .established ∧ j = .established) := by
  constructor
  · by_cases h : org = centralMilitaryCommissionOrgId
    · subst h
      simp [art59MilitaryAndJointAudit, centralMilitaryCommissionIdentity,
        FactStatus.ofBool, FactStatus.and_eq_established_iff]
    · simp [art59MilitaryAndJointAudit, centralMilitaryCommissionIdentity, h,
        FactStatus.ofBool, FactStatus.and]
  · cases cm <;> cases j <;> simp [art59MilitaryAndJointAudit, gated]

/-- 第 60 条历史原施行日（1995-01-01）与 1988 年《审计条例》废止界限，
并显式区分 2021 年修正决定自 2022-01-01 起施行的现行文本效力区间。 -/
@[legal_model] structure Art60TemporalStatus where
  originalActInForceAnd1988Repealed : FactStatus
  amended2021TextInForce : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60CommencementAndRepeal : LegalModel (Ymd → Art60TemporalStatus) :=
  ⟨{ source := auditFamily.source .amended2021 60 "1"
        "本法自1995年1月1日起施行。1988年11月30日国务院发布的《中华人民共和国审计条例》同时废止。"
     methods := [.literal, .historical]
     conclusion := "原《审计法》自 1995-01-01 起施行并同时废止 1988-11-30 国务院《审计条例》；2021-10-23 修正文本保留第 60 条原施行日字句，而修正内容依修正决定自 2022-01-01 起施行。"
     scopeNote := "防止将第 60 条保留的 1995-01-01 历史字面误当作 2021 修正条款的溯及生效日；非法公历日期返回未定。"
     assumptions := ["2021年修正决定施行日（2022-01-01）来自2021-10-23全国人大常委会关于修改《中华人民共和国审计法》的决定。"]
     externalFacts := ["待核查的真实公历日期。"] },
   fun d =>
     if !d.valid then ⟨.undetermined, .undetermined⟩
     else
       ⟨FactStatus.ofBool (({ year := 1995, month := 1, day := 1 } : Ymd).le d),
        FactStatus.ofBool (({ year := 2022, month := 1, day := 1 } : Ymd).le d)⟩⟩

theorem art60_historical_retention_vs_2021_amendment_boundary :
    art60CommencementAndRepeal.expected { year := 1994, month := 12, day := 31 } =
      ⟨.negated, .negated⟩ ∧
    art60CommencementAndRepeal.expected { year := 1995, month := 1, day := 1 } =
      ⟨.established, .negated⟩ ∧
    art60CommencementAndRepeal.expected { year := 2021, month := 12, day := 31 } =
      ⟨.established, .negated⟩ ∧
    art60CommencementAndRepeal.expected { year := 2022, month := 1, day := 1 } =
      ⟨.established, .established⟩ := by
  decide

example :
    [art39NormativeConflictProcedure.reading.source, art40ResultDisclosureLawful.reading.source,
     assistingOrgans.reading.source, art46SuperiorDecisionSupervision.reading.source,
     art48TamperingLiability.reading.source, fiscalHandlingMeasures.reading.source,
     art50FinancialSanction.reading.source, assessArt52Rectification.reading.source,
     art54DisciplinaryReferral.reading.source, art55CriminalLiability.reading.source,
     art56RetaliationLiability.reading.source, art57AuditorMisconduct.reading.source,
     cadreAuditKinds.reading.source, art59MilitaryAndJointAudit.reading.source,
     art60CommencementAndRepeal.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(39, "1"), (40, "2"), (41, "1"), (46, "1"), (48, "1"), (49, "1"),
     (50, "1"), (52, "1"), (54, "1"), (55, "1"), (56, "1"), (57, "1"),
     (58, "1"), (59, "1"), (60, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art39_two_step_escalation_tristate_iff (o c r : FactStatus) :
    ((art39NormativeConflictProcedure.expected o c r).mustRecommendCorrection = .established ↔
      o = .established ∧ c = .established) ∧
    ((art39NormativeConflictProcedure.expected o c r).mustRecommendCorrection = .negated ↔
      o = .established ∧ c = .negated) ∧
    ((art39NormativeConflictProcedure.expected o c r).mustEscalateToCompetentOrgan = .established ↔
      o = .established ∧ c = .established ∧ r = .established) ∧
    ((art39NormativeConflictProcedure.expected o c r).mustEscalateToCompetentOrgan = .negated ↔
      (o = .established ∧ c = .negated) ∨ r = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases o <;> simp [art39NormativeConflictProcedure, gated]
  · cases o <;> simp [art39NormativeConflictProcedure, gated]
  · cases o <;> simp [art39NormativeConflictProcedure, gated, FactStatus.and_eq_established_iff]
  · cases o <;> simp [art39NormativeConflictProcedure, gated, FactStatus.and_eq_negated_iff]

theorem art40_disclosure_negated_iff (d s l sc : FactStatus) :
    (art40ResultDisclosureLawful.expected d s l sc = .negated ↔
      d = .established ∧ (s = .negated ∨ l = .negated ∨ sc = .negated)) ∧
    (d ≠ .established → art40ResultDisclosureLawful.expected d s l sc = .undetermined) := by
  constructor
  · cases d <;>
      simp [art40ResultDisclosureLawful, gated, allEstablished, FactStatus.and_eq_negated_iff]
  · intro hne
    cases d
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art41_cooperation_duty_tristate_iff (d : FactStatus) (organ : Option AssistingOrgan)
    (r : FactStatus) :
    (d ≠ .established → art41AssistanceCooperationDuty.expected d organ r = .undetermined) ∧
    (art41AssistanceCooperationDuty.expected d organ r = .established ↔
      d = .established ∧ organ.isSome = true ∧ r = .established) ∧
    (art41AssistanceCooperationDuty.expected d organ r = .negated ↔
      d = .established ∧ r = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases d
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases d <;> cases organ with
    | none => simp [art41AssistanceCooperationDuty, gated, FactStatus.and_eq_established_iff]
    | some o =>
      cases o <;>
        simp [art41AssistanceCooperationDuty, assistingOrgans, gated,
          FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]
  · cases d <;> cases organ with
    | none => simp [art41AssistanceCooperationDuty, gated, FactStatus.and_eq_negated_iff]
    | some o =>
      cases o <;>
        simp [art41AssistanceCooperationDuty, assistingOrgans, gated,
          FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

theorem art46_superior_supervision_tristate_iff (s v n : FactStatus) :
    ((art46SuperiorDecisionSupervision.expected s v n).mayOrderLowerModifyOrRevoke = .established ↔
      s = .established ∧ v = .established) ∧
    ((art46SuperiorDecisionSupervision.expected s v n).mayOrderLowerModifyOrRevoke = .negated ↔
      s = .established ∧ v = .negated) ∧
    ((art46SuperiorDecisionSupervision.expected s v n).mayDirectlyModifyOrRevoke = .established ↔
      s = .established ∧ v = .established ∧ n = .established) ∧
    ((art46SuperiorDecisionSupervision.expected s v n).mayDirectlyModifyOrRevoke = .negated ↔
      (s = .established ∧ v = .negated) ∨ n = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases s <;> simp [art46SuperiorDecisionSupervision, gated]
  · cases s <;> simp [art46SuperiorDecisionSupervision, gated]
  · cases s <;> simp [art46SuperiorDecisionSupervision, gated, FactStatus.and_eq_established_iff]
  · cases s <;> simp [art46SuperiorDecisionSupervision, gated, FactStatus.and_eq_negated_iff]

theorem art48_tampering_negated_iff (t d tr c : FactStatus) :
    ((art48TamperingLiability.expected t d tr c).mustProposeOrTransfer = .negated ↔
      t = .negated ∨ d = .negated) ∧
    ((art48TamperingLiability.expected t d tr c).writtenFeedbackRequired = .negated ↔
      t = .negated ∨ d = .negated ∨ tr = .negated) ∧
    ((art48TamperingLiability.expected t d tr c).criminalReferral = .negated ↔
      t = .negated ∨ c = .negated) := by
  simp [art48TamperingLiability, FactStatus.and_eq_negated_iff, or_assoc]

theorem art49_fiscal_sanction_tristate_iff (c v : FactStatus) (m : FiscalHandlingMeasure) :
    ((art49FiscalSanction.expected c v m).handlingMeasuresAuthorized = .negated ↔
      c = .negated ∨ v = .negated) ∧
    (art49FiscalSanction.expected c v m).administrativePenaltyAuthorized = .negated := by
  refine ⟨?_, rfl⟩
  cases m <;>
    simp [art49FiscalSanction, fiscalHandlingMeasures, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art50_financial_sanction_tristate_iff (c v : FactStatus) (m : FiscalHandlingMeasure) :
    (art50FinancialSanction.expected c v m).handlingMeasuresAuthorized =
      (art50FinancialSanction.expected c v m).administrativePenaltyAuthorized ∧
    ((art50FinancialSanction.expected c v m).administrativePenaltyAuthorized = .negated ↔
      c = .negated ∨ v = .negated) := by
  refine ⟨rfl, ?_⟩
  cases m <;>
    simp [art50FinancialSanction, fiscalHandlingMeasures, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art52_rectification_tristate_iff (inp : Art52RectificationInput) :
    (inp.issuesIdentified ≠ .established →
      assessArt52Rectification.expected inp = ⟨.undetermined, .undetermined, .undetermined⟩) ∧
    ((assessArt52Rectification.expected inp).auditeeRectificationDutyMet = .negated ↔
      inp.issuesIdentified = .established ∧
      (inp.rectifiedWithinPrescribedTime = .negated ∨
       inp.reportedToAuditOrgan = .negated ∨
       inp.reportedToGovOrCompetentAuthority = .negated ∨
       inp.disclosedPubliclyPerRules = .negated)) ∧
    ((assessArt52Rectification.expected inp).oversightAndTrackingDutyMet = .negated ↔
      inp.issuesIdentified = .established ∧
      (inp.govSupervisedRectification = .negated ∨ inp.auditOrganTrackedInspection = .negated)) ∧
    ((assessArt52Rectification.expected inp).rectificationLiabilityTriggered = .negated ↔
      inp.issuesIdentified = .established ∧ inp.refusedOrFalsifiedRectification = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases hi : inp.issuesIdentified
    · exact absurd hi hne
    · simp [assessArt52Rectification, gated, hi]
    · simp [assessArt52Rectification, gated, hi]
  · cases hi : inp.issuesIdentified <;>
      simp [assessArt52Rectification, gated, allEstablished, hi, FactStatus.and_eq_negated_iff]
  · cases hi : inp.issuesIdentified <;>
      simp [assessArt52Rectification, gated, hi, FactStatus.and_eq_negated_iff]
  · cases hi : inp.issuesIdentified <;> simp [assessArt52Rectification, gated, hi]

theorem art54_referral_negated_iff (v d t : FactStatus) :
    ((art54DisciplinaryReferral.expected v d t).1 = .negated ↔ v = .negated ∨ d = .negated) ∧
    ((art54DisciplinaryReferral.expected v d t).2 = .negated ↔
      v = .negated ∨ d = .negated ∨ t = .negated) := by
  simp [art54DisciplinaryReferral, FactStatus.and_eq_negated_iff, or_assoc]

theorem art55_criminal_negated_iff (v c : FactStatus) :
    art55CriminalLiability.expected v c = .negated ↔ v = .negated ∨ c = .negated := by
  simp [art55CriminalLiability, FactStatus.and_eq_negated_iff]

theorem art56_retaliation_tristate_iff (r c : FactStatus) :
    (art56RetaliationLiability.expected r c).1 = r ∧
    ((art56RetaliationLiability.expected r c).2 = .negated ↔ r = .negated ∨ c = .negated) := by
  refine ⟨rfl, ?_⟩
  simp [art56RetaliationLiability, FactStatus.and_eq_negated_iff]

theorem art57_auditor_misconduct_tristate_iff (inp : Art57AuditorMisconductInput) :
    (inp.isAuditor ≠ .established →
      (art57AuditorMisconduct.expected inp).1 = .undetermined) ∧
    ((art57AuditorMisconduct.expected inp).1 = .negated ↔
      inp.isAuditor = .established ∧
      inp.abuseOfPower = .negated ∧
      inp.favoritismMalpractice = .negated ∧
      inp.derelictionOfDuty = .negated ∧
      inp.leakedOrUnlawfullyProvidedProtectedInfo = .negated) ∧
    ((art57AuditorMisconduct.expected inp).2 = .established ↔
      inp.isAuditor = .established ∧
      (inp.abuseOfPower = .established ∨ inp.favoritismMalpractice = .established ∨
       inp.derelictionOfDuty = .established ∨
       inp.leakedOrUnlawfullyProvidedProtectedInfo = .established) ∧
      inp.constitutesCrime = .established) ∧
    ((art57AuditorMisconduct.expected inp).2 = .negated ↔
      (inp.isAuditor = .established ∧
        inp.abuseOfPower = .negated ∧
        inp.favoritismMalpractice = .negated ∧
        inp.derelictionOfDuty = .negated ∧
        inp.leakedOrUnlawfullyProvidedProtectedInfo = .negated) ∨
      inp.constitutesCrime = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    cases ha : inp.isAuditor
    · exact absurd ha hne
    · simp [art57AuditorMisconduct, gated, ha]
    · simp [art57AuditorMisconduct, gated, ha]
  · cases ha : inp.isAuditor <;>
      simp [art57AuditorMisconduct, gated, anyEstablished, ha, FactStatus.or_eq_negated_iff]
  · cases ha : inp.isAuditor <;>
      simp [art57AuditorMisconduct, gated, anyEstablished, ha,
        FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  · cases ha : inp.isAuditor <;>
      simp [art57AuditorMisconduct, gated, anyEstablished, ha,
        FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art58_cadre_audit_negated_iff (k : CadreAuditKind) (a b : FactStatus) :
    art58CadreAuditGovernance.expected k a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases k <;>
    simp [art58CadreAuditGovernance, cadreAuditKinds, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_negated_iff]

theorem art59_military_audit_negated_iff (org : OrgId) (b cm j : FactStatus) :
    ((art59MilitaryAndJointAudit.expected org b cm j).cmcRulemakingCompetent = .negated ↔
      org ≠ centralMilitaryCommissionOrgId ∨ b = .negated) ∧
    (cm ≠ .established →
      (art59MilitaryAndJointAudit.expected org b cm j).jointAuditMechanismRequired = .undetermined) ∧
    ((art59MilitaryAndJointAudit.expected org b cm j).jointAuditMechanismRequired = .negated ↔
      cm = .established ∧ j = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases horg : org = centralMilitaryCommissionOrgId <;>
      simp [art59MilitaryAndJointAudit, centralMilitaryCommissionIdentity, horg,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  · intro hne
    cases cm
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases cm <;> simp [art59MilitaryAndJointAudit, gated]

theorem art60_commencement_and_repeal_tristate_iff (d : Ymd) :
    (d.valid = false → art60CommencementAndRepeal.expected d = ⟨.undetermined, .undetermined⟩) ∧
    (d.valid = true →
      ((art60CommencementAndRepeal.expected d).originalActInForceAnd1988Repealed = .established ↔
        ({ year := 1995, month := 1, day := 1 } : Ymd).le d = true) ∧
      ((art60CommencementAndRepeal.expected d).originalActInForceAnd1988Repealed = .negated ↔
        ({ year := 1995, month := 1, day := 1 } : Ymd).le d = false) ∧
      ((art60CommencementAndRepeal.expected d).amended2021TextInForce = .established ↔
        ({ year := 2022, month := 1, day := 1 } : Ymd).le d = true) ∧
      ((art60CommencementAndRepeal.expected d).amended2021TextInForce = .negated ↔
        ({ year := 2022, month := 1, day := 1 } : Ymd).le d = false)) := by
  constructor
  · intro hinv
    simp [art60CommencementAndRepeal, hinv]
  · intro hv
    simp [art60CommencementAndRepeal, hv, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff]

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditPowersAndLiability
