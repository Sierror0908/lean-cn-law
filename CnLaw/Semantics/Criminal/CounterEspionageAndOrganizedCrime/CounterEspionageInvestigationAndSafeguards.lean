import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国反间谍法》调查处置未覆盖条款与保障监督（第23–24、28–29、32、34、36–52条）

2023-04-26 修订，2023-07-01 施行（全国目录 `cn_08_002`）。
原文逐字核对自全国人大公布的有效文本与仓库固定镜像 `法律/反间谍法`。

本模块覆盖第三章调查处置中既有 `Counterespionage/Measures.lean`（第25–27、30–31、33、35条）之外的全部条款，
以及第四章保障与监督的全部条款（共 23 条）：
1. 依法行使职权与身份查验、问询及随带物品查看的累积条件（第23、24条）；
2. 人身物品场所检查（设区的市级以上负责人批准 + 女性身体须由女性工作人员检查）与财产信息查询审批（第28、29条）；
3. 如实提供情况证据义务、境外人员不准入境专属权限（第32、34条）；
4. 网络间谍风险的常规通报七项处置与紧急直令三项措施的严格范围差异及消除后恢复义务（第36条）；
5. 技术侦察与身份保护严格审批、涉密与危害评估权限、涉嫌犯罪立案侦查衔接（第37至39条）；
6. 履职保护、物流电信互联网协助、紧急通行优先、一般场所与限制区域进入区分、优先使用征用与归还补偿、免检通关（第40至45条）；
7. 依职权保护营救与依请求保护、财产补偿、九部门协同安置、伤残牺牲抚恤、科技创新、培训与内部安全审查、检举控告与反打击报复（第46至52条）。
-/

namespace CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageInvestigationAndSafeguards
open CnLaw Organization Shared.ActionVocabulary

@[legal_auxiliary "三值判断的适用域保护，主体或前提未核实时保持未决"]
def inScope (domain result : FactStatus) : FactStatus :=
  match domain with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值析取成立的等价展开，供证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的等价展开，供证明复用"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 一、职权行使、身份查验、检查、财产查询与配合调查（第23–24、28–29、32、34条） -/

/-- 第23条：依法行使本法和有关法律规定的职权。 -/
@[legal_model] def lawfulPowerExercise : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 23, "1"⟩,
        "国家安全机关在反间谍工作中依法行使本法和有关法律规定的职权。"⟩
     methods := [.literal]
     conclusion := "国家安全机关在反间谍工作中行使职权须有本法或有关法律依据并依法实施。"
     scopeNote := "不替代各项具体调查措施的审批与程序门槛。"
     externalFacts := ["主体为国家安全机关且处于反间谍工作场景、具有本法或有关法律依据并依法行使。"] },
   fun isMssWork hasStatutoryBasis => inScope isMssWork hasStatutoryBasis⟩

/-- 第24条：查验身份证明、问询与查看随带物品。 -/
@[legal_model] structure FieldVerificationFact where
  lawfulAssignment : FactStatus
  credentialsShown : FactStatus
  identityUnknown : FactStatus
  espionageSuspected : FactStatus

@[legal_model] def fieldVerification :
    LegalModel (FieldVerificationFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 24, "1"⟩,
        "国家安全机关工作人员依法执行反间谍工作任务时，依照规定出示工作证件，可以查验中国公民或者境外人员的身份证明，向有关个人和组织问询有关情况，对身份不明、有间谍行为嫌疑的人员，可以查看其随带物品。"⟩
     methods := [.literal]
     conclusion := "第一项核对出示工作证件后查验身份证明与问询情况的条件；第二项核对查看随带物品须额外同时满足身份不明且有间谍行为嫌疑。"
     scopeNote := "依法执行反间谍任务尚待核验（`.undetermined`）或未落入本条场景（`.negated`）时均由 `inScope` 返回 `.undetermined`（不将本条权限外推至其他法定依据，也不将任务待核混同为已核否定）；在依法执行任务已核实前提下，未出示证件时两项权限均否定，身份已明或无间谍行为嫌疑时查看随带物品权限否定。"
     externalFacts := ["依法执行任务、依规出示工作证件、对象身份不明、有间谍行为嫌疑。"] },
   fun f =>
     (inScope f.lawfulAssignment f.credentialsShown,
      inScope f.lawfulAssignment
        (FactStatus.all [f.credentialsShown, f.identityUnknown, f.espionageSuspected]))⟩

/-- 第24条适用域未核时保持未决定理：对任意证件与对象事实，只要依法执行反间谍任务状态为 `.undetermined`，
查验身份问询与查看随带物品两项输出恒为 `.undetermined`，拒绝将其错误折合为否定。 -/
theorem art24_unverified_assignment_undetermined (cred idUnk susp : FactStatus) :
    fieldVerification.expected ⟨.undetermined, cred, idUnk, susp⟩ =
      (.undetermined, .undetermined) := rfl

/-- 第24条非本条任务场景保持未决定理：对任意证件与对象三态事实，只要依法执行反间谍任务状态为 `.negated`，
查验身份问询与查看随带物品两项输出均由 `inScope` 精确返回 `.undetermined`（不将本条域外情形折合为否定，也不判断其他法律依据能否授权）。 -/
theorem art24_out_of_scope_assignment_undetermined (cred idUnk susp : FactStatus) :
    fieldVerification.expected ⟨.negated, cred, idUnk, susp⟩ =
      (.undetermined, .undetermined) := rfl

/-- 第24条已核任务下的两项否定充要定理：在依法执行反间谍任务已核实（`.established`）前提下，
查验身份问询权限为 `.negated` 当且仅当未依规出示工作证件；查看随带物品权限为 `.negated` 当且仅当
未出示工作证件、对象身份已明或无间谍行为嫌疑三者至少有一项为否定（不将未定折否）。 -/
theorem art24_verified_assignment_negated_iff (cred idUnk susp : FactStatus) :
    ((fieldVerification.expected ⟨.established, cred, idUnk, susp⟩).1 = .negated ↔
      cred = .negated) ∧
    ((fieldVerification.expected ⟨.established, cred, idUnk, susp⟩).2 = .negated ↔
      cred = .negated ∨ idUnk = .negated ∨ susp = .negated) := by
  cases cred <;> cases idUnk <;> cases susp <;> decide

/-- 第24条查验问询与查看随带物品综合边界定理：
同时全称锁定两项权限成立充要条件、任务未核（`.undetermined`）及非本条任务（`.negated`）时对任意其余三态均恒为 `.undetermined`、
已核任务下两项的 `.negated` 充要条件，以及“(0,1,1,1) 输出未定/未定”与“任务与证件已核、身份已明但有嫌疑输出成立/否定”的对照场景。 -/
theorem art24_baggage_check_conjunctive (f : FieldVerificationFact) :
    ((fieldVerification.expected f).1 = .established ↔
      f.lawfulAssignment = .established ∧ f.credentialsShown = .established) ∧
    ((fieldVerification.expected f).2 = .established ↔
      f.lawfulAssignment = .established ∧ f.credentialsShown = .established ∧
      f.identityUnknown = .established ∧ f.espionageSuspected = .established) ∧
    (fieldVerification.expected
      ⟨.undetermined, f.credentialsShown, f.identityUnknown, f.espionageSuspected⟩ =
      (.undetermined, .undetermined)) ∧
    (fieldVerification.expected
      ⟨.negated, f.credentialsShown, f.identityUnknown, f.espionageSuspected⟩ =
      (.undetermined, .undetermined)) ∧
    ((fieldVerification.expected
      ⟨.established, f.credentialsShown, f.identityUnknown, f.espionageSuspected⟩).1 = .negated ↔
      f.credentialsShown = .negated) ∧
    ((fieldVerification.expected
      ⟨.established, f.credentialsShown, f.identityUnknown, f.espionageSuspected⟩).2 = .negated ↔
      f.credentialsShown = .negated ∨ f.identityUnknown = .negated ∨ f.espionageSuspected = .negated) ∧
    (fieldVerification.expected ⟨.negated, .established, .established, .established⟩ =
      (.undetermined, .undetermined)) ∧
    (fieldVerification.expected ⟨.established, .established, .negated, .established⟩ =
      (.established, .negated)) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, by decide, by decide⟩
  · simp only [fieldVerification, inScope]; cases f.lawfulAssignment <;> simp
  · simp only [fieldVerification, inScope]
    cases f.lawfulAssignment <;> simp [FactStatus.all, FactStatus.and_eq_established_iff]
  · exact (art24_verified_assignment_negated_iff _ _ _).1
  · exact (art24_verified_assignment_negated_iff _ _ _).2

/-- 第28条第1款：检查对象类别（人身、物品、场所）。 -/
@[legal_model, legal_non_action] inductive InspectionTarget where
  | person | item | site
  deriving DecidableEq

@[legal_model] def inspectionTargets : LegalModel (List InspectionTarget) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 28, "1"⟩,
        "国家安全机关调查间谍行为，经设区的市级以上国家安全机关负责人批准，可以依法对涉嫌间谍行为的人身、物品、场所进行检查。"⟩
     methods := [.literal]
     conclusion := "第28条第1款检查对象限涉嫌间谍行为的人身、物品、场所三类。"
     scopeNote := "检查女性身体另受第2款性别限制。" },
   [.person, .item, .site]⟩

@[legal_model] def inspectionTargetsMapping : LegalModel.EnumerationMapping inspectionTargets :=
  { entries := [("人身", [.person]), ("物品", [.item]), ("场所", [.site])] }

/-- 第28、29条：设区的市级以上国家安全机关负责人批准、人身检查及财产信息查询。 -/
@[legal_model] structure CityApprovalSearchFact where
  investigatingEspionage : FactStatus
  cityOrAboveChiefApproved : FactStatus
  targetSuspected : FactStatus
  target : InspectionTarget
  subjectIsFemale : FactStatus
  conductedByFemaleStaff : FactStatus

@[legal_model] def espionageInspection : LegalModel (CityApprovalSearchFact → FactStatus) :=
  ⟨{ source := inspectionTargets.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 28, "2"⟩,
        "检查女性身体的，应当由女性工作人员进行。"⟩,
        .relatedProvision, "第28条第2款规定检查女性身体的性别强制要求。"⟩]
     conclusion := "检查人身、物品、场所须在调查间谍行为中经设区的市级以上国家安全机关负责人批准且对象涉嫌；若检查对象为人身且被检查人为女性，还必须由女性工作人员进行。"
     scopeNote := "检查全程录音录像与二人以上共同要求见第31条。"
     externalFacts := ["调查间谍行为场景、设区的市级以上负责人批准、对象涉嫌关联、对象类别、被检查人性别及检查人员性别。"] },
   fun f =>
     let base := FactStatus.all [f.cityOrAboveChiefApproved, f.targetSuspected,
       .ofBool (decide (f.target ∈ inspectionTargets.expected))]
     let genderRule := match f.target with
       | .person => f.subjectIsFemale.not.or f.conductedByFemaleStaff
       | .item | .site => .established
     inScope f.investigatingEspionage (base.and genderRule)⟩

theorem art28_female_body_requires_female_staff (f : CityApprovalSearchFact)
    (hInv : f.investigatingEspionage = .established)
    (hTarget : f.target = .person) (hFemale : f.subjectIsFemale = .established)
    (hNotFemaleStaff : f.conductedByFemaleStaff = .negated) :
    espionageInspection.expected f = .negated := by
  have hdrop (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  simp [espionageInspection, inScope, hInv, hTarget, hFemale, hNotFemaleStaff,
    FactStatus.not, FactStatus.or, hdrop]

@[legal_model] def propertyInfoQuery :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 29, "1"⟩,
        "国家安全机关调查间谍行为，经设区的市级以上国家安全机关负责人批准，可以查询涉嫌间谍行为人员的相关财产信息。"⟩
     methods := [.literal]
     conclusion := "查询涉嫌间谍行为人员相关财产信息，须处于调查间谍行为场景、经设区的市级以上国家安全机关负责人批准，且对象为涉嫌间谍行为人员。"
     scopeNote := "仅核财产信息查询；查封、扣押、冻结另依第30条核定。"
     externalFacts := ["调查间谍行为场景、设区的市级以上国家安全机关负责人批准、涉嫌间谍行为人员身份。"] },
   fun investigating approved suspectedPerson =>
     inScope investigating (approved.and suspectedPerson)⟩

@[legal_model] def truthfulEvidenceProvision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 32, "1"⟩,
        "在国家安全机关调查了解有关间谍行为的情况、收集有关证据时，有关个人和组织应当如实提供，不得拒绝。"⟩
     methods := [.literal]
     conclusion := "国家安全机关调查了解间谍行为情况或收集证据时，有关个人和组织须如实提供且不得拒绝。"
     scopeNote := "本条适用于全部间谍行为调查（含尚不构成犯罪的间谍行为）；第60条第（二）项罚则主体范围差异另在责任模块对照。"
     externalFacts := ["调查了解间谍行为或收集证据场景、有关个人和组织身份、如实提供且未拒绝。"] },
   fun investigationScene relevantActor truthfulAndNotRefused =>
     inScope (investigationScene.and relevantActor) truthfulAndNotRefused⟩

@[legal_model] def foreignEntryBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 34, "1"⟩,
        "对入境后可能进行危害中华人民共和国国家安全活动的境外人员，国务院国家安全主管部门可以通知移民管理机构不准其入境。"⟩
     methods := [.literal]
     conclusion := "仅国务院国家安全主管部门可对入境后可能危害我国国家安全的境外人员通知移民管理机构不准入境。"
     scopeNote := "省级或设区的市级国家安全机关无本条通知权；不准入境情形消失时的撤销见第35条。"
     externalFacts := ["国务院国家安全主管部门身份、境外人员身份、入境后可能危害我国国家安全风险。"] },
   fun centralMss foreignNational securityRisk =>
     inScope (centralMss.and foreignNational) securityRisk⟩

theorem art23_lawful_power_iff (a b : FactStatus) :
    lawfulPowerExercise.expected a b = .established ↔ a = .established ∧ b = .established := by
  simp only [lawfulPowerExercise, inScope]; cases a <;> simp

theorem art29_property_query_iff (a b c : FactStatus) :
    propertyInfoQuery.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [propertyInfoQuery, inScope]; cases a <;> simp [FactStatus.and_eq_established_iff]

theorem art32_truthful_provision_iff (a b c : FactStatus) :
    truthfulEvidenceProvision.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [truthfulEvidenceProvision, inScope]
  cases a <;> cases b <;> simp [FactStatus.and]

theorem art34_foreign_entry_ban_iff (a b c : FactStatus) :
    foreignEntryBan.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [foreignEntryBan, inScope]
  cases a <;> cases b <;> simp [FactStatus.and]

/-! ## 二、网络间谍风险处置、技术侦察、涉密鉴定与立案侦查（第36至39条） -/

/-- 第36条第1款：网络间谍风险处置的七类法定措施。 -/
@[legal_model, legal_action] inductive CyberRiskMeasure where
  | patchVulnerability
  | hardenProtection
  | stopTransmission
  | removeProgramAndContent
  | suspendService
  | delistApp
  | shutWebsite
  deriving DecidableEq

@[legal_model] def ordinaryCyberMeasures : LegalModel (List CyberRiskMeasure) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 36, "1"⟩,
        "国家安全机关发现涉及间谍行为的网络信息内容或者网络攻击等风险，应当依照《中华人民共和国网络安全法》规定的职责分工，及时通报有关部门，由其依法处置或者责令电信业务经营者、互联网服务提供者及时采取修复漏洞、加固网络防护、停止传输、消除程序和内容、暂停相关服务、下架相关应用、关闭相关网站等措施，保存相关记录。情况紧急，不立即采取措施将对国家安全造成严重危害的，由国家安全机关责令有关单位修复漏洞、停止相关传输、暂停相关服务，并通报有关部门。"⟩
     methods := [.literal]
     conclusion := "常规路径下由有关部门依照网络安全法分工责令采取全部七项明列处置措施（含“等”开放列举）。"
     scopeNote := "紧急直令路径范围显著窄于常规路径，见下项模型。" },
   [.patchVulnerability, .hardenProtection, .stopTransmission, .removeProgramAndContent,
    .suspendService, .delistApp, .shutWebsite]⟩

@[legal_model] def ordinaryCyberMeasuresMapping :
    LegalModel.EnumerationMapping ordinaryCyberMeasures :=
  { entries := [
      ("修复漏洞", [.patchVulnerability]),
      ("加固网络防护", [.hardenProtection]),
      ("停止传输", [.stopTransmission]),
      ("消除程序和内容", [.removeProgramAndContent]),
      ("暂停相关服务", [.suspendService]),
      ("下架相关应用", [.delistApp]),
      ("关闭相关网站", [.shutWebsite])] }

@[legal_model] def emergencyDirectCyberMeasures : LegalModel (List CyberRiskMeasure) :=
  ⟨{ source := ordinaryCyberMeasures.reading.source
     methods := [.literal]
     conclusion := "情况紧急且不立即采取措施将对国家安全造成严重危害时，国家安全机关直接责令有关单位采取的措施明文限于修复漏洞、停止相关传输、暂停相关服务三项。"
     scopeNote := "紧急路径未列举加固网络防护、消除程序和内容、下架相关应用与关闭相关网站，亦未加“等”字兜底。" },
   [.patchVulnerability, .stopTransmission, .suspendService]⟩

@[legal_model] def emergencyDirectCyberMeasuresMapping :
    LegalModel.EnumerationMapping emergencyDirectCyberMeasures :=
  { entries := [
      ("修复漏洞", [.patchVulnerability]),
      ("停止相关传输", [.stopTransmission]),
      ("暂停相关服务", [.suspendService])] }

@[legal_model] def cyberRiskMeasureConcepts : LegalModel (CyberRiskMeasure → List Action) :=
  ⟨{ source := ordinaryCyberMeasures.reading.source
     methods := [.literal]
     conclusion := "七类网络处置措施分别对应采取防范处置或限制约束等抽象动作。"
     scopeNote := "仅作动作抽象映射，不扩大国家安全机关紧急直令权限。" },
   fun
   | .patchVulnerability => [.takeMeasure]
   | .hardenProtection => [.protect]
   | .stopTransmission => [.constrain]
   | .removeProgramAndContent => [.takeMeasure]
   | .suspendService => [.constrain]
   | .delistApp => [.constrain]
   | .shutWebsite => [.constrain]⟩

/-- 第36条：常规路径、紧急直令路径与风险消除后的恢复决定义务。 -/
@[legal_model] def cyberEspionageResponse :
    LegalModel (FactStatus → FactStatus → FactStatus → CyberRiskMeasure → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ordinaryCyberMeasures.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 36, "2"⟩,
        "经采取相关措施，上述信息内容或者风险已经消除的，国家安全机关和有关部门应当及时作出恢复相关传输和服务的决定。"⟩,
        .relatedProvision, "第36条第2款规定风险消除后及时作出恢复传输和服务的决定。"⟩]
     conclusion := "三项输出分别核对：常规路径通报有关部门并保存记录的条件、紧急直令路径（仅限三项措施且须通报有关部门）条件，以及风险已消除时及时作出恢复传输和服务决定的义务。"
     scopeNote := "紧急路径中对非三项明列措施直接责令的，第二项返回否定。"
     externalFacts := ["发现涉间谍网络信息内容或网络攻击风险、情况紧急且不立即处置将致严重危害、已通报有关部门、拟采取措施种类、风险是否已消除。"] },
   fun riskFound urgentSevereHarm notifiedDept m riskCleared =>
     let ordinaryOk := inScope riskFound
       (FactStatus.all [notifiedDept, .ofBool (decide (m ∈ ordinaryCyberMeasures.expected))])
     let emergencyOk := inScope riskFound
       (FactStatus.all [urgentSevereHarm, notifiedDept, .ofBool (decide (m ∈ emergencyDirectCyberMeasures.expected))])
     let restoreDue := inScope riskFound riskCleared
     (ordinaryOk, emergencyOk, restoreDue)⟩

/-- 第36条第1款严格范围差异定理：紧急直令三项措施是常规七项措施的真子集，
下架应用、关闭网站、消除程序内容与加固网络防护四项不得由国家安全机关绕过有关部门直接责令。 -/
theorem art36_emergency_scope_strict_subset (m : CyberRiskMeasure) :
    (m ∈ ordinaryCyberMeasures.expected ∧ m ∉ emergencyDirectCyberMeasures.expected) ↔
      (m = .hardenProtection ∨ m = .removeProgramAndContent ∨ m = .delistApp ∨ m = .shutWebsite) := by
  cases m <;> decide

theorem art36_emergency_rejects_unlisted_measure :
    (cyberEspionageResponse.expected .established .established .established .shutWebsite .negated).1 = .established ∧
    (cyberEspionageResponse.expected .established .established .established .shutWebsite .negated).2.1 = .negated ∧
    (cyberEspionageResponse.expected .established .established .established .stopTransmission .established).2.1 = .established ∧
    (cyberEspionageResponse.expected .established .established .established .stopTransmission .established).2.2 = .established := by
  decide

/-- 第37、38、39条：技术侦察与身份保护、涉密鉴定与危害评估、涉嫌犯罪立案侦查。 -/
@[legal_model] def techReconAndIdentityProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 37, "1"⟩,
        "国家安全机关因反间谍工作需要，根据国家有关规定，经过严格的批准手续，可以采取技术侦察措施和身份保护措施。"⟩
     methods := [.literal]
     conclusion := "采取技术侦察措施和身份保护措施，须同时满足反间谍工作需要、符合国家有关规定并经过严格批准手续。"
     scopeNote := "未经严格批准手续不得采取。"
     externalFacts := ["反间谍工作需要、符合国家有关规定、经过严格批准手续。"] },
   fun workNeed compliesWithRules strictApproval =>
     inScope workNeed (compliesWithRules.and strictApproval)⟩

@[legal_model] def secrecyAppraisalAndAssessment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 38, "1"⟩,
        "对违反本法规定，涉嫌犯罪，需要对有关事项是否属于国家秘密或者情报进行鉴定以及需要对危害后果进行评估的，由国家保密部门或者省、自治区、直辖市保密部门按照程序在一定期限内进行鉴定和组织评估。"⟩
     methods := [.literal]
     conclusion := "涉密/情报鉴定与危害后果评估的法定实施主体限于国家保密部门或省级保密部门，且须按程序在一定期限内完成。"
     scopeNote := "地市及县级保密部门不具有本条直接鉴定评估权限。"
     externalFacts := ["违反本法且涉嫌犯罪需鉴定评估、实施主体为国家或省级保密部门、按程序进行、在法定期限内。"] },
   fun needAppraisal nationalOrProvincialSecrecyDept procedural withinTerm =>
     inScope needAppraisal (FactStatus.all [nationalOrProvincialSecrecyDept, procedural, withinTerm])⟩

@[legal_model] def criminalCaseFilingTransfer :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 39, "1"⟩,
        "国家安全机关经调查，发现间谍行为涉嫌犯罪的，应当依照《中华人民共和国刑事诉讼法》的规定立案侦查。"⟩
     methods := [.literal]
     conclusion := "国家安全机关经调查发现间谍行为涉嫌犯罪的，应当依法依照刑事诉讼法立案侦查，不得以行政处罚替代刑事追诉。"
     scopeNote := "不替代刑事诉讼法关于立案与侦查程序的具体要件。"
     externalFacts := ["经调查发现间谍行为涉嫌犯罪、已依照刑事诉讼法立案侦查。"] },
   fun suspectedCrime filedPerCpl => inScope suspectedCrime filedPerCpl⟩

theorem art37_tech_recon_iff (a b c : FactStatus) :
    techReconAndIdentityProtection.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [techReconAndIdentityProtection, inScope]; cases a <;> simp [FactStatus.and_eq_established_iff]

theorem art38_secrecy_appraisal_iff (a b c d : FactStatus) :
    secrecyAppraisalAndAssessment.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp only [secrecyAppraisalAndAssessment, inScope]; cases a <;> simp [FactStatus.all, FactStatus.and_eq_established_iff]

theorem art39_criminal_filing_iff (a b : FactStatus) :
    criminalCaseFilingTransfer.expected a b = .established ↔
      a = .established ∧ b = .established := by
  simp only [criminalCaseFilingTransfer, inScope]; cases a <;> simp

/-! ## 三、保障与监督（第40至52条） -/

/-- 第40至45条：履职保护、物流电信协助、通行优先、场所进入、征用补偿与通关免检。 -/
@[legal_model] structure OperationalSafeguardFact where
  lawfulDutyExecution : FactStatus
  isLogisticsOrTelecomOrIsp : FactStatus
  supportAndAssistProvided : FactStatus
  urgentAssignment : FactStatus
  credentialsShown : FactStatus
  isRestrictedArea : FactStatus
  entryApproved : FactStatus
  workNeedForRequisition : FactStatus
  requisitionPerRules : FactStatus
  missionCompleted : FactStatus
  returnedOrRestored : FactStatus
  feePaid : FactStatus
  lossCaused : FactStatus
  compensationPaid : FactStatus
  customsRequestPerRules : FactStatus
  customsAssisted : FactStatus

@[legal_model] def staffDutyProtection : LegalModel (OperationalSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 40, "1"⟩,
        "国家安全机关工作人员依法履行职责，受法律保护。"⟩
     methods := [.literal]
     conclusion := "国家安全机关工作人员依法履行职责受法律保护。"
     scopeNote := "仅核对依法履职前提。"
     externalFacts := ["工作人员依法履职事实。"] },
   fun f => f.lawfulDutyExecution⟩

@[legal_model] def logisticsTelecomSupportDuty : LegalModel (OperationalSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 41, "1"⟩,
        "国家安全机关依法调查间谍行为，邮政、快递等物流运营单位和电信业务经营者、互联网服务提供者应当提供必要的支持和协助。"⟩
     methods := [.literal]
     conclusion := "国家安全机关依法调查间谍行为时，物流、电信与互联网服务主体负有提供必要支持协助义务。"
     scopeNote := "违反本条的法律责任见第58条。"
     externalFacts := ["依法调查间谍行为、物流/电信/互联网服务主体身份、提供必要支持协助事实。"] },
   fun f => inScope (f.lawfulDutyExecution.and f.isLogisticsOrTelecomOrIsp) f.supportAndAssistProvided⟩

@[legal_model] def urgentPriorityTransit : LegalModel (OperationalSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 42, "1"⟩,
        "国家安全机关工作人员因执行紧急任务需要，经出示工作证件，享有优先乘坐公共交通工具、优先通行等通行便利。"⟩
     methods := [.literal]
     conclusion := "执行紧急任务需要且出示工作证件时享有优先通行便利。"
     scopeNote := "非紧急任务不得援引本条优先通行。"
     externalFacts := ["紧急任务需要、出示工作证件。"] },
   fun f => inScope f.urgentAssignment f.credentialsShown⟩

@[legal_model] def siteAndRestrictedAreaEntry : LegalModel (OperationalSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 43, "1"⟩,
        "国家安全机关工作人员依法执行任务时，依照规定出示工作证件，可以进入有关场所、单位；根据国家有关规定，经过批准，出示工作证件，可以进入限制进入的有关地区、场所、单位。"⟩
     methods := [.literal]
     conclusion := "一般场所单位凭出示工作证件进入；限制进入地区场所单位则须额外经过批准。"
     scopeNote := "限制进入场所仅出示证件而未经批准不得进入。"
     externalFacts := ["依法执行任务、出示工作证件、是否属限制进入区域、是否经过批准。"] },
   fun f => inScope f.lawfulDutyExecution
     (f.credentialsShown.and (f.isRestrictedArea.not.or f.entryApproved))⟩

theorem art43_restricted_area_requires_approval (f : OperationalSafeguardFact)
    (hDuty : f.lawfulDutyExecution = .established) (hCred : f.credentialsShown = .established)
    (hRes : f.isRestrictedArea = .established) (hNoApp : f.entryApproved = .negated) :
    siteAndRestrictedAreaEntry.expected f = .negated := by
  simp [siteAndRestrictedAreaEntry, inScope, hDuty, hCred, hRes, hNoApp,
    FactStatus.not, FactStatus.or, FactStatus.and]

@[legal_model] def priorityUseAndRequisition :
    LegalModel (OperationalSafeguardFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 44, "1"⟩,
        "国家安全机关因反间谍工作需要，根据国家有关规定，可以优先使用或者依法征用国家机关、人民团体、企业事业组织和其他社会组织以及个人的交通工具、通信工具、场地和建筑物等，必要时可以设置相关工作场所和设施设备，任务完成后应当及时归还或者恢复原状，并依照规定支付相应费用；造成损失的，应当给予补偿。"⟩
     methods := [.literal]
     conclusion := "第一项核对优先使用或征用前提；第二项核对任务完成后及时归还恢复、支付费用及造成损失时给予补偿的履行。"
     scopeNote := "造成损失而未补偿则第二项为否定。"
     externalFacts := ["工作需要、符合规定、任务完成、归还恢复、支付费用、是否造成损失、已补偿。"] },
   fun f =>
     let reqOk := f.workNeedForRequisition.and f.requisitionPerRules
     let postMissionOk := inScope (reqOk.and f.missionCompleted)
       (FactStatus.all [f.returnedOrRestored, f.feePaid, f.lossCaused.not.or f.compensationPaid])
     (reqOk, postMissionOk)⟩

@[legal_model] def customsAndImmigrationExemption : LegalModel (OperationalSafeguardFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 45, "1"⟩,
        "国家安全机关因反间谍工作需要，根据国家有关规定，可以提请海关、移民管理等检查机关对有关人员提供通关便利，对有关资料、器材等予以免检。有关检查机关应当依法予以协助。"⟩
     methods := [.literal]
     conclusion := "国家安全机关因反间谍工作需要依规提请通关便利与免检的，有关检查机关应当依法协助。"
     scopeNote := "未核实工作需要与依规提请时返回未决。"
     externalFacts := ["工作需要、依规提请海关移民机关通关便利或免检、检查机关依法协助。"] },
   fun f => inScope (f.workNeedForRequisition.and f.customsRequestPerRules) f.customsAssisted⟩

theorem art40_staff_protection_iff (f : OperationalSafeguardFact) :
    staffDutyProtection.expected f = f.lawfulDutyExecution := rfl

theorem art41_logistics_support_iff (f : OperationalSafeguardFact) :
    logisticsTelecomSupportDuty.expected f = .established ↔
      f.lawfulDutyExecution = .established ∧ f.isLogisticsOrTelecomOrIsp = .established ∧
      f.supportAndAssistProvided = .established := by
  simp only [logisticsTelecomSupportDuty, inScope]
  cases f.lawfulDutyExecution <;> cases f.isLogisticsOrTelecomOrIsp <;> simp [FactStatus.and]

theorem art42_priority_transit_iff (f : OperationalSafeguardFact) :
    urgentPriorityTransit.expected f = .established ↔
      f.urgentAssignment = .established ∧ f.credentialsShown = .established := by
  simp only [urgentPriorityTransit, inScope]; cases f.urgentAssignment <;> simp

theorem art44_requisition_iff (f : OperationalSafeguardFact) :
    (priorityUseAndRequisition.expected f).1 = .established ↔
      f.workNeedForRequisition = .established ∧ f.requisitionPerRules = .established := by
  simp [priorityUseAndRequisition, FactStatus.and_eq_established_iff]

theorem art45_customs_exemption_iff (f : OperationalSafeguardFact) :
    customsAndImmigrationExemption.expected f = .established ↔
      f.workNeedForRequisition = .established ∧ f.customsRequestPerRules = .established ∧
      f.customsAssisted = .established := by
  simp only [customsAndImmigrationExemption, inScope]
  cases f.workNeedForRequisition <;> cases f.customsRequestPerRules <;> simp [FactStatus.and]

/-- 第46至51条：人身安全保护营救、财产补偿、安置、抚恤优待、科技创新、队伍培训与内部监督安全审查。 -/
@[legal_model] structure PersonnelWelfareAndOversightFact where
  staffOrAssistantInTask : FactStatus
  safetyThreatened : FactStatus
  exOfficioProtectedAndRescued : FactStatus
  supporterOrAssistant : FactStatus
  safetyInDanger : FactStatus
  requestedProtection : FactStatus
  requestedProtectionTaken : FactStatus
  propertyLossFromSupport : FactStatus
  propertyCompensated : FactStatus
  contributedAndNeedsResettlement : FactStatus
  resettlementAssisted : FactStatus
  injuredOrDeceasedInWork : FactStatus
  pensionAndBenefitsGranted : FactStatus
  techInnovationEncouraged : FactStatus
  talentAndTrainingPlanned : FactStatus
  internalSupervisionEnforced : FactStatus
  securityReviewConducted : FactStatus

@[legal_model] def personalSafetyAndPropertyCompensation :
    LegalModel (PersonnelWelfareAndOversightFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 46, "1"⟩,
        "国家安全机关工作人员因执行任务，或者个人因协助执行反间谍工作任务，本人或者其近亲属的人身安全受到威胁时，国家安全机关应当会同有关部门依法采取必要措施，予以保护、营救。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 46, "2"⟩,
         "个人因支持、协助反间谍工作，本人或者其近亲属的人身安全面临危险的，可以向国家安全机关请求予以保护。国家安全机关应当会同有关部门依法采取保护措施。"⟩,
         .relatedProvision, "第46条第2款规定支持协助者或其近亲属面临危险时的依请求保护。"⟩,
       ⟨⟨⟨.registered "cn_08_002", "2023-07-01", 46, "3"⟩,
         "个人和组织因支持、协助反间谍工作导致财产损失的，根据国家有关规定给予补偿。"⟩,
         .relatedProvision, "第46条第3款规定支持协助导致财产损失时的依法补偿。"⟩]
     conclusion := "分别核对：第1款因执行或协助执行任务受威胁时的依职权保护营救、第2款因支持协助面临危险提出请求时的保护措施、第3款因支持协助致财产损失的补偿。"
     scopeNote := "第1款不以当事人提出请求为前提；第2款保护对象不限于执行具体任务，涵盖一般支持协助。"
     externalFacts := ["身份与任务关联、受威胁/面临危险事实、请求事实、会同有关部门采取保护营救措施及财产补偿事实。"] },
   fun f =>
     (inScope (f.staffOrAssistantInTask.and f.safetyThreatened) f.exOfficioProtectedAndRescued,
      inScope (FactStatus.all [f.supporterOrAssistant, f.safetyInDanger, f.requestedProtection])
        f.requestedProtectionTaken,
      inScope (f.supporterOrAssistant.and f.propertyLossFromSupport) f.propertyCompensated)⟩

@[legal_model] def resettlementAssistance : LegalModel (PersonnelWelfareAndOversightFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 47, "1"⟩,
        "对为反间谍工作做出贡献并需要安置的人员，国家给予妥善安置。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 47, "2"⟩,
        "公安、民政、财政、卫生健康、教育、人力资源和社会保障、退役军人事务、医疗保障、移民管理等有关部门以及国有企业事业单位应当协助国家安全机关做好安置工作。"⟩,
        .relatedProvision, "第47条第2款列明九类协助安置部门与国有企事业单位。"⟩]
     conclusion := "为反间谍工作做出贡献并需要安置的人员，国家给予妥善安置并由有关部门与国有企事业单位协助。"
     scopeNote := "具体安置办法依国家有关规定核定。"
     externalFacts := ["做出贡献且需要安置、妥善安置及有关部门协助落实事实。"] },
   fun f => inScope f.contributedAndNeedsResettlement f.resettlementAssisted⟩

@[legal_model] def injuryAndDeathBenefits : LegalModel (PersonnelWelfareAndOversightFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 48, "1"⟩,
        "对因开展反间谍工作或者支持、协助反间谍工作导致伤残或者牺牲、死亡的人员，根据国家有关规定给予相应的抚恤优待。"⟩
     methods := [.literal]
     conclusion := "因开展或支持协助反间谍工作致伤残、牺牲、死亡的，依国家有关规定给予抚恤优待。"
     scopeNote := "具体抚恤标准依国家有关规定核定。"
     externalFacts := ["因开展或支持协助反间谍工作致伤残牺牲死亡、抚恤优待落实事实。"] },
   fun f => inScope f.injuredOrDeceasedInWork f.pensionAndBenefitsGranted⟩

@[legal_model] def techInnovationSupport : LegalModel (PersonnelWelfareAndOversightFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 49, "1"⟩,
        "国家鼓励反间谍领域科技创新，发挥科技在反间谍工作中的作用。"⟩
     methods := [.literal]
     conclusion := "国家鼓励反间谍领域科技创新并发挥科技作用。"
     scopeNote := "制度性支持评价。"
     externalFacts := ["反间谍科技创新鼓励与支持落实事实。"] },
   fun f => f.techInnovationEncouraged⟩

@[legal_model] def talentAndTrainingDuty : LegalModel (PersonnelWelfareAndOversightFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 50, "1"⟩,
        "国家安全机关应当加强反间谍专业力量人才队伍建设和专业训练，提升反间谍工作能力。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_002", "2023-07-01", 50, "2"⟩,
        "对国家安全机关工作人员应当有计划地进行政治、理论和业务培训。培训应当坚持理论联系实际、按需施教、讲求实效，提高专业能力。"⟩,
        .relatedProvision, "第50条第2款有计划政治理论业务培训职责。"⟩]
     conclusion := "国家安全机关须加强专业力量人才队伍建设、专业训练与有计划的政治理论业务培训。"
     scopeNote := "制度性履职评价。"
     externalFacts := ["专业力量人才队伍建设及有计划培训落实事实。"] },
   fun f => f.talentAndTrainingPlanned⟩

@[legal_model] def internalSupervisionAndSecurityReview :
    LegalModel (PersonnelWelfareAndOversightFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 51, "1"⟩,
        "国家安全机关应当严格执行内部监督和安全审查制度，对其工作人员遵守法律和纪律等情况进行监督，并依法采取必要措施，定期或者不定期进行安全审查。"⟩
     methods := [.literal]
     conclusion := "国家安全机关须同时严格执行内部监督制度与定期或不定期安全审查制度。"
     scopeNote := "仅执行内部监督或仅执行安全审查均不满足本条全部要求。"
     externalFacts := ["严格执行内部监督事实、依法定期或不定期开展安全审查事实。"] },
   fun f => f.internalSupervisionEnforced.and f.securityReviewConducted⟩

theorem art46_safety_protection_iff (f : PersonnelWelfareAndOversightFact) :
    (personalSafetyAndPropertyCompensation.expected f).1 = .established ↔
      f.staffOrAssistantInTask = .established ∧ f.safetyThreatened = .established ∧
      f.exOfficioProtectedAndRescued = .established := by
  simp only [personalSafetyAndPropertyCompensation, inScope]
  cases f.staffOrAssistantInTask <;> cases f.safetyThreatened <;> simp [FactStatus.and]

theorem art47_resettlement_iff (f : PersonnelWelfareAndOversightFact) :
    resettlementAssistance.expected f = .established ↔
      f.contributedAndNeedsResettlement = .established ∧ f.resettlementAssisted = .established := by
  simp only [resettlementAssistance, inScope]; cases f.contributedAndNeedsResettlement <;> simp

theorem art48_benefits_iff (f : PersonnelWelfareAndOversightFact) :
    injuryAndDeathBenefits.expected f = .established ↔
      f.injuredOrDeceasedInWork = .established ∧ f.pensionAndBenefitsGranted = .established := by
  simp only [injuryAndDeathBenefits, inScope]; cases f.injuredOrDeceasedInWork <;> simp

theorem art49_tech_innovation_iff (f : PersonnelWelfareAndOversightFact) :
    techInnovationSupport.expected f = f.techInnovationEncouraged := rfl

theorem art50_talent_training_iff (f : PersonnelWelfareAndOversightFact) :
    talentAndTrainingDuty.expected f = f.talentAndTrainingPlanned := rfl

theorem art51_internal_oversight_iff (f : PersonnelWelfareAndOversightFact) :
    internalSupervisionAndSecurityReview.expected f = .established ↔
      f.internalSupervisionEnforced = .established ∧ f.securityReviewConducted = .established := by
  simp [internalSupervisionAndSecurityReview, FactStatus.and_eq_established_iff]

/-- 第52条第2款：受反压制、反打击报复保护的两类法定主体。 -/
@[legal_model, legal_non_action] inductive AntiRetaliationSubject where
  | supporterOrAssistant
  | lawfulComplainantOrAccuser
  deriving DecidableEq

@[legal_model] def antiRetaliationSubjects : LegalModel (List AntiRetaliationSubject) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 52, "2"⟩,
        "对支持、协助国家安全机关工作或者依法检举、控告的个人和组织，任何个人和组织不得压制和打击报复。"⟩
     methods := [.literal]
     conclusion := "第52条第2款明文保护两类主体：支持协助国家安全机关工作者，以及依法检举控告国家安全机关违法行为者。"
     scopeNote := "第60条第（六）项行政罚则仅列明第一类主体，该跨条差异在责任模块单独形式化对照。" },
   [.supporterOrAssistant, .lawfulComplainantOrAccuser]⟩

@[legal_model] def antiRetaliationSubjectsMapping :
    LegalModel.EnumerationMapping antiRetaliationSubjects :=
  { entries := [
      ("支持、协助国家安全机关工作", [.supporterOrAssistant]),
      ("依法检举、控告", [.lawfulComplainantOrAccuser])] }

/-- 第52条第1、2款：检举控告受理查清告知义务与反压制打击报复禁令。 -/
@[legal_model] structure ComplaintAndAntiRetaliationFact where
  mssMisconductAlleged : FactStatus
  complaintFiledToCompetentOrgan : FactStatus
  factsClarifiedTimely : FactStatus
  handledLawfully : FactStatus
  resultNotifiedTimely : FactStatus
  protectedRole : AntiRetaliationSubject
  suppressed : FactStatus
  retaliated : FactStatus

@[legal_model] def complaintAndAntiRetaliation :
    LegalModel (ComplaintAndAntiRetaliationFact → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_002", "2023-07-01", 52, "1"⟩,
        "任何个人和组织对国家安全机关及其工作人员超越职权、滥用职权和其他违法行为，都有权向上级国家安全机关或者监察机关、人民检察院等有关部门检举、控告。受理检举、控告的国家安全机关或者监察机关、人民检察院等有关部门应当及时查清事实，依法处理，并将处理结果及时告知检举人、控告人。"⟩
     methods := [.literal]
     supporting := [⟨antiRetaliationSubjects.reading.source, .relatedProvision,
        "第52条第2款反压制和反打击报复禁令。"⟩]
     conclusion := "第一项核对受理检举控告机关及时查清事实、依法处理并及时告知结果的三项义务；第二项核对针对两类受保护主体均不得压制或打击报复。"
     scopeNote := "不论受保护主体属于支持协助者还是检举控告者，只要存在压制或打击报复即违反第52条第2款。"
     externalFacts := ["越权滥权违法检举事实、受理机关及时查清依法处理与告知事实、压制与打击报复事实。"] },
   fun f =>
     let handlingOk := inScope (f.mssMisconductAlleged.and f.complaintFiledToCompetentOrgan)
       (FactStatus.all [f.factsClarifiedTimely, f.handledLawfully, f.resultNotifiedTimely])
     let noRetaliation := inScope (.ofBool (decide (f.protectedRole ∈ antiRetaliationSubjects.expected)))
       (f.suppressed.or f.retaliated).not
     (handlingOk, noRetaliation)⟩

theorem art52_protects_complainants_and_assistants (f : ComplaintAndAntiRetaliationFact) :
    (complaintAndAntiRetaliation.expected f).2 = .negated ↔
      f.suppressed = .established ∨ f.retaliated = .established := by
  have hmem : FactStatus.ofBool (decide (f.protectedRole ∈ antiRetaliationSubjects.expected)) = .established := by
    cases f.protectedRole <;> decide
  simp only [complaintAndAntiRetaliation, hmem, inScope]
  cases f.suppressed <;> cases f.retaliated <;> decide

-- 回归检验：核对第23–24、28–29、32、34、36–52条全部23个主法源定位无错位
example :
    [lawfulPowerExercise.reading.source, fieldVerification.reading.source,
     inspectionTargets.reading.source, propertyInfoQuery.reading.source,
     truthfulEvidenceProvision.reading.source, foreignEntryBan.reading.source,
     ordinaryCyberMeasures.reading.source, techReconAndIdentityProtection.reading.source,
     secrecyAppraisalAndAssessment.reading.source, criminalCaseFilingTransfer.reading.source,
     staffDutyProtection.reading.source, logisticsTelecomSupportDuty.reading.source,
     urgentPriorityTransit.reading.source, siteAndRestrictedAreaEntry.reading.source,
     priorityUseAndRequisition.reading.source, customsAndImmigrationExemption.reading.source,
     personalSafetyAndPropertyCompensation.reading.source, resettlementAssistance.reading.source,
     injuryAndDeathBenefits.reading.source, techInnovationSupport.reading.source,
     talentAndTrainingDuty.reading.source, internalSupervisionAndSecurityReview.reading.source,
     complaintAndAntiRetaliation.reading.source, antiRetaliationSubjects.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(23, "1"), (24, "1"), (28, "1"), (29, "1"), (32, "1"), (34, "1"), (36, "1"),
     (37, "1"), (38, "1"), (39, "1"), (40, "1"), (41, "1"), (42, "1"), (43, "1"),
     (44, "1"), (45, "1"), (46, "1"), (47, "1"), (48, "1"), (49, "1"), (50, "1"),
     (51, "1"), (52, "1"), (52, "2")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art23_lawful_power_negated_iff (a b : FactStatus) :
    (lawfulPowerExercise.expected a b = .negated ↔ a = .established ∧ b = .negated) ∧
    (a ≠ .established → lawfulPowerExercise.expected a b = .undetermined) := by
  constructor
  · cases a <;> simp [lawfulPowerExercise, inScope]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art28_espionage_inspection_tristate_iff (f : CityApprovalSearchFact) :
    (f.investigatingEspionage ≠ .established → espionageInspection.expected f = .undetermined) ∧
    (espionageInspection.expected f = .established ↔
      f.investigatingEspionage = .established ∧
      f.cityOrAboveChiefApproved = .established ∧
      f.targetSuspected = .established ∧
      (f.target ≠ .person ∨ f.subjectIsFemale = .negated ∨ f.conductedByFemaleStaff = .established)) ∧
    (espionageInspection.expected f = .negated ↔
      f.investigatingEspionage = .established ∧
      (f.cityOrAboveChiefApproved = .negated ∨
       f.targetSuspected = .negated ∨
       (f.target = .person ∧ f.subjectIsFemale = .established ∧ f.conductedByFemaleStaff = .negated))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases hi : f.investigatingEspionage
    · exact absurd hi hne
    · simp [espionageInspection, inScope, hi]
    · simp [espionageInspection, inScope, hi]
  · cases hi : f.investigatingEspionage <;> cases ht : f.target <;>
      simp [espionageInspection, inspectionTargets, inScope, hi, ht, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
        FactStatus.not_eq_established_iff, FactStatus.ofBool_eq_established_iff, and_assoc]
  · cases hi : f.investigatingEspionage <;> cases ht : f.target <;>
      simp [espionageInspection, inspectionTargets, inScope, hi, ht, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
        FactStatus.not_eq_negated_iff, FactStatus.ofBool_eq_negated_iff, or_assoc]

theorem art29_property_query_negated_iff (a b c : FactStatus) :
    (propertyInfoQuery.expected a b c = .negated ↔
      a = .established ∧ (b = .negated ∨ c = .negated)) ∧
    (a ≠ .established → propertyInfoQuery.expected a b c = .undetermined) := by
  constructor
  · cases a <;> simp [propertyInfoQuery, inScope, FactStatus.and_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art32_truthful_provision_negated_iff (a b c : FactStatus) :
    (truthfulEvidenceProvision.expected a b c = .negated ↔
      a = .established ∧ b = .established ∧ c = .negated) ∧
    (a ≠ .established ∨ b ≠ .established →
      truthfulEvidenceProvision.expected a b c = .undetermined) := by
  constructor
  · cases a <;> cases b <;> simp [truthfulEvidenceProvision, inScope, FactStatus.and]
  · intro hne
    cases a <;> cases b <;> simp [truthfulEvidenceProvision, inScope, FactStatus.and] at hne ⊢

theorem art34_foreign_entry_ban_negated_iff (a b c : FactStatus) :
    (foreignEntryBan.expected a b c = .negated ↔
      a = .established ∧ b = .established ∧ c = .negated) ∧
    (a ≠ .established ∨ b ≠ .established → foreignEntryBan.expected a b c = .undetermined) := by
  constructor
  · cases a <;> cases b <;> simp [foreignEntryBan, inScope, FactStatus.and]
  · intro hne
    cases a <;> cases b <;> simp [foreignEntryBan, inScope, FactStatus.and] at hne ⊢

theorem art34_foreign_entry_ban_tristate_iff (a b c : FactStatus) :
    (foreignEntryBan.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (foreignEntryBan.expected a b c = .negated ↔
      a = .established ∧ b = .established ∧ c = .negated) ∧
    (a ≠ .established ∨ b ≠ .established → foreignEntryBan.expected a b c = .undetermined) ∧
    (foreignEntryBan.expected .established .established c = c) := by
  refine ⟨art34_foreign_entry_ban_iff a b c, (art34_foreign_entry_ban_negated_iff a b c).1,
    (art34_foreign_entry_ban_negated_iff a b c).2, ?_⟩
  cases c <;> decide

theorem art36_cyber_espionage_response_tristate_iff (r u n : FactStatus)
    (m : CyberRiskMeasure) (cl : FactStatus) :
    (r ≠ .established → cyberEspionageResponse.expected r u n m cl = (.undetermined, .undetermined, .undetermined)) ∧
    ((cyberEspionageResponse.expected r u n m cl).1 = .established ↔
      r = .established ∧ n = .established) ∧
    ((cyberEspionageResponse.expected r u n m cl).1 = .negated ↔
      r = .established ∧ n = .negated) ∧
    ((cyberEspionageResponse.expected r u n m cl).2.1 = .established ↔
      r = .established ∧ u = .established ∧ n = .established ∧
      (m = .patchVulnerability ∨ m = .stopTransmission ∨ m = .suspendService)) ∧
    ((cyberEspionageResponse.expected r u n m cl).2.1 = .negated ↔
      r = .established ∧
      (u = .negated ∨ n = .negated ∨
       (m ≠ .patchVulnerability ∧ m ≠ .stopTransmission ∧ m ≠ .suspendService))) ∧
    ((cyberEspionageResponse.expected r u n m cl).2.2 = .established ↔
      r = .established ∧ cl = .established) ∧
    ((cyberEspionageResponse.expected r u n m cl).2.2 = .negated ↔
      r = .established ∧ cl = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases r
    · exact absurd rfl hne
    · rfl
    · rfl
  · cases r <;> cases m <;>
      simp [cyberEspionageResponse, ordinaryCyberMeasures, inScope, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]
  · cases r <;> cases m <;>
      simp [cyberEspionageResponse, ordinaryCyberMeasures, inScope, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  · cases r <;> cases m <;>
      simp [cyberEspionageResponse, emergencyDirectCyberMeasures, inScope, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]
  · cases r <;> cases m <;>
      simp [cyberEspionageResponse, emergencyDirectCyberMeasures, inScope, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  · cases r <;> simp [cyberEspionageResponse, inScope]
  · cases r <;> simp [cyberEspionageResponse, inScope]

theorem art37_tech_recon_negated_iff (a b c : FactStatus) :
    (techReconAndIdentityProtection.expected a b c = .negated ↔
      a = .established ∧ (b = .negated ∨ c = .negated)) ∧
    (a ≠ .established → techReconAndIdentityProtection.expected a b c = .undetermined) := by
  constructor
  · cases a <;> simp [techReconAndIdentityProtection, inScope, FactStatus.and_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art38_secrecy_appraisal_negated_iff (a b c d : FactStatus) :
    (secrecyAppraisalAndAssessment.expected a b c d = .negated ↔
      a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated)) ∧
    (a ≠ .established → secrecyAppraisalAndAssessment.expected a b c d = .undetermined) := by
  constructor
  · cases a <;>
      simp [secrecyAppraisalAndAssessment, inScope, FactStatus.all, FactStatus.and_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art39_criminal_filing_negated_iff (a b : FactStatus) :
    (criminalCaseFilingTransfer.expected a b = .negated ↔ a = .established ∧ b = .negated) ∧
    (a ≠ .established → criminalCaseFilingTransfer.expected a b = .undetermined) := by
  constructor
  · cases a <;> simp [criminalCaseFilingTransfer, inScope]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art41_logistics_support_negated_iff (f : OperationalSafeguardFact) :
    (logisticsTelecomSupportDuty.expected f = .negated ↔
      f.lawfulDutyExecution = .established ∧
      f.isLogisticsOrTelecomOrIsp = .established ∧
      f.supportAndAssistProvided = .negated) ∧
    (f.lawfulDutyExecution ≠ .established ∨ f.isLogisticsOrTelecomOrIsp ≠ .established →
      logisticsTelecomSupportDuty.expected f = .undetermined) := by
  constructor
  · cases h1 : f.lawfulDutyExecution <;> cases h2 : f.isLogisticsOrTelecomOrIsp <;>
      simp [logisticsTelecomSupportDuty, inScope, h1, h2, FactStatus.and]
  · intro hne
    cases h1 : f.lawfulDutyExecution <;> cases h2 : f.isLogisticsOrTelecomOrIsp <;>
      simp [logisticsTelecomSupportDuty, inScope, h1, h2, FactStatus.and] at hne ⊢

theorem art42_priority_transit_negated_iff (f : OperationalSafeguardFact) :
    (urgentPriorityTransit.expected f = .negated ↔
      f.urgentAssignment = .established ∧ f.credentialsShown = .negated) ∧
    (f.urgentAssignment ≠ .established → urgentPriorityTransit.expected f = .undetermined) := by
  constructor
  · cases hu : f.urgentAssignment <;> simp [urgentPriorityTransit, inScope, hu]
  · intro hne
    cases hu : f.urgentAssignment
    · exact absurd hu hne
    · simp [urgentPriorityTransit, inScope, hu]
    · simp [urgentPriorityTransit, inScope, hu]

theorem art43_site_and_restricted_area_tristate_iff (f : OperationalSafeguardFact) :
    (f.lawfulDutyExecution ≠ .established → siteAndRestrictedAreaEntry.expected f = .undetermined) ∧
    (siteAndRestrictedAreaEntry.expected f = .established ↔
      f.lawfulDutyExecution = .established ∧ f.credentialsShown = .established ∧
      (f.isRestrictedArea = .negated ∨ f.entryApproved = .established)) ∧
    (siteAndRestrictedAreaEntry.expected f = .negated ↔
      f.lawfulDutyExecution = .established ∧
      (f.credentialsShown = .negated ∨
       (f.isRestrictedArea = .established ∧ f.entryApproved = .negated))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases hd : f.lawfulDutyExecution
    · exact absurd hd hne
    · simp [siteAndRestrictedAreaEntry, inScope, hd]
    · simp [siteAndRestrictedAreaEntry, inScope, hd]
  · cases hd : f.lawfulDutyExecution <;>
      simp [siteAndRestrictedAreaEntry, inScope, hd, FactStatus.and_eq_established_iff,
        FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]
  · cases hd : f.lawfulDutyExecution <;>
      simp [siteAndRestrictedAreaEntry, inScope, hd, FactStatus.and_eq_negated_iff,
        FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art44_requisition_tristate_iff (f : OperationalSafeguardFact) :
    ((priorityUseAndRequisition.expected f).1 = .negated ↔
      f.workNeedForRequisition = .negated ∨ f.requisitionPerRules = .negated) ∧
    ((priorityUseAndRequisition.expected f).2 = .established ↔
      f.workNeedForRequisition = .established ∧ f.requisitionPerRules = .established ∧
      f.missionCompleted = .established ∧ f.returnedOrRestored = .established ∧
      f.feePaid = .established ∧
      (f.lossCaused = .negated ∨ f.compensationPaid = .established)) ∧
    ((priorityUseAndRequisition.expected f).2 = .negated ↔
      f.workNeedForRequisition = .established ∧ f.requisitionPerRules = .established ∧
      f.missionCompleted = .established ∧
      (f.returnedOrRestored = .negated ∨ f.feePaid = .negated ∨
       (f.lossCaused = .established ∧ f.compensationPaid = .negated))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [priorityUseAndRequisition, FactStatus.and_eq_negated_iff]
  · have hIn : ∀ d r : FactStatus, inScope d r = .established ↔ d = .established ∧ r = .established := by
      intro d r; cases d <;> simp [inScope]
    simp [priorityUseAndRequisition, hIn, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
      FactStatus.not_eq_established_iff, and_assoc]
  · have hIn : ∀ d r : FactStatus, inScope d r = .negated ↔ d = .established ∧ r = .negated := by
      intro d r; cases d <;> simp [inScope]
    simp [priorityUseAndRequisition, hIn, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff, and_assoc]

theorem art45_customs_exemption_negated_iff (f : OperationalSafeguardFact) :
    (customsAndImmigrationExemption.expected f = .negated ↔
      f.workNeedForRequisition = .established ∧
      f.customsRequestPerRules = .established ∧
      f.customsAssisted = .negated) ∧
    (f.workNeedForRequisition ≠ .established ∨ f.customsRequestPerRules ≠ .established →
      customsAndImmigrationExemption.expected f = .undetermined) := by
  constructor
  · cases h1 : f.workNeedForRequisition <;> cases h2 : f.customsRequestPerRules <;>
      simp [customsAndImmigrationExemption, inScope, h1, h2, FactStatus.and]
  · intro hne
    cases h1 : f.workNeedForRequisition <;> cases h2 : f.customsRequestPerRules <;>
      simp [customsAndImmigrationExemption, inScope, h1, h2, FactStatus.and] at hne ⊢

theorem art46_safety_protection_tristate_iff (f : PersonnelWelfareAndOversightFact) :
    ((personalSafetyAndPropertyCompensation.expected f).1 = .negated ↔
      f.staffOrAssistantInTask = .established ∧
      f.safetyThreatened = .established ∧
      f.exOfficioProtectedAndRescued = .negated) ∧
    ((personalSafetyAndPropertyCompensation.expected f).2.1 = .established ↔
      f.supporterOrAssistant = .established ∧ f.safetyInDanger = .established ∧
      f.requestedProtection = .established ∧ f.requestedProtectionTaken = .established) ∧
    ((personalSafetyAndPropertyCompensation.expected f).2.1 = .negated ↔
      f.supporterOrAssistant = .established ∧ f.safetyInDanger = .established ∧
      f.requestedProtection = .established ∧ f.requestedProtectionTaken = .negated) ∧
    ((personalSafetyAndPropertyCompensation.expected f).2.2 = .established ↔
      f.supporterOrAssistant = .established ∧ f.propertyLossFromSupport = .established ∧
      f.propertyCompensated = .established) ∧
    ((personalSafetyAndPropertyCompensation.expected f).2.2 = .negated ↔
      f.supporterOrAssistant = .established ∧ f.propertyLossFromSupport = .established ∧
      f.propertyCompensated = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases h1 : f.staffOrAssistantInTask <;> cases h2 : f.safetyThreatened <;>
      simp [personalSafetyAndPropertyCompensation, inScope, h1, h2, FactStatus.and]
  · cases h1 : f.supporterOrAssistant <;> cases h2 : f.safetyInDanger <;>
    cases h3 : f.requestedProtection <;>
      simp [personalSafetyAndPropertyCompensation, inScope, h1, h2, h3, FactStatus.all, FactStatus.and]
  · cases h1 : f.supporterOrAssistant <;> cases h2 : f.safetyInDanger <;>
    cases h3 : f.requestedProtection <;>
      simp [personalSafetyAndPropertyCompensation, inScope, h1, h2, h3, FactStatus.all, FactStatus.and]
  · cases h1 : f.supporterOrAssistant <;> cases h2 : f.propertyLossFromSupport <;>
      simp [personalSafetyAndPropertyCompensation, inScope, h1, h2, FactStatus.and]
  · cases h1 : f.supporterOrAssistant <;> cases h2 : f.propertyLossFromSupport <;>
      simp [personalSafetyAndPropertyCompensation, inScope, h1, h2, FactStatus.and]

theorem art47_resettlement_negated_iff (f : PersonnelWelfareAndOversightFact) :
    (resettlementAssistance.expected f = .negated ↔
      f.contributedAndNeedsResettlement = .established ∧ f.resettlementAssisted = .negated) ∧
    (f.contributedAndNeedsResettlement ≠ .established →
      resettlementAssistance.expected f = .undetermined) := by
  constructor
  · cases hc : f.contributedAndNeedsResettlement <;> simp [resettlementAssistance, inScope, hc]
  · intro hne
    cases hc : f.contributedAndNeedsResettlement
    · exact absurd hc hne
    · simp [resettlementAssistance, inScope, hc]
    · simp [resettlementAssistance, inScope, hc]

theorem art48_benefits_negated_iff (f : PersonnelWelfareAndOversightFact) :
    (injuryAndDeathBenefits.expected f = .negated ↔
      f.injuredOrDeceasedInWork = .established ∧ f.pensionAndBenefitsGranted = .negated) ∧
    (f.injuredOrDeceasedInWork ≠ .established → injuryAndDeathBenefits.expected f = .undetermined) := by
  constructor
  · cases hi : f.injuredOrDeceasedInWork <;> simp [injuryAndDeathBenefits, inScope, hi]
  · intro hne
    cases hi : f.injuredOrDeceasedInWork
    · exact absurd hi hne
    · simp [injuryAndDeathBenefits, inScope, hi]
    · simp [injuryAndDeathBenefits, inScope, hi]

theorem art51_internal_oversight_negated_iff (f : PersonnelWelfareAndOversightFact) :
    internalSupervisionAndSecurityReview.expected f = .negated ↔
      f.internalSupervisionEnforced = .negated ∨ f.securityReviewConducted = .negated := by
  simp [internalSupervisionAndSecurityReview, FactStatus.and_eq_negated_iff]

theorem art52_complaint_and_anti_retaliation_tristate_iff (f : ComplaintAndAntiRetaliationFact) :
    ((complaintAndAntiRetaliation.expected f).1 = .established ↔
      f.mssMisconductAlleged = .established ∧ f.complaintFiledToCompetentOrgan = .established ∧
      f.factsClarifiedTimely = .established ∧ f.handledLawfully = .established ∧
      f.resultNotifiedTimely = .established) ∧
    ((complaintAndAntiRetaliation.expected f).1 = .negated ↔
      f.mssMisconductAlleged = .established ∧ f.complaintFiledToCompetentOrgan = .established ∧
      (f.factsClarifiedTimely = .negated ∨ f.handledLawfully = .negated ∨
       f.resultNotifiedTimely = .negated)) ∧
    ((complaintAndAntiRetaliation.expected f).2 = .established ↔
      f.suppressed = .negated ∧ f.retaliated = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · have hIn : ∀ d r : FactStatus, inScope d r = .established ↔ d = .established ∧ r = .established := by
      intro d r; cases d <;> simp [inScope]
    simp [complaintAndAntiRetaliation, hIn, FactStatus.all,
      FactStatus.and_eq_established_iff, and_assoc]
  · have hIn : ∀ d r : FactStatus, inScope d r = .negated ↔ d = .established ∧ r = .negated := by
      intro d r; cases d <;> simp [inScope]
    simp [complaintAndAntiRetaliation, hIn, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc]
  · cases hr : f.protectedRole <;>
      simp [complaintAndAntiRetaliation, antiRetaliationSubjects, inScope, hr,
        FactStatus.ofBool, FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff]

end CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.CounterEspionageInvestigationAndSafeguards
