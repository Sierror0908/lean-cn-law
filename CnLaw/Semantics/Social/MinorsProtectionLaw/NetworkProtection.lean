import CnLaw.Semantics.Social.MinorsProtectionLaw.Editions

/-!
# 《中华人民共和国未成年人保护法》第五章 网络保护（第 64–80 条）

本模块形式化《中华人民共和国未成年人保护法》（2024-04-26 第二次修正版）第五章网络保护全部
17 个条文（第 64–80 条），涵盖：
- 四方网络素养宣传教育（第 64 条）、健康网络内容及专用技术研发鼓励（第 65 条）、网信等部门监管惩处（第 66 条）及分龄不良信息标准会同制定（第 67 条）；
- 防沉迷监管与严禁侵害身心健康方式干预沉迷（第 68 条）；
- 公益上网设施安全技术措施与智能终端制造销售者“预装或显著告知”二选一义务（第 69 条）；
- 手机等终端未经允许禁入课堂及校内统一管理、发现沉迷及时告知监护人（第 70 条）、监护人网络素养与保护软件引导（第 71 条）；
- 不满十四周岁未成年人个人信息处理须经监护人同意（法定例外除外）及更正删除响应（第 72 条）；
- 私密信息发布及时提示与保护（第 73 条）、防沉迷时间权限消费管理与在线教育禁插游戏链接和广告（第 74 条）；
- 网络游戏审批、实名认证、分类适龄提示及精确跨午夜宵禁时段 22:00–次日 08:00（第 75 条）；
- 网络直播发布者账号注册年龄分档（未满 16 岁禁注、年满 16 岁须认证且监护人同意）（第 76 条）；
- 网络欺凌绝对禁令与“通知—必要处置”义务（第 77 条）、便捷有效投诉举报渠道（第 78 条）、公众举报权（第 79 条）；
- 网络服务提供者三级递进处置义务（可能影响未提示禁传 vs 危害内容立即停传删屏报网信公安 vs 涉违法犯罪立即停服报公安）（第 80 条）。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.NetworkProtection

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw

/-! ## 第 64–68 条：网络素养、部门监管、分龄标准与反侵害干预 -/

/-- 第 64 条：国家、社会、学校和家庭加强网络素养宣传教育并保障网络空间合法权益。 -/
@[legal_model] def networkLiteracyEducation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 64) "1"
       "国家、社会、学校和家庭应当加强未成年人网络素养宣传教育，培养和提高未成年人的网络素养，增强未成年人科学、文明、安全、合理使用网络的意识和能力，保障未成年人在网络空间的合法权益。"
     methods := [.literal]
     conclusion := "四类主体负有加强网络素养教育与保障未成年人网络空间合法权益的双重职责。"
     scopeNote := "仅核验职责要素，不替代具体行政执法处分。"
     externalFacts := ["四方主体身份、网络素养宣教落实及网络权益保障情况。"] },
   fun isObligatedParty conductsLiteracyEd safeguardsOnlineRights =>
     checked isObligatedParty (conductsLiteracyEd.and safeguardsOnlineRights)⟩

theorem art64_literacy_duty_iff (p c s : FactStatus) :
    (networkLiteracyEducation.expected p c s = .established ↔
      p = .established ∧ c = .established ∧ s = .established) ∧
    (networkLiteracyEducation.expected p c s = .negated ↔
      p = .established ∧ (c = .negated ∨ s = .negated)) := by
  cases p <;> cases c <;> cases s <;> decide

/-- 第 65 条：国家鼓励和支持健康网络内容创作传播以及面向未成年人的专用网络技术、产品、服务。 -/
@[legal_model] def healthyOnlineContentSupport :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 65) "1"
       "国家鼓励和支持有利于未成年人健康成长的网络内容的创作与传播，鼓励和支持专门以未成年人为服务对象、适合未成年人身心健康特点的网络技术、产品、服务的研发、生产和使用。"
     methods := [.literal]
     conclusion := "符合健康网络内容或适龄专用技术产品服务之一，即属国家鼓励支持范围。"
     scopeNote := "属于产业与内容促进条款。"
     externalFacts := ["是否属健康网络内容或适龄专用技术产品服务。"] },
   fun healthyContent minorSpecificTechProduct =>
     healthyContent.or minorSpecificTechProduct⟩

theorem art65_online_support_iff (a b : FactStatus) :
    (healthyOnlineContentSupport.expected a b = .established ↔
      a = .established ∨ b = .established) ∧
    (healthyOnlineContentSupport.expected a b = .negated ↔
      a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> decide

/-- 第 66 条：网信部门及其他有关部门加强监督检查并依法惩处网络危害活动。 -/
@[legal_model] def cyberspaceSupervisionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 66) "1"
       "网信部门及其他有关部门应当加强对未成年人网络保护工作的监督检查，依法惩处利用网络从事危害未成年人身心健康的活动，为未成年人提供安全、健康的网络环境。"
     methods := [.literal]
     conclusion := "网信及有关部门须同时履行监督检查与依法惩处两项职责。"
     scopeNote := "具体行政处罚幅度另见第 127 条。"
     externalFacts := ["网信或有关部门身份、监督检查与依法惩处落实情况。"] },
   fun isCyberspaceOrRelevantDept supervises punishesHarmfulActivities =>
     checked isCyberspaceOrRelevantDept (supervises.and punishesHarmfulActivities)⟩

theorem art66_cyberspace_supervision_iff (d s p : FactStatus) :
    (cyberspaceSupervisionDuty.expected d s p = .established ↔
      d = .established ∧ s = .established ∧ p = .established) ∧
    (cyberspaceSupervisionDuty.expected d s p = .negated ↔
      d = .established ∧ (s = .negated ∨ p = .negated)) := by
  cases d <;> cases s <;> cases p <;> decide

/-- 第 67 条：网信部门会同公安、文旅、新闻出版、电影、广电等部门按不同年龄阶段确定可能影响身心健康网络信息标准。 -/
@[legal_model] def ageTieredContentStandards :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 67) "1"
       "网信部门会同公安、文化和旅游、新闻出版、电影、广播电视等部门根据保护不同年龄阶段未成年人的需要，确定可能影响未成年人身心健康网络信息的种类、范围和判断标准。"
     methods := [.literal]
     conclusion := "标准制定须满足多部门会同与分年龄阶段划分两项核心程序与实体要件。"
     scopeNote := "配套细则详见《未成年人网络保护条例》第三章。"
     externalFacts := ["是否由网信部门会同相关法定部门、是否分年龄阶段确定种类范围和判断标准。"] },
   fun jointDepartments ageDifferentiated definesCategoryScopeStandards =>
     jointDepartments.and (ageDifferentiated.and definesCategoryScopeStandards)⟩

theorem art67_joint_standards_iff (j a d : FactStatus) :
    (ageTieredContentStandards.expected j a d = .established ↔
      j = .established ∧ a = .established ∧ d = .established) ∧
    (ageTieredContentStandards.expected j a d = .negated ↔
      j = .negated ∨ a = .negated ∨ d = .negated) := by
  cases j <;> cases a <;> cases d <;> decide

/-- 第 68 条：前项为多部门防沉迷宣教监管指导义务，后项为任何组织或个人严禁以侵害身心健康方式干预沉迷的绝对禁令。 -/
@[legal_model] def addictionPreventionAndHumaneIntervention :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 68) "2"
       "任何组织或者个人不得以侵害未成年人身心健康的方式对未成年人沉迷网络进行干预。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 68) "1"
         "新闻出版、教育、卫生健康、文化和旅游、网信等部门应当定期开展预防未成年人沉迷网络的宣传教育，监督网络产品和服务提供者履行预防未成年人沉迷网络的义务，指导家庭、学校、社会组织互相配合，采取科学、合理的方式对未成年人沉迷网络进行预防和干预。",
        .relatedProvision, "第 1 款明确五部门定期宣教、监管与科学干预指导职责。"⟩]
     methods := [.literal]
     conclusion := "严禁以暴力体罚、虐待胁迫等侵害身心健康方式开展所谓戒网瘾干预，无任何例外或监护人同意豁免。"
     scopeNote := "《未成年人网络保护条例》第 49 条亦重申本禁令；两法均未对其设独立行政罚款，而依第 129 条追究民事、治安或刑事责任。"
     externalFacts := ["多部门防沉迷监管落实及是否存在侵害身心健康的沉迷干预手段。"] },
   fun isRegulator deptDutyFulfilled harmfulInterventionUsed =>
     (checked isRegulator deptDutyFulfilled, harmfulInterventionUsed)⟩

theorem art68_harmful_intervention_ban_iff (r d h : FactStatus) :
    ((addictionPreventionAndHumaneIntervention.expected r d h).2 = .established ↔
      h = .established) ∧
    ((addictionPreventionAndHumaneIntervention.expected r d h).2 = .negated ↔
      h = .negated) := by
  cases r <;> cases d <;> cases h <;> decide

/-! ## 第 69–71 条：保护软件、课堂终端管控与监护人网络监管 -/

/-- 第 69 条公益上网设施与智能终端制造销售者保护软件义务输入。 -/
@[legal_model] structure ProtectiveSoftwareInput where
  isPublicMinorInternetVenue : FactStatus
  installedSoftwareOrSecurityTech : FactStatus
  isTerminalMakerOrSeller : FactStatus
  preinstalledProtectiveSoftware : FactStatus
  prominentlyInformedInstallMethod : FactStatus

/-- 第 69 条：前项核验公益上网设施安装保护软件或采取其他安全技术措施；后项核验智能终端制造销售者“预装软件或显著告知安装渠道方法”二选一合规。 -/
@[legal_model] def protectiveSoftwareMandate :
    LegalModel (ProtectiveSoftwareInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 69) "2"
       "智能终端产品的制造者、销售者应当在产品上安装未成年人网络保护软件，或者以显著方式告知用户未成年人网络保护软件的安装渠道和方法。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 69) "1"
         "学校、社区、图书馆、文化馆、青少年宫等场所为未成年人提供的互联网上网服务设施，应当安装未成年人网络保护软件或者采取其他安全保护技术措施。",
        .relatedProvision, "第 1 款要求学校、社区、图书馆等公益上网设施安装保护软件或安全技术措施。"⟩]
     methods := [.literal]
     conclusion := "两款均采析取合规结构：智能终端制造者或销售者预装保护软件或显著告知安装渠道方法二者满足其一即合本款义务。"
     scopeNote := "本条未列入本法第 127 条罚则，后续已由《未成年人网络保护条例》第 51、53 条补齐行政处罚依据（详见缺陷分析模块）。"
     externalFacts := ["场所/终端制造销售者身份、预装保护软件及显著告知渠道事实。"] },
   fun x =>
     (checked x.isPublicMinorInternetVenue x.installedSoftwareOrSecurityTech,
      checked x.isTerminalMakerOrSeller
        (x.preinstalledProtectiveSoftware.or x.prominentlyInformedInstallMethod))⟩

theorem art69_terminal_disjunctive_compliance_iff (x : ProtectiveSoftwareInput)
    (ht : x.isTerminalMakerOrSeller = .established) :
    ((protectiveSoftwareMandate.expected x).2 = .established ↔
      x.preinstalledProtectiveSoftware = .established ∨
      x.prominentlyInformedInstallMethod = .established) ∧
    ((protectiveSoftwareMandate.expected x).2 = .negated ↔
      x.preinstalledProtectiveSoftware = .negated ∧
      x.prominentlyInformedInstallMethod = .negated) := by
  simp [protectiveSoftwareMandate, ht, checked,
    factStatus_or_established_iff, FactStatus.or_eq_negated_iff]

/-- 第 70 条学校智能终端管控与沉迷告知输入。 -/
@[legal_model] structure CampusDeviceInput where
  isSchool : FactStatus
  studentBroughtDeviceToClassroom : FactStatus
  schoolPermitted : FactStatus
  broughtToSchoolManagedCentrally : FactStatus
  discoveredStudentAddiction : FactStatus
  timelyNotifiedGuardianAndJointlyGuided : FactStatus

/-- 第 70 条：依次输出（1）未经允许带入课堂构成违禁、（2）带入学校统一管理履职、（3）发现沉迷及时告知监护人共同引导履职。 -/
@[legal_model] def campusDeviceAndAddictionNotice :
    LegalModel (CampusDeviceInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 70) "1"
       "学校应当合理使用网络开展教学活动。未经学校允许，未成年学生不得将手机等智能终端产品带入课堂，带入学校的应当统一管理。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 70) "2"
         "学校发现未成年学生沉迷网络的，应当及时告知其父母或者其他监护人，共同对未成年学生进行教育和引导，帮助其恢复正常的学习生活。",
        .relatedProvision, "第 2 款要求发现学生沉迷网络及时告知监护人共同引导。"⟩]
     methods := [.literal]
     conclusion := "学生带入课堂须经学校允许，带入学校的须统一管理；学校发现学生沉迷网络即触发及时告知监护人并共同引导的义务。"
     scopeNote := "仅判定三项规则触发状态，不设定没收或损毁学生财物权限。"
     externalFacts := ["学校身份、是否允许带入课堂、是否统一管理及沉迷发现告知事实。"] },
   fun x =>
     (checked x.isSchool (x.studentBroughtDeviceToClassroom.and x.schoolPermitted.not),
      checked x.isSchool x.broughtToSchoolManagedCentrally,
      checked (x.isSchool.and x.discoveredStudentAddiction)
        x.timelyNotifiedGuardianAndJointlyGuided)⟩

theorem art70_classroom_device_and_notice_iff (x : CampusDeviceInput)
    (hs : x.isSchool = .established) :
    ((campusDeviceAndAddictionNotice.expected x).1 = .established ↔
      x.studentBroughtDeviceToClassroom = .established ∧ x.schoolPermitted = .negated) ∧
    ((campusDeviceAndAddictionNotice.expected x).1 = .negated ↔
      x.studentBroughtDeviceToClassroom = .negated ∨ x.schoolPermitted = .established) := by
  simp [campusDeviceAndAddictionNotice, hs, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

/-- 第 71 条：父母或其他监护人提高网络素养、安装保护软件或选用未成年人模式并合理安排上网时间。 -/
@[legal_model] def guardianNetworkSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 71) "2"
       "未成年人的父母或者其他监护人应当通过在智能终端产品上安装未成年人网络保护软件、选择适合未成年人的服务模式和管理功能等方式，避免未成年人接触危害或者可能影响其身心健康的网络信息，合理安排未成年人使用网络的时间，有效预防未成年人沉迷网络。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 71) "1"
         "未成年人的父母或者其他监护人应当提高网络素养，规范自身使用网络的行为，加强对未成年人使用网络行为的引导和监督。",
        .relatedProvision, "第 1 款要求监护人规范自身用网行为并引导监督。"⟩]
     methods := [.literal]
     conclusion := "监护人须同步履行自身示范引导监督、采取保护软件或适龄服务模式以及合理安排上网时间三项义务。"
     scopeNote := "与第 17 条第 6 项禁止放任沉迷网络相互衔接。"
     externalFacts := ["监护人身份、引导监督、保护模式配置及上网时间安排事实。"] },
   fun isGuardian literacyAndSupervision protectiveSoftwareOrMode reasonableTime =>
     checked isGuardian
       (literacyAndSupervision.and (protectiveSoftwareOrMode.and reasonableTime))⟩

theorem art71_guardian_online_duty_iff (g l p t : FactStatus) :
    (guardianNetworkSupervision.expected g l p t = .established ↔
      g = .established ∧ l = .established ∧ p = .established ∧ t = .established) ∧
    (guardianNetworkSupervision.expected g l p t = .negated ↔
      g = .established ∧ (l = .negated ∨ p = .negated ∨ t = .negated)) := by
  cases g <;> cases l <;> cases p <;> cases t <;> decide

/-! ## 第 72–76 条：个人信息 14 岁分界、私密信息、防沉迷、游戏 22–8 点宵禁与直播 16 岁分界 -/

/-- 第 72 条网络个人信息处理输入。 -/
@[legal_model] structure MinorPersonalInfoInput where
  minorAge : Option Nat
  lawfulLegitimateNecessary : FactStatus
  guardianConsented : FactStatus
  statutoryExceptionApplies : FactStatus
  correctionOrDeletionRequested : FactStatus
  timelyCorrectedOrDeleted : FactStatus

/-- 第 72 条：前项核验处理合规（不满 14 周岁须监护人同意，法律行政法规另有规定除外）；后项核验更正/删除请求的及时响应（法定例外除外）。 -/
@[legal_model] def minorPersonalInfoProtection :
    LegalModel (MinorPersonalInfoInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 72) "1"
       "信息处理者通过网络处理未成年人个人信息的，应当遵循合法、正当和必要的原则。处理不满十四周岁未成年人个人信息的，应当征得未成年人的父母或者其他监护人同意，但法律、行政法规另有规定的除外。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 72) "2"
         "未成年人、父母或者其他监护人要求信息处理者更正、删除未成年人个人信息的，信息处理者应当及时采取措施予以更正、删除，但法律、行政法规另有规定的除外。",
        .relatedProvision, "第 2 款确立更正删除请求权及法定例外。"⟩]
     methods := [.literal]
     conclusion := "不满 14 周岁（`< 14`）处理个人信息须征得监护人同意或具备法律、行政法规例外；年满 14 周岁未满 18 周岁不适用该监护人强制同意要件，但仍须遵循合法正当必要原则及更正删除响应义务。"
     scopeNote := "年龄未知或已满 18 周岁保持未决；违反本条适用第 127 条处罚。"
     externalFacts := ["未成年人周岁、合法正当必要合规性、监护人同意、法定例外及更正删除处理事实。"] },
   fun x =>
     match x.minorAge with
     | none => (.undetermined, .undetermined)
     | some n =>
       if !(n < 18) then (.undetermined, .undetermined)
       else
         let consentOk :=
           if n < 14 then x.guardianConsented.or x.statutoryExceptionApplies
           else .established
         let procOk := x.lawfulLegitimateNecessary.and consentOk
         let deleteDutyBreach :=
           x.correctionOrDeletionRequested.and
             (x.statutoryExceptionApplies.not.and x.timelyCorrectedOrDeleted.not)
         (procOk, deleteDutyBreach)⟩

theorem art72_under14_consent_boundary_iff :
    (minorPersonalInfoProtection.expected ⟨some 13, .established, .negated, .negated, .negated, .negated⟩).1 = .negated ∧
    (minorPersonalInfoProtection.expected ⟨some 13, .established, .established, .negated, .negated, .negated⟩).1 = .established ∧
    (minorPersonalInfoProtection.expected ⟨some 13, .established, .negated, .established, .negated, .negated⟩).1 = .established ∧
    (minorPersonalInfoProtection.expected ⟨some 14, .established, .negated, .negated, .negated, .negated⟩).1 = .established ∧
    (minorPersonalInfoProtection.expected ⟨some 18, .established, .established, .negated, .negated, .negated⟩).1 = .undetermined := by
  decide

/-- 第 72 条全分量全称刻画：对任意输入完整锁定缺失年龄/已满 18 周岁、不满 14 周岁及 14 至未满 18 周岁
三档下的个人信息处理合规（`.1`）与更正删除请求违约（`.2`）两项输出。 -/
theorem art72_minorPersonalInfoProtection_spec (x : MinorPersonalInfoInput) :
    (x.minorAge = none → minorPersonalInfoProtection.expected x = (.undetermined, .undetermined)) ∧
    (∀ n, x.minorAge = some n → 18 ≤ n →
      minorPersonalInfoProtection.expected x = (.undetermined, .undetermined)) ∧
    (∀ n, x.minorAge = some n → n < 14 →
      minorPersonalInfoProtection.expected x =
        (x.lawfulLegitimateNecessary.and (x.guardianConsented.or x.statutoryExceptionApplies),
         x.correctionOrDeletionRequested.and
           (x.statutoryExceptionApplies.not.and x.timelyCorrectedOrDeleted.not))) ∧
    (∀ n, x.minorAge = some n → 14 ≤ n → n < 18 →
      minorPersonalInfoProtection.expected x =
        (x.lawfulLegitimateNecessary.and .established,
         x.correctionOrDeletionRequested.and
           (x.statutoryExceptionApplies.not.and x.timelyCorrectedOrDeleted.not))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [minorPersonalInfoProtection, h]
  · intro n h hge
    have hnot : ¬ (n < 18) := by omega
    simp [minorPersonalInfoProtection, h, hnot]
  · intro n h hlt14
    have hnot18 : ¬ (18 ≤ n) := by omega
    simp [minorPersonalInfoProtection, h, hnot18, hlt14]
  · intro n h hge14 hlt18
    have hnot18 : ¬ (18 ≤ n) := by omega
    have hnot14 : ¬ (n < 14) := by omega
    simp [minorPersonalInfoProtection, h, hnot18, hnot14]

/-- 第 73 条：网络服务提供者发现未成年人通过网络发布私密信息，须及时提示并采取必要保护措施。 -/
@[legal_model] def privateInfoDisclosureAlert :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 73) "1"
       "网络服务提供者发现未成年人通过网络发布私密信息的，应当及时提示，并采取必要的保护措施。"
     methods := [.literal]
     conclusion := "发现未成年人发布私密信息后，及时提示与采取必要保护措施两项义务均须履行。"
     scopeNote := "违反本条直接适用第 127 条高额行政处罚。"
     externalFacts := ["网络服务提供者身份、发现发布私密信息、及时提示与保护措施落实事实。"] },
   fun isIsp discoveredPrivatePost timelyPrompted tookProtectiveMeasures =>
     checked (isIsp.and discoveredPrivatePost)
       (timelyPrompted.and tookProtectiveMeasures)⟩

theorem art73_private_info_duty_iff (i d p m : FactStatus) (hi : i = .established) (hd : d = .established) :
    (privateInfoDisclosureAlert.expected i d p m = .established ↔
      p = .established ∧ m = .established) ∧
    (privateInfoDisclosureAlert.expected i d p m = .negated ↔
      p = .negated ∨ m = .negated) := by
  simp [privateInfoDisclosureAlert, hi, hd, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 74 条三款防沉迷与在线教育禁令输入。 -/
@[legal_model] structure AntiAddictionControlsInput where
  inducesAddiction : FactStatus
  isGameLiveAvOrSocialIsp : FactStatus
  hasTimePermissionSpendingControls : FactStatus
  isMinorOnlineEducationService : FactStatus
  insertsGameLinkOrPushesAds : FactStatus

/-- 第 74 条：依次输出（1）诱导沉迷违禁、（2）四类网络服务设置时间权限消费管理履职、（3）在线教育插播游戏链接或推送广告违禁。 -/
@[legal_model] def antiAddictionControlsAndEdTechBan :
    LegalModel (AntiAddictionControlsInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 74) "2"
       "网络游戏、网络直播、网络音视频、网络社交等网络服务提供者应当针对未成年人使用其服务设置相应的时间管理、权限管理、消费管理等功能。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 74) "1"
         "网络产品和服务提供者不得向未成年人提供诱导其沉迷的产品和服务。",
        .relatedProvision, "第 1 款禁止提供诱导未成年人沉迷的产品和服务。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 74) "3"
         "以未成年人为服务对象的在线教育网络产品和服务，不得插入网络游戏链接，不得推送广告等与教学无关的信息。",
        .relatedProvision, "第 3 款严禁未成年人在线教育产品插入游戏链接或推送与教学无关广告信息。"⟩]
     methods := [.literal]
     conclusion := "三款分别规制诱导沉迷禁令、四类重点服务的三项管理功能以及在线教育产品的零游戏链接与零商业广告底线。"
     scopeNote := "违反本条任一款均触发第 127 条行政处罚。"
     externalFacts := ["产品服务类别、诱导沉迷特征、三项管理功能及在线教育插播广告或游戏链接事实。"] },
   fun x =>
     (x.inducesAddiction,
      checked x.isGameLiveAvOrSocialIsp x.hasTimePermissionSpendingControls,
      checked x.isMinorOnlineEducationService x.insertsGameLinkOrPushesAds)⟩

theorem art74_three_service_rules_iff (x : AntiAddictionControlsInput)
    (hg : x.isGameLiveAvOrSocialIsp = .established)
    (he : x.isMinorOnlineEducationService = .established) :
    antiAddictionControlsAndEdTechBan.expected x = (.negated, .established, .negated) ↔
      x.inducesAddiction = .negated ∧
      x.hasTimePermissionSpendingControls = .established ∧
      x.insertsGameLinkOrPushesAds = .negated := by
  simp [antiAddictionControlsAndEdTechBan, hg, he, checked]

/-- 第 75 条网络游戏运营与宵禁核验输入（`minuteOfDay` 为 0..1439 的当日分钟数）。 -/
@[legal_model] structure OnlineGameComplianceInput where
  lawfullyApproved : FactStatus
  realNameVerifiedForMinor : FactStatus
  classifiedAgePromptAndBlockedUnsuitable : FactStatus
  minuteOfDay : Nat

/-- 第 75 条：前项核验前三款审批、实名认证与适龄分类技术防线；后项核验第 4 款跨午夜宵禁（每日 22:00 至次日 08:00 禁止向未成年人提供服务，无效分钟数 `≥ 1440` 保持未决）。 -/
@[legal_model] def onlineGameApprovalAndCurfew :
    LegalModel (OnlineGameComplianceInput → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 75) "4"
       "网络游戏服务提供者不得在每日二十二时至次日八时向未成年人提供网络游戏服务。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 75) "1"
         "网络游戏经依法审批后方可运营。",
        .relatedProvision, "第 1 款规定网络游戏运营前置审批。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 75) "2"
         "国家建立统一的未成年人网络游戏电子身份认证系统。网络游戏服务提供者应当要求未成年人以真实身份信息注册并登录网络游戏。",
        .relatedProvision, "第 2 款要求未成年人实名注册并登录。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 75) "3"
         "网络游戏服务提供者应当按照国家有关规定和标准，对游戏产品进行分类，作出适龄提示，并采取技术措施，不得让未成年人接触不适宜的游戏或者游戏功能。",
        .relatedProvision, "第 3 款要求分类、适龄提示与技术隔离措施。"⟩]
     methods := [.literal]
     conclusion := "前项要求审批、实名与分类适龄阻断三者齐备；后项精确刻画每日 22:00（1320 分）起至次日 08:00（480 分）止的跨日宵禁区间，08:00 整起解除禁令，22:00 整起进入禁令。"
     scopeNote := "仅表达本法第 75 条底线宵禁时段；国家新闻出版署另行发布的更严格周末节假日一小时规定属配套部门规范。"
     assumptions := ["以当日本地标准时间分钟数 `0 ≤ m < 1440` 刻画 24 小时制时刻，超界返回未决。"]
     externalFacts := ["游戏审批、实名登录、适龄隔离措施及服务提供精确时刻。"] },
   fun x =>
     let baseOk := x.lawfullyApproved.and
       (x.realNameVerifiedForMinor.and x.classifiedAgePromptAndBlockedUnsuitable)
     let curfewProhibited :=
       if x.minuteOfDay < 1440 then
         FactStatus.ofBool (decide (x.minuteOfDay ≥ 22 * 60 ∨ x.minuteOfDay < 8 * 60))
       else .undetermined
     (baseOk, curfewProhibited)⟩

/-- 第 75 条全分量全称刻画与关键时刻复验：
对任意三项前置事实 `a r c : FactStatus` 与任意分钟数 `m : Nat`：
1. 第一投影严格等于审批、实名认证与适龄分类阻断三项合取 `a.and (r.and c)`（排除前置恒真漏拦未实名等错接）；
2. 第二投影完整锁定每日 22:00–24:00（`1320 ≤ m < 1440`）与 00:00–08:00（`m < 480`）全禁时区间为 `.established`、
   08:00–21:59（`480 ≤ m < 1320`）为 `.negated`、越界（`1440 ≤ m`）为 `.undetermined`（排除区间挖空漏掉 23:00）；
3. 显性复验 23:00 未通过实名得 `(.negated, .established)` 及 08:00 / 22:00 / 07:59 / 21:59 / 1440 边界点。
说明：本定理仅核本法第 75 条法定禁时底线，08:00 未触发本条禁时不表示国家新闻出版署等其他规范允许提供服务。 -/
theorem art75_game_curfew_boundary_iff (a r c : FactStatus) (m : Nat) :
    (onlineGameApprovalAndCurfew.expected ⟨a, r, c, m⟩).1 = a.and (r.and c) ∧
    ((onlineGameApprovalAndCurfew.expected ⟨a, r, c, m⟩).1 = .established ↔
      a = .established ∧ r = .established ∧ c = .established) ∧
    ((onlineGameApprovalAndCurfew.expected ⟨a, r, c, m⟩).1 = .negated ↔
      a = .negated ∨ r = .negated ∨ c = .negated) ∧
    ((m < 8 * 60 ∨ (22 * 60 ≤ m ∧ m < 1440)) →
      (onlineGameApprovalAndCurfew.expected ⟨a, r, c, m⟩).2 = .established) ∧
    ((8 * 60 ≤ m ∧ m < 22 * 60) →
      (onlineGameApprovalAndCurfew.expected ⟨a, r, c, m⟩).2 = .negated) ∧
    (1440 ≤ m →
      (onlineGameApprovalAndCurfew.expected ⟨a, r, c, m⟩).2 = .undetermined) ∧
    onlineGameApprovalAndCurfew.expected ⟨.established, .negated, .established, 23 * 60⟩ =
      (.negated, .established) ∧
    onlineGameApprovalAndCurfew.expected ⟨.established, .established, .established, 8 * 60⟩ =
      (.established, .negated) ∧
    onlineGameApprovalAndCurfew.expected ⟨.established, .established, .established, 22 * 60⟩ =
      (.established, .established) ∧
    (onlineGameApprovalAndCurfew.expected ⟨a, r, c, 7 * 60 + 59⟩).2 = .established ∧
    (onlineGameApprovalAndCurfew.expected ⟨a, r, c, 21 * 60 + 59⟩).2 = .negated ∧
    (onlineGameApprovalAndCurfew.expected ⟨a, r, c, 1440⟩).2 = .undetermined := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp [onlineGameApprovalAndCurfew]; cases a <;> cases r <;> cases c <;> decide
  · dsimp [onlineGameApprovalAndCurfew]; cases a <;> cases r <;> cases c <;> decide
  · rintro (hlt480 | ⟨hge1320, hlt1440⟩)
    · have hlt1440 : m < 1440 := by omega
      have hlt : m < 480 := by omega
      simp [onlineGameApprovalAndCurfew, hlt1440, hlt, FactStatus.ofBool]
    · have hge : 1320 ≤ m := by omega
      simp [onlineGameApprovalAndCurfew, hlt1440, hge, FactStatus.ofBool]
  · intro hm
    have hlt1440 : m < 1440 := by omega
    have hnot1320 : ¬ (1320 ≤ m) := by omega
    have hnot480 : ¬ (m < 480) := by omega
    simp [onlineGameApprovalAndCurfew, hlt1440, hnot1320, hnot480, FactStatus.ofBool]
  · intro hge
    have hnot1440 : ¬ (m < 1440) := by omega
    simp [onlineGameApprovalAndCurfew, hnot1440]

/-- 第 76 条：网络直播发布者账号注册年龄分档（`< 16` 绝对禁止；`16 ≤ age < 18` 须身份认证且监护人同意；`≥ 18` 或未知保持未决）。 -/
@[legal_model] def livestreamPublisherAgeTier :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 76) "1"
       "网络直播服务提供者不得为未满十六周岁的未成年人提供网络直播发布者账号注册服务；为年满十六周岁的未成年人提供网络直播发布者账号注册服务时，应当对其身份信息进行认证，并征得其父母或者其他监护人同意。"
     methods := [.literal]
     conclusion := "输出是否允许提供网络直播发布者账号注册：未满 16 周岁一律否定；年满 16 周岁未满 18 周岁须同时通过身份信息认证并取得监护人同意；满 18 周岁或年龄未知不作本条未成年人限制判断。"
     scopeNote := "违反本条直接适用第 127 条行政处罚。"
     externalFacts := ["申请者周岁、身份信息认证完成状态及父母或其他监护人同意事实。"] },
   fun age idAuthenticated guardianConsented =>
     match age with
     | none => .undetermined
     | some n =>
       if n < 16 then .negated
       else if n < 18 then idAuthenticated.and guardianConsented
       else .undetermined⟩

/-- 第 76 条完整三态全称刻画与 17 岁监护人同意三态复验：
对任意年龄选项 `age : Option Nat`、身份认证 `idAuth : FactStatus` 与监护人同意 `consent : FactStatus`：
1. 缺年龄（`none`）或成年（`18 ≤ n`）恒为 `.undetermined`；
2. 未满 16 周岁（`n < 16`）恒为 `.negated`；
3. 年满 16 周岁未满 18 周岁（`16 ≤ n < 18`，含 16 岁与 17 岁）严格等于 `idAuth.and consent`（完整九格三态输出）；
4. 显性复验 17 岁已通过认证时，监护人同意为是/否/未明依次输出 `.established`/`.negated`/`.undetermined`
   （排除 17 岁仅看认证而忽略监护人同意的错误实现）。 -/
theorem art76_livestream_age_threshold_iff (age : Option Nat) (idAuth consent : FactStatus) :
    (age = none → livestreamPublisherAgeTier.expected age idAuth consent = .undetermined) ∧
    (∀ n, age = some n → n < 16 → livestreamPublisherAgeTier.expected age idAuth consent = .negated) ∧
    (∀ n, age = some n → 16 ≤ n → n < 18 →
      livestreamPublisherAgeTier.expected age idAuth consent = idAuth.and consent) ∧
    (∀ n, age = some n → 18 ≤ n → livestreamPublisherAgeTier.expected age idAuth consent = .undetermined) ∧
    livestreamPublisherAgeTier.expected (some 15) idAuth consent = .negated ∧
    (livestreamPublisherAgeTier.expected (some 16) idAuth consent = .established ↔
      idAuth = .established ∧ consent = .established) ∧
    (livestreamPublisherAgeTier.expected (some 16) idAuth consent = .negated ↔
      idAuth = .negated ∨ consent = .negated) ∧
    livestreamPublisherAgeTier.expected (some 17) .established .established = .established ∧
    livestreamPublisherAgeTier.expected (some 17) .established .negated = .negated ∧
    livestreamPublisherAgeTier.expected (some 17) .established .undetermined = .undetermined ∧
    livestreamPublisherAgeTier.expected (some 18) idAuth consent = .undetermined ∧
    livestreamPublisherAgeTier.expected none idAuth consent = .undetermined := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; simp [livestreamPublisherAgeTier, h]
  · intro n h hlt; simp [livestreamPublisherAgeTier, h, hlt]
  · intro n h hge hlt
    have hnot16 : ¬ (n < 16) := by omega
    simp [livestreamPublisherAgeTier, h, hnot16, hlt]
  · intro n h hge
    have hnot16 : ¬ (n < 16) := by omega
    have hnot18 : ¬ (n < 18) := by omega
    simp [livestreamPublisherAgeTier, h, hnot16, hnot18]
  · cases idAuth <;> cases consent <;> decide
  · cases idAuth <;> cases consent <;> decide

/-! ## 第 77–80 条：网络欺凌通知处置、投诉举报渠道与网络服务提供者三级处置 -/

/-- 第 77 条：前项为任何主体网络欺凌绝对禁令，后项为网络服务提供者接被害人或监护人通知后的及时制止扩散义务。 -/
@[legal_model] def cyberbullyingBanAndTakedown :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 77) "2"
       "遭受网络欺凌的未成年人及其父母或者其他监护人有权通知网络服务提供者采取删除、屏蔽、断开链接等措施。网络服务提供者接到通知后，应当及时采取必要的措施制止网络欺凌行为，防止信息扩散。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 77) "1"
         "任何组织或者个人不得通过网络以文字、图片、音视频等形式，对未成年人实施侮辱、诽谤、威胁或者恶意损害形象等网络欺凌行为。",
        .relatedProvision, "第 1 款确立针对所有组织和个人的网络欺凌绝对禁令。"⟩]
     methods := [.literal]
     conclusion := "实施网络欺凌即违背第 1 款；网络服务提供者接到受害未成年人或其监护人通知后未及时采取必要措施制止扩散即违背第 2 款。"
     scopeNote := "第 127 条仅直接处罚违反本条的网络产品和服务提供者，实施网络欺凌的个人适用第 129 条。"
     externalFacts := ["网络欺凌行为、通知送达及网络服务提供者处置及时性。"] },
   fun committedCyberbullying ispReceivedNotice ispTookTimelyMeasures =>
     (committedCyberbullying, ispReceivedNotice.and ispTookTimelyMeasures.not)⟩

theorem art77_cyberbullying_notice_takedown_iff (c n m : FactStatus) :
    ((cyberbullyingBanAndTakedown.expected c n m).2 = .established ↔
      n = .established ∧ m = .negated) ∧
    ((cyberbullyingBanAndTakedown.expected c n m).2 = .negated ↔
      n = .negated ∨ m = .established) := by
  cases c <;> cases n <;> cases m <;> decide

/-- 第 78 条：网络产品和服务提供者须建立便捷合理有效投诉举报渠道、公开方式并及时受理处理。 -/
@[legal_model] def complaintReportingChannel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 78) "1"
       "网络产品和服务提供者应当建立便捷、合理、有效的投诉和举报渠道，公开投诉、举报方式等信息，及时受理并处理涉及未成年人的投诉、举报。"
     methods := [.literal]
     conclusion := "建立渠道、公开方式信息、及时受理处理三要件缺一不可。"
     scopeNote := "本条未列入本法第 127 条罚则，后续已由《未成年人网络保护条例》第 7 条与第 53 条补齐 5 万至 50 万元罚款依据（详见缺陷分析模块）。"
     externalFacts := ["网络产品和服务提供者身份及渠道建设、公开与受理处理事实。"] },
   fun isProvider channelEffective methodsPublished timelyHandled =>
     checked isProvider (channelEffective.and (methodsPublished.and timelyHandled))⟩

theorem art78_complaint_channel_iff (p c m h : FactStatus) :
    (complaintReportingChannel.expected p c m h = .established ↔
      p = .established ∧ c = .established ∧ m = .established ∧ h = .established) ∧
    (complaintReportingChannel.expected p c m h = .negated ↔
      p = .established ∧ (c = .negated ∨ m = .negated ∨ h = .negated)) := by
  cases p <;> cases c <;> cases m <;> cases h <;> decide

/-- 第 79 条：任何组织或个人发现网络产品服务含危害未成年人信息，享有向提供者或网信、公安等部门投诉举报权。 -/
@[legal_model] def publicOnlineReportingRight :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 79) "1"
       "任何组织或者个人发现网络产品、服务含有危害未成年人身心健康的信息，有权向网络产品和服务提供者或者网信、公安等部门投诉、举报。"
     methods := [.literal]
     conclusion := "不限主体身份，一经发现危害未成年人身心健康网络信息即享有向平台或网信、公安等部门投诉举报的法定权利。"
     scopeNote := "本条赋予普遍投诉举报权，不产生个人强制报告惩罚责任。"
     externalFacts := ["发现网络产品或服务含有危害未成年人身心健康信息的事实。"] },
   fun discoveredHarmfulOnlineInfo => discoveredHarmfulOnlineInfo⟩

theorem art79_public_report_right_iff (d : FactStatus) :
    (publicOnlineReportingRight.expected d = .established ↔ d = .established) ∧
    (publicOnlineReportingRight.expected d = .negated ↔ d = .negated) := by
  cases d <;> decide

/-- 第 80 条网络服务提供者三级递进内容处置输入。 -/
@[legal_model] structure IspContentDisposalInput where
  isIsp : FactStatus
  mayAffectUnnotified : FactStatus
  noticeAddedOrUserNotified : FactStatus
  transmittedAnyway : FactStatus
  harmfulContentDiscovered : FactStatus
  stoppedDeletedSavedReportedCyberspacePolice : FactStatus
  crimeAgainstMinorDiscovered : FactStatus
  stoppedUserServiceSavedReportedPolice : FactStatus

/-- 第 80 条：依次输出三款违背判定——（1）可能影响内容未提示仍传输、（2）危害内容未立即停传删屏留存并报网信公安、（3）违法犯罪行为未立即停服留存并报公安。 -/
@[legal_model] def ispThreeTierContentDuty :
    LegalModel (IspContentDisposalInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 80) "2"
       "网络服务提供者发现用户发布、传播含有危害未成年人身心健康内容的信息的，应当立即停止传输相关信息，采取删除、屏蔽、断开链接等处置措施，保存有关记录，并向网信、公安等部门报告。"
     supporting := [
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 80) "1"
         "网络服务提供者发现用户发布、传播可能影响未成年人身心健康的信息且未作显著提示的，应当作出提示或者通知用户予以提示；未作出提示的，不得传输相关信息。",
        .relatedProvision, "第 1 款规制可能影响内容未提示时的提示义务与禁传红线。"⟩,
       ⟨minorsProtectionFamily.source .amended2024 (ArticleId.ordinary 80) "3"
         "网络服务提供者发现用户利用其网络服务对未成年人实施违法犯罪行为的，应当立即停止向该用户提供网络服务，保存有关记录，并向公安机关报告。",
        .relatedProvision, "第 3 款规制违法犯罪行为的立即停止服务、保存记录并报公安义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "三款呈严格递进结构：第 1 款“可能影响”信息可通过显著提示消除传输禁令；第 2 款“危害”信息即使加注提示亦不得继续传输，必须立即停传删屏并报网信、公安；第 3 款涉违法犯罪须直接停止向该用户提供全部相关服务并报公安。"
     scopeNote := "三款违反均触发第 127 条处罚。"
     externalFacts := ["网络服务提供者身份、涉案信息分级及各项处置留存报告事实。"] },
   fun x =>
     let tier1Breach := checked x.isIsp
       (x.mayAffectUnnotified.and (x.noticeAddedOrUserNotified.not.and x.transmittedAnyway))
     let tier2Breach := checked x.isIsp
       (x.harmfulContentDiscovered.and x.stoppedDeletedSavedReportedCyberspacePolice.not)
     let tier3Breach := checked x.isIsp
       (x.crimeAgainstMinorDiscovered.and x.stoppedUserServiceSavedReportedPolice.not)
     (tier1Breach, tier2Breach, tier3Breach)⟩

theorem art80_three_tier_isp_duty_iff (x : IspContentDisposalInput) (hi : x.isIsp = .established) :
    ((ispThreeTierContentDuty.expected x).1 = .established ↔
      x.mayAffectUnnotified = .established ∧ x.noticeAddedOrUserNotified = .negated ∧
      x.transmittedAnyway = .established) ∧
    ((ispThreeTierContentDuty.expected x).1 = .negated ↔
      x.mayAffectUnnotified = .negated ∨ x.noticeAddedOrUserNotified = .established ∨
      x.transmittedAnyway = .negated) ∧
    ((ispThreeTierContentDuty.expected x).2.1 = .established ↔
      x.harmfulContentDiscovered = .established ∧
      x.stoppedDeletedSavedReportedCyberspacePolice = .negated) ∧
    ((ispThreeTierContentDuty.expected x).2.1 = .negated ↔
      x.harmfulContentDiscovered = .negated ∨
      x.stoppedDeletedSavedReportedCyberspacePolice = .established) ∧
    ((ispThreeTierContentDuty.expected x).2.2 = .established ↔
      x.crimeAgainstMinorDiscovered = .established ∧
      x.stoppedUserServiceSavedReportedPolice = .negated) ∧
    ((ispThreeTierContentDuty.expected x).2.2 = .negated ↔
      x.crimeAgainstMinorDiscovered = .negated ∨
      x.stoppedUserServiceSavedReportedPolice = .established) := by
  simp [ispThreeTierContentDuty, hi, checked,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, FactStatus.not_eq_negated_iff]

/-- 第 80 条关键区分定理：对“危害”内容仅加注显著提示而未立即停传删除并报网信公安，第 2 款仍构成违法（提示不能治愈危害内容）。 -/
theorem art80_notice_cannot_cure_harmful_content :
    let x : IspContentDisposalInput :=
      ⟨.established, .established, .established, .established,
       .established, .negated, .negated, .negated⟩
    (ispThreeTierContentDuty.expected x).1 = .negated ∧
    (ispThreeTierContentDuty.expected x).2.1 = .established := by
  decide

end CnLaw.Semantics.Social.MinorsProtectionLaw.NetworkProtection
