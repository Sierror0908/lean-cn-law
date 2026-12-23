import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国国防教育法》社会国防教育、保障、法律责任与附则全章建模（第 20–26、28–30、32–35、40、42 条）

- 正式法名：《中华人民共和国国防教育法》（`cn_04_038`）
- 版本与施行日：2024 年 9 月 13 日第十四届全国人民代表大会常务委员会第十一次会议修订通过，
  自 2024 年 9 月 21 日起施行（edition: `"2024-09-21"`）
- 本模块覆盖条款：第 20、21、22、23、24、25、26、28、29、30、32、33、34、35、40、42 条（共 16 条；
  第 12、27、31、36、37、38、39、41 条已由既有模块 `CnLaw.Semantics.Administrative.DefenseEducation.BasesAndLiability` 建模并登记，
  本模块不重复登记既有覆盖条文，并补齐第 42 条三态施行边界登记，实现全法 42/42 条完整覆盖）

## 阅读导航
1. **社会国防教育（第 20–26 条）**：国家机关工作人员与涉国防建设工作人员分层义务及领导职责、国家工作人员培训机构与领导赴军事院校培训、
   一般企事业组织与承担国防科研生产/设施建设/交通保障任务企事业组织两档义务及社会组织义务、
   民兵（省军区/军分区/县级及不设区的市人武部，基干与领导职务民兵为重点）与预备役人员（所在单位）双轨教育、
   居委会/村委会强制教育与聘请退役军人许可、五类宣传部门创新宣传与中央/省级/设区的市级媒体开设节目栏目（县级及以下媒体否定）、
   重大节日广泛开展与全民国防教育日（每年九月第三个星期六）集中开展。
2. **国防教育保障、公职人员渎职与施行日期（第 28–30、32–35、40、42 条）**：四轨经费规划预算与列支渠道（县级以上政府预算、机关事业群团本单位预算、
   企业职工教育经费、学校军训按国家规定）、社会捐赠资助财产依法管理及提供使用实物妥善保管与及时归还（区别于捐赠所有权转移）、
   经费与资助财产专款专用及侵占/挪用/克扣禁止、各级人民政府国防教育文物调查登记保护、
   中央全民国防教育主管部门制定统一大纲与依大纲结合特点编写审核教材、教员选拔三要件及同等条件优先招录招聘退役军人、
   解放军和武警部队为有组织活动提供便利及军营向社会开放须经批准、负责国防教育的公职人员渎职处分以及 2024-09-21 三态施行边界（当日恰为 2024 年全民国防教育日）。

## 共用计算口径与边界
- 外部事实一律采用 `CnLaw.Organization.FactStatus` 三值强克林逻辑，缺证保持 `.undetermined`，绝不静默塌缩为否定。
- 日期判定（第 26 条全民国防教育日与第 42 条施行日）采用 `CnLaw.TimePeriod.Ymd`，非法公历日期保持 `.undetermined`。
- 所有公开规则均提供全称成立与全称否定双向刻画，锁定全部输入参数与输出字段。
-/

namespace CnLaw.Semantics.Administrative.NationalDefenseEducationFull.SocialGuaranteesAndLiability

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值强克林逻辑合取成立充要辅助引理"]
private theorem fs_and_est (a b : FactStatus) :
    FactStatus.and a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑合取否定充要辅助引理"]
private theorem fs_and_neg (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取成立充要辅助引理"]
private theorem fs_or_est (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取否定充要辅助引理"]
private theorem fs_or_neg (a b : FactStatus) :
    FactStatus.or a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "布尔转三值逻辑成立充要辅助引理"]
private theorem fs_ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "布尔转三值逻辑否定充要辅助引理"]
private theorem fs_ofBool_neg (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-! ## 第 20 条：国家机关工作人员、涉国防工作人员与领导人员分层义务 -/

/-- 第 20 条输出：国家机关对工作人员教育义务、一般工作人员素养与模范带头义务、
涉国防建设工作人员履职必需知识技能义务与地区部门领导组织领导职责。 -/
@[legal_model] structure Art20StateOrganEduResult where
  organEduDuty : FactStatus
  staffExemplaryLiteracyDuty : FactStatus
  defenseSectorStaffJobSkillDuty : FactStatus
  leaderOrganizingDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 20 条三款判定国家机关及其工作人员与领导人员的四层国防教育义务。 -/
@[legal_model] def art20EvaluateDuties
    (isStateOrgan
     isStateOrganStaff
     engagedInDefenseConstructionWork
     isRegionalOrDeptLeader : FactStatus) : Art20StateOrganEduResult :=
  { organEduDuty := isStateOrgan
    staffExemplaryLiteracyDuty := isStateOrganStaff
    defenseSectorStaffJobSkillDuty :=
      FactStatus.and isStateOrganStaff engagedInDefenseConstructionWork
    leaderOrganizingDuty := isRegionalOrDeptLeader }

/-- 第 20 条三款模型绑定。 -/
@[legal_model] def art20DutiesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art20StateOrganEduResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 20, "2"⟩, "国家机关工作人员应当具备较高的国防素养，发挥在全民国防教育中的模范带头作用。从事国防建设事业的国家机关工作人员，应当学习和掌握履行职责所必需的国防理论、知识和技能等。"⟩
    "国家机关负对工作人员教育义务；一般工作人员负较高素养与模范带头义务；从事国防建设事业的工作人员叠加履职必需国防理论知识技能义务；各地区各部门领导人员负组织领导职责。"
    "未从事国防建设事业的一般国家机关工作人员不触发第 2 款后句专门履职技能要求。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 20, "1"⟩, "国家机关应当根据各自的工作性质和特点，采取多种形式对工作人员进行国防教育。"⟩
        "第 20 条第 1 款确立国家机关教育工作人员义务。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 20, "3"⟩, "各地区、各部门的领导人员应当依法履行组织、领导本地区、本部门开展国防教育的职责。"⟩
        "第 20 条第 3 款确立各地区各部门领导人员组织领导职责。"])
    art20EvaluateDuties

/-- 第 20 条全称四输出三态刻画。 -/
theorem art20_duties_iff (o s d l : FactStatus) :
    ((art20EvaluateDuties o s d l).organEduDuty = .established ↔ o = .established) ∧
    ((art20EvaluateDuties o s d l).organEduDuty = .negated ↔ o = .negated) ∧
    ((art20EvaluateDuties o s d l).staffExemplaryLiteracyDuty = .established ↔ s = .established) ∧
    ((art20EvaluateDuties o s d l).staffExemplaryLiteracyDuty = .negated ↔ s = .negated) ∧
    ((art20EvaluateDuties o s d l).defenseSectorStaffJobSkillDuty = .established ↔
      s = .established ∧ d = .established) ∧
    ((art20EvaluateDuties o s d l).defenseSectorStaffJobSkillDuty = .negated ↔
      s = .negated ∨ d = .negated) ∧
    ((art20EvaluateDuties o s d l).leaderOrganizingDuty = .established ↔ l = .established) ∧
    ((art20EvaluateDuties o s d l).leaderOrganizingDuty = .negated ↔ l = .negated) := by
  simp [art20EvaluateDuties, fs_and_est, fs_and_neg]

/-! ## 第 21 条：国家工作人员培训机构课程设置与负责人赴军事院校培训 -/

/-- 第 21 条输出：培训机构纳入培训计划并设课强制义务，及国家根据需要选送负责人赴军事院校培训。 -/
@[legal_model] structure Art21CadreTrainingResult where
  trainingInstitutionPlanAndCourseDuty : FactStatus
  militaryAcademySelectionAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 依第 21 条两款判定国家工作人员培训机构强制课程义务与选送负责人赴军事院校培训条件。 -/
@[legal_model] def art21EvaluateCadreTraining
    (isStateStaffTrainingInstitution
     isRegionalOrDeptHead
     stateNeedIdentified : FactStatus) : Art21CadreTrainingResult :=
  { trainingInstitutionPlanAndCourseDuty := isStateStaffTrainingInstitution
    militaryAcademySelectionAuthorized :=
      FactStatus.and isRegionalOrDeptHead stateNeedIdentified }

/-- 第 21 条双款模型绑定。 -/
@[legal_model] def art21CadreTrainingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art21CadreTrainingResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 21, "1"⟩, "负责培训国家工作人员的各类教育机构，应当将国防教育纳入培训计划，设置适当的国防教育课程。"⟩
    "负责培训国家工作人员的各类教育机构强制纳入培训计划并设置适当课程；国家可根据需要选送地方和部门负责人赴有关军事院校接受培训。"
    "选送军事院校培训以“根据需要”为裁量前提，非一律强制全员选送。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 21, "2"⟩, "国家根据需要选送地方和部门的负责人到有关军事院校接受培训，学习和掌握履行领导职责所必需的国防理论、知识和技能等。"⟩
        "第 21 条第 2 款规定根据需要选送地方和部门负责人赴军事院校培训。"])
    art21EvaluateCadreTraining

/-- 第 21 条全称双输出三态刻画。 -/
theorem art21_cadre_training_iff (t h n : FactStatus) :
    ((art21EvaluateCadreTraining t h n).trainingInstitutionPlanAndCourseDuty = .established ↔
      t = .established) ∧
    ((art21EvaluateCadreTraining t h n).trainingInstitutionPlanAndCourseDuty = .negated ↔
      t = .negated) ∧
    ((art21EvaluateCadreTraining t h n).militaryAcademySelectionAuthorized = .established ↔
      h = .established ∧ n = .established) ∧
    ((art21EvaluateCadreTraining t h n).militaryAcademySelectionAuthorized = .negated ↔
      h = .negated ∨ n = .negated) := by
  simp [art21EvaluateCadreTraining, fs_and_est, fs_and_neg]

/-! ## 第 22 条：企事业组织两档义务与社会组织义务 -/

/-- 第 22 条区分的三类组织形态。 -/
@[legal_model, legal_non_action] inductive Art22OrgKind where
  | generalEnterpriseOrInstitution
  | defenseTaskEnterpriseOrInstitution
  | socialOrganization
  deriving DecidableEq, Repr

/-- 第 22 条三类组织形态全集。 -/
@[legal_model] def art22OrgsScope : LegalModel (List Art22OrgKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 22, "1"⟩, "企业事业组织应当将国防教育列入职工教育计划，结合政治教育、业务培训、文化体育等活动，对职工进行国防教育。"⟩
    "第 22 条区分一般企业事业组织、承担国防科研生产/设施建设/交通保障等任务的企业事业组织（叠加专项针对性计划义务）与社会组织（按活动特点开展）。"
    "承担涉国防专项任务的企事业组织同时承担第 1 款一般职工教育计划义务与第 2 款专项计划义务。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 22, "2"⟩, "承担国防科研生产、国防设施建设、国防交通保障等任务的企业事业组织，应当根据所担负的任务，制定相应的国防教育计划，有针对性地对职工进行国防教育。"⟩
        "第 22 条第 2 款规定涉国防专项任务企事业组织的针对性计划义务。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 22, "3"⟩, "社会组织应当根据各自的活动特点开展国防教育。"⟩
        "第 22 条第 3 款规定社会组织按各自活动特点开展。"])
    [.generalEnterpriseOrInstitution, .defenseTaskEnterpriseOrInstitution, .socialOrganization]

/-- 第 22 条组织形态词项映射。 -/
@[legal_model] def art22OrgsMapping : LegalModel.EnumerationMapping art22OrgsScope :=
  art22OrgsScope.mapAtoms
    [("企业事业组织", .generalEnterpriseOrInstitution),
     ("承担国防科研生产、国防设施建设、国防交通保障等任务的企业事业组织", .defenseTaskEnterpriseOrInstitution),
     ("社会组织", .socialOrganization)]

/-- 第 22 条输出：列入职工教育计划义务、制定专项针对性国防教育计划义务与按活动特点开展义务。 -/
@[legal_model] structure Art22OrgDutyResult where
  employeeEducationPlanDuty : FactStatus
  taskSpecificTargetedPlanDuty : FactStatus
  socialOrgTailoredActivityDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 22 条三款判定不同组织形态对应的国防教育义务分档。 -/
@[legal_model] def art22EvaluateOrgDuty
    (kind : Art22OrgKind) (orgActive : FactStatus) : Art22OrgDutyResult :=
  match kind with
  | .generalEnterpriseOrInstitution => ⟨orgActive, .negated, .negated⟩
  | .defenseTaskEnterpriseOrInstitution => ⟨orgActive, orgActive, .negated⟩
  | .socialOrganization => ⟨.negated, .negated, orgActive⟩

/-- 第 22 条模型绑定。 -/
@[legal_model] def art22OrgDutyModel :
    LegalModel (Art22OrgKind → FactStatus → Art22OrgDutyResult) :=
  art22OrgsScope.withExpected art22EvaluateOrgDuty
    "一般企事业组织仅负职工教育计划义务；涉国防任务企事业组织叠加专项针对性计划义务；社会组织负按活动特点开展义务。"
    "企业国防教育经费列支渠道另见第 28 条第 3 款。"

/-- 第 22 条全称三输出三态刻画。 -/
theorem art22_org_duty_iff (k : Art22OrgKind) (a : FactStatus) :
    ((art22EvaluateOrgDuty k a).employeeEducationPlanDuty = .established ↔
      (k = .generalEnterpriseOrInstitution ∨ k = .defenseTaskEnterpriseOrInstitution) ∧ a = .established) ∧
    ((art22EvaluateOrgDuty k a).employeeEducationPlanDuty = .negated ↔
      k = .socialOrganization ∨ a = .negated) ∧
    ((art22EvaluateOrgDuty k a).taskSpecificTargetedPlanDuty = .established ↔
      k = .defenseTaskEnterpriseOrInstitution ∧ a = .established) ∧
    ((art22EvaluateOrgDuty k a).taskSpecificTargetedPlanDuty = .negated ↔
      k ≠ .defenseTaskEnterpriseOrInstitution ∨ a = .negated) ∧
    ((art22EvaluateOrgDuty k a).socialOrgTailoredActivityDuty = .established ↔
      k = .socialOrganization ∧ a = .established) ∧
    ((art22EvaluateOrgDuty k a).socialOrgTailoredActivityDuty = .negated ↔
      k ≠ .socialOrganization ∨ a = .negated) := by
  cases k <;> simp [art22EvaluateOrgDuty]

/-! ## 第 23 条：民兵与预备役人员国防教育双轨主体及重点对象 -/

/-- 第 23 条区分的三类后备力量对象：基干/领导职务民兵、普通民兵、预备役人员。 -/
@[legal_model, legal_non_action] inductive Art23ReserveSubject where
  | coreOrLeaderMilitia
  | ordinaryMilitia
  | reservist
  deriving DecidableEq, Repr

/-- 第 23 条三类后备力量对象全集。 -/
@[legal_model] def art23SubjectsScope : LegalModel (List Art23ReserveSubject) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 23, "1"⟩, "省军区（卫戍区、警备区）、军分区（警备区）和县、自治县、不设区的市、市辖区的人民武装部按照国家和军队的有关规定，结合政治教育和组织整顿、军事训练、执行勤务、征兵工作以及重大节日、纪念日活动，对民兵进行国防教育。"⟩
    "第 23 条严格区分民兵（由省军区、军分区及县、自治县、不设区的市、市辖区人民武装部实施，以基干民兵和担任领导职务的民兵为重点）与预备役人员（由所在单位按规定开展教育训练）两套实施轨道。"
    "注意本条第 1 款明文限定为“不设区的市”人民武装部，忠实于原文。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 23, "2"⟩, "民兵国防教育，应当以基干民兵和担任领导职务的民兵为重点，建立和完善制度，保证受教育的人员、教育时间和教育内容的落实。"⟩
        "第 23 条第 2 款确立基干民兵和领导职务民兵重点地位及三落实要求。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 23, "3"⟩, "预备役人员所在单位应当按照有关规定开展预备役人员教育训练。"⟩
        "第 23 条第 3 款确立预备役人员所在单位教育训练义务。"])
    [.coreOrLeaderMilitia, .ordinaryMilitia, .reservist]

/-- 第 23 条后备力量对象词项映射。 -/
@[legal_model] def art23SubjectsMapping : LegalModel.EnumerationMapping art23SubjectsScope :=
  art23SubjectsScope.mapAtoms
    [("基干民兵和担任领导职务的民兵", .coreOrLeaderMilitia),
     ("民兵", .ordinaryMilitia),
     ("预备役人员", .reservist)]

/-- 第 23 条输出：军事机关/人武部民兵教育轨道、民兵重点对象地位、所在单位预备役教育训练轨道。 -/
@[legal_model] structure Art23ReserveEduResult where
  pafdMilitiaEducationTrack : FactStatus
  militiaPriorityFocus : FactStatus
  unitReservistTrainingTrack : FactStatus
  deriving DecidableEq, Repr

/-- 依第 23 条三款判定不同后备力量人员的实施主体轨道与重点对象归属。 -/
@[legal_model] def art23EvaluateReserveEdu
    (subj : Art23ReserveSubject) (statusVerified : FactStatus) : Art23ReserveEduResult :=
  match subj with
  | .coreOrLeaderMilitia => ⟨statusVerified, statusVerified, .negated⟩
  | .ordinaryMilitia => ⟨statusVerified, .negated, .negated⟩
  | .reservist => ⟨.negated, .negated, statusVerified⟩

/-- 第 23 条模型绑定。 -/
@[legal_model] def art23ReserveEduModel :
    LegalModel (Art23ReserveSubject → FactStatus → Art23ReserveEduResult) :=
  art23SubjectsScope.withExpected art23EvaluateReserveEdu
    "民兵由省军区/军分区/县级及不设区的市人武部开展教育（其中基干民兵与领导职务民兵为重点）；预备役人员由所在单位按规定开展教育训练，两轨互斥。"
    "预备役人员兵役训练具体天数与补助依《预备役人员法》核定。"

/-- 第 23 条全称三输出三态刻画。 -/
theorem art23_reserve_edu_iff (s : Art23ReserveSubject) (v : FactStatus) :
    ((art23EvaluateReserveEdu s v).pafdMilitiaEducationTrack = .established ↔
      s ≠ .reservist ∧ v = .established) ∧
    ((art23EvaluateReserveEdu s v).pafdMilitiaEducationTrack = .negated ↔
      s = .reservist ∨ v = .negated) ∧
    ((art23EvaluateReserveEdu s v).militiaPriorityFocus = .established ↔
      s = .coreOrLeaderMilitia ∧ v = .established) ∧
    ((art23EvaluateReserveEdu s v).militiaPriorityFocus = .negated ↔
      s ≠ .coreOrLeaderMilitia ∨ v = .negated) ∧
    ((art23EvaluateReserveEdu s v).unitReservistTrainingTrack = .established ↔
      s = .reservist ∧ v = .established) ∧
    ((art23EvaluateReserveEdu s v).unitReservistTrainingTrack = .negated ↔
      s ≠ .reservist ∨ v = .negated) := by
  cases s <;> simp [art23EvaluateReserveEdu]

/-! ## 第 24 条：居委会/村委会强制国防教育与聘请退役军人许可 -/

/-- 第 24 条输出：纳入精神文明建设开展国防教育强制义务、聘请退役军人协助许可及聘请退役军人强制义务（恒否定）。 -/
@[legal_model] structure Art24CommunityResult where
  communityEducationDuty : FactStatus
  hireVeteranAssistancePermitted : FactStatus
  hireVeteranMandatory : FactStatus
  deriving DecidableEq, Repr

/-- 依第 24 条两款区分居委会/村委会强制教育义务与“可以”聘请退役军人协助的裁量许可。 -/
@[legal_model] def art24EvaluateCommunity
    (isResidentsOrVillagersCommittee veteranAvailable : FactStatus) : Art24CommunityResult :=
  { communityEducationDuty := isResidentsOrVillagersCommittee
    hireVeteranAssistancePermitted := FactStatus.and isResidentsOrVillagersCommittee veteranAvailable
    hireVeteranMandatory := .negated }

/-- 第 24 条双款模型绑定。 -/
@[legal_model] def art24CommunityModel :
    LegalModel (FactStatus → FactStatus → Art24CommunityResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 24, "1"⟩, "居民委员会、村民委员会应当将国防教育纳入社会主义精神文明建设的内容，结合征兵工作、拥军优属以及重大节日、纪念日活动，对居民、村民进行国防教育。"⟩
    "居委会、村委会负有纳入精神文明建设对居民村民开展国防教育的强制义务；聘请退役军人协助属“可以”之裁量许可而非强制义务。"
    "不因未聘请退役军人而自动构成违反第 24 条第 2 款。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 24, "2"⟩, "居民委员会、村民委员会可以聘请退役军人协助开展国防教育。"⟩
        "第 24 条第 2 款明确聘请退役军人协助属许可性规范。"])
    art24EvaluateCommunity

/-- 第 24 条全称三输出三态刻画。 -/
theorem art24_community_iff (c v : FactStatus) :
    ((art24EvaluateCommunity c v).communityEducationDuty = .established ↔ c = .established) ∧
    ((art24EvaluateCommunity c v).communityEducationDuty = .negated ↔ c = .negated) ∧
    ((art24EvaluateCommunity c v).hireVeteranAssistancePermitted = .established ↔
      c = .established ∧ v = .established) ∧
    ((art24EvaluateCommunity c v).hireVeteranAssistancePermitted = .negated ↔
      c = .negated ∨ v = .negated) ∧
    ((art24EvaluateCommunity c v).hireVeteranMandatory = .negated) := by
  simp [art24EvaluateCommunity, fs_and_est, fs_and_neg]

/-! ## 第 25 条：宣传部门创新宣传与中央/省级/设区的市级媒体强制开设栏目门槛 -/

/-- 第 25 条第 2 款区分的媒体行政层级（含县级及以下对照组以验证“设区的市”门槛）。 -/
@[legal_model, legal_non_action] inductive Art25MediaLevel where
  | central
  | provincialLevel
  | prefectureCityWithDistricts
  /-- 范围外对照组：县级及以下媒体（不在第 25 条第 2 款强制开设节目或栏目范围）。 -/
  | countyOrBelow
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 25 条第 2 款“设区的市以上”媒体开设节目栏目门槛的对照组"]
  Art25MediaLevel.countyOrBelow

/-- 第 25 条第 2 款明列的三级媒体层级全集。 -/
@[legal_model] def art25MediaLevelsScope : LegalModel (List Art25MediaLevel) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 25, "2"⟩, "中央和省、自治区、直辖市以及设区的市的广播电台、电视台、报刊、新闻网站等媒体应当开设国防教育节目或者栏目，普及国防知识。"⟩
    "中央、省级（省/自治区/直辖市）和设区的市的广播电台、电视台、报刊、新闻网站等媒体负有强制开设国防教育节目或栏目的义务；县级及以下媒体不负本款强制义务。"
    "县级融媒体中心自愿开设国防教育栏目受鼓励，但不属于第 25 条第 2 款法定强制范围。"
    [.central, .provincialLevel, .prefectureCityWithDistricts]

/-- 第 25 条媒体层级词项映射。 -/
@[legal_model] def art25MediaLevelsMapping : LegalModel.EnumerationMapping art25MediaLevelsScope :=
  art25MediaLevelsScope.mapAtoms
    [("中央", .central),
     ("省、自治区、直辖市", .provincialLevel),
     ("设区的市", .prefectureCityWithDistricts)]

/-- 第 25 条输出：五类宣传部门创新宣传义务与指定层级媒体开设节目或栏目强制义务。 -/
@[legal_model] structure Art25PublicityResult where
  propagandaDeptInnovationDuty : FactStatus
  mediaDedicatedColumnDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 25 条两款判定宣传部门创新宣传义务与媒体开设国防教育节目或栏目强制义务。 -/
@[legal_model] def art25EvaluatePublicity
    (isCoveredPublicityDeptOrUnit : FactStatus)
    (mediaLevel : Art25MediaLevel)
    (isCoveredMediaOutlet : FactStatus) : Art25PublicityResult :=
  let mediaDuty : FactStatus :=
    match mediaLevel with
    | .central | .provincialLevel | .prefectureCityWithDistricts => isCoveredMediaOutlet
    | .countyOrBelow => .negated
  { propagandaDeptInnovationDuty := isCoveredPublicityDeptOrUnit
    mediaDedicatedColumnDuty := mediaDuty }

/-- 第 25 条双款模型绑定。 -/
@[legal_model] def art25PublicityModel :
    LegalModel (FactStatus → Art25MediaLevel → FactStatus → Art25PublicityResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 25, "1"⟩, "文化和旅游、新闻出版、广播电视、电影、网信等部门和单位应当根据形势和任务的要求，创新宣传报道方式，通过发挥红色资源教育功能、推出优秀文艺作品、宣传发布先进典型、运用新平台新技术新产品等形式和途径开展国防教育。"⟩
    "文旅、新闻出版、广电、电影、网信等部门和单位负创新宣传义务；中央、省级与设区的市媒体负强制开设国防教育节目或栏目义务，县级及以下媒体明确排除。"
    "本条第 2 款设区的市级以上门槛与第 31 条基地命名门槛相同，而严于第 5 条、第 28 条的县级以上门槛。"
    (methods := [.literal, .systematic])
    (supporting := [art25MediaLevelsScope.asRelatedSupport "第 25 条第 2 款规定三级媒体开设国防教育节目或栏目强制义务。"])
    art25EvaluatePublicity

/-- 第 25 条全称双输出三态刻画。 -/
theorem art25_publicity_iff (d : FactStatus) (lv : Art25MediaLevel) (m : FactStatus) :
    ((art25EvaluatePublicity d lv m).propagandaDeptInnovationDuty = .established ↔ d = .established) ∧
    ((art25EvaluatePublicity d lv m).propagandaDeptInnovationDuty = .negated ↔ d = .negated) ∧
    ((art25EvaluatePublicity d lv m).mediaDedicatedColumnDuty = .established ↔
      lv ≠ .countyOrBelow ∧ m = .established) ∧
    ((art25EvaluatePublicity d lv m).mediaDedicatedColumnDuty = .negated ↔
      lv = .countyOrBelow ∨ m = .negated) := by
  cases lv <;> simp [art25EvaluatePublicity]

/-! ## 第 26 条：重大节日广泛开展与全民国防教育日集中开展 -/

/-- 判断有效公历日期是否为第 12 条与第 26 条所指全民国防教育日（每年九月第三个星期六）。
非法公历日期返回 `.undetermined`。 -/
@[legal_model] def art26IsDefenseEducationDay (d : Ymd) : FactStatus :=
  if d.valid then
    FactStatus.ofBool
      (d.month == 9 && decide (15 ≤ d.day) && decide (d.day ≤ 21) && d.dayOfWeek? == some .saturday)
  else
    .undetermined

/-- 第 26 条输出：重大节日/纪念日/重大主题活动广泛开展义务，以及全民国防教育日集中开展义务。 -/
@[legal_model] structure Art26MassActivityResult where
  broadHolidayActivityDuty : FactStatus
  concentratedDefenseDayActivityDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 26 条判定各地区各部门的重大节日广泛开展义务与全民国防教育日集中开展义务。 -/
@[legal_model] def art26EvaluateActivities
    (isRegionOrDept
     isMajorHolidayMemorialOrThemeEvent : FactStatus)
    (date : Ymd) : Art26MassActivityResult :=
  { broadHolidayActivityDuty :=
      FactStatus.and isRegionOrDept isMajorHolidayMemorialOrThemeEvent
    concentratedDefenseDayActivityDuty :=
      FactStatus.and isRegionOrDept (art26IsDefenseEducationDay date) }

/-- 第 26 条模型绑定。 -/
@[legal_model] def art26ActivitiesModel :
    LegalModel ((Ymd → FactStatus) × (FactStatus → FactStatus → Ymd → Art26MassActivityResult)) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 26, "1"⟩, "各地区、各部门应当利用重大节日、纪念日和重大主题活动等，广泛开展群众性国防教育活动；在全民国防教育日集中开展主题鲜明、形式多样的国防教育活动。"⟩
    "各地区、各部门应当利用重大节日、纪念日和重大主题活动广泛开展群众性活动，并在每年九月第三个星期六全民国防教育日集中开展活动；非法公历日期保持未定。"
    "全民国防教育日公历定义援引本法第 12 条，采用公历 Ymd 校验与星期计算。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 12, "1"⟩, "每年九月的第三个星期六为全民国防教育日。"⟩
        "第 12 条确立全民国防教育日为每年九月第三个星期六。"])
    (art26IsDefenseEducationDay, art26EvaluateActivities)

/-- 第 26 条全民国防教育日三态刻画与活动义务全称双输出刻画。 -/
theorem art26_activities_iff (r h : FactStatus) (d : Ymd) :
    ((art26EvaluateActivities r h d).broadHolidayActivityDuty = .established ↔
      r = .established ∧ h = .established) ∧
    ((art26EvaluateActivities r h d).broadHolidayActivityDuty = .negated ↔
      r = .negated ∨ h = .negated) ∧
    ((art26EvaluateActivities r h d).concentratedDefenseDayActivityDuty = .established ↔
      r = .established ∧ d.valid = true ∧
      d.month = 9 ∧ 15 ≤ d.day ∧ d.day ≤ 21 ∧ d.dayOfWeek? = some .saturday) ∧
    ((art26EvaluateActivities r h d).concentratedDefenseDayActivityDuty = .negated ↔
      r = .negated ∨
      (d.valid = true ∧ ¬(d.month = 9 ∧ 15 ≤ d.day ∧ d.day ≤ 21 ∧ d.dayOfWeek? = some .saturday))) := by
  by_cases hv : d.valid = true
  · have hday :
      (art26IsDefenseEducationDay d = .established ↔
        d.month = 9 ∧ 15 ≤ d.day ∧ d.day ≤ 21 ∧ d.dayOfWeek? = some .saturday) ∧
      (art26IsDefenseEducationDay d = .negated ↔
        ¬(d.month = 9 ∧ 15 ≤ d.day ∧ d.day ≤ 21 ∧ d.dayOfWeek? = some .saturday)) := by
      unfold art26IsDefenseEducationDay
      simp only [hv, ↓reduceIte, fs_ofBool_est, fs_ofBool_neg]
      cases hb : (d.month == 9 && decide (15 ≤ d.day) && decide (d.day ≤ 21) && d.dayOfWeek? == some .saturday)
      · have hnot : ¬(d.month = 9 ∧ 15 ≤ d.day ∧ d.day ≤ 21 ∧ d.dayOfWeek? = some .saturday) := by
          intro hsat
          have htrue : (d.month == 9 && decide (15 ≤ d.day) && decide (d.day ≤ 21) && d.dayOfWeek? == some .saturday) = true := by
            simp [hsat.1, hsat.2.1, hsat.2.2.1, hsat.2.2.2]
          rw [htrue] at hb
          exact Bool.noConfusion hb
        simp [hnot]
      · have hsat : d.month = 9 ∧ 15 ≤ d.day ∧ d.day ≤ 21 ∧ d.dayOfWeek? = some .saturday := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
          exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
        simp [hsat]
    simp [art26EvaluateActivities, hv, fs_and_est, fs_and_neg, hday.1, hday.2]
  · have hvf : d.valid = false := by cases h' : d.valid <;> simp_all
    have hund : art26IsDefenseEducationDay d = .undetermined := by
      simp [art26IsDefenseEducationDay, hvf]
    simp [art26EvaluateActivities, hvf, hund, fs_and_est, fs_and_neg]

/-! ## 第 28 条：国防教育规划预算与四轨经费列支渠道 -/

/-- 第 28 条四款区分的五类经费保障主体（含乡镇人民政府以验证第 1 款县级以上规划预算门槛与第 2 款国家机关本单位预算列支渠道）。 -/
@[legal_model, legal_non_action] inductive Art28FundingActor where
  /-- 第 1 款：县级以上人民政府（纳入规划计划与财政预算）。 -/
  | countyAndAboveGov
  /-- 第 2 款：国家机关、事业组织、群团组织（本单位预算经费内列支）。 -/
  | stateOrganInstitutionOrMassOrg
  /-- 第 3 款：企业（本单位职工教育经费中列支）。 -/
  | enterprise
  /-- 第 4 款：组织学生军事训练的学校（按国家有关规定执行）。 -/
  | schoolMilitaryTraining
  /-- 地方基层国家行政机关：乡镇人民政府（不触发第 28 条第 1 款县级以上规划预算轨道，但其本单位开展国防教育所需经费依第 2 款在本单位预算经费内列支）。 -/
  | townshipGov
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 28 条第 1 款“县级以上人民政府”规划预算门槛与第 2 款国家机关本单位预算渠道区分的乡镇政府项"]
  Art28FundingActor.townshipGov

/-- 第 28 条明列四类经费渠道主体全集。 -/
@[legal_model] def art28ActorsScope : LegalModel (List Art28FundingActor) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 28, "1"⟩, "县级以上人民政府应当将国防教育纳入国民经济和社会发展规划以及年度计划，将国防教育经费纳入预算。"⟩
    "第 28 条四款将特定国防教育经费支出需求按主体分流为县级以上政府财政预算、机关事业群团（含乡镇人民政府）本单位预算经费、企业职工教育经费、学校学生军训按国家规定执行四条经费列支轨道。"
    "口径说明：（1）本函数仅就特定国防教育经费支出需求判定法定列支渠道，不否定县级以上人民政府依第 1 款将国防教育纳入国民经济和社会发展规划及年度计划的常态义务；（2）乡镇级人民政府不触发第 1 款县级以上规划预算轨道，但其作为地方国家行政机关开展本单位国防教育所需经费依第 2 款在本单位预算经费内列支。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 28, "2"⟩, "国家机关、事业组织、群团组织开展国防教育所需经费，在本单位预算经费内列支。"⟩
        "第 28 条第 2 款规定机关事业群团本单位预算经费列支。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 28, "3"⟩, "企业开展国防教育所需经费，在本单位职工教育经费中列支。"⟩
        "第 28 条第 3 款规定企业职工教育经费列支。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 28, "4"⟩, "学校组织学生军事训练所需经费，按照国家有关规定执行。"⟩
        "第 28 条第 4 款规定学校学生军训经费按国家有关规定执行。"])
    [.countyAndAboveGov, .stateOrganInstitutionOrMassOrg, .enterprise, .schoolMilitaryTraining]

/-- 第 28 条主体词项映射。 -/
@[legal_model] def art28ActorsMapping : LegalModel.EnumerationMapping art28ActorsScope :=
  art28ActorsScope.mapAtoms
    [("县级以上人民政府", .countyAndAboveGov),
     ("国家机关、事业组织、群团组织", .stateOrganInstitutionOrMassOrg),
     ("企业", .enterprise),
     ("学校组织学生军事训练", .schoolMilitaryTraining)]

/-- 第 28 条输出：针对特定国防教育经费支出需求的四条法定经费列支/预算轨道状态（仅作经费列支渠道分流，不代表第 1 款宏观发展规划常态义务的存废）。 -/
@[legal_model] structure Art28FundingChannelResult where
  govPlanAndBudgetTrack : FactStatus
  unitBudgetTrack : FactStatus
  enterpriseEmployeeEduFundTrack : FactStatus
  nationalMilitaryTrainingRulesTrack : FactStatus
  deriving DecidableEq, Repr

/-- 依第 28 条四款，就特定国防教育经费支出需求判定各类主体适用的法定经费列支渠道。 -/
@[legal_model] def art28EvaluateFundingChannel
    (actor : Art28FundingActor) (hasDefenseEduExpenditure : FactStatus) :
    Art28FundingChannelResult :=
  match actor with
  | .countyAndAboveGov => ⟨hasDefenseEduExpenditure, .negated, .negated, .negated⟩
  | .stateOrganInstitutionOrMassOrg => ⟨.negated, hasDefenseEduExpenditure, .negated, .negated⟩
  | .enterprise => ⟨.negated, .negated, hasDefenseEduExpenditure, .negated⟩
  | .schoolMilitaryTraining => ⟨.negated, .negated, .negated, hasDefenseEduExpenditure⟩
  | .townshipGov => ⟨.negated, hasDefenseEduExpenditure, .negated, .negated⟩

/-- 第 28 条模型绑定。 -/
@[legal_model] def art28FundingModel :
    LegalModel (Art28FundingActor → FactStatus → Art28FundingChannelResult) :=
  art28ActorsScope.withExpected art28EvaluateFundingChannel
    "针对特定国防教育经费支出需求分流四条法定列支轨道；乡镇政府不触发第 1 款县级以上规划预算轨道，但作为地方国家行政机关，其本单位国防教育经费需求依第 2 款落入本单位预算经费轨道。"
    "本模型仅分流具体经费支出的列支渠道，不否定县级以上人民政府第 1 款常态规划计划义务；企业职工教育经费计提比例与税前扣除依财务会计和税法规定另核。"

/-- 第 28 条全称四输出三态刻画：证明四轨经费渠道分流、第 1 款县级以上门槛及乡镇政府依第 2 款归入本单位预算经费轨道。 -/
theorem art28_funding_channel_iff (a : Art28FundingActor) (e : FactStatus) :
    ((art28EvaluateFundingChannel a e).govPlanAndBudgetTrack = .established ↔
      a = .countyAndAboveGov ∧ e = .established) ∧
    ((art28EvaluateFundingChannel a e).govPlanAndBudgetTrack = .negated ↔
      a ≠ .countyAndAboveGov ∨ e = .negated) ∧
    ((art28EvaluateFundingChannel a e).unitBudgetTrack = .established ↔
      (a = .stateOrganInstitutionOrMassOrg ∨ a = .townshipGov) ∧ e = .established) ∧
    ((art28EvaluateFundingChannel a e).unitBudgetTrack = .negated ↔
      (a ≠ .stateOrganInstitutionOrMassOrg ∧ a ≠ .townshipGov) ∨ e = .negated) ∧
    ((art28EvaluateFundingChannel a e).enterpriseEmployeeEduFundTrack = .established ↔
      a = .enterprise ∧ e = .established) ∧
    ((art28EvaluateFundingChannel a e).enterpriseEmployeeEduFundTrack = .negated ↔
      a ≠ .enterprise ∨ e = .negated) ∧
    ((art28EvaluateFundingChannel a e).nationalMilitaryTrainingRulesTrack = .established ↔
      a = .schoolMilitaryTraining ∧ e = .established) ∧
    ((art28EvaluateFundingChannel a e).nationalMilitaryTrainingRulesTrack = .negated ↔
      a ≠ .schoolMilitaryTraining ∨ e = .negated) := by
  cases a <;> simp [art28EvaluateFundingChannel]

/-- 第 28 条乡镇人民政府回归证明：对任意三态经费需求 `e`，乡镇政府不触发第 1 款县级以上财政预算轨道（恒否），
但作为地方国家行政机关，其本单位开展国防教育所需经费依第 2 款在本单位预算经费内列支（`unitBudgetTrack = e`）。 -/
theorem art28_township_gov_unit_budget_regression (e : FactStatus) :
    (art28EvaluateFundingChannel .townshipGov e).govPlanAndBudgetTrack = .negated ∧
    (art28EvaluateFundingChannel .townshipGov e).unitBudgetTrack = e ∧
    (art28EvaluateFundingChannel .townshipGov e).enterpriseEmployeeEduFundTrack = .negated ∧
    (art28EvaluateFundingChannel .townshipGov e).nationalMilitaryTrainingRulesTrack = .negated ∧
    (art28EvaluateFundingChannel .townshipGov .established).unitBudgetTrack = .established ∧
    (art28EvaluateFundingChannel .townshipGov .established).govPlanAndBudgetTrack = .negated := by
  simp [art28EvaluateFundingChannel]

/-! ## 第 29 条：社会捐赠资助财产依法管理与提供使用实物保管归还分化 -/

/-- 第 29 条第 3 款区分的收藏实物交付方式：提供使用（借用） vs 捐赠（移转所有权）。 -/
@[legal_model, legal_non_action] inductive Art29ArtifactTransferMode where
  | providedForUse
  | donated
  deriving DecidableEq, Repr

/-- 第 29 条第 3 款实物交付方式全集。 -/
@[legal_model] def art29TransferModesScope : LegalModel (List Art29ArtifactTransferMode) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 29, "3"⟩, "国家鼓励企业事业组织、社会组织和个人提供或者捐赠所收藏的具有国防教育意义的实物用于国防教育。使用单位对提供使用的实物应当妥善保管，使用完毕，及时归还。"⟩
    "第 29 条第 3 款区分“提供使用”与“捐赠”：使用单位对提供使用的实物负妥善保管及使用完毕及时归还义务；捐赠实物移转所有权，不触发归还义务。"
    "受赠财产由国防教育领域相关组织依第 2 款依法管理。"
    [.providedForUse, .donated]

/-- 第 29 条交付方式词项映射。 -/
@[legal_model] def art29TransferModesMapping :
    LegalModel.EnumerationMapping art29TransferModesScope :=
  art29TransferModesScope.mapAtoms
    [("提供", .providedForUse),
     ("捐赠", .donated)]

/-- 第 29 条输出：资助财产由国防教育领域相关组织依法管理义务、使用单位妥善保管义务与使用完毕及时归还义务。 -/
@[legal_model] structure Art29DonationAndArtifactResult where
  sponsoredPropertyLawfulMgmtDuty : FactStatus
  artifactSafekeepingDuty : FactStatus
  artifactTimelyReturnDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 29 条三款判定社会捐赠资助管理与实物保管归还义务。 -/
@[legal_model] def art29EvaluateDonationAndArtifact
    (hasSponsoredProperty : FactStatus)
    (mode : Art29ArtifactTransferMode)
    (hasDefenseMeaningfulArtifact
     useCompleted : FactStatus) : Art29DonationAndArtifactResult :=
  match mode with
  | .providedForUse =>
    { sponsoredPropertyLawfulMgmtDuty := hasSponsoredProperty
      artifactSafekeepingDuty := hasDefenseMeaningfulArtifact
      artifactTimelyReturnDuty := FactStatus.and hasDefenseMeaningfulArtifact useCompleted }
  | .donated =>
    { sponsoredPropertyLawfulMgmtDuty := hasSponsoredProperty
      artifactSafekeepingDuty := .negated
      artifactTimelyReturnDuty := .negated }

/-- 第 29 条三款模型绑定。 -/
@[legal_model] def art29DonationAndArtifactModel :
    LegalModel (FactStatus → Art29ArtifactTransferMode → FactStatus → FactStatus →
      Art29DonationAndArtifactResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 29, "2"⟩, "企业事业组织、社会组织和个人资助国防教育的财产，由国防教育领域相关组织依法管理。"⟩
    "资助财产须由国防教育领域相关组织依法管理；对收藏实物，仅“提供使用”触发使用单位妥善保管及使用完毕及时归还义务，“捐赠”不触发借用归还义务。"
    "捐赠财产的受赠后管理归属民法典赠与规则及第 29 条第 2 款、第 30 条专款专用规则。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 29, "1"⟩, "国家鼓励企业事业组织、社会组织和个人捐赠财产，资助国防教育的开展。"⟩
        "第 29 条第 1 款确立社会捐赠资助鼓励原则。",
      art29TransferModesScope.asRelatedSupport "第 29 条第 3 款区分提供使用与捐赠的保管归还义务。"])
    art29EvaluateDonationAndArtifact

/-- 第 29 条全称三输出三态刻画：精确区分提供使用（须保管且用毕及时归还）与捐赠（不触发归还义务）。 -/
theorem art29_donation_and_artifact_iff
    (sp : FactStatus) (m : Art29ArtifactTransferMode) (a u : FactStatus) :
    ((art29EvaluateDonationAndArtifact sp m a u).sponsoredPropertyLawfulMgmtDuty = .established ↔
      sp = .established) ∧
    ((art29EvaluateDonationAndArtifact sp m a u).sponsoredPropertyLawfulMgmtDuty = .negated ↔
      sp = .negated) ∧
    ((art29EvaluateDonationAndArtifact sp m a u).artifactSafekeepingDuty = .established ↔
      m = .providedForUse ∧ a = .established) ∧
    ((art29EvaluateDonationAndArtifact sp m a u).artifactSafekeepingDuty = .negated ↔
      m = .donated ∨ a = .negated) ∧
    ((art29EvaluateDonationAndArtifact sp m a u).artifactTimelyReturnDuty = .established ↔
      m = .providedForUse ∧ a = .established ∧ u = .established) ∧
    ((art29EvaluateDonationAndArtifact sp m a u).artifactTimelyReturnDuty = .negated ↔
      m = .donated ∨ a = .negated ∨ u = .negated) := by
  cases m <;> simp [art29EvaluateDonationAndArtifact, fs_and_est, fs_and_neg]

/-! ## 第 30 条：国防教育经费与资助财产专款专用及三项禁止行为 -/

/-- 第 30 条输出：专款专用合规性及违法侵占/挪用/克扣或移作他用禁止触发状态。 -/
@[legal_model] structure Art30DedicatedFundResult where
  dedicatedUseCompliant : FactStatus
  prohibitedViolationTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 依第 30 条判定国防教育经费或资助财产的使用合规性与禁止触发状态。 -/
@[legal_model] def art30EvaluateDedicatedFund
    (isDefenseEduFundOrSponsoredProperty
     usedForDefenseEducationCause
     encroaches
     misappropriates
     withholds : FactStatus) : Art30DedicatedFundResult :=
  let anyProhibitedAct := FactStatus.or encroaches (FactStatus.or misappropriates withholds)
  let noProhibitedAct := FactStatus.not anyProhibitedAct
  { dedicatedUseCompliant :=
      FactStatus.and isDefenseEduFundOrSponsoredProperty
        (FactStatus.and usedForDefenseEducationCause noProhibitedAct)
    prohibitedViolationTriggered :=
      FactStatus.and isDefenseEduFundOrSponsoredProperty
        (FactStatus.or (FactStatus.not usedForDefenseEducationCause) anyProhibitedAct) }

/-- 第 30 条模型绑定。 -/
@[legal_model] def art30DedicatedFundModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art30DedicatedFundResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 30, "1"⟩, "国防教育经费和企业事业组织、社会组织、个人资助国防教育的财产，必须用于国防教育事业，任何单位或者个人不得侵占、挪用、克扣。"⟩
    "国防教育经费与资助财产须用于国防教育事业且不存在侵占、挪用、克扣方属合规；挪作他用或存在三类禁止行为之一即触发违法禁止。"
    "违法后果衔接既有模块第 37 条（责令限期归还与处分/依法处理）。"
    art30EvaluateDedicatedFund

/-- 第 30 条全称双输出三态刻画。 -/
theorem art30_dedicated_fund_iff (f u e m w : FactStatus) :
    ((art30EvaluateDedicatedFund f u e m w).dedicatedUseCompliant = .established ↔
      f = .established ∧ u = .established ∧
      e = .negated ∧ m = .negated ∧ w = .negated) ∧
    ((art30EvaluateDedicatedFund f u e m w).dedicatedUseCompliant = .negated ↔
      f = .negated ∨ u = .negated ∨
      e = .established ∨ m = .established ∨ w = .established) ∧
    ((art30EvaluateDedicatedFund f u e m w).prohibitedViolationTriggered = .established ↔
      f = .established ∧
      (u = .negated ∨ e = .established ∨ m = .established ∨ w = .established)) ∧
    ((art30EvaluateDedicatedFund f u e m w).prohibitedViolationTriggered = .negated ↔
      f = .negated ∨
      (u = .established ∧ e = .negated ∧ m = .negated ∧ w = .negated)) := by
  cases f <;> cases u <;> cases e <;> cases m <;> cases w <;>
    simp [art30EvaluateDedicatedFund, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第 32 条：各级人民政府国防教育文物调查、登记和保护义务 -/

/-- 第 32 条涉及的各级人民政府层级（各级均负义务，区别于第 28 条第 1 款县级以上限定）。 -/
@[legal_model, legal_non_action] inductive Art32GovLevel where
  | centralOrProvincial
  | prefectureCity
  | county
  | township
  deriving DecidableEq, Repr

/-- 第 32 条各级人民政府层级全集。 -/
@[legal_model] def art32GovLevelsScope : LegalModel (List Art32GovLevel) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 32, "1"⟩, "各级人民政府应当加强对具有国防教育意义的文物的调查、登记和保护工作。"⟩
    "第 32 条以“各级人民政府”为义务主体，涵盖自中央至乡镇各级人民政府，无县级以上排除门槛。"
    "具体文物定级与修缮程序依《文物保护法》另行适用。"
    [.centralOrProvincial, .prefectureCity, .county, .township]

/-- 第 32 条各级人民政府词项映射。 -/
@[legal_model] def art32GovLevelsMapping : LegalModel.EnumerationMapping art32GovLevelsScope :=
  art32GovLevelsScope.mapSingle "各级人民政府"

/-- 判定人民政府对特定文物是否负有第 32 条调查、登记和保护义务。 -/
@[legal_model] def art32RelicProtectionDuty
    (level : Art32GovLevel) (isDefenseMeaningfulRelic : FactStatus) : FactStatus :=
  match level with
  | .centralOrProvincial | .prefectureCity | .county | .township => isDefenseMeaningfulRelic

/-- 第 32 条模型绑定。 -/
@[legal_model] def art32RelicProtectionModel :
    LegalModel (Art32GovLevel → FactStatus → FactStatus) :=
  art32GovLevelsScope.withExpected art32RelicProtectionDuty
    "包括乡镇人民政府在内的各级人民政府，对具有国防教育意义的文物均负有加强调查、登记和保护工作的法定义务。"
    "文物是否具有国防教育意义及文物身份由文物主管部门核定。"

/-- 第 32 条全称三态刻画：确认乡镇级与县级以上同等承担第 32 条义务。 -/
theorem art32_relic_protection_iff (lv : Art32GovLevel) (r : FactStatus) :
    (art32RelicProtectionDuty lv r = .established ↔ r = .established) ∧
    (art32RelicProtectionDuty lv r = .negated ↔ r = .negated) := by
  cases lv <;> simp [art32RelicProtectionDuty]

/-! ## 第 33 条：中央统一制定全民国防教育大纲与依大纲编写审核教材 -/

/-- 第 33 条区分的制定主体类别。 -/
@[legal_model, legal_non_action] inductive Art33AuthorityKind where
  | centralDefenseEduDept
  | relevantDeptOrLocalAuthority
  /-- 范围外对照组：无权民间机构或个人。 -/
  | unauthorizedEntity
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 33 条统一大纲与教材编写审核主体法定权限的越权对照组"]
  Art33AuthorityKind.unauthorizedEntity

/-- 第 33 条两类法定主体全集。 -/
@[legal_model] def art33AuthoritiesScope : LegalModel (List Art33AuthorityKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 33, "1"⟩, "全民国防教育使用统一的国防教育大纲。国防教育大纲由中央全民国防教育主管部门组织制定。"⟩
    "全民国防教育大纲专属中央全民国防教育主管部门组织制定；各类别各地区教材由有关部门或者地方依据统一大纲结合特点组织编写和审核。"
    "对照第 19 条第 2 款学生军事训练大纲由国务院教育行政部门与中央军委机关有关部门共同制定，两类大纲制定主体不同。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 33, "2"⟩, "适用于不同类别、不同地区教育对象的国防教育教材，应当依据国防教育大纲由有关部门或者地方结合本部门、本地区的特点组织编写、审核。"⟩
        "第 33 条第 2 款规定教材必须依据统一国防教育大纲由有关部门或地方编写、审核。"])
    [.centralDefenseEduDept, .relevantDeptOrLocalAuthority]

/-- 第 33 条主体词项映射。 -/
@[legal_model] def art33AuthoritiesMapping : LegalModel.EnumerationMapping art33AuthoritiesScope :=
  art33AuthoritiesScope.mapAtoms
    [("中央全民国防教育主管部门", .centralDefenseEduDept),
     ("有关部门或者地方", .relevantDeptOrLocalAuthority)]

/-- 第 33 条输出：统一国防教育大纲制定权与教材编写审核合法性。 -/
@[legal_model] structure Art33SyllabusAndTextbookResult where
  nationalSyllabusFormulationAuthorized : FactStatus
  textbookCompileAndReviewValid : FactStatus
  deriving DecidableEq, Repr

/-- 依第 33 条两款判定统一国防教育大纲制定权与教材编写审核合法性（教材必须同时依据统一大纲并结合本部门、本地区的特点）。 -/
@[legal_model] def art33EvaluateSyllabusAndTextbook
    (auth : Art33AuthorityKind)
    (basedOnUnifiedNationalSyllabus
     tailoredToDeptOrLocalCharacteristics : FactStatus) : Art33SyllabusAndTextbookResult :=
  let textbookOk :=
    FactStatus.and basedOnUnifiedNationalSyllabus tailoredToDeptOrLocalCharacteristics
  match auth with
  | .centralDefenseEduDept =>
    ⟨.established, textbookOk⟩
  | .relevantDeptOrLocalAuthority =>
    ⟨.negated, textbookOk⟩
  | .unauthorizedEntity =>
    ⟨.negated, .negated⟩

/-- 第 33 条模型绑定。 -/
@[legal_model] def art33SyllabusAndTextbookModel :
    LegalModel (Art33AuthorityKind → FactStatus → FactStatus → Art33SyllabusAndTextbookResult) :=
  art33AuthoritiesScope.withExpected art33EvaluateSyllabusAndTextbook
    "仅中央全民国防教育主管部门有权组织制定统一国防教育大纲；教材编写审核须由有关部门或地方同时依据统一大纲并结合本部门、本地区的特点进行，背离大纲、未结合本部门本地区特点或越权主体编写均不合法。"
    "教材是否结合本部门、本地区特点保留为三值外部输入，缺证保持 `.undetermined`；具体审核程序及教材选用目录由主管部门另行规定。"

/-- 第 33 条全称双输出三态刻画：锁定大纲制定专属权以及教材编审须同时具备有权主体、依据统一大纲与结合本部门本地区特点三要件。 -/
theorem art33_syllabus_and_textbook_iff (a : Art33AuthorityKind) (b t : FactStatus) :
    ((art33EvaluateSyllabusAndTextbook a b t).nationalSyllabusFormulationAuthorized = .established ↔
      a = .centralDefenseEduDept) ∧
    ((art33EvaluateSyllabusAndTextbook a b t).nationalSyllabusFormulationAuthorized = .negated ↔
      a ≠ .centralDefenseEduDept) ∧
    ((art33EvaluateSyllabusAndTextbook a b t).textbookCompileAndReviewValid = .established ↔
      a ≠ .unauthorizedEntity ∧ b = .established ∧ t = .established) ∧
    ((art33EvaluateSyllabusAndTextbook a b t).textbookCompileAndReviewValid = .negated ↔
      a = .unauthorizedEntity ∨ b = .negated ∨ t = .negated) := by
  cases a <;> simp [art33EvaluateSyllabusAndTextbook, fs_and_est, fs_and_neg]

/-- 第 33 条第 2 款反例：地方或有关部门编审适用本地区或本部门的教材，虽已依据统一国防教育大纲，
但明确未结合本部门、本地区特点或该项事实仍待核时，`textbookCompileAndReviewValid` 分别输出 `.negated` 与 `.undetermined`，
不得据此判定教材编审整体合法。 -/
theorem art33p2_missing_local_characteristics_counterexample :
    (art33EvaluateSyllabusAndTextbook .relevantDeptOrLocalAuthority .established .negated).textbookCompileAndReviewValid = .negated ∧
    (art33EvaluateSyllabusAndTextbook .relevantDeptOrLocalAuthority .established .undetermined).textbookCompileAndReviewValid = .undetermined := by
  simp [art33EvaluateSyllabusAndTextbook, FactStatus.and]

/-! ## 第 34 条：教员队伍建设、选拔三要件与退役军人同等条件优先 -/

/-- 第 34 条输出：国防教育教员选拔基本资格与同等条件下退役军人优先招录招聘资格。 -/
@[legal_model] structure Art34InstructorResult where
  instructorBasicQualification : FactStatus
  veteranPriorityRecruitment : FactStatus
  deriving DecidableEq, Repr

/-- 依第 34 条第 2 款判定国防教育教员基本选拔资格及同等条件下优先招录招聘退役军人资格。 -/
@[legal_model] def art34EvaluateInstructor
    (lovesDefenseEducation
     hasSolidTheoryAndKnowledge
     hasNecessaryMilitarySkills
     isVeteran
     equalConditionsMet : FactStatus) : Art34InstructorResult :=
  let basic :=
    FactStatus.and lovesDefenseEducation
      (FactStatus.and hasSolidTheoryAndKnowledge hasNecessaryMilitarySkills)
  { instructorBasicQualification := basic
    veteranPriorityRecruitment :=
      FactStatus.and basic (FactStatus.and isVeteran equalConditionsMet) }

/-- 第 34 条双款模型绑定。 -/
@[legal_model] def art34InstructorModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art34InstructorResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 34, "2"⟩, "国防教育教员应当从热爱国防教育事业、具有扎实的国防理论、知识和必要的军事技能的人员中选拔，同等条件下优先招录、招聘退役军人。"⟩
    "选拔国防教育教员须同时满足热爱国防教育事业、扎实国防理论知识和必要军事技能三要件；在满足基本资格且同等条件下，退役军人享有优先招录、招聘权。"
    "各级全民国防教育主管部门依第 1 款组织协调有关部门做好选拔、培训和管理工作。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 34, "1"⟩, "各级全民国防教育主管部门应当组织、协调有关部门做好国防教育教员的选拔、培训和管理工作，加强国防教育师资队伍建设。"⟩
        "第 34 条第 1 款确立各级主管部门师资队伍建设职责。"])
    art34EvaluateInstructor

/-- 第 34 条全称双输出三态刻画：确保退役军人优先不能绕过教员三项基本选拔要件。 -/
theorem art34_instructor_iff (l t m v eqc : FactStatus) :
    ((art34EvaluateInstructor l t m v eqc).instructorBasicQualification = .established ↔
      l = .established ∧ t = .established ∧ m = .established) ∧
    ((art34EvaluateInstructor l t m v eqc).instructorBasicQualification = .negated ↔
      l = .negated ∨ t = .negated ∨ m = .negated) ∧
    ((art34EvaluateInstructor l t m v eqc).veteranPriorityRecruitment = .established ↔
      l = .established ∧ t = .established ∧ m = .established ∧
      v = .established ∧ eqc = .established) ∧
    ((art34EvaluateInstructor l t m v eqc).veteranPriorityRecruitment = .negated ↔
      l = .negated ∨ t = .negated ∨ m = .negated ∨
      v = .negated ∨ eqc = .negated) := by
  simp [art34EvaluateInstructor, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-! ## 第 35 条：解放军与武警协助有组织活动及军营开放批准前置 -/

/-- 第 35 条输出：解放军/武警为有组织活动选派教员并提供场地器材等便利义务，及军营向社会开放合规许可条件（仅判断“经批准且按军队有关规定开放”的合规许可，不用于反向否定经批准军营依第 2 款负有的按规定开放义务）。 -/
@[legal_model] structure Art35MilitarySupportResult where
  organizedActivitySupportDuty : FactStatus
  barracksPublicOpeningPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 依第 35 条两款判定军队武警对有组织国防教育活动的协助义务与军营向社会开放的批准及按规定合规要件。 -/
@[legal_model] def art35EvaluateMilitarySupport
    (isOrganizedDefenseEduActivity
     neededAndWithinRegulations
     barracksOpeningApproved
     compliesWithMilitaryOpeningRules : FactStatus) : Art35MilitarySupportResult :=
  { organizedActivitySupportDuty :=
      FactStatus.and isOrganizedDefenseEduActivity neededAndWithinRegulations
    barracksPublicOpeningPermitted :=
      FactStatus.and barracksOpeningApproved compliesWithMilitaryOpeningRules }

/-- 第 35 条双款模型绑定。 -/
@[legal_model] def art35MilitarySupportModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art35MilitarySupportResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 35, "1"⟩, "中国人民解放军、中国人民武装警察部队应当根据需要，按照有关规定为有组织的国防教育活动选派军事教员，提供必要的军事训练场地、设施、器材和其他便利条件。"⟩
    "军队和武警按规定根据需要为“有组织的”国防教育活动提供军事教员与场地器材等便利；军营向社会开放合规许可要求同时满足“经批准”与“按照军队有关规定”，未经批准严禁擅自开放。"
    "范围边界：（1）无组织零散个人活动不触发第 1 款协助义务；（2）`barracksPublicOpeningPermitted` 仅核验军营具体开放行为的许可合规要件，审批已通过而开放方式不合规时返回 `.negated` 仅表示该开放方式不合规，不表示经批准军营依第 35 条第 2 款负有的按规定向社会开放的法定义务消失；涉密营区与审批层级由军队军营开放办法核定。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 35, "2"⟩, "经批准的军营应当按照军队有关规定向社会开放。"⟩
        "第 35 条第 2 款确立经批准的军营按规定向社会开放制度。"])
    art35EvaluateMilitarySupport

/-- 第 35 条全称双输出三态刻画。 -/
theorem art35_military_support_iff (o n a r : FactStatus) :
    ((art35EvaluateMilitarySupport o n a r).organizedActivitySupportDuty = .established ↔
      o = .established ∧ n = .established) ∧
    ((art35EvaluateMilitarySupport o n a r).organizedActivitySupportDuty = .negated ↔
      o = .negated ∨ n = .negated) ∧
    ((art35EvaluateMilitarySupport o n a r).barracksPublicOpeningPermitted = .established ↔
      a = .established ∧ r = .established) ∧
    ((art35EvaluateMilitarySupport o n a r).barracksPublicOpeningPermitted = .negated ↔
      a = .negated ∨ r = .negated) := by
  simp [art35EvaluateMilitarySupport, fs_and_est, fs_and_neg]

/-! ## 第 40 条：负责国防教育的公职人员渎职处分责任 -/

/-- 依第 40 条判定负责国防教育的公职人员滥用职权、玩忽职守、徇私舞弊是否触发依法给予处分。 -/
@[legal_model] def art40PublicOfficialDisciplinarySanction
    (isPublicOfficialInChargeOfDefenseEdu
     abuseOfPower
     neglectOfDuty
     favoritismForPersonalGain : FactStatus) : FactStatus :=
  FactStatus.and isPublicOfficialInChargeOfDefenseEdu
    (FactStatus.or abuseOfPower (FactStatus.or neglectOfDuty favoritismForPersonalGain))

/-- 第 40 条模型绑定。 -/
@[legal_model] def art40PublicOfficialModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 40, "1"⟩, "负责国防教育的公职人员滥用职权、玩忽职守、徇私舞弊的，依法给予处分。"⟩
    "负责国防教育的公职人员存在滥用职权、玩忽职守、徇私舞弊三类行为之一的，依法给予处分；非负责国防教育的公职人员或三类行为均否定时不触发本条处分。"
    "构成犯罪的，另依既有模块第 41 条依法追究刑事责任。"
    art40PublicOfficialDisciplinarySanction

/-- 第 40 条全称三态刻画。 -/
theorem art40_public_official_sanction_iff (p a n f : FactStatus) :
    (art40PublicOfficialDisciplinarySanction p a n f = .established ↔
      p = .established ∧ (a = .established ∨ n = .established ∨ f = .established)) ∧
    (art40PublicOfficialDisciplinarySanction p a n f = .negated ↔
      p = .negated ∨ (a = .negated ∧ n = .negated ∧ f = .negated)) := by
  simp [art40PublicOfficialDisciplinarySanction, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-! ## 第 42 条：2024 年修订版施行日期精确公历三态边界（2024 年 9 月 21 日） -/

/-- 第 42 条规定的 2024 年修订版施行公历日期：2024 年 9 月 21 日。 -/
@[legal_model] def art42EffectiveYmd : Ymd := ⟨2024, 9, 21⟩

/-- 按第 42 条判定给定公历日期 `d` 2024 年修订版是否已施行：
非法公历日期返回 `.undetermined`，早于 2024-09-21 返回 `.negated`，2024-09-21 及之后返回 `.established`。 -/
@[legal_model] def art42InForceOn (d : Ymd) : FactStatus :=
  if d.valid then
    if d.lt art42EffectiveYmd then .negated else .established
  else
    .undetermined

/-- 第 42 条施行日期三态模型绑定。 -/
@[legal_model] def art42InForceModel : LegalModel (Ymd × (Ymd → FactStatus)) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 42, "1"⟩, "本法自2024年9月21日起施行。"⟩
    "2024 年修订版国防教育法自 2024 年 9 月 21 日起施行；有效公历日期早于 2024-09-21 为尚未施行（否定），当日及之后为已施行（成立），非法公历日期保持未定。"
    "2024 年 9 月 21 日恰为 2024 年九月第三个星期六（全民国防教育日）；2001/2018 旧版历史效力由历史文本另核。"
    (assumptions := ["采用公历 Ymd.valid 合法性校验与字典序日期比较 Ymd.lt。"])
    (art42EffectiveYmd, art42InForceOn)

/-- 第 42 条全称三态刻画：精确区分有效施行日及之后、有效施行前日期与非法公历日期。 -/
theorem art42_in_force_tri_state_iff (d : Ymd) :
    (art42InForceOn d = .established ↔ d.valid = true ∧ d.lt ⟨2024, 9, 21⟩ = false) ∧
    (art42InForceOn d = .negated ↔ d.valid = true ∧ d.lt ⟨2024, 9, 21⟩ = true) ∧
    (art42InForceOn d = .undetermined ↔ d.valid = false) := by
  by_cases hv : d.valid = true
  · by_cases hlt : d.lt ⟨2024, 9, 21⟩ = true
    · simp [art42InForceOn, art42EffectiveYmd, hv, hlt]
    · have hltf : d.lt ⟨2024, 9, 21⟩ = false := by cases h : d.lt ⟨2024, 9, 21⟩ <;> simp_all
      simp [art42InForceOn, art42EffectiveYmd, hv, hltf]
  · have hvf : d.valid = false := by cases h : d.valid <;> simp_all
    simp [art42InForceOn, hvf]

/-- 第 42 条结合第 12、26 条公历协同见证：2024 年 9 月 20 日未施行、2024 年 9 月 21 日施行且当日恰为 2024 年全民国防教育日、非法日期 2024-09-31 保持未定。 -/
theorem art42_effective_day_is_2024_defense_education_day :
    art42InForceOn ⟨2024, 9, 20⟩ = .negated ∧
    art42InForceOn art42EffectiveYmd = .established ∧
    art26IsDefenseEducationDay art42EffectiveYmd = .established ∧
    art42InForceOn ⟨2024, 9, 31⟩ = .undetermined := by
  decide

end CnLaw.Semantics.Administrative.NationalDefenseEducationFull.SocialGuaranteesAndLiability
