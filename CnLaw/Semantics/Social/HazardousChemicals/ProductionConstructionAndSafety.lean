import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第三章 生产和储存安全（上：第 23–33 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，对第三章前半段（第 23–33 条）——建设项目安全条件与安全设施审查验收、
危险化学品输送管道七日事前书面通知、生产企业关键人员考核与从业人员学历培训、安全生产许可与工业产品生产许可试生产销售门槛、
中文化学品安全技术说明书与标签及包装物容器检验与三年检查记录保存——进行纯内核三态建模、精确公历与工作日核验及全称双向性质证明。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.ProductionConstructionAndSafety

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第二十三条至第二十七条：建设项目安全条件审查、“三同时”、设计与竣工验收 -/

/-- 第二十三条：建设项目安全条件审查主管分流（设区市级以上应急管理部门 vs 港口行政管理部门）及 20 个工作日精确审查时限。 -/
@[legal_model] def art23SafetyConditionReviewModel :
    LegalModel (FactStatus → FactStatus → DaySchedule → Ymd → Ymd → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 23, "2"⟩
      "建设单位应当委托具备国家规定的资质条件的机构对危险化学品建设项目进行安全评价，并将安全评价情况报建设项目所在地设区的市级以上人民政府应急管理部门；应急管理部门应当自收到报告之日起二十个工作日内作出安全条件审查决定，并书面通知建设单位。具体办法由国务院应急管理部门制定。")
    "一般危险化学品建设项目须委托具资质机构安全评价并报设区市级以上应急管理部门，后者须自收到报告之日起 20 个工作日内作出决定并书面通知；危险化学品港口建设项目分流由港口行政管理部门进行安全条件审查。"
    "输出二元组分别核验（1）建设单位评价与对口报审程序合规；（2）一般建设项目应急管理部门 20 个工作日精确审查与书面通知合规（工作日按 `TimePeriod.computePeriodEnd` 失败关闭计算）。"
    (fun isPortProject qualifiedEvalAndProperlySubmitted sched receiptDay decisionDay writtenNotified =>
      let submitOk := qualifiedEvalAndProperlySubmitted
      let emTimely :=
        isPortProject.or
          ((withinExactWorkingDays 20 sched receiptDay decisionDay).and writtenNotified)
      (submitOk, emTimely))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 23, "1"⟩ "危险化学品建设项目应当由应急管理部门进行安全条件审查。")
        "第一款：危险化学品建设项目由应急管理部门进行安全条件审查。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 23, "3"⟩
        "新建、改建、扩建储存、装卸危险化学品的港口建设项目（以下统称危险化学品港口建设项目），由港口行政管理部门按照国务院交通运输主管部门的规定进行安全条件审查。")
        "第三款：危险化学品港口建设项目由港口行政管理部门进行安全条件审查。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 23, "4"⟩ "承担安全评价等职责的机构的资质条件由国务院应急管理部门会同有关部门规定。")
        "第四款：安全评价机构资质条件制定权限。"])
    (externalFacts := ["是否属危险化学品港口建设项目、是否委托具资质机构评价并向法定对口部门报审、工作日历表、收到报告日、作出决定日及是否书面通知。"])

/-- 第二十三条：评价报审与 20 个工作日精确审查时限双输出全称充要条件。 -/
theorem art23_safety_condition_review_iff
    (isPort sub : FactStatus) (sched : DaySchedule) (r d : Ymd) (notified : FactStatus) :
    ((art23SafetyConditionReviewModel.expected isPort sub sched r d notified).1 = .established ↔
      sub = .established) ∧
    ((art23SafetyConditionReviewModel.expected isPort sub sched r d notified).1 = .negated ↔
      sub = .negated) ∧
    ((art23SafetyConditionReviewModel.expected isPort sub sched r d notified).2 = .established ↔
      isPort = .established ∨
      (r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
       (∃ due, computePeriodEnd r (.workingDays 20) .excludeStartDay .noRollover sched = .determined due ∧
          d.le due = true) ∧
       notified = .established)) ∧
    ((art23SafetyConditionReviewModel.expected isPort sub sched r d notified).2 = .negated ↔
      isPort = .negated ∧
      ((r.valid = true ∧ d.valid = true ∧ d.lt r = false ∧
        ∃ due, computePeriodEnd r (.workingDays 20) .excludeStartDay .noRollover sched = .determined due ∧
          d.le due = false) ∨
       notified = .negated)) := by
  simp [art23SafetyConditionReviewModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, withinExactWorkingDays_est_iff, withinExactWorkingDays_neg_iff, and_assoc]

/-- 第二十四条：建设项目与港口建设项目安全设施“三同时”及投资纳入概算。 -/
@[legal_model] def art24ThreeSimultaneousModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 24, "1"⟩
      "危险化学品建设项目和危险化学品港口建设项目的安全设施，必须与主体工程同时设计、同时施工、同时投入生产和使用。安全设施投资应当纳入建设项目概算。")
    "危险化学品建设项目和港口建设项目的安全设施须同时设计、同时施工、同时投入生产和使用，且安全设施投资须纳入建设项目概算。"
    "四项核心要求缺一不可，任一否定即判定违反本条，未核项保留 `.undetermined`。"
    (fun simDesign simBuild simOperation includedInBudget =>
      simDesign.and (simBuild.and (simOperation.and includedInBudget)))
    (externalFacts := ["安全设施是否与主体工程同时设计、同时施工、同时投入生产和使用，投资是否纳入项目概算。"])

/-- 第二十四条：“三同时”与投资入概算四要件全称充要条件。 -/
theorem art24_three_simultaneous_iff (d b o bg : FactStatus) :
    (art24ThreeSimultaneousModel.expected d b o bg = .established ↔
      d = .established ∧ b = .established ∧ o = .established ∧ bg = .established) ∧
    (art24ThreeSimultaneousModel.expected d b o bg = .negated ↔
      d = .negated ∨ b = .negated ∨ o = .negated ∨ bg = .negated) := by
  simp [art24ThreeSimultaneousModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十五条：安全设施设计人、设计单位责任与安全保障措施建议义务。 -/
@[legal_model] def art25DesignResponsibilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 25, "1"⟩
      "危险化学品建设项目和危险化学品港口建设项目安全设施的设计人、设计单位应当对安全设施设计负责。在安全设施设计中应当提出保障安全的措施建议。")
    "设计人与设计单位对安全设施设计承担责任，且须在安全设施设计中提出保障安全的措施建议。"
    "两项义务合取评估。"
    (fun designAccountable safetyRecommendationsIncluded =>
      designAccountable.and safetyRecommendationsIncluded)
    (externalFacts := ["设计人与设计单位是否依法履行安全设施设计责任、设计文件中是否提出保障安全的措施建议。"])

/-- 第二十五条：安全设施设计责任全称充要条件。 -/
theorem art25_design_responsibility_iff (a r : FactStatus) :
    (art25DesignResponsibilityModel.expected a r = .established ↔
      a = .established ∧ r = .established) ∧
    (art25DesignResponsibilityModel.expected a r = .negated ↔
      a = .negated ∨ r = .negated) := by
  simp [art25DesignResponsibilityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第二十六条：安全设施设计审查双轨管辖（一般项目报设区市级以上应急管理部门；港口项目报港口行政管理部门）。 -/
@[legal_model] def art26SafetyFacilityDesignReviewModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 26, "1"⟩
      "危险化学品建设项目的安全设施设计应当报所在地设区的市级以上人民政府应急管理部门审查。具体办法由国务院应急管理部门制定。")
    "一般危险化学品建设项目安全设施设计须报设区市级以上应急管理部门审查；港口建设项目安全设施设计须由港口行政管理部门审查。"
    "严格区分两类项目对应审查机关，防止跨机关误报。"
    (fun isPortProject reviewedByMunicipalPlusEm reviewedByPortAdmin =>
      (isPortProject.not.and reviewedByMunicipalPlusEm).or
        (isPortProject.and reviewedByPortAdmin))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 26, "2"⟩ "危险化学品港口建设项目的安全设施设计，由港口行政管理部门按照国家有关规定进行审查。")
        "第二款：港口建设项目安全设施设计由港口行政管理部门审查。"])
    (externalFacts := ["是否属港口建设项目、一般项目是否报设区市级以上应急管理部门审查、港口项目是否经港口行政管理部门审查。"])

/-- 第二十六条：安全设施设计审查双轨管辖全称充要条件。 -/
theorem art26_safety_facility_design_review_iff (p em port : FactStatus) :
    (art26SafetyFacilityDesignReviewModel.expected p em port = .established ↔
      (p = .negated ∧ em = .established) ∨ (p = .established ∧ port = .established)) ∧
    (art26SafetyFacilityDesignReviewModel.expected p em port = .negated ↔
      (p = .established ∨ em = .negated) ∧ (p = .negated ∨ port = .negated)) := by
  simp [art26SafetyFacilityDesignReviewModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第二十七条：按批准设计施工、工程监理同步委托、安全设施验收合格方可投产使用及监管核查。 -/
@[legal_model] structure ConstructionAcceptanceFacts where
  builtPerApprovedDesign : FactStatus
  projectRequiresSupervision : FactStatus
  safetySupervisionEntrusted : FactStatus
  acceptancePassed : FactStatus
  putIntoProductionOrUse : FactStatus

/-- 第二十七条：核验（1）施工与监理合规（实行工程监理的项目须一并委托安全设施监理）；
（2）投产使用前验收前置门禁（未验收合格禁止投入生产和使用）。 -/
@[legal_model] def art27ConstructionAndAcceptanceModel :
    LegalModel (ConstructionAcceptanceFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 27, "1"⟩
      "施工单位必须按照批准的安全设施设计施工，并对安全设施的工程质量和施工安全负责。实行工程监理的危险化学品建设项目，建设单位应当对安全设施施工一并委托监理。")
    "施工单位必须按批准的安全设施设计施工，实行工程监理的项目须一并委托安全设施监理；建设单位须组织安全设施验收，验收合格后方可投入生产和使用。"
    "输出二元组分别核验（1）施工与监理合规；（2）投产使用前验收合格门禁合规。"
    (fun f =>
      let buildOk := f.builtPerApprovedDesign.and
        (f.projectRequiresSupervision.not.or f.safetySupervisionEntrusted)
      let prodGateOk := f.putIntoProductionOrUse.not.or f.acceptancePassed
      (buildOk, prodGateOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 27, "2"⟩ "建设单位应当组织对安全设施进行验收，验收合格方可投入生产和使用。")
        "第二款：安全设施验收合格方可投入生产和使用。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 27, "3"⟩
        "对危险化学品建设项目和危险化学品港口建设项目负有安全生产监督管理职责的部门应当加强对建设单位验收活动和验收结果的监督核查。")
        "第三款：监管部门对验收活动及验收结果的监督核查。"])
    (externalFacts := ["是否按批准安全设施设计施工、项目是否实行工程监理、是否一并委托安全设施监理、安全设施是否验收合格、是否已投入生产或使用。"])

/-- 第二十七条：按图施工同步监理与验收前置门禁双输出全称充要条件。 -/
theorem art27_construction_and_acceptance_iff (f : ConstructionAcceptanceFacts) :
    ((art27ConstructionAndAcceptanceModel.expected f).1 = .established ↔
      f.builtPerApprovedDesign = .established ∧
      (f.projectRequiresSupervision = .negated ∨ f.safetySupervisionEntrusted = .established)) ∧
    ((art27ConstructionAndAcceptanceModel.expected f).1 = .negated ↔
      f.builtPerApprovedDesign = .negated ∨
      (f.projectRequiresSupervision = .established ∧ f.safetySupervisionEntrusted = .negated)) ∧
    ((art27ConstructionAndAcceptanceModel.expected f).2 = .established ↔
      f.putIntoProductionOrUse = .negated ∨ f.acceptancePassed = .established) ∧
    ((art27ConstructionAndAcceptanceModel.expected f).2 = .negated ↔
      f.putIntoProductionOrUse = .established ∧ f.acceptancePassed = .negated) := by
  simp [art27ConstructionAndAcceptanceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-! ## 第二十八条至第三十三条：输送管道七日通知、人员考核、许可、说明书标签与包装容器 -/

/-- 第二十八条精确公历七日前通知判定：`noticeDay` 是否不晚于 `commencementDay` 往前推 7 个公历日。
任一日期无效或 `commencementDay` 早于 7 日可减范围返回 `.undetermined`。 -/
@[legal_auxiliary "第二十八条开工前七日精确公历日期比较，调用 TimePeriod.Ymd.subDays?"]
def notifiedSevenDaysBefore (noticeDay commencementDay : Ymd) : FactStatus :=
  if !noticeDay.valid || !commencementDay.valid then
    .undetermined
  else
    match commencementDay.subDays? 7 with
    | none => .undetermined
    | some cutoff => FactStatus.ofBool (noticeDay.le cutoff)

/-- 第二十八条：公共区域危险化学品输送管道标志巡护，及可能危及管道安全的施工作业开工七日前书面通知、
共同制定应急预案防护措施与管道所属单位指派专人现场保护指导。 -/
@[legal_model] structure PipelineSafetyFacts where
  pipelineMarkedAndPatrolled : FactStatus
  mayEndangerPipeline : FactStatus
  writtenNoticeDay : Ymd
  commencementDay : Ymd
  jointPlanAndMeasures : FactStatus
  ownerAssignedOnsiteGuide : FactStatus

/-- 第二十八条：输出（1）管道所属单位日常标志、检查、检测、巡护合规；（2）危及管道安全施工的七日前书面通知、
共同预案措施及管道所属单位专人现场指导合规。 -/
@[legal_model] def art28PipelineSafetyModel :
    LegalModel (PipelineSafetyFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 28, "3"⟩
      "进行可能危及危险化学品管道安全的施工作业，施工单位应当在开工的七日前将施工方案书面通知管道所属单位，并与管道所属单位共同制定应急预案，采取相应的安全防护措施。管道所属单位应当指派专门人员到现场进行管道安全保护指导。")
    "管道所属单位须对管道设置明显标志并定期检查检测巡护；进行可能危及管道安全的施工作业须在开工七日前书面通知管道所属单位、共同制定应急预案并采取安全防护措施，且管道所属单位须指派专人到场指导。"
    "七日前采用 `TimePeriod.Ymd.subDays? 7` 精确公历减法，有效日期缺失或倒置保留 `.undetermined`。"
    (fun f =>
      let workOk :=
        f.mayEndangerPipeline.not.or
          ((notifiedSevenDaysBefore f.writtenNoticeDay f.commencementDay).and
            (f.jointPlanAndMeasures.and f.ownerAssignedOnsiteGuide))
      (f.pipelineMarkedAndPatrolled, workOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 28, "1"⟩
        "生产、储存危险化学品的单位在公共区域埋地、地面和架空的危险化学品输送管道及其附属设施的安全管理，应当符合法律、行政法规的规定和国家标准、行业标准的要求。")
        "第一款：公共区域埋地地面架空管道安全管理合规要求。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 28, "2"⟩
        "生产、储存危险化学品的单位，应当对其敷设的危险化学品管道设置明显标志，并对危险化学品管道定期检查、检测、巡护。")
        "第二款：管道设置明显标志与定期检查检测巡护。"])
    (externalFacts := ["管道是否设置标志并定期检查检测巡护、施工是否可能危及管道安全、书面通知日与开工日、是否共同制定预案采取防护、管道所属单位是否派专人现场指导。"])

/-- 第二十八条：管道日常维护与开工七日前通知施工保护双输出全称充要条件。 -/
theorem art28_pipeline_safety_iff (f : PipelineSafetyFacts) :
    ((art28PipelineSafetyModel.expected f).1 = .established ↔
      f.pipelineMarkedAndPatrolled = .established) ∧
    ((art28PipelineSafetyModel.expected f).1 = .negated ↔
      f.pipelineMarkedAndPatrolled = .negated) ∧
    ((art28PipelineSafetyModel.expected f).2 = .established ↔
      f.mayEndangerPipeline = .negated ∨
      (f.writtenNoticeDay.valid = true ∧ f.commencementDay.valid = true ∧
       (∃ cutoff, f.commencementDay.subDays? 7 = some cutoff ∧ f.writtenNoticeDay.le cutoff = true) ∧
       f.jointPlanAndMeasures = .established ∧ f.ownerAssignedOnsiteGuide = .established)) ∧
    ((art28PipelineSafetyModel.expected f).2 = .negated ↔
      f.mayEndangerPipeline = .established ∧
      ((f.writtenNoticeDay.valid = true ∧ f.commencementDay.valid = true ∧
        ∃ cutoff, f.commencementDay.subDays? 7 = some cutoff ∧ f.writtenNoticeDay.le cutoff = false) ∨
       f.jointPlanAndMeasures = .negated ∨ f.ownerAssignedOnsiteGuide = .negated)) := by
  unfold art28PipelineSafetyModel LegalModel.literal notifiedSevenDaysBefore
  dsimp only
  simp only [and_est_iff, and_neg_iff, or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · constructor
    · intro h
      rcases h with h1 | ⟨h2, h3, h4⟩
      · exact Or.inl h1
      · right
        by_cases hw : f.writtenNoticeDay.valid = true
        · by_cases hc : f.commencementDay.valid = true
          · simp only [hw, hc, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h2
            cases hsub : f.commencementDay.subDays? 7 with
            | none => simp [hsub] at h2
            | some cutoff =>
              rw [hsub] at h2
              rw [ofBool_est_iff] at h2
              exact ⟨hw, hc, ⟨cutoff, rfl, h2⟩, h3, h4⟩
          · simp [hw, hc] at h2
        · simp [hw] at h2
    · intro h
      rcases h with h1 | ⟨hw, hc, ⟨cutoff, hsub, hle⟩, h3, h4⟩
      · exact Or.inl h1
      · right
        refine ⟨?_, h3, h4⟩
        simp [hw, hc, hsub, ofBool_est_iff, hle]
  · constructor
    · intro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases h2 with h2a | h2b | h2c
      · left
        by_cases hw : f.writtenNoticeDay.valid = true
        · by_cases hc : f.commencementDay.valid = true
          · simp only [hw, hc, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h2a
            cases hsub : f.commencementDay.subDays? 7 with
            | none => simp [hsub] at h2a
            | some cutoff =>
              rw [hsub] at h2a
              rw [ofBool_neg_iff] at h2a
              exact ⟨hw, hc, cutoff, rfl, h2a⟩
          · simp [hw, hc] at h2a
        · simp [hw] at h2a
      · exact Or.inr (Or.inl h2b)
      · exact Or.inr (Or.inr h2c)
    · intro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨hw, hc, cutoff, hsub, hle⟩ | h2b | h2c
      · left
        simp [hw, hc, hsub, ofBool_neg_iff, hle]
      · exact Or.inr (Or.inl h2b)
      · exact Or.inr (Or.inr h2c)

/-- 第二十九条：生产企业主要负责人（含法定代表人、实际控制人、实际负责人）及安全管理人员应急考核，
与从业人员国家学历要求、培训考核上岗及定期培训制度。 -/
@[legal_model] def art29ProducerPersonnelModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 29, "1"⟩
      "危险化学品生产企业主要负责人（包括法定代表人、实际控制人、实际负责人）和安全生产管理人员应当具备相应的安全生产知识和管理能力，并经应急管理部门考核合格。")
    "生产企业主要负责人（明确含法定代表人、实际控制人、实际负责人）与安全管理人员须具备知识能力并经应急管理部门考核合格；从业人员须满足国家规定学历要求且培训考核合格后上岗，企业须建立定期培训制度。"
    "输出二元组分别核验（1）管理层考核适格；（2）从业人员学历考核上岗及企业培训制度合规。"
    (fun managersPassedEmExam staffMeetsEduReq staffTrainedAndPassed regularTrainingSystem =>
      (managersPassedEmExam, staffMeetsEduReq.and (staffTrainedAndPassed.and regularTrainingSystem)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 29, "2"⟩
        "危险化学品生产企业从业人员应当满足国家规定的学历要求，接受安全生产教育和培训，考核合格后上岗作业。")
        "第二款：从业人员学历要求与培训考核合格上岗。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 29, "3"⟩
        "危险化学品生产企业应当建立健全安全培训管理制度，定期组织培训，提高从业人员安全意识和安全生产技能水平。")
        "第三款：安全培训管理制度与定期培训。"])
    (externalFacts := ["主要负责人及安全管理人员是否经应急管理部门考核合格、从业人员是否满足国家学历要求及考核合格、企业是否建立并执行定期培训制度。"])

/-- 第二十九条：生产企业管理层考核与从业人员学历培训双输出全称充要条件。 -/
theorem art29_producer_personnel_iff (m edu tr sys : FactStatus) :
    ((art29ProducerPersonnelModel.expected m edu tr sys).1 = .established ↔ m = .established) ∧
    ((art29ProducerPersonnelModel.expected m edu tr sys).1 = .negated ↔ m = .negated) ∧
    ((art29ProducerPersonnelModel.expected m edu tr sys).2 = .established ↔
      edu = .established ∧ tr = .established ∧ sys = .established) ∧
    ((art29ProducerPersonnelModel.expected m edu tr sys).2 = .negated ↔
      edu = .negated ∨ tr = .negated ∨ sys = .negated) := by
  simp [art29ProducerPersonnelModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第三十条：危险化学品安全生产许可、目录内工业产品生产许可及试生产产品经资质机构检验合格方可销售。 -/
@[legal_model] structure ProducerPermitFacts where
  holdsSafetyProdPermit : FactStatus
  inIndustrialPermitCatalogue : FactStatus
  holdsIndustrialPermit : FactStatus
  isTrialProductionSale : FactStatus
  passedQualifiedInspection : FactStatus
  issuingAuthorityDisclosed : FactStatus

/-- 第三十条：输出（1）生产许可资质完备性（必具安全生产许可，目录内产品须叠加工业产品生产许可）；
（2）试生产产品销售合法性（取得工业产品生产许可且经资质机构检验合格）；（3）发证公开合规。 -/
@[legal_model] def art30ProducerPermitModel :
    LegalModel (ProducerPermitFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 30, "1"⟩ "危险化学品生产企业进行生产前，应当依照有关安全生产许可法律、行政法规的规定，取得危险化学品安全生产许可证。")
    "危险化学品生产企业生产前须取得安全生产许可证；产品列入工业产品生产许可目录的还须取得工业产品生产许可证；试生产的危险化学品须在取得工业产品生产许可证后经资质机构检验合格方可销售；发证机关须及时公开颁证情况。"
    "三元组分别核验（1）生产前许可资质合规；（2）试生产销售合规；（3）发证公开义务合规。"
    (fun f =>
      let prodPermitOk := f.holdsSafetyProdPermit.and
        (f.inIndustrialPermitCatalogue.not.or f.holdsIndustrialPermit)
      let trialSaleOk := f.isTrialProductionSale.not.or
        (f.holdsIndustrialPermit.and f.passedQualifiedInspection)
      (prodPermitOk, trialSaleOk, f.issuingAuthorityDisclosed))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 30, "2"⟩
        "生产列入国家实行生产许可证制度的工业产品目录的危险化学品的企业，还应当依照有关工业产品生产许可法律、行政法规的规定，取得工业产品生产许可证。试生产的危险化学品，在取得工业产品生产许可证后，经具有相应资质的检验机构检验合格可以销售。")
        "第二款：工业产品生产许可及试生产经资质机构检验合格方可销售。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 30, "3"⟩
        "负责颁发危险化学品安全生产许可证、工业产品生产许可证的部门，应当将其颁发许可证的情况依照有关法律、行政法规的规定及时向社会公开。")
        "第三款：发证情况及时向社会公开。"])
    (externalFacts := ["是否取得安全生产许可证、是否列入工业产品生产许可目录、是否取得工业产品生产许可证、是否涉及试生产销售及是否经资质机构检验合格、发证情况是否及时公开。"])

/-- 第三十条：生产许可、试生产销售与颁证公开三输出全称充要条件。 -/
theorem art30_producer_permit_iff (f : ProducerPermitFacts) :
    let r := art30ProducerPermitModel.expected f
    (r.1 = .established ↔
      f.holdsSafetyProdPermit = .established ∧
      (f.inIndustrialPermitCatalogue = .negated ∨ f.holdsIndustrialPermit = .established)) ∧
    (r.1 = .negated ↔
      f.holdsSafetyProdPermit = .negated ∨
      (f.inIndustrialPermitCatalogue = .established ∧ f.holdsIndustrialPermit = .negated)) ∧
    (r.2.1 = .established ↔
      f.isTrialProductionSale = .negated ∨
      (f.holdsIndustrialPermit = .established ∧ f.passedQualifiedInspection = .established)) ∧
    (r.2.1 = .negated ↔
      f.isTrialProductionSale = .established ∧
      (f.holdsIndustrialPermit = .negated ∨ f.passedQualifiedInspection = .negated)) ∧
    (r.2.2 = .established ↔ f.issuingAuthorityDisclosed = .established) ∧
    (r.2.2 = .negated ↔ f.issuingAuthorityDisclosed = .negated) := by
  simp [art30ProducerPermitModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十一条：生产企业、进口企业中文化学品安全技术说明书与中文安全标签，及发现新危险特性立即公告并及时修订。 -/
@[legal_model] def art31SdsAndLabelModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 31, "1"⟩
      "危险化学品生产企业、进口企业应当提供与其生产、进口的危险化学品相符的中文化学品安全技术说明书，并在危险化学品包装（包括外包装件，下同）上粘贴、印刷或者拴挂与包装内危险化学品相符的中文化学品安全标签。化学品安全技术说明书和化学品安全标签应当符合国家标准的要求。")
    "生产企业与进口企业须提供相符且合标的中文化学品安全技术说明书并在包装上粘贴/印刷/拴挂相符且合标的中文安全标签；发现新危险特性须立即公告并及时修订说明书与标签。"
    "两项输出分别核验（1）基础中文说明书与标签提供及合标；（2）发现新危险特性后的公告修订合规。"
    (fun sdsProvidedAndMatching labelAffixedAndMatching meetsNationalStd
         newHazardFound announcedImmediately revisedTimely =>
      (sdsProvidedAndMatching.and (labelAffixedAndMatching.and meetsNationalStd),
       newHazardFound.not.or (announcedImmediately.and revisedTimely)))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 31, "2"⟩
        "危险化学品生产企业、进口企业发现其生产或者进口的危险化学品有新的危险特性的，应当立即公告，及时修订其化学品安全技术说明书和化学品安全标签。")
        "第二款：发现新危险特性立即公告并及时修订说明书和标签。"])
    (externalFacts := ["是否提供相符中文安全技术说明书、包装是否粘贴印刷拴挂相符中文安全标签、是否符合国家标准、是否发现新危险特性、是否立即公告并及时修订。"])

/-- 第三十一条：说明书标签合规与新危险特性公告修订双输出全称充要条件。 -/
theorem art31_sds_and_label_iff (sds lbl std nh ann rev : FactStatus) :
    ((art31SdsAndLabelModel.expected sds lbl std nh ann rev).1 = .established ↔
      sds = .established ∧ lbl = .established ∧ std = .established) ∧
    ((art31SdsAndLabelModel.expected sds lbl std nh ann rev).1 = .negated ↔
      sds = .negated ∨ lbl = .negated ∨ std = .negated) ∧
    ((art31SdsAndLabelModel.expected sds lbl std nh ann rev).2 = .established ↔
      nh = .negated ∨ (ann = .established ∧ rev = .established)) ∧
    ((art31SdsAndLabelModel.expected sds lbl std nh ann rev).2 = .negated ↔
      nh = .established ∧ (ann = .negated ∨ rev = .negated)) := by
  simp [art31SdsAndLabelModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第三十二条：危险化学品包装标准合规及材质、型式、规格、方法与单件质量适配性。 -/
@[legal_model] def art32PackagingFitnessModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 32, "1"⟩ "危险化学品的包装应当符合法律、行政法规、规章的规定和国家标准、行业标准的要求。")
    "危险化学品包装须同时符合法律法规规章及国家/行业标准，且包装物容器材质及包装型式、规格、方法、单件质量须与所包装危险化学品性质用途相适应。"
    "两款要求合取判定包装合规。"
    (fun meetsLegalAndStd adaptedToPropertyAndUse =>
      meetsLegalAndStd.and adaptedToPropertyAndUse)
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 32, "2"⟩
        "危险化学品包装物、容器的材质以及危险化学品包装的型式、规格、方法和单件质量，应当与所包装的危险化学品的性质和用途相适应。")
        "第二款：材质、型式、规格、方法和单件质量与危化品性质用途相适应。"])
    (externalFacts := ["包装是否符合法律法规规章及国家行业标准、包装物容器材质及型式规格方法单件质量是否与危化品性质用途相适应。"])

/-- 第三十二条：包装规范与适配性全称充要条件。 -/
theorem art32_packaging_fitness_iff (std adp : FactStatus) :
    (art32PackagingFitnessModel.expected std adp = .established ↔
      std = .established ∧ adp = .established) ∧
    (art32PackagingFitnessModel.expected std adp = .negated ↔
      std = .negated ∨ adp = .negated) := by
  simp [art32PackagingFitnessModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第三十三条：包装物容器生产许可与出厂检验、运输船舶及配载容器海事认定检验、
重复使用前检查维修更换及检查记录至少保存三年（精确公历三年）。 -/
@[legal_model] structure ContainerInspectionFacts where
  inIndustrialPermitCat : FactStatus
  holdsIndustrialPermit : FactStatus
  containerPassedFactoryInspection : FactStatus
  isVesselOrVesselContainer : FactStatus
  vesselPassedMsaRecognizedInspection : FactStatus
  isReusableContainer : FactStatus
  checkedBeforeReuse : FactStatus
  hazardFound : FactStatus
  repairedOrReplaced : FactStatus
  checkRecordDay : Ymd
  recordDiscardDay : Ymd

/-- 第三十三条：输出三元组分别核验（1）目录内包装物容器生产许可及出厂检验合格；（2）危化品运输船舶及配载容器海事认定机构检验合格；
（3）重复使用前检查、发现隐患及时维修更换及检查记录精确公历保存不少于三年。 -/
@[legal_model] def art33PackagingAndReuseModel :
    LegalModel (ContainerInspectionFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 33, "3"⟩
      "对重复使用的危险化学品包装物、容器，使用单位在重复使用前应当进行检查；发现存在安全隐患的，应当及时维修或者更换。使用单位应当对检查情况作出记录，记录的保存期限不得少于三年。")
    "目录内包装物容器企业须持工业产品生产许可并经资质机构检验合格方可出厂销售；危化品运输船舶及配载容器须经国家海事管理机构认定的船检机构检验合格方可投入使用；重复使用包装物容器须在重复使用前检查、发现隐患及时维修或更换，并保存检查记录不少于精确公历三年。"
    "记录保存期限调用 `retainedAtLeastYears 3`（底层 `TimePeriod.Ymd.addYearsClamped? 3`），不采用 1095 日近似。"
    (fun f =>
      let factoryOk := f.inIndustrialPermitCat.not.or
        (f.holdsIndustrialPermit.and f.containerPassedFactoryInspection)
      let vesselOk := f.isVesselOrVesselContainer.not.or f.vesselPassedMsaRecognizedInspection
      let reuseOk := f.isReusableContainer.not.or
        (f.checkedBeforeReuse.and
          ((f.hazardFound.not.or f.repairedOrReplaced).and
            (retainedAtLeastYears 3 f.checkRecordDay f.recordDiscardDay)))
      (factoryOk, vesselOk, reuseOk))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 33, "1"⟩
        "生产列入国家实行生产许可证制度的工业产品目录的危险化学品包装物、容器的企业，应当依照有关工业产品生产许可法律、行政法规的规定，取得工业产品生产许可证；其生产的危险化学品包装物、容器经具有相应资质的检验机构检验合格，方可出厂销售。")
        "第一款：目录内包装物容器工业产品生产许可与出厂检验合格门禁。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 33, "2"⟩
        "运输危险化学品的船舶及其配载的容器，应当符合有关法律、行政法规、规章以及强制性标准和技术规范的要求，并经国家海事管理机构认定的船舶检验机构检验合格，方可投入使用。")
        "第二款：运输危化品船舶及配载容器海事认定检验合格门禁。"])
    (externalFacts := ["是否列入工业产品许可目录、是否持证及出厂检验合格、是否属危化品运输船舶及配载容器、是否经海事认定机构检验合格、是否重复使用包装物容器、使用前检查及隐患维修更换情况、检查记录日与销毁日。"])

/-- 第三十三条：包装容器生产出厂、船舶船检及重复使用检查三年记录三输出全称充要条件。 -/
theorem art33_packaging_and_reuse_iff (f : ContainerInspectionFacts) :
    let r := art33PackagingAndReuseModel.expected f
    (r.1 = .established ↔
      f.inIndustrialPermitCat = .negated ∨
      (f.holdsIndustrialPermit = .established ∧ f.containerPassedFactoryInspection = .established)) ∧
    (r.1 = .negated ↔
      f.inIndustrialPermitCat = .established ∧
      (f.holdsIndustrialPermit = .negated ∨ f.containerPassedFactoryInspection = .negated)) ∧
    (r.2.1 = .established ↔
      f.isVesselOrVesselContainer = .negated ∨ f.vesselPassedMsaRecognizedInspection = .established) ∧
    (r.2.1 = .negated ↔
      f.isVesselOrVesselContainer = .established ∧ f.vesselPassedMsaRecognizedInspection = .negated) ∧
    (r.2.2 = .established ↔
      f.isReusableContainer = .negated ∨
      (f.checkedBeforeReuse = .established ∧
       (f.hazardFound = .negated ∨ f.repairedOrReplaced = .established) ∧
       f.checkRecordDay.valid = true ∧ f.recordDiscardDay.valid = true ∧
       f.recordDiscardDay.lt f.checkRecordDay = false ∧
       ∃ minEnd, f.checkRecordDay.addYearsClamped? 3 = some minEnd ∧
         minEnd.le f.recordDiscardDay = true)) ∧
    (r.2.2 = .negated ↔
      f.isReusableContainer = .established ∧
      (f.checkedBeforeReuse = .negated ∨
       (f.hazardFound = .established ∧ f.repairedOrReplaced = .negated) ∨
       (f.checkRecordDay.valid = true ∧ f.recordDiscardDay.valid = true ∧
        f.recordDiscardDay.lt f.checkRecordDay = false ∧
        ∃ minEnd, f.checkRecordDay.addYearsClamped? 3 = some minEnd ∧
          minEnd.le f.recordDiscardDay = false))) := by
  simp [art33PackagingAndReuseModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff,
    retainedAtLeastYears_est_iff, retainedAtLeastYears_neg_iff]

end CnLaw.Semantics.Social.HazardousChemicals.ProductionConstructionAndSafety
