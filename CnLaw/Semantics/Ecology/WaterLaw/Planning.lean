import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国水法（2016-07-02 修正）——水资源规划（第14至19条）

法源与版本：采用 2016 年 7 月 2 日修正施行文本（全国法律目录 `cn_07_007`）。
本模块覆盖第二章水资源规划全部 6 条：
- 第14条：全国战略规划、流域规划与区域规划分类（综合规划/专业规划）及 12 类专业规划界定；
- 第15条：规划服从顺位（区域服从流域、专业服从综合）与多规协调义务；
- 第16条：水资源综合科学考察调查评价、信息系统与动态监测、基本水文资料公开；
- 第17条：三级综合规划与专业规划编制、审核、批准、备案路线及防洪/水保转致；
- 第18条：经批准规划的严格执行义务与按原编制程序经原批准机关修改锁；
- 第19条：建设水工程的规划同意书（流域机构 vs 地方水行政部门分管）、未取得不得开工及防洪转致/跨区征求意见。

共同口径：采用 `FactStatus` 三值逻辑，未核定事实保持 `.undetermined`。
-/

namespace CnLaw.Semantics.Ecology.WaterLaw.Planning
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的通用等价式，不承载法条判断"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用等价式，不承载法条判断"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第14条：水资源规划体系分类 -/

/-- 第14条第2款确立的四类流域/区域规划。 -/
@[legal_model, legal_non_action] inductive WaterPlanCategory where
  | basinComprehensive
  | basinSpecialized
  | regionalComprehensive
  | regionalSpecialized
  deriving DecidableEq, Repr

@[legal_model] def art14PlanCategories : LegalModel (List WaterPlanCategory) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 14) "2"
        "开发、利用、节约、保护水资源和防治水害，应当按照流域、区域统一制定规划。规划分为流域规划和区域规划。流域规划包括流域综合规划和流域专业规划；区域规划包括区域综合规划和区域专业规划。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 14) "1"
                       "国家制定全国水资源战略规划。", .relatedProvision,
                     "第14条第1款规定全国水资源战略规划。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 14) "3"
                       "前款所称综合规划，是指根据经济社会发展需要和水资源开发利用现状编制的开发、利用、节约、保护水资源和防治水害的总体部署。前款所称专业规划，是指防洪、治涝、灌溉、航运、供水、水力发电、竹木流放、渔业、水资源保护、水土保持、防沙治沙、节约用水等规划。",
                     .relatedProvision, "第14条第3款界定综合规划与专业规划的内涵及开放列举。"⟩]
     conclusion := "水资源规划按流域与区域二维划分为流域综合规划、流域专业规划、区域综合规划、区域专业规划四类。"
     scopeNote := "第3款专业规划末带“等”字属开放列举，本类型仅刻画第2款四类结构划分。"
     externalFacts := ["待归类规划的编制范围（流域或区域）与内容性质（综合或专业）。"] },
   [.basinComprehensive, .basinSpecialized, .regionalComprehensive, .regionalSpecialized]⟩

@[legal_model] def art14PlanCategoryTerms : LegalModel.EnumerationMapping art14PlanCategories :=
  { entries := [("流域综合规划", [.basinComprehensive]),
                ("流域专业规划", [.basinSpecialized]),
                ("区域综合规划", [.regionalComprehensive]),
                ("区域专业规划", [.regionalSpecialized])] }

/-- 判断一项水资源规划是否符合第14条的统一规划及分类定位。 -/
@[legal_model] def art14Classification :
    LegalModel (Option WaterPlanCategory → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14PlanCategories.reading.source
     supporting := art14PlanCategories.reading.supporting
     methods := [.literal]
     conclusion := "流域或区域规划须按综合或专业定位编制；综合规划核总体部署要件，专业规划核专门领域要件。"
     scopeNote := "类别未查明时保持未定。"
     externalFacts := ["规划类别、是否符合综合规划总体部署定义或专业规划领域定义。"] },
   fun cat matchesComprehensive matchesSpecialized =>
     match cat with
     | some .basinComprehensive | some .regionalComprehensive => matchesComprehensive
     | some .basinSpecialized | some .regionalSpecialized => matchesSpecialized
     | none => .undetermined⟩

theorem art14_classification_spec (c s : FactStatus) :
    art14Classification.expected (some .basinComprehensive) c s = c ∧
    art14Classification.expected (some .regionalComprehensive) c s = c ∧
    art14Classification.expected (some .basinSpecialized) c s = s ∧
    art14Classification.expected (some .regionalSpecialized) c s = s ∧
    art14Classification.expected none c s = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 第15条：规划服从顺位与多规协调 -/

@[legal_model] structure Art15HierarchyFacts where
  planCategory : Option WaterPlanCategory
  withinBasin : FactStatus
  conformsToBasinPlan : FactStatus
  conformsToComprehensivePlan : FactStatus
  closelyRelatedToLandUse : FactStatus
  coordinatedWithExternalPlans : FactStatus
  balancesRegionsAndSectors : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(服从顺位合规, 多规协调合规)`。 -/
@[legal_model] def art15Compliance :
    LegalModel (Art15HierarchyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 15) "1"
        "流域范围内的区域规划应当服从流域规划，专业规划应当服从综合规划。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 15) "2"
                       "流域综合规划和区域综合规划以及与土地利用关系密切的专业规划，应当与国民经济和社会发展规划以及土地利用总体规划、城市总体规划和环境保护规划相协调，兼顾各地区、各行业的需要。",
                     .relatedProvision, "第15条第2款规定综合规划及涉土专业规划的外部规划协调义务。"⟩]
     conclusion := "流域范围内的区域规划须服从流域规划，专业规划须服从综合规划；综合规划及与土地利用关系密切的专业规划须与外部四项规划协调并兼顾各地区各行业需要。"
     scopeNote := "区域专业规划位于流域范围内时须同时服从流域规划与综合规划；流域综合规划不适用本条第1款下位服从约束。"
     externalFacts := ["规划类别、是否位于流域范围、是否服从上位规划、是否与土地利用关系密切及协调兼顾情况。"] },
   fun f =>
     let subordinateOk := match f.planCategory with
       | some .basinComprehensive => .established
       | some .basinSpecialized => f.conformsToComprehensivePlan
       | some .regionalComprehensive => f.withinBasin.not.or f.conformsToBasinPlan
       | some .regionalSpecialized =>
           (f.withinBasin.not.or f.conformsToBasinPlan).and f.conformsToComprehensivePlan
       | none => .undetermined
     let needsExternalCoord := match f.planCategory with
       | some .basinComprehensive | some .regionalComprehensive => FactStatus.established
       | some .basinSpecialized | some .regionalSpecialized => f.closelyRelatedToLandUse
       | none => .undetermined
     let coordOk := needsExternalCoord.not.or
       (f.coordinatedWithExternalPlans.and f.balancesRegionsAndSectors)
     (subordinateOk, coordOk)⟩

theorem art15_regional_specialized_double_subordination (b c l e r : FactStatus) :
    (art15Compliance.expected ⟨some .regionalSpecialized, .established, b, c, l, e, r⟩).1 = .established ↔
      b = .established ∧ c = .established := by
  simp only [art15Compliance, FactStatus.not, FactStatus.or, FactStatus.and_eq_established_iff]
  cases b <;> cases c <;> decide

theorem art15_comprehensive_must_coordinate (cat : WaterPlanCategory)
    (hcat : cat = .basinComprehensive ∨ cat = .regionalComprehensive)
    (w b c l e r : FactStatus) :
    (art15Compliance.expected ⟨some cat, w, b, c, l, e, r⟩).2 = .established ↔
      e = .established ∧ r = .established := by
  rcases hcat with rfl | rfl <;>
    simp only [art15Compliance, FactStatus.not, FactStatus.or] <;>
    cases e <;> cases r <;> decide

/-- 第15条双分量全称等式：对全部五种类别输入（含与土地利用关系密切的专业规划与类别未明）
独立锁定第1款服从顺位与第2款多规协调精确三态输出。 -/
theorem art15_compliance_eq (f : Art15HierarchyFacts) :
    (art15Compliance.expected f).1 =
      (match f.planCategory with
       | some .basinComprehensive => .established
       | some .basinSpecialized => f.conformsToComprehensivePlan
       | some .regionalComprehensive => f.withinBasin.not.or f.conformsToBasinPlan
       | some .regionalSpecialized =>
           (f.withinBasin.not.or f.conformsToBasinPlan).and f.conformsToComprehensivePlan
       | none => .undetermined) ∧
    (art15Compliance.expected f).2 =
      (match f.planCategory with
       | some .basinComprehensive | some .regionalComprehensive => FactStatus.established
       | some .basinSpecialized | some .regionalSpecialized => f.closelyRelatedToLandUse
       | none => .undetermined).not.or
        (f.coordinatedWithExternalPlans.and f.balancesRegionsAndSectors) :=
  ⟨rfl, rfl⟩

/-! ## 第16条：科学考察评价、动态监测与基本水文资料公开 -/

@[legal_model] structure Art16SurveyFacts where
  formulatingPlan : FactStatus
  scientificSurveyDone : FactStatus
  jointlyOrganizedByWaterAndPeers : FactStatus
  hydrologicalDataBasic : FactStatus
  disclosedPerNationalRules : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(规划前科考调查合规, 基本水文资料公开合规)`。 -/
@[legal_model] def art16SurveyAndDisclosure :
    LegalModel (Art16SurveyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 16) "1"
        "制定规划，必须进行水资源综合科学考察和调查评价。水资源综合科学考察和调查评价，由县级以上人民政府水行政主管部门会同同级有关部门组织进行。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 16) "2"
                       "县级以上人民政府应当加强水文、水资源信息系统建设。县级以上人民政府水行政主管部门和流域管理机构应当加强对水资源的动态监测。",
                     .relatedProvision, "第16条第2款规定信息系统建设与水资源动态监测职责。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 16) "3"
                       "基本水文资料应当按照国家有关规定予以公开。",
                     .relatedProvision, "第16条第3款规定基本水文资料按国家有关规定公开。"⟩]
     conclusion := "制定规划必须先行完成由县级以上水行政主管部门会同同级有关部门组织的水资源综合科学考察和调查评价；基本水文资料应按国家规定公开。"
     scopeNote := "非基本水文资料或依法保密事项不在第3款公开范围内。"
     externalFacts := ["是否处于制定规划阶段、是否完成科考调查及组织主体、资料是否属基本水文资料及公开情况。"] },
   fun f =>
     let surveyOk := f.formulatingPlan.not.or
       (f.scientificSurveyDone.and f.jointlyOrganizedByWaterAndPeers)
     let disclosureOk := f.hydrologicalDataBasic.not.or f.disclosedPerNationalRules
     (surveyOk, disclosureOk)⟩

theorem art16_survey_and_disclosure_iff (f : Art16SurveyFacts) :
    ((art16SurveyAndDisclosure.expected f).1 = .established ↔
      f.formulatingPlan = .negated ∨
      (f.scientificSurveyDone = .established ∧ f.jointlyOrganizedByWaterAndPeers = .established)) ∧
    ((art16SurveyAndDisclosure.expected f).2 = .established ↔
      f.hydrologicalDataBasic = .negated ∨ f.disclosedPerNationalRules = .established) := by
  constructor
  · simp only [art16SurveyAndDisclosure, or_est, not_est, FactStatus.and_eq_established_iff]
  · simp only [art16SurveyAndDisclosure, or_est, not_est]

/-! ## 第17条：规划编制、审核、批准与备案权限路线 -/

/-- 第17条划分的四类规划审批路径。 -/
@[legal_model, legal_non_action] inductive PlanApprovalRoute where
  | nationalImportantBasin
  | crossProvincialOther
  | localOther
  | specializedOrdinary
  | specializedFloodOrSoilWater
  deriving DecidableEq, Repr

@[legal_model] def art17Routes : LegalModel (List PlanApprovalRoute) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 17) "1"
        "国家确定的重要江河、湖泊的流域综合规划，由国务院水行政主管部门会同国务院有关部门和有关省、自治区、直辖市人民政府编制，报国务院批准。跨省、自治区、直辖市的其他江河、湖泊的流域综合规划和区域综合规划，由有关流域管理机构会同江河、湖泊所在地的省、自治区、直辖市人民政府水行政主管部门和有关部门编制，分别经有关省、自治区、直辖市人民政府审查提出意见后，报国务院水行政主管部门审核；国务院水行政主管部门征求国务院有关部门意见后，报国务院或者其授权的部门批准。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 17) "2"
                       "前款规定以外的其他江河、湖泊的流域综合规划和区域综合规划，由县级以上地方人民政府水行政主管部门会同同级有关部门和有关地方人民政府编制，报本级人民政府或者其授权的部门批准，并报上一级水行政主管部门备案。",
                     .relatedProvision, "第17条第2款规定一般地方综合规划审批与向上一级水行政部门备案。"⟩,
                    ⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 17) "3"
                       "专业规划由县级以上人民政府有关部门编制，征求同级其他有关部门意见后，报本级人民政府批准。其中，防洪规划、水土保持规划的编制、批准，依照防洪法、水土保持法的有关规定执行。",
                     .relatedProvision, "第17条第3款规定一般专业规划审批及防洪、水土保持规划专门法转致。"⟩]
     conclusion := "综合规划按国家重要江河湖泊、跨省其他江河湖泊、其他地方江河湖泊三级分级审批，专业规划区分一般专业规划与防洪/水土保持专门法路径。"
     scopeNote := "仅核定程序要件是否具备，不替代防洪法或水土保持法内部程序规则。"
     externalFacts := ["规划所涉江河湖泊级别、跨省属性、专业规划是否属防洪或水土保持规划及各环节履行状态。"] },
   [.nationalImportantBasin, .crossProvincialOther, .localOther,
    .specializedOrdinary, .specializedFloodOrSoilWater]⟩

@[legal_model] def art17RouteTerms : LegalModel.EnumerationMapping art17Routes :=
  { entries := [("国家确定的重要江河、湖泊的流域综合规划", [.nationalImportantBasin]),
                ("跨省、自治区、直辖市的其他江河、湖泊的流域综合规划和区域综合规划", [.crossProvincialOther]),
                ("前款规定以外的其他江河、湖泊的流域综合规划和区域综合规划", [.localOther]),
                ("专业规划", [.specializedOrdinary]),
                ("防洪规划、水土保持规划", [.specializedFloodOrSoilWater])] }

@[legal_model] structure Art17ProcedureFacts where
  route : Option PlanApprovalRoute
  draftedByCompetentTeam : FactStatus
  provincialReviewDone : FactStatus
  ministryReviewAndConsultationDone : FactStatus
  peerConsultationDone : FactStatus
  approvedByCompetentOrgan : FactStatus
  filedWithSuperiorWaterDept : FactStatus
  specialLawProcedureFollowed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ApprovalCheck : LegalModel (Art17ProcedureFacts → FactStatus) :=
  ⟨{ source := art17Routes.reading.source
     supporting := art17Routes.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "五条审批路径各有独立必备环节：跨省一般江河湖泊须省级审查与国务院水行政部门审核征求意见，地方综合规划须审批并向上一级水行政部门备案，一般专业规划须征求同级其他部门意见，防洪/水保规划转致专门法。"
     scopeNote := "路径未明时保持未定。"
     externalFacts := ["规划审批路径及编制、审查、审核、征求意见、批准、备案各环节事实。"] },
   fun f =>
     match f.route with
     | some .nationalImportantBasin =>
         f.draftedByCompetentTeam.and f.approvedByCompetentOrgan
     | some .crossProvincialOther =>
         FactStatus.all [f.draftedByCompetentTeam, f.provincialReviewDone,
           f.ministryReviewAndConsultationDone, f.approvedByCompetentOrgan]
     | some .localOther =>
         FactStatus.all [f.draftedByCompetentTeam, f.approvedByCompetentOrgan,
           f.filedWithSuperiorWaterDept]
     | some .specializedOrdinary =>
         FactStatus.all [f.draftedByCompetentTeam, f.peerConsultationDone,
           f.approvedByCompetentOrgan]
     | some .specializedFloodOrSoilWater => f.specialLawProcedureFollowed
     | none => .undetermined⟩

theorem art17_approval_routes_spec (f : Art17ProcedureFacts) :
    (f.route = some .localOther →
      (art17ApprovalCheck.expected f = .established ↔
        f.draftedByCompetentTeam = .established ∧
        f.approvedByCompetentOrgan = .established ∧
        f.filedWithSuperiorWaterDept = .established)) ∧
    (f.route = some .crossProvincialOther →
      (art17ApprovalCheck.expected f = .established ↔
        f.draftedByCompetentTeam = .established ∧
        f.provincialReviewDone = .established ∧
        f.ministryReviewAndConsultationDone = .established ∧
        f.approvedByCompetentOrgan = .established)) := by
  constructor <;> intro h <;> simp [art17ApprovalCheck, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第17条全六分支全称等式：对国家重要江河湖泊、跨省其他、地方其他、一般专业、防洪/水保转致及路径未明全部分支锁定三态结果。 -/
theorem art17_approval_check_eq (f : Art17ProcedureFacts) :
    art17ApprovalCheck.expected f =
      match f.route with
      | some .nationalImportantBasin =>
          f.draftedByCompetentTeam.and f.approvedByCompetentOrgan
      | some .crossProvincialOther =>
          FactStatus.all [f.draftedByCompetentTeam, f.provincialReviewDone,
            f.ministryReviewAndConsultationDone, f.approvedByCompetentOrgan]
      | some .localOther =>
          FactStatus.all [f.draftedByCompetentTeam, f.approvedByCompetentOrgan,
            f.filedWithSuperiorWaterDept]
      | some .specializedOrdinary =>
          FactStatus.all [f.draftedByCompetentTeam, f.peerConsultationDone,
            f.approvedByCompetentOrgan]
      | some .specializedFloodOrSoilWater => f.specialLawProcedureFollowed
      | none => .undetermined := rfl

/-! ## 第18条：经批准规划的严格执行与修改锁 -/

/-- 返回 `(须严格执行, 规划修改合法)`。 -/
@[legal_model] def art18BindingAndModification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 18) "1"
        "规划一经批准，必须严格执行。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 18) "2"
                       "经批准的规划需要修改时，必须按照规划编制程序经原批准机关批准。",
                     .relatedProvision, "第18条第2款规定修改经批准规划的程序与原批准机关批准要求。"⟩]
     conclusion := "规划一经批准即产生严格执行约束；修改须同时遵循原编制程序并报原批准机关批准，缺一不可。"
     scopeNote := "未提请修改时不触发修改审批要件检验。"
     externalFacts := ["规划是否已批准、是否拟修改、是否遵循原编制程序、是否经原批准机关批准。"] },
   fun approved proposingChange followedDraftingProcedure originalApproverApproved =>
     let modOk := if (approved.and proposingChange) = .established then
       followedDraftingProcedure.and originalApproverApproved
     else if approved = .negated ∨ proposingChange = .negated then
       .established
     else
       .undetermined
     (approved, modOk)⟩

theorem art18_modification_lock_iff (p o : FactStatus) :
    (art18BindingAndModification.expected .established .established p o).2 = .established ↔
      p = .established ∧ o = .established := by
  simp [art18BindingAndModification, FactStatus.and_eq_established_iff]

/-- 第18条双分量全称等式：独立锁定第1款经批准须严格执行约束与第2款修改程序/原批准机关锁的全部三态分支。 -/
theorem art18_binding_and_modification_eq (a c p o : FactStatus) :
    (art18BindingAndModification.expected a c p o).1 = a ∧
    (art18BindingAndModification.expected a c p o).2 =
      (if (a.and c) = .established then p.and o
       else if a = .negated ∨ c = .negated then .established
       else .undetermined) :=
  ⟨rfl, rfl⟩

/-! ## 第19条：水工程建设规划同意书分管辖与开工禁令 -/

/-- 第19条与第79条衔接下的三类水工程选址水体范围：
1. 国家确定的重要江河、湖泊和跨省、自治区、直辖市的江河、湖泊；
2. 其他江河、湖泊；
3. 非江河湖泊水工程（如第79条涵盖的地下水源调配工程）。 -/
@[legal_model, legal_non_action] inductive Art19ProjectLocation where
  | importantOrCrossProvincialRiverLake
  | otherRiverOrLake
  | nonRiverOrLakeWaterProject
  deriving DecidableEq, Repr

@[legal_model] def art19Locations : LegalModel (List Art19ProjectLocation) :=
  ⟨{ source := .inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 19) "1"
        "建设水工程，必须符合流域综合规划。在国家确定的重要江河、湖泊和跨省、自治区、直辖市的江河、湖泊上建设水工程，未取得有关流域管理机构签署的符合流域综合规划要求的规划同意书的，建设单位不得开工建设；在其他江河、湖泊上建设水工程，未取得县级以上地方人民政府水行政主管部门按照管理权限签署的符合流域综合规划要求的规划同意书的，建设单位不得开工建设。水工程建设涉及防洪的，依照防洪法的有关规定执行；涉及其他地区和行业的，建设单位应当事先征求有关地区和部门的意见。"
     supporting := [⟨.inEdition ⟨"cn_07_007", "2016-07-02"⟩ (.ordinary 79) "1"
                       "本法所称水工程，是指在江河、湖泊和地下水源上开发、利用、控制、调配和保护水资源的各类工程。",
                     .relatedProvision, "第79条明确水工程除江河、湖泊外亦包含地下水源上的各类工程。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第19条两类规划同意书均明指「江河、湖泊上」建设的水工程；第79条涵盖的地下水源等非江河湖泊水工程仍须符合流域综合规划，但不适用本条江河湖泊规划同意书禁开工条件。"
     scopeNote := "区分重要/跨省江河湖泊、其他江河湖泊与非江河湖泊水工程三类选址，避免将地方规划同意书扩张适用至非江河湖泊地下水源工程。"
     externalFacts := ["水工程选址属于重要/跨省江河湖泊、其他江河湖泊抑或地下水源等非江河湖泊工程。"] },
   [.importantOrCrossProvincialRiverLake, .otherRiverOrLake, .nonRiverOrLakeWaterProject]⟩

@[legal_model] def art19LocationTerms : LegalModel.EnumerationMapping art19Locations :=
  { entries := [("国家确定的重要江河、湖泊和跨省、自治区、直辖市的江河、湖泊",
                 [.importantOrCrossProvincialRiverLake]),
                ("其他江河、湖泊", [.otherRiverOrLake]),
                ("地下水源", [.nonRiverOrLakeWaterProject])] }

@[legal_model] structure Art19ConsentFacts where
  isWaterProject : FactStatus
  conformsToBasinComprehensivePlan : FactStatus
  projectLocation : Option Art19ProjectLocation
  basinAuthorityConsentSigned : FactStatus
  localWaterAuthorityConsentSigned : FactStatus
  involvesFloodControl : FactStatus
  floodControlLawFollowed : FactStatus
  involvesOtherRegionsOrSectors : FactStatus
  priorConsultationDone : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(符合第19条流域综合规划及适用时之江河湖泊规划同意书准入条件, 涉防洪与跨区行业衔接合规)`。
注：非江河湖泊水工程（如地下水源调配工程）仍须符合流域综合规划，但不适用第19条两类「江河、湖泊上」规划同意书禁开工门槛；首项成立仅表示不违反第19条本款禁开工条件，不得据此推定项目已取得地下水开采、立项或环评等整体开工许可。 -/
@[legal_model] def art19ProjectCommencement :
    LegalModel (Art19ConsentFacts → FactStatus × FactStatus) :=
  ⟨{ source := art19Locations.reading.source
     supporting := art19Locations.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "建设水工程必须符合流域综合规划；在重要/跨省江河湖泊上须取得流域管理机构规划同意书，在其他江河湖泊上须取得县级以上地方水行政主管部门规划同意书；地下水源等非江河湖泊水工程仍须符合流域综合规划而不适用两类江河湖泊同意书禁开工门槛；涉防洪依防洪法执行，涉其他地区和行业须事先征求意见。"
     scopeNote := "地方水行政部门的规划同意书不能替代重要或跨省江河湖泊上流域管理机构的规划同意书；首项对非江河湖泊水工程仅检验第19条流域综合规划符合性，不构成项目整体开工许可之推定。"
     externalFacts := ["是否属水工程、是否符合流域综合规划、工程选址类别、规划同意书签署机关及防洪/跨区征求意见情况。"] },
   fun f =>
     let planAndConsent := match f.projectLocation with
       | some .importantOrCrossProvincialRiverLake =>
           (f.isWaterProject.and f.conformsToBasinComprehensivePlan).and f.basinAuthorityConsentSigned
       | some .otherRiverOrLake =>
           (f.isWaterProject.and f.conformsToBasinComprehensivePlan).and f.localWaterAuthorityConsentSigned
       | some .nonRiverOrLakeWaterProject =>
           f.isWaterProject.and f.conformsToBasinComprehensivePlan
       | none =>
           (f.isWaterProject.and f.conformsToBasinComprehensivePlan).and .undetermined
     let ancillary := (f.involvesFloodControl.not.or f.floodControlLawFollowed).and
       (f.involvesOtherRegionsOrSectors.not.or f.priorConsultationDone)
     (planAndConsent, ancillary)⟩

theorem art19_important_river_requires_basin_consent (f : Art19ConsentFacts)
    (himp : f.projectLocation = some .importantOrCrossProvincialRiverLake) :
    (art19ProjectCommencement.expected f).1 = .established ↔
      f.isWaterProject = .established ∧
      f.conformsToBasinComprehensivePlan = .established ∧
      f.basinAuthorityConsentSigned = .established := by
  simp only [art19ProjectCommencement, himp, FactStatus.and_eq_established_iff, and_assoc]

/-- 跨省江河上仅取得地方水行政部门同意书而未取得流域管理机构规划同意书，不得开工。 -/
theorem art19_local_consent_insufficient_on_cross_provincial :
    (art19ProjectCommencement.expected
      ⟨.established, .established, some .importantOrCrossProvincialRiverLake, .negated, .established,
       .negated, .undetermined, .negated, .undetermined⟩).1 = .negated := by
  decide

/-- 第19条全选址与双分量全称等式及关键对照见证：
1. 锁定重要/跨省江河湖泊、其他江河湖泊、非江河湖泊水工程（如地下水源调配工程）及选址未明四类分支的首项输出，以及涉防洪与跨区行业征询次项输出；
2. 地下水源调配工程符合流域综合规划且未持地方江河湖泊同意书时，不因缺地方同意书违反第19条（首项为 `.established`），但若不符流域综合规划则首项为 `.negated`；
3. 普通地方江河湖泊工程随地方水行政部门同意书签署状态由 `.negated` 切换为 `.established`；
4. 涉及其他地区和行业未事先征求意见时，次项为 `.negated`。 -/
theorem art19_project_commencement_eq (f : Art19ConsentFacts) :
    (art19ProjectCommencement.expected f).1 =
      (match f.projectLocation with
       | some .importantOrCrossProvincialRiverLake =>
           (f.isWaterProject.and f.conformsToBasinComprehensivePlan).and f.basinAuthorityConsentSigned
       | some .otherRiverOrLake =>
           (f.isWaterProject.and f.conformsToBasinComprehensivePlan).and f.localWaterAuthorityConsentSigned
       | some .nonRiverOrLakeWaterProject =>
           f.isWaterProject.and f.conformsToBasinComprehensivePlan
       | none =>
           (f.isWaterProject.and f.conformsToBasinComprehensivePlan).and .undetermined) ∧
    (art19ProjectCommencement.expected f).2 =
      ((f.involvesFloodControl.not.or f.floodControlLawFollowed).and
       (f.involvesOtherRegionsOrSectors.not.or f.priorConsultationDone)) ∧
    (art19ProjectCommencement.expected
      ⟨.established, .established, some .nonRiverOrLakeWaterProject, .negated, .negated,
       .negated, .undetermined, .negated, .undetermined⟩ = (.established, .established)) ∧
    (art19ProjectCommencement.expected
      ⟨.established, .negated, some .nonRiverOrLakeWaterProject, .negated, .negated,
       .negated, .undetermined, .negated, .undetermined⟩).1 = .negated ∧
    (art19ProjectCommencement.expected
      ⟨.established, .established, some .otherRiverOrLake, .negated, .negated,
       .negated, .undetermined, .established, .negated⟩ = (.negated, .negated)) ∧
    (art19ProjectCommencement.expected
      ⟨.established, .established, some .otherRiverOrLake, .negated, .established,
       .negated, .undetermined, .established, .established⟩ = (.established, .established)) := by
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

/-! ## 匿名回归核验 -/

example :
    (art15Compliance.expected ⟨some .regionalSpecialized, .established, .established, .negated,
      .negated, .established, .established⟩).1 = .negated ∧
    (art18BindingAndModification.expected .established .established .established .negated).2 = .negated := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art16_survey_and_disclosure_negated_iff (f : Art16SurveyFacts) :
    ((art16SurveyAndDisclosure.expected f).1 = .negated ↔
      f.formulatingPlan = .established ∧
      (f.scientificSurveyDone = .negated ∨ f.jointlyOrganizedByWaterAndPeers = .negated)) ∧
    ((art16SurveyAndDisclosure.expected f).2 = .negated ↔
      f.hydrologicalDataBasic = .established ∧ f.disclosedPerNationalRules = .negated) := by
  simp [art16SurveyAndDisclosure, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Ecology.WaterLaw.Planning
