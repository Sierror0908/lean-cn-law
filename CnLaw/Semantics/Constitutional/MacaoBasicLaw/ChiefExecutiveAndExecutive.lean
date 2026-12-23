import CnLaw.Kernel.VotingThreshold
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-!
# 《中华人民共和国澳门特别行政区基本法》第四章第一节至第二节：行政长官与行政机关（第 45–54、56–66 条）

- **正式法名**：中华人民共和国澳门特别行政区基本法（全国目录 `cn_02_024`）
- **版本与施行日期**：1993-03-31 通过并公布，1999-12-20 施行
- **已建模条款**：第 45–54 条、第 56–66 条（共 21 条；第 55 条行政长官短期不能履职与出缺 120 日重选已由 `CnLaw.Semantics.Procedural.StatutoryPeriods.Institutions` 中 `Macao.vacancy_duties` 覆盖，本模块不重复登记）
- **阅读导航**：
  1. 第 45–49 条：行政长官双重负责地位、年满 40 周岁与连续通常居住满 20 年中国籍永久性居民资格、当地产生加中央任命、5 年公历任期与连任一次上限、无外国居留权/禁私营赢利/向终审法院院长申报财产；
  2. 第 50 条：行政长官 18 项法定职权完整明列映射；
  3. 第 51–54 条：法案 90 日发回重议与 2/3 再通过后 30 日签署或解散机制、解散立法会两项事由与一任一次上限（含与第 51 条联动的解散额度用尽锁死定理）、预算未通过时临时短期拨款（精确整数分）、行政长官三项强制辞职事由，以及两项 `Interpretation.Candidate` 竞争读法分歧证明（`九十日内`/`三十日内` 起算日含/不含分歧，及第 54 条第（二）项“三分之二多数”在 33 席立法会 `22/33` 端点上的含本数 vs 严格大于分歧）；
  4. 第 56–60 条：行政会协助决策、7 至 11 人组成与三类人选及中国籍永久性居民资格、每月至少一次与四类必征询事项加三类豁免例外及不采纳多数意见记录在案、廉政公署与审计署独立工作；
  5. 第 61–66 条：特区政府行政机关定位与司局厅处四级架构、主要官员连续满 15 年资格及财产申报、特区政府六项职权、对立法会负责三项义务、咨询组织设立。
-/

namespace CnLaw.Semantics.Constitutional.MacaoBasicLaw.ChiefExecutiveAndExecutive

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold
open CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.Semantics.Constitutional.MacaoBasicLaw.Common

/-! ## 第 45 条：行政长官地位与双重负责制 -/

/-- 第 45 条行政长官对中央人民政府和澳门特别行政区双重负责核定事实。 -/
@[legal_model] structure Art45AccountabilityFacts where
  isHeadRepresentingMacaoSar : FactStatus
  accountableToCentralGovt : FactStatus
  accountableToMacaoSar : FactStatus
  deriving DecidableEq, Repr

/-- 第 45 条：行政长官是澳门特区首长、代表澳门特区，依照本法规定对中央人民政府和澳门特别行政区双重负责。 -/
@[legal_model] def art45DualAccountability : LegalModel (Art45AccountabilityFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 45) "2" "澳门特别行政区行政长官依照本法规定对中央人民政府和澳门特别行政区负责。")
    "行政长官作为澳门特区首长与代表，必须同时对中央人民政府和澳门特别行政区负责，缺一不可。"
    "两款合取刻画行政长官的宪制双轨地位。"
    (fun f => FactStatus.all [f.isHeadRepresentingMacaoSar, f.accountableToCentralGovt, f.accountableToMacaoSar])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 45) "1" "澳门特别行政区行政长官是澳门特别行政区的首长，代表澳门特别行政区。")
        "第45条第1款确立首长与代表地位。"
    ])

theorem art45_dual_accountability_iff (f : Art45AccountabilityFacts) :
    (art45DualAccountability.expected f = .established ↔
      f.isHeadRepresentingMacaoSar = .established ∧
      f.accountableToCentralGovt = .established ∧
      f.accountableToMacaoSar = .established) ∧
    (art45DualAccountability.expected f = .negated ↔
      f.isHeadRepresentingMacaoSar = .negated ∨
      f.accountableToCentralGovt = .negated ∨
      f.accountableToMacaoSar = .negated) := by
  constructor
  · simp only [art45DualAccountability, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art45DualAccountability, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 46 条：行政长官法定任职资格 -/

/-- 第 46 条行政长官任职资格核定事实。 -/
@[legal_model] structure Art46EligibilityFacts where
  ageYears : Option Nat
  continuousOrdinaryYears : Option Nat
  isPermanentResident : FactStatus
  isChineseCitizen : FactStatus
  deriving DecidableEq, Repr

/-- 第 46 条：行政长官须年满 40 周岁、在澳门通常居住连续满 20 年、且为澳门永久性居民中的中国公民。 -/
@[legal_model] def art46ChiefExecutiveEligible : LegalModel (Art46EligibilityFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 46) "1" "澳门特别行政区行政长官由年满四十周岁，在澳门通常居住连续满二十年的澳门特别行政区永久性居民中的中国公民担任。")
    "第46条规定行政长官四项累计资格：年龄≥40周岁、连续通常居住≥20年、澳门永久性居民、中国公民。"
    "任职期间不得具有外国居留权另见第49条。"
    (fun f =>
      let ageOk : FactStatus :=
        match f.ageYears with
        | some a => FactStatus.ofBool (decide (40 ≤ a))
        | none => .undetermined
      let resOk : FactStatus :=
        match f.continuousOrdinaryYears with
        | some y => FactStatus.ofBool (decide (20 ≤ y))
        | none => .undetermined
      FactStatus.all [ageOk, resOk, f.isPermanentResident, f.isChineseCitizen])

theorem art46_exact_age_and_residence_boundaries (f : Art46EligibilityFacts) :
    let ageOk : FactStatus := match f.ageYears with | some a => FactStatus.ofBool (decide (40 ≤ a)) | none => .undetermined
    let resOk : FactStatus := match f.continuousOrdinaryYears with | some y => FactStatus.ofBool (decide (20 ≤ y)) | none => .undetermined
    (art46ChiefExecutiveEligible.expected f = .established ↔
      ageOk = .established ∧ resOk = .established ∧
      f.isPermanentResident = .established ∧ f.isChineseCitizen = .established) ∧
    (art46ChiefExecutiveEligible.expected f = .negated ↔
      ageOk = .negated ∨ resOk = .negated ∨
      f.isPermanentResident = .negated ∨ f.isChineseCitizen = .negated) ∧
    art46ChiefExecutiveEligible.expected ⟨some 40, some 20, .established, .established⟩ = .established ∧
    art46ChiefExecutiveEligible.expected ⟨some 39, some 20, .established, .established⟩ = .negated ∧
    art46ChiefExecutiveEligible.expected ⟨some 40, some 19, .established, .established⟩ = .negated ∧
    art46ChiefExecutiveEligible.expected ⟨none, some 20, .established, .established⟩ = .undetermined := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · simp only [art46ChiefExecutiveEligible, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art46ChiefExecutiveEligible, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第 47 条：行政长官产生程序与中央人民政府任命 -/

/-- 第 47 条明列的两种当地产生方式。 -/
@[legal_model, legal_non_action] inductive Art47SelectionMode where
  | election     -- 选举
  | consultation -- 协商
  deriving DecidableEq, Repr

@[legal_model] def art47SelectionModes : LegalModel (List Art47SelectionMode) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 47) "1" "澳门特别行政区行政长官在当地通过选举或协商产生，由中央人民政府任命。")
    "行政长官在当地通过选举或协商产生，并须经中央人民政府任命方为有效就任。"
    "具体产生办法见附件一《澳门特别行政区行政长官的产生办法》。"
    [.election, .consultation]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 47) "2" "行政长官的产生办法由附件一《澳门特别行政区行政长官的产生办法》规定。")
        "第47条第2款转致附件一。"
    ])

@[legal_model] def art47SelectionModesMap : LegalModel.EnumerationMapping art47SelectionModes :=
  art47SelectionModes.mapAtoms [
    ("选举", .election),
    ("协商", .consultation)
  ]

/-- 第 47 条行政长官有效产生核定事实。 -/
@[legal_model] structure Art47AppointmentFacts where
  mode : Art47SelectionMode
  locallySelectedPerAnnexI : FactStatus
  appointedByCentralGovt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47ChiefExecutiveValidlyAppointed :
    LegalModel (Art47AppointmentFacts → FactStatus) :=
  art47SelectionModes.withExpected
    (fun f =>
      if art47SelectionModes.expected.contains f.mode then
        FactStatus.and f.locallySelectedPerAnnexI f.appointedByCentralGovt
      else .negated)
    (conclusion := "当地依法产生与中央人民政府任命均为行政长官有效就任的必要条件。")

theorem art47_requires_both_local_selection_and_central_appointment (m : Art47SelectionMode)
    (loc cen : FactStatus) :
    (art47ChiefExecutiveValidlyAppointed.expected ⟨m, loc, cen⟩ = .established ↔
      loc = .established ∧ cen = .established) ∧
    (art47ChiefExecutiveValidlyAppointed.expected ⟨m, loc, cen⟩ = .negated ↔
      loc = .negated ∨ cen = .negated) := by
  cases m <;> exact ⟨FactStatus.and_eq_established_iff loc cen, and_eq_negated_iff loc cen⟩

/-! ## 第 48 条：五年公历任期与连任一次上限 -/

/-- 第 48 条单任五年公历届满日与连任资格核定事实。 -/
@[legal_model] structure Art48TermFacts where
  termStartDate : Ymd
  completedConsecutiveTerms : Nat
  deriving DecidableEq, Repr

/-- 第 48 条：计算单任 5 个公历年届满日（`Ymd.addYearsClamped? 5`）及是否仍可连任（已连任满 2 任则不可再次连任）。 -/
@[legal_model] def art48TermAndReelection :
    LegalModel (Art48TermFacts → Option Ymd × Bool) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 48) "1" "澳门特别行政区行政长官任期五年，可连任一次。")
    "行政长官每任任期为5个公历年，最多可连任一次（即连续任职不超过两任，已连续完成两任者不得再次连任）。"
    "对已隔任再次参选是否受“连任一次”限制属学理及实践解释问题，本函数仅刻画连续任期上限。"
    (fun f => (f.termStartDate.addYearsClamped? 5, decide (f.completedConsecutiveTerms < 2)))

theorem art48_five_year_calendar_and_two_term_cap :
    art48TermAndReelection.expected ⟨⟨1999, 12, 20⟩, 0⟩ = (some ⟨2004, 12, 20⟩, true) ∧
    art48TermAndReelection.expected ⟨⟨2004, 12, 20⟩, 1⟩ = (some ⟨2009, 12, 20⟩, true) ∧
    art48TermAndReelection.expected ⟨⟨2009, 12, 20⟩, 2⟩ = (some ⟨2014, 12, 20⟩, false) := by
  decide

/-- 第 48 条双输出全称刻画（锁定任意公历起始日与已任届数的五年届满日及连任上限）。 -/
theorem art48_term_and_reelection_universal (f : Art48TermFacts) :
    (art48TermAndReelection.expected f).1 = f.termStartDate.addYearsClamped? 5 ∧
    ((art48TermAndReelection.expected f).2 = true ↔ f.completedConsecutiveTerms < 2) := by
  simp [art48TermAndReelection, LegalModel.literal]

/-! ## 第 49 条：任职限制与财产申报 -/

/-- 第 49 条行政长官任职禁令与就职财产申报核定事实。 -/
@[legal_model] structure Art49ConductFacts where
  hasForeignRightOfAbode : FactStatus
  engagesInPrivateProfitActivity : FactStatus
  declaredAssetsToCfaPresident : FactStatus
  recordedOnFile : FactStatus
  deriving DecidableEq, Repr

/-- 第 49 条：任职期内不得具有外国居留权、不得从事私人赢利活动；就任时须向终审法院院长申报财产并记录在案。 -/
@[legal_model] def art49ConductCompliant : LegalModel (Art49ConductFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 49) "1" "澳门特别行政区行政长官在任职期内不得具有外国居留权，不得从事私人赢利活动。行政长官就任时应向澳门特别行政区终审法院院长申报财产，记录在案。")
    "第49条规定两项任职期禁止义务（无外国居留权、不从事私人赢利活动）及就任时向终审法院院长申报财产并记录在案的积极义务。"
    "第55条第2款明定代理行政长官亦须遵守本条规定。"
    (fun f => FactStatus.all [
      FactStatus.not f.hasForeignRightOfAbode,
      FactStatus.not f.engagesInPrivateProfitActivity,
      f.declaredAssetsToCfaPresident,
      f.recordedOnFile
    ])

theorem art49_conduct_compliant_iff (f : Art49ConductFacts) :
    (art49ConductCompliant.expected f = .established ↔
      f.hasForeignRightOfAbode = .negated ∧
      f.engagesInPrivateProfitActivity = .negated ∧
      f.declaredAssetsToCfaPresident = .established ∧
      f.recordedOnFile = .established) ∧
    (art49ConductCompliant.expected f = .negated ↔
      f.hasForeignRightOfAbode = .established ∨
      f.engagesInPrivateProfitActivity = .established ∨
      f.declaredAssetsToCfaPresident = .negated ∨
      f.recordedOnFile = .negated) := by
  cases f with
  | mk fr pr dec rec =>
    cases fr <;> cases pr <;> cases dec <;> cases rec <;> decide

/-! ## 第 50 条：行政长官十八项法定职权 -/

/-- 第 50 条明列的行政长官十八项职权。 -/
@[legal_model, legal_non_action] inductive Art50Power where
  | leadGovernment                  -- （一）领导澳门特别行政区政府
  | executeLaws                     -- （二）负责执行本法和依照本法适用于澳门特别行政区的其他法律
  | signBillsAndBudgets             -- （三）签署立法会通过的法案、公布法律；签署财政预算案并报备预算决算
  | decidePolicyAndExecOrders       -- （四）决定政府政策，发布行政命令
  | makeAdminRegulations            -- （五）制定行政法规并颁布执行
  | nominatePrincipalOfficials      -- （六）提名报请中央任命及建议免除主要官员
  | appointSomeLegislators          -- （七）委任部分立法会议员
  | appointRemoveExecCouncil        -- （八）任免行政会委员
  | appointRemoveJudgesProsecutors  -- （九）依照法定程序任免各级法院院长和法官，任免检察官
  | nominateProcuratorGeneral       -- （十）依照法定程序提名报请中央任命及建议免除检察长
  | appointRemovePublicServants     -- （十一）依照法定程序任免公职人员
  | executeCentralDirectives        -- （十二）执行中央人民政府就本法规定的有关事务发出的指令
  | handleAuthorizedExternalAffairs -- （十三）代表澳门特别行政区政府处理中央授权的对外事务和其他事务
  | approveFiscalMotionToLa         -- （十四）批准向立法会提出有关财政收入或支出的动议
  | decideOfficialTestimonyToLa     -- （十五）决定政府官员或其他负责政府公务的人员是否向立法会作证和提供证据
  | conferMedalsAndHonors           -- （十六）依法颁授澳门特别行政区奖章和荣誉称号
  | pardonOrCommutePenalties        -- （十七）依法赦免或减轻刑事罪犯的刑罚
  | handlePetitionsAndComplaints    -- （十八）处理请愿、申诉事项
  deriving DecidableEq, Repr

@[legal_model] def art50Powers : LegalModel (List Art50Power) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 50) "1" "澳门特别行政区行政长官行使下列职权：\n（一）领导澳门特别行政区政府；\n（二）负责执行本法和依照本法适用于澳门特别行政区的其他法律；\n（三）签署立法会通过的法案，公布法律；\n签署立法会通过的财政预算案，将财政预算、决算报中央人民政府备案；\n（四）决定政府政策，发布行政命令；\n（五）制定行政法规并颁布执行；\n（六）提名并报请中央人民政府任命下列主要官员：各司司长、廉政专员、审计长、警察部门主要负责人和海关主要负责人；建议中央人民政府免除上述官员职务；\n（七）委任部分立法会议员；\n（八）任免行政会委员；\n（九）依照法定程序任免各级法院院长和法官，任免检察官；\n（十）依照法定程序提名并报请中央人民政府任命检察长，建议中央人民政府免除检察长的职务；\n（十一）依照法定程序任免公职人员；\n（十二）执行中央人民政府就本法规定的有关事务发出的指令；\n（十三）代表澳门特别行政区政府处理中央授权的对外事务和其他事务；\n（十四）批准向立法会提出有关财政收入或支出的动议；\n（十五）根据国家和澳门特别行政区的安全或重大公共利益的需要，决定政府官员或其他负责政府公务的人员是否向立法会或其所属的委员会作证和提供证据；\n（十六）依法颁授澳门特别行政区奖章和荣誉称号；\n（十七）依法赦免或减轻刑事罪犯的刑罚；\n（十八）处理请愿、申诉事项。")
    "第50条穷尽明列行政长官十八项法定职权，涵盖领导政府、签署法律预算、制定行政法规、提名主要官员与检察长、委任部分议员、任免行政会委员与司法公职人员、执行中央指令、批准财政动议、决定官员作证、授勋、赦免及处理请愿申诉。"
    "各项职权须在相应前置程序约束下行使（如第58条征询行政会、第87条独立委员会推荐等）；注：骨架 `CnLawNational/S/Constitutional/S024/Part001.lean` 因镜像排版断段将第（四）至（十八）项拆至段2，官方正文实为同一职权清单。"
    [.leadGovernment, .executeLaws, .signBillsAndBudgets, .decidePolicyAndExecOrders,
     .makeAdminRegulations, .nominatePrincipalOfficials, .appointSomeLegislators,
     .appointRemoveExecCouncil, .appointRemoveJudgesProsecutors, .nominateProcuratorGeneral,
     .appointRemovePublicServants, .executeCentralDirectives, .handleAuthorizedExternalAffairs,
     .approveFiscalMotionToLa, .decideOfficialTestimonyToLa, .conferMedalsAndHonors,
     .pardonOrCommutePenalties, .handlePetitionsAndComplaints]

@[legal_model] def art50PowersMap : LegalModel.EnumerationMapping art50Powers :=
  art50Powers.mapAtoms [
    ("领导澳门特别行政区政府", .leadGovernment),
    ("负责执行本法和依照本法适用于澳门特别行政区的其他法律", .executeLaws),
    ("签署立法会通过的法案，公布法律", .signBillsAndBudgets),
    ("决定政府政策，发布行政命令", .decidePolicyAndExecOrders),
    ("制定行政法规并颁布执行", .makeAdminRegulations),
    ("提名并报请中央人民政府任命下列主要官员：各司司长、廉政专员、审计长、警察部门主要负责人和海关主要负责人；建议中央人民政府免除上述官员职务",
      .nominatePrincipalOfficials),
    ("委任部分立法会议员", .appointSomeLegislators),
    ("任免行政会委员", .appointRemoveExecCouncil),
    ("依照法定程序任免各级法院院长和法官，任免检察官", .appointRemoveJudgesProsecutors),
    ("依照法定程序提名并报请中央人民政府任命检察长，建议中央人民政府免除检察长的职务",
      .nominateProcuratorGeneral),
    ("依照法定程序任免公职人员", .appointRemovePublicServants),
    ("执行中央人民政府就本法规定的有关事务发出的指令", .executeCentralDirectives),
    ("代表澳门特别行政区政府处理中央授权的对外事务和其他事务", .handleAuthorizedExternalAffairs),
    ("批准向立法会提出有关财政收入或支出的动议", .approveFiscalMotionToLa),
    ("决定政府官员或其他负责政府公务的人员是否向立法会或其所属的委员会作证和提供证据",
      .decideOfficialTestimonyToLa),
    ("依法颁授澳门特别行政区奖章和荣誉称号", .conferMedalsAndHonors),
    ("依法赦免或减轻刑事罪犯的刑罚", .pardonOrCommutePenalties),
    ("处理请愿、申诉事项", .handlePetitionsAndComplaints)
  ]

/-- 第 50 条职权归属与关键前置条件核对：其中第（六）（十）项涉中央任免，第（十五）项须基于国家或澳门安全或重大公共利益需要。 -/
@[legal_model] structure Art50ExerciseFacts where
  power : Art50Power
  hasCentralAppointmentOrRemoval : FactStatus
  hasSecurityOrMajorPublicInterestNeed : FactStatus
  followsStatutoryProcedure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50PowerExerciseCompliant : LegalModel (Art50ExerciseFacts → FactStatus) :=
  art50Powers.withExpected
    (fun f =>
      match f.power with
      | .nominatePrincipalOfficials | .nominateProcuratorGeneral =>
        FactStatus.and f.followsStatutoryProcedure f.hasCentralAppointmentOrRemoval
      | .decideOfficialTestimonyToLa =>
        FactStatus.and f.hasSecurityOrMajorPublicInterestNeed f.followsStatutoryProcedure
      | _ => f.followsStatutoryProcedure)
    (conclusion := "行政长官行使第50条职权须符合法定程序；涉及主要官员和检察长任免的须经中央人民政府任免；决定官员是否向立法会作证须基于国家或澳门安全或重大公共利益需要。")

theorem art50_testimony_decision_requires_security_or_public_interest (f : Art50ExerciseFacts) :
    (art50PowerExerciseCompliant.expected ⟨.decideOfficialTestimonyToLa, f.hasCentralAppointmentOrRemoval,
      f.hasSecurityOrMajorPublicInterestNeed, f.followsStatutoryProcedure⟩ = .established ↔
      f.hasSecurityOrMajorPublicInterestNeed = .established ∧ f.followsStatutoryProcedure = .established) ∧
    (art50PowerExerciseCompliant.expected ⟨.decideOfficialTestimonyToLa, f.hasCentralAppointmentOrRemoval,
      f.hasSecurityOrMajorPublicInterestNeed, f.followsStatutoryProcedure⟩ = .negated ↔
      f.hasSecurityOrMajorPublicInterestNeed = .negated ∨ f.followsStatutoryProcedure = .negated) ∧
    ((f.power = .nominatePrincipalOfficials ∨ f.power = .nominateProcuratorGeneral) →
      art50PowerExerciseCompliant.expected f =
        FactStatus.and f.followsStatutoryProcedure f.hasCentralAppointmentOrRemoval) ∧
    (f.power ≠ .nominatePrincipalOfficials ∧ f.power ≠ .nominateProcuratorGeneral ∧
      f.power ≠ .decideOfficialTestimonyToLa →
      art50PowerExerciseCompliant.expected f = f.followsStatutoryProcedure) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, and_eq_negated_iff _ _, ?_, ?_⟩
  · rintro (h | h) <;> cases f <;> simp_all [art50PowerExerciseCompliant, LegalModel.withExpected]
  · intro h; cases f with | mk p c n pr => cases p <;> simp_all [art50PowerExerciseCompliant, LegalModel.withExpected]

/-! ## 第 51、52 条：法案 90 日发回重议、2/3 再通过、30 日签署或解散及一任一次上限 -/

/-- 第 51 条法案发回重议与再次通过后处理的核定事实。
`elapsedDaysForReturn` 为法案通过后至发回日之未经外部顺延的自然日距（不含起算日口径 `≤ 90`）；
`elapsedDaysAfterRepass` 为立法会再次通过后至行政长官处理日之未经外部顺延的自然日距（不含起算日口径 `≤ 30`）；
`priorDissolutionsInCurrentTerm`、`art52ConsultedExecCouncil`、`art52ExplainedReasonsToPublic` 显式接入第 52 条解散合法性要件，
确保“仅声称再次解散但已用尽一任一次额度或欠缺第 52 条程序要件”不能使第 51 条后续处置合规。 -/
@[legal_model] structure Art51BillReturnFacts where
  ceFindsAgainstOverallInterest : FactStatus
  writtenReasonsProvided : FactStatus
  elapsedDaysForReturn : Nat
  laTotalMembers : Nat
  laRepassYesVotes : Nat
  elapsedDaysAfterRepass : Nat
  ceSignedAndPromulgated : FactStatus
  ceInvokedArt52Dissolution : FactStatus
  art52ConsultedExecCouncil : FactStatus
  art52ExplainedReasonsToPublic : FactStatus
  priorDissolutionsInCurrentTerm : Nat
  deriving DecidableEq, Repr

/-- 第 51 条评估结果：发回重议是否合规、立法会是否以不少于 2/3 多数再次通过、以及行政长官 30 日内后续处置是否合规。 -/
@[legal_model] structure Art51Outcome where
  returnValid : FactStatus
  repassedByTwoThirds : Option Bool
  postRepassActionCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第 51 条：行政长官认为法案不符合整体利益，可在 90 日内提出书面理由发回重议；
立法会以不少于全体议员三分之二多数（`atLeastTwoThirds`）再次通过原案的，
行政长官须在 30 日内签署公布或依照第 52 条合法解散立法会（显式核验一任一次额度、征询行政会及向公众说明理由）。 -/
@[legal_model] def art51BillReturnAndRepass : LegalModel (Art51BillReturnFacts → Art51Outcome) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 51) "1" "澳门特别行政区行政长官如认为立法会通过的法案不符合澳门特别行政区的整体利益，可在九十日内提出书面理由并将法案发回立法会重议。立法会如以不少于全体议员三分之二多数再次通过原案，行政长官必须在三十日内签署公布或依照本法第五十二条的规定处理。")
    "第51条规定90日书面理由发回机制、不少于全体议员2/3多数再次通过门槛，以及再通过后30日内必须签署公布或依第52条合法解散之二选一义务（显式接入第52条一任一次额度、事前征询行政会与公开说明理由要件）。"
    "本函数以未作外部顺延调整的自然日距及不含起算日口径（`elapsed ≤ 90`、`elapsed ≤ 30`；参看澳门《民法典》第272条b项、第289条及中级法院第160/2020号案）作基准计数；《立法会议事规则》第89条休会暂停与非工作日顺延是否约束行政长官宪制期限尚待法学复核，含起算日口径仅作假设对照见下述多解释模型。"
    (fun f =>
      let returnTimely := FactStatus.ofBool (decide (f.elapsedDaysForReturn ≤ 90))
      let returnValid := FactStatus.all [f.ceFindsAgainstOverallInterest, f.writtenReasonsProvided, returnTimely]
      let repassed : Option Bool :=
        if f.laTotalMembers = 0 || f.laRepassYesVotes > f.laTotalMembers then none
        else some (atLeastTwoThirds.meets f.laRepassYesVotes f.laTotalMembers)
      let dissolutionPermitted := FactStatus.all [
        FactStatus.not f.ceSignedAndPromulgated,
        f.art52ConsultedExecCouncil,
        f.art52ExplainedReasonsToPublic,
        FactStatus.ofBool (decide (f.priorDissolutionsInCurrentTerm = 0))
      ]
      let lawfulDissolutionAction := FactStatus.and f.ceInvokedArt52Dissolution dissolutionPermitted
      let postCompliant : FactStatus :=
        match repassed with
        | none => .undetermined
        | some false => .established
        | some true =>
          let timely30 := FactStatus.ofBool (decide (f.elapsedDaysAfterRepass ≤ 30))
          let acted := FactStatus.or f.ceSignedAndPromulgated lawfulDissolutionAction
          FactStatus.and timely30 acted
      { returnValid := returnValid
        repassedByTwoThirds := repassed
        postRepassActionCompliant := postCompliant })
    (assumptions := ["基准模型采用未作外部节假日/休会顺延调整的自然日距及不含起算日口径（elapsed ≤ 90 / ≤ 30）；含起算日口径仅作假设对照由 art51DayCountingComparison 并列呈现。"])

theorem art51_ninety_day_and_two_thirds_boundaries :
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 90, 33, 22, 30, .established, .negated, .established, .established, 0⟩).returnValid = .established ∧
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 91, 33, 22, 30, .established, .negated, .established, .established, 0⟩).returnValid = .negated ∧
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 90, 33, 22, 30, .established, .negated, .established, .established, 0⟩).repassedByTwoThirds = some true ∧
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 90, 33, 21, 30, .established, .negated, .established, .established, 0⟩).repassedByTwoThirds = some false ∧
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 90, 33, 22, 31, .established, .negated, .established, .established, 0⟩).postRepassActionCompliant = .negated ∧
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 90, 33, 22, 30, .negated, .established, .established, .established, 0⟩).postRepassActionCompliant = .established ∧
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 90, 33, 22, 30, .negated, .established, .established, .established, 1⟩).postRepassActionCompliant = .negated := by
  decide

/-- 第 51 条三输出全称刻画与三态未决/失败关闭定理（锁定发回合规、2/3 再通过与接入第 52 条合法性的 30 日处置全部三组件）。 -/
theorem art51_full_outcome_universal (f : Art51BillReturnFacts) :
    let out := art51BillReturnAndRepass.expected f
    let rep : Option Bool :=
      if f.laTotalMembers = 0 || f.laRepassYesVotes > f.laTotalMembers then none
      else some (atLeastTwoThirds.meets f.laRepassYesVotes f.laTotalMembers)
    let dissPerm := FactStatus.all [FactStatus.not f.ceSignedAndPromulgated, f.art52ConsultedExecCouncil,
      f.art52ExplainedReasonsToPublic, FactStatus.ofBool (decide (f.priorDissolutionsInCurrentTerm = 0))]
    out.returnValid = FactStatus.all [f.ceFindsAgainstOverallInterest, f.writtenReasonsProvided,
      FactStatus.ofBool (decide (f.elapsedDaysForReturn ≤ 90))] ∧
    out.repassedByTwoThirds = rep ∧
    out.postRepassActionCompliant =
      (match rep with
       | none => .undetermined
       | some false => .established
       | some true =>
         FactStatus.and (FactStatus.ofBool (decide (f.elapsedDaysAfterRepass ≤ 30)))
           (FactStatus.or f.ceSignedAndPromulgated (FactStatus.and f.ceInvokedArt52Dissolution dissPerm))) ∧
    (art51BillReturnAndRepass.expected
      ⟨.undetermined, .established, 30, 0, 0, 10, f.ceSignedAndPromulgated, f.ceInvokedArt52Dissolution,
       f.art52ConsultedExecCouncil, f.art52ExplainedReasonsToPublic, f.priorDissolutionsInCurrentTerm⟩) =
      ⟨.undetermined, none, .undetermined⟩ ∧
    (art51BillReturnAndRepass.expected
      ⟨.established, .established, 30, 33, 22, 20, .undetermined, .negated, .established, .established, 0⟩).postRepassActionCompliant =
      .undetermined := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 第 51 条“九十日内”/“三十日内”起算日计数口径对照场景。 -/
@[legal_model] structure Art51DayCountingCase where
  limitDays : Nat
  elapsedDays : Nat
  deriving DecidableEq, Repr

/-- 第 51 条起算日含/不含两候选解释的并列求值结果。 -/
@[legal_model] structure Art51DayCountingReadings where
  exclusiveStartDayTimely : Bool
  inclusiveStartDayTimely : Bool
  deriving DecidableEq, Repr

/-- 第 51 条起算日计数多解释对照模型（未核验双候选并列，绝不静默择一）。 -/
@[legal_model] def art51DayCountingComparison :
    LegalModel (Art51DayCountingCase → Art51DayCountingReadings) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 51) "1" "澳门特别行政区行政长官如认为立法会通过的法案不符合澳门特别行政区的整体利益，可在九十日内提出书面理由并将法案发回立法会重议。立法会如以不少于全体议员三分之二多数再次通过原案，行政长官必须在三十日内签署公布或依照本法第五十二条的规定处理。")
    "原文“九十日内”“三十日内”未明写是否计入起算当日；不含起算日口径允许 elapsed ≤ limit，含起算日口径要求 elapsed < limit。"
    "两读法均为待法学与实务核查的候选解释（.unverified），在 elapsed = limit 端点产生精确分歧。"
    (fun c =>
      { exclusiveStartDayTimely := decide (c.elapsedDays ≤ c.limitDays)
        inclusiveStartDayTimely := decide (c.elapsedDays < c.limitDays) })

/-- 第 51 条双候选解释对（均 `.unverified`）：左项为不含起算日（`elapsedDays ≤ limitDays`），
右项为含起算日（`elapsedDays < limitDays`）。打包为单一 `LegalModel` 避免同源同类型重复登记冲突。 -/
@[legal_model] def art51DayCountingCandidates :
    LegalModel (Candidate Art51DayCountingCase × Candidate Art51DayCountingCase) :=
  art51DayCountingComparison.withExpected
    ({ id := "macao_art51_exclusive_start_day"
       provisionId := "cn_02_024:art51"
       methods := [.literal, .systematic]
       basis := { kind := .statutoryText, sourceTitle := "澳门特别行政区基本法第51条",
                  scopeNote := "参照一般期间计算不计起算当日之口径（待核查澳门立法会程序实务）。" }
       status := .unverified
       applies := fun c => c.limitDays = 90 ∨ c.limitDays = 30
       holds := fun c => (art51DayCountingComparison.expected c).exclusiveStartDayTimely = true },
     { id := "macao_art51_inclusive_start_day"
       provisionId := "cn_02_024:art51"
       methods := [.literal]
       basis := { kind := .statutoryText, sourceTitle := "澳门特别行政区基本法第51条",
                  scopeNote := "若将触发当日计作第1日，则满 N 日止于 elapsedDays = N - 1（待核查实务）。" }
       status := .unverified
       applies := fun c => c.limitDays = 90 ∨ c.limitDays = 30
       holds := fun c => (art51DayCountingComparison.expected c).inclusiveStartDayTimely = true })
    (conclusion := "并列保留不含起算日（elapsedDays ≤ limitDays）与含起算日（elapsedDays < limitDays）两项未核验候选解释。")

/-- 非空真分歧证明：在 `limitDays = 90, elapsedDays = 90`（以及 `30, 30`）端点上，
不含起算日与含起算日两候选读法对是否超期给出相反结论。 -/
theorem art51_day_counting_candidates_disagree_at_boundary :
    DisagreeOn (fun c => c.limitDays = 90 ∨ c.limitDays = 30)
      art51DayCountingCandidates.expected.1.holds art51DayCountingCandidates.expected.2.holds := by
  refine ⟨⟨90, 90⟩, Or.inl rfl, Or.inl ⟨?_, ?_⟩⟩
  · change (art51DayCountingComparison.expected ⟨90, 90⟩).exclusiveStartDayTimely = true
    decide
  · change ¬ (art51DayCountingComparison.expected ⟨90, 90⟩).inclusiveStartDayTimely = true
    decide

/-- 第 51 条双计日候选精确分歧域全称定理（并证两候选均非永真/永假，且仅在 `elapsedDays = limitDays` 端点分歧）。 -/
theorem art51_day_counting_exact_disagreement_domain (c : Art51DayCountingCase) :
    (((art51DayCountingCandidates.expected.1.holds c ∧ ¬ art51DayCountingCandidates.expected.2.holds c) ∨
      (art51DayCountingCandidates.expected.2.holds c ∧ ¬ art51DayCountingCandidates.expected.1.holds c)) ↔
      c.elapsedDays = c.limitDays) ∧
    (¬ art51DayCountingCandidates.expected.1.holds ⟨90, 91⟩) ∧
    (art51DayCountingCandidates.expected.2.holds ⟨90, 89⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · change ((decide (c.elapsedDays ≤ c.limitDays) = true ∧ ¬ decide (c.elapsedDays < c.limitDays) = true) ∨
      (decide (c.elapsedDays < c.limitDays) = true ∧ ¬ decide (c.elapsedDays ≤ c.limitDays) = true)) ↔
      c.elapsedDays = c.limitDays
    simp only [decide_eq_true_eq]
    omega
  · change ¬ (art51DayCountingComparison.expected ⟨90, 91⟩).exclusiveStartDayTimely = true
    decide
  · change (art51DayCountingComparison.expected ⟨90, 89⟩).inclusiveStartDayTimely = true
    decide

/-- 第 52 条明列的可解散立法会两项法定情形。 -/
@[legal_model, legal_non_action] inductive Art52DissolutionGround where
  | refusedRepassedBill         -- （一）行政长官拒绝签署立法会再次通过的法案
  | budgetOrOverallInterestFail -- （二）立法会拒绝通过政府提出的财政预算案或行政长官认为关系到澳门特别行政区整体利益的法案，经协商仍不能取得一致意见
  deriving DecidableEq, Repr

@[legal_model] def art52DissolutionGrounds : LegalModel (List Art52DissolutionGround) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 52) "1" "澳门特别行政区行政长官遇有下列情况之一时，可解散立法会：\n（一）行政长官拒绝签署立法会再次通过的法案；\n（二）立法会拒绝通过政府提出的财政预算案或行政长官认为关系到澳门特别行政区整体利益的法案，经协商仍不能取得一致意见。")
    "第52条第1款严格限定解散立法会的两项法定事由，第2款要求征询行政会意见并向公众说明理由，第3款限定一任任期内只能解散一次。"
    "两项事由任一成立，配合程序要件与额度未用尽，行政长官方可依法解散立法会。"
    [.refusedRepassedBill, .budgetOrOverallInterestFail]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 52) "2" "行政长官在解散立法会前，须征询行政会的意见，解散时应向公众说明理由。")
        "第52条第2款规定解散前置征询与公开说明理由义务。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 52) "3" "行政长官在其一任任期内只能解散立法会一次。")
        "第52条第3款设定一任任期解散一次硬上限。"
    ])

@[legal_model] def art52DissolutionGroundsMap : LegalModel.EnumerationMapping art52DissolutionGrounds :=
  art52DissolutionGrounds.mapAtoms [
    ("行政长官拒绝签署立法会再次通过的法案", .refusedRepassedBill),
    ("立法会拒绝通过政府提出的财政预算案或行政长官认为关系到澳门特别行政区整体利益的法案，经协商仍不能取得一致意见",
      .budgetOrOverallInterestFail)
  ]

/-- 第 52 条解散立法会合法性核定事实。 -/
@[legal_model] structure Art52DissolutionFacts where
  refusedRepassedBill : FactStatus
  budgetOrOverallInterestDeadlockAfterConsult : FactStatus
  consultedExecCouncil : FactStatus
  explainedReasonsToPublic : FactStatus
  priorDissolutionsInCurrentTerm : Nat
  deriving DecidableEq, Repr

/-- 第 52 条：核验行政长官解散立法会是否合法。 -/
@[legal_model] def art52DissolutionPermitted : LegalModel (Art52DissolutionFacts → FactStatus) :=
  art52DissolutionGrounds.withExpected
    (fun f =>
      let hasGround := FactStatus.or f.refusedRepassedBill f.budgetOrOverallInterestDeadlockAfterConsult
      let quotaAvailable := FactStatus.ofBool (decide (f.priorDissolutionsInCurrentTerm = 0))
      FactStatus.all [hasGround, f.consultedExecCouncil, f.explainedReasonsToPublic, quotaAvailable])
    (conclusion := "行政长官解散立法会须同时具备两项法定事由之一、事前征询行政会意见、解散时向公众说明理由，且本任期内尚未行使过解散权。")

theorem art52_once_per_term_cap_blocks_second_dissolution (f : Art52DissolutionFacts) (g1 g2 ec pub : FactStatus) (k : Nat) :
    art52DissolutionPermitted.expected f =
      FactStatus.all [FactStatus.or f.refusedRepassedBill f.budgetOrOverallInterestDeadlockAfterConsult,
        f.consultedExecCouncil, f.explainedReasonsToPublic,
        FactStatus.ofBool (decide (f.priorDissolutionsInCurrentTerm = 0))] ∧
    art52DissolutionPermitted.expected ⟨g1, g2, ec, pub, k + 1⟩ = .negated ∧
    art52DissolutionPermitted.expected ⟨.established, .negated, .established, .established, 0⟩ = .established := by
  refine ⟨rfl, ?_, by decide⟩
  cases g1 <;> cases g2 <;> cases ec <;> cases pub <;>
    simp [art52DissolutionPermitted, LegalModel.withExpected, FactStatus.all,
      FactStatus.and, FactStatus.or, FactStatus.ofBool]

/-- 第 51 条与第 52 条第 3 款跨条联动全称结构定理：
对**所有**经立法会有效以不少于 2/3 多数再次通过原案且本任期已至少解散过一次（`1 ≤ f.priorDissolutionsInCurrentTerm`）的情形，
无论行政长官是否声称援引第 52 条解散立法会（`ceInvokedArt52Dissolution` 取任意三态值），
第 52 条解散合法性必为 `.negated`，且第 51 条后续处置合规性严格等价于在 30 日内签署公布
（`postRepassActionCompliant = FactStatus.and (FactStatus.ofBool (decide (f.elapsedDaysAfterRepass ≤ 30))) f.ceSignedAndPromulgated`）。 -/
theorem art51_art52_exhausted_dissolution_quota_forces_signing (f : Art51BillReturnFacts)
    (hrep : (art51BillReturnAndRepass.expected f).repassedByTwoThirds = some true)
    (hused : 1 ≤ f.priorDissolutionsInCurrentTerm) :
    art52DissolutionPermitted.expected
      ⟨FactStatus.not f.ceSignedAndPromulgated, .negated,
       f.art52ConsultedExecCouncil, f.art52ExplainedReasonsToPublic,
       f.priorDissolutionsInCurrentTerm⟩ = .negated ∧
    (art51BillReturnAndRepass.expected f).postRepassActionCompliant =
      FactStatus.and (FactStatus.ofBool (decide (f.elapsedDaysAfterRepass ≤ 30))) f.ceSignedAndPromulgated ∧
    ((art51BillReturnAndRepass.expected f).postRepassActionCompliant = .established ↔
      f.elapsedDaysAfterRepass ≤ 30 ∧ f.ceSignedAndPromulgated = .established) := by
  have hne : f.priorDissolutionsInCurrentTerm ≠ 0 := by omega
  have hdec : decide (f.priorDissolutionsInCurrentTerm = 0) = false := decide_eq_false hne
  have h52 : art52DissolutionPermitted.expected
      ⟨FactStatus.not f.ceSignedAndPromulgated, .negated,
       f.art52ConsultedExecCouncil, f.art52ExplainedReasonsToPublic,
       f.priorDissolutionsInCurrentTerm⟩ = .negated := by
    cases f.ceSignedAndPromulgated <;> cases f.art52ConsultedExecCouncil <;>
      cases f.art52ExplainedReasonsToPublic <;>
      simp [art52DissolutionPermitted, LegalModel.withExpected, FactStatus.all,
        FactStatus.and, FactStatus.or, FactStatus.not, FactStatus.ofBool, hdec]
  have hdiss : FactStatus.all [FactStatus.not f.ceSignedAndPromulgated, f.art52ConsultedExecCouncil,
      f.art52ExplainedReasonsToPublic, FactStatus.ofBool (decide (f.priorDissolutionsInCurrentTerm = 0))] = .negated := by
    cases f.ceSignedAndPromulgated <;> cases f.art52ConsultedExecCouncil <;>
      cases f.art52ExplainedReasonsToPublic <;>
      simp [FactStatus.all, FactStatus.and, FactStatus.not, FactStatus.ofBool, hdec]
  have hpost : (art51BillReturnAndRepass.expected f).postRepassActionCompliant =
      FactStatus.and (FactStatus.ofBool (decide (f.elapsedDaysAfterRepass ≤ 30))) f.ceSignedAndPromulgated := by
    have h1 := (art51_full_outcome_universal f).2.2.1
    have h2 := (art51_full_outcome_universal f).2.1
    rw [hrep] at h2
    rw [h1, ← h2, hdiss]
    cases f.ceSignedAndPromulgated <;> cases f.ceInvokedArt52Dissolution <;>
      simp [FactStatus.and, FactStatus.or]
  refine ⟨h52, hpost, ?_⟩
  rw [hpost, FactStatus.and_eq_established_iff]
  cases h30 : decide (f.elapsedDaysAfterRepass ≤ 30) <;> simp_all [FactStatus.ofBool]
  omega

/-! ## 第 53 条：预算未通过时的临时短期拨款 -/

/-- 第 53 条临时短期拨款核定事实（金额以精确整数“分”计）。 -/
@[legal_model] structure Art53ProvisionalAppropriationFacts where
  budgetNotPassedByLa : FactStatus
  isTemporaryShortTerm : FactStatus
  approvedAmountFen : Nat
  prevFiscalYearStandardFen : Nat
  deriving DecidableEq, Repr

/-- 第 53 条：立法会未通过政府财政预算案时，行政长官可按上一财政年度开支标准（不超过该标准）批准临时短期拨款。 -/
@[legal_model] def art53ProvisionalAppropriation :
    LegalModel (Art53ProvisionalAppropriationFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 53) "1" "澳门特别行政区行政长官在立法会未通过政府提出的财政预算案时，可按上一财政年度的开支标准批准临时短期拨款。")
    "批准临时短期拨款须满足立法会未通过预算案、属临时短期拨款且金额不超过上一财政年度对应开支标准。"
    "金额采用整数“分”精确比较，杜绝浮点误差。"
    (fun f => FactStatus.all [
      f.budgetNotPassedByLa,
      f.isTemporaryShortTerm,
      FactStatus.ofBool (decide (f.approvedAmountFen ≤ f.prevFiscalYearStandardFen))
    ])

theorem art53_exceeding_previous_year_standard_disallowed (f : Art53ProvisionalAppropriationFacts) (std : Nat) :
    (art53ProvisionalAppropriation.expected f = .established ↔
      f.budgetNotPassedByLa = .established ∧ f.isTemporaryShortTerm = .established ∧
      f.approvedAmountFen ≤ f.prevFiscalYearStandardFen) ∧
    (art53ProvisionalAppropriation.expected f = .negated ↔
      f.budgetNotPassedByLa = .negated ∨ f.isTemporaryShortTerm = .negated ∨
      f.prevFiscalYearStandardFen < f.approvedAmountFen) ∧
    art53ProvisionalAppropriation.expected ⟨.established, .established, std, std⟩ = .established ∧
    art53ProvisionalAppropriation.expected ⟨.established, .established, std + 1, std⟩ = .negated := by
  have h1 : ¬ (std + 1 ≤ std) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [art53ProvisionalAppropriation, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases hle : decide (f.approvedAmountFen ≤ f.prevFiscalYearStandardFen) <;>
      simp_all [FactStatus.ofBool]
  · simp only [art53ProvisionalAppropriation, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases hle : decide (f.approvedAmountFen ≤ f.prevFiscalYearStandardFen)
    · simp only [FactStatus.ofBool, decide_eq_false_iff_not, Nat.not_le] at hle ⊢
      simp [hle]
    · simp only [FactStatus.ofBool, decide_eq_true_eq] at hle ⊢
      have hnot : ¬ (f.prevFiscalYearStandardFen < f.approvedAmountFen) := by omega
      simp [hnot]
  · simp [art53ProvisionalAppropriation, LegalModel.literal, FactStatus.all, FactStatus.and, FactStatus.ofBool]
  · simp [art53ProvisionalAppropriation, LegalModel.literal, FactStatus.all, FactStatus.and, FactStatus.ofBool, h1]

/-! ## 第 54 条：行政长官三项强制辞职事由及“三分之二多数”双读法分歧证明 -/

/-- 第 54 条明列的行政长官必须辞职的三项情形。 -/
@[legal_model, legal_non_action] inductive Art54ResignationGround where
  | unableToDischargeDuties         -- （一）因严重疾病或其他原因无力履行职务
  | refusedRepassedBillAfterReelect -- （二）因两次拒绝签署立法会通过的法案而解散立法会，重选的立法会仍以全体议员三分之二多数通过所争议的原案，而行政长官在三十日内拒绝签署
  | reelectedLaRejectsBudgetOrBill  -- （三）因立法会拒绝通过财政预算案或关系到澳门特别行政区整体利益的法案而解散立法会，重选的立法会仍拒绝通过所争议的原案
  deriving DecidableEq, Repr

@[legal_model] def art54ResignationGrounds : LegalModel (List Art54ResignationGround) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 54) "1" "澳门特别行政区行政长官如有下列情况之一者必须辞职：\n（一）因严重疾病或其他原因无力履行职务；\n（二）因两次拒绝签署立法会通过的法案而解散立法会，重选的立法会仍以全体议员三分之二多数通过所争议的原案，而行政长官在三十日内拒绝签署；\n（三）因立法会拒绝通过财政预算案或关系到澳门特别行政区整体利益的法案而解散立法会，重选的立法会仍拒绝通过所争议的原案。")
    "第54条穷尽明列行政长官必须辞职的三项法定情形，任一成立即触发强制辞职义务。"
    "第（二）项原文写作“全体议员三分之二多数”（较第51条少了“不少于”三字），其含本数 vs 严格大于边界见下方多解释分歧证明。"
    [.unableToDischargeDuties, .refusedRepassedBillAfterReelect, .reelectedLaRejectsBudgetOrBill]

@[legal_model] def art54ResignationGroundsMap : LegalModel.EnumerationMapping art54ResignationGrounds :=
  art54ResignationGrounds.mapAtoms [
    ("因严重疾病或其他原因无力履行职务", .unableToDischargeDuties),
    ("因两次拒绝签署立法会通过的法案而解散立法会，重选的立法会仍以全体议员三分之二多数通过所争议的原案，而行政长官在三十日内拒绝签署",
      .refusedRepassedBillAfterReelect),
    ("因立法会拒绝通过财政预算案或关系到澳门特别行政区整体利益的法案而解散立法会，重选的立法会仍拒绝通过所争议的原案",
      .reelectedLaRejectsBudgetOrBill)
  ]

/-- 第 54 条行政长官强制辞职综合核定事实。 -/
@[legal_model] structure Art54ResignationFacts where
  unableDueToIllnessOrOther : FactStatus
  dissolvedAfterTwiceRefusal : FactStatus
  reelectedLaTotalMembers : Nat
  reelectedLaYesVotes : Nat
  ceRefusedWithin30Days : FactStatus
  dissolvedOverBudgetOrOverallBill : FactStatus
  reelectedLaStillRefusesOriginal : FactStatus
  deriving DecidableEq, Repr

/-- 第 54 条（按含本数 `≥ 2/3` 体系基准口径）：任一情形满足即触发强制辞职。 -/
@[legal_model] def art54MustResign : LegalModel (Art54ResignationFacts → FactStatus) :=
  art54ResignationGrounds.withExpected
    (fun f =>
      let ground1 := f.unableDueToIllnessOrOther
      let twoThirdsOk : FactStatus :=
        if f.reelectedLaTotalMembers = 0 || f.reelectedLaYesVotes > f.reelectedLaTotalMembers then
          .undetermined
        else
          FactStatus.ofBool (atLeastTwoThirds.meets f.reelectedLaYesVotes f.reelectedLaTotalMembers)
      let ground2 := FactStatus.all [f.dissolvedAfterTwiceRefusal, twoThirdsOk, f.ceRefusedWithin30Days]
      let ground3 := FactStatus.and f.dissolvedOverBudgetOrOverallBill f.reelectedLaStillRefusesOriginal
      anyStatus [ground1, ground2, ground3])
    (conclusion := "三项法定辞职事由中任一成立，行政长官必须辞职；基准模型依第51条体系对照采用含本数 ≥ 2/3 口径。")

theorem art54_any_ground_triggers_mandatory_resignation (f : Art54ResignationFacts) :
    let twoThirdsOk : FactStatus :=
      if f.reelectedLaTotalMembers = 0 || f.reelectedLaYesVotes > f.reelectedLaTotalMembers then .undetermined
      else FactStatus.ofBool (atLeastTwoThirds.meets f.reelectedLaYesVotes f.reelectedLaTotalMembers)
    let g2 := FactStatus.all [f.dissolvedAfterTwiceRefusal, twoThirdsOk, f.ceRefusedWithin30Days]
    let g3 := FactStatus.and f.dissolvedOverBudgetOrOverallBill f.reelectedLaStillRefusesOriginal
    (art54MustResign.expected f = .established ↔
      f.unableDueToIllnessOrOther = .established ∨ g2 = .established ∨ g3 = .established) ∧
    (art54MustResign.expected f = .negated ↔
      f.unableDueToIllnessOrOther = .negated ∧ g2 = .negated ∧ g3 = .negated) ∧
    art54MustResign.expected ⟨.established, .negated, 33, 0, .negated, .negated, .negated⟩ = .established ∧
    art54MustResign.expected ⟨.negated, .established, 33, 22, .established, .negated, .negated⟩ = .established ∧
    art54MustResign.expected ⟨.negated, .negated, 33, 0, .negated, .established, .established⟩ = .established ∧
    art54MustResign.expected ⟨.negated, .established, 33, 21, .established, .negated, .negated⟩ = .negated := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · simp only [art54MustResign, LegalModel.withExpected, anyStatus_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · simp only [art54MustResign, LegalModel.withExpected, anyStatus_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- “全体议员三分之二多数”含本数（`≥ 2/3`）与严格大于（`> 2/3`）对照场景（适用于第 54(二)、71(七)、144(2) 条）。 -/
@[legal_model] structure TwoThirdsVoteCase where
  totalMembers : Nat
  yesVotes : Nat
  deriving DecidableEq, Repr

/-- 两种“三分之二多数”口径的并列求值结果。 -/
@[legal_model] structure TwoThirdsReadings where
  inclusiveAtLeastTwoThirds : Bool
  strictlyOverTwoThirds : Bool
  deriving DecidableEq, Repr

/-- 第 54 条第（二）项“全体议员三分之二多数”双候选对照模型：
比较体系读法（对齐第 51 条“不少于全体议员三分之二多数”，`2 * total ≤ 3 * yes`）与字面严格多数读法（`2 * total < 3 * yes`）。 -/
@[legal_model] def art54TwoThirdsComparison :
    LegalModel (TwoThirdsVoteCase → TwoThirdsReadings) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 54) "1" "（二）因两次拒绝签署立法会通过的法案而解散立法会，重选的立法会仍以全体议员三分之二多数通过所争议的原案，而行政长官在三十日内拒绝签署；")
    "第54条第（二）项（及第71条第（七）项、第144条第2款）写作“三分之二多数”而未写第51条的“不少于”三字；当全体议员人数为3的倍数（如2012年修正后澳门立法会33席）时，22票处于精确2/3端点，含本数与严格大于两种读法结果相反。"
    "两读法并列保留为待法学核查的候选解释（.unverified）；参看《澳门立法会议事规则》第56条b/c项、第81条第1款与第133条第1款，含本数（≥2/3）具备更强体系依据，严格大于仅作敏感性对照；且子条件比较器分歧不自动推出第54/71/144条最终决定必然相异（若其他前提未满足，两路最终均不成立）。"
    (fun c =>
      let valid := c.totalMembers > 0 && c.yesVotes ≤ c.totalMembers
      { inclusiveAtLeastTwoThirds := valid && atLeastTwoThirds.meets c.yesVotes c.totalMembers
        strictlyOverTwoThirds := valid && ({ num := 2, den := 3, kind := .strictlyMore } : RatioThreshold).meets c.yesVotes c.totalMembers })
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 51) "1" "立法会如以不少于全体议员三分之二多数再次通过原案")
        "第51条明文写作“不少于全体议员三分之二多数”，构成体系解释比照依据。"
    ])

/-- 第 54 条第（二）项“三分之二多数”双候选解释对（均 `.unverified`）：左项含本数 `≥ 2/3`，右项严格大于 `> 2/3`。 -/
@[legal_model] def art54TwoThirdsCandidates :
    LegalModel (Candidate TwoThirdsVoteCase × Candidate TwoThirdsVoteCase) :=
  art54TwoThirdsComparison.withExpected
    ({ id := "macao_two_thirds_inclusive"
       provisionId := "cn_02_024:art54_2"
       methods := [.systematic]
       basis := { kind := .statutoryText, sourceTitle := "澳门特别行政区基本法第51条与第54条第（二）项",
                  scopeNote := "参照第51条“不少于全体议员三分之二多数”作体系解释（待法学复核确认）。" }
       status := .unverified
       applies := fun c => 0 < c.totalMembers ∧ c.yesVotes ≤ c.totalMembers
       holds := fun c => (art54TwoThirdsComparison.expected c).inclusiveAtLeastTwoThirds = true },
     { id := "macao_two_thirds_strict"
       provisionId := "cn_02_024:art54_2"
       methods := [.literal]
       basis := { kind := .statutoryText, sourceTitle := "澳门特别行政区基本法第54条第（二）项",
                  scopeNote := "若将缺少“不少于”的“三分之二多数”按严格大于2/3解释（待法学复核确认）。" }
       status := .unverified
       applies := fun c => 0 < c.totalMembers ∧ c.yesVotes ≤ c.totalMembers
       holds := fun c => (art54TwoThirdsComparison.expected c).strictlyOverTwoThirds = true })
    (conclusion := "并列保留含本数（≥ 2/3）与严格大于（> 2/3）两项未核验候选解释。")

/-- 非空真分歧证明：在 2012 年修正案后澳门立法会真实规模 33 席下，22 票赞成恰好等于 2/3，
含本数读法通过而严格大于读法不通过。 -/
theorem art54_two_thirds_candidates_disagree_at_33_seats_22_votes :
    DisagreeOn (fun c => 0 < c.totalMembers ∧ c.yesVotes ≤ c.totalMembers)
      art54TwoThirdsCandidates.expected.1.holds art54TwoThirdsCandidates.expected.2.holds := by
  refine ⟨⟨33, 22⟩, ⟨by decide, by decide⟩, Or.inl ⟨?_, ?_⟩⟩
  · change (art54TwoThirdsComparison.expected ⟨33, 22⟩).inclusiveAtLeastTwoThirds = true
    decide
  · change ¬ (art54TwoThirdsComparison.expected ⟨33, 22⟩).strictlyOverTwoThirds = true
    decide

/-- 第 54 条第（二）项“三分之二多数”双候选精确分歧域全称定理（两候选均非永真/永假，
在有效票域内精确当且仅当 `2 * totalMembers = 3 * yesVotes` 时产生分歧）。 -/
theorem art54_two_thirds_exact_disagreement_domain (c : TwoThirdsVoteCase)
    (ht : 0 < c.totalMembers) (hy : c.yesVotes ≤ c.totalMembers) :
    (((art54TwoThirdsCandidates.expected.1.holds c ∧ ¬ art54TwoThirdsCandidates.expected.2.holds c) ∨
      (art54TwoThirdsCandidates.expected.2.holds c ∧ ¬ art54TwoThirdsCandidates.expected.1.holds c)) ↔
      2 * c.totalMembers = 3 * c.yesVotes) ∧
    (¬ art54TwoThirdsCandidates.expected.1.holds ⟨33, 21⟩) ∧
    (art54TwoThirdsCandidates.expected.2.holds ⟨33, 23⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · have hvalid : (c.totalMembers > 0 && c.yesVotes ≤ c.totalMembers) = true := by
      simp [ht, hy]
    change ((((c.totalMembers > 0 && c.yesVotes ≤ c.totalMembers) &&
      decide (2 * c.totalMembers ≤ 3 * c.yesVotes)) = true ∧
      ¬ ((c.totalMembers > 0 && c.yesVotes ≤ c.totalMembers) &&
      decide (2 * c.totalMembers < 3 * c.yesVotes)) = true) ∨
      (((c.totalMembers > 0 && c.yesVotes ≤ c.totalMembers) &&
      decide (2 * c.totalMembers < 3 * c.yesVotes)) = true ∧
      ¬ ((c.totalMembers > 0 && c.yesVotes ≤ c.totalMembers) &&
      decide (2 * c.totalMembers ≤ 3 * c.yesVotes)) = true)) ↔
      2 * c.totalMembers = 3 * c.yesVotes
    simp only [hvalid, Bool.true_and, decide_eq_true_eq]
    omega
  · change ¬ (art54TwoThirdsComparison.expected ⟨33, 21⟩).inclusiveAtLeastTwoThirds = true
    decide
  · change (art54TwoThirdsComparison.expected ⟨33, 23⟩).strictlyOverTwoThirds = true
    decide

/-! ## 第 56–58 条：行政会定位、组成人数（7–11 人）、必征询事项与三类豁免 -/

/-- 第 56 条：行政会是协助行政长官决策的机构。 -/
@[legal_model] structure Art56ExecCouncilRoleFacts where
  assistsChiefExecutivePolicymaking : FactStatus
  overridesChiefExecutiveDecision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56ExecCouncilRole : LegalModel (Art56ExecCouncilRoleFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 56) "1" "澳门特别行政区行政会是协助行政长官决策的机构。")
    "行政会的宪制职能限于协助行政长官决策，不得取代行政长官行使最终决定权。"
    "行政长官不采纳行政会多数委员意见时的记录理由义务见第58条第2款。"
    (fun f => unlessException f.assistsChiefExecutivePolicymaking f.overridesChiefExecutiveDecision)

theorem art56_exec_council_assists_only (a o : FactStatus) :
    (art56ExecCouncilRole.expected ⟨a, o⟩ = .established ↔
      a = .established ∧ o = .negated) ∧
    (art56ExecCouncilRole.expected ⟨a, o⟩ = .negated ↔
      a = .negated ∨ o = .established) := by
  exact ⟨unlessException_eq_established_iff a o, unlessException_eq_negated_iff a o⟩

/-- 第 57 条明列的行政会委员三类人选来源。 -/
@[legal_model, legal_non_action] inductive Art57MemberPool where
  | principalOfficial -- 政府主要官员
  | legislator        -- 立法会议员
  | publicFigure      -- 社会人士
  deriving DecidableEq, Repr

@[legal_model] def art57MemberPools : LegalModel (List Art57MemberPool) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 57) "1" "澳门特别行政区行政会的委员由行政长官从政府主要官员、立法会议员和社会人士中委任，其任免由行政长官决定。行政会委员的任期不超过委任他的行政长官的任期，但在新的行政长官就任前，原行政会委员暂时留任。")
    "第57条规定行政会委员从政府主要官员、立法会议员和社会人士三类人选中委任，由中国籍永久性居民担任，人数为7至11人，任期不超过委任其的行政长官任期（新任就任前暂留任）。"
    "行政长官认为必要时可邀请有关人士列席行政会会议。"
    [.principalOfficial, .legislator, .publicFigure]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 57) "2" "澳门特别行政区行政会委员由澳门特别行政区永久性居民中的中国公民担任。")
        "第57条第2款规定中国籍永久性居民身份要件。",
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 57) "3" "行政会委员的人数为七至十一人。行政长官认为必要时可邀请有关人士列席行政会会议。")
        "第57条第3款规定7至11人法定规模及列席规则。"
    ])

@[legal_model] def art57MemberPoolsMap : LegalModel.EnumerationMapping art57MemberPools :=
  art57MemberPools.mapAtoms [
    ("政府主要官员", .principalOfficial),
    ("立法会议员", .legislator),
    ("社会人士", .publicFigure)
  ]

/-- 第 57 条行政会组成合法性核定事实。 -/
@[legal_model] structure Art57CompositionFacts where
  pool : Art57MemberPool
  appointedByCe : FactStatus
  isChineseCitizenPr : FactStatus
  memberCount : Nat
  termExceedsAppointingCe : FactStatus
  isInterimBeforeNewCeTakesOffice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57ExecCouncilValid : LegalModel (Art57CompositionFacts → FactStatus) :=
  art57MemberPools.withExpected
    (fun f =>
      let countOk := FactStatus.ofBool (decide (7 ≤ f.memberCount ∧ f.memberCount ≤ 11))
      let termOk := FactStatus.or (FactStatus.not f.termExceedsAppointingCe) f.isInterimBeforeNewCeTakesOffice
      FactStatus.all [
        FactStatus.ofBool (art57MemberPools.expected.contains f.pool),
        f.appointedByCe, f.isChineseCitizenPr, countOk, termOk
      ])
    (conclusion := "行政会委员须来自法定三类人选、由行政长官委任、为中国籍永久性居民、总人数在7至11人闭区间内，且任期不超过委任其的行政长官任期（新行政长官就任前暂时留任除外）。")

theorem art57_size_seven_to_eleven_exact_bounds (f : Art57CompositionFacts) (p : Art57MemberPool) :
    let termOk := FactStatus.or (FactStatus.not f.termExceedsAppointingCe) f.isInterimBeforeNewCeTakesOffice
    (art57ExecCouncilValid.expected f = .established ↔
      f.appointedByCe = .established ∧ f.isChineseCitizenPr = .established ∧
      (7 ≤ f.memberCount ∧ f.memberCount ≤ 11) ∧ termOk = .established) ∧
    (art57ExecCouncilValid.expected f = .negated ↔
      f.appointedByCe = .negated ∨ f.isChineseCitizenPr = .negated ∨
      ¬ (7 ≤ f.memberCount ∧ f.memberCount ≤ 11) ∨ termOk = .negated) ∧
    art57ExecCouncilValid.expected ⟨p, .established, .established, 6, .negated, .negated⟩ = .negated ∧
    art57ExecCouncilValid.expected ⟨p, .established, .established, 7, .negated, .negated⟩ = .established ∧
    art57ExecCouncilValid.expected ⟨p, .established, .established, 11, .negated, .negated⟩ = .established ∧
    art57ExecCouncilValid.expected ⟨p, .established, .established, 12, .negated, .negated⟩ = .negated := by
  have hp : art57MemberPools.expected.contains f.pool = true := by cases f.pool <;> decide
  refine ⟨?_, ?_, by cases p <;> decide, by cases p <;> decide, by cases p <;> decide, by cases p <;> decide⟩
  · simp only [art57ExecCouncilValid, LegalModel.withExpected, hp, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases hc : decide (7 ≤ f.memberCount ∧ f.memberCount ≤ 11)
    · simp only [FactStatus.ofBool, decide_eq_false_iff_not] at hc ⊢
      simp [hc]
    · simp only [FactStatus.ofBool, decide_eq_true_eq] at hc ⊢
      simp [hc]
  · simp only [art57ExecCouncilValid, LegalModel.withExpected, hp, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases hc : decide (7 ≤ f.memberCount ∧ f.memberCount ≤ 11)
    · simp only [FactStatus.ofBool, decide_eq_false_iff_not] at hc ⊢
      simp [hc]
    · simp only [FactStatus.ofBool, decide_eq_true_eq] at hc ⊢
      simp [hc]

/-- 第 58 条明列的四类必征询事项与三类免征询例外。 -/
@[legal_model, legal_non_action] inductive Art58ActionKind where
  | majorPolicyDecision     -- 作出重要决策
  | submitBillToLa          -- 向立法会提交法案
  | makeAdminRegulation     -- 制定行政法规
  | dissolveLa              -- 解散立法会
  | personnelAppointment    -- 人事任免
  | disciplinarySanction    -- 纪律制裁
  | emergencyMeasure        -- 紧急情况下采取的措施
  deriving DecidableEq, Repr

@[legal_model] def art58ActionKinds : LegalModel (List Art58ActionKind) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 58) "1" "澳门特别行政区行政会由行政长官主持。行政会的会议每月至少举行一次。行政长官在作出重要决策、向立法会提交法案、制定行政法规和解散立法会前，须征询行政会的意见，但人事任免、纪律制裁和紧急情况下采取的措施除外。")
    "第58条明列四类须事前征询行政会意见的事项与三类免征询例外，并规定每月至少开会一次以及不采纳行政会多数委员意见时应将具体理由记录在案。"
    "注意：即使在紧急情况下，解散立法会仍受第52条第2款专款征询行政会义务约束。"
    [.majorPolicyDecision, .submitBillToLa, .makeAdminRegulation, .dissolveLa,
     .personnelAppointment, .disciplinarySanction, .emergencyMeasure]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 58) "2" "行政长官如不采纳行政会多数委员的意见，应将具体理由记录在案。")
        "第58条第2款规定不采纳多数意见须将具体理由记录在案。"
    ])

@[legal_model] def art58ActionKindsMap : LegalModel.EnumerationMapping art58ActionKinds :=
  art58ActionKinds.mapAtoms [
    ("作出重要决策", .majorPolicyDecision),
    ("向立法会提交法案", .submitBillToLa),
    ("制定行政法规", .makeAdminRegulation),
    ("解散立法会", .dissolveLa),
    ("人事任免", .personnelAppointment),
    ("纪律制裁", .disciplinarySanction),
    ("紧急情况下采取的措施", .emergencyMeasure)
  ]

/-- 第 58 条行政会运作与征询程序核定事实。 -/
@[legal_model] structure Art58ProcedureFacts where
  action : Art58ActionKind
  meetingsHeldThisMonth : Nat
  consultedExecCouncilPrior : FactStatus
  rejectedMajorityOpinion : FactStatus
  specificReasonsRecorded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58ExecCouncilProcedureCompliant :
    LegalModel (Art58ProcedureFacts → FactStatus) :=
  art58ActionKinds.withExpected
    (fun f =>
      let monthlyOk := FactStatus.ofBool (decide (1 ≤ f.meetingsHeldThisMonth))
      let consultOk : FactStatus :=
        match f.action with
        | .majorPolicyDecision | .submitBillToLa | .makeAdminRegulation | .dissolveLa =>
          f.consultedExecCouncilPrior
        | .personnelAppointment | .disciplinarySanction | .emergencyMeasure =>
          .established
      let recordOk := whenStatus f.rejectedMajorityOpinion f.specificReasonsRecorded .established
      FactStatus.all [monthlyOk, consultOk, recordOk])
    (conclusion := "行政会每月至少开会一次；四类重大事项须事前征询行政会（三类例外免征询）；若不采纳行政会多数委员意见须将具体理由记录在案。")

theorem art58_consultation_exemptions_and_rejection_record_duty (f : Art58ProcedureFacts) :
    let consultOk : FactStatus :=
      match f.action with
      | .majorPolicyDecision | .submitBillToLa | .makeAdminRegulation | .dissolveLa => f.consultedExecCouncilPrior
      | .personnelAppointment | .disciplinarySanction | .emergencyMeasure => .established
    let recordOk := whenStatus f.rejectedMajorityOpinion f.specificReasonsRecorded .established
    (art58ExecCouncilProcedureCompliant.expected f = .established ↔
      1 ≤ f.meetingsHeldThisMonth ∧ consultOk = .established ∧ recordOk = .established) ∧
    (art58ExecCouncilProcedureCompliant.expected f = .negated ↔
      f.meetingsHeldThisMonth = 0 ∨ consultOk = .negated ∨ recordOk = .negated) ∧
    art58ExecCouncilProcedureCompliant.expected ⟨.makeAdminRegulation, 1, .negated, .negated, .negated⟩ = .negated ∧
    art58ExecCouncilProcedureCompliant.expected ⟨.emergencyMeasure, 1, .negated, .negated, .negated⟩ = .established ∧
    art58ExecCouncilProcedureCompliant.expected ⟨.majorPolicyDecision, 1, .established, .established, .negated⟩ = .negated ∧
    art58ExecCouncilProcedureCompliant.expected ⟨.majorPolicyDecision, 0, .established, .negated, .negated⟩ = .negated := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · simp only [art58ExecCouncilProcedureCompliant, LegalModel.withExpected, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases hm : decide (1 ≤ f.meetingsHeldThisMonth) <;> simp_all [FactStatus.ofBool]
  · simp only [art58ExecCouncilProcedureCompliant, LegalModel.withExpected, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    cases hm : decide (1 ≤ f.meetingsHeldThisMonth)
    · simp only [FactStatus.ofBool, decide_eq_false_iff_not] at hm ⊢
      have h0 : f.meetingsHeldThisMonth = 0 := by omega
      simp [h0]
    · simp only [FactStatus.ofBool, decide_eq_true_eq] at hm ⊢
      have hne : f.meetingsHeldThisMonth ≠ 0 := by omega
      simp [hne]

/-! ## 第 59、60 条：廉政公署与审计署 -/

/-- 第 59 条廉政公署独立工作与负责对象核定事实。 -/
@[legal_model] structure Art59CacFacts where
  worksIndependently : FactStatus
  commissionerAccountableToCe : FactStatus
  deriving DecidableEq, Repr

/-- 第 59 条：澳门特区设立廉政公署，独立工作，廉政专员对行政长官负责。 -/
@[legal_model] def art59CommissionAgainstCorruption : LegalModel (Art59CacFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 59) "1" "澳门特别行政区设立廉政公署，独立工作。廉政专员对行政长官负责。")
    "廉政公署须独立工作，且廉政专员直接对行政长官负责。"
    "廉政专员属第50条第（六）项及第63条政府主要官员，须由行政长官提名报中央人民政府任命。"
    (fun f => FactStatus.and f.worksIndependently f.commissionerAccountableToCe)

theorem art59_cac_independence_and_accountability (i a : FactStatus) :
    (art59CommissionAgainstCorruption.expected ⟨i, a⟩ = .established ↔
      i = .established ∧ a = .established) ∧
    (art59CommissionAgainstCorruption.expected ⟨i, a⟩ = .negated ↔
      i = .negated ∨ a = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff i a, and_eq_negated_iff i a⟩

/-- 第 60 条审计署独立工作与负责对象核定事实。 -/
@[legal_model] structure Art60AuditFacts where
  worksIndependently : FactStatus
  commissionerAccountableToCe : FactStatus
  deriving DecidableEq, Repr

/-- 第 60 条：澳门特区设立审计署，独立工作，审计长对行政长官负责。 -/
@[legal_model] def art60CommissionOfAudit : LegalModel (Art60AuditFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 60) "1" "澳门特别行政区设立审计署，独立工作。审计长对行政长官负责。")
    "审计署须独立工作，且审计长直接对行政长官负责。"
    "审计长属第50条第（六）项及第63条政府主要官员，须由行政长官提名报中央人民政府任命。"
    (fun f => FactStatus.and f.worksIndependently f.commissionerAccountableToCe)

theorem art60_audit_independence_and_accountability (i a : FactStatus) :
    (art60CommissionOfAudit.expected ⟨i, a⟩ = .established ↔
      i = .established ∧ a = .established) ∧
    (art60CommissionOfAudit.expected ⟨i, a⟩ = .negated ↔
      i = .negated ∨ a = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff i a, and_eq_negated_iff i a⟩

/-! ## 第 61–66 条：特区政府定位、四级架构、主要官员资格、六项职权、对立法会负责与咨询组织 -/

/-- 第 61 条：澳门特区政府是澳门特区的行政机关。 -/
@[legal_model] structure Art61GovernmentStatusFacts where
  isMacaoSarGovernment : FactStatus
  exercisesExecutiveAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61GovernmentIsExecutive : LegalModel (Art61GovernmentStatusFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 61) "1" "澳门特别行政区政府是澳门特别行政区的行政机关。")
    "确认澳门特别行政区政府作为特区行政机关的唯一宪制主体地位。"
    "具体政府首长、组织层级及职权见第62至66条。"
    (fun f => FactStatus.and f.isMacaoSarGovernment f.exercisesExecutiveAuthority)

theorem art61_government_status_iff (g e : FactStatus) :
    (art61GovernmentIsExecutive.expected ⟨g, e⟩ = .established ↔
      g = .established ∧ e = .established) ∧
    (art61GovernmentIsExecutive.expected ⟨g, e⟩ = .negated ↔
      g = .negated ∨ e = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff g e, and_eq_negated_iff g e⟩

/-- 第 62 条明列的澳门特区政府四级行政部门架构：司、局、厅、处。 -/
@[legal_model, legal_non_action] inductive Art62DepartmentTier where
  | secretariat -- 司
  | bureau      -- 局
  | department  -- 厅
  | division    -- 处
  deriving DecidableEq, Repr

@[legal_model] def art62DepartmentTiers : LegalModel (List Art62DepartmentTier) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 62) "1" "澳门特别行政区政府的首长是澳门特别行政区行政长官。澳门特别行政区政府设司、局、厅、处。")
    "澳门特区政府首长为行政长官，内部设司、局、厅、处四级行政组织层级。"
    "各司排列顺序由澳门本地法律规定（参见第55条第1款）。"
    [.secretariat, .bureau, .department, .division]

@[legal_model] def art62DepartmentTiersMap : LegalModel.EnumerationMapping art62DepartmentTiers :=
  art62DepartmentTiers.mapAtoms [
    ("司", .secretariat),
    ("局", .bureau),
    ("厅", .department),
    ("处", .division)
  ]

@[legal_model] def art62TierRank : LegalModel (Art62DepartmentTier → Nat) :=
  art62DepartmentTiers.withExpected
    (fun
      | .secretariat => 1
      | .bureau => 2
      | .department => 3
      | .division => 4)
    (conclusion := "司、局、厅、处构成自高至低的四级行政组织层级。")

theorem art62_four_tier_strict_order (t₁ t₂ : Art62DepartmentTier) :
    (art62TierRank.expected t₁ = art62TierRank.expected t₂ → t₁ = t₂) ∧
    (1 ≤ art62TierRank.expected t₁ ∧ art62TierRank.expected t₁ ≤ 4) ∧
    art62TierRank.expected .secretariat < art62TierRank.expected .bureau ∧
    art62TierRank.expected .bureau < art62TierRank.expected .department ∧
    art62TierRank.expected .department < art62TierRank.expected .division := by
  cases t₁ <;> cases t₂ <;> decide

/-- 第 63 条政府主要官员资格与就职财产申报核定事实。 -/
@[legal_model] structure Art63PrincipalOfficialFacts where
  continuousOrdinaryYears : Option Nat
  isPermanentResident : FactStatus
  isChineseCitizen : FactStatus
  declaredAssetsToCfaPresident : FactStatus
  recordedOnFile : FactStatus
  deriving DecidableEq, Repr

/-- 第 63 条：政府主要官员须连续通常居住满 15 年、为澳门永久性居民中的中国公民，且就任时向终审法院院长申报财产记录在案。 -/
@[legal_model] def art63PrincipalOfficialCompliant :
    LegalModel (Art63PrincipalOfficialFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 63) "1" "澳门特别行政区政府的主要官员由在澳门通常居住连续满十五年的澳门特别行政区永久性居民中的中国公民担任。")
    "第63条要求主要官员满足连续通常居住≥15年、永久性居民、中国公民三项任职资格，以及就任时向终审法院院长申报财产并记录在案的义务。"
    "主要官员具体范围见第50条第（六）项。"
    (fun f =>
      let resOk : FactStatus :=
        match f.continuousOrdinaryYears with
        | some y => FactStatus.ofBool (decide (15 ≤ y))
        | none => .undetermined
      FactStatus.all [resOk, f.isPermanentResident, f.isChineseCitizen,
        f.declaredAssetsToCfaPresident, f.recordedOnFile])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (macaoBasicLawFamily.source .enacted1993 (.ordinary 63) "2" "澳门特别行政区主要官员就任时应向澳门特别行政区终审法院院长申报财产，记录在案。")
        "第63条第2款规定就职财产申报义务。"
    ])

theorem art63_fifteen_year_exact_boundary (f : Art63PrincipalOfficialFacts) :
    let resOk : FactStatus := match f.continuousOrdinaryYears with | some y => FactStatus.ofBool (decide (15 ≤ y)) | none => .undetermined
    (art63PrincipalOfficialCompliant.expected f = .established ↔
      resOk = .established ∧ f.isPermanentResident = .established ∧ f.isChineseCitizen = .established ∧
      f.declaredAssetsToCfaPresident = .established ∧ f.recordedOnFile = .established) ∧
    (art63PrincipalOfficialCompliant.expected f = .negated ↔
      resOk = .negated ∨ f.isPermanentResident = .negated ∨ f.isChineseCitizen = .negated ∨
      f.declaredAssetsToCfaPresident = .negated ∨ f.recordedOnFile = .negated) ∧
    art63PrincipalOfficialCompliant.expected ⟨some 15, .established, .established, .established, .established⟩ = .established ∧
    art63PrincipalOfficialCompliant.expected ⟨some 14, .established, .established, .established, .established⟩ = .negated ∧
    art63PrincipalOfficialCompliant.expected ⟨none, .established, .established, .established, .established⟩ = .undetermined := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · simp only [art63PrincipalOfficialCompliant, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art63PrincipalOfficialCompliant, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 64 条明列的澳门特区政府六项职权。 -/
@[legal_model, legal_non_action] inductive Art64GovPower where
  | formulateAndExecutePolicy -- （一）制定并执行政策
  | manageAdminAffairs        -- （二）管理各项行政事务
  | conductExternalAffairs    -- （三）办理本法规定的中央人民政府授权的对外事务
  | prepareBudgetAndAccounts  -- （四）编制并提出财政预算、决算
  | proposeBillsDraftRegs     -- （五）提出法案、议案，草拟行政法规
  | designateOfficialsToLa    -- （六）委派官员列席立法会会议听取意见或代表政府发言
  deriving DecidableEq, Repr

@[legal_model] def art64GovPowers : LegalModel (List Art64GovPower) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 64) "1" "澳门特别行政区政府行使下列职权：\n（一）制定并执行政策；\n（二）管理各项行政事务；\n（三）办理本法规定的中央人民政府授权的对外事务；\n（四）编制并提出财政预算、决算；\n（五）提出法案、议案，草拟行政法规；\n（六）委派官员列席立法会会议听取意见或代表政府发言。")
    "第64条明列澳门特别行政区政府行使的六项法定职权。"
    "注意区分第64条第（五）项政府“草拟行政法规”与第50条第（五）项行政长官“制定行政法规并颁布执行”。"
    [.formulateAndExecutePolicy, .manageAdminAffairs, .conductExternalAffairs,
     .prepareBudgetAndAccounts, .proposeBillsDraftRegs, .designateOfficialsToLa]

@[legal_model] def art64GovPowersMap : LegalModel.EnumerationMapping art64GovPowers :=
  art64GovPowers.mapAtoms [
    ("制定并执行政策", .formulateAndExecutePolicy),
    ("管理各项行政事务", .manageAdminAffairs),
    ("办理本法规定的中央人民政府授权的对外事务", .conductExternalAffairs),
    ("编制并提出财政预算、决算", .prepareBudgetAndAccounts),
    ("提出法案、议案，草拟行政法规", .proposeBillsDraftRegs),
    ("委派官员列席立法会会议听取意见或代表政府发言", .designateOfficialsToLa)
  ]

@[legal_model] def art64PowerAuthorized :
    LegalModel (Art64GovPower → FactStatus → FactStatus) :=
  art64GovPowers.withExpected
    (fun p centralAuth =>
      match p with
      | .conductExternalAffairs => centralAuth
      | _ => .established)
    (conclusion := "第64条第（三）项对外事务须具备中央人民政府依本法的授权，其余五项属特区政府固有行政职权。")

theorem art64_external_affairs_requires_central_authorization (p : Art64GovPower) (c : FactStatus) :
    art64PowerAuthorized.expected p c =
      (match p with | .conductExternalAffairs => c | _ => .established) ∧
    art64PowerAuthorized.expected .conductExternalAffairs c = c ∧
    art64PowerAuthorized.expected .prepareBudgetAndAccounts c = .established := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

/-- 第 65 条政府遵守法律及对立法会负责三项义务核定事实。 -/
@[legal_model] structure Art65AccountabilityToLaFacts where
  obeysLaw : FactStatus
  executesEnactedLaws : FactStatus
  deliversRegularPolicyAddresses : FactStatus
  answersLegislatorQuestions : FactStatus
  deriving DecidableEq, Repr

/-- 第 65 条：政府必须遵守法律并对立法会负责（执行已生效法律、定期作施政报告、答复议员质询）。 -/
@[legal_model] def art65GovernmentAccountableToLa :
    LegalModel (Art65AccountabilityToLaFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 65) "1" "澳门特别行政区政府必须遵守法律，对澳门特别行政区立法会负责：执行立法会通过并已生效的法律；定期向立法会作施政报告；答复立法会议员的质询。")
    "第65条规定特区政府守法义务及对立法会负责的三项具体法定履职内容。"
    "四项义务须同时满足，任一违背即不合第65条。"
    (fun f => FactStatus.all [
      f.obeysLaw, f.executesEnactedLaws, f.deliversRegularPolicyAddresses, f.answersLegislatorQuestions
    ])

theorem art65_accountability_conjunction (f : Art65AccountabilityToLaFacts) :
    (art65GovernmentAccountableToLa.expected f = .established ↔
      f.obeysLaw = .established ∧ f.executesEnactedLaws = .established ∧
      f.deliversRegularPolicyAddresses = .established ∧ f.answersLegislatorQuestions = .established) ∧
    (art65GovernmentAccountableToLa.expected f = .negated ↔
      f.obeysLaw = .negated ∨ f.executesEnactedLaws = .negated ∨
      f.deliversRegularPolicyAddresses = .negated ∨ f.answersLegislatorQuestions = .negated) := by
  constructor
  · simp only [art65GovernmentAccountableToLa, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art65GovernmentAccountableToLa, LegalModel.literal, all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- 第 66 条：行政机关可根据需要设立咨询组织。 -/
@[legal_model] structure Art66AdvisoryBodyFacts where
  establishedByExecutiveAuthority : FactStatus
  administrativeNeedDetermined : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66AdvisoryBodyPermitted : LegalModel (Art66AdvisoryBodyFacts → FactStatus) :=
  LegalModel.literal
    (macaoBasicLawFamily.source .enacted1993 (.ordinary 66) "1" "澳门特别行政区行政机关可根据需要设立咨询组织。")
    "行政机关根据实际需要设立咨询组织属合法授权范围，非强制性义务。"
    "咨询组织不取代法定行政机关行使决策权。"
    (fun f => FactStatus.and f.establishedByExecutiveAuthority f.administrativeNeedDetermined)

theorem art66_advisory_body_iff (e n : FactStatus) :
    (art66AdvisoryBodyPermitted.expected ⟨e, n⟩ = .established ↔
      e = .established ∧ n = .established) ∧
    (art66AdvisoryBodyPermitted.expected ⟨e, n⟩ = .negated ↔
      e = .negated ∨ n = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff e n, and_eq_negated_iff e n⟩

end CnLaw.Semantics.Constitutional.MacaoBasicLaw.ChiefExecutiveAndExecutive
