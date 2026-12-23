import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国消防救援衔条例》总则、衔级设置与等级编制（第1至8条、第10至12条）

## 法源与版别
- 法律标识：`cn_04_068`（2018 年 10 月 26 日第十三届全国人大常委会第六次会议通过，
  第 28 条规定自 2018 年 10 月 27 日起施行）。
- 文本核对：与固定官方镜像 `lexifina/china-law@8cfb75cf`（`法律/消防救援衔条例/第001条.md` 至 `第012条.md`）逐字一致。
- 与既有模块分工：本模块覆盖第 1 至 8、10 至 12 条；第 13 至 16、18 至 20、22 至 24、26 至 28 条见同目录
  `FireRescueLifecycle.lean`；第 9、17、21、25 条（消防员序列）保留既有模块
  `CnLaw.Semantics.Administrative.FireRescueRank.Approval` 不动。

## 建模导航与核心发现
1. **第 1–6 条（总则、授予对象、待遇依据、上下级反转与三轨分设）**：
   - 第 2 条明确授予对象须同时满足“纳入国家行政编制”“由国务院应急管理部门统一领导管理”“综合性消防救援队伍在职人员”三要件；
   - 第 4 条明确逆向职务隶属时“担任领导职务或者领导职务高的为上级”，同衔非隶属正文未规定；
   - 第 6 条将消防救援衔分为管理指挥人员、专业技术人员、消防员三轨。
2. **第 7–8 条与第 10–11 条（管理指挥三等十一级、专业技术二等八级与编制规则）**：
   - 第 10 条 11 个管理指挥职务等级与第 7 条 11 级衔级构成严格一一对应双射；
   - 第 8 条专业技术人员冠以“专业技术”且仅设二等八级（排除总监、副总监、助理总监）；
   - 第 11 条专业技术高、中、初三档编制幅度交错，证明 `三级指挥长` 是唯一同时落入全部三档技术职务的衔级。
3. **第 12 条（消防员工作年限八档编制与“满二年”vs“二年以下”临界重叠双读）**：
   - 第 12 条第（七）项“工作满二年的：四级消防士”与第（八）项“工作二年以下的：预备消防士”在恰好满 2 周年处
     存在文本临界张力：按我国法律术语通例“以下”含本数（`≤ 2`）则与“满二年”（`≥ 2`）重叠，
     按体系互斥读法（`< 2`，即未满二年）则无重叠划分全轴；
   - 本模块使用 `CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?` 精确公历周年判断，并以两个 `.unverified`
     `Interpretation.Candidate` 显性证出两读法在恰好满 2 周年（含闰日截断情形）的 `DisagreeOn` 分歧。
-/

namespace CnLaw.Semantics.Administrative.MilitaryFireCustomsRanks.FireRescueGradesAndPosts

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.TimePeriod CnLaw.Interpretation

/-! ## 第一章 总则（第1至5条） -/

/-- 第 1 条：立法目的与宪法依据要件。 -/
@[legal_model] structure FirePurposeFacts where
  constitutionalBasis : FactStatus
  threeTransformationsConstruction : FactStatus
  responsibilityHonorDiscipline : FactStatus
  commandMgmtLawfulDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条：加强正规化、专业化、职业化建设等立法目的与宪法依据。 -/
@[legal_model] def art1PurposeModel : LegalModel (FirePurposeFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 1, "1"⟩ "为了加强国家综合性消防救援队伍正规化、专业化、职业化建设，增强消防救援人员的责任感、荣誉感和组织纪律性，有利于国家综合性消防救援队伍的指挥、管理和依法履行职责，根据宪法，制定本条例。")
    "本条例以宪法为依据，旨在推进队伍正规化、专业化、职业化建设，增强责任感、荣誉感与组织纪律性，服务指挥管理与依法履职。"
    "属总则指导条款，不直接替代具体授衔或晋升条件。"
    (fun f => FactStatus.all [f.constitutionalBasis, f.threeTransformationsConstruction,
      f.responsibilityHonorDiscipline, f.commandMgmtLawfulDuty])
    (externalFacts := ["制度适用是否符合宪法依据与三项建设履职目标。"])

/-- 第 1 条四要素合取全称三态充要定理（成立、否定与未决保真）。 -/
theorem art1_purpose_conjunction (f : FirePurposeFacts) :
    (art1PurposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.threeTransformationsConstruction = .established ∧
      f.responsibilityHonorDiscipline = .established ∧
      f.commandMgmtLawfulDuty = .established) ∧
    (art1PurposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.threeTransformationsConstruction = .negated ∨
      f.responsibilityHonorDiscipline = .negated ∨
      f.commandMgmtLawfulDuty = .negated) := by
  have hand : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated :=
    fun a b => by cases a <;> cases b <;> decide
  have hall : ∀ xs : List FactStatus, FactStatus.all xs = .negated ↔ .negated ∈ xs := by
    intro xs; induction xs with
    | nil => decide
    | cons x xs ih => simp [FactStatus.all, hand, ih, eq_comm]
  constructor
  · simp only [art1PurposeModel, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art1PurposeModel, LegalModel.literal, hall, List.mem_cons, List.not_mem_nil, or_false,
      eq_comm]

/-- 第 2 条：消防救援衔法定授予对象三要件。 -/
@[legal_model] structure Art2ScopeEligibilityFacts where
  inNationalAdminStaffing : FactStatus
  unifiedUnderStateCouncilEmergencyDept : FactStatus
  activeInComprehensiveFireForce : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条：授予对象为纳入国家行政编制、由国务院应急管理部门统一领导管理的综合性消防救援队伍在职人员。 -/
@[legal_model] def art2ScopeEligibilityModel : LegalModel (Art2ScopeEligibilityFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 2, "2"⟩ "消防救援衔授予对象为纳入国家行政编制、由国务院应急管理部门统一领导管理的综合性消防救援队伍在职人员。")
    "必须同时满足纳入国家行政编制、国务院应急管理部门统一领导管理、综合性消防救援队伍在职人员三项法定要件；政府专职消防员、企业专职消防员或非行政编制人员不在本条授予范围内。"
    "不涵盖退休人员继续保留原衔的情形（另见第 23 条第 1 款）。"
    (fun f => FactStatus.all [f.inNationalAdminStaffing, f.unifiedUnderStateCouncilEmergencyDept,
      f.activeInComprehensiveFireForce])
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 2, "1"⟩ "国家综合性消防救援队伍实行消防救援衔制度。") "第 1 款确立实行消防救援衔制度的主体范围。"])
    (externalFacts := ["是否纳入国家行政编制、隶属国务院应急管理部门统一管理及在职状态。"])

/-- 第 2 条三要件严格合取全称三态充要定理（成立、否定与未决保真）。 -/
theorem art2_scope_three_elements_iff (f : Art2ScopeEligibilityFacts) :
    (art2ScopeEligibilityModel.expected f = .established ↔
      f.inNationalAdminStaffing = .established ∧
      f.unifiedUnderStateCouncilEmergencyDept = .established ∧
      f.activeInComprehensiveFireForce = .established) ∧
    (art2ScopeEligibilityModel.expected f = .negated ↔
      f.inNationalAdminStaffing = .negated ∨
      f.unifiedUnderStateCouncilEmergencyDept = .negated ∨
      f.activeInComprehensiveFireForce = .negated) := by
  have hand : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated :=
    fun a b => by cases a <;> cases b <;> decide
  have hall : ∀ xs : List FactStatus, FactStatus.all xs = .negated ↔ .negated ∈ xs := by
    intro xs; induction xs with
    | nil => decide
    | cons x xs ih => simp [FactStatus.all, hand, ih, eq_comm]
  constructor
  · simp only [art2ScopeEligibilityModel, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art2ScopeEligibilityModel, LegalModel.literal, hall, List.mem_cons, List.not_mem_nil, or_false,
      eq_comm]

/-- 第 3 条：消防救援衔的四重法律属性（身份、等级、荣誉、相应待遇依据）。 -/
@[legal_model] structure Art3RankNatureFacts where
  signifiesIdentity : FactStatus
  distinguishesGrade : FactStatus
  stateHonor : FactStatus
  basisForTreatment : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条：表明身份、区分等级的称号和标志，是荣誉和相应待遇的依据。 -/
@[legal_model] def art3RankNatureModel : LegalModel (Art3RankNatureFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 3, "1"⟩ "消防救援衔是表明消防救援人员身份、区分消防救援人员等级的称号和标志，是国家给予消防救援人员的荣誉和相应待遇的依据。")
    "消防救援衔兼具身份标志、等级区分、国家荣誉与相应待遇依据四重法定功能（较军官军衔条例第 3 条与海关关衔条例第 3 条多明示“相应待遇的依据”）。"
    "具体待遇标准由国家另行规定，本模型仅核验四重定性要件。"
    (fun f => FactStatus.all [f.signifiesIdentity, f.distinguishesGrade, f.stateHonor, f.basisForTreatment])
    (externalFacts := ["待核定称号标志的四重法定属性。"])

theorem art3_nature_four_elements_iff (f : Art3RankNatureFacts) :
    (art3RankNatureModel.expected f = .established ↔
      f.signifiesIdentity = .established ∧
      f.distinguishesGrade = .established ∧
      f.stateHonor = .established ∧
      f.basisForTreatment = .established) ∧
    (art3RankNatureModel.expected f = .negated ↔
      f.signifiesIdentity = .negated ∨
      f.distinguishesGrade = .negated ∨
      f.stateHonor = .negated ∨
      f.basisForTreatment = .negated) := by
  have hand : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated :=
    fun a b => by cases a <;> cases b <;> decide
  have hall : ∀ xs : List FactStatus, FactStatus.all xs = .negated ↔ .negated ∈ xs := by
    intro xs; induction xs with
    | nil => decide
    | cons x xs ih => simp [FactStatus.all, hand, ih, eq_comm]
  constructor
  · simp only [art3RankNatureModel, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art3RankNatureModel, LegalModel.literal, hall, List.mem_cons, List.not_mem_nil, or_false,
      eq_comm]

/-- 第 4 条上下级判定输出。 -/
@[legal_auxiliary "第4条上下级判定函数的结构化输出，非条文闭合词表"]
inductive FireSuperiorityOutcome where
  | firstSuperior
  | secondSuperior
  | unspecified
  | undetermined
  deriving DecidableEq, Repr

/-- 第 4 条输入：两名同轨人员的衔级序号、逆向职务隶属事实，以及低衔者是否担任领导职务或更高领导职务。 -/
@[legal_model] structure Art4SuperiorityInput where
  firstRankLevel : Nat
  secondRankLevel : Nat
  higherRankSubordinateInDuty : FactStatus
  lowerRankHoldsHigherOrLeadershipPost : FactStatus
  deriving DecidableEq, Repr

/-- 第 4 条：衔高为上级；衔高者在职务上隶属于衔低者时，担任领导职务或者领导职务高的为上级。 -/
@[legal_model] def art4SuperiorityModel : LegalModel (Art4SuperiorityInput → FireSuperiorityOutcome) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 4, "1"⟩ "消防救援衔高的人员对消防救援衔低的人员，消防救援衔高的为上级。消防救援衔高的人员在职务上隶属于消防救援衔低的人员时，担任领导职务或者领导职务高的为上级。")
    "衔级不等时一般以衔高者为上级；若衔高者在职务上隶属于衔低者且衔低者担任领导职务或领导职务更高，则反转为衔低者为上级；任一关键事实未决保持未决；同衔正文未规定。"
    "输入衔级序号须在同一可比序列内取得，不跨未规定可比性的不同人员类别擅自排定高低。"
    (fun i =>
      let overrideGate := i.higherRankSubordinateInDuty.and i.lowerRankHoldsHigherOrLeadershipPost
      if i.secondRankLevel < i.firstRankLevel then
        match overrideGate with
        | .established => .secondSuperior
        | .negated => .firstSuperior
        | .undetermined => .undetermined
      else if i.firstRankLevel < i.secondRankLevel then
        match overrideGate with
        | .established => .firstSuperior
        | .negated => .secondSuperior
        | .undetermined => .undetermined
      else
        .unspecified)
    (externalFacts := ["两名人员衔级高低、职务隶属关系及领导职务层级。"])

/-- 第 4 条双向反转、同衔未明示与未决保真定理。 -/
theorem art4_superiority_override_and_silence (a b : Nat) :
    (b < a →
      art4SuperiorityModel.expected ⟨a, b, .negated, .negated⟩ = .firstSuperior ∧
      art4SuperiorityModel.expected ⟨a, b, .established, .established⟩ = .secondSuperior ∧
      art4SuperiorityModel.expected ⟨a, b, .established, .undetermined⟩ = .undetermined) ∧
    (a < b →
      art4SuperiorityModel.expected ⟨a, b, .negated, .negated⟩ = .secondSuperior ∧
      art4SuperiorityModel.expected ⟨a, b, .established, .established⟩ = .firstSuperior ∧
      art4SuperiorityModel.expected ⟨a, b, .established, .undetermined⟩ = .undetermined) ∧
    art4SuperiorityModel.expected ⟨a, a, .negated, .negated⟩ = .unspecified := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [art4SuperiorityModel, LegalModel.literal, h, FactStatus.and]
  · intro h
    have hn : ¬ b < a := Nat.not_lt.mpr (Nat.le_of_lt h)
    simp [art4SuperiorityModel, LegalModel.literal, h, hn, FactStatus.and]
  · simp [art4SuperiorityModel, LegalModel.literal]

/-- 第 5 条：国务院应急管理部门主管消防救援衔工作。 -/
@[legal_model] def art5CompetentAuthorityModel : LegalModel (FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 5, "1"⟩ "国务院应急管理部门主管消防救援衔工作。")
    "全国消防救援衔工作由国务院应急管理部门统一主管；核定为该主管机关则成立，非该机关否定，未核定保持未决。"
    "不替代第 16、17、20、21 条中国务院总理、总队或支队级单位的具体个案批准权限。"
    (fun isStateCouncilEmergencyDept => isStateCouncilEmergencyDept)
    (externalFacts := ["行使主管职权的机关是否为国务院应急管理部门。"])

theorem art5_competent_authority_iff (f : FactStatus) :
    (art5CompetentAuthorityModel.expected f = .established ↔ f = .established) ∧
    (art5CompetentAuthorityModel.expected f = .negated ↔ f = .negated) ∧
    (art5CompetentAuthorityModel.expected f = .undetermined ↔ f = .undetermined) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ## 第二章 消防救援衔等级的设置（第6至8条；第9条保留既有模块不动） -/

/-- 第 6 条明列的消防救援衔三大人员序列。 -/
@[legal_model, legal_non_action] inductive FirePersonnelTrack where
  /-- 管理指挥人员。 -/
  | managementCommand
  /-- 专业技术人员。 -/
  | specializedTechnical
  /-- 消防员。 -/
  | firefighter
  deriving DecidableEq, Repr

/-- 第 6 条：三类消防救援衔人员序列清单。 -/
@[legal_model] def art6TracksModel : LegalModel (List FirePersonnelTrack) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 6, "1"⟩ "消防救援衔按照管理指挥人员、专业技术人员和消防员分别设置。")
    "消防救援衔严格分设管理指挥人员、专业技术人员与消防员三大序列。"
    "三轨分别对应第 7、8、9 条的等级设置与第 10、11、12 条的编制规则。"
    [.managementCommand, .specializedTechnical, .firefighter]

@[legal_model] def art6TrackMap : EnumerationMapping art6TracksModel :=
  art6TracksModel.mapAtoms
    [("管理指挥人员", .managementCommand),
     ("专业技术人员", .specializedTechnical),
     ("消防员", .firefighter)]

/-- 第 6 条各序列法定衔级总数（管理指挥 11 级、专业技术 8 级、消防员 8 级）。 -/
@[legal_model] def art6TrackRankCountModel : LegalModel (FirePersonnelTrack → Nat) :=
  art6TracksModel.withExpected
    (fun t => match t with
      | .managementCommand => 11
      | .specializedTechnical => 8
      | .firefighter => 8)
    "三类序列分别对应 11 级、8 级、8 级消防救援衔设置。"
    "反映第 6 至 9 条的整体结构分布。"

theorem art6_track_counts :
    art6TrackRankCountModel.expected .managementCommand = 11 ∧
    art6TrackRankCountModel.expected .specializedTechnical = 8 ∧
    art6TrackRankCountModel.expected .firefighter = 8 := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第 7 条明列的管理指挥人员消防救援衔三等。 -/
@[legal_model, legal_non_action] inductive CommanderTier where
  /-- 总监、副总监、助理总监等次。 -/
  | commissioner
  /-- 指挥长。 -/
  | commander
  /-- 指挥员。 -/
  | officer
  deriving DecidableEq, Repr

/-- 第 7 条明列的管理指挥人员消防救援衔十一级（由高至低）。 -/
@[legal_model, legal_non_action] inductive CommanderRank where
  /-- 总监。 -/
  | zongjian
  /-- 副总监。 -/
  | fuzongjian
  /-- 助理总监。 -/
  | zhulizongjian
  /-- 高级指挥长。 -/
  | gaojiZhihuizhang
  /-- 一级指挥长。 -/
  | yijiZhihuizhang
  /-- 二级指挥长。 -/
  | erjiZhihuizhang
  /-- 三级指挥长。 -/
  | sanjiZhihuizhang
  /-- 一级指挥员。 -/
  | yijiZhihuiyuan
  /-- 二级指挥员。 -/
  | erjiZhihuiyuan
  /-- 三级指挥员。 -/
  | sanjiZhihuiyuan
  /-- 四级指挥员。 -/
  | sijiZhihuiyuan
  deriving DecidableEq, Repr

/-- 第 7 条十一级管理指挥衔的保序编码（四级指挥员 = 1 至 总监 = 11）。 -/
@[legal_model] def commanderRankLevel : CommanderRank → Nat
  | .zongjian => 11
  | .fuzongjian => 10
  | .zhulizongjian => 9
  | .gaojiZhihuizhang => 8
  | .yijiZhihuizhang => 7
  | .erjiZhihuizhang => 6
  | .sanjiZhihuizhang => 5
  | .yijiZhihuiyuan => 4
  | .erjiZhihuiyuan => 3
  | .sanjiZhihuiyuan => 2
  | .sijiZhihuiyuan => 1

/-- 第 7 条管理指挥衔所属三等。 -/
@[legal_model] def commanderRankTier : CommanderRank → CommanderTier
  | .zongjian | .fuzongjian | .zhulizongjian => .commissioner
  | .gaojiZhihuizhang | .yijiZhihuizhang | .erjiZhihuizhang | .sanjiZhihuizhang => .commander
  | .yijiZhihuiyuan | .erjiZhihuiyuan | .sanjiZhihuiyuan | .sijiZhihuiyuan => .officer

@[legal_model] def art7CommanderTiersModel : LegalModel (List CommanderTier) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 7, "1"⟩ "管理指挥人员消防救援衔设下列三等十一级：\n（一）总监、副总监、助理总监；\n（二）指挥长：高级指挥长、一级指挥长、二级指挥长、三级指挥长；\n（三）指挥员：一级指挥员、二级指挥员、三级指挥员、四级指挥员。")
    "管理指挥人员消防救援衔分为总监层、指挥长、指挥员三等。"
    "总监层原文直接列举总监、副总监、助理总监三衔而未加等次总称。"
    [.commissioner, .commander, .officer]

@[legal_model] def art7CommanderTierMap : EnumerationMapping art7CommanderTiersModel :=
  art7CommanderTiersModel.mapAtoms
    [("总监、副总监、助理总监", .commissioner),
     ("指挥长", .commander),
     ("指挥员", .officer)]

@[legal_model] def art7CommanderRanksModel : LegalModel (List CommanderRank) :=
  art7CommanderTiersModel.withExpected
    [.zongjian, .fuzongjian, .zhulizongjian,
     .gaojiZhihuizhang, .yijiZhihuizhang, .erjiZhihuizhang, .sanjiZhihuizhang,
     .yijiZhihuiyuan, .erjiZhihuiyuan, .sanjiZhihuiyuan, .sijiZhihuiyuan]
    "管理指挥人员设总监至四级指挥员共十一级。"
    "按原文顺序由高至低排列。"

@[legal_model] def art7CommanderRankMap : EnumerationMapping art7CommanderRanksModel :=
  art7CommanderRanksModel.mapAtoms
    [("总监", .zongjian), ("副总监", .fuzongjian), ("助理总监", .zhulizongjian),
     ("高级指挥长", .gaojiZhihuizhang), ("一级指挥长", .yijiZhihuizhang),
     ("二级指挥长", .erjiZhihuizhang), ("三级指挥长", .sanjiZhihuizhang),
     ("一级指挥员", .yijiZhihuiyuan), ("二级指挥员", .erjiZhihuiyuan),
     ("三级指挥员", .sanjiZhihuiyuan), ("四级指挥员", .sijiZhihuiyuan)]

@[legal_model] def art7CommanderHierarchyModel : LegalModel (CommanderRank → CommanderTier × Nat) :=
  art7CommanderTiersModel.withExpected
    (fun r => (commanderRankTier r, commanderRankLevel r))
    "每级管理指挥衔唯一归属三等之一并与整数 1 至 11 一一对应。"
    "数值仅表达同序列高低顺序。"

/-- 第 7 条全称双射与三等划分定理：1 至 11 与十一级管理指挥衔一一对应，并同时约束等次与等级两分量。 -/
theorem art7_eleven_commander_ranks_bijection (n : Nat) :
    ((∃ r : CommanderRank, (art7CommanderHierarchyModel.expected r).2 = n) ↔ 1 ≤ n ∧ n ≤ 11) ∧
    (∀ r s : CommanderRank, commanderRankLevel r = commanderRankLevel s ↔ r = s) ∧
    (∀ r : CommanderRank,
      ((art7CommanderHierarchyModel.expected r).1 = .commissioner ↔ 9 ≤ (art7CommanderHierarchyModel.expected r).2) ∧
      ((art7CommanderHierarchyModel.expected r).1 = .commander ↔
        5 ≤ (art7CommanderHierarchyModel.expected r).2 ∧ (art7CommanderHierarchyModel.expected r).2 ≤ 8) ∧
      ((art7CommanderHierarchyModel.expected r).1 = .officer ↔ (art7CommanderHierarchyModel.expected r).2 ≤ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨r, rfl⟩
      cases r <;> decide
    · intro h
      have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
          n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.sijiZhihuiyuan, rfl⟩
      · exact ⟨.sanjiZhihuiyuan, rfl⟩
      · exact ⟨.erjiZhihuiyuan, rfl⟩
      · exact ⟨.yijiZhihuiyuan, rfl⟩
      · exact ⟨.sanjiZhihuizhang, rfl⟩
      · exact ⟨.erjiZhihuizhang, rfl⟩
      · exact ⟨.yijiZhihuizhang, rfl⟩
      · exact ⟨.gaojiZhihuizhang, rfl⟩
      · exact ⟨.zhulizongjian, rfl⟩
      · exact ⟨.fuzongjian, rfl⟩
      · exact ⟨.zongjian, rfl⟩
  · intro r s
    cases r <;> cases s <;> decide
  · intro r
    cases r <;> decide

/-- 第 8 条：专业技术人员消防救援衔资格与冠名结果（二等八级，冠以“专业技术”，排除总监层三衔）。 -/
@[legal_model] structure Art8TechRankResult where
  permittedForTechnical : Bool
  prefixText : Option String
  deriving DecidableEq, Repr

/-- 第 8 条：专业技术人员设二等八级（指挥长、指挥员），在消防救援衔前冠以“专业技术”。 -/
@[legal_model] def art8TechRankModel : LegalModel (CommanderRank → Art8TechRankResult) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 8, "1"⟩ "专业技术人员消防救援衔设下列二等八级，在消防救援衔前冠以“专业技术”：\n（一）指挥长：高级指挥长、一级指挥长、二级指挥长、三级指挥长；\n（二）指挥员：一级指挥员、二级指挥员、三级指挥员、四级指挥员。")
    "专业技术人员仅设指挥长（4 级）与指挥员（4 级）二等八级，均冠以“专业技术”；总监、副总监、助理总监三衔不向专业技术人员设置。"
    "与军官军衔条例第 8 条第（二）项排除上将的结构平行，此处排除最高等次全部三级总监衔。"
    (fun r =>
      let ok := commanderRankLevel r ≤ 8
      ⟨ok, if ok then some "专业技术" else none⟩)

/-- 第 8 条精确刻画定理：专业技术人员当且仅当为指挥长或指挥员八级时可设且冠以“专业技术”，总监层三衔排除。 -/
theorem art8_technical_excludes_commissioner_tier (r : CommanderRank) :
    ((art8TechRankModel.expected r).permittedForTechnical = true ↔
      r ≠ .zongjian ∧ r ≠ .fuzongjian ∧ r ≠ .zhulizongjian) ∧
    ((art8TechRankModel.expected r).prefixText = some "专业技术" ↔
      commanderRankLevel r ≤ 8) := by
  cases r <;> decide

/-! ## 第三章 消防救援衔等级的编制（第10至12条） -/

/-- 第 10 条明列的 11 个管理指挥人员职务等级。 -/
@[legal_model, legal_non_action] inductive CommanderPost where
  /-- 国务院应急管理部门正职。 -/
  | ministryHead
  /-- 国务院应急管理部门消防救援队伍、森林消防队伍领导指挥机构正职。 -/
  | bureauHead
  /-- 国务院应急管理部门消防救援队伍、森林消防队伍领导指挥机构副职。 -/
  | bureauDeputy
  /-- 总队级正职。 -/
  | corpsFull
  /-- 总队级副职。 -/
  | corpsDeputy
  /-- 支队级正职。 -/
  | detachmentFull
  /-- 支队级副职。 -/
  | detachmentDeputy
  /-- 大队级正职。 -/
  | battalionFull
  /-- 大队级副职。 -/
  | battalionDeputy
  /-- 站（中队）级正职。 -/
  | stationFull
  /-- 站（中队）级副职。 -/
  | stationDeputy
  deriving DecidableEq, Repr

@[legal_model] def art10CommanderPostsModel : LegalModel (List CommanderPost) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 10, "1"⟩ "管理指挥人员按照下列职务等级编制消防救援衔：\n（一）国务院应急管理部门正职：总监；\n（二）国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职：副总监；\n（三）国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构副职：助理总监；\n（四）总队级正职：高级指挥长；\n（五）总队级副职：一级指挥长；\n（六）支队级正职：二级指挥长；\n（七）支队级副职：三级指挥长；\n（八）大队级正职：一级指挥员；\n（九）大队级副职：二级指挥员；\n（十）站（中队）级正职：三级指挥员；\n（十一）站（中队）级副职：四级指挥员。")
    "第 10 条将 11 个管理指挥职务等级与 11 级管理指挥衔一一对应，无区间幅度（“一职一衔”）。"
    "与军官军衔条例第 11 条和海关关衔条例第 8 条的多衔幅度显著不同。"
    [.ministryHead, .bureauHead, .bureauDeputy, .corpsFull, .corpsDeputy,
     .detachmentFull, .detachmentDeputy, .battalionFull, .battalionDeputy,
     .stationFull, .stationDeputy]

@[legal_model] def art10CommanderPostMap : EnumerationMapping art10CommanderPostsModel :=
  art10CommanderPostsModel.mapAtoms
    [("国务院应急管理部门正职", .ministryHead),
     ("国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职", .bureauHead),
     ("国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构副职", .bureauDeputy),
     ("总队级正职", .corpsFull),
     ("总队级副职", .corpsDeputy),
     ("支队级正职", .detachmentFull),
     ("支队级副职", .detachmentDeputy),
     ("大队级正职", .battalionFull),
     ("大队级副职", .battalionDeputy),
     ("站（中队）级正职", .stationFull),
     ("站（中队）级副职", .stationDeputy)]

/-- 第 10 条：管理指挥职务到管理指挥衔级的一一对应函数。 -/
@[legal_model] def commanderPostRank : CommanderPost → CommanderRank
  | .ministryHead => .zongjian
  | .bureauHead => .fuzongjian
  | .bureauDeputy => .zhulizongjian
  | .corpsFull => .gaojiZhihuizhang
  | .corpsDeputy => .yijiZhihuizhang
  | .detachmentFull => .erjiZhihuizhang
  | .detachmentDeputy => .sanjiZhihuizhang
  | .battalionFull => .yijiZhihuiyuan
  | .battalionDeputy => .erjiZhihuiyuan
  | .stationFull => .sanjiZhihuiyuan
  | .stationDeputy => .sijiZhihuiyuan

@[legal_model] def art10CommanderPostRankModel : LegalModel (CommanderPost → CommanderRank) :=
  art10CommanderPostsModel.withExpected
    commanderPostRank
    "每个管理指挥职务等级唯一对应一个消防救援衔，构成 11 对 11 双射。"
    "不推定副职兼任高一职级等外部人事安排。"

/-- 第 10 条双射定理：`commanderPostRank` 是全部 11 个管理指挥职务与 11 级管理指挥衔之间的双射。 -/
theorem art10_commander_post_rank_bijection :
    (∀ p q : CommanderPost, art10CommanderPostRankModel.expected p = art10CommanderPostRankModel.expected q → p = q) ∧
    (∀ r : CommanderRank, ∃ p : CommanderPost, art10CommanderPostRankModel.expected p = r) := by
  constructor
  · intro p q h
    cases p <;> cases q <;> first | rfl | cases h
  · intro r
    cases r
    · exact ⟨.ministryHead, rfl⟩
    · exact ⟨.bureauHead, rfl⟩
    · exact ⟨.bureauDeputy, rfl⟩
    · exact ⟨.corpsFull, rfl⟩
    · exact ⟨.corpsDeputy, rfl⟩
    · exact ⟨.detachmentFull, rfl⟩
    · exact ⟨.detachmentDeputy, rfl⟩
    · exact ⟨.battalionFull, rfl⟩
    · exact ⟨.battalionDeputy, rfl⟩
    · exact ⟨.stationFull, rfl⟩
    · exact ⟨.stationDeputy, rfl⟩

/-- 第 11 条明列的消防救援专业技术三档职务。 -/
@[legal_model, legal_non_action] inductive FireTechPostTier where
  /-- 高级专业技术职务。 -/
  | senior
  /-- 中级专业技术职务。 -/
  | intermediate
  /-- 初级专业技术职务。 -/
  | junior
  deriving DecidableEq, Repr

@[legal_model] def art11FireTechPostsModel : LegalModel (List FireTechPostTier) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 11, "1"⟩ "专业技术人员按照下列职务等级编制消防救援衔：\n（一）高级专业技术职务：高级指挥长至三级指挥长；\n（二）中级专业技术职务：一级指挥长至二级指挥员；\n（三）初级专业技术职务：三级指挥长至四级指挥员。")
    "消防救援专业技术职务设高、中、初三档闭区间编制幅度，均限于第 8 条八级专业技术衔内。"
    "不含总监、副总监、助理总监。"
    [.senior, .intermediate, .junior]

@[legal_model] def art11FireTechPostMap : EnumerationMapping art11FireTechPostsModel :=
  art11FireTechPostsModel.mapAtoms
    [("高级专业技术职务", .senior),
     ("中级专业技术职务", .intermediate),
     ("初级专业技术职务", .junior)]

/-- 第 11 条专业技术职务的最低—最高闭区间。 -/
@[legal_model] def fireTechPostBand : FireTechPostTier → CommanderRank × CommanderRank
  | .senior => (.sanjiZhihuizhang, .gaojiZhihuizhang)
  | .intermediate => (.erjiZhihuiyuan, .yijiZhihuizhang)
  | .junior => (.sijiZhihuiyuan, .sanjiZhihuizhang)

@[legal_model] def inFireTechPostBand (t : FireTechPostTier) (r : CommanderRank) : Bool :=
  let (lo, hi) := fireTechPostBand t
  decide (commanderRankLevel lo ≤ commanderRankLevel r ∧ commanderRankLevel r ≤ commanderRankLevel hi)

@[legal_model] def art11FireTechBandModel : LegalModel (FireTechPostTier → CommanderRank → Bool) :=
  art11FireTechPostsModel.withExpected
    inFireTechPostBand
    "高级：三级指挥长至高级指挥长（4 级）；中级：二级指挥员至一级指挥长（5 级）；初级：四级指挥员至三级指挥长（5 级）。"
    "三档区间在三级指挥长处存在唯一三档公共交点。"

/-- 第 11 条唯一三重交点与总监层排除定理：`三级指挥长` 是唯一同时落入高、中、初全部三档专业技术职务的衔级；
总监层三衔不落入任何专业技术职务。 -/
theorem art11_unique_triple_overlap_sanji_zhihuizhang (r : CommanderRank) :
    ((∀ t : FireTechPostTier, art11FireTechBandModel.expected t r = true) ↔
      r = .sanjiZhihuizhang) ∧
    (∀ t : FireTechPostTier,
      art11FireTechBandModel.expected t .zongjian = false ∧
      art11FireTechBandModel.expected t .fuzongjian = false ∧
      art11FireTechBandModel.expected t .zhulizongjian = false) := by
  constructor
  · constructor
    · intro h
      have h1 := h .senior
      have h2 := h .intermediate
      have h3 := h .junior
      cases r <;> simp_all [art11FireTechBandModel, art11FireTechPostsModel,
        LegalModel.withExpected, LegalModel.literal, inFireTechPostBand,
        fireTechPostBand, commanderRankLevel]
    · rintro rfl t
      cases t <;> decide
  · intro t
    cases t <;> decide

/-- 第 12 条明列的消防员八级衔（供第 12 条年限编制、第 15 条初授与第 19 条晋升复用）。 -/
@[legal_model, legal_non_action] inductive FirefighterRank where
  /-- 一级消防长。 -/
  | yijiXiaofangzhang
  /-- 二级消防长。 -/
  | erjiXiaofangzhang
  /-- 三级消防长。 -/
  | sanjiXiaofangzhang
  /-- 一级消防士。 -/
  | yijiXiaofangshi
  /-- 二级消防士。 -/
  | erjiXiaofangshi
  /-- 三级消防士。 -/
  | sanjiXiaofangshi
  /-- 四级消防士。 -/
  | sijiXiaofangshi
  /-- 预备消防士。 -/
  | yubeiXiaofangshi
  deriving DecidableEq, Repr

@[legal_model] def art12FirefighterRanksModel : LegalModel (List FirefighterRank) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 12, "1"⟩ "消防员按照下列工作年限编制消防救援衔：\n（一）工作满二十四年的：一级消防长；\n（二）工作满二十年的：二级消防长；\n（三）工作满十六年的：三级消防长；\n（四）工作满十二年的：一级消防士；\n（五）工作满八年的：二级消防士；\n（六）工作满五年的：三级消防士；\n（七）工作满二年的：四级消防士；\n（八）工作二年以下的：预备消防士。")
    "第 12 条按工作年限由高至低列出八档消防员消防救援衔（满 24/20/16/12/8/5/2 年及二年以下）。"
    "第（七）项“满二年”与第（八）项“二年以下”在恰好满 2 周年处的边界张力另由下方双解释分支显性刻画。"
    [.yijiXiaofangzhang, .erjiXiaofangzhang, .sanjiXiaofangzhang,
     .yijiXiaofangshi, .erjiXiaofangshi, .sanjiXiaofangshi,
     .sijiXiaofangshi, .yubeiXiaofangshi]

@[legal_model] def art12FirefighterRankMap : EnumerationMapping art12FirefighterRanksModel :=
  art12FirefighterRanksModel.mapAtoms
    [("一级消防长", .yijiXiaofangzhang),
     ("二级消防长", .erjiXiaofangzhang),
     ("三级消防长", .sanjiXiaofangzhang),
     ("一级消防士", .yijiXiaofangshi),
     ("二级消防士", .erjiXiaofangshi),
     ("三级消防士", .sanjiXiaofangshi),
     ("四级消防士", .sijiXiaofangshi),
     ("预备消防士", .yubeiXiaofangshi)]

/-- 第 12 条精确公历周年输入：起算工作日期与考核基准日期（采用 `TimePeriod.Ymd` 精确公历周年判断）。 -/
@[legal_model] structure Art12ServiceDateInput where
  startDate : Ymd
  asOfDate : Ymd
  deriving DecidableEq, Repr

/-- 判定自 `startDate` 至 `asOfDate` 是否已满 `n` 个精确公历年（使用 `Ymd.addYearsClamped?`，零固定天数近似）。 -/
@[legal_auxiliary "基于TimePeriod.Ymd精确公历周年判定是否工作满n年"]
def reachedFullYears (startDate asOfDate : Ymd) (n : Nat) : Option Bool := do
  guard (startDate.valid && asOfDate.valid)
  guard (startDate.le asOfDate)
  let milestone ← startDate.addYearsClamped? n
  return milestone.le asOfDate

/-- 第 12 条精确公历档位结果：给出第（七）项（满二年）与第（八）项（二年以下）及其他档位的匹配结果列表。 -/
@[legal_model] structure Art12BracketResult where
  /-- 按最高满足档位给出的消防员衔（无重叠读法下唯一，重叠读法下可能并存两项）。 -/
  matchedRanks : Option (List FirefighterRank)
  deriving DecidableEq, Repr

/-- 第 12 条体系互斥读法（读法甲）：将第（八）项“二年以下”理解为不含本数（未满 2 公历年），与第（七）项“满二年”无缝互斥。 -/
@[legal_model] def art12ExclusiveBelowTwoModel : LegalModel (Art12ServiceDateInput → Art12BracketResult) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 12, "1"⟩ "消防员按照下列工作年限编制消防救援衔：\n（一）工作满二十四年的：一级消防长；\n（二）工作满二十年的：二级消防长；\n（三）工作满十六年的：三级消防长；\n（四）工作满十二年的：一级消防士；\n（五）工作满八年的：二级消防士；\n（六）工作满五年的：三级消防士；\n（七）工作满二年的：四级消防士；\n（八）工作二年以下的：预备消防士。")
    "体系互斥读法：以精确公历周年判定，未满 2 年对应预备消防士，满 2 年起依次对应四级消防士至一级消防长，每个合法日期对均命中唯一档位。"
    "避免在恰好满 2 周年当日出现同时落入四级消防士与预备消防士的重叠。"
    (fun i =>
      let res : Option (List FirefighterRank) := do
        let m24 ← reachedFullYears i.startDate i.asOfDate 24
        if m24 then return [.yijiXiaofangzhang]
        let m20 ← reachedFullYears i.startDate i.asOfDate 20
        if m20 then return [.erjiXiaofangzhang]
        let m16 ← reachedFullYears i.startDate i.asOfDate 16
        if m16 then return [.sanjiXiaofangzhang]
        let m12 ← reachedFullYears i.startDate i.asOfDate 12
        if m12 then return [.yijiXiaofangshi]
        let m8 ← reachedFullYears i.startDate i.asOfDate 8
        if m8 then return [.erjiXiaofangshi]
        let m5 ← reachedFullYears i.startDate i.asOfDate 5
        if m5 then return [.sanjiXiaofangshi]
        let m2 ← reachedFullYears i.startDate i.asOfDate 2
        if m2 then return [.sijiXiaofangshi]
        return [.yubeiXiaofangshi]
      ⟨res⟩)
    (methods := [.systematic])
    (assumptions := ["公历周年采用 Ymd.addYearsClamped? 计算，闰日 2 月 29 日在非闰年以 2 月 28 日满周年。"])
    (externalFacts := ["消防员有效工作时间起算日与核定基准日。"])

/-- 第 12 条严格字面含本数读法（读法乙）：按我国成文法通例“以下”包括本数（恰好满 2 周年当日同时满足第（七）项“满二年”与第（八）项“二年以下”）。 -/
@[legal_model] def art12LiteralInclusiveBelowTwoModel :
    LegalModel (Art12ServiceDateInput → Art12BracketResult) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_068", "2018-10-27", .ordinary 12, "1"⟩ "消防员按照下列工作年限编制消防救援衔：\n（一）工作满二十四年的：一级消防长；\n（二）工作满二十年的：二级消防长；\n（三）工作满十六年的：三级消防长；\n（四）工作满十二年的：一级消防士；\n（五）工作满八年的：二级消防士；\n（六）工作满五年的：三级消防士；\n（七）工作满二年的：四级消防士；\n（八）工作二年以下的：预备消防士。")
    "字面含本数读法：按“以下”包含本数的传统立法用语，恰好满 2 周年当日同时落入第（七）项（四级消防士）与第（八）项（预备消防士），暴露条文边界措辞重叠。"
    "待法学复核者结合实施细则定性此措辞属于立法技术瑕疵还是已由体系解释消解。"
    (fun i =>
      let res : Option (List FirefighterRank) := do
        let m24 ← reachedFullYears i.startDate i.asOfDate 24
        if m24 then return [.yijiXiaofangzhang]
        let m20 ← reachedFullYears i.startDate i.asOfDate 20
        if m20 then return [.erjiXiaofangzhang]
        let m16 ← reachedFullYears i.startDate i.asOfDate 16
        if m16 then return [.sanjiXiaofangzhang]
        let m12 ← reachedFullYears i.startDate i.asOfDate 12
        if m12 then return [.yijiXiaofangshi]
        let m8 ← reachedFullYears i.startDate i.asOfDate 8
        if m8 then return [.erjiXiaofangshi]
        let m5 ← reachedFullYears i.startDate i.asOfDate 5
        if m5 then return [.sanjiXiaofangshi]
        let m2 ← reachedFullYears i.startDate i.asOfDate 2
        let milestone2 ← i.startDate.addYearsClamped? 2
        if m2 then
          if i.asOfDate == milestone2 then
            return [.sijiXiaofangshi, .yubeiXiaofangshi]
          else
            return [.sijiXiaofangshi]
        return [.yubeiXiaofangshi]
      ⟨res⟩)
    (methods := [.literal])
    (assumptions := ["在恰好等于 2 周年对应日时保留第（七）（八）两项重叠结果。"])
    (externalFacts := ["消防员有效工作时间起算日与核定基准日。"])

/-- 第 12 条多解释候选甲（待法学复核）：体系互斥读法下在恰好满 2 周年当日是否唯一命中四级消防士。 -/
@[legal_auxiliary "第12条满二年与二年以下边界双读对照候选甲"]
def art12ExclusiveCandidate : Candidate Art12ServiceDateInput :=
  { id := "cn_04_068_art12_below_two_exclusive"
    provisionId := "cn_04_068#12"
    methods := [.systematic]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《中华人民共和国消防救援衔条例》第12条第（七）（八）项体系互斥读法"
        effectiveDate := some 20181027
        scopeNote := "将“二年以下”理解为未满二年，与“满二年”互斥。" }
    status := .unverified
    applies := fun _ => True
    holds := fun i => (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.sijiXiaofangshi] }

/-- 第 12 条多解释候选乙（待法学复核）：字面含本数读法下在恰好满 2 周年当日是否唯一命中四级消防士。 -/
@[legal_auxiliary "第12条满二年与二年以下边界双读对照候选乙"]
def art12InclusiveCandidate : Candidate Art12ServiceDateInput :=
  { id := "cn_04_068_art12_below_two_inclusive"
    provisionId := "cn_04_068#12"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《中华人民共和国消防救援衔条例》第12条第（七）（八）项字面含本数读法"
        effectiveDate := some 20181027
        scopeNote := "按“以下”含本数通例，恰好满 2 周年当日同时触发两项。" }
    status := .unverified
    applies := fun _ => True
    holds := fun i => (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.sijiXiaofangshi] }

/-- 第 12 条精确公历边界、全称精确分歧域与双读分歧定理：
1) 闰日入职 `2020-02-29` 在 `2022-02-28`（满 2 公历年截断日）两读法分歧；
2) 全称刻画两候选读法分歧的精确充要域：当且仅当日期均合法且 `asOfDate` 恰好等于 `startDate` 满 2 公历周年对应日；
3) 倒置日期或非法日期失败关闭返回 `none`。 -/
theorem art12_two_year_boundary_disagreement_and_calendar_exact :
    DisagreeOn (fun _ : Art12ServiceDateInput => True)
      art12ExclusiveCandidate.holds
      art12InclusiveCandidate.holds ∧
    (∀ i : Art12ServiceDateInput,
      ((art12ExclusiveCandidate.holds i ∧ ¬ art12InclusiveCandidate.holds i) ∨
       (¬ art12ExclusiveCandidate.holds i ∧ art12InclusiveCandidate.holds i)) ↔
        (i.startDate.valid = true ∧ i.asOfDate.valid = true ∧
         i.startDate.le i.asOfDate = true ∧
         i.startDate.addYearsClamped? 2 = some i.asOfDate)) ∧
    (art12ExclusiveBelowTwoModel.expected ⟨⟨2020, 2, 29⟩, ⟨2022, 2, 27⟩⟩).matchedRanks =
      some [.yubeiXiaofangshi] ∧
    (art12ExclusiveBelowTwoModel.expected ⟨⟨2000, 2, 29⟩, ⟨2024, 2, 29⟩⟩).matchedRanks =
      some [.yijiXiaofangzhang] ∧
    (art12ExclusiveBelowTwoModel.expected ⟨⟨2024, 3, 2⟩, ⟨2024, 3, 1⟩⟩).matchedRanks = none := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · refine ⟨⟨⟨2020, 2, 29⟩, ⟨2022, 2, 28⟩⟩, trivial, Or.inl ?_⟩
    dsimp [art12ExclusiveCandidate, art12InclusiveCandidate]
    constructor <;> decide
  · intro ⟨sd, ad⟩
    have hagree :
        sd.addYearsClamped? 2 ≠ some ad →
        art12ExclusiveBelowTwoModel.expected ⟨sd, ad⟩ =
          art12LiteralInclusiveBelowTwoModel.expected ⟨sd, ad⟩ := by
      intro hne
      dsimp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal]
      cases h24 : reachedFullYears sd ad 24 <;> simp
      cases h20 : reachedFullYears sd ad 20 <;> simp
      cases h16 : reachedFullYears sd ad 16 <;> simp
      cases h12 : reachedFullYears sd ad 12 <;> simp
      cases h8 : reachedFullYears sd ad 8 <;> simp
      cases h5 : reachedFullYears sd ad 5 <;> simp
      cases h2 : reachedFullYears sd ad 2 with
      | none => simp
      | some b2 =>
        cases hms : sd.addYearsClamped? 2 with
        | none =>
          exfalso
          simp [reachedFullYears, hms] at h2
        | some ms =>
          have hne' : ad ≠ ms := by
            intro heq
            apply hne
            rw [hms, heq]
          cases b2 <;> simp [hne']
    constructor
    · intro hdis
      have hms : sd.addYearsClamped? 2 = some ad := by
        by_cases h : sd.addYearsClamped? 2 = some ad
        · exact h
        · exfalso
          have heq := hagree h
          dsimp [art12ExclusiveCandidate, art12InclusiveCandidate] at hdis
          rw [heq] at hdis
          rcases hdis with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 h1
          · exact h1 h2
      have hsd : sd.valid = true := by
        unfold Ymd.addYearsClamped? at hms
        cases hv : sd.valid
        · simp [hv] at hms
        · rfl
      have hvalid_ad : ad.valid = true := by
        cases hadf : ad.valid
        · exfalso
          have hnone : reachedFullYears sd ad 24 = none := by
            simp [reachedFullYears, hadf, guard, Alternative.failure]
          dsimp [art12ExclusiveCandidate, art12InclusiveCandidate, art12ExclusiveBelowTwoModel,
            art12LiteralInclusiveBelowTwoModel, LegalModel.literal] at hdis
          simp [hnone] at hdis
        · rfl
      have hle : sd.le ad = true := by
        cases hltf : sd.le ad
        · exfalso
          have hnone : reachedFullYears sd ad 24 = none := by
            simp [reachedFullYears, hsd, hvalid_ad, hltf, guard, Alternative.failure]
          dsimp [art12ExclusiveCandidate, art12InclusiveCandidate, art12ExclusiveBelowTwoModel,
            art12LiteralInclusiveBelowTwoModel, LegalModel.literal] at hdis
          simp [hnone] at hdis
        · rfl
      exact ⟨hsd, hvalid_ad, hle, hms⟩
    · rintro ⟨hsd, had, hle, hms⟩
      have had_yr : ad.year = sd.year + 2 := by
        unfold Ymd.addYearsClamped? at hms
        simp [hsd] at hms
        cases hms
        rfl
      have hnot_ge : ∀ k : Nat, 2 < k → reachedFullYears sd ad k = some false := by
        intro k hk
        let mkDate : Ymd :=
          Ymd.mk (sd.year + k) sd.month (Nat.min sd.day (daysInMonth (sd.year + k) sd.month))
        have hlt : ¬ (mkDate.year < ad.year ∨
            (mkDate.year = ad.year ∧ mkDate.month < ad.month) ∨
            (mkDate.year = ad.year ∧ mkDate.month = ad.month ∧ mkDate.day < ad.day)) := by
          dsimp [mkDate]; omega
        have hneq : mkDate ≠ ad := by
          intro heq
          have : mkDate.year = ad.year := congrArg Ymd.year heq
          dsimp [mkDate] at this
          omega
        have hmkle : mkDate.le ad = false := by
          simp [Ymd.le, Ymd.lt, hlt, beq_false_of_ne hneq]
        unfold reachedFullYears
        simp [hsd, had, hle, guard, pure, Ymd.addYearsClamped?]
        exact hmkle
      have hm2 : reachedFullYears sd ad 2 = some true := by
        unfold reachedFullYears
        simp [hsd, had, hle, hms, guard, pure]
        simp [Ymd.le]
      left
      dsimp [art12ExclusiveCandidate, art12InclusiveCandidate, art12ExclusiveBelowTwoModel,
        art12LiteralInclusiveBelowTwoModel, LegalModel.literal]
      simp [hnot_ge 24 (by omega), hnot_ge 20 (by omega), hnot_ge 16 (by omega),
        hnot_ge 12 (by omega), hnot_ge 8 (by omega), hnot_ge 5 (by omega), hm2, hms]

/-- 第 12 条八档全称授衔结果规范定理：
对任意日期对 `i`，独立锁定非法或倒置日期的 `none` 失败关闭输出，以及全部八个工作年限公历周年区间
（满 24/20/16/12/8/5/2 年与未满 2 年）在体系互斥读法与字面含本数读法下的完整授衔列表；
除恰好满 2 周年对应日保留两读法差异外，其余全部七档及非 2 周年满二年区间均独立锁定两读法的具体衔级列表。 -/
theorem art12_all_eight_brackets_complete_spec (i : Art12ServiceDateInput) :
    ((i.startDate.valid = false ∨ i.asOfDate.valid = false ∨ i.startDate.le i.asOfDate = false) →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = none ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = none) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some true →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.yijiXiaofangzhang] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.yijiXiaofangzhang]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some true →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.erjiXiaofangzhang] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.erjiXiaofangzhang]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some false →
      reachedFullYears i.startDate i.asOfDate 16 = some true →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.sanjiXiaofangzhang] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.sanjiXiaofangzhang]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some false →
      reachedFullYears i.startDate i.asOfDate 16 = some false →
      reachedFullYears i.startDate i.asOfDate 12 = some true →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.yijiXiaofangshi] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.yijiXiaofangshi]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some false →
      reachedFullYears i.startDate i.asOfDate 16 = some false →
      reachedFullYears i.startDate i.asOfDate 12 = some false →
      reachedFullYears i.startDate i.asOfDate 8 = some true →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.erjiXiaofangshi] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.erjiXiaofangshi]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some false →
      reachedFullYears i.startDate i.asOfDate 16 = some false →
      reachedFullYears i.startDate i.asOfDate 12 = some false →
      reachedFullYears i.startDate i.asOfDate 8 = some false →
      reachedFullYears i.startDate i.asOfDate 5 = some true →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.sanjiXiaofangshi] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.sanjiXiaofangshi]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some false →
      reachedFullYears i.startDate i.asOfDate 16 = some false →
      reachedFullYears i.startDate i.asOfDate 12 = some false →
      reachedFullYears i.startDate i.asOfDate 8 = some false →
      reachedFullYears i.startDate i.asOfDate 5 = some false →
      reachedFullYears i.startDate i.asOfDate 2 = some true →
      i.startDate.addYearsClamped? 2 ≠ some i.asOfDate →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.sijiXiaofangshi] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.sijiXiaofangshi]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some false →
      reachedFullYears i.startDate i.asOfDate 16 = some false →
      reachedFullYears i.startDate i.asOfDate 12 = some false →
      reachedFullYears i.startDate i.asOfDate 8 = some false →
      reachedFullYears i.startDate i.asOfDate 5 = some false →
      reachedFullYears i.startDate i.asOfDate 2 = some true →
      i.startDate.addYearsClamped? 2 = some i.asOfDate →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.sijiXiaofangshi] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks =
        some [.sijiXiaofangshi, .yubeiXiaofangshi]) ∧
    (reachedFullYears i.startDate i.asOfDate 24 = some false →
      reachedFullYears i.startDate i.asOfDate 20 = some false →
      reachedFullYears i.startDate i.asOfDate 16 = some false →
      reachedFullYears i.startDate i.asOfDate 12 = some false →
      reachedFullYears i.startDate i.asOfDate 8 = some false →
      reachedFullYears i.startDate i.asOfDate 5 = some false →
      reachedFullYears i.startDate i.asOfDate 2 = some false →
      (art12ExclusiveBelowTwoModel.expected i).matchedRanks = some [.yubeiXiaofangshi] ∧
      (art12LiteralInclusiveBelowTwoModel.expected i).matchedRanks = some [.yubeiXiaofangshi]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbad
    have hnone : reachedFullYears i.startDate i.asOfDate 24 = none := by
      rcases hbad with h1 | h2 | h3
      · simp [reachedFullYears, h1, guard, Alternative.failure]
      · simp [reachedFullYears, h2, guard, Alternative.failure]
      · simp [reachedFullYears, h3, guard, Alternative.failure]
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal, hnone]
  · intro h24
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal, h24]
  · intro h24 h20
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal, h24, h20]
  · intro h24 h20 h16
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal,
      h24, h20, h16]
  · intro h24 h20 h16 h12
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal,
      h24, h20, h16, h12]
  · intro h24 h20 h16 h12 h8
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal,
      h24, h20, h16, h12, h8]
  · intro h24 h20 h16 h12 h8 h5
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal,
      h24, h20, h16, h12, h8, h5]
  · intro h24 h20 h16 h12 h8 h5 h2 hne
    have hms : ∃ ms, i.startDate.addYearsClamped? 2 = some ms := by
      unfold reachedFullYears at h2
      cases h : i.startDate.addYearsClamped? 2 with
      | none => simp [h] at h2
      | some ms => exact ⟨ms, rfl⟩
    rcases hms with ⟨ms, hms⟩
    have hne' : i.asOfDate ≠ ms := by
      intro heq; apply hne; rw [hms, heq]
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal,
      h24, h20, h16, h12, h8, h5, h2, hms, hne']
  · intro h24 h20 h16 h12 h8 h5 h2 hms
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal,
      h24, h20, h16, h12, h8, h5, h2, hms]
  · intro h24 h20 h16 h12 h8 h5 h2
    have hms : ∃ ms, i.startDate.addYearsClamped? 2 = some ms := by
      unfold reachedFullYears at h2
      cases h : i.startDate.addYearsClamped? 2 with
      | none => simp [h] at h2
      | some ms => exact ⟨ms, rfl⟩
    rcases hms with ⟨ms, hms⟩
    simp [art12ExclusiveBelowTwoModel, art12LiteralInclusiveBelowTwoModel, LegalModel.literal,
      h24, h20, h16, h12, h8, h5, h2, hms]

/-- 第 12 条第（四）（五）（六）项 8 周年与 12 周年实测边界对照（2018-11-01 起算，两读法一致）：
2026-10-31（满五未满八）得三级消防士，2026-11-01（满八未满十二）得二级消防士，2030-11-01（满十二未满十六）得一级消防士。 -/
theorem art12_eight_and_twelve_year_boundaries_both_readings :
    (art12ExclusiveBelowTwoModel.expected ⟨⟨2018, 11, 1⟩, ⟨2026, 10, 31⟩⟩).matchedRanks =
      some [.sanjiXiaofangshi] ∧
    (art12LiteralInclusiveBelowTwoModel.expected ⟨⟨2018, 11, 1⟩, ⟨2026, 10, 31⟩⟩).matchedRanks =
      some [.sanjiXiaofangshi] ∧
    (art12ExclusiveBelowTwoModel.expected ⟨⟨2018, 11, 1⟩, ⟨2026, 11, 1⟩⟩).matchedRanks =
      some [.erjiXiaofangshi] ∧
    (art12LiteralInclusiveBelowTwoModel.expected ⟨⟨2018, 11, 1⟩, ⟨2026, 11, 1⟩⟩).matchedRanks =
      some [.erjiXiaofangshi] ∧
    (art12ExclusiveBelowTwoModel.expected ⟨⟨2018, 11, 1⟩, ⟨2030, 11, 1⟩⟩).matchedRanks =
      some [.yijiXiaofangshi] ∧
    (art12LiteralInclusiveBelowTwoModel.expected ⟨⟨2018, 11, 1⟩, ⟨2030, 11, 1⟩⟩).matchedRanks =
      some [.yijiXiaofangshi] := by
  decide

end CnLaw.Semantics.Administrative.MilitaryFireCustomsRanks.FireRescueGradesAndPosts
