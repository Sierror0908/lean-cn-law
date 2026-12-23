import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 《中华人民共和国国防教育法》总则与学校国防教育全章建模（第 1–11、13–19 条）

- 正式法名：《中华人民共和国国防教育法》（`cn_04_038`）
- 版本与施行日：2024 年 9 月 13 日第十四届全国人民代表大会常务委员会第十一次会议修订通过，
  自 2024 年 9 月 21 日起施行（edition: `"2024-09-21"`）
- 本模块覆盖条款：第 1、2、3、4、5、6、7、8、9、10、11、13、14、15、16、17、18、19 条（共 18 条；
  第 12 条全民国防教育日已由既有模块 `CnLaw.Semantics.Administrative.DefenseEducation.BasesAndLiability` 建模并登记，本模块不重复登记）

## 阅读导航
1. **总则与领导管理体制（第 1–11 条）**：立法目的与三部上位法依据、全体公民六维国防教育内容、指导思想与四项目标、
   集中统一分工负责军地协同领导体制、中央与县级以上地方分级主管及军地协同（与第 31 条设区的市级以上基地命名门槛区分）、
   方针与“三结合”原则、中国公民权利义务双重属性与各类组织开展义务、七类专项主管部门与群团组织职责、
   解放军与武警按中央军委有关规定开展、有益于国防教育的社会活动鼓励、突出贡献表彰奖励。
2. **学校国防教育与学生军事训练（第 13–19 条）**：教育行政部门定期考核与学校工作教学计划、小学与初中强制课程融入及少年军校/校外辅导员许可、
   高中阶段学校（专门内容+军事训练）与普通高等学校（单设国防教育课程+学科建设+军事训练）学段分层、
   学校国防教育与兵役宣传结合、学生军事训练强制主体限定（仅高校与高中，排除小学初中）、
   全国三方/地方县级以上两级军训管理体制及国务院教育行政部门与中央军委机关有关部门共同制定学生军事训练大纲。

## 共用计算口径与边界
- 外部事实均采用 `CnLaw.Organization.FactStatus` 三值强克林逻辑，缺证保持 `.undetermined`，绝不静默塌缩为否定。
- 所有公开规则均证明全称成立与全称否定双向充要定理，锁定全部输入参数与输出字段。
- “突出贡献”“有益于国防教育”“定期考核”具体频次及学生军训安全保障细则由国务院教育行政部门和中央军委机关有关部门配套规定核定。
-/

namespace CnLaw.Semantics.Administrative.NationalDefenseEducationFull.GeneralAndSchoolEducation

open CnLaw CnLaw.LawSource CnLaw.Organization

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

/-! ## 第 1 条：立法目的与三部上位法依据 -/

/-- 第 1 条明列的三部制定依据上位法。 -/
@[legal_model, legal_non_action] inductive Art1ParentLaw where
  | constitution
  | nationalDefenseLaw
  | educationLaw
  deriving DecidableEq, Repr

/-- 第 1 条三部上位法全集。 -/
@[legal_model] def art1ParentLawsScope : LegalModel (List Art1ParentLaw) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 1, "1"⟩, "为了普及和加强国防教育，发扬爱国主义精神，促进国防建设和社会主义精神文明建设，根据宪法和《中华人民共和国国防法》、《中华人民共和国教育法》，制定本法。"⟩
    "第 1 条明确本法依据宪法、《中华人民共和国国防法》和《中华人民共和国教育法》制定，旨在普及加强国防教育、发扬爱国主义精神及促进国防和精神文明建设。"
    "仅刻画立法依据与宗旨一致性，不替代下位实施细则。"
    [.constitution, .nationalDefenseLaw, .educationLaw]

/-- 第 1 条上位法词项映射。 -/
@[legal_model] def art1ParentLawsMapping : LegalModel.EnumerationMapping art1ParentLawsScope :=
  art1ParentLawsScope.mapAtoms
    [("宪法", .constitution),
     ("《中华人民共和国国防法》", .nationalDefenseLaw),
     ("《中华人民共和国教育法》", .educationLaw)]

/-- 判定国防教育实施措施是否符合第 1 条上位法依据与立法目的。 -/
@[legal_model] def art1MeasureAligned
    (parentLaw : Art1ParentLaw)
    (conformsToParentLaw servesLegislativeAim : FactStatus) : FactStatus :=
  match parentLaw with
  | .constitution | .nationalDefenseLaw | .educationLaw =>
    FactStatus.and conformsToParentLaw servesLegislativeAim

/-- 第 1 条模型绑定。 -/
@[legal_model] def art1MeasureAlignedModel :
    LegalModel (Art1ParentLaw → FactStatus → FactStatus → FactStatus) :=
  art1ParentLawsScope.withExpected art1MeasureAligned
    "国防教育相关规定或措施须同时符合三部上位法依据并服务于第 1 条立法宗旨。"
    "具体合法性审查权限依《立法法》执行。"

/-- 第 1 条全称三态刻画。 -/
theorem art1_measure_aligned_iff (law : Art1ParentLaw) (c s : FactStatus) :
    (art1MeasureAligned law c s = .established ↔ c = .established ∧ s = .established) ∧
    (art1MeasureAligned law c s = .negated ↔ c = .negated ∨ s = .negated) := by
  cases law <;> simp [art1MeasureAligned, fs_and_est, fs_and_neg]

/-! ## 第 2 条：国防教育核心、目的与六大内容维度 -/

/-- 第 2 条第 1 款明列的六大国防教育内容维度。 -/
@[legal_model, legal_non_action] inductive Art2ContentDimension where
  | theory
  | knowledge
  | skills
  | scienceAndTech
  | law
  | psychology
  deriving DecidableEq, Repr

/-- 第 2 条六大内容维度全集。 -/
@[legal_model] def art2DimensionsScope : LegalModel (List Art2ContentDimension) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 2, "1"⟩, "国家在全体公民中开展以爱国主义为核心，以履行国防义务为目的，与国防和军队建设有关的理论、知识、技能以及科技、法律、心理等方面的国防教育。"⟩
    "第 2 条明列理论、知识、技能、科技、法律、心理六大内容维度，并以爱国主义为核心、以履行国防义务为目的在全体公民中开展。"
    "具体不同群体的教育内容深浅由第 6 条分类实施原则及第 33 条大纲细化。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 2, "2"⟩, "国防教育是建设和巩固国防的基础，是增强民族凝聚力、提高全民素质的重要途径。"⟩
        "第 2 条第 2 款确立国防教育的基础地位与全民素质功能。"])
    [.theory, .knowledge, .skills, .scienceAndTech, .law, .psychology]

/-- 第 2 条内容维度词项映射。 -/
@[legal_model] def art2DimensionsMapping : LegalModel.EnumerationMapping art2DimensionsScope :=
  art2DimensionsScope.mapAtoms
    [("理论", .theory),
     ("知识", .knowledge),
     ("技能", .skills),
     ("科技", .scienceAndTech),
     ("法律", .law),
     ("心理", .psychology)]

/-- 判定国防教育活动是否符合第 2 条爱国主义核心、履行国防义务目的及国防军队建设关联要件。 -/
@[legal_model] def art2ProgramQualifies
    (dim : Art2ContentDimension)
    (centeredOnPatriotism
     aimedAtDefenseObligation
     relatedToDefenseAndMilitary : FactStatus) : FactStatus :=
  match dim with
  | .theory | .knowledge | .skills | .scienceAndTech | .law | .psychology =>
    FactStatus.and centeredOnPatriotism
      (FactStatus.and aimedAtDefenseObligation relatedToDefenseAndMilitary)

/-- 第 2 条模型绑定。 -/
@[legal_model] def art2ProgramQualifiesModel :
    LegalModel (Art2ContentDimension → FactStatus → FactStatus → FactStatus → FactStatus) :=
  art2DimensionsScope.withExpected art2ProgramQualifies
    "凡属法定六大维度的国防教育活动，须同时满足以爱国主义为核心、以履行国防义务为目的且与国防和军队建设有关。"
    "不排斥结合“等方面”纳入其他与国防军队建设相关的教育内容。"

/-- 第 2 条全称三态刻画。 -/
theorem art2_program_qualifies_iff (d : Art2ContentDimension) (p o r : FactStatus) :
    (art2ProgramQualifies d p o r = .established ↔
      p = .established ∧ o = .established ∧ r = .established) ∧
    (art2ProgramQualifies d p o r = .negated ↔
      p = .negated ∨ o = .negated ∨ r = .negated) := by
  cases d <;> simp [art2ProgramQualifies, fs_and_est, fs_and_neg]

/-! ## 第 3 条：指导思想、国家安全观与公民四项目标 -/

/-- 判定国防教育开展是否全面贯彻第 3 条四项指导原则要件。 -/
@[legal_model] def art3GuidanceCompliant
    (followsGuidingIdeology
     upholdsHolisticNationalSecurity
     practicesCoreSocialistValues
     forgesChineseNationCommunity : FactStatus) : FactStatus :=
  FactStatus.and followsGuidingIdeology
    (FactStatus.and upholdsHolisticNationalSecurity
      (FactStatus.and practicesCoreSocialistValues forgesChineseNationCommunity))

/-- 第 3 条模型绑定。 -/
@[legal_model] def art3GuidanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 3, "1"⟩, "国防教育坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导，坚持总体国家安全观，培育和践行社会主义核心价值观，铸牢中华民族共同体意识，使全体公民增强国防观念、强化忧患意识、掌握国防知识、提高国防技能，依法履行国防义务。"⟩
    "国防教育工作须同时贯彻法定指导思想、总体国家安全观、社会主义核心价值观与铸牢中华民族共同体意识。"
    "公民增强国防观念等四项目标的达成评估由具体考核机制核定。"
    art3GuidanceCompliant

/-- 第 3 条全称三态刻画。 -/
theorem art3_guidance_iff (g s v c : FactStatus) :
    (art3GuidanceCompliant g s v c = .established ↔
      g = .established ∧ s = .established ∧ v = .established ∧ c = .established) ∧
    (art3GuidanceCompliant g s v c = .negated ↔
      g = .negated ∨ s = .negated ∨ v = .negated ∨ c = .negated) := by
  simp [art3GuidanceCompliant, fs_and_est, fs_and_neg]

/-! ## 第 4 条：国防教育领导体制 -/

/-- 判定国防教育领导体制是否齐备第 4 条四项结构要件（党的领导、集中统一、分工负责、军地协同）。 -/
@[legal_model] def art4LeadershipSystemCompliant
    (partyLeadership
     centralizedUnified
     dividedResponsibility
     civilMilitaryCoordination : FactStatus) : FactStatus :=
  FactStatus.and partyLeadership
    (FactStatus.and centralizedUnified
      (FactStatus.and dividedResponsibility civilMilitaryCoordination))

/-- 第 4 条模型绑定。 -/
@[legal_model] def art4LeadershipSystemModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 4, "1"⟩, "坚持中国共产党对国防教育工作的领导，建立集中统一、分工负责、军地协同的国防教育领导体制。"⟩
    "国防教育领导体制须同时坚持党的领导并满足集中统一、分工负责、军地协同三项机制特征。"
    "具体机构职权划分详见第 5 条。"
    art4LeadershipSystemCompliant

/-- 第 4 条全称三态刻画。 -/
theorem art4_leadership_system_iff (p u d c : FactStatus) :
    (art4LeadershipSystemCompliant p u d c = .established ↔
      p = .established ∧ u = .established ∧ d = .established ∧ c = .established) ∧
    (art4LeadershipSystemCompliant p u d c = .negated ↔
      p = .negated ∨ u = .negated ∨ d = .negated ∨ c = .negated) := by
  simp [art4LeadershipSystemCompliant, fs_and_est, fs_and_neg]

/-! ## 第 5 条：中央与县级以上地方分级主管与军地协同职责 -/

/-- 第 5 条区分的各级主管、有关部门与军事协同机关（含乡镇级对照组以验证县级以上门槛）。 -/
@[legal_model, legal_non_action] inductive Art5GovernanceOrgan where
  /-- 第 1 款：中央全民国防教育主管部门。 -/
  | centralDefenseEduDept
  /-- 第 1 款：中央国家机关各部门。 -/
  | centralStateOrganDept
  /-- 第 1 款：中央军事委员会机关有关部门。 -/
  | cmcOrganRelatedDept
  /-- 第 2 款：县级以上地方全民国防教育主管部门。 -/
  | localCountyAndAboveDefenseEduDept
  /-- 第 2 款：县级以上地方其他有关部门。 -/
  | localOtherRelatedDept
  /-- 第 2 款：驻地军事机关。 -/
  | stationedMilitaryOrgan
  /-- 范围外对照组：乡镇级机关（不具有第 5 条第 2 款县级以上主管职责）。 -/
  | belowCountyLevelOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 5 条第 2 款“县级以上”主管门槛的越界对照组，非本条明列主管机关"]
  Art5GovernanceOrgan.belowCountyLevelOrgan

/-- 第 5 条明列六类主体全集。 -/
@[legal_model] def art5OrgansScope : LegalModel (List Art5GovernanceOrgan) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 5, "1"⟩, "中央全民国防教育主管部门负责全国国防教育工作的指导、监督和统筹协调。中央国家机关各部门在各自的职责范围内负责国防教育工作。中央军事委员会机关有关部门按照职责分工，协同中央全民国防教育主管部门开展国防教育。"⟩
    "第 5 条两款将指导、监督和统筹协调职责赋予中央及县级以上地方全民国防教育主管部门，将职责范围内开展职责赋予中央与地方有关部门，将协同开展职责赋予中央军委机关有关部门和驻地军事机关。"
    "乡镇级机关不具有第 5 条第 2 款县级以上指导监督统筹协调权限。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 5, "2"⟩, "县级以上地方全民国防教育主管部门负责本行政区域内国防教育工作的指导、监督和统筹协调；其他有关部门在规定的职责范围内开展国防教育工作。驻地军事机关协同地方全民国防教育主管部门开展国防教育。"⟩
        "第 5 条第 2 款确立县级以上地方主管门槛及驻地军事机关协同机制。"])
    [.centralDefenseEduDept, .centralStateOrganDept, .cmcOrganRelatedDept,
     .localCountyAndAboveDefenseEduDept, .localOtherRelatedDept, .stationedMilitaryOrgan]

/-- 第 5 条机关词项映射。 -/
@[legal_model] def art5OrgansMapping : LegalModel.EnumerationMapping art5OrgansScope :=
  art5OrgansScope.mapAtoms
    [("中央全民国防教育主管部门", .centralDefenseEduDept),
     ("中央国家机关各部门", .centralStateOrganDept),
     ("中央军事委员会机关有关部门", .cmcOrganRelatedDept),
     ("县级以上地方全民国防教育主管部门", .localCountyAndAboveDefenseEduDept),
     ("其他有关部门", .localOtherRelatedDept),
     ("驻地军事机关", .stationedMilitaryOrgan)]

/-- 第 5 条输出：全国或本行政区域指导监督统筹协调、职责范围内开展与军地协同开展三项职能。 -/
@[legal_model] structure Art5CompetenceResult where
  guideSuperviseCoordinate : FactStatus
  conductWithinRemit : FactStatus
  militaryCoordinationDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 5 条判定各机关在法定管辖或职责范围内的具体分工。 -/
@[legal_model] def art5EvaluateCompetence
    (organ : Art5GovernanceOrgan)
    (withinJurisdictionOrRemit : FactStatus) : Art5CompetenceResult :=
  match organ with
  | .centralDefenseEduDept | .localCountyAndAboveDefenseEduDept =>
    ⟨withinJurisdictionOrRemit, .negated, .negated⟩
  | .centralStateOrganDept | .localOtherRelatedDept =>
    ⟨.negated, withinJurisdictionOrRemit, .negated⟩
  | .cmcOrganRelatedDept | .stationedMilitaryOrgan =>
    ⟨.negated, .negated, withinJurisdictionOrRemit⟩
  | .belowCountyLevelOrgan =>
    ⟨.negated, .negated, .negated⟩

/-- 第 5 条模型绑定。 -/
@[legal_model] def art5CompetenceModel :
    LegalModel (Art5GovernanceOrgan → FactStatus → Art5CompetenceResult) :=
  art5OrgansScope.withExpected art5EvaluateCompetence
    "中央及县级以上地方全民国防教育主管部门专责指导、监督和统筹协调；相关部门在职责范围内开展；军事机关负责协同；乡镇级不具有本条主管职能。"
    "对照第 31 条国防教育基地命名须设区的市级以上，第 5 条一般指导协调门槛为县级以上。"

/-- 第 5 条全称三输出三态刻画。 -/
theorem art5_competence_iff (o : Art5GovernanceOrgan) (w : FactStatus) :
    ((art5EvaluateCompetence o w).guideSuperviseCoordinate = .established ↔
      (o = .centralDefenseEduDept ∨ o = .localCountyAndAboveDefenseEduDept) ∧ w = .established) ∧
    ((art5EvaluateCompetence o w).guideSuperviseCoordinate = .negated ↔
      (o ≠ .centralDefenseEduDept ∧ o ≠ .localCountyAndAboveDefenseEduDept) ∨ w = .negated) ∧
    ((art5EvaluateCompetence o w).conductWithinRemit = .established ↔
      (o = .centralStateOrganDept ∨ o = .localOtherRelatedDept) ∧ w = .established) ∧
    ((art5EvaluateCompetence o w).conductWithinRemit = .negated ↔
      (o ≠ .centralStateOrganDept ∧ o ≠ .localOtherRelatedDept) ∨ w = .negated) ∧
    ((art5EvaluateCompetence o w).militaryCoordinationDuty = .established ↔
      (o = .cmcOrganRelatedDept ∨ o = .stationedMilitaryOrgan) ∧ w = .established) ∧
    ((art5EvaluateCompetence o w).militaryCoordinationDuty = .negated ↔
      (o ≠ .cmcOrganRelatedDept ∧ o ≠ .stationedMilitaryOrgan) ∨ w = .negated) := by
  cases o <;> simp [art5EvaluateCompetence]

/-! ## 第 6 条：国防教育方针、三结合原则与分类组织实施 -/

/-- 判定国防教育实施方案是否符合第 6 条方针、“三结合”原则及分类组织实施要求。 -/
@[legal_model] def art6ImplementationCompliant
    (followsPolicy
     combinesRegularAndConcentrated
     combinesUniversalAndFocused
     combinesTheoryAndAction
     tailoredByTargetGroup : FactStatus) : FactStatus :=
  FactStatus.and followsPolicy
    (FactStatus.and combinesRegularAndConcentrated
      (FactStatus.and combinesUniversalAndFocused
        (FactStatus.and combinesTheoryAndAction tailoredByTargetGroup)))

/-- 第 6 条模型绑定。 -/
@[legal_model] def art6ImplementationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 6, "1"⟩, "国防教育贯彻全民参与、长期坚持、讲求实效的方针，实行经常教育与集中教育相结合、普及教育与重点教育相结合、理论教育与行为教育相结合的原则，针对不同对象确定相应的教育内容分类组织实施。"⟩
    "国防教育组织实施须同时遵循三项方针、三结合原则并针对不同对象分类确定教育内容。"
    "具体分类对象（学校、国家机关、企事业单位、民兵预备役、基层群众等）由第二、三章细化。"
    art6ImplementationCompliant

/-- 第 6 条全称三态刻画。 -/
theorem art6_implementation_iff (p c1 c2 c3 t : FactStatus) :
    (art6ImplementationCompliant p c1 c2 c3 t = .established ↔
      p = .established ∧ c1 = .established ∧ c2 = .established ∧
      c3 = .established ∧ t = .established) ∧
    (art6ImplementationCompliant p c1 c2 c3 t = .negated ↔
      p = .negated ∨ c1 = .negated ∨ c2 = .negated ∨
      c3 = .negated ∨ t = .negated) := by
  simp [art6ImplementationCompliant, fs_and_est, fs_and_neg]

/-! ## 第 7 条：公民接受国防教育的权利与义务及各类组织开展义务 -/

/-- 第 7 条第 3 款明列的应当组织开展国防教育的七类组织主体。 -/
@[legal_model, legal_non_action] inductive Art7OrgSubject where
  | stateOrgan
  | armedForces
  | politicalParty
  | peoplesOrganization
  | enterpriseOrInstitution
  | socialOrganization
  | otherOrganization
  deriving DecidableEq, Repr

/-- 第 7 条第 3 款组织主体全集。 -/
@[legal_model] def art7OrgsScope : LegalModel (List Art7OrgSubject) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 7, "3"⟩, "一切国家机关和武装力量、各政党和各人民团体、企业事业组织、社会组织和其他组织，都应当组织本地区、本部门、本单位开展国防教育。"⟩
    "第 7 条第 3 款将组织本地区、本部门、本单位开展国防教育的强制义务赋予七类组织主体。"
    "拒不开展国防教育活动的法律责任见既有模块第 36 条。"
    [.stateOrgan, .armedForces, .politicalParty, .peoplesOrganization,
     .enterpriseOrInstitution, .socialOrganization, .otherOrganization]

/-- 第 7 条组织主体词项映射。 -/
@[legal_model] def art7OrgsMapping : LegalModel.EnumerationMapping art7OrgsScope :=
  art7OrgsScope.mapAtoms
    [("国家机关", .stateOrgan),
     ("武装力量", .armedForces),
     ("政党", .politicalParty),
     ("人民团体", .peoplesOrganization),
     ("企业事业组织", .enterpriseOrInstitution),
     ("社会组织", .socialOrganization),
     ("其他组织", .otherOrganization)]

/-- 第 7 条第 3 款的“武装力量”复用宪法第 29 条已登记组织类别。 -/
@[legal_model, legal_organization_use] def art7OrgsRefs :
    OrganizationReferences art7OrgsMapping :=
  art7OrgsMapping.orgRefs fun
    | .armedForces => some (.organizationType Constitution.StateInstitutions.armedForcesType)
    | _ => none

/-- 第 7 条输出：公民接受国防教育的权利、义务（第 1 款）及组织开展国防教育义务（第 3 款）。 -/
@[legal_model] structure Art7RightsAndDutiesResult where
  citizenRightToReceive : FactStatus
  citizenDutyToReceive : FactStatus
  orgDutyToOrganize : FactStatus
  deriving DecidableEq, Repr

/-- 依第 7 条三款判定中国公民的权利义务双重属性与七类组织的开展义务。 -/
@[legal_model] def art7EvaluateRightsAndDuties
    (isPrcCitizen : FactStatus)
    (org : Art7OrgSubject)
    (orgExistsAndWithinScope : FactStatus) : Art7RightsAndDutiesResult :=
  match org with
  | .stateOrgan | .armedForces | .politicalParty | .peoplesOrganization
  | .enterpriseOrInstitution | .socialOrganization | .otherOrganization =>
    { citizenRightToReceive := isPrcCitizen
      citizenDutyToReceive := isPrcCitizen
      orgDutyToOrganize := orgExistsAndWithinScope }

/-- 第 7 条三款模型绑定。 -/
@[legal_model] def art7RightsAndDutiesModel :
    LegalModel (FactStatus → Art7OrgSubject → FactStatus → Art7RightsAndDutiesResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 7, "1"⟩, "中华人民共和国公民都有接受国防教育的权利和义务。"⟩
    "中华人民共和国公民同时享有接受国防教育的权利并负有接受国防教育的义务（非中国公民返回否定）；七类组织主体均负有组织本地区、本部门、本单位开展国防教育的义务。"
    "第 7 条第 2 款宣示普及和加强国防教育是全社会的共同责任。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 7, "2"⟩, "普及和加强国防教育是全社会的共同责任。"⟩
        "第 7 条第 2 款规定全社会共同责任。",
      art7OrgsScope.asRelatedSupport "第 7 条第 3 款明列七类组织主体开展义务。"])
    art7EvaluateRightsAndDuties

/-- 第 7 条全称三输出三态刻画。 -/
theorem art7_rights_and_duties_iff (c : FactStatus) (o : Art7OrgSubject) (s : FactStatus) :
    ((art7EvaluateRightsAndDuties c o s).citizenRightToReceive = .established ↔ c = .established) ∧
    ((art7EvaluateRightsAndDuties c o s).citizenRightToReceive = .negated ↔ c = .negated) ∧
    ((art7EvaluateRightsAndDuties c o s).citizenDutyToReceive = .established ↔ c = .established) ∧
    ((art7EvaluateRightsAndDuties c o s).citizenDutyToReceive = .negated ↔ c = .negated) ∧
    ((art7EvaluateRightsAndDuties c o s).orgDutyToOrganize = .established ↔ s = .established) ∧
    ((art7EvaluateRightsAndDuties c o s).orgDutyToOrganize = .negated ↔ s = .negated) := by
  cases o <;> simp [art7EvaluateRightsAndDuties]

/-! ## 第 8 条：七类专项工作主管部门与群团组织职责分工 -/

/-- 第 8 条第 1、2 款明列的专项工作主管部门与群团组织类别。 -/
@[legal_model, legal_non_action] inductive Art8SectorOrMassOrg where
  | defenseMobilizationDept
  | conscriptionDept
  | veteransAffairsDept
  | defenseSciTechIndustryDept
  | borderCoastalDefenseDept
  | civilAirDefenseDept
  | defenseTransportDept
  | tradeUnion
  | communistYouthLeague
  | womensFederation
  | otherMassOrg
  deriving DecidableEq, Repr

/-- 第 8 条专项主管部门与群团组织全集。 -/
@[legal_model] def art8ActorsScope : LegalModel (List Art8SectorOrMassOrg) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 8, "1"⟩, "国防动员、兵役、退役军人事务、国防科研生产、边防海防、人民防空、国防交通等工作的主管部门，依照本法和有关法律、法规的规定，开展国防教育。"⟩
    "第 8 条第 1 款明列七类涉国防专项工作主管部门依法开展国防教育，第 2 款要求工会、共青团、妇联和其他群团组织在各自工作范围内开展国防教育。"
    "两款分轨：专项部门依据本法及有关法律法规开展，群团组织在各自工作范围内开展。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 8, "2"⟩, "工会、共产主义青年团、妇女联合会和其他群团组织，应当在各自的工作范围内开展国防教育。"⟩
        "第 8 条第 2 款规定群团组织在各自工作范围内开展国防教育。"])
    [.defenseMobilizationDept, .conscriptionDept, .veteransAffairsDept,
     .defenseSciTechIndustryDept, .borderCoastalDefenseDept, .civilAirDefenseDept,
     .defenseTransportDept, .tradeUnion, .communistYouthLeague, .womensFederation, .otherMassOrg]

/-- 第 8 条主体词项映射。 -/
@[legal_model] def art8ActorsMapping : LegalModel.EnumerationMapping art8ActorsScope :=
  art8ActorsScope.mapAtoms
    [("国防动员", .defenseMobilizationDept),
     ("兵役", .conscriptionDept),
     ("退役军人事务", .veteransAffairsDept),
     ("国防科研生产", .defenseSciTechIndustryDept),
     ("边防海防", .borderCoastalDefenseDept),
     ("人民防空", .civilAirDefenseDept),
     ("国防交通", .defenseTransportDept),
     ("工会", .tradeUnion),
     ("共产主义青年团", .communistYouthLeague),
     ("妇女联合会", .womensFederation),
     ("其他群团组织", .otherMassOrg)]

/-- 第 8 条输出：涉国防专项部门依法开展义务与群团组织工作范围内开展义务。 -/
@[legal_model] structure Art8DutyResult where
  specializedDeptStatutoryDuty : FactStatus
  massOrgWorkScopeDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 8 条两款判定主体适用的开展轨道。 -/
@[legal_model] def art8EvaluateDuty
    (actor : Art8SectorOrMassOrg) (withinStatutoryOrWorkScope : FactStatus) : Art8DutyResult :=
  match actor with
  | .defenseMobilizationDept | .conscriptionDept | .veteransAffairsDept
  | .defenseSciTechIndustryDept | .borderCoastalDefenseDept
  | .civilAirDefenseDept | .defenseTransportDept =>
    ⟨withinStatutoryOrWorkScope, .negated⟩
  | .tradeUnion | .communistYouthLeague | .womensFederation | .otherMassOrg =>
    ⟨.negated, withinStatutoryOrWorkScope⟩

/-- 第 8 条模型绑定。 -/
@[legal_model] def art8DutyModel :
    LegalModel (Art8SectorOrMassOrg → FactStatus → Art8DutyResult) :=
  art8ActorsScope.withExpected art8EvaluateDuty
    "七类专项主管部门归属第 1 款依法开展轨道；四类群团组织归属第 2 款各自工作范围开展轨道，两轨按主体严格分流。"
    "具体专项领域法律法规（兵役法、国防动员法、人民防空法等）依第 1 款转致适用。"

/-- 第 8 条全称双输出三态刻画。 -/
theorem art8_duty_iff (a : Art8SectorOrMassOrg) (w : FactStatus) :
    ((art8EvaluateDuty a w).specializedDeptStatutoryDuty = .established ↔
      (a ≠ .tradeUnion ∧ a ≠ .communistYouthLeague ∧ a ≠ .womensFederation ∧ a ≠ .otherMassOrg) ∧
      w = .established) ∧
    ((art8EvaluateDuty a w).specializedDeptStatutoryDuty = .negated ↔
      (a = .tradeUnion ∨ a = .communistYouthLeague ∨ a = .womensFederation ∨ a = .otherMassOrg) ∨
      w = .negated) ∧
    ((art8EvaluateDuty a w).massOrgWorkScopeDuty = .established ↔
      (a = .tradeUnion ∨ a = .communistYouthLeague ∨ a = .womensFederation ∨ a = .otherMassOrg) ∧
      w = .established) ∧
    ((art8EvaluateDuty a w).massOrgWorkScopeDuty = .negated ↔
      (a ≠ .tradeUnion ∧ a ≠ .communistYouthLeague ∧ a ≠ .womensFederation ∧ a ≠ .otherMassOrg) ∨
      w = .negated) := by
  cases a <;> simp [art8EvaluateDuty]

/-! ## 第 9 条：解放军与武警部队按中央军委有关规定开展国防教育 -/

/-- 第 9 条明列的两支武装力量序列。 -/
@[legal_model, legal_non_action] inductive Art9ArmedForce where
  | pla
  | peoplesArmedPolice
  /-- 范围外对照组：地方非武装力量单位（不适用中央军委内部专属规定轨道）。 -/
  | civilianEntity
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 9 条专属中央军委规定轨道主体边界的对照组，非第 9 条明列武装力量"]
  Art9ArmedForce.civilianEntity

/-- 第 9 条武装力量全集。 -/
@[legal_model] def art9ForcesScope : LegalModel (List Art9ArmedForce) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 9, "1"⟩, "中国人民解放军、中国人民武装警察部队按照中央军事委员会的有关规定开展国防教育。"⟩
    "中国人民解放军与中国人民武装警察部队按中央军事委员会有关规定开展国防教育；非两支武装力量主体不适用本条专属军委轨道。"
    "军队内部国防教育具体内容与实施细则由中央军委规定。"
    [.pla, .peoplesArmedPolice]

/-- 第 9 条武装力量词项映射。 -/
@[legal_model] def art9ForcesMapping : LegalModel.EnumerationMapping art9ForcesScope :=
  art9ForcesScope.mapAtoms
    [("中国人民解放军", .pla),
     ("中国人民武装警察部队", .peoplesArmedPolice)]

/-- 第 9 条的“中国人民解放军”复用宪法序言已登记组织身份；武警部队保留原映射。 -/
@[legal_model, legal_organization_use] def art9ForcesOrgRefs :
    OrganizationReferences art9ForcesMapping :=
  art9ForcesMapping.orgRefs fun
    | .pla => some (.organization Constitution.StateInstitutions.peoplesLiberationArmyId)
    | _ => none

/-- 判定主体是否适用第 9 条中央军委有关规定轨道。 -/
@[legal_model] def art9GovernedByCmcRegulations
    (force : Art9ArmedForce) (followsCmcProvisions : FactStatus) : FactStatus :=
  match force with
  | .pla | .peoplesArmedPolice => followsCmcProvisions
  | .civilianEntity => .negated

/-- 第 9 条模型绑定。 -/
@[legal_model] def art9CmcRegulationsModel :
    LegalModel (Art9ArmedForce → FactStatus → FactStatus) :=
  art9ForcesScope.withExpected art9GovernedByCmcRegulations
    "解放军与武警部队开展国防教育须遵循中央军事委员会有关规定；非军警民用主体返回否定。"
    "解放军和武警部队协助地方有组织国防教育及军营开放另见第 35 条。"

/-- 第 9 条全称三态刻画。 -/
theorem art9_cmc_regulations_iff (f : Art9ArmedForce) (p : FactStatus) :
    (art9GovernedByCmcRegulations f p = .established ↔ f ≠ .civilianEntity ∧ p = .established) ∧
    (art9GovernedByCmcRegulations f p = .negated ↔ f = .civilianEntity ∨ p = .negated) := by
  cases f <;> simp [art9GovernedByCmcRegulations]

/-! ## 第 10 条：国家支持、鼓励社会组织和个人开展有益于国防教育的活动 -/

/-- 判定社会组织或个人活动是否受第 10 条国家支持、鼓励（须具备“有益于国防教育”实质要件）。 -/
@[legal_model] def art10SocialActivityEncouraged
    (isSocialOrgOrIndividual beneficialToDefenseEducation : FactStatus) : FactStatus :=
  FactStatus.and isSocialOrgOrIndividual beneficialToDefenseEducation

/-- 第 10 条模型绑定。 -/
@[legal_model] def art10SocialActivityModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 10, "1"⟩, "国家支持、鼓励社会组织和个人开展有益于国防教育的活动。"⟩
    "社会组织和个人开展的活动须同时满足主体适格且实质有益于国防教育，方受国家支持和鼓励。"
    "盗用国防教育名义骗取钱财等非有益违法行为依既有模块第 39 条处理。"
    art10SocialActivityEncouraged

/-- 第 10 条全称三态刻画。 -/
theorem art10_social_activity_iff (s b : FactStatus) :
    (art10SocialActivityEncouraged s b = .established ↔ s = .established ∧ b = .established) ∧
    (art10SocialActivityEncouraged s b = .negated ↔ s = .negated ∨ b = .negated) := by
  simp [art10SocialActivityEncouraged, fs_and_est, fs_and_neg]

/-! ## 第 11 条：突出贡献表彰、奖励 -/

/-- 判定组织或个人是否依第 11 条享有表彰、奖励资格。 -/
@[legal_model] def art11CommendationEligible
    (madeOutstandingContribution compliesWithStateProvisions : FactStatus) : FactStatus :=
  FactStatus.and madeOutstandingContribution compliesWithStateProvisions

/-- 第 11 条模型绑定。 -/
@[legal_model] def art11CommendationModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 11, "1"⟩, "对在国防教育工作中做出突出贡献的组织和个人，按照国家有关规定给予表彰、奖励。"⟩
    "在国防教育工作中做出突出贡献且符合国家有关规定的组织和个人给予表彰、奖励。"
    "具体表彰奖励项目与评审权限依国家表彰奖励规定核定。"
    art11CommendationEligible

/-- 第 11 条全称三态刻画。 -/
theorem art11_commendation_iff (c p : FactStatus) :
    (art11CommendationEligible c p = .established ↔ c = .established ∧ p = .established) ∧
    (art11CommendationEligible c p = .negated ↔ c = .negated ∨ p = .negated) := by
  simp [art11CommendationEligible, fs_and_est, fs_and_neg]

/-! ## 第 13 条：教育行政部门定期考核与学校工作教学计划义务 -/

/-- 第 13 条输出：教育行政部门工作计划/指导监督/定期考核义务，及学校工作教学计划与质量保障义务。 -/
@[legal_model] structure Art13SchoolGovernanceResult where
  eduDeptPlanSuperviseAndPeriodicAssess : FactStatus
  schoolPlanAndQualityGuarantee : FactStatus
  deriving DecidableEq, Repr

/-- 依第 13 条第 2、3 款分别判定教育行政部门与学校的法定职责。 -/
@[legal_model] def art13EvaluateDuties
    (isEducationAdminDept isSchool : FactStatus) : Art13SchoolGovernanceResult :=
  { eduDeptPlanSuperviseAndPeriodicAssess := isEducationAdminDept
    schoolPlanAndQualityGuarantee := isSchool }

/-- 第 13 条三款模型绑定。 -/
@[legal_model] def art13DutiesModel :
    LegalModel (FactStatus → FactStatus → Art13SchoolGovernanceResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 13, "2"⟩, "教育行政部门应当将国防教育列入工作计划，加强对学校国防教育的组织、指导和监督，并对学校国防教育工作定期进行考核。"⟩
    "教育行政部门负有列入工作计划、组织指导监督及定期考核学校国防教育工作之强制职责；学校负有列入工作和教学计划并采取有效措施保证质量效果之强制职责。"
    "定期考核周期及量化指标由各级教育行政部门另行制定。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 13, "1"⟩, "学校国防教育是全民国防教育的基础，是实施素质教育的重要内容。"⟩
        "第 13 条第 1 款确立学校国防教育基础定位。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 13, "3"⟩, "学校应当将国防教育列入学校的工作和教学计划，采取有效措施，保证国防教育的质量和效果。"⟩
        "第 13 条第 3 款确立学校工作教学计划及质量保障义务。"])
    art13EvaluateDuties

/-- 第 13 条全称双输出三态刻画。 -/
theorem art13_duties_iff (e s : FactStatus) :
    ((art13EvaluateDuties e s).eduDeptPlanSuperviseAndPeriodicAssess = .established ↔ e = .established) ∧
    ((art13EvaluateDuties e s).eduDeptPlanSuperviseAndPeriodicAssess = .negated ↔ e = .negated) ∧
    ((art13EvaluateDuties e s).schoolPlanAndQualityGuarantee = .established ↔ s = .established) ∧
    ((art13EvaluateDuties e s).schoolPlanAndQualityGuarantee = .negated ↔ s = .negated) := by
  simp [art13EvaluateDuties]

/-! ## 第 14、15、17 条学段分层公共模型：小学/初中、高中阶段学校与普通高等学校 -/

/-- 第二章（第 14、15、17、19 条）区分的四类学校学段。 -/
@[legal_model, legal_non_action] inductive SchoolStage where
  | primarySchool
  | juniorHighSchool
  | seniorHighStageSchool
  | regularHigherEducation
  deriving DecidableEq, Repr

/-- 第二章四类学校学段全集。 -/
@[legal_model] def schoolStagesScope : LegalModel (List SchoolStage) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 14, "1"⟩, "小学和初级中学应当将国防教育的内容纳入有关课程，将课堂教学与课外活动相结合，使小学生具备一定的国防意识、初中学生掌握初步的国防知识和国防技能。"⟩
    "第二章将学校国防教育精确划分为小学、初级中学、高中阶段学校和普通高等学校四类学段，分别配置递增的课程与军事训练法定义务。"
    "职业高中、中专、技工学校等均归属“高中阶段学校”；具体学段认定依教育法与职业教育法核定。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 15, "1"⟩, "高中阶段学校应当在有关课程中安排专门的国防教育内容，将课堂教学与军事训练相结合，使学生掌握基本的国防理论、知识和技能，具备基本的国防观念。"⟩
        "第 15 条第 1 款规范高中阶段学校。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 15, "2"⟩, "普通高等学校应当设置国防教育课程，加强国防教育相关学科建设，开展形式多样的国防教育活动，使学生掌握必要的国防理论、知识和技能，具备较强的国防观念。"⟩
        "第 15 条第 2 款规范普通高等学校。"])
    [.primarySchool, .juniorHighSchool, .seniorHighStageSchool, .regularHigherEducation]

/-- 第二章学校学段词项映射。 -/
@[legal_model] def schoolStagesMapping : LegalModel.EnumerationMapping schoolStagesScope :=
  schoolStagesScope.mapAtoms
    [("小学", .primarySchool),
     ("初级中学", .juniorHighSchool),
     ("高中阶段学校", .seniorHighStageSchool),
     ("普通高等学校", .regularHigherEducation)]

/-! ## 第 14 条：小学与初级中学强制融入课程、少年军校许可监管及校外辅导员 -/

/-- 第 14 条输出：纳入课程与课外活动强制义务、少年军校许可（非强制）、少年军校监管强制义务、聘请校外辅导员许可。 -/
@[legal_model] structure Art14PrimaryJuniorResult where
  mandatoryCurriculumAndExtracurricular : FactStatus
  youthMilitarySchoolPermitted : FactStatus
  youthMilitarySchoolSupervisionDuty : FactStatus
  externalCounselorHiringPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 依第 14 条三款判定小学和初级中学国防教育强制义务与裁量许可边界。 -/
@[legal_model] def art14EvaluatePrimaryJunior
    (stage : SchoolStage)
    (youthMilitarySchoolOrganized
     needForExternalCounselor : FactStatus) : Art14PrimaryJuniorResult :=
  match stage with
  | .primarySchool | .juniorHighSchool =>
    { mandatoryCurriculumAndExtracurricular := .established
      youthMilitarySchoolPermitted := .established
      youthMilitarySchoolSupervisionDuty := youthMilitarySchoolOrganized
      externalCounselorHiringPermitted := needForExternalCounselor }
  | .seniorHighStageSchool | .regularHigherEducation =>
    { mandatoryCurriculumAndExtracurricular := .negated
      youthMilitarySchoolPermitted := .negated
      youthMilitarySchoolSupervisionDuty := .negated
      externalCounselorHiringPermitted := .negated }

/-- 第 14 条三款模型绑定。 -/
@[legal_model] def art14PrimaryJuniorModel :
    LegalModel (SchoolStage → FactStatus → FactStatus → Art14PrimaryJuniorResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 14, "2"⟩, "小学和初级中学可以组织学生开展以国防教育为主题的少年军校活动。教育行政部门、共产主义青年团和其他有关部门应当加强对少年军校活动的指导与管理。"⟩
    "第 14 条专适于小学和初级中学：第 1 款强制纳入有关课程并结合课外活动；第 2 款许可开展少年军校并由教育部门、共青团及其他有关部门强制指导管理；第 3 款许可根据需要聘请校外辅导员。"
    "高中阶段学校与普通高等学校另依第 15、17 条适用更高标准。"
    (methods := [.literal, .systematic])
    (supporting := [
      schoolStagesScope.asRelatedSupport "第 14 条第 1 款确立小学和初级中学课程融入与课外活动结合义务。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 14, "3"⟩, "小学和初级中学可以根据需要聘请校外辅导员，协助学校开展多种形式的国防教育活动。"⟩
        "第 14 条第 3 款规定根据需要聘请校外辅导员许可。"])
    art14EvaluatePrimaryJunior

/-- 第 14 条全称四输出三态刻画。 -/
theorem art14_primary_junior_iff (s : SchoolStage) (y n : FactStatus) :
    ((art14EvaluatePrimaryJunior s y n).mandatoryCurriculumAndExtracurricular = .established ↔
      s = .primarySchool ∨ s = .juniorHighSchool) ∧
    ((art14EvaluatePrimaryJunior s y n).mandatoryCurriculumAndExtracurricular = .negated ↔
      s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∧
    ((art14EvaluatePrimaryJunior s y n).youthMilitarySchoolPermitted = .established ↔
      s = .primarySchool ∨ s = .juniorHighSchool) ∧
    ((art14EvaluatePrimaryJunior s y n).youthMilitarySchoolPermitted = .negated ↔
      s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∧
    ((art14EvaluatePrimaryJunior s y n).youthMilitarySchoolSupervisionDuty = .established ↔
      (s = .primarySchool ∨ s = .juniorHighSchool) ∧ y = .established) ∧
    ((art14EvaluatePrimaryJunior s y n).youthMilitarySchoolSupervisionDuty = .negated ↔
      (s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∨ y = .negated) ∧
    ((art14EvaluatePrimaryJunior s y n).externalCounselorHiringPermitted = .established ↔
      (s = .primarySchool ∨ s = .juniorHighSchool) ∧ n = .established) ∧
    ((art14EvaluatePrimaryJunior s y n).externalCounselorHiringPermitted = .negated ↔
      (s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∨ n = .negated) := by
  cases s <;> simp [art14EvaluatePrimaryJunior]

/-! ## 第 15 条：高中阶段学校专门内容与普通高等学校独立设课及学科建设 -/

/-- 第 15 条输出：高中阶段专门内容+军训结合义务、普通高校单设课程与学科建设义务。 -/
@[legal_model] structure Art15SecondaryAndHigherResult where
  highSchoolDedicatedContentAndTraining : FactStatus
  collegeStandaloneCourseAndDiscipline : FactStatus
  deriving DecidableEq, Repr

/-- 依第 15 条两款判定四类学段的专门内容、独立设课与学科建设义务分化。 -/
@[legal_model] def art15EvaluateStageDuty
    (stage : SchoolStage) (schoolActive : FactStatus) : Art15SecondaryAndHigherResult :=
  match stage with
  | .primarySchool | .juniorHighSchool =>
    ⟨.negated, .negated⟩
  | .seniorHighStageSchool =>
    ⟨schoolActive, .negated⟩
  | .regularHigherEducation =>
    ⟨.negated, schoolActive⟩

/-- 第 15 条双款模型绑定。 -/
@[legal_model] def art15StageDutyModel :
    LegalModel (SchoolStage → FactStatus → Art15SecondaryAndHigherResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 15, "1"⟩, "高中阶段学校应当在有关课程中安排专门的国防教育内容，将课堂教学与军事训练相结合，使学生掌握基本的国防理论、知识和技能，具备基本的国防观念。"⟩
    "高中阶段学校须在有关课程中安排专门国防教育内容并结合军事训练；普通高等学校须独立设置国防教育课程、加强相关学科建设并开展形式多样活动；小学和初中不适用本条。"
    "两款义务按学段严格分流，并体现基础观念、基本观念与较强观念三档递增要求。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 15, "2"⟩, "普通高等学校应当设置国防教育课程，加强国防教育相关学科建设，开展形式多样的国防教育活动，使学生掌握必要的国防理论、知识和技能，具备较强的国防观念。"⟩
        "第 15 条第 2 款规定普通高等学校独立设课与学科建设义务。"])
    art15EvaluateStageDuty

/-- 第 15 条全称双输出三态刻画：锁定高中与高校两档专属义务及对小学初中的排除。 -/
theorem art15_stage_duty_iff (s : SchoolStage) (a : FactStatus) :
    ((art15EvaluateStageDuty s a).highSchoolDedicatedContentAndTraining = .established ↔
      s = .seniorHighStageSchool ∧ a = .established) ∧
    ((art15EvaluateStageDuty s a).highSchoolDedicatedContentAndTraining = .negated ↔
      s ≠ .seniorHighStageSchool ∨ a = .negated) ∧
    ((art15EvaluateStageDuty s a).collegeStandaloneCourseAndDiscipline = .established ↔
      s = .regularHigherEducation ∧ a = .established) ∧
    ((art15EvaluateStageDuty s a).collegeStandaloneCourseAndDiscipline = .negated ↔
      s ≠ .regularHigherEducation ∨ a = .negated) := by
  cases s <;> simp [art15EvaluateStageDuty]

/-! ## 第 16 条：学校国防教育与兵役宣传教育相结合 -/

/-- 判定学校开展国防教育是否负有第 16 条与兵役宣传教育相结合义务。 -/
@[legal_model] def art16CombineWithConscriptionPublicity
    (stage : SchoolStage) (conductsSchoolDefenseEdu : FactStatus) : FactStatus :=
  match stage with
  | .primarySchool | .juniorHighSchool | .seniorHighStageSchool | .regularHigherEducation =>
    conductsSchoolDefenseEdu

/-- 第 16 条模型绑定。 -/
@[legal_model] def art16ConscriptionPublicityModel :
    LegalModel (SchoolStage → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 16, "1"⟩, "学校国防教育应当与兵役宣传教育相结合，增强学生依法服兵役的意识，营造服兵役光荣的良好氛围。"⟩
    "各级各类学校开展国防教育均应当与兵役宣传教育相结合。"
    "不限于高校征兵阶段，适用于全部学段学校国防教育。"
    art16CombineWithConscriptionPublicity

/-- 第 16 条全称三态刻画。 -/
theorem art16_conscription_publicity_iff (s : SchoolStage) (c : FactStatus) :
    (art16CombineWithConscriptionPublicity s c = .established ↔ c = .established) ∧
    (art16CombineWithConscriptionPublicity s c = .negated ↔ c = .negated) := by
  cases s <;> simp [art16CombineWithConscriptionPublicity]

/-! ## 第 17 条：学生军事训练强制主体限定、实施者、安全保障与驻地军协助 -/

/-- 第 17 条输出：法定强制组织学生军训义务、合格实施主体合规性、安全保障强制义务与驻地军事机关协助义务。 -/
@[legal_model] structure Art17MilitaryTrainingResult where
  /-- 第 17 条第 1 款：仅普通高等学校、高中阶段学校负强制组织学生军事训练义务。 -/
  mandatoryMilitaryTraining : FactStatus
  /-- 第 17 条第 2 款：由学校军训机构或军事教员组织实施。 -/
  properInstructorCompliance : FactStatus
  /-- 第 17 条第 3 款：学校采取措施加强安全保障。 -/
  safetyGuaranteeRequired : FactStatus
  /-- 第 17 条第 4 款：驻地军事机关协助义务。 -/
  stationedMilitaryAssistanceDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 17 条四款判定学生军事训练主体门槛、实施合规、安全保障与驻地军协助义务。 -/
@[legal_model] def art17EvaluateMilitaryTraining
    (stage : SchoolStage)
    (hasTrainingOrgOrMilitaryInstructor
     hasStationedMilitaryOrgan : FactStatus) : Art17MilitaryTrainingResult :=
  match stage with
  | .primarySchool | .juniorHighSchool =>
    ⟨.negated, .negated, .negated, .negated⟩
  | .seniorHighStageSchool | .regularHigherEducation =>
    { mandatoryMilitaryTraining := .established
      properInstructorCompliance := hasTrainingOrgOrMilitaryInstructor
      safetyGuaranteeRequired := .established
      stationedMilitaryAssistanceDuty := hasStationedMilitaryOrgan }

/-- 第 17 条四款模型绑定。 -/
@[legal_model] def art17MilitaryTrainingModel :
    LegalModel (SchoolStage → FactStatus → FactStatus → Art17MilitaryTrainingResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 17, "1"⟩, "普通高等学校、高中阶段学校应当按照规定组织学生军事训练。"⟩
    "仅普通高等学校与高中阶段学校负有强制组织学生军事训练义务（小学与初中明确排除）；实施须由学校军训机构或军事教员承担，学校须加强安全保障，驻地军事机关应当协助。"
    "学生因伤病免训、缓训情形由配套军事训练规定另核。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 17, "2"⟩, "普通高等学校、高中阶段学校学生的军事训练，由学校负责军事训练的机构或者军事教员组织实施。"⟩
        "第 17 条第 2 款规定军训实施主体。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 17, "3"⟩, "学校组织军事训练活动，应当采取措施，加强安全保障。"⟩
        "第 17 条第 3 款确立军训安全保障义务。",
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 17, "4"⟩, "驻地军事机关应当协助学校组织学生军事训练。"⟩
        "第 17 条第 4 款确立驻地军事机关协助义务。"])
    art17EvaluateMilitaryTraining

/-- 第 17 条全称四输出三态刻画：显性锁定小学与初中无本条强制军训义务。 -/
theorem art17_military_training_iff (s : SchoolStage) (i m : FactStatus) :
    ((art17EvaluateMilitaryTraining s i m).mandatoryMilitaryTraining = .established ↔
      s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∧
    ((art17EvaluateMilitaryTraining s i m).mandatoryMilitaryTraining = .negated ↔
      s = .primarySchool ∨ s = .juniorHighSchool) ∧
    ((art17EvaluateMilitaryTraining s i m).properInstructorCompliance = .established ↔
      (s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∧ i = .established) ∧
    ((art17EvaluateMilitaryTraining s i m).properInstructorCompliance = .negated ↔
      (s = .primarySchool ∨ s = .juniorHighSchool) ∨ i = .negated) ∧
    ((art17EvaluateMilitaryTraining s i m).safetyGuaranteeRequired = .established ↔
      s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∧
    ((art17EvaluateMilitaryTraining s i m).safetyGuaranteeRequired = .negated ↔
      s = .primarySchool ∨ s = .juniorHighSchool) ∧
    ((art17EvaluateMilitaryTraining s i m).stationedMilitaryAssistanceDuty = .established ↔
      (s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∧ m = .established) ∧
    ((art17EvaluateMilitaryTraining s i m).stationedMilitaryAssistanceDuty = .negated ↔
      (s = .primarySchool ∨ s = .juniorHighSchool) ∨ m = .negated) := by
  cases s <;> simp [art17EvaluateMilitaryTraining]

/-! ## 第 18 条：学生军事训练全国三方与地方县级以上两级管理体制 -/

/-- 第 18 条区分的学生军训管理机关类别（含乡镇级对照组）。 -/
@[legal_model, legal_non_action] inductive Art18TrainingAuthority where
  | centralDefenseEduDept
  | stateCouncilEducationDept
  | cmcOrganRelatedDept
  | localCountyAndAboveEducationDept
  | stationedMilitaryOrgan
  /-- 范围外对照组：乡镇级教育管理机构（不具有第 18 条第 2 款县级以上监督管理权限）。 -/
  | belowCountyLevelOrg
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 18 条第 2 款“县级以上”学生军训管理权限门槛的越界对照组"]
  Art18TrainingAuthority.belowCountyLevelOrg

/-- 第 18 条明列五类学生军训管理机关全集。 -/
@[legal_model] def art18AuthoritiesScope : LegalModel (List Art18TrainingAuthority) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 18, "1"⟩, "中央全民国防教育主管部门、国务院教育行政部门、中央军事委员会机关有关部门负责全国学生军事训练工作。"⟩
    "全国学生军事训练由中央全民国防教育主管部门、国务院教育行政部门、中央军委机关有关部门三方负责；地方组织指导监督由县级以上地方政府教育行政部门和驻地军事机关承担。"
    "乡镇级不具有第 18 条第 2 款法定军训管理监督职责。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 18, "2"⟩, "县级以上地方人民政府教育行政部门和驻地军事机关应当加强对学生军事训练工作的组织、指导和监督。"⟩
        "第 18 条第 2 款确立地方县级以上教育部门与驻地军事机关监督职责。"])
    [.centralDefenseEduDept, .stateCouncilEducationDept, .cmcOrganRelatedDept,
     .localCountyAndAboveEducationDept, .stationedMilitaryOrgan]

/-- 第 18 条管理机关词项映射。 -/
@[legal_model] def art18AuthoritiesMapping : LegalModel.EnumerationMapping art18AuthoritiesScope :=
  art18AuthoritiesScope.mapAtoms
    [("中央全民国防教育主管部门", .centralDefenseEduDept),
     ("国务院教育行政部门", .stateCouncilEducationDept),
     ("中央军事委员会机关有关部门", .cmcOrganRelatedDept),
     ("县级以上地方人民政府教育行政部门", .localCountyAndAboveEducationDept),
     ("驻地军事机关", .stationedMilitaryOrgan)]

/-- 第 18 条输出：全国学生军训负责权与地方学生军训组织指导监督权。 -/
@[legal_model] structure Art18AuthorityResult where
  nationalResponsibility : FactStatus
  localSupervisionDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 18 条两款判定机关在学生军事训练工作中的全国或地方职责。 -/
@[legal_model] def art18EvaluateAuthority
    (auth : Art18TrainingAuthority) (withinJurisdiction : FactStatus) : Art18AuthorityResult :=
  match auth with
  | .centralDefenseEduDept | .stateCouncilEducationDept | .cmcOrganRelatedDept =>
    ⟨withinJurisdiction, .negated⟩
  | .localCountyAndAboveEducationDept | .stationedMilitaryOrgan =>
    ⟨.negated, withinJurisdiction⟩
  | .belowCountyLevelOrg =>
    ⟨.negated, .negated⟩

/-- 第 18 条模型绑定。 -/
@[legal_model] def art18AuthorityModel :
    LegalModel (Art18TrainingAuthority → FactStatus → Art18AuthorityResult) :=
  art18AuthoritiesScope.withExpected art18EvaluateAuthority
    "全国三方机关负责全国学生军事训练工作，地方县级以上教育部门与驻地军事机关负责地方组织指导监督；乡镇级无本条权限。"
    "中央三方内部具体分工由配套工作机制确定。"

/-- 第 18 条全称双输出三态刻画。 -/
theorem art18_authority_iff (a : Art18TrainingAuthority) (w : FactStatus) :
    ((art18EvaluateAuthority a w).nationalResponsibility = .established ↔
      (a = .centralDefenseEduDept ∨ a = .stateCouncilEducationDept ∨ a = .cmcOrganRelatedDept) ∧
      w = .established) ∧
    ((art18EvaluateAuthority a w).nationalResponsibility = .negated ↔
      (a ≠ .centralDefenseEduDept ∧ a ≠ .stateCouncilEducationDept ∧ a ≠ .cmcOrganRelatedDept) ∨
      w = .negated) ∧
    ((art18EvaluateAuthority a w).localSupervisionDuty = .established ↔
      (a = .localCountyAndAboveEducationDept ∨ a = .stationedMilitaryOrgan) ∧ w = .established) ∧
    ((art18EvaluateAuthority a w).localSupervisionDuty = .negated ↔
      (a ≠ .localCountyAndAboveEducationDept ∧ a ≠ .stationedMilitaryOrgan) ∨ w = .negated) := by
  cases a <;> simp [art18EvaluateAuthority]

/-! ## 第 19 条：学生军事训练大纲遵循义务与军地联合制定权限 -/

/-- 第 19 条输出：按大纲加强军事技能训练义务与学生军事训练大纲共同制定合法性。 -/
@[legal_model] structure Art19SyllabusResult where
  mustFollowTrainingSyllabus : FactStatus
  syllabusJointlyFormulatedValid : FactStatus
  deriving DecidableEq, Repr

/-- 依第 19 条两款判定学校遵循学生军训大纲义务及大纲共同制定有效性（须国务院教育行政部门与中央军委机关有关部门共同制定）。 -/
@[legal_model] def art19EvaluateSyllabus
    (stage : SchoolStage)
    (stateCouncilEduDeptFormulated
     cmcOrganRelatedDeptFormulated : FactStatus) : Art19SyllabusResult :=
  let mustFollow : FactStatus :=
    match stage with
    | .seniorHighStageSchool | .regularHigherEducation => .established
    | .primarySchool | .juniorHighSchool => .negated
  { mustFollowTrainingSyllabus := mustFollow
    syllabusJointlyFormulatedValid :=
      FactStatus.and stateCouncilEduDeptFormulated cmcOrganRelatedDeptFormulated }

/-- 第 19 条双款模型绑定。 -/
@[legal_model] def art19SyllabusModel :
    LegalModel (SchoolStage → FactStatus → FactStatus → Art19SyllabusResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 19, "1"⟩, "普通高等学校、高中阶段学校应当按照学生军事训练大纲，加强军事技能训练，磨练学生意志品质，增强组织纪律性，提高军事训练水平。"⟩
    "普通高校与高中阶段学校应当按学生军事训练大纲加强训练；大纲须由国务院教育行政部门与中央军委机关有关部门共同制定，任一方单方制定均不满足第 2 款共同制定要件。"
    "对照第 33 条第 1 款全民国防教育大纲由中央全民国防教育主管部门组织制定，两类大纲制定主体不同。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_038", "2024-09-21", .ordinary 19, "2"⟩, "学生军事训练大纲由国务院教育行政部门、中央军事委员会机关有关部门共同制定。"⟩
        "第 19 条第 2 款规定学生军事训练大纲由军地两部门共同制定。"])
    art19EvaluateSyllabus

/-- 第 19 条全称双输出三态刻画。 -/
theorem art19_syllabus_iff (s : SchoolStage) (e c : FactStatus) :
    ((art19EvaluateSyllabus s e c).mustFollowTrainingSyllabus = .established ↔
      s = .seniorHighStageSchool ∨ s = .regularHigherEducation) ∧
    ((art19EvaluateSyllabus s e c).mustFollowTrainingSyllabus = .negated ↔
      s = .primarySchool ∨ s = .juniorHighSchool) ∧
    ((art19EvaluateSyllabus s e c).syllabusJointlyFormulatedValid = .established ↔
      e = .established ∧ c = .established) ∧
    ((art19EvaluateSyllabus s e c).syllabusJointlyFormulatedValid = .negated ↔
      e = .negated ∨ c = .negated) := by
  cases s <;> simp [art19EvaluateSyllabus, fs_and_est, fs_and_neg]

end CnLaw.Semantics.Administrative.NationalDefenseEducationFull.GeneralAndSchoolEducation
