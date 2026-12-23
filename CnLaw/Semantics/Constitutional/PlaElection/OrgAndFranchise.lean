import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》总则、选举委员会、名额分配与选区选举单位（第 1–17 条）

- **正式法名**：《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》（全国目录编号 `cn_02_029`）。
- **版本与施行**：1981 年通过，1996 年修订，2012 年第一次修正，2021 年 4 月 29 日第十三届全国人民代表大会常务委员会第二十八次会议第二次修正，自 `2021-04-30` 起施行。
- **已建模条款**：第一至四章全部十七条（第 1–17 条），与同目录
  `NominationAndVoting`（第 18、20–31 条及第 19 条衔接）、`SupervisionRecallAndByElection`（第 32–40 条）
  及既有 `CnLaw.Findings.NationalZ3Discoveries`（第 19 条）共同构成全法 40/40 条号登记。
- **阅读导航**：
  1. 第一章总则（第 1–7 条）：双法依据、适用范围、选举委员会与连级基层军人委员会主持权限、四类必参军队选举人员与随军家属附条件参选、军代表及地方院校学习军队人员可参地方选举、18 周岁选民资格及九项不受歧视属性不变性、依法剥夺政治权利与精神病患者须经选举委员会确认方可不参选；
  2. 第二章选举委员会（第 8–11 条）：批准与上下级领导体制、五年任期与调离/免职/退役自行终止 vs 不宜任职应当免除的区分、全军（11–19 人，主任 1、副主任 1–3）与其他各级（7–17 人，主任 1、副主任 1–2）的精确组成人数算术边界、团级以上选举委员会六项法定职权、政治工作部门下设办公室；
  3. 第三章代表名额的决定和分配（第 12–14 条）：全国人大代表名额由全国人大常委会决定并由解放军选举委员会分配（含中央军委直属机构代管参加）、地方县级以上名额由驻地同级人大常委会决定及军地协商主体；
  4. 第四章选区和选举单位（第 15–17 条）：县级直接选举与每选区 1–3 名代表边界、设区的市以上与全国人大代表间接选举层级、师级以上/旅团级军人代表大会产生路径与召集主体及五年任期。
- **共用计算口径与模型边界**：
  - 事实前提统一采用 `CnLaw.Organization.FactStatus`；所有人数、年龄、名额与任期界限采用精确自然数 `Nat` 算术，零截断误差；
  - 本模块限定作用域于《解放军选举人大代表办法》（`cn_02_029`），不与《选举法》混同条款编号。
-/

namespace CnLaw.Semantics.Constitutional.PlaElection.OrgAndFranchise

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel

/-! ## 第一章：总则（第 1–7 条） -/

/-- 第 1 条明列的双法依据：宪法与选举法。 -/
@[legal_model, legal_non_action] inductive PlaElectionBasis where
  | constitution
  | electoralLaw
  deriving DecidableEq, Repr

@[legal_model] def art1BasisModel : LegalModel (List PlaElectionBasis) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 1, "1"⟩
    "根据《中华人民共和国宪法》和《中华人民共和国全国人民代表大会和地方各级人民代表大会选举法》的有关规定，制定本办法。").literalModel
    "第 1 条明确本办法以宪法和全国人民代表大会和地方各级人民代表大会选举法为双法依据。"
    "本办法与《选举法》构成特别法与一般法衔接关系。"
    [.constitution, .electoralLaw]

@[legal_model] def art1BasisMapping : EnumerationMapping art1BasisModel :=
  art1BasisModel.mapAtoms
    [("《中华人民共和国宪法》", .constitution),
     ("《中华人民共和国全国人民代表大会和地方各级人民代表大会选举法》", .electoralLaw)]

@[legal_model] def art1BasisAligned (constitutionBasis electoralLawBasis : FactStatus) : FactStatus :=
  FactStatus.and constitutionBasis electoralLawBasis

@[legal_model] def art1Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  art1BasisModel.withExpected art1BasisAligned
    "第 1 条制定依据要求同时具备宪法与选举法两项规范基础。"
    "仅刻画第 1 条依据结构。"

@[legal_auxiliary "纯三值强 Kleene 逻辑 FactStatus.all 否定充要辅助引理"]
private theorem factStatus_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    have ih := factStatus_all_eq_negated_iff xs
    cases x <;> cases h : FactStatus.all xs <;> simp [FactStatus.all, FactStatus.and, h]
    all_goals first
      | exact fun hm => by have := ih.mpr ⟨.negated, hm, rfl⟩; simp [h] at this
      | exact by obtain ⟨y, hy, rfl⟩ := ih.mp h; exact hy

theorem art1_basis_aligned_iff (c e : FactStatus) :
    (art1BasisAligned c e = .established ↔ c = .established ∧ e = .established) ∧
    (art1BasisAligned c e = .negated ↔ c = .negated ∨ e = .negated) := by
  cases c <;> cases e <;> decide

/-- 第 2 条与第 15–16 条适用的法定人大层级：仅限全国人大与县级以上地方各级人大（不含乡级人大）。 -/
@[legal_model, legal_non_action] inductive CongressLevel where
  | countyLevel
  | prefecturalOrAutonomousPrefecture
  | provincialLevel
  | nationalPeoplesCongress
  | townshipLevel
  deriving DecidableEq, Repr

attribute [legal_auxiliary "乡级人大不在《解放军选举人大代表办法》第 2 条适用范围内，用于检验层级下限边界"]
  CongressLevel.townshipLevel

@[legal_model] def art2CoveredLevelsModel : LegalModel (List CongressLevel) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 2, "1"⟩
    "人民解放军军人和参加军队选举的其他人员依照本办法选举全国人民代表大会和县级以上地方各级人民代表大会代表。").literalModel
    "第 2 条将本办法适用层级限定在全国人民代表大会和县级以上地方各级人民代表大会，不涵盖乡级人大。"
    "武警部队参照适用另见第 40 条。"
    [.countyLevel, .prefecturalOrAutonomousPrefecture, .provincialLevel, .nationalPeoplesCongress]

@[legal_model] def art2CoveredLevelsMapping : EnumerationMapping art2CoveredLevelsModel :=
  art2CoveredLevelsModel.mapEntries
    [("全国人民代表大会", [.nationalPeoplesCongress]),
     ("县级以上地方各级人民代表大会", [.countyLevel, .prefecturalOrAutonomousPrefecture, .provincialLevel])]

@[legal_model, legal_organization_use] def art2CoveredLevelsOrgRefs :
    OrganizationReferences art2CoveredLevelsMapping :=
  art2CoveredLevelsMapping.orgRefs fun
    | .nationalPeoplesCongress => some (.organization CnLaw.Semantics.OrganizationAuthority.npcIdentity.expected)
    | _ => none

@[legal_model] def art2AppliesToLevel (isPlaOrMilitaryVoter : FactStatus) (lvl : CongressLevel) :
    FactStatus :=
  FactStatus.and isPlaOrMilitaryVoter (FactStatus.ofBool (art2CoveredLevelsModel.expected.contains lvl))

@[legal_model] def art2Binding : LegalModel (FactStatus → CongressLevel → FactStatus) :=
  art2CoveredLevelsModel.withExpected art2AppliesToLevel
    "仅当选举层级为全国或县级以上地方各级人大且主体为军队选举参与人时适用本办法；乡级人大不适用本办法。"
    "乡级人大代表选举不在本办法管辖范围之内。"

theorem art2_township_excluded (v : FactStatus) :
    art2AppliesToLevel v .townshipLevel = .negated := by
  cases v <;> decide

theorem art2_county_and_above_included (v : FactStatus) (lvl : CongressLevel) :
    (art2AppliesToLevel v lvl = .established ↔ v = .established ∧ lvl ≠ .townshipLevel) ∧
    (art2AppliesToLevel v lvl = .negated ↔ v = .negated ∨ lvl = .townshipLevel) := by
  cases v <;> cases lvl <;> decide

/-- 第 3–4 条明列的军队选举组织层级与主持主体。 -/
@[legal_model, legal_non_action] inductive MilitaryUnitTier where
  | plaWholeArmy
  | regimentAndAbove
  | companyAndGrassroots
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive ElectionPresidingBody where
  | plaElectionCommittee
  | unitElectionCommittee
  | servicemensCommittee
  deriving DecidableEq, Repr

@[legal_model] def art3And4BodiesModel : LegalModel (List ElectionPresidingBody) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 3, "2"⟩
    "人民解放军选举委员会领导全军的选举工作，其他各级选举委员会主持本单位的选举工作。").literalModel
    "第 3 条与第 4 条确立三级选举组织：人民解放军选举委员会领导全军选举，团级以上单位选举委员会主持本单位选举，连和其他基层单位军人委员会主持本单位选举。"
    "团级以下、连级以上过渡单位未单独设选举委员会的，按上级选举委员会指导与基层衔接办理。"
    [.plaElectionCommittee, .unitElectionCommittee, .servicemensCommittee]
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 3, "1"⟩ "人民解放军及人民解放军团级以上单位设立选举委员会。",
        .relatedProvision, "第 3 条第 1 款选举委员会设立层级。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 4, "1"⟩ "连和其他基层单位的军人委员会，主持本单位的选举工作。",
        .relatedProvision, "第 4 条基层军人委员会主持职责。"⟩])

@[legal_model] def art3And4BodiesMapping : EnumerationMapping art3And4BodiesModel :=
  art3And4BodiesModel.mapAtoms
    [("人民解放军选举委员会", .plaElectionCommittee),
     ("其他各级选举委员会", .unitElectionCommittee),
     ("连和其他基层单位的军人委员会", .servicemensCommittee)]

@[legal_model] def art3And4TiersModel : LegalModel (List MilitaryUnitTier) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 3, "1"⟩ "人民解放军及人民解放军团级以上单位设立选举委员会。").literalModel
    "按全军、团级以上单位、连和其他基层单位划分选举组织设置层级。"
    "与第 4 条共同覆盖军队选举组织体系。"
    [.plaWholeArmy, .regimentAndAbove, .companyAndGrassroots]
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 4, "1"⟩ "连和其他基层单位的军人委员会，主持本单位的选举工作。",
        .relatedProvision, "第 4 条连和其他基层单位。"⟩])

@[legal_model] def art3And4TiersMapping : EnumerationMapping art3And4TiersModel :=
  art3And4TiersModel.mapAtoms
    [("人民解放军", .plaWholeArmy), ("团级以上单位", .regimentAndAbove), ("连和其他基层单位", .companyAndGrassroots)]

@[legal_model] def art3And4PresidingBody : MilitaryUnitTier → ElectionPresidingBody
  | .plaWholeArmy => .plaElectionCommittee
  | .regimentAndAbove => .unitElectionCommittee
  | .companyAndGrassroots => .servicemensCommittee

@[legal_model] def art3And4PresidingBinding :
    LegalModel (MilitaryUnitTier → ElectionPresidingBody) :=
  art3And4BodiesModel.withExpected art3And4PresidingBody
    "全军由人民解放军选举委员会领导，团级以上单位由本级选举委员会主持，连和其他基层单位由军人委员会主持。"
    "第 3 条与第 4 条合体刻画各层级主持机构。"

theorem art3_pla_and_regiment_committees_exact :
    art3And4PresidingBody .plaWholeArmy = .plaElectionCommittee ∧
    art3And4PresidingBody .regimentAndAbove = .unitElectionCommittee := by
  decide

theorem art4_grassroots_servicemens_committee_exact :
    art3And4PresidingBody .companyAndGrassroots = .servicemensCommittee := by
  decide

/-- 第 5 条明列的参加军队选举人员类别（第 1 款四类必参 + 第 2 款随军家属附条件参选）。 -/
@[legal_model, legal_non_action] inductive MilitaryVoterCategory where
  | plaServiceman
  | civilianStaff
  | militaryManagedRetiree
  | otherMilitaryManagedPersonnel
  | accompanyingDependent
  deriving DecidableEq, Repr

@[legal_model] def art5CategoriesModel : LegalModel (List MilitaryVoterCategory) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 5, "1"⟩ "人民解放军军人、文职人员，军队管理的离休、退休人员和其他人员，参加军队选举。").literalModel
    "第 5 条第 1 款列明军人、文职人员、军队管理的离休退休人员和其他人员直接参加军队选举；第 2 款规定随军家属在驻地距当地居民居住地较远、参加地方选举有困难且经选举委员会或军人委员会批准时，可以参加军队选举。"
    "第 2 款随军家属系附条件许可参选，非强制纳入。"
    [.plaServiceman, .civilianStaff, .militaryManagedRetiree,
     .otherMilitaryManagedPersonnel, .accompanyingDependent]
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 5, "2"⟩
        "驻军的驻地距离当地居民的居住地较远，随军家属参加地方选举有困难的，经选举委员会或者军人委员会批准，可以参加军队选举。",
        .relatedProvision, "第 5 条第 2 款随军家属附条件参加军队选举。"⟩])

@[legal_model] def art5CategoriesMapping : EnumerationMapping art5CategoriesModel :=
  art5CategoriesModel.mapAtoms
    [("人民解放军军人", .plaServiceman),
     ("文职人员", .civilianStaff),
     ("军队管理的离休、退休人员", .militaryManagedRetiree),
     ("其他人员", .otherMilitaryManagedPersonnel),
     ("随军家属", .accompanyingDependent)]

@[legal_model] structure Art5ParticipationFacts where
  category : MilitaryVoterCategory
  stationFarFromLocals : FactStatus
  localElectionDifficult : FactStatus
  approvedByCommittee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5EligibleForMilitaryElection (f : Art5ParticipationFacts) : FactStatus :=
  match f.category with
  | .accompanyingDependent =>
    FactStatus.all [f.stationFarFromLocals, f.localElectionDifficult, f.approvedByCommittee]
  | _ => .established

@[legal_model] def art5Binding : LegalModel (Art5ParticipationFacts → FactStatus) :=
  art5CategoriesModel.withExpected art5EligibleForMilitaryElection
    "第 5 条第 1 款四类人员直接满足军队选举参选主体范围；第 2 款随军家属须同时具备驻地较远、参加地方选举有困难及委员会批准三项要件。"
    "是否具备选民资格仍须另经第 7 条年龄与政治权利核验。"

theorem art5_dependent_requires_all_three_conditions (f : Art5ParticipationFacts) :
    (f.category ≠ .accompanyingDependent → art5EligibleForMilitaryElection f = .established) ∧
    (f.category = .accompanyingDependent →
      (art5EligibleForMilitaryElection f = .established ↔
        f.stationFarFromLocals = .established ∧
        f.localElectionDifficult = .established ∧
        f.approvedByCommittee = .established) ∧
      (art5EligibleForMilitaryElection f = .negated ↔
        f.stationFarFromLocals = .negated ∨
        f.localElectionDifficult = .negated ∨
        f.approvedByCommittee = .negated)) := by
  rcases f with ⟨cat, far, diff, app⟩
  cases cat <;> cases far <;> cases diff <;> cases app <;> decide

/-- 第 6 条：驻地方单位军代表与在地方院校学习的军队人员可选择参加地方选举。 -/
@[legal_model, legal_non_action] inductive LocalElectionOptInCategory where
  | militaryRepAtLocalUnit
  | militaryPersonnelAtLocalCollege
  deriving DecidableEq, Repr

@[legal_model] def art6CategoriesModel : LegalModel (List LocalElectionOptInCategory) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 6, "1"⟩ "驻地方工厂、铁路、水运、科研等单位的军代表，在地方院校学习的军队人员，可以参加地方选举。").literalModel
    "第 6 条允许驻地方工厂、铁路、水运、科研等单位的军代表以及在地方院校学习的军队人员参加地方选举。"
    "「可以参加地方选举」系选择性许可，不剥夺其第 5 条原则上的军队选举资格（但同一届同级选举不得重复投票）。"
    [.militaryRepAtLocalUnit, .militaryPersonnelAtLocalCollege]

@[legal_model] def art6CategoriesMapping : EnumerationMapping art6CategoriesModel :=
  art6CategoriesModel.mapAtoms
    [("军代表", .militaryRepAtLocalUnit),
     ("在地方院校学习的军队人员", .militaryPersonnelAtLocalCollege)]

@[legal_model] def art6MayJoinLocalElection (cat : Option LocalElectionOptInCategory) : FactStatus :=
  match cat with
  | some _ => .established
  | none => .negated

@[legal_model] def art6Binding : LegalModel (Option LocalElectionOptInCategory → FactStatus) :=
  art6CategoriesModel.withExpected art6MayJoinLocalElection
    "属于第 6 条两类人员之一的，依法可以参加地方选举。"
    "具体是否选择地方选举由实务登记确定。"

theorem art6_both_categories_permitted (c : Option LocalElectionOptInCategory) :
    (art6MayJoinLocalElection c = .established ↔ c.isSome = true) ∧
    (art6MayJoinLocalElection c = .negated ↔ c = none) := by
  cases c with
  | none => decide
  | some x => cases x <;> decide

/-- 第 7 条：18 周岁选民资格、九项非歧视属性不变性、剥夺政治权利与精神病患者须经选举委员会确认不参选。 -/
@[legal_model] structure Art7VoterFacts where
  art5Eligible : FactStatus
  age : Nat
  deprivedOfPoliticalRights : FactStatus
  mentalIllnessUnableToExercise : FactStatus
  confirmedByElectionCommittee : FactStatus
  -- 九项法定非歧视属性显式保留在输入结构中以证成不变性
  ethnicity : String
  race : String
  sex : String
  occupation : String
  familyOrigin : String
  religion : String
  education : String
  propertyStatus : String
  residenceDuration : Nat
  deriving DecidableEq, Repr

/-- 第 7 条第 1–2 款：享有选举权和被选举权的充要判定（满足第 5 条范围 + 年满 18 周岁 + 未被依法剥夺政治权利）。 -/
@[legal_model] def art7HasVoteAndStandRights (f : Art7VoterFacts) : FactStatus :=
  let _ := (f.ethnicity, f.race, f.sex, f.occupation, f.familyOrigin,
    f.religion, f.education, f.propertyStatus, f.residenceDuration)
  FactStatus.all
    [f.art5Eligible, FactStatus.ofBool (decide (18 ≤ f.age)), f.deprivedOfPoliticalRights.not]

/-- 第 7 条第 3 款：精神病患者不参加选举，须同时满足不能行使选举权利且经选举委员会确认。 -/
@[legal_model] def art7ExcludedFromVotingForMentalIllness (f : Art7VoterFacts) : FactStatus :=
  FactStatus.and f.mentalIllnessUnableToExercise f.confirmedByElectionCommittee

@[legal_model] def art7Binding :
    LegalModel ((Art7VoterFacts → FactStatus) × (Art7VoterFacts → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 7, "1"⟩
    "本办法第五条所列人员，凡年满十八周岁，不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都具有选民资格，享有选举权和被选举权。").literalModel
    "第一分量判定年满 18 周岁且未被依法剥夺政治权利的第 5 条人员享有选举权与被选举权，且严格独立于九项非歧视属性；第二分量判定精神病患者不参加选举必须同时具备不能行使选举权利与选举委员会确认两项要件。"
    "精神病患者不参加选举属于选举权行使暂停而非剥夺政治权利；仅有医学诊断而未经选举委员会确认不得排除其参选。"
    (art7HasVoteAndStandRights, art7ExcludedFromVotingForMentalIllness)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 7, "2"⟩ "依照法律被剥夺政治权利的人没有选举权和被选举权。",
        .relatedProvision, "第 7 条第 2 款剥夺政治权利排除规则。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 7, "3"⟩ "精神病患者不能行使选举权利的，经选举委员会确认，不参加选举。",
        .relatedProvision, "第 7 条第 3 款精神病患者须经选举委员会确认方可不参选。"⟩])
    (externalFacts := ["第 5 条参选资格、实际周岁、是否存在依法剥夺政治权利生效裁判、精神病患者行使能力及选举委员会确认决定。"])

theorem art7_age_boundary_17_vs_18 (f : Art7VoterFacts) :
    (art7HasVoteAndStandRights f = .established ↔
      f.art5Eligible = .established ∧ 18 ≤ f.age ∧ f.deprivedOfPoliticalRights = .negated) ∧
    (art7HasVoteAndStandRights f = .negated ↔
      f.art5Eligible = .negated ∨ f.age < 18 ∨ f.deprivedOfPoliticalRights = .established) ∧
    (f.art5Eligible = .established → f.deprivedOfPoliticalRights = .negated →
      art7HasVoteAndStandRights { f with age := 17 } = .negated ∧
      art7HasVoteAndStandRights { f with age := 18 } = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold art7HasVoteAndStandRights
    rw [FactStatus.all_eq_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · cases h : decide (18 ≤ f.age)
        · simp [h, FactStatus.ofBool] at h2
        · exact of_decide_eq_true h
      · cases hd : f.deprivedOfPoliticalRights <;> simp [hd, FactStatus.not] at h3 ⊢
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by simp [h2, FactStatus.ofBool], by simp [h3, FactStatus.not]⟩
  · unfold art7HasVoteAndStandRights
    rw [factStatus_all_eq_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h1 | h2 | h3)
      · exact Or.inl h1
      · right; left
        cases h : decide (18 ≤ f.age)
        · have hnot : ¬ (18 ≤ f.age) := of_decide_eq_false h; omega
        · simp [h, FactStatus.ofBool] at h2
      · right; right
        cases hd : f.deprivedOfPoliticalRights <;> simp [hd, FactStatus.not] at h3 ⊢
    · rintro (h1 | h2 | h3)
      · exact Or.inl h1
      · right; left
        have hnot : ¬ (18 ≤ f.age) := by omega
        simp [hnot, FactStatus.ofBool]
      · right; right; simp [h3, FactStatus.not]
  · intro h5 hno
    simp [art7HasVoteAndStandRights, h5, hno, FactStatus.ofBool, FactStatus.all, FactStatus.and, FactStatus.not]

theorem art7_mental_illness_without_committee_confirmation_does_not_exclude (f : Art7VoterFacts) :
    (art7ExcludedFromVotingForMentalIllness f = .established ↔
      f.mentalIllnessUnableToExercise = .established ∧
      f.confirmedByElectionCommittee = .established) ∧
    (art7ExcludedFromVotingForMentalIllness f = .negated ↔
      f.mentalIllnessUnableToExercise = .negated ∨
      f.confirmedByElectionCommittee = .negated) := by
  cases hm : f.mentalIllnessUnableToExercise <;> cases hc : f.confirmedByElectionCommittee <;>
    simp [art7ExcludedFromVotingForMentalIllness, hm, hc, FactStatus.and]

theorem art7_nondiscrimination_invariance (f : Art7VoterFacts)
    (e r s o fo rel ed ps : String) (rd : Nat) :
    art7HasVoteAndStandRights
      { f with ethnicity := e, race := r, sex := s, occupation := o,
               familyOrigin := fo, religion := rel, education := ed,
               propertyStatus := ps, residenceDuration := rd } =
      art7HasVoteAndStandRights f := rfl

/-! ## 第二章：选举委员会（第 8–11 条） -/

/-- 第 8 条第 3 款明列的委员会成员职务变动两类法定处置路径：自行终止 vs 应当免除。 -/
@[legal_model, legal_non_action] inductive CommitteeMemberChangeCause where
  | transferredOutOrDismissedOrRetired
  | positionAdjustedOrOtherUnsuitable
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive CommitteeMemberChangeEffect where
  | automaticTermination
  | mandatoryRemoval
  deriving DecidableEq, Repr

@[legal_model] def art8ChangeEffectsModel : LegalModel (List CommitteeMemberChangeEffect) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 8, "3"⟩
    "选举委员会任期五年，行使职权至新的选举委员会产生为止。选举委员会的组成人员调离本单位或者免职、退役的，其在选举委员会中担任的职务自行终止；因职务调整或者其他原因不宜继续在选举委员会中担任职务的，应当免除其在选举委员会中担任的职务。选举委员会的组成人员出缺时，应当及时增补。").literalModel
    "第 8 条第 3 款规定选举委员会任期五年并延续至新委员会产生，且严格区分调离本单位/免职/退役导致的职务自行终止，与职务调整或其他原因不宜继续任职时的应当免除程序。"
    "出缺时应当及时增补，增补程序仍循第 8 条第 1 款批准层级。"
    [.automaticTermination, .mandatoryRemoval]

@[legal_model] def art8ChangeEffectsMapping : EnumerationMapping art8ChangeEffectsModel :=
  art8ChangeEffectsModel.mapAtoms
    [("自行终止", .automaticTermination), ("应当免除其在选举委员会中担任的职务", .mandatoryRemoval)]

@[legal_model] def art8ChangeCausesModel : LegalModel (List CommitteeMemberChangeCause) :=
  art8ChangeEffectsModel.withExpected
    [.transferredOutOrDismissedOrRetired, .positionAdjustedOrOtherUnsuitable]
    "区分调离本单位/免职/退役与因职务调整或其他原因不宜继续任职两类情形。"
    "对应自行终止与应当免除两类不同程序后果。"

@[legal_model] def art8ChangeCausesMapping : EnumerationMapping art8ChangeCausesModel :=
  art8ChangeCausesModel.mapAtoms
    [("调离本单位或者免职、退役", .transferredOutOrDismissedOrRetired),
     ("因职务调整或者其他原因不宜继续在选举委员会中担任职务", .positionAdjustedOrOtherUnsuitable)]

@[legal_model] def art8TermYears : Nat := 5

/-- 第 8 条第 3 款前段：选举委员会任期五年，行使职权至新的选举委员会产生为止；
本级选举委员会已组成且新一届选举委员会尚未产生时继续行使职权，新委已产生后旧委不再继续行权。 -/
@[legal_model] def art8ContinuesExercisingAuthority
    (currentCommitteeFormed nextCommitteeFormed : FactStatus) : FactStatus :=
  FactStatus.and currentCommitteeFormed nextCommitteeFormed.not

/-- 第 8 条第 3 款末句：选举委员会的组成人员出缺时，应当及时增补；
无出缺时合规，出缺且及时增补时合规，出缺而未及时增补时违规，未决态保真。 -/
@[legal_model] def art8VacancyReplenishmentCompliant
    (memberVacant replenishedTimely : FactStatus) : FactStatus :=
  FactStatus.or memberVacant.not replenishedTimely

@[legal_model] def art8MemberChangeEffect : CommitteeMemberChangeCause → CommitteeMemberChangeEffect
  | .transferredOutOrDismissedOrRetired => .automaticTermination
  | .positionAdjustedOrOtherUnsuitable => .mandatoryRemoval

@[legal_model] def art8ApprovalValid (isPlaLevel : Bool)
    (approvedByNpcsc approvedByHigherCommittee : FactStatus) : FactStatus :=
  if isPlaLevel then approvedByNpcsc else approvedByHigherCommittee

@[legal_model] def art8Binding :
    LegalModel (Nat × (FactStatus → FactStatus → FactStatus) ×
      (FactStatus → FactStatus → FactStatus) ×
      (CommitteeMemberChangeCause → CommitteeMemberChangeEffect) ×
      (Bool → FactStatus → FactStatus → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 8, "1"⟩
    "人民解放军选举委员会的组成人员，由全国人民代表大会常务委员会批准。其他各级选举委员会的组成人员，由上一级选举委员会批准。").literalModel
    "人民解放军选举委员会组成人员由全国人大常委会批准，其他各级由上一级选举委员会批准；任期五年且在本届已组成而新委尚未产生时继续行使职权，新委产生即终止继续行权；成员出缺须及时增补；职务变动分自行终止与应当免除两轨。"
    "下级选举委员会受上级选举委员会领导（第 8 条第 2 款）。"
    (art8TermYears, art8ContinuesExercisingAuthority, art8VacancyReplenishmentCompliant,
     art8MemberChangeEffect, art8ApprovalValid)
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 8, "2"⟩ "下级选举委员会受上级选举委员会的领导。",
        .relatedProvision, "第 8 条第 2 款上下级领导关系。"⟩,
       art8ChangeEffectsModel.asRelatedSupport "第 8 条第 3 款任期、继续行权、职务变动与及时增补规则。"])

theorem art8_approval_and_termination_distinct (a b formed nextFormed vacant replenished : FactStatus) :
    art8TermYears = 5 ∧
    art8ApprovalValid true a b = a ∧
    art8ApprovalValid false a b = b ∧
    art8MemberChangeEffect .transferredOutOrDismissedOrRetired = .automaticTermination ∧
    art8MemberChangeEffect .positionAdjustedOrOtherUnsuitable = .mandatoryRemoval ∧
    (art8ContinuesExercisingAuthority formed nextFormed = .established ↔
      formed = .established ∧ nextFormed = .negated) ∧
    (art8ContinuesExercisingAuthority formed nextFormed = .negated ↔
      formed = .negated ∨ nextFormed = .established) ∧
    art8ContinuesExercisingAuthority .established .negated = .established ∧
    art8ContinuesExercisingAuthority .established .established = .negated ∧
    (art8VacancyReplenishmentCompliant vacant replenished = .established ↔
      vacant = .negated ∨ replenished = .established) ∧
    (art8VacancyReplenishmentCompliant vacant replenished = .negated ↔
      vacant = .established ∧ replenished = .negated) ∧
    art8VacancyReplenishmentCompliant .established .established = .established ∧
    art8VacancyReplenishmentCompliant .established .negated = .negated := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · cases formed <;> cases nextFormed <;> decide
  · cases formed <;> cases nextFormed <;> decide
  · cases vacant <;> cases replenished <;> decide
  · cases vacant <;> cases replenished <;> decide

/-- 第 9 条：全军选举委员会（11–19 人，主任 1、副主任 1–3）与其他各级选举委员会（7–17 人，主任 1、副主任 1–2）的精确构成算术模型。 -/
@[legal_model] structure CommitteeComposition where
  chair : Nat
  viceChairs : Nat
  members : Nat
  deriving DecidableEq, Repr

@[legal_model] def CommitteeComposition.total (c : CommitteeComposition) : Nat :=
  c.chair + c.viceChairs + c.members

@[legal_model] def art9CompositionValid (isPlaLevel : Bool) (c : CommitteeComposition) : Bool :=
  if isPlaLevel then
    decide (11 ≤ c.total ∧ c.total ≤ 19 ∧ c.chair = 1 ∧ 1 ≤ c.viceChairs ∧ c.viceChairs ≤ 3)
  else
    decide (7 ≤ c.total ∧ c.total ≤ 17 ∧ c.chair = 1 ∧ 1 ≤ c.viceChairs ∧ c.viceChairs ≤ 2)

@[legal_model] def art9Binding :
    LegalModel ((CommitteeComposition → Nat) × (Bool → CommitteeComposition → Bool)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 9, "1"⟩
    "人民解放军选举委员会由十一至十九人组成，设主任一人，副主任一至三人，委员若干人。其他各级选举委员会由七至十七人组成，设主任一人，副主任一至二人，委员若干人。").literalModel
    "以精确整数算术刻画全军选举委员会（总人数 11–19、主任 1、副主任 1–3）及其他各级选举委员会（总人数 7–17、主任 1、副主任 1–2）的法定组成边界。"
    "委员人数由总人数减去主任和副主任后自动锁定非空正整数区间（全军 7–17 人、其他各级 4–15 人）。"
    (CommitteeComposition.total, art9CompositionValid)

/-- 第 9 条算术充要与推导定理：刻画全军与其他各级选举委员会组成合法的精确充要条件，
并导出全军委员人数必落于 `[7, 17]`、其他各级委员人数必落于 `[4, 15]`。 -/
theorem art9_members_forced_positive_range (c : CommitteeComposition) :
    (art9CompositionValid true c = true ↔
      11 ≤ c.total ∧ c.total ≤ 19 ∧ c.chair = 1 ∧ 1 ≤ c.viceChairs ∧ c.viceChairs ≤ 3) ∧
    (art9CompositionValid false c = true ↔
      7 ≤ c.total ∧ c.total ≤ 17 ∧ c.chair = 1 ∧ 1 ≤ c.viceChairs ∧ c.viceChairs ≤ 2) ∧
    (art9CompositionValid true c = true → 7 ≤ c.members ∧ c.members ≤ 17) ∧
    (art9CompositionValid false c = true → 4 ≤ c.members ∧ c.members ≤ 15) := by
  rcases c with ⟨ch, vc, m⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art9CompositionValid; simp only [↓reduceIte, decide_eq_true_eq]
  · unfold art9CompositionValid; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  · intro h
    unfold art9CompositionValid CommitteeComposition.total at h
    simp only [↓reduceIte, decide_eq_true_eq] at h
    omega
  · intro h
    unfold art9CompositionValid CommitteeComposition.total at h
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    omega

example :
    art9CompositionValid true ⟨1, 3, 7⟩ = true ∧
    art9CompositionValid true ⟨1, 3, 6⟩ = false ∧
    art9CompositionValid true ⟨1, 4, 7⟩ = false ∧
    art9CompositionValid false ⟨1, 2, 4⟩ = true ∧
    art9CompositionValid false ⟨1, 3, 4⟩ = false := by
  decide

/-- 第 10 条明列的团级以上单位选举委员会六项法定办理事项。 -/
@[legal_model, legal_non_action] inductive ElectionCommitteeDuty where
  | examineCongressDeputyCredentials
  | determineElectionDate
  | publishCandidateList
  | presideOverVoting
  | determineValidityAndPublishWinners
  | presideOverRecallByElectionAndResignation
  deriving DecidableEq, Repr

@[legal_model] def art10DutiesModel : LegalModel (List ElectionCommitteeDuty) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 10, "1"⟩
    "团级以上单位的选举委员会组织、指导所属单位的选举，办理下列事项：\n\n（一）审查军人代表大会代表资格；\n\n（二）确定选举日期；\n\n（三）公布人民代表大会代表候选人名单；\n\n（四）主持本级军人代表大会或者军人大会的投票选举；\n\n（五）确定选举结果是否有效，公布当选的人民代表大会代表名单；\n\n（六）主持本级军人代表大会或者军人大会罢免和补选人民代表大会代表、接受人民代表大会代表辞职。").literalModel
    "第 10 条明列团级以上单位选举委员会办理的六项核心选举事项。"
    "各项职权的具体投票与期限规则分别由后续各章规制。"
    [.examineCongressDeputyCredentials, .determineElectionDate, .publishCandidateList,
     .presideOverVoting, .determineValidityAndPublishWinners,
     .presideOverRecallByElectionAndResignation]

@[legal_model] def art10DutiesMapping : EnumerationMapping art10DutiesModel :=
  art10DutiesModel.mapAtoms
    [("审查军人代表大会代表资格", .examineCongressDeputyCredentials),
     ("确定选举日期", .determineElectionDate),
     ("公布人民代表大会代表候选人名单", .publishCandidateList),
     ("主持本级军人代表大会或者军人大会的投票选举", .presideOverVoting),
     ("确定选举结果是否有效，公布当选的人民代表大会代表名单", .determineValidityAndPublishWinners),
     ("主持本级军人代表大会或者军人大会罢免和补选人民代表大会代表、接受人民代表大会代表辞职",
      .presideOverRecallByElectionAndResignation)]

theorem art10_duties_complete (d : ElectionCommitteeDuty) : d ∈ art10DutiesModel.expected := by
  cases d <;> decide

/-- 第 11 条：选举委员会下设办公室，设在政治工作部门，工作人员由本级选举委员会确定。 -/
@[legal_model] def art11OfficeCompliant
    (officeEstablished locatedInPoliticalWorkDept staffDeterminedBySameLevelEc : FactStatus) :
    FactStatus :=
  FactStatus.all [officeEstablished, locatedInPoliticalWorkDept, staffDeterminedBySameLevelEc]

@[legal_model] def art11Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 11, "1"⟩ "选举委员会下设办公室，具体承办本级有关选举的日常工作。").literalModel
    "选举委员会须下设办公室、设于政治工作部门且工作人员由本级选举委员会确定。"
    "办公室承办日常选举事务，不替代选举委员会的法定决定权。"
    art11OfficeCompliant
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 11, "2"⟩ "办公室设在政治工作部门，工作人员由本级选举委员会确定。",
        .relatedProvision, "第 11 条第 2 款办公室设置位置与人员确定主体。"⟩])

theorem art11_office_compliant_iff (a b c : FactStatus) :
    (art11OfficeCompliant a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (art11OfficeCompliant a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第三章：代表名额的决定和分配（第 12–14 条） -/

/-- 第 12–14 条明列的代表名额决定与分配机关分工。 -/
@[legal_model, legal_non_action] inductive QuotaAuthority where
  | npcStandingCommittee
  | plaElectionCommittee
  | localPcscAtLevel
  deriving DecidableEq, Repr

@[legal_model] def art12To14AuthoritiesModel : LegalModel (List QuotaAuthority) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 12, "1"⟩ "人民解放军应选全国人民代表大会代表的名额，由全国人民代表大会常务委员会决定。").literalModel
    "第 12–14 条确立三级名额决定与分配分工：全国人大代表总名额由全国人大常委会决定、各军队大单位名额由解放军选举委员会分配、地方县级以上名额由驻地同级人大常委会决定。"
    "中央军委直属机构参加其代管部门的选举（第 13 条后句）。"
    [.npcStandingCommittee, .plaElectionCommittee, .localPcscAtLevel]
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 13, "1"⟩
        "中央军事委员会机关部门和战区、军兵种、军事科学院、国防大学、国防科技大学等单位应选全国人民代表大会代表的名额，由人民解放军选举委员会分配。中央军事委员会直属机构参加其代管部门的选举。",
        .relatedProvision, "第 13 条全军全国人大代表名额分配与军委直属机构代管参加规则。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 14, "1"⟩ "各地驻军应选县级以上地方各级人民代表大会代表的名额，由驻地各该级人民代表大会常务委员会决定。",
        .relatedProvision, "第 14 条第 1 款地方各级代表名额决定主体。"⟩])

@[legal_model] def art12To14AuthoritiesMapping : EnumerationMapping art12To14AuthoritiesModel :=
  art12To14AuthoritiesModel.mapAtoms
    [("全国人民代表大会常务委员会", .npcStandingCommittee),
     ("人民解放军选举委员会", .plaElectionCommittee),
     ("驻地各该级人民代表大会常务委员会", .localPcscAtLevel)]

@[legal_model, legal_organization_use] def art12To14AuthoritiesOrgRefs :
    OrganizationReferences art12To14AuthoritiesMapping :=
  art12To14AuthoritiesMapping.orgRefs fun
    | .npcStandingCommittee => some (.organization CnLaw.Semantics.OrganizationAuthority.npcscIdentity.expected)
    | _ => none

/-- 第 12 条与第 14 条第 1 款：确定给定层级驻军代表名额的法定决定机关（乡级返回 `none`）。 -/
@[legal_model] def art12And14QuotaDecisionAuthority : CongressLevel → Option QuotaAuthority
  | .nationalPeoplesCongress => some .npcStandingCommittee
  | .countyLevel | .prefecturalOrAutonomousPrefecture | .provincialLevel => some .localPcscAtLevel
  | .townshipLevel => none

/-- 第 13 条：全国人大代表名额分配与中央军委直属机构通过代管部门参选核验。 -/
@[legal_model] def art13NpcQuotaAllocationValid
    (allocatedByPlaEc isCmcDirectAgency joinsAdministeringDept : FactStatus) : FactStatus :=
  let directAgencyGate :=
    match isCmcDirectAgency with
    | .established => joinsAdministeringDept
    | .negated => .established
    | .undetermined => .undetermined
  FactStatus.and allocatedByPlaEc directAgencyGate

/-- 第 14 条第 2 款：地方选举事宜由省军区（卫戍区、警备区）、军分区（警备区）、人民武装部分别与驻地人大常委会协商决定。 -/
@[legal_model] def art14LocalConsultationValid
    (quotaDecidedByLocalPcsc consultedBetweenMilitaryDistrictAndPcsc : FactStatus) : FactStatus :=
  FactStatus.and quotaDecidedByLocalPcsc consultedBetweenMilitaryDistrictAndPcsc

@[legal_model] def art12To14Binding :
    LegalModel ((CongressLevel → Option QuotaAuthority) ×
      (FactStatus → FactStatus → FactStatus → FactStatus) ×
      (FactStatus → FactStatus → FactStatus)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 14, "2"⟩
    "有关选举事宜，由省军区（卫戍区、警备区）、军分区（警备区）、人民武装部分别与驻地的人民代表大会常务委员会协商决定。").literalModel
    "整合第 12–14 条名额决定主体、全国人大名额由解放军选举委员会分配及军委直属机构代管参选、以及地方选举事宜由相应层级军事机关与驻地人大常委会协商决定规则。"
    "乡级不在本办法名额决定范围，返回 none。"
    (art12And14QuotaDecisionAuthority, art13NpcQuotaAllocationValid, art14LocalConsultationValid)
    (methods := [.literal, .systematic])
    (supporting :=
      [art12To14AuthoritiesModel.asRelatedSupport "第 12 条全国人大代表名额决定。",
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 13, "1"⟩
         "中央军事委员会机关部门和战区、军兵种、军事科学院、国防大学、国防科技大学等单位应选全国人民代表大会代表的名额，由人民解放军选举委员会分配。中央军事委员会直属机构参加其代管部门的选举。",
         .relatedProvision, "第 13 条名额分配与直属机构代管参加。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 14, "1"⟩ "各地驻军应选县级以上地方各级人民代表大会代表的名额，由驻地各该级人民代表大会常务委员会决定。",
         .relatedProvision, "第 14 条第 1 款地方名额决定。"⟩])

theorem art12_npc_quota_decided_by_npcsc (lvl : CongressLevel) :
    (art12And14QuotaDecisionAuthority lvl = some .npcStandingCommittee ↔
      lvl = .nationalPeoplesCongress) ∧
    (art12And14QuotaDecisionAuthority lvl = some .localPcscAtLevel ↔
      lvl = .countyLevel ∨ lvl = .prefecturalOrAutonomousPrefecture ∨ lvl = .provincialLevel) ∧
    (art12And14QuotaDecisionAuthority lvl = none ↔ lvl = .townshipLevel) := by
  cases lvl <;> decide

theorem art13_npc_quota_allocation_and_cmc_direct_agency (a d j : FactStatus) :
    (art13NpcQuotaAllocationValid a d j = .established ↔
      a = .established ∧ (d = .negated ∨ (d = .established ∧ j = .established))) ∧
    (art13NpcQuotaAllocationValid a d j = .negated ↔
      a = .negated ∨ (d = .established ∧ j = .negated)) := by
  cases a <;> cases d <;> cases j <;> decide

theorem art14_local_consultation_iff (q c : FactStatus) :
    (art14LocalConsultationValid q c = .established ↔ q = .established ∧ c = .established) ∧
    (art14LocalConsultationValid q c = .negated ↔ q = .negated ∨ c = .negated) := by
  cases q <;> cases c <;> decide

/-! ## 第四章：选区和选举单位（第 15–17 条） -/

/-- 第 15–16 条明列的直接选举与间接选举方式二分。 -/
@[legal_model, legal_non_action] inductive ElectionMode where
  | directByElectoralDistrict
  | indirectByServicemensCongress
  deriving DecidableEq, Repr

@[legal_model] def art15And16ModesModel : LegalModel (List ElectionMode) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 15, "1"⟩
    "驻军选举县级人民代表大会代表，由驻该行政区域的军人和参加军队选举的其他人员按选区直接选举产生。选区按该行政区域内驻军各单位的分布情况划分。").literalModel
    "县级人大代表按选区直接选举产生；设区的市、自治州、省、自治区、直辖市和全国人大代表由相应层级军人代表大会间接选举产生。"
    "乡级不在本办法范围内。"
    [.directByElectoralDistrict, .indirectByServicemensCongress]
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 16, "1"⟩ "驻军应选的设区的市、自治州、省、自治区、直辖市人民代表大会代表，由团级以上单位召开军人代表大会选举产生。",
        .relatedProvision, "第 16 条第 1 款设区的市至省级代表间接选举。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 16, "2"⟩
         "中央军事委员会机关部门和战区、军兵种、军事科学院、国防大学、国防科技大学等单位的军人代表大会，选举全国人民代表大会代表。",
         .relatedProvision, "第 16 条第 2 款全国人大代表由军委机关部门及战区军兵种等单位军人代表大会选举。"⟩])

@[legal_model] def art15And16ModesMapping : EnumerationMapping art15And16ModesModel :=
  art15And16ModesModel.mapAtoms
    [("按选区直接选举产生", .directByElectoralDistrict),
     ("召开军人代表大会选举产生", .indirectByServicemensCongress)]

/-- 第 15 条第 2 款：直接选举选区大小精确算术边界（每一选区选 1 至 3 名代表）。 -/
@[legal_model] def art15DistrictSeatCountValid (seats : Nat) : Bool :=
  decide (1 ≤ seats ∧ seats ≤ 3)

/-- 第 15–16 条：按代表层级确定直接选举或军人代表大会间接选举方式。 -/
@[legal_model] def art15And16ElectionMode : CongressLevel → Option ElectionMode
  | .countyLevel => some .directByElectoralDistrict
  | .prefecturalOrAutonomousPrefecture | .provincialLevel | .nationalPeoplesCongress =>
    some .indirectByServicemensCongress
  | .townshipLevel => none

@[legal_model] def art15And16Binding :
    LegalModel ((Nat → Bool) × (CongressLevel → Option ElectionMode)) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 15, "2"⟩ "选区的大小，按照每一选区选一名至三名代表划分。").literalModel
    "直接选举每选区应选代表严格限定为 1 至 3 名；县级采用按选区直接选举，设区的市及以上及全国人大采用军人代表大会间接选举。"
    "0 名或 4 名及以上选区划分均不符合第 15 条第 2 款。"
    (art15DistrictSeatCountValid, art15And16ElectionMode)
    (methods := [.literal, .systematic])
    (supporting :=
      [art15And16ModesModel.asRelatedSupport "第 15 条第 1 款直接选举原则。",
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 16, "1"⟩ "驻军应选的设区的市、自治州、省、自治区、直辖市人民代表大会代表，由团级以上单位召开军人代表大会选举产生。",
        .relatedProvision, "第 16 条第 1 款间接选举层级。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 16, "2"⟩
         "中央军事委员会机关部门和战区、军兵种、军事科学院、国防大学、国防科技大学等单位的军人代表大会，选举全国人民代表大会代表。",
         .relatedProvision, "第 16 条第 2 款全国人大代表间接选举。"⟩])

theorem art15_district_seats_exact_bounds (s : Nat) :
    art15DistrictSeatCountValid s = true ↔ s = 1 ∨ s = 2 ∨ s = 3 := by
  unfold art15DistrictSeatCountValid
  simp only [decide_eq_true_eq]
  omega

theorem art16_indirect_levels_exact (lvl : CongressLevel) :
    (art15And16ElectionMode lvl = some .directByElectoralDistrict ↔ lvl = .countyLevel) ∧
    (art15And16ElectionMode lvl = some .indirectByServicemensCongress ↔
      lvl = .prefecturalOrAutonomousPrefecture ∨ lvl = .provincialLevel ∨
      lvl = .nationalPeoplesCongress) ∧
    (art15And16ElectionMode lvl = none ↔ lvl = .townshipLevel) := by
  cases lvl <;> decide

/-- 第 17 条：军人代表大会代表产生层级、召集主体与五年任期。 -/
@[legal_model, legal_non_action] inductive CongressFormationTier where
  | divisionAndAbove
  | brigadeOrRegiment
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive ElectingMeetingKind where
  | lowerServicemensCongress
  | servicemensAssembly
  deriving DecidableEq, Repr

@[legal_model] def art17MeetingsModel : LegalModel (List ElectingMeetingKind) :=
  (SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 17, "1"⟩
    "人民解放军师级以上单位的军人代表大会代表，由下级军人代表大会选举产生。下级单位不召开军人代表大会的，由军人大会选举产生。").literalModel
    "师级以上单位军人代表大会代表原则上由下级军人代表大会选举产生，下级不召开军人代表大会的由军人大会选举产生；旅、团级单位代表由连和其他基层单位召开军人大会选举产生。"
    "军人代表大会由选举委员会召集，军人大会由选举委员会或者军人委员会召集，每届任期五年。"
    [.lowerServicemensCongress, .servicemensAssembly]
    (methods := [.literal, .systematic])
    (supporting :=
      [⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 17, "2"⟩ "旅、团级单位的军人代表大会代表，由连和其他基层单位召开军人大会选举产生。",
        .relatedProvision, "第 17 条第 2 款旅团级代表产生方式。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 17, "3"⟩ "军人代表大会由选举委员会召集，军人大会由选举委员会或者军人委员会召集。",
        .relatedProvision, "第 17 条第 3 款召集主体。"⟩,
       ⟨SourceText.mk ⟨.registered "cn_02_029", "2021-04-30", .ordinary 17, "4"⟩ "军人代表大会每届任期五年。军人代表大会代表任期从本届军人代表大会举行第一次会议开始，到下届军人代表大会举行第一次会议为止。",
        .relatedProvision, "第 17 条第 4 款五年任期起止点。"⟩])

@[legal_model] def art17MeetingsMapping : EnumerationMapping art17MeetingsModel :=
  art17MeetingsModel.mapAtoms
    [("下级军人代表大会", .lowerServicemensCongress), ("军人大会", .servicemensAssembly)]

@[legal_model] def art17TiersModel : LegalModel (List CongressFormationTier) :=
  art17MeetingsModel.withExpected [.divisionAndAbove, .brigadeOrRegiment]
    "第 17 条第 1–2 款区分师级以上单位与旅、团级单位两档军人代表大会代表产生机制。"
    "仅刻画两档单位层级。"

@[legal_model] def art17TiersMapping : EnumerationMapping art17TiersModel :=
  art17TiersModel.mapAtoms
    [("师级以上单位", .divisionAndAbove), ("旅、团级单位", .brigadeOrRegiment)]

@[legal_model] def art17CongressTermYears : Nat := 5

@[legal_model] def art17DeputyElectingMeeting (tier : CongressFormationTier)
    (lowerConvenesCongress : FactStatus) : Option ElectingMeetingKind :=
  match tier with
  | .brigadeOrRegiment => some .servicemensAssembly
  | .divisionAndAbove =>
    match lowerConvenesCongress with
    | .established => some .lowerServicemensCongress
    | .negated => some .servicemensAssembly
    | .undetermined => none

@[legal_model] def art17ConvenerAuthorized (isCongressMeeting : Bool)
    (convener : ElectionPresidingBody) : Bool :=
  if isCongressMeeting then
    convener != .servicemensCommittee
  else
    true

@[legal_model] def art17Binding :
    LegalModel (Nat × (CongressFormationTier → FactStatus → Option ElectingMeetingKind) ×
      (Bool → ElectionPresidingBody → Bool)) :=
  art17MeetingsModel.withExpected
    (art17CongressTermYears, art17DeputyElectingMeeting, art17ConvenerAuthorized)
    "整合第 17 条四款：代表产生会议类别、召集权限（军人委员会不得召集军人代表大会）与每届五年任期。"
    "师级以上单位下级是否召开军人代表大会未决时 fail-closed 返回 none。"

theorem art17_brigade_always_assembly_and_servicemens_committee_cannot_convene_congress
    (lc : FactStatus) (isCong : Bool) (body : ElectionPresidingBody) :
    art17DeputyElectingMeeting .brigadeOrRegiment lc = some .servicemensAssembly ∧
    art17DeputyElectingMeeting .divisionAndAbove .established = some .lowerServicemensCongress ∧
    art17DeputyElectingMeeting .divisionAndAbove .negated = some .servicemensAssembly ∧
    art17DeputyElectingMeeting .divisionAndAbove .undetermined = none ∧
    (art17ConvenerAuthorized isCong body = true ↔
      isCong = false ∨ body ≠ .servicemensCommittee) := by
  cases lc <;> cases isCong <;> cases body <;> decide

end CnLaw.Semantics.Constitutional.PlaElection.OrgAndFranchise
