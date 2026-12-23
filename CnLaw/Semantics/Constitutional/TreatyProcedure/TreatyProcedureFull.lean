import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国缔结条约程序法》全法未登记条款形式化建模（第1至4、6、10、11、13至21条）

对应全国目录 `cn_02_020`（1990年12月28日第七届全国人民代表大会常务委员会第十七次会议通过、
同日公布并自公布之日起施行）。全部引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/缔结条约程序法`。

既有仓库模块已覆盖本法第5、7、8、9、12条（其中第7条第4款与第8条第2款在
`CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`，第5、9、12条的结构缺口在
`CnLaw.Findings.NationalAudit.Constitutional`）。本模块在不修改任何既有文件的前提下，完整建模其余全部
16 条未覆盖条款（第1、2、3、4、6、10、11、13、14、15、16、17、18、19、20、21条），使《缔结条约程序法》
达到 21/21 条 100% 全覆盖。

## 核心规则与显性边界/冲突证明
1. **第3条四机关宪法分工**：国务院缔约、全国人大常委会决定批准和废除、国家主席根据常委会决定予以批准和废除、
   外交部在国务院领导下管理具体事务；国家主席无常委会决定不得单方批准或废除。
2. **第6条第2款第4项谈判与签署双读边界**：对本人参加谈判的会议或组织代表，在会议无相反约定、组织章程无相反规定时，
   阶段说仅免谈判时出证，身份说将免证延及签署。两说均待复核。
3. **第11条多边加入双轨决定与统一签署规则**：依是否属于第7条第2款范围在全国人大常委会与国务院之间分流决定权
   （未核定时保持 `.undetermined`），但两轨加入书均由外交部长签署（区别于第7条第4款主席签署+外长副署）。
4. **第14条保存机关缺口**：明列国家/政府名义双边正本与多边核证副本归外交部、部门名义双边正本归本部门，
   但字面未覆盖第2条所列“其他具有条约、协定性质的文件”。
5. **第19条比照缔结程序的传导不对称**：对于第7条第2款重要多边条约，若经第12条国务院接受方式缔结，
   依第19条比照程序其修改、废除或退出同样落入国务院决定轨道，而与第7条批准或第11条第2款第1项加入的常委会轨道分歧。
6. **第21条施行日期精确公历边界**：采用 `CnLaw.Kernel.TimePeriod.Ymd`（`1990-12-28`），非法公历日期返回 `.undetermined`。
-/

namespace CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.TreatyProcedureFull

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

/-! ## 第1条：本法自身制定依据（中华人民共和国宪法） -/

/-- 第1条所陈述的规范身份（本法 vs 其他规范性文件）。 -/
@[legal_model, legal_non_action] inductive Art1StatuteIdentity where
  | treatyProcedureLaw
  | otherNormativeInstrument
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于区分非《缔结条约程序法》本法的其他规范性文件，验证第1条陈述的是本法自身的制定依据"]
  Art1StatuteIdentity.otherNormativeInstrument

/-- 第1条所陈述的制定依据（中华人民共和国宪法 vs 其他规范依据如部门通知等）。 -/
@[legal_model, legal_non_action] inductive Art1EnactingBasis where
  | prcConstitution
  | otherNormativeBasis
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于区分非《中华人民共和国宪法》的其他规范依据（如部门通知等），验证第1条宪法依据边界"]
  Art1EnactingBasis.otherNormativeBasis

@[legal_model] def art1StatuteIdentities : LegalModel (List Art1StatuteIdentity) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 1, "1"⟩,
       "根据中华人民共和国宪法，制定本法。"⟩
      "第1条明确“本法”（《中华人民共和国缔结条约程序法》）自身的制定依据为“中华人民共和国宪法”。"
      "仅刻画本法与宪法之间的法定制定依据关系；其他规范性文件或非宪法依据（如部门通知）均不满足本条陈述。")
    [("本法", .treatyProcedureLaw)]

@[legal_model] def art1StatuteIdentityMapping :
    LegalModel.EnumerationMapping art1StatuteIdentities :=
  art1StatuteIdentities.mapAtoms [("本法", .treatyProcedureLaw)]

@[legal_model] def art1EnactingBases : LegalModel (List Art1EnactingBasis) :=
  LegalModel.ofAtoms
    (Reading.literal
      art1StatuteIdentities.reading.source
      "第1条确立本法唯一明列的制定依据为中华人民共和国宪法。"
      "具体宪法条约职权条款另见宪法第67、81、89条。")
    [("中华人民共和国宪法", .prcConstitution)]

@[legal_model] def art1EnactingBasisMapping :
    LegalModel.EnumerationMapping art1EnactingBases :=
  art1EnactingBases.mapAtoms [("中华人民共和国宪法", .prcConstitution)]

/-- 第1条制定依据核对输入（以可区分的规范身份与依据关系表达本法固定事实）。 -/
@[legal_model] structure Art1BasisFacts where
  statute : Art1StatuteIdentity
  enactingBasis : Art1EnactingBasis
  deriving DecidableEq, Repr

@[legal_model] def art1BasisValid (f : Art1BasisFacts) : FactStatus :=
  match f.statute, f.enactingBasis with
  | .treatyProcedureLaw, .prcConstitution => .established
  | _, _ => .negated

@[legal_model] def art1BasisModel : LegalModel (Art1BasisFacts → FactStatus) :=
  art1StatuteIdentities.withExpected art1BasisValid
    "第1条陈述固定规范关系：仅当规范为《缔结条约程序法》（本法）且制定依据为中华人民共和国宪法时成立；替换为其他规范或部门通知等非宪法依据时返回否定。"
    "不替代合宪性审查程序，亦不将本法制定依据泛化至其他规范性文件。"

theorem art1_basis_iff (f : Art1BasisFacts) :
    (art1BasisValid f = .established ↔
      f.statute = .treatyProcedureLaw ∧ f.enactingBasis = .prcConstitution) ∧
    (art1BasisValid f = .negated ↔
      f.statute = .otherNormativeInstrument ∨ f.enactingBasis = .otherNormativeBasis) := by
  cases f with
  | mk s b =>
    cases s <;> cases b <;> decide

/-! ## 第2条：适用范围（双边/多边 × 三类文书） -/

/-- 第2条明列的缔约方结构：双边与多边。 -/
@[legal_model, legal_non_action] inductive TreatyPartyKind where
  | bilateral
  | multilateral
  deriving DecidableEq, Repr

@[legal_model] def art2PartyKinds : LegalModel (List TreatyPartyKind) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 2, "1"⟩,
       "本法适用于中华人民共和国同外国缔结的双边和多边条约、协定和其他具有条约、协定性质的文件。"⟩
      "第2条明列双边与多边两类缔约方结构。"
      "同国际组织缔结条约和协定另由第18条衔接适用本法及有关国际组织章程。")
    [("双边", .bilateral), ("多边", .multilateral)]

@[legal_model] def art2PartyKindMapping : LegalModel.EnumerationMapping art2PartyKinds :=
  art2PartyKinds.mapAtoms [("双边", .bilateral), ("多边", .multilateral)]

/-- 第2条明列的三类受调整国际文书。 -/
@[legal_model, legal_non_action] inductive TreatyDocCategory where
  | treaty
  | agreement
  | otherTreatyNatureDoc
  deriving DecidableEq, Repr

@[legal_model] def art2DocCategories : LegalModel (List TreatyDocCategory) :=
  LegalModel.ofAtoms
    (Reading.literal
      art2PartyKinds.reading.source
      "第2条明列条约、协定和其他具有条约、协定性质的文件三类文书。"
      "与后文第5、6、9、14条仅提及条约、协定或协定的范围差异在相关条款如实保留。")
    [("条约", .treaty),
     ("协定", .agreement),
     ("其他具有条约、协定性质的文件", .otherTreatyNatureDoc)]

@[legal_model] def art2DocCategoryMapping : LegalModel.EnumerationMapping art2DocCategories :=
  art2DocCategories.mapAtoms
    [("条约", .treaty),
     ("协定", .agreement),
     ("其他具有条约、协定性质的文件", .otherTreatyNatureDoc)]

/-- 第2条适用范围输入事实。 -/
@[legal_model] structure Art2ScopeFacts where
  partyKind : TreatyPartyKind
  docCategory : TreatyDocCategory
  concludedByPRCWithForeignState : FactStatus
  deriving DecidableEq, Repr

/-- 第2条：中华人民共和国同外国缔结的双边/多边条约、协定及其他具有条约、协定性质的文件均适用本法。 -/
@[legal_model] def art2InScope (f : Art2ScopeFacts) : FactStatus :=
  let _ := (f.partyKind, f.docCategory)
  f.concludedByPRCWithForeignState

@[legal_model] def art2ScopeModel : LegalModel (Art2ScopeFacts → FactStatus) :=
  art2PartyKinds.withExpected art2InScope
    "第2条涵盖所有双边与多边的条约、协定及其他具有条约、协定性质的文件，只要系中华人民共和国同外国缔结即适用本法。"
    "同国际组织缔结的条约和协定适用第18条。"

theorem art2_all_three_categories_in_scope (p : TreatyPartyKind) (d : TreatyDocCategory)
    (c : FactStatus) :
    art2InScope ⟨p, d, c⟩ = c :=
  rfl

/-! ## 第3条：四机关缔约与批准废除权限分工 -/

/-- 第3条明列的四类缔约与批准废除机关。 -/
@[legal_model, legal_non_action] inductive Art3TreatyOrgan where
  | stateCouncil
  | npcStandingCommittee
  | presidentOfPRC
  | ministryOfForeignAffairs
  | otherOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第3条四款未明列的其他机关，用于验证缔约与批准废除越权边界"]
  Art3TreatyOrgan.otherOrgan

@[legal_model] def art3TreatyOrgans : LegalModel (List Art3TreatyOrgan) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "1"⟩,
       "中华人民共和国国务院，即中央人民政府，同外国缔结条约和协定。"⟩
      "第3条四款分别配置国务院、全国人民代表大会常务委员会、中华人民共和国主席与中华人民共和国外交部四类机关的缔约职权。"
      "注意全国人民代表大会未在第3条明列；其与《对外关系法》第10条第1款的文本张力见跨法对照模块。"
      (supporting :=
        [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "2"⟩,
          "中华人民共和国全国人民代表大会常务委员会决定同外国缔结的条约和重要协定的批准和废除。"⟩
          "第3条第2款规定全国人大常委会决定批准和废除。",
         .related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "3"⟩,
          "中华人民共和国主席根据全国人民代表大会常务委员会的决定，批准和废除同外国缔结的条约和重要协定。"⟩
          "第3条第3款规定国家主席根据常委会决定批准和废除。",
         .related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "4"⟩,
          "中华人民共和国外交部在国务院领导下管理同外国缔结条约和协定的具体事务。"⟩
          "第3条第4款规定外交部在国务院领导下管理具体事务。"]))
    [("中华人民共和国国务院", .stateCouncil),
     ("中华人民共和国全国人民代表大会常务委员会", .npcStandingCommittee),
     ("中华人民共和国主席", .presidentOfPRC),
     ("中华人民共和国外交部", .ministryOfForeignAffairs)]

@[legal_model] def art3TreatyOrganMapping : LegalModel.EnumerationMapping art3TreatyOrgans :=
  art3TreatyOrgans.mapAtoms
    [("中华人民共和国国务院", .stateCouncil),
     ("中华人民共和国全国人民代表大会常务委员会", .npcStandingCommittee),
     ("中华人民共和国主席", .presidentOfPRC),
     ("中华人民共和国外交部", .ministryOfForeignAffairs)]

/-- 第3条复用宪法已登记的国务院与中华人民共和国主席机关身份。 -/
@[legal_model, legal_organization_use] def art3TreatyOrganRefs :
    Organization.OrganizationReferences art3TreatyOrganMapping :=
  art3TreatyOrganMapping.orgRefs fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .presidentOfPRC => some (.organization CnLaw.Semantics.OrganizationAuthority.presidencyOrgId)
    | _ => none

/-- 第3条四款明列的四项法定缔约职能动作。 -/
@[legal_model, legal_action] inductive Art3TreatyRole where
  | concludeTreaties
  | decideRatificationOrAbrogation
  | ratifyOrAbrogatePursuantToDecision
  | manageSpecificAffairs
  deriving DecidableEq, Repr

@[legal_model] def art3TreatyRoles : LegalModel (List Art3TreatyRole) :=
  LegalModel.ofAtoms
    (Reading.literal
      art3TreatyOrgans.reading.source
      "第3条四款明列同外国缔结条约和协定、决定批准和废除、根据常委会决定批准和废除、管理具体事务四项职权动作。"
      "决定批准和废除（常委会）与予以批准和废除（国家主席）构成严格二步制。"
      (supporting := art3TreatyOrgans.reading.supporting))
    [("同外国缔结条约和协定", .concludeTreaties),
     ("决定同外国缔结的条约和重要协定的批准和废除", .decideRatificationOrAbrogation),
     ("批准和废除同外国缔结的条约和重要协定", .ratifyOrAbrogatePursuantToDecision),
     ("管理同外国缔结条约和协定的具体事务", .manageSpecificAffairs)]

@[legal_model] def art3TreatyRoleMapping : LegalModel.EnumerationMapping art3TreatyRoles :=
  art3TreatyRoles.mapAtoms
    [("同外国缔结条约和协定", .concludeTreaties),
     ("决定同外国缔结的条约和重要协定的批准和废除", .decideRatificationOrAbrogation),
     ("批准和废除同外国缔结的条约和重要协定", .ratifyOrAbrogatePursuantToDecision),
     ("管理同外国缔结条约和协定的具体事务", .manageSpecificAffairs)]

@[legal_model] def art3TreatyRoleConcepts :
    LegalModel (Art3TreatyRole → List Shared.ActionVocabulary.Action) :=
  art3TreatyRoles.withExpected
    (fun
      | .concludeTreaties => [.conclude]
      | .decideRatificationOrAbrogation => [.decide, .approve, .abrogate]
      | .ratifyOrAbrogatePursuantToDecision => [.approve, .abrogate]
      | .manageSpecificAffairs => [.manage])
    "将第3条四项缔约职权映射至共享动作词汇。"
    "主体专属归属与前置决定条件由 art3RoleAuthorized 严格判定。"

/-- 第3条职权行使审查输入。 -/
@[legal_model] structure Art3RoleCase where
  organ : Art3TreatyOrgan
  role : Art3TreatyRole
  npcscDecisionMade : FactStatus
  underStateCouncilLeadership : FactStatus
  deriving DecidableEq, Repr

/-- 第3条职权归属及前置条件规则：
- 国务院：缔结条约和协定；
- 全国人大常委会：决定条约和重要协定的批准和废除；
- 国家主席：必须以全国人大常委会作出决定（`npcscDecisionMade`）为前提，方得批准和废除；
- 外交部：必须在国务院领导下（`underStateCouncilLeadership`）管理具体事务。 -/
@[legal_model] def art3RoleAuthorized (c : Art3RoleCase) : FactStatus :=
  match c.organ, c.role with
  | .stateCouncil, .concludeTreaties => .established
  | .npcStandingCommittee, .decideRatificationOrAbrogation => .established
  | .presidentOfPRC, .ratifyOrAbrogatePursuantToDecision => c.npcscDecisionMade
  | .ministryOfForeignAffairs, .manageSpecificAffairs => c.underStateCouncilLeadership
  | _, _ => .negated

@[legal_model] def art3RoleModel : LegalModel (Art3RoleCase → FactStatus) :=
  art3TreatyRoles.withExpected art3RoleAuthorized
    "第3条严格区分四类机关职权：国家主席批准或废除须有全国人大常委会前置决定，外交部管理具体事务须在国务院领导下。"
    "不替代第5至12条关于核准、加入、接受及备案登记的分流规则。"

/-- 第3条全矩阵三态刻画：覆盖国务院缔约、全国人大常委会决定批准和废除、国家主席依常委会决定批准和废除、
外交部在国务院领导下管理具体事务全部四项职权及越权排除边界，并锁定未决事实不塌缩。 -/
theorem art3_role_full_characterization (c : Art3RoleCase) :
    (art3RoleAuthorized c = .established ↔
      (c.organ = .stateCouncil ∧ c.role = .concludeTreaties) ∨
      (c.organ = .npcStandingCommittee ∧ c.role = .decideRatificationOrAbrogation) ∨
      (c.organ = .presidentOfPRC ∧ c.role = .ratifyOrAbrogatePursuantToDecision ∧ c.npcscDecisionMade = .established) ∨
      (c.organ = .ministryOfForeignAffairs ∧ c.role = .manageSpecificAffairs ∧ c.underStateCouncilLeadership = .established)) ∧
    (art3RoleAuthorized c = .negated ↔
      ¬ ((c.organ = .stateCouncil ∧ c.role = .concludeTreaties) ∨
         (c.organ = .npcStandingCommittee ∧ c.role = .decideRatificationOrAbrogation) ∨
         (c.organ = .presidentOfPRC ∧ c.role = .ratifyOrAbrogatePursuantToDecision ∧ c.npcscDecisionMade ≠ .negated) ∨
         (c.organ = .ministryOfForeignAffairs ∧ c.role = .manageSpecificAffairs ∧ c.underStateCouncilLeadership ≠ .negated))) := by
  cases c with
  | mk organ role dec lead =>
    cases organ <;> cases role <;> cases dec <;> cases lead <;> decide

theorem art3_president_requires_npcsc_decision (c : Art3RoleCase) :
    (art3RoleAuthorized { c with role := .ratifyOrAbrogatePursuantToDecision } = .established ↔
      c.organ = .presidentOfPRC ∧ c.npcscDecisionMade = .established) ∧
    (art3RoleAuthorized { c with role := .ratifyOrAbrogatePursuantToDecision } = .negated ↔
      c.organ ≠ .presidentOfPRC ∨ c.npcscDecisionMade = .negated) ∧
    (art3RoleAuthorized ⟨.presidentOfPRC, .ratifyOrAbrogatePursuantToDecision, c.npcscDecisionMade, c.underStateCouncilLeadership⟩ =
      c.npcscDecisionMade) ∧
    (art3RoleAuthorized ⟨.ministryOfForeignAffairs, .manageSpecificAffairs, c.npcscDecisionMade, c.underStateCouncilLeadership⟩ =
      c.underStateCouncilLeadership) := by
  cases c with
  | mk organ _ dec lead =>
    refine ⟨?_, ?_, rfl, rfl⟩
    · cases organ <;> cases dec <;> simp [art3RoleAuthorized]
    · cases organ <;> cases dec <;> simp [art3RoleAuthorized]

theorem art3_npcsc_decides_not_ratifies_directly (dec lead : FactStatus) :
    art3RoleAuthorized ⟨.npcStandingCommittee, .decideRatificationOrAbrogation, dec, lead⟩ = .established ∧
    art3RoleAuthorized ⟨.npcStandingCommittee, .ratifyOrAbrogatePursuantToDecision, dec, lead⟩ = .negated := by
  cases dec <;> cases lead <;> decide

/-! ## 第4条：缔约的三种法定名义 -/

/-- 第4条明列的三种缔约名义。 -/
@[legal_model, legal_non_action] inductive ConcludingName where
  | prc
  | prcGovernment
  | prcGovernmentDepartment
  | otherName
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第4条未明列的其他缔约名义（如地方政府或非政府机构名义），用于检验法定名义边界"]
  ConcludingName.otherName

@[legal_model] def art4ConcludingNames : LegalModel (List ConcludingName) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 4, "1"⟩,
       "中华人民共和国以下列名义同外国缔结条约和协定：（一）中华人民共和国；（二）中华人民共和国政府；（三）中华人民共和国政府部门。"⟩
      "第4条排他列举中华人民共和国、中华人民共和国政府与中华人民共和国政府部门三种缔约名义。"
      "名义层级直接决定第5、6、9、14条的决定程序、代表委派、登记备案与正本保存规则。")
    [("中华人民共和国", .prc),
     ("中华人民共和国政府", .prcGovernment),
     ("中华人民共和国政府部门", .prcGovernmentDepartment)]

@[legal_model] def art4ConcludingNameMapping :
    LegalModel.EnumerationMapping art4ConcludingNames :=
  art4ConcludingNames.mapAtoms
    [("中华人民共和国", .prc),
     ("中华人民共和国政府", .prcGovernment),
     ("中华人民共和国政府部门", .prcGovernmentDepartment)]

@[legal_model] def art4NamePermitted : ConcludingName → FactStatus
  | .prc | .prcGovernment | .prcGovernmentDepartment => .established
  | .otherName => .negated

@[legal_model] def art4NameModel : LegalModel (ConcludingName → FactStatus) :=
  art4ConcludingNames.withExpected art4NamePermitted
    "仅第4条明列的三类名义属于法定同外国缔结条约和协定的名义。"
    "香港、澳门特别行政区依基本法以“中国香港”“中国澳门”名义对外缔结协定另受基本法规范。"

theorem art4_name_permitted_iff (n : ConcludingName) :
    (art4NamePermitted n = .established ↔ n ≠ .otherName) ∧
    (art4NamePermitted n = .negated ↔ n = .otherName) := by
  cases n <;> decide

/-! ## 第6条：代表委派、全权证书/授权证书签署与四类免具全权证书边界 -/

/-- 第6条第1款明列的证书类别。 -/
@[legal_model, legal_non_action] inductive CredentialKind where
  | fullPowers
  | authorizationCertificate
  deriving DecidableEq, Repr

@[legal_model] def art6CredentialKinds : LegalModel (List CredentialKind) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 6, "1"⟩,
       "谈判和签署条约、协定的代表按照下列程序委派：（一）以中华人民共和国名义或者中华人民共和国政府名义缔结条约、协定，由外交部或者国务院有关部门报请国务院委派代表。代表的全权证书由国务院总理签署，也可以由外交部长签署；（二）以中华人民共和国政府部门名义缔结协定，由部门首长委派代表。代表的授权证书由部门首长签署。部门首长签署以本部门名义缔结的协定，各方约定出具全权证书的，全权证书由国务院总理签署，也可以由外交部长签署。"⟩
      "第6条第1款区分国家/政府名义（或各方约定出具时）的全权证书与部门名义的授权证书两类凭证。"
      "全权证书仅由国务院总理或外交部长签署，授权证书由部门首长签署。")
    [("全权证书", .fullPowers), ("授权证书", .authorizationCertificate)]

@[legal_model] def art6CredentialKindMapping :
    LegalModel.EnumerationMapping art6CredentialKinds :=
  art6CredentialKinds.mapAtoms
    [("全权证书", .fullPowers), ("授权证书", .authorizationCertificate)]

/-- 第6条第1款明列的证书签署人。 -/
@[legal_model, legal_non_action] inductive CredentialSigner where
  | premier
  | foreignMinister
  | departmentHead
  | otherSigner
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第6条第1款未授权签署全权证书或授权证书的其他人员，用于验证越权签署反例"]
  CredentialSigner.otherSigner

@[legal_model] def art6CredentialSigners : LegalModel (List CredentialSigner) :=
  LegalModel.ofAtoms
    (Reading.literal
      art6CredentialKinds.reading.source
      "第6条第1款明列国务院总理、外交部长与部门首长三类凭证签署人。"
      "部门首长不得签署全权证书；各方约定部门首长签协定需出具全权证书时，改由总理或外交部长签署。")
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("部门首长", .departmentHead)]

@[legal_model] def art6CredentialSignerMapping :
    LegalModel.EnumerationMapping art6CredentialSigners :=
  art6CredentialSigners.mapAtoms
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("部门首长", .departmentHead)]

/-- 第6条第1款证书签发与委派审查输入。 -/
@[legal_model] structure Art6CredentialCase where
  concludingName : ConcludingName
  credential : CredentialKind
  signer : CredentialSigner
  appointedByProperAuthority : FactStatus
  deptHeadPersonallySignsAndPartiesAgreedFullPowers : FactStatus
  deriving DecidableEq, Repr

/-- 第6条第1款规则：
- 国家/政府名义：须报请国务院委派，出具全权证书，由总理或外交部长签署；
- 部门名义：若非各方约定部门首长出具全权证书情形，由部门首长委派并签署授权证书；
  若属部门首长签署本部门名义协定且各方约定出具全权证书，则出具全权证书并由总理或外交部长签署。 -/
@[legal_model] def art6CredentialValid (c : Art6CredentialCase) : FactStatus :=
  let signerIsPremierOrFM : FactStatus :=
    match c.signer with
    | .premier | .foreignMinister => .established
    | _ => .negated
  let signerIsDeptHead : FactStatus :=
    match c.signer with
    | .departmentHead => .established
    | _ => .negated
  match c.concludingName with
  | .prc | .prcGovernment =>
      match c.credential with
      | .fullPowers => c.appointedByProperAuthority.and signerIsPremierOrFM
      | .authorizationCertificate => .negated
  | .prcGovernmentDepartment =>
      match c.credential with
      | .authorizationCertificate =>
          FactStatus.all
            [c.appointedByProperAuthority, signerIsDeptHead,
             c.deptHeadPersonallySignsAndPartiesAgreedFullPowers.not]
      | .fullPowers =>
          FactStatus.all
            [c.appointedByProperAuthority, signerIsPremierOrFM,
             c.deptHeadPersonallySignsAndPartiesAgreedFullPowers]
  | .otherName => .negated

@[legal_model] def art6CredentialModel : LegalModel (Art6CredentialCase → FactStatus) :=
  art6CredentialKinds.withExpected art6CredentialValid
    "第6条第1款依缔约名义与是否约定出具全权证书严格匹配证书类型与签署人；全权证书在任何情形下均由国务院总理或外交部长签署。"
    "不含第6条第2款无须出具全权证书的免具情形（另由 art6ExemptFromFullPowers 判定）。"

/-- 第6条第2款明列的四类无须出具全权证书人员身份。 -/
@[legal_model, legal_non_action] inductive Art6ExemptPerson where
  | premier
  | foreignMinister
  | embassyHeadForHostStateTreaty
  | deptHeadForDeptAgreement
  | delegateInIntlConferenceOrOrg
  | otherPerson
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第6条第2款四项以外的人员身份，用于检验非豁免人员仍须出具全权证书"]
  Art6ExemptPerson.otherPerson

@[legal_model] def art6ExemptPersons : LegalModel (List Art6ExemptPerson) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 6, "2"⟩,
       "下列人员谈判、签署条约、协定，无须出具全权证书：（一）国务院总理、外交部长；（二）谈判、签署与驻在国缔结条约、协定的中华人民共和国驻该国使馆馆长，但是各方另有约定的除外；（三）谈判、签署以本部门名义缔结协定的中华人民共和国政府部门首长，但是各方另有约定的除外；（四）中华人民共和国派往国际会议或者派驻国际组织，并在该会议或者该组织内参加条约、协定谈判的代表，但是该会议另有约定或者该组织章程另有规定的除外。"⟩
      "第6条第2款列举四类免具全权证书人员，其中第2至4项附“另有约定/章程另有规定除外”但书；第4项原文仅明文写及“参加条约、协定谈判”，签署阶段是否免具全权证书在阶段限定读法（不及于签署）与身份限定读法（结合统领句扩张及于签署的假设）之间存在未核验分歧。"
      "使馆馆长须限于与驻在国缔结条约协定，部门首长须限于本部门名义协定，国际会议/组织代表在明文谈判范围外是否及于签署须区分阶段限定读法与身份限定扩张假设（均标为 `unverified` 交法学复核）。")
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("中华人民共和国驻该国使馆馆长", .embassyHeadForHostStateTreaty),
     ("中华人民共和国政府部门首长", .deptHeadForDeptAgreement),
     ("中华人民共和国派往国际会议或者派驻国际组织，并在该会议或者该组织内参加条约、协定谈判的代表", .delegateInIntlConferenceOrOrg)]

@[legal_model] def art6ExemptPersonMapping : LegalModel.EnumerationMapping art6ExemptPersons :=
  art6ExemptPersons.mapAtoms
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("中华人民共和国驻该国使馆馆长", .embassyHeadForHostStateTreaty),
     ("中华人民共和国政府部门首长", .deptHeadForDeptAgreement),
     ("中华人民共和国派往国际会议或者派驻国际组织，并在该会议或者该组织内参加条约、协定谈判的代表", .delegateInIntlConferenceOrOrg)]

/-- 第6条第2款涉及的两项缔约阶段动作：谈判与签署。 -/
@[legal_model, legal_action] inductive Art6StageAction where
  | negotiate
  | sign
  deriving DecidableEq, Repr

@[legal_model] def art6StageActions : LegalModel (List Art6StageAction) :=
  LegalModel.ofAtoms
    (Reading.literal
      art6ExemptPersons.reading.source
      "第6条第2款统领句列举谈判、签署两项阶段动作，而第4项原文仅写明“参加条约、协定谈判”。"
      "二者的差异构成第6条第2款的核心权限不对称边界。")
    [("谈判", .negotiate), ("签署", .sign)]

@[legal_model] def art6StageActionMapping : LegalModel.EnumerationMapping art6StageActions :=
  art6StageActions.mapAtoms [("谈判", .negotiate), ("签署", .sign)]

@[legal_model] def art6StageActionConcepts :
    LegalModel (Art6StageAction → List Shared.ActionVocabulary.Action) :=
  art6StageActions.withExpected
    (fun
      | .negotiate => [.conduct]
      | .sign => [.sign])
    "将谈判与签署分别映射至共享动作概念。"
    "是否免具全权证书由 art6ExemptFromFullPowers 判定。"

/-- 第6条第2款免具全权证书审查输入。 -/
@[legal_model] structure Art6ExemptionCase where
  person : Art6ExemptPerson
  stageAction : Art6StageAction
  partiesOrCharterProvidedOtherwise : FactStatus
  deriving DecidableEq, Repr

/-- 第6条第2款第4项关于国际会议/国际组织代表签署阶段是否免具全权证书的两种未核验读法：
- `stageNegotiationOnly`（阶段限定读法）：第4项字面仅写“参加条约、协定谈判的代表”，故豁免仅限于谈判阶段，签署不豁免；
- `identityQualifiedNegotiator`（身份限定读法）：统领句同时列明“谈判、签署”，第4项用“参加条约、协定谈判”限定代表身份，亲自参加该谈判的代表在无相反约定时谈判与签署均豁免。 -/
@[legal_auxiliary "用于并列对照第6条第2款第4项的阶段限定读法与身份限定读法，非条文明列枚举"]
inductive Art6Item4Reading where
  | stageNegotiationOnly
  | identityQualifiedNegotiator
  deriving DecidableEq, Repr

/-- 第6条第2款在给定第4项解释读法下的免具全权证书判定：
- 第1项（总理、外交部长）：谈判、签署一律无须出具全权证书，无“另有约定”但书；
- 第2、3项（使馆馆长对驻在国、部门首长对本部门协定）：谈判与签署在无相反约定时豁免；
- 第4项（派往国际会议/组织代表）：谈判在无相反约定或章程规定时两读法均豁免；签署阶段在阶段限定读法下为 `.negated`，在身份限定读法下为 `partiesOrCharterProvidedOtherwise.not`。 -/
@[legal_model] def art6ExemptUnderReading (r : Art6Item4Reading) (c : Art6ExemptionCase) : FactStatus :=
  match c.person, c.stageAction with
  | .premier, _ => .established
  | .foreignMinister, _ => .established
  | .embassyHeadForHostStateTreaty, _ => c.partiesOrCharterProvidedOtherwise.not
  | .deptHeadForDeptAgreement, _ => c.partiesOrCharterProvidedOtherwise.not
  | .delegateInIntlConferenceOrOrg, .negotiate => c.partiesOrCharterProvidedOtherwise.not
  | .delegateInIntlConferenceOrOrg, .sign =>
      match r with
      | .stageNegotiationOnly => .negated
      | .identityQualifiedNegotiator => c.partiesOrCharterProvidedOtherwise.not
  | .otherPerson, _ => .negated

/-- 第6条第2款阶段限定读法（`stageNegotiationOnly`）入口；与身份限定读法的对照见 `art6ExemptUnderReading` 与 `art6Item4Candidate`。 -/
@[legal_model] def art6ExemptFromFullPowers (c : Art6ExemptionCase) : FactStatus :=
  art6ExemptUnderReading .stageNegotiationOnly c

@[legal_model] def art6ExemptionModel : LegalModel (Art6Item4Reading → Art6ExemptionCase → FactStatus) :=
  art6ExemptPersons.withExpected art6ExemptUnderReading
    "第6条第2款第1项无条件免具全权证书；第2、3项受各方另有约定但书限制；第4项对国际会议/组织代表的签署阶段存在阶段限定读法与身份限定读法分歧，均标为 `unverified` 交法学复核。"
    "注意《维也纳条约法公约》第7条第2款（丙）项仅指“议定条约约文”，不能直接等同于一般谈判；本模型不宣称已排除统领句的身份限定读法。"

@[legal_model] def art6StageExemptionModel : LegalModel (Art6ExemptionCase → FactStatus) :=
  art6ExemptPersons.withExpected art6ExemptFromFullPowers
    "第6条第2款第4项阶段限定读法的单函数视图（与身份限定读法的并列对照见 art6ExemptionModel 与 art6Item4Candidate）。"
    "仅代表阶段限定读法，不预先排除统领句的身份限定读法。"

@[legal_model] def art6Item4Candidate (r : Art6Item4Reading) :
    Interpretation.Candidate Art6ExemptionCase where
  id := match r with
    | .stageNegotiationOnly => "treaty_procedure.art6p2_item4.stageNegotiationOnly"
    | .identityQualifiedNegotiator => "treaty_procedure.art6p2_item4.identityQualifiedNegotiator"
  provisionId := "cn_02_020#6.2"
  methods := [.literal, .systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《缔结条约程序法》第6条第2款第4项谈判与签署豁免范围对照（待法学复核）"
    scopeNote := "对照阶段限定读法（仅豁免谈判）与统领句身份限定读法（参加谈判之代表谈判签署均受但书约束）；参考《维也纳条约法公约》第7条第2款（丙）项议定约文规则"
  }
  status := .unverified
  applies := fun c =>
    c.person = .delegateInIntlConferenceOrOrg ∧ c.partiesOrCharterProvidedOtherwise = .negated
  holds := fun c => art6ExemptUnderReading r c = .established

@[legal_model] def art6Item4CandidateModel :
    LegalModel (Art6Item4Reading → Interpretation.Candidate Art6ExemptionCase) :=
  art6ExemptPersons.withExpected art6Item4Candidate
    "并列登记第6条第2款第4项的阶段限定与身份限定两种未核验读法，交法学复核。"
    "不预先裁断签署阶段是否必然排除豁免。"

/-- 阶段限定读法全分支三态刻画定理：在 `stageNegotiationOnly` 读法下完整刻画全部人员与阶段动作边界。 -/
theorem art6_item4_negotiate_only_asymmetry (optOut : FactStatus) :
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .sign, optOut⟩ = .negated ∧
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .negotiate, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.embassyHeadForHostStateTreaty, .sign, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.embassyHeadForHostStateTreaty, .negotiate, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.deptHeadForDeptAgreement, .sign, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.deptHeadForDeptAgreement, .negotiate, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.premier, .sign, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.premier, .negotiate, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.foreignMinister, .sign, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.foreignMinister, .negotiate, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.otherPerson, .sign, optOut⟩ = .negated ∧
    art6ExemptFromFullPowers ⟨.otherPerson, .negotiate, optOut⟩ = .negated := by
  cases optOut <;> decide

/-- 第6条第2款第4项双读法全称刻画与形式化分歧定理（留交法学复核）：
两读法在非第4项人员及第4项谈判阶段完全一致；仅在国际会议/组织代表签署阶段且无相反约定时，
阶段限定读法为 `.negated`、身份限定读法为 `.established`，构成非空真 `Interpretation.DisagreeOn`。 -/
theorem art6_item4_dual_reading_disagree (c : Art6ExemptionCase) :
    (art6ExemptUnderReading .identityQualifiedNegotiator c = .established ↔
      c.person = .premier ∨ c.person = .foreignMinister ∨
      ((c.person = .embassyHeadForHostStateTreaty ∨ c.person = .deptHeadForDeptAgreement ∨
        c.person = .delegateInIntlConferenceOrOrg) ∧
       c.partiesOrCharterProvidedOtherwise = .negated)) ∧
    (art6ExemptUnderReading .identityQualifiedNegotiator c = .negated ↔
      c.person = .otherPerson ∨
      ((c.person = .embassyHeadForHostStateTreaty ∨ c.person = .deptHeadForDeptAgreement ∨
        c.person = .delegateInIntlConferenceOrOrg) ∧
       c.partiesOrCharterProvidedOtherwise = .established)) ∧
    Interpretation.DisagreeOn
      (fun x : Art6ExemptionCase =>
        x.person = .delegateInIntlConferenceOrOrg ∧ x.partiesOrCharterProvidedOtherwise = .negated)
      (art6Item4Candidate .stageNegotiationOnly).holds
      (art6Item4Candidate .identityQualifiedNegotiator).holds := by
  refine ⟨?_, ?_, ?_⟩
  · cases c with | mk p act opt => cases p <;> cases act <;> cases opt <;> decide
  · cases c with | mk p act opt => cases p <;> cases act <;> cases opt <;> decide
  · refine ⟨⟨.delegateInIntlConferenceOrOrg, .sign, .negated⟩, ⟨rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
    · simp only [art6Item4Candidate]; decide
    · simp only [art6Item4Candidate]; decide

theorem art6_exemption_full_characterization (c : Art6ExemptionCase) :
    (art6ExemptFromFullPowers c = .established ↔
      c.person = .premier ∨ c.person = .foreignMinister ∨
      ((c.person = .embassyHeadForHostStateTreaty ∨ c.person = .deptHeadForDeptAgreement ∨
        (c.person = .delegateInIntlConferenceOrOrg ∧ c.stageAction = .negotiate)) ∧
       c.partiesOrCharterProvidedOtherwise = .negated)) ∧
    (art6ExemptFromFullPowers c = .negated ↔
      c.person = .otherPerson ∨
      (c.person = .delegateInIntlConferenceOrOrg ∧ c.stageAction = .sign) ∨
      ((c.person = .embassyHeadForHostStateTreaty ∨ c.person = .deptHeadForDeptAgreement ∨
        (c.person = .delegateInIntlConferenceOrOrg ∧ c.stageAction = .negotiate)) ∧
       c.partiesOrCharterProvidedOtherwise = .established)) := by
  cases c with
  | mk p act opt =>
    cases p <;> cases act <;> cases opt <;> decide

theorem art6_credential_full_characterization (c : Art6CredentialCase) :
    (art6CredentialValid c = .established ↔
      c.appointedByProperAuthority = .established ∧
      (((c.concludingName = .prc ∨ c.concludingName = .prcGovernment) ∧
        c.credential = .fullPowers ∧ (c.signer = .premier ∨ c.signer = .foreignMinister)) ∨
       (c.concludingName = .prcGovernmentDepartment ∧
        ((c.credential = .authorizationCertificate ∧ c.signer = .departmentHead ∧
          c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .negated) ∨
         (c.credential = .fullPowers ∧ (c.signer = .premier ∨ c.signer = .foreignMinister) ∧
          c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .established))))) ∧
    (art6CredentialValid c = .negated ↔
      c.concludingName = .otherName ∨
      ((c.concludingName = .prc ∨ c.concludingName = .prcGovernment) ∧
        (c.credential = .authorizationCertificate ∨
         c.appointedByProperAuthority = .negated ∨
         (c.signer ≠ .premier ∧ c.signer ≠ .foreignMinister))) ∨
      (c.concludingName = .prcGovernmentDepartment ∧
        ((c.credential = .authorizationCertificate ∧
          (c.appointedByProperAuthority = .negated ∨ c.signer ≠ .departmentHead ∨
           c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .established)) ∨
         (c.credential = .fullPowers ∧
          (c.appointedByProperAuthority = .negated ∨ (c.signer ≠ .premier ∧ c.signer ≠ .foreignMinister) ∨
           c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .negated))))) := by
  cases c with
  | mk nm cred sgn app agreed =>
    cases nm <;> cases cred <;> cases sgn <;> cases app <;> cases agreed <;> decide

/-! ## 第10条：缔约双方国内生效程序不同时的相互通知生效与外交部办理 -/

/-- 第10条第2款按第7、8、9条分流的国内程序类型。 -/
@[legal_model, legal_non_action] inductive Art10DomesticStep where
  | ratificationArt7
  | approvalArt8
  | filingArt9
  | registrationArt9
  deriving DecidableEq, Repr

@[legal_model] def art10DomesticSteps : LegalModel (List Art10DomesticStep) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 10, "2"⟩,
       "前款所列条约、协定签署后，应当区别情况依照本法第七条、第八条、第九条的规定办理批准、核准、备案或者登记手续。通知照会的手续由外交部办理。"⟩
      "第10条第2款明确异种国内程序条约签署后仍须按第7至9条办理批准、核准、备案或者登记手续，并由外交部统一办理通知照会。"
      "不代替第7至9条自身对各类文书的适用范围判断。")
    [("批准", .ratificationArt7),
     ("核准", .approvalArt8),
     ("备案", .filingArt9),
     ("登记", .registrationArt9)]

@[legal_model] def art10DomesticStepMapping : LegalModel.EnumerationMapping art10DomesticSteps :=
  art10DomesticSteps.mapAtoms
    [("批准", .ratificationArt7),
     ("核准", .approvalArt8),
     ("备案", .filingArt9),
     ("登记", .registrationArt9)]

/-- 第10条异种国内程序生效审查输入。 -/
@[legal_model] structure Art10Facts where
  partiesDomesticProceduresDiffer : FactStatus
  domesticStep : Art10DomesticStep
  chinaCompletedApplicableStep : FactStatus
  otherPartyCompletedDomesticStep : FactStatus
  mutualDiplomaticNotesExchanged : FactStatus
  notesHandledByMFA : FactStatus
  deriving DecidableEq, Repr

/-- 第10条两款分开输出：
- `para1EntryIntoForceMet`（第1款生效事实）：双方国内程序不同、均完成各自国内法律程序并以外交照会方式相互通知；
- `para2MfaNotesHandlingMet`（第2款办理职责）：通知照会手续是否由外交部办理；
- `combinedSystematicCompliant`（体系综合读法）：将第2款外交部办理手续并入第1款生效事实的合取（是否影响条约生效须另行法学复核）。 -/
@[legal_model] structure Art10Outcome where
  para1EntryIntoForceMet : FactStatus
  para2MfaNotesHandlingMet : FactStatus
  combinedSystematicCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第10条第1款生效事实与第2款办理机关职责的两种未核验读法对照。 -/
@[legal_auxiliary "用于并列对照第10条第1款生效事实独立判定与将第2款办理机关合取入生效前提的体系读法，非条文明列枚举"]
inductive Art10EffectReading where
  | para1FactsSufficientForEntry
  | systematicRequiresMfaHandling
  deriving DecidableEq, Repr

/-- 第10条规则：分开判定第1款生效事实（不因办理机关材料待核而变待）与第2款外交部办理职责，并给出体系综合合取结果供对照。 -/
@[legal_model] def art10Evaluate (f : Art10Facts) : Art10Outcome :=
  let _ := f.domesticStep
  let p1 := FactStatus.all
    [f.partiesDomesticProceduresDiffer,
     f.chinaCompletedApplicableStep,
     f.otherPartyCompletedDomesticStep,
     f.mutualDiplomaticNotesExchanged]
  { para1EntryIntoForceMet := p1
    para2MfaNotesHandlingMet := f.notesHandledByMFA
    combinedSystematicCompliant := p1.and f.notesHandledByMFA }

/-- 在给定读法下判定第10条生效结果。 -/
@[legal_model] def art10EffectiveUnderReading (r : Art10EffectReading) (f : Art10Facts) : FactStatus :=
  match r with
  | .para1FactsSufficientForEntry => (art10Evaluate f).para1EntryIntoForceMet
  | .systematicRequiresMfaHandling => (art10Evaluate f).combinedSystematicCompliant

@[legal_model] def art10Model : LegalModel (Art10Facts → Art10Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 10, "1"⟩,
     "缔约双方为使同一条约、协定生效需要履行的国内法律程序不同的，该条约、协定于缔约双方完成各自法律程序并以外交照会方式相互通知后生效。"⟩
    "第10条第1款规定双方完成各自国内法律程序并以外交照会相互通知即生效，第2款分配外交部办理通知照会手续职责；模型将两款分开输出，并列第1款独立生效与体系综合合规两种读法。"
    "将第2款办理机关程序合法性作为第1款条约生效前提需另行体系解释依据，留交法学复核；条约本身对生效日期另有延迟约定的，另依条约原文确定。"
    art10Evaluate
    (methods := [.literal, .systematic])
    (supporting := [.related art10DomesticSteps.reading.source "第10条第2款规定国内步骤分流及外交部办理通知照会。"])
    (externalFacts := ["双方国内程序是否不同、各自程序是否完成、是否以外交照会相互通知及是否由外交部办理。"])

@[legal_model] def art10EffectCandidate (r : Art10EffectReading) :
    Interpretation.Candidate Art10Facts where
  id := match r with
    | .para1FactsSufficientForEntry => "treaty_procedure.art10.para1FactsSufficient"
    | .systematicRequiresMfaHandling => "treaty_procedure.art10.systematicRequiresMfa"
  provisionId := "cn_02_020#10.1"
  methods := [.literal, .systematic]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "《缔结条约程序法》第10条第1款生效事实与第2款办理职责关系对照（待法学复核）"
    scopeNote := "对照第1款生效事实独立齐备与将第2款外交部办理作为生效前提的体系读法"
  }
  status := .unverified
  applies := fun f =>
    f.partiesDomesticProceduresDiffer = .established ∧
    f.chinaCompletedApplicableStep = .established ∧
    f.otherPartyCompletedDomesticStep = .established ∧
    f.mutualDiplomaticNotesExchanged = .established
  holds := fun f => art10EffectiveUnderReading r f = .established

@[legal_model] def art10EffectCandidateModel :
    LegalModel (Art10EffectReading → Interpretation.Candidate Art10Facts) :=
  art10Model.withExpected art10EffectCandidate
    "并列登记第10条第1款独立生效与体系合并第2款办理职责两种未核验读法，交法学复核。"
    "不预先裁断程序办理瑕疵对条约国际法/国内法生效的效力后果。"

theorem art10_effective_iff (f : Art10Facts) :
    ((art10Evaluate f).para1EntryIntoForceMet = .established ↔
      f.partiesDomesticProceduresDiffer = .established ∧
      f.chinaCompletedApplicableStep = .established ∧
      f.otherPartyCompletedDomesticStep = .established ∧
      f.mutualDiplomaticNotesExchanged = .established) ∧
    ((art10Evaluate f).para1EntryIntoForceMet = .negated ↔
      f.partiesDomesticProceduresDiffer = .negated ∨
      f.chinaCompletedApplicableStep = .negated ∨
      f.otherPartyCompletedDomesticStep = .negated ∨
      f.mutualDiplomaticNotesExchanged = .negated) ∧
    ((art10Evaluate f).para2MfaNotesHandlingMet = f.notesHandledByMFA) ∧
    ((art10Evaluate f).combinedSystematicCompliant = .established ↔
      f.partiesDomesticProceduresDiffer = .established ∧
      f.chinaCompletedApplicableStep = .established ∧
      f.otherPartyCompletedDomesticStep = .established ∧
      f.mutualDiplomaticNotesExchanged = .established ∧
      f.notesHandledByMFA = .established) ∧
    ((art10Evaluate f).combinedSystematicCompliant = .negated ↔
      f.partiesDomesticProceduresDiffer = .negated ∨
      f.chinaCompletedApplicableStep = .negated ∨
      f.otherPartyCompletedDomesticStep = .negated ∨
      f.mutualDiplomaticNotesExchanged = .negated ∨
      f.notesHandledByMFA = .negated) ∧
    Interpretation.DisagreeOn
      (fun x : Art10Facts =>
        x.partiesDomesticProceduresDiffer = .established ∧
        x.chinaCompletedApplicableStep = .established ∧
        x.otherPartyCompletedDomesticStep = .established ∧
        x.mutualDiplomaticNotesExchanged = .established)
      (art10EffectCandidate .para1FactsSufficientForEntry).holds
      (art10EffectCandidate .systematicRequiresMfaHandling).holds := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [art10Evaluate, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art10Evaluate, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · simp only [art10Evaluate, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]
  · simp only [art10Evaluate, fs_and_eq_negated_iff, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]
  · refine ⟨⟨.established, .ratificationArt7, .established, .established, .established, .undetermined⟩,
      ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp only [art10EffectCandidate]; decide
    · simp only [art10EffectCandidate]; decide

/-! ## 第11条：加入多边条约和协定的双轨决定权与外交部长统一签署加入书 -/

/-- 第11条加入决定机关与签署人审查输入。 -/
@[legal_model] structure Art11AccessionFacts where
  isMultilateral : FactStatus
  withinArt7Para2Scope : FactStatus
  mfaReviewedAndProposed : FactStatus
  stateCouncilReviewed : FactStatus
  npcscDecidedAccession : FactStatus
  stateCouncilDecidedAccession : FactStatus
  instrumentSigner : CredentialSigner
  handledByMFA : FactStatus
  deriving DecidableEq, Repr

/-- 第11条规则：
- 属于第7条第2款范围的多边条约和重要协定：外交部（或有关部门会同外交部）审查建议 → 国务院审核提请 → 全国人大常委会决定加入；
- 不属于第7条第2款范围的多边条约和协定：外交部（或有关部门会同外交部）审查建议 → 国务院决定加入；
- 若 `withinArt7Para2Scope` 为 `.undetermined`，保持 `.undetermined`（绝不坍缩为否定）；
- **两轨的加入书均由外交部长签署**（`instrumentSigner = .foreignMinister`）且具体手续由外交部办理。 -/
@[legal_model] def art11AccessionValid (f : Art11AccessionFacts) : FactStatus :=
  let signerIsFM : FactStatus :=
    match f.instrumentSigner with
    | .foreignMinister => .established
    | _ => .negated
  let decisionTrack : FactStatus :=
    match f.withinArt7Para2Scope with
    | .established => f.stateCouncilReviewed.and f.npcscDecidedAccession
    | .negated => f.stateCouncilDecidedAccession
    | .undetermined => .undetermined
  FactStatus.all [f.isMultilateral, f.mfaReviewedAndProposed, decisionTrack, signerIsFM, f.handledByMFA]

@[legal_model] def art11Model : LegalModel (Art11AccessionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 11, "1"⟩,
     "加入多边条约和协定，分别由全国人民代表大会常务委员会或者国务院决定。"⟩
    "第11条按是否属于第7条第2款范围在常委会与国务院之间划分加入决定权，但两项分支的加入书均由外交部长签署并由外交部办理手续，区别于第7条第4款批准书由主席签署、外交部长副署。"
    "仅限多边条约和协定的加入程序；不适用于双边条约。"
    art11AccessionValid
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 11, "2"⟩,
        "加入多边条约和协定的程序如下：（一）加入属于本法第七条第二款所列范围的多边条约和重要协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院审核；由国务院提请全国人民代表大会常务委员会作出加入的决定。加入书由外交部长签署，具体手续由外交部办理；（二）加入不属于本法第七条第二款所列范围的多边条约、协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院作出加入的决定。加入书由外交部长签署，具体手续由外交部办理。"⟩
        "第11条第2款两项规定分流程序及外交部长签署加入书。"])
    (externalFacts := ["条约是否属多边、是否落入第7条第2款范围、审查审核决定流程、加入书签署人与办理机关。"])

theorem art11_item1_requires_npcsc_and_fm_signature (f : Art11AccessionFacts)
    (hScope : f.withinArt7Para2Scope = .established) :
    (art11AccessionValid f = .established ↔
      f.isMultilateral = .established ∧
      f.mfaReviewedAndProposed = .established ∧
      f.stateCouncilReviewed = .established ∧
      f.npcscDecidedAccession = .established ∧
      f.instrumentSigner = .foreignMinister ∧
      f.handledByMFA = .established) ∧
    (art11AccessionValid f = .negated ↔
      f.isMultilateral = .negated ∨
      f.mfaReviewedAndProposed = .negated ∨
      f.stateCouncilReviewed = .negated ∨
      f.npcscDecidedAccession = .negated ∨
      f.instrumentSigner ≠ .foreignMinister ∨
      f.handledByMFA = .negated) := by
  constructor
  · unfold art11AccessionValid
    rw [hScope]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, FactStatus.and_eq_established_iff]
    cases f.instrumentSigner <;> simp [and_assoc]
  · unfold art11AccessionValid
    rw [hScope]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_and_eq_negated_iff]
    cases f.instrumentSigner <;> simp [or_assoc]

theorem art11_item2_requires_state_council_and_fm_signature (f : Art11AccessionFacts)
    (hScope : f.withinArt7Para2Scope = .negated) :
    (art11AccessionValid f = .established ↔
      f.isMultilateral = .established ∧
      f.mfaReviewedAndProposed = .established ∧
      f.stateCouncilDecidedAccession = .established ∧
      f.instrumentSigner = .foreignMinister ∧
      f.handledByMFA = .established) ∧
    (art11AccessionValid f = .negated ↔
      f.isMultilateral = .negated ∨
      f.mfaReviewedAndProposed = .negated ∨
      f.stateCouncilDecidedAccession = .negated ∨
      f.instrumentSigner ≠ .foreignMinister ∨
      f.handledByMFA = .negated) := by
  constructor
  · unfold art11AccessionValid
    rw [hScope]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    cases f.instrumentSigner <;> simp
  · unfold art11AccessionValid
    rw [hScope]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    cases f.instrumentSigner <;> simp

/-- 第11条范围待核分支的全称三态充要定理（不预设审查建议或其他前提为已核定）：
对任意满足 `f.withinArt7Para2Scope = .undetermined` 的输入：
1. 返回 `.negated` 当且仅当多边性、审查建议、外交部长签署或外交部办理四项中任一明确失败；
2. 其余全部组合（含范围与审查建议同时待核的见证）均返回 `.undetermined`；
3. 永不返回 `.established`（绝不绕过范围审查直接走国务院轨或常委会轨）。 -/
theorem art11_unknown_scope_never_collapses_to_state_council_track (f : Art11AccessionFacts)
    (hScope : f.withinArt7Para2Scope = .undetermined) :
    (art11AccessionValid f = .negated ↔
      f.isMultilateral = .negated ∨
      f.mfaReviewedAndProposed = .negated ∨
      f.instrumentSigner ≠ .foreignMinister ∨
      f.handledByMFA = .negated) ∧
    (art11AccessionValid f = .undetermined ↔
      f.isMultilateral ≠ .negated ∧
      f.mfaReviewedAndProposed ≠ .negated ∧
      f.instrumentSigner = .foreignMinister ∧
      f.handledByMFA ≠ .negated) ∧
    (art11AccessionValid f ≠ .established) := by
  cases f with
  | mk multi scope rev scRev npcsc scDec sgn mfa =>
    dsimp at hScope
    subst hScope
    unfold art11AccessionValid
    dsimp
    cases multi <;> cases rev <;> cases sgn <;> cases mfa <;> decide

/-! ## 第13条：双边条约、协定的作准文字及单一通用文字例外 -/

/-- 第13条第1款明列的附加第三国文字的三种法定定位。 -/
@[legal_model, legal_non_action] inductive Art13ThirdLanguageRole where
  | equallyAuthenticThird
  | referenceOnlyUnofficial
  | prevailingOnDivergence
  deriving DecidableEq, Repr

@[legal_model] def art13ThirdLanguageRoles : LegalModel (List Art13ThirdLanguageRole) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 13, "1"⟩,
       "中华人民共和国同外国缔结的双边条约、协定，以中文和缔约另一方的官方文字写成，两种文本同等作准；必要时，可以附加使用缔约双方同意的一种第三国文字，作为同等作准的第三种正式文本或者作为起参考作用的非正式文本；经缔约双方同意，也可以规定对条约、协定的解释发生分歧时，以该第三种文本为准。"⟩
      "第13条第1款对附加使用的第三国文字规定三种可选法律地位：同等作准正式文本、参考用非正式文本、解释分歧时作准文本。"
      "采用上述任一第三种文本定位均须经缔约双方同意。")
    [("同等作准的第三种正式文本", .equallyAuthenticThird),
     ("起参考作用的非正式文本", .referenceOnlyUnofficial),
     ("解释发生分歧时，以该第三种文本为准", .prevailingOnDivergence)]

@[legal_model] def art13ThirdLanguageRoleMapping :
    LegalModel.EnumerationMapping art13ThirdLanguageRoles :=
  art13ThirdLanguageRoles.mapAtoms
    [("同等作准的第三种正式文本", .equallyAuthenticThird),
     ("起参考作用的非正式文本", .referenceOnlyUnofficial),
     ("解释发生分歧时，以该第三种文本为准", .prevailingOnDivergence)]

/-- 第13条作准文字、附加第三国文字及优先约定与单一通用文字例外审查输入。 -/
@[legal_model] structure Art13LanguageFacts where
  hasChineseAndOtherOfficialEquallyAuthentic : FactStatus
  usesSingleWidelyUsedIntlLanguageOnly : FactStatus
  isSpecificBusinessAgreement : FactStatus
  isTreatyWithIntlOrg : FactStatus
  agreedByPartiesOrIOCharter : FactStatus
  necessityForThirdLanguage : FactStatus
  partiesConsentAddThirdLanguage : FactStatus
  thirdLanguageRole : Art13ThirdLanguageRole
  partiesConsentThirdTextPrevails : FactStatus
  deriving DecidableEq, Repr

/-- 第13条分开输出：
- `baseTextOrPara2ExceptionMet`：基本双文本同等作准或第2款单一国际通用文字例外成立；
- `thirdTextAdditionPermitted`：必要时且经缔约双方同意在双文本基础上附加第三种文字（作为同等作准正式文本或参考非正式文本）；
- `thirdTextRoleAuthorized`：按 `thirdLanguageRole` 校验所选定位——正式文本或参考文本须满足添加前提，解释分歧优先作准须另具 `partiesConsentThirdTextPrevails`；
- `thirdTextPrevailingAgreed`：独立核验对解释分歧时以第三种文本为准的专门双方同意（不能由同意添加直接推出优先，证据缺失保留 `.undetermined`）。 -/
@[legal_model] structure Art13Outcome where
  baseTextOrPara2ExceptionMet : FactStatus
  thirdTextAdditionPermitted : FactStatus
  thirdTextRoleAuthorized : FactStatus
  thirdTextPrevailingAgreed : FactStatus
  deriving DecidableEq, Repr

/-- 第13条规则：分开判定双文本原则与第2款单语例外、附加第三种文字的必要性与双方同意、正式/参考定位以及解释分歧以第三文本为准的独立双方同意。 -/
@[legal_model] def art13Evaluate (f : Art13LanguageFacts) : Art13Outcome :=
  let para2Exception :=
    FactStatus.all
      [f.usesSingleWidelyUsedIntlLanguageOnly,
       f.isSpecificBusinessAgreement.or f.isTreatyWithIntlOrg,
       f.agreedByPartiesOrIOCharter]
  let baseOk := f.hasChineseAndOtherOfficialEquallyAuthentic.or para2Exception
  let addOk := FactStatus.all
    [f.hasChineseAndOtherOfficialEquallyAuthentic,
     f.necessityForThirdLanguage,
     f.partiesConsentAddThirdLanguage]
  let prevOk := addOk.and f.partiesConsentThirdTextPrevails
  let roleOk := match f.thirdLanguageRole with
    | .equallyAuthenticThird | .referenceOnlyUnofficial => addOk
    | .prevailingOnDivergence => prevOk
  { baseTextOrPara2ExceptionMet := baseOk
    thirdTextAdditionPermitted := addOk
    thirdTextRoleAuthorized := roleOk
    thirdTextPrevailingAgreed := prevOk }

@[legal_model] def art13LanguageModel : LegalModel (Art13LanguageFacts → Art13Outcome) :=
  LegalModel.literal
    art13ThirdLanguageRoles.reading.source
    "第13条以中文本与缔约另一方官方文字同等作准为原则；附加第三种文字须具备必要性及双方同意（区分同等作准正式文本与参考非正式文本）；约定解释分歧时以第三种文本为准须另经双方明确同意；第2款单一通用文字例外限于具体业务协定或同国际组织缔结且经同意或章程规定。"
    "不涵盖多边条约由多边文本自身决定的作准文字安排；同意添加第三种文字不自动推出解释分歧时以该第三种文本为准。"
    art13Evaluate
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 13, "2"⟩,
        "某些属于具体业务事项的协定，以及同国际组织缔结的条约、协定，经缔约双方同意或者依照有关国际组织章程的规定，也可以只使用国际上较通用的一种文字。"⟩
        "第13条第2款规定单一国际通用文字的严格例外条件。"])
    (externalFacts := [
      "是否具备同等作准的中文和对方官方文本",
      "第2款单语例外：是否属具体业务协定或同国际组织缔结、是否获双方同意或章程规定",
      "附加第三种文字：是否存在必要、双方是否同意添加、所选定位以及是否另行同意解释分歧时以第三种文本为准"
    ])

/-- 第 13 条登记模型出口与核心计算函数逐点一致，防止登记模型出口被单边替换。 -/
theorem art13_language_model_expected_eq (f : Art13LanguageFacts) :
    art13LanguageModel.expected f = art13Evaluate f :=
  rfl

theorem art13_language_iff (f : Art13LanguageFacts) :
    ((art13LanguageModel.expected f).baseTextOrPara2ExceptionMet = .established ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .established ∨
      (f.usesSingleWidelyUsedIntlLanguageOnly = .established ∧
       (f.isSpecificBusinessAgreement = .established ∨ f.isTreatyWithIntlOrg = .established) ∧
       f.agreedByPartiesOrIOCharter = .established)) ∧
    ((art13LanguageModel.expected f).baseTextOrPara2ExceptionMet = .negated ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .negated ∧
      (f.usesSingleWidelyUsedIntlLanguageOnly = .negated ∨
       (f.isSpecificBusinessAgreement = .negated ∧ f.isTreatyWithIntlOrg = .negated) ∨
       f.agreedByPartiesOrIOCharter = .negated)) ∧
    ((art13LanguageModel.expected f).thirdTextAdditionPermitted = .established ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .established ∧
      f.necessityForThirdLanguage = .established ∧
      f.partiesConsentAddThirdLanguage = .established) ∧
    ((art13LanguageModel.expected f).thirdTextAdditionPermitted = .negated ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .negated ∨
      f.necessityForThirdLanguage = .negated ∨
      f.partiesConsentAddThirdLanguage = .negated) ∧
    ((art13LanguageModel.expected f).thirdTextPrevailingAgreed = .established ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .established ∧
      f.necessityForThirdLanguage = .established ∧
      f.partiesConsentAddThirdLanguage = .established ∧
      f.partiesConsentThirdTextPrevails = .established) ∧
    ((art13LanguageModel.expected f).thirdTextPrevailingAgreed = .negated ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .negated ∨
      f.necessityForThirdLanguage = .negated ∨
      f.partiesConsentAddThirdLanguage = .negated ∨
      f.partiesConsentThirdTextPrevails = .negated) ∧
    ((art13LanguageModel.expected f).thirdTextRoleAuthorized =
      match f.thirdLanguageRole with
      | .equallyAuthenticThird | .referenceOnlyUnofficial => (art13LanguageModel.expected f).thirdTextAdditionPermitted
      | .prevailingOnDivergence => (art13LanguageModel.expected f).thirdTextPrevailingAgreed) := by
  simp only [art13_language_model_expected_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases f with
    | mk bi sng biz io ag _ _ _ _ =>
      unfold art13Evaluate
      dsimp
      cases bi <;> cases sng <;> cases biz <;> cases io <;> cases ag <;> decide
  · cases f with
    | mk bi sng biz io ag _ _ _ _ =>
      unfold art13Evaluate
      dsimp
      cases bi <;> cases sng <;> cases biz <;> cases io <;> cases ag <;> decide
  · simp only [art13Evaluate, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art13Evaluate, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · simp only [art13Evaluate, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]
  · simp only [art13Evaluate, fs_and_eq_negated_iff, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]
  · cases hrole : f.thirdLanguageRole <;> simp [art13Evaluate, hrole]

theorem art13_single_language_barred_for_general_bilateral_treaty
    (agreed nec addC prevC : FactStatus) (role : Art13ThirdLanguageRole) :
    (art13LanguageModel.expected ⟨.negated, .established, .negated, .negated, agreed, nec, addC, role, prevC⟩).baseTextOrPara2ExceptionMet = .negated ∧
    -- 固定双文本合格、有必要且双方同意添加第三种文字，经登记模型出口验证优先地位严格随 partiesConsentThirdTextPrevails（真/否/待）变化
    (art13LanguageModel.expected ⟨.established, .negated, .negated, .negated, .negated, .established, .established, .prevailingOnDivergence, prevC⟩).thirdTextPrevailingAgreed = prevC ∧
    (art13LanguageModel.expected ⟨.established, .negated, .negated, .negated, .negated, .established, .established, .prevailingOnDivergence, prevC⟩).thirdTextRoleAuthorized = prevC := by
  simp only [art13_language_model_expected_eq]
  refine ⟨?_, ?_, ?_⟩
  · unfold art13Evaluate; dsimp; cases agreed <;> decide
  · unfold art13Evaluate; dsimp; cases prevC <;> decide
  · unfold art13Evaluate; dsimp; cases prevC <;> decide

/-! ## 第14条：条约、协定正本与核证副本保存机关（区分文本资格与“其他具有条约性质文件”文本缺口） -/

/-- 第14条保存机关及资格状态输出：严格区分法定明列保存机关、文本不合格（如未签草稿/未经核证复印件）、资格待核及第14条字面未列明对象。 -/
@[legal_model, legal_non_action] inductive Art14Custodian where
  | ministryOfForeignAffairs
  | concludingDepartment
  | unqualifiedDocumentCopy
  | qualificationUndetermined
  | unspecifiedInArt14
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非签字正本（双边）或未经保存国/国际组织核证无误副本（多边），不满足第14条保存文本资格"]
  Art14Custodian.unqualifiedDocumentCopy
attribute [legal_auxiliary "文书是否属签字正本或核证无误副本尚待核定，不得直接指定保存机关"]
  Art14Custodian.qualificationUndetermined
attribute [legal_auxiliary "第14条字面未指定保存机关的对象类别，用于如实刻画1990年法律文本缺口"]
  Art14Custodian.unspecifiedInArt14

@[legal_model] def art14Custodians : LegalModel (List Art14Custodian) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 14, "1"⟩,
       "以中华人民共和国或者中华人民共和国政府名义缔结的双边条约、协定的签字正本，以及经条约、协定的保存国或者国际组织核证无误的多边条约、协定的副本，由外交部保存；以中华人民共和国政府部门名义缔结的双边协定的签字正本，由本部门保存。"⟩
      "第14条明列外交部与本部门两类保存机关：国家/政府名义双边签字正本及经保存国或国际组织核证无误的多边副本由外交部保存，部门名义双边协定签字正本由本部门保存。"
      "本条对文本资格设“签字正本”或“核证无误的副本”前提，且字面未列明第2条所述“其他具有条约、协定性质的文件”（配套规范《缔结条约管理办法》自2023-01-01施行，第2条统称范围含其他性质文件，第32条涉及送存，故法律未列不推出全法域无保存机关）。")
    [("外交部", .ministryOfForeignAffairs), ("本部门", .concludingDepartment)]

@[legal_model] def art14CustodianMapping : LegalModel.EnumerationMapping art14Custodians :=
  art14Custodians.mapAtoms [("外交部", .ministryOfForeignAffairs), ("本部门", .concludingDepartment)]

/-- 第14条保存机关查询输入（显式加入双边签字正本与多边保存国/国际组织核证无误副本资格核验）。 -/
@[legal_model] structure Art14CustodyCase where
  partyKind : TreatyPartyKind
  docCategory : TreatyDocCategory
  concludingName : ConcludingName
  isSignedOriginal : FactStatus
  isDepositaryCertifiedTrueCopy : FactStatus
  deriving DecidableEq, Repr

/-- 第14条综合查询输出：先区分是否属第14条明列对象类别与文本签字/核证资格，再确定保存机关。 -/
@[legal_model] structure Art14CustodyOutcome where
  inArt14ListedScope : FactStatus
  documentCopyQualified : FactStatus
  custodian : Art14Custodian
  deriving DecidableEq, Repr

/-- 第14条规则：
1. 属第2条“其他具有条约、协定性质的文件”或非第14条明列组合（如部门名义双边条约、非法定名义）→ `inArt14ListedScope = .negated`，`custodian = .unspecifiedInArt14`；
2. 属明列双边组合 → 校验 `isSignedOriginal`（签字正本）：成立归外交部或本部门，否定返回 `unqualifiedDocumentCopy`，待核返回 `qualificationUndetermined`；
3. 属明列多边组合 → 校验 `isDepositaryCertifiedTrueCopy`（经保存国或国际组织核证无误副本）：成立归外交部，否定返回 `unqualifiedDocumentCopy`，待核返回 `qualificationUndetermined`。 -/
@[legal_model] def art14Evaluate (c : Art14CustodyCase) : Art14CustodyOutcome :=
  let resolveCustodian (target : Art14Custodian) (qual : FactStatus) : Art14CustodyOutcome :=
    match qual with
    | .established => ⟨.established, .established, target⟩
    | .negated => ⟨.established, .negated, .unqualifiedDocumentCopy⟩
    | .undetermined => ⟨.established, .undetermined, .qualificationUndetermined⟩
  match c.docCategory, c.partyKind, c.concludingName with
  | .otherTreatyNatureDoc, _, _ => ⟨.negated, .negated, .unspecifiedInArt14⟩
  | _, .bilateral, .prc => resolveCustodian .ministryOfForeignAffairs c.isSignedOriginal
  | _, .bilateral, .prcGovernment => resolveCustodian .ministryOfForeignAffairs c.isSignedOriginal
  | .agreement, .bilateral, .prcGovernmentDepartment => resolveCustodian .concludingDepartment c.isSignedOriginal
  | .treaty, .bilateral, .prcGovernmentDepartment => ⟨.negated, .negated, .unspecifiedInArt14⟩
  | _, .multilateral, .prc => resolveCustodian .ministryOfForeignAffairs c.isDepositaryCertifiedTrueCopy
  | _, .multilateral, .prcGovernment => resolveCustodian .ministryOfForeignAffairs c.isDepositaryCertifiedTrueCopy
  | _, .multilateral, .prcGovernmentDepartment => resolveCustodian .ministryOfForeignAffairs c.isDepositaryCertifiedTrueCopy
  | _, _, .otherName => ⟨.negated, .negated, .unspecifiedInArt14⟩

@[legal_model] def art14CustodyModel : LegalModel (Art14CustodyCase → Art14CustodyOutcome) :=
  art14Custodians.withExpected art14Evaluate
    "第14条严格以签字正本（双边）或经保存国/国际组织核证无误的副本（多边）为保存前提：未签草稿、普通复印件或未经核证的多边副本不落入外交部或本部门本条保存义务；同时将资格不合格/待核与第14条字面未列明之“其他具有条约、协定性质的文件”明确区分。"
    "配套规范《缔结条约管理办法》（2023-01-01施行）第2条统称范围涵盖其他具有条约、协定性质的文件、第32条规定送存保管，故不得由1990年法律第14条字面未列推出全法域无保存机关。"

/-- 反隐藏冲突定理：第2条纳入调整范围的“其他具有条约、协定性质的文件”在1990年《缔结条约程序法》
第14条字面未指定保存机关（与明列对象因缺签字/核证而返回的 `unqualifiedDocumentCopy` 明确分离；全法域实践另查《缔结条约管理办法》第2、32条）。 -/
theorem art14_omits_other_treaty_nature_custodian (p : TreatyPartyKind) (n : ConcludingName)
    (sig cert : FactStatus) :
    art2InScope ⟨p, .otherTreatyNatureDoc, .established⟩ = .established ∧
    (art14Evaluate ⟨p, .otherTreatyNatureDoc, n, sig, cert⟩).inArt14ListedScope = .negated ∧
    (art14Evaluate ⟨p, .otherTreatyNatureDoc, n, sig, cert⟩).custodian = .unspecifiedInArt14 := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第14条末端模型三分量全称独立刻画定理：仅以输入种类、缔约名义及双边签字正本/多边核证无误副本三值事实独立定义各格预期，
完整锁定 `art14CustodyModel.expected` 的 `inArt14ListedScope`、`documentCopyQualified` 与 `custodian` 全部三个输出分量，
使“缺证待核（`qualificationUndetermined`）”与“证件不合格（`unqualifiedDocumentCopy`）”“未列明对象（`unspecifiedInArt14`）”严格按原始输入分立。 -/
theorem art14_custodian_full_characterization (c : Art14CustodyCase) :
    let inBilateralListed : Prop :=
      c.partyKind = .bilateral ∧
      (((c.docCategory = .treaty ∨ c.docCategory = .agreement) ∧
          (c.concludingName = .prc ∨ c.concludingName = .prcGovernment)) ∨
        (c.docCategory = .agreement ∧ c.concludingName = .prcGovernmentDepartment))
    let inMultilateralListed : Prop :=
      c.partyKind = .multilateral ∧
      (c.docCategory = .treaty ∨ c.docCategory = .agreement) ∧
      (c.concludingName = .prc ∨ c.concludingName = .prcGovernment ∨
        c.concludingName = .prcGovernmentDepartment)
    let inListed : Prop := inBilateralListed ∨ inMultilateralListed
    let qualInput : FactStatus :=
      match c.partyKind with
      | .bilateral => c.isSignedOriginal
      | .multilateral => c.isDepositaryCertifiedTrueCopy
    ((art14CustodyModel.expected c).inArt14ListedScope = .established ↔ inListed) ∧
    ((art14CustodyModel.expected c).inArt14ListedScope = .negated ↔ ¬ inListed) ∧
    ((art14CustodyModel.expected c).documentCopyQualified = .established ↔
      inListed ∧ qualInput = .established) ∧
    ((art14CustodyModel.expected c).documentCopyQualified = .negated ↔
      ¬ inListed ∨ (inListed ∧ qualInput = .negated)) ∧
    ((art14CustodyModel.expected c).documentCopyQualified = .undetermined ↔
      inListed ∧ qualInput = .undetermined) ∧
    ((art14CustodyModel.expected c).custodian = .concludingDepartment ↔
      c.docCategory = .agreement ∧ c.partyKind = .bilateral ∧
      c.concludingName = .prcGovernmentDepartment ∧ c.isSignedOriginal = .established) ∧
    ((art14CustodyModel.expected c).custodian = .ministryOfForeignAffairs ↔
      (c.docCategory = .treaty ∨ c.docCategory = .agreement) ∧
      ((c.partyKind = .bilateral ∧ (c.concludingName = .prc ∨ c.concludingName = .prcGovernment) ∧
        c.isSignedOriginal = .established) ∨
       (c.partyKind = .multilateral ∧ c.concludingName ≠ .otherName ∧
        c.isDepositaryCertifiedTrueCopy = .established))) ∧
    ((art14CustodyModel.expected c).custodian = .unqualifiedDocumentCopy ↔
      inListed ∧ qualInput = .negated) ∧
    ((art14CustodyModel.expected c).custodian = .qualificationUndetermined ↔
      inListed ∧ qualInput = .undetermined) ∧
    ((art14CustodyModel.expected c).custodian = .unspecifiedInArt14 ↔ ¬ inListed) := by
  cases c with
  | mk p d n sig cert =>
    cases p <;> cases d <;> cases n <;> cases sig <;> cases cert <;> simp [art14CustodyModel, LegalModel.withExpected, art14Evaluate]

/-! ## 第15条至第18条：公报公布、条约集编入、国际登记与同国际组织缔约 -/

/-- 第15条公布渠道。 -/
@[legal_model, legal_non_action] inductive Art15PublicationChannel where
  | npcscGazette
  | stateCouncilPrescribedRules
  deriving DecidableEq, Repr

@[legal_model] def art15PublicationChannels : LegalModel (List Art15PublicationChannel) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 15, "1"⟩,
       "经全国人民代表大会常务委员会决定批准或者加入的条约和重要协定，由全国人民代表大会常务委员会公报公布。其他条约、协定的公布办法由国务院规定。"⟩
      "第15条将经全国人大常委会决定批准或者加入的条约和重要协定指定由常委会公报公布，其余条约、协定由国务院规定公布办法。"
      "注意：虽第11条第2款第1项常委会决定加入的加入书由外交部长签署而非国家主席签署，但第15条仍将其与批准条约一并纳入常委会公报公布范围。")
    [("全国人民代表大会常务委员会公报", .npcscGazette),
     ("由国务院规定", .stateCouncilPrescribedRules)]

@[legal_model] def art15PublicationChannelMapping :
    LegalModel.EnumerationMapping art15PublicationChannels :=
  art15PublicationChannels.mapAtoms
    [("全国人民代表大会常务委员会公报", .npcscGazette),
     ("由国务院规定", .stateCouncilPrescribedRules)]

/-- 第15条公布渠道审查输入。 -/
@[legal_model] structure Art15Facts where
  npcscDecidedRatificationOrAccession : FactStatus
  deriving DecidableEq, Repr

/-- 第15条判定：确认是否须登载于全国人大常委会公报（与是否适用国务院规定公布办法互斥）。 -/
@[legal_model] def art15MustUseNPCSCGazette (f : Art15Facts) : FactStatus :=
  f.npcscDecidedRatificationOrAccession

@[legal_model] def art15Model : LegalModel (Art15Facts → FactStatus) :=
  art15PublicationChannels.withExpected art15MustUseNPCSCGazette
    "仅经全国人大常委会决定批准或者加入的条约和重要协定由常委会公报公布；未核定时保持未决。"
    "其余条约、协定公布办法由国务院另行规定。"

theorem art15_gazette_iff (f : Art15Facts) :
    art15MustUseNPCSCGazette f = f.npcscDecidedRatificationOrAccession :=
  rfl

/-- 第16条编入《中华人民共和国条约集》审查输入。 -/
@[legal_model] structure Art16CompilationFacts where
  treatyConcludedByPRC : FactStatus
  compilingOrgan : Art3TreatyOrgan
  deriving DecidableEq, Repr

/-- 第16条：中华人民共和国缔结的条约和协定由外交部编入《中华人民共和国条约集》。 -/
@[legal_model] def art16CompilationAuthorized (f : Art16CompilationFacts) : FactStatus :=
  let isMFA : FactStatus :=
    match f.compilingOrgan with
    | .ministryOfForeignAffairs => .established
    | _ => .negated
  f.treatyConcludedByPRC.and isMFA

@[legal_model] def art16Model : LegalModel (Art16CompilationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 16, "1"⟩,
     "中华人民共和国缔结的条约和协定由外交部编入《中华人民共和国条约集》。"⟩
    "第16条将编入《中华人民共和国条约集》的法定职责专属赋予外交部。"
    "不判断具体编纂周期或涉密条约的公开边界。"
    art16CompilationAuthorized
    (externalFacts := ["文书是否属中华人民共和国缔结的条约和协定、编纂机关是否为外交部。"])

theorem art16_compilation_exclusive_to_mfa (f : Art16CompilationFacts) :
    (art16CompilationAuthorized f = .established ↔
      f.treatyConcludedByPRC = .established ∧ f.compilingOrgan = .ministryOfForeignAffairs) ∧
    (art16CompilationAuthorized f = .negated ↔
      f.treatyConcludedByPRC = .negated ∨ f.compilingOrgan ≠ .ministryOfForeignAffairs) := by
  cases f with
  | mk c org =>
    cases c <;> cases org <;> decide

/-- 第17条国际登记受领机构类型。 -/
@[legal_model, legal_non_action] inductive Art17RegistryTarget where
  | unSecretariat
  | otherIntlOrg
  deriving DecidableEq, Repr

@[legal_model] def art17RegistryTargets : LegalModel (List Art17RegistryTarget) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 17, "1"⟩,
       "中华人民共和国缔结的条约和协定由外交部按照联合国宪章的有关规定向联合国秘书处登记。"⟩
      "第17条区分向联合国秘书处登记（专属外交部）与向其他国际组织登记（外交部或者国务院有关部门）。"
      "两款均须遵循《联合国宪章》或有关国际组织章程规定。"
      (supporting :=
        [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 17, "2"⟩,
          "中华人民共和国缔结的条约和协定需要向其他国际组织登记的，由外交部或者国务院有关部门按照各该国际组织章程的规定办理。"⟩
          "第17条第2款规定向其他国际组织登记的主体与章程依据。"]))
    [("联合国秘书处", .unSecretariat), ("其他国际组织", .otherIntlOrg)]

@[legal_model] def art17RegistryTargetMapping :
    LegalModel.EnumerationMapping art17RegistryTargets :=
  art17RegistryTargets.mapAtoms [("联合国秘书处", .unSecretariat), ("其他国际组织", .otherIntlOrg)]

/-- 第17条办理国际登记机关类别。 -/
@[legal_model, legal_non_action] inductive Art17RegisteringBody where
  | ministryOfForeignAffairs
  | relevantStateCouncilDepartment
  | otherBody
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第17条未授权办理国际登记的其他主体，用于检验越权边界"]
  Art17RegisteringBody.otherBody

@[legal_model] def art17RegisteringBodies : LegalModel (List Art17RegisteringBody) :=
  LegalModel.ofAtoms
    (Reading.literal
      art17RegistryTargets.reading.source
      "第17条明列外交部与国务院有关部门两类登记办理主体，其中向联合国秘书处登记专属外交部。"
      "国务院有关部门仅在向其他国际组织登记时具办理资格。"
      (supporting := art17RegistryTargets.reading.supporting))
    [("外交部", .ministryOfForeignAffairs), ("国务院有关部门", .relevantStateCouncilDepartment)]

@[legal_model] def art17RegisteringBodyMapping :
    LegalModel.EnumerationMapping art17RegisteringBodies :=
  art17RegisteringBodies.mapAtoms
    [("外交部", .ministryOfForeignAffairs), ("国务院有关部门", .relevantStateCouncilDepartment)]

/-- 第17条国际登记审查输入。 -/
@[legal_model] structure Art17Facts where
  target : Art17RegistryTarget
  body : Art17RegisteringBody
  perCharterRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17RegistrationAuthorized (f : Art17Facts) : FactStatus :=
  match f.target, f.body with
  | .unSecretariat, .ministryOfForeignAffairs => f.perCharterRules
  | .otherIntlOrg, .ministryOfForeignAffairs => f.perCharterRules
  | .otherIntlOrg, .relevantStateCouncilDepartment => f.perCharterRules
  | _, _ => .negated

@[legal_model] def art17Model : LegalModel (Art17Facts → FactStatus) :=
  art17RegistryTargets.withExpected art17RegistrationAuthorized
    "向联合国秘书处登记专属外交部按联合国宪章办理；向其他国际组织登记由外交部或国务院有关部门按该组织章程办理。"
    "国务院有关部门不得越过外交部直接向联合国秘书处办理本条第1款登记。"

theorem art17_registration_full_characterization (f : Art17Facts) :
    (art17RegistrationAuthorized f = .established ↔
      f.perCharterRules = .established ∧
      ((f.target = .unSecretariat ∧ f.body = .ministryOfForeignAffairs) ∨
       (f.target = .otherIntlOrg ∧
        (f.body = .ministryOfForeignAffairs ∨ f.body = .relevantStateCouncilDepartment)))) ∧
    (art17RegistrationAuthorized f = .negated ↔
      f.perCharterRules = .negated ∨
      f.body = .otherBody ∨
      (f.target = .unSecretariat ∧ f.body = .relevantStateCouncilDepartment)) := by
  cases f with
  | mk tgt b ch =>
    cases tgt <;> cases b <;> cases ch <;> decide

theorem art17_un_registration_exclusive_to_mfa (b : Art17RegisteringBody) (ch : FactStatus) :
    (art17RegistrationAuthorized ⟨.unSecretariat, b, ch⟩ = .established ↔
      b = .ministryOfForeignAffairs ∧ ch = .established) ∧
    (art17RegistrationAuthorized ⟨.unSecretariat, b, ch⟩ = .negated ↔
      b ≠ .ministryOfForeignAffairs ∨ ch = .negated) := by
  cases b <;> cases ch <;> decide

/-- 第18条同国际组织缔约的双重依据审查输入。 -/
@[legal_model] structure Art18IOFacts where
  concludedWithIntlOrg : FactStatus
  compliesWithThisLaw : FactStatus
  compliesWithIOCharter : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18IOTreatyCompliant (f : Art18IOFacts) : FactStatus :=
  FactStatus.all [f.concludedWithIntlOrg, f.compliesWithThisLaw, f.compliesWithIOCharter]

@[legal_model] def art18Model : LegalModel (Art18IOFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 18, "1"⟩,
     "中华人民共和国同国际组织缔结条约和协定的程序，依照本法及有关国际组织章程的规定办理。"⟩
    "第18条要求同国际组织缔结条约和协定须同时符合本法与有关国际组织章程规定。"
    "当本法与特定国际组织章程存在程序冲突时，须结合具体章程与条约法原则另行个案判断。"
    art18IOTreatyCompliant
    (externalFacts := ["缔约对方是否为国际组织、程序是否同时符合本法及该组织章程。"])

theorem art18_io_treaty_iff (f : Art18IOFacts) :
    (art18IOTreatyCompliant f = .established ↔
      f.concludedWithIntlOrg = .established ∧
      f.compliesWithThisLaw = .established ∧
      f.compliesWithIOCharter = .established) ∧
    (art18IOTreatyCompliant f = .negated ↔
      f.concludedWithIntlOrg = .negated ∨
      f.compliesWithThisLaw = .negated ∨
      f.compliesWithIOCharter = .negated) := by
  constructor
  · simp only [art18IOTreatyCompliant, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art18IOTreatyCompliant, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第19条：修改、废除或者退出比照缔结程序（及第12条接受路径传导不对称） -/

/-- 第19条明列的三类条约后续变更与终止动作。 -/
@[legal_model, legal_action] inductive Art19ChangeAction where
  | modification
  | abrogation
  | withdrawal
  deriving DecidableEq, Repr

@[legal_model] def art19ChangeActions : LegalModel (List Art19ChangeAction) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 19, "1"⟩,
       "中华人民共和国缔结的条约和协定的修改、废除或者退出的程序，比照各该条约、协定的缔结的程序办理。"⟩
      "第19条明列修改、废除与退出三类程序动作，一律比照各该条约、协定的缔结程序办理。"
      "“比照办理”使原缔结路径的机关分工直接传导至后续修改、废除或退出。")
    [("修改", .modification), ("废除", .abrogation), ("退出", .withdrawal)]

@[legal_model] def art19ChangeActionMapping :
    LegalModel.EnumerationMapping art19ChangeActions :=
  art19ChangeActions.mapAtoms
    [("修改", .modification), ("废除", .abrogation), ("退出", .withdrawal)]

@[legal_model] def art19ChangeActionConcepts :
    LegalModel (Art19ChangeAction → List Shared.ActionVocabulary.Action) :=
  art19ChangeActions.withExpected
    (fun
      | .modification => [.amend]
      | .abrogation => [.abrogate]
      | .withdrawal => [.revoke])
    "将第19条修改、废除、退出映射至共享动作概念。"
    "具体比照决定机关由 art19MirroredAuthority 判定。"

/-- 条约原缔结路径（衔接第7、8、9、11、12条）。 -/
@[legal_auxiliary "用于刻画第19条“比照各该条约、协定的缔结的程序办理”所映射的原缔结轨道，非第19条独立明列枚举"]
inductive TreatyEntryTrack where
  | art7RatificationNPCSC
  | art8ApprovalStateCouncil
  | art9FilingOrRegistration
  | art11Item1AccessionNPCSC
  | art11Item2AccessionStateCouncil
  | art12AcceptanceStateCouncil
  deriving DecidableEq, Repr

/-- 第19条比照结果所对应的国内最终决定/办理主体类别。 -/
@[legal_auxiliary "表示第19条比照原缔结程序映射出的国内主导机关类别"]
inductive Art19MirroredAuthority where
  | npcStandingCommitteeAndPresident
  | npcStandingCommitteeDecision
  | stateCouncilDecision
  | deptOrStateCouncilFiling
  deriving DecidableEq, Repr

/-- 第19条比照映射函数：按原缔结路径映射后续修改、废除或退出的国内主导机关。 -/
@[legal_model] def art19MirroredAuthority (act : Art19ChangeAction) (track : TreatyEntryTrack) :
    Art19MirroredAuthority :=
  let _ := act
  match track with
  | .art7RatificationNPCSC => .npcStandingCommitteeAndPresident
  | .art11Item1AccessionNPCSC => .npcStandingCommitteeDecision
  | .art8ApprovalStateCouncil | .art11Item2AccessionStateCouncil | .art12AcceptanceStateCouncil =>
      .stateCouncilDecision
  | .art9FilingOrRegistration => .deptOrStateCouncilFiling

@[legal_model] def art19Model :
    LegalModel (Art19ChangeAction → TreatyEntryTrack → Art19MirroredAuthority) :=
  art19ChangeActions.withExpected art19MirroredAuthority
    "第19条对修改、废除或者退出统一适用比照原缔结程序原则：给定不同原缔结轨道标签时，经第12条国务院接受标签映射至国务院决定，而第7条批准或第11条第2款第1项加入标签映射至全国人大常委会轨道。"
    "本函数仅刻画不同原缔结路径标签在文本上的比照路由差异，不证明同一重要条约可任意改走第12条接受轨道（接受须另具备第12条所要求的接受条款及签署或免签前提）；待法学专家复核定性。"

/-- 文本轨道路由对比定理：在1990年《缔结条约程序法》文本内，比较不同 `TreatyEntryTrack` 标签经第19条比照后的国内主导机关差异
（限不同已成立缔结轨道的路由输出比较；具体条约能否进入第12条接受轨道须另核第12条规定的接受条款及签署/免签条件，本定理不证明同一重要条约的可达性切换）。 -/
theorem art19_art12_acceptance_exit_bypasses_npcsc (act : Art19ChangeAction) :
    art19MirroredAuthority act .art7RatificationNPCSC = .npcStandingCommitteeAndPresident ∧
    art19MirroredAuthority act .art11Item1AccessionNPCSC = .npcStandingCommitteeDecision ∧
    art19MirroredAuthority act .art12AcceptanceStateCouncil = .stateCouncilDecision ∧
    art19MirroredAuthority act .art8ApprovalStateCouncil = .stateCouncilDecision ∧
    art19MirroredAuthority act .art11Item2AccessionStateCouncil = .stateCouncilDecision ∧
    art19MirroredAuthority act .art9FilingOrRegistration = .deptOrStateCouncilFiling ∧
    art19MirroredAuthority act .art12AcceptanceStateCouncil ≠
      art19MirroredAuthority act .art11Item1AccessionNPCSC := by
  cases act <;> decide

/-! ## 第20条与第21条：国务院实施条例授权与施行日期精确公历边界 -/

/-- 第20条实施条例制定审查输入。 -/
@[legal_model] structure Art20ImplRegFacts where
  organ : Art3TreatyOrgan
  basedOnThisLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第20条：国务院可以根据本法制定实施条例。 -/
@[legal_model] def art20ImplRegAuthorized (f : Art20ImplRegFacts) : FactStatus :=
  let isSC : FactStatus :=
    match f.organ with
    | .stateCouncil => .established
    | _ => .negated
  isSC.and f.basedOnThisLaw

@[legal_model] def art20Model : LegalModel (Art20ImplRegFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 20, "1"⟩,
     "国务院可以根据本法制定实施条例。"⟩
    "第20条将制定本法实施条例的裁量授权专属赋予国务院，且须以本法为依据。"
    "“可以”表示授权性规范，不构成强制制定行政法规的法定时限义务。"
    art20ImplRegAuthorized
    (externalFacts := ["制定主体是否为国务院、规范内容是否根据本法制定。"])

theorem art20_impl_reg_iff (f : Art20ImplRegFacts) :
    (art20ImplRegAuthorized f = .established ↔
      f.organ = .stateCouncil ∧ f.basedOnThisLaw = .established) ∧
    (art20ImplRegAuthorized f = .negated ↔
      f.organ ≠ .stateCouncil ∨ f.basedOnThisLaw = .negated) := by
  cases f with
  | mk org b =>
    cases org <;> cases b <;> decide

/-- 第21条规定的本法公布兼施行日期（1990年12月28日）。 -/
@[legal_model] def treatyLawEffectiveYmd : Ymd :=
  ⟨1990, 12, 28⟩

/-- 第21条施行时间边界判定（基于 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历）：
非法公历日期失败关闭返回 `.undetermined`；早于 `1990-12-28` 返回 `.negated`；
自 `1990-12-28`（含当日）起返回 `.established`。 -/
@[legal_model] def art21InForceOn (queryDate : Ymd) : FactStatus :=
  if !queryDate.valid then .undetermined
  else FactStatus.ofBool (treatyLawEffectiveYmd.le queryDate)

@[legal_model] def art21Model : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 21, "1"⟩,
     "本法自公布之日起施行。"⟩
    "本法于1990年12月28日通过并同日公布，自公布之日起即行生效（零施行缓冲期）；非法日期保持未决。"
    "仅刻画本法施行起算日期，不推定对1990年12月28日前已缔结条约的溯及力。"
    art21InForceOn
    (assumptions := ["公布日期核对为1990年12月28日（中华人民共和国主席令第三十七号）。"])
    (externalFacts := ["待审查缔约程序发生的实际公历日期。"])

theorem art21_in_force_full_characterization (d : Ymd) :
    (art21InForceOn d = .established ↔ d.valid = true ∧ treatyLawEffectiveYmd.le d = true) ∧
    (art21InForceOn d = .negated ↔ d.valid = true ∧ treatyLawEffectiveYmd.le d = false) ∧
    (art21InForceOn d = .undetermined ↔ d.valid = false) := by
  unfold art21InForceOn
  cases d.valid <;> cases treatyLawEffectiveYmd.le d <;> decide

theorem art21_effective_boundary :
    art21InForceOn ⟨1990, 12, 27⟩ = .negated ∧
    art21InForceOn ⟨1990, 12, 28⟩ = .established ∧
    art21InForceOn ⟨1990, 2, 29⟩ = .undetermined := by
  decide

/-! ## 匿名边界与反例回归 -/

example :
    art6CredentialValid ⟨.prcGovernmentDepartment, .fullPowers, .departmentHead, .established, .established⟩ = .negated ∧
    art6CredentialValid ⟨.prcGovernmentDepartment, .fullPowers, .foreignMinister, .established, .established⟩ = .established ∧
    art6CredentialValid ⟨.prcGovernmentDepartment, .authorizationCertificate, .departmentHead, .established, .negated⟩ = .established ∧
    art6CredentialValid ⟨.prcGovernmentDepartment, .authorizationCertificate, .departmentHead, .established, .undetermined⟩ = .undetermined := by
  decide

example :
    art6ExemptFromFullPowers ⟨.premier, .sign, .established⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.embassyHeadForHostStateTreaty, .sign, .established⟩ = .negated ∧
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .negotiate, .negated⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .sign, .negated⟩ = .negated := by
  decide

example :
    art11AccessionValid ⟨.established, .negated, .established, .negated, .negated, .established, .foreignMinister, .established⟩ = .established ∧
    art11AccessionValid ⟨.established, .established, .established, .established, .established, .negated, .premier, .established⟩ = .negated ∧
    art11AccessionValid ⟨.established, .undetermined, .undetermined, .established, .established, .negated, .foreignMinister, .established⟩ = .undetermined ∧
    (art14Evaluate ⟨.multilateral, .agreement, .prcGovernment, .negated, .established⟩).custodian = .ministryOfForeignAffairs ∧
    (art14Evaluate ⟨.multilateral, .agreement, .prcGovernment, .negated, .negated⟩).custodian = .unqualifiedDocumentCopy ∧
    (art14Evaluate ⟨.multilateral, .agreement, .prcGovernment, .negated, .undetermined⟩).custodian = .qualificationUndetermined := by
  decide

end CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.TreatyProcedureFull
