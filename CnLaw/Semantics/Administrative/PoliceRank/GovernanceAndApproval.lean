import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Administrative.PoliceRank.Adjustment

/-!
# 《中华人民共和国人民警察警衔条例》总则、首次授予、晋级批准权限与附则（第1–6、10–13、18、23–26条）

本模块对应《中华人民共和国人民警察警衔条例》（`cn_04_017`，1992 年 7 月 1 日第七届全国人民代表大会常务委员会
第二十六次会议通过并公布施行；2009 年 8 月 27 日第十一届全国人民代表大会常务委员会第十次会议
《关于修改部分法律的决定》修正并自公布之日起施行；版本号 `2009-08-27`），在不修改既有 `Adjustment.lean`
（第 7、8、9、16、20 条）与 `Progression.lean`（第 14、15、17、19、21、22 条）的前提下，复用既有
`Adjustment.Rank`、`Adjustment.Post`、`Adjustment.level` 与 `Adjustment.inBand`，补齐全部其余 15 条
尚未覆盖的条文，使《人民警察警衔条例》达到 26 / 26（100%）全法覆盖：
- 第一章总则：第 1 条（立法目的与宪法依据）、第 2 条（警衔制度确立）、第 3 条（警衔称号/标志/荣誉三重属性）、第 4 条（职务等级编制警衔原则）、第 5 条（警衔上下级关系及职务隶属反超例外）、第 6 条（公安部主管警衔工作）；
- 第三章警衔的首次授予：第 10 条（按职务等级编制警衔授予）、第 11 条（现任职务/德才表现/任现职时间/工作年限四项依据）、第 12 条（学校毕业、社会招考录用、他部门调任三类渠道按确定职务授衔）、第 13 条（五类首次授衔批准权限及公安部机关直属机构特别管辖）；
- 第四章警衔的晋级：第 18 条（晋级批准权限援引第 13 条与警司、警员提前晋升提级至公安部政治部主任批准）；
- 第六章附则：第 23 条（国安、劳改劳教管理部门及两院司法警察适用、三类批准权限授权分流及非警职务排除）、第 24 条（国务院制定标志式样与佩带办法）、第 25 条（国务院制定实施办法）、第 26 条（1992-07-01 施行与 2009-08-27 修正精确公历时间轴）。

## 关键形式化定理与反隐藏冲突发现（待法学复核）
1. **第 5 条警衔高低与职务隶属反超严格反对称定理**：在无矛盾职务隶属前提下，任意两名人民警察永不互为上级；当高警衔者在职务上隶属于低警衔者时，职务高者反超成为上级（`art5_hierarchy_asymmetric_and_override`）。
2. **第 13 条地方公安机关与公安部机关直属机构管辖分界**：总警监至三级警督在两类机构中批准主体完全一致（总理 / 公安部部长），而警司（三级）与警员（二级）在公安部机关及其直属机构统一由公安部政治部主任批准，取代省级公安厅（局）厅（局）长及省级公安厅（局）政治部主任（`art13_local_vs_mps_hq_divergence`）。
3. **第 18 条警司跨等提前晋升至三级警督的批准权限双解释分歧（反隐藏冲突）**：
   第 18 条规定“人民警察警衔晋级的批准权限适用第十三条批准权限的规定。警司、警员提前晋升的，由公安部政治部主任批准。”
   当一名现衔为“一级警司”的地方民警因突出功绩提前晋升至“三级警督”（跨警司→警督等次）时：
   - **目标警衔读法（候选 A）**：按晋升后目标警衔“三级警督”适用第 13 条第（二）项，由**公安部部长**批准；第 18 条后句仅限晋升后仍为警司或警员的提前晋升。
   - **现衔字面读法（候选 B）**：按第 18 条后句“警司、警员提前晋升”的字面主体，现衔为警司者提前晋升由**公安部政治部主任**批准（反而低于正常晋升三级警督的公安部部长审批层级）。
   本模块将两项 `.unverified` 候选解释并列建模并证出非空真 `DisagreeOn` 分歧见证（`art18_cross_tier_early_promotion_disagree`），交由法学复核者审定。
4. **第 23 条历史称谓与四款结构差异**：2009 年修正版第 23 条原文仍沿用“劳动改造劳动教养管理部门”（实务对应《监狱法》监狱机关且劳动教养制度已于 2013 年废止）；同时第 23 条第 4 款仅明文排除公安、国家安全与劳改劳教部门中不担任人民警察职务的人员，而未提及法院、检察院（因两院体系本身区分法官/检察官与司法警察）。
-/

namespace CnLaw.Semantics.Administrative.PoliceRank.GovernanceAndApproval
open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.PoliceRank.Adjustment

@[legal_auxiliary "三值合取确证展开引理"]
private theorem fs_and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取否定展开引理"]
private theorem fs_and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值列表合取否定展开引理"]
private theorem fs_all_neg (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  have step (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  induction xs with
  | nil => simp [FactStatus.all]
  | cons a tl ih =>
    simp only [FactStatus.all, step, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨x, hx, hneg⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨x, Or.inr hx, hneg⟩
    · rintro ⟨x, rfl | hx, hneg⟩
      · exact Or.inl hneg
      · exact Or.inr ⟨x, hx, hneg⟩

@[legal_auxiliary "三值否定确证展开引理"]
private theorem fs_not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定之否定展开引理"]
private theorem fs_not_neg (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "布尔转三值确证展开引理"]
private theorem fs_ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "布尔转三值否定展开引理"]
private theorem fs_ofBool_neg (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-! ## 第一条至第四条与第六条：立法目的、制度确立、三重性质、职务编制原则与主管部门 -/

/-- 第 1 条立法目的与宪法依据核验输入。 -/
@[legal_model] structure Art1RankPurposeCase where
  constitutionalBasis : FactStatus
  teamBuildingRevModReg : FactStatus       -- 革命化、现代化、正规化建设
  enhancesDutyHonorDiscipline : FactStatus -- 增强责任心、荣誉感和组织纪律性
  aidsCommandMgmtExecution : FactStatus    -- 有利于指挥、管理和执行职务

/-- 第 1 条立法目的对齐模型。 -/
@[legal_model] def art1RankPurpose : LegalModel (Art1RankPurposeCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 1) "1" "为了加强人民警察队伍的革命化、现代化、正规化建设，增强人民警察的责任心、荣誉感和组织纪律性，有利于人民警察的指挥、管理和执行职务，根据宪法，制定本条例。")
    "第 1 条以宪法为依据，确立队伍建设三化、民警职业素质三感与警务运行三利之并列立法宗旨。"
    "仅刻画第 1 条制定依据与目的，不替代具体授衔、晋升与批准权限要件。"
    (fun c =>
      FactStatus.all
        [c.constitutionalBasis, c.teamBuildingRevModReg, c.enhancesDutyHonorDiscipline, c.aidsCommandMgmtExecution])
    (externalFacts := ["合宪性依据及三组立法宗旨符合事实。"])

/-- 第 1 条充要与否定保真定理（同时锁定 `.established`、`.negated` 与 `.undetermined`）。 -/
theorem art1_purpose_iff (c : Art1RankPurposeCase) :
    (art1RankPurpose.expected c = .established ↔
      c.constitutionalBasis = .established ∧ c.teamBuildingRevModReg = .established ∧
      c.enhancesDutyHonorDiscipline = .established ∧ c.aidsCommandMgmtExecution = .established) ∧
    (art1RankPurpose.expected c = .negated ↔
      c.constitutionalBasis = .negated ∨ c.teamBuildingRevModReg = .negated ∨
      c.enhancesDutyHonorDiscipline = .negated ∨ c.aidsCommandMgmtExecution = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art1RankPurpose, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art1RankPurpose, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 2 条与第 4 条合核输入：人民警察警衔制度与职务等级编制警衔原则。 -/
@[legal_model] structure Art2Art4RankSystemCase where
  isPeoplePolice : FactStatus
  post : Post
  rank : Rank

/-- 第 2 条与第 4 条结果：适用警衔制度、警衔落入职务等级编制幅度内。 -/
@[legal_model] structure Art2Art4Result where
  subjectToRankSystem : FactStatus
  conformsToPostRankBand : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条（实行警衔制度）与第 4 条（实行警察职务等级编制警衔）模型（复用 `Adjustment.inBand`）。 -/
@[legal_model] def art2AndArt4RankSystem : LegalModel (Art2Art4RankSystemCase → Art2Art4Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 2) "1" "人民警察实行警衔制度。")
    "人民警察依法实行警衔制度，且所授警衔须符合第 4 条职务等级编制警衔原则（即落入第 8–9 条对应职务编制闭区间）。"
    "是否担任人民警察职务由外部事实核定，不担任人民警察职务的部门工作人员受第 23 条第 4 款排除。"
    (fun c =>
      ⟨c.isPeoplePolice, c.isPeoplePolice.and (FactStatus.ofBool (inBand c.post c.rank))⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 4) "1" "人民警察实行警察职务等级编制警衔。")
      "第 4 条确立职务等级编制警衔基本原则，具体幅度由既有 Adjustment 模块第 8–9 条刻画。"])
    (externalFacts := ["是否属担任人民警察职务人员、核定职务等级与所持警衔。"])

/-- 第 2 条三值精确刻画定理：担任人民警察职务者依法适用警衔制度，未定输入保持未定。 -/
theorem art2_system_iff (c : Art2Art4RankSystemCase) :
    (art2AndArt4RankSystem.expected c).subjectToRankSystem = c.isPeoplePolice := rfl

/-- 第 4 条充要与否定保真定理：警衔超脱所属职务编制区间时明确否定，身份未定且衔级合规时保持未定。 -/
theorem art4_post_rank_band_iff (c : Art2Art4RankSystemCase) :
    ((art2AndArt4RankSystem.expected c).conformsToPostRankBand = .established ↔
      c.isPeoplePolice = .established ∧ inBand c.post c.rank = true) ∧
    ((art2AndArt4RankSystem.expected c).conformsToPostRankBand = .negated ↔
      c.isPeoplePolice = .negated ∨ inBand c.post c.rank = false) := by
  simp [art2AndArt4RankSystem, LegalModel.literal, fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 3 条明列的警衔三重法律属性。 -/
@[legal_model, legal_non_action] inductive RankLegalAttribute where
  | gradeAndIdentityTitle -- 区分人民警察等级、表明人民警察身份的称号
  | insigniaSign          -- 标志
  | stateHonor            -- 国家给予人民警察的荣誉
  deriving DecidableEq, Repr

@[legal_model] def art3RankAttributes : LegalModel (List RankLegalAttribute) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 3) "1" "警衔是区分人民警察等级、表明人民警察身份的称号、标志和国家给予人民警察的荣誉。")
    "第 3 条界定警衔兼具等级身份称号、标志与国家荣誉三重属性。"
    "标志具体式样与佩带办法另由第 24 条授权国务院制定。"
    [.gradeAndIdentityTitle, .insigniaSign, .stateHonor]

@[legal_model] def art3RankAttributeTerms : EnumerationMapping art3RankAttributes :=
  art3RankAttributes.mapAtoms
    [("区分人民警察等级、表明人民警察身份的称号", .gradeAndIdentityTitle),
     ("标志", .insigniaSign),
     ("国家给予人民警察的荣誉", .stateHonor)]

/-- 第 3 条警衔三重属性核验输入。 -/
@[legal_model] structure Art3NatureCase where
  isValidPoliceRank : FactStatus
  rankAttribute : RankLegalAttribute

/-- 第 3 条三重法律属性核验模型。 -/
@[legal_model] def art3RankNature : LegalModel (Art3NatureCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 3) "1" "警衔是区分人民警察等级、表明人民警察身份的称号、标志和国家给予人民警察的荣誉。")
    "依法授予的有效警衔同时具备称号、标志与国家荣誉三项法定属性。"
    "离休、退休保留警衔但不得佩带标志之限制由既有 Progression 模块第 19 条刻画。"
    (fun c =>
      c.isValidPoliceRank.and (FactStatus.ofBool (decide (c.rankAttribute ∈ art3RankAttributes.expected))))
    (externalFacts := ["警衔是否依法有效授予且未取消。"])

/-- 第 3 条充要、否定保真与三属性计数定理。 -/
theorem art3_nature_iff (c : Art3NatureCase) :
    art3RankAttributes.expected.length = 3 ∧
    (art3RankNature.expected c = .established ↔ c.isValidPoliceRank = .established) ∧
    (art3RankNature.expected c = .negated ↔ c.isValidPoliceRank = .negated) := by
  cases ha : c.rankAttribute <;>
    simp [art3RankNature, art3RankAttributes, LegalModel.literal, ha, fs_and_est, fs_and_neg, FactStatus.ofBool]

/-- 第 6 条公安部主管人民警察警衔工作核验输入。 -/
@[legal_model] structure Art6AuthorityCase where
  isMinistryOfPublicSecurity : FactStatus
  isPoliceRankAdminWork : FactStatus

/-- 第 6 条主管部门模型。 -/
@[legal_model] def art6CompetentAuthority : LegalModel (Art6AuthorityCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 6) "1" "公安部主管人民警察警衔工作。")
    "公安部为全国人民警察警衔工作之法定主管机关。"
    "国家安全、劳改劳教部门与两院司法警察的授予及晋级批准权限另依第 23 条第 2、3 款特别授权办理。"
    (fun c => c.isMinistryOfPublicSecurity.and c.isPoliceRankAdminWork)
    (externalFacts := ["主体是否公安部及所涉事项是否属人民警察警衔管理工作。"])

/-- 第 6 条充要与否定保真定理。 -/
theorem art6_mps_authority_iff (c : Art6AuthorityCase) :
    (art6CompetentAuthority.expected c = .established ↔
      c.isMinistryOfPublicSecurity = .established ∧ c.isPoliceRankAdminWork = .established) ∧
    (art6CompetentAuthority.expected c = .negated ↔
      c.isMinistryOfPublicSecurity = .negated ∨ c.isPoliceRankAdminWork = .negated) := by
  simp [art6CompetentAuthority, LegalModel.literal, fs_and_est, fs_and_neg]

/-! ## 第五条：警衔上下级关系与职务隶属反超例外 -/

/-- 第 5 条两名人民警察上下级关系核验输入。
`aSubordinateToBInPost` 表示甲在职务上隶属于乙，`bSubordinateToAInPost` 表示乙在职务上隶属于甲。 -/
@[legal_model] structure Art5HierarchyCase where
  rankA : Rank
  rankB : Rank
  aSubordinateToBInPost : Bool
  bSubordinateToAInPost : Bool
  deriving DecidableEq, Repr

/-- 第 5 条上下级关系判定结果：甲为乙上级、乙为甲上级、是否触发职务隶属反超警衔例外。 -/
@[legal_model] structure Art5Result where
  aIsSuperiorToB : Bool
  bIsSuperiorToA : Bool
  overriddenByPostSubordination : Bool
  deriving DecidableEq, Repr

/-- 第 5 条上下级关系模型：默认警衔高者为上级；高警衔者在职务上隶属于低警衔者时，职务高者反超为上级；相互矛盾隶属输入安全失败返回全 false。 -/
@[legal_model] def art5RankHierarchy : LegalModel (Art5HierarchyCase → Art5Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 5) "1" "警衔高的人民警察对警衔低的人民警察，警衔高的为上级。当警衔高的人民警察在职务上隶属于警衔低的人民警察时，职务高的为上级。")
    "无相反职务隶属时警衔高者为上级；当警衔高者在职务上隶属于警衔低者时，职务高者为上级；同衔无隶属关系时不强行判定谁为上级。"
    "对双向互相隶属的矛盾输入采取失败关闭（返回双方皆非上级）。"
    (fun c =>
      if c.aSubordinateToBInPost && c.bSubordinateToAInPost then
        ⟨false, false, false⟩
      else if level c.rankB < level c.rankA then
        if c.aSubordinateToBInPost then ⟨false, true, true⟩ else ⟨true, false, false⟩
      else if level c.rankA < level c.rankB then
        if c.bSubordinateToAInPost then ⟨true, false, true⟩ else ⟨false, true, false⟩
      else
        if c.aSubordinateToBInPost then ⟨false, true, false⟩
        else if c.bSubordinateToAInPost then ⟨true, false, false⟩
        else ⟨false, false, false⟩)
    (externalFacts := ["两名人民警察的核定警衔以及二者之间是否存在职务隶属关系。"])

/-- 第 5 条全分支严格反对称与职务隶属反超完备定理：
完整刻画矛盾隶属 `(true, true)`、甲高乙低（含无隶属/甲隶属乙/乙隶属甲）、乙高甲低（含无隶属/乙隶属甲/甲隶属乙）及同衔三情形，确保任意输入下甲乙永不同时互为上级。 -/
theorem art5_hierarchy_asymmetric_and_override :
    (∀ c : Art5HierarchyCase,
      ¬((art5RankHierarchy.expected c).aIsSuperiorToB = true ∧
        (art5RankHierarchy.expected c).bIsSuperiorToA = true)) ∧
    (∀ rA rB : Rank, art5RankHierarchy.expected ⟨rA, rB, true, true⟩ = ⟨false, false, false⟩) ∧
    (∀ rA rB : Rank, level rB < level rA →
      art5RankHierarchy.expected ⟨rA, rB, false, false⟩ = ⟨true, false, false⟩ ∧
      art5RankHierarchy.expected ⟨rA, rB, true, false⟩ = ⟨false, true, true⟩ ∧
      art5RankHierarchy.expected ⟨rA, rB, false, true⟩ = ⟨true, false, false⟩) ∧
    (∀ rA rB : Rank, level rA < level rB →
      art5RankHierarchy.expected ⟨rA, rB, false, false⟩ = ⟨false, true, false⟩ ∧
      art5RankHierarchy.expected ⟨rA, rB, false, true⟩ = ⟨true, false, true⟩ ∧
      art5RankHierarchy.expected ⟨rA, rB, true, false⟩ = ⟨false, true, false⟩) ∧
    (∀ r : Rank,
      art5RankHierarchy.expected ⟨r, r, false, false⟩ = ⟨false, false, false⟩ ∧
      art5RankHierarchy.expected ⟨r, r, true, false⟩ = ⟨false, true, false⟩ ∧
      art5RankHierarchy.expected ⟨r, r, false, true⟩ = ⟨true, false, false⟩) ∧
    art5RankHierarchy.expected ⟨.«三级警监», .«一级警督», true, false⟩ = ⟨false, true, true⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro c
    simp only [art5RankHierarchy, LegalModel.literal]
    split
    · decide
    · split
      · split <;> decide
      · split
        · split <;> decide
        · split
          · decide
          · split <;> decide
  · intro rA rB; simp [art5RankHierarchy, LegalModel.literal]
  · intro rA rB hlt; simp [art5RankHierarchy, LegalModel.literal, hlt]
  · intro rA rB hlt; simp [art5RankHierarchy, LegalModel.literal, hlt, Nat.not_lt_of_lt hlt]
  · intro r; simp [art5RankHierarchy, LegalModel.literal]

/-! ## 第十条至第十二条：按编制授衔、四项授衔依据与三类新进人员授衔 -/

/-- 第 10 条按职务等级编制警衔授予核验输入。 -/
@[legal_model] structure Art10GrantCase where
  isPeoplePolice : FactStatus
  post : Post
  proposedRank : Rank

/-- 第 10 条按编制授衔合规模型。 -/
@[legal_model] def art10GrantByPostBand : LegalModel (Art10GrantCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 10) "1" "人民警察警衔按照人民警察职务等级编制警衔授予。")
    "授予人民警察警衔须落入其所任职务等级对应的法定编制警衔幅度内。"
    "具体批准机关另依第 13 条确定，四项评定依据另依第 11 条确定。"
    (fun c => c.isPeoplePolice.and (FactStatus.ofBool (inBand c.post c.proposedRank)))
    (externalFacts := ["是否人民警察、核定职务等级与拟授警衔。"])

/-- 第 10 条充要与否定保真定理：超出职务等级编制警衔幅度不得授予，身份未定且衔级合规时保持未定。 -/
theorem art10_grant_band_iff (c : Art10GrantCase) :
    (art10GrantByPostBand.expected c = .established ↔
      c.isPeoplePolice = .established ∧ inBand c.post c.proposedRank = true) ∧
    (art10GrantByPostBand.expected c = .negated ↔
      c.isPeoplePolice = .negated ∨ inBand c.post c.proposedRank = false) := by
  simp [art10GrantByPostBand, LegalModel.literal, fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]

/-- 第 11 条授予警衔四项法定依据核验输入。 -/
@[legal_model] structure Art11GrantBasisCase where
  currentPostEvaluated : FactStatus      -- 现任职务
  virtueAndAbilityEvaluated : FactStatus -- 德才表现
  timeInCurrentPostEvaluated : FactStatus -- 担任现职时间
  workingYearsEvaluated : FactStatus     -- 工作年限

/-- 第 11 条四项授衔依据全备模型。 -/
@[legal_model] def art11GrantCriteria : LegalModel (Art11GrantBasisCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 11) "1" "授予人民警察警衔，以人民警察现任职务、德才表现、担任现职时间和工作年限为依据。")
    "授予人民警察警衔须同时以现任职务、德才表现、担任现职时间与工作年限四项法定要素为依据。"
    "各项要素具体折算权重依国务院制定的实施办法执行。"
    (fun c =>
      FactStatus.all
        [c.currentPostEvaluated, c.virtueAndAbilityEvaluated,
         c.timeInCurrentPostEvaluated, c.workingYearsEvaluated])
    (externalFacts := ["现任职务、德才表现、任现职时间与工作年限四项考核依据是否均已核实。"])

/-- 第 11 条充要与否定保真定理。 -/
theorem art11_grant_criteria_iff (c : Art11GrantBasisCase) :
    (art11GrantCriteria.expected c = .established ↔
      c.currentPostEvaluated = .established ∧ c.virtueAndAbilityEvaluated = .established ∧
      c.timeInCurrentPostEvaluated = .established ∧ c.workingYearsEvaluated = .established) ∧
    (art11GrantCriteria.expected c = .negated ↔
      c.currentPostEvaluated = .negated ∨ c.virtueAndAbilityEvaluated = .negated ∨
      c.timeInCurrentPostEvaluated = .negated ∨ c.workingYearsEvaluated = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art11GrantCriteria, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art11GrantCriteria, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 12 条明列的三类新任人民警察入职来源渠道。 -/
@[legal_model, legal_non_action] inductive PoliceIntakeChannel where
  | schoolGraduate     -- 从学校毕业
  | publicRecruitment  -- 从社会上招考录用
  | transferFromOther  -- 从其他部门调任
  deriving DecidableEq, Repr

@[legal_model] def art12IntakeChannels : LegalModel (List PoliceIntakeChannel) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 12) "1" "从学校毕业和从社会上招考录用担任人民警察的，或者从其他部门调任人民警察的，根据确定的职务，授予相应的警衔。")
    "第 12 条涵盖学校毕业、社会招考录用、他部门调任三类新任人民警察，均须根据已确定的职务授予相应编制幅度内之警衔。"
    "未先确定职务前不得直接跳过职务编制确定相应警衔。"
    [.schoolGraduate, .publicRecruitment, .transferFromOther]

@[legal_model] def art12IntakeChannelTerms : EnumerationMapping art12IntakeChannels :=
  art12IntakeChannels.mapAtoms
    [("从学校毕业", .schoolGraduate),
     ("从社会上招考录用", .publicRecruitment),
     ("从其他部门调任", .transferFromOther)]

/-- 第 12 条新进与调任授衔核验输入。 -/
@[legal_model] structure Art12IntakeGrantCase where
  channel : PoliceIntakeChannel
  postDetermined : FactStatus
  determinedPost : Post
  proposedRank : Rank

/-- 第 12 条新进与调任按确定职务授衔模型。 -/
@[legal_model] def art12IntakeGrant : LegalModel (Art12IntakeGrantCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 12) "1" "从学校毕业和从社会上招考录用担任人民警察的，或者从其他部门调任人民警察的，根据确定的职务，授予相应的警衔。")
    "三类渠道新任人民警察均须先有确定的职务，且所授警衔须落入该确定职务的法定编制警衔幅度内。"
    "仅核对第 12 条职务确定与警衔匹配要件，不替代第 13 条分级批准程序。"
    (fun c =>
      let chanOk := FactStatus.ofBool (decide (c.channel ∈ art12IntakeChannels.expected))
      FactStatus.all [chanOk, c.postDetermined, FactStatus.ofBool (inBand c.determinedPost c.proposedRank)])
    (externalFacts := ["入职渠道、是否已正式确定职务、确定的职务等级及拟授警衔。"])

/-- 第 12 条充要与否定保真定理。 -/
theorem art12_intake_grant_iff (c : Art12IntakeGrantCase) :
    (art12IntakeGrant.expected c = .established ↔
      c.postDetermined = .established ∧ inBand c.determinedPost c.proposedRank = true) ∧
    (art12IntakeGrant.expected c = .negated ↔
      c.postDetermined = .negated ∨ inBand c.determinedPost c.proposedRank = false) := by
  cases hc : c.channel <;>
    simp [art12IntakeGrant, art12IntakeChannels, LegalModel.literal,
      hc, FactStatus.all, fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg]

/-! ## 第十三条与第十八条：首次授衔与晋级分级批准权限（含跨等提前晋升双解释分歧） -/

/-- 第 13 条明列的五类人民警察警衔批准权限主体。 -/
@[legal_model, legal_non_action] inductive RankApprovalAuthority where
  | stateCouncilPremier    -- 国务院总理
  | mpsMinister            -- 公安部部长
  | provincialPoliceChief  -- 省、自治区、直辖市公安厅（局）厅（局）长
  | provincialPoliticalDir -- 省、自治区、直辖市公安厅（局）政治部主任
  | mpsPoliticalDir        -- 公安部政治部主任
  deriving DecidableEq, Repr

@[legal_model] def art13Authorities : LegalModel (List RankApprovalAuthority) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 13) "1" "首次授予人民警察警衔，按照下列规定的权限予以批准：\n（一）总警监、副总警监、一级警监、二级警监由国务院总理批准授予；\n（二）三级警监、警督由公安部部长批准授予；\n（三）警司由省、自治区、直辖市公安厅（局）厅（局）长批准授予；\n（四）警员由省、自治区、直辖市公安厅（局）政治部主任批准授予。")
    "第 13 条两款共设五类警衔首次授予批准主体（地方警司/警员分归省级厅局长与省级政治部主任，公安部机关及其直属机构警司/警员归公安部政治部主任）。"
    "国家安全、劳改劳教部门与两院司法警察的批准权限另由第 23 条第 2、3 款特别授权。"
    [.stateCouncilPremier, .mpsMinister, .provincialPoliceChief, .provincialPoliticalDir, .mpsPoliticalDir]
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 13) "2" "公安部机关及其直属机构的警司、警员由公安部政治部主任批准授予。")
      "第二款设立公安部政治部主任对公安部机关及其直属机构警司、警员的特别批准权限。"])

@[legal_model] def art13AuthorityTerms : EnumerationMapping art13Authorities :=
  art13Authorities.mapAtoms
    [("国务院总理", .stateCouncilPremier),
     ("公安部部长", .mpsMinister),
     ("省、自治区、直辖市公安厅（局）厅（局）长", .provincialPoliceChief),
     ("省、自治区、直辖市公安厅（局）政治部主任", .provincialPoliticalDir),
     ("公安部政治部主任", .mpsPoliticalDir)]

/-- 第 13 条首次授衔分级批准权限核验输入。 -/
@[legal_model] structure Art13ApprovalCase where
  isMpsHqOrDirectInstitution : Bool  -- true 表示属公安部机关及其直属机构，false 表示一般地方公安机关
  rank : Rank
  deriving DecidableEq, Repr

/-- 第 13 条首次授衔批准主体计算函数（全覆盖全部 13 级警衔及两款机构区分）。 -/
@[legal_model] def firstGrantApprover (c : Art13ApprovalCase) : RankApprovalAuthority :=
  match c.rank with
  | .«总警监» | .«副总警监» | .«一级警监» | .«二级警监» => .stateCouncilPremier
  | .«三级警监» | .«一级警督» | .«二级警督» | .«三级警督» => .mpsMinister
  | .«一级警司» | .«二级警司» | .«三级警司» =>
      if c.isMpsHqOrDirectInstitution then .mpsPoliticalDir else .provincialPoliceChief
  | .«一级警员» | .«二级警员» =>
      if c.isMpsHqOrDirectInstitution then .mpsPoliticalDir else .provincialPoliticalDir

@[legal_model] def art13FirstGrantApproval : LegalModel (Art13ApprovalCase → RankApprovalAuthority) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 13) "1" "首次授予人民警察警衔，按照下列规定的权限予以批准：\n（一）总警监、副总警监、一级警监、二级警监由国务院总理批准授予；\n（二）三级警监、警督由公安部部长批准授予；\n（三）警司由省、自治区、直辖市公安厅（局）厅（局）长批准授予；\n（四）警员由省、自治区、直辖市公安厅（局）政治部主任批准授予。")
    "按警衔等级与是否属公安部机关及其直属机构唯一确定首次授衔批准主体。"
    "总警监至三级警督不受机构层级影响，警司与警员按第 2 款区分地方与部机关直属机构。"
    firstGrantApprover
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 13) "2" "公安部机关及其直属机构的警司、警员由公安部政治部主任批准授予。")
      "第二款对公安部机关及其直属机构的警司、警员转归公安部政治部主任批准。"])

/-- 第 13 条五档审批主体全覆盖与地方/部直属机构分界定理：
完整锁定全部 13 级警衔在一般地方公安机关与公安部机关直属机构下的唯一法定批准主体（总理、公安部部长、省级公安厅局长、省级公安厅政治部主任、公安部政治部主任）。 -/
theorem art13_local_vs_mps_hq_divergence (hq : Bool) (r : Rank) :
    (art13FirstGrantApproval.expected ⟨hq, r⟩ = .stateCouncilPremier ↔ 10 ≤ level r) ∧
    (art13FirstGrantApproval.expected ⟨hq, r⟩ = .mpsMinister ↔ 6 ≤ level r ∧ level r ≤ 9) ∧
    (art13FirstGrantApproval.expected ⟨hq, r⟩ = .provincialPoliceChief ↔
      hq = false ∧ 3 ≤ level r ∧ level r ≤ 5) ∧
    (art13FirstGrantApproval.expected ⟨hq, r⟩ = .provincialPoliticalDir ↔
      hq = false ∧ level r ≤ 2) ∧
    (art13FirstGrantApproval.expected ⟨hq, r⟩ = .mpsPoliticalDir ↔
      hq = true ∧ level r ≤ 5) ∧
    (level r ≥ 6 →
      art13FirstGrantApproval.expected ⟨false, r⟩ = art13FirstGrantApproval.expected ⟨true, r⟩) ∧
    (level r ≤ 5 →
      art13FirstGrantApproval.expected ⟨true, r⟩ = .mpsPoliticalDir ∧
      art13FirstGrantApproval.expected ⟨false, r⟩ ≠ .mpsPoliticalDir) := by
  cases hq <;> cases r <;> decide

/-- 第 18 条晋级批准权限核验输入。
`currentRank` 为晋升前现衔，`targetRank` 为晋升后目标警衔，`isEarlyPromotion` 为是否属第 14 条第 4 款提前晋升。 -/
@[legal_model] structure Art18PromotionCase where
  isMpsHqOrDirectInstitution : Bool
  currentRank : Rank
  targetRank : Rank
  isEarlyPromotion : Bool
  deriving DecidableEq, Repr

/-- 第 18 条双读法输出：同时输出目标警衔读法（候选 A）与现衔字面读法（候选 B）下的批准主体。 -/
@[legal_model] structure Art18DualApprovalResult where
  approverByTargetRankReading : RankApprovalAuthority
  approverByCurrentRankLiteralReading : RankApprovalAuthority
  deriving DecidableEq, Repr

@[legal_auxiliary "判断警衔是否属于警司或警员等次（一级警司至二级警员，即 level ≤ 5）"]
private def isSiOrYuan (r : Rank) : Bool :=
  decide (level r ≤ 5)

/-- 第 18 条警衔晋级批准权限模型：
常规晋级严格援引第 13 条（按目标警衔）；提前晋升时并列呈现按目标警衔属于警司/警员读法与按现衔属于警司/警员字面读法。 -/
@[legal_model] def art18PromotionApproval : LegalModel (Art18PromotionCase → Art18DualApprovalResult) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 18) "1" "人民警察警衔晋级的批准权限适用第十三条批准权限的规定。警司、警员提前晋升的，由公安部政治部主任批准。")
    "正常晋级按目标警衔适用第 13 条权限；警司、警员提前晋升提级由公安部政治部主任批准。针对现衔为一级警司提前跨等晋升至三级警督的边界情形，并列呈现目标警衔读法（公安部部长）与现衔字面读法（公安部政治部主任）。"
    "跨等提前晋升分歧见下方两项 `.unverified` 候选解释与 `DisagreeOn` 定理，交由法学复核者结合公安部实施办法审定。"
    (fun c =>
      let regular := firstGrantApprover ⟨c.isMpsHqOrDirectInstitution, c.targetRank⟩
      let byTarget :=
        if c.isEarlyPromotion && isSiOrYuan c.targetRank then .mpsPoliticalDir else regular
      let byCurrent :=
        if c.isEarlyPromotion && isSiOrYuan c.currentRank then .mpsPoliticalDir else regular
      ⟨byTarget, byCurrent⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 13) "1" "首次授予人民警察警衔，按照下列规定的权限予以批准：\n（一）总警监、副总警监、一级警监、二级警监由国务院总理批准授予；\n（二）三级警监、警督由公安部部长批准授予；\n（三）警司由省、自治区、直辖市公安厅（局）厅（局）长批准授予；\n（四）警员由省、自治区、直辖市公安厅（局）政治部主任批准授予。")
      "第 18 条第一句明文援引第 13 条批准权限规定。"])

/-- 第 18 条双读法普遍刻画与地方警司/警员等内提前晋升提级定理：
对任意 `Art18PromotionCase` 精确刻画目标警衔读法与现衔字面读法的全部取值条件，并锁定地方警司、警员提前晋升由省级提级至公安部政治部主任。 -/
theorem art18_early_promotion_escalates_local_si_and_yuan (c : Art18PromotionCase) :
    (art18PromotionApproval.expected c).approverByTargetRankReading =
      (if c.isEarlyPromotion = true ∧ level c.targetRank ≤ 5 then .mpsPoliticalDir
       else firstGrantApprover ⟨c.isMpsHqOrDirectInstitution, c.targetRank⟩) ∧
    (art18PromotionApproval.expected c).approverByCurrentRankLiteralReading =
      (if c.isEarlyPromotion = true ∧ level c.currentRank ≤ 5 then .mpsPoliticalDir
       else firstGrantApprover ⟨c.isMpsHqOrDirectInstitution, c.targetRank⟩) ∧
    art18PromotionApproval.expected ⟨false, .«二级警司», .«一级警司», false⟩ =
      ⟨.provincialPoliceChief, .provincialPoliceChief⟩ ∧
    art18PromotionApproval.expected ⟨false, .«二级警司», .«一级警司», true⟩ =
      ⟨.mpsPoliticalDir, .mpsPoliticalDir⟩ ∧
    art18PromotionApproval.expected ⟨false, .«二级警员», .«一级警员», false⟩ =
      ⟨.provincialPoliticalDir, .provincialPoliticalDir⟩ ∧
    art18PromotionApproval.expected ⟨false, .«二级警员», .«一级警员», true⟩ =
      ⟨.mpsPoliticalDir, .mpsPoliticalDir⟩ := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · cases he : c.isEarlyPromotion <;>
      by_cases ht : level c.targetRank ≤ 5 <;>
      simp [art18PromotionApproval, isSiOrYuan, LegalModel.literal, he, ht]
  · cases he : c.isEarlyPromotion <;>
      by_cases hc : level c.currentRank ≤ 5 <;>
      simp [art18PromotionApproval, isSiOrYuan, LegalModel.literal, he, hc]

/-- 第 18 条跨等提前晋升双候选解释对（目标警衔体系读法 vs 现衔字面读法，均为 `.unverified` 待法学复核）：
- `.1`（体系候选 A）：跨等提前晋升至警督（目标警衔非警司/警员）时仍适用第 13 条由公安部部长批准，避免提前晋升审批层级反低于正常晋升；
- `.2`（字面候选 B）：按“警司、警员提前晋升”之现衔字面表述，现衔为一级警司者提前晋升至三级警督由公安部政治部主任批准，不要求公安部部长批准。 -/
@[legal_model] def art18CrossTierCandidates :
    LegalModel (Candidate Art18PromotionCase × Candidate Art18PromotionCase) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 18) "1" "人民警察警衔晋级的批准权限适用第十三条批准权限的规定。警司、警员提前晋升的，由公安部政治部主任批准。")
    "并列记录第 18 条跨等提前晋升（一级警司提前晋升三级警督）的目标警衔体系读法（公安部部长批准）与现衔字面读法（公安部政治部主任批准）两项 `.unverified` 候选解释。"
    "两项候选均标注为 `.unverified` 待法学复核，不自动择一覆盖；用于显性揭示跨等提前晋升审批层级倒挂风险。"
    ({ id := "cn_04_017_art18_target_rank_reading"
       provisionId := "cn_04_017#art18"
       methods := [.systematic]
       basis := { kind := .statutoryText
                  sourceTitle := "《中华人民共和国人民警察警衔条例》（2009修正）第13条、第18条"
                  effectiveDate := some 20090827
                  scopeNote := "按目标警衔界定第18条后句例外范围。" }
       status := .unverified
       applies := fun c => c.isEarlyPromotion = true ∧ level c.currentRank < level c.targetRank
       holds := fun c => (art18PromotionApproval.expected c).approverByTargetRankReading = .mpsMinister },
     { id := "cn_04_017_art18_current_rank_literal"
       provisionId := "cn_04_017#art18"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "《中华人民共和国人民警察警衔条例》（2009修正）第18条"
                  effectiveDate := some 20090827
                  scopeNote := "按晋升前现衔字面落入“警司、警员”范围。" }
       status := .unverified
       applies := fun c => c.isEarlyPromotion = true ∧ level c.currentRank < level c.targetRank
       holds := fun c => (art18PromotionApproval.expected c).approverByCurrentRankLiteralReading = .mpsMinister })
    (methods := [.literal, .systematic])

/-- 第 18 条跨等提前晋升精确分歧域与非空真分歧定理（反隐藏冲突）：
在提前晋升且目标警衔高于现衔的共同适用域上，两候选恰在“现衔属警司/警员（`level ≤ 5`）且目标警衔属三级警监至三级警督（`6 ≤ level ≤ 9`）”时产生分歧（对等内提前晋升及警督以上提前晋升两候选完全一致），且一级警司提前晋升三级警督构成非空真 `DisagreeOn` 见证。 -/
theorem art18_cross_tier_early_promotion_disagree :
    (∀ c : Art18PromotionCase, c.isEarlyPromotion = true → level c.currentRank < level c.targetRank →
      ((art18CrossTierCandidates.expected.1.holds c ∧ ¬art18CrossTierCandidates.expected.2.holds c) ∨
       (art18CrossTierCandidates.expected.2.holds c ∧ ¬art18CrossTierCandidates.expected.1.holds c) ↔
        level c.currentRank ≤ 5 ∧ 6 ≤ level c.targetRank ∧ level c.targetRank ≤ 9)) ∧
    DisagreeOn
      (fun c => c.isEarlyPromotion = true ∧ level c.currentRank < level c.targetRank)
      art18CrossTierCandidates.expected.1.holds
      art18CrossTierCandidates.expected.2.holds := by
  constructor
  · intro c hEarly hLt
    have hMin : ∀ (hq : Bool) (r : Rank), firstGrantApprover ⟨hq, r⟩ = .mpsMinister ↔ 6 ≤ level r ∧ level r ≤ 9 := by
      intro hq r; cases hq <;> cases r <;> decide
    have hMpsNe : RankApprovalAuthority.mpsPoliticalDir ≠ .mpsMinister := by decide
    simp only [art18CrossTierCandidates, art18PromotionApproval, LegalModel.literal, hEarly, Bool.true_and, isSiOrYuan]
    by_cases hcur : level c.currentRank ≤ 5 <;> by_cases htgt : level c.targetRank ≤ 5
    · simp only [hcur, htgt, decide_true, ↓reduceIte, hMpsNe, false_and, or_self, false_iff, not_and]
      intro _ hge; exact absurd (Nat.le_trans hge htgt) (by decide)
    · have hge6 : 6 ≤ level c.targetRank := Nat.lt_of_not_ge htgt
      simp only [hcur, htgt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hMpsNe,
        hMin, not_false_eq_true, and_true, false_and, or_false, hge6, true_and]
    · omega
    · simp only [hcur, htgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact absurd h1 h2
      · intro ⟨h1, _⟩; exact False.elim h1
  · refine ⟨⟨false, .«一级警司», .«三级警督», true⟩, ⟨rfl, by decide⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp [art18CrossTierCandidates, art18PromotionApproval, firstGrantApprover, isSiOrYuan, LegalModel.literal, level]
    · simp [art18CrossTierCandidates, art18PromotionApproval, firstGrantApprover, isSiOrYuan, LegalModel.literal, level]

/-! ## 第二十三条至第二十六条：跨系统适用与非警职务排除、国务院授权及公历施行时间轴 -/

/-- 第 23 条涵盖的五大部门系统（忠实保留 2009 修正版“劳动改造劳动教养管理部门”原文称谓）。 -/
@[legal_model, legal_non_action] inductive RankApplicableDepartment where
  | publicSecurityDept  -- 公安部门
  | stateSecurityDept   -- 国家安全部门
  | reformAndRtlDept    -- 劳动改造劳动教养管理部门（实务对应监狱系统且劳教制度已于 2013 年废止）
  | peoplesCourt        -- 人民法院
  | peoplesProcuratorate -- 人民检察院
  deriving DecidableEq, Repr

@[legal_model] def art23Departments : LegalModel (List RankApplicableDepartment) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "1" "国家安全部门、劳动改造劳动教养管理部门的人民警察，人民法院、人民检察院的司法警察的警衔工作适用本条例。")
    "第 23 条将本条例适用范围扩及国家安全部门、劳动改造劳动教养管理部门人民警察与法院、检察院司法警察，并在第 4 款连同公安部门明确排除不担任人民警察职务的人员。"
    "2009 年修正版仍保留“劳动改造劳动教养管理部门”称谓，与 1994 年《监狱法》及 2013 年废止劳动教养决定存在历史文本滞后。"
    [.publicSecurityDept, .stateSecurityDept, .reformAndRtlDept, .peoplesCourt, .peoplesProcuratorate]
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "4" "公安部门、国家安全部门和劳动改造劳动教养管理部门中不担任人民警察职务的人员，不实行警衔制度。")
      "第四款明文列出公安部门、国家安全部门和劳动改造劳动教养管理部门之非警察职务人员排除规则。"])

@[legal_model] def art23DepartmentTerms : EnumerationMapping art23Departments :=
  art23Departments.mapAtoms
    [("公安部门", .publicSecurityDept),
     ("国家安全部门", .stateSecurityDept),
     ("劳动改造劳动教养管理部门", .reformAndRtlDept),
     ("人民法院", .peoplesCourt),
     ("人民检察院", .peoplesProcuratorate)]

@[legal_model, legal_organization_use] def art23DepartmentOrgRefs :=
  art23DepartmentTerms.orgRefs fun
    | .peoplesCourt =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .peoplesProcuratorate =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | _ => none

/-- 第 23 条四款跨系统适用与授权分流核验输入。 -/
@[legal_model] structure Art23ScopeCase where
  department : RankApplicableDepartment
  holdsPoliceOrJudicialPolicePost : FactStatus

/-- 第 23 条四款结果：
- `ordinanceApplies`：该主体是否适用本条例警衔制度；
- `explicitlyExcludedByPara4`：是否落入第 4 款明文排除（公安/国安/劳改劳教部门中不担任人民警察职务者）；
- `approvalAuthorityByArt13Direct`：是否直接适用第 13 条公安系统批准权限；
- `approvalAuthoritySetByStateCouncil`：是否依第 2 款由国务院另行规定批准权限；
- `approvalAuthoritySetBySpcSpp`：是否依第 3 款由最高法、最高检参照本条例规定批准权限。 -/
@[legal_model] structure Art23Result where
  ordinanceApplies : FactStatus
  explicitlyExcludedByPara4 : FactStatus
  approvalAuthorityByArt13Direct : Bool
  approvalAuthoritySetByStateCouncil : Bool
  approvalAuthoritySetBySpcSpp : Bool
  deriving DecidableEq, Repr

/-- 第 23 条四款综合适用与授权分流模型。 -/
@[legal_model] def art23CrossBranchScope : LegalModel (Art23ScopeCase → Art23Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "1" "国家安全部门、劳动改造劳动教养管理部门的人民警察，人民法院、人民检察院的司法警察的警衔工作适用本条例。")
    "五大系统担任人民警察或司法警察职务人员均适用本条例；批准权限三轨分流（公安直接适用第 13 条，国安与劳改劳教由国务院规定，两院司法警察由最高法/最高检参照本条例规定）；公安、国安与劳改劳教部门中不担任人民警察职务人员依第 4 款明文不实行警衔制度。"
    "对是否担任人民警察职务未核定时，适用与排除状态均保持 `.undetermined`，不静默折叠。"
    (fun c =>
      let inPara4Dept := match c.department with
        | .publicSecurityDept | .stateSecurityDept | .reformAndRtlDept => true
        | .peoplesCourt | .peoplesProcuratorate => false
      let para4Excl := if inPara4Dept then c.holdsPoliceOrJudicialPolicePost.not else .negated
      let direct13 := c.department == .publicSecurityDept
      let bySc := c.department == .stateSecurityDept || c.department == .reformAndRtlDept
      let bySpcSpp := c.department == .peoplesCourt || c.department == .peoplesProcuratorate
      ⟨c.holdsPoliceOrJudicialPolicePost, para4Excl, direct13, bySc, bySpcSpp⟩)
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "2" "国家安全部门、劳动改造劳动教养管理部门的人民警察警衔授予和晋级的批准权限，由国务院规定。")
        "第二款授权国务院规定国安与劳改劳教部门人民警察警衔授予和晋级批准权限。",
       .related
        (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "3" "司法警察警衔授予和晋级的批准权限，由最高人民法院、最高人民检察院参照本条例规定。")
        "第三款授权最高法、最高检参照本条例规定司法警察警衔授予和晋级批准权限。",
       .related
        (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "4" "公安部门、国家安全部门和劳动改造劳动教养管理部门中不担任人民警察职务的人员，不实行警衔制度。")
        "第四款明文排除三类行政部门中不担任人民警察职务的人员。"])
    (externalFacts := ["所属部门系统及是否担任人民警察或司法警察职务之事实。"])

/-- 第 23 条全五字段三轨批准权限划分、三值精确保真与第 4 款非警职务排除定理。 -/
theorem art23_three_tracks_and_para4_exclusion (c : Art23ScopeCase) :
    ((art23CrossBranchScope.expected c).ordinanceApplies = c.holdsPoliceOrJudicialPolicePost) ∧
    ((art23CrossBranchScope.expected c).explicitlyExcludedByPara4 = .established ↔
      (c.department = .publicSecurityDept ∨ c.department = .stateSecurityDept ∨ c.department = .reformAndRtlDept) ∧
      c.holdsPoliceOrJudicialPolicePost = .negated) ∧
    ((art23CrossBranchScope.expected c).explicitlyExcludedByPara4 = .negated ↔
      (c.department = .peoplesCourt ∨ c.department = .peoplesProcuratorate) ∨
      c.holdsPoliceOrJudicialPolicePost = .established) ∧
    ((art23CrossBranchScope.expected c).approvalAuthorityByArt13Direct = true ↔
      c.department = .publicSecurityDept) ∧
    ((art23CrossBranchScope.expected c).approvalAuthoritySetByStateCouncil = true ↔
      c.department = .stateSecurityDept ∨ c.department = .reformAndRtlDept) ∧
    ((art23CrossBranchScope.expected c).approvalAuthoritySetBySpcSpp = true ↔
      c.department = .peoplesCourt ∨ c.department = .peoplesProcuratorate) := by
  cases hd : c.department <;> cases hp : c.holdsPoliceOrJudicialPolicePost <;>
    simp [art23CrossBranchScope, LegalModel.literal, hd, hp, FactStatus.not]

/-- 第 24 条与第 25 条国务院制定配套办法授权核验输入。 -/
@[legal_model] structure Art24Art25DelegationCase where
  isStateCouncil : FactStatus
  isInsigniaStyleAndWearingRules : FactStatus
  isImplementationMeasures : FactStatus

/-- 第 24 条（标志式样与佩带办法）与第 25 条（实施办法）国务院专属立法授权结果。 -/
@[legal_model] structure Art24Art25Result where
  art24InsigniaRuleAuthorized : FactStatus
  art25ImplMeasureAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 第 24 条与第 25 条国务院授权模型。 -/
@[legal_model] def art24AndArt25StateCouncilRules :
    LegalModel (Art24Art25DelegationCase → Art24Art25Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 24) "1" "人民警察警衔标志的式样和佩带办法，由国务院制定。")
    "人民警察警衔标志的式样和佩带办法（第 24 条）与本条例的实施办法（第 25 条）均专归国务院制定。"
    "地方机关或部门不得越权制定替代国务院职权的警衔标志式样或整部条例实施办法。"
    (fun c =>
      ⟨c.isStateCouncil.and c.isInsigniaStyleAndWearingRules,
       c.isStateCouncil.and c.isImplementationMeasures⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 25) "1" "本条例的实施办法由国务院制定。")
      "第 25 条将本条例的实施办法制定权专归国务院。"])
    (externalFacts := ["制定主体是否为国务院以及所涉规范事项属性。"])

/-- 第 24 条充要与否定保真定理：警衔标志的式样和佩带办法专归国务院制定。 -/
theorem art24_insignia_rule_iff (c : Art24Art25DelegationCase) :
    ((art24AndArt25StateCouncilRules.expected c).art24InsigniaRuleAuthorized = .established ↔
      c.isStateCouncil = .established ∧ c.isInsigniaStyleAndWearingRules = .established) ∧
    ((art24AndArt25StateCouncilRules.expected c).art24InsigniaRuleAuthorized = .negated ↔
      c.isStateCouncil = .negated ∨ c.isInsigniaStyleAndWearingRules = .negated) := by
  simp [art24AndArt25StateCouncilRules, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 25 条充要与否定保真定理：本条例的实施办法专归国务院制定。 -/
theorem art25_impl_measure_iff (c : Art24Art25DelegationCase) :
    ((art24AndArt25StateCouncilRules.expected c).art25ImplMeasureAuthorized = .established ↔
      c.isStateCouncil = .established ∧ c.isImplementationMeasures = .established) ∧
    ((art24AndArt25StateCouncilRules.expected c).art25ImplMeasureAuthorized = .negated ↔
      c.isStateCouncil = .negated ∨ c.isImplementationMeasures = .negated) := by
  simp [art24AndArt25StateCouncilRules, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 26 条原条例公布施行日（1992-07-01）与 2009 修正施行日（2009-08-27）精确公历分期结果。 -/
@[legal_model] structure Art26CalendarResult where
  validCalendarDate : Bool
  ordinanceInForce : Bool
  in1992OriginalWindow : Bool
  in2009AmendedEdition : Bool
  deriving DecidableEq, Repr

/-- 第 26 条施行与 2009 修正公历分期模型（使用 `Ymd.ofDay?` 拒绝非法公历日期）。 -/
@[legal_model] def art26EffectiveTimeline : LegalModel (Nat → Art26CalendarResult) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 26) "1" "本条例自公布之日起施行。")
    "《人民警察警衔条例》自 1992 年 7 月 1 日公布之日起施行；2009 年 8 月 27 日全国人大常委会修正决定自公布之日起施行，19920701 至 20090826 为原版窗口，20090827 起适用 2009 修正版；非法公历日期一律返回 false。"
    "仅刻画整部条例与 2009 修正版的公历生效区间，不涉及个案溯及力。"
    (fun ymd =>
      let valid := (Ymd.ofDay? ymd).isSome
      let inForce := valid && decide (19920701 ≤ ymd)
      let in1992 := valid && decide (19920701 ≤ ymd ∧ ymd < 20090827)
      let in2009 := valid && decide (20090827 ≤ ymd)
      ⟨valid, inForce, in1992, in2009⟩)
    (methods := [.literal, .historical])
    (supporting := [.historical
      (SourceText.inEdition ⟨"npc_20090827_partial_laws_amendment", "2009-08-27"⟩ (.ordinary 1) "1"
        "本决定自公布之日起施行。")
      "2009 年 8 月 27 日十一届全国人大常委会第十次会议关于修改部分法律的决定自公布之日起施行。"])
    (assumptions := ["日期输入为 YYYYMMDD 整数并经 `CnLaw.TimePeriod.Ymd.ofDay?` 公历校验。"])

/-- 第 26 条全四字段精确公历阈值与三段互斥完整分期定理。 -/
theorem art26_calendar_partition_iff (ymd : Nat) :
    ((art26EffectiveTimeline.expected ymd).validCalendarDate = (Ymd.ofDay? ymd).isSome) ∧
    ((art26EffectiveTimeline.expected ymd).ordinanceInForce = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 19920701 ≤ ymd) ∧
    ((art26EffectiveTimeline.expected ymd).in1992OriginalWindow = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 19920701 ≤ ymd ∧ ymd < 20090827) ∧
    ((art26EffectiveTimeline.expected ymd).in2009AmendedEdition = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 20090827 ≤ ymd) ∧
    ((art26EffectiveTimeline.expected ymd).ordinanceInForce = true ↔
      (art26EffectiveTimeline.expected ymd).in1992OriginalWindow = true ∨
      (art26EffectiveTimeline.expected ymd).in2009AmendedEdition = true) ∧
    ¬((art26EffectiveTimeline.expected ymd).in1992OriginalWindow = true ∧
      (art26EffectiveTimeline.expected ymd).in2009AmendedEdition = true) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art26EffectiveTimeline, LegalModel.literal]
  · simp [art26EffectiveTimeline, LegalModel.literal]
  · simp [art26EffectiveTimeline, LegalModel.literal]
  · simp only [art26EffectiveTimeline, LegalModel.literal, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hv, hge⟩
      by_cases hlt : ymd < 20090827
      · exact Or.inl ⟨hv, hge, hlt⟩
      · exact Or.inr ⟨hv, Nat.le_of_not_lt hlt⟩
    · rintro (⟨hv, hge, _⟩ | ⟨hv, hge⟩)
      · exact ⟨hv, hge⟩
      · exact ⟨hv, Nat.le_trans (by decide : 19920701 ≤ 20090827) hge⟩
  · simp only [art26EffectiveTimeline, LegalModel.literal, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨_, _, hlt⟩, ⟨_, hge⟩⟩
    exact Nat.not_lt_of_ge hge hlt

/-- 第 26 条临界公历与非法日期锚点验证（1992-06-30、1992-07-01、1992-02-30 非法日、2009-08-26、2009-08-27）。 -/
example :
    (art26EffectiveTimeline.expected 19920630).ordinanceInForce = false ∧
    (art26EffectiveTimeline.expected 19920701).in1992OriginalWindow = true ∧
    (art26EffectiveTimeline.expected 19920230).validCalendarDate = false ∧
    (art26EffectiveTimeline.expected 20090826).in1992OriginalWindow = true ∧
    (art26EffectiveTimeline.expected 20090827).in2009AmendedEdition = true := by
  decide

/-! ## 逐条原文—规则机器核验（NormVerify）完整原文映射 -/

/-- 第 1 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt1P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt1P1Scope : LegalModel (List NVArt1P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 1) "1" "为了加强人民警察队伍的革命化、现代化、正规化建设，增强人民警察的责任心、荣誉感和组织纪律性，有利于人民警察的指挥、管理和执行职务，根据宪法，制定本条例。")
    "第 1 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 1 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt1P1Mapping : LegalModel.EnumerationMapping nvArt1P1Scope :=
  nvArt1P1Scope.mapSingle "为了加强人民警察队伍的革命化、现代化、正规化建设，增强人民警察的责任心、荣誉感和组织纪律性，有利于人民警察的指挥、管理和执行职务，根据宪法，制定本条例。"

/-- 第 2 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt2P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt2P1Scope : LegalModel (List NVArt2P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 2) "1" "人民警察实行警衔制度。")
    "第 2 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 2 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt2P1Mapping : LegalModel.EnumerationMapping nvArt2P1Scope :=
  nvArt2P1Scope.mapSingle "人民警察实行警衔制度。"

/-- 第 3 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt3P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt3P1Scope : LegalModel (List NVArt3P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 3) "1" "警衔是区分人民警察等级、表明人民警察身份的称号、标志和国家给予人民警察的荣誉。")
    "第 3 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 3 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt3P1Mapping : LegalModel.EnumerationMapping nvArt3P1Scope :=
  nvArt3P1Scope.mapSingle "警衔是区分人民警察等级、表明人民警察身份的称号、标志和国家给予人民警察的荣誉。"

/-- 第 5 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt5P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt5P1Scope : LegalModel (List NVArt5P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 5) "1" "警衔高的人民警察对警衔低的人民警察，警衔高的为上级。当警衔高的人民警察在职务上隶属于警衔低的人民警察时，职务高的为上级。")
    "第 5 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 5 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt5P1Mapping : LegalModel.EnumerationMapping nvArt5P1Scope :=
  nvArt5P1Scope.mapSingle "警衔高的人民警察对警衔低的人民警察，警衔高的为上级。当警衔高的人民警察在职务上隶属于警衔低的人民警察时，职务高的为上级。"

/-- 第 6 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt6P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt6P1Scope : LegalModel (List NVArt6P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 6) "1" "公安部主管人民警察警衔工作。")
    "第 6 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 6 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt6P1Mapping : LegalModel.EnumerationMapping nvArt6P1Scope :=
  nvArt6P1Scope.mapSingle "公安部主管人民警察警衔工作。"

/-- 第 10 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt10P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt10P1Scope : LegalModel (List NVArt10P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 10) "1" "人民警察警衔按照人民警察职务等级编制警衔授予。")
    "第 10 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 10 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt10P1Mapping : LegalModel.EnumerationMapping nvArt10P1Scope :=
  nvArt10P1Scope.mapSingle "人民警察警衔按照人民警察职务等级编制警衔授予。"

/-- 第 11 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt11P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt11P1Scope : LegalModel (List NVArt11P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 11) "1" "授予人民警察警衔，以人民警察现任职务、德才表现、担任现职时间和工作年限为依据。")
    "第 11 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 11 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt11P1Mapping : LegalModel.EnumerationMapping nvArt11P1Scope :=
  nvArt11P1Scope.mapSingle "授予人民警察警衔，以人民警察现任职务、德才表现、担任现职时间和工作年限为依据。"

/-- 第 12 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt12P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt12P1Scope : LegalModel (List NVArt12P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 12) "1" "从学校毕业和从社会上招考录用担任人民警察的，或者从其他部门调任人民警察的，根据确定的职务，授予相应的警衔。")
    "第 12 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 12 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt12P1Mapping : LegalModel.EnumerationMapping nvArt12P1Scope :=
  nvArt12P1Scope.mapSingle "从学校毕业和从社会上招考录用担任人民警察的，或者从其他部门调任人民警察的，根据确定的职务，授予相应的警衔。"

/-- 第 13 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt13P1Clause where
  | clause1
  | clause2
  | clause3
  | clause4
  | clause5
  deriving DecidableEq, Repr

@[legal_model] def nvArt13P1Scope : LegalModel (List NVArt13P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 13) "1" "首次授予人民警察警衔，按照下列规定的权限予以批准：\n（一）总警监、副总警监、一级警监、二级警监由国务院总理批准授予；\n（二）三级警监、警督由公安部部长批准授予；\n（三）警司由省、自治区、直辖市公安厅（局）厅（局）长批准授予；\n（四）警员由省、自治区、直辖市公安厅（局）政治部主任批准授予。")
    "第 13 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 13 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1, .clause2, .clause3, .clause4, .clause5]

@[legal_model] def nvArt13P1Mapping : LegalModel.EnumerationMapping nvArt13P1Scope :=
  nvArt13P1Scope.mapAtoms
    [("首次授予人民警察警衔，按照下列规定的权限予以批准：", .clause1),
     ("（一）总警监、副总警监、一级警监、二级警监由国务院总理批准授予；", .clause2),
     ("（二）三级警监、警督由公安部部长批准授予；", .clause3),
     ("（三）警司由省、自治区、直辖市公安厅（局）厅（局）长批准授予；", .clause4),
     ("（四）警员由省、自治区、直辖市公安厅（局）政治部主任批准授予。", .clause5)]

/-- 第 13 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt13P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt13P2Scope : LegalModel (List NVArt13P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 13) "2" "公安部机关及其直属机构的警司、警员由公安部政治部主任批准授予。")
    "第 13 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 13 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt13P2Mapping : LegalModel.EnumerationMapping nvArt13P2Scope :=
  nvArt13P2Scope.mapSingle "公安部机关及其直属机构的警司、警员由公安部政治部主任批准授予。"

/-- 第 18 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt18P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt18P1Scope : LegalModel (List NVArt18P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 18) "1" "人民警察警衔晋级的批准权限适用第十三条批准权限的规定。警司、警员提前晋升的，由公安部政治部主任批准。")
    "第 18 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 18 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt18P1Mapping : LegalModel.EnumerationMapping nvArt18P1Scope :=
  nvArt18P1Scope.mapSingle "人民警察警衔晋级的批准权限适用第十三条批准权限的规定。警司、警员提前晋升的，由公安部政治部主任批准。"

/-- 第 23 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt23P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt23P1Scope : LegalModel (List NVArt23P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "1" "国家安全部门、劳动改造劳动教养管理部门的人民警察，人民法院、人民检察院的司法警察的警衔工作适用本条例。")
    "第 23 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 23 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt23P1Mapping : LegalModel.EnumerationMapping nvArt23P1Scope :=
  nvArt23P1Scope.mapSingle "国家安全部门、劳动改造劳动教养管理部门的人民警察，人民法院、人民检察院的司法警察的警衔工作适用本条例。"

/-- 第 23 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt23P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt23P2Scope : LegalModel (List NVArt23P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "2" "国家安全部门、劳动改造劳动教养管理部门的人民警察警衔授予和晋级的批准权限，由国务院规定。")
    "第 23 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 23 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt23P2Mapping : LegalModel.EnumerationMapping nvArt23P2Scope :=
  nvArt23P2Scope.mapSingle "国家安全部门、劳动改造劳动教养管理部门的人民警察警衔授予和晋级的批准权限，由国务院规定。"

/-- 第 23 条第 3 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt23P3Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt23P3Scope : LegalModel (List NVArt23P3Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "3" "司法警察警衔授予和晋级的批准权限，由最高人民法院、最高人民检察院参照本条例规定。")
    "第 23 条第 3 款完整原文条款范围逐字映射。"
    "仅用于核对第 23 条第 3 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt23P3Mapping : LegalModel.EnumerationMapping nvArt23P3Scope :=
  nvArt23P3Scope.mapSingle "司法警察警衔授予和晋级的批准权限，由最高人民法院、最高人民检察院参照本条例规定。"

/-- 第 23 条第 4 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt23P4Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt23P4Scope : LegalModel (List NVArt23P4Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 23) "4" "公安部门、国家安全部门和劳动改造劳动教养管理部门中不担任人民警察职务的人员，不实行警衔制度。")
    "第 23 条第 4 款完整原文条款范围逐字映射。"
    "仅用于核对第 23 条第 4 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt23P4Mapping : LegalModel.EnumerationMapping nvArt23P4Scope :=
  nvArt23P4Scope.mapSingle "公安部门、国家安全部门和劳动改造劳动教养管理部门中不担任人民警察职务的人员，不实行警衔制度。"

/-- 第 24 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt24P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt24P1Scope : LegalModel (List NVArt24P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 24) "1" "人民警察警衔标志的式样和佩带办法，由国务院制定。")
    "第 24 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 24 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt24P1Mapping : LegalModel.EnumerationMapping nvArt24P1Scope :=
  nvArt24P1Scope.mapSingle "人民警察警衔标志的式样和佩带办法，由国务院制定。"

/-- 第 26 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt26P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt26P1Scope : LegalModel (List NVArt26P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_017", "2009-08-27"⟩ (.ordinary 26) "1" "本条例自公布之日起施行。")
    "第 26 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 26 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt26P1Mapping : LegalModel.EnumerationMapping nvArt26P1Scope :=
  nvArt26P1Scope.mapSingle "本条例自公布之日起施行。"

end CnLaw.Semantics.Administrative.PoliceRank.GovernanceAndApproval
