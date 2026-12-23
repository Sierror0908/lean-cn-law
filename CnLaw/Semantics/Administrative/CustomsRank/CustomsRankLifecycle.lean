import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国海关关衔条例》总则、授予、晋级、保留降级取消与附则（第1至6、9至14、16至18、20至23条）

## 法源与版别
- 法律标识：`cn_04_041`（2003 年 2 月 28 日第九届全国人大常委会第三十二次会议通过、主席令第八十五号公布并施行）。
- 文本核对：与固定官方镜像 `lexifina/china-law@8cfb75cf`（`法律/海关关衔条例/第001条.md` 至 `第023条.md`）逐字一致。
- 与既有模块分工：本模块覆盖全部 19 条未建模条文（第 1–6、9–14、16–18、20–23 条）；第 7、8、15、19 条保留既有模块
  `CnLaw.Semantics.Administrative.CustomsRank.Adjustment` 不动（全法合并达 23 / 23 条 100% 覆盖）。

## 建模导航与核心发现
1. **第 1–6 条（总则、六类海关机构公务员范围、缉私警察分流与上下级反转）**：
   - 第 2 条明确海关总署、分署、特派员办公室、各直属海关、隶属海关和办事处的国家公务员可授关衔，
     而**海关缉私警察实行人民警察警衔制度**，排除在本条例关衔授予之外；
   - 第 5 条刻画逆向职务隶属反转关衔上下级，同衔无职务隶属正文未规定。
2. **第 9–11 条与第 17 条（四依据、定职后授衔、四档批准权限及“一级关务督办以下”边界双读）**：
   - 第 11 条第（三）（四）项使用“一级关务督办以下”：按含本数读法（`≤ 5`），全部 13 级关衔无缝覆盖；
     若按严格不含本数读法（`< 5`），`一级关务督办`（第 5 级）将落入审批权限真空；以 `.unverified` 双 `Candidate`
     及 `DisagreeOn` 显性证出该边界差异；
   - 第 17 条明文规定关衔晋级批准权限完全适用第 11 条，不存在军官军衔条例（第 16 vs 23 条）或消防救援衔条例（第 16/17 vs 20/21 条）
     的首授与晋升权限偏移。
3. **第 12–14、16 条（三年/四年精确公历晋级期限、第 12 条与第 14 条全衔无缝分割及跨等培训门控不对称）**：
   - 证明第 12 条“二级关务督察以下”（第 1 至 7 级按 3 年/4 年定限晋升至一级关务督察）与第 14 条“一级关务督察以上”
     （第 8 至 12 级选升）在全部 12 个可晋升关衔上构成**零重叠、零空白的精确划分**；
   - 全部 3 年与 4 年晋级期限采用 `CnLaw.Kernel.TimePeriod.Ymd.addYearsClamped?` 精确公历年算术；
   - 第 16 条跨等晋升培训合格门控仅列出 `关务员→关务督办`、`关务督办→关务督察`、`关务督察→关务监督` 三道跨等边界，
     **未将 `关务监督→海关副总监/海关总监` 列入本条强制培训前提**（显性证明该跨等不对称）。
4. **第 18、20–23 条（退休保留但禁佩标志、处分降级与二级关务员豁免、开除/涉罪免办批准手续自动取消与施行边界）**：
   - 第 18 条退休保留关衔但**明文禁止佩带标志**（严格区别于消防救援衔条例第 23 条与军官军衔条例第 6 条）；
   - 第 20 条处分降级适用原关衔批准权限、按降级后等级重算公历晋级期限，且**不适用于二级关务员**；
   - 第 21 条开除处分或涉罪被判剥夺政治权利/有期徒刑以上刑罚时**取消关衔且不再履行批准手续**，退休后犯罪同样适用。
-/

namespace CnLaw.Semantics.Administrative.MilitaryFireCustomsRanks.CustomsRankLifecycle

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.TimePeriod CnLaw.Interpretation

/-! ## 基础衔级表示（严格遵循第 7 条五等十三级，供本模块 19 条实质规则共用；第 7 条本身不重复登记覆盖） -/

/-- 海关关衔五等（按第 7 条由高至低）。 -/
@[legal_model, legal_non_action] inductive CustomsTier where
  /-- 海关总监、海关副总监。 -/
  | commissioner
  /-- 关务监督。 -/
  | supervisor
  /-- 关务督察。 -/
  | inspector
  /-- 关务督办。 -/
  | superintendent
  /-- 关务员。 -/
  | officer
  deriving DecidableEq, Repr

/-- 海关关衔十三级（按第 7 条由高至低）。 -/
@[legal_model, legal_non_action] inductive CustomsGrade where
  | haiguanZongjian
  | haiguanFuzongjian
  | yijiJiandu
  | erjiJiandu
  | sanjiJiandu
  | yijiDucha
  | erjiDucha
  | sanjiDucha
  | yijiDuban
  | erjiDuban
  | sanjiDuban
  | yijiGuanwuyuan
  | erjiGuanwuyuan
  deriving DecidableEq, Repr

/-- 海关关衔十三级保序编码（二级关务员 = 1 至 海关总监 = 13）。 -/
@[legal_model] def customsGradeLevel : CustomsGrade → Nat
  | .haiguanZongjian => 13
  | .haiguanFuzongjian => 12
  | .yijiJiandu => 11
  | .erjiJiandu => 10
  | .sanjiJiandu => 9
  | .yijiDucha => 8
  | .erjiDucha => 7
  | .sanjiDucha => 6
  | .yijiDuban => 5
  | .erjiDuban => 4
  | .sanjiDuban => 3
  | .yijiGuanwuyuan => 2
  | .erjiGuanwuyuan => 1

/-- 海关关衔所属等次（用于等次核对与第 16 条跨等边界说明）。 -/
@[legal_model] def customsGradeTier : CustomsGrade → CustomsTier
  | .haiguanZongjian | .haiguanFuzongjian => .commissioner
  | .yijiJiandu | .erjiJiandu | .sanjiJiandu => .supervisor
  | .yijiDucha | .erjiDucha | .sanjiDucha => .inspector
  | .yijiDuban | .erjiDuban | .sanjiDuban => .superintendent
  | .yijiGuanwuyuan | .erjiGuanwuyuan => .officer

@[legal_model] def customsTiersRefModel : LegalModel (List CustomsTier) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 7, "1"⟩ "海关关衔设下列五等十三级：\n（一）海关总监、海关副总监；\n（二）关务监督：一级、二级、三级；\n（三）关务督察：一级、二级、三级；\n（四）关务督办：一级、二级、三级；\n（五）关务员：一级、二级。")
    "本模块引用第 7 条五等结构用于第 16 条跨等培训边界与第 11–14 条分级权限核验。"
    "第 7 条本身已由既有模块 CustomsRank.Adjustment 覆盖，本处仅作类型词项绑定，不重复登记覆盖分片。"
    [.commissioner, .supervisor, .inspector, .superintendent, .officer]

@[legal_model] def customsGradeTierRefModel : LegalModel (CustomsGrade → CustomsTier) :=
  customsTiersRefModel.withExpected
    customsGradeTier
    "十三级海关关衔唯一归属五等之一。"
    "辅助核对第 16 条跨等培训边界。"

@[legal_model] def customsTierMap : EnumerationMapping customsTiersRefModel :=
  customsTiersRefModel.mapAtoms
    [("海关总监、海关副总监", .commissioner),
     ("关务监督", .supervisor),
     ("关务督察", .inspector),
     ("关务督办", .superintendent),
     ("关务员", .officer)]

@[legal_model] def customsGradesRefModel : LegalModel (List CustomsGrade) :=
  customsTiersRefModel.withExpected
    [.haiguanZongjian, .haiguanFuzongjian,
     .yijiJiandu, .erjiJiandu, .sanjiJiandu,
     .yijiDucha, .erjiDucha, .sanjiDucha,
     .yijiDuban, .erjiDuban, .sanjiDuban,
     .yijiGuanwuyuan, .erjiGuanwuyuan]
    "本模块引用第 7 条十三级全集用于第 5、11–14、16–17、20 条规则建模。"
    "同条既有模块已证明 1..13 双射；本处保证十三级构造子与原文词项绑定完整。"

@[legal_model] def customsGradeMap : EnumerationMapping customsGradesRefModel :=
  customsGradesRefModel.mapEntries
    [("海关总监", [.haiguanZongjian]),
     ("海关副总监", [.haiguanFuzongjian]),
     ("关务监督：一级、二级、三级", [.yijiJiandu, .erjiJiandu, .sanjiJiandu]),
     ("关务督察：一级、二级、三级", [.yijiDucha, .erjiDucha, .sanjiDucha]),
     ("关务督办：一级、二级、三级", [.yijiDuban, .erjiDuban, .sanjiDuban]),
     ("关务员：一级、二级", [.yijiGuanwuyuan, .erjiGuanwuyuan])]

/-! ## 第一章 总则（第1至6条） -/

/-- 第 1 条：立法目的与宪法依据要件。 -/
@[legal_model] structure CustomsPurposeFacts where
  constitutionalBasis : FactStatus
  strengthenCustomsTeam : FactStatus
  responsibilityHonorDiscipline : FactStatus
  facilitateLawfulDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条：加强海关队伍建设等目的与宪法依据。 -/
@[legal_model] def art1PurposeModel : LegalModel (CustomsPurposeFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 1, "1"⟩ "为了加强海关队伍建设，增强海关工作人员的责任感、荣誉感和组织纪律性，有利于海关工作人员依法履行职责，根据宪法，制定本条例。")
    "本条例根据宪法制定，旨在加强海关队伍建设、增强责任感荣誉感组织纪律性并促进依法履职。"
    "属总则目的性条款，不直接替代具体授衔或晋级条件。"
    (fun f => FactStatus.all [f.constitutionalBasis, f.strengthenCustomsTeam,
      f.responsibilityHonorDiscipline, f.facilitateLawfulDuty])
    (externalFacts := ["制度措施是否具备宪法依据与三项队伍建设履职目的。"])

theorem art1_purpose_conjunction (f : CustomsPurposeFacts) :
    (art1PurposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.strengthenCustomsTeam = .established ∧
      f.responsibilityHonorDiscipline = .established ∧
      f.facilitateLawfulDuty = .established) ∧
    (art1PurposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.strengthenCustomsTeam = .negated ∨
      f.responsibilityHonorDiscipline = .negated ∨
      f.facilitateLawfulDuty = .negated) := by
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

/-- 第 2 条明列的六类海关机构。 -/
@[legal_model, legal_non_action] inductive CustomsOrganType where
  /-- 海关总署。 -/
  | gacHeadquarters
  /-- 分署。 -/
  | regionalBranch
  /-- 特派员办公室。 -/
  | commissionerOffice
  /-- 各直属海关。 -/
  | directCustoms
  /-- 隶属海关。 -/
  | subordinateCustoms
  /-- 办事处。 -/
  | customsOffice
  deriving DecidableEq, Repr

@[legal_model] def art2CustomsOrgansModel : LegalModel (List CustomsOrganType) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 2, "1"⟩ "海关实行关衔制度。海关总署、分署、特派员办公室、各直属海关、隶属海关和办事处的国家公务员可以授予海关关衔。")
    "第 2 条第 1 款列明六类海关机构中的国家公务员可授予海关关衔；第 2 款将海关缉私警察明确排除至人民警察警衔制度。"
    "须同时核验所属机构、国家公务员身份与非海关缉私警察三项要件。"
    [.gacHeadquarters, .regionalBranch, .commissionerOffice,
     .directCustoms, .subordinateCustoms, .customsOffice]
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 2, "2"⟩ "海关缉私警察实行人民警察警衔制度。") "第 2 款将海关缉私警察分流至人民警察警衔制度。"])

@[legal_model] def art2CustomsOrganMap : EnumerationMapping art2CustomsOrgansModel :=
  art2CustomsOrgansModel.mapAtoms
    [("海关总署", .gacHeadquarters),
     ("分署", .regionalBranch),
     ("特派员办公室", .commissionerOffice),
     ("各直属海关", .directCustoms),
     ("隶属海关", .subordinateCustoms),
     ("办事处", .customsOffice)]

/-- 第 2 条授衔资格核验输入。 -/
@[legal_model] structure Art2EligibilityInput where
  organ : Option CustomsOrganType
  isStateCivilServant : FactStatus
  isAntiSmugglingPolice : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条：六类海关机构国家公务员且非海关缉私警察方可授予海关关衔（缉私警察转适用人民警察警衔制度）。 -/
@[legal_model] def art2EligibilityModel : LegalModel (Art2EligibilityInput → FactStatus) :=
  art2CustomsOrgansModel.withExpected
    (fun i =>
      let organGate : FactStatus := match i.organ with
        | some _ => .established
        | none => .undetermined
      FactStatus.all [organGate, i.isStateCivilServant, i.isAntiSmugglingPolice.not])
    "国家公务员在六类海关机构任职且核定非海关缉私警察时具备授予海关关衔资格；若核定为海关缉私警察则直接否定（转适用警衔制度）；任一事实未决保持未决。"
    "不将“可以授予”强行转化为无条件必须授予。"

/-- 第 2 条全称三态保真与缉私警察排除定理：完整刻画成立、否定与未决三态，核定为缉私警察恒否定，未核定任一要件不塌缩为否定。 -/
theorem art2_anti_smuggling_police_excluded (i : Art2EligibilityInput) :
    (art2EligibilityModel.expected i = .established ↔
      i.organ.isSome = true ∧ i.isStateCivilServant = .established ∧ i.isAntiSmugglingPolice = .negated) ∧
    (art2EligibilityModel.expected i = .negated ↔
      i.isStateCivilServant = .negated ∨ i.isAntiSmugglingPolice = .established) ∧
    art2EligibilityModel.expected ⟨some .directCustoms, .established, .undetermined⟩ = .undetermined ∧
    art2EligibilityModel.expected ⟨none, .established, .negated⟩ = .undetermined := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · cases i with
    | mk o cs asp =>
      cases o with
      | none => cases cs <;> cases asp <;> decide
      | some o' => cases o' <;> cases cs <;> cases asp <;> decide
  · cases i with
    | mk o cs asp =>
      cases o with
      | none => cases cs <;> cases asp <;> decide
      | some o' => cases o' <;> cases cs <;> cases asp <;> decide

/-- 第 3 条：关衔的三重法定属性要件。 -/
@[legal_model] structure Art3CustomsRankNatureFacts where
  distinguishesGrade : FactStatus
  signifiesIdentityTitleAndInsignia : FactStatus
  stateHonor : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条：关衔是区分等级、表明身份的称号标志和国家给予的荣誉。 -/
@[legal_model] def art3RankNatureModel : LegalModel (Art3CustomsRankNatureFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 3, "1"⟩ "关衔是区分海关工作人员等级、表明海关工作人员身份的称号、标志和国家给予海关工作人员的荣誉。")
    "关衔兼具等级区分、身份称号标志与国家荣誉三重属性（与军官军衔条例第 3 条同构，未如消防救援衔条例第 3 条明示“相应待遇的依据”）。"
    "仅刻画关衔法律性质，不推导具体津贴待遇。"
    (fun f => FactStatus.all [f.distinguishesGrade, f.signifiesIdentityTitleAndInsignia, f.stateHonor])
    (externalFacts := ["待核定关衔称号标志的三项法定属性。"])

theorem art3_nature_conjunction (f : Art3CustomsRankNatureFacts) :
    (art3RankNatureModel.expected f = .established ↔
      f.distinguishesGrade = .established ∧
      f.signifiesIdentityTitleAndInsignia = .established ∧
      f.stateHonor = .established) ∧
    (art3RankNatureModel.expected f = .negated ↔
      f.distinguishesGrade = .negated ∨
      f.signifiesIdentityTitleAndInsignia = .negated ∨
      f.stateHonor = .negated) := by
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

/-- 第 4 条：海关工作人员实行职务等级编制关衔。 -/
@[legal_model] structure Art4PostEstablishmentFacts where
  isCustomsStaff : FactStatus
  postGradeDetermined : FactStatus
  withinPostRankBand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4PostEstablishmentModel : LegalModel (Art4PostEstablishmentFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 4, "1"⟩ "海关工作人员实行职务等级编制关衔。")
    "海关工作人员授衔遵循职务等级编制关衔制度，须核定海关工作人员身份、职务等级且关衔处于第 8 条对应编制幅度内。"
    "具体十档职务编制幅度见既有模块 CustomsRank.Adjustment。"
    (fun f => FactStatus.all [f.isCustomsStaff, f.postGradeDetermined, f.withinPostRankBand])
    (externalFacts := ["海关工作人员身份、职务等级及是否落入编制幅度。"])

theorem art4_post_establishment_iff (f : Art4PostEstablishmentFacts) :
    (art4PostEstablishmentModel.expected f = .established ↔
      f.isCustomsStaff = .established ∧
      f.postGradeDetermined = .established ∧
      f.withinPostRankBand = .established) ∧
    (art4PostEstablishmentModel.expected f = .negated ↔
      f.isCustomsStaff = .negated ∨
      f.postGradeDetermined = .negated ∨
      f.withinPostRankBand = .negated) := by
  have hand : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated :=
    fun a b => by cases a <;> cases b <;> decide
  have hall : ∀ xs : List FactStatus, FactStatus.all xs = .negated ↔ .negated ∈ xs := by
    intro xs; induction xs with
    | nil => decide
    | cons x xs ih => simp [FactStatus.all, hand, ih, eq_comm]
  constructor
  · simp only [art4PostEstablishmentModel, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art4PostEstablishmentModel, LegalModel.literal, hall, List.mem_cons, List.not_mem_nil, or_false,
      eq_comm]

/-- 第 5 条上下级判定结果。 -/
@[legal_auxiliary "第5条上下级判定函数的结构化输出，非条文闭合词表"]
inductive CustomsSuperiorityOutcome where
  | firstSuperior
  | secondSuperior
  | unspecified
  | undetermined
  deriving DecidableEq, Repr

/-- 第 5 条输入：两名海关工作人员的关衔及逆向职务隶属三态事实。 -/
@[legal_model] structure Art5SuperiorityInput where
  firstGrade : CustomsGrade
  secondGrade : CustomsGrade
  higherRankSubordinateInDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第 5 条：关衔高者一般为上级；关衔高者在职务上隶属于关衔低者时，职务高者为上级；同衔无明文规定。 -/
@[legal_model] def art5SuperiorityModel : LegalModel (Art5SuperiorityInput → CustomsSuperiorityOutcome) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 5, "1"⟩ "关衔高的海关工作人员对关衔低的海关工作人员，关衔高的为上级。当关衔高的海关工作人员在职务上隶属于关衔低的海关工作人员时，职务高的为上级。")
    "关衔不等时一般由关衔高者为上级，若成立逆向职务隶属则反转为职务高者（关衔低者）为上级，隶属未决保持未决；同衔正文未规定，保持未明示。"
    "与军官军衔条例第 5 条及消防救援衔条例第 4 条结构平行。"
    (fun i =>
      let l1 := customsGradeLevel i.firstGrade
      let l2 := customsGradeLevel i.secondGrade
      if l2 < l1 then
        match i.higherRankSubordinateInDuty with
        | .established => .secondSuperior
        | .negated => .firstSuperior
        | .undetermined => .undetermined
      else if l1 < l2 then
        match i.higherRankSubordinateInDuty with
        | .established => .firstSuperior
        | .negated => .secondSuperior
        | .undetermined => .undetermined
      else
        .unspecified)
    (externalFacts := ["两名海关工作人员关衔及是否存在逆向职务隶属关系。"])

theorem art5_duty_override_and_equal_silence (a b : CustomsGrade) :
    (customsGradeLevel b < customsGradeLevel a →
      art5SuperiorityModel.expected ⟨a, b, .negated⟩ = .firstSuperior ∧
      art5SuperiorityModel.expected ⟨a, b, .established⟩ = .secondSuperior ∧
      art5SuperiorityModel.expected ⟨a, b, .undetermined⟩ = .undetermined) ∧
    (customsGradeLevel a < customsGradeLevel b →
      art5SuperiorityModel.expected ⟨a, b, .negated⟩ = .secondSuperior ∧
      art5SuperiorityModel.expected ⟨a, b, .established⟩ = .firstSuperior ∧
      art5SuperiorityModel.expected ⟨a, b, .undetermined⟩ = .undetermined) ∧
    (∀ sub, art5SuperiorityModel.expected ⟨a, a, sub⟩ = .unspecified) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [art5SuperiorityModel, LegalModel.literal, h]
  · intro h
    have hn : ¬ customsGradeLevel b < customsGradeLevel a := Nat.not_lt.mpr (Nat.le_of_lt h)
    simp [art5SuperiorityModel, LegalModel.literal, h, hn]
  · intro sub
    simp [art5SuperiorityModel, LegalModel.literal]

/-- 第 6 条：海关总署主管关衔工作。 -/
@[legal_model] def art6CompetentAuthorityModel : LegalModel (FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 6, "1"⟩ "海关总署主管关衔工作。")
    "全国海关关衔工作由海关总署主管；核定为海关总署成立，非该机关否定，未核定保持未决。"
    "不替代第 11 条国务院总理或各直属海关关长的具体授晋批准权。"
    (fun isGac => isGac)
    (externalFacts := ["行使主管职权的机关是否为海关总署。"])

theorem art6_competent_authority_iff (f : FactStatus) :
    (art6CompetentAuthorityModel.expected f = .established ↔ f = .established) ∧
    (art6CompetentAuthorityModel.expected f = .negated ↔ f = .negated) ∧
    (art6CompetentAuthorityModel.expected f = .undetermined ↔ f = .undetermined) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ## 第三章 关衔的授予（第9至11条） -/

/-- 第 9 条：授予关衔的四项法定依据。 -/
@[legal_model] structure Art9GrantBasisFacts where
  currentPost : FactStatus
  moralAndAbility : FactStatus
  tenureInPost : FactStatus
  totalWorkYears : FactStatus
  deriving DecidableEq, Repr

/-- 第 9 条：关衔的授予以现任职务、德才表现、任职时间和工作年限为依据。 -/
@[legal_model] def art9GrantBasisModel : LegalModel (Art9GrantBasisFacts → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 9, "1"⟩ "关衔的授予以海关工作人员现任职务、德才表现、任职时间和工作年限为依据。")
    "授予关衔须综合核验现任职务、德才表现、任职时间与工作年限四项法定依据。"
    "较消防救援衔条例第 13 条少列“学历学位”一项。"
    (fun f => FactStatus.all [f.currentPost, f.moralAndAbility, f.tenureInPost, f.totalWorkYears])
    (externalFacts := ["四项授衔依据的考核核定状态。"])

theorem art9_four_bases_iff (f : Art9GrantBasisFacts) :
    (art9GrantBasisModel.expected f = .established ↔
      f.currentPost = .established ∧
      f.moralAndAbility = .established ∧
      f.tenureInPost = .established ∧
      f.totalWorkYears = .established) ∧
    (art9GrantBasisModel.expected f = .negated ↔
      f.currentPost = .negated ∨
      f.moralAndAbility = .negated ∨
      f.tenureInPost = .negated ∨
      f.totalWorkYears = .negated) := by
  have hand : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated :=
    fun a b => by cases a <;> cases b <;> decide
  have hall : ∀ xs : List FactStatus, FactStatus.all xs = .negated ↔ .negated ∈ xs := by
    intro xs; induction xs with
    | nil => decide
    | cons x xs ih => simp [FactStatus.all, hand, ih, eq_comm]
  constructor
  · simp only [art9GrantBasisModel, LegalModel.literal, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art9GrantBasisModel, LegalModel.literal, hall, List.mem_cons, List.not_mem_nil, or_false,
      eq_comm]

/-- 第 10 条明列的两类新进海关工作人员来源。 -/
@[legal_model, legal_non_action] inductive CustomsEntryChannel where
  /-- 海关招考录用。 -/
  | examRecruitment
  /-- 从其他部门调任。 -/
  | interDepartmentTransfer
  deriving DecidableEq, Repr

@[legal_model] def art10EntryChannelsModel : LegalModel (List CustomsEntryChannel) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 10, "1"⟩ "海关招考录用海关工作人员或者从其他部门调任海关工作人员，在确定职务后授予相应的关衔。")
    "无论是招考录用还是从其他部门调任，均以“确定职务”为授予相应关衔的前置程序条件。"
    "未确定职务前不得提前授予关衔。"
    [.examRecruitment, .interDepartmentTransfer]

@[legal_model] def art10EntryChannelMap : EnumerationMapping art10EntryChannelsModel :=
  art10EntryChannelsModel.mapAtoms
    [("招考录用", .examRecruitment),
     ("从其他部门调任", .interDepartmentTransfer)]

/-- 第 10 条：招考录用或调任人员确定职务前置门控模型。 -/
@[legal_model] def art10InitialGrantGateModel :
    LegalModel (CustomsEntryChannel → FactStatus → FactStatus → FactStatus) :=
  art10EntryChannelsModel.withExpected
    (fun _ postDetermined rankMatchesPost => postDetermined.and rankMatchesPost)
    "招考录用与部门调任人员均须在确定职务且拟授关衔与职务相应后，方可授予关衔。"
    "两类入口适用完全相同的确定职务前置门控。"

theorem art10_post_determination_required (ch : CustomsEntryChannel) (pd rm : FactStatus) :
    (art10InitialGrantGateModel.expected ch pd rm = .established ↔
      pd = .established ∧ rm = .established) ∧
    (art10InitialGrantGateModel.expected ch pd rm = .negated ↔
      pd = .negated ∨ rm = .negated) := by
  refine ⟨FactStatus.and_eq_established_iff pd rm, ?_⟩
  cases ch <;> cases pd <;> cases rm <;> decide

/-- 第 11 条明列的四类关衔批准授予主体。 -/
@[legal_model, legal_non_action] inductive CustomsApprovalAuthority where
  /-- 国务院总理。 -/
  | stateCouncilPremier
  /-- 海关总署署长。 -/
  | gacMinister
  /-- 海关总署政治部主任（海关总署机关及派出机构）。 -/
  | gacPoliticalDeptDirector
  /-- 各直属海关关长（各直属海关、隶属海关）。 -/
  | directCustomsDirector
  deriving DecidableEq, Repr

/-- 第 11 条第（三）（四）项所区分的两类机构归属（用于一级关务督办以下分权）。 -/
@[legal_model, legal_non_action] inductive CustomsUnitAffiliation where
  /-- 海关总署机关及海关总署派出机构。 -/
  | gacHeadquartersOrDispatched
  /-- 各直属海关、隶属海关。 -/
  | directOrSubordinateCustoms
  deriving DecidableEq, Repr

@[legal_model] def art11AuthoritiesModel : LegalModel (List CustomsApprovalAuthority) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 11, "1"⟩ "关衔按照下列规定权限批准授予：\n（一）海关总监、海关副总监、一级关务监督、二级关务监督由国务院总理批准授予；\n（二）三级关务监督至三级关务督察，由海关总署署长批准授予；\n（三）海关总署机关及海关总署派出机构的一级关务督办以下的关衔由海关总署政治部主任批准授予；\n（四）各直属海关、隶属海关的一级关务督办以下的关衔由各直属海关关长批准授予。")
    "第 11 条将关衔批准授予权限划分为国务院总理、海关总署署长、海关总署政治部主任及各直属海关关长四类主体。"
    "其中第（三）（四）项对一级关务督办以下按单位归属分权；第 2 条提及的“办事处”归属须依其隶属总署派出机构还是直属海关另行核定。"
    [.stateCouncilPremier, .gacMinister, .gacPoliticalDeptDirector, .directCustomsDirector]

@[legal_model] def art11AuthorityMap : EnumerationMapping art11AuthoritiesModel :=
  art11AuthoritiesModel.mapAtoms
    [("国务院总理", .stateCouncilPremier),
     ("海关总署署长", .gacMinister),
     ("海关总署政治部主任", .gacPoliticalDeptDirector),
     ("各直属海关关长", .directCustomsDirector)]

@[legal_model] def art11AffiliationsModel : LegalModel (List CustomsUnitAffiliation) :=
  art11AuthoritiesModel.withExpected
    [.gacHeadquartersOrDispatched, .directOrSubordinateCustoms]
    "第 11 条第（三）（四）项将一级关务督办以下审批按总署机关及派出机构与直属/隶属海关二元划分。"
    "办事处等分支机构须在外部事实中明确归入二者之一。"

@[legal_model] def art11AffiliationMap : EnumerationMapping art11AffiliationsModel :=
  art11AffiliationsModel.mapAtoms
    [("海关总署机关及海关总署派出机构", .gacHeadquartersOrDispatched),
     ("各直属海关、隶属海关", .directOrSubordinateCustoms)]

/-- 第 11 条审批权限输入。 -/
@[legal_model] structure Art11ApprovalInput where
  grade : CustomsGrade
  affiliation : CustomsUnitAffiliation
  deriving DecidableEq, Repr

/-- 第 11 条含本数读法（读法甲：“一级关务督办以下”含一级关务督办，无缝覆盖全部 13 级关衔）。 -/
@[legal_model] def art11InclusiveApproval (i : Art11ApprovalInput) : Option CustomsApprovalAuthority :=
  let lv := customsGradeLevel i.grade
  if 10 ≤ lv then some .stateCouncilPremier
  else if 6 ≤ lv then some .gacMinister
  else
    match i.affiliation with
    | .gacHeadquartersOrDispatched => some .gacPoliticalDeptDirector
    | .directOrSubordinateCustoms => some .directCustomsDirector

/-- 第 11 条不含本数读法（读法乙：“一级关务督办以下”若严格按 `< 5` 理解，则在 `一级关务督办` 处产生权限真空 `none`）。 -/
@[legal_model] def art11ExclusiveApproval (i : Art11ApprovalInput) : Option CustomsApprovalAuthority :=
  let lv := customsGradeLevel i.grade
  if 10 ≤ lv then some .stateCouncilPremier
  else if 6 ≤ lv then some .gacMinister
  else if lv < 5 then
    match i.affiliation with
    | .gacHeadquartersOrDispatched => some .gacPoliticalDeptDirector
    | .directOrSubordinateCustoms => some .directCustomsDirector
  else
    none

@[legal_model] def art11InclusiveApprovalModel :
    LegalModel (Art11ApprovalInput → Option CustomsApprovalAuthority) :=
  art11AuthoritiesModel.withExpected
    art11InclusiveApproval
    "体系含本数读法：“一级关务督办以下”包含一级关务督办（1 至 5 级），与第（二）项（6 至 9 级）、第（一）项（10 至 13 级）无缝覆盖全部 13 级。"
    "消除一级关务督办审批主体真空。"

@[legal_model] def art11ExclusiveApprovalModel :
    LegalModel (Art11ApprovalInput → Option CustomsApprovalAuthority) :=
  art11AuthoritiesModel.withExpected
    art11ExclusiveApproval
    "对照不含本数读法：若“以下”按严格低于理解，则一级关务督办（第 5 级）不落入任何一项，返回 `none`。"
    "用于显性对照“以下”含本数与否对第 11 条完备性的决定性影响。"

@[legal_auxiliary "第11条一级关务督办以下含本数与否对照候选甲（直属/隶属海关关长批准权）"]
def art11InclusiveCandidate : Candidate Art11ApprovalInput :=
  { id := "cn_04_041_art11_below_yiji_duban_inclusive"
    provisionId := "cn_04_041#11"
    methods := [.literal, .systematic]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《中华人民共和国海关关衔条例》第11条（“以下”含本数体系完整读法）"
        effectiveDate := some 20030228
        scopeNote := "第（四）项直属海关关长批准范围包含一级关务督办（1 至 5 级），对第 6 至 13 级及总署机关归属仍为假。" }
    status := .unverified
    applies := fun _ => True
    holds := fun i => art11InclusiveApprovalModel.expected i = some .directCustomsDirector }

@[legal_auxiliary "第11条一级关务督办以下含本数与否对照候选乙（直属/隶属海关关长批准权）"]
def art11ExclusiveCandidate : Candidate Art11ApprovalInput :=
  { id := "cn_04_041_art11_below_yiji_duban_exclusive"
    provisionId := "cn_04_041#11"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "《中华人民共和国海关关衔条例》第11条（“以下”不含本数对照读法）"
        effectiveDate := some 20030228
        scopeNote := "若第（四）项不含一级关务督办，直属海关关长批准范围限于第 1 至 4 级，第 5 级出现审批真空。" }
    status := .unverified
    applies := fun _ => True
    holds := fun i => art11ExclusiveApprovalModel.expected i = some .directCustomsDirector }

/-- 第 11 条完备性与非重言双读精确分歧域定理：
1) 含本数读法对全部 13 级恒有唯一批准主体，不含本数读法恰在 `一级关务督办` 处产生真空；
2) 两候选（直属海关关长批准权，均非重言）当且仅当在 `grade = .yijiDuban ∧ affiliation = .directOrSubordinateCustoms` 上分歧。 -/
theorem art11_complete_under_inclusive_and_disagreement_at_yiji_duban :
    (∀ i : Art11ApprovalInput, (art11InclusiveApprovalModel.expected i).isSome = true) ∧
    (∀ i : Art11ApprovalInput, art11ExclusiveApprovalModel.expected i = none ↔ i.grade = .yijiDuban) ∧
    (∀ i : Art11ApprovalInput,
      ((art11InclusiveCandidate.holds i ∧ ¬ art11ExclusiveCandidate.holds i) ∨
       (¬ art11InclusiveCandidate.holds i ∧ art11ExclusiveCandidate.holds i)) ↔
        (i.grade = .yijiDuban ∧ i.affiliation = .directOrSubordinateCustoms)) ∧
    DisagreeOn (fun _ : Art11ApprovalInput => True)
      art11InclusiveCandidate.holds
      art11ExclusiveCandidate.holds := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨g, a⟩
    cases g <;> cases a <;> decide
  · intro ⟨g, a⟩
    cases g <;> cases a <;> decide
  · intro ⟨g, a⟩
    dsimp [art11InclusiveCandidate, art11ExclusiveCandidate]
    cases g <;> cases a <;> decide
  · refine ⟨⟨.yijiDuban, .directOrSubordinateCustoms⟩, trivial, Or.inl ?_⟩
    dsimp [art11InclusiveCandidate, art11ExclusiveCandidate]
    constructor <;> decide

/-! ## 第四章 关衔的晋级（第12至14、16、17条；第15条保留既有模块不动） -/

/-- 第 12、14 条晋级机制分类。 -/
@[legal_auxiliary "第12条定限晋升与第14条选升的结构化分流输出"]
inductive CustomsPromotionTrack where
  | fixedTermYears (years : Nat)
  | selectionBased
  | topRank
  deriving DecidableEq, Repr

/-- 第 12 条与第 14 条：按当前关衔映射晋级机制（1–4 级每 3 年升一级至一级关务督办；5–7 级每 4 年升一级至一级关务督察；8–12 级选升；13 级顶衔）。 -/
@[legal_model] def customsPromotionTrack : CustomsGrade → CustomsPromotionTrack
  | .erjiGuanwuyuan | .yijiGuanwuyuan | .sanjiDuban | .erjiDuban => .fixedTermYears 3
  | .yijiDuban | .sanjiDucha | .erjiDucha => .fixedTermYears 4
  | .yijiDucha | .sanjiJiandu | .erjiJiandu | .yijiJiandu | .haiguanFuzongjian => .selectionBased
  | .haiguanZongjian => .topRank

/-- 第 12 条精确公历到期日计算输入。 -/
@[legal_model] structure Art12IntervalInput where
  currentGrade : CustomsGrade
  withinPostBandForNextStep : FactStatus
  grantDate : Ymd
  deriving DecidableEq, Repr

/-- 第 12 条精确公历到期日输出（使用 `TimePeriod.Ymd.addYearsClamped?`，零 365 天近似）。 -/
@[legal_model] structure Art12IntervalResult where
  eligibleForFixedTerm : FactStatus
  dueDate : Option Ymd
  deriving DecidableEq, Repr

/-- 第 12 条：二级关务督察以下在其职务等级编制关衔幅度内，二级关务员至一级关务督办每三年晋升一级，一级关务督办至一级关务督察每四年晋升一级。 -/
@[legal_model] def art12FixedIntervalModel : LegalModel (Art12IntervalInput → Art12IntervalResult) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 12, "1"⟩ "二级关务督察以下关衔的海关工作人员，在其职务等级编制关衔幅度内，按照下列期限晋级：\n二级关务员至一级关务督办，每三年晋升一级；\n一级关务督办至一级关务督察，每四年晋升一级。")
    "第 1 至 4 级每次晋升间隔 3 个公历年（直至晋升为一级关务督办），第 5 至 7 级每次晋升间隔 4 个公历年（直至晋升为一级关务督察），且均须处于本职务等级编制关衔幅度内。"
    "采用 `Ymd.addYearsClamped?` 精确计算公历周年；一级关务督察以上不适用本条定限晋升。"
    (fun i =>
      match customsPromotionTrack i.currentGrade with
      | .fixedTermYears yrs =>
        let due := i.grantDate.addYearsClamped? yrs
        match i.withinPostBandForNextStep with
        | .established => ⟨.established, due⟩
        | .negated => ⟨.negated, none⟩
        | .undetermined => ⟨.undetermined, due⟩
      | .selectionBased | .topRank => ⟨.negated, none⟩)
    (assumptions := ["3 年/4 年按公历周年计算，闰日 2 月 29 日加 3 年截断至 2 月 28 日，加 4 年仍为 2 月 29 日。"])
    (externalFacts := ["现关衔、晋升一级是否仍在职务编制幅度内及原授衔日期。"])

/-- 第 12 条全称双分量、三态保真与公历闰日阶梯边界定理：对任意 `Art12IntervalInput` 全称刻画两分量并验证 3/4 年闰日边界。 -/
theorem art12_calendar_step_and_leap_day_boundary (i : Art12IntervalInput) :
    (art12FixedIntervalModel.expected i =
      match customsPromotionTrack i.currentGrade with
      | .fixedTermYears yrs =>
        let due := i.grantDate.addYearsClamped? yrs
        match i.withinPostBandForNextStep with
        | .established => ⟨.established, due⟩
        | .negated => ⟨.negated, none⟩
        | .undetermined => ⟨.undetermined, due⟩
      | .selectionBased | .topRank => ⟨.negated, none⟩) ∧
    art12FixedIntervalModel.expected ⟨.erjiDuban, .established, ⟨2024, 2, 29⟩⟩ =
      ⟨.established, some ⟨2027, 2, 28⟩⟩ ∧
    art12FixedIntervalModel.expected ⟨.yijiDuban, .established, ⟨2024, 2, 29⟩⟩ =
      ⟨.established, some ⟨2028, 2, 29⟩⟩ ∧
    art12FixedIntervalModel.expected ⟨.yijiDuban, .undetermined, ⟨2024, 2, 29⟩⟩ =
      ⟨.undetermined, some ⟨2028, 2, 29⟩⟩ ∧
    art12FixedIntervalModel.expected ⟨.yijiDucha, .established, ⟨2024, 2, 29⟩⟩ = ⟨.negated, none⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 第 13 条期满考核与突出功绩提前晋升输出（明确区分未到期不触发延期与期满考核不合格之应当延期晋升）。 -/
@[legal_auxiliary "第13条期满考核与提前晋升的结构化处置结果"]
inductive Art13PromotionDecision where
  | promoteStepByStep
  | delayPromotion
  | eligibleEarlyPromotion
  | notYetDue
  | notInFixedTermScope
  | undetermined
  deriving DecidableEq, Repr

/-- 第 13 条输入：现关衔、期满事实、考核具备晋级条件事实、工作突出功绩与批准事实。 -/
@[legal_model] structure Art13AppraisalInput where
  currentGrade : CustomsGrade
  intervalExpired : FactStatus
  qualifiedOnAppraisal : FactStatus
  outstandingWorkAchievement : FactStatus
  approvedForEarlyPromotion : FactStatus
  deriving DecidableEq, Repr

/-- 第 13 条：二级关务督察以下期满考核合格应当逐级晋升、不合格应当延期晋升；尚未期满的，有突出功绩且经批准可以提前晋升，
否则属未到晋级期限（`.notYetDue`，不构成考核不合格之“延期晋升”）。 -/
@[legal_model] def art13AppraisalPromotionModel :
    LegalModel (Art13AppraisalInput → Art13PromotionDecision) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 13, "1"⟩ "二级关务督察以下关衔的海关工作人员，晋级期限届满，经考核具备晋级条件的，应当逐级晋升；不具备晋级条件的，应当延期晋升。在工作中有突出功绩的，经批准可以提前晋升。")
    "在二级关务督察以下范围内：期限届满时考核合格须逐级晋升、不合格须延期晋升；尚未期满但具突出功绩且经批准可提前晋升，不具提前晋升条件则属尚未到期（不构成延期晋升）；事实未核定保持未决。"
    "一级关务督察以上归第 14 条选升，不落入本条。"
    (fun i =>
      match customsPromotionTrack i.currentGrade with
      | .fixedTermYears _ =>
        match i.intervalExpired with
        | .established =>
          match i.qualifiedOnAppraisal with
          | .established => .promoteStepByStep
          | .negated => .delayPromotion
          | .undetermined => .undetermined
        | .negated =>
          match i.outstandingWorkAchievement.and i.approvedForEarlyPromotion with
          | .established => .eligibleEarlyPromotion
          | .negated => .notYetDue
          | .undetermined => .undetermined
        | .undetermined => .undetermined
      | .selectionBased | .topRank => .notInFixedTermScope)
    (externalFacts := ["晋级期限届满、考核结论、突出功绩认定及提前晋升批准。"])

/-- 第 13 条全称六分支精确刻画定理：完整区分期满合格逐级晋升、期满不合格延期晋升、未期满无提前条件（`.notYetDue`）、
明确未期满且具突出功绩并经批准的提前晋升（`.eligibleEarlyPromotion`）、非定限范围及未决保真（含期满状态未定保持未决）。 -/
theorem art13_appraisal_and_early_promotion_cases (i : Art13AppraisalInput) :
    (art13AppraisalPromotionModel.expected i = .promoteStepByStep ↔
      customsGradeLevel i.currentGrade ≤ 7 ∧
      i.intervalExpired = .established ∧ i.qualifiedOnAppraisal = .established) ∧
    (art13AppraisalPromotionModel.expected i = .delayPromotion ↔
      customsGradeLevel i.currentGrade ≤ 7 ∧
      i.intervalExpired = .established ∧ i.qualifiedOnAppraisal = .negated) ∧
    (art13AppraisalPromotionModel.expected i = .notYetDue ↔
      customsGradeLevel i.currentGrade ≤ 7 ∧
      i.intervalExpired = .negated ∧
      (i.outstandingWorkAchievement = .negated ∨ i.approvedForEarlyPromotion = .negated)) ∧
    (art13AppraisalPromotionModel.expected i = .eligibleEarlyPromotion ↔
      customsGradeLevel i.currentGrade ≤ 7 ∧
      i.intervalExpired = .negated ∧
      i.outstandingWorkAchievement = .established ∧ i.approvedForEarlyPromotion = .established) ∧
    (art13AppraisalPromotionModel.expected i = .notInFixedTermScope ↔
      8 ≤ customsGradeLevel i.currentGrade) ∧
    (art13AppraisalPromotionModel.expected i = .undetermined ↔
      customsGradeLevel i.currentGrade ≤ 7 ∧
      (i.intervalExpired = .undetermined ∨
        (i.intervalExpired = .established ∧ i.qualifiedOnAppraisal = .undetermined) ∨
        (i.intervalExpired = .negated ∧
          i.outstandingWorkAchievement.and i.approvedForEarlyPromotion = .undetermined))) := by
  cases i with
  | mk g exp q ach app =>
    cases g <;> cases exp <;> cases q <;> cases ach <;> cases app <;> decide

/-- 第 13 条回归定理：定限晋升关衔在期满状态未核定（`.undetermined`）时，即使考核合格、有突出功绩且已获提前晋升批准，
仍必须保持 `.undetermined`；补全为已期满输出逐级晋升（`.promoteStepByStep`），补全为未期满才输出提前晋升（`.eligibleEarlyPromotion`）。 -/
theorem art13_interval_undetermined_stays_undetermined_regression
    (g : CustomsGrade) (hg : customsGradeLevel g ≤ 7) :
    (∀ q ach app : FactStatus,
      art13AppraisalPromotionModel.expected ⟨g, .undetermined, q, ach, app⟩ = .undetermined) ∧
    art13AppraisalPromotionModel.expected
      ⟨g, .undetermined, .established, .established, .established⟩ = .undetermined ∧
    art13AppraisalPromotionModel.expected
      ⟨g, .established, .established, .established, .established⟩ = .promoteStepByStep ∧
    art13AppraisalPromotionModel.expected
      ⟨g, .negated, .established, .established, .established⟩ = .eligibleEarlyPromotion := by
  cases g <;> simp [customsGradeLevel] at hg <;>
    exact ⟨fun q ach app => by cases q <;> cases ach <;> cases app <;> decide, rfl, rfl, rfl⟩

/-- 第 14 条：一级关务督察以上在职务等级编制关衔幅度内，根据德才表现和工作实绩实行选升。 -/
@[legal_model] structure Art14SelectionInput where
  currentGrade : CustomsGrade
  withinPostBandForNextStep : FactStatus
  moralAndAbilityQualified : FactStatus
  workPerformanceQualified : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14SelectionPromotionModel : LegalModel (Art14SelectionInput → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 14, "1"⟩ "一级关务督察以上关衔的海关工作人员晋级，在职务等级编制关衔幅度内，根据其德才表现和工作实绩实行选升。")
    "一级关务督察至海关副总监（第 8 至 12 级）晋升须在职务编制幅度内，并结合德才表现与工作实绩实行选升；二级关务督察以下归第 12 条定限晋升，海关总监已达顶衔。"
    "选升不设固定年限。"
    (fun i =>
      match customsPromotionTrack i.currentGrade with
      | .selectionBased =>
        FactStatus.all [i.withinPostBandForNextStep, i.moralAndAbilityQualified, i.workPerformanceQualified]
      | .fixedTermYears _ | .topRank => .negated)
    (externalFacts := ["现关衔、编制幅度余量、德才表现与工作实绩考核。"])

/-- 第 12 条与第 14 条全衔无缝划分定理：全部 12 个可晋升关衔（除最高衔海关总监外）
被第 12 条定限晋升（1..7 级）与第 14 条选升（8..12 级）零重叠、零空白地完整划分。 -/
theorem art12_and_art14_exact_partition_of_promotable_ranks (g : CustomsGrade) :
    ((customsPromotionTrack g = .fixedTermYears 3 ∨ customsPromotionTrack g = .fixedTermYears 4) ↔
      customsGradeLevel g ≤ 7) ∧
    (customsPromotionTrack g = .selectionBased ↔ 8 ≤ customsGradeLevel g ∧ customsGradeLevel g ≤ 12) ∧
    (customsPromotionTrack g = .topRank ↔ g = .haiguanZongjian) := by
  cases g <;> decide

/-- 第 14 条选升三要件全称三态充要定理（成立、否定与未决保真）。 -/
theorem art14_selection_promotion_iff (i : Art14SelectionInput) :
    (art14SelectionPromotionModel.expected i = .established ↔
      customsPromotionTrack i.currentGrade = .selectionBased ∧
      i.withinPostBandForNextStep = .established ∧
      i.moralAndAbilityQualified = .established ∧
      i.workPerformanceQualified = .established) ∧
    (art14SelectionPromotionModel.expected i = .negated ↔
      customsPromotionTrack i.currentGrade ≠ .selectionBased ∨
      i.withinPostBandForNextStep = .negated ∨
      i.moralAndAbilityQualified = .negated ∨
      i.workPerformanceQualified = .negated) := by
  have hand : ∀ a b : FactStatus, a.and b = .negated ↔ a = .negated ∨ b = .negated :=
    fun a b => by cases a <;> cases b <;> decide
  have hall : ∀ xs : List FactStatus, FactStatus.all xs = .negated ↔ .negated ∈ xs := by
    intro xs; induction xs with
    | nil => decide
    | cons x xs ih => simp [FactStatus.all, hand, ih, eq_comm]
  constructor
  · cases hg : customsPromotionTrack i.currentGrade <;>
      simp [art14SelectionPromotionModel, LegalModel.literal, hg, FactStatus.all_eq_established_iff]
  · cases hg : customsPromotionTrack i.currentGrade <;>
      simp [art14SelectionPromotionModel, LegalModel.literal, hg, hall, eq_comm]

/-- 第 16 条：跨等晋升强制培训合格门控输入（当前关衔、目标关衔与培训合格状态）。 -/
@[legal_model] structure Art16TrainingGateInput where
  fromGrade : CustomsGrade
  toGrade : CustomsGrade
  passedTraining : FactStatus
  deriving DecidableEq, Repr

/-- 第 16 条判定两关衔之间是否跨越法定三道必须培训的等次边界：
`关务员→关务督办`、`关务督办→关务督察`、`关务督察→关务监督`（不含 `关务监督→海关总监/副总监`）。 -/
@[legal_model] def crossesArt16TrainingBoundary (fromG toG : CustomsGrade) : Bool :=
  let f := customsGradeLevel fromG
  let t := customsGradeLevel toG
  (f ≤ 2 && 3 ≤ t) || (f ≤ 5 && 6 ≤ t) || (f ≤ 8 && 9 ≤ t)

/-- 第 16 条：关务员晋升关务督办、关务督办晋升关务督察、关务督察晋升关务监督，经培训合格后方可晋升。 -/
@[legal_model] def art16CrossTierTrainingModel :
    LegalModel (Art16TrainingGateInput → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 16, "1"⟩ "关务员晋升关务督办，关务督办晋升关务督察，关务督察晋升关务监督，经培训合格后，方可晋升。")
    "凡向上晋升跨越关务员/关务督办、关务督办/关务督察或关务督察/关务监督任一边界的，均须核定培训合格方可晋升；同等等内晋升或关务监督晋升海关副总监/总监不在本条列举的培训门槛内。"
    "本条亦未明文豁免第 15 条因职务提升补足下限而跨等晋升的情形，二者衔接留供法学复核。"
    (fun i =>
      if customsGradeLevel i.toGrade ≤ customsGradeLevel i.fromGrade then .negated
      else if crossesArt16TrainingBoundary i.fromGrade i.toGrade then i.passedTraining
      else .established)
    (externalFacts := ["原关衔、目标关衔及培训合格考核结论。"])

/-- 第 16 条全称三道跨等边界、三态保真与顶等不对称定理：
1) 向下或同级恒否定；跨三道法定边界严格返回 `passedTraining`（保真 `.undetermined`）；
2) 同等内晋升及最高等跨等（`一级关务监督→海关副总监`）无需本条培训。 -/
theorem art16_three_boundaries_and_top_tier_asymmetry (f t : CustomsGrade) (p : FactStatus) :
    art16CrossTierTrainingModel.expected ⟨f, t, p⟩ =
      (if customsGradeLevel t ≤ customsGradeLevel f then .negated
       else if crossesArt16TrainingBoundary f t then p
       else .established) ∧
    art16CrossTierTrainingModel.expected ⟨.yijiGuanwuyuan, .sanjiDuban, .undetermined⟩ = .undetermined ∧
    art16CrossTierTrainingModel.expected ⟨.yijiDuban, .sanjiDucha, .negated⟩ = .negated ∧
    art16CrossTierTrainingModel.expected ⟨.yijiDucha, .sanjiJiandu, .negated⟩ = .negated ∧
    art16CrossTierTrainingModel.expected ⟨.yijiJiandu, .haiguanFuzongjian, .negated⟩ = .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 第 17 条：关衔晋级的批准权限完全适用第 11 条的规定。 -/
@[legal_model] def art17PromotionApprovalModel :
    LegalModel (Art11ApprovalInput → Option CustomsApprovalAuthority) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 17, "1"⟩ "关衔晋级的批准权限适用本条例第十一条的规定。")
    "关衔晋级完全转致适用第 11 条的批准权限划分（含本数体系读法），首授与晋升批准主体完全一致。"
    "与军官军衔条例（第 16 vs 23 条）及消防救援衔条例（第 16/17 vs 20/21 条）的首授与晋升权限偏移形成鲜明对照。"
    art11InclusiveApproval

/-- 第 17 条转致恒等定理：对全部 13 级关衔与全部单位归属，第 17 条晋级批准权限与第 11 条首次授予权限完全一致。 -/
theorem art17_promotion_equals_art11_initial (i : Art11ApprovalInput) :
    art17PromotionApprovalModel.expected i = art11InclusiveApprovalModel.expected i := rfl

/-! ## 第五章 关衔的保留、降级、取消（第18、20、21条；第19条保留既有模块不动） -/

/-- 第 18 条明列的四类离职/退休事由。 -/
@[legal_model, legal_non_action] inductive CustomsDepartureReason where
  /-- 退休（保留关衔，但不得佩带标志）。 -/
  | retirement
  /-- 调离（不予保留）。 -/
  | transferOut
  /-- 辞职（不予保留）。 -/
  | resignation
  /-- 被辞退（不予保留）。 -/
  | dismissal
  deriving DecidableEq, Repr

@[legal_model] def art18DepartureReasonsModel : LegalModel (List CustomsDepartureReason) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 18, "1"⟩ "海关工作人员退休后，其关衔予以保留，但不得佩带标志。")
    "第 18 条区分退休与调离、辞职、被辞退四类情形：退休保留关衔但明文禁止佩带标志，其余三类不予保留。"
    "退休后如犯罪仍依第 21 条第 2 款取消关衔。"
    [.retirement, .transferOut, .resignation, .dismissal]
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 18, "2"⟩ "海关工作人员调离、辞职或者被辞退的，其关衔不予保留。") "第 2 款列明三类不予保留关衔的离职情形。"])

@[legal_model] def art18DepartureReasonMap : EnumerationMapping art18DepartureReasonsModel :=
  art18DepartureReasonsModel.mapAtoms
    [("退休", .retirement),
     ("调离", .transferOut),
     ("辞职", .resignation),
     ("被辞退", .dismissal)]

/-- 第 18 条结果：区分关衔是否保留与标志是否允许佩带（退休保留但禁佩）。 -/
@[legal_model] structure Art18RetentionResult where
  rankRetained : FactStatus
  wearingInsigniaAllowed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18RetentionAndWearingModel :
    LegalModel (Option CustomsDepartureReason → Art18RetentionResult) :=
  art18DepartureReasonsModel.withExpected
    (fun r? => match r? with
      | some .retirement => ⟨.established, .negated⟩
      | some .transferOut | some .resignation | some .dismissal => ⟨.negated, .negated⟩
      | none => ⟨.undetermined, .undetermined⟩)
    "退休后关衔予以保留（established）但严格禁止佩带标志（negated）；调离、辞职、被辞退均不予保留亦不得佩带；事由未核定保持未决。"
    "显性呈现“保留关衔”与“佩带标志”分离的法定约束。"

/-- 第 18 条保留与禁佩分离定理：退休是唯一保留关衔的事由，但全部已核定离职/退休事由下均不得佩带关衔标志。 -/
theorem art18_retired_retains_rank_but_cannot_wear_insignia (r : CustomsDepartureReason) :
    ((art18RetentionAndWearingModel.expected (some r)).rankRetained = .established ↔ r = .retirement) ∧
    (art18RetentionAndWearingModel.expected (some r)).wearingInsigniaAllowed = .negated ∧
    art18RetentionAndWearingModel.expected none = ⟨.undetermined, .undetermined⟩ := by
  cases r <;> decide

/-- 第 20 条处分降级输入（降级或撤职行政处分、原关衔、拟降后关衔、单位归属与降级日期）。 -/
@[legal_model] structure Art20DisciplinaryReductionInput where
  demotionOrRemovalSanction : FactStatus
  originalGrade : CustomsGrade
  demotedGrade : CustomsGrade
  affiliation : CustomsUnitAffiliation
  demotionDate : Ymd
  deriving DecidableEq, Repr

/-- 第 20 条处分降级结果：是否触发降衔、二级关务员法定豁免、按原关衔确定的批准权限及按降级后关衔重算的公历晋级到期日。 -/
@[legal_model] structure Art20DisciplinaryReductionResult where
  triggered : FactStatus
  exemptAsErjiGuanwuyuan : Bool
  approvalAuthority : Option CustomsApprovalAuthority
  resetNextDueDate : Option Ymd
  deriving DecidableEq, Repr

/-- 第 20 条：受降级、撤职行政处分应相应降低关衔；按原关衔确定批准权限；按降级后关衔重算晋级期限；不适用于二级关务员。 -/
@[legal_model] def art20DisciplinaryReductionModel :
    LegalModel (Art20DisciplinaryReductionInput → Art20DisciplinaryReductionResult) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 20, "1"⟩ "海关工作人员受到降级、撤职行政处分的，应当相应降低关衔。关衔降级的批准权限与原关衔的批准权限相同。关衔降级后，其关衔晋级的期限按照降级后的关衔等级重新计算。")
    "受到降级或撤职行政处分时须相应降低关衔，批准权限严格随原关衔按第 11 条确定，晋级期限按降级后关衔以公历年重新起算；二级关务员法定豁免降级。"
    "本条不推算具体降幅，仅要求目标关衔严格低于原关衔。"
    (fun i =>
      if i.originalGrade == .erjiGuanwuyuan then
        ⟨.negated, true, none, none⟩
      else
        let strictlyLower := FactStatus.ofBool (decide (customsGradeLevel i.demotedGrade < customsGradeLevel i.originalGrade))
        let gate := i.demotionOrRemovalSanction.and strictlyLower
        let auth := match gate with
          | .established | .undetermined => art11InclusiveApproval ⟨i.originalGrade, i.affiliation⟩
          | .negated => none
        let resetDue := match gate with
          | .established =>
            match customsPromotionTrack i.demotedGrade with
            | .fixedTermYears yrs => i.demotionDate.addYearsClamped? yrs
            | .selectionBased | .topRank => none
          | _ => none
        ⟨gate, false, auth, resetDue⟩)
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 20, "2"⟩ "关衔降级不适用于二级关务员。") "第 2 款明确豁免二级关务员适用关衔降级。"])
    (externalFacts := ["降级或撤职处分决定、原关衔、降级后关衔、单位归属及降级日期。"])

/-- 第 20 条全称四分量、二级关务员豁免、原关衔权限与未决保真定理：对任意 `Art20DisciplinaryReductionInput` 全称刻画全部四项输出并验证闰日重算。 -/
theorem art20_exemption_original_authority_and_reset (i : Art20DisciplinaryReductionInput) :
    (art20DisciplinaryReductionModel.expected i =
      if i.originalGrade == .erjiGuanwuyuan then
        ⟨.negated, true, none, none⟩
      else
        let strictlyLower := FactStatus.ofBool (decide (customsGradeLevel i.demotedGrade < customsGradeLevel i.originalGrade))
        let gate := i.demotionOrRemovalSanction.and strictlyLower
        let auth := match gate with
          | .established | .undetermined => art11InclusiveApproval ⟨i.originalGrade, i.affiliation⟩
          | .negated => none
        let resetDue := match gate with
          | .established =>
            match customsPromotionTrack i.demotedGrade with
            | .fixedTermYears yrs => i.demotionDate.addYearsClamped? yrs
            | .selectionBased | .topRank => none
          | _ => none
        ⟨gate, false, auth, resetDue⟩) ∧
    (art20DisciplinaryReductionModel.expected i).exemptAsErjiGuanwuyuan = (i.originalGrade == .erjiGuanwuyuan) ∧
    art20DisciplinaryReductionModel.expected
      ⟨.established, .sanjiDucha, .yijiDuban, .gacHeadquartersOrDispatched, ⟨2024, 2, 29⟩⟩ =
      ⟨.established, false, some .gacMinister, some ⟨2028, 2, 29⟩⟩ ∧
    art20DisciplinaryReductionModel.expected
      ⟨.undetermined, .sanjiDucha, .yijiDuban, .gacHeadquartersOrDispatched, ⟨2024, 2, 29⟩⟩ =
      ⟨.undetermined, false, some .gacMinister, none⟩ := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  cases i with
  | mk _ orig _ _ _ => cases orig <;> rfl

/-- 第 21 条取消关衔输入（区分在职与退休，及开除处分与刑罚门槛）。 -/
@[legal_model] structure Art21CancellationInput where
  isRetired : Bool
  expulsionSanction : FactStatus
  committedCrime : FactStatus
  deprivedOfPoliticalRights : FactStatus
  fixedTermImprisonmentOrAbove : FactStatus
  deriving DecidableEq, Repr

/-- 第 21 条输出：是否取消关衔以及是否需要履行批准手续（一旦取消，明文“不再履行批准手续”）。 -/
@[legal_model] structure Art21CancellationResult where
  cancelled : FactStatus
  approvalProcedureRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第 21 条：受开除行政处分或犯罪被判剥夺政治权利/有期徒刑以上刑罚的，关衔相应取消且不再履行批准手续；退休人员犯罪同样适用。 -/
@[legal_model] def art21AutomaticCancellationModel :
    LegalModel (Art21CancellationInput → Art21CancellationResult) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 21, "1"⟩ "海关工作人员受到开除行政处分的，因犯罪被依法判处剥夺政治权利或者有期徒刑以上刑罚的，其关衔相应取消，并且不再履行批准手续。")
    "在职受开除处分或犯罪被判剥夺政治权利/有期徒刑以上刑罚（及退休人员犯罪达同等刑罚门槛）时，关衔自动取消且明文免除批准手续。"
    "区别于军官军衔条例第 27 条（须经批准取消）与第 28 条（三年以上有期徒刑门槛且须法院判决剥夺）。"
    (fun i =>
      let criminalTrigger := i.committedCrime.and (i.deprivedOfPoliticalRights.or i.fixedTermImprisonmentOrAbove)
      let trig := if i.isRetired then criminalTrigger else i.expulsionSanction.or criminalTrigger
      let procReq := match trig with
        | .established => .negated
        | .negated => .negated
        | .undetermined => .undetermined
      ⟨trig, procReq⟩)
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 21, "2"⟩ "退休的海关工作人员犯罪的，适用前款规定。") "第 2 款将犯罪自动取消规则延伸适用于退休海关工作人员。"])
    (externalFacts := ["在职或退休身份、开除行政处分及生效刑事判决判项。"])

/-- 第 21 条全称双分量、三态保真与免办批准手续定理。 -/
theorem art21_automatic_cancellation_no_approval_procedure (e c r imp : FactStatus) :
    ((art21AutomaticCancellationModel.expected ⟨false, e, c, r, imp⟩).cancelled = .established ↔
      e = .established ∨ (c = .established ∧ (r = .established ∨ imp = .established))) ∧
    ((art21AutomaticCancellationModel.expected ⟨true, e, c, r, imp⟩).cancelled = .established ↔
      c = .established ∧ (r = .established ∨ imp = .established)) ∧
    ((art21AutomaticCancellationModel.expected ⟨false, e, c, r, imp⟩).cancelled = .established →
      (art21AutomaticCancellationModel.expected ⟨false, e, c, r, imp⟩).approvalProcedureRequired = .negated) ∧
    art21AutomaticCancellationModel.expected ⟨true, .negated, .established, .negated, .undetermined⟩ =
      ⟨.undetermined, .undetermined⟩ := by
  cases e <;> cases c <;> cases r <;> cases imp <;> decide

/-! ## 第六章 附则（第22至23条） -/

/-- 第 22 条：海关关衔标志式样和佩带办法，由国务院规定。 -/
@[legal_model] def art22InsigniaRulemakingModel : LegalModel (FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 22, "1"⟩ "海关关衔标志式样和佩带办法，由国务院规定。")
    "海关关衔标志式样和佩带办法专属国务院规定（对应国务院令颁布的《海关关衔标志式样和佩带办法》）。"
    "仅核验规定主体是否为国务院，不替代具体式样规范审查。"
    (fun enactedByStateCouncil => enactedByStateCouncil)
    (externalFacts := ["标志式样和佩带办法是否由国务院规定。"])

theorem art22_state_council_rulemaking_iff (f : FactStatus) :
    (art22InsigniaRulemakingModel.expected f = .established ↔ f = .established) ∧
    (art22InsigniaRulemakingModel.expected f = .negated ↔ f = .negated) ∧
    (art22InsigniaRulemakingModel.expected f = .undetermined ↔ f = .undetermined) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- 第 23 条：本条例自公布之日起施行（2003 年 2 月 28 日公布并施行）。 -/
@[legal_model] def art23EffectiveDateModel : LegalModel (Option Ymd → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_04_041", "2003-02-28", .ordinary 23, "1"⟩ "本条例自公布之日起施行。")
    "自 2003 年 2 月 28 日主席令第八十五号公布之日起施行；2003 年 2 月 27 日及之前否定，非法公历日期否定，日期未核定保持未决。"
    "精确使用 `TimePeriod.Ymd` 公历日期比较。"
    (fun d? => match d? with
      | none => .undetermined
      | some d =>
        if !d.valid then .negated
        else FactStatus.ofBool ((⟨2003, 2, 28⟩ : Ymd).le d))
    (externalFacts := ["待适用法律事实的公历发生日期。"])

/-- 第 23 条全称施行日三态边界定理：全称刻画任意 `Option Ymd` 的成立、否定与未决充要条件，并验证 2003-02-27/28 临界日。 -/
theorem art23_effective_date_boundary (d? : Option Ymd) :
    (art23EffectiveDateModel.expected d? = .established ↔
      ∃ d, d? = some d ∧ d.valid = true ∧ (⟨2003, 2, 28⟩ : Ymd).le d = true) ∧
    (art23EffectiveDateModel.expected d? = .negated ↔
      ∃ d, d? = some d ∧ (d.valid = false ∨ (⟨2003, 2, 28⟩ : Ymd).le d = false)) ∧
    (art23EffectiveDateModel.expected d? = .undetermined ↔ d? = none) ∧
    art23EffectiveDateModel.expected (some ⟨2003, 2, 27⟩) = .negated ∧
    art23EffectiveDateModel.expected (some ⟨2003, 2, 28⟩) = .established := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · cases d? with
    | none => simp [art23EffectiveDateModel, LegalModel.literal]
    | some d =>
      cases hv : d.valid <;> cases hle : (⟨2003, 2, 28⟩ : Ymd).le d <;>
        simp [art23EffectiveDateModel, LegalModel.literal, hv, hle, FactStatus.ofBool]
  · cases d? with
    | none => simp [art23EffectiveDateModel, LegalModel.literal]
    | some d =>
      cases hv : d.valid <;> cases hle : (⟨2003, 2, 28⟩ : Ymd).le d <;>
        simp [art23EffectiveDateModel, LegalModel.literal, hv, hle, FactStatus.ofBool]
  · cases d? with
    | none => simp [art23EffectiveDateModel, LegalModel.literal]
    | some d =>
      cases hv : d.valid <;> cases hle : (⟨2003, 2, 28⟩ : Ymd).le d <;>
        simp [art23EffectiveDateModel, LegalModel.literal, hv, hle, FactStatus.ofBool]

end CnLaw.Semantics.Administrative.MilitaryFireCustomsRanks.CustomsRankLifecycle
