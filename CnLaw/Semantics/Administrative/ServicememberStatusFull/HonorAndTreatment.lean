import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国军人地位和权益保障法》荣誉维护与待遇保障全章建模（第 21–31、33、35–37、39–41、43 条）

- 正式法名：《中华人民共和国军人地位和权益保障法》（`cn_04_075`）
- 版本与施行日：2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议通过，
  中华人民共和国主席令第八十六号公布，自 2021 年 8 月 1 日起施行（edition: `"2021-08-01"`）
- 本模块覆盖条款：第 21、22、23、24、25、26、27、28、29、30、31、33、35、36、37、39、40、41、43 条（共 19 条；
  第 32、34、38、42、44 条已由既有模块 `CnLaw.Semantics.Administrative.ServicememberStatus.ServicememberStatus` 建模，本模块不重复登记）

## 阅读导航
1. **荣誉维护（第 21–31 条）**：荣誉维护激励、军队“四有/四铁”教育、国家培育职业荣誉感三类措施、全社会荣誉氛围与学校国防教育必修内容、
   六种功勋荣誉表彰方式、接受外部荣誉须经军队单位批准、作战功勋高于平时礼遇原则及第 27 条第 2 款“和”字并列/累积双候选解释分歧域证明、
   媒体机关宣传义务、牺牲军人礼遇与军人公墓安葬条件、第 30 条第 1 款安葬悼念（未列病故军人）与第 2 款慰问邀请（含三类遗属）跨款分化、
   悬挂光荣牌与军地联合送喜报。
2. **待遇保障（第 33、35–37、39–41、43 条）**：四类法定从优待遇情形、住房保障与购房优惠双门槛、免费医疗与地方就医军队保障条件、
   军人保险与商业专属保险鼓励、受教育与学习培训保障、女军人特别保护、军人婚姻特别保护与破坏禁止、入伍保留户籍与服现役地权益及国务院中央军委联合立法。

## 语料异文透明注记与待法学复核事项
- **第 24 条第 1 款标点异文注记**：仓库固定镜像 `lexifina/china-law@8cfb75cf` 中 `法律/军人地位和权益保障法/第024条.md`
  将“牺牲奉献精神，营造”误录为半角逗号 `,`；经逐字核对同镜像所收全国人大常委会公报 2021 年第 5 号正本与全国人大网官方全文，
  正本为全角逗号 `，`，本模块采用官方正本原文。
- **第 27 条第 2 款“和”字多解释分歧（待法学复核）**：“获得功勋荣誉表彰和执行作战任务的军人”存在“并列两类主体（析取）”与
  “同时满足两项要件（合取）”两种文义读法。本模块按反隐藏冲突铁律并列登记两项 `.unverified` 候选解释，全称证出精确分歧域与 `DisagreeOn` 见证。
- **第 30 条第 1 款与第 2 款遗属覆盖分化（待法学复核）**：第 1 款安葬悼念仪式仅明列“烈士和因公牺牲军人”，未列“病故军人”；
  同条第 2 款重大节日走访慰问与庆典邀请则并列“烈士、因公牺牲军人、病故军人的遗属”。本模块显性证出该跨款差异，具体定性留待法学复核。
-/

namespace CnLaw.Semantics.Administrative.ServicememberStatusFull.HonorAndTreatment

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.Interpretation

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

/-! ## 第 21 条：军人荣誉属性与国家维护激励义务 -/

/-- 判定国家针对军人荣誉所负维护与激励义务是否触发。 -/
@[legal_model] def art21HonorProtectionDuty
    (involvesServicememberHonor : FactStatus) : FactStatus × FactStatus :=
  (involvesServicememberHonor, involvesServicememberHonor)

/-- 第 21 条模型绑定。 -/
@[legal_model] def art21HonorProtectionModel :
    LegalModel (FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 21, "2"⟩, "国家维护军人荣誉，激励军人崇尚和珍惜荣誉。"⟩
    "凡涉及军人荣誉事项，国家同时负有维护军人荣誉与激励军人崇尚和珍惜荣誉两项义务。"
    "仅刻画总体维护与激励义务，具体荣誉撤销门槛及侵权责任见第 32 条与第 65 条。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 21, "1"⟩, "军人荣誉是国家、社会对军人献身国防和军队建设、社会主义现代化建设的褒扬和激励，是鼓舞军人士气、提升军队战斗力的精神力量。"⟩
        "第 21 条第 1 款阐明军人荣誉的规范属性与精神价值。"])
    art21HonorProtectionDuty

/-- 第 21 条全称双输出三态刻画。 -/
theorem art21_honor_protection_iff (h : FactStatus) :
    ((art21HonorProtectionDuty h).1 = .established ↔ h = .established) ∧
    ((art21HonorProtectionDuty h).1 = .negated ↔ h = .negated) ∧
    ((art21HonorProtectionDuty h).2 = .established ↔ h = .established) ∧
    ((art21HonorProtectionDuty h).2 = .negated ↔ h = .negated) := by
  simp [art21HonorProtectionDuty]

/-! ## 第 22 条：军队荣誉教育与新时代革命军人培育 -/

/-- 第 22 条明列的军队三项核心思想教育内容。 -/
@[legal_model, legal_non_action] inductive Art22EducationTheme where
  | patriotism
  | collectivism
  | revolutionaryHeroism
  deriving DecidableEq, Repr

/-- 第 22 条教育主题全集。 -/
@[legal_model] def art22ThemesScope : LegalModel (List Art22EducationTheme) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 22, "1"⟩, "军队加强爱国主义、集体主义、革命英雄主义教育，强化军人的荣誉意识，培育有灵魂、有本事、有血性、有品德的新时代革命军人，锻造具有铁一般信仰、铁一般信念、铁一般纪律、铁一般担当的过硬部队。"⟩
    "军队须针对现役部队加强爱国主义、集体主义、革命英雄主义教育并培育“四有”新时代革命军人、“四铁”过硬部队。"
    "具体政治教育课时与考核制度由军队政治工作条例另行规定。"
    [.patriotism, .collectivism, .revolutionaryHeroism]

/-- 第 22 条教育主题词项映射。 -/
@[legal_model] def art22ThemesMapping : LegalModel.EnumerationMapping art22ThemesScope :=
  art22ThemesScope.mapAtoms
    [("爱国主义", .patriotism),
     ("集体主义", .collectivism),
     ("革命英雄主义", .revolutionaryHeroism)]

/-- 判定军队单位是否负有第 22 条规定的荣誉教育与部队锻造义务。 -/
@[legal_model] def art22MilitaryHonorEducationDuty
    (isMilitaryUnit : FactStatus) (theme : Art22EducationTheme) : FactStatus :=
  match theme with
  | .patriotism | .collectivism | .revolutionaryHeroism => isMilitaryUnit

/-- 第 22 条模型绑定。 -/
@[legal_model] def art22MilitaryHonorEducationModel :
    LegalModel (FactStatus → Art22EducationTheme → FactStatus) :=
  art22ThemesScope.withExpected art22MilitaryHonorEducationDuty
    "凡属军队单位，均对三项明列荣誉教育主题负有加强教育与培育“四有”军人义务。"
    "地方非军事单位不直接承担本条军队内部政治教育职责。"

/-- 第 22 条全称三态刻画。 -/
theorem art22_military_honor_education_iff (u : FactStatus) (t : Art22EducationTheme) :
    (art22MilitaryHonorEducationDuty u t = .established ↔ u = .established) ∧
    (art22MilitaryHonorEducationDuty u t = .negated ↔ u = .negated) := by
  cases t <;> simp [art22MilitaryHonorEducationDuty]

/-! ## 第 23 条：国家培育职业荣誉感三类措施 -/

/-- 第 23 条明列的国家培育军人职业荣誉感三类措施。 -/
@[legal_model, legal_non_action] inductive Art23MeasureKind where
  | publicityAndEducation
  | rewardAndIncentive
  | guaranteeMeasure
  deriving DecidableEq, Repr

/-- 第 23 条措施类别全集。 -/
@[legal_model] def art23MeasuresScope : LegalModel (List Art23MeasureKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 23, "1"⟩, "国家采取多种形式的宣传教育、奖励激励和保障措施，培育军人的职业使命感、自豪感和荣誉感，激发军人建功立业、报效国家的积极性、主动性、创造性。"⟩
    "国家通过宣传教育、奖励激励和保障措施三类法定手段培育军人职业使命感、自豪感和荣誉感。"
    "具体项目设计与实施分工由国家及军队有关部门制定。"
    [.publicityAndEducation, .rewardAndIncentive, .guaranteeMeasure]

/-- 第 23 条措施词项映射。 -/
@[legal_model] def art23MeasuresMapping : LegalModel.EnumerationMapping art23MeasuresScope :=
  art23MeasuresScope.mapAtoms
    [("宣传教育", .publicityAndEducation),
     ("奖励激励", .rewardAndIncentive),
     ("保障措施", .guaranteeMeasure)]

/-- 判定国家措施是否属于第 23 条培育军人职业荣誉感与激发积极性范围。 -/
@[legal_model] def art23CultivationMeasureApplies
    (measure : Art23MeasureKind) (targetsServicememberProfession : FactStatus) : FactStatus :=
  match measure with
  | .publicityAndEducation | .rewardAndIncentive | .guaranteeMeasure =>
    targetsServicememberProfession

/-- 第 23 条模型绑定。 -/
@[legal_model] def art23CultivationMeasureModel :
    LegalModel (Art23MeasureKind → FactStatus → FactStatus) :=
  art23MeasuresScope.withExpected art23CultivationMeasureApplies
    "三类国家措施面向军人职业荣誉培育时适用第 23 条激励规范。"
    "不限定措施单一形式，允许多种形式组合实施。"

/-- 第 23 条全称三态刻画。 -/
theorem art23_cultivation_measure_iff (m : Art23MeasureKind) (t : FactStatus) :
    (art23CultivationMeasureApplies m t = .established ↔ t = .established) ∧
    (art23CultivationMeasureApplies m t = .negated ↔ t = .negated) := by
  cases m <;> simp [art23CultivationMeasureApplies]

/-! ## 第 24 条：全社会荣誉氛围与学校国防教育课程必修内容 -/

/-- 第 24 条输出：全社会学习宣传义务与学校国防教育课程必修内容义务。 -/
@[legal_model] structure Art24HonorAtmosphereResult where
  /-- 第 24 条第 1 款：全社会学习解放军光荣历史、宣传功绩和牺牲奉献精神。 -/
  societyStudyAndPublicityDuty : FactStatus
  /-- 第 24 条第 2 款：学校设置的国防教育课程须包含解放军光荣历史与军人英雄模范事迹。 -/
  schoolDefenseCourseMandatoryContent : FactStatus
  deriving DecidableEq, Repr

/-- 依第 24 条判定全社会荣誉宣传义务及学校国防教育课程内容强制要求。 -/
@[legal_model] def art24EvaluateHonorEducation
    (isSocietyActor
     isSchoolAtAnyLevel
     offersDefenseEducationCourse : FactStatus) : Art24HonorAtmosphereResult :=
  { societyStudyAndPublicityDuty := isSocietyActor
    schoolDefenseCourseMandatoryContent :=
      FactStatus.and isSchoolAtAnyLevel offersDefenseEducationCourse }

/-- 第 24 条双款模型绑定（第 1 款核对全国人大常委会公报 2021 年第 5 号正本，采用全角逗号）。 -/
@[legal_model] def art24HonorEducationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art24HonorAtmosphereResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 24, "1"⟩, "全社会应当学习中国人民解放军光荣历史，宣传军人功绩和牺牲奉献精神，营造维护军人荣誉的良好氛围。"⟩
    "第 24 条确立全社会学习解放军光荣历史、宣传军人功绩和牺牲奉献精神的义务，并要求各级各类学校在所设置的国防教育课程中必须包含解放军光荣历史与军人英雄模范事迹。"
    "仓库镜像分条文件在“牺牲奉献精神”后误印半角逗号，已按全国人大常委会公报正本采用全角逗号；学校是否设置国防教育课程依《国防教育法》另行确定。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 24, "2"⟩, "各级各类学校设置的国防教育课程中，应当包括中国人民解放军光荣历史、军人英雄模范事迹等内容。"⟩
        "第 24 条第 2 款规定各级各类学校国防教育课程的法定必含内容。"])
    (externalFacts := ["是否为社会主体、是否为各级各类学校及是否设置了国防教育课程。"])
    art24EvaluateHonorEducation

/-- 第 24 条全称双输出三态刻画。 -/
theorem art24_honor_education_iff (s sch c : FactStatus) :
    ((art24EvaluateHonorEducation s sch c).societyStudyAndPublicityDuty = .established ↔ s = .established) ∧
    ((art24EvaluateHonorEducation s sch c).societyStudyAndPublicityDuty = .negated ↔ s = .negated) ∧
    ((art24EvaluateHonorEducation s sch c).schoolDefenseCourseMandatoryContent = .established ↔
      sch = .established ∧ c = .established) ∧
    ((art24EvaluateHonorEducation s sch c).schoolDefenseCourseMandatoryContent = .negated ↔
      sch = .negated ∨ c = .negated) := by
  simp [art24EvaluateHonorEducation, fs_and_est, fs_and_neg]

/-! ## 第 25 条：军人荣誉体系六种功勋荣誉表彰方式 -/

/-- 第 25 条明列的六种军人功勋荣誉表彰方式。 -/
@[legal_model, legal_non_action] inductive MilitaryHonorAwardKind where
  | medal
  | honoraryTitle
  | meritCitation
  | commendationOrder
  | praiseAward
  | commemorativeBadge
  deriving DecidableEq, Repr

/-- 第 25 条六种表彰方式全集。 -/
@[legal_model] def art25AwardKindsScope : LegalModel (List MilitaryHonorAwardKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 25, "1"⟩, "国家建立健全军人荣誉体系，通过授予勋章、荣誉称号和记功、嘉奖、表彰、颁发纪念章等方式，对做出突出成绩和贡献的军人给予功勋荣誉表彰，褒扬军人为国家和人民做出的奉献和牺牲。"⟩
    "国家通过授予勋章、荣誉称号、记功、嘉奖、表彰、颁发纪念章六种明列方式对做出突出成绩和贡献的军人给予功勋荣誉表彰。"
    "各等级勋章与记功的具体评定标准由《军队功勋荣誉表彰条例》另行规定。"
    [.medal, .honoraryTitle, .meritCitation, .commendationOrder, .praiseAward, .commemorativeBadge]

/-- 第 25 条表彰方式词项映射。 -/
@[legal_model] def art25AwardKindsMapping : LegalModel.EnumerationMapping art25AwardKindsScope :=
  art25AwardKindsScope.mapAtoms
    [("勋章", .medal),
     ("荣誉称号", .honoraryTitle),
     ("记功", .meritCitation),
     ("嘉奖", .commendationOrder),
     ("表彰", .praiseAward),
     ("颁发纪念章", .commemorativeBadge)]

/-- 判定军人是否具备第 25 条功勋荣誉表彰实体资格。 -/
@[legal_model] def art25HonorAwardEligible
    (isActiveServicemember madeOutstandingAchievementOrContribution : FactStatus)
    (awardKind : MilitaryHonorAwardKind) : FactStatus :=
  match awardKind with
  | .medal | .honoraryTitle | .meritCitation | .commendationOrder
  | .praiseAward | .commemorativeBadge =>
    FactStatus.and isActiveServicemember madeOutstandingAchievementOrContribution

/-- 第 25 条模型绑定。 -/
@[legal_model] def art25HonorAwardModel :
    LegalModel (FactStatus → FactStatus → MilitaryHonorAwardKind → FactStatus) :=
  art25AwardKindsScope.withExpected art25HonorAwardEligible
    "做出突出成绩和贡献的现役军人符合第 25 条功勋荣誉表彰实体条件；任一要件否定则不适用。"
    "具体授予审批权限与评定程序由功勋荣誉表彰配套规定核定。"

/-- 第 25 条全称三态刻画。 -/
theorem art25_honor_award_iff (a c : FactStatus) (k : MilitaryHonorAwardKind) :
    (art25HonorAwardEligible a c k = .established ↔ a = .established ∧ c = .established) ∧
    (art25HonorAwardEligible a c k = .negated ↔ a = .negated ∨ c = .negated) := by
  cases k <;> simp [art25HonorAwardEligible, fs_and_est, fs_and_neg]

/-! ## 第 26 条：接受外部荣誉须经军队单位批准 -/

/-- 第 26 条明列的外部授予荣誉主体类别。 -/
@[legal_model, legal_non_action] inductive ExternalHonorGrantor where
  | localPeoplesGov
  | massOrganization
  | socialOrganization
  | internationalOrganization
  | foreignStateOrMilitary
  deriving DecidableEq, Repr

/-- 第 26 条外部授予主体全集。 -/
@[legal_model] def art26GrantorsScope : LegalModel (List ExternalHonorGrantor) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 26, "1"⟩, "军人经军队单位批准可以接受地方人民政府、群团组织和社会组织等授予的荣誉，以及国际组织和其他国家、军队等授予的荣誉。"⟩
    "军人接受地方政府、群团组织、社会组织或国际组织、其他国家及军队授予的荣誉，均以“经军队单位批准”为法定前置许可要件。"
    "具体审批层级权限（团级/师级/军委等）依军队外事与功勋荣誉管理规定核定。"
    [.localPeoplesGov, .massOrganization, .socialOrganization,
     .internationalOrganization, .foreignStateOrMilitary]

/-- 第 26 条外部授予主体词项映射。 -/
@[legal_model] def art26GrantorsMapping : LegalModel.EnumerationMapping art26GrantorsScope :=
  art26GrantorsScope.mapAtoms
    [("地方人民政府", .localPeoplesGov),
     ("群团组织", .massOrganization),
     ("社会组织", .socialOrganization),
     ("国际组织", .internationalOrganization),
     ("其他国家、军队", .foreignStateOrMilitary)]

/-- 判定军人是否被允许接受外部主体授予的荣誉（须具现役身份且经军队单位批准）。 -/
@[legal_model] def art26ExternalHonorAcceptancePermitted
    (isActiveServicemember approvedByMilitaryUnit : FactStatus)
    (grantor : ExternalHonorGrantor) : FactStatus :=
  match grantor with
  | .localPeoplesGov | .massOrganization | .socialOrganization
  | .internationalOrganization | .foreignStateOrMilitary =>
    FactStatus.and isActiveServicemember approvedByMilitaryUnit

/-- 第 26 条模型绑定。 -/
@[legal_model] def art26ExternalHonorModel :
    LegalModel (FactStatus → FactStatus → ExternalHonorGrantor → FactStatus) :=
  art26GrantorsScope.withExpected art26ExternalHonorAcceptancePermitted
    "无论授予方为国内地方组织抑或国际组织、外国政府或外国军队，军人接受该外部荣誉均必须经军队单位批准；未经批准则不获许可。"
    "审批机关的具体级别与审核标准由军队有关规定另行确定。"

/-- 第 26 条全称三态刻画：无军队单位批准恒否定，批准未核定恒未定（在现役身份成立时）。 -/
theorem art26_external_honor_iff (a p : FactStatus) (g : ExternalHonorGrantor) :
    (art26ExternalHonorAcceptancePermitted a p g = .established ↔
      a = .established ∧ p = .established) ∧
    (art26ExternalHonorAcceptancePermitted a p g = .negated ↔
      a = .negated ∨ p = .negated) := by
  cases g <;> simp [art26ExternalHonorAcceptancePermitted, fs_and_est, fs_and_neg]

/-! ## 第 27 条：功勋荣誉礼遇、作战高于平时原则与第 2 款载入史志多解释分歧 -/

/-- 第 27 条第 1 款输出：一般功勋荣誉礼遇待遇与“高于平时原则”作战礼遇待遇。 -/
@[legal_model] structure Art27p1HonorTreatmentResult where
  standardHonorTreatment : FactStatus
  higherThanPeacetimeCombatTreatment : FactStatus
  deriving DecidableEq, Repr

/-- 依第 27 条第 1 款判定获功勋荣誉表彰军人的一般礼遇及作战高于平时礼遇。 -/
@[legal_model] def art27p1EvaluateTreatment
    (isActiveServicemember
     receivedMeritoriousHonor
     earnedInCombatMission : FactStatus) : Art27p1HonorTreatmentResult :=
  let baseHonor := FactStatus.and isActiveServicemember receivedMeritoriousHonor
  { standardHonorTreatment := baseHonor
    higherThanPeacetimeCombatTreatment := FactStatus.and baseHonor earnedInCombatMission }

/-- 第 27 条第 1 款模型绑定。 -/
@[legal_model] def art27p1TreatmentModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art27p1HonorTreatmentResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 27, "1"⟩, "获得功勋荣誉表彰的军人享受相应礼遇和待遇。军人执行作战任务获得功勋荣誉表彰的，按照高于平时的原则享受礼遇和待遇。"⟩
    "获得功勋荣誉表彰的军人享受相应礼遇和待遇；系执行作战任务获得的，另触发“高于平时”原则优厚礼遇。"
    "“高于平时”的具体比例或礼遇项目清单由国务院和中央军事委员会规定。"
    (externalFacts := ["现役军人身份、是否获得功勋荣誉表彰及该表彰是否系执行作战任务获得。"])
    art27p1EvaluateTreatment

/-- 第 27 条第 1 款全称双输出三态刻画。 -/
theorem art27p1_treatment_iff (a h c : FactStatus) :
    ((art27p1EvaluateTreatment a h c).standardHonorTreatment = .established ↔
      a = .established ∧ h = .established) ∧
    ((art27p1EvaluateTreatment a h c).standardHonorTreatment = .negated ↔
      a = .negated ∨ h = .negated) ∧
    ((art27p1EvaluateTreatment a h c).higherThanPeacetimeCombatTreatment = .established ↔
      a = .established ∧ h = .established ∧ c = .established) ∧
    ((art27p1EvaluateTreatment a h c).higherThanPeacetimeCombatTreatment = .negated ↔
      a = .negated ∨ h = .negated ∨ c = .negated) := by
  simp [art27p1EvaluateTreatment, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-- 第 27 条第 2 款多解释检验事实上下文。 -/
@[legal_model] structure Art27p2Facts where
  isActiveServicemember : FactStatus
  receivedMeritoriousHonor : FactStatus
  performedCombatMission : FactStatus
  deriving DecidableEq, Repr

/-- 第 27 条第 2 款候选读法一（并列两类主体/析取读法）：
“获得功勋荣誉表彰和执行作战任务的军人”理解为涵盖（1）获得功勋荣誉表彰的军人或（2）执行作战任务的军人两类人员。 -/
@[legal_model] def art27p2ChronicleUnion (f : Art27p2Facts) : FactStatus :=
  FactStatus.and f.isActiveServicemember
    (FactStatus.or f.receivedMeritoriousHonor f.performedCombatMission)

/-- 第 27 条第 2 款候选读法二（累积双要件/合取读法）：
“获得功勋荣誉表彰和执行作战任务的军人”理解为须同时获得功勋荣誉表彰且执行作战任务的军人。 -/
@[legal_model] def art27p2ChronicleIntersection (f : Art27p2Facts) : FactStatus :=
  FactStatus.and f.isActiveServicemember
    (FactStatus.and f.receivedMeritoriousHonor f.performedCombatMission)

/-- 第 27 条第 2 款双候选读法模型绑定。 -/
@[legal_model] def art27p2ChronicleModel :
    LegalModel ((Art27p2Facts → FactStatus) × (Art27p2Facts → FactStatus)) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 27, "2"⟩, "获得功勋荣誉表彰和执行作战任务的军人的姓名和功绩，按照规定载入功勋簿、荣誉册、地方志等史志。"⟩
    "第 27 条第 2 款“获得功勋荣誉表彰和执行作战任务的军人”中的“和”字在文义上同时存在并列两类主体（析取）与累积双要件（合取）两种读法，本模型并列保留而不擅自择一。"
    "两项候选解释均标记为 unverified，留待法学专家及配套史志编纂办法核定。"
    (methods := [.literal, .systematic])
    (supporting := [art27p1TreatmentModel.asRelatedSupport "对照第 27 条第 1 款“执行作战任务获得功勋荣誉表彰的”之累积表述。"])
    (art27p2ChronicleUnion, art27p2ChronicleIntersection)

/-- 第 27 条第 2 款候选解释 A（并列两类主体读法，待法学复核）。 -/
@[legal_model] def art27p2UnionCandidate : Candidate Art27p2Facts where
  id := "cn_04_075_art27p2_union_reading"
  provisionId := "cn_04_075#27.2"
  methods := [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国军人地位和权益保障法》第27条第2款（并列两类主体读法）"
    effectiveDate := some 20210801
    scopeNote := "将“获得功勋荣誉表彰和执行作战任务的军人”解为获得功勋荣誉表彰者与执行作战任务者两类并列人群。" }
  status := .unverified
  applies := fun f => f.isActiveServicemember = .established
  holds := fun f => art27p2ChronicleUnion f = .established

/-- 第 27 条第 2 款候选解释 B（累积双要件读法，待法学复核）。 -/
@[legal_model] def art27p2IntersectionCandidate : Candidate Art27p2Facts where
  id := "cn_04_075_art27p2_intersection_reading"
  provisionId := "cn_04_075#27.2"
  methods := [.literal, .systematic]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国军人地位和权益保障法》第27条第2款（累积双要件读法）"
    effectiveDate := some 20210801
    scopeNote := "参照第27条第1款第二句，将“和”解为同时满足获表彰与执行作战任务两项要件。" }
  status := .unverified
  applies := fun f => f.isActiveServicemember = .established
  holds := fun f => art27p2ChronicleIntersection f = .established

/-- 第 27 条第 2 款双候选解释配对绑定。 -/
@[legal_model] def art27p2CandidatesModel :
    LegalModel (Candidate Art27p2Facts × Candidate Art27p2Facts) :=
  art27p2ChronicleModel.withExpected (art27p2UnionCandidate, art27p2IntersectionCandidate)
    "并列登记第 27 条第 2 款两项待核验候选解释，不擅自采信其一。"
    "两项候选解释均保持 unverified 状态，不进入现行已确认规则集。"

/-- 第 27 条第 2 款两项候选读法全称三态刻画及出口槽位对齐定理：
直接将 `art27p2ChronicleModel.expected` 第一分量锁到并列（析取）原始公式、第二分量锁到累积（合取）原始公式，
并证明 `art27p2CandidatesModel.expected` 两个候选的 `holds` 与对应分量成立双向等价，防止任一对左右槽位对调。 -/
theorem art27p2_both_readings_iff (f : Art27p2Facts) :
    (art27p2ChronicleModel.expected.1 f = .established ↔
      f.isActiveServicemember = .established ∧
      (f.receivedMeritoriousHonor = .established ∨ f.performedCombatMission = .established)) ∧
    (art27p2ChronicleModel.expected.1 f = .negated ↔
      f.isActiveServicemember = .negated ∨
      (f.receivedMeritoriousHonor = .negated ∧ f.performedCombatMission = .negated)) ∧
    (art27p2ChronicleModel.expected.2 f = .established ↔
      f.isActiveServicemember = .established ∧
      f.receivedMeritoriousHonor = .established ∧ f.performedCombatMission = .established) ∧
    (art27p2ChronicleModel.expected.2 f = .negated ↔
      f.isActiveServicemember = .negated ∨
      f.receivedMeritoriousHonor = .negated ∨ f.performedCombatMission = .negated) ∧
    (art27p2CandidatesModel.expected.1.holds f ↔
      art27p2ChronicleModel.expected.1 f = .established) ∧
    (art27p2CandidatesModel.expected.2.holds f ↔
      art27p2ChronicleModel.expected.2 f = .established) := by
  simp [art27p2ChronicleModel, art27p2CandidatesModel, LegalModel.literal, LegalModel.withExpected,
    art27p2UnionCandidate, art27p2IntersectionCandidate,
    art27p2ChronicleUnion, art27p2ChronicleIntersection,
    fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-- 第 27 条第 2 款精确分歧域全称定理：经 `art27p2CandidatesModel.expected` 导出的两项候选读法在 `holds` 上分歧，
当且仅当系现役军人且“获得功勋荣誉表彰”与“执行作战任务”恰有一项成立而另一项不成立。 -/
theorem art27p2_disagree_domain_iff (f : Art27p2Facts) :
    ((art27p2CandidatesModel.expected.1.holds f ∧ ¬ art27p2CandidatesModel.expected.2.holds f) ∨
     (art27p2CandidatesModel.expected.2.holds f ∧ ¬ art27p2CandidatesModel.expected.1.holds f)) ↔
      f.isActiveServicemember = .established ∧
      ((f.receivedMeritoriousHonor = .established ∧ f.performedCombatMission ≠ .established) ∨
       (f.performedCombatMission = .established ∧ f.receivedMeritoriousHonor ≠ .established)) := by
  cases ha : f.isActiveServicemember <;>
    cases hh : f.receivedMeritoriousHonor <;>
    cases hc : f.performedCombatMission <;>
    simp [art27p2CandidatesModel, art27p2ChronicleModel, LegalModel.literal, LegalModel.withExpected,
      art27p2UnionCandidate, art27p2IntersectionCandidate,
      art27p2ChronicleUnion, art27p2ChronicleIntersection, ha, hh, hc,
      FactStatus.and, FactStatus.or]

/-- 第 27 条第 2 款非平凡分歧见证：在现役军人共同适用域上，`art27p2CandidatesModel.expected` 导出的两项候选解释构成内核 `DisagreeOn`（如平时立功但未参战之军人：并列读法成立、累积读法否定）。 -/
theorem art27p2_union_vs_intersection_disagreeOn :
    DisagreeOn (fun f => f.isActiveServicemember = .established)
      art27p2CandidatesModel.expected.1.holds art27p2CandidatesModel.expected.2.holds := by
  refine ⟨⟨.established, .established, .negated⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [art27p2CandidatesModel, art27p2ChronicleModel, LegalModel.literal, LegalModel.withExpected,
      art27p2UnionCandidate, art27p2ChronicleUnion, FactStatus.and, FactStatus.or]
  · simp [art27p2CandidatesModel, art27p2ChronicleModel, LegalModel.literal, LegalModel.withExpected,
      art27p2IntersectionCandidate, art27p2ChronicleIntersection, FactStatus.and]

/-- 第 27 条第 2 款方向与一致性见证：
仅获功勋荣誉表彰而未执行作战任务时，函数对与候选对均输出（成立、否定）；两者均满足时，函数对与候选对均一致成立。 -/
theorem art27p2_exports_direction_and_agreement :
    art27p2ChronicleModel.expected.1 ⟨.established, .established, .negated⟩ = .established ∧
    art27p2ChronicleModel.expected.2 ⟨.established, .established, .negated⟩ = .negated ∧
    art27p2CandidatesModel.expected.1.holds ⟨.established, .established, .negated⟩ ∧
    ¬ art27p2CandidatesModel.expected.2.holds ⟨.established, .established, .negated⟩ ∧
    art27p2ChronicleModel.expected.1 ⟨.established, .established, .established⟩ = .established ∧
    art27p2ChronicleModel.expected.2 ⟨.established, .established, .established⟩ = .established ∧
    art27p2CandidatesModel.expected.1.holds ⟨.established, .established, .established⟩ ∧
    art27p2CandidatesModel.expected.2.holds ⟨.established, .established, .established⟩ := by
  simp [art27p2ChronicleModel, art27p2CandidatesModel, LegalModel.literal, LegalModel.withExpected,
    art27p2UnionCandidate, art27p2IntersectionCandidate,
    art27p2ChronicleUnion, art27p2ChronicleIntersection, FactStatus.and, FactStatus.or]

/-! ## 第 28 条：机关与媒体宣传军人先进典型和英勇事迹义务 -/

/-- 第 28 条明列的负有积极宣传义务的机关与媒体类别。 -/
@[legal_model, legal_non_action] inductive Art28PublicityActor where
  | centralAndStateRelatedOrgan
  | localAndMilitaryRelatedOrgan
  | broadcastMedia
  | televisionMedia
  | printMedia
  | internetMedia
  deriving DecidableEq, Repr

/-- 第 28 条宣传主体全集。 -/
@[legal_model] def art28ActorsScope : LegalModel (List Art28PublicityActor) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 28, "1"⟩, "中央和国家有关机关、地方和军队各级有关机关，以及广播、电视、报刊、互联网等媒体，应当积极宣传军人的先进典型和英勇事迹。"⟩
    "中央和国家有关机关、地方和军队各级有关机关及广播、电视、报刊、互联网等媒体应当积极宣传军人先进典型与英勇事迹。"
    "“等媒体”的开放外延及涉密审查边界依保守国家秘密法及军事宣传规定另核。"
    [.centralAndStateRelatedOrgan, .localAndMilitaryRelatedOrgan,
     .broadcastMedia, .televisionMedia, .printMedia, .internetMedia]

/-- 第 28 条宣传主体词项映射。 -/
@[legal_model] def art28ActorsMapping : LegalModel.EnumerationMapping art28ActorsScope :=
  art28ActorsScope.mapAtoms
    [("中央和国家有关机关", .centralAndStateRelatedOrgan),
     ("地方和军队各级有关机关", .localAndMilitaryRelatedOrgan),
     ("广播", .broadcastMedia),
     ("电视", .televisionMedia),
     ("报刊", .printMedia),
     ("互联网", .internetMedia)]

/-- 判定机关或媒体是否负有第 28 条积极宣传义务。 -/
@[legal_model] def art28PublicityDuty
    (actor : Art28PublicityActor) (hasVerifiedHeroicDeedOrModel : FactStatus) : FactStatus :=
  match actor with
  | .centralAndStateRelatedOrgan | .localAndMilitaryRelatedOrgan
  | .broadcastMedia | .televisionMedia | .printMedia | .internetMedia =>
    hasVerifiedHeroicDeedOrModel

/-- 第 28 条模型绑定。 -/
@[legal_model] def art28PublicityModel :
    LegalModel (Art28PublicityActor → FactStatus → FactStatus) :=
  art28ActorsScope.withExpected art28PublicityDuty
    "所列机关与各类媒体在存在经核实的军人先进典型或英勇事迹时负有积极宣传义务。"
    "涉密事迹的公开权限依保密法规另行审核。"

/-- 第 28 条全称三态刻画。 -/
theorem art28_publicity_duty_iff (a : Art28PublicityActor) (h : FactStatus) :
    (art28PublicityDuty a h = .established ↔ h = .established) ∧
    (art28PublicityDuty a h = .negated ↔ h = .negated) := by
  cases a <;> simp [art28PublicityDuty]

/-! ## 第 29 条：牺牲军人礼遇、英雄烈士纪念设施与军人公墓安葬条件 -/

/-- 第 29 条输出：牺牲军人及其遗属尊崇礼遇、英雄烈士纪念设施公共开放与军人公墓安葬资格。 -/
@[legal_model] structure Art29MemorialAndCemeteryResult where
  /-- 第 29 条第 1 款：尊崇铭记牺牲军人、尊敬礼遇其遗属。 -/
  sacrificeRespectAndCourtesy : FactStatus
  /-- 第 29 条第 2 款：英雄烈士纪念设施供公众瞻仰、悼念缅怀与纪念教育。 -/
  martyrMemorialFacilityPublicAccess : FactStatus
  /-- 第 29 条第 3 款：军人去世后符合规定条件可以安葬在军人公墓。 -/
  militaryCemeteryBurialEligible : FactStatus
  deriving DecidableEq, Repr

/-- 依第 29 条三款综合判定牺牲尊崇、烈士设施服务与军人公墓安葬资格。 -/
@[legal_model] def art29EvaluateMemorialAndCemetery
    (sacrificedForStatePeopleNation
     isMartyrMemorialFacility
     wasServicemember
     isDeceased
     meetsCemeteryPrescribedConditions : FactStatus) : Art29MemorialAndCemeteryResult :=
  { sacrificeRespectAndCourtesy := sacrificedForStatePeopleNation
    martyrMemorialFacilityPublicAccess := isMartyrMemorialFacility
    militaryCemeteryBurialEligible :=
      FactStatus.and wasServicemember (FactStatus.and isDeceased meetsCemeteryPrescribedConditions) }

/-- 第 29 条三款模型绑定。 -/
@[legal_model] def art29MemorialAndCemeteryModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art29MemorialAndCemeteryResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 29, "3"⟩, "国家推进军人公墓建设。军人去世后，符合规定条件的可以安葬在军人公墓。"⟩
    "第 29 条第 3 款要求安葬于军人公墓须同时满足军人身份、已去世且符合规定条件三重要件；并结合第 1、2 款确立牺牲军人礼遇与英雄烈士纪念设施公众瞻仰功能。"
    "军人公墓安葬的具体规定条件（服役年限、功勋等级等）由国家有关办法另行规定。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 29, "1"⟩, "国家和社会尊崇、铭记为国家、人民、民族牺牲的军人，尊敬、礼遇其遗属。"⟩
        "第 29 条第 1 款规定对牺牲军人及其遗属的尊崇礼遇。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 29, "2"⟩, "国家建立英雄烈士纪念设施供公众瞻仰，悼念缅怀英雄烈士，开展纪念和教育活动。"⟩
        "第 29 条第 2 款规定英雄烈士纪念设施的公共瞻仰和教育功能。"])
    art29EvaluateMemorialAndCemetery

/-- 第 29 条全称三输出三态刻画。 -/
theorem art29_memorial_and_cemetery_iff (s f m d c : FactStatus) :
    ((art29EvaluateMemorialAndCemetery s f m d c).sacrificeRespectAndCourtesy = .established ↔ s = .established) ∧
    ((art29EvaluateMemorialAndCemetery s f m d c).sacrificeRespectAndCourtesy = .negated ↔ s = .negated) ∧
    ((art29EvaluateMemorialAndCemetery s f m d c).martyrMemorialFacilityPublicAccess = .established ↔ f = .established) ∧
    ((art29EvaluateMemorialAndCemetery s f m d c).martyrMemorialFacilityPublicAccess = .negated ↔ f = .negated) ∧
    ((art29EvaluateMemorialAndCemetery s f m d c).militaryCemeteryBurialEligible = .established ↔
      m = .established ∧ d = .established ∧ c = .established) ∧
    ((art29EvaluateMemorialAndCemetery s f m d c).militaryCemeteryBurialEligible = .negated ↔
      m = .negated ∨ d = .negated ∨ c = .negated) := by
  simp [art29EvaluateMemorialAndCemetery, fs_and_est, fs_and_neg]

/-! ## 第 30 条：礼遇仪式制度、重大节日慰问邀请及第 1/2 款病故军人覆盖分化 -/

/-- 第 30 条涉及的三类已故军人（烈士、因公牺牲军人、病故军人）。 -/
@[legal_model, legal_non_action] inductive Art30DeceasedCategory where
  | martyr
  | diedOnDuty
  | diedOfIllness
  deriving DecidableEq, Repr

/-- 第 30 条第 2 款明列的三类已故军人全集。 -/
@[legal_model] def art30DeceasedScope : LegalModel (List Art30DeceasedCategory) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 30, "2"⟩, "各级人民政府应当在重大节日和纪念日组织开展走访慰问军队单位、军人家庭和烈士、因公牺牲军人、病故军人的遗属等活动，在举行重要庆典、纪念活动时邀请军人、军人家属和烈士、因公牺牲军人、病故军人的遗属代表参加。"⟩
    "第 30 条第 2 款并列明列烈士、因公牺牲军人、病故军人三类遗属为走访慰问与庆典邀请对象。"
    "对照第 30 条第 1 款安葬悼念仪式仅明列烈士和因公牺牲军人。"
    [.martyr, .diedOnDuty, .diedOfIllness]

/-- 第 30 条已故军人类别词项映射。 -/
@[legal_model] def art30DeceasedMapping : LegalModel.EnumerationMapping art30DeceasedScope :=
  art30DeceasedScope.mapAtoms
    [("烈士", .martyr),
     ("因公牺牲军人", .diedOnDuty),
     ("病故军人", .diedOfIllness)]

/-- 第 30 条输出：入伍/退役仪式、安葬悼念仪式、重大节日走访慰问及重要庆典代表邀请四项义务。 -/
@[legal_model] structure Art30CeremonyResult where
  /-- 第 30 条第 1 款前句：入伍或退出现役相应仪式。 -/
  enlistOrDischargeCeremony : FactStatus
  /-- 第 30 条第 1 款后句：安葬悼念仪式（条文明列烈士和因公牺牲军人，未明列病故军人）。 -/
  burialMourningCeremony : FactStatus
  /-- 第 30 条第 2 款前句：重大节日和纪念日走访慰问（含三类遗属）。 -/
  holidayCondolenceVisit : FactStatus
  /-- 第 30 条第 2 款后句：重要庆典和纪念活动邀请代表参加（含三类遗属）。 -/
  majorCelebrationInvitation : FactStatus
  deriving DecidableEq, Repr

/-- 依第 30 条两款忠实判定各项礼遇仪式与慰问邀请触发状态。 -/
@[legal_model] def art30EvaluateCeremonies
    (isEnlistmentOrDischargeOccasion
     isBurialOccasion
     isMajorHolidayOrMemorialDay
     isImportantCelebrationOrMemorialEvent : FactStatus)
    (deceasedCat : Art30DeceasedCategory) : Art30CeremonyResult :=
  let mourningByCategory : FactStatus :=
    match deceasedCat with
    | .martyr | .diedOnDuty => isBurialOccasion
    | .diedOfIllness => .negated
  { enlistOrDischargeCeremony := isEnlistmentOrDischargeOccasion
    burialMourningCeremony := mourningByCategory
    holidayCondolenceVisit := isMajorHolidayOrMemorialDay
    majorCelebrationInvitation := isImportantCelebrationOrMemorialEvent }

/-- 第 30 条双款模型绑定。 -/
@[legal_model] def art30CeremoniesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art30DeceasedCategory → Art30CeremonyResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 30, "1"⟩, "国家建立军人礼遇仪式制度。在公民入伍、军人退出现役等时机，应当举行相应仪式；在烈士和因公牺牲军人安葬等场合，应当举行悼念仪式。"⟩
    "第 30 条第 1 款要求公民入伍、军人退役举行相应仪式，烈士和因公牺牲军人安葬举行悼念仪式（未明列病故军人）；第 2 款则要求各级人民政府在重大节日纪念日走访慰问及重要庆典邀请涵盖烈士、因公牺牲军人、病故军人三类遗属。"
    "第 1 款安葬悼念仪式“等场合”是否通过配套办法涵摄病故军人，留待法学复核，本模型忠实刻画明列文本分化。"
    (methods := [.literal, .systematic])
    (supporting := [art30DeceasedScope.asRelatedSupport "第 30 条第 2 款明列三类遗属为走访慰问与庆典邀请对象。"])
    art30EvaluateCeremonies

/-- 第 30 条全称四输出三态刻画。 -/
theorem art30_ceremonies_iff (e b h c : FactStatus) (cat : Art30DeceasedCategory) :
    ((art30EvaluateCeremonies e b h c cat).enlistOrDischargeCeremony = .established ↔ e = .established) ∧
    ((art30EvaluateCeremonies e b h c cat).enlistOrDischargeCeremony = .negated ↔ e = .negated) ∧
    ((art30EvaluateCeremonies e b h c cat).burialMourningCeremony = .established ↔
      cat ≠ .diedOfIllness ∧ b = .established) ∧
    ((art30EvaluateCeremonies e b h c cat).burialMourningCeremony = .negated ↔
      cat = .diedOfIllness ∨ b = .negated) ∧
    ((art30EvaluateCeremonies e b h c cat).holidayCondolenceVisit = .established ↔ h = .established) ∧
    ((art30EvaluateCeremonies e b h c cat).holidayCondolenceVisit = .negated ↔ h = .negated) ∧
    ((art30EvaluateCeremonies e b h c cat).majorCelebrationInvitation = .established ↔ c = .established) ∧
    ((art30EvaluateCeremonies e b h c cat).majorCelebrationInvitation = .negated ↔ c = .negated) := by
  cases cat <;> simp [art30EvaluateCeremonies]

/-- 第 30 条跨款分化定理：病故军人遗属在第 2 款重大节日慰问与重要庆典邀请中均明确享有待遇，
而病故军人安葬在第 1 款明列悼念仪式范围之外。 -/
theorem art30_burial_vs_condolence_illness_differentiation (e : FactStatus) :
    let res := art30EvaluateCeremonies e .established .established .established .diedOfIllness
    res.burialMourningCeremony = .negated ∧
    res.holidayCondolenceVisit = .established ∧
    res.majorCelebrationInvitation = .established := by
  simp [art30EvaluateCeremonies]

/-! ## 第 31 条：悬挂光荣牌与军地联合送喜报 -/

/-- 第 31 条输出：地方人民政府悬挂光荣牌义务与军地联合送喜报并组织宣传义务。 -/
@[legal_model] structure Art31PlaqueAndGoodNewsResult where
  hangHonorPlaqueDuty : FactStatus
  jointGoodNewsDeliveryAndPublicity : FactStatus
  deriving DecidableEq, Repr

/-- 依第 31 条判定悬挂光荣牌及军地联合送喜报义务（送喜报须当地政府有关部门与军事机关协同）。 -/
@[legal_model] def art31EvaluatePlaqueAndGoodNews
    (isServicememberOrThreeBereavedFamily
     servicememberReceivedMeritoriousHonor
     localGovDeptParticipating
     militaryOrganParticipating : FactStatus) : Art31PlaqueAndGoodNewsResult :=
  { hangHonorPlaqueDuty := isServicememberOrThreeBereavedFamily
    jointGoodNewsDeliveryAndPublicity :=
      FactStatus.and servicememberReceivedMeritoriousHonor
        (FactStatus.and localGovDeptParticipating militaryOrganParticipating) }

/-- 第 31 条模型绑定。 -/
@[legal_model] def art31PlaqueAndGoodNewsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art31PlaqueAndGoodNewsResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 31, "1"⟩, "地方人民政府应当为军人和烈士、因公牺牲军人、病故军人的遗属的家庭悬挂光荣牌。军人获得功勋荣誉表彰，由当地人民政府有关部门和军事机关给其家庭送喜报，并组织做好宣传工作。"⟩
    "地方人民政府应当为军人及三类遗属家庭悬挂光荣牌；军人获得功勋荣誉表彰的，由当地人民政府有关部门与军事机关联合送喜报并组织宣传。"
    "送喜报须满足军地双主体协同，单方缺位不完备。"
    (externalFacts := ["家庭所属类别、功勋荣誉表彰事实以及当地政府有关部门与军事机关参与情况。"])
    art31EvaluatePlaqueAndGoodNews

/-- 第 31 条全称双输出三态刻画。 -/
theorem art31_plaque_and_good_news_iff (f h g m : FactStatus) :
    ((art31EvaluatePlaqueAndGoodNews f h g m).hangHonorPlaqueDuty = .established ↔ f = .established) ∧
    ((art31EvaluatePlaqueAndGoodNews f h g m).hangHonorPlaqueDuty = .negated ↔ f = .negated) ∧
    ((art31EvaluatePlaqueAndGoodNews f h g m).jointGoodNewsDeliveryAndPublicity = .established ↔
      h = .established ∧ g = .established ∧ m = .established) ∧
    ((art31EvaluatePlaqueAndGoodNews f h g m).jointGoodNewsDeliveryAndPublicity = .negated ↔
      h = .negated ∨ g = .negated ∨ m = .negated) := by
  simp [art31EvaluatePlaqueAndGoodNews, fs_and_est, fs_and_neg]

/-! ## 第 33 条：待遇保障制度与四类法定从优情形 -/

/-- 第 33 条输出：一般待遇保障资格与四类特殊任务/地区/岗位触发的待遇保障从优资格。 -/
@[legal_model] structure Art33TreatmentPriorityResult where
  generalTreatmentGuaranteed : FactStatus
  preferentialElevatedTreatment : FactStatus
  deriving DecidableEq, Repr

/-- 依第 33 条判定军人一般待遇保障及四类法定从优情形（任一从优事由成立即触发从优）。 -/
@[legal_model] def art33EvaluateTreatment
    (isActiveServicemember
     onCombatMission
     onMajorNonWarMilitaryOperation
     inHardshipRemoteArea
     inSpecialPost : FactStatus) : Art33TreatmentPriorityResult :=
  let anyElevatedGround :=
    FactStatus.or onCombatMission
      (FactStatus.or onMajorNonWarMilitaryOperation
        (FactStatus.or inHardshipRemoteArea inSpecialPost))
  { generalTreatmentGuaranteed := isActiveServicemember
    preferentialElevatedTreatment := FactStatus.and isActiveServicemember anyElevatedGround }

/-- 第 33 条双款模型绑定。 -/
@[legal_model] def art33TreatmentModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art33TreatmentPriorityResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 33, "2"⟩, "对执行作战任务和重大非战争军事行动任务的军人，以及在艰苦边远地区、特殊岗位工作的军人，待遇保障从优。"⟩
    "现役军人普遍享有待遇保障；具备执行作战任务、重大非战争军事行动、艰苦边远地区或特殊岗位四类情形之一的，待遇保障从优。"
    "四类情形呈强克林析取关系，任一成立即触发从优；全部否定则不触发从优。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 33, "1"⟩, "国家建立军人待遇保障制度，保证军人履行职责使命，保障军人及其家庭的生活水平。"⟩
        "第 33 条第 1 款确立军人待遇保障基本制度。"])
    art33EvaluateTreatment

/-- 第 33 条全称双输出三态刻画。 -/
theorem art33_treatment_iff (a c n h s : FactStatus) :
    ((art33EvaluateTreatment a c n h s).generalTreatmentGuaranteed = .established ↔ a = .established) ∧
    ((art33EvaluateTreatment a c n h s).generalTreatmentGuaranteed = .negated ↔ a = .negated) ∧
    ((art33EvaluateTreatment a c n h s).preferentialElevatedTreatment = .established ↔
      a = .established ∧ (c = .established ∨ n = .established ∨ h = .established ∨ s = .established)) ∧
    ((art33EvaluateTreatment a c n h s).preferentialElevatedTreatment = .negated ↔
      a = .negated ∨ (c = .negated ∧ n = .negated ∧ h = .negated ∧ s = .negated)) := by
  simp [art33EvaluateTreatment, fs_and_est, fs_and_neg, fs_or_est, fs_or_neg]

/-! ## 第 35 条：住房待遇保障与购房优惠双门槛 -/

/-- 第 35 条输出：公寓/安置住房保障资格与购房优惠政策支持资格。 -/
@[legal_model] structure Art35HousingResult where
  /-- 第 35 条第 2 款：军队公寓住房或者安置住房保障。 -/
  apartmentOrResettlementHousing : FactStatus
  /-- 第 35 条第 3 款：购买住房国家优惠政策支持。 -/
  homePurchasePreferenceSupport : FactStatus
  deriving DecidableEq, Repr

/-- 依第 35 条三款判定军人住房实物/安置保障与购房优惠支持资格。 -/
@[legal_model] def art35EvaluateHousing
    (isActiveServicemember
     meetsHousingGuaranteeConditions
     meetsHomePurchaseConditions : FactStatus) : Art35HousingResult :=
  { apartmentOrResettlementHousing :=
      FactStatus.and isActiveServicemember meetsHousingGuaranteeConditions
    homePurchasePreferenceSupport :=
      FactStatus.and isActiveServicemember meetsHomePurchaseConditions }

/-- 第 35 条模型绑定。 -/
@[legal_model] def art35HousingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art35HousingResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 35, "2"⟩, "军人符合规定条件的，享受军队公寓住房或者安置住房保障。"⟩
    "现役军人须分别满足对应“符合规定条件”门槛，方享有军队公寓/安置住房保障及购买住房国家优惠政策支持。"
    "军队保障、政府保障、市场配置及住房公积金和住房补贴具体标准由军队住房制度规定另核。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 35, "1"⟩, "国家采取军队保障、政府保障与市场配置相结合，实物保障与货币补贴相结合的方式，保障军人住房待遇。"⟩
        "第 35 条第 1 款确立住房保障多元化机制。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 35, "3"⟩, "国家建立健全军人住房公积金制度和住房补贴制度。军人符合规定条件购买住房的，国家给予优惠政策支持。"⟩
        "第 35 条第 3 款确立住房公积金、补贴及符合规定条件购房优惠政策。"])
    art35EvaluateHousing

/-- 第 35 条全称双输出三态刻画。 -/
theorem art35_housing_iff (a h p : FactStatus) :
    ((art35EvaluateHousing a h p).apartmentOrResettlementHousing = .established ↔
      a = .established ∧ h = .established) ∧
    ((art35EvaluateHousing a h p).apartmentOrResettlementHousing = .negated ↔
      a = .negated ∨ h = .negated) ∧
    ((art35EvaluateHousing a h p).homePurchasePreferenceSupport = .established ↔
      a = .established ∧ p = .established) ∧
    ((art35EvaluateHousing a h p).homePurchasePreferenceSupport = .negated ↔
      a = .negated ∨ p = .negated) := by
  simp [art35EvaluateHousing, fs_and_est, fs_and_neg]

/-! ## 第 36 条：免费医疗保障与地方医疗机构就医军队保障条件 -/

/-- 第 36 条输出：军队体系免费医疗及预防疗养康复待遇与地方医疗机构就医费用军队保障。 -/
@[legal_model] structure Art36MedicalResult where
  freeMedicalAndRehab : FactStatus
  localHospitalFeeCoveredByMilitary : FactStatus
  deriving DecidableEq, Repr

/-- 依第 36 条判定军人免费医疗待遇及地方医疗机构就医费用军队保障条件。 -/
@[legal_model] def art36EvaluateMedical
    (isActiveServicemember
     compliesWithMedicalProvisions
     treatedAtLocalHospital
     meetsLocalMedicalCoverageConditions : FactStatus) : Art36MedicalResult :=
  { freeMedicalAndRehab := FactStatus.and isActiveServicemember compliesWithMedicalProvisions
    localHospitalFeeCoveredByMilitary :=
      FactStatus.and isActiveServicemember
        (FactStatus.and treatedAtLocalHospital meetsLocalMedicalCoverageConditions) }

/-- 第 36 条模型绑定。 -/
@[legal_model] def art36MedicalModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art36MedicalResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 36, "1"⟩, "国家保障军人按照规定享受免费医疗和疾病预防、疗养、康复等待遇。"⟩
    "现役军人按规定享有免费医疗及疾病预防、疗养、康复待遇；在地方医疗机构就医的，须叠加“符合规定条件”方由军队保障费用。"
    "地方就医转诊审批或急诊免审条件依军队医疗保障配套办法核定。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 36, "2"⟩, "军人在地方医疗机构就医所需费用，符合规定条件的，由军队保障。"⟩
        "第 36 条第 2 款规定地方医疗机构就医费用由军队保障的条件。"])
    art36EvaluateMedical

/-- 第 36 条全称双输出三态刻画。 -/
theorem art36_medical_iff (a p l c : FactStatus) :
    ((art36EvaluateMedical a p l c).freeMedicalAndRehab = .established ↔
      a = .established ∧ p = .established) ∧
    ((art36EvaluateMedical a p l c).freeMedicalAndRehab = .negated ↔
      a = .negated ∨ p = .negated) ∧
    ((art36EvaluateMedical a p l c).localHospitalFeeCoveredByMilitary = .established ↔
      a = .established ∧ l = .established ∧ c = .established) ∧
    ((art36EvaluateMedical a p l c).localHospitalFeeCoveredByMilitary = .negated ↔
      a = .negated ∨ l = .negated ∨ c = .negated) := by
  simp [art36EvaluateMedical, fs_and_est, fs_and_neg]

/-! ## 第 37 条：军人保险强制保障与商业专属保险鼓励区分 -/

/-- 第 37 条输出：法定军人保险保障、商业保险机构鼓励支持（非强制）与商业机构强制提供义务（恒否定）。 -/
@[legal_model] structure Art37InsuranceResult where
  statutoryMilitaryInsuranceGuaranteed : FactStatus
  commercialExclusiveProductEncouraged : FactStatus
  commercialInsurerMandatoryDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 37 条区分国家法定军人保险保障与对商业保险机构专属产品的鼓励支持（非强制）。 -/
@[legal_model] def art37EvaluateInsurance
    (isActiveServicemember
     isCommercialInsurerOfferingExclusiveProduct : FactStatus) : Art37InsuranceResult :=
  { statutoryMilitaryInsuranceGuaranteed := isActiveServicemember
    commercialExclusiveProductEncouraged := isCommercialInsurerOfferingExclusiveProduct
    commercialInsurerMandatoryDuty := .negated }

/-- 第 37 条模型绑定。 -/
@[legal_model] def art37InsuranceModel :
    LegalModel (FactStatus → FactStatus → Art37InsuranceResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 37, "1"⟩, "国家实行体现军人职业特点、与社会保险制度相衔接的军人保险制度，适时补充军人保险项目，保障军人的保险待遇。"⟩
    "国家强制保障与社会保险衔接的军人保险待遇；对商业保险机构为军人及其家庭成员提供专属保险产品采取“鼓励和支持”而非强制义务。"
    "军人保险具体险种与转移接续办法依《军人保险法》另行适用。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 37, "2"⟩, "国家鼓励和支持商业保险机构为军人及其家庭成员提供专属保险产品。"⟩
        "第 37 条第 2 款明确商业专属保险属国家鼓励支持而非强制供给。"])
    art37EvaluateInsurance

/-- 第 37 条全称三输出三态刻画：显性区分国家法定保险保障与商业保险非强制鼓励。 -/
theorem art37_insurance_iff (a c : FactStatus) :
    ((art37EvaluateInsurance a c).statutoryMilitaryInsuranceGuaranteed = .established ↔ a = .established) ∧
    ((art37EvaluateInsurance a c).statutoryMilitaryInsuranceGuaranteed = .negated ↔ a = .negated) ∧
    ((art37EvaluateInsurance a c).commercialExclusiveProductEncouraged = .established ↔ c = .established) ∧
    ((art37EvaluateInsurance a c).commercialExclusiveProductEncouraged = .negated ↔ c = .negated) ∧
    ((art37EvaluateInsurance a c).commercialInsurerMandatoryDuty = .negated) := by
  simp [art37EvaluateInsurance]

/-! ## 第 39 条：军人受教育权利与学习培训支持 -/

/-- 判定现役军人是否享有第 39 条受教育权利与专业文化学习培训支持。 -/
@[legal_model] def art39EducationTrainingRight
    (isActiveServicemember participatesInProfessionalOrCulturalTraining : FactStatus) :
    FactStatus × FactStatus :=
  (isActiveServicemember,
   FactStatus.and isActiveServicemember participatesInProfessionalOrCulturalTraining)

/-- 第 39 条模型绑定。 -/
@[legal_model] def art39EducationTrainingModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 39, "1"⟩, "国家建立健全军人教育培训体系，保障军人的受教育权利，组织和支持军人参加专业和文化学习培训，提高军人履行职责的能力和退出现役后的就业创业能力。"⟩
    "现役军人普遍享有受教育权利，并在参加专业和文化学习培训时获得国家组织与支持。"
    "具体在职学历教育、职业技能培训资助政策依军队与教育部门规定执行。"
    art39EducationTrainingRight

/-- 第 39 条全称双输出三态刻画。 -/
theorem art39_education_training_iff (a t : FactStatus) :
    ((art39EducationTrainingRight a t).1 = .established ↔ a = .established) ∧
    ((art39EducationTrainingRight a t).1 = .negated ↔ a = .negated) ∧
    ((art39EducationTrainingRight a t).2 = .established ↔ a = .established ∧ t = .established) ∧
    ((art39EducationTrainingRight a t).2 = .negated ↔ a = .negated ∨ t = .negated) := by
  simp [art39EducationTrainingRight, fs_and_est, fs_and_neg]

/-! ## 第 40 条：女军人合法权益与生育健康特别保护 -/

/-- 第 40 条输出：合理安排工作任务与休息休假义务，及生育健康等方面特别保护义务。 -/
@[legal_model] structure Art40FemaleProtectionResult where
  reasonableTaskAndLeaveArrangement : FactStatus
  maternityAndHealthSpecialProtection : FactStatus
  deriving DecidableEq, Repr

/-- 依第 40 条判定主体是否触发女军人工作休假合理安排与生育健康特别保护（须同时为现役军人且为女性）。 -/
@[legal_model] def art40EvaluateFemaleProtection
    (isActiveServicemember isFemale : FactStatus) : Art40FemaleProtectionResult :=
  let eligible := FactStatus.and isActiveServicemember isFemale
  { reasonableTaskAndLeaveArrangement := eligible
    maternityAndHealthSpecialProtection := eligible }

/-- 第 40 条模型绑定。 -/
@[legal_model] def art40FemaleProtectionModel :
    LegalModel (FactStatus → FactStatus → Art40FemaleProtectionResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 40, "1"⟩, "女军人的合法权益受法律保护。军队应当根据女军人的特点，合理安排女军人的工作任务和休息休假，在生育、健康等方面为女军人提供特别保护。"⟩
    "须同时具备现役军人身份与女性身份方触发第 40 条女军人特别保护；非女军人返回否定，任一未核定保持未定。"
    "不排除第 38 条一般军人休息休假权对全体军人的适用。"
    art40EvaluateFemaleProtection

/-- 第 40 条全称双输出三态刻画。 -/
theorem art40_female_protection_iff (a f : FactStatus) :
    ((art40EvaluateFemaleProtection a f).reasonableTaskAndLeaveArrangement = .established ↔
      a = .established ∧ f = .established) ∧
    ((art40EvaluateFemaleProtection a f).reasonableTaskAndLeaveArrangement = .negated ↔
      a = .negated ∨ f = .negated) ∧
    ((art40EvaluateFemaleProtection a f).maternityAndHealthSpecialProtection = .established ↔
      a = .established ∧ f = .established) ∧
    ((art40EvaluateFemaleProtection a f).maternityAndHealthSpecialProtection = .negated ↔
      a = .negated ∨ f = .negated) := by
  simp [art40EvaluateFemaleProtection, fs_and_est, fs_and_neg]

/-! ## 第 41 条：军人婚姻特别保护与破坏军婚禁止 -/

/-- 第 41 条输出：国家特别保护状态与破坏军人婚姻行为法定禁止触发状态。 -/
@[legal_model] structure Art41MarriageProtectionResult where
  specialMarriageProtection : FactStatus
  disruptiveActProhibited : FactStatus
  deriving DecidableEq, Repr

/-- 依第 41 条判定军人婚姻特别保护及破坏军人婚姻行为之禁止状态。 -/
@[legal_model] def art41EvaluateMarriageProtection
    (isValidMilitaryMarriage actDisruptsMilitaryMarriage : FactStatus) :
    Art41MarriageProtectionResult :=
  { specialMarriageProtection := isValidMilitaryMarriage
    disruptiveActProhibited := FactStatus.and isValidMilitaryMarriage actDisruptsMilitaryMarriage }

/-- 第 41 条模型绑定。 -/
@[legal_model] def art41MarriageProtectionModel :
    LegalModel (FactStatus → FactStatus → Art41MarriageProtectionResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 41, "1"⟩, "国家对军人的婚姻给予特别保护，禁止任何破坏军人婚姻的行为。"⟩
    "存在合法有效的军人婚姻即受国家特别保护；任何破坏该军人婚姻的行为均触发法定禁止。"
    "民事离婚特别同意要件见《民法典》第 1081 条，破坏军婚罪刑事构成要件见《刑法》第 259 条。"
    art41EvaluateMarriageProtection

/-- 第 41 条全称双输出三态刻画。 -/
theorem art41_marriage_protection_iff (m d : FactStatus) :
    ((art41EvaluateMarriageProtection m d).specialMarriageProtection = .established ↔ m = .established) ∧
    ((art41EvaluateMarriageProtection m d).specialMarriageProtection = .negated ↔ m = .negated) ∧
    ((art41EvaluateMarriageProtection m d).disruptiveActProhibited = .established ↔
      m = .established ∧ d = .established) ∧
    ((art41EvaluateMarriageProtection m d).disruptiveActProhibited = .negated ↔
      m = .negated ∨ d = .negated) := by
  simp [art41EvaluateMarriageProtection, fs_and_est, fs_and_neg]

/-! ## 第 43 条：入伍保留户籍、服现役地公共权益与联合制定办法 -/

/-- 第 43 条第 3 款明列的服现役所在地户籍人口相关权益四项领域。 -/
@[legal_model, legal_non_action] inductive Art43LocalEquityDomain where
  | education
  | eldercare
  | healthcare
  | housingGuarantee
  deriving DecidableEq, Repr

/-- 第 43 条第 3 款四项本地权益领域全集。 -/
@[legal_model] def art43LocalDomainsScope : LegalModel (List Art43LocalEquityDomain) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 43, "3"⟩, "符合规定条件的军人，可以享受服现役所在地户籍人口在教育、养老、医疗、住房保障等方面的相关权益。"⟩
    "符合规定条件的军人可享受服现役所在地户籍人口在教育、养老、医疗、住房保障四项明列领域及相关方面的权益。"
    "“等方面”的开放外延及“符合规定条件”由国务院和中央军事委员会依第 4 款制定办法明确。"
    [.education, .eldercare, .healthcare, .housingGuarantee]

/-- 第 43 条第 3 款权益领域词项映射。 -/
@[legal_model] def art43LocalDomainsMapping : LegalModel.EnumerationMapping art43LocalDomainsScope :=
  art43LocalDomainsScope.mapAtoms
    [("教育", .education),
     ("养老", .eldercare),
     ("医疗", .healthcare),
     ("住房保障", .housingGuarantee)]

/-- 第 43 条输出：公民入伍保留户籍权、服现役地户籍人口权益资格与国务院中央军委联合制定权。 -/
@[legal_model] structure Art43HukouResult where
  /-- 第 43 条第 2 款：公民入伍时保留户籍。 -/
  hukouRetainedOnEnlistment : FactStatus
  /-- 第 43 条第 3 款：符合规定条件享受服现役地户籍人口相关权益。 -/
  dutyStationLocalRightsEligible : FactStatus
  /-- 第 43 条第 4 款：由国务院和中央军事委员会共同规定户籍管理与相关权益保障办法。 -/
  jointRulemakingValid : FactStatus
  deriving DecidableEq, Repr

/-- 依第 43 条四款综合判定入伍保留户籍、服现役地权益与联合制定办法有效性。 -/
@[legal_model] def art43EvaluateHukou
    (isCitizenEnlisting
     isActiveServicemember
     meetsLocalRightsConditions
     stateCouncilApproved
     cmcApproved : FactStatus)
    (domain : Art43LocalEquityDomain) : Art43HukouResult :=
  match domain with
  | .education | .eldercare | .healthcare | .housingGuarantee =>
    { hukouRetainedOnEnlistment := isCitizenEnlisting
      dutyStationLocalRightsEligible :=
        FactStatus.and isActiveServicemember meetsLocalRightsConditions
      jointRulemakingValid := FactStatus.and stateCouncilApproved cmcApproved }

/-- 第 43 条四款模型绑定。 -/
@[legal_model] def art43HukouModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      Art43LocalEquityDomain → Art43HukouResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 43, "2"⟩, "公民入伍时保留户籍。"⟩
    "公民依法入伍即保留户籍；现役军人符合规定条件的，可享服现役所在地户籍人口教育、养老、医疗、住房保障等相关权益；管理办法须由国务院与中央军委共同规定。"
    "单由国务院或单由中央军委制定均不满足第 4 款联合制定权限要求。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 43, "1"⟩, "国家保障军人、军人家属的户籍管理和相关权益。"⟩
        "第 43 条第 1 款确立户籍管理与权益总保障。",
      art43LocalDomainsScope.asRelatedSupport "第 43 条第 3 款明列服现役地四项户籍人口权益领域。",
      .related ⟨⟨.registered "cn_04_075", "2021-08-01", .ordinary 43, "4"⟩, "军人户籍管理和相关权益保障办法，由国务院和中央军事委员会规定。"⟩
        "第 43 条第 4 款规定国务院与中央军委联合制定权。"])
    art43EvaluateHukou

/-- 第 43 条全称三输出三态刻画。 -/
theorem art43_hukou_iff (e a c sc cmc : FactStatus) (d : Art43LocalEquityDomain) :
    ((art43EvaluateHukou e a c sc cmc d).hukouRetainedOnEnlistment = .established ↔ e = .established) ∧
    ((art43EvaluateHukou e a c sc cmc d).hukouRetainedOnEnlistment = .negated ↔ e = .negated) ∧
    ((art43EvaluateHukou e a c sc cmc d).dutyStationLocalRightsEligible = .established ↔
      a = .established ∧ c = .established) ∧
    ((art43EvaluateHukou e a c sc cmc d).dutyStationLocalRightsEligible = .negated ↔
      a = .negated ∨ c = .negated) ∧
    ((art43EvaluateHukou e a c sc cmc d).jointRulemakingValid = .established ↔
      sc = .established ∧ cmc = .established) ∧
    ((art43EvaluateHukou e a c sc cmc d).jointRulemakingValid = .negated ↔
      sc = .negated ∨ cmc = .negated) := by
  cases d <;> simp [art43EvaluateHukou, fs_and_est, fs_and_neg]

end CnLaw.Semantics.Administrative.ServicememberStatusFull.HonorAndTreatment
