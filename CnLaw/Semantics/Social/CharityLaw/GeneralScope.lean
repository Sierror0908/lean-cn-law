import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Social.Charity.Fundraising
-- 组织引用会让本模块进入全仓组织词项核验；按既有发现顺序加载宪法组织模块以保持顺序稳定，二者不提供本法判断依据。
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Semantics.Constitution.StateInstitutions.HistoricalCentralInstitutions
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国慈善法》总则与慈善组织全章语义模型

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用既有
`CnLaw.Semantics.CharityFundraising.family` 统一版别家族，覆盖第一章总则（第 1–7 条）
与第二章慈善组织未覆盖条款及补充款项（第 8、10 条第 2–3 款、11–13、14 条第 1 款、
15、16、17、18、19–20 条）。

阅读导航与核心证明边界：
1. **适用范围与特别法优先**（第 1–5 条）：六类法定慈善活动枚举、核心救助类目识别、
   合法/自愿/诚信/非营利原则与四项负面红线，以及第 2 条特别法优先规则；
2. **主管机关分工与中华慈善日**（第 6–8 条）：四条线监管职责（含业务主管单位仅在存在时
   触发的指导监督义务）及基于 `TimePeriod.Ymd` 的 9 月 5 日精确公历校验；
3. **认定程序、章程、治理与年度报告**（第 10 条第 2–3 款、11–13、14 条第 1 款、15 条）：
   既有非营利组织认定 20 日基期与至多 60 日（总计 80 日）批准延长期限、十项章程必备事项、
   内部治理与统一会计制度、年度报告六项必备内容及关联方禁害/附条件红线；
4. **负责人禁任日历五年窗口与刑罚执行前空档**（第 16 条）：采用 `TimePeriod.computePeriodEnd`
   精确计算五年公历届满日，并依反隐藏冲突铁律显性证明服刑/缓刑考验期内字面口径与目的扩张口径的
   `Interpretation.DisagreeOn` 分歧；
5. **连续二年未开展慈善活动终止与清算剩余财产无合格受让人死锁**（第 17–20 条）：采用
   `TimePeriod.computePeriodEnd` 精确刻画连续二年期满、30 日清算组设立与法院指定兜底，
   并形式化证成复核线索 `e7129b60f5b0`（第 18 条第 3 款受让组织集合为空时两条法定路径均不可达）。
-/

namespace CnLaw.Semantics.Social.CharityLaw.GeneralScope

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.CharityFundraising

@[legal_auxiliary "三值逻辑否定等价引理"]
private theorem factStatus_not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取成立等价引理"]
private theorem factStatus_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为否等价引理"]
private theorem factStatus_not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取为否等价引理"]
private theorem factStatus_or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第一章 总则（第 1–7 条） -/

@[legal_model, legal_non_action] inductive ParticipantRole where
  | charityOrg
  | donor
  | volunteer
  | beneficiary
  deriving DecidableEq, Repr

@[legal_model] def protectedParticipants : LegalModel (List ParticipantRole) :=
  ⟨{ source := ⟨.fromFamily family .v2023 1 "1",
        "为了发展慈善事业，弘扬慈善文化，规范慈善活动，保护慈善组织、捐赠人、志愿者、受益人等慈善活动参与者的合法权益，促进社会进步，共享发展成果，制定本法。"⟩
     methods := [.literal]
     conclusion := "第一条明确列举四类受保护的慈善活动核心参与主体，同时以“等”字保持开放。"
     scopeNote := "仅记录条文明列主体范围，不穷尽其他参与主体（如慈善信托监察人、受托人）。" },
   [.charityOrg, .donor, .volunteer, .beneficiary]⟩

@[legal_model] def participantTerms : LegalModel.EnumerationMapping protectedParticipants where
  entries := [
    ("慈善组织", [.charityOrg]),
    ("捐赠人", [.donor]),
    ("志愿者", [.volunteer]),
    ("受益人", [.beneficiary])]

/-- 第 1 条立法保护评估：识别主体是否属于明列参与人且其合法权益受侵害。 -/
@[legal_model] def participantProtectionClaim :
    LegalModel (ParticipantRole → FactStatus → FactStatus) :=
  ⟨{ source := protectedParticipants.reading.source
     methods := [.literal]
     conclusion := "属于第一条列举的慈善活动参与者且具备受保护的合法权益事实时，纳入本法立法保护范围。"
     scopeNote := "仅作原则性适用归属判定，不替代具体救济请求权构成要件。"
     externalFacts := ["当事人在具体慈善活动中的合法权益受损或主张状态。"] },
   fun role lawfulInterest =>
     if protectedParticipants.expected.contains role then lawfulInterest else .negated⟩

theorem participant_protection_iff (r : ParticipantRole) (i : FactStatus) :
    (participantProtectionClaim.expected r i = .established ↔ i = .established) ∧
    (participantProtectionClaim.expected r i = .negated ↔ i = .negated) := by
  cases r <;> cases i <;> decide

/-- 第 2 条适用范围与特别法优先规则。 -/
@[legal_model] structure ScopeInput where
  isStatutoryActor : FactStatus
  isCharityOrRelatedActivity : FactStatus
  hasSpecialLawRule : FactStatus

@[legal_model] structure ScopeOutcome where
  withinGeneralScope : FactStatus
  applyCharityLawDirectly : FactStatus
  deferToSpecialLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def applicabilityAndLexSpecialis : LegalModel (ScopeInput → ScopeOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 2 "1",
        "自然人、法人和非法人组织开展慈善活动以及与慈善有关的活动，适用本法。其他法律有特别规定的，依照其规定。"⟩
     methods := [.literal, .systematic]
     conclusion := "自然人、法人和非法人组织开展慈善或与慈善有关活动落入本法适用域；若其他法律有特别规定，优先适用特别法。"
     scopeNote := "仅判定一般法适用与特别法优先关系，不替代具体特别法的条文竞合解释。"
     externalFacts := ["主体类型、活动是否属慈善或相关活动、是否存在其他法律的特别规定。"] },
   fun x =>
     let base := x.isStatutoryActor.and x.isCharityOrRelatedActivity
     ⟨base, base.and x.hasSpecialLawRule.not, base.and x.hasSpecialLawRule⟩⟩

theorem lex_specialis_overrides_general (x : ScopeInput) :
    ((applicabilityAndLexSpecialis.expected x).applyCharityLawDirectly = .established ↔
      x.isStatutoryActor = .established ∧ x.isCharityOrRelatedActivity = .established ∧
      x.hasSpecialLawRule = .negated) ∧
    ((applicabilityAndLexSpecialis.expected x).applyCharityLawDirectly = .negated ↔
      x.isStatutoryActor = .negated ∨ x.isCharityOrRelatedActivity = .negated ∨
      x.hasSpecialLawRule = .established) := by
  constructor <;> simp only [applicabilityAndLexSpecialis,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff, and_assoc, or_assoc]

theorem special_law_triggers_deference (a c : FactStatus) :
    (applicabilityAndLexSpecialis.expected ⟨a, c, .established⟩).applyCharityLawDirectly =
      if a = .established ∧ c = .established then .negated else (a.and c).and .negated := by
  cases a <;> cases c <;> decide

theorem applicability_lex_specialis_complete_iff (x : ScopeInput) :
    ((applicabilityAndLexSpecialis.expected x).withinGeneralScope = .established ↔
      x.isStatutoryActor = .established ∧ x.isCharityOrRelatedActivity = .established) ∧
    ((applicabilityAndLexSpecialis.expected x).withinGeneralScope = .negated ↔
      x.isStatutoryActor = .negated ∨ x.isCharityOrRelatedActivity = .negated) ∧
    ((applicabilityAndLexSpecialis.expected x).applyCharityLawDirectly = .established ↔
      x.isStatutoryActor = .established ∧ x.isCharityOrRelatedActivity = .established ∧
      x.hasSpecialLawRule = .negated) ∧
    ((applicabilityAndLexSpecialis.expected x).applyCharityLawDirectly = .negated ↔
      x.isStatutoryActor = .negated ∨ x.isCharityOrRelatedActivity = .negated ∨
      x.hasSpecialLawRule = .established) ∧
    ((applicabilityAndLexSpecialis.expected x).deferToSpecialLaw = .established ↔
      x.isStatutoryActor = .established ∧ x.isCharityOrRelatedActivity = .established ∧
      x.hasSpecialLawRule = .established) ∧
    ((applicabilityAndLexSpecialis.expected x).deferToSpecialLaw = .negated ↔
      x.isStatutoryActor = .negated ∨ x.isCharityOrRelatedActivity = .negated ∨
      x.hasSpecialLawRule = .negated) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
    (lex_specialis_overrides_general x).1, (lex_specialis_overrides_general x).2, ?_, ?_⟩
  · simp only [applicabilityAndLexSpecialis, FactStatus.and_eq_established_iff, and_assoc]
  · simp only [applicabilityAndLexSpecialis, FactStatus.and_eq_negated_iff, or_assoc]

/-- 第 3 条六类法定慈善活动。 -/
@[legal_model, legal_non_action] inductive CharityCategory where
  | povertyAlleviation
  | careForVulnerable
  | emergencyDisasterRelief
  | educationScienceCultureHealthSports
  | environmentalProtection
  | otherPublicWelfare
  deriving DecidableEq, Repr

@[legal_model] def charityCategories : LegalModel (List CharityCategory) :=
  ⟨{ source := ⟨.fromFamily family .v2023 3 "1",
        "本法所称慈善活动，是指自然人、法人和非法人组织以捐赠财产或者提供服务等方式，自愿开展的下列公益活动："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨.fromFamily family .v2023 3 "1.1", "（一）扶贫、济困；"⟩, .relatedProvision, "第1项扶贫济困。"⟩,
       ⟨⟨.fromFamily family .v2023 3 "1.2", "（二）扶老、救孤、恤病、助残、优抚；"⟩, .relatedProvision, "第2项扶老救孤恤病助残优抚。"⟩,
       ⟨⟨.fromFamily family .v2023 3 "1.3", "（三）救助自然灾害、事故灾难和公共卫生事件等突发事件造成的损害；"⟩, .relatedProvision, "第3项突发事件救助。"⟩,
       ⟨⟨.fromFamily family .v2023 3 "1.4", "（四）促进教育、科学、文化、卫生、体育等事业的发展；"⟩, .relatedProvision, "第4项科教文卫体促进。"⟩,
       ⟨⟨.fromFamily family .v2023 3 "1.5", "（五）防治污染和其他公害，保护和改善生态环境；"⟩, .relatedProvision, "第5项生态环保。"⟩,
       ⟨⟨.fromFamily family .v2023 3 "1.6", "（六）符合本法规定的其他公益活动。"⟩, .relatedProvision, "第6项其他公益兜底。"⟩]
     conclusion := "第三条列举六类慈善活动，第六项保留符合本法规定的开放公益兜底。"
     scopeNote := "仅表示法定分类清单，实际活动仍须同时具备自愿性与公益方式要件。" },
   [.povertyAlleviation, .careForVulnerable, .emergencyDisasterRelief,
    .educationScienceCultureHealthSports, .environmentalProtection, .otherPublicWelfare]⟩

@[legal_model] def charityCategoryTerms : LegalModel.EnumerationMapping charityCategories where
  entries := [
    ("扶贫、济困", [.povertyAlleviation]),
    ("扶老、救孤、恤病、助残、优抚", [.careForVulnerable]),
    ("救助自然灾害、事故灾难和公共卫生事件等突发事件造成的损害", [.emergencyDisasterRelief]),
    ("促进教育、科学、文化、卫生、体育等事业的发展", [.educationScienceCultureHealthSports]),
    ("防治污染和其他公害，保护和改善生态环境", [.environmentalProtection]),
    ("符合本法规定的其他公益活动", [.otherPublicWelfare])]

@[legal_model] structure CharityActivityInput where
  statutoryActor : FactStatus
  byPropertyOrServiceOrOtherWay : FactStatus
  voluntary : FactStatus
  publicWelfare : FactStatus
  category : CharityCategory

@[legal_model] structure CharityActivityVerdict where
  qualifiesAsCharityActivity : FactStatus
  qualifiesForArt41Item2 : Bool
  qualifiesForArt93Land : Bool
  deriving DecidableEq, Repr

@[legal_model] def charityActivityCheck : LegalModel (CharityActivityInput → CharityActivityVerdict) :=
  ⟨{ source := charityCategories.reading.source
     supporting := charityCategories.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "构成慈善活动须同时满足主体适格、捐赠财产或提供服务等方式、自愿、公益性及归入六类之一；同时标出第一至三项（第41条强制履行转引）与第一至二项（第93条用地申请转引）。"
     scopeNote := "未判断其他法律特别排除情形。"
     externalFacts := ["行为主体、开展方式、自愿性及公益目的。"] },
   fun x =>
     let qualifies := FactStatus.all [x.statutoryActor, x.byPropertyOrServiceOrOtherWay,
       x.voluntary, x.publicWelfare]
     let art41 := match x.category with
       | .povertyAlleviation | .careForVulnerable | .emergencyDisasterRelief => true
       | _ => false
     let art93 := match x.category with
       | .povertyAlleviation | .careForVulnerable => true
       | _ => false
     ⟨qualifies, art41, art93⟩⟩

theorem charity_activity_iff (x : CharityActivityInput) :
    ((charityActivityCheck.expected x).qualifiesAsCharityActivity = .established ↔
      x.statutoryActor = .established ∧ x.byPropertyOrServiceOrOtherWay = .established ∧
      x.voluntary = .established ∧ x.publicWelfare = .established) ∧
    ((charityActivityCheck.expected x).qualifiesAsCharityActivity = .negated ↔
      x.statutoryActor = .negated ∨ x.byPropertyOrServiceOrOtherWay = .negated ∨
      x.voluntary = .negated ∨ x.publicWelfare = .negated) := by
  constructor <;> simp [charityActivityCheck, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem charity_category_tier_split :
    (charityActivityCheck.expected ⟨.established, .established, .established, .established, .emergencyDisasterRelief⟩).qualifiesForArt41Item2 = true ∧
    (charityActivityCheck.expected ⟨.established, .established, .established, .established, .emergencyDisasterRelief⟩).qualifiesForArt93Land = false ∧
    (charityActivityCheck.expected ⟨.established, .established, .established, .established, .povertyAlleviation⟩).qualifiesForArt93Land = true := by
  decide

theorem charity_activity_complete_iff (x : CharityActivityInput) :
    ((charityActivityCheck.expected x).qualifiesAsCharityActivity = .established ↔
      x.statutoryActor = .established ∧ x.byPropertyOrServiceOrOtherWay = .established ∧
      x.voluntary = .established ∧ x.publicWelfare = .established) ∧
    ((charityActivityCheck.expected x).qualifiesAsCharityActivity = .negated ↔
      x.statutoryActor = .negated ∨ x.byPropertyOrServiceOrOtherWay = .negated ∨
      x.voluntary = .negated ∨ x.publicWelfare = .negated) ∧
    ((charityActivityCheck.expected x).qualifiesForArt41Item2 = true ↔
      x.category = .povertyAlleviation ∨ x.category = .careForVulnerable ∨
      x.category = .emergencyDisasterRelief) ∧
    ((charityActivityCheck.expected x).qualifiesForArt93Land = true ↔
      x.category = .povertyAlleviation ∨ x.category = .careForVulnerable) := by
  refine ⟨(charity_activity_iff x).1, (charity_activity_iff x).2, ?_, ?_⟩
  · rcases x with ⟨a, b, c, d, cat⟩
    cases cat <;> simp [charityActivityCheck]
  · rcases x with ⟨a, b, c, d, cat⟩
    cases cat <;> simp [charityActivityCheck]

/-- 第 4 条基本原则与四项禁止性红线。 -/
@[legal_model] structure ConductPrinciplesInput where
  adheresPartyLeadership : FactStatus
  lawful : FactStatus
  voluntary : FactStatus
  honest : FactStatus
  nonprofit : FactStatus
  violatesPublicMorals : FactStatus
  endangersNationalSecurity : FactStatus
  harmsPublicInterest : FactStatus
  harmsOthersLawfulRights : FactStatus

@[legal_model] def charityConductCompliance : LegalModel (ConductPrinciplesInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 4 "2",
        "开展慈善活动，应当遵循合法、自愿、诚信、非营利的原则，不得违背社会公德，不得危害国家安全、损害社会公共利益和他人合法权益。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 4 "1", "慈善工作坚持中国共产党的领导。"⟩,
        .relatedProvision, "第4条第1款总体政治领导原则。"⟩]
     methods := [.literal]
     conclusion := "开展慈善活动须全面遵循合法、自愿、诚信、非营利原则，且不得触犯社会公德、国家安全、社会公共利益与他人合法权益四项禁令。"
     scopeNote := "任一正面原则否定或任一负面禁令成立即构成违反第4条。"
     externalFacts := ["各项原则遵循及四项负面行为是否发生。"] },
   fun c =>
     FactStatus.all [
       c.adheresPartyLeadership, c.lawful, c.voluntary, c.honest, c.nonprofit,
       c.violatesPublicMorals.not, c.endangersNationalSecurity.not,
       c.harmsPublicInterest.not, c.harmsOthersLawfulRights.not]⟩

theorem conduct_compliance_iff (c : ConductPrinciplesInput) :
    (charityConductCompliance.expected c = .established ↔
      c.adheresPartyLeadership = .established ∧ c.lawful = .established ∧
      c.voluntary = .established ∧ c.honest = .established ∧ c.nonprofit = .established ∧
      c.violatesPublicMorals = .negated ∧ c.endangersNationalSecurity = .negated ∧
      c.harmsPublicInterest = .negated ∧ c.harmsOthersLawfulRights = .negated) ∧
    (charityConductCompliance.expected c = .negated ↔
      c.adheresPartyLeadership = .negated ∨ c.lawful = .negated ∨
      c.voluntary = .negated ∨ c.honest = .negated ∨ c.nonprofit = .negated ∨
      c.violatesPublicMorals = .established ∨ c.endangersNationalSecurity = .established ∨
      c.harmsPublicInterest = .established ∨ c.harmsOthersLawfulRights = .established) := by
  constructor <;> simp [charityConductCompliance, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_not_established_iff, factStatus_not_negated_iff]

/-- 第 5 条国家鼓励与支持依法开展慈善活动。 -/
@[legal_model] def nationalEncouragementScope :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 5 "1",
        "国家鼓励和支持自然人、法人和非法人组织践行社会主义核心价值观，弘扬中华民族传统美德，依法开展慈善活动。"⟩
     methods := [.literal]
     conclusion := "自然人、法人和非法人组织依法开展慈善活动时，属于第5条国家鼓励与支持的对象。"
     scopeNote := "原则性倡导条款，不直接创设具体财政补贴请求权。"
     externalFacts := ["主体属于自然人/法人/非法人组织、依法开展慈善活动。"] },
   fun actor lawfulCharity => actor.and lawfulCharity⟩

theorem national_encouragement_iff (a l : FactStatus) :
    (nationalEncouragementScope.expected a l = .established ↔
      a = .established ∧ l = .established) ∧
    (nationalEncouragementScope.expected a l = .negated ↔
      a = .negated ∨ l = .negated) :=
  ⟨FactStatus.and_eq_established_iff a l, FactStatus.and_eq_negated_iff a l⟩

/-- 第 6 条行政管理体制与业务主管单位双轨监管。 -/
@[legal_model] structure AuthorityRoleInput where
  isCountyOrAboveGov : FactStatus
  isStateCouncilMca : FactStatus
  isCountyOrAboveLocalMca : FactStatus
  withinLocalJurisdiction : FactStatus
  isRelevantDeptWithinScope : FactStatus
  hasSupervisingUnit : FactStatus
  isSupervisingUnit : FactStatus

@[legal_model] structure AuthorityDutiesOutcome where
  coordinationDuty : FactStatus
  nationalSupervisionDuty : FactStatus
  localSupervisionDuty : FactStatus
  sectoralDuty : FactStatus
  supervisingUnitGuidanceDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def authorityCompetence : LegalModel (AuthorityRoleInput → AuthorityDutiesOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 6 "2",
        "国务院民政部门主管全国慈善工作，县级以上地方各级人民政府民政部门主管本行政区域内的慈善工作；县级以上人民政府有关部门依照本法和其他有关法律法规，在各自的职责范围内做好相关工作，加强对慈善活动的监督、管理和服务；慈善组织有业务主管单位的，业务主管单位应当对其进行指导、监督。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 6 "1",
         "县级以上人民政府应当统筹、协调、督促和指导有关部门在各自职责范围内做好慈善事业的扶持发展和规范管理工作。"⟩,
        .relatedProvision, "第6条第1款县级以上人民政府统筹协调职责。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国务院民政部门主管全国，县级以上地方民政部门限本行政区域内主管，有关部门按职责协同；业务主管单位的指导监督义务仅在慈善组织设有业务主管单位时触发。"
     scopeNote := "乡级政府和街道办事处不具备第6条规定的慈善主管权限。"
     externalFacts := ["机关层级、辖区归属、部门法定职责及慈善组织是否设有业务主管单位。"] },
   fun x =>
     ⟨x.isCountyOrAboveGov,
      x.isStateCouncilMca,
      x.isCountyOrAboveLocalMca.and x.withinLocalJurisdiction,
      x.isRelevantDeptWithinScope,
      x.hasSupervisingUnit.and x.isSupervisingUnit⟩⟩

theorem authority_supervising_unit_conditional (x : AuthorityRoleInput) :
    ((authorityCompetence.expected x).supervisingUnitGuidanceDuty = .established ↔
      x.hasSupervisingUnit = .established ∧ x.isSupervisingUnit = .established) ∧
    ((authorityCompetence.expected x).supervisingUnitGuidanceDuty = .negated ↔
      x.hasSupervisingUnit = .negated ∨ x.isSupervisingUnit = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.hasSupervisingUnit x.isSupervisingUnit,
   FactStatus.and_eq_negated_iff x.hasSupervisingUnit x.isSupervisingUnit⟩

theorem local_mca_requires_jurisdiction (x : AuthorityRoleInput) :
    ((authorityCompetence.expected x).localSupervisionDuty = .established ↔
      x.isCountyOrAboveLocalMca = .established ∧ x.withinLocalJurisdiction = .established) ∧
    ((authorityCompetence.expected x).localSupervisionDuty = .negated ↔
      x.isCountyOrAboveLocalMca = .negated ∨ x.withinLocalJurisdiction = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.isCountyOrAboveLocalMca x.withinLocalJurisdiction,
   FactStatus.and_eq_negated_iff x.isCountyOrAboveLocalMca x.withinLocalJurisdiction⟩

theorem authority_competence_complete_iff (x : AuthorityRoleInput) :
    ((authorityCompetence.expected x).coordinationDuty = x.isCountyOrAboveGov) ∧
    ((authorityCompetence.expected x).nationalSupervisionDuty = x.isStateCouncilMca) ∧
    ((authorityCompetence.expected x).localSupervisionDuty = .established ↔
      x.isCountyOrAboveLocalMca = .established ∧ x.withinLocalJurisdiction = .established) ∧
    ((authorityCompetence.expected x).localSupervisionDuty = .negated ↔
      x.isCountyOrAboveLocalMca = .negated ∨ x.withinLocalJurisdiction = .negated) ∧
    ((authorityCompetence.expected x).sectoralDuty = x.isRelevantDeptWithinScope) ∧
    ((authorityCompetence.expected x).supervisingUnitGuidanceDuty = .established ↔
      x.hasSupervisingUnit = .established ∧ x.isSupervisingUnit = .established) ∧
    ((authorityCompetence.expected x).supervisingUnitGuidanceDuty = .negated ↔
      x.hasSupervisingUnit = .negated ∨ x.isSupervisingUnit = .negated) :=
  ⟨rfl, rfl, (local_mca_requires_jurisdiction x).1, (local_mca_requires_jurisdiction x).2,
   rfl, (authority_supervising_unit_conditional x).1, (authority_supervising_unit_conditional x).2⟩

/-- 第 7 条中华慈善日（每年 9 月 5 日，采用 `TimePeriod.Ymd` 精确校验合法公历日）。 -/
@[legal_model] def chinaCharityDay : LegalModel (Ymd → Option Bool) :=
  ⟨{ source := ⟨.fromFamily family .v2023 7 "1",
        "每年9月5日为“中华慈善日”。"⟩
     methods := [.literal]
     conclusion := "仅当公历日期合法且为 9 月 5 日时返回 true；非法公历日期返回 none（失败关闭）。"
     scopeNote := "仅校验公历月份与日期，不涉及特定年度纪念活动安排。"
     assumptions := ["采用公历日期类型 TimePeriod.Ymd 并先验证日历有效性。"] },
   fun d => if d.valid then some (d.month == 9 && d.day == 5) else none⟩

theorem china_charity_day_iff (d : Ymd) :
    chinaCharityDay.expected d = some true ↔ d.valid = true ∧ d.month = 9 ∧ d.day = 5 := by
  unfold chinaCharityDay
  by_cases hv : d.valid = true
  · simp [hv]
  · simp [hv]

/-! ## 第二章 慈善组织（第 8、10.2–3、11–13、14.1、15–20 条） -/

@[legal_model, legal_non_action] inductive OrgForm where
  | foundation
  | socialAssociation
  | socialServiceInstitution
  deriving DecidableEq, Repr

@[legal_model] def orgForms : LegalModel (List OrgForm) :=
  ⟨{ source := ⟨.fromFamily family .v2023 8 "2",
        "慈善组织可以采取基金会、社会团体、社会服务机构等组织形式。"⟩
     methods := [.literal]
     conclusion := "第八条第二款列举基金会、社会团体、社会服务机构三种主要组织形式，并以“等”保留其他依法可采取形式。"
     scopeNote := "具体登记细则依第二十条由国务院另行制定。" },
   [.foundation, .socialAssociation, .socialServiceInstitution]⟩

@[legal_model] def orgFormTerms : LegalModel.EnumerationMapping orgForms where
  entries := [
    ("基金会", [.foundation]),
    ("社会团体", [.socialAssociation]),
    ("社会服务机构", [.socialServiceInstitution])]

@[legal_model, legal_organization_use] def orgFormRefs : OrganizationReferences orgFormTerms :=
  ⟨fun
    | .socialAssociation => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

@[legal_model] structure CharityOrgQualificationInput where
  lawfullyEstablished : FactStatus
  compliesWithLaw : FactStatus
  publicFacingCharityPurpose : FactStatus
  nonprofit : FactStatus

@[legal_model] def charityOrgStatus : LegalModel (CharityOrgQualificationInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 8 "1",
        "本法所称慈善组织，是指依法成立、符合本法规定，以面向社会开展慈善活动为宗旨的非营利性组织。"⟩
     supporting := [⟨orgForms.reading.source, .relatedProvision, "可采取的组织形式。"⟩]
     methods := [.literal]
     conclusion := "慈善组织须同时满足依法成立、符合本法规定、以面向社会开展慈善活动为宗旨及非营利性四项定义要件。"
     scopeNote := "面向社会排除了仅在内部互助互济的第122条组织。"
     externalFacts := ["是否依法成立、是否符合本法规定、是否以面向社会开展慈善活动为宗旨、是否非营利。"] },
   fun x => FactStatus.all [x.lawfullyEstablished, x.compliesWithLaw,
     x.publicFacingCharityPurpose, x.nonprofit]⟩

theorem charity_org_status_iff (x : CharityOrgQualificationInput) :
    (charityOrgStatus.expected x = .established ↔
      x.lawfullyEstablished = .established ∧ x.compliesWithLaw = .established ∧
      x.publicFacingCharityPurpose = .established ∧ x.nonprofit = .established) ∧
    (charityOrgStatus.expected x = .negated ↔
      x.lawfullyEstablished = .negated ∨ x.compliesWithLaw = .negated ∨
      x.publicFacingCharityPurpose = .negated ∨ x.nonprofit = .negated) := by
  constructor <;> simp [charityOrgStatus, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 10 条第 2–3 款：已经设立的非营利性组织申请认定为慈善组织的 20 日基期与至多 60 日延长期限。 -/
@[legal_model] structure RecognitionExtension where
  specialNeed : FactStatus
  stateCouncilMcaApproval : FactStatus
  appropriate : FactStatus
  extraDays : Option Nat

@[legal_model] def recognitionTimeLimit :
    LegalModel (FactStatus → RecognitionExtension → Option Nat → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 10 "2",
        "已经设立的基金会、社会团体、社会服务机构等非营利性组织，可以向办理其登记的民政部门申请认定为慈善组织，民政部门应当自受理申请之日起二十日内作出决定。符合慈善组织条件的，予以认定并向社会公告；不符合慈善组织条件的，不予认定并书面说明理由。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 10 "3",
         "有特殊情况需要延长登记或者认定期限的，报经国务院民政部门批准，可以适当延长，但延长的期限不得超过六十日。"⟩,
        .relatedProvision, "第10条第3款延长期限上限60日。"⟩]
     methods := [.literal, .systematic]
     conclusion := "既有非营利组织认定期限为受理之日起 20 日（区别于新设登记 30 日）；经国务院民政部门批准适当延长最多 60 日，总计不得超过 80 日。"
     scopeNote := "仅核验向原登记民政部门提出并已受理的认定申请期限。"
     externalFacts := ["是否系向原登记民政部门提出的既设非营利组织认定申请、受理至决定日数、延期批准与延长日数。"] },
   fun eligibleApplicant ext elapsed =>
     eligibleApplicant.and (match elapsed with
       | none => .undetermined
       | some d =>
         if d ≤ 20 then .established
         else if d > 80 then .negated
         else (ext.specialNeed.and (ext.stateCouncilMcaApproval.and ext.appropriate)).and
           (match ext.extraDays with
            | none => .undetermined
            | some n => .ofBool (decide (n ≤ 60 ∧ d ≤ 20 + n))))⟩

theorem recognition_ordinary_and_cap (e : RecognitionExtension) (d : Nat) :
    (d ≤ 20 → recognitionTimeLimit.expected .established e (some d) = .established) ∧
    (80 < d → recognitionTimeLimit.expected .established e (some d) = .negated) := by
  constructor
  · intro h; simp [recognitionTimeLimit, h]; decide
  · intro h; simp [recognitionTimeLimit, h, show ¬ d ≤ 20 by omega]; decide

theorem recognition_extension_iff (a b c : FactStatus) (d n : Nat) (h : 20 < d) :
    (recognitionTimeLimit.expected .established ⟨a, b, c, some n⟩ (some d) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ n ≤ 60 ∧ d ≤ 20 + n) ∧
    (recognitionTimeLimit.expected .established ⟨a, b, c, some n⟩ (some d) = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ ¬ (n ≤ 60 ∧ d ≤ 20 + n)) := by
  have hnot20 : ¬ d ≤ 20 := by omega
  constructor
  · by_cases h80 : 80 < d
    · simp [recognitionTimeLimit, hnot20, h80]
      constructor
      · intro heq; cases heq
      · intro ⟨_, _, _, hn, hd⟩; omega
    · simp [recognitionTimeLimit, hnot20, h80, FactStatus.and_eq_established_iff, and_assoc,
        show ∀ p : Bool, FactStatus.ofBool p = .established ↔ p = true by intro p; cases p <;> decide]
  · by_cases h80 : 80 < d
    · simp [recognitionTimeLimit, hnot20, h80, FactStatus.and]
      right; right; right; intro hn; omega
    · simp [recognitionTimeLimit, hnot20, h80, FactStatus.and_eq_negated_iff, or_assoc,
        show ∀ p : Bool, FactStatus.ofBool p = .negated ↔ p = false by intro p; cases p <;> decide]

theorem recognition_time_limit_complete_iff (elig : FactStatus) (ext : RecognitionExtension)
    (elapsed : Option Nat) :
    (recognitionTimeLimit.expected elig ext elapsed = .established ↔
      elig = .established ∧
      ∃ d, elapsed = some d ∧
        (d ≤ 20 ∨
         (20 < d ∧ d ≤ 80 ∧ ext.specialNeed = .established ∧
          ext.stateCouncilMcaApproval = .established ∧ ext.appropriate = .established ∧
          ∃ n, ext.extraDays = some n ∧ n ≤ 60 ∧ d ≤ 20 + n))) ∧
    (recognitionTimeLimit.expected elig ext elapsed = .negated ↔
      elig = .negated ∨
      ∃ d, elapsed = some d ∧
        (80 < d ∨
         (20 < d ∧ d ≤ 80 ∧
          (ext.specialNeed = .negated ∨ ext.stateCouncilMcaApproval = .negated ∨
           ext.appropriate = .negated ∨
           ∃ n, ext.extraDays = some n ∧ ¬ (n ≤ 60 ∧ d ≤ 20 + n))))) := by
  constructor
  · unfold recognitionTimeLimit
    dsimp only
    rw [FactStatus.and_eq_established_iff]
    apply and_congr_right
    intro _
    cases elapsed with
    | none => simp
    | some d =>
      by_cases h20 : d ≤ 20
      · simp [h20]
      · by_cases h80 : d > 80
        · have hnotle80 : ¬ d ≤ 80 := by omega
          simp [h20, h80, hnotle80]
        · have hgt20 : 20 < d := by omega
          have hle80 : d ≤ 80 := by omega
          rcases ext with ⟨sn, ap, appr, ed⟩
          cases ed with
          | none =>
            simp [h20, h80, FactStatus.and_eq_established_iff]
          | some n =>
            simp only [h20, h80, hgt20, hle80, ↓reduceIte, FactStatus.and_eq_established_iff,
              Option.some.injEq, exists_eq_left', true_and, false_or]
            have hofb : FactStatus.ofBool (decide (n ≤ 60 ∧ d ≤ 20 + n)) = .established ↔
                n ≤ 60 ∧ d ≤ 20 + n := by
              by_cases hn : n ≤ 60 ∧ d ≤ 20 + n <;> simp [hn, FactStatus.ofBool]
            rw [hofb, and_assoc, and_assoc]
  · unfold recognitionTimeLimit
    dsimp only
    rw [FactStatus.and_eq_negated_iff]
    apply or_congr_right
    cases elapsed with
    | none => simp
    | some d =>
      by_cases h20 : d ≤ 20
      · have hnotgt80 : ¬ 80 < d := by omega
        have hnotgt20 : ¬ 20 < d := by omega
        simp [h20, hnotgt80, hnotgt20]
      · by_cases h80 : d > 80
        · simp [h20, h80]
        · have hgt20 : 20 < d := by omega
          have hle80 : d ≤ 80 := by omega
          rcases ext with ⟨sn, ap, appr, ed⟩
          cases ed with
          | none =>
            simp [h20, h80, hgt20, hle80, FactStatus.and_eq_negated_iff]
          | some n =>
            simp only [h20, h80, hgt20, hle80, ↓reduceIte, FactStatus.and_eq_negated_iff,
              Option.some.injEq, exists_eq_left', true_and, false_or]
            have hofb : FactStatus.ofBool (decide (n ≤ 60 ∧ d ≤ 20 + n)) = .negated ↔
                ¬ (n ≤ 60 ∧ d ≤ 20 + n) := by
              by_cases hn : n ≤ 60 ∧ d ≤ 20 + n <;> simp [hn, FactStatus.ofBool]
            rw [hofb, or_assoc, or_assoc]

/-- 第 11 条慈善组织章程十项必备事项。 -/
@[legal_model, legal_non_action] inductive CharterItem where
  | nameAndAddress
  | orgForm
  | purposeAndScope
  | assetSources
  | bodiesAndDuties
  | internalSupervision
  | assetManagement
  | projectManagement
  | terminationAndLiquidation
  | otherImportantMatters
  deriving DecidableEq, Repr

@[legal_model] def charterItems : LegalModel (List CharterItem) :=
  ⟨{ source := ⟨.fromFamily family .v2023 11 "1",
        "慈善组织的章程，应当符合法律法规的规定，并载明下列事项："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 11 "1.1", "（一）名称和住所；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.2", "（二）组织形式；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.3", "（三）宗旨和活动范围；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.4", "（四）财产来源及构成；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.5", "（五）决策、执行机构的组成及职责；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.6", "（六）内部监督机制；"⟩, .relatedProvision, "第6项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.7", "（七）财产管理使用制度；"⟩, .relatedProvision, "第7项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.8", "（八）项目管理制度；"⟩, .relatedProvision, "第8项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.9", "（九）终止情形及终止后的清算办法；"⟩, .relatedProvision, "第9项。"⟩,
       ⟨⟨.fromFamily family .v2023 11 "1.10", "（十）其他重要事项。"⟩, .relatedProvision, "第10项。"⟩]
     methods := [.literal]
     conclusion := "章程须符合法律法规并逐项载明十项法定事项，第十项为其他重要事项兜底。"
     scopeNote := "仅核验章程形式完备与合法性前提，不判断具体条文内容的合理性。" },
   [.nameAndAddress, .orgForm, .purposeAndScope, .assetSources, .bodiesAndDuties,
    .internalSupervision, .assetManagement, .projectManagement,
    .terminationAndLiquidation, .otherImportantMatters]⟩

@[legal_model] def charterItemTerms : LegalModel.EnumerationMapping charterItems where
  entries := [
    ("名称和住所", [.nameAndAddress]),
    ("组织形式", [.orgForm]),
    ("宗旨和活动范围", [.purposeAndScope]),
    ("财产来源及构成", [.assetSources]),
    ("决策、执行机构的组成及职责", [.bodiesAndDuties]),
    ("内部监督机制", [.internalSupervision]),
    ("财产管理使用制度", [.assetManagement]),
    ("项目管理制度", [.projectManagement]),
    ("终止情形及终止后的清算办法", [.terminationAndLiquidation]),
    ("其他重要事项", [.otherImportantMatters])]

@[legal_model] def charterCompliance :
    LegalModel (FactStatus → (CharterItem → FactStatus) → FactStatus) :=
  ⟨{ source := charterItems.reading.source
     supporting := charterItems.reading.supporting
     methods := [.literal]
     conclusion := "章程合法且十项必备事项全部载明，方符合第十一条要求。"
     scopeNote := "任一事项缺失或违法均导致不合规。"
     externalFacts := ["章程是否符合法律法规，及十项必备事项的逐项载明情况。"] },
   fun lawful hasItem => lawful.and (FactStatus.all (charterItems.expected.map hasItem))⟩

theorem charter_compliance_iff (lawful : FactStatus) (hasItem : CharterItem → FactStatus) :
    (charterCompliance.expected lawful hasItem = .established ↔
      lawful = .established ∧ ∀ item : CharterItem, hasItem item = .established) ∧
    (charterCompliance.expected lawful hasItem = .negated ↔
      lawful = .negated ∨ ∃ item : CharterItem, hasItem item = .negated) := by
  constructor
  · unfold charterCompliance
    rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
    constructor
    · intro ⟨hl, hall⟩
      refine ⟨hl, fun item => hall (hasItem item) (List.mem_map.mpr ⟨item, by cases item <;> decide, rfl⟩)⟩
    · intro ⟨hl, hall⟩
      refine ⟨hl, fun s hs => ?_⟩
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp hs
      exact hall item
  · unfold charterCompliance
    rw [FactStatus.and_eq_negated_iff, FactStatus.all_eq_negated_iff]
    constructor
    · intro h
      rcases h with hl | ⟨s, hs, hneg⟩
      · exact Or.inl hl
      · obtain ⟨item, _, rfl⟩ := List.mem_map.mp hs
        exact Or.inr ⟨item, hneg⟩
    · intro h
      rcases h with hl | ⟨item, hneg⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hasItem item, List.mem_map.mpr ⟨item, by cases item <;> decide, rfl⟩, hneg⟩

/-- 第 12 条内部治理结构与国家统一会计制度。 -/
@[legal_model] structure GovernanceAccountingInput where
  soundInternalStructure : FactStatus
  clearDecisionExecutionSupervision : FactStatus
  followsUnifiedAccounting : FactStatus
  lawfulAccountingRecords : FactStatus
  soundAccountingSupervision : FactStatus
  acceptsGovOversight : FactStatus

@[legal_model] def governanceAndAccounting : LegalModel (GovernanceAccountingInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 12 "1",
        "慈善组织应当根据法律法规以及章程的规定，建立健全内部治理结构，明确决策、执行、监督等方面的职责权限，开展慈善活动。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 12 "2",
         "慈善组织应当执行国家统一的会计制度，依法进行会计核算，建立健全会计监督制度，并接受政府有关部门的监督管理。"⟩,
        .relatedProvision, "第12条第2款会计核算与监督义务。"⟩]
     methods := [.literal]
     conclusion := "第12条两款对慈善组织设定了内部治理权责分明与执行国家统一会计制度并接受政府监管的双重合规义务。"
     scopeNote := "全部六项治理与会计要件须同时满足。"
     externalFacts := ["内部治理、权责划分、会计制度执行、依法核算、会计监督及接受监管情况。"] },
   fun g => FactStatus.all [g.soundInternalStructure, g.clearDecisionExecutionSupervision,
     g.followsUnifiedAccounting, g.lawfulAccountingRecords,
     g.soundAccountingSupervision, g.acceptsGovOversight]⟩

theorem governance_accounting_iff (g : GovernanceAccountingInput) :
    (governanceAndAccounting.expected g = .established ↔
      g.soundInternalStructure = .established ∧ g.clearDecisionExecutionSupervision = .established ∧
      g.followsUnifiedAccounting = .established ∧ g.lawfulAccountingRecords = .established ∧
      g.soundAccountingSupervision = .established ∧ g.acceptsGovOversight = .established) ∧
    (governanceAndAccounting.expected g = .negated ↔
      g.soundInternalStructure = .negated ∨ g.clearDecisionExecutionSupervision = .negated ∨
      g.followsUnifiedAccounting = .negated ∨ g.lawfulAccountingRecords = .negated ∨
      g.soundAccountingSupervision = .negated ∨ g.acceptsGovOversight = .negated) := by
  constructor <;> simp [governanceAndAccounting, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 13 条年度工作报告和财务会计报告及其六项必备内容。 -/
@[legal_model, legal_non_action] inductive AnnualReportTopic where
  | fundraisingAndDonations
  | assetManagementAndUse
  | projectImplementation
  | fundraisingCost
  | staffCompensation
  | overseasCooperation
  deriving DecidableEq, Repr

@[legal_model] def annualReportTopics : LegalModel (List AnnualReportTopic) :=
  ⟨{ source := ⟨.fromFamily family .v2023 13 "1",
        "慈善组织应当每年向办理其登记的民政部门报送年度工作报告和财务会计报告。报告应当包括年度开展募捐和接受捐赠、慈善财产的管理使用、慈善项目实施、募捐成本、慈善组织工作人员工资福利以及与境外组织或者个人开展合作等情况。"⟩
     methods := [.literal]
     conclusion := "年度报告至少须覆盖六类法定事项（含 2023 年修正新增的募捐成本及境外合作情况）。"
     scopeNote := "条文以“等”字保留其他法定披露项，本枚举仅核对六项明列主题。" },
   [.fundraisingAndDonations, .assetManagementAndUse, .projectImplementation,
    .fundraisingCost, .staffCompensation, .overseasCooperation]⟩

@[legal_model] def annualReportTopicTerms : LegalModel.EnumerationMapping annualReportTopics where
  entries := [
    ("年度开展募捐和接受捐赠", [.fundraisingAndDonations]),
    ("慈善财产的管理使用", [.assetManagementAndUse]),
    ("慈善项目实施", [.projectImplementation]),
    ("募捐成本", [.fundraisingCost]),
    ("慈善组织工作人员工资福利", [.staffCompensation]),
    ("与境外组织或者个人开展合作", [.overseasCooperation])]

@[legal_model] def annualReportCompliance :
    LegalModel (FactStatus → FactStatus → (AnnualReportTopic → FactStatus) → FactStatus) :=
  ⟨{ source := annualReportTopics.reading.source
     methods := [.literal]
     conclusion := "慈善组织须每年向原登记民政部门同时报送年度工作报告与财务会计报告，且覆盖全部六项法定内容。"
     scopeNote := "向社会公开义务及公募组织审计要求另由第78条规制。"
     externalFacts := ["是否按年向原登记民政部门报送两份报告及六项内容是否齐全。"] },
   fun submittedWork submittedFinance topicPresent =>
     FactStatus.all (submittedWork :: submittedFinance :: annualReportTopics.expected.map topicPresent)⟩

theorem annual_report_compliance_iff (w f : FactStatus) (t : AnnualReportTopic → FactStatus) :
    (annualReportCompliance.expected w f t = .established ↔
      w = .established ∧ f = .established ∧ ∀ k : AnnualReportTopic, t k = .established) ∧
    (annualReportCompliance.expected w f t = .negated ↔
      w = .negated ∨ f = .negated ∨ ∃ k : AnnualReportTopic, t k = .negated) := by
  constructor
  · unfold annualReportCompliance
    rw [FactStatus.all_eq_established_iff]
    constructor
    · intro h
      refine ⟨h w (by simp), h f (by simp), fun k =>
        h (t k) (by simp; right; right; exact ⟨k, by cases k <;> decide, rfl⟩)⟩
    · intro ⟨hw, hf, hall⟩ s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hmem
      · exact hw
      · exact hf
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
        exact hall k
  · unfold annualReportCompliance
    rw [FactStatus.all_eq_negated_iff]
    constructor
    · intro ⟨s, hs, hneg⟩
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hmem
      · exact Or.inl hneg
      · exact Or.inr (Or.inl hneg)
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
        exact Or.inr (Or.inr ⟨k, hneg⟩)
    · intro h
      rcases h with hw | hf | ⟨k, hk⟩
      · exact ⟨w, by simp, hw⟩
      · exact ⟨f, by simp, hf⟩
      · exact ⟨t k, by simp; right; right; exact ⟨k, by cases k <;> decide, rfl⟩, hk⟩

/-- 第 14 条第 1 款：禁止利用关联关系损害三类法益。 -/
@[legal_model] def relatedPartyHarmBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 14 "1",
        "慈善组织的发起人、主要捐赠人以及管理人员，不得利用其关联关系损害慈善组织、受益人的利益和社会公共利益。"⟩
     methods := [.literal]
     conclusion := "发起人、主要捐赠人或管理人员利用关联关系损害慈善组织、受益人或社会公共利益任一法益的，构成违反第14条第1款。"
     scopeNote := "第14条第2款交易回避与公开由 Charity.Governance 另行建模；此处专核第1款实质损害禁令。"
     externalFacts := ["主体身份、利用关联关系行为、及对三类法益的损害事实。"] },
   fun coveredRole usedRelation harmedOrg harmedBeneficiary harmedPublic =>
     coveredRole.and (usedRelation.and (harmedOrg.or (harmedBeneficiary.or harmedPublic)))⟩

theorem related_party_harm_iff (r u o b p : FactStatus) :
    (relatedPartyHarmBan.expected r u o b p = .established ↔
      r = .established ∧ u = .established ∧
      (o = .established ∨ b = .established ∨ p = .established)) ∧
    (relatedPartyHarmBan.expected r u o b p = .negated ↔
      r = .negated ∨ u = .negated ∨
      (o = .negated ∧ b = .negated ∧ p = .negated)) := by
  constructor <;> simp only [relatedPartyHarmBan,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, factStatus_or_negated_iff]

/-- 第 15 条三项独立活动禁令。 -/
@[legal_model] structure Art15ViolationInput where
  harmsNationalSecurityOrPublicInterest : FactStatus
  acceptsUnlawfulOrImmoralDonationCondition : FactStatus
  imposesUnlawfulOrImmoralBeneficiaryCondition : FactStatus

@[legal_model] def charityActivityRedLines : LegalModel (Art15ViolationInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 15 "1",
        "慈善组织不得从事、资助危害国家安全和社会公共利益的活动，不得接受附加违反法律法规和违背社会公德条件的捐赠，不得对受益人附加违反法律法规和违背社会公德的条件。"⟩
     methods := [.literal]
     conclusion := "从事或资助危害国家安全及公共利益活动、接受非法/违背公德附条件捐赠、或对受益人附加非法/违背公德条件三者满足其一，即违反第15条。"
     scopeNote := "对应处罚分别见第117条（危害国家安全或公共利益直接吊销）与第109条第（三）项。"
     externalFacts := ["三类禁止行为各自是否发生。"] },
   fun v => v.harmsNationalSecurityOrPublicInterest.or
     (v.acceptsUnlawfulOrImmoralDonationCondition.or v.imposesUnlawfulOrImmoralBeneficiaryCondition)⟩

theorem art15_violation_iff (v : Art15ViolationInput) :
    (charityActivityRedLines.expected v = .established ↔
      v.harmsNationalSecurityOrPublicInterest = .established ∨
      v.acceptsUnlawfulOrImmoralDonationCondition = .established ∨
      v.imposesUnlawfulOrImmoralBeneficiaryCondition = .established) ∧
    (charityActivityRedLines.expected v = .negated ↔
      v.harmsNationalSecurityOrPublicInterest = .negated ∧
      v.acceptsUnlawfulOrImmoralDonationCondition = .negated ∧
      v.imposesUnlawfulOrImmoralBeneficiaryCondition = .negated) := by
  constructor <;> simp only [charityActivityRedLines,
    factStatus_or_established_iff, factStatus_or_negated_iff]

/-- 第 16 条负责人任职禁止四项情形、公历五年窗口与刑罚执行完毕前空档（多解释对照）。 -/
@[legal_model, legal_non_action] inductive OfficerDisqualGround where
  | lackingOrLimitedCivilCapacity
  | intentionalCrimeWithinFiveYears
  | revokedOrBannedOrgOfficerWithinFiveYears
  | otherStatutoryDisqualification
  deriving DecidableEq, Repr

@[legal_model] def officerDisqualGrounds : LegalModel (List OfficerDisqualGround) :=
  ⟨{ source := ⟨.fromFamily family .v2023 16 "1",
        "有下列情形之一的，不得担任慈善组织的负责人："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 16 "1.1", "（一）无民事行为能力或者限制民事行为能力的；"⟩, .relatedProvision, "第1项行为能力限制。"⟩,
       ⟨⟨.fromFamily family .v2023 16 "1.2", "（二）因故意犯罪被判处刑罚，自刑罚执行完毕之日起未逾五年的；"⟩, .relatedProvision, "第2项故意犯罪禁任五年。"⟩,
       ⟨⟨.fromFamily family .v2023 16 "1.3", "（三）在被吊销登记证书或者被取缔的组织担任负责人，自该组织被吊销登记证书或者被取缔之日起未逾五年的；"⟩, .relatedProvision, "第3项原被吊销/取缔组织负责人禁任五年。"⟩,
       ⟨⟨.fromFamily family .v2023 16 "1.4", "（四）法律、行政法规规定的其他情形。"⟩, .relatedProvision, "第4项其他法定禁任兜底。"⟩]
     methods := [.literal]
     conclusion := "第16条列举四类负责人任职禁止事由，第二、三项以公历五年计期。"
     scopeNote := "采用 TimePeriod.computePeriodEnd 计算五年公历届满日，拒绝固定 1825 日近似。" },
   [.lackingOrLimitedCivilCapacity, .intentionalCrimeWithinFiveYears,
    .revokedOrBannedOrgOfficerWithinFiveYears, .otherStatutoryDisqualification]⟩

@[legal_model] def officerDisqualTerms : LegalModel.EnumerationMapping officerDisqualGrounds where
  entries := [
    ("无民事行为能力或者限制民事行为能力", [.lackingOrLimitedCivilCapacity]),
    ("因故意犯罪被判处刑罚", [.intentionalCrimeWithinFiveYears]),
    ("被吊销登记证书或者被取缔的组织担任负责人", [.revokedOrBannedOrgOfficerWithinFiveYears]),
    ("法律、行政法规规定的其他情形", [.otherStatutoryDisqualification])]

@[legal_auxiliary "公历日期是否落入起算日起五年内（含第五年对应届满日），无效日期失败关闭"]
private def withinFiveCalendarYears (startDay checkDay : Ymd) : Option Bool :=
  if !checkDay.valid then none
  else
    match computePeriodEnd startDay (.years 5) .excludeStartDay .noRollover (fun _ => .unknown) with
    | .unknown _ => none
    | .determined endDay =>
      if checkDay.lt startDay then none
      else some (checkDay.le endDay)

@[legal_model] structure OfficerCalendarCase where
  lacksFullCapacity : Bool
  convictedIntentionalCrime : Bool
  stillServingOrProbation : Bool
  punishmentCompletionDay : Option Ymd
  formerRevokedOrgOfficer : Bool
  orgRevocationDay : Option Ymd
  otherStatutoryBar : Bool
  checkDay : Ymd

@[legal_model] structure OfficerDisqualReadings where
  literal : Option Bool
  purposive : Option Bool

/-- 第 16 条第（二）项并列多解释模型：同时刻画严格文义口径（尚在服刑或缓刑考验期未触发“执行完毕后五年内”）
与目的/体系解释口径（服刑与缓刑考验期举轻以明重亦应禁任）。 -/
@[legal_model] def officerDisqualReadings : LegalModel (OfficerCalendarCase → OfficerDisqualReadings) :=
  ⟨{ source := officerDisqualGrounds.reading.source
     supporting := officerDisqualGrounds.reading.supporting
     methods := [.literal, .purposive, .systematic]
     conclusion := "并列提供第16条第（二）项两种口径：严格文义以刑罚执行完毕起算五年公历期，服刑或缓刑考验期字面未命中；目的与体系口径举轻以明重将服刑及缓刑考验期纳入禁任。"
     scopeNote := "两分支并列进入多解释对照（关联复核线索 0eeff64a2626），不据此推定实务允许服刑人员任职。"
     assumptions := ["五年期间按公历周年由 TimePeriod.computePeriodEnd 计算（闰年自动为 1826 或 1827 日，含届满当日）。"]
     externalFacts := ["行为能力、故意犯罪判决及执行状态、执行完毕日、原组织被吊销/取缔日及其他法定禁任情形。"] },
   let evalLiteral : OfficerCalendarCase → Option Bool := fun c =>
     if !c.checkDay.valid then none
     else if c.lacksFullCapacity || c.otherStatutoryBar then some true
     else
       let crimeBar : Option Bool :=
         if !c.convictedIntentionalCrime then some false
         else if c.stillServingOrProbation then some false
         else match c.punishmentCompletionDay with
           | none => none
           | some sd => withinFiveCalendarYears sd c.checkDay
       let revBar : Option Bool :=
         if !c.formerRevokedOrgOfficer then some false
         else match c.orgRevocationDay with
           | none => none
           | some sd => withinFiveCalendarYears sd c.checkDay
       match crimeBar, revBar with
       | some true, _ | _, some true => some true
       | some false, some false => some false
       | _, _ => none
   let evalPurposive : OfficerCalendarCase → Option Bool := fun c =>
     if !c.checkDay.valid then none
     else if c.lacksFullCapacity || c.otherStatutoryBar then some true
     else if c.convictedIntentionalCrime && c.stillServingOrProbation then some true
     else evalLiteral c
   fun c => ⟨evalLiteral c, evalPurposive c⟩⟩

@[legal_model] structure Art16CandidateSet where
  branches : List (Candidate OfficerCalendarCase)

@[legal_model] def art16Candidates : LegalModel Art16CandidateSet :=
  ⟨{ source := officerDisqualGrounds.reading.source
     supporting := officerDisqualGrounds.reading.supporting
     methods := [.literal, .purposive]
     conclusion := "并列登记第16条第（二）项关于服刑/缓刑期的字面文义与目的扩张两种候选解释。"
     scopeNote := "两分支均标记为 admissibleOpen，待法学复核或有权解释明确。" },
   ⟨[ { id := "charity-art16-literal"
        provisionId := "cn_06_024#art16p1.2"
        methods := [.literal]
        basis := ⟨.statutoryText, "中华人民共和国慈善法（2023修正）第16条第1款第2项", "", some 20240905, none, "严格依“自刑罚执行完毕之日起未逾五年”文义。"⟩
        status := .admissibleOpen
        applies := fun c => c.checkDay.valid = true
        holds := fun c => (officerDisqualReadings.expected c).literal = some true },
      { id := "charity-art16-purposive"
        provisionId := "cn_06_024#art16p1.2"
        methods := [.purposive, .systematic]
        basis := ⟨.doctrinalOpinion, "第16条第1款第2项举轻以明重目的解释", "", some 20240905, none, "将服刑期及缓刑考验期纳入禁任期间。"⟩
        status := .admissibleOpen
        applies := fun c => c.checkDay.valid = true
        holds := fun c => (officerDisqualReadings.expected c).purposive = some true } ]⟩⟩

/-- 证成第 16 条第（二）项在缓刑考验期内的跨解释分歧（`DisagreeOn`）及闰年公历五年精确边界。 -/
theorem art16_probation_divergence_and_leap_calendar :
    DisagreeOn (fun c : OfficerCalendarCase => c.checkDay.valid = true)
      (fun c => (officerDisqualReadings.expected c).literal = some true)
      (fun c => (officerDisqualReadings.expected c).purposive = some true) ∧
    ((officerDisqualReadings.expected ⟨false, true, false, some ⟨2021, 3, 1⟩, false, none, false, ⟨2026, 3, 1⟩⟩).literal = some true) ∧
    ((officerDisqualReadings.expected ⟨false, true, false, some ⟨2021, 3, 1⟩, false, none, false, ⟨2026, 3, 2⟩⟩).literal = some false) := by
  refine ⟨?_, by decide, by decide⟩
  refine ⟨⟨false, true, true, none, false, none, false, ⟨2025, 6, 1⟩⟩, by decide, ?_⟩
  right
  exact ⟨by decide, by decide⟩

/-- 第 17 条慈善组织应当终止的五项法定情形（含连续二年未从事慈善活动的公历周年判定）。 -/
@[legal_model, legal_non_action] inductive TerminationGround where
  | charterGround
  | divisionOrMerger
  | twoConsecutiveYearsInactive
  | registrationRevokedOrCancelled
  | otherStatutoryGround
  deriving DecidableEq, Repr

@[legal_model] def terminationGrounds : LegalModel (List TerminationGround) :=
  ⟨{ source := ⟨.fromFamily family .v2023 17 "1",
        "慈善组织有下列情形之一的，应当终止："⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 17 "1.1", "（一）出现章程规定的终止情形的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨.fromFamily family .v2023 17 "1.2", "（二）因分立、合并需要终止的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨.fromFamily family .v2023 17 "1.3", "（三）连续二年未从事慈善活动的；"⟩, .relatedProvision, "第3项连续二年未开展慈善活动。"⟩,
       ⟨⟨.fromFamily family .v2023 17 "1.4", "（四）依法被撤销登记或者吊销登记证书的；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨.fromFamily family .v2023 17 "1.5", "（五）法律、行政法规规定应当终止的其他情形。"⟩, .relatedProvision, "第5项。"⟩]
     methods := [.literal]
     conclusion := "五项终止事由任一成立即触发应当终止义务；其中第三项“连续二年”按精确公历二年计算。"
     scopeNote := "采用 TimePeriod.computePeriodEnd 计算公历二年界点，不以固定 730 日近似。" },
   [.charterGround, .divisionOrMerger, .twoConsecutiveYearsInactive,
    .registrationRevokedOrCancelled, .otherStatutoryGround]⟩

@[legal_model] def terminationGroundTerms : LegalModel.EnumerationMapping terminationGrounds where
  entries := [
    ("出现章程规定的终止情形的", [.charterGround]),
    ("因分立、合并需要终止的", [.divisionOrMerger]),
    ("连续二年未从事慈善活动的", [.twoConsecutiveYearsInactive]),
    ("依法被撤销登记或者吊销登记证书的", [.registrationRevokedOrCancelled]),
    ("法律、行政法规规定应当终止的其他情形", [.otherStatutoryGround])]

@[legal_model] structure TerminationCalendarInput where
  charterGround : Bool
  divisionOrMerger : Bool
  lastActivityDay : Option Ymd
  assessmentDay : Ymd
  registrationRevokedOrCancelled : Bool
  otherStatutoryGround : Bool

@[legal_model] def mandatoryTermination : LegalModel (TerminationCalendarInput → Option Bool) :=
  ⟨{ source := terminationGrounds.reading.source
     supporting := terminationGrounds.reading.supporting
     methods := [.literal]
     conclusion := "其他四项任一成立即须终止；否则若评估日不早于最后一次慈善活动日起满两个公历年（含闰年 731 日情形），亦触发第（三）项应当终止。"
     scopeNote := "日期非法或时间倒挂时返回 none（失败关闭）。"
     assumptions := ["连续二年以最后一次有记录的慈善活动日起算，用 PeriodSpec.years 2 计算届满日。"]
     externalFacts := ["章程终止事由、分立合并、最后一次慈善活动日、撤销/吊销登记状态及其他法定终止事由。"] },
   fun x =>
     if !x.assessmentDay.valid then none
     else if x.charterGround || x.divisionOrMerger || x.registrationRevokedOrCancelled || x.otherStatutoryGround then
       some true
     else match x.lastActivityDay with
       | none => none
       | some lastDay =>
         if !lastDay.valid || x.assessmentDay.lt lastDay then none
         else match computePeriodEnd lastDay (.years 2) .excludeStartDay .noRollover (fun _ => .unknown) with
           | .unknown _ => none
           | .determined twoYearEnd => some (twoYearEnd.le x.assessmentDay)⟩

/-- 闰年精确见证：2023-03-01 至 2025-02-28 共 730 日仍未满两个公历年（不触发终止），2025-03-01（第 731 日）方满二年。 -/
theorem art17_two_year_leap_calendar_boundary :
    mandatoryTermination.expected ⟨false, false, some ⟨2023, 3, 1⟩, ⟨2025, 2, 28⟩, false, false⟩ = some false ∧
    mandatoryTermination.expected ⟨false, false, some ⟨2023, 3, 1⟩, ⟨2025, 3, 1⟩, false, false⟩ = some true ∧
    (Ymd.toOrdinal ⟨2025, 2, 28⟩ - Ymd.toOrdinal ⟨2023, 3, 1⟩ = 730) ∧
    (Ymd.toOrdinal ⟨2025, 3, 1⟩ - Ymd.toOrdinal ⟨2023, 3, 1⟩ = 731) := by
  decide

/-- 第 18 条全流程清算规则与复核线索 `e7129b60f5b0`（第 3 款无合格受让慈善组织时的处置死锁）。 -/
@[legal_model] structure LiquidationLifecycleInput where
  terminationTriggered : FactStatus
  decisionBodyFormedGroup : FactStatus
  daysToFormGroup : Option Nat
  groupPerformsDuty : FactStatus
  liquidationFinished : FactStatus
  deregisteredAtMca : FactStatus
  mcaAnnouncedDeregistration : FactStatus

@[legal_model] structure LiquidationLifecycleOutcome where
  mustLiquidate : FactStatus
  timelyGroupFormation : FactStatus
  mcaMayApplyCourtLiquidation : FactStatus
  deregistrationComplete : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def liquidationLifecycle :
    LegalModel (LiquidationLifecycleInput → LiquidationLifecycleOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 18 "2",
        "慈善组织的决策机构应当在本法第十七条规定的终止情形出现之日起三十日内成立清算组进行清算，并向社会公告。不成立清算组或者清算组不履行职责的，办理其登记的民政部门可以申请人民法院指定有关人员组成清算组进行清算。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 18 "1", "慈善组织终止，应当进行清算。"⟩, .relatedProvision, "第1款清算义务。"⟩,
       ⟨⟨.fromFamily family .v2023 18 "4", "慈善组织清算结束后，应当向办理其登记的民政部门办理注销登记，并由民政部门向社会公告。"⟩, .relatedProvision, "第4款注销登记与公告。"⟩]
     methods := [.literal, .systematic]
     conclusion := "终止后须于 30 日内成立清算组并公告；逾期不成立或清算组不履职时，原登记民政部门可申请法院指定清算组；清算结束后须注销登记并由民政部门公告。"
     scopeNote := "第18条第3款剩余财产受让规则另见下文空集合死锁模型与 Charity.Governance。"
     externalFacts := ["终止事由出现、成立清算组日数、履职情况、清算完结、注销登记及公告状态。"] },
   fun x =>
     let timely := x.terminationTriggered.and (x.decisionBodyFormedGroup.and (match x.daysToFormGroup with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 30))))
     let overdue : FactStatus := match x.daysToFormGroup with
       | none => .undetermined
       | some d => .ofBool (decide (30 < d))
     let courtFallback := x.terminationTriggered.and
       (x.decisionBodyFormedGroup.not.or (overdue.or x.groupPerformsDuty.not))
     let dereg := x.liquidationFinished.and (x.deregisteredAtMca.and x.mcaAnnouncedDeregistration)
     ⟨x.terminationTriggered, timely, courtFallback, dereg⟩⟩

theorem liquidation_30day_and_court_fallback (d : Nat) :
    ((liquidationLifecycle.expected ⟨.established, .established, some d, .established, .negated, .negated, .negated⟩).timelyGroupFormation = .established ↔ d ≤ 30) ∧
    ((liquidationLifecycle.expected ⟨.established, .established, some d, .established, .negated, .negated, .negated⟩).timelyGroupFormation = .negated ↔ 30 < d) ∧
    ((liquidationLifecycle.expected ⟨.established, .established, some d, .established, .negated, .negated, .negated⟩).mcaMayApplyCourtLiquidation = .established ↔ 30 < d) ∧
    ((liquidationLifecycle.expected ⟨.established, .established, some d, .established, .negated, .negated, .negated⟩).mcaMayApplyCourtLiquidation = .negated ↔ d ≤ 30) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : d ≤ 30 <;> simp [liquidationLifecycle, h, FactStatus.ofBool] <;> decide
  · by_cases h : d ≤ 30
    · have hnot : ¬ 30 < d := by omega
      simp [liquidationLifecycle, h, hnot, FactStatus.ofBool]; decide
    · have hgt : 30 < d := by omega
      simp [liquidationLifecycle, h, hgt, FactStatus.ofBool]; decide
  · by_cases h : 30 < d <;> simp [liquidationLifecycle, h, FactStatus.ofBool] <;> decide
  · by_cases h : 30 < d
    · have hnot : ¬ d ≤ 30 := by omega
      simp [liquidationLifecycle, h, hnot, FactStatus.ofBool]; decide
    · have hle : d ≤ 30 := by omega
      simp [liquidationLifecycle, h, hle, FactStatus.ofBool]; decide

/-- 复核线索 `e7129b60f5b0`：第 18 条第 3 款字面要求清算后剩余财产“转给宗旨相同或者相近的慈善组织”；
当合格受让慈善组织集合为空（`eligibleRecipientCount = 0`）且仍有正额剩余财产（`remainingFen > 0`）时，
无论章程是否规定，条文字面均不存在可落地的法定处置出口。 -/
@[legal_model] structure LiquidationRemainderState where
  remainingFen : Nat
  eligibleRecipientCount : Nat
  charterSpecifiesRecipient : Bool
  mcaSupervisesTransfer : Bool
  mcaAnnounced : Bool

@[legal_model] def art18LiteralTransferExecutable :
    LegalModel (LiquidationRemainderState → Bool) :=
  ⟨{ source := ⟨.fromFamily family .v2023 18 "3",
        "慈善组织清算后的剩余财产，应当按照慈善组织章程的规定转给宗旨相同或者相近的慈善组织；章程未规定的，由办理其登记的民政部门主持转给宗旨相同或者相近的慈善组织，并向社会公告。"⟩
     methods := [.literal]
     conclusion := "按第18条第3款字面文本，存在剩余财产时，无论走章程路径还是民政部门主持路径，均必须存在至少一个宗旨相同或相近的合格受让慈善组织。"
     scopeNote := "仅刻画慈善法第18条第3款单条字面穷尽分支遗漏（复核线索 e7129b60f5b0，待法学复核），不否定实务中可援引民法典第95条近似原则或其他配套规则作体系补全。"
     externalFacts := ["清算后剩余财产金额（分）、客观存在的宗旨相同或相近合格慈善组织数量、章程是否规定及民政部门主持公告状态。"] },
   fun s =>
     if s.remainingFen == 0 then true
     else if s.eligibleRecipientCount == 0 then false
     else if s.charterSpecifiesRecipient then true
     else s.mcaSupervisesTransfer && s.mcaAnnounced⟩

/-- 体系补全对照模型（`民法典` 第 95 条近似公益目标兜底）：无相同或相近慈善组织时，经主管机关批准转用于其他公益目的或转归国家用于公益事业。 -/
@[legal_model] def art18CyPresFallbackExecutable :
    LegalModel (LiquidationRemainderState → Bool → Bool) :=
  ⟨{ source := art18LiteralTransferExecutable.reading.source
     supporting := [
       ⟨⟨⟨.registered "cn_03_001", "2021-01-01", 95, "1"⟩,
         "为公益目的成立的非营利法人终止时，不得向出资人、设立人或者会员分配剩余财产。剩余财产应当按照法人章程的规定或者权力机构的决议用于公益目的；无法按照法人章程的规定或者权力机构的决议处理的，由主管机关主持转给宗旨相同或者相近的法人，并向社会公告。"⟩,
        .companionNorm, "《民法典》第95条亦以宗旨相同或相近法人为转给目标，均未在法条字面规定空集合终极兜底；本对照函数引入经审批转用于一般公益目的作为修法/解释补丁对照。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "补充空集合终极兜底路径（主管机关核准转用于一般公益目的并公告）后，在无相同或相近慈善组织时清算处置可闭环完成。"
     scopeNote := "属修法/解释对照模型，非现行法条明文。" },
   fun s generalPublicWelfareApproved =>
     if art18LiteralTransferExecutable.expected s then true
     else generalPublicWelfareApproved && s.mcaSupervisesTransfer && s.mcaAnnounced⟩

/-- 全称反例定理（复核线索 `e7129b60f5b0`）：只要存在正额剩余财产（`remainingFen > 0`）且合格受让慈善组织集合为空，
无论章程是否规定、民政部门是否主持或公告，第 18 条第 3 款字面模型恒返回 `false`（处置死锁）；而补充一般公益兜底后存在闭环出口。 -/
theorem art18_empty_recipient_deadlock (rem : Nat) (hPos : 0 < rem)
    (charter sup ann : Bool) :
    art18LiteralTransferExecutable.expected ⟨rem, 0, charter, sup, ann⟩ = false ∧
    art18CyPresFallbackExecutable.expected ⟨rem, 0, false, true, true⟩ true = true := by
  have hne : rem ≠ 0 := by omega
  simp [art18LiteralTransferExecutable, art18CyPresFallbackExecutable, hne]

/-- 第 19 条慈善行业组织四项法定职责。 -/
@[legal_model] structure IndustryAssocInput where
  lawfullyEstablished : FactStatus
  reflectsIndustryDemands : FactStatus
  promotesExchange : FactStatus
  enhancesCredibility : FactStatus
  promotesCharityDevelopment : FactStatus

@[legal_model] def industryAssociationDuties : LegalModel (IndustryAssocInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 19 "2",
        "慈善行业组织应当反映行业诉求，推动行业交流，提高慈善行业公信力，促进慈善事业发展。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 19 "1", "慈善组织依法成立行业组织。"⟩,
        .relatedProvision, "第1款依法成立行业组织。"⟩]
     methods := [.literal]
     conclusion := "依法成立的慈善行业组织应当履行反映行业诉求、推动行业交流、提高行业公信力、促进事业发展四项法定职责。"
     scopeNote := "自律规范义务另见第107条。"
     externalFacts := ["依法成立状态及四项行业职责履行情况。"] },
   fun x => FactStatus.all [x.lawfullyEstablished, x.reflectsIndustryDemands,
     x.promotesExchange, x.enhancesCredibility, x.promotesCharityDevelopment]⟩

theorem industry_assoc_duties_iff (x : IndustryAssocInput) :
    (industryAssociationDuties.expected x = .established ↔
      x.lawfullyEstablished = .established ∧ x.reflectsIndustryDemands = .established ∧
      x.promotesExchange = .established ∧ x.enhancesCredibility = .established ∧
      x.promotesCharityDevelopment = .established) ∧
    (industryAssociationDuties.expected x = .negated ↔
      x.lawfullyEstablished = .negated ∨ x.reflectsIndustryDemands = .negated ∨
      x.promotesExchange = .negated ∨ x.enhancesCredibility = .negated ∨
      x.promotesCharityDevelopment = .negated) := by
  constructor <;> simp [industryAssociationDuties, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 20 条国务院立法授权（慈善组织组织形式与登记管理具体办法专属国务院制定）。 -/
@[legal_model] def stateCouncilOrgRulemaking :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 20 "1",
        "慈善组织的组织形式、登记管理的具体办法由国务院制定。"⟩
     methods := [.literal]
     conclusion := "仅当制定主体为国务院且规范对象为慈善组织组织形式或登记管理具体办法时，落入第20条法定专属授权。"
     scopeNote := "地方政府或单一部委无权取代国务院行使第20条整项授权。"
     externalFacts := ["规范制定机关是否为国务院、事项是否属慈善组织组织形式与登记管理具体办法。"] },
   fun isStateCouncil isTargetMatter => isStateCouncil.and isTargetMatter⟩

theorem state_council_rulemaking_iff (sc tm : FactStatus) :
    (stateCouncilOrgRulemaking.expected sc tm = .established ↔
      sc = .established ∧ tm = .established) ∧
    (stateCouncilOrgRulemaking.expected sc tm = .negated ↔
      sc = .negated ∨ tm = .negated) :=
  ⟨FactStatus.and_eq_established_iff sc tm, FactStatus.and_eq_negated_iff sc tm⟩

-- 纯内核回归验证
example : chinaCharityDay.expected ⟨2026, 9, 5⟩ = some true ∧
    chinaCharityDay.expected ⟨2026, 9, 6⟩ = some false ∧
    chinaCharityDay.expected ⟨2026, 2, 30⟩ = none := by decide

example : art18LiteralTransferExecutable.expected ⟨100000000, 0, false, true, true⟩ = false ∧
    art18LiteralTransferExecutable.expected ⟨100000000, 1, false, true, true⟩ = true ∧
    art18LiteralTransferExecutable.expected ⟨0, 0, false, false, false⟩ = true := by decide

end CnLaw.Semantics.Social.CharityLaw.GeneralScope
