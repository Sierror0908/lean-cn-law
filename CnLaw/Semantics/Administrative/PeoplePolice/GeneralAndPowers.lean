import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国人民警察法》第一章总则与第二章职权（第1、3–8、10–12、14–18条）

本模块对应《中华人民共和国人民警察法》（`cn_04_023`，1995 年 2 月 28 日第八届全国人民代表大会常务委员会
第十二次会议通过，2012 年 10 月 26 日第十一届全国人民代表大会常务委员会第二十九次会议修正，
修正决定自 2013 年 1 月 1 日起施行；版本号 `2013-01-01`），在不修改既有 `Appointment.lean` 与 `Powers.lean`
的前提下，补齐第一章总则与第二章职权中全部 15 条尚未建模的条文：
- 第一章总则：第 1 条（立法目的与宪法依据）、第 3 条（群众路线与人民监督义务）、第 4 条（宪法法律准则与五项执纪要求）、第 5 条（依法执行职务受法律保护）；
- 第二章职权：第 6 条（公安机关人民警察十四项职责及兜底外部授权约束）、第 7 条（行政强制措施与行政处罚）、第 8 条（严重危害治安或威胁公共安全现场处置）、第 10 条（紧急暴力情形使用武器）、第 11 条（制止严重违法犯罪使用警械）、第 12 条（刑事侦查强制措施）、第 14 条（精神病人保护性约束与县级以上批准送医监护及通知监护人）、第 15 条（县级以上公安机关交通管制两层授权）、第 16 条（侦查犯罪严格审批技术侦察）、第 17 条（现场管制双批准与拒不服从者驱散/带离/立即拘留）、第 18 条（其余五类人民警察职权转致）。

## 建模口径与跨条文边界（反隐藏冲突）
- **三值认识状态**：全部外部事实前提统一使用 `CnLaw.Organization.FactStatus`，未核实事实保留 `.undetermined`，绝不静默折叠为 `.negated` 或 `.established`。
- **第 10 条（使用武器）与第 11 条（使用警械）门槛分离**：第 10 条要求“拒捕、暴乱、越狱、抢夺枪支或者其他暴力行为的紧急情况”，而第 11 条要求“制止严重违法犯罪活动的需要”；非暴力严重违法犯罪场景可满足第 11 条警械门槛但不满足第 10 条武器门槛（`art10_vs_art11_nonviolent_asymmetry`）。
- **第 15 条（交通管制）与第 17 条（现场管制）审批层级差异**：第 15 条由县级以上人民政府公安机关自行决定；第 17 条实行现场管制须同时经“上级公安机关”与“同级人民政府”双重批准，且现场强行带离或立即拘留仅针对“拒不服从的人员”（`art15_vs_art17_approval_asymmetry`）。
- **第 18 条历史文本边界**：2012 年修正文本第 18 条仍保留“劳动教养管理机关的人民警察”（劳动教养制度已由 2013 年 12 月 28 日全国人大常委会决定废止）；本模块忠实按现行文本建模五类分支，并证明第 6–17 条明文限归公安机关及其人民警察，不自动扩及第 18 条各分支。
- **开放兜底不自扩权**：第 6 条第（十四）项“法律、法规规定的其他职责”、第 10 条“其他暴力行为的紧急情况”及第 12 条“其他强制措施”均须独立核实外部法律依据或暴力紧急事实，不因兜底措辞自动赋权。
-/

namespace CnLaw.Semantics.Administrative.PeoplePolice.GeneralAndPowers
open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

@[legal_auxiliary "三值合取确证展开引理"]
private theorem fs_and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取确证展开引理"]
private theorem fs_or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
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

@[legal_auxiliary "三值析取列表求值，无元素时为否定"]
private def fsAny (xs : List FactStatus) : FactStatus :=
  xs.foldr FactStatus.or .negated

@[legal_auxiliary "三值析取列表确证展开引理"]
private theorem fsAny_est (xs : List FactStatus) :
    fsAny xs = .established ↔ FactStatus.established ∈ xs := by
  induction xs with
  | nil => simp [fsAny]
  | cons a tl ih =>
    simp only [fsAny, List.foldr, fs_or_est, List.mem_cons] at ih ⊢
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

@[legal_auxiliary "三值析取否定展开引理"]
private theorem fs_or_neg (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取列表否定展开引理"]
private theorem fsAny_neg (xs : List FactStatus) :
    fsAny xs = .negated ↔ ∀ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [fsAny]
  | cons a tl ih =>
    simp only [fsAny, List.foldr, fs_or_neg, List.mem_cons] at ih ⊢
    constructor
    · intro ⟨ha, htl⟩ x hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih.mp htl x hx
    · intro hall
      exact ⟨hall a (Or.inl rfl), ih.mpr (fun x hx => hall x (Or.inr hx))⟩

/-! ## 第一条：立法目的与宪法依据 -/

/-- 第 1 条列举的五组立法目的。 -/
@[legal_model, legal_non_action] inductive LegislativePurpose where
  | nationalSecurityAndOrder   -- 维护国家安全和社会治安秩序
  | protectCitizenRights       -- 保护公民的合法权益
  | buildAndImproveForce       -- 加强人民警察的队伍建设，从严治警，提高人民警察的素质
  | guaranteeLawfulAuthority   -- 保障人民警察依法行使职权
  | supportReformModernization -- 保障改革开放和社会主义现代化建设的顺利进行
  deriving DecidableEq, Repr

@[legal_model] def art1Purposes : LegalModel (List LegislativePurpose) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 1) "1" "为了维护国家安全和社会治安秩序，保护公民的合法权益，加强人民警察的队伍建设，从严治警，提高人民警察的素质，保障人民警察依法行使职权，保障改革开放和社会主义现代化建设的顺利进行，根据宪法，制定本法。")
    "第 1 条明列五组立法目的并以宪法为制定依据。"
    "仅刻画第 1 条立法目的范围，不直接创设具体执法强制权。"
    [.nationalSecurityAndOrder, .protectCitizenRights, .buildAndImproveForce,
     .guaranteeLawfulAuthority, .supportReformModernization]

@[legal_model] def art1PurposeTerms : EnumerationMapping art1Purposes :=
  art1Purposes.mapAtoms
    [("维护国家安全和社会治安秩序", .nationalSecurityAndOrder),
     ("保护公民的合法权益", .protectCitizenRights),
     ("加强人民警察的队伍建设，从严治警，提高人民警察的素质", .buildAndImproveForce),
     ("保障人民警察依法行使职权", .guaranteeLawfulAuthority),
     ("保障改革开放和社会主义现代化建设的顺利进行", .supportReformModernization)]

/-- 第 1 条立法目的与合宪性审查输入。 -/
@[legal_model] structure Art1ComplianceCase where
  constitutionalBasis : FactStatus
  servesSelectedPurpose : LegislativePurpose → FactStatus

/-- 第 1 条合宪与立法目的对齐判断：须符合宪法依据且至少服务于一项明列立法目的。 -/
@[legal_model] def art1PurposeAlignment : LegalModel (Art1ComplianceCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 1) "1" "为了维护国家安全和社会治安秩序，保护公民的合法权益，加强人民警察的队伍建设，从严治警，提高人民警察的素质，保障人民警察依法行使职权，保障改革开放和社会主义现代化建设的顺利进行，根据宪法，制定本法。")
    "配套规范或执法制度须同时具备合宪依据并至少服务于第 1 条明列目的之一。"
    "仅作立法目的与合宪性框架检验，不替代各章具体实体与程序要件。"
    (fun c =>
      c.constitutionalBasis.and (fsAny (art1Purposes.expected.map c.servesSelectedPurpose)))
    (externalFacts := ["是否符合宪法依据及是否服务于各项法定立法目的。"])

/-- 第 1 条充要与否定保真定理：确证符合第 1 条宗旨当且仅当合宪依据确证且至少一项法定目的确证；明确否定当且仅当合宪依据否定或全部五组目的均否定。 -/
theorem art1_purpose_alignment_iff (c : Art1ComplianceCase) :
    (art1PurposeAlignment.expected c = .established ↔
      c.constitutionalBasis = .established ∧
      ∃ p ∈ art1Purposes.expected, c.servesSelectedPurpose p = .established) ∧
    (art1PurposeAlignment.expected c = .negated ↔
      c.constitutionalBasis = .negated ∨
      ∀ p ∈ art1Purposes.expected, c.servesSelectedPurpose p = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art1PurposeAlignment, LegalModel.literal, fs_and_est, fsAny_est]
  · simp [art1PurposeAlignment, LegalModel.literal, fs_and_neg, fsAny_neg]

/-! ## 第三条：群众路线与人民监督义务 -/

/-- 第 3 条六项并列群众工作与接受人民监督义务的核验输入。 -/
@[legal_model] structure PublicSupportCase where
  reliesOnPeopleSupport : FactStatus
  maintainsCloseTies : FactStatus
  listensToOpinions : FactStatus
  acceptsPublicSupervision : FactStatus
  safeguardsPeopleInterests : FactStatus
  servesPeopleWholeheartedly : FactStatus

/-- 第 3 条全项履职核验模型。 -/
@[legal_model] def art3PublicSupportDuty : LegalModel (PublicSupportCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 3) "1" "人民警察必须依靠人民的支持，保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，维护人民的利益，全心全意为人民服务。")
    "第 3 条规定的六项群众工作与人民监督义务为并列必履义务，任一项明确违背即否定整体合规。"
    "仅核对第 3 条六项原则性义务的满足状态，不直接推定具体处分种类。"
    (fun c =>
      FactStatus.all
        [c.reliesOnPeopleSupport, c.maintainsCloseTies, c.listensToOpinions,
         c.acceptsPublicSupervision, c.safeguardsPeopleInterests, c.servesPeopleWholeheartedly])
    (externalFacts := ["六项群众工作与接受人民监督义务的履行事实。"])

/-- 第 3 条充要与否定保真定理：六项义务须全部确证方为整体合规，任一否定即整体否定，其余缺证保持未定。 -/
theorem art3_public_support_iff (c : PublicSupportCase) :
    (art3PublicSupportDuty.expected c = .established ↔
      c.reliesOnPeopleSupport = .established ∧ c.maintainsCloseTies = .established ∧
      c.listensToOpinions = .established ∧ c.acceptsPublicSupervision = .established ∧
      c.safeguardsPeopleInterests = .established ∧ c.servesPeopleWholeheartedly = .established) ∧
    (art3PublicSupportDuty.expected c = .negated ↔
      c.reliesOnPeopleSupport = .negated ∨ c.maintainsCloseTies = .negated ∨
      c.listensToOpinions = .negated ∨ c.acceptsPublicSupervision = .negated ∨
      c.safeguardsPeopleInterests = .negated ∨ c.servesPeopleWholeheartedly = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art3PublicSupportDuty, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art3PublicSupportDuty, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 3 条单项违背即否定：拒不接受人民监督直接导致第 3 条义务否定。 -/
theorem art3_reject_supervision_negates (c : PublicSupportCase)
    (h : c.acceptsPublicSupervision = .negated) :
    art3PublicSupportDuty.expected c = .negated := by
  simp [art3PublicSupportDuty, LegalModel.literal, FactStatus.all, fs_and_neg, h]

/-! ## 第四条：活动准则与五项执纪要求 -/

/-- 第 4 条活动准则与五项并列执纪要求的核验输入。 -/
@[legal_model] structure ConductStandardCase where
  followsConstitutionAndLaw : FactStatus
  faithfulToDuty : FactStatus
  honestAndClean : FactStatus
  strictDiscipline : FactStatus
  obeysOrders : FactStatus
  strictLawEnforcement : FactStatus

/-- 第 4 条执纪合规模型。 -/
@[legal_model] def art4ConductStandard : LegalModel (ConductStandardCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 4) "1" "人民警察必须以宪法和法律为活动准则，忠于职守，清正廉洁，纪律严明，服从命令，严格执法。")
    "人民警察活动准则与忠于职守、清正廉洁、纪律严明、服从命令、严格执法六项要求须并列满足。"
    "仅刻画第 4 条一般执纪标准；服从命令义务与第 32 条意见保留、第 33 条拒绝越权指令的衔接由对应条款专条确定。"
    (fun c =>
      FactStatus.all
        [c.followsConstitutionAndLaw, c.faithfulToDuty, c.honestAndClean,
         c.strictDiscipline, c.obeysOrders, c.strictLawEnforcement])
    (externalFacts := ["是否遵守宪法法律及五项执纪要求之客观事实。"])

/-- 第 4 条充要与否定保真定理。 -/
theorem art4_conduct_standard_iff (c : ConductStandardCase) :
    (art4ConductStandard.expected c = .established ↔
      c.followsConstitutionAndLaw = .established ∧ c.faithfulToDuty = .established ∧
      c.honestAndClean = .established ∧ c.strictDiscipline = .established ∧
      c.obeysOrders = .established ∧ c.strictLawEnforcement = .established) ∧
    (art4ConductStandard.expected c = .negated ↔
      c.followsConstitutionAndLaw = .negated ∨ c.faithfulToDuty = .negated ∨
      c.honestAndClean = .negated ∨ c.strictDiscipline = .negated ∨
      c.obeysOrders = .negated ∨ c.strictLawEnforcement = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art4ConductStandard, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art4ConductStandard, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第五条：依法执行职务受法律保护 -/

/-- 第 5 条法定职务保护核验输入。 -/
@[legal_model] structure LawfulDutyProtectionCase where
  isPeoplePolice : FactStatus
  executingDuty : FactStatus
  actingLawfully : FactStatus

/-- 第 5 条受法律保护模型：须为人民警察、正在执行职务且系依法执行。 -/
@[legal_model] def art5LawfulDutyProtection : LegalModel (LawfulDutyProtectionCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 5) "1" "人民警察依法执行职务，受法律保护。")
    "同时具备人民警察身份、执行职务行为及依法性三要件时，受第 5 条法律保护；非依法行为不受本条职务保护。"
    "仅刻画第 5 条职务法律保护前提，不涉及公民个人合法权益的一般民刑保护。"
    (fun c => FactStatus.all [c.isPeoplePolice, c.executingDuty, c.actingLawfully])
    (externalFacts := ["行为人的人民警察身份、职务属性及执法合法性。"])

/-- 第 5 条充要与否定保真定理：依法执行职务保护三要件缺一不可，任一否定即否定，其余缺证保持未定。 -/
theorem art5_lawful_protection_iff (c : LawfulDutyProtectionCase) :
    (art5LawfulDutyProtection.expected c = .established ↔
      c.isPeoplePolice = .established ∧ c.executingDuty = .established ∧ c.actingLawfully = .established) ∧
    (art5LawfulDutyProtection.expected c = .negated ↔
      c.isPeoplePolice = .negated ∨ c.executingDuty = .negated ∨ c.actingLawfully = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art5LawfulDutyProtection, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art5LawfulDutyProtection, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 5 条合法性否决定理：非依法执行职务即明确不享有本条职务法律保护。 -/
theorem art5_unlawful_negates_protection (c : LawfulDutyProtectionCase)
    (h : c.actingLawfully = .negated) :
    art5LawfulDutyProtection.expected c = .negated := by
  simp [art5LawfulDutyProtection, LegalModel.literal, FactStatus.all, fs_and_neg, h]

/-! ## 第六条：公安机关人民警察十四项法定职责 -/

/-- 第 6 条列举的公安机关人民警察十四项职责。 -/
@[legal_model, legal_non_action] inductive PublicSecurityDuty where
  | crimePreventionInvestigation -- （一）预防、制止和侦查违法犯罪活动
  | publicOrderMaintenance       -- （二）维护社会治安秩序，制止危害社会治安秩序的行为
  | trafficSafetyAndAccidents    -- （三）维护交通安全和交通秩序，处理交通事故
  | fireWorkAndSupervision       -- （四）组织、实施消防工作，实行消防监督
  | dangerousItemsManagement     -- （五）管理枪支弹药、管制刀具和易燃易爆、剧毒、放射性等危险物品
  | specialIndustryManagement    -- （六）对法律、法规规定的特种行业进行管理
  | guardVIPAndKeyFacilities     -- （七）警卫国家规定的特定人员，守卫重要的场所和设施
  | assemblyProcessionDemo       -- （八）管理集会、游行、示威活动
  | householdEntryExitForeigners -- （九）管理户政、国籍、入境出境事务和外国人在中国境内居留、旅行的有关事务
  | borderAreaPublicOrder        -- （十）维护国（边）境地区的治安秩序
  | criminalDetentionAndRights   -- （十一）对被判处拘役、剥夺政治权利的罪犯执行刑罚
  | computerInfoSystemSecurity   -- （十二）监督管理计算机信息系统的安全保护工作
  | securityGuardGuidance        -- （十三）指导和监督国家机关、社会团体、企业事业组织和重点建设工程的治安保卫工作，指导治安保卫委员会等群众性组织的治安防范工作
  | otherStatutoryDuties         -- （十四）法律、法规规定的其他职责
  deriving DecidableEq, Repr

@[legal_model] def art6DutyList : LegalModel (List PublicSecurityDuty) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 6) "1" "公安机关的人民警察按照职责分工，依法履行下列职责：\n（一）预防、制止和侦查违法犯罪活动；\n（二）维护社会治安秩序，制止危害社会治安秩序的行为；\n（三）维护交通安全和交通秩序，处理交通事故；\n（四）组织、实施消防工作，实行消防监督；\n（五）管理枪支弹药、管制刀具和易燃易爆、剧毒、放射性等危险物品；\n（六）对法律、法规规定的特种行业进行管理；\n（七）警卫国家规定的特定人员，守卫重要的场所和设施；\n（八）管理集会、游行、示威活动；\n（九）管理户政、国籍、入境出境事务和外国人在中国境内居留、旅行的有关事务；\n（十）维护国（边）境地区的治安秩序；\n（十一）对被判处拘役、剥夺政治权利的罪犯执行刑罚；\n（十二）监督管理计算机信息系统的安全保护工作；\n（十三）指导和监督国家机关、社会团体、企业事业组织和重点建设工程的治安保卫工作，指导治安保卫委员会等群众性组织的治安防范工作；\n（十四）法律、法规规定的其他职责。")
    "第 6 条穷举公安机关人民警察十三项明确职责及一项须有外部法律、法规依据的兜底职责。"
    "仅归属公安机关的人民警察按职责分工依法履行；其中第（四）项消防监督在 2018 年机构改革后与《消防法》修正存在实务衔接，本模型忠实按 2012 年修正本原文建模。"
    [.crimePreventionInvestigation, .publicOrderMaintenance, .trafficSafetyAndAccidents,
     .fireWorkAndSupervision, .dangerousItemsManagement, .specialIndustryManagement,
     .guardVIPAndKeyFacilities, .assemblyProcessionDemo, .householdEntryExitForeigners,
     .borderAreaPublicOrder, .criminalDetentionAndRights, .computerInfoSystemSecurity,
     .securityGuardGuidance, .otherStatutoryDuties]

@[legal_model] def art6DutyTerms : EnumerationMapping art6DutyList :=
  art6DutyList.mapAtoms
    [("预防、制止和侦查违法犯罪活动", .crimePreventionInvestigation),
     ("维护社会治安秩序，制止危害社会治安秩序的行为", .publicOrderMaintenance),
     ("维护交通安全和交通秩序，处理交通事故", .trafficSafetyAndAccidents),
     ("组织、实施消防工作，实行消防监督", .fireWorkAndSupervision),
     ("管理枪支弹药、管制刀具和易燃易爆、剧毒、放射性等危险物品", .dangerousItemsManagement),
     ("对法律、法规规定的特种行业进行管理", .specialIndustryManagement),
     ("警卫国家规定的特定人员，守卫重要的场所和设施", .guardVIPAndKeyFacilities),
     ("管理集会、游行、示威活动", .assemblyProcessionDemo),
     ("管理户政、国籍、入境出境事务和外国人在中国境内居留、旅行的有关事务", .householdEntryExitForeigners),
     ("维护国（边）境地区的治安秩序", .borderAreaPublicOrder),
     ("对被判处拘役、剥夺政治权利的罪犯执行刑罚", .criminalDetentionAndRights),
     ("监督管理计算机信息系统的安全保护工作", .computerInfoSystemSecurity),
     ("指导和监督国家机关、社会团体、企业事业组织和重点建设工程的治安保卫工作，指导治安保卫委员会等群众性组织的治安防范工作", .securityGuardGuidance),
     ("法律、法规规定的其他职责", .otherStatutoryDuties)]

/-- 第 6 条履职授权核验输入。 -/
@[legal_model] structure Art6DutyCase where
  isPublicSecurityPolice : FactStatus
  withinDutyDivision : FactStatus
  actingLawfully : FactStatus
  duty : PublicSecurityDuty
  externalStatuteAuthorizes : FactStatus  -- 第（六）项特种行业与第（十四）项兜底职责所需的外部法律、法规依据

/-- 第 6 条履职合法性模型：第（六）项与第（十四）项须核验外部法律、法规明文规定，不自扩权。 -/
@[legal_model] def art6DutyAuthorization : LegalModel (Art6DutyCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 6) "1" "公安机关的人民警察按照职责分工，依法履行下列职责：\n（一）预防、制止和侦查违法犯罪活动；\n（二）维护社会治安秩序，制止危害社会治安秩序的行为；\n（三）维护交通安全和交通秩序，处理交通事故；\n（四）组织、实施消防工作，实行消防监督；\n（五）管理枪支弹药、管制刀具和易燃易爆、剧毒、放射性等危险物品；\n（六）对法律、法规规定的特种行业进行管理；\n（七）警卫国家规定的特定人员，守卫重要的场所和设施；\n（八）管理集会、游行、示威活动；\n（九）管理户政、国籍、入境出境事务和外国人在中国境内居留、旅行的有关事务；\n（十）维护国（边）境地区的治安秩序；\n（十一）对被判处拘役、剥夺政治权利的罪犯执行刑罚；\n（十二）监督管理计算机信息系统的安全保护工作；\n（十三）指导和监督国家机关、社会团体、企业事业组织和重点建设工程的治安保卫工作，指导治安保卫委员会等群众性组织的治安防范工作；\n（十四）法律、法规规定的其他职责。")
    "公安机关人民警察履行第 6 条职责须符合主体身份、职责分工与依法性；其中第（六）项特种行业与第（十四）项兜底职责还须具备外部法律、法规明确依据。"
    "仅核对第 6 条职责归属与外部法源门控，不替代具体强制措施或处罚条文的特别要件。"
    (fun c =>
      let base := FactStatus.all [c.isPublicSecurityPolice, c.withinDutyDivision, c.actingLawfully]
      match c.duty with
      | .specialIndustryManagement | .otherStatutoryDuties =>
          base.and c.externalStatuteAuthorizes
      | _ => base)
    (externalFacts := ["公安机关人民警察身份、内部职责分工、依法履职事实及兜底项所需外部法律法规规定。"])

/-- 第 6 条职责总数定理：第 6 条共列明 14 项职责（13 项具体职责 + 1 项兜底职责）。 -/
theorem art6_duty_count : art6DutyList.expected.length = 14 := rfl

/-- 第 6 条全十四项职责充要与否定保真定理：
完整刻画全部 14 项 `PublicSecurityDuty`：第（六）项特种行业与第（十四）项兜底职责须额外核实外部法律法规依据，其余 12 项须满足三基础要件，且全部 14 项均锁定 `.established` 与 `.negated`（保真 `.undetermined`）。 -/
theorem art6_catchall_requires_external_statute (c : Art6DutyCase) :
    ((c.duty = .specialIndustryManagement ∨ c.duty = .otherStatutoryDuties) →
      (art6DutyAuthorization.expected c = .established ↔
        c.isPublicSecurityPolice = .established ∧ c.withinDutyDivision = .established ∧
        c.actingLawfully = .established ∧ c.externalStatuteAuthorizes = .established) ∧
      (art6DutyAuthorization.expected c = .negated ↔
        c.isPublicSecurityPolice = .negated ∨ c.withinDutyDivision = .negated ∨
        c.actingLawfully = .negated ∨ c.externalStatuteAuthorizes = .negated)) ∧
    ((c.duty ≠ .specialIndustryManagement ∧ c.duty ≠ .otherStatutoryDuties) →
      (art6DutyAuthorization.expected c = .established ↔
        c.isPublicSecurityPolice = .established ∧ c.withinDutyDivision = .established ∧
        c.actingLawfully = .established) ∧
      (art6DutyAuthorization.expected c = .negated ↔
        c.isPublicSecurityPolice = .negated ∨ c.withinDutyDivision = .negated ∨
        c.actingLawfully = .negated)) := by
  cases hd : c.duty <;>
    simp [art6DutyAuthorization, LegalModel.literal, hd, FactStatus.all, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-! ## 第七条：行政强制措施与行政处罚权 -/

/-- 第 7 条违法对象与违反规范类别输入。 -/
@[legal_model] structure Art7AdminEnforcementCase where
  isPublicSecurityPolice : FactStatus
  targetIsIndividualOrOrg : FactStatus
  violatesPublicOrderLaw : FactStatus
  violatesOtherPoliceAdminLaw : FactStatus
  actingLawfully : FactStatus

/-- 第 7 条行政强制措施与行政处罚授权结果。 -/
@[legal_model] structure Art7Result where
  mayTakeAdminCoercion : FactStatus
  mayImposeAdminPenalty : FactStatus
  deriving DecidableEq, Repr

/-- 第 7 条行政强制措施与行政处罚授权模型。 -/
@[legal_model] def art7AdminEnforcement : LegalModel (Art7AdminEnforcementCase → Art7Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 7) "1" "公安机关的人民警察对违反治安管理或者其他公安行政管理法律、法规的个人或者组织，依法可以实施行政强制措施、行政处罚。")
    "公安机关人民警察对违反治安管理或者其他公安行政管理法律、法规的个人或组织，在依法前提下可实施行政强制措施与行政处罚。"
    "仅刻画第 7 条一般授权触发条件，具体强制措施种类与处罚幅度由《治安管理处罚法》《行政强制法》《行政处罚法》另行确定。"
    (fun c =>
      let violated := c.violatesPublicOrderLaw.or c.violatesOtherPoliceAdminLaw
      let auth := FactStatus.all [c.isPublicSecurityPolice, c.targetIsIndividualOrOrg, violated, c.actingLawfully]
      ⟨auth, auth⟩)
    (externalFacts := ["公安机关人民警察身份、相对人属性、违法事实及执法合法性。"])

/-- 第 7 条全字段充要与否定保真定理。 -/
theorem art7_admin_enforcement_iff (c : Art7AdminEnforcementCase) :
    ((art7AdminEnforcement.expected c).mayTakeAdminCoercion =
      (art7AdminEnforcement.expected c).mayImposeAdminPenalty) ∧
    ((art7AdminEnforcement.expected c).mayTakeAdminCoercion = .established ↔
      c.isPublicSecurityPolice = .established ∧ c.targetIsIndividualOrOrg = .established ∧
      (c.violatesPublicOrderLaw = .established ∨ c.violatesOtherPoliceAdminLaw = .established) ∧
      c.actingLawfully = .established) ∧
    ((art7AdminEnforcement.expected c).mayTakeAdminCoercion = .negated ↔
      c.isPublicSecurityPolice = .negated ∨ c.targetIsIndividualOrOrg = .negated ∨
      (c.violatesPublicOrderLaw = .negated ∧ c.violatesOtherPoliceAdminLaw = .negated) ∨
      c.actingLawfully = .negated) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [art7AdminEnforcement, LegalModel.literal, FactStatus.all_eq_established_iff, fs_or_est]
  · simp [art7AdminEnforcement, LegalModel.literal, FactStatus.all, fs_and_neg, fs_or_neg]

/-! ## 第八条：严重危害社会治安秩序或威胁公共安全人员的现场处置 -/

/-- 第 8 条现场处置核验输入。 -/
@[legal_model] structure Art8PublicSafetyCase where
  isPublicSecurityPolice : FactStatus
  severelyEndangersOrder : FactStatus
  threatensPublicSafety : FactStatus
  detentionLawful : FactStatus
  otherMeasureAuthorizedByLaw : FactStatus

/-- 第 8 条三项递进措施授权结果：强行带离现场、依法拘留、法律规定的其他措施。 -/
@[legal_model] structure Art8Result where
  mayForciblyRemove : FactStatus
  mayDetainLawfully : FactStatus
  mayTakeOtherStatutoryMeasure : FactStatus
  deriving DecidableEq, Repr

/-- 第 8 条现场处置模型：三项措施均以严重危害治安或威胁公共安全为前提，拘留与其他措施另须依法或法律规定。 -/
@[legal_model] def art8PublicSafetyResponse : LegalModel (Art8PublicSafetyCase → Art8Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 8) "1" "公安机关的人民警察对严重危害社会治安秩序或者威胁公共安全的人员，可以强行带离现场、依法予以拘留或者采取法律规定的其他措施。")
    "针对严重危害社会治安秩序或威胁公共安全的人员，公安机关人民警察可强行带离现场，并在具备依法条件或明确法律规定时予以拘留或采取其他措施。"
    "仅核对第 8 条触发要件与三项措施的附加法律门控，不替代具体拘留审批程序与期限限制。"
    (fun c =>
      let trigger := c.isPublicSecurityPolice.and (c.severelyEndangersOrder.or c.threatensPublicSafety)
      ⟨trigger, trigger.and c.detentionLawful, trigger.and c.otherMeasureAuthorizedByLaw⟩)
    (externalFacts := ["公安机关人民警察身份、严重危害治安或威胁公共安全事实、拘留合法性及外部法律依据。"])

/-- 第 8 条全三字段充要与否定保真定理。 -/
theorem art8_measures_iff (c : Art8PublicSafetyCase) :
    ((art8PublicSafetyResponse.expected c).mayForciblyRemove = .established ↔
      c.isPublicSecurityPolice = .established ∧
      (c.severelyEndangersOrder = .established ∨ c.threatensPublicSafety = .established)) ∧
    ((art8PublicSafetyResponse.expected c).mayForciblyRemove = .negated ↔
      c.isPublicSecurityPolice = .negated ∨
      (c.severelyEndangersOrder = .negated ∧ c.threatensPublicSafety = .negated)) ∧
    ((art8PublicSafetyResponse.expected c).mayDetainLawfully = .established ↔
      c.isPublicSecurityPolice = .established ∧
      (c.severelyEndangersOrder = .established ∨ c.threatensPublicSafety = .established) ∧
      c.detentionLawful = .established) ∧
    ((art8PublicSafetyResponse.expected c).mayDetainLawfully = .negated ↔
      c.isPublicSecurityPolice = .negated ∨
      (c.severelyEndangersOrder = .negated ∧ c.threatensPublicSafety = .negated) ∨
      c.detentionLawful = .negated) ∧
    ((art8PublicSafetyResponse.expected c).mayTakeOtherStatutoryMeasure = .established ↔
      c.isPublicSecurityPolice = .established ∧
      (c.severelyEndangersOrder = .established ∨ c.threatensPublicSafety = .established) ∧
      c.otherMeasureAuthorizedByLaw = .established) ∧
    ((art8PublicSafetyResponse.expected c).mayTakeOtherStatutoryMeasure = .negated ↔
      c.isPublicSecurityPolice = .negated ∨
      (c.severelyEndangersOrder = .negated ∧ c.threatensPublicSafety = .negated) ∨
      c.otherMeasureAuthorizedByLaw = .negated) := by
  simp [art8PublicSafetyResponse, LegalModel.literal, fs_and_est, fs_or_est, fs_and_neg, fs_or_neg, and_assoc, or_assoc]

/-! ## 第十条与第十一条：使用武器与使用警械门槛对比 -/

/-- 第 10 条列举的使用武器五类暴力紧急情况。 -/
@[legal_model, legal_non_action] inductive WeaponEmergency where
  | resistingArrest     -- 拒捕
  | riot                -- 暴乱
  | prisonBreak         -- 越狱
  | snatchingFirearm    -- 抢夺枪支
  | otherViolentEmergency -- 其他暴力行为的紧急情况
  deriving DecidableEq, Repr

@[legal_model] def art10Emergencies : LegalModel (List WeaponEmergency) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 10) "1" "遇有拒捕、暴乱、越狱、抢夺枪支或者其他暴力行为的紧急情况，公安机关的人民警察依照国家有关规定可以使用武器。")
    "第 10 条将使用武器限定于拒捕、暴乱、越狱、抢夺枪支或其他暴力行为的紧急情况。"
    "具体枪支使用程序与警告规则另依《中华人民共和国人民警察使用警械和武器条例》执行。"
    [.resistingArrest, .riot, .prisonBreak, .snatchingFirearm, .otherViolentEmergency]

@[legal_model] def art10EmergencyTerms : EnumerationMapping art10Emergencies :=
  art10Emergencies.mapAtoms
    [("拒捕", .resistingArrest),
     ("暴乱", .riot),
     ("越狱", .prisonBreak),
     ("抢夺枪支", .snatchingFirearm),
     ("其他暴力行为的紧急情况", .otherViolentEmergency)]

/-- 第 10 条使用武器核验输入。 -/
@[legal_model] structure Art10WeaponCase where
  isPublicSecurityPolice : FactStatus
  emergencyPresent : WeaponEmergency → FactStatus
  otherViolenceVerifiedEmergency : FactStatus  -- 兜底项“其他暴力行为的紧急情况”的暴力且紧急核实
  compliesWithStateRegs : FactStatus

/-- 第 10 条使用武器授权模型。 -/
@[legal_model] def art10WeaponUse : LegalModel (Art10WeaponCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 10) "1" "遇有拒捕、暴乱、越狱、抢夺枪支或者其他暴力行为的紧急情况，公安机关的人民警察依照国家有关规定可以使用武器。")
    "使用武器须同时满足公安机关人民警察身份、存在暴力紧急情况（兜底项须经暴力紧急核实）及依照国家有关规定。"
    "仅刻画第 10 条法定前提，不替代国家有关警械武器使用条例中的具体禁止开枪情形。"
    (fun c =>
      let anyEmerg := fsAny (art10Emergencies.expected.map fun e =>
        match e with
        | .otherViolentEmergency => (c.emergencyPresent e).and c.otherViolenceVerifiedEmergency
        | _ => c.emergencyPresent e)
      FactStatus.all [c.isPublicSecurityPolice, anyEmerg, c.compliesWithStateRegs])
    (externalFacts := ["主体身份、五类暴力紧急情况事实及是否符合国家有关武器使用规定。"])

/-- 第 10 条充要与否定保真定理。 -/
theorem art10_weapon_use_iff (c : Art10WeaponCase) :
    (art10WeaponUse.expected c = .established ↔
      c.isPublicSecurityPolice = .established ∧ c.compliesWithStateRegs = .established ∧
      (c.emergencyPresent .resistingArrest = .established ∨
       c.emergencyPresent .riot = .established ∨
       c.emergencyPresent .prisonBreak = .established ∨
       c.emergencyPresent .snatchingFirearm = .established ∨
       (c.emergencyPresent .otherViolentEmergency = .established ∧
        c.otherViolenceVerifiedEmergency = .established))) ∧
    (art10WeaponUse.expected c = .negated ↔
      c.isPublicSecurityPolice = .negated ∨ c.compliesWithStateRegs = .negated ∨
      (c.emergencyPresent .resistingArrest = .negated ∧
       c.emergencyPresent .riot = .negated ∧
       c.emergencyPresent .prisonBreak = .negated ∧
       c.emergencyPresent .snatchingFirearm = .negated ∧
       (c.emergencyPresent .otherViolentEmergency = .negated ∨
        c.otherViolenceVerifiedEmergency = .negated))) := by
  constructor
  · simp [art10WeaponUse, art10Emergencies, LegalModel.literal, fsAny,
      FactStatus.all_eq_established_iff, fs_or_est, fs_and_est]
    exact fun _ => and_comm
  · simp [art10WeaponUse, art10Emergencies, LegalModel.literal, fsAny,
      FactStatus.all, fs_and_neg, fs_or_neg]
    constructor
    · rintro (h1 | h2 | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    · rintro (h1 | h3 | h2)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h2)

/-- 第 11 条使用警械核验输入。 -/
@[legal_model] structure Art11PoliceEquipmentCase where
  isPublicSecurityPolice : FactStatus
  needToStopSeriousOffense : FactStatus
  compliesWithStateRegs : FactStatus

/-- 第 11 条使用警械授权模型。 -/
@[legal_model] def art11PoliceEquipmentUse : LegalModel (Art11PoliceEquipmentCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 11) "1" "为制止严重违法犯罪活动的需要，公安机关的人民警察依照国家有关规定可以使用警械。")
    "为制止严重违法犯罪活动的需要，公安机关人民警察依照国家有关规定可以使用警械。"
    "不要求达到第 10 条暴力紧急情况门槛，但仍须符合国家有关警械使用规定。"
    (fun c => FactStatus.all [c.isPublicSecurityPolice, c.needToStopSeriousOffense, c.compliesWithStateRegs])
    (externalFacts := ["公安机关人民警察身份、制止严重违法犯罪活动之必要性及国家有关规定遵守情况。"])

/-- 第 11 条充要与否定保真定理。 -/
theorem art11_equipment_use_iff (c : Art11PoliceEquipmentCase) :
    (art11PoliceEquipmentUse.expected c = .established ↔
      c.isPublicSecurityPolice = .established ∧ c.needToStopSeriousOffense = .established ∧
      c.compliesWithStateRegs = .established) ∧
    (art11PoliceEquipmentUse.expected c = .negated ↔
      c.isPublicSecurityPolice = .negated ∨ c.needToStopSeriousOffense = .negated ∨
      c.compliesWithStateRegs = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art11PoliceEquipmentUse, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art11PoliceEquipmentUse, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 10 条与第 11 条门槛分离见证定理：非暴力严重违法犯罪场景可满足第 11 条使用警械，但明确不满足第 10 条使用武器。 -/
theorem art10_vs_art11_nonviolent_asymmetry :
    ∃ (cw : Art10WeaponCase) (ce : Art11PoliceEquipmentCase),
      cw.isPublicSecurityPolice = ce.isPublicSecurityPolice ∧
      cw.compliesWithStateRegs = ce.compliesWithStateRegs ∧
      art11PoliceEquipmentUse.expected ce = .established ∧
      art10WeaponUse.expected cw = .negated := by
  refine ⟨
    { isPublicSecurityPolice := .established
      emergencyPresent := fun _ => .negated
      otherViolenceVerifiedEmergency := .negated
      compliesWithStateRegs := .established },
    { isPublicSecurityPolice := .established
      needToStopSeriousOffense := .established
      compliesWithStateRegs := .established },
    rfl, rfl, ?_, ?_⟩
  · decide
  · decide

/-! ## 第十二条：刑事侦查强制措施 -/

/-- 第 12 条列举的四类刑事侦查强制措施。 -/
@[legal_model, legal_non_action] inductive InvestigationMeasure where
  | criminalDetention -- 拘留
  | search            -- 搜查
  | arrest            -- 逮捕
  | otherCoercion     -- 其他强制措施
  deriving DecidableEq, Repr

@[legal_model] def art12Measures : LegalModel (List InvestigationMeasure) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 12) "1" "为侦查犯罪活动的需要，公安机关的人民警察可以依法执行拘留、搜查、逮捕或者其他强制措施。")
    "第 12 条列明侦查犯罪活动中依法可执行的拘留、搜查、逮捕及其他法定强制措施。"
    "具体审批机关（如检察院批准逮捕）与期限仍受《刑事诉讼法》约束。"
    [.criminalDetention, .search, .arrest, .otherCoercion]

@[legal_model] def art12MeasureTerms : EnumerationMapping art12Measures :=
  art12Measures.mapAtoms
    [("拘留", .criminalDetention),
     ("搜查", .search),
     ("逮捕", .arrest),
     ("其他强制措施", .otherCoercion)]

/-- 第 12 条侦查强制措施执行核验输入。 -/
@[legal_model] structure Art12InvestigationCase where
  isPublicSecurityPolice : FactStatus
  crimeInvestigationNeed : FactStatus
  lawfulProcedure : FactStatus
  measure : InvestigationMeasure
  otherStatutoryBasis : FactStatus  -- 其他强制措施所需外部刑事程序法依据

/-- 第 12 条侦查强制措施授权模型。 -/
@[legal_model] def art12CriminalInvestigation : LegalModel (Art12InvestigationCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 12) "1" "为侦查犯罪活动的需要，公安机关的人民警察可以依法执行拘留、搜查、逮捕或者其他强制措施。")
    "公安机关人民警察须基于侦查犯罪需要并依法执行列举措施；“其他强制措施”另须明确法定依据。"
    "不替代《刑事诉讼法》对拘留、搜查、逮捕的具体立案、批准与执行程序规定。"
    (fun c =>
      let base := FactStatus.all [c.isPublicSecurityPolice, c.crimeInvestigationNeed, c.lawfulProcedure]
      match c.measure with
      | .otherCoercion => base.and c.otherStatutoryBasis
      | _ => base)
    (externalFacts := ["公安机关人民警察身份、侦查犯罪需要、依法性及兜底强制措施之法律依据。"])

/-- 第 12 条充要与否定保真定理：非兜底项需三要件，兜底项“其他强制措施”另须外部法定依据。 -/
theorem art12_investigation_iff (c : Art12InvestigationCase) :
    (c.measure = .otherCoercion →
      (art12CriminalInvestigation.expected c = .established ↔
        c.isPublicSecurityPolice = .established ∧ c.crimeInvestigationNeed = .established ∧
        c.lawfulProcedure = .established ∧ c.otherStatutoryBasis = .established) ∧
      (art12CriminalInvestigation.expected c = .negated ↔
        c.isPublicSecurityPolice = .negated ∨ c.crimeInvestigationNeed = .negated ∨
        c.lawfulProcedure = .negated ∨ c.otherStatutoryBasis = .negated)) ∧
    (c.measure ≠ .otherCoercion →
      (art12CriminalInvestigation.expected c = .established ↔
        c.isPublicSecurityPolice = .established ∧ c.crimeInvestigationNeed = .established ∧
        c.lawfulProcedure = .established) ∧
      (art12CriminalInvestigation.expected c = .negated ↔
        c.isPublicSecurityPolice = .negated ∨ c.crimeInvestigationNeed = .negated ∨
        c.lawfulProcedure = .negated)) := by
  cases hm : c.measure <;>
    simp [art12CriminalInvestigation, LegalModel.literal, hm, FactStatus.all, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-! ## 第十四条：对精神病人的保护性约束与送指定单位场所监护 -/

/-- 第 14 条精神病人保护性约束与送监护核验输入。 -/
@[legal_model] structure Art14MentalPatientCase where
  isPublicSecurityPolice : FactStatus
  isMentalPatient : FactStatus
  severelyEndangersPublicSafety : FactStatus
  severelyEndangersOthersPersonalSafety : FactStatus
  needsDesignatedCustody : FactStatus
  countyPlusPoliceApproval : FactStatus

/-- 第 14 条分层处置结果：保护性约束授权、送指定单位场所监护授权、及时通知监护人义务。 -/
@[legal_model] structure Art14Result where
  mayApplyProtectiveRestraint : FactStatus
  maySendToDesignatedCustody : FactStatus
  mustTimelyNotifyGuardian : FactStatus
  deriving DecidableEq, Repr

/-- 第 14 条双层保护性约束与送监护模型。 -/
@[legal_model] def art14MentalPatientHandling : LegalModel (Art14MentalPatientCase → Art14Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 14) "1" "公安机关的人民警察对严重危害公共安全或者他人人身安全的精神病人，可以采取保护性约束措施。需要送往指定的单位、场所加以监护的，应当报请县级以上人民政府公安机关批准，并及时通知其监护人。")
    "对严重危害公共安全或他人人身安全的精神病人可直接采取保护性约束措施；需送指定单位场所监护时，须另经县级以上人民政府公安机关批准，并触发及时通知监护人义务。"
    "仅核对第 14 条行政警务处置门控，不涉及《精神卫生法》后续医疗诊断与强制医疗诉讼程序。"
    (fun c =>
      let danger := c.severelyEndangersPublicSafety.or c.severelyEndangersOthersPersonalSafety
      let restraint := FactStatus.all [c.isPublicSecurityPolice, c.isMentalPatient, danger]
      let custodyTrigger := restraint.and c.needsDesignatedCustody
      ⟨restraint, custodyTrigger.and c.countyPlusPoliceApproval, custodyTrigger⟩)
    (externalFacts := ["公安机关人民警察身份、精神病人事实、严重危害公共或他人人身安全事实、送监护必要性及县级以上公安机关批准。"])

/-- 第 14 条全三字段充要与否定保真定理。 -/
theorem art14_two_tier_custody_iff (c : Art14MentalPatientCase) :
    ((art14MentalPatientHandling.expected c).mayApplyProtectiveRestraint = .established ↔
      c.isPublicSecurityPolice = .established ∧ c.isMentalPatient = .established ∧
      (c.severelyEndangersPublicSafety = .established ∨ c.severelyEndangersOthersPersonalSafety = .established)) ∧
    ((art14MentalPatientHandling.expected c).mayApplyProtectiveRestraint = .negated ↔
      c.isPublicSecurityPolice = .negated ∨ c.isMentalPatient = .negated ∨
      (c.severelyEndangersPublicSafety = .negated ∧ c.severelyEndangersOthersPersonalSafety = .negated)) ∧
    ((art14MentalPatientHandling.expected c).maySendToDesignatedCustody = .established ↔
      (art14MentalPatientHandling.expected c).mayApplyProtectiveRestraint = .established ∧
      c.needsDesignatedCustody = .established ∧ c.countyPlusPoliceApproval = .established) ∧
    ((art14MentalPatientHandling.expected c).maySendToDesignatedCustody = .negated ↔
      (art14MentalPatientHandling.expected c).mayApplyProtectiveRestraint = .negated ∨
      c.needsDesignatedCustody = .negated ∨ c.countyPlusPoliceApproval = .negated) ∧
    ((art14MentalPatientHandling.expected c).mustTimelyNotifyGuardian = .established ↔
      (art14MentalPatientHandling.expected c).mayApplyProtectiveRestraint = .established ∧
      c.needsDesignatedCustody = .established) ∧
    ((art14MentalPatientHandling.expected c).mustTimelyNotifyGuardian = .negated ↔
      (art14MentalPatientHandling.expected c).mayApplyProtectiveRestraint = .negated ∨
      c.needsDesignatedCustody = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art14MentalPatientHandling, LegalModel.literal, FactStatus.all_eq_established_iff, fs_or_est]
  · simp [art14MentalPatientHandling, LegalModel.literal, FactStatus.all, fs_and_neg, fs_or_neg]
  · simp [art14MentalPatientHandling, LegalModel.literal, fs_and_est, and_assoc]
  · simp [art14MentalPatientHandling, LegalModel.literal, fs_and_neg, or_assoc]
  · simp [art14MentalPatientHandling, LegalModel.literal, fs_and_est]
  · simp [art14MentalPatientHandling, LegalModel.literal, fs_and_neg]

/-! ## 第十五条：交通管制两层主体权限 -/

/-- 第 15 条交通管制核验输入。 -/
@[legal_model] structure Art15TrafficControlCase where
  isCountyPlusPoliceOrgan : FactStatus
  preventOrStopSevereOrderHarm : FactStatus
  boundedAreaAndTime : FactStatus
  trafficControlNecessary : FactStatus
  officerEnforcingDecision : FactStatus

/-- 第 15 条两层授权结果：限制通行停留、实行交通管制、人民警察依前款执行相应措施。 -/
@[legal_model] structure Art15Result where
  mayRestrictPassageOrStay : FactStatus
  mayImposeTrafficControl : FactStatus
  officerMayTakeControlMeasure : FactStatus
  deriving DecidableEq, Repr

/-- 第 15 条交通管制模型（第一款与第二款）。 -/
@[legal_model] def art15TrafficControl : LegalModel (Art15TrafficControlCase → Art15Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 15) "1" "县级以上人民政府公安机关，为预防和制止严重危害社会治安秩序的行为，可以在一定的区域和时间，限制人员、车辆的通行或者停留，必要时可以实行交通管制。")
    "限制通行停留与交通管制须由县级以上人民政府公安机关在限定区域与时间内决定，且交通管制另须具备必要性；民警个人须依前款机关决定方可执行相应交通管制措施。"
    "仅核对第 15 条两款机关决定与民警执行之层级依赖，不涉及道路交通安全法具体信号或绕行细则。"
    (fun c =>
      let restrict := FactStatus.all [c.isCountyPlusPoliceOrgan, c.preventOrStopSevereOrderHarm, c.boundedAreaAndTime]
      let control := restrict.and c.trafficControlNecessary
      ⟨restrict, control, control.and c.officerEnforcingDecision⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 15) "2" "公安机关的人民警察依照前款规定，可以采取相应的交通管制措施。")
      "第二款明示民警个人执行相应交通管制措施须以第一款县级以上公安机关决定为依据。"])
    (externalFacts := ["决策机关是否属县级以上人民政府公安机关、防控严重危害治安目的、时空边界、必要性及民警依决定执行事实。"])

/-- 第 15 条全三字段充要与否定保真定理。 -/
theorem art15_requires_county_plus_organ (c : Art15TrafficControlCase) :
    ((art15TrafficControl.expected c).mayRestrictPassageOrStay = .established ↔
      c.isCountyPlusPoliceOrgan = .established ∧ c.preventOrStopSevereOrderHarm = .established ∧
      c.boundedAreaAndTime = .established) ∧
    ((art15TrafficControl.expected c).mayRestrictPassageOrStay = .negated ↔
      c.isCountyPlusPoliceOrgan = .negated ∨ c.preventOrStopSevereOrderHarm = .negated ∨
      c.boundedAreaAndTime = .negated) ∧
    ((art15TrafficControl.expected c).mayImposeTrafficControl = .established ↔
      (art15TrafficControl.expected c).mayRestrictPassageOrStay = .established ∧
      c.trafficControlNecessary = .established) ∧
    ((art15TrafficControl.expected c).mayImposeTrafficControl = .negated ↔
      (art15TrafficControl.expected c).mayRestrictPassageOrStay = .negated ∨
      c.trafficControlNecessary = .negated) ∧
    ((art15TrafficControl.expected c).officerMayTakeControlMeasure = .established ↔
      (art15TrafficControl.expected c).mayImposeTrafficControl = .established ∧
      c.officerEnforcingDecision = .established) ∧
    ((art15TrafficControl.expected c).officerMayTakeControlMeasure = .negated ↔
      (art15TrafficControl.expected c).mayImposeTrafficControl = .negated ∨
      c.officerEnforcingDecision = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art15TrafficControl, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art15TrafficControl, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art15TrafficControl, LegalModel.literal, fs_and_est]
  · simp [art15TrafficControl, LegalModel.literal, fs_and_neg]
  · simp [art15TrafficControl, LegalModel.literal, fs_and_est]
  · simp [art15TrafficControl, LegalModel.literal, fs_and_neg]

/-! ## 第十六条：技术侦察措施严格审批 -/

/-- 第 16 条技术侦察措施核验输入。 -/
@[legal_model] structure Art16TechReconCase where
  isPublicSecurityOrgan : FactStatus
  crimeInvestigationNeed : FactStatus
  compliesWithStateRegs : FactStatus
  strictApprovalCompleted : FactStatus

/-- 第 16 条技术侦察授权模型。 -/
@[legal_model] def art16TechReconnaissance : LegalModel (Art16TechReconCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 16) "1" "公安机关因侦查犯罪的需要，根据国家有关规定，经过严格的批准手续，可以采取技术侦察措施。")
    "公安机关采取技术侦察措施须同时具备侦查犯罪需要、符合国家有关规定及经过严格批准手续三项实质程序要件。"
    "限于刑事侦查犯罪需要（对照《国家情报法》第 15 条工作需要即可报批），具体批准级别与期限另依《刑事诉讼法》与国家规定。"
    (fun c =>
      FactStatus.all
        [c.isPublicSecurityOrgan, c.crimeInvestigationNeed, c.compliesWithStateRegs, c.strictApprovalCompleted])
    (externalFacts := ["主体是否公安机关、侦查犯罪需要、国家有关规定及严格批准手续完成情况。"])

/-- 第 16 条充要与否定保真定理。 -/
theorem art16_tech_recon_iff (c : Art16TechReconCase) :
    (art16TechReconnaissance.expected c = .established ↔
      c.isPublicSecurityOrgan = .established ∧ c.crimeInvestigationNeed = .established ∧
      c.compliesWithStateRegs = .established ∧ c.strictApprovalCompleted = .established) ∧
    (art16TechReconnaissance.expected c = .negated ↔
      c.isPublicSecurityOrgan = .negated ∨ c.crimeInvestigationNeed = .negated ∨
      c.compliesWithStateRegs = .negated ∨ c.strictApprovalCompleted = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art16TechReconnaissance, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art16TechReconnaissance, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第十七条：现场管制双批准与现场强行驱散、带离、立即拘留 -/

/-- 第 17 条现场管制双批准与现场执行核验输入。 -/
@[legal_model] structure Art17OnSiteControlCase where
  isCountyPlusPoliceOrgan : FactStatus
  superiorPoliceApproved : FactStatus
  sameLevelGovApproved : FactStatus
  severeOrderEmergency : FactStatus
  isPublicSecurityPolice : FactStatus
  necessaryMeansForDispersal : FactStatus
  personRefusesToObey : FactStatus

/-- 第 17 条现场管制分层授权结果。 -/
@[legal_model] structure Art17Result where
  onSiteControlAuthorized : FactStatus
  mayForciblyDisperse : FactStatus
  mayRemoveOrDetainImmediately : FactStatus
  deriving DecidableEq, Repr

/-- 第 17 条现场管制模型（第一款双批准与第二款现场处置）。 -/
@[legal_model] def art17OnSiteControl : LegalModel (Art17OnSiteControlCase → Art17Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 17) "1" "县级以上人民政府公安机关，经上级公安机关和同级人民政府批准，对严重危害社会治安秩序的突发事件，可以根据情况实行现场管制。")
    "实行现场管制须由县级以上人民政府公安机关同时报经上级公安机关和同级人民政府双重批准；现场强行驱散须采取必要手段，强行带离或立即拘留另以相对人拒不服从为前提。"
    "仅核对第 17 条双批准与现场强制分流要件；立即拘留的后续审查程序另受相关法律法规约束。"
    (fun c =>
      let control := FactStatus.all
        [c.isCountyPlusPoliceOrgan, c.superiorPoliceApproved, c.sameLevelGovApproved, c.severeOrderEmergency]
      let disperse := FactStatus.all [control, c.isPublicSecurityPolice, c.necessaryMeansForDispersal]
      let detain := FactStatus.all [control, c.isPublicSecurityPolice, c.personRefusesToObey]
      ⟨control, disperse, detain⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 17) "2" "公安机关的人民警察依照前款规定，可以采取必要手段强行驱散，并对拒不服从的人员强行带离现场或者立即予以拘留。")
      "第二款规定民警依前款现场管制决定强行驱散及对拒不服从人员强行带离或立即拘留。"])
    (externalFacts := ["县级以上公安机关主体、上级公安机关批准、同级人民政府批准、突发事件严重程度、民警身份、必要手段及相对人是否拒不服从。"])

/-- 第 17 条全三字段充要与否定保真定理。 -/
theorem art17_dual_approval_and_disobedience_iff (c : Art17OnSiteControlCase) :
    ((art17OnSiteControl.expected c).onSiteControlAuthorized = .established ↔
      c.isCountyPlusPoliceOrgan = .established ∧ c.superiorPoliceApproved = .established ∧
      c.sameLevelGovApproved = .established ∧ c.severeOrderEmergency = .established) ∧
    ((art17OnSiteControl.expected c).onSiteControlAuthorized = .negated ↔
      c.isCountyPlusPoliceOrgan = .negated ∨ c.superiorPoliceApproved = .negated ∨
      c.sameLevelGovApproved = .negated ∨ c.severeOrderEmergency = .negated) ∧
    ((art17OnSiteControl.expected c).mayForciblyDisperse = .established ↔
      (art17OnSiteControl.expected c).onSiteControlAuthorized = .established ∧
      c.isPublicSecurityPolice = .established ∧ c.necessaryMeansForDispersal = .established) ∧
    ((art17OnSiteControl.expected c).mayForciblyDisperse = .negated ↔
      (art17OnSiteControl.expected c).onSiteControlAuthorized = .negated ∨
      c.isPublicSecurityPolice = .negated ∨ c.necessaryMeansForDispersal = .negated) ∧
    ((art17OnSiteControl.expected c).mayRemoveOrDetainImmediately = .established ↔
      (art17OnSiteControl.expected c).onSiteControlAuthorized = .established ∧
      c.isPublicSecurityPolice = .established ∧ c.personRefusesToObey = .established) ∧
    ((art17OnSiteControl.expected c).mayRemoveOrDetainImmediately = .negated ↔
      (art17OnSiteControl.expected c).onSiteControlAuthorized = .negated ∨
      c.isPublicSecurityPolice = .negated ∨ c.personRefusesToObey = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art17OnSiteControl, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art17OnSiteControl, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art17OnSiteControl, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art17OnSiteControl, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art17OnSiteControl, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art17OnSiteControl, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 15 条与第 17 条审批不对称见证定理：仅有县级以上公安机关自行决定（缺上级公安机关或同级政府批准）可启动第 15 条交通管制，但明确无法启动第 17 条现场管制。 -/
theorem art15_vs_art17_approval_asymmetry :
    ∃ (c15 : Art15TrafficControlCase) (c17 : Art17OnSiteControlCase),
      c15.isCountyPlusPoliceOrgan = c17.isCountyPlusPoliceOrgan ∧
      (art15TrafficControl.expected c15).mayImposeTrafficControl = .established ∧
      (art17OnSiteControl.expected c17).onSiteControlAuthorized = .negated := by
  refine ⟨
    { isCountyPlusPoliceOrgan := .established
      preventOrStopSevereOrderHarm := .established
      boundedAreaAndTime := .established
      trafficControlNecessary := .established
      officerEnforcingDecision := .established },
    { isCountyPlusPoliceOrgan := .established
      superiorPoliceApproved := .established
      sameLevelGovApproved := .negated
      severeOrderEmergency := .established
      isPublicSecurityPolice := .established
      necessaryMeansForDispersal := .established
      personRefusesToObey := .established },
    rfl, ?_, ?_⟩
  · decide
  · decide

/-! ## 第十八条：其余五类人民警察职权转致（含历史文本边界） -/

/-- 第 18 条明列的公安机关以外的五类人民警察分支（忠实按 2012 年修正文本逐字列举）。 -/
@[legal_model, legal_non_action] inductive OtherPoliceBranch where
  | stateSecurityOrgan  -- 国家安全机关
  | prison              -- 监狱
  | rtlManagementOrgan  -- 劳动教养管理机关（2013 年 12 月 28 日全国人大常委会决定已废止劳动教养制度）
  | courtJudicialPolice -- 人民法院的司法警察
  | procJudicialPolice  -- 人民检察院的司法警察
  deriving DecidableEq, Repr

@[legal_model] def art18Branches : LegalModel (List OtherPoliceBranch) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 18) "1" "国家安全机关、监狱、劳动教养管理机关的人民警察和人民法院、人民检察院的司法警察，分别依照有关法律、行政法规的规定履行职权。")
    "第 18 条列举公安机关之外的五类人民警察，分别依有关法律、行政法规履行职权，不自动承继第 6 至 17 条公安机关专属职权。"
    "2012 年修正文本仍保留劳动教养管理机关分支，与 2013 年废止劳动教养决定存在滞后；具体职权须查《国家安全法》《监狱法》《人民法院司法警察条例》等单行规范。"
    [.stateSecurityOrgan, .prison, .rtlManagementOrgan, .courtJudicialPolice, .procJudicialPolice]

@[legal_model] def art18BranchTerms : EnumerationMapping art18Branches :=
  art18Branches.mapAtoms
    [("国家安全机关", .stateSecurityOrgan),
     ("监狱", .prison),
     ("劳动教养管理机关", .rtlManagementOrgan),
     ("人民法院", .courtJudicialPolice),
     ("人民检察院", .procJudicialPolice)]

@[legal_model, legal_organization_use] def art18BranchOrgRefs :=
  art18BranchTerms.orgRefs fun
    | .courtJudicialPolice =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .procJudicialPolice =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType)
    | _ => none

/-- 第 18 条非公安分支职权转致核验输入。 -/
@[legal_model] structure Art18ReferralCase where
  branch : OtherPoliceBranch
  hasSpecificStatuteOrAdminReg : FactStatus
  compliesWithSpecificLaw : FactStatus

/-- 第 18 条非公安分支职权转致结果：区分司法警察身份与单行法源授权结论。 -/
@[legal_model] structure Art18Result where
  isJudicialPoliceBranch : Bool
  authorityAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 第 18 条职权转致模型：区分司法警察与其余三类人民警察分支，并在对应单行法律或行政法规有授权且依法履行时确证。 -/
@[legal_model] def art18BranchReferral : LegalModel (Art18ReferralCase → Art18Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 18) "1" "国家安全机关、监狱、劳动教养管理机关的人民警察和人民法院、人民检察院的司法警察，分别依照有关法律、行政法规的规定履行职权。")
    "第 18 条将公安机关之外的人民警察区分为国家安全/监狱/劳动教养管理机关人民警察与法院/检察院司法警察两类，均须分别依照有关法律、行政法规履行职权，不自动承继本法第二章第 6–17 条公安机关专属职权。"
    "劳动教养管理机关分支因 2013 年制度废止在现行有效法中已无对应单行法源支撑，须由外部事实如实标记为否定。"
    (fun c =>
      let isJudicial := match c.branch with
        | .courtJudicialPolice | .procJudicialPolice => true
        | .stateSecurityOrgan | .prison | .rtlManagementOrgan => false
      ⟨isJudicial, c.hasSpecificStatuteOrAdminReg.and c.compliesWithSpecificLaw⟩)
    (externalFacts := ["对应分支是否存在现行有效单行法律或行政法规授权，以及是否依法履行。"])

/-- 第 18 条全字段充要与否定保真定理。 -/
theorem art18_referral_iff (c : Art18ReferralCase) :
    ((art18BranchReferral.expected c).authorityAuthorized = .established ↔
      c.hasSpecificStatuteOrAdminReg = .established ∧ c.compliesWithSpecificLaw = .established) ∧
    ((art18BranchReferral.expected c).authorityAuthorized = .negated ↔
      c.hasSpecificStatuteOrAdminReg = .negated ∨ c.compliesWithSpecificLaw = .negated) ∧
    ((art18BranchReferral.expected c).isJudicialPoliceBranch = true ↔
      c.branch = .courtJudicialPolice ∨ c.branch = .procJudicialPolice) := by
  cases hb : c.branch <;> simp [art18BranchReferral, LegalModel.literal, hb, fs_and_est, fs_and_neg]

/-- 第 18 条文本留存五类非公安分支（含已废止之劳动教养管理机关分支）。 -/
theorem art18_five_other_branches :
    art18Branches.expected.length = 5 ∧ .rtlManagementOrgan ∈ art18Branches.expected := by
  decide

end CnLaw.Semantics.Administrative.PeoplePolice.GeneralAndPowers
