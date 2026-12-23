import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国人民警察法》第三章义务纪律、第四章组织管理与第五章警务保障（第20–25、29–31、34–41条）

本模块对应《中华人民共和国人民警察法》（`cn_04_023`，2012 年 10 月 26 日修正，2013 年 1 月 1 日施行；
版本号 `2013-01-01`），在不修改既有 `Appointment.lean`（第 26–28 条）与 `Powers.lean`（第 9、13、19、32、33、48 条）
的前提下，补齐第三章至第五章全部 17 条尚未建模的条文：
- 第三章义务和纪律：第 20 条（四项职业道德与文明执勤义务）、第 21 条（遇险救助、解纷帮助、报警查处与抢险公益四类触发义务）、第 22 条（十二项禁止行为红线）、第 23 条（按规定着装、标志或证件、警容举止）；
- 第四章组织管理：第 24 条（组织机构设置与职务序列三项依据）、第 25 条（警衔制度法定衔接）、第 29 条（有计划教育培训三领域）、第 30 条（岗位服务年限与职务最高任职年龄双限）、第 31 条（五级奖励与提前晋升警衔/物质奖励）；
- 第五章警务保障：第 34 条（公民和组织协助义务、法律保护、表彰与伤亡抚恤/财产补偿）、第 35 条（拒绝阻碍依法执行职务五类治安处罚与暴力威胁构罪转致）、第 36 条（警用标志/制式服装/警械/证件专用管理、没收、十五日以下拘留或警告与违法所得五倍以下罚款）、第 37 条（中央与地方按事权划分预算经费保障）、第 38 条（六类警务基础设施纳入基本建设与城乡总体规划）、第 39 条（警务装备现代化与科技应用）、第 40 条（公务员薪酬与警衔津贴等四项待遇）、第 41 条（因公致残本人优抚与因公牺牲/病故家属同现役军人优抚）。

## 关键边界与反隐藏冲突发现（待法学复核）
1. **第 36 条第 1 款与第 2、3 款“证件”非法制造贩卖覆盖不对称（多解释分歧）**：
   第 36 条第 1 款禁止非法制造、贩卖的明列标的为三项（警用标志、制式服装、警械），未列“证件”；第 2 款禁止持有、使用的明列标的增列“证件”（共四项）；第 3 款罚则规定“违反前两款规定的，没收非法制造、贩卖、持有、使用的人民警察警用标志、制式服装、警械、证件”。针对非警察主体非法制造或贩卖人民警察证件但未持有使用其他物品的情形，严格按第 1 款字面列举与结合第 3 款“非法制造、贩卖……证件”措辞的体系读法给出相反判定（`art36_credentials_manufacture_disagree`），属待法学复核的解释分歧线索（实务中另可衔接《治安管理处罚法》第 52 条及《刑法》伪造、买卖国家机关证件罪）。
2. **第 36 条第 3 款无违法所得时并处罚款上限坍缩为零（精确算术边界）**：
   第 36 条第 3 款仅规定“可以并处违法所得五倍以下的罚款”，未设“无违法所得时处固定数额以下罚款”的兜底档次；当违法所得为 `0` 分（例如单纯非法持有、使用警服或警械而无经营收入）时，法定并处罚款上限 `5 * 0 = 0` 分（`art36p3_zero_gain_fine_cap_zero`），导致无违法所得场景下该并处罚款条文无法处以任何正数罚款（待法学复核定性）。
3. **第 23 条“标志或者证件”法定析取结构**：
   第 23 条原文以“或者”连接“佩带人民警察标志”与“持有人民警察证件”，按规定着装并持有人民警察证件即可满足该中段要件，但两者皆无时明确违背第 23 条。
4. **第 41 条因公致残与病故/因公牺牲优抚受益人及事由分界**：
   第 41 条第 1 款仅涵盖“因公致残”（本人受抚恤优待），而第 2 款同时涵盖“因公牺牲”与“病故”（家属受抚恤优待）。
-/

namespace CnLaw.Semantics.Administrative.PeoplePolice.DutiesOrgAndGuarantees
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

@[legal_auxiliary "布尔转三值否定展开引理"]
private theorem fs_ofBool_neg (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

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

/-! ## 第二十条：四项职业道德与执勤义务 -/

/-- 第 20 条四项并列职业道德与文明执勤义务核验输入。 -/
@[legal_model] structure Art20EthicsCase where
  impartialAndFair : FactStatus        -- （一）秉公执法，办事公道
  exemplarySocialMorality : FactStatus -- （二）模范遵守社会公德
  politeAndCivilDuty : FactStatus      -- （三）礼貌待人，文明执勤
  respectsPublicCustoms : FactStatus   -- （四）尊重人民群众的风俗习惯

/-- 第 20 条合规判断模型。 -/
@[legal_model] def art20EthicsDuty : LegalModel (Art20EthicsCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 20) "1" "人民警察必须做到：\n（一）秉公执法，办事公道；\n（二）模范遵守社会公德；\n（三）礼貌待人，文明执勤；\n（四）尊重人民群众的风俗习惯。")
    "人民警察必须同时做到第 20 条四项职业道德与文明执勤义务，任一明确违反即否定整体合规。"
    "仅核对第 20 条四项义务履行状态，不推定是否触发第 48 条行政处分。"
    (fun c =>
      FactStatus.all [c.impartialAndFair, c.exemplarySocialMorality, c.politeAndCivilDuty, c.respectsPublicCustoms])
    (externalFacts := ["四项职业道德与文明执勤义务的实际履行事实。"])

/-- 第 20 条充要与否定保真定理。 -/
theorem art20_ethics_iff (c : Art20EthicsCase) :
    (art20EthicsDuty.expected c = .established ↔
      c.impartialAndFair = .established ∧ c.exemplarySocialMorality = .established ∧
      c.politeAndCivilDuty = .established ∧ c.respectsPublicCustoms = .established) ∧
    (art20EthicsDuty.expected c = .negated ↔
      c.impartialAndFair = .negated ∨ c.exemplarySocialMorality = .negated ∨
      c.politeAndCivilDuty = .negated ∨ c.respectsPublicCustoms = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art20EthicsDuty, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art20EthicsDuty, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第二十一条：救助危难、帮助解纷、查处报警与参加抢险公益 -/

/-- 第 21 条四类服务群众触发情形输入。 -/
@[legal_model] structure Art21AssistanceCase where
  isPeoplePolice : FactStatus
  personalOrPropertyInfringed : FactStatus
  otherDangerSituation : FactStatus
  citizenDisputeRequest : FactStatus
  citizenCaseReport : FactStatus
  disasterOrPublicWelfareNeed : FactStatus

/-- 第 21 条四项独立法定义务触发结果。 -/
@[legal_model] structure Art21Result where
  mustRescueImmediately : FactStatus
  mustHelpResolveDispute : FactStatus
  mustInvestigateReportTimely : FactStatus
  mustJoinReliefAndWelfare : FactStatus
  deriving DecidableEq, Repr

/-- 第 21 条两款四项独立义务触发模型。 -/
@[legal_model] def art21AssistanceDuties : LegalModel (Art21AssistanceCase → Art21Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 21) "1" "人民警察遇到公民人身、财产安全受到侵犯或者处于其他危难情形，应当立即救助；对公民提出解决纠纷的要求，应当给予帮助；对公民的报警案件，应当及时查处。")
    "四类情形分别独立触发立即救助、帮助解纷、及时查处报警案件与积极参加抢险救灾和社会公益工作四项义务。"
    "仅刻画第 21 条义务触发边界，不替代具体接处警时限规章与管辖分工。"
    (fun c =>
      ⟨c.isPeoplePolice.and (c.personalOrPropertyInfringed.or c.otherDangerSituation),
       c.isPeoplePolice.and c.citizenDisputeRequest,
       c.isPeoplePolice.and c.citizenCaseReport,
       c.isPeoplePolice.and c.disasterOrPublicWelfareNeed⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 21) "2" "人民警察应当积极参加抢险救灾和社会公益工作。")
      "第二款独立规定人民警察积极参加抢险救灾和社会公益工作的义务。"])
    (externalFacts := ["人民警察身份、公民遇险/解纷/报警及抢险救灾或公益工作事实。"])

/-- 第 21 条全四字段独立触发充要与否定保真定理。 -/
theorem art21_duties_iff (c : Art21AssistanceCase) :
    ((art21AssistanceDuties.expected c).mustRescueImmediately = .established ↔
      c.isPeoplePolice = .established ∧
      (c.personalOrPropertyInfringed = .established ∨ c.otherDangerSituation = .established)) ∧
    ((art21AssistanceDuties.expected c).mustRescueImmediately = .negated ↔
      c.isPeoplePolice = .negated ∨
      (c.personalOrPropertyInfringed = .negated ∧ c.otherDangerSituation = .negated)) ∧
    ((art21AssistanceDuties.expected c).mustHelpResolveDispute = .established ↔
      c.isPeoplePolice = .established ∧ c.citizenDisputeRequest = .established) ∧
    ((art21AssistanceDuties.expected c).mustHelpResolveDispute = .negated ↔
      c.isPeoplePolice = .negated ∨ c.citizenDisputeRequest = .negated) ∧
    ((art21AssistanceDuties.expected c).mustInvestigateReportTimely = .established ↔
      c.isPeoplePolice = .established ∧ c.citizenCaseReport = .established) ∧
    ((art21AssistanceDuties.expected c).mustInvestigateReportTimely = .negated ↔
      c.isPeoplePolice = .negated ∨ c.citizenCaseReport = .negated) ∧
    ((art21AssistanceDuties.expected c).mustJoinReliefAndWelfare = .established ↔
      c.isPeoplePolice = .established ∧ c.disasterOrPublicWelfareNeed = .established) ∧
    ((art21AssistanceDuties.expected c).mustJoinReliefAndWelfare = .negated ↔
      c.isPeoplePolice = .negated ∨ c.disasterOrPublicWelfareNeed = .negated) := by
  simp [art21AssistanceDuties, LegalModel.literal, fs_and_est, fs_or_est, fs_and_neg, fs_or_neg]

/-! ## 第二十二条：十二项禁止行为红线 -/

/-- 第 22 条列举的人民警察十二项禁止行为。 -/
@[legal_model, legal_non_action] inductive ProhibitedBehavior where
  | antiStateSpeechOrStrike   -- （一）散布有损国家声誉的言论，参加非法组织，参加旨在反对国家的集会、游行、示威等活动，参加罢工
  | leakStateOrPoliceSecrets  -- （二）泄露国家秘密、警务工作秘密
  | falsifyOrHarborCrime      -- （三）弄虚作假，隐瞒案情，包庇、纵容违法犯罪活动
  | tortureOrAbusePrisoners   -- （四）刑讯逼供或者体罚、虐待人犯
  | illegalDetentionOrSearch  -- （五）非法剥夺、限制他人人身自由，非法搜查他人的身体、物品、住所或者场所
  | extortionOrBribery        -- （六）敲诈勒索或者索取、收受贿赂
  | assaultOrInstigateAssault -- （七）殴打他人或者唆使他人打人
  | illegalPenaltyOrFee       -- （八）违法实施处罚或者收取费用
  | acceptPartyHospitality    -- （九）接受当事人及其代理人的请客送礼
  | profitBusinessOrOutsideJob -- （十）从事营利性的经营活动或者受雇于任何个人或者组织
  | derelictionOfDuty         -- （十一）玩忽职守，不履行法定义务
  | otherDisciplineViolation  -- （十二）其他违法乱纪的行为
  deriving DecidableEq, Repr

@[legal_model] def art22Prohibitions : LegalModel (List ProhibitedBehavior) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 22) "1" "人民警察不得有下列行为：\n（一）散布有损国家声誉的言论，参加非法组织，参加旨在反对国家的集会、游行、示威等活动，参加罢工；\n（二）泄露国家秘密、警务工作秘密；\n（三）弄虚作假，隐瞒案情，包庇、纵容违法犯罪活动；\n（四）刑讯逼供或者体罚、虐待人犯；\n（五）非法剥夺、限制他人人身自由，非法搜查他人的身体、物品、住所或者场所；\n（六）敲诈勒索或者索取、收受贿赂；\n（七）殴打他人或者唆使他人打人；\n（八）违法实施处罚或者收取费用；\n（九）接受当事人及其代理人的请客送礼；\n（十）从事营利性的经营活动或者受雇于任何个人或者组织；\n（十一）玩忽职守，不履行法定义务；\n（十二）其他违法乱纪的行为。")
    "第 22 条明列十一项具体禁止行为及一项兜底违法乱纪行为；与第 48 条衔接，存在任一项即应给予行政处分。"
    "第（十二）项兜底仍须结合外部违法违纪事实独立认定，不作空泛推定。"
    [.antiStateSpeechOrStrike, .leakStateOrPoliceSecrets, .falsifyOrHarborCrime,
     .tortureOrAbusePrisoners, .illegalDetentionOrSearch, .extortionOrBribery,
     .assaultOrInstigateAssault, .illegalPenaltyOrFee, .acceptPartyHospitality,
     .profitBusinessOrOutsideJob, .derelictionOfDuty, .otherDisciplineViolation]

@[legal_model] def art22ProhibitionTerms : EnumerationMapping art22Prohibitions :=
  art22Prohibitions.mapAtoms
    [("散布有损国家声誉的言论，参加非法组织，参加旨在反对国家的集会、游行、示威等活动，参加罢工", .antiStateSpeechOrStrike),
     ("泄露国家秘密、警务工作秘密", .leakStateOrPoliceSecrets),
     ("弄虚作假，隐瞒案情，包庇、纵容违法犯罪活动", .falsifyOrHarborCrime),
     ("刑讯逼供或者体罚、虐待人犯", .tortureOrAbusePrisoners),
     ("非法剥夺、限制他人人身自由，非法搜查他人的身体、物品、住所或者场所", .illegalDetentionOrSearch),
     ("敲诈勒索或者索取、收受贿赂", .extortionOrBribery),
     ("殴打他人或者唆使他人打人", .assaultOrInstigateAssault),
     ("违法实施处罚或者收取费用", .illegalPenaltyOrFee),
     ("接受当事人及其代理人的请客送礼", .acceptPartyHospitality),
     ("从事营利性的经营活动或者受雇于任何个人或者组织", .profitBusinessOrOutsideJob),
     ("玩忽职守，不履行法定义务", .derelictionOfDuty),
     ("其他违法乱纪的行为", .otherDisciplineViolation)]

/-- 第 22 条违纪行为核验输入。 -/
@[legal_model] structure Art22ViolationCase where
  isPeoplePolice : FactStatus
  committed : ProhibitedBehavior → FactStatus

/-- 第 22 条违纪认定模型：人民警察实施十二项禁止行为任一项即确证构成第 22 条违纪。 -/
@[legal_model] def art22ProhibitionCheck : LegalModel (Art22ViolationCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 22) "1" "人民警察不得有下列行为：\n（一）散布有损国家声誉的言论，参加非法组织，参加旨在反对国家的集会、游行、示威等活动，参加罢工；\n（二）泄露国家秘密、警务工作秘密；\n（三）弄虚作假，隐瞒案情，包庇、纵容违法犯罪活动；\n（四）刑讯逼供或者体罚、虐待人犯；\n（五）非法剥夺、限制他人人身自由，非法搜查他人的身体、物品、住所或者场所；\n（六）敲诈勒索或者索取、收受贿赂；\n（七）殴打他人或者唆使他人打人；\n（八）违法实施处罚或者收取费用；\n（九）接受当事人及其代理人的请客送礼；\n（十）从事营利性的经营活动或者受雇于任何个人或者组织；\n（十一）玩忽职守，不履行法定义务；\n（十二）其他违法乱纪的行为。")
    "人民警察实施十二项禁止行为中任一项即确证违反第 22 条；全部十二项均否定方确证未违反本条。"
    "与第 48 条行政处分及刑事责任衔接，具体处分档次与停止执行职务/禁闭措施由既有 Powers 模块刻画。"
    (fun c => c.isPeoplePolice.and (fsAny (art22Prohibitions.expected.map c.committed)))
    (externalFacts := ["人民警察身份及十二项禁止行为各自的事实核定状态。"])

/-- 第 22 条充要与否定保真定理。 -/
theorem art22_violation_iff (c : Art22ViolationCase) :
    (art22ProhibitionCheck.expected c = .established ↔
      c.isPeoplePolice = .established ∧
      ∃ b ∈ art22Prohibitions.expected, c.committed b = .established) ∧
    (art22ProhibitionCheck.expected c = .negated ↔
      c.isPeoplePolice = .negated ∨
      ∀ b ∈ art22Prohibitions.expected, c.committed b = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art22ProhibitionCheck, LegalModel.literal, fs_and_est, fsAny_est]
  · simp [art22ProhibitionCheck, LegalModel.literal, fs_and_neg, fsAny_neg]

/-- 第 22 条共规定十二项禁止行为。 -/
theorem art22_prohibition_count : art22Prohibitions.expected.length = 12 := rfl

/-! ## 第二十三条：着装、标志或证件与警容举止 -/

/-- 第 23 条着装与警容核验输入。 -/
@[legal_model] structure Art23UniformCase where
  isPeoplePolice : FactStatus
  dressedPerRegulations : FactStatus
  wearingPoliceInsignia : FactStatus
  holdingPoliceCredentials : FactStatus
  neatAppearance : FactStatus
  dignifiedBearing : FactStatus

/-- 第 23 条着装与警容合规模型：标志与证件之间为法定析取（“或者”）。 -/
@[legal_model] def art23UniformCompliance : LegalModel (Art23UniformCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 23) "1" "人民警察必须按照规定着装，佩带人民警察标志或者持有人民警察证件，保持警容严整，举止端庄。")
    "人民警察须按规定着装、保持警容严整与举止端庄，并满足佩带人民警察标志或者持有人民警察证件二者之一。"
    "仅核对第 23 条法定要件，具体着装情形（含便衣执勤许可）依国务院公安部门着装规定核定。"
    (fun c =>
      FactStatus.all
        [c.isPeoplePolice, c.dressedPerRegulations,
         c.wearingPoliceInsignia.or c.holdingPoliceCredentials,
         c.neatAppearance, c.dignifiedBearing])
    (externalFacts := ["主体身份、按规定着装、佩带标志、持有证件、警容严整及举止端庄事实。"])

/-- 第 23 条充要与否定保真定理：标志与证件二者择一即可，二者皆缺明确否定，其余缺证保持未定。 -/
theorem art23_uniform_iff (c : Art23UniformCase) :
    (art23UniformCompliance.expected c = .established ↔
      c.isPeoplePolice = .established ∧ c.dressedPerRegulations = .established ∧
      (c.wearingPoliceInsignia = .established ∨ c.holdingPoliceCredentials = .established) ∧
      c.neatAppearance = .established ∧ c.dignifiedBearing = .established) ∧
    (art23UniformCompliance.expected c = .negated ↔
      c.isPeoplePolice = .negated ∨ c.dressedPerRegulations = .negated ∨
      (c.wearingPoliceInsignia = .negated ∧ c.holdingPoliceCredentials = .negated) ∨
      c.neatAppearance = .negated ∨ c.dignifiedBearing = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art23UniformCompliance, LegalModel.literal, FactStatus.all_eq_established_iff, fs_or_est]
  · simp [art23UniformCompliance, LegalModel.literal, FactStatus.all, fs_and_neg, fs_or_neg]

/-! ## 第二十四条与第二十五条：组织机构职务序列与警衔制度衔接 -/

/-- 第 24 条国家设定组织机构与职务序列的三项法定考量依据。 -/
@[legal_model] structure Art24OrgSetupCase where
  basedOnWorkNature : FactStatus
  basedOnTasks : FactStatus
  basedOnCharacteristics : FactStatus
  prescribedByState : FactStatus

/-- 第 24 条组织机构设置与职务序列合规模型。 -/
@[legal_model] def art24OrgAndRankSequence : LegalModel (Art24OrgSetupCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 24) "1" "国家根据人民警察的工作性质、任务和特点，规定组织机构设置和职务序列。")
    "人民警察组织机构设置与职务序列由国家统一规定，须同时立足工作性质、任务与特点三项法定依据。"
    "仅刻画第 24 条国家设定原则与依据，具体编制方案另依机构编制法规确定。"
    (fun c =>
      FactStatus.all [c.basedOnWorkNature, c.basedOnTasks, c.basedOnCharacteristics, c.prescribedByState])
    (externalFacts := ["是否由国家规定及是否兼顾工作性质、任务和特点。"])

/-- 第 24 条充要与否定保真定理。 -/
theorem art24_org_setup_iff (c : Art24OrgSetupCase) :
    (art24OrgAndRankSequence.expected c = .established ↔
      c.basedOnWorkNature = .established ∧ c.basedOnTasks = .established ∧
      c.basedOnCharacteristics = .established ∧ c.prescribedByState = .established) ∧
    (art24OrgAndRankSequence.expected c = .negated ↔
      c.basedOnWorkNature = .negated ∨ c.basedOnTasks = .negated ∨
      c.basedOnCharacteristics = .negated ∨ c.prescribedByState = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art24OrgAndRankSequence, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art24OrgAndRankSequence, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 25 条警衔制度适用核验输入（衔接《人民警察警衔条例》第 2 条与第 23 条第 4 款）。 -/
@[legal_model] structure Art25RankSystemCase where
  holdsPeoplePolicePost : FactStatus
  administeredAccordingToLaw : FactStatus

/-- 第 25 条警衔制度适用模型。 -/
@[legal_model] def art25PoliceRankSystem : LegalModel (Art25RankSystemCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 25) "1" "人民警察依法实行警衔制度。")
    "担任人民警察职务的人员依法实行警衔制度，具体等级设置、授衔、晋升与取消衔接《人民警察警衔条例》。"
    "与《人民警察警衔条例》第 23 条第 4 款一致：公安等部门不担任人民警察职务的人员不实行警衔制度。"
    (fun c => c.holdsPeoplePolicePost.and c.administeredAccordingToLaw)
    (externalFacts := ["是否担任人民警察职务及是否依法实施警衔管理。"])

/-- 第 25 条充要与否定保真定理。 -/
theorem art25_rank_system_iff (c : Art25RankSystemCase) :
    (art25PoliceRankSystem.expected c = .established ↔
      c.holdsPeoplePolicePost = .established ∧ c.administeredAccordingToLaw = .established) ∧
    (art25PoliceRankSystem.expected c = .negated ↔
      c.holdsPeoplePolicePost = .negated ∨ c.administeredAccordingToLaw = .negated) := by
  simp [art25PoliceRankSystem, LegalModel.literal, fs_and_est, fs_and_neg]

/-! ## 第二十九条与第三十条：教育培训与岗位服务年限/最高任职年龄 -/

/-- 第 29 条明列的三类人民警察教育培训内容及开放项。 -/
@[legal_model, legal_non_action] inductive TrainingDomain where
  | politicalIdeology -- 政治思想
  | legalSystem       -- 法制
  | policeOperations  -- 警察业务
  deriving DecidableEq, Repr

@[legal_model] def art29TrainingDomains : LegalModel (List TrainingDomain) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 29) "1" "国家发展人民警察教育事业，对人民警察有计划地进行政治思想、法制、警察业务等教育培训。")
    "第 29 条明列政治思想、法制、警察业务三项核心培训领域（文末“等”保留其他依法培训空间）。"
    "仅刻画国家有计划开展教育培训之法定领域，不具体规定培训学时。"
    [.politicalIdeology, .legalSystem, .policeOperations]

@[legal_model] def art29TrainingTerms : EnumerationMapping art29TrainingDomains :=
  art29TrainingDomains.mapAtoms
    [("政治思想", .politicalIdeology),
     ("法制", .legalSystem),
     ("警察业务", .policeOperations)]

/-- 第 29 条有计划教育培训合规输入。 -/
@[legal_model] structure Art29TrainingCase where
  plannedByState : FactStatus
  coversDomain : TrainingDomain → FactStatus

/-- 第 29 条有计划教育培训模型：须有计划开展且覆盖三项核心培训领域。 -/
@[legal_model] def art29EducationTraining : LegalModel (Art29TrainingCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 29) "1" "国家发展人民警察教育事业，对人民警察有计划地进行政治思想、法制、警察业务等教育培训。")
    "国家须有计划地覆盖政治思想、法制与警察业务三项明列教育培训内容。"
    "不排除在三项核心领域之外依法开展其他专项培训。"
    (fun c =>
      c.plannedByState.and (FactStatus.all (art29TrainingDomains.expected.map c.coversDomain)))
    (externalFacts := ["是否有计划组织教育培训及三项核心领域覆盖情况。"])

/-- 第 29 条充要与否定保真定理。 -/
theorem art29_training_iff (c : Art29TrainingCase) :
    (art29EducationTraining.expected c = .established ↔
      c.plannedByState = .established ∧
      c.coversDomain .politicalIdeology = .established ∧
      c.coversDomain .legalSystem = .established ∧
      c.coversDomain .policeOperations = .established) ∧
    (art29EducationTraining.expected c = .negated ↔
      c.plannedByState = .negated ∨
      c.coversDomain .politicalIdeology = .negated ∨
      c.coversDomain .legalSystem = .negated ∨
      c.coversDomain .policeOperations = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art29EducationTraining, art29TrainingDomains, LegalModel.literal, fs_and_est, FactStatus.all_eq_established_iff]
  · simp [art29EducationTraining, art29TrainingDomains, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 30 条岗位服务年限与职务最高任职年龄核验输入。
`actualServiceYears`/`requiredServiceYears` 与 `actualAge`/`maxOfficeAge` 均为整数周岁/周年，未知取 `none`。 -/
@[legal_model] structure Art30TenureAndAgeCase where
  statePrescribedByPostProfile : FactStatus  -- 国家根据工作性质、任务和特点分别规定
  actualServiceYears : Option Nat
  requiredServiceYears : Option Nat
  actualAge : Option Nat
  maxOfficeAge : Option Nat

/-- 第 30 条两项独立核验结果：满足岗位服务年限要求、未超过职务最高任职年龄。 -/
@[legal_model] structure Art30Result where
  meetsServiceYears : FactStatus
  withinMaxOfficeAge : FactStatus
  deriving DecidableEq, Repr

/-- 第 30 条服务年限与最高任职年龄双边界模型（含本数，任一未知保持 `.undetermined`）。 -/
@[legal_model] def art30TenureAndMaxAge : LegalModel (Art30TenureAndAgeCase → Art30Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 30) "1" "国家根据人民警察的工作性质、任务和特点，分别规定不同岗位的服务年限和不同职务的最高任职年龄。")
    "不同岗位的服务年限与不同职务的最高任职年龄须依国家按工作性质、任务和特点所作规定分别核验；达到服务年限（含本数）且不超过最高任职年龄（含本数）方为满足，任一数值未知保持未定。"
    "具体岗位年限与职务年龄上限取决于国家专门规定，本模型不做硬编码猜测。"
    (fun c =>
      let svc := match c.actualServiceYears, c.requiredServiceYears with
        | some a, some r => FactStatus.ofBool (decide (r ≤ a))
        | _, _ => .undetermined
      let age := match c.actualAge, c.maxOfficeAge with
        | some a, some m => FactStatus.ofBool (decide (a ≤ m))
        | _, _ => .undetermined
      ⟨c.statePrescribedByPostProfile.and svc, c.statePrescribedByPostProfile.and age⟩)
    (assumptions := ["服务年限与最高任职年龄均按整数年计，临界值含本数。"])
    (externalFacts := ["国家针对对应岗位/职务制定的年限与最高年龄标准，以及民警实际服务年限与实足年龄。"])

@[legal_auxiliary "布尔转三值确证展开引理"]
private theorem fs_ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-- 第 30 条临界边界充要与否定保真定理：低于服务年限或超过最高任职年龄（哪怕 1 岁）明确否定，数值缺证且前提未否定时严格保持 `.undetermined`。 -/
theorem art30_tenure_and_age_iff (c : Art30TenureAndAgeCase) :
    ((art30TenureAndMaxAge.expected c).meetsServiceYears = .established ↔
      c.statePrescribedByPostProfile = .established ∧
      ∃ a r, c.actualServiceYears = some a ∧ c.requiredServiceYears = some r ∧ r ≤ a) ∧
    ((art30TenureAndMaxAge.expected c).meetsServiceYears = .negated ↔
      c.statePrescribedByPostProfile = .negated ∨
      ∃ a r, c.actualServiceYears = some a ∧ c.requiredServiceYears = some r ∧ a < r) ∧
    ((art30TenureAndMaxAge.expected c).withinMaxOfficeAge = .established ↔
      c.statePrescribedByPostProfile = .established ∧
      ∃ a m, c.actualAge = some a ∧ c.maxOfficeAge = some m ∧ a ≤ m) ∧
    ((art30TenureAndMaxAge.expected c).withinMaxOfficeAge = .negated ↔
      c.statePrescribedByPostProfile = .negated ∨
      ∃ a m, c.actualAge = some a ∧ c.maxOfficeAge = some m ∧ m < a) := by
  cases hs1 : c.actualServiceYears <;> cases hs2 : c.requiredServiceYears <;>
  cases ha1 : c.actualAge <;> cases ha2 : c.maxOfficeAge <;>
  simp [art30TenureAndMaxAge, LegalModel.literal, hs1, hs2, ha1, ha2,
    fs_and_est, fs_and_neg, fs_ofBool_est, fs_ofBool_neg, Nat.not_le]

/-! ## 第三十一条：五级奖励、提前晋升警衔与物质奖励 -/

/-- 第 31 条第 1 款明列的五级奖励（由低至高）。 -/
@[legal_model, legal_non_action] inductive RewardTier where
  | commendation     -- 嘉奖
  | thirdClassMerit  -- 三等功
  | secondClassMerit -- 二等功
  | firstClassMerit  -- 一等功
  | honoraryTitle    -- 授予荣誉称号
  deriving DecidableEq, Repr

@[legal_model] def art31RewardTiers : LegalModel (List RewardTier) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 31) "1" "人民警察个人或者集体在工作中表现突出，有显著成绩和特殊贡献的，给予奖励。奖励分为：嘉奖、三等功、二等功、一等功、授予荣誉称号。")
    "第 31 条第 1 款按由低至高顺序设定五级奖励。"
    "奖励批准权限与评定标准另依《公安机关人民警察奖励条令》等国家有关规定确定。"
    [.commendation, .thirdClassMerit, .secondClassMerit, .firstClassMerit, .honoraryTitle]

@[legal_model] def art31RewardTerms : EnumerationMapping art31RewardTiers :=
  art31RewardTiers.mapAtoms
    [("嘉奖", .commendation),
     ("三等功", .thirdClassMerit),
     ("二等功", .secondClassMerit),
     ("一等功", .firstClassMerit),
     ("授予荣誉称号", .honoraryTitle)]

/-- 第 31 条五级奖励等次序数（1 最低、5 最高）。 -/
@[legal_model] def rewardOrder : RewardTier → Nat
  | .commendation => 1
  | .thirdClassMerit => 2
  | .secondClassMerit => 3
  | .firstClassMerit => 4
  | .honoraryTitle => 5

/-- 第 31 条奖励及伴随待遇核验输入。 -/
@[legal_model] structure Art31RewardCase where
  isIndividualPolice : FactStatus
  isPoliceCollective : FactStatus
  outstandingPerformance : FactStatus
  significantAchievementAndContribution : FactStatus
  rewarded : FactStatus
  meetsStateRegsForEarlyRankAndMaterial : FactStatus

/-- 第 31 条两款结果：具备获颁五级奖励资格、可提前晋升警衔（限于个人）、可给予物质奖励。 -/
@[legal_model] structure Art31Result where
  eligibleForReward : FactStatus
  mayPromoteRankEarly : FactStatus
  mayGrantMaterialReward : FactStatus
  deriving DecidableEq, Repr

/-- 第 31 条奖励与提前晋衔/物质奖励模型。 -/
@[legal_model] def art31RewardSystem : LegalModel ((Art31RewardCase → Art31Result) × (RewardTier → Nat)) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 31) "1" "人民警察个人或者集体在工作中表现突出，有显著成绩和特殊贡献的，给予奖励。奖励分为：嘉奖、三等功、二等功、一等功、授予荣誉称号。")
    "人民警察个人或集体表现突出且有显著成绩和特殊贡献的，应予五级奖励；受奖励的人民警察（个人）依国家有关规定可提前晋升警衔并给予物质奖励。"
    "提前晋升警衔的批准权限衔接《人民警察警衔条例》第 14 条第 4 款与第 18 条（警司、警员提前晋升由公安部政治部主任批准）。"
    (fun c =>
      let subject := c.isIndividualPolice.or c.isPoliceCollective
      let elig := FactStatus.all [subject, c.outstandingPerformance, c.significantAchievementAndContribution]
      let earlyRank := FactStatus.all [c.isIndividualPolice, c.rewarded, c.meetsStateRegsForEarlyRankAndMaterial]
      let material := FactStatus.all [subject, c.rewarded, c.meetsStateRegsForEarlyRankAndMaterial]
      ⟨elig, earlyRank, material⟩,
     rewardOrder)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 31) "2" "对受奖励的人民警察，按照国家有关规定，可以提前晋升警衔，并给予一定的物质奖励。")
      "第二款规定对受奖励的人民警察可按国家有关规定提前晋升警衔并给予一定物质奖励。"])
    (externalFacts := ["个人或集体主体身份、突出表现、显著成绩与特殊贡献、实际受奖及是否符合国家有关规定。"])

/-- 第 31 条全字段充要、否定保真与五级奖励单射定理：仅受奖集体可获物质奖励但不触发个人提前晋升警衔。 -/
theorem art31_reward_and_order_iff (c : Art31RewardCase) :
    ((art31RewardSystem.expected.1 c).eligibleForReward = .established ↔
      (c.isIndividualPolice = .established ∨ c.isPoliceCollective = .established) ∧
      c.outstandingPerformance = .established ∧
      c.significantAchievementAndContribution = .established) ∧
    ((art31RewardSystem.expected.1 c).eligibleForReward = .negated ↔
      (c.isIndividualPolice = .negated ∧ c.isPoliceCollective = .negated) ∨
      c.outstandingPerformance = .negated ∨
      c.significantAchievementAndContribution = .negated) ∧
    ((art31RewardSystem.expected.1 c).mayPromoteRankEarly = .established ↔
      c.isIndividualPolice = .established ∧ c.rewarded = .established ∧
      c.meetsStateRegsForEarlyRankAndMaterial = .established) ∧
    ((art31RewardSystem.expected.1 c).mayPromoteRankEarly = .negated ↔
      c.isIndividualPolice = .negated ∨ c.rewarded = .negated ∨
      c.meetsStateRegsForEarlyRankAndMaterial = .negated) ∧
    ((art31RewardSystem.expected.1 c).mayGrantMaterialReward = .established ↔
      (c.isIndividualPolice = .established ∨ c.isPoliceCollective = .established) ∧
      c.rewarded = .established ∧ c.meetsStateRegsForEarlyRankAndMaterial = .established) ∧
    ((art31RewardSystem.expected.1 c).mayGrantMaterialReward = .negated ↔
      (c.isIndividualPolice = .negated ∧ c.isPoliceCollective = .negated) ∨
      c.rewarded = .negated ∨ c.meetsStateRegsForEarlyRankAndMaterial = .negated) ∧
    (∀ r s : RewardTier, art31RewardSystem.expected.2 r = art31RewardSystem.expected.2 s ↔ r = s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art31RewardSystem, LegalModel.literal, FactStatus.all_eq_established_iff, fs_or_est]
  · simp [art31RewardSystem, LegalModel.literal, FactStatus.all, fs_and_neg, fs_or_neg]
  · simp [art31RewardSystem, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art31RewardSystem, LegalModel.literal, FactStatus.all, fs_and_neg]
  · simp [art31RewardSystem, LegalModel.literal, FactStatus.all_eq_established_iff, fs_or_est]
  · simp [art31RewardSystem, LegalModel.literal, FactStatus.all, fs_and_neg, fs_or_neg]
  · intro r s; cases r <;> cases s <;> decide

/-! ## 第三十四条：公民和组织协助义务、法律保护、表彰与伤亡抚恤/财产补偿 -/

/-- 第 34 条公民或组织协助警务核验输入。 -/
@[legal_model] structure Art34CitizenAssistCase where
  policeLawfullyExecutingDuty : FactStatus
  citizenOrOrgAssists : FactStatus
  significantAchievement : FactStatus
  personalInjuryOrDeathCaused : FactStatus
  propertyLossCaused : FactStatus

/-- 第 34 条两款五项后果结果。 -/
@[legal_model] structure Art34Result where
  dutyToSupportAndAssist : FactStatus
  assistanceProtectedByLaw : FactStatus
  mustCommendAndReward : FactStatus
  mustProvidePensionForCasualty : FactStatus
  mustCompensatePropertyLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第 34 条协助警务保障模型。 -/
@[legal_model] def art34CitizenAssistance : LegalModel (Art34CitizenAssistCase → Art34Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 34) "1" "人民警察依法执行职务，公民和组织应当给予支持和协助。公民和组织协助人民警察依法执行职务的行为受法律保护。对协助人民警察执行职务有显著成绩的，给予表彰和奖励。")
    "人民警察依法执行职务时，公民和组织负支持协助义务且其协助受法律保护；有显著成绩的给予表彰奖励；因协助造成人身伤亡或财产损失的，分别依国家规定给予抚恤或补偿。"
    "非依法执行职务不触发第 34 条强制协助义务；具体抚恤与补偿标准由见义勇为及国家相关规定确定。"
    (fun c =>
      let lawfulAssist := c.policeLawfullyExecutingDuty.and c.citizenOrOrgAssists
      ⟨c.policeLawfullyExecutingDuty,
       lawfulAssist,
       lawfulAssist.and c.significantAchievement,
       lawfulAssist.and c.personalInjuryOrDeathCaused,
       lawfulAssist.and c.propertyLossCaused⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 34) "2" "公民和组织因协助人民警察执行职务，造成人身伤亡或者财产损失的，应当按照国家有关规定给予抚恤或者补偿。")
      "第二款对因协助造成人身伤亡与财产损失分别设立抚恤与补偿救济。"])
    (externalFacts := ["民警是否依法执行职务、公民/组织协助行为、显著成绩及因果关系下之伤亡或财产损失事实。"])

/-- 第 34 条全五字段充要与否定保真定理。 -/
theorem art34_assistance_relief_iff (c : Art34CitizenAssistCase) :
    ((art34CitizenAssistance.expected c).dutyToSupportAndAssist = c.policeLawfullyExecutingDuty) ∧
    ((art34CitizenAssistance.expected c).assistanceProtectedByLaw = .established ↔
      c.policeLawfullyExecutingDuty = .established ∧ c.citizenOrOrgAssists = .established) ∧
    ((art34CitizenAssistance.expected c).assistanceProtectedByLaw = .negated ↔
      c.policeLawfullyExecutingDuty = .negated ∨ c.citizenOrOrgAssists = .negated) ∧
    ((art34CitizenAssistance.expected c).mustCommendAndReward = .established ↔
      c.policeLawfullyExecutingDuty = .established ∧ c.citizenOrOrgAssists = .established ∧
      c.significantAchievement = .established) ∧
    ((art34CitizenAssistance.expected c).mustCommendAndReward = .negated ↔
      c.policeLawfullyExecutingDuty = .negated ∨ c.citizenOrOrgAssists = .negated ∨
      c.significantAchievement = .negated) ∧
    ((art34CitizenAssistance.expected c).mustProvidePensionForCasualty = .established ↔
      c.policeLawfullyExecutingDuty = .established ∧ c.citizenOrOrgAssists = .established ∧
      c.personalInjuryOrDeathCaused = .established) ∧
    ((art34CitizenAssistance.expected c).mustProvidePensionForCasualty = .negated ↔
      c.policeLawfullyExecutingDuty = .negated ∨ c.citizenOrOrgAssists = .negated ∨
      c.personalInjuryOrDeathCaused = .negated) ∧
    ((art34CitizenAssistance.expected c).mustCompensatePropertyLoss = .established ↔
      c.policeLawfullyExecutingDuty = .established ∧ c.citizenOrOrgAssists = .established ∧
      c.propertyLossCaused = .established) ∧
    ((art34CitizenAssistance.expected c).mustCompensatePropertyLoss = .negated ↔
      c.policeLawfullyExecutingDuty = .negated ∨ c.citizenOrOrgAssists = .negated ∨
      c.propertyLossCaused = .negated) := by
  simp [art34CitizenAssistance, LegalModel.literal, fs_and_est, fs_and_neg, and_assoc, or_assoc]

/-! ## 第三十五条：拒绝或者阻碍人民警察依法执行职务 -/

/-- 第 35 条第 1 款明列的五类拒绝或阻碍依法执行职务行为。 -/
@[legal_model, legal_non_action] inductive ObstructionAct where
  | publicInsult              -- （一）公然侮辱正在执行职务的人民警察的
  | obstructEvidenceGathering -- （二）阻碍人民警察调查取证的
  | blockEntryForTask         -- （三）拒绝或者阻碍人民警察执行追捕、搜查、救险等任务进入有关住所、场所的
  | sabotageEmergencyVehicle  -- （四）对执行救人、救险、追捕、警卫等紧急任务的警车故意设置障碍的
  | otherObstruction          -- （五）有拒绝或者阻碍人民警察执行职务的其他行为的
  deriving DecidableEq, Repr

@[legal_model] def art35ObstructionActs : LegalModel (List ObstructionAct) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 35) "1" "拒绝或者阻碍人民警察依法执行职务，有下列行为之一的，给予治安管理处罚：\n（一）公然侮辱正在执行职务的人民警察的；\n（二）阻碍人民警察调查取证的；\n（三）拒绝或者阻碍人民警察执行追捕、搜查、救险等任务进入有关住所、场所的；\n（四）对执行救人、救险、追捕、警卫等紧急任务的警车故意设置障碍的；\n（五）有拒绝或者阻碍人民警察执行职务的其他行为的。")
    "第 35 条第 1 款列明五类拒绝或阻碍人民警察依法执行职务的治安违法行为。"
    "均以人民警察“依法执行职务”为前提；具体治安处罚档次转致《治安管理处罚法》。"
    [.publicInsult, .obstructEvidenceGathering, .blockEntryForTask,
     .sabotageEmergencyVehicle, .otherObstruction]

@[legal_model] def art35ObstructionTerms : EnumerationMapping art35ObstructionActs :=
  art35ObstructionActs.mapAtoms
    [("公然侮辱正在执行职务的人民警察的", .publicInsult),
     ("阻碍人民警察调查取证的", .obstructEvidenceGathering),
     ("拒绝或者阻碍人民警察执行追捕、搜查、救险等任务进入有关住所、场所的", .blockEntryForTask),
     ("对执行救人、救险、追捕、警卫等紧急任务的警车故意设置障碍的", .sabotageEmergencyVehicle),
     ("有拒绝或者阻碍人民警察执行职务的其他行为的", .otherObstruction)]

/-- 第 35 条拒绝阻碍职务核验输入。 -/
@[legal_model] structure Art35ObstructionCase where
  policeLawfullyExecutingDuty : FactStatus
  actCommitted : ObstructionAct → FactStatus
  usesViolenceOrThreat : FactStatus
  constitutesCrime : FactStatus

/-- 第 35 条两款责任结果：治安管理处罚与暴力威胁构罪追究刑事责任。 -/
@[legal_model] structure Art35Result where
  triggersPublicOrderPenalty : FactStatus
  triggersCriminalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第 35 条拒绝或阻碍依法执行职务责任模型。 -/
@[legal_model] def art35ObstructionLiability : LegalModel (Art35ObstructionCase → Art35Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 35) "1" "拒绝或者阻碍人民警察依法执行职务，有下列行为之一的，给予治安管理处罚：\n（一）公然侮辱正在执行职务的人民警察的；\n（二）阻碍人民警察调查取证的；\n（三）拒绝或者阻碍人民警察执行追捕、搜查、救险等任务进入有关住所、场所的；\n（四）对执行救人、救险、追捕、警卫等紧急任务的警车故意设置障碍的；\n（五）有拒绝或者阻碍人民警察执行职务的其他行为的。")
    "民警依法执行职务且存在任一列举拒绝/阻碍行为时，触发治安管理处罚；以暴力、威胁方法实施前款行为且构成犯罪的，追究刑事责任。"
    "暴力/威胁且未达刑事立案标准时，是否加重治安管理处罚另依《治安管理处罚法》第 50 条确定。"
    (fun c =>
      let anyAct := fsAny (art35ObstructionActs.expected.map c.actCommitted)
      let base := c.policeLawfullyExecutingDuty.and anyAct
      ⟨base, FactStatus.all [base, c.usesViolenceOrThreat, c.constitutesCrime]⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 35) "2" "以暴力、威胁方法实施前款规定的行为，构成犯罪的，依法追究刑事责任。")
      "第二款对以暴力、威胁方法实施前款行为构成犯罪的情形转致刑事责任。"])
    (externalFacts := ["民警是否依法执行职务、五类拒绝/阻碍行为、是否使用暴力或威胁及是否构成犯罪。"])

/-- 第 35 条全字段充要与否定保真定理。 -/
theorem art35_obstruction_iff (c : Art35ObstructionCase) :
    ((art35ObstructionLiability.expected c).triggersPublicOrderPenalty = .established ↔
      c.policeLawfullyExecutingDuty = .established ∧
      ∃ a ∈ art35ObstructionActs.expected, c.actCommitted a = .established) ∧
    ((art35ObstructionLiability.expected c).triggersPublicOrderPenalty = .negated ↔
      c.policeLawfullyExecutingDuty = .negated ∨
      ∀ a ∈ art35ObstructionActs.expected, c.actCommitted a = .negated) ∧
    ((art35ObstructionLiability.expected c).triggersCriminalLiability = .established ↔
      (art35ObstructionLiability.expected c).triggersPublicOrderPenalty = .established ∧
      c.usesViolenceOrThreat = .established ∧ c.constitutesCrime = .established) ∧
    ((art35ObstructionLiability.expected c).triggersCriminalLiability = .negated ↔
      (art35ObstructionLiability.expected c).triggersPublicOrderPenalty = .negated ∨
      c.usesViolenceOrThreat = .negated ∨ c.constitutesCrime = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art35ObstructionLiability, LegalModel.literal, fs_and_est, fsAny_est]
  · simp [art35ObstructionLiability, LegalModel.literal, fs_and_neg, fsAny_neg]
  · simp [art35ObstructionLiability, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art35ObstructionLiability, LegalModel.literal, FactStatus.all, fs_and_neg]

/-! ## 第三十六条：警用物品专管、没收、十五日以下拘留/警告与五倍以下罚款（含两项反隐藏冲突分析） -/

/-- 第 36 条涉及的四类警用专管物品。 -/
@[legal_model, legal_non_action] inductive PoliceExclusiveItem where
  | policeInsignia   -- 警用标志
  | uniform          -- 制式服装
  | policeEquipment  -- 警械
  | policeCredential -- 证件
  deriving DecidableEq, Repr

@[legal_model] def art36AllItems : LegalModel (List PoliceExclusiveItem) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 36) "2" "人民警察的警用标志、制式服装、警械、证件为人民警察专用，其他个人和组织不得持有和使用。")
    "第 36 条第 2 款将警用标志、制式服装、警械、证件四类物品列为人民警察专用，禁止其他个人和组织持有和使用。"
    "对照第 1 款可知，第 1 款明列监制与禁造禁卖标的仅含前三项而未列“证件”，第 3 款没收列举又重现全部四项。"
    [.policeInsignia, .uniform, .policeEquipment, .policeCredential]

@[legal_model] def art36AllItemTerms : EnumerationMapping art36AllItems :=
  art36AllItems.mapAtoms
    [("警用标志", .policeInsignia),
     ("制式服装", .uniform),
     ("警械", .policeEquipment),
     ("证件", .policeCredential)]

/-- 第 36 条第 1 款明列的三类监制与禁造禁卖物品（不含“证件”）。 -/
@[legal_model] def art36p1Items : LegalModel (List PoliceExclusiveItem) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 36) "1" "人民警察的警用标志、制式服装和警械，由国务院公安部门统一监制，会同其他有关国家机关管理，其他个人和组织不得非法制造、贩卖。")
    "第 36 条第 1 款字面明列的统一监制及禁止非法制造、贩卖标的为警用标志、制式服装和警械三类，未出现“证件”。"
    "与第 2 款、第 3 款的“证件”落差见下方 `art36_credentials_manufacture_disagree` 双候选解释对照。"
    [.policeInsignia, .uniform, .policeEquipment]

@[legal_model] def art36p1ItemTerms : EnumerationMapping art36p1Items :=
  art36p1Items.mapAtoms
    [("警用标志", .policeInsignia),
     ("制式服装", .uniform),
     ("警械", .policeEquipment)]

/-- 第 36 条行为与罚则精确算术核验输入。
金额单位统一为整数“分”（`Nat`），拘留日数为自然数整日（合法区间 `[1, 15]`）。 -/
@[legal_model] structure Art36ViolationCase where
  isOtherPersonOrOrg : FactStatus          -- 非人民警察或无权监制的其他个人和组织
  item : PoliceExclusiveItem
  illegallyManufacturesOrSells : FactStatus -- 非法制造、贩卖
  illegallyPossessesOrUses : FactStatus     -- 非法持有、使用
  isPublicSecurityOrganImposing : FactStatus -- 处罚机关是否为公安机关
  proposedDetentionDays : Option Nat        -- 拟处拘留日数（`none` 表示拟处警告而非拘留）
  illegalGainFen : Nat                      -- 违法所得（整数分）
  proposedFineFen : Nat                     -- 拟并处罚款金额（整数分，0 表示不并处罚款）
  constitutesCrime : FactStatus

/-- 第 36 条罚则核验结果：违背前两款判定、没收义务、主罚（警告或1–15日拘留）合法性、并处罚款上限合法性（`≤ 5 * illegalGainFen`）、刑事责任转致。 -/
@[legal_model] structure Art36Result where
  violatesPara1OrPara2Literal : FactStatus
  violatesCombinedPara1To3 : FactStatus
  mustConfiscateItems : FactStatus
  detentionOrWarningWithinCap : Bool
  concurrentFineWithinFiveTimesCap : Bool
  maxConcurrentFineFen : Nat
  triggersCriminalLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第 36 条严格第 1–2 款字面违背判定与结合第 3 款体系违背判定及精确罚则计算。 -/
@[legal_model] def art36ExclusiveItems : LegalModel (Art36ViolationCase → Art36Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 36) "3" "违反前两款规定的，没收非法制造、贩卖、持有、使用的人民警察警用标志、制式服装、警械、证件，由公安机关处十五日以下拘留或者警告，可以并处违法所得五倍以下的罚款；构成犯罪的，依法追究刑事责任。")
    "违反前两款规定的，应没收涉案物品，由公安机关处警告或 1 至 15 日拘留，并可并处不超过违法所得 5 倍的罚款，构成犯罪的依法追究刑事责任；同时并列输出仅按第 1、2 款字面范围与结合第 3 款“非法制造、贩卖……证件”措辞的两项违背判定。"
    "拘留“十五日以下”按整日闭区间 [1, 15] 计（含 15 日，不含 0 日）；罚款以整数分精确计算 5 * illegalGainFen，当违法所得为 0 分时法定并处罚款上限为 0 分，不自行虚构定额兜底罚款。"
    (fun c =>
      let inP1 := decide (c.item ∈ art36p1Items.expected)
      let p1Literal := if inP1 then c.illegallyManufacturesOrSells else .negated
      let p2 := c.illegallyPossessesOrUses
      let violLiteral := c.isOtherPersonOrOrg.and (p1Literal.or p2)
      let violCombined := c.isOtherPersonOrOrg.and (c.illegallyManufacturesOrSells.or p2)
      let mainPenaltyOk := match c.proposedDetentionDays with
        | none => true  -- 警告
        | some d => decide (1 ≤ d ∧ d ≤ 15)
      let maxFine := 5 * c.illegalGainFen
      let fineOk := decide (c.proposedFineFen ≤ maxFine)
      ⟨violLiteral,
       violCombined,
       violLiteral.and c.isPublicSecurityOrganImposing,
       mainPenaltyOk,
       fineOk,
       maxFine,
       violLiteral.and c.constitutesCrime⟩)
    (supporting :=
      [.related
        (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 36) "1" "人民警察的警用标志、制式服装和警械，由国务院公安部门统一监制，会同其他有关国家机关管理，其他个人和组织不得非法制造、贩卖。")
        "第一款明确前三类物品的统一监制主体与禁止非法制造、贩卖规范。",
       .related
        (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 36) "2" "人民警察的警用标志、制式服装、警械、证件为人民警察专用，其他个人和组织不得持有和使用。")
        "第二款明确四类物品（含证件）为人民警察专用，禁止其他个人和组织持有和使用。"])
    (assumptions := ["拘留“十五日以下”解释为含本数之 1 至 15 整日；罚款金额以整数分表示，0 分代表不并处罚款。"])
    (externalFacts := ["涉案主体是否无权监制之其他个人/组织、物品类别、制造/贩卖或持有/使用事实、执法机关是否为公安机关、核定违法所得分值及是否构成犯罪。"])

/-- 第 36 条全七字段普遍刻画与全部三值字段 `.established`/`.negated` 保真定理（完整锁定全部四项 `FactStatus` 输出的 `.undetermined` 保真）。 -/
theorem art36_full_sanction_fields_iff (c : Art36ViolationCase) :
    ((art36ExclusiveItems.expected c).violatesPara1OrPara2Literal = .established ↔
      c.isOtherPersonOrOrg = .established ∧
      ((c.item ≠ .policeCredential ∧ c.illegallyManufacturesOrSells = .established) ∨
       c.illegallyPossessesOrUses = .established)) ∧
    ((art36ExclusiveItems.expected c).violatesPara1OrPara2Literal = .negated ↔
      c.isOtherPersonOrOrg = .negated ∨
      ((c.item = .policeCredential ∨ c.illegallyManufacturesOrSells = .negated) ∧
       c.illegallyPossessesOrUses = .negated)) ∧
    ((art36ExclusiveItems.expected c).violatesCombinedPara1To3 = .established ↔
      c.isOtherPersonOrOrg = .established ∧
      (c.illegallyManufacturesOrSells = .established ∨ c.illegallyPossessesOrUses = .established)) ∧
    ((art36ExclusiveItems.expected c).violatesCombinedPara1To3 = .negated ↔
      c.isOtherPersonOrOrg = .negated ∨
      (c.illegallyManufacturesOrSells = .negated ∧ c.illegallyPossessesOrUses = .negated)) ∧
    ((art36ExclusiveItems.expected c).mustConfiscateItems = .established ↔
      (art36ExclusiveItems.expected c).violatesPara1OrPara2Literal = .established ∧
      c.isPublicSecurityOrganImposing = .established) ∧
    ((art36ExclusiveItems.expected c).mustConfiscateItems = .negated ↔
      (art36ExclusiveItems.expected c).violatesPara1OrPara2Literal = .negated ∨
      c.isPublicSecurityOrganImposing = .negated) ∧
    ((art36ExclusiveItems.expected c).detentionOrWarningWithinCap = true ↔
      match c.proposedDetentionDays with
      | none => True
      | some d => 1 ≤ d ∧ d ≤ 15) ∧
    ((art36ExclusiveItems.expected c).maxConcurrentFineFen = 5 * c.illegalGainFen) ∧
    ((art36ExclusiveItems.expected c).concurrentFineWithinFiveTimesCap = true ↔
      c.proposedFineFen ≤ 5 * c.illegalGainFen) ∧
    ((art36ExclusiveItems.expected c).triggersCriminalLiability = .established ↔
      (art36ExclusiveItems.expected c).violatesPara1OrPara2Literal = .established ∧
      c.constitutesCrime = .established) ∧
    ((art36ExclusiveItems.expected c).triggersCriminalLiability = .negated ↔
      (art36ExclusiveItems.expected c).violatesPara1OrPara2Literal = .negated ∨
      c.constitutesCrime = .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · cases hi : c.item <;>
      simp [art36ExclusiveItems, art36p1Items, LegalModel.literal, hi, fs_and_est, fs_or_est]
  · cases hi : c.item <;>
      simp [art36ExclusiveItems, art36p1Items, LegalModel.literal, hi, fs_and_neg, fs_or_neg]
  · simp [art36ExclusiveItems, LegalModel.literal, fs_and_est, fs_or_est]
  · simp [art36ExclusiveItems, LegalModel.literal, fs_and_neg, fs_or_neg]
  · simp [art36ExclusiveItems, LegalModel.literal, fs_and_est]
  · simp [art36ExclusiveItems, LegalModel.literal, fs_and_neg]
  · cases hd : c.proposedDetentionDays <;> simp [art36ExclusiveItems, LegalModel.literal, hd]
  · simp [art36ExclusiveItems, LegalModel.literal]
  · simp [art36ExclusiveItems, LegalModel.literal, fs_and_est]
  · simp [art36ExclusiveItems, LegalModel.literal, fs_and_neg]

/-- 第 36 条第 3 款无违法所得时并处罚款上限坍缩为零定理（反隐藏冲突精确算术证明）：
当违法所得为 `0` 分（例如单纯非法持有、使用而无违法所得）时，法定并处罚款上限 `maxConcurrentFineFen = 0`，任何正数罚款（`proposedFineFen > 0`）均超过第 36 条第 3 款“违法所得五倍以下”上限。 -/
theorem art36p3_zero_gain_fine_cap_zero (c : Art36ViolationCase)
    (hZero : c.illegalGainFen = 0) (hPos : 0 < c.proposedFineFen) :
    (art36ExclusiveItems.expected c).maxConcurrentFineFen = 0 ∧
    (art36ExclusiveItems.expected c).concurrentFineWithinFiveTimesCap = false := by
  simp [art36ExclusiveItems, LegalModel.literal, hZero, Nat.not_le.mpr hPos]

/-- 第 36 条第 3 款拘留日数边界定理：15 日合法、0 日与 16 日超界。 -/
theorem art36p3_detention_day_bounds (c : Art36ViolationCase) :
    (art36ExclusiveItems.expected { c with proposedDetentionDays := some 15 }).detentionOrWarningWithinCap = true ∧
    (art36ExclusiveItems.expected { c with proposedDetentionDays := some 0 }).detentionOrWarningWithinCap = false ∧
    (art36ExclusiveItems.expected { c with proposedDetentionDays := some 16 }).detentionOrWarningWithinCap = false := by
  simp [art36ExclusiveItems, LegalModel.literal]

/-- 第 36 条第 1 款与第 3 款“证件”非法制造/贩卖的候选解释 A（严格按第 1 款明列三项文义）。 -/
@[legal_model] def art36LiteralPara1Candidate : LegalModel (Candidate Art36ViolationCase) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 36) "1" "人民警察的警用标志、制式服装和警械，由国务院公安部门统一监制，会同其他有关国家机关管理，其他个人和组织不得非法制造、贩卖。")
    "文义候选 A：严格遵循第 36 条第 1 款明列三项（不含“证件”），仅非法制造、贩卖警用标志/制式服装/警械落入第 1 款禁止范围。"
    "标注为 `.unverified` 待法学复核，不自动取代体系读法或《治安管理处罚法》第 52 条、《刑法》相关罪名适用。"
    { id := "cn_04_023_art36_literal_para1"
      provisionId := "cn_04_023#art36"
      methods := [.literal]
      basis := { kind := .statutoryText
                 sourceTitle := "《中华人民共和国人民警察法》（2012修正）第36条第1款"
                 effectiveDate := some 20130101
                 scopeNote := "第1款仅列警用标志、制式服装、警械三项，未列证件。" }
      status := .unverified
      applies := fun c => c.isOtherPersonOrOrg = .established
      holds := fun c => (art36ExclusiveItems.expected c).violatesPara1OrPara2Literal = .established }

/-- 第 36 条第 1 款与第 3 款“证件”非法制造/贩卖的候选解释 B（结合第 3 款“非法制造、贩卖……证件”措辞的体系读法）。 -/
@[legal_model] def art36SystematicPara3Candidate : LegalModel (Candidate Art36ViolationCase) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 36) "3" "违反前两款规定的，没收非法制造、贩卖、持有、使用的人民警察警用标志、制式服装、警械、证件，由公安机关处十五日以下拘留或者警告，可以并处违法所得五倍以下的罚款；构成犯罪的，依法追究刑事责任。")
    "体系候选 B：结合第 36 条第 3 款没收列举中“非法制造、贩卖……证件”的表述，将非法制造、贩卖证件一并纳入第 36 条违背范围。"
    "标注为 `.unverified` 待法学复核，用于与候选 A 并列呈现文义/体系张力。"
    { id := "cn_04_023_art36_systematic_para3"
      provisionId := "cn_04_023#art36"
      methods := [.systematic]
      basis := { kind := .statutoryText
                 sourceTitle := "《中华人民共和国人民警察法》（2012修正）第36条第1–3款"
                 effectiveDate := some 20130101
                 scopeNote := "第3款并列提及非法制造、贩卖、持有、使用与四类物品（含证件）。" }
      status := .unverified
      applies := fun c => c.isOtherPersonOrOrg = .established
      holds := fun c => (art36ExclusiveItems.expected c).violatesCombinedPara1To3 = .established }

/-- 第 36 条“证件”非法制造/贩卖精确分歧域与非空真分歧定理：
两候选仅在且恰在涉案标的为“证件”、存在非法制造/贩卖且非法持有/使用未确证时产生分歧（对其余三类物品两候选完全一致），且存在可达非空真 `DisagreeOn` 见证。 -/
theorem art36_credentials_manufacture_disagree :
    (∀ c : Art36ViolationCase, c.isOtherPersonOrOrg = .established →
      ((art36LiteralPara1Candidate.expected.holds c ∧ ¬art36SystematicPara3Candidate.expected.holds c) ∨
       (art36SystematicPara3Candidate.expected.holds c ∧ ¬art36LiteralPara1Candidate.expected.holds c) ↔
        c.item = .policeCredential ∧ c.illegallyManufacturesOrSells = .established ∧
        c.illegallyPossessesOrUses ≠ .established)) ∧
    DisagreeOn
      (fun c => c.isOtherPersonOrOrg = .established)
      art36LiteralPara1Candidate.expected.holds
      art36SystematicPara3Candidate.expected.holds := by
  constructor
  · intro c horg
    cases hi : c.item <;>
      cases hm : c.illegallyManufacturesOrSells <;>
      cases hp : c.illegallyPossessesOrUses <;>
      simp [art36LiteralPara1Candidate, art36SystematicPara3Candidate, art36ExclusiveItems,
        art36p1Items, LegalModel.literal, horg, hi, hm, hp, FactStatus.or, FactStatus.and]
  · refine ⟨
      { isOtherPersonOrOrg := .established
        item := .policeCredential
        illegallyManufacturesOrSells := .established
        illegallyPossessesOrUses := .negated
        isPublicSecurityOrganImposing := .established
        proposedDetentionDays := some 10
        illegalGainFen := 10000
        proposedFineFen := 50000
        constitutesCrime := .negated },
      rfl, Or.inr ⟨?_, ?_⟩⟩
    · simp [art36SystematicPara3Candidate, art36ExclusiveItems, LegalModel.literal, FactStatus.or, FactStatus.and]
    · simp [art36LiteralPara1Candidate, art36ExclusiveItems, art36p1Items, LegalModel.literal, FactStatus.or, FactStatus.and]

/-! ## 第三十七条至第四十一条：经费预算、基础设施规划、装备现代化、薪酬津贴与优抚 -/

/-- 第 37 条经费预算保障核验输入。 -/
@[legal_model] structure Art37FundingCase where
  followsAuthorityDivisionPrinciple : FactStatus
  includedInCentralBudget : FactStatus
  includedInLocalBudget : FactStatus

/-- 第 37 条经费保障模型：按事权划分原则分别列入中央和地方财政预算。 -/
@[legal_model] def art37PoliceFunding : LegalModel (Art37FundingCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 37) "1" "国家保障人民警察的经费。人民警察的经费，按照事权划分的原则，分别列入中央和地方的财政预算。")
    "人民警察经费须按事权划分原则，分别纳入中央与地方财政预算保障。"
    "具体中央与地方事权划分比例另依财政体制规范确定。"
    (fun c =>
      FactStatus.all [c.followsAuthorityDivisionPrinciple, c.includedInCentralBudget, c.includedInLocalBudget])
    (externalFacts := ["是否遵循事权划分原则及中央、地方财政预算列入情况。"])

/-- 第 37 条充要与否定保真定理。 -/
theorem art37_funding_iff (c : Art37FundingCase) :
    (art37PoliceFunding.expected c = .established ↔
      c.followsAuthorityDivisionPrinciple = .established ∧
      c.includedInCentralBudget = .established ∧ c.includedInLocalBudget = .established) ∧
    (art37PoliceFunding.expected c = .negated ↔
      c.followsAuthorityDivisionPrinciple = .negated ∨
      c.includedInCentralBudget = .negated ∨ c.includedInLocalBudget = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art37PoliceFunding, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art37PoliceFunding, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 38 条明列的六类警务必需基础设施。 -/
@[legal_model, legal_non_action] inductive PoliceInfrastructure where
  | communications    -- 通讯
  | trainingFacility  -- 训练设施
  | transportation    -- 交通
  | fireFacility      -- 消防
  | policeStation     -- 派出所
  | detentionFacility -- 监管场所
  deriving DecidableEq, Repr

@[legal_model] def art38InfrastructureList : LegalModel (List PoliceInfrastructure) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 38) "1" "人民警察工作所必需的通讯、训练设施和交通、消防以及派出所、监管场所等基础设施建设，各级人民政府应当列入基本建设规划和城乡建设总体规划。")
    "第 38 条明列六类警务必需基础设施（文末“等”保留其他必需基础设施空间），均须纳入基本建设规划与城乡建设总体规划。"
    "不自动决定具体工程立项审批与用地指标。"
    [.communications, .trainingFacility, .transportation, .fireFacility, .policeStation, .detentionFacility]

@[legal_model] def art38InfrastructureTerms : EnumerationMapping art38InfrastructureList :=
  art38InfrastructureList.mapAtoms
    [("通讯", .communications),
     ("训练设施", .trainingFacility),
     ("交通", .transportation),
     ("消防", .fireFacility),
     ("派出所", .policeStation),
     ("监管场所", .detentionFacility)]

/-- 第 38 条基础设施双规划纳入核验输入。 -/
@[legal_model] structure Art38PlanningCase where
  facility : PoliceInfrastructure
  essentialForPoliceWork : FactStatus
  inCapitalConstructionPlan : FactStatus
  inUrbanRuralMasterPlan : FactStatus

/-- 第 38 条双规划保障模型：须同时列入基本建设规划和城乡建设总体规划（两项规划均须覆盖）。 -/
@[legal_model] def art38InfrastructurePlanning : LegalModel (Art38PlanningCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 38) "1" "人民警察工作所必需的通讯、训练设施和交通、消防以及派出所、监管场所等基础设施建设，各级人民政府应当列入基本建设规划和城乡建设总体规划。")
    "各级人民政府对警务工作所必需的六类明列基础设施，须同时列入基本建设规划和城乡建设总体规划。"
    "仅核对双规划纳入义务，不评估规划资金落实比例。"
    (fun c =>
      let listed := FactStatus.ofBool (decide (c.facility ∈ art38InfrastructureList.expected))
      FactStatus.all [listed, c.essentialForPoliceWork, c.inCapitalConstructionPlan, c.inUrbanRuralMasterPlan])
    (externalFacts := ["是否属警务工作所必需及两项规划实际列入情况。"])

/-- 第 38 条充要与否定保真定理。 -/
theorem art38_planning_iff (c : Art38PlanningCase) :
    (art38InfrastructurePlanning.expected c = .established ↔
      c.essentialForPoliceWork = .established ∧
      c.inCapitalConstructionPlan = .established ∧ c.inUrbanRuralMasterPlan = .established) ∧
    (art38InfrastructurePlanning.expected c = .negated ↔
      c.essentialForPoliceWork = .negated ∨
      c.inCapitalConstructionPlan = .negated ∨ c.inUrbanRuralMasterPlan = .negated) := by
  cases hf : c.facility <;>
    simp [art38InfrastructurePlanning, art38InfrastructureList, LegalModel.literal,
      hf, FactStatus.ofBool, FactStatus.all, fs_and_est, fs_and_neg]

/-- 第 39 条警务装备现代化与科技成果推广应用核验输入。 -/
@[legal_model] structure Art39ModernizationCase where
  strengthensEquipmentModernization : FactStatus
  promotesAndAppliesAdvancedTech : FactStatus

/-- 第 39 条装备现代化模型。 -/
@[legal_model] def art39EquipmentModernization : LegalModel (Art39ModernizationCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 39) "1" "国家加强人民警察装备的现代化建设，努力推广、应用先进的科技成果。")
    "第 39 条规定国家加强警务装备现代化建设及推广应用先进科技成果两项并列保障义务。"
    "属国家保障政策性条款，不直接创设具体装备采购标准。"
    (fun c => c.strengthensEquipmentModernization.and c.promotesAndAppliesAdvancedTech)
    (externalFacts := ["装备现代化建设推进及先进科技成果推广应用事实。"])

/-- 第 39 条充要与否定保真定理。 -/
theorem art39_modernization_iff (c : Art39ModernizationCase) :
    (art39EquipmentModernization.expected c = .established ↔
      c.strengthensEquipmentModernization = .established ∧
      c.promotesAndAppliesAdvancedTech = .established) ∧
    (art39EquipmentModernization.expected c = .negated ↔
      c.strengthensEquipmentModernization = .negated ∨
      c.promotesAndAppliesAdvancedTech = .negated) := by
  simp [art39EquipmentModernization, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 40 条工资与四项津补贴福利待遇核验输入。 -/
@[legal_model] structure Art40CompensationCase where
  isPeoplePolice : FactStatus
  civilServantSalarySystem : FactStatus
  rankAllowance : FactStatus
  otherAllowancesAndSubsidies : FactStatus
  insuranceAndWelfare : FactStatus

/-- 第 40 条薪酬福利全项保障模型。 -/
@[legal_model] def art40SalaryAndBenefits : LegalModel (Art40CompensationCase → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 40) "1" "人民警察实行国家公务员的工资制度，并享受国家规定的警衔津贴和其他津贴、补贴以及保险福利待遇。")
    "人民警察实行国家公务员的工资制度，并同时享受警衔津贴、其他津贴补贴与保险福利待遇。"
    "具体津补贴标准由国家财政与人事部门另行规定。"
    (fun c =>
      FactStatus.all
        [c.isPeoplePolice, c.civilServantSalarySystem, c.rankAllowance,
         c.otherAllowancesAndSubsidies, c.insuranceAndWelfare])
    (externalFacts := ["人民警察身份及公务员薪酬、警衔津贴、其他津补贴与保险福利落实事实。"])

/-- 第 40 条充要与否定保真定理。 -/
theorem art40_salary_benefits_iff (c : Art40CompensationCase) :
    (art40SalaryAndBenefits.expected c = .established ↔
      c.isPeoplePolice = .established ∧ c.civilServantSalarySystem = .established ∧
      c.rankAllowance = .established ∧ c.otherAllowancesAndSubsidies = .established ∧
      c.insuranceAndWelfare = .established) ∧
    (art40SalaryAndBenefits.expected c = .negated ↔
      c.isPeoplePolice = .negated ∨ c.civilServantSalarySystem = .negated ∨
      c.rankAllowance = .negated ∨ c.otherAllowancesAndSubsidies = .negated ∨
      c.insuranceAndWelfare = .negated) := by
  refine ⟨?_, ?_⟩
  · simp [art40SalaryAndBenefits, LegalModel.literal, FactStatus.all_eq_established_iff]
  · simp [art40SalaryAndBenefits, LegalModel.literal, FactStatus.all, fs_and_neg]

/-- 第 41 条因公致残、牺牲或病故同现役军人优抚核验输入。 -/
@[legal_model] structure Art41MilitaryParityCase where
  isPeoplePolice : FactStatus
  disabledOnDuty : FactStatus
  sacrificedOnDuty : FactStatus
  diedOfIllness : FactStatus

/-- 第 41 条两款结果：本人同因公致残现役军人优抚、家属同因公牺牲/病故现役军人家属优抚。 -/
@[legal_model] structure Art41Result where
  officerMilitaryDisabilityParity : FactStatus
  familyMilitaryDeathParity : FactStatus
  deriving DecidableEq, Repr

/-- 第 41 条双款优抚同权模型。 -/
@[legal_model] def art41MilitaryParityRelief : LegalModel (Art41MilitaryParityCase → Art41Result) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 41) "1" "人民警察因公致残的，与因公致残的现役军人享受国家同样的抚恤和优待。")
    "因公致残触发人民警察本人与因公致残现役军人同等待遇；因公牺牲或者病故触发其家属与相应现役军人家属同等待遇。"
    "非因公致残不落入第 41 条第 1 款，但第 2 款显式涵盖“病故”情形。"
    (fun c =>
      ⟨c.isPeoplePolice.and c.disabledOnDuty,
       c.isPeoplePolice.and (c.sacrificedOnDuty.or c.diedOfIllness)⟩)
    (supporting := [.related
      (SourceText.inEdition ⟨"cn_04_023", "2013-01-01"⟩ (.ordinary 41) "2" "人民警察因公牺牲或者病故的，其家属与因公牺牲或者病故的现役军人家属享受国家同样的抚恤和优待。")
      "第二款将因公牺牲与病故人民警察家属均纳入同现役军人家属抚恤优待范围。"])
    (externalFacts := ["人民警察身份、因公致残认定、因公牺牲认定或病故事实。"])

/-- 第 41 条全字段充要与否定保真定理。 -/
theorem art41_military_parity_iff (c : Art41MilitaryParityCase) :
    ((art41MilitaryParityRelief.expected c).officerMilitaryDisabilityParity = .established ↔
      c.isPeoplePolice = .established ∧ c.disabledOnDuty = .established) ∧
    ((art41MilitaryParityRelief.expected c).officerMilitaryDisabilityParity = .negated ↔
      c.isPeoplePolice = .negated ∨ c.disabledOnDuty = .negated) ∧
    ((art41MilitaryParityRelief.expected c).familyMilitaryDeathParity = .established ↔
      c.isPeoplePolice = .established ∧ (c.sacrificedOnDuty = .established ∨ c.diedOfIllness = .established)) ∧
    ((art41MilitaryParityRelief.expected c).familyMilitaryDeathParity = .negated ↔
      c.isPeoplePolice = .negated ∨ (c.sacrificedOnDuty = .negated ∧ c.diedOfIllness = .negated)) := by
  simp [art41MilitaryParityRelief, LegalModel.literal, fs_and_est, fs_or_est, fs_and_neg, fs_or_neg]

end CnLaw.Semantics.Administrative.PeoplePolice.DutiesOrgAndGuarantees
