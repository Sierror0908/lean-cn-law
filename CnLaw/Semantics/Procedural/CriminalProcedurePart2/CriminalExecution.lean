import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》执行程序（第259–276条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第四编执行全部 18 条（第259–276条）。
- 建模要点：
  1. 第259–263条生效裁判三类来源、一审无罪免刑当即释放、死刑七日交付执行及三项法定停止执行（含怀孕改判与一二项重签命令）及禁止示众；
  2. 第264条十日送达交付执行、剩余刑期三个月以下由看守所代为执行、未成年犯管教所及刑满释放证明；
  3. 第265–268条暂予监外执行三项条件（无期徒刑仅限第2项怀孕哺乳）、社会危险性/自伤自残硬性排除保外就医、一个月检察异议核查、三项收监及贿赂/脱逃期间不计入执行刑期；
  4. 第269–276条社区矫正、剥夺政治权利、罚金强制缴纳与灾祸减免、没收财产、服刑再犯/漏罪移送、减刑假释二十日纠正意见与一个月另组合议庭终局裁定、申诉转请及检察监督。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.CriminalExecution

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第259–264条：生效依据、无罪释放、死刑执行与交付执行分工 -/

/-- 第259条第2款明列的三类已发生法律效力的判决和裁定。 -/
@[legal_model, legal_non_action] inductive Art259EffectiveKind where
  | expiredAppealProtestPeriod
  | finalInstanceDecision
  | approvedDeathOrReprieveJudgment
  deriving DecidableEq, Repr

/-- 第259条生效裁判类型清单。 -/
@[legal_model] def art259EffectiveKinds : LegalModel (List Art259EffectiveKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 259, "2"⟩, "下列判决和裁定是发生法律效力的判决和裁定："⟩
    "判决和裁定须满足三类法定生效条件之一方发生法律效力并进入执行程序。"
    "与第259条第1款“在发生法律效力后执行”联立核验。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 259, "1"⟩, "判决和裁定在发生法律效力后执行。"⟩ "第1款生效后执行原则。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 259, "2.1"⟩, "（一）已过法定期限没有上诉、抗诉的判决和裁定；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 259, "2.2"⟩, "（二）终审的判决和裁定；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 259, "2.3"⟩, "（三）最高人民法院核准的死刑的判决和高级人民法院核准的死刑缓期二年执行的判决。"⟩ "第三项。"])
    [.expiredAppealProtestPeriod, .finalInstanceDecision, .approvedDeathOrReprieveJudgment]

/-- 第259条生效裁判词项映射。 -/
@[legal_model] def art259EffectiveKindTerms :
    LegalModel.EnumerationMapping art259EffectiveKinds :=
  art259EffectiveKinds.mapAtoms [
    ("已过法定期限没有上诉、抗诉的判决和裁定", .expiredAppealProtestPeriod),
    ("终审的判决和裁定", .finalInstanceDecision),
    ("最高人民法院核准的死刑的判决和高级人民法院核准的死刑缓期二年执行的判决", .approvedDeathOrReprieveJudgment)
  ]

/-- 第259条：裁判是否已发生法律效力并具备执行前提。 -/
@[legal_model] def art259ExecutableJudgment :
    LegalModel ((Art259EffectiveKind → FactStatus) → FactStatus) :=
  LegalModel.literal
    art259EffectiveKinds.reading.source
    "三类生效依据满足其一即发生法律效力并可交付执行。"
    "全部否定时不得交付执行。"
    (externalFacts := ["分别是否属于第259条第2款三类生效裁判。"])
    (fun holds => anyStatus (art259EffectiveKinds.expected.map holds))

/-- 第259条全称充要刻画。 -/
theorem art259_executable_judgment_iff (h : Art259EffectiveKind → FactStatus) :
    (art259ExecutableJudgment.expected h = .established ↔
      h .expiredAppealProtestPeriod = .established ∨
      h .finalInstanceDecision = .established ∨
      h .approvedDeathOrReprieveJudgment = .established) ∧
    (art259ExecutableJudgment.expected h = .negated ↔
      h .expiredAppealProtestPeriod = .negated ∧
      h .finalInstanceDecision = .negated ∧
      h .approvedDeathOrReprieveJudgment = .negated) := by
  simp [art259ExecutableJudgment, art259EffectiveKinds, anyStatus,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第260条：一审判决无罪或免除刑事处罚且被告人在押的，宣判后应当立即释放。 -/
@[legal_model] def art260AcquittalImmediateRelease :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 260, "1"⟩, "第一审人民法院判决被告人无罪、免除刑事处罚的，如果被告人在押，在宣判后应当立即释放。"⟩
    "一审宣判无罪或免除刑事处罚且被告人在押时，无须等待判决生效即触发宣判后立即释放义务。"
    "区分于第259条生效后执行原则，构成无罪/免刑羁押立即解除特别规则。"
    (externalFacts := ["一审判决无罪、一审判决免除刑事处罚、被告人在押。"])
    (fun acquitted exemptPenalty inCustody => (acquitted.or exemptPenalty).and inCustody)

/-- 第260条全称充要刻画。 -/
theorem art260_acquittal_release_iff (a e c : FactStatus) :
    (art260AcquittalImmediateRelease.expected a e c = .established ↔
      (a = .established ∨ e = .established) ∧ c = .established) ∧
    (art260AcquittalImmediateRelease.expected a e c = .negated ↔
      (a = .negated ∧ e = .negated) ∨ c = .negated) := by
  simp [art260AcquittalImmediateRelease, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第261条死刑执行命令与死缓期满处理输入。 -/
@[legal_model] structure Art261DeathOrderAndReprieveFacts where
  spcImmediateDeathApproved : FactStatus
  spcPresidentSignedOrder : FactStatus
  isDeathReprieve : FactStatus
  reprievePeriodExpired : FactStatus
  committedIntentionalCrime : FactStatus
  seriousCircumstancesVerified : FactStatus
  executedDeathForIntentionalCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第261条四项输出：最高院院长签发死刑执行命令完备、死缓期满无故意犯罪报高院减刑、死缓故意犯罪情节恶劣查实报最高院执行死刑、故意犯罪未执行死刑重算死缓期并报最高院备案。 -/
@[legal_auxiliary "第261条死刑命令与死缓处理四输出结构"]
structure Art261DeathOrderAndReprieveOutcome where
  deathExecutionOrderValid : FactStatus
  mustSubmitReprieveCommutationToHighCourt : FactStatus
  mustSubmitToSpcForDeathExecution : FactStatus
  mustRecalculateReprieveAndReportSpc : FactStatus
  deriving DecidableEq, Repr

/-- 第261条第1、2款：最高院院长签发执行死刑命令及死缓二年期满减刑、故意犯罪执行死刑或重算死缓期备案。 -/
@[legal_model] def art261DeathOrderAndReprieve :
    LegalModel (Art261DeathOrderAndReprieveFacts → Art261DeathOrderAndReprieveOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 261, "1"⟩, "最高人民法院判处和核准的死刑立即执行的判决，应当由最高人民法院院长签发执行死刑的命令。"⟩
    "死刑立即执行须由最高院院长签发执行命令；死缓期满无故意犯罪报高院裁定减刑；故意犯罪情节恶劣查实报最高院核准执行死刑；故意犯罪未执行死刑则重算死缓期并报最高院备案。"
    "清晰区分死缓期间三种法定去向。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 261, "2"⟩, "被判处死刑缓期二年执行的罪犯，在死刑缓期执行期间，如果没有故意犯罪，死刑缓期执行期满，应当予以减刑的，由执行机关提出书面意见，报请高级人民法院裁定；如果故意犯罪，情节恶劣，查证属实，应当执行死刑的，由高级人民法院报请最高人民法院核准；对于故意犯罪未执行死刑的，死刑缓期执行的期间重新计算，并报最高人民法院备案。"⟩
        "第261条第2款死缓期满减刑、执行死刑与重算死缓期。"])
    (externalFacts := ["最高院判处或核准死刑立即执行、最高院院长签发执行命令、属死缓罪犯、死缓期满、故意犯罪、情节恶劣查证属实、执行死刑。"])
    (fun f =>
      ⟨f.spcImmediateDeathApproved.and f.spcPresidentSignedOrder,
       f.isDeathReprieve.and (f.reprievePeriodExpired.and f.committedIntentionalCrime.not),
       f.isDeathReprieve.and (f.committedIntentionalCrime.and f.seriousCircumstancesVerified),
       f.isDeathReprieve.and (f.committedIntentionalCrime.and f.executedDeathForIntentionalCrime.not)⟩)

/-- 第261条全称充要刻画。 -/
theorem art261_death_order_reprieve_iff (f : Art261DeathOrderAndReprieveFacts) :
    ((art261DeathOrderAndReprieve.expected f).deathExecutionOrderValid = .established ↔
      f.spcImmediateDeathApproved = .established ∧ f.spcPresidentSignedOrder = .established) ∧
    ((art261DeathOrderAndReprieve.expected f).deathExecutionOrderValid = .negated ↔
      f.spcImmediateDeathApproved = .negated ∨ f.spcPresidentSignedOrder = .negated) ∧
    ((art261DeathOrderAndReprieve.expected f).mustSubmitReprieveCommutationToHighCourt = .established ↔
      f.isDeathReprieve = .established ∧ f.reprievePeriodExpired = .established ∧
      f.committedIntentionalCrime = .negated) ∧
    ((art261DeathOrderAndReprieve.expected f).mustSubmitReprieveCommutationToHighCourt = .negated ↔
      f.isDeathReprieve = .negated ∨ f.reprievePeriodExpired = .negated ∨
      f.committedIntentionalCrime = .established) ∧
    ((art261DeathOrderAndReprieve.expected f).mustSubmitToSpcForDeathExecution = .established ↔
      f.isDeathReprieve = .established ∧ f.committedIntentionalCrime = .established ∧
      f.seriousCircumstancesVerified = .established) ∧
    ((art261DeathOrderAndReprieve.expected f).mustSubmitToSpcForDeathExecution = .negated ↔
      f.isDeathReprieve = .negated ∨ f.committedIntentionalCrime = .negated ∨
      f.seriousCircumstancesVerified = .negated) ∧
    ((art261DeathOrderAndReprieve.expected f).mustRecalculateReprieveAndReportSpc = .established ↔
      f.isDeathReprieve = .established ∧ f.committedIntentionalCrime = .established ∧
      f.executedDeathForIntentionalCrime = .negated) ∧
    ((art261DeathOrderAndReprieve.expected f).mustRecalculateReprieveAndReportSpc = .negated ↔
      f.isDeathReprieve = .negated ∨ f.committedIntentionalCrime = .negated ∨
      f.executedDeathForIntentionalCrime = .established) := by
  simp [art261DeathOrderAndReprieve, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第262条第1款明列的应当停止执行死刑的三项情形。 -/
@[legal_model, legal_non_action] inductive Art262DeathStayGround where
  | possibleJudgmentError
  | majorDisclosureOrMeritNeedingRevision
  | convictIsPregnant
  deriving DecidableEq, Repr

/-- 第262条停止执行死刑三项情形清单。 -/
@[legal_model] def art262DeathStayGrounds : LegalModel (List Art262DeathStayGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 262, "1"⟩, "下级人民法院接到最高人民法院执行死刑的命令后，应当在七日以内交付执行。但是发现有下列情形之一的，应当停止执行，并且立即报告最高人民法院，由最高人民法院作出裁定："⟩
    "接到执行死刑命令后七日内交付执行；发现可能错误、重大揭发立功或罪犯正在怀孕三项情形之一必须停止执行并立即报最高院裁定。"
    "第1、2项原因消失须重请最高院院长签发命令；第3项怀孕须报最高院依法改判。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 262, "1.1"⟩, "（一）在执行前发现判决可能有错误的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 262, "1.2"⟩, "（二）在执行前罪犯揭发重大犯罪事实或者有其他重大立功表现，可能需要改判的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 262, "1.3"⟩, "（三）罪犯正在怀孕。"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 262, "2"⟩, "前款第一项、第二项停止执行的原因消失后，必须报请最高人民法院院长再签发执行死刑的命令才能执行；由于前款第三项原因停止执行的，应当报请最高人民法院依法改判。"⟩
        "第2款后续处理分流。"])
    [.possibleJudgmentError, .majorDisclosureOrMeritNeedingRevision, .convictIsPregnant]

/-- 第262条停止执行死刑词项映射。 -/
@[legal_model] def art262DeathStayGroundTerms :
    LegalModel.EnumerationMapping art262DeathStayGrounds :=
  art262DeathStayGrounds.mapAtoms [
    ("在执行前发现判决可能有错误的", .possibleJudgmentError),
    ("在执行前罪犯揭发重大犯罪事实或者有其他重大立功表现，可能需要改判的", .majorDisclosureOrMeritNeedingRevision),
    ("罪犯正在怀孕", .convictIsPregnant)
  ]

/-- 第262条死刑七日交付执行与三项停止执行分流输入。 -/
@[legal_model] structure Art262DeathStayFacts where
  daysSinceOrderReceived : Option Nat
  stayGroundHolds : Art262DeathStayGround → FactStatus
  item1Or2ReasonDisappeared : FactStatus

/-- 第262条四项输出：无停止事由且七日内交付执行合限、必须停止执行并立即报最高院、第1/2项消失须重请院长签发命令、第3项怀孕须报最高院依法改判。 -/
@[legal_auxiliary "第262条死刑交付与停止执行四输出结构"]
structure Art262DeathStayOutcome where
  executeWithin7DaysLawful : FactStatus
  mustStayAndReportSpc : FactStatus
  requiresNewPresidentOrderAfterDisappearance : FactStatus
  mustReportSpcForSentenceRevision : FactStatus
  deriving DecidableEq, Repr

/-- 第262条第1、2款：七日交付执行、三项法定停止执行、一二项消失重请命令及三项怀孕报请改判。 -/
@[legal_model] def art262DeathExecutionAndStay :
    LegalModel (Art262DeathStayFacts → Art262DeathStayOutcome) :=
  LegalModel.literal
    art262DeathStayGrounds.reading.source
    "三项停止事由全部否定且在7日内方可依法交付执行；任一事由成立必须停止并报最高院；第1、2项原因消失仍不可直接执行而须重请最高院院长再签发命令；第3项怀孕须报请最高院依法改判。"
    "准确锁定第2款两类不同后续后果。"
    (externalFacts := ["接到命令后日数、三项停止执行事由、第1或第2项停止执行原因已消失。"])
    (fun f =>
      let anyStay := anyStatus (art262DeathStayGrounds.expected.map f.stayGroundHolds)
      let item12 := (f.stayGroundHolds .possibleJudgmentError).or
        (f.stayGroundHolds .majorDisclosureOrMeritNeedingRevision)
      ⟨(withinLimit 7 f.daysSinceOrderReceived).and anyStay.not,
       anyStay,
       item12.and f.item1Or2ReasonDisappeared,
       f.stayGroundHolds .convictIsPregnant⟩)

/-- 第262条全称充要刻画。 -/
theorem art262_death_execution_stay_iff (f : Art262DeathStayFacts) :
    ((art262DeathExecutionAndStay.expected f).executeWithin7DaysLawful = .established ↔
      (∃ d, f.daysSinceOrderReceived = some d ∧ d ≤ 7) ∧
      f.stayGroundHolds .possibleJudgmentError = .negated ∧
      f.stayGroundHolds .majorDisclosureOrMeritNeedingRevision = .negated ∧
      f.stayGroundHolds .convictIsPregnant = .negated) ∧
    ((art262DeathExecutionAndStay.expected f).executeWithin7DaysLawful = .negated ↔
      (∃ d, f.daysSinceOrderReceived = some d ∧ 7 < d) ∨
      f.stayGroundHolds .possibleJudgmentError = .established ∨
      f.stayGroundHolds .majorDisclosureOrMeritNeedingRevision = .established ∨
      f.stayGroundHolds .convictIsPregnant = .established) ∧
    ((art262DeathExecutionAndStay.expected f).mustStayAndReportSpc = .established ↔
      f.stayGroundHolds .possibleJudgmentError = .established ∨
      f.stayGroundHolds .majorDisclosureOrMeritNeedingRevision = .established ∨
      f.stayGroundHolds .convictIsPregnant = .established) ∧
    ((art262DeathExecutionAndStay.expected f).mustStayAndReportSpc = .negated ↔
      f.stayGroundHolds .possibleJudgmentError = .negated ∧
      f.stayGroundHolds .majorDisclosureOrMeritNeedingRevision = .negated ∧
      f.stayGroundHolds .convictIsPregnant = .negated) ∧
    ((art262DeathExecutionAndStay.expected f).requiresNewPresidentOrderAfterDisappearance = .established ↔
      (f.stayGroundHolds .possibleJudgmentError = .established ∨
       f.stayGroundHolds .majorDisclosureOrMeritNeedingRevision = .established) ∧
      f.item1Or2ReasonDisappeared = .established) ∧
    ((art262DeathExecutionAndStay.expected f).requiresNewPresidentOrderAfterDisappearance = .negated ↔
      (f.stayGroundHolds .possibleJudgmentError = .negated ∧
       f.stayGroundHolds .majorDisclosureOrMeritNeedingRevision = .negated) ∨
      f.item1Or2ReasonDisappeared = .negated) ∧
    ((art262DeathExecutionAndStay.expected f).mustReportSpcForSentenceRevision = .established ↔
      f.stayGroundHolds .convictIsPregnant = .established) ∧
    ((art262DeathExecutionAndStay.expected f).mustReportSpcForSentenceRevision = .negated ↔
      f.stayGroundHolds .convictIsPregnant = .negated) := by
  simp [art262DeathExecutionAndStay, art262DeathStayGrounds, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第263条死刑临场监督、验明正身、禁止示众与事后报告通知输入。 -/
@[legal_model] structure Art263DeathExecutionProcedureFacts where
  notifiedProcuratorateForSupervision : FactStatus
  verifiedIdentityAndAskedLastWords : FactStatus
  possibleErrorFoundBeforeExecution : FactStatus
  announcedPublicly : FactStatus
  paradedPublicly : FactStatus
  minutesReportSpcAndNotifyFamily : FactStatus
  deriving DecidableEq, Repr

/-- 第263条四项输出：执行前监督验明合规、临刑发现错误须暂停报最高院、公布且不示众合规、笔录报告最高院及通知家属合规。 -/
@[legal_auxiliary "第263条死刑执行程序四输出结构"]
structure Art263DeathExecutionProcedureOutcome where
  preExecutionProcedureCompliant : FactStatus
  mustPauseAndReportSpc : FactStatus
  publicAnnouncementNoParadeCompliant : FactStatus
  postExecutionDutyCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第263条第1–7款：临场监督通知、枪决/注射及场所、验明正身与临刑纠错暂停、公布不示众、笔录报告与通知家属。 -/
@[legal_model] def art263DeathExecutionProcedure :
    LegalModel (Art263DeathExecutionProcedureFacts → Art263DeathExecutionProcedureOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 263, "1"⟩, "人民法院在交付执行死刑前，应当通知同级人民检察院派员临场监督。"⟩
    "死刑执行须具备事前通知检察院临场监督、验明正身讯问遗言信札、公布且严禁示众、事后制作笔录报最高院并通知家属等程序要件；临刑发现可能错误须暂停执行报最高院裁定。"
    "全面覆盖第263条七款核心强制义务。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 263, "2"⟩, "死刑采用枪决或者注射等方法执行。"⟩ "第2款执行方法。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 263, "3"⟩, "死刑可以在刑场或者指定的羁押场所内执行。"⟩ "第3款执行场所。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 263, "4"⟩, "指挥执行的审判人员，对罪犯应当验明正身，讯问有无遗言、信札，然后交付执行人员执行死刑。在执行前，如果发现可能有错误，应当暂停执行，报请最高人民法院裁定。"⟩ "第4款验明正身与临刑暂停。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 263, "5"⟩, "执行死刑应当公布，不应示众。"⟩ "第5款公布不示众。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 263, "6"⟩, "执行死刑后，在场书记员应当写成笔录。交付执行的人民法院应当将执行死刑情况报告最高人民法院。"⟩ "第6款笔录与报告。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 263, "7"⟩, "执行死刑后，交付执行的人民法院应当通知罪犯家属。"⟩ "第7款通知家属。"])
    (externalFacts := ["通知同级检察院临场监督、验明正身并讯问遗言信札、执行前发现可能有错误、已公布、存在示众行为、笔录报告最高院并通知家属。"])
    (fun f =>
      ⟨f.notifiedProcuratorateForSupervision.and f.verifiedIdentityAndAskedLastWords,
       f.possibleErrorFoundBeforeExecution,
       f.announcedPublicly.and f.paradedPublicly.not,
       f.minutesReportSpcAndNotifyFamily⟩)

/-- 第263条全称充要刻画。 -/
theorem art263_death_execution_procedure_iff (f : Art263DeathExecutionProcedureFacts) :
    ((art263DeathExecutionProcedure.expected f).preExecutionProcedureCompliant = .established ↔
      f.notifiedProcuratorateForSupervision = .established ∧ f.verifiedIdentityAndAskedLastWords = .established) ∧
    ((art263DeathExecutionProcedure.expected f).preExecutionProcedureCompliant = .negated ↔
      f.notifiedProcuratorateForSupervision = .negated ∨ f.verifiedIdentityAndAskedLastWords = .negated) ∧
    ((art263DeathExecutionProcedure.expected f).mustPauseAndReportSpc = .established ↔
      f.possibleErrorFoundBeforeExecution = .established) ∧
    ((art263DeathExecutionProcedure.expected f).mustPauseAndReportSpc = .negated ↔
      f.possibleErrorFoundBeforeExecution = .negated) ∧
    ((art263DeathExecutionProcedure.expected f).publicAnnouncementNoParadeCompliant = .established ↔
      f.announcedPublicly = .established ∧ f.paradedPublicly = .negated) ∧
    ((art263DeathExecutionProcedure.expected f).publicAnnouncementNoParadeCompliant = .negated ↔
      f.announcedPublicly = .negated ∨ f.paradedPublicly = .established) ∧
    ((art263DeathExecutionProcedure.expected f).postExecutionDutyCompliant = .established ↔
      f.minutesReportSpcAndNotifyFamily = .established) ∧
    ((art263DeathExecutionProcedure.expected f).postExecutionDutyCompliant = .negated ↔
      f.minutesReportSpcAndNotifyFamily = .negated) := by
  simp [art263DeathExecutionProcedure, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第264条交付执行十日送达与执行场所分工输入（剩余刑期三个月以下采用精确 `TimePeriod` 比较）。 -/
@[legal_model] structure Art264ExecutionDeliveryFacts where
  daysToServeExecutionDocs : Option Nat
  isJuvenileConvict : FactStatus
  isFixedImprisonment : FactStatus
  deliveryDate : Ymd
  sentenceExpiryDate : Ymd
  isCriminalDetention : FactStatus
  sentenceCompleted : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第264条五项输出：生效后十日内送达执行文书、看守所代为执行（成年有期徒刑且剩余刑期≤3个月）、未成年犯管教所执行、拘役由公安机关执行、刑满发给释放证明书。 -/
@[legal_auxiliary "第264条交付执行分工五输出结构"]
structure Art264ExecutionDeliveryOutcome where
  docsServedWithin10Days : FactStatus
  detentionHouseExecutesRemaining : FactStatus
  juvenileReformatoryExecutes : FactStatus
  policeExecutesDetention : FactStatus
  mustIssueReleaseCertificate : FactStatus
  deriving DecidableEq, Repr

/-- 第264条第1–5款：十日内送达文书、监狱与看守所代执（剩余刑期三个月以下）、拘役公安执行、未成年犯管教所、收押通知家属与刑满发释放证明。 -/
@[legal_model] def art264ExecutionDelivery :
    LegalModel (Art264ExecutionDeliveryFacts → Art264ExecutionDeliveryOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 264, "2"⟩, "对被判处死刑缓期二年执行、无期徒刑、有期徒刑的罪犯，由公安机关依法将该罪犯送交监狱执行刑罚。对被判处有期徒刑的罪犯，在被交付执行刑罚前，剩余刑期在三个月以下的，由看守所代为执行。对被判处拘役的罪犯，由公安机关执行。"⟩
    "判决生效后10日内送达执行文书；未成年犯在未成年犯管教所执行；成年有期徒刑交付执行前剩余刑期在精确公历三个月以下由看守所代为执行；拘役由公安机关执行；有期徒刑/拘役期满发给释放证明书。"
    "剩余刑期三个月以下采用精确公历 `PeriodSpec.months 3` 判定，避免90日近似。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 264, "1"⟩, "罪犯被交付执行刑罚的时候，应当由交付执行的人民法院在判决生效后十日以内将有关的法律文书送达公安机关、监狱或者其他执行机关。"⟩ "第1款十日送达。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 264, "3"⟩, "对未成年犯应当在未成年犯管教所执行刑罚。"⟩ "第3款未成年犯管教所。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 264, "4"⟩, "执行机关应当将罪犯及时收押，并且通知罪犯家属。"⟩ "第4款收押通知家属。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 264, "5"⟩, "判处有期徒刑、拘役的罪犯，执行期满，应当由执行机关发给释放证明书。"⟩ "第5款刑满释放证明。"])
    (externalFacts := ["生效后送达日数、属未成年犯、判处有期徒刑、交付执行日、刑期届满日、判处拘役、有期徒刑或拘役执行期满。"])
    (fun f =>
      let remLe3m := withinCalendarPeriod f.deliveryDate f.sentenceExpiryDate (.months 3) f.startRule f.policy f.schedule
      ⟨withinLimit 10 f.daysToServeExecutionDocs,
       f.isJuvenileConvict.not.and (f.isFixedImprisonment.and remLe3m),
       f.isJuvenileConvict,
       f.isJuvenileConvict.not.and f.isCriminalDetention,
       (f.isFixedImprisonment.or f.isCriminalDetention).and f.sentenceCompleted⟩)

/-- 第264条全称充要刻画。 -/
theorem art264_execution_delivery_iff (f : Art264ExecutionDeliveryFacts) :
    ((art264ExecutionDelivery.expected f).docsServedWithin10Days = .established ↔
      ∃ d, f.daysToServeExecutionDocs = some d ∧ d ≤ 10) ∧
    ((art264ExecutionDelivery.expected f).docsServedWithin10Days = .negated ↔
      ∃ d, f.daysToServeExecutionDocs = some d ∧ 10 < d) ∧
    ((art264ExecutionDelivery.expected f).detentionHouseExecutesRemaining = .established ↔
      f.isJuvenileConvict = .negated ∧ f.isFixedImprisonment = .established ∧
      ∃ endDay,
        exactPeriodEnd f.deliveryDate (.months 3) f.startRule f.policy f.schedule = .determined endDay ∧
        f.deliveryDate.valid = true ∧ f.sentenceExpiryDate.valid = true ∧ endDay.valid = true ∧
        f.deliveryDate.toOrdinal ≤ f.sentenceExpiryDate.toOrdinal ∧
        f.sentenceExpiryDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art264ExecutionDelivery.expected f).detentionHouseExecutesRemaining = .negated ↔
      f.isJuvenileConvict = .established ∨ f.isFixedImprisonment = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.deliveryDate (.months 3) f.startRule f.policy f.schedule = .determined endDay ∧
        f.deliveryDate.valid = true ∧ f.sentenceExpiryDate.valid = true ∧ endDay.valid = true ∧
        f.deliveryDate.toOrdinal ≤ f.sentenceExpiryDate.toOrdinal ∧
        endDay.toOrdinal < f.sentenceExpiryDate.toOrdinal) ∧
    ((art264ExecutionDelivery.expected f).juvenileReformatoryExecutes = .established ↔
      f.isJuvenileConvict = .established) ∧
    ((art264ExecutionDelivery.expected f).juvenileReformatoryExecutes = .negated ↔
      f.isJuvenileConvict = .negated) ∧
    ((art264ExecutionDelivery.expected f).policeExecutesDetention = .established ↔
      f.isJuvenileConvict = .negated ∧ f.isCriminalDetention = .established) ∧
    ((art264ExecutionDelivery.expected f).policeExecutesDetention = .negated ↔
      f.isJuvenileConvict = .established ∨ f.isCriminalDetention = .negated) ∧
    ((art264ExecutionDelivery.expected f).mustIssueReleaseCertificate = .established ↔
      (f.isFixedImprisonment = .established ∨ f.isCriminalDetention = .established) ∧
      f.sentenceCompleted = .established) ∧
    ((art264ExecutionDelivery.expected f).mustIssueReleaseCertificate = .negated ↔
      (f.isFixedImprisonment = .negated ∧ f.isCriminalDetention = .negated) ∨
      f.sentenceCompleted = .negated) := by
  simp [art264ExecutionDelivery, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-! ## 第265–269条：暂予监外执行、检察监督、收监与社区矫正 -/

/-- 第265条第1款明列的暂予监外执行三项情形。 -/
@[legal_model, legal_non_action] inductive Art265TempOutsideGround where
  | seriousIllnessMedicalParole
  | pregnantOrNursingWoman
  | unableToCareForSelfNoDanger
  deriving DecidableEq, Repr

/-- 第265条暂予监外执行三项情形清单。 -/
@[legal_model] def art265TempOutsideGrounds : LegalModel (List Art265TempOutsideGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "1"⟩, "对被判处有期徒刑或者拘役的罪犯，有下列情形之一的，可以暂予监外执行："⟩
    "有期徒刑或拘役罪犯满足三项情形之一可暂予监外执行；无期徒刑罪犯仅限第2项怀孕或哺乳情形；保外就医排除有社会危险性及自伤自残罪犯且须省级政府指定医院诊断证明。"
    "精细区分三类刑种与保外就医排除红线。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "1.1"⟩, "（一）有严重疾病需要保外就医的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "1.2"⟩, "（二）怀孕或者正在哺乳自己婴儿的妇女；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "1.3"⟩, "（三）生活不能自理，适用暂予监外执行不致危害社会的。"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "2"⟩, "对被判处无期徒刑的罪犯，有前款第二项规定情形的，可以暂予监外执行。"⟩ "第2款无期徒刑仅限第2项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "3"⟩, "对适用保外就医可能有社会危险性的罪犯，或者自伤自残的罪犯，不得保外就医。"⟩ "第3款保外就医禁止情形。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "4"⟩, "对罪犯确有严重疾病，必须保外就医的，由省级人民政府指定的医院诊断并开具证明文件。"⟩ "第4款省级指定医院证明。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 265, "5"⟩, "在交付执行前，暂予监外执行由交付执行的人民法院决定；在交付执行后，暂予监外执行由监狱或者看守所提出书面意见，报省级以上监狱管理机关或者设区的市一级以上公安机关批准。"⟩
        "第5款交付前后决定批准权限。"])
    [.seriousIllnessMedicalParole, .pregnantOrNursingWoman, .unableToCareForSelfNoDanger]

/-- 第265条三项情形词项映射。 -/
@[legal_model] def art265TempOutsideGroundTerms :
    LegalModel.EnumerationMapping art265TempOutsideGrounds :=
  art265TempOutsideGrounds.mapAtoms [
    ("有严重疾病需要保外就医的", .seriousIllnessMedicalParole),
    ("怀孕或者正在哺乳自己婴儿的妇女", .pregnantOrNursingWoman),
    ("生活不能自理，适用暂予监外执行不致危害社会的", .unableToCareForSelfNoDanger)
  ]

/-- 第265条暂予监外执行资格与保外就医排除输入。 -/
@[legal_model] structure Art265TempOutsideFacts where
  isFixedOrDetention : FactStatus
  isLifeImprisonment : FactStatus
  groundHolds : Art265TempOutsideGround → FactStatus
  hasSocialDangerForMedicalParole : FactStatus
  isSelfHarmConvict : FactStatus
  provincialHospitalCertified : FactStatus
  beforeDeliveryToExecution : FactStatus

/-- 第265条四项输出：保外就医路径合法（含排除红线与省级医院证明）、非保外就医路径合法、无期徒刑仅限怀孕哺乳路径合法、交付前法院决定权。 -/
@[legal_auxiliary "第265条暂予监外执行四输出结构"]
structure Art265TempOutsideOutcome where
  medicalParoleEligible : FactStatus
  nonMedicalTempOutsideEligible : FactStatus
  lifeImprisonmentTempOutsideEligible : FactStatus
  decidedByCourtBeforeDelivery : FactStatus
  deriving DecidableEq, Repr

/-- 第265条第1–5款：有期/拘役/无期暂予监外执行条件、保外就医排除红线与省级医院证明及交付前后决定权划分。 -/
@[legal_model] def art265TempOutsideExecution :
    LegalModel (Art265TempOutsideFacts → Art265TempOutsideOutcome) :=
  LegalModel.literal
    art265TempOutsideGrounds.reading.source
    "保外就医路径须系有期徒刑或拘役、确有严重疾病、排除社会危险性与自伤自残并具省级指定医院证明；怀孕哺乳或生活不能自理路径独立核验；无期徒刑仅限怀孕哺乳妇女；交付执行前由法院决定。"
    "严守无期徒刑不得仅凭重病或生活不能自理直接适用第265条第2款，及保外就医自伤自残硬性排除。"
    (externalFacts := ["有期徒刑或拘役、无期徒刑、三项暂予监外执行情形、保外就医社会危险性、自伤自残、省级指定医院诊断证明、处于交付执行前。"])
    (fun f =>
      let medOk := f.isFixedOrDetention.and
        ((f.groundHolds .seriousIllnessMedicalParole).and
          (f.hasSocialDangerForMedicalParole.not.and
            (f.isSelfHarmConvict.not.and f.provincialHospitalCertified)))
      let nonMedOk := f.isFixedOrDetention.and
        ((f.groundHolds .pregnantOrNursingWoman).or (f.groundHolds .unableToCareForSelfNoDanger))
      let lifeOk := f.isLifeImprisonment.and (f.groundHolds .pregnantOrNursingWoman)
      ⟨medOk, nonMedOk, lifeOk, f.beforeDeliveryToExecution⟩)

/-- 第265条全称充要刻画。 -/
theorem art265_temp_outside_iff (f : Art265TempOutsideFacts) :
    ((art265TempOutsideExecution.expected f).medicalParoleEligible = .established ↔
      f.isFixedOrDetention = .established ∧
      f.groundHolds .seriousIllnessMedicalParole = .established ∧
      f.hasSocialDangerForMedicalParole = .negated ∧
      f.isSelfHarmConvict = .negated ∧
      f.provincialHospitalCertified = .established) ∧
    ((art265TempOutsideExecution.expected f).medicalParoleEligible = .negated ↔
      f.isFixedOrDetention = .negated ∨
      f.groundHolds .seriousIllnessMedicalParole = .negated ∨
      f.hasSocialDangerForMedicalParole = .established ∨
      f.isSelfHarmConvict = .established ∨
      f.provincialHospitalCertified = .negated) ∧
    ((art265TempOutsideExecution.expected f).nonMedicalTempOutsideEligible = .established ↔
      f.isFixedOrDetention = .established ∧
      (f.groundHolds .pregnantOrNursingWoman = .established ∨
       f.groundHolds .unableToCareForSelfNoDanger = .established)) ∧
    ((art265TempOutsideExecution.expected f).nonMedicalTempOutsideEligible = .negated ↔
      f.isFixedOrDetention = .negated ∨
      (f.groundHolds .pregnantOrNursingWoman = .negated ∧
       f.groundHolds .unableToCareForSelfNoDanger = .negated)) ∧
    ((art265TempOutsideExecution.expected f).lifeImprisonmentTempOutsideEligible = .established ↔
      f.isLifeImprisonment = .established ∧ f.groundHolds .pregnantOrNursingWoman = .established) ∧
    ((art265TempOutsideExecution.expected f).lifeImprisonmentTempOutsideEligible = .negated ↔
      f.isLifeImprisonment = .negated ∨ f.groundHolds .pregnantOrNursingWoman = .negated) ∧
    ((art265TempOutsideExecution.expected f).decidedByCourtBeforeDelivery = .established ↔
      f.beforeDeliveryToExecution = .established) ∧
    ((art265TempOutsideExecution.expected f).decidedByCourtBeforeDelivery = .negated ↔
      f.beforeDeliveryToExecution = .negated) := by
  simp [art265TempOutsideExecution, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第266条：监狱、看守所提出暂予监外执行书面意见须抄送人民检察院，检察院可向决定或批准机关提出书面意见。 -/
@[legal_model] def art266TempOutsideProposalCopy :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 266, "1"⟩, "监狱、看守所提出暂予监外执行的书面意见的，应当将书面意见的副本抄送人民检察院。人民检察院可以向决定或者批准机关提出书面意见。"⟩
    "提出暂予监外执行书面意见即触发抄送检察院副本义务，并解锁检察院提交书面监督意见权。"
    "限监狱、看守所提出书面意见阶段。"
    (externalFacts := ["监狱或看守所提出暂予监外执行书面意见、已将副本抄送检察院。"])
    (fun proposed copiedToProcuratorate => (proposed.not.or copiedToProcuratorate, proposed))

/-- 第266条全称充要刻画。 -/
theorem art266_proposal_copy_iff (p c : FactStatus) :
    ((art266TempOutsideProposalCopy.expected p c).1 = .established ↔ p = .negated ∨ c = .established) ∧
    ((art266TempOutsideProposalCopy.expected p c).1 = .negated ↔ p = .established ∧ c = .negated) ∧
    ((art266TempOutsideProposalCopy.expected p c).2 = .established ↔ p = .established) ∧
    ((art266TempOutsideProposalCopy.expected p c).2 = .negated ↔ p = .negated) := by
  simp [art266TempOutsideProposalCopy, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第267条暂予监外执行决定抄送、检察院一个月内送交书面意见与决定批准机关收件后立即重新核查输入。 -/
@[legal_model] structure Art267TempOutsideSupervisionFacts where
  decisionMade : FactStatus
  procuratorateDeemsImproper : FactStatus
  noticeDate : Ymd
  opinionDate : Ymd
  organReceivedWrittenOpinion : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第267条三项输出：决定机关须抄送检察院、检察院一个月内送交书面意见合限、决定批准机关收件后须立即重新核查。 -/
@[legal_auxiliary "第267条暂予监外执行检察异议三输出结构"]
structure Art267TempOutsideSupervisionOutcome where
  mustCopyDecisionToProcuratorate : FactStatus
  procuratorateOpinionWithinOneMonth : FactStatus
  mustImmediatelyReexamine : FactStatus
  deriving DecidableEq, Repr

/-- 第267条：暂予监外执行决定抄送检察院；检察院认为不当的应自接到通知日起一个月内送交书面意见，决定或者批准机关接到书面意见后应立即重新核查（收件触发与检察院送交及时性彼此独立，逾期送交但机关已收件时不免除重新核查义务）。 -/
@[legal_model] def art267TempOutsideSupervision :
    LegalModel (Art267TempOutsideSupervisionFacts → Art267TempOutsideSupervisionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 267, "1"⟩, "决定或者批准暂予监外执行的机关应当将暂予监外执行决定抄送人民检察院。人民检察院认为暂予监外执行不当的，应当自接到通知之日起一个月以内将书面意见送交决定或者批准暂予监外执行的机关，决定或者批准暂予监外执行的机关接到人民检察院的书面意见后，应当立即对该决定进行重新核查。"⟩
    "决定批准机关负有抄送检察院义务；检察院异议书面意见送交期限为精确公历一个月（`PeriodSpec.months 1`）；决定批准机关接到检察院书面意见后触发立即重新核查义务，与检察院是否在一个月内送交分离判定。"
    "采用精确公历月运算；检察院逾期送交但决定批准机关已实际收件时，第二分量（一个月内送交合限）为否定，第三分量（立即重新核查义务）仍成立，不以送交超期豁免法定核查义务。"
    (externalFacts := ["作出决定或批准、检察院认为不当、接到通知日、送交书面意见日及决定或者批准机关是否已接到书面意见。"])
    (fun f =>
      let activeObjection := f.decisionMade.and f.procuratorateDeemsImproper
      let timely := activeObjection.and
        (withinCalendarPeriod f.noticeDate f.opinionDate (.months 1) f.startRule f.policy f.schedule)
      let reexamine := activeObjection.and f.organReceivedWrittenOpinion
      ⟨f.decisionMade, timely, reexamine⟩)

/-- 第267条全称三输出充要刻画（分别锁定抄送义务、一个月送交时限与收件后立即重新核查三态条件）。 -/
theorem art267_temp_outside_supervision_iff (f : Art267TempOutsideSupervisionFacts) :
    ((art267TempOutsideSupervision.expected f).mustCopyDecisionToProcuratorate = .established ↔
      f.decisionMade = .established) ∧
    ((art267TempOutsideSupervision.expected f).mustCopyDecisionToProcuratorate = .negated ↔
      f.decisionMade = .negated) ∧
    ((art267TempOutsideSupervision.expected f).procuratorateOpinionWithinOneMonth = .established ↔
      f.decisionMade = .established ∧ f.procuratorateDeemsImproper = .established ∧
      ∃ endDay,
        exactPeriodEnd f.noticeDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.opinionDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.opinionDate.toOrdinal ∧ f.opinionDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art267TempOutsideSupervision.expected f).procuratorateOpinionWithinOneMonth = .negated ↔
      f.decisionMade = .negated ∨ f.procuratorateDeemsImproper = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.noticeDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.noticeDate.valid = true ∧ f.opinionDate.valid = true ∧ endDay.valid = true ∧
        f.noticeDate.toOrdinal ≤ f.opinionDate.toOrdinal ∧ endDay.toOrdinal < f.opinionDate.toOrdinal) ∧
    ((art267TempOutsideSupervision.expected f).mustImmediatelyReexamine = .established ↔
      f.decisionMade = .established ∧ f.procuratorateDeemsImproper = .established ∧
      f.organReceivedWrittenOpinion = .established) ∧
    ((art267TempOutsideSupervision.expected f).mustImmediatelyReexamine = .negated ↔
      f.decisionMade = .negated ∨ f.procuratorateDeemsImproper = .negated ∨
      f.organReceivedWrittenOpinion = .negated) := by
  simp [art267TempOutsideSupervision, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff, and_assoc, or_assoc]

/-- 第267条收件三态独立性与逾期已收对照定理：
1. 固定 2026-03-10 接通知、2026-04-09 及时送交时，已收件、未收件、收件待证仅改变第三项立即核查触发（分别对应成立、否定、待核），前两项保持成立不变；
2. 2026-04-13 逾期送交且机关已收件时，第二项送交合限为否定，而第三项立即重新核查义务仍为成立。 -/
theorem art267_receipt_and_late_opinion_contrasts :
    art267TempOutsideSupervision.expected
      { decisionMade := .established, procuratorateDeemsImproper := .established,
        noticeDate := ⟨2026, 3, 10⟩, opinionDate := ⟨2026, 4, 9⟩,
        organReceivedWrittenOpinion := .established } =
      ⟨.established, .established, .established⟩ ∧
    art267TempOutsideSupervision.expected
      { decisionMade := .established, procuratorateDeemsImproper := .established,
        noticeDate := ⟨2026, 3, 10⟩, opinionDate := ⟨2026, 4, 9⟩,
        organReceivedWrittenOpinion := .negated } =
      ⟨.established, .established, .negated⟩ ∧
    art267TempOutsideSupervision.expected
      { decisionMade := .established, procuratorateDeemsImproper := .established,
        noticeDate := ⟨2026, 3, 10⟩, opinionDate := ⟨2026, 4, 9⟩,
        organReceivedWrittenOpinion := .undetermined } =
      ⟨.established, .established, .undetermined⟩ ∧
    art267TempOutsideSupervision.expected
      { decisionMade := .established, procuratorateDeemsImproper := .established,
        noticeDate := ⟨2026, 3, 10⟩, opinionDate := ⟨2026, 4, 13⟩,
        organReceivedWrittenOpinion := .established } =
      ⟨.established, .negated, .established⟩ := by
  decide

/-- 第268条第1款明列的暂予监外执行罪犯应当及时收监的三项情形。 -/
@[legal_model, legal_non_action] inductive Art268ReincarcerationGround where
  | foundIneligible
  | seriousSupervisionViolation
  | groundDisappearedSentenceUnexpired
  deriving DecidableEq, Repr

/-- 第268条及时收监三项情形清单。 -/
@[legal_model] def art268ReincarcerationGrounds : LegalModel (List Art268ReincarcerationGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 268, "1"⟩, "对暂予监外执行的罪犯，有下列情形之一的，应当及时收监："⟩
    "存在不符合条件、严重违反监管规定、或情形消失刑期未满三项情形之一应当及时收监。"
    "第3款明定贿赂等非法手段获监外或期间脱逃的期间均不计入执行刑期。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 268, "1.1"⟩, "（一）发现不符合暂予监外执行条件的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 268, "1.2"⟩, "（二）严重违反有关暂予监外执行监督管理规定的；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 268, "1.3"⟩, "（三）暂予监外执行的情形消失后，罪犯刑期未满的。"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 268, "2"⟩, "对于人民法院决定暂予监外执行的罪犯应当予以收监的，由人民法院作出决定，将有关的法律文书送达公安机关、监狱或者其他执行机关。"⟩ "第2款法院决定收监。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 268, "3"⟩, "不符合暂予监外执行条件的罪犯通过贿赂等非法手段被暂予监外执行的，在监外执行的期间不计入执行刑期。罪犯在暂予监外执行期间脱逃的，脱逃的期间不计入执行刑期。"⟩ "第3款刑期扣除。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 268, "4"⟩, "罪犯在暂予监外执行期间死亡的，执行机关应当及时通知监狱或者看守所。"⟩ "第4款死亡通知。"])
    [.foundIneligible, .seriousSupervisionViolation, .groundDisappearedSentenceUnexpired]

/-- 第268条三项收监情形词项映射。 -/
@[legal_model] def art268ReincarcerationGroundTerms :
    LegalModel.EnumerationMapping art268ReincarcerationGrounds :=
  art268ReincarcerationGrounds.mapAtoms [
    ("发现不符合暂予监外执行条件的", .foundIneligible),
    ("严重违反有关暂予监外执行监督管理规定的", .seriousSupervisionViolation),
    ("暂予监外执行的情形消失后，罪犯刑期未满的", .groundDisappearedSentenceUnexpired)
  ]

/-- 第268条收监、刑期不计入与死亡通知输入。 -/
@[legal_model] structure Art268ReincarcerationFacts where
  groundHolds : Art268ReincarcerationGround → FactStatus
  obtainedByBriberyOrIllegalMeans : FactStatus
  escapedDuringTempOutside : FactStatus
  diedDuringTempOutside : FactStatus

/-- 第268条三项输出：应当及时收监、相关期间不计入执行刑期、执行机关须及时通知监狱或看守所。 -/
@[legal_auxiliary "第268条收监与刑期扣除三输出结构"]
structure Art268ReincarcerationOutcome where
  mustReincarceratePromptly : FactStatus
  periodExcludedFromSentence : FactStatus
  mustNotifyPrisonOrDetentionHouseOfDeath : FactStatus
  deriving DecidableEq, Repr

/-- 第268条第1–4款：三项及时收监、贿赂非法手段或脱逃期间不计入执行刑期及死亡通知。 -/
@[legal_model] def art268Reincarceration :
    LegalModel (Art268ReincarcerationFacts → Art268ReincarcerationOutcome) :=
  LegalModel.literal
    art268ReincarcerationGrounds.reading.source
    "三项收监情形满足其一即触发及时收监义务；通过贿赂等非法手段不符合条件获监外执行或在期间脱逃均触发对应期间不计入执行刑期；监外死亡触发通知监狱或看守所义务。"
    "准确锁定贿赂非法取得须同时不符合暂予监外执行条件（第3款第1句）。"
    (externalFacts := ["三项收监情形、通过贿赂等非法手段获监外执行、监外执行期间脱逃、监外执行期间死亡。"])
    (fun f =>
      let reincar := anyStatus (art268ReincarcerationGrounds.expected.map f.groundHolds)
      let excl := ((f.groundHolds .foundIneligible).and f.obtainedByBriberyOrIllegalMeans).or
        f.escapedDuringTempOutside
      ⟨reincar, excl, f.diedDuringTempOutside⟩)

/-- 第268条全称充要刻画。 -/
theorem art268_reincarceration_iff (f : Art268ReincarcerationFacts) :
    ((art268Reincarceration.expected f).mustReincarceratePromptly = .established ↔
      f.groundHolds .foundIneligible = .established ∨
      f.groundHolds .seriousSupervisionViolation = .established ∨
      f.groundHolds .groundDisappearedSentenceUnexpired = .established) ∧
    ((art268Reincarceration.expected f).mustReincarceratePromptly = .negated ↔
      f.groundHolds .foundIneligible = .negated ∧
      f.groundHolds .seriousSupervisionViolation = .negated ∧
      f.groundHolds .groundDisappearedSentenceUnexpired = .negated) ∧
    ((art268Reincarceration.expected f).periodExcludedFromSentence = .established ↔
      (f.groundHolds .foundIneligible = .established ∧ f.obtainedByBriberyOrIllegalMeans = .established) ∨
      f.escapedDuringTempOutside = .established) ∧
    ((art268Reincarceration.expected f).periodExcludedFromSentence = .negated ↔
      (f.groundHolds .foundIneligible = .negated ∨ f.obtainedByBriberyOrIllegalMeans = .negated) ∧
      f.escapedDuringTempOutside = .negated) ∧
    ((art268Reincarceration.expected f).mustNotifyPrisonOrDetentionHouseOfDeath = .established ↔
      f.diedDuringTempOutside = .established) ∧
    ((art268Reincarceration.expected f).mustNotifyPrisonOrDetentionHouseOfDeath = .negated ↔
      f.diedDuringTempOutside = .negated) := by
  simp [art268Reincarceration, art268ReincarcerationGrounds, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第269条明列的实行社区矫正的四类罪犯。 -/
@[legal_model, legal_non_action] inductive Art269CommunityCorrectionKind where
  | publicSurveillance
  | probation
  | parole
  | tempExecutionOutsidePrison
  deriving DecidableEq, Repr

/-- 第269条社区矫正适用对象清单。 -/
@[legal_model] def art269CommunityCorrectionKinds : LegalModel (List Art269CommunityCorrectionKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 269, "1"⟩, "对被判处管制、宣告缓刑、假释或者暂予监外执行的罪犯，依法实行社区矫正，由社区矫正机构负责执行。"⟩
    "管制、缓刑、假释、暂予监外执行四类罪犯均由社区矫正机构负责实行社区矫正。"
    "限四类明列非监禁刑罚或监外执行状态。"
    [.publicSurveillance, .probation, .parole, .tempExecutionOutsidePrison]

/-- 第269条社区矫正对象词项映射。 -/
@[legal_model] def art269CommunityCorrectionKindTerms :
    LegalModel.EnumerationMapping art269CommunityCorrectionKinds :=
  art269CommunityCorrectionKinds.mapAtoms [
    ("管制", .publicSurveillance),
    ("宣告缓刑", .probation),
    ("假释", .parole),
    ("暂予监外执行", .tempExecutionOutsidePrison)
  ]

/-- 第269条：是否应由社区矫正机构执行社区矫正。 -/
@[legal_model] def art269CommunityCorrectionApplies :
    LegalModel ((Art269CommunityCorrectionKind → FactStatus) → FactStatus) :=
  LegalModel.literal
    art269CommunityCorrectionKinds.reading.source
    "满足管制、缓刑、假释、暂予监外执行四类之一即由社区矫正机构实行社区矫正。"
    "全部否定时不适用社区矫正。"
    (externalFacts := ["罪犯分别是否属于四类社区矫正对象。"])
    (fun holds => anyStatus (art269CommunityCorrectionKinds.expected.map holds))

/-- 第269条全称充要刻画。 -/
theorem art269_community_correction_iff (h : Art269CommunityCorrectionKind → FactStatus) :
    (art269CommunityCorrectionApplies.expected h = .established ↔
      h .publicSurveillance = .established ∨ h .probation = .established ∨
      h .parole = .established ∨ h .tempExecutionOutsidePrison = .established) ∧
    (art269CommunityCorrectionApplies.expected h = .negated ↔
      h .publicSurveillance = .negated ∧ h .probation = .negated ∧
      h .parole = .negated ∧ h .tempExecutionOutsidePrison = .negated) := by
  simp [art269CommunityCorrectionApplies, art269CommunityCorrectionKinds, anyStatus,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第270–276条：附加刑执行、再犯/减刑假释、二十日/一个月检察纠正与执行监督 -/

/-- 第270条：剥夺政治权利由公安机关执行，执行期满书面通知本人、所在单位及居住地基层组织。 -/
@[legal_model] def art270PoliticalRightsDeprivation :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 270, "1"⟩, "对被判处剥夺政治权利的罪犯，由公安机关执行。执行期满，应当由执行机关书面通知本人及其所在单位、居住地基层组织。"⟩
    "剥夺政治权利归公安机关执行；执行期满触发书面通知本人、单位与基层组织义务。"
    "两项义务分列输出。"
    (externalFacts := ["判处剥夺政治权利、执行期满。"])
    (fun deprived expired => (deprived, deprived.and expired))

/-- 第270条全称充要刻画。 -/
theorem art270_political_rights_iff (d e : FactStatus) :
    ((art270PoliticalRightsDeprivation.expected d e).1 = .established ↔ d = .established) ∧
    ((art270PoliticalRightsDeprivation.expected d e).1 = .negated ↔ d = .negated) ∧
    ((art270PoliticalRightsDeprivation.expected d e).2 = .established ↔ d = .established ∧ e = .established) ∧
    ((art270PoliticalRightsDeprivation.expected d e).2 = .negated ↔ d = .negated ∨ e = .negated) := by
  simp [art270PoliticalRightsDeprivation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第271条罚金执行强制缴纳与灾祸减免输入。 -/
@[legal_model] structure Art271FineExecutionFacts where
  sentencedToFine : FactStatus
  unpaidAtDeadline : FactStatus
  irresistibleDisasterGenuineHardship : FactStatus
  deriving DecidableEq, Repr

/-- 第271条双输出：期满不缴法院应当强制缴纳、遭遇不能抗拒灾祸等确实困难经裁定可延期/减少/免除。 -/
@[legal_auxiliary "第271条罚金执行双输出结构"]
structure Art271FineExecutionOutcome where
  courtMustCompelPayment : FactStatus
  courtMayDeferReduceOrExempt : FactStatus
  deriving DecidableEq, Repr

/-- 第271条：罚金期满不缴法院强制缴纳，遭遇不能抗拒灾祸等确实有困难经法院裁定可延期、酌情减少或免除。 -/
@[legal_model] def art271FineExecution :
    LegalModel (Art271FineExecutionFacts → Art271FineExecutionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 271, "1"⟩, "被判处罚金的罪犯，期满不缴纳的，人民法院应当强制缴纳；如果由于遭遇不能抗拒的灾祸等原因缴纳确实有困难的，经人民法院裁定，可以延期缴纳、酌情减少或者免除。"⟩
    "期满不缴触发法院强制缴纳义务；遭遇不能抗拒灾祸等致缴纳确实有困难触发法院裁定延期、酌减或免除权限。"
    "两项分支独立核验。"
    (externalFacts := ["被判处罚金、期满不缴纳、遭遇不能抗拒灾祸等致缴纳确实有困难。"])
    (fun f =>
      ⟨f.sentencedToFine.and f.unpaidAtDeadline,
       f.sentencedToFine.and f.irresistibleDisasterGenuineHardship⟩)

/-- 第271条全称充要刻画。 -/
theorem art271_fine_execution_iff (f : Art271FineExecutionFacts) :
    ((art271FineExecution.expected f).courtMustCompelPayment = .established ↔
      f.sentencedToFine = .established ∧ f.unpaidAtDeadline = .established) ∧
    ((art271FineExecution.expected f).courtMustCompelPayment = .negated ↔
      f.sentencedToFine = .negated ∨ f.unpaidAtDeadline = .negated) ∧
    ((art271FineExecution.expected f).courtMayDeferReduceOrExempt = .established ↔
      f.sentencedToFine = .established ∧ f.irresistibleDisasterGenuineHardship = .established) ∧
    ((art271FineExecution.expected f).courtMayDeferReduceOrExempt = .negated ↔
      f.sentencedToFine = .negated ∨ f.irresistibleDisasterGenuineHardship = .negated) := by
  simp [art271FineExecution, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第272条：没收财产判决无论附加或独立适用均由人民法院执行，必要时可会同公安机关执行。 -/
@[legal_model] def art272PropertyConfiscationExecution :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 272, "1"⟩, "没收财产的判决，无论附加适用或者独立适用，都由人民法院执行；在必要的时候，可以会同公安机关执行。"⟩
    "没收财产判决统一由人民法院执行；必要时可会同公安机关执行。"
    "不分附加适用与独立适用均归法院执行。"
    (externalFacts := ["存在生效没收财产判决、确有必要会同公安机关。"])
    (fun hasConfiscationJudgment policeJointNecessary =>
      (hasConfiscationJudgment, hasConfiscationJudgment.and policeJointNecessary))

/-- 第272条全称充要刻画。 -/
theorem art272_property_confiscation_iff (c p : FactStatus) :
    ((art272PropertyConfiscationExecution.expected c p).1 = .established ↔ c = .established) ∧
    ((art272PropertyConfiscationExecution.expected c p).1 = .negated ↔ c = .negated) ∧
    ((art272PropertyConfiscationExecution.expected c p).2 = .established ↔ c = .established ∧ p = .established) ∧
    ((art272PropertyConfiscationExecution.expected c p).2 = .negated ↔ c = .negated ∨ p = .negated) := by
  simp [art272PropertyConfiscationExecution, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第273条服刑再犯/漏罪移送与减刑假释建议输入。 -/
@[legal_model] structure Art273NewCrimeAndCommutationFacts where
  newCrimeDuringSentence : FactStatus
  omittedPriorCrimeDiscovered : FactStatus
  eligibleSentenceType : FactStatus
  repentanceOrMerit : FactStatus
  deriving DecidableEq, Repr

/-- 第273条双输出：新罪或漏罪由执行机关移送检察院处理、悔改或立功由执行机关提建议书报法院裁定并抄送检察院。 -/
@[legal_auxiliary "第273条再犯漏罪与减刑假释双输出结构"]
structure Art273NewCrimeAndCommutationOutcome where
  mustTransferNewOrOmittedCrimeToProcuratorate : FactStatus
  mustSubmitCommutationOrParoleProposal : FactStatus
  deriving DecidableEq, Repr

/-- 第273条第1、2款：服刑期间再犯或发现漏罪移送检察院；管制/拘役/有期/无期悔改或立功提出减刑假释建议书报法院裁定并抄送检察院。 -/
@[legal_model] def art273NewCrimeAndCommutation :
    LegalModel (Art273NewCrimeAndCommutationFacts → Art273NewCrimeAndCommutationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 273, "1"⟩, "罪犯在服刑期间又犯罪的，或者发现了判决的时候所没有发现的罪行，由执行机关移送人民检察院处理。"⟩
    "服刑中再犯或发现漏罪均须由执行机关移送检察院处理；管制、拘役、有期或无期徒刑罪犯确有悔改或立功表现应依法减刑假释的，由执行机关提建议书报法院审核裁定并抄送检察院。"
    "减刑假释实体幅度由刑法及配套司法解释规范。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 273, "2"⟩, "被判处管制、拘役、有期徒刑或者无期徒刑的罪犯，在执行期间确有悔改或者立功表现，应当依法予以减刑、假释的时候，由执行机关提出建议书，报请人民法院审核裁定，并将建议书副本抄送人民检察院。人民检察院可以向人民法院提出书面意见。"⟩
        "第273条第2款减刑假释建议与检察院书面意见。"])
    (externalFacts := ["服刑期间又犯罪、发现判决时未发现罪行、属管制/拘役/有期/无期罪犯、确有悔改或立功表现应依法减刑假释。"])
    (fun f =>
      ⟨f.newCrimeDuringSentence.or f.omittedPriorCrimeDiscovered,
       f.eligibleSentenceType.and f.repentanceOrMerit⟩)

/-- 第273条全称充要刻画。 -/
theorem art273_new_crime_commutation_iff (f : Art273NewCrimeAndCommutationFacts) :
    ((art273NewCrimeAndCommutation.expected f).mustTransferNewOrOmittedCrimeToProcuratorate = .established ↔
      f.newCrimeDuringSentence = .established ∨ f.omittedPriorCrimeDiscovered = .established) ∧
    ((art273NewCrimeAndCommutation.expected f).mustTransferNewOrOmittedCrimeToProcuratorate = .negated ↔
      f.newCrimeDuringSentence = .negated ∧ f.omittedPriorCrimeDiscovered = .negated) ∧
    ((art273NewCrimeAndCommutation.expected f).mustSubmitCommutationOrParoleProposal = .established ↔
      f.eligibleSentenceType = .established ∧ f.repentanceOrMerit = .established) ∧
    ((art273NewCrimeAndCommutation.expected f).mustSubmitCommutationOrParoleProposal = .negated ↔
      f.eligibleSentenceType = .negated ∨ f.repentanceOrMerit = .negated) := by
  simp [art273NewCrimeAndCommutation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第274条减刑假释检察院二十日纠正意见与法院一个月另组合议庭重审输入。 -/
@[legal_model] structure Art274CommutationCorrectionFacts where
  procuratorateDeemsRulingImproper : FactStatus
  daysSinceRulingCopyReceived : Option Nat
  opinionReceivedDate : Ymd
  finalRulingDate : Ymd
  formedNewCollegialPanel : FactStatus
  startRule : StartRule := .excludeStartDay
  policy : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第274条双输出：检察院二十日内提出书面纠正意见合限、法院一个月内另组合议庭审理作终局裁定合规。 -/
@[legal_auxiliary "第274条减刑假释纠正双输出结构"]
structure Art274CommutationCorrectionOutcome where
  procuratorateCorrectionWithin20Days : FactStatus
  courtRehearingWithinOneMonthCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第274条：检察院认为减刑假释裁定不当应于收到副本后二十日内提书面纠正意见；法院应于收到后一个月内另行组成合议庭审理作最终裁定。 -/
@[legal_model] def art274CommutationCorrection :
    LegalModel (Art274CommutationCorrectionFacts → Art274CommutationCorrectionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 274, "1"⟩, "人民检察院认为人民法院减刑、假释的裁定不当，应当在收到裁定书副本后二十日以内，向人民法院提出书面纠正意见。人民法院应当在收到纠正意见后一个月以内重新组成合议庭进行审理，作出最终裁定。"⟩
    "检察院须在20日以内（≤20日）提出书面纠正意见；法院须在精确公历一个月以内重新组成合议庭审理并作出最终裁定。"
    "采用精确公历月运算 `PeriodSpec.months 1`。"
    (externalFacts := ["检察院认为减刑假释裁定不当、收到裁定副本后经过日数、法院收到纠正意见日、作出最终裁定日、已重新组成合议庭。"])
    (fun f =>
      let corr := f.procuratorateDeemsRulingImproper.and (withinLimit 20 f.daysSinceRulingCopyReceived)
      let rehear := f.formedNewCollegialPanel.and
        (withinCalendarPeriod f.opinionReceivedDate f.finalRulingDate (.months 1) f.startRule f.policy f.schedule)
      ⟨corr, rehear⟩)

/-- 第274条全称充要刻画。 -/
theorem art274_commutation_correction_iff (f : Art274CommutationCorrectionFacts) :
    ((art274CommutationCorrection.expected f).procuratorateCorrectionWithin20Days = .established ↔
      f.procuratorateDeemsRulingImproper = .established ∧
      ∃ d, f.daysSinceRulingCopyReceived = some d ∧ d ≤ 20) ∧
    ((art274CommutationCorrection.expected f).procuratorateCorrectionWithin20Days = .negated ↔
      f.procuratorateDeemsRulingImproper = .negated ∨
      ∃ d, f.daysSinceRulingCopyReceived = some d ∧ 20 < d) ∧
    ((art274CommutationCorrection.expected f).courtRehearingWithinOneMonthCompliant = .established ↔
      f.formedNewCollegialPanel = .established ∧
      ∃ endDay,
        exactPeriodEnd f.opinionReceivedDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.opinionReceivedDate.valid = true ∧ f.finalRulingDate.valid = true ∧ endDay.valid = true ∧
        f.opinionReceivedDate.toOrdinal ≤ f.finalRulingDate.toOrdinal ∧
        f.finalRulingDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art274CommutationCorrection.expected f).courtRehearingWithinOneMonthCompliant = .negated ↔
      f.formedNewCollegialPanel = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.opinionReceivedDate (.months 1) f.startRule f.policy f.schedule = .determined endDay ∧
        f.opinionReceivedDate.valid = true ∧ f.finalRulingDate.valid = true ∧ endDay.valid = true ∧
        f.opinionReceivedDate.toOrdinal ≤ f.finalRulingDate.toOrdinal ∧
        endDay.toOrdinal < f.finalRulingDate.toOrdinal) := by
  simp [art274CommutationCorrection, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff]

/-- 第275条：执行机关在刑罚执行中认为判决有错误或罪犯提出申诉，应当转请人民检察院或原判法院处理。 -/
@[legal_model] def art275ExecutionPetitionForwarding :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 275, "1"⟩, "监狱和其他执行机关在刑罚执行中，如果认为判决有错误或者罪犯提出申诉，应当转请人民检察院或者原判人民法院处理。"⟩
    "执行机关认为判决有错误或罪犯提出申诉二者之一即触发法定转请义务，不得扣押阻挠。"
    "限刑罚执行过程中。"
    (externalFacts := ["执行机关认为判决有错误、罪犯提出申诉。"])
    (fun organBelievesError convictPetitioned => organBelievesError.or convictPetitioned)

/-- 第275条全称充要刻画。 -/
theorem art275_petition_forwarding_iff (e p : FactStatus) :
    (art275ExecutionPetitionForwarding.expected e p = .established ↔ e = .established ∨ p = .established) ∧
    (art275ExecutionPetitionForwarding.expected e p = .negated ↔ e = .negated ∧ p = .negated) := by
  simp [art275ExecutionPetitionForwarding, or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第276条：人民检察院对执行机关执行刑罚活动是否合法实行监督，发现违法应当通知执行机关纠正。 -/
@[legal_model] def art276ExecutionLegalitySupervision :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 276, "1"⟩, "人民检察院对执行机关执行刑罚的活动是否合法实行监督。如果发现有违法的情况，应当通知执行机关纠正。"⟩
    "刑罚执行活动中发现违法情况即触发人民检察院通知执行机关纠正的法定监督义务。"
    "覆盖全部刑罚执行机关。"
    (externalFacts := ["处于执行机关执行刑罚活动、发现存在违法情况。"])
    (fun inExecutionActivity illegalityFound => inExecutionActivity.and illegalityFound)

/-- 第276条全称充要刻画。 -/
theorem art276_execution_supervision_iff (a v : FactStatus) :
    (art276ExecutionLegalitySupervision.expected a v = .established ↔ a = .established ∧ v = .established) ∧
    (art276ExecutionLegalitySupervision.expected a v = .negated ↔ a = .negated ∨ v = .negated) := by
  simp [art276ExecutionLegalitySupervision, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.CriminalExecution
