import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》侦查终结与检察院直接受理侦查（第157、160–168条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第二编第二章第十节侦查终结（第157、160–163条，第156、158、159条已由既有模块
  `CnLaw.Semantics.Procedural.CriminalProcedure.CustodyLimits` 覆盖，本模块不重复登记）及
  第十一节人民检察院对直接受理的案件的侦查（第164–168条），共 10 条。
- 建模原则：全量三态事实（`FactStatus`）保留未决状态；第160条重新计算二个月侦查羁押期限
  严格复用 `CnLaw.TimePeriod.computePeriodEnd`（`PeriodSpec.months 2`）；所有实质规则均证出
  全称 `= .established ↔ ...` 与 `= .negated ↔ ...` 双充要刻画。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.InvestigationConclusionAndProcuratorial

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第157条：全国人大常委会批准延期审理 -/

/-- 第157条特别重大复杂案件延期审理评估输入。 -/
@[legal_model] structure Art157PostponementFacts where
  specialReason : FactStatus
  unsuitableForLongTime : FactStatus
  extraordinarilyMajorComplex : FactStatus
  sppSubmitted : FactStatus
  npcsApproved : FactStatus
  deriving DecidableEq, Repr

/-- 第157条特别重大复杂案件延期审理双输出。 -/
@[legal_auxiliary "第157条延期审理双输出结构"]
structure Art157PostponementOutcome where
  substantiveGroundMet : FactStatus
  postponementAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 第157条：因特殊原因在较长时间内不宜交付审判的特别重大复杂案件，由最高检报请全国人大常委会批准延期审理。 -/
@[legal_model] def art157SpecialPostponement :
    LegalModel (Art157PostponementFacts → Art157PostponementOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 157, "1"⟩, "因为特殊原因，在较长时间内不宜交付审判的特别重大复杂的案件，由最高人民检察院报请全国人民代表大会常务委员会批准延期审理。"⟩
    "实质前提（特殊原因、较长时间不宜交付审判、特别重大复杂）与程序要件（最高检报请且全国人大常委会批准）分别且整体核验。"
    "仅核验第157条授权延期审理的法定要件，不推定批准后的具体延期时长。"
    (externalFacts := ["特殊原因、较长时间不宜交付审判、特别重大复杂案件、最高人民检察院报请、全国人民代表大会常务委员会批准。"])
    (fun f =>
      let ground := f.specialReason.and (f.unsuitableForLongTime.and f.extraordinarilyMajorComplex)
      let authorized := ground.and (f.sppSubmitted.and f.npcsApproved)
      ⟨ground, authorized⟩)

/-- 第157条全称充要刻画（成立与否定双向锁定全部输出字段）。 -/
theorem art157_special_postponement_iff (f : Art157PostponementFacts) :
    ((art157SpecialPostponement.expected f).substantiveGroundMet = .established ↔
      f.specialReason = .established ∧ f.unsuitableForLongTime = .established ∧
      f.extraordinarilyMajorComplex = .established) ∧
    ((art157SpecialPostponement.expected f).substantiveGroundMet = .negated ↔
      f.specialReason = .negated ∨ f.unsuitableForLongTime = .negated ∨
      f.extraordinarilyMajorComplex = .negated) ∧
    ((art157SpecialPostponement.expected f).postponementAuthorized = .established ↔
      f.specialReason = .established ∧ f.unsuitableForLongTime = .established ∧
      f.extraordinarilyMajorComplex = .established ∧ f.sppSubmitted = .established ∧
      f.npcsApproved = .established) ∧
    ((art157SpecialPostponement.expected f).postponementAuthorized = .negated ↔
      f.specialReason = .negated ∨ f.unsuitableForLongTime = .negated ∨
      f.extraordinarilyMajorComplex = .negated ∨ f.sppSubmitted = .negated ∨
      f.npcsApproved = .negated) := by
  simp [art157SpecialPostponement, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-! ## 第160条：另有重要罪行重算羁押期限与身份不明处理 -/

/-- 第160条第1款重算侦查羁押期限输入（复用 `TimePeriod` 精确二个月公历计算）。 -/
@[legal_model] structure Art160NewCrimeFacts where
  duringInvestigation : FactStatus
  anotherImportantCrimeDiscovered : FactStatus
  discoveryDate : Ymd
  checkDate : Ymd
  startRule : StartRule := .excludeStartDay
  rollover : HolidayPolicy := .noRollover
  schedule : DaySchedule := calendarOnlySchedule

/-- 第160条第1款输出：是否触发重算、新二个月基础期内是否合限。 -/
@[legal_auxiliary "第160条第1款重算侦查羁押期限输出结构"]
structure Art160NewCrimeOutcome where
  recalculateDetentionPeriod : FactStatus
  withinRecalculatedTwoMonths : FactStatus
  deriving DecidableEq, Repr

/-- 第160条第1款：侦查期间发现另有重要罪行的，自发现之日起依第156条重新计算侦查羁押期限。 -/
@[legal_model] def art160RecalculateDetention :
    LegalModel (Art160NewCrimeFacts → Art160NewCrimeOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 160, "1"⟩, "在侦查期间，发现犯罪嫌疑人另有重要罪行的，自发现之日起依照本法第一百五十六条的规定重新计算侦查羁押期限。"⟩
    "在侦查期间发现犯罪嫌疑人另有重要罪行时触发重算，并以发现日为起算日依精确公历二个月核验新基础羁押期限。"
    "限基础二个月重算核验；后续依第156条但书或第158、159条的延长另按各条程序核定。"
    (externalFacts := ["处于侦查期间、发现另有重要罪行、发现日期与核查日期。"])
    (fun f =>
      let trig := f.duringInvestigation.and f.anotherImportantCrimeDiscovered
      let inTwoMonths := trig.and
        (withinCalendarPeriod f.discoveryDate f.checkDate (.months 2) f.startRule f.rollover f.schedule)
      ⟨trig, inTwoMonths⟩)

/-- 第160条第1款全称充要刻画与闰年公历边界检验。 -/
theorem art160_recalculate_detention_iff (f : Art160NewCrimeFacts) :
    ((art160RecalculateDetention.expected f).recalculateDetentionPeriod = .established ↔
      f.duringInvestigation = .established ∧ f.anotherImportantCrimeDiscovered = .established) ∧
    ((art160RecalculateDetention.expected f).recalculateDetentionPeriod = .negated ↔
      f.duringInvestigation = .negated ∨ f.anotherImportantCrimeDiscovered = .negated) ∧
    ((art160RecalculateDetention.expected f).withinRecalculatedTwoMonths = .established ↔
      f.duringInvestigation = .established ∧ f.anotherImportantCrimeDiscovered = .established ∧
      ∃ endDay,
        exactPeriodEnd f.discoveryDate (.months 2) f.startRule f.rollover f.schedule = .determined endDay ∧
        f.discoveryDate.valid = true ∧ f.checkDate.valid = true ∧ endDay.valid = true ∧
        f.discoveryDate.toOrdinal ≤ f.checkDate.toOrdinal ∧
        f.checkDate.toOrdinal ≤ endDay.toOrdinal) ∧
    ((art160RecalculateDetention.expected f).withinRecalculatedTwoMonths = .negated ↔
      f.duringInvestigation = .negated ∨ f.anotherImportantCrimeDiscovered = .negated ∨
      ∃ endDay,
        exactPeriodEnd f.discoveryDate (.months 2) f.startRule f.rollover f.schedule = .determined endDay ∧
        f.discoveryDate.valid = true ∧ f.checkDate.valid = true ∧ endDay.valid = true ∧
        f.discoveryDate.toOrdinal ≤ f.checkDate.toOrdinal ∧
        endDay.toOrdinal < f.checkDate.toOrdinal) := by
  simp [art160RecalculateDetention, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinCalendarPeriod_eq_established_iff, withinCalendarPeriod_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第160条第1款精确公历闰月边界校验：2023-12-31 发现另有重要罪行时，二个月精确届满于 2024-02-29（闰年，03-01 否定）；
非闰年 2022-12-31 精确届满于 2023-02-28（03-01 否定）。 -/
theorem art160_two_months_leap_calendar :
    (art160RecalculateDetention.expected
      { duringInvestigation := .established, anotherImportantCrimeDiscovered := .established,
        discoveryDate := ⟨2023, 12, 31⟩, checkDate := ⟨2024, 2, 29⟩ }).withinRecalculatedTwoMonths = .established ∧
    (art160RecalculateDetention.expected
      { duringInvestigation := .established, anotherImportantCrimeDiscovered := .established,
        discoveryDate := ⟨2023, 12, 31⟩, checkDate := ⟨2024, 3, 1⟩ }).withinRecalculatedTwoMonths = .negated ∧
    (art160RecalculateDetention.expected
      { duringInvestigation := .established, anotherImportantCrimeDiscovered := .established,
        discoveryDate := ⟨2022, 12, 31⟩, checkDate := ⟨2023, 2, 28⟩ }).withinRecalculatedTwoMonths = .established ∧
    (art160RecalculateDetention.expected
      { duringInvestigation := .established, anotherImportantCrimeDiscovered := .established,
        discoveryDate := ⟨2022, 12, 31⟩, checkDate := ⟨2023, 3, 1⟩ }).withinRecalculatedTwoMonths = .negated := by
  decide

/-- 第160条第2款身份不明案件处理输入。 -/
@[legal_model] structure Art160UnknownIdentityFacts where
  refusesTrueNameOrAddress : FactStatus
  identityUnknown : FactStatus
  factsClear : FactStatus
  evidenceReliableSufficient : FactStatus
  trulyCannotClarifyIdentity : FactStatus
  deriving DecidableEq, Repr

/-- 第160条第2款身份不明处理三项输出。 -/
@[legal_auxiliary "第160条第2款身份不明处理输出结构"]
structure Art160UnknownIdentityOutcome where
  mustInvestigateIdentityAndDeferClock : FactStatus
  mustContinueEvidenceInvestigation : FactStatus
  mayProsecuteUnderSelfReportedName : FactStatus
  deriving DecidableEq, Repr

/-- 第160条第2款：不讲真实姓名住址、身份不明的，应调查身份并自查清日起算羁押期，不得停止侦查取证；事实清楚证据确实充分且确实无法查明身份的，可按自报姓名起诉审判。 -/
@[legal_model] def art160UnknownIdentity :
    LegalModel (Art160UnknownIdentityFacts → Art160UnknownIdentityOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 160, "2"⟩, "犯罪嫌疑人不讲真实姓名、住址，身份不明的，应当对其身份进行调查，侦查羁押期限自查清其身份之日起计算，但是不得停止对其犯罪行为的侦查取证。对于犯罪事实清楚，证据确实、充分，确实无法查明其身份的，也可以按其自报的姓名起诉、审判。"⟩
    "不讲真实姓名住址且身份不明时触发身份调查与羁押期延后起算，同时不得停止侦查取证；满足事实清楚、证据确实充分且确实无法查明身份三项要件方可按自报姓名起诉审判。"
    "身份不明的延后起算规则不免除对犯罪行为本身的侦查取证义务。"
    (externalFacts := ["不讲真实姓名或住址、身份不明、犯罪事实清楚、证据确实充分、确实无法查明身份。"])
    (fun f =>
      let unknownId := f.refusesTrueNameOrAddress.and f.identityUnknown
      let selfNameOk := f.factsClear.and (f.evidenceReliableSufficient.and f.trulyCannotClarifyIdentity)
      ⟨unknownId, unknownId, selfNameOk⟩)

/-- 第160条第2款全称充要刻画。 -/
theorem art160_unknown_identity_iff (f : Art160UnknownIdentityFacts) :
    ((art160UnknownIdentity.expected f).mustInvestigateIdentityAndDeferClock = .established ↔
      f.refusesTrueNameOrAddress = .established ∧ f.identityUnknown = .established) ∧
    ((art160UnknownIdentity.expected f).mustInvestigateIdentityAndDeferClock = .negated ↔
      f.refusesTrueNameOrAddress = .negated ∨ f.identityUnknown = .negated) ∧
    ((art160UnknownIdentity.expected f).mustContinueEvidenceInvestigation = .established ↔
      f.refusesTrueNameOrAddress = .established ∧ f.identityUnknown = .established) ∧
    ((art160UnknownIdentity.expected f).mustContinueEvidenceInvestigation = .negated ↔
      f.refusesTrueNameOrAddress = .negated ∨ f.identityUnknown = .negated) ∧
    ((art160UnknownIdentity.expected f).mayProsecuteUnderSelfReportedName = .established ↔
      f.factsClear = .established ∧ f.evidenceReliableSufficient = .established ∧
      f.trulyCannotClarifyIdentity = .established) ∧
    ((art160UnknownIdentity.expected f).mayProsecuteUnderSelfReportedName = .negated ↔
      f.factsClear = .negated ∨ f.evidenceReliableSufficient = .negated ∨
      f.trulyCannotClarifyIdentity = .negated) := by
  simp [art160UnknownIdentity, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第161条：侦查终结前听取辩护律师意见 -/

/-- 第161条侦查终结前听取辩护律师意见输入。 -/
@[legal_model] structure Art161DefenseOpinionFacts where
  beforeInvestigationConcluded : FactStatus
  defenseLawyerRequested : FactStatus
  writtenOpinionSubmitted : FactStatus
  deriving DecidableEq, Repr

/-- 第161条双输出：听取并记录在案义务、书面意见附卷义务。 -/
@[legal_auxiliary "第161条听取辩护律师意见双输出结构"]
structure Art161DefenseOpinionOutcome where
  mustHearAndRecord : FactStatus
  mustAttachWrittenOpinion : FactStatus
  deriving DecidableEq, Repr

/-- 第161条：案件侦查终结前辩护律师提出要求的，侦查机关应当听取意见并记录在案；提出书面意见的应当附卷。 -/
@[legal_model] def art161DefenseOpinion :
    LegalModel (Art161DefenseOpinionFacts → Art161DefenseOpinionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 161, "1"⟩, "在案件侦查终结前，辩护律师提出要求的，侦查机关应当听取辩护律师的意见，并记录在案。辩护律师提出书面意见的，应当附卷。"⟩
    "侦查终结前辩护律师提出要求即触发听取并记录在案义务；提出书面意见（在终结前）即触发附卷义务。"
    "限侦查终结前阶段；非律师辩护人不在本条明文主体范围。"
    (externalFacts := ["处于侦查终结前、辩护律师提出要求、辩护律师提出书面意见。"])
    (fun f =>
      ⟨f.beforeInvestigationConcluded.and f.defenseLawyerRequested,
       f.beforeInvestigationConcluded.and f.writtenOpinionSubmitted⟩)

/-- 第161条全称充要刻画。 -/
theorem art161_defense_opinion_iff (f : Art161DefenseOpinionFacts) :
    ((art161DefenseOpinion.expected f).mustHearAndRecord = .established ↔
      f.beforeInvestigationConcluded = .established ∧ f.defenseLawyerRequested = .established) ∧
    ((art161DefenseOpinion.expected f).mustHearAndRecord = .negated ↔
      f.beforeInvestigationConcluded = .negated ∨ f.defenseLawyerRequested = .negated) ∧
    ((art161DefenseOpinion.expected f).mustAttachWrittenOpinion = .established ↔
      f.beforeInvestigationConcluded = .established ∧ f.writtenOpinionSubmitted = .established) ∧
    ((art161DefenseOpinion.expected f).mustAttachWrittenOpinion = .negated ↔
      f.beforeInvestigationConcluded = .negated ∨ f.writtenOpinionSubmitted = .negated) := by
  simp [art161DefenseOpinion, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第162条：公安机关侦查终结移送审查起诉及认罪记录 -/

/-- 第162条公安机关侦查终结移送与认罪记录输入。 -/
@[legal_model] structure Art162ConclusionTransferFacts where
  factsClear : FactStatus
  evidenceReliableSufficient : FactStatus
  prosecutionOpinionDrafted : FactStatus
  dossierAndEvidenceTransferred : FactStatus
  toSameLevelProcuratorate : FactStatus
  notifiedSuspectAndDefenseLawyer : FactStatus
  suspectVoluntarilyConfessed : FactStatus
  deriving DecidableEq, Repr

/-- 第162条三项输出：移送实质及程序条件完备、移送告知完备、自愿认罪记录随案移送并写明义务。 -/
@[legal_auxiliary "第162条侦查终结移送输出结构"]
structure Art162ConclusionTransferOutcome where
  substantiveStandardMet : FactStatus
  transferCompliant : FactStatus
  mustRecordAndStateConfession : FactStatus
  deriving DecidableEq, Repr

/-- 第162条第1、2款：公安机关侦查终结移送审查决定标准、告知义务及自愿认罪随案移送写明义务。 -/
@[legal_model] def art162ConclusionTransfer :
    LegalModel (Art162ConclusionTransferFacts → Art162ConclusionTransferOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 162, "1"⟩, "公安机关侦查终结的案件，应当做到犯罪事实清楚，证据确实、充分，并且写出起诉意见书，连同案卷材料、证据一并移送同级人民检察院审查决定；同时将案件移送情况告知犯罪嫌疑人及其辩护律师。"⟩
    "事实清楚与证据确实充分为移送起诉实质标准；写出起诉意见书、移送案卷证据至同级检察院并告知嫌疑人及辩护律师为程序要件；自愿认罪须记录在案、随案移送并在起诉意见书中写明。"
    "合并核验第162条两款义务，移送合规不替代人民检察院后续审查起诉决定。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 162, "2"⟩, "犯罪嫌疑人自愿认罪的，应当记录在案，随案移送，并在起诉意见书中写明有关情况。"⟩
        "第162条第2款自愿认罪记录与起诉意见书写明义务。"])
    (externalFacts := ["犯罪事实清楚、证据确实充分、写出起诉意见书、案卷证据一并移送、移送同级检察院、告知嫌疑人及辩护律师、犯罪嫌疑人自愿认罪。"])
    (fun f =>
      let subst := f.factsClear.and f.evidenceReliableSufficient
      let proc := f.prosecutionOpinionDrafted.and
        (f.dossierAndEvidenceTransferred.and
          (f.toSameLevelProcuratorate.and f.notifiedSuspectAndDefenseLawyer))
      ⟨subst, subst.and proc, f.suspectVoluntarilyConfessed⟩)

/-- 第162条全称充要刻画。 -/
theorem art162_conclusion_transfer_iff (f : Art162ConclusionTransferFacts) :
    ((art162ConclusionTransfer.expected f).substantiveStandardMet = .established ↔
      f.factsClear = .established ∧ f.evidenceReliableSufficient = .established) ∧
    ((art162ConclusionTransfer.expected f).substantiveStandardMet = .negated ↔
      f.factsClear = .negated ∨ f.evidenceReliableSufficient = .negated) ∧
    ((art162ConclusionTransfer.expected f).transferCompliant = .established ↔
      f.factsClear = .established ∧ f.evidenceReliableSufficient = .established ∧
      f.prosecutionOpinionDrafted = .established ∧ f.dossierAndEvidenceTransferred = .established ∧
      f.toSameLevelProcuratorate = .established ∧ f.notifiedSuspectAndDefenseLawyer = .established) ∧
    ((art162ConclusionTransfer.expected f).transferCompliant = .negated ↔
      f.factsClear = .negated ∨ f.evidenceReliableSufficient = .negated ∨
      f.prosecutionOpinionDrafted = .negated ∨ f.dossierAndEvidenceTransferred = .negated ∨
      f.toSameLevelProcuratorate = .negated ∨ f.notifiedSuspectAndDefenseLawyer = .negated) ∧
    ((art162ConclusionTransfer.expected f).mustRecordAndStateConfession = .established ↔
      f.suspectVoluntarilyConfessed = .established) ∧
    ((art162ConclusionTransfer.expected f).mustRecordAndStateConfession = .negated ↔
      f.suspectVoluntarilyConfessed = .negated) := by
  simp [art162ConclusionTransfer, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-! ## 第163条：侦查过程中撤销案件与立即释放 -/

/-- 第163条侦查撤销案件与逮捕释放输入。 -/
@[legal_model] structure Art163RevocationFacts where
  duringInvestigation : FactStatus
  shouldNotBearCriminalLiability : FactStatus
  suspectAlreadyArrested : FactStatus
  deriving DecidableEq, Repr

/-- 第163条双输出：应当撤销案件、已被逮捕时应当立即释放发证并通知原批捕检察院。 -/
@[legal_auxiliary "第163条撤销案件双输出结构"]
structure Art163RevocationOutcome where
  mustRevokeCase : FactStatus
  mustReleaseCertifyAndNotifyProcuratorate : FactStatus
  deriving DecidableEq, Repr

/-- 第163条：侦查过程中发现不应对犯罪嫌疑人追究刑事责任的，应当撤销案件；已被逮捕的应当立即释放、发给释放证明并通知原批准逮捕的检察院。 -/
@[legal_model] def art163CaseRevocation :
    LegalModel (Art163RevocationFacts → Art163RevocationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 163, "1"⟩, "在侦查过程中，发现不应对犯罪嫌疑人追究刑事责任的，应当撤销案件；犯罪嫌疑人已被逮捕的，应当立即释放，发给释放证明，并且通知原批准逮捕的人民检察院。"⟩
    "侦查中发现不应追责即触发撤销案件义务；若同时已被逮捕，进一步触发立即释放、发证及通知原批捕检察院义务。"
    "限侦查阶段；未逮捕情形不触发释放证明与通知原批捕检察院义务。"
    (externalFacts := ["处于侦查过程、发现不应追究刑事责任、犯罪嫌疑人已被逮捕。"])
    (fun f =>
      let revoke := f.duringInvestigation.and f.shouldNotBearCriminalLiability
      ⟨revoke, revoke.and f.suspectAlreadyArrested⟩)

/-- 第163条全称充要刻画。 -/
theorem art163_case_revocation_iff (f : Art163RevocationFacts) :
    ((art163CaseRevocation.expected f).mustRevokeCase = .established ↔
      f.duringInvestigation = .established ∧ f.shouldNotBearCriminalLiability = .established) ∧
    ((art163CaseRevocation.expected f).mustRevokeCase = .negated ↔
      f.duringInvestigation = .negated ∨ f.shouldNotBearCriminalLiability = .negated) ∧
    ((art163CaseRevocation.expected f).mustReleaseCertifyAndNotifyProcuratorate = .established ↔
      f.duringInvestigation = .established ∧ f.shouldNotBearCriminalLiability = .established ∧
      f.suspectAlreadyArrested = .established) ∧
    ((art163CaseRevocation.expected f).mustReleaseCertifyAndNotifyProcuratorate = .negated ↔
      f.duringInvestigation = .negated ∨ f.shouldNotBearCriminalLiability = .negated ∨
      f.suspectAlreadyArrested = .negated) := by
  simp [art163CaseRevocation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-! ## 第164–168条：人民检察院对直接受理案件的侦查 -/

/-- 第164条：人民检察院对直接受理案件的侦查适用第二编第二章规定。 -/
@[legal_model] def art164DirectInvestigationApplicability :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 164, "1"⟩, "人民检察院对直接受理的案件的侦查适用本章规定。"⟩
    "人民检察院直接受理案件处于侦查环节时，全面准用第二编第二章侦查程序规定。"
    "仅判定章级准用条件，具体侦查措施仍按相应条款个案核验。"
    (externalFacts := ["属人民检察院直接受理案件、处于侦查活动阶段。"])
    (fun isDirectCase inInvestigation => isDirectCase.and inInvestigation)

/-- 第164条全称充要刻画。 -/
theorem art164_direct_investigation_iff (d i : FactStatus) :
    (art164DirectInvestigationApplicability.expected d i = .established ↔
      d = .established ∧ i = .established) ∧
    (art164DirectInvestigationApplicability.expected d i = .negated ↔
      d = .negated ∨ i = .negated) := by
  simp [art164DirectInvestigationApplicability, FactStatus.and_eq_established_iff,
    and_eq_negated_iff]

/-- 第165条明列的三类法定逮捕、拘留情形依据。 -/
@[legal_model, legal_non_action] inductive Art165CoerciveBasis where
  | art81ArrestGrounds
  | art82Item4SuicideEscape
  | art82Item5EvidenceTampering
  deriving DecidableEq, Repr

/-- 第165条法定逮捕/拘留依据清单。 -/
@[legal_model] def art165CoerciveBases : LegalModel (List Art165CoerciveBasis) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 165, "1"⟩, "人民检察院直接受理的案件中符合本法第八十一条、第八十二条第四项、第五项规定情形，需要逮捕、拘留犯罪嫌疑人的，由人民检察院作出决定，由公安机关执行。"⟩
    "检察院自侦案件仅在第81条逮捕情形及第82条第4项、第5项拘留情形下适用检察院决定、公安机关执行规则。"
    "本条未列举第82条其他项，须严格按明列三项核验。"
    [.art81ArrestGrounds, .art82Item4SuicideEscape, .art82Item5EvidenceTampering]

/-- 第165条法定依据词项映射。 -/
@[legal_model] def art165CoerciveBasisTerms :
    LegalModel.EnumerationMapping art165CoerciveBases :=
  art165CoerciveBases.mapAtoms [
    ("本法第八十一条", .art81ArrestGrounds),
    ("第八十二条第四项", .art82Item4SuicideEscape),
    ("第五项", .art82Item5EvidenceTampering)
  ]

/-- 第165条直接受理案件逮捕、拘留决定与执行输入。 -/
@[legal_model] structure Art165DecisionExecutionFacts where
  isDirectProcuratorialCase : FactStatus
  meetsBasis : Art165CoerciveBasis → FactStatus
  needsArrestOrDetention : FactStatus
  procuratorateDecided : FactStatus

/-- 第165条双输出：检察院决定权限条件成立、公安机关执行义务成立。 -/
@[legal_auxiliary "第165条决定与执行双输出结构"]
structure Art165DecisionExecutionOutcome where
  procuratorateAuthorizedToDecide : FactStatus
  publicSecurityMustExecute : FactStatus
  deriving DecidableEq, Repr

/-- 第165条：直接受理案件中符合法定三项情形且需逮捕拘留的，由人民检察院决定、公安机关执行。 -/
@[legal_model] def art165DecisionAndExecution :
    LegalModel (Art165DecisionExecutionFacts → Art165DecisionExecutionOutcome) :=
  LegalModel.literal
    art165CoerciveBases.reading.source
    "检察院决定权须同时满足直接受理案件、符合三项法定情形之一且确需逮捕拘留；公安机关执行义务以检察院已作出合法决定为前提。"
    "区隔决定权归属（检察院）与执行权归属（公安机关），不以决定权限替代实际决定。"
    (externalFacts := ["直接受理案件、第81条/第82条第4、5项情形、逮捕拘留必要性、检察院实际作出决定。"])
    (fun f =>
      let basisMet := anyStatus (art165CoerciveBases.expected.map f.meetsBasis)
      let auth := f.isDirectProcuratorialCase.and (basisMet.and f.needsArrestOrDetention)
      ⟨auth, auth.and f.procuratorateDecided⟩)

/-- 第165条全称充要刻画。 -/
theorem art165_decision_and_execution_iff (f : Art165DecisionExecutionFacts) :
    ((art165DecisionAndExecution.expected f).procuratorateAuthorizedToDecide = .established ↔
      f.isDirectProcuratorialCase = .established ∧
      (f.meetsBasis .art81ArrestGrounds = .established ∨
       f.meetsBasis .art82Item4SuicideEscape = .established ∨
       f.meetsBasis .art82Item5EvidenceTampering = .established) ∧
      f.needsArrestOrDetention = .established) ∧
    ((art165DecisionAndExecution.expected f).procuratorateAuthorizedToDecide = .negated ↔
      f.isDirectProcuratorialCase = .negated ∨
      (f.meetsBasis .art81ArrestGrounds = .negated ∧
       f.meetsBasis .art82Item4SuicideEscape = .negated ∧
       f.meetsBasis .art82Item5EvidenceTampering = .negated) ∨
      f.needsArrestOrDetention = .negated) ∧
    ((art165DecisionAndExecution.expected f).publicSecurityMustExecute = .established ↔
      f.isDirectProcuratorialCase = .established ∧
      (f.meetsBasis .art81ArrestGrounds = .established ∨
       f.meetsBasis .art82Item4SuicideEscape = .established ∨
       f.meetsBasis .art82Item5EvidenceTampering = .established) ∧
      f.needsArrestOrDetention = .established ∧
      f.procuratorateDecided = .established) ∧
    ((art165DecisionAndExecution.expected f).publicSecurityMustExecute = .negated ↔
      f.isDirectProcuratorialCase = .negated ∨
      (f.meetsBasis .art81ArrestGrounds = .negated ∧
       f.meetsBasis .art82Item4SuicideEscape = .negated ∧
       f.meetsBasis .art82Item5EvidenceTampering = .negated) ∨
      f.needsArrestOrDetention = .negated ∨
      f.procuratorateDecided = .negated) := by
  simp [art165DecisionAndExecution, art165CoerciveBases, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第166条直接受理案件拘留后24小时讯问及不当拘留释放输入。 -/
@[legal_model] structure Art166DetentionInterrogationFacts where
  isDirectDetainee : FactStatus
  hoursToInterrogation : Option Nat
  foundShouldNotDetain : FactStatus
  deriving DecidableEq, Repr

/-- 第166条双输出：24小时内讯问合规、发现不当拘留必须立即释放并发证。 -/
@[legal_auxiliary "第166条讯问与释放双输出结构"]
structure Art166DetentionInterrogationOutcome where
  interrogationWithin24Hours : FactStatus
  mustImmediatelyReleaseWithCert : FactStatus
  deriving DecidableEq, Repr

/-- 第166条：直接受理案件被拘留人应在拘留后二十四小时以内讯问；发现不应当拘留的必须立即释放并发给释放证明。 -/
@[legal_model] def art166DetentionInterrogation :
    LegalModel (Art166DetentionInterrogationFacts → Art166DetentionInterrogationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 166, "1"⟩, "人民检察院对直接受理的案件中被拘留的人，应当在拘留后的二十四小时以内进行讯问。在发现不应当拘留的时候，必须立即释放，发给释放证明。"⟩
    "二十四小时以内含本数（≤24小时）；发现不应当拘留独立触发立即释放并发给释放证明义务，不以讯问时限是否届满为前提。"
    "限直接受理案件被拘留人；小时数缺省时保留未决。"
    (externalFacts := ["属检察院直接受理案件被拘留人、拘留至讯问小时数、发现不应当拘留。"])
    (fun f =>
      ⟨f.isDirectDetainee.and (withinLimit 24 f.hoursToInterrogation),
       f.isDirectDetainee.and f.foundShouldNotDetain⟩)

/-- 第166条全称充要刻画。 -/
theorem art166_detention_interrogation_iff (f : Art166DetentionInterrogationFacts) :
    ((art166DetentionInterrogation.expected f).interrogationWithin24Hours = .established ↔
      f.isDirectDetainee = .established ∧ ∃ h, f.hoursToInterrogation = some h ∧ h ≤ 24) ∧
    ((art166DetentionInterrogation.expected f).interrogationWithin24Hours = .negated ↔
      f.isDirectDetainee = .negated ∨ ∃ h, f.hoursToInterrogation = some h ∧ 24 < h) ∧
    ((art166DetentionInterrogation.expected f).mustImmediatelyReleaseWithCert = .established ↔
      f.isDirectDetainee = .established ∧ f.foundShouldNotDetain = .established) ∧
    ((art166DetentionInterrogation.expected f).mustImmediatelyReleaseWithCert = .negated ↔
      f.isDirectDetainee = .negated ∨ f.foundShouldNotDetain = .negated) := by
  simp [art166DetentionInterrogation, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第167条直接受理案件拘留后14日/延长1-3日决定逮捕及释放变更输入。 -/
@[legal_model] structure Art167ArrestDecisionFacts where
  isDirectDetainee : FactStatus
  needsArrest : FactStatus
  specialCircumstance : FactStatus
  extraDays : Option Nat
  elapsedDays : Option Nat
  needsContinuedInvestigation : FactStatus
  meetsBailOrSurveillance : FactStatus
  deriving DecidableEq, Repr

/-- 第167条四项输出：14日通常期内合限、特殊延长1-3日路径合限、不需逮捕立即释放、符合条件取保或监视居住。 -/
@[legal_auxiliary "第167条决定逮捕期限与分流四输出结构"]
structure Art167ArrestDecisionOutcome where
  withinRegular14Days : FactStatus
  withinSpecialExtendedWindow : FactStatus
  mustImmediatelyRelease : FactStatus
  mayApplyBailOrSurveillance : FactStatus
  deriving DecidableEq, Repr

/-- 第167条：直接受理案件被拘留人需逮捕的应在十四日内决定，特殊情况可延长一日至三日；不需逮捕立即释放，需继续侦查且符合条件的取保候审或监视居住。 -/
@[legal_model] def art167ArrestDecisionLimits :
    LegalModel (Art167ArrestDecisionFacts → Art167ArrestDecisionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 167, "1"⟩, "人民检察院对直接受理的案件中被拘留的人，认为需要逮捕的，应当在十四日以内作出决定。在特殊情况下，决定逮捕的时间可以延长一日至三日。对不需要逮捕的，应当立即释放；对需要继续侦查，并且符合取保候审、监视居住条件的，依法取保候审或者监视居住。"⟩
    "通常期限为14日以内（含本数）；特殊延长须满足特殊情况、延长日数在1至3日闭区间且总日数不超过14+延长日数；不需要逮捕触发立即释放，且在需要继续侦查并符合条件时可依法取保候审或监视居住。"
    "限直接受理案件被拘留人；延长日数或已过日数缺省时保留未决，不静默假设延长满3日。"
    (externalFacts := ["直接受理被拘留人、认为需要逮捕、特殊情况、延长日数、拘留后经过日数、需要继续侦查、符合取保候审或监视居住条件。"])
    (fun f =>
      let needBase := f.isDirectDetainee.and f.needsArrest
      let reg := needBase.and (withinLimit 14 f.elapsedDays)
      let ext := needBase.and (f.specialCircumstance.and
        (match f.extraDays with
         | none => .undetermined
         | some e => (inClosedRange 1 3 (some e)).and (withinLimit (14 + e) f.elapsedDays)))
      let noNeed := f.isDirectDetainee.and f.needsArrest.not
      let alt := noNeed.and (f.needsContinuedInvestigation.and f.meetsBailOrSurveillance)
      ⟨reg, ext, noNeed, alt⟩)

/-- 第167条全称充要刻画（锁定四项输出及特殊延长 `1 ≤ e ≤ 3` 与 `d ≤ 14 + e` 精确边界）。 -/
theorem art167_arrest_decision_limits_iff (f : Art167ArrestDecisionFacts) :
    ((art167ArrestDecisionLimits.expected f).withinRegular14Days = .established ↔
      f.isDirectDetainee = .established ∧ f.needsArrest = .established ∧
      ∃ d, f.elapsedDays = some d ∧ d ≤ 14) ∧
    ((art167ArrestDecisionLimits.expected f).withinRegular14Days = .negated ↔
      f.isDirectDetainee = .negated ∨ f.needsArrest = .negated ∨
      ∃ d, f.elapsedDays = some d ∧ 14 < d) ∧
    ((art167ArrestDecisionLimits.expected f).withinSpecialExtendedWindow = .established ↔
      f.isDirectDetainee = .established ∧ f.needsArrest = .established ∧
      f.specialCircumstance = .established ∧
      ∃ e, f.extraDays = some e ∧ 1 ≤ e ∧ e ≤ 3 ∧ ∃ d, f.elapsedDays = some d ∧ d ≤ 14 + e) ∧
    ((art167ArrestDecisionLimits.expected f).withinSpecialExtendedWindow = .negated ↔
      f.isDirectDetainee = .negated ∨ f.needsArrest = .negated ∨
      f.specialCircumstance = .negated ∨
      ∃ e, f.extraDays = some e ∧
        ((e < 1 ∨ 3 < e) ∨ ∃ d, f.elapsedDays = some d ∧ 14 + e < d)) ∧
    ((art167ArrestDecisionLimits.expected f).mustImmediatelyRelease = .established ↔
      f.isDirectDetainee = .established ∧ f.needsArrest = .negated) ∧
    ((art167ArrestDecisionLimits.expected f).mustImmediatelyRelease = .negated ↔
      f.isDirectDetainee = .negated ∨ f.needsArrest = .established) ∧
    ((art167ArrestDecisionLimits.expected f).mayApplyBailOrSurveillance = .established ↔
      f.isDirectDetainee = .established ∧ f.needsArrest = .negated ∧
      f.needsContinuedInvestigation = .established ∧ f.meetsBailOrSurveillance = .established) ∧
    ((art167ArrestDecisionLimits.expected f).mayApplyBailOrSurveillance = .negated ↔
      f.isDirectDetainee = .negated ∨ f.needsArrest = .established ∨
      f.needsContinuedInvestigation = .negated ∨ f.meetsBailOrSurveillance = .negated) := by
  cases he : f.extraDays with
  | none =>
    simp [art167ArrestDecisionLimits, he, FactStatus.and_eq_established_iff, and_eq_negated_iff,
      withinLimit_eq_established_iff, withinLimit_eq_negated_iff,
      not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]
  | some e =>
    simp [art167ArrestDecisionLimits, he, FactStatus.and_eq_established_iff, and_eq_negated_iff,
      withinLimit_eq_established_iff, withinLimit_eq_negated_iff,
      inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff,
      not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]

/-- 第168条明列的检察院侦查终结三种决定类型。 -/
@[legal_model, legal_non_action] inductive Art168ConclusionDisposition where
  | initiatePublicProsecution
  | nonProsecution
  | revokeCase
  deriving DecidableEq, Repr

/-- 第168条检察院侦查终结决定清单。 -/
@[legal_model] def art168ConclusionDispositions : LegalModel (List Art168ConclusionDisposition) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 168, "1"⟩, "人民检察院侦查终结的案件，应当作出提起公诉、不起诉或者撤销案件的决定。"⟩
    "人民检察院自侦案件侦查终结后必须且仅在提起公诉、不起诉、撤销案件三种决定中择一作出。"
    "具体实体条件分别衔接第163、176、177条。"
    [.initiatePublicProsecution, .nonProsecution, .revokeCase]

/-- 第168条决定类型原文词项映射。 -/
@[legal_model] def art168ConclusionDispositionTerms :
    LegalModel.EnumerationMapping art168ConclusionDispositions :=
  art168ConclusionDispositions.mapAtoms [
    ("提起公诉", .initiatePublicProsecution),
    ("不起诉", .nonProsecution),
    ("撤销案件", .revokeCase)
  ]

/-- 第168条侦查终结决定分流评估输入。 -/
@[legal_model] structure Art168DispositionFacts where
  investigationConcluded : FactStatus
  meetsProsecutionStandard : FactStatus
  meetsNonProsecutionGround : FactStatus
  meetsRevocationGround : FactStatus
  deriving DecidableEq, Repr

/-- 第168条三项法定决定触发状态输出。 -/
@[legal_auxiliary "第168条侦查终结分流输出结构"]
structure Art168DispositionOutcome where
  mustMakeOneStatutoryDisposition : FactStatus
  selectedDisposition : Art168ConclusionDisposition → FactStatus

/-- 第168条：检察院侦查终结案件的决定义务与三项分流核验。 -/
@[legal_model] def art168DispositionEval :
    LegalModel (Art168DispositionFacts → Art168DispositionOutcome) :=
  LegalModel.literal
    art168ConclusionDispositions.reading.source
    "侦查终结即触发必须作出三种法定决定之一的程序义务，三种决定分别以对应实体前提为触发条件。"
    "限人民检察院自侦终结案件；如实保留各分支独立三态，不擅自合并实体条件。"
    (externalFacts := ["侦查已终结、符合起诉标准、符合不起诉事由、符合撤销案件事由。"])
    (fun f =>
      ⟨f.investigationConcluded,
       fun
         | .initiatePublicProsecution => f.investigationConcluded.and f.meetsProsecutionStandard
         | .nonProsecution => f.investigationConcluded.and f.meetsNonProsecutionGround
         | .revokeCase => f.investigationConcluded.and f.meetsRevocationGround⟩)

/-- 第168条全称充要刻画。 -/
theorem art168_disposition_eval_iff (f : Art168DispositionFacts) :
    ((art168DispositionEval.expected f).mustMakeOneStatutoryDisposition = .established ↔
      f.investigationConcluded = .established) ∧
    ((art168DispositionEval.expected f).mustMakeOneStatutoryDisposition = .negated ↔
      f.investigationConcluded = .negated) ∧
    ((art168DispositionEval.expected f).selectedDisposition .initiatePublicProsecution = .established ↔
      f.investigationConcluded = .established ∧ f.meetsProsecutionStandard = .established) ∧
    ((art168DispositionEval.expected f).selectedDisposition .initiatePublicProsecution = .negated ↔
      f.investigationConcluded = .negated ∨ f.meetsProsecutionStandard = .negated) ∧
    ((art168DispositionEval.expected f).selectedDisposition .nonProsecution = .established ↔
      f.investigationConcluded = .established ∧ f.meetsNonProsecutionGround = .established) ∧
    ((art168DispositionEval.expected f).selectedDisposition .nonProsecution = .negated ↔
      f.investigationConcluded = .negated ∨ f.meetsNonProsecutionGround = .negated) ∧
    ((art168DispositionEval.expected f).selectedDisposition .revokeCase = .established ↔
      f.investigationConcluded = .established ∧ f.meetsRevocationGround = .established) ∧
    ((art168DispositionEval.expected f).selectedDisposition .revokeCase = .negated ↔
      f.investigationConcluded = .negated ∨ f.meetsRevocationGround = .negated) := by
  simp [art168DispositionEval, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.InvestigationConclusionAndProcuratorial
