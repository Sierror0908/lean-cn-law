import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Constitutional.PublicOffice.HkBasicLawCommon

/-!
# 《中华人民共和国香港特别行政区基本法》行政长官与行政机关（第43、45至65条）

- **正式法名**：《中华人民共和国香港特别行政区基本法》（全国目录 `cn_02_017`）
- **版本与施行**：1990 年 4 月 4 日通过，1997 年 7 月 1 日施行（版本键 `1997-07-01`；
  原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5/法律/香港特别行政区基本法`）。
- **已建模条款**：第四章第一节行政长官（第 43、45 至 58 条；第 44 条已由既有模块
  `CnLaw.Semantics.Constitutional.PublicOffice.Eligibility` 登记，本模块不重复覆盖）与
  第二节行政机关（第 59 至 65 条），共 22 条。
- **阅读导航**：
  1. 第 43、45 至 48 条：行政长官双重负责地位、当地产生与中央任命、五年任期与连任一次限制、
     廉洁奉公与向终审法院首席法官申报财产、十三项法定职权明列；
  2. 第 49 至 53 条：法案三个月内发回与三分之二全体议员再次通过后一个月内签署或解散（精确公历月运算与 `VotingThreshold`）、
     一任仅限解散立法会一次及由此触发的二次拒绝签署锁死定理（`art49_art50_single_dissolution_cap_forces_signature`）、
     临时拨款与解散期间上一财政年度开支标准上限、三种必须辞职情形、短期代理顺位（政务司长→财政司长→律政司长）
     与六个月补选期限及第 46/53 条补选任期双读法分歧证明（`art46_art53_replacement_term_divergence`）；
  3. 第 54 至 65 条：行政会议组成/资格/任期上限、四类必征询事项与三类例外及不采纳多数意见记明理由、
     廉政公署与审计署独立性、特区政府首长与司局处署架构、主要官员连续通常居住满十五年资格、
     特区政府六项职权、律政司刑事检察独立性、对立法会四项负责义务及咨询组织保留。
- **共用计算口径与边界**：
  - 三个月（第 49 条）、一个月（第 49 条）、六个月（第 53 条第 2 款）均采用 `CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped?` 精确公历月运算；
  - 立法会全体议员三分之二多数（第 49、52 条）采用 `CnLaw.VotingThreshold.atLeastTwoThirds`；
  - 临时拨款开支上限采用整数“分”（`Nat`）比较，杜绝浮点近似。
-/

namespace CnLaw.Semantics.Constitutional.HongKongBasicLaw.ChiefExecutiveAndExecutive

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Constitutional.HongKongBasicLaw

/-! ## 第四章第一节 行政长官（第 43、45 至 58 条） -/

/-- 第 43 条：行政长官首长代表地位与双重负责要件。 -/
@[legal_model] structure Art43Facts where
  representsHksarAsHead : FactStatus
  accountableToCpgPerBasicLaw : FactStatus
  accountableToHksarPerBasicLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43DualAccountability : LegalModel (Art43Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 43) "2"
      "香港特别行政区行政长官依照本法的规定对中央人民政府和香港特别行政区负责。")
    "行政长官作为香港特区首长代表香港特区，须同时对中央人民政府和香港特别行政区双重负责。"
    "缺任一方负责机制即不满足第43条宪法定位。"
    (fun f => FactStatus.all [f.representsHksarAsHead, f.accountableToCpgPerBasicLaw,
      f.accountableToHksarPerBasicLaw])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 43) "1"
        "香港特别行政区行政长官是香港特别行政区的首长，代表香港特别行政区。")
        "第1款确立行政长官的首长与代表地位。"
    ])
    (externalFacts := ["是否以首长身份代表香港特区", "是否依基本法对中央人民政府负责", "是否依基本法对香港特区负责"])

theorem art43_requires_both_cpg_and_hksar_accountability (f : Art43Facts) :
    art43DualAccountability.expected f = .established ↔
      f.representsHksarAsHead = .established ∧
      f.accountableToCpgPerBasicLaw = .established ∧
      f.accountableToHksarPerBasicLaw = .established := by
  simp [art43DualAccountability, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 45 条：行政长官当地选举或协商产生与中央人民政府任命要件。 -/
@[legal_model] structure Art45Facts where
  selectedLocallyByElection : FactStatus
  selectedLocallyByConsultation : FactStatus
  compliesWithAnnexI : FactStatus
  appointedByCpg : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45CeSelectionAndAppointment : LegalModel (Art45Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 45) "1"
      "香港特别行政区行政长官在当地通过选举或协商产生，由中央人民政府任命。")
    "行政长官须依照附件一在当地通过选举或协商产生，并经中央人民政府任命后方为有效产生。"
    "第2款循序渐进最终达至提名委员会按民主程序提名后普选产生的目标作为长期宪制原则，不替代现行附件一具体办法。"
    (fun f => FactStatus.all [f.selectedLocallyByElection.or f.selectedLocallyByConsultation,
      f.compliesWithAnnexI, f.appointedByCpg])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 45) "2"
        "行政长官的产生办法根据香港特别行政区的实际情况和循序渐进的原则而规定，最终达至由一个有广泛代表性的提名委员会按民主程序提名后普选产生的目标。")
        "第2款确立实际情况、循序渐进与提名委员会提名普选最终目标。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 45) "3"
        "行政长官产生的具体办法由附件一《香港特别行政区行政长官的产生办法》规定。")
        "第3款转致附件一具体产生办法。"
    ])
    (externalFacts := ["是否在当地通过选举或协商产生", "是否符合附件一现行办法", "是否获中央人民政府任命"])

theorem art45_appointment_by_cpg_mandatory (f : Art45Facts)
    (hnoappt : f.appointedByCpg = .negated) :
    art45CeSelectionAndAppointment.expected f = .negated := by
  simp [art45CeSelectionAndAppointment, LegalModel.literal, hnoappt,
    FactStatus.all, fs_and_negated, fs_negated_and]

/-- 第 46 条：行政长官任期五年与连任一次限制要件（含 2005 年释法五年任期选委会制度历史适用域与修改后产生办法转接）。 -/
@[legal_model] structure Art46Facts where
  termYears : Nat
  priorConsecutiveTermsServed : Nat
  isReplacementAfterMidtermVacancy : Bool
  underUnamendedFiveYearEcRegime : FactStatus
  predecessorRemainingMonths : Option Nat
  amendedSelectionMethodTermMonths : Option Nat
  proposedReplacementTermMonths : Nat
  deriving DecidableEq, Repr

/-- 第 46 条判定结果：包含正常任期合规性、连任资格、以及补选行政长官任期月数的两项读法（字面60个月 vs 2005年释法：旧五年任期选委会制取剩余任期，产生办法修改后转依新办法或待核）。 -/
@[legal_model] structure Art46Outcome where
  regularFiveYearTermCompliant : FactStatus
  eligibleForConsecutiveTerm : FactStatus
  replacementTermMonthsLiteral : Option Nat
  replacementTermMonthsNpcsc2005 : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art46CeTermAndReelection : LegalModel (Art46Facts → Art46Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 46) "1"
      "香港特别行政区行政长官任期五年，可连任一次。")
    "行政长官正常任期为五年，最多连续任职两届（已连续任职达两届即不得直接连任）；任内缺位补选产生的新行政长官任期长度存在字面五年与2005年全国人大常委会释法两项对照读法：后者仅在2007年前未按附件一修改的五年任期选举委员会制度下直接确定为原行政长官剩余任期，若2007年后行政长官产生办法经依法修改则须转由修改后的产生办法确定（未输入新办法月数或制度未明时保持 `none` 待核）。"
    "2005年4月27日全国人大常委会关于第53条第2款的解释末段明确区分2007年前五年任期选委会制度与2007年后产生办法修改情形；本模型不主张修改后新制必然给出不同月数，而在未输入新规时保持待核；连续任期计算与补选任期是否计入一届交由法学专家复核。"
    (fun f =>
      let regularOk := FactStatus.ofBool (decide (f.termYears == 5))
      let reelectOk := FactStatus.ofBool (decide (f.priorConsecutiveTermsServed ≤ 1))
      let repLit := if f.isReplacementAfterMidtermVacancy then some 60 else some (f.termYears * 12)
      let repNpcsc :=
        if !f.isReplacementAfterMidtermVacancy then some (f.termYears * 12)
        else match f.underUnamendedFiveYearEcRegime with
          | .established => f.predecessorRemainingMonths
          | .negated => f.amendedSelectionMethodTermMonths
          | .undetermined => none
      ⟨regularOk, reelectOk, repLit, repNpcsc⟩)
    (externalFacts := ["任期年数", "此前连续已任职届数", "是否属任期内缺位补选", "是否处于2007年前未修改之五年任期选委会制度（已修改为 negated，未明为 undetermined）", "原行政长官剩余任期月数", "产生办法修改后新办法另行规定的补选任期月数（未输入时为 none）"])

theorem art46_blocks_third_consecutive_term (f : Art46Facts)
    (h2 : 2 ≤ f.priorConsecutiveTermsServed) :
    (art46CeTermAndReelection.expected f).eligibleForConsecutiveTerm = .negated := by
  have hn : ¬ f.priorConsecutiveTermsServed ≤ 1 := by omega
  simp [art46CeTermAndReelection, LegalModel.literal, hn, FactStatus.ofBool]

/-- 第 47 条：行政长官廉洁奉公与向终审法院首席法官申报财产要件。 -/
@[legal_model] structure Art47Facts where
  honestAndDedicated : FactStatus
  declaredAssetsUponAssumingOffice : FactStatus
  declaredToChiefJusticeOfCfa : FactStatus
  recordedOnFile : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47IntegrityAndAssetDeclaration : LegalModel (Art47Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 47) "2"
      "行政长官就任时应向香港特别行政区终审法院首席法官申报财产，记录在案。")
    "行政长官须廉洁奉公、尽忠职守，并于就任时向终审法院首席法官申报财产且记录在案。"
    "向其他机关而非终审法院首席法官申报不满足第47条第2款明文受领主体要件。"
    (fun f => FactStatus.all [f.honestAndDedicated, f.declaredAssetsUponAssumingOffice,
      f.declaredToChiefJusticeOfCfa, f.recordedOnFile])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 47) "1" "香港特别行政区行政长官必须廉洁奉公、尽忠职守。")
        "第1款规定行政长官廉洁奉公、尽忠职守义务。"
    ])
    (externalFacts := ["是否廉洁奉公尽忠职守", "是否于就任时申报财产", "受领对象是否为终审法院首席法官", "是否记录在案"])

theorem art47_asset_declaration_requires_cfa_chief_justice (f : Art47Facts)
    (hnocj : f.declaredToChiefJusticeOfCfa = .negated) :
    art47IntegrityAndAssetDeclaration.expected f = .negated := by
  simp [art47IntegrityAndAssetDeclaration, LegalModel.literal, hnocj,
    FactStatus.all, fs_negated_and, fs_and_negated]

/-- 第 48 条明列的行政长官十三项法定职权。 -/
@[legal_model, legal_non_action] inductive Art48CePower where
  | leadGovernment
  | executeBasicLawAndApplicableLaws
  | signBillsAndBudgetsAndFileWithCpg
  | decidePoliciesAndIssueExecutiveOrders
  | nominateAndRecommendRemovalOfPrincipalOfficials
  | appointAndRemoveJudgesPerLaw
  | appointAndRemovePublicOfficeHoldersPerLaw
  | implementCpgDirectives
  | conductAuthorizedExternalAndOtherAffairs
  | approveFiscalMotionsToLegCo
  | decideOfficialTestimonyOnSecurityOrVitalPublicInterest
  | pardonOrCommuteCriminalPenalties
  | handlePetitionsAndComplaints
  deriving DecidableEq, Repr

@[legal_model] def art48CePowers : LegalModel (List Art48CePower) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 48) "1"
      "香港特别行政区行政长官行使下列职权：\n（一）领导香港特别行政区政府；\n（二）负责执行本法和依照本法适用于香港特别行政区的其他法律；\n（三）签署立法会通过的法案，公布法律；\n签署立法会通过的财政预算案，将财政预算、决算报中央人民政府备案；\n（四）决定政府政策和发布行政命令；\n（五）提名并报请中央人民政府任命下列主要官员：各司司长、副司长，各局局长，廉政专员，审计署署长，警务处处长，入境事务处处长，海关关长；建议中央人民政府免除上述官员职务；\n（六）依照法定程序任免各级法院法官；\n（七）依照法定程序任免公职人员；\n（八）执行中央人民政府就本法规定的有关事务发出的指令；\n（九）代表香港特别行政区政府处理中央授权的对外事务和其他事务；\n（十）批准向立法会提出有关财政收入或支出的动议；\n（十一）根据安全和重大公共利益的考虑，决定政府官员或其他负责政府公务的人员是否向立法会或其属下的委员会作证和提供证据；\n（十二）赦免或减轻刑事罪犯的刑罚；\n（十三）处理请愿、申诉事项。")
    "第48条明列行政长官十三项职权，其中第（五）项限定八类主要官员须由行政长官提名报请中央人民政府任命或建议免除，第（十一）项允许基于安全和重大公共利益考量决定官员是否向立法会作证供证。"
    "各项职权的具体程序限制分别受第49、56、88至90条等专门条款制约。另注分款定位差异：官方正文连续列举十三项不另分款（故本模型按 `paragraph \"1\"` 整段绑定），仓库自动生成骨架 `CnLawNational/S/Constitutional/S017/Part001.lean` 因原始文本换行切分将第（四）至（十三）项归入第2款，两者对应同一条完整十三项正文。第（十一）项“安全和重大公共利益”系并列合取还是择一满足，交由法学专家复核。"
    [.leadGovernment, .executeBasicLawAndApplicableLaws, .signBillsAndBudgetsAndFileWithCpg,
     .decidePoliciesAndIssueExecutiveOrders, .nominateAndRecommendRemovalOfPrincipalOfficials,
     .appointAndRemoveJudgesPerLaw, .appointAndRemovePublicOfficeHoldersPerLaw,
     .implementCpgDirectives, .conductAuthorizedExternalAndOtherAffairs,
     .approveFiscalMotionsToLegCo, .decideOfficialTestimonyOnSecurityOrVitalPublicInterest,
     .pardonOrCommuteCriminalPenalties, .handlePetitionsAndComplaints]

@[legal_model] def art48CePowerTerms : LegalModel.EnumerationMapping art48CePowers :=
  art48CePowers.mapAtoms [
    ("领导香港特别行政区政府", .leadGovernment),
    ("负责执行本法和依照本法适用于香港特别行政区的其他法律", .executeBasicLawAndApplicableLaws),
    ("签署立法会通过的法案，公布法律", .signBillsAndBudgetsAndFileWithCpg),
    ("决定政府政策和发布行政命令", .decidePoliciesAndIssueExecutiveOrders),
    ("提名并报请中央人民政府任命下列主要官员", .nominateAndRecommendRemovalOfPrincipalOfficials),
    ("依照法定程序任免各级法院法官", .appointAndRemoveJudgesPerLaw),
    ("依照法定程序任免公职人员", .appointAndRemovePublicOfficeHoldersPerLaw),
    ("执行中央人民政府就本法规定的有关事务发出的指令", .implementCpgDirectives),
    ("代表香港特别行政区政府处理中央授权的对外事务和其他事务", .conductAuthorizedExternalAndOtherAffairs),
    ("批准向立法会提出有关财政收入或支出的动议", .approveFiscalMotionsToLegCo),
    ("根据安全和重大公共利益的考虑，决定政府官员或其他负责政府公务的人员是否向立法会或其属下的委员会作证和提供证据", .decideOfficialTestimonyOnSecurityOrVitalPublicInterest),
    ("赦免或减轻刑事罪犯的刑罚", .pardonOrCommuteCriminalPenalties),
    ("处理请愿、申诉事项", .handlePetitionsAndComplaints)
  ]

/-- 第 48 条：行政长官行使特定法定职权的程序合规要件。 -/
@[legal_model] structure Art48Facts where
  power : Art48CePower
  followsStatutoryProcedure : FactStatus
  securityOrVitalPublicInterestGrounded : FactStatus
  reportedToCpgWhenRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48CePowerExercise : LegalModel (Art48Facts → FactStatus) :=
  art48CePowers.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art48CePowers.expected.contains f.power)
      let extra := match f.power with
        | .decideOfficialTestimonyOnSecurityOrVitalPublicInterest =>
            f.securityOrVitalPublicInterestGrounded
        | .signBillsAndBudgetsAndFileWithCpg | .nominateAndRecommendRemovalOfPrincipalOfficials =>
            f.reportedToCpgWhenRequired
        | _ => .established
      FactStatus.all [listed, f.followsStatutoryProcedure, extra])
    "行政长官行使第48条职权须符合法定程序；涉及预算决算备案与主要官员任免须报请中央人民政府，决定官员是否向立法会作证须基于安全和重大公共利益考量。"
    "不替代对具体赦免权限或司法复核边界的个案实体审查。"

theorem art48_testimony_privilege_requires_security_or_vital_interest (f : Art48Facts)
    (hp : f.power = .decideOfficialTestimonyOnSecurityOrVitalPublicInterest) :
    art48CePowerExercise.expected f = .established ↔
      f.followsStatutoryProcedure = .established ∧
      f.securityOrVitalPublicInterestGrounded = .established := by
  simp [art48CePowerExercise, LegalModel.withExpected, art48CePowers, LegalModel.literal,
    hp, FactStatus.ofBool, FactStatus.all_eq_established_iff]

/-- 第 49 条：法案三个月内发回重议与三分之二全体议员再次通过后一个月内签署或依法按第 50 条处理要件。 -/
@[legal_model] structure Art49Facts where
  billPassedDate : Ymd
  returnActionDate : Ymd
  deemedIncompatibleWithOverallInterests : FactStatus
  repassTally : Tally
  repassDate : Ymd
  signActionDate : Ymd
  ceSignsAndPromulgates : FactStatus
  ceInvokesArt50Dissolution : FactStatus
  art50DissolutionLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art49Outcome where
  returnWithinThreeMonths : FactStatus
  returnLawful : FactStatus
  repassedByTwoThirdsOfAllMembers : FactStatus
  signWithinOneMonth : FactStatus
  postRepassCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "全体议员三分之二多数表决规则（第49、52、73、159条共用基准）"]
def twoThirdsAllMembersRule : VoteRule :=
  { quorum := none
    approval := atLeastTwoThirds
    approvalBase := .totalEligible
    minTotal := 1 }

@[legal_model] def art49BillReturnAndRepass : LegalModel (Art49Facts → Art49Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 49) "1"
      "香港特别行政区行政长官如认为立法会通过的法案不符合香港特别行政区的整体利益，可在三个月内将法案发回立法会重议，立法会如以不少于全体议员三分之二多数再次通过原案，行政长官必须在一个月内签署公布或按本法第五十条的规定处理。")
    "行政长官认为法案不符合整体利益可在三个公历月内发回重议；立法会以不少于全体议员三分之二多数再次通过原案的，行政长官必须在一个公历月内签署公布，或者在依法具备第50条解散资格的前提下援引第50条处理（仅声称援引但不具备第50条合法解散资格不能替代一个月内签署公布）。"
    "三个月与一个月均按公历加月（无对应日取月末）计算；单独调用本条时须由 `art50DissolutionLawful` 传入第50条合法性核定结果，同案端到端联立检验见下方 `art49And50JointDisposition`；第52条第（二）项另管解散重选后仍拒签的必须辞职后果，本条不将两条结论推广为全部后续处置。"
    (fun f =>
      let ret3m := withinCalendarMonths f.billPassedDate f.returnActionDate 3
      let retOk := f.deemedIncompatibleWithOverallInterests.and ret3m
      let repassed := voteOutcomeToStatus twoThirdsAllMembersRule f.repassTally
      let sign1m := withinCalendarMonths f.repassDate f.signActionDate 1
      let lawfulArt50 := f.ceInvokesArt50Dissolution.and f.art50DissolutionLawful
      let postOk := repassed.not.or
        ((f.ceSignsAndPromulgates.and sign1m).or lawfulArt50)
      ⟨ret3m, retOk, repassed, sign1m, postOk⟩)
    (assumptions := ["“三个月内”“一个月内”按公历加月（`Ymd.addMonthsClamped?`）含截止当日计算；全体议员三分之二多数由 `VotingThreshold.atLeastTwoThirds`（分母为全体议员人数 `eligibleTotal`）精确刻画。"])
    (externalFacts := ["法案通过日与发回日", "行政长官是否认为不符合整体利益", "重议表决票数", "再次通过日、签署日，是否签署公布，是否援引第50条以及第50条解散资格是否合法成立"])

theorem art49_three_month_and_one_month_calendar_boundaries :
    let passTally : Tally := { total := 90, present := 90, yes := 60 }
    (art49BillReturnAndRepass.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 4, 30⟩, .established, passTally, ⟨2024, 1, 31⟩, ⟨2024, 2, 29⟩,
       .established, .negated, .negated⟩).returnWithinThreeMonths = .established ∧
    (art49BillReturnAndRepass.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 5, 1⟩, .established, passTally, ⟨2024, 1, 31⟩, ⟨2024, 2, 29⟩,
       .established, .negated, .negated⟩).returnWithinThreeMonths = .negated ∧
    (art49BillReturnAndRepass.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 4, 30⟩, .established, passTally, ⟨2024, 1, 31⟩, ⟨2024, 2, 29⟩,
       .established, .negated, .negated⟩).signWithinOneMonth = .established ∧
    (art49BillReturnAndRepass.expected
      ⟨⟨2024, 1, 31⟩, ⟨2024, 4, 30⟩, .established, passTally, ⟨2024, 1, 31⟩, ⟨2024, 3, 1⟩,
       .established, .negated, .negated⟩).signWithinOneMonth = .negated := by
  decide

/-- 第 50 条：解散立法会的实体事由、协商失败、征询行政会议与一任一次上限要件。 -/
@[legal_model] structure Art50Facts where
  refusedToSignRepassedBill : FactStatus
  legCoRefusedBudgetOrImportantBill : FactStatus
  consultationsFailedToReachConsensus : FactStatus
  consultedExecutiveCouncilBeforehand : FactStatus
  dissolutionsUsedInCurrentTerm : Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art50Outcome where
  substantiveTriggerMet : FactStatus
  withinOncePerTermCap : FactStatus
  canLawfullyDissolveLegCo : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50DissolutionOfLegCo : LegalModel (Art50Facts → Art50Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 50) "1"
      "香港特别行政区行政长官如拒绝签署立法会再次通过的法案或立法会拒绝通过政府提出的财政预算案或其他重要法案，经协商仍不能取得一致意见，行政长官可解散立法会。")
    "行政长官解散立法会须同时满足：（一）拒绝签署再次通过法案或立法会拒绝通过预算案/其他重要法案；（二）经协商仍不能取得一致意见；（三）解散前征询行政会议意见；（四）本任期内尚未行使过解散权（一任仅限一次）。"
    "一任内已解散一次后，即便再次发生第49条三分之二再通过法案，亦无权再次解散立法会。"
    (fun f =>
      let trigger := (f.refusedToSignRepassedBill.or f.legCoRefusedBudgetOrImportantBill).and
        f.consultationsFailedToReachConsensus
      let capOk := FactStatus.ofBool (decide (f.dissolutionsUsedInCurrentTerm == 0))
      let canDissolve := FactStatus.all [trigger, f.consultedExecutiveCouncilBeforehand, capOk]
      ⟨trigger, capOk, canDissolve⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 50) "2"
        "行政长官在解散立法会前，须征询行政会议的意见。行政长官在其一任任期内只能解散立法会一次。")
        "第2款设定征询行政会议前置程序与一任仅限解散一次上限。"
    ])
    (externalFacts := ["是否拒绝签署再次通过法案或预算案/重要法案遭拒", "经协商是否仍不能达成一致", "解散前是否征询行政会议意见", "本任期已解散立法会次数"])

/-- 第 49 条与第 50 条同案联合评估输入：将同一法案发回重议与第 50 条解散上限绑定于同一事件记录，避免跨函数脱节。 -/
@[legal_model] structure Art49And50JointFacts where
  billPassedDate : Ymd
  returnActionDate : Ymd
  deemedIncompatibleWithOverallInterests : FactStatus
  repassTally : Tally
  repassDate : Ymd
  signActionDate : Ymd
  ceSignsAndPromulgates : FactStatus
  ceInvokesArt50Dissolution : FactStatus
  refusedToSignRepassedBill : FactStatus
  legCoRefusedBudgetOrImportantBill : FactStatus
  consultationsFailedToReachConsensus : FactStatus
  consultedExecutiveCouncilBeforehand : FactStatus
  dissolutionsUsedInCurrentTerm : Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art49And50JointOutcome where
  art49Outcome : Art49Outcome
  art50Outcome : Art50Outcome
  jointPostRepassCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49And50JointDisposition : LegalModel (Art49And50JointFacts → Art49And50JointOutcome) :=
  art49BillReturnAndRepass.withExpected
    (fun j =>
      let out50 := art50DissolutionOfLegCo.expected
        ⟨j.refusedToSignRepassedBill, j.legCoRefusedBudgetOrImportantBill,
         j.consultationsFailedToReachConsensus, j.consultedExecutiveCouncilBeforehand,
         j.dissolutionsUsedInCurrentTerm⟩
      let out49 := art49BillReturnAndRepass.expected
        ⟨j.billPassedDate, j.returnActionDate, j.deemedIncompatibleWithOverallInterests,
         j.repassTally, j.repassDate, j.signActionDate, j.ceSignsAndPromulgates,
         j.ceInvokesArt50Dissolution, out50.canLawfullyDissolveLegCo⟩
      ⟨out49, out50, out49.postRepassCompliance⟩)
    "同案联立第49条与第50条：将第50条实际核定的合法解散资格 `canLawfullyDissolveLegCo` 直接传导至第49条重议后合规判定；本任期解散次数已满时，无论行政长官是否声称援引第50条解散，均仅余一个月内签署公布唯一合规出口。"
    "本联合模型仅刻画第49条与第50条之间的处置边界；解散立法会重选后重选立法会仍以全体三分之二通过原案且行政长官仍拒签的必须辞职后果，由第52条第（二）项单独管辖，不得将本两条结论推广为全部宪制处置。"

/-- 跨条结构定理（第 49 条与第 50 条第 2 款同案联立，对任意援引状态均成立）：
当行政长官在本任期内已经解散过一次立法会（`dissolutionsUsedInCurrentTerm ≥ 1`）且立法会再以不少于全体议员三分之二多数再次通过发回原案时，
无论 `ceInvokesArt50Dissolution` 取 `.established`、`.negated` 或 `.undetermined`，第 50 条解散权均已被否定，
同案联合合规成立当且仅当行政长官在一个公历月内签署公布，联合合规被否定当且仅当未签署公布或逾期签署。 -/
theorem art49_art50_single_dissolution_cap_forces_signature
    (j : Art49And50JointFacts)
    (hused : 1 ≤ j.dissolutionsUsedInCurrentTerm)
    (hrepass : voteOutcomeToStatus twoThirdsAllMembersRule j.repassTally = .established) :
    (art49And50JointDisposition.expected j).art50Outcome.canLawfullyDissolveLegCo = .negated ∧
    ((art49And50JointDisposition.expected j).jointPostRepassCompliance = .established ↔
      j.ceSignsAndPromulgates = .established ∧
      withinCalendarMonths j.repassDate j.signActionDate 1 = .established) ∧
    ((art49And50JointDisposition.expected j).jointPostRepassCompliance = .negated ↔
      j.ceSignsAndPromulgates = .negated ∨
      withinCalendarMonths j.repassDate j.signActionDate 1 = .negated) := by
  have hcap : ¬ j.dissolutionsUsedInCurrentTerm = 0 := by omega
  have h50 : (art49And50JointDisposition.expected j).art50Outcome.canLawfullyDissolveLegCo = .negated := by
    simp [art49And50JointDisposition, art50DissolutionOfLegCo, LegalModel.withExpected,
      LegalModel.literal, hcap, FactStatus.ofBool, FactStatus.all, fs_and_negated, fs_negated_and]
  refine ⟨h50, ?_, ?_⟩
  · have hsimp : (art49And50JointDisposition.expected j).jointPostRepassCompliance =
        j.ceSignsAndPromulgates.and (withinCalendarMonths j.repassDate j.signActionDate 1) := by
      simp only [art49And50JointDisposition, art49BillReturnAndRepass, LegalModel.withExpected,
        LegalModel.literal] at h50 ⊢
      simp [h50, hrepass, FactStatus.not, fs_negated_or, fs_and_negated, fs_or_negated]
    rw [hsimp, FactStatus.and_eq_established_iff]
  · have hsimp : (art49And50JointDisposition.expected j).jointPostRepassCompliance =
        j.ceSignsAndPromulgates.and (withinCalendarMonths j.repassDate j.signActionDate 1) := by
      simp only [art49And50JointDisposition, art49BillReturnAndRepass, LegalModel.withExpected,
        LegalModel.literal] at h50 ⊢
      simp [h50, hrepass, FactStatus.not, fs_negated_or, fs_and_negated, fs_or_negated]
    rw [hsimp, fs_and_eq_negated_iff]

/-- 第 49、50 条同案对照回归定理：
2025-01-01 通过、02-01 发回、03-01 以 60/90 再次通过，未签且 04-02 声称援引解散（拒签、协商失败、已征询均成立）：
（1）本任解散 0 次时：第 50 条合法解散且联合合规为 `.established`（保留首次合法解散）；
（2）本任解散 1 次时：即使声称援引第 50 条，第 50 条为 `.negated` 且联合合规亦转为 `.negated`；
（3）本任解散 1 次但于 04-01 按期签署公布时：联合合规为 `.established`（保留按期签署）。 -/
theorem art49_art50_joint_cap_and_lawful_contrasts :
    let passTally : Tally := { total := 90, present := 60, yes := 60 }
    let firstDissolution : Art49And50JointFacts :=
      ⟨⟨2025, 1, 1⟩, ⟨2025, 2, 1⟩, .established, passTally, ⟨2025, 3, 1⟩, ⟨2025, 4, 2⟩,
       .negated, .established, .established, .negated, .established, .established, 0⟩
    let exhaustedClaimingDissolution : Art49And50JointFacts :=
      { firstDissolution with dissolutionsUsedInCurrentTerm := 1 }
    let exhaustedTimelySigned : Art49And50JointFacts :=
      { exhaustedClaimingDissolution with
        signActionDate := ⟨2025, 4, 1⟩
        ceSignsAndPromulgates := .established
        ceInvokesArt50Dissolution := .negated
        refusedToSignRepassedBill := .negated }
    (art49And50JointDisposition.expected firstDissolution).art50Outcome.canLawfullyDissolveLegCo = .established ∧
    (art49And50JointDisposition.expected firstDissolution).jointPostRepassCompliance = .established ∧
    (art49And50JointDisposition.expected exhaustedClaimingDissolution).art50Outcome.canLawfullyDissolveLegCo = .negated ∧
    (art49And50JointDisposition.expected exhaustedClaimingDissolution).jointPostRepassCompliance = .negated ∧
    (art49And50JointDisposition.expected exhaustedTimelySigned).jointPostRepassCompliance = .established := by
  decide

/-- 第 49、50 条同案联合评估全称三态刻画定理：
对任意联合记录 `j`：
1. `art50Outcome` 与 `art49Outcome` 分别精确等于由 `j` 原始字段构造的独立第 50 条、第 49 条输出（并将完整 `canLawfullyDissolveLegCo` 传入第 49 条）；
2. `jointPostRepassCompliance` 精确等于 `art49Outcome.postRepassCompliance`；
3. 当立法会以全体三分之二再通过、行政长官未签署且援引第 50 条解散时，联合合规结果精确等于由原始事由、协商失败、事前征询行政会议意见与本任期解散次数上限计算所得的完整第 50 条解散资格（包含 `.undetermined`），严格排除跳过事前征询或仅传解散次数的错误传值。 -/
theorem art49_art50_joint_full_tristate_spec (j : Art49And50JointFacts) :
    (art49And50JointDisposition.expected j).art50Outcome =
      art50DissolutionOfLegCo.expected
        ⟨j.refusedToSignRepassedBill, j.legCoRefusedBudgetOrImportantBill,
         j.consultationsFailedToReachConsensus, j.consultedExecutiveCouncilBeforehand,
         j.dissolutionsUsedInCurrentTerm⟩ ∧
    (art49And50JointDisposition.expected j).art49Outcome =
      art49BillReturnAndRepass.expected
        ⟨j.billPassedDate, j.returnActionDate, j.deemedIncompatibleWithOverallInterests,
         j.repassTally, j.repassDate, j.signActionDate, j.ceSignsAndPromulgates,
         j.ceInvokesArt50Dissolution,
         (art50DissolutionOfLegCo.expected
           ⟨j.refusedToSignRepassedBill, j.legCoRefusedBudgetOrImportantBill,
            j.consultationsFailedToReachConsensus, j.consultedExecutiveCouncilBeforehand,
            j.dissolutionsUsedInCurrentTerm⟩).canLawfullyDissolveLegCo⟩ ∧
    (art49And50JointDisposition.expected j).jointPostRepassCompliance =
      (art49And50JointDisposition.expected j).art49Outcome.postRepassCompliance ∧
    (voteOutcomeToStatus twoThirdsAllMembersRule j.repassTally = .established →
     j.ceSignsAndPromulgates = .negated →
     j.ceInvokesArt50Dissolution = .established →
     (art49And50JointDisposition.expected j).jointPostRepassCompliance =
       FactStatus.all
         [(j.refusedToSignRepassedBill.or j.legCoRefusedBudgetOrImportantBill).and
             j.consultationsFailedToReachConsensus,
          j.consultedExecutiveCouncilBeforehand,
          FactStatus.ofBool (decide (j.dissolutionsUsedInCurrentTerm == 0))]) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro hrepass hnosign hinvoke
  simp [art49And50JointDisposition, art49BillReturnAndRepass, art50DissolutionOfLegCo,
    LegalModel.withExpected, LegalModel.literal, hrepass, hnosign, hinvoke,
    FactStatus.not, fs_negated_or, fs_negated_and, FactStatus.established_and]

/-- 第 49、50 条首次解散事前征询三态对照回归：固定其余要件与已用 0 次，事前征询依次为是、否、未定时，联合合规依次返回是、否、未定。 -/
example :
    let passTally : Tally := { total := 90, present := 60, yes := 60 }
    let mk (consulted : FactStatus) : Art49And50JointFacts :=
      ⟨⟨2025, 1, 1⟩, ⟨2025, 2, 1⟩, .established, passTally, ⟨2025, 3, 1⟩, ⟨2025, 4, 2⟩,
       .negated, .established, .established, .negated, .established, consulted, 0⟩
    (art49And50JointDisposition.expected (mk .established)).jointPostRepassCompliance = .established ∧
    (art49And50JointDisposition.expected (mk .negated)).jointPostRepassCompliance = .negated ∧
    (art49And50JointDisposition.expected (mk .undetermined)).jointPostRepassCompliance = .undetermined := by
  decide

/-- 第 51 条：预算案遭拒申请临时拨款与立法会解散期间按上一财年开支标准批准短期临时拨款要件。 -/
@[legal_model] structure Art51Facts where
  legCoRefusedBudget : FactStatus
  legCoDissolvedAndCannotApprove : FactStatus
  beforeNewLegCoElected : FactStatus
  requestedShortTermSpendFen : Nat
  prevFiscalYearSpendLevelFen : Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art51Outcome where
  mayApplyToLegCoForProvisionalFunds : FactStatus
  ceMayDirectlyApproveShortTermFunds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51ProvisionalAppropriations : LegalModel (Art51Facts → Art51Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 51) "1"
      "香港特别行政区立法会如拒绝批准政府提出的财政预算案，行政长官可向立法会申请临时拨款。如果由于立法会已被解散而不能批准拨款，行政长官可在选出新的立法会前的一段时期内，按上一财政年度的开支标准，批准临时短期拨款。")
    "立法会拒绝预算案时行政长官可向立法会申请临时拨款；仅当立法会已被解散致不能批准且处于新立法会选出前，行政长官方可自行按不超过上一财政年度开支标准批准短期临时拨款。"
    "开支金额采用整数“分”精确比较，高于上一财年标准即越权。"
    (fun f =>
      let withinPrevLevel := FactStatus.ofBool (decide (f.requestedShortTermSpendFen ≤ f.prevFiscalYearSpendLevelFen))
      let directOk := FactStatus.all [f.legCoRefusedBudget, f.legCoDissolvedAndCannotApprove,
        f.beforeNewLegCoElected, withinPrevLevel]
      ⟨f.legCoRefusedBudget, directOk⟩)
    (externalFacts := ["立法会是否拒绝批准预算案", "是否因立法会已解散而不能批准拨款", "是否处于新立法会选出前", "拟批准临时短期拨款额与上一财政年度开支标准（分）"])

theorem art51_direct_approval_capped_at_previous_year_level (f : Art51Facts)
    (hover : f.prevFiscalYearSpendLevelFen < f.requestedShortTermSpendFen) :
    (art51ProvisionalAppropriations.expected f).ceMayDirectlyApproveShortTermFunds = .negated := by
  have hn : ¬ f.requestedShortTermSpendFen ≤ f.prevFiscalYearSpendLevelFen := by omega
  simp [art51ProvisionalAppropriations, LegalModel.literal, hn, FactStatus.ofBool,
    FactStatus.all, fs_and_negated, fs_negated_and]

/-- 第 52 条明列的行政长官必须辞职的三种法定情形。 -/
@[legal_model, legal_non_action] inductive Art52ResignationGround where
  | inabilityToDischargeDuties
  | postDissolutionBillStillRefusedAfterTwoThirdsRepass
  | postDissolutionBudgetOrImportantBillStillRefused
  deriving DecidableEq, Repr

@[legal_model] def art52ResignationGrounds : LegalModel (List Art52ResignationGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 52) "1"
      "香港特别行政区行政长官如有下列情况之一者必须辞职：\n（一）因严重疾病或其他原因无力履行职务；\n（二）因两次拒绝签署立法会通过的法案而解散立法会，重选的立法会仍以全体议员三分之二多数通过所争议的原案，而行政长官仍拒绝签署；\n（三）因立法会拒绝通过财政预算案或其他重要法案而解散立法会，重选的立法会继续拒绝通过所争议的原案。")
    "第52条穷尽列举行政长官必须辞职的三项情形，任一成立即触发法定必须辞职义务。"
    "第（二）项须以重选立法会仍达全体议员三分之二多数且行政长官仍拒绝签署为全部要件。"
    [.inabilityToDischargeDuties, .postDissolutionBillStillRefusedAfterTwoThirdsRepass,
     .postDissolutionBudgetOrImportantBillStillRefused]

@[legal_model] def art52ResignationGroundTerms : LegalModel.EnumerationMapping art52ResignationGrounds :=
  art52ResignationGrounds.mapAtoms [
    ("因严重疾病或其他原因无力履行职务", .inabilityToDischargeDuties),
    ("因两次拒绝签署立法会通过的法案而解散立法会，重选的立法会仍以全体议员三分之二多数通过所争议的原案，而行政长官仍拒绝签署",
      .postDissolutionBillStillRefusedAfterTwoThirdsRepass),
    ("因立法会拒绝通过财政预算案或其他重要法案而解散立法会，重选的立法会继续拒绝通过所争议的原案",
      .postDissolutionBudgetOrImportantBillStillRefused)
  ]

/-- 第 52 条：行政长官必须辞职触发判定要件。 -/
@[legal_model] structure Art52Facts where
  unableDueToSeriousIllnessOrOtherReasons : FactStatus
  dissolvedForTwiceRefusingBill : FactStatus
  newLegCoRepassTally : Tally
  ceStillRefusesToSign : FactStatus
  dissolvedForBudgetOrImportantBillRefusal : FactStatus
  newLegCoStillRefusesOriginalBill : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52MandatoryResignation : LegalModel (Art52Facts → FactStatus) :=
  art52ResignationGrounds.withExpected
    (fun f =>
      let g1 := f.unableDueToSeriousIllnessOrOtherReasons
      let repassed23 := match evaluateVote twoThirdsAllMembersRule f.newLegCoRepassTally with
        | some .approved => .established
        | some .rejected | some .quorumNotMet => .negated
        | none => .undetermined
      let g2 := FactStatus.all [f.dissolvedForTwiceRefusingBill, repassed23, f.ceStillRefusesToSign]
      let g3 := f.dissolvedForBudgetOrImportantBillRefusal.and f.newLegCoStillRefusesOriginalBill
      g1.or (g2.or g3))
    "三项辞职事由中任一项确证成立即触发行政长官必须辞职义务；全为否定则不触发。"
    "重选立法会表决票数无效时第（二）项保持未决。"

theorem art52_any_ground_triggers_mandatory_resignation (f : Art52Facts)
    (hdiss : f.dissolvedForBudgetOrImportantBillRefusal = .established)
    (href : f.newLegCoStillRefusesOriginalBill = .established) :
    art52MandatoryResignation.expected f = .established := by
  simp [art52MandatoryResignation, LegalModel.withExpected, art52ResignationGrounds,
    LegalModel.literal, hdiss, href, FactStatus.and, fs_or_established]

/-- 第 53 条明列的行政长官临时代理顺位职务。 -/
@[legal_model, legal_non_action] inductive Art53ActingOfficial where
  | administrativeSecretary
  | financialSecretary
  | secretaryOfJustice
  deriving DecidableEq, Repr

@[legal_model] def art53ActingOrder : LegalModel (List Art53ActingOfficial) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 53) "1"
      "香港特别行政区行政长官短期不能履行职务时，由政务司长、财政司长、律政司长依次临时代理其职务。")
    "行政长官短期不能履行职务或缺位期间，由政务司长、财政司长、律政司长严格按此顺位依次临时代理。"
    "第53条第2款同时规定行政长官缺位时须于六个月内依第45条产生新行政长官。"
    [.administrativeSecretary, .financialSecretary, .secretaryOfJustice]

@[legal_model] def art53ActingOrderTerms : LegalModel.EnumerationMapping art53ActingOrder :=
  art53ActingOrder.mapAtoms [
    ("政务司长", .administrativeSecretary),
    ("财政司长", .financialSecretary),
    ("律政司长", .secretaryOfJustice)
  ]

/-- 第 53 条：临时代理顺位选择（三态可履职输入）与缺位六个月补选期限要件。 -/
@[legal_model] structure Art53Facts where
  adminSecretaryAvailable : FactStatus
  financeSecretaryAvailable : FactStatus
  justiceSecretaryAvailable : FactStatus
  vacancyDate : Ymd
  newCeSelectedDate : Ymd
  deriving DecidableEq, Repr

/-- 第 53 条判定结果：
`actingOfficial` 与 `actingDesignationStatus` 共同三态刻画临时代理指定：
（1）高位顺位确证可履职时返回 `(some official, .established)`；
（2）三司司长均确证不能履职时返回 `(none, .negated)`；
（3）遇首位未查明顺位且此前顺位均已否定时返回 `(none, .undetermined)`，绝不静默跳过或误指定。 -/
@[legal_model] structure Art53Outcome where
  actingOfficial : Option Art53ActingOfficial
  actingDesignationStatus : FactStatus
  selectedWithinSixMonths : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53ActingAndVacancyReplacement : LegalModel (Art53Facts → Art53Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 53) "2"
      "行政长官缺位时，应在六个月内依本法第四十五条的规定产生新的行政长官。行政长官缺位期间的职务代理，依照上款规定办理。")
    "按政务司长→财政司长→律政司长顺位选取首位确证可履职官员临时代理；若某顺位可履职状态尚为 `.undetermined` 且此前顺位均已否定，代理结果保持 `(none, .undetermined)` 而不越级顺延；行政长官缺位须在六个公历月内依第45条产生新行政长官。"
    "若三司司长均确证不能履职返回 `(none, .negated)`（留待外部安排）；六个公历月以 `Ymd.addMonthsClamped? 6` 精确计算。"
    (fun f =>
      let (acting, status) :=
        match f.adminSecretaryAvailable with
        | .established => (some .administrativeSecretary, FactStatus.established)
        | .undetermined => (none, FactStatus.undetermined)
        | .negated =>
          match f.financeSecretaryAvailable with
          | .established => (some .financialSecretary, FactStatus.established)
          | .undetermined => (none, FactStatus.undetermined)
          | .negated =>
            match f.justiceSecretaryAvailable with
            | .established => (some .secretaryOfJustice, FactStatus.established)
            | .undetermined => (none, FactStatus.undetermined)
            | .negated => (none, FactStatus.negated)
      ⟨acting, status, withinCalendarMonths f.vacancyDate f.newCeSelectedDate 6⟩)
    (methods := [.literal, .systematic])
    (supporting := [art53ActingOrder.asRelatedSupport "第1款规定政务司长、财政司长、律政司长依次临时代理顺位。"])
    (assumptions := ["六个月补选期限采用 `CnLaw.Kernel.TimePeriod.Ymd.addMonthsClamped? 6` 精确公历月运算，含截止当日。"])
    (externalFacts := ["三司司长可履职状态（三态 FactStatus）", "行政长官缺位日与新行政长官产生日"])

theorem art53_acting_order_and_six_month_boundary :
    (art53ActingAndVacancyReplacement.expected ⟨.established, .established, .established, ⟨2025, 3, 12⟩, ⟨2025, 9, 12⟩⟩) =
      ⟨some .administrativeSecretary, .established, .established⟩ ∧
    (art53ActingAndVacancyReplacement.expected ⟨.negated, .established, .established, ⟨2025, 3, 12⟩, ⟨2025, 9, 13⟩⟩) =
      ⟨some .financialSecretary, .established, .negated⟩ ∧
    (art53ActingAndVacancyReplacement.expected ⟨.negated, .negated, .established, ⟨2025, 8, 31⟩, ⟨2026, 2, 28⟩⟩) =
      ⟨some .secretaryOfJustice, .established, .established⟩ ∧
    (art53ActingAndVacancyReplacement.expected ⟨.undetermined, .established, .established, ⟨2025, 3, 12⟩, ⟨2025, 9, 12⟩⟩) =
      ⟨none, .undetermined, .established⟩ ∧
    (art53ActingAndVacancyReplacement.expected ⟨.negated, .negated, .negated, ⟨2025, 3, 12⟩, ⟨2025, 9, 12⟩⟩) =
      ⟨none, .negated, .established⟩ := by
  decide

/-- 第 46 条与第 53 条第 2 款补选行政长官任期双候选解释对（限定于 2007 年前未修改产生办法的五年任期选委会历史适用域）：
第一分量为字面完整五年（60 个月）读法（判定拟议补选任期是否等于 60 个月），
第二分量为 2005 年全国人大常委会释法剩余任期读法（判定拟议补选任期是否等于原行政长官剩余任期）。 -/
@[legal_model] def art53ReplacementDualCandidates :
    LegalModel (Candidate Art46Facts × Candidate Art46Facts) :=
  art46CeTermAndReelection.withExpected
    ({ id := "hkbl_art46_53_replacement_full_5y"
       provisionId := "cn_02_017#art46_art53p2"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国香港特别行政区基本法第四十六条、第五十三条第二款"
                  effectiveDate := some 19970701
                  scopeNote := "仅按第46条“任期五年”字面理解，认定补选行政长官拟议任期须为60个月；与2005年释法在2007年前五年任期选委会历史适用域内对照。" }
       status := .unverified
       applies := fun f =>
         f.isReplacementAfterMidtermVacancy = true ∧
         f.underUnamendedFiveYearEcRegime = .established ∧
         f.predecessorRemainingMonths.isSome
       holds := fun f =>
         (art46CeTermAndReelection.expected f).replacementTermMonthsLiteral =
           some f.proposedReplacementTermMonths },
     { id := "hkbl_art46_53_replacement_remainder_npcsc2005"
       provisionId := "cn_02_017#art46_art53p2"
       methods := [.systematic, .historical]
       basis := { kind := .legislativeInterpretation
                  sourceTitle := "全国人民代表大会常务委员会关于《中华人民共和国香港特别行政区基本法》第五十三条第二款的解释"
                  effectiveDate := some 20050427
                  scopeNote := "在2007年前未按附件一第七条修改产生办法的五年任期选举委员会制度下，缺位补选产生的新行政长官拟议任期须等于原行政长官剩余任期；2007年后若产生办法修改，依释法末段由修改后的产生办法确定。" }
       status := .unverified
       applies := fun f =>
         f.isReplacementAfterMidtermVacancy = true ∧
         f.underUnamendedFiveYearEcRegime = .established ∧
         f.predecessorRemainingMonths.isSome
       holds := fun f =>
         (art46CeTermAndReelection.expected f).replacementTermMonthsNpcsc2005 =
           some f.proposedReplacementTermMonths })
    "在2007年前五年任期选举委员会历史适用域内，并列保留第46条字面完整五年读法与2005年全国人大常委会第53条第2款释法剩余任期读法，供法学复核对照定性。"
    "两候选均非永真（对任意拟议任期分别判定是否等于60个月或剩余任期），且状态暂标 `.unverified` 待法学专家复核；2007年后产生办法修改情形不落入旧制剩余任期直接适用域，由 `art46_art53_post_amendment_defers_to_amended_method` 另行刻画。"

/-- 非空真分歧定理：在 2007 年前五年任期选委会制度下，当原行政长官任满两年缺位（剩余 36 个月）且拟议补选任期为 60 个月时，
字面完整五年读法与 2005 年全国人大常委会剩余任期读法给出相反结论。 -/
theorem art46_art53_replacement_term_divergence :
    DisagreeOn
      (fun f =>
        f.isReplacementAfterMidtermVacancy = true ∧
        f.underUnamendedFiveYearEcRegime = .established ∧
        f.predecessorRemainingMonths.isSome)
      art53ReplacementDualCandidates.expected.1.holds
      art53ReplacementDualCandidates.expected.2.holds := by
  refine ⟨⟨5, 0, true, .established, some 36, none, 60⟩, ⟨rfl, rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
  · dsimp only [art53ReplacementDualCandidates, art46CeTermAndReelection,
      LegalModel.withExpected, LegalModel.literal]
    decide
  · dsimp only [art53ReplacementDualCandidates, art46CeTermAndReelection,
      LegalModel.withExpected, LegalModel.literal]
    decide

/-- 第 46 条与第 53 条第 2 款双候选精确分歧域普遍定理：
在 2007 年前五年任期选委会适用域内（原行政长官剩余任期为 `m` 个月），两候选产生相反结论当且仅当
`m ≠ 60` 且拟议任期恰等于 `60` 或 `m`；两者均非永真（当拟议任期既非 60 亦非 `m` 时两者同为假）。 -/
theorem art46_art53_exact_disagreement_domain (f : Art46Facts)
    (hrep : f.isReplacementAfterMidtermVacancy = true)
    (hreg : f.underUnamendedFiveYearEcRegime = .established) (m : Nat)
    (hm : f.predecessorRemainingMonths = some m) :
    (art53ReplacementDualCandidates.expected.1.holds f ↔
      ¬ art53ReplacementDualCandidates.expected.2.holds f) ↔
      ((f.proposedReplacementTermMonths = 60 ∧ m ≠ 60) ∨
       (f.proposedReplacementTermMonths = m ∧ m ≠ 60)) := by
  simp only [art53ReplacementDualCandidates, art46CeTermAndReelection,
    LegalModel.withExpected, LegalModel.literal, hrep, hreg, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hm, Option.some.injEq]
  omega

/-- 第 46 条与第 53 条第 2 款（2005 年释法末段）产生办法修改后边界定理：
若行政长官产生办法已依法修改（`underUnamendedFiveYearEcRegime = .negated`），单凭旧制剩余任期规则不能自动确定新任期——
未输入修改后新规时 `replacementTermMonthsNpcsc2005 = none`（待核），输入新规月数 `some k` 时转接新规；制度状态未明时亦返回 `none`。 -/
theorem art46_art53_post_amendment_defers_to_amended_method (f : Art46Facts)
    (hrep : f.isReplacementAfterMidtermVacancy = true) :
    (f.underUnamendedFiveYearEcRegime = .negated →
      (art46CeTermAndReelection.expected f).replacementTermMonthsNpcsc2005 = f.amendedSelectionMethodTermMonths) ∧
    (f.underUnamendedFiveYearEcRegime = .negated → f.amendedSelectionMethodTermMonths = none →
      (art46CeTermAndReelection.expected f).replacementTermMonthsNpcsc2005 = none) ∧
    (f.underUnamendedFiveYearEcRegime = .undetermined →
      (art46CeTermAndReelection.expected f).replacementTermMonthsNpcsc2005 = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hneg
    simp [art46CeTermAndReelection, LegalModel.literal, hrep, hneg]
  · intro hneg hnone
    simp [art46CeTermAndReelection, LegalModel.literal, hrep, hneg, hnone]
  · intro hund
    simp [art46CeTermAndReelection, LegalModel.literal, hrep, hund]

/-- 第 54 条：行政会议协助行政长官决策定位要件。 -/
@[legal_model] structure Art54Facts where
  isExecutiveCouncil : FactStatus
  assistsCeInPolicyMaking : FactStatus
  usurpsCeFinalDecisionPower : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54ExecutiveCouncilRole : LegalModel (Art54Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 54) "1"
      "香港特别行政区行政会议是协助行政长官决策的机构。")
    "行政会议的法定职能为协助行政长官决策，不得僭越行政长官的最终决策权。"
    "征询义务及行政长官不采纳多数意见记明理由另见第56条。"
    (fun f => f.isExecutiveCouncil.not.or (f.assistsCeInPolicyMaking.and f.usurpsCeFinalDecisionPower.not))
    (externalFacts := ["主体是否为行政会议", "是否履行协助决策职能", "是否僭越行政长官决策权"])

theorem art54_exco_assists_without_usurping_ce (f : Art54Facts)
    (hex : f.isExecutiveCouncil = .established) :
    art54ExecutiveCouncilRole.expected f = .established ↔
      f.assistsCeInPolicyMaking = .established ∧ f.usurpsCeFinalDecisionPower = .negated := by
  simp [art54ExecutiveCouncilRole, LegalModel.literal, hex, fs_not_established, fs_negated_or,
    FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 第 55 条：行政会议成员委任来源、国籍居留资格与任期不得超过委任行政长官任期要件。 -/
@[legal_model] structure Art55Facts where
  appointedByCe : FactStatus
  fromPrincipalOfficialsLegCoOrPublicFigures : FactStatus
  termDoesNotExceedAppointingCeTerm : FactStatus
  isChineseCitizen : FactStatus
  isHkPermanentResident : FactStatus
  hasForeignRightOfAbode : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55ExCoMemberQualification : LegalModel (Art55Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 55) "1"
      "香港特别行政区行政会议的成员由行政长官从行政机关的主要官员、立法会议员和社会人士中委任，其任免由行政长官决定。行政会议成员的任期应不超过委任他的行政长官的任期。")
    "行政会议成员须由行政长官从主要官员、立法会议员或社会人士中委任，具在外国无居留权的香港永久性居民中的中国公民身份，且任期不超过委任他的行政长官的任期。"
    "第3款允许行政长官在必要时邀请有关人士列席会议，列席人员非正式成员，不受本条正式成员资格约束。"
    (fun f => FactStatus.all [f.appointedByCe, f.fromPrincipalOfficialsLegCoOrPublicFigures,
      f.termDoesNotExceedAppointingCeTerm, f.isChineseCitizen, f.isHkPermanentResident,
      f.hasForeignRightOfAbode.not])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 55) "2"
        "香港特别行政区行政会议成员由在外国无居留权的香港特别行政区永久性居民中的中国公民担任。")
        "第2款限定行政会议成员国籍与无外国居留权资格。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 55) "3"
        "行政长官认为必要时可邀请有关人士列席会议。")
        "第3款规定必要时可邀有关人士列席会议。"
    ])
    (externalFacts := ["是否由行政长官从三类来源委任", "任期是否不超过委任行政长官任期", "中国公民、香港永久性居民及无外国居留权状态"])

theorem art55_foreign_right_of_abode_bars_exco_membership (f : Art55Facts)
    (habode : f.hasForeignRightOfAbode = .established) :
    art55ExCoMemberQualification.expected f = .negated := by
  simp [art55ExCoMemberQualification, LegalModel.literal, habode,
    FactStatus.all, FactStatus.not, fs_and_negated, fs_negated_and]

/-- 第 56 条：行政会议主持、四类必征询事项、三类豁免及不采纳多数意见记明理由要件。 -/
@[legal_model] structure Art56Facts where
  presidedByCe : FactStatus
  isImportantPolicyBillSubLegOrDissolution : FactStatus
  isPersonnelDisciplineOrEmergencyException : FactStatus
  consultedExCoBeforehand : FactStatus
  ceDeclinesExCoMajorityOpinion : FactStatus
  specificReasonsRecordedOnFile : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art56Outcome where
  consultationRequired : FactStatus
  consultationCompliant : FactStatus
  dissentRecordingCompliant : FactStatus
  overallArt56Compliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56ExCoConsultationAndRecord : LegalModel (Art56Facts → Art56Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 56) "2"
      "行政长官在作出重要决策、向立法会提交法案、制定附属法规和解散立法会前，须征询行政会议的意见，但人事任免、纪律制裁和紧急情况下采取的措施除外。")
    "行政长官作出重要决策、提交法案、制定附属法规或解散立法会前，除人事任免、纪律制裁及紧急措施外必须征询行政会议意见；若不采纳行政会议多数成员意见，必须将具体理由记录在案。"
    "即使行政长官有最终决策权，跳过必经征询或不记录反对多数意见之具体理由均违反第56条。"
    (fun f =>
      let req := f.isImportantPolicyBillSubLegOrDissolution.and f.isPersonnelDisciplineOrEmergencyException.not
      let consOk := req.not.or f.consultedExCoBeforehand
      let recOk := f.ceDeclinesExCoMajorityOpinion.not.or f.specificReasonsRecordedOnFile
      ⟨req, consOk, recOk, FactStatus.all [f.presidedByCe, consOk, recOk]⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 56) "1" "香港特别行政区行政会议由行政长官主持。")
        "第1款规定行政会议由行政长官主持。",
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 56) "3"
        "行政长官如不采纳行政会议多数成员的意见，应将具体理由记录在案。")
        "第3款规定不采纳多数意见须将具体理由记录在案。"
    ])
    (externalFacts := ["是否由行政长官主持", "事项是否属四类必征询事项或三类例外", "是否事前征询意见", "不采纳多数意见时是否记录具体理由"])

theorem art56_non_exempt_decision_requires_consultation_and_dissent_record (f : Art56Facts)
    (hmat : f.isImportantPolicyBillSubLegOrDissolution = .established)
    (hnoex : f.isPersonnelDisciplineOrEmergencyException = .negated)
    (hdec : f.ceDeclinesExCoMajorityOpinion = .established)
    (hnorec : f.specificReasonsRecordedOnFile = .negated) :
    (art56ExCoConsultationAndRecord.expected f).consultationRequired = .established ∧
    (art56ExCoConsultationAndRecord.expected f).dissentRecordingCompliant = .negated := by
  simp [art56ExCoConsultationAndRecord, LegalModel.literal, hmat, hnoex, hdec, hnorec,
    FactStatus.and, FactStatus.not, FactStatus.or]

/-- 第 57 条：廉政公署独立工作并对行政长官负责要件。 -/
@[legal_model] structure Art57Facts where
  icacEstablished : FactStatus
  worksIndependently : FactStatus
  accountableToCe : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57IcacIndependence : LegalModel (Art57Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 57) "1"
      "香港特别行政区设立廉政公署，独立工作，对行政长官负责。")
    "廉政公署须依法设立、保持独立工作并直接对行政长官负责。"
    "廉政专员的任职资格与中央任命另见第48条第5项、第61条及第101条。"
    (fun f => FactStatus.all [f.icacEstablished, f.worksIndependently, f.accountableToCe])
    (externalFacts := ["廉政公署是否设立", "是否保持独立工作", "是否对行政长官负责"])

theorem art57_icac_requires_independence_and_ce_accountability (f : Art57Facts) :
    art57IcacIndependence.expected f = .established ↔
      f.icacEstablished = .established ∧
      f.worksIndependently = .established ∧
      f.accountableToCe = .established := by
  simp [art57IcacIndependence, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 58 条：审计署独立工作并对行政长官负责要件。 -/
@[legal_model] structure Art58Facts where
  auditCommissionEstablished : FactStatus
  worksIndependently : FactStatus
  accountableToCe : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58AuditCommissionIndependence : LegalModel (Art58Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 58) "1"
      "香港特别行政区设立审计署，独立工作，对行政长官负责。")
    "审计署须依法设立、保持独立工作并直接对行政长官负责。"
    "审计署署长的任职资格与中央任命另见第48条第5项、第61条及第101条。"
    (fun f => FactStatus.all [f.auditCommissionEstablished, f.worksIndependently, f.accountableToCe])
    (externalFacts := ["审计署是否设立", "是否保持独立工作", "是否对行政长官负责"])

theorem art58_audit_requires_independence_and_ce_accountability (f : Art58Facts) :
    art58AuditCommissionIndependence.expected f = .established ↔
      f.auditCommissionEstablished = .established ∧
      f.worksIndependently = .established ∧
      f.accountableToCe = .established := by
  simp [art58AuditCommissionIndependence, LegalModel.literal, FactStatus.all_eq_established_iff]

/-! ## 第四章第二节 行政机关（第 59 至 65 条） -/

/-- 第 59 条：香港特别行政区政府为行政机关定位要件。 -/
@[legal_model] structure Art59Facts where
  isHksarGovernment : FactStatus
  exercisesExecutiveAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59HksarGovernmentExecutiveStatus : LegalModel (Art59Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 59) "1"
      "香港特别行政区政府是香港特别行政区行政机关。")
    "香港特别行政区政府作为特区行政机关行使行政职能。"
    "具体政府组织架构与六项职权见第60、62条。"
    (fun f => f.isHksarGovernment.and f.exercisesExecutiveAuthority)
    (externalFacts := ["主体是否为香港特区政府", "是否依法行使行政机关职能"])

theorem art59_gov_is_executive_authority (f : Art59Facts) :
    art59HksarGovernmentExecutiveStatus.expected f = .established ↔
      f.isHksarGovernment = .established ∧ f.exercisesExecutiveAuthority = .established := by
  simp [art59HksarGovernmentExecutiveStatus, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 60 条：政府首长及政务司、财政司、律政司和各局处署架构要件。 -/
@[legal_model] structure Art60Facts where
  headedByCe : FactStatus
  hasDepartmentOfAdministration : FactStatus
  hasDepartmentOfFinance : FactStatus
  hasDepartmentOfJustice : FactStatus
  hasBureauxDivisionsAndCommissions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60GovernmentStructure : LegalModel (Art60Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 60) "2"
      "香港特别行政区政府设政务司、财政司、律政司和各局、处、署。")
    "香港特区政府以行政长官为首长，并须设置政务司、财政司、律政司及各局、处、署。"
    "不限定具体局处署的数量，但三司核心建制与首长归属为法定必设架构。"
    (fun f => FactStatus.all [f.headedByCe, f.hasDepartmentOfAdministration,
      f.hasDepartmentOfFinance, f.hasDepartmentOfJustice, f.hasBureauxDivisionsAndCommissions])
    (methods := [.literal, .systematic])
    (supporting := [
      .related (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 60) "1"
        "香港特别行政区政府的首长是香港特别行政区行政长官。")
        "第1款规定行政长官为特区政府首长。"
    ])
    (externalFacts := ["是否以行政长官为首长", "是否设立政务司、财政司、律政司及各局处署"])

theorem art60_requires_ce_head_and_three_departments (f : Art60Facts) :
    art60GovernmentStructure.expected f = .established ↔
      f.headedByCe = .established ∧
      f.hasDepartmentOfAdministration = .established ∧
      f.hasDepartmentOfFinance = .established ∧
      f.hasDepartmentOfJustice = .established ∧
      f.hasBureauxDivisionsAndCommissions = .established := by
  simp [art60GovernmentStructure, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第 61 条：香港特别行政区主要官员任职资格（含连续通常居住满十五年边界）。 -/
@[legal_model] structure Art61Facts where
  isChineseCitizen : FactStatus
  isHkPermanentResident : FactStatus
  continuousOrdinaryResidenceYears : Option Nat
  hasForeignRightOfAbode : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61PrincipalOfficialQualification : LegalModel (Art61Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 61) "1"
      "香港特别行政区的主要官员由在香港通常居住连续满十五年并在外国无居留权的香港特别行政区永久性居民中的中国公民担任。")
    "主要官员须同时满足中国公民、香港永久性居民、在香港通常居住连续满15年及在外国无居留权四项要件。"
    "主要官员的具体职级目录见第48条第5项及第101条第1款；与第101条第1款的叠加关系见司法与公务人员模块。"
    (fun f => FactStatus.all [f.isChineseCitizen, f.isHkPermanentResident,
      geNatStatus f.continuousOrdinaryResidenceYears 15, f.hasForeignRightOfAbode.not])
    (externalFacts := ["中国公民身份", "香港永久性居民身份", "在港连续通常居住完整年数", "在外国是否具有居留权"])

theorem art61_fifteen_year_boundary :
    art61PrincipalOfficialQualification.expected ⟨.established, .established, some 14, .negated⟩ = .negated ∧
    art61PrincipalOfficialQualification.expected ⟨.established, .established, some 15, .negated⟩ = .established ∧
    art61PrincipalOfficialQualification.expected ⟨.established, .established, none, .negated⟩ = .undetermined := by
  decide

/-- 第 62 条明列的香港特别行政区政府六项职权。 -/
@[legal_model, legal_non_action] inductive Art62GovPower where
  | formulateAndImplementPolicies
  | conductAdministrativeAffairs
  | conductAuthorizedExternalAffairs
  | drawUpAndIntroduceBudgetsAndFinalAccounts
  | draftAndIntroduceBillsMotionsAndSubLeg
  | designateOfficialsToSitInAndSpeakAtLegCo
  deriving DecidableEq, Repr

@[legal_model] def art62GovPowers : LegalModel (List Art62GovPower) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 62) "1"
      "香港特别行政区政府行使下列职权：\n（一）制定并执行政策；\n（二）管理各项行政事务；\n（三）办理本法规定的中央人民政府授权的对外事务；\n（四）编制并提出财政预算、决算；\n（五）拟定并提出法案、议案、附属法规；\n（六）委派官员列席立法会并代表政府发言。")
    "第62条明列香港特区政府六项核心行政职权。"
    "财政预算与征税公共开支仍须依第64条、第73条提交立法会审核批准。"
    [.formulateAndImplementPolicies, .conductAdministrativeAffairs, .conductAuthorizedExternalAffairs,
     .drawUpAndIntroduceBudgetsAndFinalAccounts, .draftAndIntroduceBillsMotionsAndSubLeg,
     .designateOfficialsToSitInAndSpeakAtLegCo]

@[legal_model] def art62GovPowerTerms : LegalModel.EnumerationMapping art62GovPowers :=
  art62GovPowers.mapAtoms [
    ("制定并执行政策", .formulateAndImplementPolicies),
    ("管理各项行政事务", .conductAdministrativeAffairs),
    ("办理本法规定的中央人民政府授权的对外事务", .conductAuthorizedExternalAffairs),
    ("编制并提出财政预算、决算", .drawUpAndIntroduceBudgetsAndFinalAccounts),
    ("拟定并提出法案、议案、附属法规", .draftAndIntroduceBillsMotionsAndSubLeg),
    ("委派官员列席立法会并代表政府发言", .designateOfficialsToSitInAndSpeakAtLegCo)
  ]

/-- 第 62 条：政府职权行使合规要件。 -/
@[legal_model] structure Art62Facts where
  power : Art62GovPower
  actedWithinBasicLawScope : FactStatus
  cpgAuthorizedIfExternalAffairs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62GovPowerExercise : LegalModel (Art62Facts → FactStatus) :=
  art62GovPowers.withExpected
    (fun f =>
      let listed := FactStatus.ofBool (art62GovPowers.expected.contains f.power)
      let extGate := match f.power with
        | .conductAuthorizedExternalAffairs => f.cpgAuthorizedIfExternalAffairs
        | _ => .established
      FactStatus.all [listed, f.actedWithinBasicLawScope, extGate])
    "特区政府行使第62条六项职权须在基本法范围内；办理对外事务须具备中央人民政府授权。"
    "与第13条第3款、第七章对外事务条款保持一致。"

theorem art62_external_affairs_power_requires_cpg_auth (f : Art62Facts)
    (hp : f.power = .conductAuthorizedExternalAffairs) :
    art62GovPowerExercise.expected f = .established ↔
      f.actedWithinBasicLawScope = .established ∧ f.cpgAuthorizedIfExternalAffairs = .established := by
  simp [art62GovPowerExercise, LegalModel.withExpected, art62GovPowers, LegalModel.literal,
    hp, FactStatus.ofBool, FactStatus.all_eq_established_iff]

/-- 第 63 条：律政司主管刑事检察工作且不受任何干涉要件。 -/
@[legal_model] structure Art63Facts where
  isCriminalProsecutionWork : FactStatus
  controlledByDeptOfJustice : FactStatus
  freeFromAnyInterference : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63CriminalProsecutionIndependence : LegalModel (Art63Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 63) "1"
      "香港特别行政区律政司主管刑事检察工作，不受任何干涉。")
    "香港特区刑事检察工作由律政司主管，且必须完全不受任何干涉。"
    "不替代对特定国家安全案件移交管辖（《香港国安法》第55条）的专门特别法衔接。"
    (fun f => f.isCriminalProsecutionWork.not.or (f.controlledByDeptOfJustice.and f.freeFromAnyInterference))
    (externalFacts := ["是否属香港特区刑事检察工作", "是否由律政司主管", "是否不受任何干涉"])

theorem art63_prosecution_must_be_independent (f : Art63Facts)
    (hcrim : f.isCriminalProsecutionWork = .established) :
    art63CriminalProsecutionIndependence.expected f = .established ↔
      f.controlledByDeptOfJustice = .established ∧ f.freeFromAnyInterference = .established := by
  simp [art63CriminalProsecutionIndependence, LegalModel.literal, hcrim,
    FactStatus.not, fs_negated_or, FactStatus.and_eq_established_iff]

/-- 第 64 条：特区政府守法及对立法会四项负责义务要件。 -/
@[legal_model] structure Art64Facts where
  abidesByLaw : FactStatus
  implementsPassedAndInForceLaws : FactStatus
  presentsRegularPolicyAddresses : FactStatus
  answersLegCoQuestions : FactStatus
  obtainsLegCoApprovalForTaxAndExpenditure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64AccountabilityToLegCo : LegalModel (Art64Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 64) "1"
      "香港特别行政区政府必须遵守法律，对香港特别行政区立法会负责：执行立法会通过并已生效的法律；定期向立法会作施政报告；答复立法会议员的质询；征税和公共开支须经立法会批准。")
    "香港特区政府须遵守法律并全面履行对立法会的四项明列负责义务，尤其征税和公共开支必须经立法会批准。"
    "预算案遭拒时的临时拨款特别程序另见第51条。"
    (fun f => FactStatus.all [f.abidesByLaw, f.implementsPassedAndInForceLaws,
      f.presentsRegularPolicyAddresses, f.answersLegCoQuestions,
      f.obtainsLegCoApprovalForTaxAndExpenditure])
    (externalFacts := ["政府是否守法", "是否执行生效法律、定期作施政报告、答复质询并就征税公共开支获立法会批准"])

theorem art64_tax_without_legco_approval_violates_art64 (f : Art64Facts)
    (hnotax : f.obtainsLegCoApprovalForTaxAndExpenditure = .negated) :
    art64AccountabilityToLegCo.expected f = .negated := by
  simp [art64AccountabilityToLegCo, LegalModel.literal, hnotax,
    FactStatus.all, fs_and_negated, fs_negated_and]

/-- 第 65 条：原由行政机关设立咨询组织的制度继续保留要件。 -/
@[legal_model] structure Art65Facts where
  previousAdvisoryBodySystemMaintained : FactStatus
  establishedByExecutiveAuthorities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65AdvisoryBodiesRetained : LegalModel (Art65Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_02_017", "1997-07-01"⟩ (.ordinary 65) "1"
      "原由行政机关设立咨询组织的制度继续保留。")
    "原由行政机关设立咨询组织的制度在香港特区继续保留。"
    "不冻结单个咨询委员会的重组或增设，仅保障制度存续。"
    (fun f => f.previousAdvisoryBodySystemMaintained.and f.establishedByExecutiveAuthorities)
    (externalFacts := ["原有行政咨询组织制度是否继续保留", "是否属行政机关设立的咨询体系"])

theorem art65_advisory_system_retained_iff (f : Art65Facts) :
    art65AdvisoryBodiesRetained.expected f = .established ↔
      f.previousAdvisoryBodySystemMaintained = .established ∧
      f.establishedByExecutiveAuthorities = .established := by
  simp [art65AdvisoryBodiesRetained, LegalModel.literal, FactStatus.and_eq_established_iff]

/-! ## 全输出字段三态普遍刻画定理（第 43、45 至 65 条） -/

theorem art46_art49_art50_art51_art53_art56_full_tristate_spec
    (f46 : Art46Facts) (f49 : Art49Facts) (f50 : Art50Facts)
    (f51 : Art51Facts) (f53 : Art53Facts) (f56 : Art56Facts) :
    ((art46CeTermAndReelection.expected f46).regularFiveYearTermCompliant = .established ↔ f46.termYears = 5) ∧
    ((art46CeTermAndReelection.expected f46).regularFiveYearTermCompliant = .negated ↔ f46.termYears ≠ 5) ∧
    ((art46CeTermAndReelection.expected f46).eligibleForConsecutiveTerm = .established ↔ f46.priorConsecutiveTermsServed ≤ 1) ∧
    ((art46CeTermAndReelection.expected f46).eligibleForConsecutiveTerm = .negated ↔ 2 ≤ f46.priorConsecutiveTermsServed) ∧
    ((art46CeTermAndReelection.expected f46).replacementTermMonthsLiteral =
      if f46.isReplacementAfterMidtermVacancy then some 60 else some (f46.termYears * 12)) ∧
    ((art46CeTermAndReelection.expected f46).replacementTermMonthsNpcsc2005 =
      if !f46.isReplacementAfterMidtermVacancy then some (f46.termYears * 12)
      else match f46.underUnamendedFiveYearEcRegime with
        | .established => f46.predecessorRemainingMonths
        | .negated => f46.amendedSelectionMethodTermMonths
        | .undetermined => none) ∧
    ((art49BillReturnAndRepass.expected f49).returnWithinThreeMonths =
      withinCalendarMonths f49.billPassedDate f49.returnActionDate 3) ∧
    ((art49BillReturnAndRepass.expected f49).returnLawful =
      f49.deemedIncompatibleWithOverallInterests.and
        (withinCalendarMonths f49.billPassedDate f49.returnActionDate 3)) ∧
    ((art49BillReturnAndRepass.expected f49).repassedByTwoThirdsOfAllMembers =
      voteOutcomeToStatus twoThirdsAllMembersRule f49.repassTally) ∧
    ((art49BillReturnAndRepass.expected f49).signWithinOneMonth =
      withinCalendarMonths f49.repassDate f49.signActionDate 1) ∧
    ((art49BillReturnAndRepass.expected f49).postRepassCompliance =
      (art49BillReturnAndRepass.expected f49).repassedByTwoThirdsOfAllMembers.not.or
        ((f49.ceSignsAndPromulgates.and (withinCalendarMonths f49.repassDate f49.signActionDate 1)).or
          (f49.ceInvokesArt50Dissolution.and f49.art50DissolutionLawful))) ∧
    ((art50DissolutionOfLegCo.expected f50).substantiveTriggerMet = .established ↔
      (f50.refusedToSignRepassedBill = .established ∨ f50.legCoRefusedBudgetOrImportantBill = .established) ∧
      f50.consultationsFailedToReachConsensus = .established) ∧
    ((art50DissolutionOfLegCo.expected f50).substantiveTriggerMet = .negated ↔
      (f50.refusedToSignRepassedBill = .negated ∧ f50.legCoRefusedBudgetOrImportantBill = .negated) ∨
      f50.consultationsFailedToReachConsensus = .negated) ∧
    ((art50DissolutionOfLegCo.expected f50).withinOncePerTermCap = .established ↔
      f50.dissolutionsUsedInCurrentTerm = 0) ∧
    ((art50DissolutionOfLegCo.expected f50).withinOncePerTermCap = .negated ↔
      1 ≤ f50.dissolutionsUsedInCurrentTerm) ∧
    ((art50DissolutionOfLegCo.expected f50).canLawfullyDissolveLegCo =
      FactStatus.all [(art50DissolutionOfLegCo.expected f50).substantiveTriggerMet,
        f50.consultedExecutiveCouncilBeforehand,
        (art50DissolutionOfLegCo.expected f50).withinOncePerTermCap]) ∧
    ((art51ProvisionalAppropriations.expected f51).mayApplyToLegCoForProvisionalFunds = f51.legCoRefusedBudget) ∧
    ((art51ProvisionalAppropriations.expected f51).ceMayDirectlyApproveShortTermFunds = .established ↔
      f51.legCoRefusedBudget = .established ∧ f51.legCoDissolvedAndCannotApprove = .established ∧
      f51.beforeNewLegCoElected = .established ∧
      f51.requestedShortTermSpendFen ≤ f51.prevFiscalYearSpendLevelFen) ∧
    ((art51ProvisionalAppropriations.expected f51).ceMayDirectlyApproveShortTermFunds = .negated ↔
      f51.legCoRefusedBudget = .negated ∨ f51.legCoDissolvedAndCannotApprove = .negated ∨
      f51.beforeNewLegCoElected = .negated ∨
      f51.prevFiscalYearSpendLevelFen < f51.requestedShortTermSpendFen) ∧
    ((art53ActingAndVacancyReplacement.expected f53).selectedWithinSixMonths =
      withinCalendarMonths f53.vacancyDate f53.newCeSelectedDate 6) ∧
    (((art53ActingAndVacancyReplacement.expected f53).actingOfficial,
      (art53ActingAndVacancyReplacement.expected f53).actingDesignationStatus) =
      match f53.adminSecretaryAvailable with
      | .established => (some .administrativeSecretary, FactStatus.established)
      | .undetermined => (none, FactStatus.undetermined)
      | .negated =>
        match f53.financeSecretaryAvailable with
        | .established => (some .financialSecretary, FactStatus.established)
        | .undetermined => (none, FactStatus.undetermined)
        | .negated =>
          match f53.justiceSecretaryAvailable with
          | .established => (some .secretaryOfJustice, FactStatus.established)
          | .undetermined => (none, FactStatus.undetermined)
          | .negated => (none, FactStatus.negated)) ∧
    ((art56ExCoConsultationAndRecord.expected f56).consultationRequired = .established ↔
      f56.isImportantPolicyBillSubLegOrDissolution = .established ∧
      f56.isPersonnelDisciplineOrEmergencyException = .negated) ∧
    ((art56ExCoConsultationAndRecord.expected f56).consultationRequired = .negated ↔
      f56.isImportantPolicyBillSubLegOrDissolution = .negated ∨
      f56.isPersonnelDisciplineOrEmergencyException = .established) ∧
    ((art56ExCoConsultationAndRecord.expected f56).consultationCompliant =
      (art56ExCoConsultationAndRecord.expected f56).consultationRequired.not.or f56.consultedExCoBeforehand) ∧
    ((art56ExCoConsultationAndRecord.expected f56).dissentRecordingCompliant =
      f56.ceDeclinesExCoMajorityOpinion.not.or f56.specificReasonsRecordedOnFile) ∧
    ((art56ExCoConsultationAndRecord.expected f56).overallArt56Compliant =
      FactStatus.all [f56.presidedByCe,
        (art56ExCoConsultationAndRecord.expected f56).consultationCompliant,
        (art56ExCoConsultationAndRecord.expected f56).dissentRecordingCompliant]) := by
  simp [art46CeTermAndReelection, art49BillReturnAndRepass, art50DissolutionOfLegCo,
    art51ProvisionalAppropriations, art53ActingAndVacancyReplacement, art56ExCoConsultationAndRecord,
    LegalModel.literal, voteOutcomeToStatus, fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]
  repeat' constructor
  all_goals first | rfl | omega

theorem art43_to_art65_scalar_full_tristate_spec
    (f43 : Art43Facts) (f45 : Art45Facts) (f47 : Art47Facts) (f48 : Art48Facts)
    (f52 : Art52Facts) (f54 : Art54Facts) (f55 : Art55Facts) (f57 : Art57Facts)
    (f58 : Art58Facts) (f59 : Art59Facts) (f60 : Art60Facts) (f61 : Art61Facts)
    (f62 : Art62Facts) (f63 : Art63Facts) (f64 : Art64Facts) (f65 : Art65Facts) :
    (art43DualAccountability.expected f43 = .negated ↔
      f43.representsHksarAsHead = .negated ∨ f43.accountableToCpgPerBasicLaw = .negated ∨
      f43.accountableToHksarPerBasicLaw = .negated) ∧
    (art45CeSelectionAndAppointment.expected f45 = .established ↔
      (f45.selectedLocallyByElection = .established ∨ f45.selectedLocallyByConsultation = .established) ∧
      f45.compliesWithAnnexI = .established ∧ f45.appointedByCpg = .established) ∧
    (art45CeSelectionAndAppointment.expected f45 = .negated ↔
      (f45.selectedLocallyByElection = .negated ∧ f45.selectedLocallyByConsultation = .negated) ∨
      f45.compliesWithAnnexI = .negated ∨ f45.appointedByCpg = .negated) ∧
    (art47IntegrityAndAssetDeclaration.expected f47 = .established ↔
      f47.honestAndDedicated = .established ∧ f47.declaredAssetsUponAssumingOffice = .established ∧
      f47.declaredToChiefJusticeOfCfa = .established ∧ f47.recordedOnFile = .established) ∧
    (art47IntegrityAndAssetDeclaration.expected f47 = .negated ↔
      f47.honestAndDedicated = .negated ∨ f47.declaredAssetsUponAssumingOffice = .negated ∨
      f47.declaredToChiefJusticeOfCfa = .negated ∨ f47.recordedOnFile = .negated) ∧
    (art48CePowerExercise.expected f48 =
      FactStatus.all [.established, f48.followsStatutoryProcedure,
        match f48.power with
        | .decideOfficialTestimonyOnSecurityOrVitalPublicInterest => f48.securityOrVitalPublicInterestGrounded
        | .signBillsAndBudgetsAndFileWithCpg | .nominateAndRecommendRemovalOfPrincipalOfficials => f48.reportedToCpgWhenRequired
        | _ => .established]) ∧
    (art52MandatoryResignation.expected f52 =
      f52.unableDueToSeriousIllnessOrOtherReasons.or
        ((FactStatus.all [f52.dissolvedForTwiceRefusingBill,
          voteOutcomeToStatus twoThirdsAllMembersRule f52.newLegCoRepassTally,
          f52.ceStillRefusesToSign]).or
          (f52.dissolvedForBudgetOrImportantBillRefusal.and f52.newLegCoStillRefusesOriginalBill))) ∧
    (art54ExecutiveCouncilRole.expected f54 = .established ↔
      f54.isExecutiveCouncil = .negated ∨
      (f54.assistsCeInPolicyMaking = .established ∧ f54.usurpsCeFinalDecisionPower = .negated)) ∧
    (art54ExecutiveCouncilRole.expected f54 = .negated ↔
      f54.isExecutiveCouncil = .established ∧
      (f54.assistsCeInPolicyMaking = .negated ∨ f54.usurpsCeFinalDecisionPower = .established)) ∧
    (art55ExCoMemberQualification.expected f55 = .established ↔
      f55.appointedByCe = .established ∧ f55.fromPrincipalOfficialsLegCoOrPublicFigures = .established ∧
      f55.termDoesNotExceedAppointingCeTerm = .established ∧ f55.isChineseCitizen = .established ∧
      f55.isHkPermanentResident = .established ∧ f55.hasForeignRightOfAbode = .negated) ∧
    (art55ExCoMemberQualification.expected f55 = .negated ↔
      f55.appointedByCe = .negated ∨ f55.fromPrincipalOfficialsLegCoOrPublicFigures = .negated ∨
      f55.termDoesNotExceedAppointingCeTerm = .negated ∨ f55.isChineseCitizen = .negated ∨
      f55.isHkPermanentResident = .negated ∨ f55.hasForeignRightOfAbode = .established) ∧
    (art57IcacIndependence.expected f57 = .negated ↔
      f57.icacEstablished = .negated ∨ f57.worksIndependently = .negated ∨ f57.accountableToCe = .negated) ∧
    (art58AuditCommissionIndependence.expected f58 = .negated ↔
      f58.auditCommissionEstablished = .negated ∨ f58.worksIndependently = .negated ∨ f58.accountableToCe = .negated) ∧
    (art59HksarGovernmentExecutiveStatus.expected f59 = .negated ↔
      f59.isHksarGovernment = .negated ∨ f59.exercisesExecutiveAuthority = .negated) ∧
    (art60GovernmentStructure.expected f60 = .negated ↔
      f60.headedByCe = .negated ∨ f60.hasDepartmentOfAdministration = .negated ∨
      f60.hasDepartmentOfFinance = .negated ∨ f60.hasDepartmentOfJustice = .negated ∨
      f60.hasBureauxDivisionsAndCommissions = .negated) ∧
    (art61PrincipalOfficialQualification.expected f61 = .established ↔
      f61.isChineseCitizen = .established ∧ f61.isHkPermanentResident = .established ∧
      (∃ n, f61.continuousOrdinaryResidenceYears = some n ∧ 15 ≤ n) ∧
      f61.hasForeignRightOfAbode = .negated) ∧
    (art61PrincipalOfficialQualification.expected f61 = .negated ↔
      f61.isChineseCitizen = .negated ∨ f61.isHkPermanentResident = .negated ∨
      (∃ n, f61.continuousOrdinaryResidenceYears = some n ∧ n < 15) ∨
      f61.hasForeignRightOfAbode = .established) ∧
    (art62GovPowerExercise.expected f62 =
      FactStatus.all [.established, f62.actedWithinBasicLawScope,
        match f62.power with
        | .conductAuthorizedExternalAffairs => f62.cpgAuthorizedIfExternalAffairs
        | _ => .established]) ∧
    (art63CriminalProsecutionIndependence.expected f63 = .established ↔
      f63.isCriminalProsecutionWork = .negated ∨
      (f63.controlledByDeptOfJustice = .established ∧ f63.freeFromAnyInterference = .established)) ∧
    (art63CriminalProsecutionIndependence.expected f63 = .negated ↔
      f63.isCriminalProsecutionWork = .established ∧
      (f63.controlledByDeptOfJustice = .negated ∨ f63.freeFromAnyInterference = .negated)) ∧
    (art64AccountabilityToLegCo.expected f64 = .established ↔
      f64.abidesByLaw = .established ∧ f64.implementsPassedAndInForceLaws = .established ∧
      f64.presentsRegularPolicyAddresses = .established ∧ f64.answersLegCoQuestions = .established ∧
      f64.obtainsLegCoApprovalForTaxAndExpenditure = .established) ∧
    (art64AccountabilityToLegCo.expected f64 = .negated ↔
      f64.abidesByLaw = .negated ∨ f64.implementsPassedAndInForceLaws = .negated ∨
      f64.presentsRegularPolicyAddresses = .negated ∨ f64.answersLegCoQuestions = .negated ∨
      f64.obtainsLegCoApprovalForTaxAndExpenditure = .negated) ∧
    (art65AdvisoryBodiesRetained.expected f65 = .negated ↔
      f65.previousAdvisoryBodySystemMaintained = .negated ∨ f65.establishedByExecutiveAuthorities = .negated) := by
  have h48 : f48.power ∈ art48CePowers.expected := by cases h : f48.power <;> decide
  have h62 : f62.power ∈ art62GovPowers.expected := by cases h : f62.power <;> decide
  simp [art43DualAccountability, art45CeSelectionAndAppointment, art47IntegrityAndAssetDeclaration,
    art48CePowerExercise, art52MandatoryResignation, art54ExecutiveCouncilRole,
    art55ExCoMemberQualification, art57IcacIndependence, art58AuditCommissionIndependence,
    art59HksarGovernmentExecutiveStatus, art60GovernmentStructure, art61PrincipalOfficialQualification,
    art62GovPowerExercise, art63CriminalProsecutionIndependence, art64AccountabilityToLegCo,
    art65AdvisoryBodiesRetained, LegalModel.literal, LegalModel.withExpected, voteOutcomeToStatus,
    h48, h62, FactStatus.ofBool, FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, geNatStatus_spec]
  rfl

/-! ## 匿名临界回归样例 -/

example : (art50DissolutionOfLegCo.expected ⟨.established, .negated, .established, .established, 0⟩).canLawfullyDissolveLegCo = .established := by decide
example : (art50DissolutionOfLegCo.expected ⟨.established, .negated, .established, .established, 1⟩).canLawfullyDissolveLegCo = .negated := by decide
example : (art50DissolutionOfLegCo.expected ⟨.established, .negated, .established, .undetermined, 0⟩).canLawfullyDissolveLegCo = .undetermined := by decide

end CnLaw.Semantics.Constitutional.HongKongBasicLaw.ChiefExecutiveAndExecutive
