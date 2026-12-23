import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国反有组织犯罪法》案件办理、减刑假释衔接与涉案财产处置（第22至48条未覆盖条款）

2021-12-24 通过，2022-05-01 施行（全国目录 `cn_08_003`）。
原文逐字核对自全国人大公布的有效文本与仓库固定镜像 `法律/反有组织犯罪法`。

本模块建模第三章案件办理与第四章涉案财产认定和处置中既有 `Emergency.lean`（第27条第2款）与
`Prevention.lean`（第23条第1款、第45条第3款、第49条）之外的全部条款（共 27 条）：
1. 宽严相济、从严掌握六项从宽程序与认罪认罚从宽（第22条），以及第23条第2款“软暴力”四要件认定；
2. 线索收集研判移送、核查调查如实提供、第27条第1款县级以上公安机关负责人批准财产信息查询（对照第2款设区的市级以上门槛）、立案侦查、限制出境、异地/分别/单独羁押及家属辩护人通知、技术侦查控制下交付隐匿身份、分案处理、五项立功配合从宽与不起诉免刑非刑罚处置（第24至33条）；
3. 财产刑强制与任意配置、跨省异地执行刑罚、第36条减刑与假释省级复核、第37条强制开庭通知与第38条财产判项履行考量，并严格证出两项结构不对称：
   - 第36条内部：不满十年有期徒刑的黑社会组织者领导者或恶势力首要分子不落入第1款减刑省级复核，却落入第2款假释省级复核；
   - 第36条 × 第37条双向主体不对称：恶势力组织首要分子受第36条严格省级复核却漏于第37条强制开庭通知；黑社会性质组织普通成员受第37条强制开庭通知却不受第36条省级复核；
4. 涉案财物查扣冻与全面财产调查、第41条无关财物三日内解除退还（精确公历日 `TimePeriod`）与必需生活费用物品保留、反洗钱协查、第43条三类财产先行变现审批保管告知、甄别公诉与法庭调查辩论、第45条第1–2款追缴没收退赔与混合财产等值追缴精确整数分界限、第46条三类扩大没收（含家庭财产仅限实际用于支持犯罪部分）、第47条黑社会性质组织犯罪逃匿通缉一年自然年（`TimePeriod.PeriodSpec.years 1`，不计起算日、含闰日收束，严格晚于届满日触发）或死亡违法所得没收及未覆盖恶势力组织的主体范围对照、第48条洗钱及掩隐犯罪查处。
-/

namespace CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeProcedureAndAssets
open CnLaw Organization TimePeriod Shared.ActionVocabulary

@[legal_auxiliary "三值判断的适用域保护，主体或前提未核实时保持未决"]
def inScope (domain result : FactStatus) : FactStatus :=
  match domain with
  | .established => result
  | _ => .undetermined

@[legal_auxiliary "三值析取成立的等价展开，供证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 一、宽严相济、软暴力认定与侦查程序措施（第22至33条） -/

/-- 第22、23(2)条：宽严相济政策与“软暴力”四要件模型。 -/
@[legal_model] structure CasePolicyAndSoftViolenceFact where
  factBasedLawCriterion : FactStatus
  isOrganizerLeaderOrCore : FactStatus
  strictProceduralControlAndPropertyPenalties : FactStatus
  voluntaryTruthfulConfessionAndAcceptsPenalty : FactStatus
  unlawfulBenefitOrInfluencePurpose : FactStatus
  organizedHarassmentPesteringCrowd : FactStatus
  psychologicalCoercionFormed : FactStatus
  sufficientToRestrictOrEndangerOrDisrupt : FactStatus

@[legal_model] def caseHandlingPolicy :
    LegalModel (CasePolicyAndSoftViolenceFact → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 22, "1"⟩,
        "办理有组织犯罪案件，应当以事实为根据，以法律为准绳，坚持宽严相济。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 22, "2"⟩,
         "对有组织犯罪的组织者、领导者和骨干成员，应当严格掌握取保候审、不起诉、缓刑、减刑、假释和暂予监外执行的适用条件，充分适用剥夺政治权利、没收财产、罚金等刑罚。"⟩,
         .relatedProvision, "第22条第2款对组织者领导者骨干成员的从严掌握与财产政治刑充分适用。"⟩,
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 22, "3"⟩,
         "有组织犯罪的犯罪嫌疑人、被告人自愿如实供述自己的罪行，承认指控的犯罪事实，愿意接受处罚的，可以依法从宽处理。"⟩,
         .relatedProvision, "第22条第3款认罪认罚从宽处理条件。"⟩]
     conclusion := "依次核对宽严相济基本原则、核心成员从严控制与充分适用附加刑要求、认罪认罚从宽条件。"
     scopeNote := "第3款“可以依法从宽”仍须受第2款对组织者、领导者、骨干成员从严掌握的体系约束。"
     externalFacts := ["事实法律依据、核心成员身份、六项程序从严控制与附加刑适用、认罪认罚自愿如实供述与接受处罚事实。"] },
   fun f =>
     (f.factBasedLawCriterion,
      inScope f.isOrganizerLeaderOrCore f.strictProceduralControlAndPropertyPenalties,
      f.voluntaryTruthfulConfessionAndAcceptsPenalty)⟩

@[legal_model] def softViolenceCrimeMeans : LegalModel (CasePolicyAndSoftViolenceFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 23, "2"⟩,
        "为谋取非法利益或者形成非法影响，有组织地进行滋扰、纠缠、哄闹、聚众造势等，对他人形成心理强制，足以限制人身自由、危及人身财产安全，影响正常社会秩序、经济秩序的，可以认定为有组织犯罪的犯罪手段。"⟩
     methods := [.literal]
     conclusion := "认定软暴力犯罪手段须累积具备：谋取非法利益或形成非法影响目的、有组织实施滋扰纠缠哄闹聚众造势等行为、对他人形成心理强制，以及足以限制人身自由、危及人身财产安全并影响正常社会经济秩序。"
     scopeNote := "四要件缺一即不能依本款认定为有组织犯罪的犯罪手段。"
     externalFacts := ["非法利益/影响目的、有组织软暴力行为、心理强制效果、足以限制自由危及安全影响秩序程度。"] },
   fun f =>
     FactStatus.all [f.unlawfulBenefitOrInfluencePurpose, f.organizedHarassmentPesteringCrowd,
       f.psychologicalCoercionFormed, f.sufficientToRestrictOrEndangerOrDisrupt]⟩

theorem art22_case_policy_iff (f : CasePolicyAndSoftViolenceFact) :
    (caseHandlingPolicy.expected f).2.1 = .established ↔
      f.isOrganizerLeaderOrCore = .established ∧
      f.strictProceduralControlAndPropertyPenalties = .established := by
  simp only [caseHandlingPolicy, inScope]; cases f.isOrganizerLeaderOrCore <;> simp

theorem art23p2_soft_violence_iff (f : CasePolicyAndSoftViolenceFact) :
    softViolenceCrimeMeans.expected f = .established ↔
      f.unlawfulBenefitOrInfluencePurpose = .established ∧
      f.organizedHarassmentPesteringCrowd = .established ∧
      f.psychologicalCoercionFormed = .established ∧
      f.sufficientToRestrictOrEndangerOrDisrupt = .established := by
  simp [softViolenceCrimeMeans, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第24至31条：线索研判移送、核查调查、县级批准财产信息查询、立案侦查、限制出境、羁押方式与技术侦查。 -/
@[legal_model] structure InvestigationMeasureFact where
  clueMechanismAndTriage : FactStatus
  otherOrganFoundClueOrReport : FactStatus
  transferredTimelyToPolice : FactStatus
  policeVerifyingClue : FactStatus
  truthfullyProvidedMaterials : FactStatus
  countyOrAbovePoliceChiefApproved : FactStatus
  crimeFactOrSuspectFound : FactStatus
  filedPerCpl : FactStatus
  exitRestrictionPerLaw : FactStatus
  remoteCustodyTaken : FactStatus
  familyAndDefenderNotified : FactStatus
  postFilingTechReconPerCpl : FactStatus

@[legal_model] def art24ClueMechanism : LegalModel (InvestigationMeasureFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 24, "2"⟩,
        "公安机关接到对有组织犯罪的报案、控告、举报后，应当及时开展统计、分析、研判工作，组织核查或者移送有关主管机关依法处理。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 24, "1"⟩,
        "公安机关应当依法运用现代信息技术，建立有组织犯罪线索收集和研判机制，分级分类进行处置。"⟩,
        .relatedProvision, "第24条第1款线索收集研判与分级分类处置机制。"⟩]
     conclusion := "公安机关接到报案控告举报后须及时统计分析研判，并组织核查或移送有关主管机关依法处理。"
     scopeNote := "仅核对线索机制与研判处置履行。"
     externalFacts := ["线索研判机制及核查移送落实事实。"] },
   fun f => f.clueMechanismAndTriage⟩

@[legal_model] def art25OtherOrganClueTransfer : LegalModel (InvestigationMeasureFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 25, "1"⟩,
        "有关国家机关在履行职责时发现有组织犯罪线索，或者接到对有组织犯罪的举报的，应当及时移送公安机关等主管机关依法处理。"⟩
     methods := [.literal]
     conclusion := "有关国家机关履职发现有组织犯罪线索或接到举报后，应当及时移送公安机关等主管机关依法处理。"
     scopeNote := "未核实发现线索或接到举报事实时返回未决。"
     externalFacts := ["他机关发现线索或接到举报事实、及时移送公安等主管机关事实。"] },
   fun f => inScope f.otherOrganFoundClueOrReport f.transferredTimelyToPolice⟩

@[legal_model] def art26ClueInquiryTruthfulDuty : LegalModel (InvestigationMeasureFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 26, "1"⟩,
        "公安机关核查有组织犯罪线索，可以按照国家有关规定采取调查措施。公安机关向有关单位和个人收集、调取相关信息和材料的，有关单位和个人应当如实提供。"⟩
     methods := [.literal]
     conclusion := "公安机关核查有组织犯罪线索收集调取相关信息材料时，有关单位和个人负有如实提供义务。"
     scopeNote := "拒不提供时是否落入第69条第（五）项“司法机关”的解释分歧见责任模块。"
     externalFacts := ["公安机关核查线索场景、有关单位个人如实提供材料事实。"] },
   fun f => inScope f.policeVerifyingClue f.truthfullyProvidedMaterials⟩

@[legal_model] def art27p1PropertyInfoQuery : LegalModel (InvestigationMeasureFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 27, "1"⟩,
        "公安机关核查有组织犯罪线索，经县级以上公安机关负责人批准，可以查询嫌疑人员的存款、汇款、债券、股票、基金份额等财产信息。"⟩
     methods := [.literal]
     conclusion := "核查有组织犯罪线索查询金融财产信息仅须县级以上公安机关负责人批准，涵盖全部有组织犯罪线索。"
     scopeNote := "对比第27条第2款（仅限黑社会性质组织线索且须设区的市级以上负责人批准）。"
     externalFacts := ["核查有组织犯罪线索场景、县级以上公安机关负责人批准。"] },
   fun f => inScope f.policeVerifyingClue f.countyOrAbovePoliceChiefApproved⟩

@[legal_model] def art28CriminalFiling : LegalModel (InvestigationMeasureFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 28, "1"⟩,
        "公安机关核查有组织犯罪线索，发现犯罪事实或者犯罪嫌疑人的，应当依照《中华人民共和国刑事诉讼法》的规定立案侦查。"⟩
     methods := [.literal]
     conclusion := "核查线索发现犯罪事实或犯罪嫌疑人的，应当依法依刑诉法立案侦查。"
     scopeNote := "不替代刑诉法立案标准。"
     externalFacts := ["发现犯罪事实或嫌疑人、依法立案侦查事实。"] },
   fun f => inScope f.crimeFactOrSuspectFound f.filedPerCpl⟩

@[legal_model] def art29ExitRestriction : LegalModel (InvestigationMeasureFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 29, "1"⟩,
        "公安机关办理有组织犯罪案件，可以依照《中华人民共和国出境入境管理法》的规定，决定对犯罪嫌疑人采取限制出境措施，通知移民管理机构执行。"⟩
     methods := [.literal]
     conclusion := "公安机关办案依出境入境管理法决定对犯罪嫌疑人限制出境并通知移民管理机构执行。"
     scopeNote := "具体审批手续依出境入境管理法另核。"
     externalFacts := ["依出境入境管理法作出限制出境决定并通知移民管理机构事实。"] },
   fun f => f.exitRestrictionPerLaw⟩

/-- 第30条：羁押保障方式（异地羁押、分别羁押、单独羁押）。 -/
@[legal_model, legal_action] inductive CustodyMode where
  | remoteCustody
  | separateCustody
  | solitaryCustody
  deriving DecidableEq

@[legal_model] def custodyModes : LegalModel (List CustodyMode) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 30, "1"⟩,
        "对有组织犯罪案件的犯罪嫌疑人、被告人，根据办理案件和维护监管秩序的需要，可以采取异地羁押、分别羁押或者单独羁押等措施。采取异地羁押措施的，应当依法通知犯罪嫌疑人、被告人的家属和辩护人。"⟩
     methods := [.literal]
     conclusion := "第30条列明异地羁押、分别羁押、单独羁押三类特殊羁押方式，且对异地羁押单设通知家属和辩护人的法定义务。"
     scopeNote := "仅异地羁押必须通知家属和辩护人。" },
   [.remoteCustody, .separateCustody, .solitaryCustody]⟩

@[legal_model] def custodyModesMapping : LegalModel.EnumerationMapping custodyModes :=
  { entries := [
      ("异地羁押", [.remoteCustody]),
      ("分别羁押", [.separateCustody]),
      ("单独羁押", [.solitaryCustody])] }

@[legal_model] def custodyModeConcepts : LegalModel (CustodyMode → List Action) :=
  ⟨{ source := custodyModes.reading.source
     methods := [.literal]
     conclusion := "三种特殊羁押方式均属采取强制约束措施。"
     scopeNote := "仅作抽象动作映射，异地羁押的法定通知义务由下项模型核定。" },
   fun _ => [.takeMeasure, .constrain]⟩

@[legal_model] def art30RemoteCustodyNotice : LegalModel (InvestigationMeasureFact → CustodyMode → FactStatus) :=
  ⟨{ source := custodyModes.reading.source
     methods := [.literal]
     conclusion := "采取异地羁押措施的，必须依法通知犯罪嫌疑人、被告人的家属和辩护人。"
     scopeNote := "分别羁押、单独羁押不触发本条第二句异地通知义务。"
     externalFacts := ["羁押方式、已采取异地羁押、已依法通知家属和辩护人。"] },
   fun f mode => match mode with
     | .remoteCustody => inScope f.remoteCustodyTaken f.familyAndDefenderNotified
     | .separateCustody | .solitaryCustody => .established⟩

@[legal_model] def art31SpecialInvestigation : LegalModel (InvestigationMeasureFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 31, "1"⟩,
        "公安机关在立案后，根据侦查犯罪的需要，依照《中华人民共和国刑事诉讼法》的规定，可以采取技术侦查措施、实施控制下交付或者由有关人员隐匿身份进行侦查。"⟩
     methods := [.literal]
     conclusion := "技术侦查、控制下交付与隐匿身份侦查须以立案后为前置条件，并依照刑诉法规定实施。"
     scopeNote := "立案前核查线索阶段不得援引第31条采取技术侦查措施。"
     externalFacts := ["已依法立案、侦查需要并依刑诉法批准实施特殊侦查措施。"] },
   fun f => inScope f.filedPerCpl f.postFilingTechReconPerCpl⟩

@[legal_model] def art32CaseSeverance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 32, "1"⟩,
        "犯罪嫌疑人、被告人检举、揭发重大犯罪的其他共同犯罪人或者提供侦破重大案件的重要线索或者证据，同案处理可能导致其本人或者近亲属有人身危险的，可以分案处理。"⟩
     methods := [.literal]
     conclusion := "检举揭发重大共犯或提供重要线索证据，且同案处理可能危及本人或近亲属人身安全的，可以分案处理。"
     scopeNote := "两要件兼备方触发分案处理授权。"
     externalFacts := ["检举重大共犯或提供重要线索证据、同案处理存在本人或近亲属人身危险。"] },
   fun majorDisclosure personalDanger => majorDisclosure.and personalDanger⟩

/-- 第33条：五项配合立功从宽（对组织者领导者从严适用）及不起诉免刑非刑罚处置。 -/
@[legal_model, legal_non_action] inductive CooperationLeniencyGround where
  | exposeStructureAndLeaders
  | exposeMajorCrime
  | exposeOfficialInvolvement
  | assistRecoverUnknownAssets
  | otherImportantClueOrEvidence
  deriving DecidableEq

@[legal_model] def cooperationLeniencyGrounds : LegalModel (List CooperationLeniencyGround) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 33, "1"⟩,
        "犯罪嫌疑人、被告人积极配合有组织犯罪案件的侦查、起诉、审判等工作，有下列情形之一的，可以依法从宽处罚，但对有组织犯罪的组织者、领导者应当严格适用：\n（一）为查明犯罪组织的组织结构及其组织者、领导者、首要分子的地位、作用提供重要线索或者证据的；\n（二）为查明犯罪组织实施的重大犯罪提供重要线索或者证据的；\n（三）为查处国家工作人员涉有组织犯罪提供重要线索或者证据的；\n（四）协助追缴、没收尚未掌握的赃款赃物的；\n（五）其他为查办有组织犯罪案件提供重要线索或者证据的情形。"⟩
     methods := [.literal]
     conclusion := "第33条第1款列举五项积极配合查办从宽情形，对组织者、领导者须从严适用。"
     scopeNote := "第（五）项为开放兜底情形。" },
   [.exposeStructureAndLeaders, .exposeMajorCrime, .exposeOfficialInvolvement,
    .assistRecoverUnknownAssets, .otherImportantClueOrEvidence]⟩

@[legal_model] def cooperationLeniencyGroundsMapping :
    LegalModel.EnumerationMapping cooperationLeniencyGrounds :=
  { entries := [
      ("查明犯罪组织的组织结构", [.exposeStructureAndLeaders]),
      ("查明犯罪组织实施的重大犯罪", [.exposeMajorCrime]),
      ("查处国家工作人员涉有组织犯罪", [.exposeOfficialInvolvement]),
      ("协助追缴、没收尚未掌握的赃款赃物", [.assistRecoverUnknownAssets]),
      ("其他为查办有组织犯罪案件提供重要线索或者证据的情形", [.otherImportantClueOrEvidence])] }

@[legal_model] def art33CooperationLeniency :
    LegalModel (FactStatus → FactStatus → CooperationLeniencyGround →
      FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := cooperationLeniencyGrounds.reading.source
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 33, "2"⟩,
        "对参加有组织犯罪组织的犯罪嫌疑人、被告人不起诉或者免予刑事处罚的，可以根据案件的不同情况，依法予以训诫、责令具结悔过、赔礼道歉、赔偿损失，或者由主管部门予以行政处罚或者处分。"⟩,
        .relatedProvision, "第33条第2款规定不起诉或免予刑事处罚后的非刑罚与行政处置。"⟩]
     conclusion := "第一项核对积极配合查办且属五项情形之一（组织者领导者须满足严格适用条件）；第二项核对不起诉或免予刑事处罚后可适用非刑罚或行政处置。"
     scopeNote := "组织者领导者未满足严格适用条件时第一项为否定。"
     externalFacts := ["积极配合、五项情形之一成立、是否组织者领导者、是否通过严格适用评估、是否不起诉或免刑。"] },
   fun activeCoop groundIsMet g isOrgLeader strictReviewPassed nonProsOrExempt =>
     (FactStatus.all [activeCoop, groundIsMet,
       .ofBool (decide (g ∈ cooperationLeniencyGrounds.expected)),
       isOrgLeader.not.or strictReviewPassed], nonProsOrExempt)⟩

theorem art24_clue_mechanism_iff (f : InvestigationMeasureFact) :
    art24ClueMechanism.expected f = f.clueMechanismAndTriage := rfl

theorem art25_other_organ_transfer_iff (f : InvestigationMeasureFact) :
    art25OtherOrganClueTransfer.expected f = .established ↔
      f.otherOrganFoundClueOrReport = .established ∧ f.transferredTimelyToPolice = .established := by
  simp only [art25OtherOrganClueTransfer, inScope]; cases f.otherOrganFoundClueOrReport <;> simp

theorem art26_clue_inquiry_truthful_iff (f : InvestigationMeasureFact) :
    art26ClueInquiryTruthfulDuty.expected f = .established ↔
      f.policeVerifyingClue = .established ∧ f.truthfullyProvidedMaterials = .established := by
  simp only [art26ClueInquiryTruthfulDuty, inScope]; cases f.policeVerifyingClue <;> simp

theorem art27p1_property_query_iff (f : InvestigationMeasureFact) :
    art27p1PropertyInfoQuery.expected f = .established ↔
      f.policeVerifyingClue = .established ∧ f.countyOrAbovePoliceChiefApproved = .established := by
  simp only [art27p1PropertyInfoQuery, inScope]; cases f.policeVerifyingClue <;> simp

theorem art28_criminal_filing_iff (f : InvestigationMeasureFact) :
    art28CriminalFiling.expected f = .established ↔
      f.crimeFactOrSuspectFound = .established ∧ f.filedPerCpl = .established := by
  simp only [art28CriminalFiling, inScope]; cases f.crimeFactOrSuspectFound <;> simp

theorem art29_exit_restriction_iff (f : InvestigationMeasureFact) :
    art29ExitRestriction.expected f = f.exitRestrictionPerLaw := rfl

theorem art30_remote_custody_notice_iff (f : InvestigationMeasureFact) :
    art30RemoteCustodyNotice.expected f .remoteCustody = .established ↔
      f.remoteCustodyTaken = .established ∧ f.familyAndDefenderNotified = .established := by
  simp only [art30RemoteCustodyNotice, inScope]; cases f.remoteCustodyTaken <;> simp

theorem art31_special_investigation_iff (f : InvestigationMeasureFact) :
    art31SpecialInvestigation.expected f = .established ↔
      f.filedPerCpl = .established ∧ f.postFilingTechReconPerCpl = .established := by
  simp only [art31SpecialInvestigation, inScope]; cases f.filedPerCpl <;> simp

theorem art32_case_severance_iff (a b : FactStatus) :
    art32CaseSeverance.expected a b = .established ↔ a = .established ∧ b = .established := by
  simp [art32CaseSeverance, FactStatus.and_eq_established_iff]

theorem art33_org_leader_strict_leniency (g : CooperationLeniencyGround) :
    (art33CooperationLeniency.expected .established .established g .established .negated .negated).1 = .negated := by
  have hg : FactStatus.ofBool (decide (g ∈ cooperationLeniencyGrounds.expected)) = .established := by
    cases g <;> decide
  simp [art33CooperationLeniency, hg, FactStatus.all, FactStatus.not, FactStatus.or, FactStatus.and]

/-! ## 二、第34至38条：财产刑、跨省异地执行与减刑假释双向主体不对称矩阵 -/

/-- 第34至37条统一刻画的四类有组织犯罪罪犯身份分层。 -/
@[legal_model, legal_non_action] inductive OffenderTier where
  | mafiaOrganizerOrLeader
  | mafiaOtherMember
  | evilForceRingleader
  | evilForceOtherMember
  deriving DecidableEq

@[legal_model] def art34MafiaSubjectTiers : LegalModel (List OffenderTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 34, "1"⟩,
        "对黑社会性质组织的组织者、领导者，应当依法并处没收财产。对其他组织成员，根据其在犯罪组织中的地位、作用以及所参与违法犯罪活动的次数、性质、违法所得数额、造成的损失等，可以依法并处罚金或者没收财产。"⟩
     methods := [.literal]
     conclusion := "第34条区分黑社会性质组织的组织者/领导者（应当并处没收财产）与其他组织成员（可以并处罚金或没收财产）。"
     scopeNote := "原文未单独提及恶势力组织成员；恶势力组织财产刑依刑法分则具体罪名适用。" },
   [.mafiaOrganizerOrLeader, .mafiaOtherMember]⟩

@[legal_model] def art34MafiaSubjectTiersMapping :
    LegalModel.EnumerationMapping art34MafiaSubjectTiers :=
  { entries := [
      ("黑社会性质组织的组织者、领导者", [.mafiaOrganizerOrLeader]),
      ("其他组织成员", [.mafiaOtherMember])] }

@[legal_model] def art35CoreSubjectTiers : LegalModel (List OffenderTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 35, "2"⟩,
        "黑社会性质组织的组织者、领导者或者恶势力组织的首要分子被判处十年以上有期徒刑、无期徒刑、死刑缓期二年执行的，应当跨省、自治区、直辖市异地执行刑罚。"⟩
     methods := [.literal]
     conclusion := "第35条第2款（以及第36条）将黑社会性质组织组织者、领导者与恶势力组织首要分子并列。"
     scopeNote := "不含普通成员。" },
   [.mafiaOrganizerOrLeader, .evilForceRingleader]⟩

@[legal_model] def art35CoreSubjectTiersMapping :
    LegalModel.EnumerationMapping art35CoreSubjectTiers :=
  { entries := [
      ("黑社会性质组织的组织者、领导者", [.mafiaOrganizerOrLeader]),
      ("恶势力组织的首要分子", [.evilForceRingleader])] }

@[legal_model] def allOffenderTiersForEvilMember : LegalModel (List OffenderTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 35, "1"⟩,
        "对有组织犯罪的罪犯，执行机关应当依法从严管理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨art34MafiaSubjectTiers.reading.source, .relatedProvision, "黑社会性质组织两类成员分层。"⟩,
       ⟨art35CoreSubjectTiers.reading.source, .relatedProvision, "恶势力组织首要分子分层。"⟩]
     conclusion := "第35条第1款“有组织犯罪的罪犯”涵盖黑社会性质组织与恶势力组织的全部四类成员分层。"
     scopeNote := "用于完整覆盖第34至37条四类主体对照矩阵。" },
   [.mafiaOrganizerOrLeader, .mafiaOtherMember, .evilForceRingleader, .evilForceOtherMember]⟩

@[legal_model] def allOffenderTiersMapping :
    LegalModel.EnumerationMapping allOffenderTiersForEvilMember :=
  { entries := [("有组织犯罪的罪犯",
      [.mafiaOrganizerOrLeader, .mafiaOtherMember, .evilForceRingleader, .evilForceOtherMember])] }

/-- 第35条第2款与第36条第1款中的刑罚档位类别。 -/
@[legal_model, legal_non_action] inductive HeavySentenceKind where
  | fixedTermUnder10Years
  | fixedTerm10YearsOrMore
  | lifeImprisonment
  | deathWithTwoYearReprieve
  deriving DecidableEq

@[legal_model] def heavySentenceKinds : LegalModel (List HeavySentenceKind) :=
  ⟨{ source := art35CoreSubjectTiers.reading.source
     methods := [.literal]
     conclusion := "法定跨省异地执行及第36条第1款减刑省级复核的刑罚门槛为：十年以上有期徒刑、无期徒刑、死刑缓期二年执行。"
     scopeNote := "十年以上含十年整；不满十年有期徒刑低于本门槛。" },
   [.fixedTerm10YearsOrMore, .lifeImprisonment, .deathWithTwoYearReprieve]⟩

@[legal_model] def heavySentenceKindsMapping :
    LegalModel.EnumerationMapping heavySentenceKinds :=
  { entries := [
      ("十年以上有期徒刑", [.fixedTerm10YearsOrMore]),
      ("无期徒刑", [.lifeImprisonment]),
      ("死刑缓期二年执行", [.deathWithTwoYearReprieve])] }

@[legal_model] def allSentenceKindsIncludingSubThreshold : LegalModel (List HeavySentenceKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 36, "2"⟩,
        "对黑社会性质组织的组织者、领导者或者恶势力组织的首要分子假释的，适用前款规定的程序。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨art35CoreSubjectTiers.reading.source, .relatedProvision, "十年以上有期徒刑、无期徒刑、死缓三档重刑。"⟩]
     conclusion := "第36条第2款对假释未附十年以上有期徒刑门槛，故包含不满十年有期徒刑在内的全部可假释刑期均适用省级监狱管理机关复核程序。"
     scopeNote := "死刑缓期二年执行及无期徒刑假释仍受刑法总则限制，本枚举仅刻画本法条文设定的刑期门槛差异。" },
   [.fixedTermUnder10Years, .fixedTerm10YearsOrMore, .lifeImprisonment, .deathWithTwoYearReprieve]⟩

@[legal_model] def allSentenceKindsMapping :
    LegalModel.EnumerationMapping allSentenceKindsIncludingSubThreshold :=
  { entries := [("假释",
      [.fixedTermUnder10Years, .fixedTerm10YearsOrMore, .lifeImprisonment, .deathWithTwoYearReprieve])] }

/-- 第34至38条统一执行与减刑假释规则：
返回 `(第34条强制没收财产, 第35条第2款跨省异地执行, 第36条第1款减刑省级复核, 第36条第2款假释省级复核, 第37条强制开庭通知)`。 -/
@[legal_model] def postConvictionExecutionMatrix :
    LegalModel (OffenderTier → HeavySentenceKind → Bool × Bool × Bool × Bool × Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 36, "1"⟩,
        "对被判处十年以上有期徒刑、无期徒刑、死刑缓期二年执行的黑社会性质组织的组织者、领导者或者恶势力组织的首要分子减刑的，执行机关应当依法提出减刑建议，报经省、自治区、直辖市监狱管理机关复核后，提请人民法院裁定。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨art34MafiaSubjectTiers.reading.source, .relatedProvision, "第34条黑社会性质组织财产刑配置。"⟩,
       ⟨art35CoreSubjectTiers.reading.source, .relatedProvision, "第35条第2款跨省异地执行。"⟩,
       ⟨allSentenceKindsIncludingSubThreshold.reading.source, .relatedProvision, "第36条第2款假释无十年门槛。"⟩,
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 37, "1"⟩,
         "人民法院审理黑社会性质组织犯罪罪犯的减刑、假释案件，应当通知人民检察院、执行机关参加审理，并通知被报请减刑、假释的罪犯参加，听取其意见。"⟩,
         .relatedProvision, "第37条强制通知仅字面列明黑社会性质组织犯罪罪犯。"⟩]
     conclusion := "严格按第34、35(2)、36(1)、36(2)、37条字面主体与刑期条件并行计算五项制度触发状态，不隐藏条文间主体与刑期口径差异。"
     scopeNote := "第37条未将恶势力组织首要分子写入强制开庭通知主体，与第36条形成双向主体不对称，属待法学复核的解释/衔接空白。" },
   fun tier sent =>
     let isHeavy := decide (sent ∈ heavySentenceKinds.expected)
     let art34MandatoryConfiscation := decide (tier = .mafiaOrganizerOrLeader)
     let art35CrossProvince := decide (tier ∈ art35CoreSubjectTiers.expected) && isHeavy
     let art36CommutationReview := decide (tier ∈ art35CoreSubjectTiers.expected) && isHeavy
     let art36ParoleReview := decide (tier ∈ art35CoreSubjectTiers.expected)
     let art37MandatoryNotice := decide (tier ∈ art34MafiaSubjectTiers.expected)
     (art34MandatoryConfiscation, art35CrossProvince, art36CommutationReview,
      art36ParoleReview, art37MandatoryNotice)⟩

/-- 第38条：减刑假释须充分考虑财产性判项履行与配合涉案财产处置。 -/
@[legal_model] def propertyFulfillmentInCommutationParole :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 38, "1"⟩,
        "执行机关提出减刑、假释建议以及人民法院审理减刑、假释案件，应当充分考虑罪犯履行生效裁判中财产性判项、配合处置涉案财产等情况。"⟩
     methods := [.literal]
     conclusion := "执行机关提请及法院审理减刑、假释案件时，须同时充分考虑罪犯履行生效裁判财产性判项与配合处置涉案财产情况。"
     scopeNote := "属于法定必考因素，不单独构成绝对禁止减刑假释。"
     externalFacts := ["处于减刑或假释提请/审理程序、充分考虑履行财产性判项情况、充分考虑配合处置涉案财产情况。"] },
   fun inProceeding consideredJudgmentFulfillment consideredAssetCoop =>
     inScope inProceeding (consideredJudgmentFulfillment.and consideredAssetCoop)⟩

@[legal_model] def art37MandatoryHearingNotice : LegalModel (OffenderTier → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 37, "1"⟩,
        "人民法院审理黑社会性质组织犯罪罪犯的减刑、假释案件，应当通知人民检察院、执行机关参加审理，并通知被报请减刑、假释的罪犯参加，听取其意见。"⟩
     methods := [.literal]
     conclusion := "第37条强制通知人民检察院、执行机关及罪犯参加审理并听取意见，主体字面限黑社会性质组织犯罪罪犯。"
     scopeNote := "未涵盖恶势力组织首要分子，与第36条主体分层对照见下项定理。" },
   fun tier => decide (tier ∈ art34MafiaSubjectTiers.expected)⟩

theorem art34_mandatory_confiscation_iff (t : OffenderTier) (s : HeavySentenceKind) :
    (postConvictionExecutionMatrix.expected t s).1 = true ↔ t = .mafiaOrganizerOrLeader := by
  cases t <;> cases s <;> decide

theorem art35_cross_province_execution_iff (t : OffenderTier) (s : HeavySentenceKind) :
    (postConvictionExecutionMatrix.expected t s).2.1 = true ↔
      (t = .mafiaOrganizerOrLeader ∨ t = .evilForceRingleader) ∧ s ≠ .fixedTermUnder10Years := by
  cases t <;> cases s <;> decide

/-- 第36条内部刑期门槛差异定理：
被判处不满十年有期徒刑的黑社会性质组织组织者/领导者或恶势力组织首要分子，
不触发第36条第1款减刑省级复核，但仍触发第36条第2款假释省级复核。 -/
theorem art36_parole_broader_than_commutation (t : OffenderTier)
    (ht : t = .mafiaOrganizerOrLeader ∨ t = .evilForceRingleader) :
    (postConvictionExecutionMatrix.expected t .fixedTermUnder10Years).2.2.1 = false ∧
    (postConvictionExecutionMatrix.expected t .fixedTermUnder10Years).2.2.2.1 = true := by
  rcases ht with rfl | rfl <;> decide

/-- 第36条 × 第37条双向主体不对称定理：
1. 恶势力组织首要分子（十年以上重刑）触发第35条第2款跨省执行及第36条减刑/假释省级复核，却不触发第37条强制开庭通知；
2. 黑社会性质组织普通成员不触发第36条减刑/假释省级复核，却触发第37条强制开庭通知。 -/
theorem art36_art37_double_subject_asymmetry :
    let evilHeavy := postConvictionExecutionMatrix.expected .evilForceRingleader .fixedTerm10YearsOrMore
    let mafiaMemHeavy := postConvictionExecutionMatrix.expected .mafiaOtherMember .fixedTerm10YearsOrMore
    evilHeavy.2.1 = true ∧ evilHeavy.2.2.1 = true ∧ evilHeavy.2.2.2.1 = true ∧
    art37MandatoryHearingNotice.expected .evilForceRingleader = false ∧
    mafiaMemHeavy.2.2.1 = false ∧ mafiaMemHeavy.2.2.2.1 = false ∧
    art37MandatoryHearingNotice.expected .mafiaOtherMember = true := by
  decide

theorem art38_consideration_iff (a b c : FactStatus) :
    propertyFulfillmentInCommutationParole.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp only [propertyFulfillmentInCommutationParole, inScope]
  cases a <;> simp [FactStatus.and_eq_established_iff]

/-! ## 三、第四章 涉案财产认定和处置（第39至48条未覆盖条款） -/

/-- 第39、40、42、44、48条：涉案财物取证冻结、全面财产调查、反洗钱协查、甄别审理判决与洗钱掩隐查处。 -/
@[legal_model] structure AssetInvestigationAndTrialFact where
  probativeItemFound : FactStatus
  sealedOrSeizedLawfully : FactStatus
  financialAssetFreezePerCpl : FactStatus
  comprehensiveInvestigationNeeded : FactStatus
  amlQueryTimelyReplied : FactStatus
  screenedAndProposedBeforeProsecution : FactStatus
  courtInvestigatedDebatedAndRuled : FactStatus
  launderingOrConcealmentFound : FactStatus
  investigatedLawfully : FactStatus

@[legal_model] def art39ProbativeSeizureAndFreeze : LegalModel (AssetInvestigationAndTrialFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 39, "1"⟩,
        "办理有组织犯罪案件中发现的可用以证明犯罪嫌疑人、被告人有罪或者无罪的各种财物、文件，应当依法查封、扣押。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 39, "2"⟩,
        "公安机关、人民检察院、人民法院可以依照《中华人民共和国刑事诉讼法》的规定查询、冻结犯罪嫌疑人、被告人的存款、汇款、债券、股票、基金份额等财产。有关单位和个人应当配合。"⟩,
        .relatedProvision, "第39条第2款三机关依刑诉法查询冻结金融资产及有关单位个人配合义务。"⟩]
     conclusion := "发现可用以证明有罪或无罪的财物文件须依法查封扣押，金融资产依刑诉法查询冻结。"
     scopeNote := "既包括有罪证据，也包括无罪证据。"
     externalFacts := ["发现证明有罪或无罪财物文件、依法查封扣押、金融资产依刑诉法冻结事实。"] },
   fun f => inScope f.probativeItemFound (f.sealedOrSeizedLawfully.and f.financialAssetFreezePerCpl)⟩

@[legal_model] def art40ComprehensiveAssetProbe : LegalModel (AssetInvestigationAndTrialFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 40, "1"⟩,
        "公安机关、人民检察院、人民法院根据办理有组织犯罪案件的需要，可以全面调查涉嫌有组织犯罪的组织及其成员的财产状况。"⟩
     methods := [.literal]
     conclusion := "公检法三机关可根据办案需要全面调查涉嫌有组织犯罪的组织及其成员的财产状况。"
     scopeNote := "仅核对全面调查授权前提。"
     externalFacts := ["办理有组织犯罪案件全面调查需要事实。"] },
   fun f => f.comprehensiveInvestigationNeeded⟩

@[legal_model] def art42AmlCooperationQuery : LegalModel (AssetInvestigationAndTrialFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 42, "1"⟩,
        "公安机关可以向反洗钱行政主管部门查询与有组织犯罪相关的信息数据，提请协查与有组织犯罪相关的可疑交易活动，反洗钱行政主管部门应当予以配合并及时回复。"⟩
     methods := [.literal]
     conclusion := "公安机关查询反洗钱信息数据及提请协查可疑交易的，反洗钱行政主管部门须配合并及时回复。"
     scopeNote := "提请主体为公安机关。"
     externalFacts := ["反洗钱行政主管部门配合并及时回复事实。"] },
   fun f => f.amlQueryTimelyReplied⟩

@[legal_model] def art44AssetScreeningAndCourtHearing : LegalModel (AssetInvestigationAndTrialFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 44, "2"⟩,
        "在审理有组织犯罪案件过程中，应当对与涉案财产的性质、权属有关的事实、证据进行法庭调查、辩论。人民法院应当依法作出判决，对涉案财产作出处理。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 44, "1"⟩,
        "公安机关、人民检察院应当对涉案财产审查甄别。在移送审查起诉、提起公诉时，应当对涉案财产提出处理意见。"⟩,
        .relatedProvision, "第44条第1款审前审查甄别与处理意见义务。"⟩]
     conclusion := "涉案财产须经审前审查甄别并提出处理意见，并在庭审中就性质权属事实证据进行法庭调查辩论后依法判决处理。"
     scopeNote := "未经法庭调查辩论不得径行在判决中剥夺争议财产权属。"
     externalFacts := ["审前审查甄别及处理意见、庭审法庭调查辩论及依法判决事实。"] },
   fun f => f.screenedAndProposedBeforeProsecution.and f.courtInvestigatedDebatedAndRuled⟩

@[legal_model] def art48LaunderingConcealmentProbe : LegalModel (AssetInvestigationAndTrialFact → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 48, "1"⟩,
        "监察机关、公安机关、人民检察院发现与有组织犯罪相关的洗钱以及掩饰、隐瞒犯罪所得、犯罪所得收益等犯罪的，应当依法查处。"⟩
     methods := [.literal]
     conclusion := "监察机关、公安机关、人民检察院发现关联洗钱或掩饰隐瞒犯罪所得及其收益犯罪的，应当依法查处。"
     scopeNote := "未核实发现关联犯罪事实时返回未决。"
     externalFacts := ["发现关联洗钱或掩饰隐瞒犯罪所得犯罪、依法查处事实。"] },
   fun f => inScope f.launderingOrConcealmentFound f.investigatedLawfully⟩

/-- 第41条：无关财物禁止查扣冻、经查明确实与案无关须三日以内解除退还（精确公历日）及保留必需生活费用物品。 -/
@[legal_model] def art41UnrelatedReleaseAndLivingReserve :
    LegalModel (FactStatus → Ymd → Ymd → FactStatus → FactStatus × TimeOutcome Ymd × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 41, "1"⟩,
        "查封、扣押、冻结、处置涉案财物，应当严格依照法定条件和程序进行，依法保护公民和组织的合法财产权益，严格区分违法所得与合法财产、本人财产与其家属的财产，减少对企业正常经营活动的不利影响。不得查封、扣押、冻结与案件无关的财物。经查明确实与案件无关的财物，应当在三日以内解除查封、扣押、冻结，予以退还。对被害人的合法财产，应当及时返还。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 41, "2"⟩,
        "查封、扣押、冻结涉案财物，应当为犯罪嫌疑人、被告人及其扶养的家属保留必需的生活费用和物品。"⟩,
        .relatedProvision, "第41条第2款强制保留必需生活费用和物品义务。"⟩]
     conclusion := "经查明确实与案件无关的财物，自查明之日起 3 日以内（精确公历日 `PeriodSpec.days 3`）必须解除查封扣押冻结并退还；同时须为犯罪嫌疑人、被告人及其扶养的家属保留必需生活费用和物品。"
     scopeNote := "日期非法时返回未决（fail-closed）；三日以内包含第 3 日当日。"
     externalFacts := ["经查明确实与案件无关、查明日期、实际解除退还日期、是否已保留必需生活费用和物品。"] },
   fun verifiedUnrelated verifiedDate actualReleaseDate livingReserved =>
     let deadline := computePeriodEnd verifiedDate (.days 3) .excludeStartDay .noRollover (fun _ => .workday)
     let timelyRelease := match deadline with
       | .unknown _ => .undetermined
       | .determined dl =>
         if !actualReleaseDate.valid then .undetermined
         else inScope verifiedUnrelated (.ofBool (Ymd.le verifiedDate actualReleaseDate && Ymd.le actualReleaseDate dl))
     (timelyRelease, deadline, livingReserved)⟩

theorem art41_three_day_release_calendar :
    (art41UnrelatedReleaseAndLivingReserve.expected .established ⟨2024, 2, 28⟩ ⟨2024, 3, 2⟩ .established) =
      (.established, .determined ⟨2024, 3, 2⟩, .established) ∧
    (art41UnrelatedReleaseAndLivingReserve.expected .established ⟨2024, 2, 28⟩ ⟨2024, 3, 3⟩ .established).1 =
      .negated ∧
    (art41UnrelatedReleaseAndLivingReserve.expected .established ⟨2025, 2, 28⟩ ⟨2025, 3, 3⟩ .established) =
      (.established, .determined ⟨2025, 3, 3⟩, .established) := by
  decide

/-- 第43条：先行出售、变现、变卖、拍卖的三类法定财产情形。 -/
@[legal_model, legal_non_action] inductive AdvanceDisposalAssetKind where
  | perishableOrUnsuitableToStore
  | expiringNegotiableInstrument
  | securitiesAndFunds
  deriving DecidableEq

@[legal_model] def advanceDisposalAssetKinds : LegalModel (List AdvanceDisposalAssetKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 43, "1"⟩,
        "对下列财产，经县级以上公安机关、人民检察院或者人民法院主要负责人批准，可以依法先行出售、变现或者变卖、拍卖，所得价款由扣押、冻结机关保管，并及时告知犯罪嫌疑人、被告人或者其近亲属：\n（一）易损毁、灭失、变质等不宜长期保存的物品；\n（二）有效期即将届满的汇票、本票、支票等；\n（三）债券、股票、基金份额等财产，经权利人申请，出售不损害国家利益、被害人利益，不影响诉讼正常进行的。"⟩
     methods := [.literal]
     conclusion := "第43条列明三类可先行变现财产；其中第（三）项债券、股票、基金份额须额外满足权利人申请、不损害国家及被害人利益、不影响诉讼正常进行三项限制。"
     scopeNote := "批准主体须为县级以上公安机关、人民检察院或人民法院“主要负责人”，且须由扣押冻结机关保管价款并及时告知。" },
   [.perishableOrUnsuitableToStore, .expiringNegotiableInstrument, .securitiesAndFunds]⟩

@[legal_model] def advanceDisposalAssetKindsMapping :
    LegalModel.EnumerationMapping advanceDisposalAssetKinds :=
  { entries := [
      ("易损毁、灭失、变质等不宜长期保存的物品", [.perishableOrUnsuitableToStore]),
      ("有效期即将届满的汇票、本票、支票等", [.expiringNegotiableInstrument]),
      ("债券、股票、基金份额等财产", [.securitiesAndFunds])] }

@[legal_model] structure AdvanceDisposalFact where
  kind : AdvanceDisposalAssetKind
  countyOrAboveChiefApproved : FactStatus
  proceedsHeldBySeizingOrgan : FactStatus
  suspectOrRelativeNotified : FactStatus
  rightHolderApplied : FactStatus
  noHarmToStateOrVictim : FactStatus
  noLitigationImpact : FactStatus

@[legal_model] def art43AdvanceDisposalValid : LegalModel (AdvanceDisposalFact → FactStatus) :=
  ⟨{ source := advanceDisposalAssetKinds.reading.source
     methods := [.literal]
     conclusion := "三类财产均须县级以上公检法主要负责人批准、价款由扣押冻结机关保管并及时告知；第（三）项债券股票基金份额还必须叠加权利人申请、无损国家被害人利益、不影响诉讼三要件。"
     scopeNote := "未经权利人申请直接先行抛售股票、债券、基金份额违反第43条第（三）项。"
     externalFacts := ["财产类别、主要负责人批准、价款保管、及时告知、权利人申请、是否损害国家或被害人利益、是否影响诉讼。"] },
   fun f =>
     let common := FactStatus.all [
       .ofBool (decide (f.kind ∈ advanceDisposalAssetKinds.expected)),
       f.countyOrAboveChiefApproved, f.proceedsHeldBySeizingOrgan, f.suspectOrRelativeNotified]
     match f.kind with
     | .perishableOrUnsuitableToStore | .expiringNegotiableInstrument => common
     | .securitiesAndFunds =>
       FactStatus.all [common, f.rightHolderApplied, f.noHarmToStateOrVictim, f.noLitigationImpact]⟩

theorem art43_securities_require_rightholder_application (f : AdvanceDisposalFact)
    (hk : f.kind = .securitiesAndFunds) (hNoApp : f.rightHolderApplied = .negated) :
    art43AdvanceDisposalValid.expected f = .negated := by
  have hdrop (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  have hdropL (x : FactStatus) : FactStatus.negated.and x = .negated := by cases x <;> rfl
  simp only [art43AdvanceDisposalValid, hk, hNoApp, FactStatus.all, hdropL, hdrop]

/-- 第45条第1–2款与第46条：追缴没收退赔、混合财产等值追缴精确整数“分”界限及三类扩大追缴没收。 -/
@[legal_model, legal_non_action] inductive Art46ExtendedAssetKind where
  | providedToSupportCrime
  | familyAssetActuallyUsedPart
  | gainsDerivedFromOrganizedCrime
  deriving DecidableEq

@[legal_model] def art46ExtendedAssetKinds : LegalModel (List Art46ExtendedAssetKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 46, "1"⟩,
        "涉案财产符合下列情形之一的，应当依法予以追缴、没收：\n（一）为支持或者资助有组织犯罪活动而提供给有组织犯罪组织及其成员的财产；\n（二）有组织犯罪组织成员的家庭财产中实际用于支持有组织犯罪活动的部分；\n（三）利用有组织犯罪组织及其成员的违法犯罪活动获得的财产及其孳息、收益。"⟩
     methods := [.literal]
     conclusion := "第46条三项扩大追缴没收适用于全部有组织犯罪组织（含黑社会性质组织与恶势力组织），其中第（二）项对家庭财产严格限定为“实际用于支持有组织犯罪活动的部分”。"
     scopeNote := "不得以第46条第（二）项没收家庭财产中未实际用于支持有组织犯罪的合法份额。" },
   [.providedToSupportCrime, .familyAssetActuallyUsedPart, .gainsDerivedFromOrganizedCrime]⟩

@[legal_model] def art46ExtendedAssetKindsMapping :
    LegalModel.EnumerationMapping art46ExtendedAssetKinds :=
  { entries := [
      ("为支持或者资助有组织犯罪活动而提供给有组织犯罪组织及其成员的财产", [.providedToSupportCrime]),
      ("有组织犯罪组织成员的家庭财产中实际用于支持有组织犯罪活动的部分", [.familyAssetActuallyUsedPart]),
      ("利用有组织犯罪组织及其成员的违法犯罪活动获得的财产及其孳息、收益", [.gainsDerivedFromOrganizedCrime])] }

/-- 第45条第1–2款等值追缴与混合财产精确整数分计算：
当应追缴没收数额 `unlawfulFen` 与合法财产混合且不可分割形成总额 `totalMixedFen` 时，
若 `unlawfulFen ≤ totalMixedFen`，可追缴没收混合财产中的等值部分恰为 `unlawfulFen`，合法保留部分为 `totalMixedFen - unlawfulFen`；
若账面申报 `unlawfulFen > totalMixedFen`（矛盾数据），fail-closed 返回 `none`。 -/
@[legal_model] def commingledEquivalentConfiscationFen :
    LegalModel (FactStatus → Nat → Nat → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 45, "2"⟩,
        "依法应当追缴、没收的涉案财产无法找到、灭失或者与其他合法财产混合且不可分割的，可以追缴、没收其他等值财产或者混合财产中的等值部分。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_08_003", "2021-12-24", 45, "1"⟩,
        "有组织犯罪组织及其成员违法所得的一切财物及其孳息、收益，违禁品和供犯罪所用的本人财物，应当依法予以追缴、没收或者责令退赔。"⟩,
        .relatedProvision, "第45条第1款确立违法所得及孳息收益、违禁品、犯罪工具的追缴没收退赔基础范围。"⟩]
     conclusion := "混合财产中可追缴没收的等值部分严格等于原应追缴数额，剩余合法份额全额保留；若申报应追缴数额大于混合总额，输入矛盾则 fail-closed 返回 none。"
     scopeNote := "所有金额以精确整数“分”计，杜绝比例折算浮点误差。"
     externalFacts := ["依法应追缴没收且与合法财产不可分割混合、应追缴违法数额（分）、混合财产总额（分）。"] },
   fun inseparablyMixed unlawfulFen totalMixedFen =>
     if inseparablyMixed = .established ∧ unlawfulFen ≤ totalMixedFen then
       some (unlawfulFen, totalMixedFen - unlawfulFen)
     else none⟩

/-- 第46条三类扩大没收数额上限校验：对各类法定涉案财产，拟追缴没收数额 `proposedFen` 不得超过法定可追缴上限 `eligibleFen`
（其中第（二）项 `eligibleFen` 仅限家庭财产中实际用于支持有组织犯罪活动的部分）。 -/
@[legal_model] def art46FamilyPropertyConfiscableValid :
    LegalModel (Art46ExtendedAssetKind → Nat → Nat → FactStatus) :=
  ⟨{ source := art46ExtendedAssetKinds.reading.source
     methods := [.literal]
     conclusion := "第46条第（二）项仅允许对家庭财产中实际用于支持有组织犯罪活动的部分（proposedFen ≤ eligibleFen）予以追缴没收；超出部分不合法。"
     scopeNote := "第（一）（三）项按对应涉案全额核定，此处参数 `eligibleFen` 在第（一）（三）项表示对应法定涉案全额，在第（二）项表示家庭财产中实际用于支持有组织犯罪活动的部分。"
     externalFacts := ["财产类别、法定涉案/实际用于支持犯罪的数额（分）、拟追缴没收数额（分）。"] },
   fun kind eligibleFen proposedFen =>
     inScope (.ofBool (decide (kind ∈ art46ExtendedAssetKinds.expected)))
       (.ofBool (decide (proposedFen ≤ eligibleFen)))⟩

/-- 第45条第2款混合财产等值追缴守恒定理：追缴份额与保留合法份额之和恒等于混合总额；输入矛盾（`unlawfulFen > totalMixedFen`）恒返回 `none`。 -/
theorem art45_commingled_fen_conservation (u t : Nat) (h : u ≤ t) :
    commingledEquivalentConfiscationFen.expected .established u t = some (u, t - u) ∧
    u + (t - u) = t ∧
    commingledEquivalentConfiscationFen.expected .established (t + 1) t = none := by
  refine ⟨?_, by omega, ?_⟩
  · simp [commingledEquivalentConfiscationFen, h]
  · simp [commingledEquivalentConfiscationFen]

/-- 第46条第（二）项家庭财产限额定理：可追缴家庭财产数额以实际用于支持犯罪部分 `eligibleFen` 为硬上限。 -/
theorem art46_family_property_cap (u : Nat) :
    art46FamilyPropertyConfiscableValid.expected .familyAssetActuallyUsedPart u u = .established ∧
    art46FamilyPropertyConfiscableValid.expected .familyAssetActuallyUsedPart u (u + 1) = .negated := by
  have hgt : ¬ (u + 1 ≤ u) := by omega
  constructor
  · simp [art46FamilyPropertyConfiscableValid, art46ExtendedAssetKinds, inScope, FactStatus.ofBool]
  · simp [art46FamilyPropertyConfiscableValid, art46ExtendedAssetKinds, inScope, FactStatus.ofBool, hgt]

/-- 第47条：逃匿通缉一年自然年（`TimePeriod.PeriodSpec.years 1`）或死亡违法所得没收程序。 -/
@[legal_model, legal_non_action] inductive Art47OrganizationScope where
  | mafiaTypeOrganization
  | evilForceOrganization
  deriving DecidableEq

@[legal_model] def art47OrganizationScopes : LegalModel (List Art47OrganizationScope) :=
  ⟨{ source := ⟨⟨.registered "cn_08_003", "2021-12-24", 47, "1"⟩,
        "黑社会性质组织犯罪案件的犯罪嫌疑人、被告人逃匿，在通缉一年后不能到案，或者犯罪嫌疑人、被告人死亡，依照《中华人民共和国刑法》规定应当追缴其违法所得及其他涉案财产的，依照《中华人民共和国刑事诉讼法》有关犯罪嫌疑人、被告人逃匿、死亡案件违法所得的没收程序的规定办理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_08_003", "2021-12-24", 2, "2"⟩,
         "本法所称恶势力组织，是指经常纠集在一起，以暴力、威胁或者其他手段，在一定区域或者行业领域内多次实施违法犯罪活动，为非作恶，欺压群众，扰乱社会秩序、经济秩序，造成较为恶劣的社会影响，但尚未形成黑社会性质组织的犯罪组织。"⟩,
         .relatedProvision, "第2条第2款界定恶势力组织，用于与第47条主体范围对照。"⟩,
       ⟨art46ExtendedAssetKinds.reading.source, .relatedProvision,
        "对比第45、46条涵盖全部有组织犯罪组织（含恶势力组织），第47条仅列明黑社会性质组织犯罪案件。"⟩]
     conclusion := "第47条将逃匿通缉一年不到案或死亡违法所得特别没收程序限定于黑社会性质组织犯罪案件，不含恶势力组织犯罪案件。"
     scopeNote := "与《公安机关反有组织犯罪工作规定》第51条口径一致；对比第45、46条整体适用范围，该差异属立法有意分层抑或待衔接空白留交法学复核。" },
   [.mafiaTypeOrganization, .evilForceOrganization]⟩

@[legal_model] def art47OrganizationScopesMapping :
    LegalModel.EnumerationMapping art47OrganizationScopes :=
  { entries := [
      ("黑社会性质组织犯罪案件", [.mafiaTypeOrganization]),
      ("恶势力组织", [.evilForceOrganization])] }

@[legal_model] def art47FugitiveConfiscation :
    LegalModel (Art47OrganizationScope → FactStatus → Ymd → Ymd → FactStatus → FactStatus →
      FactStatus × TimeOutcome Ymd) :=
  ⟨{ source := art47OrganizationScopes.reading.source
     methods := [.literal]
     conclusion := "仅限黑社会性质组织犯罪案件：犯罪嫌疑人、被告人死亡，或逃匿且依刑诉法期间计算规则（不计发布通缉当日，`.excludeStartDay`）满 1 个自然年（`PeriodSpec.years 1`，含闰年 366 日与闰日收束至 2 月 28 日）的次日起仍不能到案（`due.lt checkDate`），且依刑法应追缴违法所得及其他涉案财产时，适用特别没收程序。"
     scopeNote := "严格使用 `CnLaw.Kernel.TimePeriod` 自然年计算，杜绝硬编码 365 日近似；按《刑事诉讼法》第105条第2款「期间开始的时和日不算在期间以内」，`computePeriodEnd wantedDate (.years 1) .excludeStartDay .noRollover` 返回 1 年期间的最后一日 `due`（当日 24 时止仍属 1 年期间内），故「在通缉一年后不能到案」以严格晚于届满日 `due.lt checkDate` 判定（不含法定节假日顺延）；恶势力组织案件在第47条下返回否定。"
     externalFacts := ["组织类型、是否逃匿、通缉日期、当前审查日期、是否已死亡、依刑法应当追缴涉案财产。"] },
   fun org escaped wantedDate checkDate deceased shouldRecoverUnderCl =>
     let oneYearDate := computePeriodEnd wantedDate (.years 1) .excludeStartDay .noRollover (fun _ => .workday)
     let fugitiveMet := match oneYearDate with
       | .unknown _ => .undetermined
       | .determined due =>
         if !checkDate.valid then .undetermined
         else escaped.and (.ofBool (due.lt checkDate))
     let eligible := match org with
       | .evilForceOrganization => .negated
       | .mafiaTypeOrganization => shouldRecoverUnderCl.and (deceased.or fugitiveMet)
     (eligible, oneYearDate)⟩

/-- 第47条精确自然年闰年定理与恶势力组织排除不对称定理：
1. 按不计起算日（`.excludeStartDay`）计算 1 个自然年：闰日 2024-02-29 发布通缉，1 年期间末日为 2025-02-28（当日仍在 1 年期间内，未触发；次日 2025-03-01 满一年后触发）；2024-01-01 发布通缉，跨 2024 闰年 1 年期间末日为 2025-01-01（共 366 日，当日仍在 1 年期间内，未触发；次日 2025-01-02 满一年后触发）；
2. 恶势力组织案件即便逃匿满一年后（2025-01-02）或死亡，仍被第47条字面排除。 -/
theorem art47_exact_calendar_year_and_evil_force_asymmetry :
    (art47FugitiveConfiscation.expected .mafiaTypeOrganization .established ⟨2024, 2, 29⟩ ⟨2025, 2, 28⟩ .negated .established) =
      (.negated, .determined ⟨2025, 2, 28⟩) ∧
    (art47FugitiveConfiscation.expected .mafiaTypeOrganization .established ⟨2024, 2, 29⟩ ⟨2025, 3, 1⟩ .negated .established) =
      (.established, .determined ⟨2025, 2, 28⟩) ∧
    (art47FugitiveConfiscation.expected .mafiaTypeOrganization .established ⟨2024, 1, 1⟩ ⟨2025, 1, 1⟩ .negated .established) =
      (.negated, .determined ⟨2025, 1, 1⟩) ∧
    (art47FugitiveConfiscation.expected .mafiaTypeOrganization .established ⟨2024, 1, 1⟩ ⟨2025, 1, 2⟩ .negated .established) =
      (.established, .determined ⟨2025, 1, 1⟩) ∧
    (art47FugitiveConfiscation.expected .evilForceOrganization .established ⟨2024, 1, 1⟩ ⟨2025, 1, 2⟩ .negated .established).1 =
      .negated ∧
    (art47FugitiveConfiscation.expected .evilForceOrganization .negated ⟨2024, 1, 1⟩ ⟨2025, 1, 2⟩ .established .established).1 =
      .negated := by
  decide

/-- 第47条双分量全称等式：对任意组织类型、逃匿与死亡状态、通缉与审查日期及刑法追缴要件，锁定恶势力组织恒否定、黑社会性质组织精确特别没收条件及一年自然年届满日。 -/
theorem art47_fugitive_confiscation_eq (org : Art47OrganizationScope)
    (escaped : FactStatus) (wantedDate checkDate : Ymd) (deceased shouldRecoverUnderCl : FactStatus) :
    let oneYearDate := computePeriodEnd wantedDate (.years 1) .excludeStartDay .noRollover (fun _ => .workday)
    let fugitiveMet := match oneYearDate with
      | .unknown _ => .undetermined
      | .determined due =>
        if !checkDate.valid then .undetermined
        else escaped.and (.ofBool (due.lt checkDate))
    art47FugitiveConfiscation.expected org escaped wantedDate checkDate deceased shouldRecoverUnderCl =
      ((match org with
        | .evilForceOrganization => .negated
        | .mafiaTypeOrganization => shouldRecoverUnderCl.and (deceased.or fugitiveMet)),
       oneYearDate) := rfl

theorem art39_probative_seizure_iff (f : AssetInvestigationAndTrialFact) :
    art39ProbativeSeizureAndFreeze.expected f = .established ↔
      f.probativeItemFound = .established ∧ f.sealedOrSeizedLawfully = .established ∧
      f.financialAssetFreezePerCpl = .established := by
  simp only [art39ProbativeSeizureAndFreeze, inScope]
  cases f.probativeItemFound <;> simp [FactStatus.and_eq_established_iff]

theorem art40_asset_probe_iff (f : AssetInvestigationAndTrialFact) :
    art40ComprehensiveAssetProbe.expected f = f.comprehensiveInvestigationNeeded := rfl

theorem art42_aml_query_iff (f : AssetInvestigationAndTrialFact) :
    art42AmlCooperationQuery.expected f = f.amlQueryTimelyReplied := rfl

theorem art44_asset_hearing_iff (f : AssetInvestigationAndTrialFact) :
    art44AssetScreeningAndCourtHearing.expected f = .established ↔
      f.screenedAndProposedBeforeProsecution = .established ∧
      f.courtInvestigatedDebatedAndRuled = .established := by
  simp [art44AssetScreeningAndCourtHearing, FactStatus.and_eq_established_iff]

theorem art48_laundering_probe_iff (f : AssetInvestigationAndTrialFact) :
    art48LaunderingConcealmentProbe.expected f = .established ↔
      f.launderingOrConcealmentFound = .established ∧ f.investigatedLawfully = .established := by
  simp only [art48LaunderingConcealmentProbe, inScope]
  cases f.launderingOrConcealmentFound <;> simp

-- 回归检验：核对第22至48条全部27个主法源定位无错位
example :
    [caseHandlingPolicy.reading.source, softViolenceCrimeMeans.reading.source,
     art24ClueMechanism.reading.source, art25OtherOrganClueTransfer.reading.source,
     art26ClueInquiryTruthfulDuty.reading.source, art27p1PropertyInfoQuery.reading.source,
     art28CriminalFiling.reading.source, art29ExitRestriction.reading.source,
     custodyModes.reading.source, art31SpecialInvestigation.reading.source,
     art32CaseSeverance.reading.source, cooperationLeniencyGrounds.reading.source,
     art34MafiaSubjectTiers.reading.source, art35CoreSubjectTiers.reading.source,
     postConvictionExecutionMatrix.reading.source, art37MandatoryHearingNotice.reading.source,
     propertyFulfillmentInCommutationParole.reading.source,
     art39ProbativeSeizureAndFreeze.reading.source, art40ComprehensiveAssetProbe.reading.source,
     art41UnrelatedReleaseAndLivingReserve.reading.source, art42AmlCooperationQuery.reading.source,
     advanceDisposalAssetKinds.reading.source, art44AssetScreeningAndCourtHearing.reading.source,
     commingledEquivalentConfiscationFen.reading.source, art46ExtendedAssetKinds.reading.source,
     art47OrganizationScopes.reading.source, art48LaunderingConcealmentProbe.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(22, "1"), (23, "2"), (24, "2"), (25, "1"), (26, "1"), (27, "1"), (28, "1"), (29, "1"),
     (30, "1"), (31, "1"), (32, "1"), (33, "1"), (34, "1"), (35, "2"), (36, "1"), (37, "1"),
     (38, "1"), (39, "1"), (40, "1"), (41, "1"), (42, "1"), (43, "1"), (44, "2"), (45, "2"),
     (46, "1"), (47, "1"), (48, "1")] := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art22_case_policy_tristate_iff (f : CasePolicyAndSoftViolenceFact) :
    (caseHandlingPolicy.expected f).1 = f.factBasedLawCriterion ∧
    ((caseHandlingPolicy.expected f).2.1 = .negated ↔
      f.isOrganizerLeaderOrCore = .established ∧
      f.strictProceduralControlAndPropertyPenalties = .negated) ∧
    (f.isOrganizerLeaderOrCore ≠ .established →
      (caseHandlingPolicy.expected f).2.1 = .undetermined) ∧
    (caseHandlingPolicy.expected f).2.2 = f.voluntaryTruthfulConfessionAndAcceptsPenalty := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · cases h : f.isOrganizerLeaderOrCore <;> simp [caseHandlingPolicy, inScope, h]
  · intro hne
    cases h : f.isOrganizerLeaderOrCore
    · exact absurd h hne
    · simp [caseHandlingPolicy, inScope, h]
    · simp [caseHandlingPolicy, inScope, h]

theorem art23p2_soft_violence_negated_iff (f : CasePolicyAndSoftViolenceFact) :
    softViolenceCrimeMeans.expected f = .negated ↔
      f.unlawfulBenefitOrInfluencePurpose = .negated ∨
      f.organizedHarassmentPesteringCrowd = .negated ∨
      f.psychologicalCoercionFormed = .negated ∨
      f.sufficientToRestrictOrEndangerOrDisrupt = .negated := by
  simp [softViolenceCrimeMeans, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art25_other_organ_transfer_negated_iff (f : InvestigationMeasureFact) :
    (art25OtherOrganClueTransfer.expected f = .negated ↔
      f.otherOrganFoundClueOrReport = .established ∧ f.transferredTimelyToPolice = .negated) ∧
    (f.otherOrganFoundClueOrReport ≠ .established →
      art25OtherOrganClueTransfer.expected f = .undetermined) := by
  constructor
  · cases h : f.otherOrganFoundClueOrReport <;> simp [art25OtherOrganClueTransfer, inScope, h]
  · intro hne
    cases h : f.otherOrganFoundClueOrReport
    · exact absurd h hne
    · simp [art25OtherOrganClueTransfer, inScope, h]
    · simp [art25OtherOrganClueTransfer, inScope, h]

theorem art26_clue_inquiry_truthful_negated_iff (f : InvestigationMeasureFact) :
    (art26ClueInquiryTruthfulDuty.expected f = .negated ↔
      f.policeVerifyingClue = .established ∧ f.truthfullyProvidedMaterials = .negated) ∧
    (f.policeVerifyingClue ≠ .established →
      art26ClueInquiryTruthfulDuty.expected f = .undetermined) := by
  constructor
  · cases h : f.policeVerifyingClue <;> simp [art26ClueInquiryTruthfulDuty, inScope, h]
  · intro hne
    cases h : f.policeVerifyingClue
    · exact absurd h hne
    · simp [art26ClueInquiryTruthfulDuty, inScope, h]
    · simp [art26ClueInquiryTruthfulDuty, inScope, h]

theorem art27p1_property_query_negated_iff (f : InvestigationMeasureFact) :
    (art27p1PropertyInfoQuery.expected f = .negated ↔
      f.policeVerifyingClue = .established ∧ f.countyOrAbovePoliceChiefApproved = .negated) ∧
    (f.policeVerifyingClue ≠ .established →
      art27p1PropertyInfoQuery.expected f = .undetermined) := by
  constructor
  · cases h : f.policeVerifyingClue <;> simp [art27p1PropertyInfoQuery, inScope, h]
  · intro hne
    cases h : f.policeVerifyingClue
    · exact absurd h hne
    · simp [art27p1PropertyInfoQuery, inScope, h]
    · simp [art27p1PropertyInfoQuery, inScope, h]

theorem art28_criminal_filing_negated_iff (f : InvestigationMeasureFact) :
    (art28CriminalFiling.expected f = .negated ↔
      f.crimeFactOrSuspectFound = .established ∧ f.filedPerCpl = .negated) ∧
    (f.crimeFactOrSuspectFound ≠ .established →
      art28CriminalFiling.expected f = .undetermined) := by
  constructor
  · cases h : f.crimeFactOrSuspectFound <;> simp [art28CriminalFiling, inScope, h]
  · intro hne
    cases h : f.crimeFactOrSuspectFound
    · exact absurd h hne
    · simp [art28CriminalFiling, inScope, h]
    · simp [art28CriminalFiling, inScope, h]

theorem art30_remote_custody_notice_tristate_iff (f : InvestigationMeasureFact) (mode : CustodyMode) :
    (art30RemoteCustodyNotice.expected f mode = .established ↔
      mode ≠ .remoteCustody ∨
      (f.remoteCustodyTaken = .established ∧ f.familyAndDefenderNotified = .established)) ∧
    (art30RemoteCustodyNotice.expected f mode = .negated ↔
      mode = .remoteCustody ∧
      f.remoteCustodyTaken = .established ∧ f.familyAndDefenderNotified = .negated) := by
  constructor
  · cases mode <;> cases h : f.remoteCustodyTaken <;>
      simp [art30RemoteCustodyNotice, inScope, h]
  · cases mode <;> cases h : f.remoteCustodyTaken <;>
      simp [art30RemoteCustodyNotice, inScope, h]

theorem art31_special_investigation_negated_iff (f : InvestigationMeasureFact) :
    (art31SpecialInvestigation.expected f = .negated ↔
      f.filedPerCpl = .established ∧ f.postFilingTechReconPerCpl = .negated) ∧
    (f.filedPerCpl ≠ .established → art31SpecialInvestigation.expected f = .undetermined) := by
  constructor
  · cases h : f.filedPerCpl <;> simp [art31SpecialInvestigation, inScope, h]
  · intro hne
    cases h : f.filedPerCpl
    · exact absurd h hne
    · simp [art31SpecialInvestigation, inScope, h]
    · simp [art31SpecialInvestigation, inScope, h]

theorem art32_case_severance_negated_iff (a b : FactStatus) :
    art32CaseSeverance.expected a b = .negated ↔ a = .negated ∨ b = .negated := by
  simp [art32CaseSeverance, FactStatus.and_eq_negated_iff]

theorem art33_cooperation_leniency_tristate_iff (ac gm : FactStatus) (g : CooperationLeniencyGround)
    (il sr np : FactStatus) :
    ((art33CooperationLeniency.expected ac gm g il sr np).1 = .established ↔
      ac = .established ∧ gm = .established ∧ (il = .negated ∨ sr = .established)) ∧
    ((art33CooperationLeniency.expected ac gm g il sr np).1 = .negated ↔
      ac = .negated ∨ gm = .negated ∨ (il = .established ∧ sr = .negated)) ∧
    (art33CooperationLeniency.expected ac gm g il sr np).2 = np := by
  have hg : FactStatus.ofBool (decide (g ∈ cooperationLeniencyGrounds.expected)) = .established := by
    cases g <;> decide
  refine ⟨?_, ?_, rfl⟩
  · simp [art33CooperationLeniency, hg, FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]
  · simp [art33CooperationLeniency, hg, FactStatus.all, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art38_consideration_negated_iff (a b c : FactStatus) :
    (propertyFulfillmentInCommutationParole.expected a b c = .negated ↔
      a = .established ∧ (b = .negated ∨ c = .negated)) ∧
    (a ≠ .established → propertyFulfillmentInCommutationParole.expected a b c = .undetermined) := by
  constructor
  · cases a <;> simp [propertyFulfillmentInCommutationParole, inScope, FactStatus.and_eq_negated_iff]
  · intro hne
    cases a
    · exact absurd rfl hne
    · rfl
    · rfl

theorem art39_probative_seizure_negated_iff (f : AssetInvestigationAndTrialFact) :
    (art39ProbativeSeizureAndFreeze.expected f = .negated ↔
      f.probativeItemFound = .established ∧
      (f.sealedOrSeizedLawfully = .negated ∨ f.financialAssetFreezePerCpl = .negated)) ∧
    (f.probativeItemFound ≠ .established →
      art39ProbativeSeizureAndFreeze.expected f = .undetermined) := by
  constructor
  · cases h : f.probativeItemFound <;>
      simp [art39ProbativeSeizureAndFreeze, inScope, h, FactStatus.and_eq_negated_iff]
  · intro hne
    cases h : f.probativeItemFound
    · exact absurd h hne
    · simp [art39ProbativeSeizureAndFreeze, inScope, h]
    · simp [art39ProbativeSeizureAndFreeze, inScope, h]

theorem art41_unrelated_release_tristate_iff (vu : FactStatus) (vDate rDate dl : Ymd)
    (lr : FactStatus)
    (hdl : computePeriodEnd vDate (.days 3) .excludeStartDay .noRollover (fun _ => .workday) = .determined dl)
    (hrv : rDate.valid = true) :
    (vu ≠ .established → (art41UnrelatedReleaseAndLivingReserve.expected vu vDate rDate lr).1 = .undetermined) ∧
    ((art41UnrelatedReleaseAndLivingReserve.expected .established vDate rDate lr).1 = .established ↔
      Ymd.le vDate rDate = true ∧ Ymd.le rDate dl = true) ∧
    ((art41UnrelatedReleaseAndLivingReserve.expected .established vDate rDate lr).1 = .negated ↔
      Ymd.le vDate rDate = false ∨ Ymd.le rDate dl = false) ∧
    (art41UnrelatedReleaseAndLivingReserve.expected vu vDate rDate lr).2.2 = lr := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro hne
    cases vu
    · exact absurd rfl hne
    · simp [art41UnrelatedReleaseAndLivingReserve, hdl, hrv, inScope]
    · simp [art41UnrelatedReleaseAndLivingReserve, hdl, hrv, inScope]
  · simp [art41UnrelatedReleaseAndLivingReserve, hdl, hrv, inScope,
      FactStatus.ofBool_eq_established_iff]
  · cases hle : Ymd.le vDate rDate <;>
      simp [art41UnrelatedReleaseAndLivingReserve, hdl, hrv, hle, inScope,
        FactStatus.ofBool_eq_negated_iff]

theorem art43_advance_disposal_tristate_iff (f : AdvanceDisposalFact) :
    (art43AdvanceDisposalValid.expected f = .established ↔
      f.countyOrAboveChiefApproved = .established ∧
      f.proceedsHeldBySeizingOrgan = .established ∧
      f.suspectOrRelativeNotified = .established ∧
      (f.kind = .securitiesAndFunds →
        f.rightHolderApplied = .established ∧
        f.noHarmToStateOrVictim = .established ∧
        f.noLitigationImpact = .established)) ∧
    (art43AdvanceDisposalValid.expected f = .negated ↔
      f.countyOrAboveChiefApproved = .negated ∨
      f.proceedsHeldBySeizingOrgan = .negated ∨
      f.suspectOrRelativeNotified = .negated ∨
      (f.kind = .securitiesAndFunds ∧
        (f.rightHolderApplied = .negated ∨
         f.noHarmToStateOrVictim = .negated ∨
         f.noLitigationImpact = .negated))) := by
  constructor
  · cases hk : f.kind <;>
      simp [art43AdvanceDisposalValid, advanceDisposalAssetKinds, hk, FactStatus.all,
        FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff, and_assoc]
  · cases hk : f.kind <;>
      simp [art43AdvanceDisposalValid, advanceDisposalAssetKinds, hk, FactStatus.all,
        FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff, or_assoc]

theorem art44_asset_hearing_negated_iff (f : AssetInvestigationAndTrialFact) :
    art44AssetScreeningAndCourtHearing.expected f = .negated ↔
      f.screenedAndProposedBeforeProsecution = .negated ∨
      f.courtInvestigatedDebatedAndRuled = .negated := by
  simp [art44AssetScreeningAndCourtHearing, FactStatus.and_eq_negated_iff]

theorem art46_family_property_tristate_iff (kind : Art46ExtendedAssetKind)
    (eligibleFen proposedFen : Nat) :
    (art46FamilyPropertyConfiscableValid.expected kind eligibleFen proposedFen = .established ↔
      proposedFen ≤ eligibleFen) ∧
    (art46FamilyPropertyConfiscableValid.expected kind eligibleFen proposedFen = .negated ↔
      eligibleFen < proposedFen) := by
  have hk : FactStatus.ofBool (decide (kind ∈ art46ExtendedAssetKinds.expected)) = .established := by
    cases kind <;> decide
  constructor
  · simp [art46FamilyPropertyConfiscableValid, inScope, hk, FactStatus.ofBool_eq_established_iff]
  · simp [art46FamilyPropertyConfiscableValid, inScope, hk, FactStatus.ofBool_eq_negated_iff,
      Nat.not_le]

theorem art48_laundering_probe_negated_iff (f : AssetInvestigationAndTrialFact) :
    (art48LaunderingConcealmentProbe.expected f = .negated ↔
      f.launderingOrConcealmentFound = .established ∧ f.investigatedLawfully = .negated) ∧
    (f.launderingOrConcealmentFound ≠ .established →
      art48LaunderingConcealmentProbe.expected f = .undetermined) := by
  constructor
  · cases h : f.launderingOrConcealmentFound <;>
      simp [art48LaunderingConcealmentProbe, inScope, h]
  · intro hne
    cases h : f.launderingOrConcealmentFound
    · exact absurd h hne
    · simp [art48LaunderingConcealmentProbe, inScope, h]
    · simp [art48LaunderingConcealmentProbe, inScope, h]

end CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.OrganizedCrimeProcedureAndAssets
