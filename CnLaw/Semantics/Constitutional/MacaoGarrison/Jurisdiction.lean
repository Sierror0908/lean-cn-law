import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国澳门特别行政区驻军法》第五章：澳门驻军人员的司法管辖（第 20–27 条）

- **正式法名**：中华人民共和国澳门特别行政区驻军法（全国目录 `cn_02_034`）
- **版本与施行日期**：1999 年 6 月 28 日第九届全国人民代表大会常务委员会第十次会议通过，同日公布，自 `1999-12-20` 起施行（此后未修正）
- **已建模条款**：第 20 条（第 1–3 款）、第 21 条、第 22 条、第 23 条、第 24 条、第 25 条、第 26 条、第 27 条
- **阅读导航**：
  1. 第 20 条：刑事管辖划分、双方协商一致移交管辖、同案非驻军被告人的分离审判；
  2. 第 21 条：澳门特区执法人员依法拘捕涉嫌犯罪的驻军人员后的移交羁押与管辖衔接；
  3. 第 22 条：剥夺或限制人身自由的刑罚或保安处分的执行地点及双方另行协商例外；
  4. 第 23 条：民事侵权纠纷的解决途径、非执行职务与执行职务的管辖分化（澳门法院 vs 最高人民法院）及损害赔偿准据法；
  5. 第 24 条：驻军机关或单位合同纠纷的仲裁优先阶梯（合同仲裁条款 / 事后书面仲裁协议）与法院管辖约定；
  6. 第 25 条：澳门驻军证明文件在澳门法院诉讼中的证据效力及相反证据推翻例外；
  7. 第 26 条：澳门驻军国防等国家行为不受澳门特区法院管辖；
  8. 第 27 条：涉及驻军机关或单位财产执行的判决履行义务与禁止强制执行豁免的分离。
- **模型边界与外部事实**：
  - 本模块仅建模《澳门特别行政区驻军法》第五章第 20–27 条的可判定规则结构，不替代个案中对“是否属于执行职务”“是否构成犯罪或民事侵权”“是否属于国防等国家行为”“相反证据是否成立”等事实或配套法规范的外部认定；
  - 本模块限定作用域于《澳门特别行政区驻军法》（`cn_02_034`），不将“执行职务”“国家行为”“司法机关”等术语直接套用于其他法律（如《香港特别行政区驻军法》或《国家赔偿法》）；
  - 第 23 条与第 26 条在“执行职务行为同时构成国防等国家行为”时的衔接，以及第 27 条“必须履行”与“不得强制执行”之间未规定替代强制程序的留白，均保留为显性模型边界与待法学复核事项。
-/

namespace CnLaw.Semantics.Constitutional.MacaoGarrison.Jurisdiction

open CnLaw

/-! ## 第 20 条：刑事管辖划分、协商移交与同案非驻军被告人 -/

@[legal_source] def sourceArt20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 20, "1"⟩
  quotation := "澳门驻军人员犯罪的案件由军事司法机关管辖；但是，澳门驻军人员非执行职务的行为，侵犯澳门居民、澳门驻军以外的其他人的人身权、财产权以及其他违反澳门特别行政区法律构成犯罪的案件，由澳门特别行政区司法机关管辖。"

@[legal_source] def sourceArt20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 20, "2"⟩
  quotation := "军事司法机关和澳门特别行政区司法机关对各自管辖的澳门驻军人员犯罪的案件，如果认为由对方管辖更为适宜，经双方协商一致后，可以移交对方管辖。"

@[legal_source] def sourceArt20p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 20, "3"⟩
  quotation := "军事司法机关管辖的澳门驻军人员犯罪的案件中，涉及的被告人中的澳门居民、澳门驻军以外的其他人，由澳门特别行政区法院审判。"

/-- 第 20 条区分的两类涉案被告人身份：澳门驻军人员，以及同案中的澳门居民或澳门驻军以外的其他人。 -/
@[legal_model, legal_non_action] inductive CriminalActor where
  | garrisonMember
  | macaoResidentOrOther
  deriving DecidableEq, Repr

/-- 第 20 条明列的刑事管辖或审判机关类型：军事司法机关、澳门特别行政区司法机关、澳门特别行政区法院。 -/
@[legal_model, legal_non_action] inductive CriminalForum where
  | militaryJudicial
  | macaoJudicial
  | macaoCourt
  deriving DecidableEq, Repr

/-- 第 20 条刑事管辖判定的已核定事实输入。
`onDuty` 表示是否属于执行职务的行为；`offendsMacaoResidentOrLaw` 表示是否属于侵犯澳门居民、
澳门驻军以外的其他人的人身权、财产权以及其他违反澳门特别行政区法律构成犯罪的情形；
`mutualTransferAgreed` 表示军事司法机关与澳门特别行政区司法机关均认为由对方管辖更为适宜且已协商一致。 -/
@[legal_model] structure CriminalCaseFacts where
  actor : CriminalActor
  onDuty : Bool
  offendsMacaoResidentOrLaw : Bool
  mutualTransferAgreed : Bool
  deriving DecidableEq, Repr

@[legal_model] def criminalActors : List CriminalActor :=
  [.garrisonMember, .macaoResidentOrOther]

@[legal_model] def criminalActorsBinding : LegalModel (List CriminalActor) :=
  ⟨{ source := sourceArt20p1
     methods := [.literal]
     conclusion := "第 20 条第 1 款与第 3 款区分澳门驻军人员与澳门居民、澳门驻军以外的其他人两类被告人。"
     scopeNote := "仅限第 20 条刑事管辖语境下的被告人身份分类。"
     supporting := [⟨sourceArt20p3, .relatedProvision, "第 20 条第 3 款明确同案非驻军被告人范围。"⟩] },
   criminalActors⟩

@[legal_model] def criminalActorsMapping : LegalModel.EnumerationMapping criminalActorsBinding :=
  { entries := [("澳门驻军人员", [.garrisonMember]), ("澳门居民、澳门驻军以外的其他人", [.macaoResidentOrOther])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def criminalForums : List CriminalForum :=
  [.militaryJudicial, .macaoJudicial, .macaoCourt]

@[legal_model] def criminalForumsBinding : LegalModel (List CriminalForum) :=
  ⟨{ source := sourceArt20p1
     methods := [.literal]
     conclusion := "第 20 条第 1 款与第 3 款明列军事司法机关、澳门特别行政区司法机关与澳门特别行政区法院三类管辖/审判机关。"
     scopeNote := "不替代澳门特别行政区内部侦查、检察与审判机关的分工。"
     supporting := [⟨sourceArt20p3, .relatedProvision, "第 20 条第 3 款规定非驻军被告人由澳门特别行政区法院审判。"⟩] },
   criminalForums⟩

@[legal_model] def criminalForumsMapping : LegalModel.EnumerationMapping criminalForumsBinding :=
  { entries := [("军事司法机关", [.militaryJudicial]),
      ("澳门特别行政区司法机关", [.macaoJudicial]),
      ("澳门特别行政区法院", [.macaoCourt])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 依第 20 条第 1 款与第 3 款确定初始刑事管辖/审判机关（尚未考虑第 2 款协商移交）。 -/
@[legal_model] def criminalInitialForum (f : CriminalCaseFacts) : CriminalForum :=
  match f.actor with
  | .macaoResidentOrOther => .macaoCourt
  | .garrisonMember =>
    if !f.onDuty && f.offendsMacaoResidentOrLaw then .macaoJudicial else .militaryJudicial

@[legal_model] def criminalInitialForumBinding : LegalModel (CriminalCaseFacts → CriminalForum) :=
  ⟨{ source := sourceArt20p1
     methods := [.literal, .systematic]
     conclusion := "驻军人员犯罪原则上由军事司法机关管辖；仅当非执行职务且侵犯澳门居民/驻军以外其他人人身权、财产权或其他违反澳门法律构成犯罪时，由澳门特区司法机关管辖；同案非驻军被告人由澳门特区法院审判。"
     scopeNote := "仅判定初始管辖归属，不判断实体罪名是否成立。"
     supporting := [⟨sourceArt20p3, .relatedProvision, "军事司法机关管辖案件中同案非驻军被告人的分离审判规则。"⟩]
     externalFacts := ["被告人身份、是否执行职务、是否侵犯法定法益或违反澳门法律构成犯罪须由外部核定。"] },
   criminalInitialForum⟩

/-- 依第 20 条第 1–3 款确定最终刑事管辖机关：第 2 款协商移交仅适用于澳门驻军人员犯罪案件，
且须军事司法机关与澳门特区司法机关双方协商一致。 -/
@[legal_model] def criminalFinalForum (f : CriminalCaseFacts) : CriminalForum :=
  match f.actor, criminalInitialForum f with
  | .macaoResidentOrOther, _ => .macaoCourt
  | .garrisonMember, .militaryJudicial =>
    if f.mutualTransferAgreed then .macaoJudicial else .militaryJudicial
  | .garrisonMember, .macaoJudicial =>
    if f.mutualTransferAgreed then .militaryJudicial else .macaoJudicial
  | .garrisonMember, .macaoCourt => .macaoCourt

@[legal_model] def criminalFinalForumBinding : LegalModel (CriminalCaseFacts → CriminalForum) :=
  ⟨{ source := sourceArt20p2
     methods := [.literal, .systematic]
     conclusion := "军事司法机关与澳门特区司法机关对各自管辖的澳门驻军人员犯罪案件，经双方协商一致后可移交对方管辖；同案非驻军被告人不受第 2 款移交影响，仍由澳门特区法院审判。"
     scopeNote := "双方协商一致为移交的必要且充分触发条件；第 2 款文本“可以移交”含裁量空间，此处刻画协商一致并决定移交后的归属切换。"
     supporting := [⟨sourceArt20p1, .relatedProvision, "初始管辖归属。"⟩,
       ⟨sourceArt20p3, .relatedProvision, "非驻军被告人由澳门特区法院审判。"⟩]
     externalFacts := ["双方是否均认为由对方管辖更为适宜并达成一致移交合意。"] },
   criminalFinalForum⟩

/-- 第 20 条第 1 款核心全称性质：驻军人员执行职务的行为构成犯罪的，无论是否涉及澳门居民或违反澳门法律，
初始管辖均为军事司法机关。 -/
theorem art20_onDuty_initial_military (f : CriminalCaseFacts)
    (hActor : f.actor = .garrisonMember) (hDuty : f.onDuty = true) :
    criminalInitialForum f = .militaryJudicial := by
  simp [criminalInitialForum, hActor, hDuty]

/-- 第 20 条第 1 款但书充要条件：驻军人员犯罪案件初始归澳门特区司法机关管辖，
当且仅当该行为属非执行职务且侵犯澳门居民/驻军以外其他人人身财产权或违反澳门法律构成犯罪。 -/
theorem art20_offDuty_macao_iff (f : CriminalCaseFacts)
    (hActor : f.actor = .garrisonMember) :
    criminalInitialForum f = .macaoJudicial ↔
      (f.onDuty = false ∧ f.offendsMacaoResidentOrLaw = true) := by
  cases f with
  | mk actor onDuty offends transfer =>
    simp only at hActor
    subst hActor
    cases onDuty <;> cases offends <;> simp [criminalInitialForum]

/-- 第 20 条第 2、3 款边界性质：非驻军同案被告人无论是否发生协商移交，均由澳门特区法院审判；
驻军人员案件经双方协商一致移交时，最终管辖与初始管辖严格互换。 -/
theorem art20_transfer_and_nonGarrison_boundary (f : CriminalCaseFacts) :
    (f.actor = .macaoResidentOrOther → criminalFinalForum f = .macaoCourt) ∧
    (f.actor = .garrisonMember → f.mutualTransferAgreed = true →
      criminalFinalForum f ≠ criminalInitialForum f) := by
  cases f with
  | mk actor onDuty offends transfer =>
    cases actor <;> cases onDuty <;> cases offends <;> cases transfer <;>
      simp [criminalFinalForum, criminalInitialForum]

-- 回归：非执行职务但未侵犯澳门居民/驻军以外其他人且未违反澳门法（如纯驻军内部犯罪），仍归军事司法机关。
example : criminalInitialForum ⟨.garrisonMember, false, false, false⟩ = .militaryJudicial := by decide

-- 回归：非执行职务且侵犯澳门居民财产权，初始归澳门特区司法机关；经双方协商一致可移交军事司法机关。
example : criminalInitialForum ⟨.garrisonMember, false, true, false⟩ = .macaoJudicial ∧
    criminalFinalForum ⟨.garrisonMember, false, true, true⟩ = .militaryJudicial := by decide

-- 回归：同案澳门居民即便协商移交标志为真，仍由澳门特区法院审判。
example : criminalFinalForum ⟨.macaoResidentOrOther, true, true, true⟩ = .macaoCourt := by decide


/-! ## 第 21 条：依法拘捕后的羁押移交与后续管辖衔接 -/

@[legal_source] def sourceArt21p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 21, "1"⟩
  quotation := "澳门特别行政区执法人员依法拘捕的涉嫌犯罪的人员，查明是澳门驻军人员的，应当移交澳门驻军羁押。被羁押的人员所涉及的案件，依照本法第二十条的规定确定管辖。"

/-- 第 21 条拘捕后羁押去向：查明为澳门驻军人员时必须移交澳门驻军羁押；非驻军人员不适用本条移交规则。 -/
@[legal_model, legal_non_action] inductive CustodyDestination where
  | handoverToGarrison
  | notCoveredByArt21
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非澳门驻军人员不受第 21 条移交驻军羁押规则调整，用于区隔条文外适用范围"]
  CustodyDestination.notCoveredByArt21

@[legal_model] def custodyDestinations : List CustodyDestination :=
  [.handoverToGarrison]

@[legal_model] def custodyDestinationsBinding : LegalModel (List CustodyDestination) :=
  ⟨{ source := sourceArt21p1
     methods := [.literal]
     conclusion := "第 21 条明列查明是澳门驻军人员时的唯一法定羁押去向：移交澳门驻军羁押。"
     scopeNote := "仅针对澳门特别行政区执法人员依法拘捕且查明身份为澳门驻军人员的情形。" },
   custodyDestinations⟩

@[legal_model] def custodyDestinationsMapping : LegalModel.EnumerationMapping custodyDestinationsBinding :=
  { entries := [("移交澳门驻军羁押", [.handoverToGarrison])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 21 条仅处理身份已查明的输入。羁押与管辖共用被拘捕人本人的 caseFacts.actor。 -/
@[legal_model] structure ArrestFacts where
  caseFacts : CriminalCaseFacts
  deriving DecidableEq, Repr

/-- 依第 21 条前句确定拘捕后的羁押移交去向。 -/
@[legal_model] def custodyAfterArrest (a : ArrestFacts) : CustodyDestination :=
  if a.caseFacts.actor = .garrisonMember then .handoverToGarrison else .notCoveredByArt21

@[legal_model] def custodyAfterArrestBinding : LegalModel (ArrestFacts → CustodyDestination) :=
  ⟨{ source := sourceArt21p1
     methods := [.literal]
     conclusion := "查明被依法拘捕者是澳门驻军人员的，澳门特区执法人员应当移交澳门驻军羁押，不以最终案件归属哪方管辖为前提。"
     scopeNote := "仅判定羁押移交义务，不替代拘捕本身的合法性审查。"
     externalFacts := ["拘捕系依法作出，被拘捕人的身份由外部查明。"] },
   custodyAfterArrest⟩

/-- 依第 21 条后句衔接第 20 条确定被羁押人员所涉案件管辖。 -/
@[legal_model] def jurisdictionAfterCustody (a : ArrestFacts) : CriminalForum :=
  criminalFinalForum a.caseFacts

@[legal_model] def jurisdictionAfterCustodyBinding : LegalModel (ArrestFacts → CriminalForum) :=
  ⟨{ source := sourceArt21p1
     methods := [.literal, .systematic]
     conclusion := "被移交澳门驻军羁押的人员所涉案件，仍完整依照第 20 条确定管辖，移交羁押不等于案件当然归军事司法机关管辖。"
     scopeNote := "对被羁押的驻军人员适用第 20 条第 1、2 款。第 3 款的其他同案被告人另行判定。"
     supporting := [⟨sourceArt20p1, .relatedProvision, "第 20 条第 1 款刑事管辖划分。"⟩,
       ⟨sourceArt20p2, .relatedProvision, "第 20 条第 2 款协商移交管辖。"⟩] },
   jurisdictionAfterCustody⟩

/-- 第 21 条核心全称性质：查明为澳门驻军人员时，即便案件依第 20 条归澳门特区司法机关管辖，
仍应当先移交澳门驻军羁押（羁押归属与实体管辖分离）。 -/
theorem art21_custody_independent_of_forum (a : ArrestFacts)
    (hConfirmed : a.caseFacts.actor = .garrisonMember) :
    custodyAfterArrest a = .handoverToGarrison ∧
    jurisdictionAfterCustody a = criminalFinalForum a.caseFacts := by
  simp [custodyAfterArrest, jurisdictionAfterCustody, hConfirmed]

-- 回归：非执行职务侵犯澳门居民犯罪的驻军人员，依法拘捕后仍须移交澳门驻军羁押，但案件归澳门特区司法机关管辖。
example :
    let a : ArrestFacts := ⟨⟨.garrisonMember, false, true, false⟩⟩
    custodyAfterArrest a = .handoverToGarrison ∧
    jurisdictionAfterCustody a = .macaoJudicial := by decide

/-- 第 21 条的移交义务与驻军身份等价，且该人不进入第 20 条第 3 款的同案其他被告人分支。 -/
theorem art21_handover_iff_and_member_excludes_macaoCourt (a : ArrestFacts) :
    (custodyAfterArrest a = .handoverToGarrison ↔ a.caseFacts.actor = .garrisonMember) ∧
    (a.caseFacts.actor = .garrisonMember → jurisdictionAfterCustody a ≠ .macaoCourt) := by
  rcases a with ⟨⟨actor, duty, offense, transfer⟩⟩
  cases actor <;> cases duty <;> cases offense <;> cases transfer <;> decide

-- 回归：原反例的三个布尔事实均为假。同案其他被告人不能再同时标记为已确认的驻军人员。
example :
    let a : ArrestFacts := ⟨⟨.macaoResidentOrOther, false, false, false⟩⟩
    custodyAfterArrest a = .notCoveredByArt21 ∧
    jurisdictionAfterCustody a = .macaoCourt := by decide

example :
    let a : ArrestFacts := ⟨⟨.garrisonMember, false, false, false⟩⟩
    custodyAfterArrest a = .handoverToGarrison ∧
    jurisdictionAfterCustody a = .militaryJudicial := by decide


/-! ## 第 22 条：剥夺或限制人身自由刑罚与保安处分的执行地点 -/

@[legal_source] def sourceArt22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 22, "1"⟩
  quotation := "澳门驻军人员被澳门特别行政区法院判处剥夺或者限制人身自由的刑罚或者保安处分的，依照澳门特别行政区的法律规定送交执行；但是，澳门特别行政区有关执法机关与军事司法机关对执行的地点另行协商确定的除外。"

/-- 第 22 条刑罚或保安处分执行地点的两类法定路径：依澳门特区法律默认送交执行，或依双方另行协商确定地点执行。 -/
@[legal_model, legal_non_action] inductive ExecutionLocationRule where
  | macaoLawDefault
  | agreedByConsultation
  deriving DecidableEq, Repr

@[legal_model] def executionLocationRules : List ExecutionLocationRule :=
  [.macaoLawDefault, .agreedByConsultation]

@[legal_model] def executionLocationRulesBinding : LegalModel (List ExecutionLocationRule) :=
  ⟨{ source := sourceArt22p1
     methods := [.literal]
     conclusion := "第 22 条规定默认依照澳门特别行政区的法律规定送交执行，以及双方对执行地点另行协商确定的例外。"
     scopeNote := "仅限剥夺或者限制人身自由的刑罚或者保安处分。" },
   executionLocationRules⟩

@[legal_model] def executionLocationRulesMapping :
    LegalModel.EnumerationMapping executionLocationRulesBinding :=
  { entries := [("依照澳门特别行政区的法律规定送交执行", [.macaoLawDefault]),
      ("另行协商确定", [.agreedByConsultation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 22 条执行地点判定输入。 -/
@[legal_model] structure SentenceExecutionFacts where
  deprivesOrRestrictsLiberty : Bool
  macaoAgencyAgreed : Bool
  militaryJudicialAgreed : Bool
  deriving DecidableEq, Repr

/-- 依第 22 条确定刑罚或保安处分的执行地点规则；非剥夺或限制人身自由刑罚返回 `none`（不适用本条）。 -/
@[legal_model] def sentenceExecutionLocation (s : SentenceExecutionFacts) :
    Option ExecutionLocationRule :=
  if !s.deprivesOrRestrictsLiberty then none
  else if s.macaoAgencyAgreed && s.militaryJudicialAgreed then some .agreedByConsultation
  else some .macaoLawDefault

@[legal_model] def sentenceExecutionLocationBinding :
    LegalModel (SentenceExecutionFacts → Option ExecutionLocationRule) :=
  ⟨{ source := sourceArt22p1
     methods := [.literal]
     conclusion := "被澳门特区法院判处剥夺或限制人身自由刑罚或保安处分的驻军人员，原则上依澳门法律送交执行；仅当澳门特区有关执法机关与军事司法机关双方另行协商确定执行地点时适用例外。"
     scopeNote := "罚金等不剥夺亦不限制人身自由的刑罚不落入本条范围（返回 none）。"
     externalFacts := ["判决已生效且内容为剥夺或限制人身自由的刑罚或保安处分；双方是否就执行地点达成一致。"] },
   sentenceExecutionLocation⟩

/-- 第 22 条全称充要性质：在剥夺或限制人身自由前提成立时，适用另行协商执行地点当且仅当双方机关均同意；
单方意愿不改变依澳门法律送交执行的默认规则。 -/
theorem art22_execution_location_iff (s : SentenceExecutionFacts)
    (hLib : s.deprivesOrRestrictsLiberty = true) :
    sentenceExecutionLocation s = some .agreedByConsultation ↔
      (s.macaoAgencyAgreed = true ∧ s.militaryJudicialAgreed = true) := by
  cases s with
  | mk lib mAgreed milAgreed =>
    simp only at hLib
    subst hLib
    cases mAgreed <;> cases milAgreed <;> simp [sentenceExecutionLocation]

-- 回归：仅军事司法机关单方希望另行确定执行地点，仍依澳门特区法律送交执行；非限制人身自由刑罚不适用本条。
example : sentenceExecutionLocation ⟨true, false, true⟩ = some .macaoLawDefault ∧
    sentenceExecutionLocation ⟨true, true, true⟩ = some .agreedByConsultation ∧
    sentenceExecutionLocation ⟨false, true, true⟩ = none := by decide


/-! ## 第 23 条：民事侵权案件的管辖分化与损害赔偿准据法 -/

@[legal_source] def sourceArt23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 23, "1"⟩
  quotation := "澳门驻军人员违反澳门特别行政区的法律，侵害澳门居民、澳门驻军以外的其他人的民事权利的，当事人可以通过协商、调解解决；不愿通过协商、调解解决或者协商、调解不成的，被侵权人可以向法院提起诉讼。澳门驻军人员非执行职务的行为引起的民事侵权案件，由澳门特别行政区法院管辖；执行职务的行为引起的民事侵权案件，由中华人民共和国最高人民法院管辖，侵权行为的损害赔偿适用澳门特别行政区法律。"

/-- 第 23 条明列的两类民事侵权诉讼管辖法院：澳门特别行政区法院与中华人民共和国最高人民法院。 -/
@[legal_model, legal_non_action] inductive CivilTortForum where
  | macaoCourt
  | supremePeoplesCourt
  deriving DecidableEq, Repr

/-- 第 23 条明列的侵权损害赔偿准据法：澳门特别行政区法律。 -/
@[legal_model, legal_non_action] inductive DamagesLaw where
  | macaoLaw
  deriving DecidableEq, Repr

@[legal_model] def civilTortForums : List CivilTortForum :=
  [.macaoCourt, .supremePeoplesCourt]

@[legal_model] def civilTortForumsBinding : LegalModel (List CivilTortForum) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "第 23 条明列澳门特别行政区法院与中华人民共和国最高人民法院两类民事侵权管辖法院。"
     scopeNote := "与第 20 条刑事管辖不同，执行职务民事侵权归最高人民法院而非军事司法机关。" },
   civilTortForums⟩

@[legal_model] def civilTortForumsMapping : LegalModel.EnumerationMapping civilTortForumsBinding :=
  { entries := [("澳门特别行政区法院", [.macaoCourt]),
      ("中华人民共和国最高人民法院", [.supremePeoplesCourt])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def damagesLaws : List DamagesLaw :=
  [.macaoLaw]

@[legal_model] def damagesLawsBinding : LegalModel (List DamagesLaw) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "第 23 条规定侵权行为的损害赔偿适用澳门特别行政区法律。"
     scopeNote := "仅限损害赔偿准据法，不包含程序法规则。" },
   damagesLaws⟩

@[legal_model] def damagesLawsMapping : LegalModel.EnumerationMapping damagesLawsBinding :=
  { entries := [("澳门特别行政区法律", [.macaoLaw])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 23 条民事侵权诉讼管辖与准据法判定输入。 -/
@[legal_model] structure TortCaseFacts where
  onDuty : Bool
  litigationTriggered : Bool
  deriving DecidableEq, Repr

/-- 依第 23 条确定民事侵权诉讼管辖法院；未触发诉讼（仍在协商或调解中）返回 `none`。 -/
@[legal_model] def civilTortForum (t : TortCaseFacts) : Option CivilTortForum :=
  if !t.litigationTriggered then none
  else if t.onDuty then some .supremePeoplesCourt
  else some .macaoCourt

@[legal_model] def civilTortForumBinding : LegalModel (TortCaseFacts → Option CivilTortForum) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal]
     conclusion := "不愿协商、调解或协商、调解不成而提起诉讼时，非执行职务民事侵权由澳门特别行政区法院管辖，执行职务民事侵权由中华人民共和国最高人民法院管辖。"
     scopeNote := "前提为澳门驻军人员违反澳门特区法律侵害澳门居民或驻军以外其他人民事权利；若执行职务行为同时涉及第 26 条国防等国家行为，两条款衔接须另行法学复核。"
     externalFacts := ["已核定违反澳门特区法律并侵害澳门居民或驻军以外其他人民事权利，及行为是否属于执行职务。"] },
   civilTortForum⟩

/-- 依第 23 条确定民事侵权损害赔偿准据法。 -/
@[legal_model] def civilTortDamagesLaw (_t : TortCaseFacts) : DamagesLaw :=
  .macaoLaw

@[legal_model] def civilTortDamagesLawBinding : LegalModel (TortCaseFacts → DamagesLaw) :=
  ⟨{ source := sourceArt23p1
     methods := [.literal, .systematic]
     conclusion := "无论非执行职务抑或执行职务引起的民事侵权，其损害赔偿均适用澳门特别行政区法律。"
     scopeNote := "即便由最高人民法院管辖执行职务民事侵权，实体损害赔偿仍适用澳门特别行政区法律。" },
   civilTortDamagesLaw⟩

/-- 第 23 条核心全称性质：进入诉讼后，管辖法院严格按是否执行职务分化（执行职务归最高人民法院、
非执行职务归澳门特区法院），且损害赔偿一律适用澳门特别行政区法律。 -/
theorem art23_tort_forum_split_and_macao_law (t : TortCaseFacts)
    (hLit : t.litigationTriggered = true) :
    (t.onDuty = true → civilTortForum t = some .supremePeoplesCourt) ∧
    (t.onDuty = false → civilTortForum t = some .macaoCourt) ∧
    civilTortDamagesLaw t = .macaoLaw := by
  cases t with
  | mk onDuty lit =>
    simp only at hLit
    subst hLit
    cases onDuty <;> simp [civilTortForum, civilTortDamagesLaw]

-- 回归：执行职务侵权归最高人民法院且适用澳门法；非执行职务侵权归澳门特区法院且适用澳门法。
example : civilTortForum ⟨true, true⟩ = some .supremePeoplesCourt ∧
    civilTortForum ⟨false, true⟩ = some .macaoCourt ∧
    civilTortDamagesLaw ⟨true, true⟩ = .macaoLaw ∧
    civilTortForum ⟨true, false⟩ = none := by decide


/-! ## 第 24 条：驻军机关或单位合同纠纷的仲裁优先与法院管辖约定 -/

@[legal_source] def sourceArt24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 24, "1"⟩
  quotation := "澳门驻军的机关或者单位在澳门特别行政区与澳门居民、澳门驻军以外的其他人发生合同纠纷时，当事人可以通过协商、调解解决。当事人不愿通过协商、调解解决或者协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，向仲裁机构申请仲裁。当事人没有在合同中订立仲裁条款，事后又没有达成书面仲裁协议的，可以向澳门特别行政区法院提起诉讼；但是，当事人对提起诉讼的法院另有约定的除外。"

/-- 第 24 条合同纠纷进入对抗救济后的三类法定路径：仲裁机构、另有约定的法院、澳门特别行政区法院。 -/
@[legal_model, legal_non_action] inductive ContractDisputeRoute where
  | arbitration
  | agreedCourt
  | macaoCourt
  deriving DecidableEq, Repr

@[legal_model] def contractDisputeRoutes : List ContractDisputeRoute :=
  [.arbitration, .agreedCourt, .macaoCourt]

@[legal_model] def contractDisputeRoutesBinding : LegalModel (List ContractDisputeRoute) :=
  ⟨{ source := sourceArt24p1
     methods := [.literal]
     conclusion := "第 24 条在协商、调解之外规定了仲裁机构仲裁、当事人另有约定的法院以及默认向澳门特别行政区法院提起诉讼三类路径。"
     scopeNote := "仅适用于澳门驻军的机关或者单位在澳门特区与澳门居民、澳门驻军以外的其他人发生的合同纠纷。" },
   contractDisputeRoutes⟩

@[legal_model] def contractDisputeRoutesMapping :
    LegalModel.EnumerationMapping contractDisputeRoutesBinding :=
  { entries := [("向仲裁机构申请仲裁", [.arbitration]),
      ("另有约定", [.agreedCourt]),
      ("向澳门特别行政区法院提起诉讼", [.macaoCourt])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 24 条合同纠纷路径判定输入。
`hasPostOralArbitrationOnly` 用于显性检验“事后书面仲裁协议”的书面形式边界：
仅有事后口头仲裁约定不满足本条书面要件。 -/
@[legal_model] structure ContractDisputeFacts where
  negotiationFailedOrDeclined : Bool
  hasContractArbitrationClause : Bool
  hasPostWrittenArbitrationAgreement : Bool
  hasPostOralArbitrationOnly : Bool
  hasAgreedCourt : Bool
  deriving DecidableEq, Repr

/-- 依第 24 条确定合同纠纷的法定救济路径阶梯。 -/
@[legal_model] def contractDisputeRoute (c : ContractDisputeFacts) :
    Option ContractDisputeRoute :=
  if !c.negotiationFailedOrDeclined then none
  else if c.hasContractArbitrationClause || c.hasPostWrittenArbitrationAgreement then
    some .arbitration
  else if c.hasAgreedCourt then
    some .agreedCourt
  else
    some .macaoCourt

@[legal_model] def contractDisputeRouteBinding :
    LegalModel (ContractDisputeFacts → Option ContractDisputeRoute) :=
  ⟨{ source := sourceArt24p1
     methods := [.literal]
     conclusion := "协商、调解不愿或不成时，有合同仲裁条款或事后书面仲裁协议的适用仲裁路径；二者皆无且对诉讼法院另有约定的适用约定法院；否则向澳门特别行政区法院提起诉讼。"
     scopeNote := "仅事后口头仲裁合意不构成书面仲裁协议；仲裁条款及管辖协议的效力审查另依适用法核定。"
     externalFacts := ["合同主体为澳门驻军机关或单位与澳门居民/驻军以外其他人，且仲裁协议或法院约定本身有效。"] },
   contractDisputeRoute⟩

/-- 第 24 条核心全称性质：仲裁路径成立当且仅当存在合同仲裁条款或事后书面仲裁协议（仅口头事后合意不触发）；
在无有效仲裁路径时，默认归澳门特区法院管辖当且仅当当事人未对诉讼法院另有约定。 -/
theorem art24_route_hierarchy_iff (c : ContractDisputeFacts)
    (hNeg : c.negotiationFailedOrDeclined = true) :
    (contractDisputeRoute c = some .arbitration ↔
      (c.hasContractArbitrationClause = true ∨ c.hasPostWrittenArbitrationAgreement = true)) ∧
    (contractDisputeRoute c = some .macaoCourt ↔
      (c.hasContractArbitrationClause = false ∧
       c.hasPostWrittenArbitrationAgreement = false ∧
       c.hasAgreedCourt = false)) := by
  cases c with
  | mk neg clause written oral agreed =>
    simp only at hNeg
    subst hNeg
    cases clause <;> cases written <;> cases oral <;> cases agreed <;>
      simp [contractDisputeRoute]

-- 回归：仅有事后口头仲裁约定、无合同仲裁条款及事后书面仲裁协议时，不进入仲裁，无法院约定则归澳门特区法院。
example : contractDisputeRoute ⟨true, false, false, true, false⟩ = some .macaoCourt ∧
    contractDisputeRoute ⟨true, false, false, true, true⟩ = some .agreedCourt ∧
    contractDisputeRoute ⟨true, false, true, false, true⟩ = some .arbitration := by decide


/-! ## 第 25 条：澳门驻军证明文件的证据效力与反证推翻 -/

@[legal_source] def sourceArt25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 25, "1"⟩
  quotation := "在澳门特别行政区法院的诉讼活动中，澳门驻军对澳门驻军人员身份、执行职务的行为等事实发出的证明文件为有效证据。但是，相反证据成立的除外。"

/-- 第 25 条证明文件在澳门特区法院诉讼活动中的证据效力状态。 -/
@[legal_model, legal_non_action] inductive CertificateEffect where
  | validEvidence
  | rebuttedByContraryEvidence
  | notIssued
  deriving DecidableEq, Repr

attribute [legal_auxiliary "澳门驻军未发出证明文件时不触发第 25 条证据效力推定，属条文外前置未满足状态"]
  CertificateEffect.notIssued

@[legal_model] def certificateEffects : List CertificateEffect :=
  [.validEvidence, .rebuttedByContraryEvidence]

@[legal_model] def certificateEffectsBinding : LegalModel (List CertificateEffect) :=
  ⟨{ source := sourceArt25p1
     methods := [.literal]
     conclusion := "第 25 条规定澳门驻军发出的证明文件原则上为有效证据，但相反证据成立的除外。"
     scopeNote := "仅限在澳门特别行政区法院的诉讼活动中；“等事实”属开放列举，此处不封闭事实类型外延。" },
   certificateEffects⟩

@[legal_model] def certificateEffectsMapping :
    LegalModel.EnumerationMapping certificateEffectsBinding :=
  { entries := [("有效证据", [.validEvidence]), ("相反证据成立的除外", [.rebuttedByContraryEvidence])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 25 条证明文件效力判定输入。 -/
@[legal_model] structure CertificateFacts where
  certificateIssued : Bool
  contraryEvidenceEstablished : Bool
  deriving DecidableEq, Repr

/-- 依第 25 条确定澳门驻军证明文件的证据效力。 -/
@[legal_model] def garrisonCertificateEffect (c : CertificateFacts) : CertificateEffect :=
  if !c.certificateIssued then .notIssued
  else if c.contraryEvidenceEstablished then .rebuttedByContraryEvidence
  else .validEvidence

@[legal_model] def garrisonCertificateEffectBinding :
    LegalModel (CertificateFacts → CertificateEffect) :=
  ⟨{ source := sourceArt25p1
     methods := [.literal]
     conclusion := "澳门驻军对驻军人员身份、执行职务行为等事实发出证明文件且无成立的相反证据时，构成有效证据；相反证据成立时推翻该效力。"
     scopeNote := "相反证据是否成立须由澳门特别行政区法院依诉讼法核定。"
     externalFacts := ["证明文件确系澳门驻军就人员身份、执行职务行为等事实发出；相反证据是否成立。"] },
   garrisonCertificateEffect⟩

/-- 第 25 条全称充要性质：驻军证明文件构成有效证据，当且仅当已发出证明文件且相反证据不成立。 -/
theorem art25_certificate_valid_iff (c : CertificateFacts) :
    garrisonCertificateEffect c = .validEvidence ↔
      (c.certificateIssued = true ∧ c.contraryEvidenceEstablished = false) := by
  cases c with
  | mk issued contrary =>
    cases issued <;> cases contrary <;> simp [garrisonCertificateEffect]

-- 回归：发出证明文件但相反证据成立时，不再作为有效证据。
example : garrisonCertificateEffect ⟨true, false⟩ = .validEvidence ∧
    garrisonCertificateEffect ⟨true, true⟩ = .rebuttedByContraryEvidence ∧
    garrisonCertificateEffect ⟨false, false⟩ = .notIssued := by decide


/-! ## 第 26 条：国防等国家行为不受澳门特别行政区法院管辖 -/

@[legal_source] def sourceArt26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 26, "1"⟩
  quotation := "澳门驻军的国防等国家行为不受澳门特别行政区法院管辖。"

/-- 第 26 条管辖豁免判定结果。 -/
@[legal_model, legal_non_action] inductive ActOfStateJurisdiction where
  | exemptFromMacaoCourts
  | notBarredByArt26
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非属国防等国家行为时不受第 26 条豁免阻断，具体管辖仍依其他条款另核"]
  ActOfStateJurisdiction.notBarredByArt26

@[legal_model] def actOfStateJurisdictions : List ActOfStateJurisdiction :=
  [.exemptFromMacaoCourts]

@[legal_model] def actOfStateJurisdictionsBinding : LegalModel (List ActOfStateJurisdiction) :=
  ⟨{ source := sourceArt26p1
     methods := [.literal]
     conclusion := "第 26 条规定澳门驻军的国防等国家行为不受澳门特别行政区法院管辖。"
     scopeNote := "仅排除澳门特别行政区法院管辖；“国防等国家行为”的实体界定需结合宪法与澳门基本法第 19 条另核。" },
   actOfStateJurisdictions⟩

@[legal_model] def actOfStateJurisdictionsMapping :
    LegalModel.EnumerationMapping actOfStateJurisdictionsBinding :=
  { entries := [("不受澳门特别行政区法院管辖", [.exemptFromMacaoCourts])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 依第 26 条判断澳门驻军行为是否因属国防等国家行为而不受澳门特别行政区法院管辖。 -/
@[legal_model] def actOfStateImmunity (isDefenseOrActOfState : Bool) : ActOfStateJurisdiction :=
  if isDefenseOrActOfState then .exemptFromMacaoCourts else .notBarredByArt26

@[legal_model] def actOfStateImmunityBinding : LegalModel (Bool → ActOfStateJurisdiction) :=
  ⟨{ source := sourceArt26p1
     methods := [.literal]
     conclusion := "只要行为被认定为澳门驻军的国防等国家行为，即不受澳门特别行政区法院管辖。"
     scopeNote := "本条仅否定澳门特别行政区法院的管辖权，不推定非国家行为必然受澳门法院管辖。"
     externalFacts := ["涉案行为是否属于澳门驻军的国防等国家行为。"] },
   actOfStateImmunity⟩

/-- 第 26 条全称充要性质：澳门驻军行为依第 26 条豁免于澳门特区法院管辖，当且仅当该行为属于国防等国家行为。 -/
theorem art26_defense_act_exempt_iff (isDefenseOrActOfState : Bool) :
    actOfStateImmunity isDefenseOrActOfState = .exemptFromMacaoCourts ↔
      isDefenseOrActOfState = true := by
  cases isDefenseOrActOfState <;> simp [actOfStateImmunity]

-- 回归：国防等国家行为绝对豁免；非国家行为不受第 26 条阻断。
example : actOfStateImmunity true = .exemptFromMacaoCourts ∧
    actOfStateImmunity false = .notBarredByArt26 := by decide


/-! ## 第 27 条：财产执行判决的必须履行义务与禁止强制执行豁免 -/

@[legal_source] def sourceArt27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_034", "1999-12-20", 27, "1"⟩
  quotation := "澳门特别行政区法院作出的判决、裁定涉及澳门驻军的机关或者单位的财产执行的，澳门驻军的机关或者单位必须履行；但是，澳门特别行政区法院不得对澳门驻军的武器装备、物资和其他财产实施强制执行。"

/-- 第 27 条前句：澳门驻军机关或单位对涉及财产执行的法院裁判的履行义务。 -/
@[legal_model, legal_non_action] inductive PropertyComplianceDuty where
  | mustPerform
  | notCoveredByArt27
  deriving DecidableEq, Repr

attribute [legal_auxiliary "裁判不涉及澳门驻军机关或单位财产执行时不在第 27 条调整范围内"]
  PropertyComplianceDuty.notCoveredByArt27

/-- 第 27 条但书：澳门特区法院对澳门驻军武器装备、物资和其他财产的强制执行权限。 -/
@[legal_model, legal_non_action] inductive CompulsoryExecutionPower where
  | prohibited
  | notCoveredByArt27
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不涉及对澳门驻军财产实施强制执行时不在第 27 条但书范围内"]
  CompulsoryExecutionPower.notCoveredByArt27

@[legal_model] def propertyComplianceDuties : List PropertyComplianceDuty :=
  [.mustPerform]

@[legal_model] def propertyComplianceDutiesBinding : LegalModel (List PropertyComplianceDuty) :=
  ⟨{ source := sourceArt27p1
     methods := [.literal]
     conclusion := "第 27 条前句规定，判决、裁定涉及澳门驻军机关或单位财产执行的，该机关或单位必须履行。"
     scopeNote := "仅限澳门特别行政区法院作出的判决、裁定涉及澳门驻军机关或单位财产执行的情形。" },
   propertyComplianceDuties⟩

@[legal_model] def propertyComplianceDutiesMapping :
    LegalModel.EnumerationMapping propertyComplianceDutiesBinding :=
  { entries := [("必须履行", [.mustPerform])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def compulsoryExecutionPowers : List CompulsoryExecutionPower :=
  [.prohibited]

@[legal_model] def compulsoryExecutionPowersBinding : LegalModel (List CompulsoryExecutionPower) :=
  ⟨{ source := sourceArt27p1
     methods := [.literal]
     conclusion := "第 27 条但书禁止澳门特别行政区法院对澳门驻军的武器装备、物资和其他财产实施强制执行。"
     scopeNote := "覆盖“武器装备、物资和其他财产”全部驻军财产类别。" },
   compulsoryExecutionPowers⟩

@[legal_model] def compulsoryExecutionPowersMapping :
    LegalModel.EnumerationMapping compulsoryExecutionPowersBinding :=
  { entries := [("不得对澳门驻军的武器装备、物资和其他财产实施强制执行", [.prohibited])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 27 条双轨法律后果：实体履行义务与法院强制执行权限的并列刻画。 -/
@[legal_model] structure PropertyJudgmentOutcome where
  duty : PropertyComplianceDuty
  compulsoryExecution : CompulsoryExecutionPower
  deriving DecidableEq, Repr

/-- 依第 27 条判定涉及澳门驻军机关或单位财产执行的法院裁判的履行义务与强制执行权限。 -/
@[legal_model] def evaluatePropertyJudgment (involvesGarrisonUnitProperty : Bool) :
    PropertyJudgmentOutcome :=
  if involvesGarrisonUnitProperty then
    { duty := .mustPerform, compulsoryExecution := .prohibited }
  else
    { duty := .notCoveredByArt27, compulsoryExecution := .notCoveredByArt27 }

@[legal_model] def evaluatePropertyJudgmentBinding :
    LegalModel (Bool → PropertyJudgmentOutcome) :=
  ⟨{ source := sourceArt27p1
     methods := [.literal]
     conclusion := "澳门特区法院判决、裁定涉及澳门驻军机关或单位财产执行时，驻军机关或单位必须履行，但法院不得对驻军武器装备、物资和其他财产实施强制执行。"
     scopeNote := "本条将“必须履行”的法定义务与“禁止强制执行”的程序豁免并列规定，未在本法中设置未履行时的替代强制救济机制，该留白保留待法学复核。"
     externalFacts := ["裁判系澳门特别行政区法院依法作出并涉及澳门驻军机关或单位财产执行。"] },
   evaluatePropertyJudgment⟩

/-- 第 27 条核心全称性质（义务与强制执行豁免分离）：只要判决、裁定涉及澳门驻军机关或单位的财产执行，
驻军机关或单位即负有必须履行义务，同时澳门特区法院绝对不得对驻军财产实施强制执行。 -/
theorem art27_duty_without_compulsory_execution (involvesGarrisonUnitProperty : Bool)
    (hInv : involvesGarrisonUnitProperty = true) :
    (evaluatePropertyJudgment involvesGarrisonUnitProperty).duty = .mustPerform ∧
    (evaluatePropertyJudgment involvesGarrisonUnitProperty).compulsoryExecution = .prohibited := by
  simp [evaluatePropertyJudgment, hInv]

-- 回归：涉及驻军机关/单位财产执行时，必须履行与禁止强制执行同时成立。
example : evaluatePropertyJudgment true = ⟨.mustPerform, .prohibited⟩ ∧
    evaluatePropertyJudgment false = ⟨.notCoveredByArt27, .notCoveredByArt27⟩ := by decide

end CnLaw.Semantics.Constitutional.MacaoGarrison.Jurisdiction
