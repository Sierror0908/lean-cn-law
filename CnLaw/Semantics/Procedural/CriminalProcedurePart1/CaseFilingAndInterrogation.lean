import CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-!
# 《中华人民共和国刑事诉讼法》第二编第一章及第二章第一至三节：立案、侦查与讯问询问（第 109–116、118、120–127 条）

本模块基于 2018 年 10 月 26 日修正施行的《中华人民共和国刑事诉讼法》（`cn_09_001`）官方原文，
对第二编第一章立案（第 109–114 条）及第二章一般规定、讯问犯罪嫌疑人、询问证人中尚未覆盖的全部 17 条
（第 109–116、118、120–127 条；严格排除主分支已覆盖的第 117、119 条）进行纯内核三态建模与全称双向验证。

## 阅读导航
- 第 109–114 条：发现犯罪依管辖立案、报案控告举报自首必受与越权移送/先紧急措施、口头笔录与错告/诬告严格界分及保密、立案与不立案标准及复议权、检察院立案监督、自诉直接起诉与法院受理。
- 第 115–116、118、120–123 条：立案后全面取证与侦查措施、预审证据核实、讯问人员不少于 2 人及送押后看守所内讯问强制、讯问顺序/拒绝回答无关问题权与认罪认罚告知、聋哑嫌疑人手语翻译在场并记明笔录、讯问笔录核对宣读与自行书写供述、可能无期死刑或重大案件强制全程完整录音录像。
- 第 124–127 条：询问证人五类地点与现场工作证/单位住处证明文件分层出示及个别询问强制、证人如实作证与伪证责任告知、第 122 条笔录规则及本节询问规定分别向证人与被害人转致适用。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart1.CaseFilingAndInterrogation

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.Common

/-! ## 第一百零九条至第一百一十四条：立案程序与立案监督 -/

/-- 第一百零九条：公安机关或检察院发现犯罪事实或嫌疑人按管辖范围立案侦查。 -/
@[legal_model] def art109DiscoveryFilingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 109) "1"
      "公安机关或者人民检察院发现犯罪事实或者犯罪嫌疑人，应当按照管辖范围，立案侦查。")
    "公安机关或人民检察院发现犯罪事实或犯罪嫌疑人，且属于自身管辖范围的，应当立案侦查。"
    "三要件合取触发依职权立案侦查义务。"
    (fun isPoliceOrProcuratorate discoveredFactOrSuspect withinJurisdiction =>
      isPoliceOrProcuratorate.and (discoveredFactOrSuspect.and withinJurisdiction))
    (externalFacts := ["是否公安机关或人民检察院、是否发现犯罪事实或犯罪嫌疑人、是否属于本机关管辖范围。"])

/-- 第一百零九条：依职权发现犯罪立案侦查全称充要条件。 -/
theorem art109_discovery_filing_iff (org disc jur : FactStatus) :
    (art109DiscoveryFilingModel.expected org disc jur = .established ↔
      org = .established ∧ disc = .established ∧ jur = .established) ∧
    (art109DiscoveryFilingModel.expected org disc jur = .negated ↔
      org = .negated ∨ disc = .negated ∨ jur = .negated) := by
  simp [art109DiscoveryFilingModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百一十条第一至四款：报案、控告、举报、自首接受与越权移送/紧急措施。
返回（公检法必须接受，应当移送主管机关并通知，应当先采取紧急措施再移送主管机关）。 -/
@[legal_model] def art110ReportAcceptanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 110) "3"
      "公安机关、人民检察院或者人民法院对于报案、控告、举报，都应当接受。对于不属于自己管辖的，应当移送主管机关处理，并且通知报案人、控告人、举报人；对于不属于自己管辖而又必须采取紧急措施的，应当先采取紧急措施，然后移送主管机关。")
    "无论是否属于本机关管辖，公检法对报案、控告、举报及自首均必须先予接受；不属于自己管辖的须移送主管机关并通知；同时必须采取紧急措施的须先采取紧急措施再移送。"
    "三项输出严格分离普遍接受义务、越权移送通知义务与紧急先置处置义务。"
    (fun receivedReportOrSurrender withinOwnJurisdiction urgentMeasureNeeded =>
      let outside := receivedReportOrSurrender.and withinOwnJurisdiction.not
      (receivedReportOrSurrender, outside, outside.and urgentMeasureNeeded))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 110) "1"
          "任何单位和个人发现有犯罪事实或者犯罪嫌疑人，有权利也有义务向公安机关、人民检察院或者人民法院报案或者举报。")
        "第一款：单位与个人报案举报权利义务。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 110) "2"
          "被害人对侵犯其人身、财产权利的犯罪事实或者犯罪嫌疑人，有权向公安机关、人民检察院或者人民法院报案或者控告。")
        "第二款：被害人报案控告权。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 110) "4" "犯罪人向公安机关、人民检察院或者人民法院自首的，适用第三款规定。")
        "第四款：自首适用第三款接受与移送规则。"])
    (externalFacts := ["是否收到报案/控告/举报或自首、是否属于本机关管辖、是否必须采取紧急措施。"])

/-- 第一百一十条：必受、移送与先采取紧急措施三输出全称充要条件。 -/
theorem art110_report_acceptance_iff (recv jur urg : FactStatus) :
    ((art110ReportAcceptanceModel.expected recv jur urg).1 = .established ↔
      recv = .established) ∧
    ((art110ReportAcceptanceModel.expected recv jur urg).1 = .negated ↔
      recv = .negated) ∧
    ((art110ReportAcceptanceModel.expected recv jur urg).2.1 = .established ↔
      recv = .established ∧ jur = .negated) ∧
    ((art110ReportAcceptanceModel.expected recv jur urg).2.1 = .negated ↔
      recv = .negated ∨ jur = .established) ∧
    ((art110ReportAcceptanceModel.expected recv jur urg).2.2 = .established ↔
      recv = .established ∧ jur = .negated ∧ urg = .established) ∧
    ((art110ReportAcceptanceModel.expected recv jur urg).2.2 = .negated ↔
      recv = .negated ∨ jur = .established ∨ urg = .negated) := by
  simp [art110ReportAcceptanceModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff, and_assoc, or_assoc]

/-- 第一百一十一条第一至三款：口头报案笔录、错告与诬告界分及匿名保密义务。
返回（口头提出须成笔录宣读并签章，构成诬告而非错告，应当为其保守姓名和行为秘密）。 -/
@[legal_model] def art111ReportFormAndConfidentialityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 111) "1"
      "报案、控告、举报可以用书面或者口头提出。接受口头报案、控告、举报的工作人员，应当写成笔录，经宣读无误后，由报案人、控告人、举报人签名或者盖章。")
    "口头报案控告举报须制作笔录并经宣读无误签章；第二款明确仅在捏造事实或伪造证据时构成诬告，无捏造伪造的错告或事实出入须与诬告严格区分；第三款规定不愿公开姓名及行为时应当保密。"
    "第二输出以捏造事实或伪造证据作为诬告门槛，杜绝将善意错告混淆为诬告。"
    (fun isOralSubmission fabricatedFacts forgedEvidence requestsAnonymity =>
      (isOralSubmission,
       fabricatedFacts.or forgedEvidence,
       requestsAnonymity))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 111) "2"
          "接受控告、举报的工作人员，应当向控告人、举报人说明诬告应负的法律责任。但是，只要不是捏造事实，伪造证据，即使控告、举报的事实有出入，甚至是错告的，也要和诬告严格加以区别。")
        "第二款：诬告与错告的严格界分。",
       .related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 111) "3"
          "公安机关、人民检察院或者人民法院应当保障报案人、控告人、举报人及其近亲属的安全。报案人、控告人、举报人如果不愿公开自己的姓名和报案、控告、举报的行为，应当为他保守秘密。")
        "第三款：安全保障与不愿公开时的保密义务。"])
    (externalFacts := ["是否口头提出、是否捏造事实、是否伪造证据、报案控告举报人是否不愿公开姓名和行为。"])

/-- 第一百一十一条：口头笔录、诬告界分与保密三输出全称充要条件。 -/
theorem art111_report_form_and_confidentiality_iff (oral fab forge anon : FactStatus) :
    ((art111ReportFormAndConfidentialityModel.expected oral fab forge anon).1 = .established ↔
      oral = .established) ∧
    ((art111ReportFormAndConfidentialityModel.expected oral fab forge anon).1 = .negated ↔
      oral = .negated) ∧
    ((art111ReportFormAndConfidentialityModel.expected oral fab forge anon).2.1 = .established ↔
      fab = .established ∨ forge = .established) ∧
    ((art111ReportFormAndConfidentialityModel.expected oral fab forge anon).2.1 = .negated ↔
      fab = .negated ∧ forge = .negated) ∧
    ((art111ReportFormAndConfidentialityModel.expected oral fab forge anon).2.2 = .established ↔
      anon = .established) ∧
    ((art111ReportFormAndConfidentialityModel.expected oral fab forge anon).2.2 = .negated ↔
      anon = .negated) := by
  simp [art111ReportFormAndConfidentialityModel, LegalModel.literal, or_est_iff, or_neg_iff]

/-- 第一百一十二条：立案与不立案标准及控告人复议权。返回（应当立案，不予立案且须通知原因，控告人不服可申请复议）。 -/
@[legal_model] def art112FilingDecisionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 112) "1"
      "人民法院、人民检察院或者公安机关对于报案、控告、举报和自首的材料，应当按照管辖范围，迅速进行审查，认为有犯罪事实需要追究刑事责任的时候，应当立案；认为没有犯罪事实，或者犯罪事实显著轻微，不需要追究刑事责任的时候，不予立案，并且将不立案的原因通知控告人。控告人如果不服，可以申请复议。")
    "有犯罪事实且需要追究刑事责任时应当立案；无犯罪事实或不需要追究刑事责任时不予立案并通知控告人原因；控告人不服不立案决定的有权申请复议。"
    "两项核心决策互为精确否定互补，且第三输出要求控告人主体且不服。"
    (fun hasCriminalFact needsCriminalLiability isAccuser dissatisfied =>
      let shouldFile := hasCriminalFact.and needsCriminalLiability
      let refuseFile := shouldFile.not
      (shouldFile, refuseFile, refuseFile.and (isAccuser.and dissatisfied)))
    (externalFacts := ["是否认为有犯罪事实、是否需要追究刑事责任、主体是否控告人、控告人是否不服不立案决定。"])

/-- 第一百一十二条：立案、不立案通知与控告人复议权三输出全称充要条件。 -/
theorem art112_filing_decision_iff (fact liab acc dissat : FactStatus) :
    ((art112FilingDecisionModel.expected fact liab acc dissat).1 = .established ↔
      fact = .established ∧ liab = .established) ∧
    ((art112FilingDecisionModel.expected fact liab acc dissat).1 = .negated ↔
      fact = .negated ∨ liab = .negated) ∧
    ((art112FilingDecisionModel.expected fact liab acc dissat).2.1 = .established ↔
      fact = .negated ∨ liab = .negated) ∧
    ((art112FilingDecisionModel.expected fact liab acc dissat).2.1 = .negated ↔
      fact = .established ∧ liab = .established) ∧
    ((art112FilingDecisionModel.expected fact liab acc dissat).2.2 = .established ↔
      (fact = .negated ∨ liab = .negated) ∧ acc = .established ∧ dissat = .established) ∧
    ((art112FilingDecisionModel.expected fact liab acc dissat).2.2 = .negated ↔
      (fact = .established ∧ liab = .established) ∨ acc = .negated ∨ dissat = .negated) := by
  simp [art112FilingDecisionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百一十三条：检察院立案监督。返回（检察院应当要求公安说明不立案理由，检察院应当通知公安立案且公安接到后应当立案）。 -/
@[legal_model] def art113FilingSupervisionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 113) "1"
      "人民检察院认为公安机关对应当立案侦查的案件而不立案侦查的，或者被害人认为公安机关对应当立案侦查的案件而不立案侦查，向人民检察院提出的，人民检察院应当要求公安机关说明不立案的理由。人民检察院认为公安机关不立案理由不能成立的，应当通知公安机关立案，公安机关接到通知后应当立案。")
    "检察院依职权发现或被害人向检察院提出公安应立不立的，检察院应当要求公安说明理由；检察院认为理由不成立的应当通知立案，公安接到通知后必须立案。"
    "两项输出区分启动要求说明理由阶段与强制通知立案阶段。"
    (fun procFindsOmission victimPetitionedProc reasonsUntenable =>
      let demandReasons := procFindsOmission.or victimPetitionedProc
      (demandReasons, demandReasons.and reasonsUntenable))
    (externalFacts := ["检察院是否认为公安应立而不立、被害人是否向检察院提出、检察院是否认为公安不立案理由不能成立。"])

/-- 第一百一十三条：要求说明不立案理由与强制通知立案双输出全称充要条件。 -/
theorem art113_filing_supervision_iff (procFind vicPet unten : FactStatus) :
    ((art113FilingSupervisionModel.expected procFind vicPet unten).1 = .established ↔
      procFind = .established ∨ vicPet = .established) ∧
    ((art113FilingSupervisionModel.expected procFind vicPet unten).1 = .negated ↔
      procFind = .negated ∧ vicPet = .negated) ∧
    ((art113FilingSupervisionModel.expected procFind vicPet unten).2 = .established ↔
      (procFind = .established ∨ vicPet = .established) ∧ unten = .established) ∧
    ((art113FilingSupervisionModel.expected procFind vicPet unten).2 = .negated ↔
      (procFind = .negated ∧ vicPet = .negated) ∨ unten = .negated) := by
  simp [art113FilingSupervisionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第一百一十四条：自诉案件直接起诉与法院依法受理。 -/
@[legal_model] def art114PrivateProsecutionFilingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 114) "1"
      "对于自诉案件，被害人有权向人民法院直接起诉。被害人死亡或者丧失行为能力的，被害人的法定代理人、近亲属有权向人民法院起诉。人民法院应当依法受理。")
    "属于自诉案件时，被害人可直接向法院起诉；被害人死亡或丧失行为能力时，其法定代理人、近亲属有权代为起诉，法院应当依法受理。"
    "严格要求法定代理人或近亲属起诉须以被害人死亡或丧失行为能力为前提。"
    (fun isPrivateCase isVictim victimDeceasedOrIncapacitated isStatutoryAgentOrCloseRelative =>
      isPrivateCase.and
        (isVictim.or (victimDeceasedOrIncapacitated.and isStatutoryAgentOrCloseRelative)))
    (externalFacts := ["是否自诉案件、起诉人是否被害人、被害人是否死亡或丧失行为能力、起诉人是否法定代理人或近亲属。"])

/-- 第一百一十四条：自诉案件直接起诉主体资格全称充要条件。 -/
theorem art114_private_prosecution_filing_iff (priv vic dead agentRel : FactStatus) :
    (art114PrivateProsecutionFilingModel.expected priv vic dead agentRel = .established ↔
      priv = .established ∧
      (vic = .established ∨ (dead = .established ∧ agentRel = .established))) ∧
    (art114PrivateProsecutionFilingModel.expected priv vic dead agentRel = .negated ↔
      priv = .negated ∨
      (vic = .negated ∧ (dead = .negated ∨ agentRel = .negated))) := by
  simp [art114PrivateProsecutionFilingModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 第一百一十五条、第一百一十六条、第一百一十八条与第一百二十条至第一百二十三条：侦查、预审与讯问 -/

/-- 第一百一十五条：立案后全面侦查、先行拘留与依法逮捕。返回（应当全面侦查收集正反证据，可先行拘留，应当依法逮捕）。 -/
@[legal_model] def art115InvestigationDutyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 115) "1"
      "公安机关对已经立案的刑事案件，应当进行侦查，收集、调取犯罪嫌疑人有罪或者无罪、罪轻或者罪重的证据材料。对现行犯或者重大嫌疑分子可以依法先行拘留，对符合逮捕条件的犯罪嫌疑人，应当依法逮捕。")
    "对已立案刑事案件应当全面收集有罪无罪及罪轻罪重证据；对现行犯或重大嫌疑分子可依法先行拘留；对符合逮捕条件者应当依法逮捕。"
    "三项输出均以案件已立案为前置基础。"
    (fun caseFiled isInFlagranteOrMajorSuspect meetsArrestConditions =>
      (caseFiled,
       caseFiled.and isInFlagranteOrMajorSuspect,
       caseFiled.and meetsArrestConditions))
    (externalFacts := ["刑事案件是否已立案、对象是否现行犯或重大嫌疑分子、是否符合逮捕条件。"])

/-- 第一百一十五条：侦查、先行拘留与依法逮捕三输出全称充要条件。 -/
theorem art115_investigation_duty_iff (filed flagr arrestCond : FactStatus) :
    ((art115InvestigationDutyModel.expected filed flagr arrestCond).1 = .established ↔
      filed = .established) ∧
    ((art115InvestigationDutyModel.expected filed flagr arrestCond).1 = .negated ↔
      filed = .negated) ∧
    ((art115InvestigationDutyModel.expected filed flagr arrestCond).2.1 = .established ↔
      filed = .established ∧ flagr = .established) ∧
    ((art115InvestigationDutyModel.expected filed flagr arrestCond).2.1 = .negated ↔
      filed = .negated ∨ flagr = .negated) ∧
    ((art115InvestigationDutyModel.expected filed flagr arrestCond).2.2 = .established ↔
      filed = .established ∧ arrestCond = .established) ∧
    ((art115InvestigationDutyModel.expected filed flagr arrestCond).2.2 = .negated ↔
      filed = .negated ∨ arrestCond = .negated) := by
  simp [art115InvestigationDutyModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百一十六条：经过侦查且有证据证明有犯罪事实的案件应当进行预审核实证据。 -/
@[legal_model] def art116PreliminaryReviewModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 116) "1"
      "公安机关经过侦查，对有证据证明有犯罪事实的案件，应当进行预审，对收集、调取的证据材料予以核实。")
    "公安机关经侦查且已有证据证明有犯罪事实的，应当进行预审并对收集调取的证据材料予以核实。"
    "经侦查与有证据证明犯罪事实两要件合取触发预审核实义务。"
    (fun investigationConducted evidenceProvesCrimeFact =>
      investigationConducted.and evidenceProvesCrimeFact)
    (externalFacts := ["公安机关是否已经过侦查、是否有证据证明有犯罪事实。"])

/-- 第一百一十六条：预审核实义务全称充要条件。 -/
theorem art116_preliminary_review_iff (inv ev : FactStatus) :
    (art116PreliminaryReviewModel.expected inv ev = .established ↔
      inv = .established ∧ ev = .established) ∧
    (art116PreliminaryReviewModel.expected inv ev = .negated ↔
      inv = .negated ∨ ev = .negated) := by
  simp [art116PreliminaryReviewModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百一十八条第一、二款：讯问主体适格、侦查人员不少于二人及送押后看守所内讯问强制。
返回（讯问人员主体与人数不少于二人合限，送押看守所后的讯问场所合规）。 -/
@[legal_model] def art118InterrogationConductModel :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 118) "1"
      "讯问犯罪嫌疑人必须由人民检察院或者公安机关的侦查人员负责进行。讯问的时候，侦查人员不得少于二人。")
    "讯问犯罪嫌疑人必须由检察院或公安机关侦查人员进行且不得少于二人；犯罪嫌疑人送交看守所羁押后，讯问必须在看守所内进行。"
    "人数下界为 2（`atLeastLimit 2`），1 人讯问直接否定；送押后在看守所外讯问直接否定。"
    (fun byProcOrPoliceInvestigators investigatorCount deliveredToDetentionHouse insideDetentionHouse =>
      (byProcOrPoliceInvestigators.and (atLeastLimit 2 investigatorCount),
       deliveredToDetentionHouse.not.or insideDetentionHouse))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 118) "2"
          "犯罪嫌疑人被送交看守所羁押以后，侦查人员对其进行讯问，应当在看守所内进行。")
        "第二款：送交看守所羁押后须在看守所内讯问。"])
    (externalFacts := ["是否由检察院或公安机关侦查人员进行、参与讯问侦查人员人数（未知传 none）、是否已送交看守所羁押、讯问是否在看守所内进行。"])

/-- 第一百一十八条：二人以上侦查人员讯问与看守所内讯问双输出全称充要条件。 -/
theorem art118_interrogation_conduct_iff (byInv : FactStatus) (cnt : Option Nat)
    (deliv inside : FactStatus) :
    ((art118InterrogationConductModel.expected byInv cnt deliv inside).1 = .established ↔
      byInv = .established ∧ ∃ n, cnt = some n ∧ 2 ≤ n) ∧
    ((art118InterrogationConductModel.expected byInv cnt deliv inside).1 = .negated ↔
      byInv = .negated ∨ ∃ n, cnt = some n ∧ n < 2) ∧
    ((art118InterrogationConductModel.expected byInv cnt deliv inside).2 = .established ↔
      deliv = .negated ∨ inside = .established) ∧
    ((art118InterrogationConductModel.expected byInv cnt deliv inside).2 = .negated ↔
      deliv = .established ∧ inside = .negated) := by
  simp [art118InterrogationConductModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff, atLeastLimit_est_iff, atLeastLimit_neg_iff]

/-- 第一百二十条第一、二款：讯问顺序、与本案无关问题拒绝回答权及权利与认罪认罚告知义务。
返回（应当如实回答提问，有权拒绝回答与本案无关问题，侦查人员告知程序完备）。 -/
@[legal_model] def art120InterrogationRulesModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 120) "1"
      "侦查人员在讯问犯罪嫌疑人的时候，应当首先讯问犯罪嫌疑人是否有犯罪行为，让他陈述有罪的情节或者无罪的辩解，然后向他提出问题。犯罪嫌疑人对侦查人员的提问，应当如实回答。但是对与本案无关的问题，有拒绝回答的权利。")
    "犯罪嫌疑人对与本案有关的提问应当如实回答，对与本案无关的问题享有拒绝回答权；侦查人员讯问时须同时告知诉讼权利与如实供述从宽、认罪认罚法律规定。"
    "前两输出按问题相关性互斥分流，第三输出检验第二款双项告知合取。"
    (fun questionRelevantToCase informedLitigationRights informedLeniencyAndPleaLaw =>
      (questionRelevantToCase,
       questionRelevantToCase.not,
       informedLitigationRights.and informedLeniencyAndPleaLaw))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 120) "2"
          "侦查人员在讯问犯罪嫌疑人的时候，应当告知犯罪嫌疑人享有的诉讼权利，如实供述自己罪行可以从宽处理和认罪认罚的法律规定。")
        "第二款：讯问时强制告知诉讼权利与认罪认罚从宽规定。"])
    (externalFacts := ["提问是否与本案有关、是否已告知诉讼权利、是否已告知如实供述从宽处理和认罪认罚法律规定。"])

/-- 第一百二十条：如实回答、拒绝回答无关问题与双项告知三输出全称充要条件。 -/
theorem art120_interrogation_rules_iff (rel rInf lInf : FactStatus) :
    ((art120InterrogationRulesModel.expected rel rInf lInf).1 = .established ↔ rel = .established) ∧
    ((art120InterrogationRulesModel.expected rel rInf lInf).1 = .negated ↔ rel = .negated) ∧
    ((art120InterrogationRulesModel.expected rel rInf lInf).2.1 = .established ↔ rel = .negated) ∧
    ((art120InterrogationRulesModel.expected rel rInf lInf).2.1 = .negated ↔ rel = .established) ∧
    ((art120InterrogationRulesModel.expected rel rInf lInf).2.2 = .established ↔
      rInf = .established ∧ lInf = .established) ∧
    ((art120InterrogationRulesModel.expected rel rInf lInf).2.2 = .negated ↔
      rInf = .negated ∨ lInf = .negated) := by
  simp [art120InterrogationRulesModel, LegalModel.literal, and_est_iff, and_neg_iff,
    not_est_iff, not_neg_iff]

/-- 第一百二十一条：讯问聋、哑犯罪嫌疑人须手语翻译参加并记明笔录。 -/
@[legal_model] def art121DeafMuteInterrogationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 121) "1"
      "讯问聋、哑的犯罪嫌疑人，应当有通晓聋、哑手势的人参加，并且将这种情况记明笔录。")
    "非聋哑嫌疑人不触发本条特别要求；属聋、哑犯罪嫌疑人时，必须同时具备通晓手势人员参加并记明笔录两项程序要件方合规。"
    "两项保障缺一即否定讯问程序合规性。"
    (fun isDeafOrMute signInterpreterPresent notedInRecord =>
      isDeafOrMute.not.or (signInterpreterPresent.and notedInRecord))
    (externalFacts := ["犯罪嫌疑人是否聋哑、是否有通晓聋哑手势人员参加、是否将该情况记明笔录。"])

/-- 第一百二十一条：讯问聋哑嫌疑人手语保障程序合规全称充要条件。 -/
theorem art121_deaf_mute_interrogation_iff (dm interp noted : FactStatus) :
    (art121DeafMuteInterrogationModel.expected dm interp noted = .established ↔
      dm = .negated ∨ (interp = .established ∧ noted = .established)) ∧
    (art121DeafMuteInterrogationModel.expected dm interp noted = .negated ↔
      dm = .established ∧ (interp = .negated ∨ noted = .negated)) := by
  simp [art121DeafMuteInterrogationModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百二十二条：讯问笔录核对、宣读、双方签章及自行书写供述输入。 -/
@[legal_model] structure Art122RecordFacts where
  canRead : FactStatus
  handedToVerify : FactStatus
  readAloudToSuspect : FactStatus
  confirmedNoErrorAndSignedOrSealed : FactStatus
  investigatorSigned : FactStatus
  requestedSelfWrittenStatement : FactStatus

/-- 第一百二十二条：返回（讯问笔录制作核对程序完备，应当准许自行书写供述）。 -/
@[legal_model] def art122InterrogationRecordModel :
    LegalModel (Art122RecordFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 122) "1"
      "讯问笔录应当交犯罪嫌疑人核对，对于没有阅读能力的，应当向他宣读。如果记载有遗漏或者差错，犯罪嫌疑人可以提出补充或者改正。犯罪嫌疑人承认笔录没有错误后，应当签名或者盖章。侦查人员也应当在笔录上签名。犯罪嫌疑人请求自行书写供述的，应当准许。必要的时候，侦查人员也可以要犯罪嫌疑人亲笔书写供词。")
    "笔录须交被讯问人核对（无阅读能力者须向其宣读）、承认无误后签名或盖章且侦查人员签名；请求自行书写供述的应当准许。"
    "无阅读能力时必须经过宣读，不得仅以形式上交付核对替代。"
    (fun f =>
      let verificationStep :=
        (f.canRead.and f.handedToVerify).or (f.canRead.not.and f.readAloudToSuspect)
      let recordValid :=
        verificationStep.and (f.confirmedNoErrorAndSignedOrSealed.and f.investigatorSigned)
      (recordValid, f.requestedSelfWrittenStatement))
    (externalFacts := ["是否具备阅读能力、是否交其核对、是否向其宣读、是否确认无误并签名盖章、侦查人员是否签名、是否请求自行书写供述。"])

/-- 第一百二十二条：笔录核对宣读签章与准许自书双输出全称充要条件。 -/
theorem art122_interrogation_record_iff (f : Art122RecordFacts) :
    ((art122InterrogationRecordModel.expected f).1 = .established ↔
      ((f.canRead = .established ∧ f.handedToVerify = .established) ∨
       (f.canRead = .negated ∧ f.readAloudToSuspect = .established)) ∧
      f.confirmedNoErrorAndSignedOrSealed = .established ∧
      f.investigatorSigned = .established) ∧
    ((art122InterrogationRecordModel.expected f).1 = .negated ↔
      ((f.canRead = .negated ∨ f.handedToVerify = .negated) ∧
       (f.canRead = .established ∨ f.readAloudToSuspect = .negated)) ∨
      f.confirmedNoErrorAndSignedOrSealed = .negated ∨
      f.investigatorSigned = .negated) ∧
    ((art122InterrogationRecordModel.expected f).2 = .established ↔
      f.requestedSelfWrittenStatement = .established) ∧
    ((art122InterrogationRecordModel.expected f).2 = .negated ↔
      f.requestedSelfWrittenStatement = .negated) := by
  simp [art122InterrogationRecordModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百二十三条第一、二款：讯问录音录像强制范围及全程完整性要求。返回（应当录音录像，录音录像符合全程完整要求）。 -/
@[legal_model] def art123InterrogationRecordingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 123) "1"
      "侦查人员在讯问犯罪嫌疑人的时候，可以对讯问过程进行录音或者录像；对于可能判处无期徒刑、死刑的案件或者其他重大犯罪案件，应当对讯问过程进行录音或者录像。")
    "可能判处无期徒刑、死刑或者其他重大犯罪案件必须录音或录像；凡实施录音录像的，依第二款必须全程进行并保持完整性。"
    "两项输出区分强制录音录像触发范围与第二款全程完整合标性。"
    (fun possibleLifeOrDeath otherMajorCrime recordedFullProcess integrityMaintained =>
      (possibleLifeOrDeath.or otherMajorCrime,
       recordedFullProcess.and integrityMaintained))
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 123) "2" "录音或者录像应当全程进行，保持完整性。")
        "第二款：录音录像须全程进行且保持完整性。"])
    (externalFacts := ["是否可能判处无期徒刑或死刑、是否属其他重大犯罪案件、是否全程进行录音录像、是否保持完整性。"])

/-- 第一百二十三条：强制录音录像触发与全程完整合规双输出全称充要条件。 -/
theorem art123_interrogation_recording_iff (lifeDeath major full integ : FactStatus) :
    ((art123InterrogationRecordingModel.expected lifeDeath major full integ).1 = .established ↔
      lifeDeath = .established ∨ major = .established) ∧
    ((art123InterrogationRecordingModel.expected lifeDeath major full integ).1 = .negated ↔
      lifeDeath = .negated ∧ major = .negated) ∧
    ((art123InterrogationRecordingModel.expected lifeDeath major full integ).2 = .established ↔
      full = .established ∧ integ = .established) ∧
    ((art123InterrogationRecordingModel.expected lifeDeath major full integ).2 = .negated ↔
      full = .negated ∨ integ = .negated) := by
  simp [art123InterrogationRecordingModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 第一百二十四条至第一百二十七条：询问证人与询问被害人 -/

/-- 第一百二十四条第一款明列的询问证人法定场所类别。 -/
@[legal_model, legal_non_action] inductive Art124InquiryLocation where
  | atScene
  | witnessUnit
  | witnessResidence
  | witnessProposedPlace
  | procuratorateOrPoliceOrgan
  deriving DecidableEq, Repr

/-- 第一百二十四条第一款：询问证人五类法定地点明列模型。 -/
@[legal_model] def art124InquiryLocationsModel : LegalModel (List Art124InquiryLocation) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 124) "1"
      "侦查人员询问证人，可以在现场进行，也可以到证人所在单位、住处或者证人提出的地点进行，在必要的时候，可以通知证人到人民检察院或者公安机关提供证言。在现场询问证人，应当出示工作证件，到证人所在单位、住处或者证人提出的地点询问证人，应当出示人民检察院或者公安机关的证明文件。")
    "完整列明询问证人的五类法定地点，不同地点分别对应工作证件、机关证明文件或必要时通知到案要求。"
    "具体证件要求与个别询问强制由下方规则模型联动检验。"
    [.atScene, .witnessUnit, .witnessResidence, .witnessProposedPlace, .procuratorateOrPoliceOrgan]

/-- 第一百二十四条第一款五类询问地点词项映射。 -/
@[legal_model] def art124InquiryLocationsMapping :
    LegalModel.EnumerationMapping art124InquiryLocationsModel :=
  art124InquiryLocationsModel.mapAtoms
    [("现场", .atScene),
     ("证人所在单位", .witnessUnit),
     ("住处", .witnessResidence),
     ("证人提出的地点", .witnessProposedPlace),
     ("人民检察院或者公安机关", .procuratorateOrPoliceOrgan)]

/-- 第一百二十四条第一、二款：按询问地点分层核验证件/必要条件并强制要求个别进行。 -/
@[legal_model] def art124WitnessInquiryModel :
    LegalModel (Art124InquiryLocation → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 124) "1"
      "侦查人员询问证人，可以在现场进行，也可以到证人所在单位、住处或者证人提出的地点进行，在必要的时候，可以通知证人到人民检察院或者公安机关提供证言。在现场询问证人，应当出示工作证件，到证人所在单位、住处或者证人提出的地点询问证人，应当出示人民检察院或者公安机关的证明文件。")
    "现场询问须出示工作证件；到证人单位、住处或证人提出地点询问须出示检察院或公安机关证明文件；通知到检察院或公安机关须具备必要情形；且全部地点均须遵守第二款个别询问强制。"
    "单一输出合取地点专项要件与个别询问要件，避免绕过任何一层程序保障。"
    (fun loc showedWorkId showedOrganCert necessaryToSummon conductedIndividually =>
      let locReq :=
        match loc with
        | .atScene => showedWorkId
        | .witnessUnit | .witnessResidence | .witnessProposedPlace => showedOrganCert
        | .procuratorateOrPoliceOrgan => necessaryToSummon
      locReq.and conductedIndividually)
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 124) "2" "询问证人应当个别进行。")
        "第二款：询问证人必须个别进行。"])
    (externalFacts := ["是否出示工作证件、是否出示检察院或公安机关证明文件、通知到机关是否必要、是否个别进行。"])

/-- 第一百二十四条：询问证人分层证件要求与个别进行全称充要条件。 -/
theorem art124_witness_inquiry_iff (loc : Art124InquiryLocation)
    (workId cert nec indiv : FactStatus) :
    (art124WitnessInquiryModel.expected loc workId cert nec indiv = .established ↔
      (match loc with
       | .atScene => workId = .established
       | .witnessUnit | .witnessResidence | .witnessProposedPlace => cert = .established
       | .procuratorateOrPoliceOrgan => nec = .established) ∧
      indiv = .established) ∧
    (art124WitnessInquiryModel.expected loc workId cert nec indiv = .negated ↔
      (match loc with
       | .atScene => workId = .negated
       | .witnessUnit | .witnessResidence | .witnessProposedPlace => cert = .negated
       | .procuratorateOrPoliceOrgan => nec = .negated) ∨
      indiv = .negated) := by
  cases loc <;>
    simp [art124WitnessInquiryModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百二十五条：询问证人应当告知如实提供证据证言与伪证/隐匿罪证法律责任。 -/
@[legal_model] def art125WitnessWarningModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 125) "1"
      "询问证人，应当告知他应当如实地提供证据、证言和有意作伪证或者隐匿罪证要负的法律责任。")
    "询问证人必须同时履行如实提供证据证言告知与有意作伪证或隐匿罪证法律责任告知两项义务。"
    "两项告知义务呈合取关系，缺一即程序不完备。"
    (fun warnedTruthfulDuty warnedPerjuryAndConcealmentLiability =>
      warnedTruthfulDuty.and warnedPerjuryAndConcealmentLiability)
    (externalFacts := ["是否告知应当如实提供证据证言、是否告知有意作伪证或隐匿罪证的法律责任。"])

/-- 第一百二十五条：证人权利义务双项告知全称充要条件。 -/
theorem art125_witness_warning_iff (truth liab : FactStatus) :
    (art125WitnessWarningModel.expected truth liab = .established ↔
      truth = .established ∧ liab = .established) ∧
    (art125WitnessWarningModel.expected truth liab = .negated ↔
      truth = .negated ∨ liab = .negated) := by
  simp [art125WitnessWarningModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百二十六条：第 122 条笔录核对、宣读、签章与自行书写规定适用于询问证人。 -/
@[legal_model] def art126WitnessRecordCrossRefModel :
    LegalModel (Art122RecordFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 126) "1" "本法第一百二十二条的规定，也适用于询问证人。")
    "询问证人的笔录核对、无阅读能力宣读、补正、签章及自行书写规则与第一百二十二条完全一致。"
    "直接复用第一百二十二条完整规则模型，保持跨条转致精确同步。"
    art122InterrogationRecordModel.expected
    (supporting := [art122InterrogationRecordModel.asRelatedSupport "第一百二十六条明文转致适用第一百二十二条。"])

/-- 第一百二十六条：询问证人笔录规则与第 122 条全称等价定理。 -/
theorem art126_witness_record_cross_ref_eq (f : Art122RecordFacts) :
    art126WitnessRecordCrossRefModel.expected f = art122InterrogationRecordModel.expected f := rfl

/-- 第一百二十七条：询问被害人适用本节（第 124–126 条）各条规定。 -/
@[legal_model] def art127VictimInquiryCrossRefModel :
    LegalModel (Art124InquiryLocation → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → Art122RecordFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 127) "1" "询问被害人，适用本节各条规定。")
    "询问被害人完整适用本节第 124 条地点证件与个别询问、第 125 条如实陈述与伪证责任告知及第 126 条（转致第 122 条）笔录核对签章规则。"
    "三项输出分别联结第 124、125、126 条完整模型。"
    (fun loc workId cert nec indiv truth liab rec =>
      (art124WitnessInquiryModel.expected loc workId cert nec indiv,
       art125WitnessWarningModel.expected truth liab,
       (art126WitnessRecordCrossRefModel.expected rec).1))
    (supporting :=
      [art124WitnessInquiryModel.asRelatedSupport "转致第 124 条询问地点证件与个别询问。",
       art125WitnessWarningModel.asRelatedSupport "转致第 125 条如实作证与法律责任告知。",
       art126WitnessRecordCrossRefModel.asRelatedSupport "转致第 126 条（及第 122 条）笔录核对规则。"])

/-- 第一百二十七条：询问被害人完整适用本节三项规则全称等价定理。 -/
theorem art127_victim_inquiry_cross_ref_spec (loc : Art124InquiryLocation)
    (workId cert nec indiv truth liab : FactStatus) (rec : Art122RecordFacts) :
    art127VictimInquiryCrossRefModel.expected loc workId cert nec indiv truth liab rec =
      (art124WitnessInquiryModel.expected loc workId cert nec indiv,
       art125WitnessWarningModel.expected truth liab,
       (art122InterrogationRecordModel.expected rec).1) := rfl

/-! ## 边界与三态未决验证例 -/

example :
    art118InterrogationConductModel.expected .established (some 1) .established .established =
      (.negated, .established) ∧
    art118InterrogationConductModel.expected .established (some 2) .established .negated =
      (.established, .negated) ∧
    art118InterrogationConductModel.expected .established none .established .established =
      (.undetermined, .established) := by decide

example :
    art124WitnessInquiryModel.expected .witnessResidence .established .negated .established .established =
      .negated ∧
    art124WitnessInquiryModel.expected .witnessResidence .negated .established .negated .established =
      .established := by decide

end CnLaw.Semantics.Procedural.CriminalProcedurePart1.CaseFilingAndInterrogation
