import CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-!
# 《中华人民共和国刑事诉讼法》未成年人刑事案件与当事人和解程序（第277–287、289–290条）

- 官方法源：《中华人民共和国刑事诉讼法》（2018年10月26日修正施行，`cn_09_001`）。
- 覆盖范围：第五编第一章未成年人刑事案件诉讼程序全部 11 条（第277–287条）及第二章当事人和解的公诉案件诉讼程序
  未登记条款 2 条（第289–290条；第288条已由既有模块覆盖，本模块不重复登记），共 13 条。
- 建模要点：
  1. 第277–281条未成年人办案原则、强制法律援助、社会调查、严格限制逮捕与分押分管分教、法定代理人到场及讯问女性未成年人女工作人员在场；
  2. 第282–284条附条件不起诉（一年以下刑罚、异议即起诉、六个月以上一年以下精确公历考验期、四项行为义务、二项撤销事由与期满不起诉），
     并就第283条第2款“从决定之日起计算”并列建模排除起算日与包含起算日两项 `.unverified` 候选解释及精确分歧域；
  3. 第285–286条审判时不满18周岁不公开审理、犯罪时不满18周岁判处五年以下（≤60月）犯罪记录封存与法定查询保密例外；
  4. 第289–290条和解自愿性合法性审查及三机关从宽处理/不起诉衔接。
-/

namespace CnLaw.Semantics.Procedural.CriminalProcedurePart2.JuvenileAndReconciliation

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.Procedural.CriminalProcedurePart2.Common

/-! ## 第277–281条：未成年人办案方针、法律援助、社会调查、分押与法定代理人到场 -/

/-- 第277条未成年人案件权利保障与专人承办输入。 -/
@[legal_model] structure Art277JuvenilePrincipleFacts where
  isJuvenileCase : FactStatus
  rightsAndLegalHelpGuaranteed : FactStatus
  handledBySpecializedPersonnel : FactStatus
  deriving DecidableEq, Repr

/-- 第277条第1、2款：教育感化挽救方针，保障诉讼权利与法律帮助，并由熟悉未成年人身心特点人员承办。 -/
@[legal_model] def art277JuvenileHandlingCompliant :
    LegalModel (Art277JuvenilePrincipleFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 277, "2"⟩, "人民法院、人民检察院和公安机关办理未成年人刑事案件，应当保障未成年人行使其诉讼权利，保障未成年人得到法律帮助，并由熟悉未成年人身心特点的审判人员、检察人员、侦查人员承办。"⟩
    "未成年人刑事案件须同时保障诉讼权利、法律帮助并由熟悉未成年人身心特点的人员承办。"
    "第1款确立教育为主、惩罚为辅的总体方针。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 277, "1"⟩, "对犯罪的未成年人实行教育、感化、挽救的方针，坚持教育为主、惩罚为辅的原则。"⟩ "第1款基本方针与原则。"])
    (externalFacts := ["属未成年人刑事案件、已保障诉讼权利与法律帮助、由熟悉未成年人身心特点人员承办。"])
    (fun f => f.isJuvenileCase.not.or (f.rightsAndLegalHelpGuaranteed.and f.handledBySpecializedPersonnel))

/-- 第277条全称充要刻画。 -/
theorem art277_juvenile_handling_iff (f : Art277JuvenilePrincipleFacts) :
    (art277JuvenileHandlingCompliant.expected f = .established ↔
      f.isJuvenileCase = .negated ∨
      (f.rightsAndLegalHelpGuaranteed = .established ∧ f.handledBySpecializedPersonnel = .established)) ∧
    (art277JuvenileHandlingCompliant.expected f = .negated ↔
      f.isJuvenileCase = .established ∧
      (f.rightsAndLegalHelpGuaranteed = .negated ∨ f.handledBySpecializedPersonnel = .negated)) := by
  simp [art277JuvenileHandlingCompliant, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]

/-- 第278条：未成年犯罪嫌疑人、被告人未委托辩护人时，公检法应当通知法律援助机构指派律师辩护。 -/
@[legal_model] def art278JuvenileMandatoryLegalAid :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 278, "1"⟩, "未成年犯罪嫌疑人、被告人没有委托辩护人的，人民法院、人民检察院、公安机关应当通知法律援助机构指派律师为其提供辩护。"⟩
    "系未成年犯罪嫌疑人或被告人且未委托辩护人时，公检法三机关均负有通知法律援助机构指派律师辩护的强制义务。"
    "不以可能判处刑罚轻重或经济困难为前提。"
    (externalFacts := ["系未成年犯罪嫌疑人或被告人、已委托辩护人。"])
    (fun isMinor hasRetainedCounsel => isMinor.and hasRetainedCounsel.not)

/-- 第278条全称充要刻画。 -/
theorem art278_juvenile_legal_aid_iff (m r : FactStatus) :
    (art278JuvenileMandatoryLegalAid.expected m r = .established ↔ m = .established ∧ r = .negated) ∧
    (art278JuvenileMandatoryLegalAid.expected m r = .negated ↔ m = .negated ∨ r = .established) := by
  simp [art278JuvenileMandatoryLegalAid, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第279条：办理未成年人刑事案件可根据情况对其成长经历、犯罪原因、监护教育等情况进行调查。 -/
@[legal_model] def art279SocialInvestigation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 279, "1"⟩, "公安机关、人民检察院、人民法院办理未成年人刑事案件，根据情况可以对未成年犯罪嫌疑人、被告人的成长经历、犯罪原因、监护教育等情况进行调查。"⟩
    "未成年人刑事案件中公检法根据案件情况有权开展社会调查。"
    "限未成年人刑事案件。"
    (externalFacts := ["属未成年人刑事案件、根据情况需要开展社会调查。"])
    (fun isJuvenileCase warrantedByCircumstances => isJuvenileCase.and warrantedByCircumstances)

/-- 第279条全称充要刻画。 -/
theorem art279_social_investigation_iff (j w : FactStatus) :
    (art279SocialInvestigation.expected j w = .established ↔ j = .established ∧ w = .established) ∧
    (art279SocialInvestigation.expected j w = .negated ↔ j = .negated ∨ w = .negated) := by
  simp [art279SocialInvestigation, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第280条未成年人逮捕审查听证与分别关押管理教育输入。 -/
@[legal_model] structure Art280JuvenileArrestCustodyFacts where
  reviewingMinorArrest : FactStatus
  interrogatedMinor : FactStatus
  heardDefenseLawyerOpinion : FactStatus
  minorInCustodyOrServing : FactStatus
  separatedFromAdultsInCustodyManagementEdu : FactStatus
  deriving DecidableEq, Repr

/-- 第280条双输出：审查批捕/决定逮捕讯问并听取辩护律师意见合规、未成年人与成年人分押分管分教合规。 -/
@[legal_auxiliary "第280条未成年人逮捕与分押双输出结构"]
structure Art280JuvenileArrestCustodyOutcome where
  arrestReviewProcedureCompliant : FactStatus
  separateCustodyCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第280条第1、2款：严格限制逮捕、批捕/决捕须讯问未成年人并听取辩护律师意见；拘留逮捕服刑未成年人与成年人分押分管分教。 -/
@[legal_model] def art280JuvenileArrestAndCustody :
    LegalModel (Art280JuvenileArrestCustodyFacts → Art280JuvenileArrestCustodyOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 280, "1"⟩, "对未成年犯罪嫌疑人、被告人应当严格限制适用逮捕措施。人民检察院审查批准逮捕和人民法院决定逮捕，应当讯问未成年犯罪嫌疑人、被告人，听取辩护律师的意见。"⟩
    "审查批捕或决定逮捕未成年人须同时完成讯问本人与听取辩护律师意见；被拘留、逮捕或执行刑罚的未成年人须与成年人分别关押、分别管理、分别教育。"
    "两项刚性保护分别核验。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 280, "2"⟩, "对被拘留、逮捕和执行刑罚的未成年人与成年人应当分别关押、分别管理、分别教育。"⟩ "第2款分押分管分教。"])
    (externalFacts := ["正在审查批捕或决定逮捕未成年人、已讯问未成年人、已听取辩护律师意见、未成年人被拘留逮捕或服刑、已与成年人分押分管分教。"])
    (fun f =>
      ⟨f.reviewingMinorArrest.not.or (f.interrogatedMinor.and f.heardDefenseLawyerOpinion),
       f.minorInCustodyOrServing.not.or f.separatedFromAdultsInCustodyManagementEdu⟩)

/-- 第280条全称充要刻画。 -/
theorem art280_juvenile_arrest_custody_iff (f : Art280JuvenileArrestCustodyFacts) :
    ((art280JuvenileArrestAndCustody.expected f).arrestReviewProcedureCompliant = .established ↔
      f.reviewingMinorArrest = .negated ∨
      (f.interrogatedMinor = .established ∧ f.heardDefenseLawyerOpinion = .established)) ∧
    ((art280JuvenileArrestAndCustody.expected f).arrestReviewProcedureCompliant = .negated ↔
      f.reviewingMinorArrest = .established ∧
      (f.interrogatedMinor = .negated ∨ f.heardDefenseLawyerOpinion = .negated)) ∧
    ((art280JuvenileArrestAndCustody.expected f).separateCustodyCompliant = .established ↔
      f.minorInCustodyOrServing = .negated ∨ f.separatedFromAdultsInCustodyManagementEdu = .established) ∧
    ((art280JuvenileArrestAndCustody.expected f).separateCustodyCompliant = .negated ↔
      f.minorInCustodyOrServing = .established ∧ f.separatedFromAdultsInCustodyManagementEdu = .negated) := by
  simp [art280JuvenileArrestAndCustody, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]

/-- 第281条法定代理人到场、合适成年人替代、女性未成年人讯问与补充陈述输入。 -/
@[legal_model] structure Art281AppropriateAdultFacts where
  interrogatingOrTryingMinor : FactStatus
  legalRepNotified : FactStatus
  legalRepUnavailableOrAccomplice : FactStatus
  substituteAdultNotifiedAndRecorded : FactStatus
  interrogatingFemaleMinor : FactStatus
  femaleStaffPresent : FactStatus
  afterMinorFinalStatement : FactStatus
  legalRepPresentAtTrial : FactStatus
  deriving DecidableEq, Repr

/-- 第281条三项输出：法定代理人或替代合适成年人到场通知合规、讯问女性未成年人女工作人员在场合规、法定代理人可作补充陈述。 -/
@[legal_auxiliary "第281条法定代理人到场与女工作人员在场三输出结构"]
structure Art281AppropriateAdultOutcome where
  guardianOrSubstituteNoticeCompliant : FactStatus
  femaleStaffPresenceCompliant : FactStatus
  legalRepMayMakeSupplementaryStatement : FactStatus
  deriving DecidableEq, Repr

/-- 第281条第1–5款：通知法定代理人到场（无法通知/不能到场/系共犯可通知替代人员并记录）、讯问女性未成年人须有女工作人员在场、最后陈述后法定代理人补充陈述（询问未成年被害人证人准用第1–3款）。 -/
@[legal_model] def art281AppropriateAdultAndFemaleStaff :
    LegalModel (Art281AppropriateAdultFacts → Art281AppropriateAdultOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 281, "1"⟩, "对于未成年人刑事案件，在讯问和审判的时候，应当通知未成年犯罪嫌疑人、被告人的法定代理人到场。无法通知、法定代理人不能到场或者法定代理人是共犯的，也可以通知未成年犯罪嫌疑人、被告人的其他成年亲属，所在学校、单位、居住地基层组织或者未成年人保护组织的代表到场，并将有关情况记录在案。到场的法定代理人可以代为行使未成年犯罪嫌疑人、被告人的诉讼权利。"⟩
    "讯问审判未成年人须通知法定代理人到场，仅在无法通知、不能到场或系共犯时可由其他合适成年人或组织代表替代并记录；讯问女性未成年人强制要求女工作人员在场；未成年被告人最后陈述后到场法定代理人可作补充陈述。"
    "第5款明定询问未成年被害人、证人准用第1–3款。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 281, "2"⟩, "到场的法定代理人或者其他人员认为办案人员在讯问、审判中侵犯未成年人合法权益的，可以提出意见。讯问笔录、法庭笔录应当交给到场的法定代理人或者其他人员阅读或者向他宣读。"⟩ "第2款提意见与笔录核对。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 281, "3"⟩, "讯问女性未成年犯罪嫌疑人，应当有女工作人员在场。"⟩ "第3款女工作人员在场。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 281, "4"⟩, "审判未成年人刑事案件，未成年被告人最后陈述后，其法定代理人可以进行补充陈述。"⟩ "第4款法定代理人补充陈述。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 281, "5"⟩, "询问未成年被害人、证人，适用第一款、第二款、第三款的规定。"⟩ "第5款未成年被害人证人准用。"])
    (externalFacts := ["讯问或审判未成年人、已通知法定代理人、法定代理人无法通知/不能到场/系共犯、已通知合适替代人员并记录、讯问女性未成年人、女工作人员在场、未成年被告人最后陈述后、法定代理人在场。"])
    (fun f =>
      let noticeOk := f.interrogatingOrTryingMinor.not.or
        (f.legalRepNotified.or (f.legalRepUnavailableOrAccomplice.and f.substituteAdultNotifiedAndRecorded))
      let femaleOk := f.interrogatingFemaleMinor.not.or f.femaleStaffPresent
      let supStmt := f.afterMinorFinalStatement.and f.legalRepPresentAtTrial
      ⟨noticeOk, femaleOk, supStmt⟩)

/-- 第281条全称充要刻画。 -/
theorem art281_appropriate_adult_iff (f : Art281AppropriateAdultFacts) :
    ((art281AppropriateAdultAndFemaleStaff.expected f).guardianOrSubstituteNoticeCompliant = .established ↔
      f.interrogatingOrTryingMinor = .negated ∨
      f.legalRepNotified = .established ∨
      (f.legalRepUnavailableOrAccomplice = .established ∧ f.substituteAdultNotifiedAndRecorded = .established)) ∧
    ((art281AppropriateAdultAndFemaleStaff.expected f).guardianOrSubstituteNoticeCompliant = .negated ↔
      f.interrogatingOrTryingMinor = .established ∧
      f.legalRepNotified = .negated ∧
      (f.legalRepUnavailableOrAccomplice = .negated ∨ f.substituteAdultNotifiedAndRecorded = .negated)) ∧
    ((art281AppropriateAdultAndFemaleStaff.expected f).femaleStaffPresenceCompliant = .established ↔
      f.interrogatingFemaleMinor = .negated ∨ f.femaleStaffPresent = .established) ∧
    ((art281AppropriateAdultAndFemaleStaff.expected f).femaleStaffPresenceCompliant = .negated ↔
      f.interrogatingFemaleMinor = .established ∧ f.femaleStaffPresent = .negated) ∧
    ((art281AppropriateAdultAndFemaleStaff.expected f).legalRepMayMakeSupplementaryStatement = .established ↔
      f.afterMinorFinalStatement = .established ∧ f.legalRepPresentAtTrial = .established) ∧
    ((art281AppropriateAdultAndFemaleStaff.expected f).legalRepMayMakeSupplementaryStatement = .negated ↔
      f.afterMinorFinalStatement = .negated ∨ f.legalRepPresentAtTrial = .negated) := by
  simp [art281AppropriateAdultAndFemaleStaff, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-! ## 第282–284条：附条件不起诉条件、考验期精确公历与双候选起算日、撤销与期满不起诉 -/

/-- 第282条附条件不起诉准入与异议必起诉输入（可能判处一年有期徒刑以下即 `≤ 12` 个月）。 -/
@[legal_model] structure Art282ConditionalNonProsFacts where
  isMinor : FactStatus
  inCriminalLawCh456 : FactStatus
  possibleImprisonmentMonths : Option Nat
  meetsIndictmentStandard : FactStatus
  showsRemorse : FactStatus
  heardPoliceAndVictim : FactStatus
  minorOrLegalRepObjected : FactStatus
  deriving DecidableEq, Repr

/-- 第282条双输出：符合附条件不起诉决定条件（且未提异议）、未成年人或法定代理人有异议检察院应当起诉。 -/
@[legal_auxiliary "第282条附条件不起诉双输出结构"]
structure Art282ConditionalNonProsOutcome where
  eligibleForConditionalNonPros : FactStatus
  mustIndictDueToObjection : FactStatus
  deriving DecidableEq, Repr

/-- 第282条第1–3款：未成年人涉嫌刑法分则第四、五、六章犯罪、可能判处一年以下、符合起诉条件且有悔罪表现、听取公安与被害人意见可附条件不起诉；未成年人及其法定代理人有异议应当起诉。 -/
@[legal_model] def art282ConditionalNonProsecution :
    LegalModel (Art282ConditionalNonProsFacts → Art282ConditionalNonProsOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 282, "1"⟩, "对于未成年人涉嫌刑法分则第四章、第五章、第六章规定的犯罪，可能判处一年有期徒刑以下刑罚，符合起诉条件，但有悔罪表现的，人民检察院可以作出附条件不起诉的决定。人民检察院在作出附条件不起诉的决定以前，应当听取公安机关、被害人的意见。"⟩
    "须同时具备未成年人、罪名属刑法分则第四/五/六章、可能判处一年以下（≤12月）、符合起诉条件、有悔罪表现、事前听取公安和被害人意见且无本人或法定代理人异议；一旦未成年人或法定代理人提出异议，检察院必须作出起诉决定。"
    "公安机关复议复核及被害人申诉准用第179、180条（第2款）。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 282, "2"⟩, "对附条件不起诉的决定，公安机关要求复议、提请复核或者被害人申诉的，适用本法第一百七十九条、第一百八十条的规定。"⟩ "第2款公安与被害人救济。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 282, "3"⟩, "未成年犯罪嫌疑人及其法定代理人对人民检察院决定附条件不起诉有异议的，人民检察院应当作出起诉的决定。"⟩ "第3款异议强制起诉。"])
    (externalFacts := ["系未成年人、涉刑法分则第四五六章犯罪、可能判处有期徒刑月数、符合起诉条件、有悔罪表现、听取公安和被害人意见、本人或法定代理人有异议。"])
    (fun f =>
      let elig := f.isMinor.and
        (f.inCriminalLawCh456.and
          ((withinLimit 12 f.possibleImprisonmentMonths).and
            (f.meetsIndictmentStandard.and
              (f.showsRemorse.and (f.heardPoliceAndVictim.and f.minorOrLegalRepObjected.not)))))
      ⟨elig, f.isMinor.and f.minorOrLegalRepObjected⟩)

/-- 第282条全称充要刻画。 -/
theorem art282_conditional_non_pros_iff (f : Art282ConditionalNonProsFacts) :
    ((art282ConditionalNonProsecution.expected f).eligibleForConditionalNonPros = .established ↔
      f.isMinor = .established ∧ f.inCriminalLawCh456 = .established ∧
      (∃ m, f.possibleImprisonmentMonths = some m ∧ m ≤ 12) ∧
      f.meetsIndictmentStandard = .established ∧ f.showsRemorse = .established ∧
      f.heardPoliceAndVictim = .established ∧ f.minorOrLegalRepObjected = .negated) ∧
    ((art282ConditionalNonProsecution.expected f).eligibleForConditionalNonPros = .negated ↔
      f.isMinor = .negated ∨ f.inCriminalLawCh456 = .negated ∨
      (∃ m, f.possibleImprisonmentMonths = some m ∧ 12 < m) ∨
      f.meetsIndictmentStandard = .negated ∨ f.showsRemorse = .negated ∨
      f.heardPoliceAndVictim = .negated ∨ f.minorOrLegalRepObjected = .established) ∧
    ((art282ConditionalNonProsecution.expected f).mustIndictDueToObjection = .established ↔
      f.isMinor = .established ∧ f.minorOrLegalRepObjected = .established) ∧
    ((art282ConditionalNonProsecution.expected f).mustIndictDueToObjection = .negated ↔
      f.isMinor = .negated ∨ f.minorOrLegalRepObjected = .negated) := by
  simp [art282ConditionalNonProsecution, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff]

/-- 第283条第3款明列的被附条件不起诉未成年人须遵守的四项规定。 -/
@[legal_model, legal_non_action] inductive Art283ProbationObligation where
  | obeyLawAndSupervision
  | reportActivitiesAsRequired
  | seekApprovalToLeaveCityOrRelocate
  | acceptCorrectionAndEducation
  deriving DecidableEq, Repr

/-- 第283条第3款四项考验期义务清单。 -/
@[legal_model] def art283ProbationObligations : LegalModel (List Art283ProbationObligation) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 283, "3"⟩, "被附条件不起诉的未成年犯罪嫌疑人，应当遵守下列规定："⟩
    "考验期内须全面遵守四项法定行为规范。"
    "考验期幅度为精确公历六个月以上一年以下（第2款）。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 283, "3.1"⟩, "（一）遵守法律法规，服从监督；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 283, "3.2"⟩, "（二）按照考察机关的规定报告自己的活动情况；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 283, "3.3"⟩, "（三）离开所居住的市、县或者迁居，应当报经考察机关批准；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 283, "3.4"⟩, "（四）按照考察机关的要求接受矫治和教育。"⟩ "第四项。"])
    [.obeyLawAndSupervision, .reportActivitiesAsRequired,
     .seekApprovalToLeaveCityOrRelocate, .acceptCorrectionAndEducation]

/-- 第283条四项考验义务词项映射。 -/
@[legal_model] def art283ProbationObligationTerms :
    LegalModel.EnumerationMapping art283ProbationObligations :=
  art283ProbationObligations.mapAtoms [
    ("遵守法律法规，服从监督", .obeyLawAndSupervision),
    ("按照考察机关的规定报告自己的活动情况", .reportActivitiesAsRequired),
    ("离开所居住的市、县或者迁居，应当报经考察机关批准", .seekApprovalToLeaveCityOrRelocate),
    ("按照考察机关的要求接受矫治和教育", .acceptCorrectionAndEducation)
  ]

/-- 第283条附条件不起诉考验期（6–12个月）与四项义务核验输入。 -/
@[legal_model] structure Art283ProbationFacts where
  probationMonths : Option Nat
  obligationComplied : Art283ProbationObligation → FactStatus

/-- 第283条双输出：考验期长度落在6个月以上1年以下闭区间（6 ≤ m ≤ 12）、四项考验期行为义务全面遵守。 -/
@[legal_auxiliary "第283条考验期幅度与义务双输出结构"]
structure Art283ProbationOutcome where
  probationLengthValid : FactStatus
  allFourObligationsComplied : FactStatus
  deriving DecidableEq, Repr

/-- 第283条第1–3款：检察院监督考察、监护人配合管教、六个月以上一年以下考验期（6–12个月）及四项必守义务。 -/
@[legal_model] def art283ProbationPeriodAndObligations :
    LegalModel (Art283ProbationFacts → Art283ProbationOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 283, "2"⟩, "附条件不起诉的考验期为六个月以上一年以下，从人民检察院作出附条件不起诉的决定之日起计算。"⟩
    "考验期须在6个月至12个月闭区间内（含端点）；被附条件不起诉人须全面遵守第3款四项义务。"
    "对第2款“从决定之日起计算”与第105条第2款“期间开始的日不算在期间以内”的起算日衔接，另设双候选解释。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 283, "1"⟩, "在附条件不起诉的考验期内，由人民检察院对被附条件不起诉的未成年犯罪嫌疑人进行监督考察。未成年犯罪嫌疑人的监护人，应当对未成年犯罪嫌疑人加强管教，配合人民检察院做好监督考察工作。"⟩ "第1款监督考察与监护人配合。",
      .related art283ProbationObligations.reading.source "第3款四项行为规范。"])
    (externalFacts := ["设定的考验期月数、四项法定行为规范遵守情况。"])
    (fun f =>
      ⟨inClosedRange 6 12 f.probationMonths,
       FactStatus.all (art283ProbationObligations.expected.map f.obligationComplied)⟩)

/-- 第283条全称充要刻画。 -/
theorem art283_probation_period_obligations_iff (f : Art283ProbationFacts) :
    ((art283ProbationPeriodAndObligations.expected f).probationLengthValid = .established ↔
      ∃ m, f.probationMonths = some m ∧ 6 ≤ m ∧ m ≤ 12) ∧
    ((art283ProbationPeriodAndObligations.expected f).probationLengthValid = .negated ↔
      ∃ m, f.probationMonths = some m ∧ (m < 6 ∨ 12 < m)) ∧
    ((art283ProbationPeriodAndObligations.expected f).allFourObligationsComplied = .established ↔
      f.obligationComplied .obeyLawAndSupervision = .established ∧
      f.obligationComplied .reportActivitiesAsRequired = .established ∧
      f.obligationComplied .seekApprovalToLeaveCityOrRelocate = .established ∧
      f.obligationComplied .acceptCorrectionAndEducation = .established) ∧
    ((art283ProbationPeriodAndObligations.expected f).allFourObligationsComplied = .negated ↔
      f.obligationComplied .obeyLawAndSupervision = .negated ∨
      f.obligationComplied .reportActivitiesAsRequired = .negated ∨
      f.obligationComplied .seekApprovalToLeaveCityOrRelocate = .negated ∨
      f.obligationComplied .acceptCorrectionAndEducation = .negated) := by
  simp [art283ProbationPeriodAndObligations, art283ProbationObligations, FactStatus.all,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff,
    FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第283条第2款一年考验期起算日双读法对照场景。 -/
@[legal_model] structure Art283ProbationStartDayCase where
  decisionDate : Ymd
  checkDate : Ymd
  deriving DecidableEq, Repr

/-- 第283条第2款起算日双读法并行结果。 -/
@[legal_auxiliary "第283条一年考验期起算日双候选读法输出结构"]
structure Art283ProbationStartDualResult where
  withinYearIfExcludeStartDay : Option Bool
  withinYearIfIncludeStartDay : Option Bool
  deriving DecidableEq, Repr

/-- 第283条第2款：并行核验排除起算日（体系适用第105条）与包含起算日（字面“从决定之日起计算”）一年考验期。 -/
@[legal_model] def art283ProbationStartDualEval :
    LegalModel (Art283ProbationStartDayCase → Art283ProbationStartDualResult) :=
  LegalModel.literal
    art283ProbationPeriodAndObligations.reading.source
    "第283条第2款表述“从人民检察院作出附条件不起诉的决定之日起计算”，与第105条第2款“期间开始的时和日不算在期间以内”存在体系衔接问题；以精确公历一年（`PeriodSpec.years 1`）并行计算两项 `.unverified` 候选读法。"
    "两项候选均标为 `.unverified`，交由法学复核者裁断。"
    (methods := [.literal, .systematic])
    (fun c =>
      let evalRule (r : StartRule) : Option Bool :=
        match exactPeriodEnd c.decisionDate (.years 1) r .noRollover calendarOnlySchedule with
        | .determined endDay =>
          match ymdLe? c.decisionDate c.checkDate, ymdLe? c.checkDate endDay with
          | some true, some ok => some ok
          | _, _ => none
        | .unknown _ => none
      ⟨evalRule .excludeStartDay, evalRule .includeStartDay⟩)

/-- 候选解释一：体系适用第105条第2款，起算当日不计入一年考验期。 -/
@[legal_model] def art283ExcludeStartCandidate :
    Interpretation.Candidate Art283ProbationStartDayCase where
  id := "cn_09_001-art283-exclude-start-day"
  provisionId := "cn_09_001:2018-10-26:283.2"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第283条第2款与第105条第2款（排除起算日口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.decisionDate.valid = true ∧ c.checkDate.valid = true
  holds := fun c => (art283ProbationStartDualEval.expected c).withinYearIfExcludeStartDay = some true

/-- 候选解释二：依“从决定之日起计算”字面包含决定当日。 -/
@[legal_model] def art283IncludeStartCandidate :
    Interpretation.Candidate Art283ProbationStartDayCase where
  id := "cn_09_001-art283-include-start-day"
  provisionId := "cn_09_001:2018-10-26:283.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《刑事诉讼法》第283条第2款（字面包含决定当日口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.decisionDate.valid = true ∧ c.checkDate.valid = true
  holds := fun c => (art283ProbationStartDualEval.expected c).withinYearIfIncludeStartDay = some true

/-- 第283条双候选容器与绑定。 -/
@[legal_model] structure Art283StartDayCandidatePair where
  excludeStartDay : Interpretation.Candidate Art283ProbationStartDayCase
  includeStartDay : Interpretation.Candidate Art283ProbationStartDayCase

@[legal_model] def art283StartDayCandidates : LegalModel Art283StartDayCandidatePair :=
  LegalModel.literal
    art283ProbationPeriodAndObligations.reading.source
    "并列绑定第283条第2款考验期起算日排除与包含两项未核验候选解释。"
    "均保持 `.unverified` 状态。"
    (methods := [.literal, .systematic])
    ⟨art283ExcludeStartCandidate, art283IncludeStartCandidate⟩

/-- 第283条起算日双候选全称精确分歧域与三态见证（含闰年 2024-02-29 → 2025-02-28 精确截断）。 -/
theorem art283_start_day_disagreement_iff (c : Art283ProbationStartDayCase) (eEx eIn : Ymd)
    (hEx : exactPeriodEnd c.decisionDate (.years 1) .excludeStartDay .noRollover calendarOnlySchedule = .determined eEx)
    (hIn : exactPeriodEnd c.decisionDate (.years 1) .includeStartDay .noRollover calendarOnlySchedule = .determined eIn)
    (hvd : c.decisionDate.valid = true) (hvc : c.checkDate.valid = true)
    (hvEx : eEx.valid = true) (hvIn : eIn.valid = true)
    (hord : c.decisionDate.toOrdinal ≤ c.checkDate.toOrdinal) :
    (art283ExcludeStartCandidate.holds c ∧ ¬ art283IncludeStartCandidate.holds c) ↔
      (eIn.toOrdinal < c.checkDate.toOrdinal ∧ c.checkDate.toOrdinal ≤ eEx.toOrdinal) := by
  unfold art283ExcludeStartCandidate art283IncludeStartCandidate art283ProbationStartDualEval
  simp only [literal_expected, hEx, hIn, ymdLe?, hvd, hvc, hvEx, hvIn, Bool.and_self, ↓reduceIte,
    hord, decide_true, Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, hn2⟩
    exact ⟨Nat.lt_of_not_le hn2, h1⟩
  · rintro ⟨hlt, h1⟩
    exact ⟨h1, Nat.not_le.mpr hlt⟩

/-- 第283条三态非重言见证与闰年一年检验。 -/
theorem art283_start_day_witness_and_leap :
    DisagreeOn
      (fun c => c.decisionDate.valid = true ∧ c.checkDate.valid = true)
      art283ExcludeStartCandidate.holds
      art283IncludeStartCandidate.holds ∧
    exactPeriodEnd ⟨2024, 2, 29⟩ (.years 1) = .determined ⟨2025, 2, 28⟩ ∧
    (art283ProbationStartDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2025, 2, 28⟩⟩ = ⟨some true, some true⟩) ∧
    (art283ProbationStartDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2025, 3, 1⟩⟩ = ⟨some true, some false⟩) ∧
    (art283ProbationStartDualEval.expected ⟨⟨2024, 3, 1⟩, ⟨2025, 3, 2⟩⟩ = ⟨some false, some false⟩) := by
  refine ⟨⟨⟨⟨2024, 3, 1⟩, ⟨2025, 3, 1⟩⟩, by decide,
    Or.inl ⟨by simp [art283ExcludeStartCandidate]; decide,
            by simp [art283IncludeStartCandidate]; decide⟩⟩,
    by decide, by decide, by decide, by decide⟩

/-- 第284条第1款明列的撤销附条件不起诉提起公诉二项事由。 -/
@[legal_model, legal_non_action] inductive Art284RevocationGround where
  | newOrOmittedPriorCrime
  | seriousSecurityOrSupervisionViolation
  deriving DecidableEq, Repr

/-- 第284条撤销附条件不起诉二项事由清单。 -/
@[legal_model] def art284RevocationGrounds : LegalModel (List Art284RevocationGround) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 284, "1"⟩, "被附条件不起诉的未成年犯罪嫌疑人，在考验期内有下列情形之一的，人民检察院应当撤销附条件不起诉的决定，提起公诉："⟩
    "考验期内实施新罪/发现漏罪，或违反治安管理/考察监管规定情节严重的，应当撤销附条件不起诉并提起公诉；均无上述情形且考验期满的，应当作出不起诉决定。"
    "两项撤销事由与期满不起诉互补联立核验。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 284, "1.1"⟩, "（一）实施新的犯罪或者发现决定附条件不起诉以前还有其他犯罪需要追诉的；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 284, "1.2"⟩, "（二）违反治安管理规定或者考察机关有关附条件不起诉的监督管理规定，情节严重的。"⟩ "第二项。",
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 284, "2"⟩, "被附条件不起诉的未成年犯罪嫌疑人，在考验期内没有上述情形，考验期满的，人民检察院应当作出不起诉的决定。"⟩ "第2款期满不起诉。"])
    [.newOrOmittedPriorCrime, .seriousSecurityOrSupervisionViolation]

/-- 第284条二项撤销事由词项映射。 -/
@[legal_model] def art284RevocationGroundTerms :
    LegalModel.EnumerationMapping art284RevocationGrounds :=
  art284RevocationGrounds.mapAtoms [
    ("实施新的犯罪或者发现决定附条件不起诉以前还有其他犯罪需要追诉的", .newOrOmittedPriorCrime),
    ("违反治安管理规定或者考察机关有关附条件不起诉的监督管理规定，情节严重的", .seriousSecurityOrSupervisionViolation)
  ]

/-- 第284条考验期撤销起诉与期满不起诉输入。 -/
@[legal_model] structure Art284ProbationOutcomeFacts where
  groundHolds : Art284RevocationGround → FactStatus
  probationPeriodExpired : FactStatus

/-- 第284条双输出：应当撤销并提起公诉、考验期满且无撤销事由应当作出不起诉决定。 -/
@[legal_auxiliary "第284条考验期结果双输出结构"]
structure Art284ProbationOutcomeResult where
  mustRevokeAndIndict : FactStatus
  mustFinalNonProsecute : FactStatus
  deriving DecidableEq, Repr

/-- 第284条第1、2款：考验期内触发二项事由之一应当撤销并起诉；均无且期满应当作出不起诉决定。 -/
@[legal_model] def art284ProbationDisposition :
    LegalModel (Art284ProbationOutcomeFacts → Art284ProbationOutcomeResult) :=
  LegalModel.literal
    art284RevocationGrounds.reading.source
    "二项撤销事由之一成立触发强制撤销起诉；二项均否定且考验期满触发强制不起诉。"
    "若撤销事由待证，则不提前判定最终不起诉。"
    (externalFacts := ["二项撤销事由、考验期已届满。"])
    (fun f =>
      let anyRev := anyStatus (art284RevocationGrounds.expected.map f.groundHolds)
      ⟨anyRev, anyRev.not.and f.probationPeriodExpired⟩)

/-- 第284条全称充要刻画。 -/
theorem art284_probation_disposition_iff (f : Art284ProbationOutcomeFacts) :
    ((art284ProbationDisposition.expected f).mustRevokeAndIndict = .established ↔
      f.groundHolds .newOrOmittedPriorCrime = .established ∨
      f.groundHolds .seriousSecurityOrSupervisionViolation = .established) ∧
    ((art284ProbationDisposition.expected f).mustRevokeAndIndict = .negated ↔
      f.groundHolds .newOrOmittedPriorCrime = .negated ∧
      f.groundHolds .seriousSecurityOrSupervisionViolation = .negated) ∧
    ((art284ProbationDisposition.expected f).mustFinalNonProsecute = .established ↔
      f.groundHolds .newOrOmittedPriorCrime = .negated ∧
      f.groundHolds .seriousSecurityOrSupervisionViolation = .negated ∧
      f.probationPeriodExpired = .established) ∧
    ((art284ProbationDisposition.expected f).mustFinalNonProsecute = .negated ↔
      f.groundHolds .newOrOmittedPriorCrime = .established ∨
      f.groundHolds .seriousSecurityOrSupervisionViolation = .established ∨
      f.probationPeriodExpired = .negated) := by
  simp [art284ProbationDisposition, art284RevocationGrounds, anyStatus,
    FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第285–287、289–290条：不公开审理、犯罪记录封存、准用规则与当事人和解 -/

/-- 第285条审判时不满18周岁不公开审理与代表到场输入。 -/
@[legal_model] structure Art285JuvenileClosedTrialFacts where
  ageAtTrial : Option Nat
  minorAndLegalRepConsented : FactStatus
  deriving DecidableEq, Repr

/-- 第285条双输出：强制不公开审理（年龄 < 18）、经本人及法定代理人同意学校和未保组织可派代表到场。 -/
@[legal_auxiliary "第285条未成年人不公开审理双输出结构"]
structure Art285JuvenileClosedTrialOutcome where
  mustCloseTrial : FactStatus
  schoolAndProtectionOrgMayAttend : FactStatus
  deriving DecidableEq, Repr

/-- 第285条：审判时被告人不满十八周岁（<18）不公开审理；经本人及法定代理人同意，所在学校和未成年人保护组织可派代表到场。 -/
@[legal_model] def art285JuvenileClosedTrial :
    LegalModel (Art285JuvenileClosedTrialFacts → Art285JuvenileClosedTrialOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 285, "1"⟩, "审判的时候被告人不满十八周岁的案件，不公开审理。但是，经未成年被告人及其法定代理人同意，未成年被告人所在学校和未成年人保护组织可以派代表到场。"⟩
    "以审判时年龄严格小于18周岁（<18）为强制不公开标准（18周岁整不触发本条强制不公开）；经未成年被告人及法定代理人共同同意，所在学校和未保组织可派代表到场。"
    "区别于第286条以“犯罪的时候不满十八周岁”为基准。"
    (externalFacts := ["审判时被告人实足年龄、未成年被告人及其法定代理人同意。"])
    (fun f =>
      let under18 := strictlyBelow 18 f.ageAtTrial
      ⟨under18, under18.and f.minorAndLegalRepConsented⟩)

/-- 第285条全称充要刻画。 -/
theorem art285_juvenile_closed_trial_iff (f : Art285JuvenileClosedTrialFacts) :
    ((art285JuvenileClosedTrial.expected f).mustCloseTrial = .established ↔
      ∃ a, f.ageAtTrial = some a ∧ a < 18) ∧
    ((art285JuvenileClosedTrial.expected f).mustCloseTrial = .negated ↔
      ∃ a, f.ageAtTrial = some a ∧ 18 ≤ a) ∧
    ((art285JuvenileClosedTrial.expected f).schoolAndProtectionOrgMayAttend = .established ↔
      (∃ a, f.ageAtTrial = some a ∧ a < 18) ∧ f.minorAndLegalRepConsented = .established) ∧
    ((art285JuvenileClosedTrial.expected f).schoolAndProtectionOrgMayAttend = .negated ↔
      (∃ a, f.ageAtTrial = some a ∧ 18 ≤ a) ∨ f.minorAndLegalRepConsented = .negated) := by
  simp [art285JuvenileClosedTrial, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    strictlyBelow_eq_established_iff, strictlyBelow_eq_negated_iff]

/-- 第286条未成年人犯罪记录封存与法定查询例外输入（五年有期徒刑以下即 `≤ 60` 个月）。 -/
@[legal_model] structure Art286RecordSealingFacts where
  ageAtCrime : Option Nat
  sentenceImprisonmentMonths : Option Nat
  judicialCaseHandlingQuery : FactStatus
  authorizedStateRegQuery : FactStatus
  deriving DecidableEq, Repr

/-- 第286条三项输出：应当封存犯罪记录、禁止一般对外提供、允许法定查询且查询单位须保密。 -/
@[legal_auxiliary "第286条犯罪记录封存三输出结构"]
structure Art286RecordSealingOutcome where
  mustSealRecord : FactStatus
  disclosureProhibitedGenerally : FactStatus
  lawfulQueryWithConfidentialityDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第286条第1、2款：犯罪时不满18周岁（<18）且被判处五年有期徒刑以下（≤60月）应当封存犯罪记录；封存后不得对外提供，司法办案或国家规定查询除外且查询单位须保密。 -/
@[legal_model] def art286JuvenileRecordSealing :
    LegalModel (Art286RecordSealingFacts → Art286RecordSealingOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 286, "1"⟩, "犯罪的时候不满十八周岁，被判处五年有期徒刑以下刑罚的，应当对相关犯罪记录予以封存。"⟩
    "犯罪时年龄严格小于18周岁且判处有期徒刑不超过5年（≤60个月，含本数）应当封存犯罪记录；封存后禁止向非例外主体提供，仅允许司法机关办案需要或有关单位依国家规定查询并负有保密义务。"
    "更轻刑种（管制、拘役、单处罚金、免予刑罚等）以 `some 0` 月传入。"
    (supporting := [
      .related ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 286, "2"⟩, "犯罪记录被封存的，不得向任何单位和个人提供，但司法机关为办案需要或者有关单位根据国家规定进行查询的除外。依法进行查询的单位，应当对被封存的犯罪记录的情况予以保密。"⟩
        "第2款禁止提供与法定查询保密义务。"])
    (externalFacts := ["犯罪时实足年龄、判处有期徒刑月数、司法机关办案需要查询、有关单位依国家规定查询。"])
    (fun f =>
      let sealed := (strictlyBelow 18 f.ageAtCrime).and (withinLimit 60 f.sentenceImprisonmentMonths)
      let exQuery := f.judicialCaseHandlingQuery.or f.authorizedStateRegQuery
      ⟨sealed, sealed.and exQuery.not, sealed.and exQuery⟩)

/-- 第286条全称充要刻画。 -/
theorem art286_juvenile_record_sealing_iff (f : Art286RecordSealingFacts) :
    ((art286JuvenileRecordSealing.expected f).mustSealRecord = .established ↔
      (∃ a, f.ageAtCrime = some a ∧ a < 18) ∧ (∃ m, f.sentenceImprisonmentMonths = some m ∧ m ≤ 60)) ∧
    ((art286JuvenileRecordSealing.expected f).mustSealRecord = .negated ↔
      (∃ a, f.ageAtCrime = some a ∧ 18 ≤ a) ∨ (∃ m, f.sentenceImprisonmentMonths = some m ∧ 60 < m)) ∧
    ((art286JuvenileRecordSealing.expected f).disclosureProhibitedGenerally = .established ↔
      (∃ a, f.ageAtCrime = some a ∧ a < 18) ∧ (∃ m, f.sentenceImprisonmentMonths = some m ∧ m ≤ 60) ∧
      f.judicialCaseHandlingQuery = .negated ∧ f.authorizedStateRegQuery = .negated) ∧
    ((art286JuvenileRecordSealing.expected f).disclosureProhibitedGenerally = .negated ↔
      (∃ a, f.ageAtCrime = some a ∧ 18 ≤ a) ∨ (∃ m, f.sentenceImprisonmentMonths = some m ∧ 60 < m) ∨
      f.judicialCaseHandlingQuery = .established ∨ f.authorizedStateRegQuery = .established) ∧
    ((art286JuvenileRecordSealing.expected f).lawfulQueryWithConfidentialityDuty = .established ↔
      (∃ a, f.ageAtCrime = some a ∧ a < 18) ∧ (∃ m, f.sentenceImprisonmentMonths = some m ∧ m ≤ 60) ∧
      (f.judicialCaseHandlingQuery = .established ∨ f.authorizedStateRegQuery = .established)) ∧
    ((art286JuvenileRecordSealing.expected f).lawfulQueryWithConfidentialityDuty = .negated ↔
      (∃ a, f.ageAtCrime = some a ∧ 18 ≤ a) ∨ (∃ m, f.sentenceImprisonmentMonths = some m ∧ 60 < m) ∨
      (f.judicialCaseHandlingQuery = .negated ∧ f.authorizedStateRegQuery = .negated)) := by
  simp [art286JuvenileRecordSealing, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    strictlyBelow_eq_established_iff, strictlyBelow_eq_negated_iff,
    withinLimit_eq_established_iff, withinLimit_eq_negated_iff, and_assoc, or_assoc]

/-- 第287条：办理未成年人刑事案件除本章已有规定外按照本法其他规定进行。 -/
@[legal_model] def art287JuvenileFallbackToGeneral :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 287, "1"⟩, "办理未成年人刑事案件，除本章已有规定的以外，按照本法的其他规定进行。"⟩
    "未成年人刑事案件在第五编第一章无特别规定时适用本法一般规定；本章特别规定优先。"
    "保持特别法优于一般法顺位。"
    (externalFacts := ["办理未成年人刑事案件、本章已有特别规定。"])
    (fun isJuvenileCase hasSpecialChapterRule => isJuvenileCase.and hasSpecialChapterRule.not)

/-- 第287条全称充要刻画。 -/
theorem art287_juvenile_fallback_iff (j s : FactStatus) :
    (art287JuvenileFallbackToGeneral.expected j s = .established ↔ j = .established ∧ s = .negated) ∧
    (art287JuvenileFallbackToGeneral.expected j s = .negated ↔ j = .negated ∨ s = .established) := by
  simp [art287JuvenileFallbackToGeneral, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第289条当事人和解审查与和解协议书制作输入（第288条和解适用范围已由既有模块覆盖，本模块不重复登记）。 -/
@[legal_model] structure Art289ReconciliationReviewFacts where
  partiesReconciled : FactStatus
  opinionsHeard : FactStatus
  voluntaryAndLawfulVerified : FactStatus
  agreementPresidedAndDrafted : FactStatus
  deriving DecidableEq, Repr

/-- 第289条：双方当事人和解的，公检法须听取意见、审查自愿性合法性并主持制作和解协议书。 -/
@[legal_model] def art289ReconciliationReview :
    LegalModel (Art289ReconciliationReviewFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 289, "1"⟩, "双方当事人和解的，公安机关、人民检察院、人民法院应当听取当事人和其他有关人员的意见，对和解的自愿性、合法性进行审查，并主持制作和解协议书。"⟩
    "双方和解后，办案机关须同时完成听取意见、审查自愿性合法性及主持制作和解协议书三项法定审查程序方构成有效和解协议。"
    "第288条适用案件范围另由既有模块核验。"
    (externalFacts := ["双方当事人和解、听取当事人及有关人员意见、审查自愿性与合法性、主持制作和解协议书。"])
    (fun f =>
      f.partiesReconciled.and
        (f.opinionsHeard.and (f.voluntaryAndLawfulVerified.and f.agreementPresidedAndDrafted)))

/-- 第289条全称充要刻画。 -/
theorem art289_reconciliation_review_iff (f : Art289ReconciliationReviewFacts) :
    (art289ReconciliationReview.expected f = .established ↔
      f.partiesReconciled = .established ∧ f.opinionsHeard = .established ∧
      f.voluntaryAndLawfulVerified = .established ∧ f.agreementPresidedAndDrafted = .established) ∧
    (art289ReconciliationReview.expected f = .negated ↔
      f.partiesReconciled = .negated ∨ f.opinionsHeard = .negated ∨
      f.voluntaryAndLawfulVerified = .negated ∨ f.agreementPresidedAndDrafted = .negated) := by
  simp [art289ReconciliationReview, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第290条达成和解协议后三机关从宽处理与不起诉输入。 -/
@[legal_model] structure Art290ReconciliationLeniencyFacts where
  validReconciliationAgreement : FactStatus
  minorOffenseNoPunishmentNeeded : FactStatus
  deriving DecidableEq, Repr

/-- 第290条双输出：公安可提从宽处理建议、检察院可提从宽处罚建议、法院可依法从宽处罚；情节轻微不需要判刑时检察院可作不起诉决定。 -/
@[legal_auxiliary "第290条和解从宽与不起诉双输出结构"]
structure Art290ReconciliationLeniencyOutcome where
  agenciesMayRecommendOrImposeLeniency : FactStatus
  procuratorateMayNonProsecute : FactStatus
  deriving DecidableEq, Repr

/-- 第290条：达成和解协议案件公检法依法从宽建议或处罚，犯罪情节轻微不需要判处刑罚的检察院可以作出不起诉决定。 -/
@[legal_model] def art290ReconciliationLeniency :
    LegalModel (Art290ReconciliationLeniencyFacts → Art290ReconciliationLeniencyOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_001", "2018-10-26", .ordinary 290, "1"⟩, "对于达成和解协议的案件，公安机关可以向人民检察院提出从宽处理的建议。人民检察院可以向人民法院提出从宽处罚的建议；对于犯罪情节轻微，不需要判处刑罚的，可以作出不起诉的决定。人民法院可以依法对被告人从宽处罚。"⟩
    "达成有效和解协议即解锁三机关从宽建议与从宽处罚权限；叠加犯罪情节轻微不需要判处刑罚进一步解锁检察院不起诉裁量权。"
    "从宽与不起诉均为“可以”裁量权，须基于有效和解协议。"
    (externalFacts := ["已达成有效和解协议、犯罪情节轻微不需要判处刑罚。"])
    (fun f => ⟨f.validReconciliationAgreement, f.validReconciliationAgreement.and f.minorOffenseNoPunishmentNeeded⟩)

/-- 第290条全称充要刻画。 -/
theorem art290_reconciliation_leniency_iff (f : Art290ReconciliationLeniencyFacts) :
    ((art290ReconciliationLeniency.expected f).agenciesMayRecommendOrImposeLeniency = .established ↔
      f.validReconciliationAgreement = .established) ∧
    ((art290ReconciliationLeniency.expected f).agenciesMayRecommendOrImposeLeniency = .negated ↔
      f.validReconciliationAgreement = .negated) ∧
    ((art290ReconciliationLeniency.expected f).procuratorateMayNonProsecute = .established ↔
      f.validReconciliationAgreement = .established ∧ f.minorOffenseNoPunishmentNeeded = .established) ∧
    ((art290ReconciliationLeniency.expected f).procuratorateMayNonProsecute = .negated ↔
      f.validReconciliationAgreement = .negated ∨ f.minorOffenseNoPunishmentNeeded = .negated) := by
  simp [art290ReconciliationLeniency, FactStatus.and_eq_established_iff, and_eq_negated_iff]

end CnLaw.Semantics.Procedural.CriminalProcedurePart2.JuvenileAndReconciliation
