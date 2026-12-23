import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Economic.AgriculturalMechanization.GeneralAndResearch

/-!
# 《中华人民共和国农业机械化促进法》质量标准、推广服务与扶持保障（第11—13、17、19、22—26、29条）

- **正式法名与标识**：《中华人民共和国农业机械化促进法》（`cn_05_036`）
- **文本版别**：2004-11-01 起施行，依据 2018-10-26 修正并施行文本（核对镜像 `lexifina/china-law@8cfb75cfc5/法律/农业机械化促进法`）
- **本模块覆盖条款**：第11条、第12条（第1—2款）、第13条（第1—2款）、第17条、第19条（第1—2款）、第22条、第23条、第24条、第25条、第26条（第1—2款）、第29条（第1—2款）
  （第14—16、18、20—21条已见 `QualityAndUse`；第27—28条已见 `Subsidies`）
- **关键法律边界与解释分歧**：
  1. **第12条第2款“投诉情况和实际需要”与“四维度调查并公布结果”双轴边界**：条文“根据农业机械使用者的投诉情况和农业生产的实际需要”存在合取（两者兼具）与析取（具备其一）两种启动读法；“就……适用性、安全性、可靠性和售后服务状况进行调查，并公布调查结果”亦需严格区分“拟调查事项落入四类法定列举范围”与“四项维度调查内容均已核实开展”，并将“并公布调查结果”建构为独立输入与分立输出要件（未公布不得确立完整公布履职）。本模块通过 `Interpretation.Candidate`（双轴四组合均标注 `.unverified`）并列登记候选解释，分别证明启动轴与维度轴的非空 `DisagreeOn`，并证成单维度（其余维度否定或待核）且结果未公布时的区分算例；
  2. **第13条第1款 vs 第2款主体不对称**：第1款质量与售后服务义务同时约束生产者与销售者，第2款机具本体安全防护装置、警示标志及中文警示说明义务仅指向农业机械生产者；
  3. **第23条“无偿”与第24条“免费重新修理”、第29条第2款“免费提供信息服务”精确金额边界**：收费额采用 `Option Nat`（单位：分），`some 0` 确立免费、`some (n+1)` 否定免费、`none` 保持未定；
  4. **第22条/第29条第1款（各级/地方各级政府）vs 第17条/第29条第2款（县级以上）行政层级边界**。
-/

namespace CnLaw.Semantics.Economic.AgriculturalMechanization.StandardsAndServices

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.Semantics.Economic.AgriculturalMechanization.GeneralAndResearch

@[legal_auxiliary "收费额（单位：分）是否为零的三值核验辅助函数；未知金额保持未定，不折叠为零"]
def feeIsZero : Option Nat → FactStatus
  | some 0 => .established
  | some (_ + 1) => .negated
  | none => .undetermined

@[legal_auxiliary "收费额（单位：分）是否严格大于零的三值核验辅助函数；未知金额保持未定"]
def feeIsPositive : Option Nat → FactStatus
  | some 0 => .negated
  | some (_ + 1) => .established
  | none => .undetermined

/-! ## 第十一条：农业机械化标准体系与强制执行技术规范 -/

/-- 第十一条第一句明列的农业机械化标准类别。 -/
@[legal_model, legal_non_action] inductive StandardDomain where
  | productQuality
  | repairQuality
  | operationQuality
  deriving DecidableEq, Repr

/-- 第十一条第二句触发强制执行技术规范的三类技术要求事项。 -/
@[legal_model, legal_non_action] inductive MandatorySpecGround where
  | personalSafety
  | agriProductQualitySafety
  | environmentalProtection
  deriving DecidableEq, Repr

@[legal_model] def art11StandardDomains : LegalModel (List StandardDomain) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 11, "1"⟩, "国家加强农业机械化标准体系建设，制定和完善农业机械产品质量、维修质量和作业质量等标准。对农业机械产品涉及人身安全、农产品质量安全和环境保护的技术要求，应当按照有关法律、行政法规的规定制定强制执行的技术规范。"⟩ : SourceText).literalModel
    "第十一条首句列明产品质量、维修质量与作业质量三类农业机械化标准（“等标准”保留其他标准空间）。"
    "仅列明首句三类标准领域，具体强制性与推荐性标准层级依标准化法及本条次句确定。"
    [.productQuality, .repairQuality, .operationQuality]

@[legal_model] def art11StandardDomainsMapping : EnumerationMapping art11StandardDomains :=
  art11StandardDomains.mapAtoms
    [("产品质量", .productQuality), ("维修质量", .repairQuality), ("作业质量", .operationQuality)]

@[legal_model] def art11MandatorySpecGrounds : LegalModel (List MandatorySpecGround) :=
  art11StandardDomains.withExpected
    [.personalSafety, .agriProductQualitySafety, .environmentalProtection]
    "第十一条次句规定农业机械产品涉及人身安全、农产品质量安全或环境保护任一技术要求时，应当制定强制执行的技术规范。"
    "本条强制执行技术规范与第十五条第二款禁售规则及第三十条法律责任衔接。"

@[legal_model] def art11MandatorySpecGroundsMapping : EnumerationMapping art11MandatorySpecGrounds :=
  art11MandatorySpecGrounds.mapAtoms
    [("人身安全", .personalSafety), ("农产品质量安全", .agriProductQualitySafety), ("环境保护", .environmentalProtection)]

/-- 第十一条：核验标准体系建设对象及强制执行技术规范触发与依法制定状态。
返回二元组 `(mandatorySpecRequired, lawfullyFormulated)`。 -/
@[legal_model] def art11MandatorySpecDuty :
    LegalModel (FactStatus → (MandatorySpecGround → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  art11MandatorySpecGrounds.withExpected
    (fun isAgriMachProduct grounds followsLawAndAdminReg =>
      let required := isAgriMachProduct.and (anyFact (art11MandatorySpecGrounds.expected.map grounds))
      (required, required.and followsLawAndAdminReg))
    "属于农业机械产品且涉及人身安全、农产品质量安全或环境保护技术要求之一时，触发制定强制执行技术规范的义务；须依有关法律、行政法规制定。"
    "不涉及三类事项时不触发强制执行规范义务，但仍可纳入首句一般标准体系。"

theorem art11_mandatory_spec_iff (prod lawReg : FactStatus) (g : MandatorySpecGround → FactStatus) :
    ((art11MandatorySpecDuty.expected prod g lawReg).1 = .established ↔
      prod = .established ∧
      (g .personalSafety = .established ∨ g .agriProductQualitySafety = .established ∨
        g .environmentalProtection = .established)) ∧
    ((art11MandatorySpecDuty.expected prod g lawReg).1 = .negated ↔
      prod = .negated ∨
      (g .personalSafety = .negated ∧ g .agriProductQualitySafety = .negated ∧
        g .environmentalProtection = .negated)) ∧
    ((art11MandatorySpecDuty.expected prod g lawReg).2 = .established ↔
      (prod = .established ∧
        (g .personalSafety = .established ∨ g .agriProductQualitySafety = .established ∨
          g .environmentalProtection = .established)) ∧ lawReg = .established) ∧
    ((art11MandatorySpecDuty.expected prod g lawReg).2 = .negated ↔
      (prod = .negated ∨
        (g .personalSafety = .negated ∧ g .agriProductQualitySafety = .negated ∧
          g .environmentalProtection = .negated)) ∨ lawReg = .negated) := by
  simp [art11MandatorySpecDuty, art11MandatorySpecGrounds, art11StandardDomains,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art11_env_protection_alone_triggers_mandatory (lawReg : FactStatus) :
    art11MandatorySpecDuty.expected .established
      (fun g => if g = .environmentalProtection then .established else .negated)
      lawReg = (.established, lawReg) := by
  cases lawReg <;> decide

/-! ## 第十二条：市场监督管理部门质量抽查 vs 农业/农机部门在用农机调查（含多解释对照） -/

/-- 第十二条第一款：市场监督管理部门依法组织农机产品质量监督抽查与市场监管职责。 -/
@[legal_model] def art12MarketSupervisionCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 12, "1"⟩, "市场监督管理部门应当依法组织对农业机械产品质量的监督抽查，加强对农业机械产品市场的监督管理工作。"⟩ : SourceText).literalModel
    "仅市场监督管理部门承担第十二条第一款依法组织产品质量监督抽查并加强市场监督管理的法定职责。"
    "2018年修正将原“产品质量监督部门”修改为“市场监督管理部门”；非市场监管部门不承担本款监督抽查职责。"
    (fun isMarketSupervisionDept accordingToLaw organizesSpotCheck strengthensSupervision =>
      FactStatus.all
        [isMarketSupervisionDept, accordingToLaw, organizesSpotCheck, strengthensSupervision])

theorem art12_para1_iff (m l s k : FactStatus) :
    (art12MarketSupervisionCheck.expected m l s k = .established ↔
      m = .established ∧ l = .established ∧ s = .established ∧ k = .established) ∧
    (art12MarketSupervisionCheck.expected m l s k = .negated ↔
      m = .negated ∨ l = .negated ∨ s = .negated ∨ k = .negated) := by
  simp [art12MarketSupervisionCheck, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff]

/-- 第十二条第二款明列有权组织在用特定种类农机调查的部门类别。 -/
@[legal_model, legal_non_action] inductive InUseSurveyAuthority where
  | stateCouncilAgriDept
  | provincialAgriMechDept
  deriving DecidableEq, Repr

/-- 第十二条第二款明列的在用农机调查四个评价维度（相较第十六条第二款多出“售后服务状况”）。 -/
@[legal_model, legal_non_action] inductive InUseSurveyDimension where
  | suitability
  | safety
  | reliability
  | afterSalesService
  deriving DecidableEq, Repr

@[legal_model] def art12SurveyAuthorities : LegalModel (List InUseSurveyAuthority) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 12, "2"⟩, "国务院农业行政主管部门和省级人民政府主管农业机械化工作的部门根据农业机械使用者的投诉情况和农业生产的实际需要，可以组织对在用的特定种类农业机械产品的适用性、安全性、可靠性和售后服务状况进行调查，并公布调查结果。"⟩ : SourceText).literalModel
    "第十二条第二款仅授权国务院农业行政主管部门与省级人民政府主管农业机械化工作的部门组织在用特定种类农机调查并公布结果。"
    "市县级农机主管部门与市场监管部门不在本款授权主体范围内。"
    [.stateCouncilAgriDept, .provincialAgriMechDept]

@[legal_model] def art12SurveyAuthoritiesMapping : EnumerationMapping art12SurveyAuthorities :=
  art12SurveyAuthorities.mapAtoms
    [("国务院农业行政主管部门", .stateCouncilAgriDept),
     ("省级人民政府主管农业机械化工作的部门", .provincialAgriMechDept)]

@[legal_model] def art12SurveyDimensions : LegalModel (List InUseSurveyDimension) :=
  art12SurveyAuthorities.withExpected
    [.suitability, .safety, .reliability, .afterSalesService]
    "第十二条第二款调查内容包括适用性、安全性、可靠性与售后服务状况四项。"
    "仅列明本款四项法定调查维度；与第十六条第二款定型检测（三项，不含售后服务状况）适用阶段不同。"

@[legal_model] def art12SurveyDimensionsMapping : EnumerationMapping art12SurveyDimensions :=
  art12SurveyDimensions.mapAtoms
    [("适用性", .suitability), ("安全性", .safety),
     ("可靠性", .reliability), ("售后服务状况", .afterSalesService)]

/-- 第十二条第二款在用农机调查的统一案件输入结构（供双轴候选解释共享）：
- `authority`：实施主体是否属国务院农业行政主管部门或省级农机主管部门；
- `hasUserComplaints` / `hasProductionNeed`：使用者投诉情况与农业生产实际需要；
- `isInUseSpecificCategory`：对象是否属在用的特定种类农业机械产品；
- `dimensions`：适用性、安全性、可靠性、售后服务状况四项法定维度各自的调查核实状态；
- `resultsPublished`：是否已履行“并公布调查结果”的公开义务。 -/
@[legal_model] structure InUseSurveyCase where
  authority : InUseSurveyAuthority → FactStatus
  hasUserComplaints : FactStatus
  hasProductionNeed : FactStatus
  isInUseSpecificCategory : FactStatus
  dimensions : InUseSurveyDimension → FactStatus
  resultsPublished : FactStatus

/-- 第十二条第二款在特定启动条件读法下，分立表达“列举范围 / 全四维调查”与“并公布调查结果”四项状态：
- `scopedSurvey`：拟调查事项落入四类法定列举范围（任一维度确立）时的调查成立状态；
- `scopedSurveyPublished`：上述列举范围专项调查且已履行“并公布调查结果”义务的完整状态；
- `fullFourDimSurvey`：适用性、安全性、可靠性与售后服务状况四项维度均已核实开展的调查状态；
- `fullFourDimPublished`：四项维度均已核实开展调查且已履行“并公布调查结果”义务的完整履职状态。 -/
@[legal_model] structure InUseSurveyReadingOutcome where
  scopedSurvey : FactStatus
  scopedSurveyPublished : FactStatus
  fullFourDimSurvey : FactStatus
  fullFourDimPublished : FactStatus
  deriving DecidableEq, Repr

/-- 第十二条第二款并行核验输出：按“投诉情况和实际需要”的合取读法（`conjunctive`）与析取读法（`disjunctive`）
分别输出列举范围调查、全四维调查及其各自公布结果后的分立状态。 -/
@[legal_model] structure InUseSurveyReadings where
  conjunctive : InUseSurveyReadingOutcome
  disjunctive : InUseSurveyReadingOutcome
  deriving DecidableEq, Repr

/-- 第十二条第二款在用农机调查双轴并行模型：
- 启动依据轴（“投诉情况和实际需要”）：`conjunctive` 要求两者兼具，`disjunctive` 具备其一即可；
- 调查维度轴（“适用性、安全性、可靠性和售后服务状况”）：`scopedSurvey*` 仅核验拟调查事项属于四类法定列举范围（`anyFact`），
  `fullFourDim*` 核验全部四项维度均已核实开展（`FactStatus.all`）；
- 结果公布要件（“并公布调查结果”）：通过独立输入 `resultsPublished` 与分立输出 `*Published` 显式核验，
  未公布调查结果在任一读法下均不确立完整公布履职，公布状态未知时保持 `.undetermined`。 -/
@[legal_model] def art12InUseSurvey : LegalModel (InUseSurveyCase → InUseSurveyReadings) :=
  art12SurveyAuthorities.withExpected
    (fun c =>
      let auth := anyFact (art12SurveyAuthorities.expected.map c.authority)
      let dimAny := anyFact (art12SurveyDimensions.expected.map c.dimensions)
      let dimAll := FactStatus.all (art12SurveyDimensions.expected.map c.dimensions)
      let mkOutcome (trig : FactStatus) : InUseSurveyReadingOutcome :=
        let scopedStatus := FactStatus.all [trig, auth, c.isInUseSpecificCategory, dimAny]
        let fullStatus := FactStatus.all [trig, auth, c.isInUseSpecificCategory, dimAll]
        ⟨scopedStatus, scopedStatus.and c.resultsPublished, fullStatus, fullStatus.and c.resultsPublished⟩
      ⟨mkOutcome (c.hasUserComplaints.and c.hasProductionNeed),
       mkOutcome (c.hasUserComplaints.or c.hasProductionNeed)⟩)
    "第十二条第二款并行区分（1）“投诉情况和实际需要”合取/析取双启动读法；（2）拟调查事项属四类法定列举范围（任一维度）与四项维度全部核实开展（合取）两层调查输出；（3）“并公布调查结果”独立公开要件，且均限定国务院农业行政主管部门或省级农机主管部门对在用特定种类农机实施。"
    "启动依据连接词与维度覆盖范围的四组组合均作为待法学复核的未核验候选保留，不预设单一排他口径；未公布调查结果在任一读法下均不确立公布后完整履职。"

/-- 第十二条第二款双轴四组合 `Interpretation.Candidate` 登记结构（均标注 `.unverified`）：
并列保留“投诉情况和实际需要”合取/析取与“四项调查维度”全四维合取/列举范围专项析取四组候选读法，
四项候选在完整履职口径下均要求已履行“并公布调查结果”义务。 -/
@[legal_model] structure InUseSurveyCandidateSet where
  conjunctiveFullFourDim : Candidate InUseSurveyCase
  disjunctiveFullFourDim : Candidate InUseSurveyCase
  conjunctiveScoped : Candidate InUseSurveyCase
  disjunctiveScoped : Candidate InUseSurveyCase

@[legal_model] def art12SurveyCandidates : LegalModel InUseSurveyCandidateSet :=
  art12InUseSurvey.withExpected
    { conjunctiveFullFourDim :=
        { id := "cn_05_036_art12p2_conjunctive_full_four_dim"
          provisionId := "cn_05_036#art12.2"
          methods := [.literal]
          basis := { kind := .statutoryText
                     sourceTitle := "中华人民共和国农业机械化促进法（2018修正）第12条第2款"
                     effectiveDate := some 20181026
                     scopeNote := "严格文义双合取读法：投诉情况与实际需要均须具备，四项调查维度均须开展，且已公布调查结果。" }
          status := .unverified
          applies := fun _ => True
          holds := fun c => (art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .established }
      disjunctiveFullFourDim :=
        { id := "cn_05_036_art12p2_disjunctive_full_four_dim"
          provisionId := "cn_05_036#art12.2"
          methods := [.literal, .purposive]
          basis := { kind := .statutoryText
                     sourceTitle := "中华人民共和国农业机械化促进法（2018修正）第12条第2款"
                     effectiveDate := some 20181026
                     scopeNote := "启动依据析取＋全四维合取读法：投诉情况或实际需要具备其一即可，仍须开展四维度调查并公布结果。" }
          status := .unverified
          applies := fun _ => True
          holds := fun c => (art12InUseSurvey.expected c).disjunctive.fullFourDimPublished = .established }
      conjunctiveScoped :=
        { id := "cn_05_036_art12p2_conjunctive_scoped"
          provisionId := "cn_05_036#art12.2"
          methods := [.literal, .purposive]
          basis := { kind := .statutoryText
                     sourceTitle := "中华人民共和国农业机械化促进法（2018修正）第12条第2款"
                     effectiveDate := some 20181026
                     scopeNote := "启动依据合取＋专项范围析取读法：投诉情况与实际需要均须具备，就四类列举维度中的专项事项调查并公布结果。" }
          status := .unverified
          applies := fun _ => True
          holds := fun c => (art12InUseSurvey.expected c).conjunctive.scopedSurveyPublished = .established }
      disjunctiveScoped :=
        { id := "cn_05_036_art12p2_disjunctive_scoped"
          provisionId := "cn_05_036#art12.2"
          methods := [.literal, .purposive]
          basis := { kind := .statutoryText
                     sourceTitle := "中华人民共和国农业机械化促进法（2018修正）第12条第2款"
                     effectiveDate := some 20181026
                     scopeNote := "双析取专项读法：投诉情况或实际需要具备其一即可，就四类列举维度中的专项事项调查并公布结果。" }
          status := .unverified
          applies := fun _ => True
          holds := fun c => (art12InUseSurvey.expected c).disjunctive.scopedSurveyPublished = .established } }

/-- 第十二条第二款全称刻画与双轴精确分歧域定理：分别全称刻画合取/析取启动读法下
`scopedSurvey`、`scopedSurveyPublished`、`fullFourDimSurvey`、`fullFourDimPublished` 共八项输出的
确立与否定充要条件（由三值排中自动锁定全部未定输入不被折叠为否定），并给出启动轴与维度轴的精确分歧域。 -/
theorem art12_para2_iff_and_disagreement_domain (c : InUseSurveyCase) :
    let authOk := c.authority .stateCouncilAgriDept = .established ∨
                  c.authority .provincialAgriMechDept = .established
    let authNeg := c.authority .stateCouncilAgriDept = .negated ∧
                   c.authority .provincialAgriMechDept = .negated
    let dimAnyOk := c.dimensions .suitability = .established ∨
                    c.dimensions .safety = .established ∨
                    c.dimensions .reliability = .established ∨
                    c.dimensions .afterSalesService = .established
    let dimAnyNeg := c.dimensions .suitability = .negated ∧
                     c.dimensions .safety = .negated ∧
                     c.dimensions .reliability = .negated ∧
                     c.dimensions .afterSalesService = .negated
    let dimAllOk := c.dimensions .suitability = .established ∧
                    c.dimensions .safety = .established ∧
                    c.dimensions .reliability = .established ∧
                    c.dimensions .afterSalesService = .established
    let dimAllNeg := c.dimensions .suitability = .negated ∨
                     c.dimensions .safety = .negated ∨
                     c.dimensions .reliability = .negated ∨
                     c.dimensions .afterSalesService = .negated
    let trigConjOk := c.hasUserComplaints = .established ∧ c.hasProductionNeed = .established
    let trigConjNeg := c.hasUserComplaints = .negated ∨ c.hasProductionNeed = .negated
    let trigDisjOk := c.hasUserComplaints = .established ∨ c.hasProductionNeed = .established
    let trigDisjNeg := c.hasUserComplaints = .negated ∧ c.hasProductionNeed = .negated
    ((art12InUseSurvey.expected c).conjunctive.scopedSurvey = .established ↔
      trigConjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAnyOk) ∧
    ((art12InUseSurvey.expected c).conjunctive.scopedSurvey = .negated ↔
      trigConjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAnyNeg) ∧
    ((art12InUseSurvey.expected c).conjunctive.scopedSurveyPublished = .established ↔
      (trigConjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAnyOk) ∧
      c.resultsPublished = .established) ∧
    ((art12InUseSurvey.expected c).conjunctive.scopedSurveyPublished = .negated ↔
      (trigConjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAnyNeg) ∨
      c.resultsPublished = .negated) ∧
    ((art12InUseSurvey.expected c).conjunctive.fullFourDimSurvey = .established ↔
      trigConjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAllOk) ∧
    ((art12InUseSurvey.expected c).conjunctive.fullFourDimSurvey = .negated ↔
      trigConjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAllNeg) ∧
    ((art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .established ↔
      (trigConjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAllOk) ∧
      c.resultsPublished = .established) ∧
    ((art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .negated ↔
      (trigConjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAllNeg) ∨
      c.resultsPublished = .negated) ∧
    ((art12InUseSurvey.expected c).disjunctive.scopedSurvey = .established ↔
      trigDisjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAnyOk) ∧
    ((art12InUseSurvey.expected c).disjunctive.scopedSurvey = .negated ↔
      trigDisjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAnyNeg) ∧
    ((art12InUseSurvey.expected c).disjunctive.scopedSurveyPublished = .established ↔
      (trigDisjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAnyOk) ∧
      c.resultsPublished = .established) ∧
    ((art12InUseSurvey.expected c).disjunctive.scopedSurveyPublished = .negated ↔
      (trigDisjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAnyNeg) ∨
      c.resultsPublished = .negated) ∧
    ((art12InUseSurvey.expected c).disjunctive.fullFourDimSurvey = .established ↔
      trigDisjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAllOk) ∧
    ((art12InUseSurvey.expected c).disjunctive.fullFourDimSurvey = .negated ↔
      trigDisjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAllNeg) ∧
    ((art12InUseSurvey.expected c).disjunctive.fullFourDimPublished = .established ↔
      (trigDisjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAllOk) ∧
      c.resultsPublished = .established) ∧
    ((art12InUseSurvey.expected c).disjunctive.fullFourDimPublished = .negated ↔
      (trigDisjNeg ∨ authNeg ∨ c.isInUseSpecificCategory = .negated ∨ dimAllNeg) ∨
      c.resultsPublished = .negated) ∧
    (((art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .established ↔
      (art12InUseSurvey.expected c).disjunctive.fullFourDimPublished = .established) ↔
      ¬ (authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAllOk ∧
         c.resultsPublished = .established ∧
         ((c.hasUserComplaints = .established ∧ c.hasProductionNeed ≠ .established) ∨
          (c.hasProductionNeed = .established ∧ c.hasUserComplaints ≠ .established)))) ∧
    (((art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .established ↔
      (art12InUseSurvey.expected c).conjunctive.scopedSurveyPublished = .established) ↔
      ¬ (trigConjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧
         c.resultsPublished = .established ∧ dimAnyOk ∧ ¬ dimAllOk)) := by
  dsimp only
  have hcs : (art12InUseSurvey.expected c).conjunctive.scopedSurvey = .established ↔
      (c.hasUserComplaints = .established ∧ c.hasProductionNeed = .established) ∧
      (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
      c.isInUseSpecificCategory = .established ∧
      (c.dimensions .suitability = .established ∨ c.dimensions .safety = .established ∨
       c.dimensions .reliability = .established ∨ c.dimensions .afterSalesService = .established) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, anyFact, factStatus_or_eq_established_iff]
  have hcsN : (art12InUseSurvey.expected c).conjunctive.scopedSurvey = .negated ↔
      (c.hasUserComplaints = .negated ∨ c.hasProductionNeed = .negated) ∨
      (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
      c.isInUseSpecificCategory = .negated ∨
      (c.dimensions .suitability = .negated ∧ c.dimensions .safety = .negated ∧
       c.dimensions .reliability = .negated ∧ c.dimensions .afterSalesService = .negated) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, factStatus_and_eq_negated_iff, anyFact, FactStatus.or_eq_negated_iff]
  have hcsp : (art12InUseSurvey.expected c).conjunctive.scopedSurveyPublished = .established ↔
      ((c.hasUserComplaints = .established ∧ c.hasProductionNeed = .established) ∧
        (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
        c.isInUseSpecificCategory = .established ∧
        (c.dimensions .suitability = .established ∨ c.dimensions .safety = .established ∨
         c.dimensions .reliability = .established ∨ c.dimensions .afterSalesService = .established)) ∧
      c.resultsPublished = .established := by
    simpa [art12InUseSurvey, LegalModel.withExpected, FactStatus.and_eq_established_iff] using
      and_congr hcs Iff.rfl
  have hcspN : (art12InUseSurvey.expected c).conjunctive.scopedSurveyPublished = .negated ↔
      ((c.hasUserComplaints = .negated ∨ c.hasProductionNeed = .negated) ∨
        (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
        c.isInUseSpecificCategory = .negated ∨
        (c.dimensions .suitability = .negated ∧ c.dimensions .safety = .negated ∧
         c.dimensions .reliability = .negated ∧ c.dimensions .afterSalesService = .negated)) ∨
      c.resultsPublished = .negated := by
    simpa [art12InUseSurvey, LegalModel.withExpected, factStatus_and_eq_negated_iff] using
      or_congr hcsN Iff.rfl
  have hcf : (art12InUseSurvey.expected c).conjunctive.fullFourDimSurvey = .established ↔
      (c.hasUserComplaints = .established ∧ c.hasProductionNeed = .established) ∧
      (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
      c.isInUseSpecificCategory = .established ∧
      (c.dimensions .suitability = .established ∧ c.dimensions .safety = .established ∧
       c.dimensions .reliability = .established ∧ c.dimensions .afterSalesService = .established) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, anyFact, factStatus_or_eq_established_iff]
  have hcfN : (art12InUseSurvey.expected c).conjunctive.fullFourDimSurvey = .negated ↔
      (c.hasUserComplaints = .negated ∨ c.hasProductionNeed = .negated) ∨
      (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
      c.isInUseSpecificCategory = .negated ∨
      (c.dimensions .suitability = .negated ∨ c.dimensions .safety = .negated ∨
       c.dimensions .reliability = .negated ∨ c.dimensions .afterSalesService = .negated) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, factStatus_and_eq_negated_iff, anyFact, FactStatus.or_eq_negated_iff]
  have hcfp : (art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .established ↔
      ((c.hasUserComplaints = .established ∧ c.hasProductionNeed = .established) ∧
        (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
        c.isInUseSpecificCategory = .established ∧
        (c.dimensions .suitability = .established ∧ c.dimensions .safety = .established ∧
         c.dimensions .reliability = .established ∧ c.dimensions .afterSalesService = .established)) ∧
      c.resultsPublished = .established := by
    simpa [art12InUseSurvey, LegalModel.withExpected, FactStatus.and_eq_established_iff] using
      and_congr hcf Iff.rfl
  have hcfpN : (art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .negated ↔
      ((c.hasUserComplaints = .negated ∨ c.hasProductionNeed = .negated) ∨
        (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
        c.isInUseSpecificCategory = .negated ∨
        (c.dimensions .suitability = .negated ∨ c.dimensions .safety = .negated ∨
         c.dimensions .reliability = .negated ∨ c.dimensions .afterSalesService = .negated)) ∨
      c.resultsPublished = .negated := by
    simpa [art12InUseSurvey, LegalModel.withExpected, factStatus_and_eq_negated_iff] using
      or_congr hcfN Iff.rfl
  have hds : (art12InUseSurvey.expected c).disjunctive.scopedSurvey = .established ↔
      (c.hasUserComplaints = .established ∨ c.hasProductionNeed = .established) ∧
      (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
      c.isInUseSpecificCategory = .established ∧
      (c.dimensions .suitability = .established ∨ c.dimensions .safety = .established ∨
       c.dimensions .reliability = .established ∨ c.dimensions .afterSalesService = .established) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, anyFact, factStatus_or_eq_established_iff]
  have hdsN : (art12InUseSurvey.expected c).disjunctive.scopedSurvey = .negated ↔
      (c.hasUserComplaints = .negated ∧ c.hasProductionNeed = .negated) ∨
      (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
      c.isInUseSpecificCategory = .negated ∨
      (c.dimensions .suitability = .negated ∧ c.dimensions .safety = .negated ∧
       c.dimensions .reliability = .negated ∧ c.dimensions .afterSalesService = .negated) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, factStatus_and_eq_negated_iff, anyFact, FactStatus.or_eq_negated_iff]
  have hdsp : (art12InUseSurvey.expected c).disjunctive.scopedSurveyPublished = .established ↔
      ((c.hasUserComplaints = .established ∨ c.hasProductionNeed = .established) ∧
        (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
        c.isInUseSpecificCategory = .established ∧
        (c.dimensions .suitability = .established ∨ c.dimensions .safety = .established ∨
         c.dimensions .reliability = .established ∨ c.dimensions .afterSalesService = .established)) ∧
      c.resultsPublished = .established := by
    simpa [art12InUseSurvey, LegalModel.withExpected, FactStatus.and_eq_established_iff] using
      and_congr hds Iff.rfl
  have hdspN : (art12InUseSurvey.expected c).disjunctive.scopedSurveyPublished = .negated ↔
      ((c.hasUserComplaints = .negated ∧ c.hasProductionNeed = .negated) ∨
        (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
        c.isInUseSpecificCategory = .negated ∨
        (c.dimensions .suitability = .negated ∧ c.dimensions .safety = .negated ∧
         c.dimensions .reliability = .negated ∧ c.dimensions .afterSalesService = .negated)) ∨
      c.resultsPublished = .negated := by
    simpa [art12InUseSurvey, LegalModel.withExpected, factStatus_and_eq_negated_iff] using
      or_congr hdsN Iff.rfl
  have hdf : (art12InUseSurvey.expected c).disjunctive.fullFourDimSurvey = .established ↔
      (c.hasUserComplaints = .established ∨ c.hasProductionNeed = .established) ∧
      (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
      c.isInUseSpecificCategory = .established ∧
      (c.dimensions .suitability = .established ∧ c.dimensions .safety = .established ∧
       c.dimensions .reliability = .established ∧ c.dimensions .afterSalesService = .established) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, FactStatus.and_eq_established_iff, anyFact, factStatus_or_eq_established_iff]
  have hdfN : (art12InUseSurvey.expected c).disjunctive.fullFourDimSurvey = .negated ↔
      (c.hasUserComplaints = .negated ∧ c.hasProductionNeed = .negated) ∨
      (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
      c.isInUseSpecificCategory = .negated ∨
      (c.dimensions .suitability = .negated ∨ c.dimensions .safety = .negated ∨
       c.dimensions .reliability = .negated ∨ c.dimensions .afterSalesService = .negated) := by
    simp [art12InUseSurvey, art12SurveyAuthorities, art12SurveyDimensions,
      LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
      FactStatus.all, factStatus_and_eq_negated_iff, anyFact, FactStatus.or_eq_negated_iff]
  have hdfp : (art12InUseSurvey.expected c).disjunctive.fullFourDimPublished = .established ↔
      ((c.hasUserComplaints = .established ∨ c.hasProductionNeed = .established) ∧
        (c.authority .stateCouncilAgriDept = .established ∨ c.authority .provincialAgriMechDept = .established) ∧
        c.isInUseSpecificCategory = .established ∧
        (c.dimensions .suitability = .established ∧ c.dimensions .safety = .established ∧
         c.dimensions .reliability = .established ∧ c.dimensions .afterSalesService = .established)) ∧
      c.resultsPublished = .established := by
    simpa [art12InUseSurvey, LegalModel.withExpected, FactStatus.and_eq_established_iff] using
      and_congr hdf Iff.rfl
  have hdfpN : (art12InUseSurvey.expected c).disjunctive.fullFourDimPublished = .negated ↔
      ((c.hasUserComplaints = .negated ∧ c.hasProductionNeed = .negated) ∨
        (c.authority .stateCouncilAgriDept = .negated ∧ c.authority .provincialAgriMechDept = .negated) ∨
        c.isInUseSpecificCategory = .negated ∨
        (c.dimensions .suitability = .negated ∨ c.dimensions .safety = .negated ∨
         c.dimensions .reliability = .negated ∨ c.dimensions .afterSalesService = .negated)) ∨
      c.resultsPublished = .negated := by
    simpa [art12InUseSurvey, LegalModel.withExpected, factStatus_and_eq_negated_iff] using
      or_congr hdfN Iff.rfl
  refine ⟨hcs, hcsN, hcsp, hcspN, hcf, hcfN, hcfp, hcfpN,
    hds, hdsN, hdsp, hdspN, hdf, hdfN, hdfp, hdfpN, ?_, ?_⟩
  · rw [hcfp, hdfp]
    constructor
    · intro heq hbad
      rcases hbad with ⟨ha, hu, hd, hp, (⟨hc, hn⟩ | ⟨hn, hc⟩)⟩
      · exact hn (heq.2 ⟨⟨Or.inl hc, ha, hu, hd⟩, hp⟩).1.1.2
      · exact hc (heq.2 ⟨⟨Or.inr hn, ha, hu, hd⟩, hp⟩).1.1.1
    · intro hnobad
      constructor
      · rintro ⟨⟨⟨hc, _⟩, ha, hu, hd⟩, hp⟩
        exact ⟨⟨Or.inl hc, ha, hu, hd⟩, hp⟩
      · rintro ⟨⟨hc | hn, ha, hu, hd⟩, hp⟩
        · by_cases hneed : c.hasProductionNeed = .established
          · exact ⟨⟨⟨hc, hneed⟩, ha, hu, hd⟩, hp⟩
          · exact absurd ⟨ha, hu, hd, hp, Or.inl ⟨hc, hneed⟩⟩ hnobad
        · by_cases hcomp : c.hasUserComplaints = .established
          · exact ⟨⟨⟨hcomp, hn⟩, ha, hu, hd⟩, hp⟩
          · exact absurd ⟨ha, hu, hd, hp, Or.inr ⟨hn, hcomp⟩⟩ hnobad
  · rw [hcfp, hcsp]
    constructor
    · intro heq hbad
      rcases hbad with ⟨ht, ha, hu, hp, hdAny, hnotAll⟩
      exact hnotAll (heq.2 ⟨⟨ht, ha, hu, hdAny⟩, hp⟩).1.2.2.2
    · intro hnobad
      constructor
      · rintro ⟨⟨ht, ha, hu, hsuit, _, _, _⟩, hp⟩
        exact ⟨⟨ht, ha, hu, Or.inl hsuit⟩, hp⟩
      · rintro ⟨⟨ht, ha, hu, hdAny⟩, hp⟩
        by_cases hall :
            c.dimensions .suitability = .established ∧ c.dimensions .safety = .established ∧
            c.dimensions .reliability = .established ∧ c.dimensions .afterSalesService = .established
        · exact ⟨⟨ht, ha, hu, hall⟩, hp⟩
        · exact absurd ⟨ht, ha, hu, hp, hdAny, hall⟩ hnobad

/-- 第十二条第二款未定事实保真：（1）投诉与需要均未定时全部八项输出保持 `.undetermined`；
（2）调查完成但结果公布情况未定时，调查项确立而公布项保持 `.undetermined` 不折叠为否定。 -/
theorem art12_para2_undetermined_preserved :
    let cTriggerUndet : InUseSurveyCase :=
      { authority := fun a => if a = .stateCouncilAgriDept then .established else .negated
        hasUserComplaints := .undetermined
        hasProductionNeed := .undetermined
        isInUseSpecificCategory := .established
        dimensions := fun _ => .established
        resultsPublished := .established }
    let cPubUndet : InUseSurveyCase :=
      { authority := fun a => if a = .stateCouncilAgriDept then .established else .negated
        hasUserComplaints := .established
        hasProductionNeed := .established
        isInUseSpecificCategory := .established
        dimensions := fun _ => .established
        resultsPublished := .undetermined }
    art12InUseSurvey.expected cTriggerUndet =
      ⟨⟨.undetermined, .undetermined, .undetermined, .undetermined⟩,
       ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩⟩ ∧
    art12InUseSurvey.expected cPubUndet =
      ⟨⟨.established, .undetermined, .established, .undetermined⟩,
       ⟨.established, .undetermined, .established, .undetermined⟩⟩ := by
  decide

/-- 第十二条第二款单维度与未公布结果区分反例：
（1）仅适用性确立、其余三维度明确未调查且结果未公布时，仅 `scopedSurvey` 成立，全四维调查与全部公布项均明确否定；
（2）仅适用性确立、其余三维度待核（`.undetermined`）且结果未公布时，`fullFourDimSurvey` 保持 `.undetermined` 不静默折叠，而公布项均直接否定；
（3）四维度均已调查但结果未公布时，调查项确立而公布项在全部读法下均否定，未公布调查不得径判完整履职。 -/
theorem art12_para2_single_dimension_and_unpublished_boundary :
    let cNegUnpub : InUseSurveyCase :=
      { authority := fun a => if a = .stateCouncilAgriDept then .established else .negated
        hasUserComplaints := .established
        hasProductionNeed := .established
        isInUseSpecificCategory := .established
        dimensions := fun d => if d = .suitability then .established else .negated
        resultsPublished := .negated }
    let cUndetUnpub : InUseSurveyCase :=
      { authority := fun a => if a = .stateCouncilAgriDept then .established else .negated
        hasUserComplaints := .established
        hasProductionNeed := .established
        isInUseSpecificCategory := .established
        dimensions := fun d => if d = .suitability then .established else .undetermined
        resultsPublished := .negated }
    let cFullUnpub : InUseSurveyCase :=
      { authority := fun a => if a = .stateCouncilAgriDept then .established else .negated
        hasUserComplaints := .established
        hasProductionNeed := .established
        isInUseSpecificCategory := .established
        dimensions := fun _ => .established
        resultsPublished := .negated }
    art12InUseSurvey.expected cNegUnpub =
      ⟨⟨.established, .negated, .negated, .negated⟩,
       ⟨.established, .negated, .negated, .negated⟩⟩ ∧
    art12InUseSurvey.expected cUndetUnpub =
      ⟨⟨.established, .negated, .undetermined, .negated⟩,
       ⟨.established, .negated, .undetermined, .negated⟩⟩ ∧
    art12InUseSurvey.expected cFullUnpub =
      ⟨⟨.established, .negated, .established, .negated⟩,
       ⟨.established, .negated, .established, .negated⟩⟩ := by
  decide

/-- 第十二条第二款启动轴双读法分歧定理：存在农业生产实际需要但尚无使用者投诉（且四维度与公布均确立）时，
合取与析取启动读法在全四维与专项范围口径下均得出相反结论。 -/
theorem art12_readings_disagree_on_need_without_complaints :
    DisagreeOn (fun _ => True)
      art12SurveyCandidates.expected.conjunctiveFullFourDim.holds
      art12SurveyCandidates.expected.disjunctiveFullFourDim.holds ∧
    DisagreeOn (fun _ => True)
      art12SurveyCandidates.expected.conjunctiveScoped.holds
      art12SurveyCandidates.expected.disjunctiveScoped.holds := by
  let w : InUseSurveyCase :=
    { authority := fun a => if a = .provincialAgriMechDept then .established else .negated
      hasUserComplaints := .negated
      hasProductionNeed := .established
      isInUseSpecificCategory := .established
      dimensions := fun _ => .established
      resultsPublished := .established }
  refine ⟨⟨w, trivial, Or.inr ⟨by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide,
                               by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide⟩⟩,
          ⟨w, trivial, Or.inr ⟨by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide,
                               by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide⟩⟩⟩

/-- 第十二条第二款维度轴双读法分歧定理：仅调查适用性（其余三项维度否定）且已公布调查结果时，
全四维合取读法与列举范围专项析取读法在合取/析取启动口径下均得出相反结论。 -/
theorem art12_readings_disagree_on_single_dimension :
    DisagreeOn (fun _ => True)
      art12SurveyCandidates.expected.conjunctiveFullFourDim.holds
      art12SurveyCandidates.expected.conjunctiveScoped.holds ∧
    DisagreeOn (fun _ => True)
      art12SurveyCandidates.expected.disjunctiveFullFourDim.holds
      art12SurveyCandidates.expected.disjunctiveScoped.holds := by
  let w : InUseSurveyCase :=
    { authority := fun a => if a = .stateCouncilAgriDept then .established else .negated
      hasUserComplaints := .established
      hasProductionNeed := .established
      isInUseSpecificCategory := .established
      dimensions := fun d => if d = .suitability then .established else .negated
      resultsPublished := .established }
  refine ⟨⟨w, trivial, Or.inr ⟨by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide,
                               by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide⟩⟩,
          ⟨w, trivial, Or.inr ⟨by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide,
                               by dsimp [w, art12SurveyCandidates, LegalModel.withExpected]; decide⟩⟩⟩

/-- 第十二条第二款四组候选解释 `art12SurveyCandidates.expected` 出口全称刻画定理：
对任意输入 `c : InUseSurveyCase`，四个候选的 `holds c` 分别等价于其约定已公布输出分量确立，
并沿用 `art12_para2_iff_and_disagreement_domain` 进一步等价于包含 `c.resultsPublished = .established` 在内的原始事实充要条件，
从而全称封堵任一候选将未公布调查误接为公布后完整履职。 -/
theorem art12_survey_candidates_holds_iff (c : InUseSurveyCase) :
    let authOk := c.authority .stateCouncilAgriDept = .established ∨
                  c.authority .provincialAgriMechDept = .established
    let dimAnyOk := c.dimensions .suitability = .established ∨
                    c.dimensions .safety = .established ∨
                    c.dimensions .reliability = .established ∨
                    c.dimensions .afterSalesService = .established
    let dimAllOk := c.dimensions .suitability = .established ∧
                    c.dimensions .safety = .established ∧
                    c.dimensions .reliability = .established ∧
                    c.dimensions .afterSalesService = .established
    let trigConjOk := c.hasUserComplaints = .established ∧ c.hasProductionNeed = .established
    let trigDisjOk := c.hasUserComplaints = .established ∨ c.hasProductionNeed = .established
    (art12SurveyCandidates.expected.conjunctiveFullFourDim.holds c ↔
      (art12InUseSurvey.expected c).conjunctive.fullFourDimPublished = .established) ∧
    (art12SurveyCandidates.expected.conjunctiveFullFourDim.holds c ↔
      (trigConjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAllOk) ∧
      c.resultsPublished = .established) ∧
    (art12SurveyCandidates.expected.disjunctiveFullFourDim.holds c ↔
      (art12InUseSurvey.expected c).disjunctive.fullFourDimPublished = .established) ∧
    (art12SurveyCandidates.expected.disjunctiveFullFourDim.holds c ↔
      (trigDisjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAllOk) ∧
      c.resultsPublished = .established) ∧
    (art12SurveyCandidates.expected.conjunctiveScoped.holds c ↔
      (art12InUseSurvey.expected c).conjunctive.scopedSurveyPublished = .established) ∧
    (art12SurveyCandidates.expected.conjunctiveScoped.holds c ↔
      (trigConjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAnyOk) ∧
      c.resultsPublished = .established) ∧
    (art12SurveyCandidates.expected.disjunctiveScoped.holds c ↔
      (art12InUseSurvey.expected c).disjunctive.scopedSurveyPublished = .established) ∧
    (art12SurveyCandidates.expected.disjunctiveScoped.holds c ↔
      (trigDisjOk ∧ authOk ∧ c.isInUseSpecificCategory = .established ∧ dimAnyOk) ∧
      c.resultsPublished = .established) := by
  dsimp only
  rcases art12_para2_iff_and_disagreement_domain c with
    ⟨_, _, hcsp, _, _, _, hcfp, _, _, _, hdsp, _, _, _, hdfp, _, _, _⟩
  refine ⟨Iff.rfl, hcfp, Iff.rfl, hdfp, Iff.rfl, hcsp, Iff.rfl, hdsp⟩

/-- 跨读法稳健性质：非国务院农业部门亦非省级农机部门（例如县级部门）时，全部读法及全部输出分量均否定。 -/
theorem art12_non_statutory_authority_fails_both (hc hn hu pub : FactStatus)
    (dims : InUseSurveyDimension → FactStatus) :
    let c : InUseSurveyCase :=
      { authority := fun _ => .negated
        hasUserComplaints := hc
        hasProductionNeed := hn
        isInUseSpecificCategory := hu
        dimensions := dims
        resultsPublished := pub }
    art12InUseSurvey.expected c =
      ⟨⟨.negated, .negated, .negated, .negated⟩,
       ⟨.negated, .negated, .negated, .negated⟩⟩ := by
  cases hc <;> cases hn <;> cases hu <;> cases pub <;>
    simp [art12InUseSurvey, art12SurveyAuthorities, LegalModel.withExpected,
      SourceText.literalModel, LegalModel.literal, anyFact, FactStatus.or,
      FactStatus.all, FactStatus.and]

/-! ## 第十三条：生产者与销售者售后义务及生产者专属安全警示义务 -/

/-- 第十三条第一款明列的两类责任主体（生产者、销售者）。 -/
@[legal_model, legal_non_action] inductive SupplyChainActor where
  | producer
  | seller
  deriving DecidableEq, Repr

/-- 第十三条第一款明列的售后服务事项（零配件供应、培训）。 -/
@[legal_model, legal_non_action] inductive AfterSalesItem where
  | partsSupply
  | training
  deriving DecidableEq, Repr

@[legal_model] def art13Actors : LegalModel (List SupplyChainActor) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 13, "1"⟩, "农业机械生产者、销售者应当对其生产、销售的农业机械产品质量负责，并按照国家有关规定承担零配件供应和培训等售后服务责任。"⟩ : SourceText).literalModel
    "第十三条第一款同时约束农业机械生产者与销售者。"
    "各自对自己生产或销售的产品质量及售后负责；追偿关系另见第十四条第一款。"
    [.producer, .seller]

@[legal_model] def art13ActorsMapping : EnumerationMapping art13Actors :=
  art13Actors.mapAtoms [("农业机械生产者", .producer), ("销售者", .seller)]

@[legal_model] def art13AfterSalesItems : LegalModel (List AfterSalesItem) :=
  art13Actors.withExpected
    [.partsSupply, .training]
    "第十三条第一款明确零配件供应与培训两类售后服务责任（“等”字保留其他国家规定售后事项）。"
    "须结合国家有关三包及售后服务规定确定具体期限与履行方式。"

@[legal_model] def art13AfterSalesItemsMapping : EnumerationMapping art13AfterSalesItems :=
  art13AfterSalesItems.mapAtoms [("零配件供应", .partsSupply), ("培训", .training)]

/-- 第十三条第一款：核验生产者或销售者是否满足产品质量负责与售后服务责任要件。 -/
@[legal_model] def art13QualityAndAfterSales :
    LegalModel ((SupplyChainActor → FactStatus) → FactStatus → FactStatus →
      (AfterSalesItem → FactStatus) → FactStatus) :=
  art13Actors.withExpected
    (fun actor qualityResponsible followsNationalRules afterSales =>
      FactStatus.all
        ([anyFact (art13Actors.expected.map actor), qualityResponsible, followsNationalRules] ++
         art13AfterSalesItems.expected.map afterSales))
    "生产者或销售者对其生产/销售的农机产品质量负责，且按国家有关规定承担零配件供应与培训等售后服务，方确立符合第十三条第一款。"
    "仅核对本款基础合规要素，不包含第十四条损害赔偿与修理更换退货规则。"

/-- 第十三条第二款明列的安全防护设置依据（国家标准、行业标准、保障人身安全的要求）。 -/
@[legal_model, legal_non_action] inductive SafetyBasis where
  | nationalStandard
  | industryStandard
  | personalSafetyReq
  deriving DecidableEq, Repr

/-- 第十三条第二款明列的机具本体三类安全设置项（安全防护装置、警示标志、中文警示说明）。 -/
@[legal_model, legal_non_action] inductive SafetyMarkingItem where
  | safetyGuard
  | warningSign
  | chineseWarningText
  deriving DecidableEq, Repr

@[legal_model] def art13SafetyBases : LegalModel (List SafetyBasis) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 13, "2"⟩, "农业机械生产者应当按照国家标准、行业标准和保障人身安全的要求，在其生产的农业机械产品上设置必要的安全防护装置、警示标志和中文警示说明。"⟩ : SourceText).literalModel
    "第十三条第二款要求生产者依照国家标准、行业标准和保障人身安全的要求设置安全防护与警示。"
    "三类要求并列参照，具体技术指标由对应标准核定。"
    [.nationalStandard, .industryStandard, .personalSafetyReq]

@[legal_model] def art13SafetyBasesMapping : EnumerationMapping art13SafetyBases :=
  art13SafetyBases.mapAtoms
    [("国家标准", .nationalStandard), ("行业标准", .industryStandard), ("保障人身安全的要求", .personalSafetyReq)]

@[legal_model] def art13SafetyMarkingItems : LegalModel (List SafetyMarkingItem) :=
  art13SafetyBases.withExpected
    [.safetyGuard, .warningSign, .chineseWarningText]
    "第十三条第二款要求在农机产品上同时设置必要的安全防护装置、警示标志和中文警示说明。"
    "仅设外文警示而缺少中文警示说明的，不满足本款要求。"

@[legal_model] def art13SafetyMarkingItemsMapping : EnumerationMapping art13SafetyMarkingItems :=
  art13SafetyMarkingItems.mapAtoms
    [("必要的安全防护装置", .safetyGuard), ("警示标志", .warningSign), ("中文警示说明", .chineseWarningText)]

/-- 第十三条第二款：核验农业机械生产者本体安全装置与中文警示设置义务。
参数：`isProducer` 明确仅限生产者（销售者不属本款直接设定义务主体），返回 `(dutyApplies, dutyFulfilled)`。 -/
@[legal_model] def art13ProducerSafetyDuty :
    LegalModel (FactStatus → (SafetyBasis → FactStatus) → (SafetyMarkingItem → FactStatus) →
      FactStatus × FactStatus) :=
  art13SafetyBases.withExpected
    (fun isProducer bases items =>
      let fulfilled := FactStatus.all
        ([isProducer] ++
         art13SafetyBases.expected.map bases ++
         art13SafetyMarkingItems.expected.map items)
      (isProducer, fulfilled))
    "第十三条第二款仅以农业机械生产者为义务主体，须依三项标准/要求在产品上齐备安全防护装置、警示标志和中文警示说明。"
    "销售者不落入本款出厂本体设置义务主体范围，但销售缺少必要安全防护的缺陷产品仍受产品质量法与第十四、十五条约束。"

theorem art13_duties_iff (actor : SupplyChainActor → FactStatus) (qr nr : FactStatus)
    (as : AfterSalesItem → FactStatus) (prod : FactStatus)
    (sb : SafetyBasis → FactStatus) (sm : SafetyMarkingItem → FactStatus) :
    (art13QualityAndAfterSales.expected actor qr nr as = .established ↔
      (actor .producer = .established ∨ actor .seller = .established) ∧
      qr = .established ∧ nr = .established ∧
      as .partsSupply = .established ∧ as .training = .established) ∧
    (art13QualityAndAfterSales.expected actor qr nr as = .negated ↔
      (actor .producer = .negated ∧ actor .seller = .negated) ∨
      qr = .negated ∨ nr = .negated ∨
      as .partsSupply = .negated ∨ as .training = .negated) ∧
    ((art13ProducerSafetyDuty.expected prod sb sm).1 = prod ∧
      ((art13ProducerSafetyDuty.expected prod sb sm).2 = .established ↔
        prod = .established ∧
        sb .nationalStandard = .established ∧ sb .industryStandard = .established ∧
        sb .personalSafetyReq = .established ∧
        sm .safetyGuard = .established ∧ sm .warningSign = .established ∧
        sm .chineseWarningText = .established) ∧
      ((art13ProducerSafetyDuty.expected prod sb sm).2 = .negated ↔
        prod = .negated ∨
        sb .nationalStandard = .negated ∨ sb .industryStandard = .negated ∨
        sb .personalSafetyReq = .negated ∨
        sm .safetyGuard = .negated ∨ sm .warningSign = .negated ∨
        sm .chineseWarningText = .negated)) := by
  simp [art13QualityAndAfterSales, art13ProducerSafetyDuty, art13Actors, art13AfterSalesItems,
    art13SafetyBases, art13SafetyMarkingItems,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第13条主客体边界：纯销售者受第1款约束而不属第2款直接主体；生产者缺少中文警示说明即阻断第2款合规。 -/
theorem art13_seller_asymmetry_and_chinese_warning (cw : FactStatus) :
    art13QualityAndAfterSales.expected
      (fun a => if a = .seller then .established else .negated)
      .established .established (fun _ => .established) = .established ∧
    (art13ProducerSafetyDuty.expected .negated (fun _ => .established) (fun _ => .established)) =
      (.negated, .negated) ∧
    (art13ProducerSafetyDuty.expected .established (fun _ => .established)
      (fun i => if i = .chineseWarningText then cw else .established)).2 = cw := by
  cases cw <;> decide

/-! ## 第十七条：县级以上政府示范基地与生产者/经营者等示范点 -/

/-- 第十七条明列受鼓励建立农业机械示范点的主体类别（保留“等”开放尾部）。 -/
@[legal_model, legal_non_action] inductive DemoPointActor where
  | producer
  | dealer
  | otherEncouraged
  deriving DecidableEq, Repr

@[legal_model] def art17DemoPointActors : LegalModel (List DemoPointActor) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 17, "1"⟩, "县级以上人民政府可以根据实际情况，在不同的农业区域建立农业机械化示范基地，并鼓励农业机械生产者、经营者等建立农业机械示范点，引导农民和农业生产经营组织使用先进适用的农业机械。"⟩ : SourceText).literalModel
    "第十七条鼓励农业机械生产者、经营者等建立示范点，“等”字表明列举具有开放性。"
    "其他主体是否属受鼓励的示范点建立主体由外部事实核定，不封闭排除。"
    [.producer, .dealer, .otherEncouraged]

@[legal_model] def art17DemoPointActorsMapping : EnumerationMapping art17DemoPointActors :=
  art17DemoPointActors.mapAtoms
    [("农业机械生产者", .producer), ("经营者", .dealer), ("等", .otherEncouraged)]

/-- 第十七条：双轨核验（1）县级以上政府因地制宜建立示范基地权限；（2）生产者/经营者等建立示范点受鼓励要件。 -/
@[legal_model] def art17Demonstration :
    LegalModel (FactStatus → FactStatus → FactStatus →
      (DemoPointActor → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  art17DemoPointActors.withExpected
    (fun countyOrAboveGov basedOnActual distinctAgriZone pointActor guidesBeneficiaries advancedSuitable =>
      let demoBase := FactStatus.all [countyOrAboveGov, basedOnActual, distinctAgriZone]
      let demoPoint := FactStatus.all
        [anyFact (art17DemoPointActors.expected.map pointActor),
         guidesBeneficiaries, advancedSuitable]
      (demoBase, demoPoint))
    "第一项核验县级以上人民政府结合实际情况在不同农业区域建立示范基地的裁量授权；第二项核验生产者、经营者等建立示范点引导使用先进适用农机。"
    "第一项系授权性规范（“可以”），不构成强行建基地义务；乡级政府不具备本条县级以上建示范基地权限。"

theorem art17_demo_iff (gov act zone g adv : FactStatus) (pa : DemoPointActor → FactStatus) :
    ((art17Demonstration.expected gov act zone pa g adv).1 = .established ↔
      gov = .established ∧ act = .established ∧ zone = .established) ∧
    ((art17Demonstration.expected gov act zone pa g adv).1 = .negated ↔
      gov = .negated ∨ act = .negated ∨ zone = .negated) ∧
    ((art17Demonstration.expected gov act zone pa g adv).2 = .established ↔
      (pa .producer = .established ∨ pa .dealer = .established ∨ pa .otherEncouraged = .established) ∧
      g = .established ∧ adv = .established) ∧
    ((art17Demonstration.expected gov act zone pa g adv).2 = .negated ↔
      (pa .producer = .negated ∧ pa .dealer = .negated ∧ pa .otherEncouraged = .negated) ∨
      g = .negated ∨ adv = .negated) := by
  simp [art17Demonstration, art17DemoPointActors,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第十九条：农民合作使用农机与土地承包经营权红线 -/

/-- 第十九条第一款：核验农民合作使用农业机械受鼓励支持要件。 -/
@[legal_model] def art19CooperativeUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 19, "1"⟩, "国家鼓励和支持农民合作使用农业机械，提高农业机械利用率和作业效率，降低作业成本。"⟩ : SourceText).literalModel
    "农民合作使用农业机械，旨在提高利用率与作业效率并降低作业成本的，受国家鼓励和支持。"
    "仅核验本款鼓励支持导向，合作组织形式（合作社、互助组等）不作封闭限定。"
    (fun farmerCoopUse raisesUtilization raisesEfficiency reducesCost =>
      FactStatus.all [farmerCoopUse, raisesUtilization, raisesEfficiency, reducesCost])

/-- 第十九条第二款：并行核验（1）合法受保护的区域化/标准化种植；（2）借口区域化/标准化种植侵犯农民土地承包经营权禁令。
返回二元组 `(protectedVoluntaryPlanting, landContractInfringementProhibited)`。 -/
@[legal_model] def art19PlantingAndLandRights :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus × FactStatus) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 19, "2"⟩, "国家支持和保护农民在坚持家庭承包经营的基础上，自愿组织区域化、标准化种植，提高农业机械的作业水平。任何单位和个人不得以区域化、标准化种植为借口，侵犯农民的土地承包经营权。"⟩ : SourceText).literalModel
    "第一项要求坚持家庭承包经营基础、农民自愿组织区域化或标准化种植并提高农机作业水平；第二项严禁任何单位和个人以区域化或标准化种植为借口侵犯农民土地承包经营权。"
    "两句前提各自独立：第一句受保护的种植组织须同时满足坚持家庭承包经营基础、农民自愿、区域化或标准化种植及提高农机作业水平四项条件（仅违背自愿只否定第一句保护，不能据此推定第二句侵权成立）；第二句禁止红线仅在以区域化或标准化种植为借口且实际侵犯农民土地承包经营权两项事实同时成立时触发。"
    (fun preservesHousehold farmerVoluntary regionalOrStandard raisesOpLevel pretext infringesLandRight =>
      let protectedPlanting :=
        FactStatus.all [preservesHousehold, farmerVoluntary, regionalOrStandard, raisesOpLevel]
      let prohibitedInfringement := pretext.and infringesLandRight
      (protectedPlanting, prohibitedInfringement))

theorem art19_iff (cu ru re rc ph fv rs ro px il : FactStatus) :
    (art19CooperativeUse.expected cu ru re rc = .established ↔
      cu = .established ∧ ru = .established ∧ re = .established ∧ rc = .established) ∧
    (art19CooperativeUse.expected cu ru re rc = .negated ↔
      cu = .negated ∨ ru = .negated ∨ re = .negated ∨ rc = .negated) ∧
    ((art19PlantingAndLandRights.expected ph fv rs ro px il).1 = .established ↔
      ph = .established ∧ fv = .established ∧ rs = .established ∧ ro = .established) ∧
    ((art19PlantingAndLandRights.expected ph fv rs ro px il).1 = .negated ↔
      ph = .negated ∨ fv = .negated ∨ rs = .negated ∨ ro = .negated) ∧
    ((art19PlantingAndLandRights.expected ph fv rs ro px il).2 = .established ↔
      px = .established ∧ il = .established) ∧
    ((art19PlantingAndLandRights.expected ph fv rs ro px il).2 = .negated ↔
      px = .negated ∨ il = .negated) := by
  simp [art19CooperativeUse, art19PlantingAndLandRights,
    SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff]

/-- 第19条第2款红线反例：借口标准化种植强行侵犯土地承包经营权，即使能提高农机作业水平，仍失去受保护地位且触及禁令。 -/
theorem art19_coerced_standardization_triggers_prohibition :
    art19PlantingAndLandRights.expected
      .negated .negated .established .established .established .established =
      (.negated, .established) := by
  decide

/-- 第19条第2款两句独立三态对照：固定未获农民自愿且拟借标准化种植名义推进（其余第一句要件成立），
当是否侵犯土地承包经营权依次取否、待核、真时，第一句受保护地位恒为否，第二句侵权禁令严格依次返回否、待核、真，
不将单纯违背自愿直接等同于侵权成立。 -/
theorem art19_nonvoluntary_pretext_infringement_tristate :
    art19PlantingAndLandRights.expected
      .established .negated .established .established .established .negated =
      (.negated, .negated) ∧
    art19PlantingAndLandRights.expected
      .established .negated .established .established .established .undetermined =
      (.negated, .undetermined) ∧
    art19PlantingAndLandRights.expected
      .established .negated .established .established .established .established =
      (.negated, .established) := by
  decide

/-! ## 第二十二条：各级政府扶持服务体系与农机服务组织社会化服务 -/

/-- 第二十二条第二句明列的农业机械社会化服务类别（保留“等”开放尾部）。 -/
@[legal_model, legal_non_action] inductive SocializedServiceKind where
  | demoPromotion
  | practicalTraining
  | repair
  | information
  | intermediary
  | otherSocialized
  deriving DecidableEq, Repr

@[legal_model] def art22SocializedServices : LegalModel (List SocializedServiceKind) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 22, "1"⟩, "各级人民政府应当采取措施，鼓励和扶持发展多种形式的农业机械服务组织，推进农业机械化信息网络建设，完善农业机械化服务体系。农业机械服务组织应当根据农民、农业生产经营组织的需求，提供农业机械示范推广、实用技术培训、维修、信息、中介等社会化服务。"⟩ : SourceText).literalModel
    "第二十二条列明示范推广、实用技术培训、维修、信息、中介等社会化服务，并以“等”字保留其他社会化服务形式。"
    "本条第一句适用对象为“各级人民政府”（包含乡级政府），范围广于第三条与第十七条。"
    [.demoPromotion, .practicalTraining, .repair, .information, .intermediary, .otherSocialized]

@[legal_model] def art22SocializedServicesMapping : EnumerationMapping art22SocializedServices :=
  art22SocializedServices.mapAtoms
    [("农业机械示范推广", .demoPromotion), ("实用技术培训", .practicalTraining),
     ("维修", .repair), ("信息", .information), ("中介", .intermediary), ("等", .otherSocialized)]

/-- 第二十二条：双项核验（1）各级人民政府扶持服务组织与信息网络建设履职；（2）农机服务组织依需求提供社会化服务。 -/
@[legal_model] def art22ServiceSystem :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → (Beneficiary → FactStatus) → FactStatus →
      (SocializedServiceKind → FactStatus) → FactStatus × FactStatus) :=
  art22SocializedServices.withExpected
    (fun anyLevelGov encouragesOrgs buildsInfoNet improvesSystem
         isServiceOrg beneficiary matchesDemand services =>
      let govDuty := FactStatus.all [anyLevelGov, encouragesOrgs, buildsInfoNet, improvesSystem]
      let orgDuty := FactStatus.all
        [isServiceOrg,
         anyFact (art1Beneficiaries.expected.map beneficiary),
         matchesDemand,
         anyFact (art22SocializedServices.expected.map services)]
      (govDuty, orgDuty))
    "第一项核验各级人民政府（含乡级）鼓励扶持服务组织、推进信息网络建设与完善服务体系；第二项核验服务组织根据农民或农业生产经营组织需求提供至少一项社会化服务。"
    "第二十二条未强制一般社会化服务组织免费提供服务；无偿义务仅见第二十三条国家设立基层推广机构及第二十九条第二款。"

theorem art22_iff (g e n s o d : FactStatus)
    (b : Beneficiary → FactStatus) (sv : SocializedServiceKind → FactStatus) :
    ((art22ServiceSystem.expected g e n s o b d sv).1 = .established ↔
      g = .established ∧ e = .established ∧ n = .established ∧ s = .established) ∧
    ((art22ServiceSystem.expected g e n s o b d sv).1 = .negated ↔
      g = .negated ∨ e = .negated ∨ n = .negated ∨ s = .negated) ∧
    ((art22ServiceSystem.expected g e n s o b d sv).2 = .established ↔
      o = .established ∧ (b .farmer = .established ∨ b .agriOrg = .established) ∧
      d = .established ∧
      (sv .demoPromotion = .established ∨ sv .practicalTraining = .established ∨
        sv .repair = .established ∨ sv .information = .established ∨
        sv .intermediary = .established ∨ sv .otherSocialized = .established)) ∧
    ((art22ServiceSystem.expected g e n s o b d sv).2 = .negated ↔
      o = .negated ∨ (b .farmer = .negated ∧ b .agriOrg = .negated) ∨
      d = .negated ∨
      (sv .demoPromotion = .negated ∧ sv .practicalTraining = .negated ∧
        sv .repair = .negated ∧ sv .information = .negated ∧
        sv .intermediary = .negated ∧ sv .otherSocialized = .negated)) := by
  simp [art22ServiceSystem, art22SocializedServices, art1Beneficiaries,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第二十三条：国家设立基层农机技术推广机构无偿公益服务 -/

/-- 第二十三条明列的公益性基层农机技术服务类别（保留“等”开放尾部）。 -/
@[legal_model, legal_non_action] inductive PublicExtensionService where
  | promotion
  | training
  | otherPublicService
  deriving DecidableEq, Repr

@[legal_model] def art23PublicServices : LegalModel (List PublicExtensionService) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 23, "1"⟩, "国家设立的基层农业机械技术推广机构应当以试验示范基地为依托，为农民和农业生产经营组织无偿提供公益性农业机械技术的推广、培训等服务。"⟩ : SourceText).literalModel
    "第二十三条明确国家设立的基层农机技术推广机构须提供公益性推广、培训等服务。"
    "仅限国家设立的基层农业机械技术推广机构提供的公益性服务，必须无偿。"
    [.promotion, .training, .otherPublicService]

@[legal_model] def art23PublicServicesMapping : EnumerationMapping art23PublicServices :=
  art23PublicServices.mapAtoms
    [("推广", .promotion), ("培训", .training), ("等", .otherPublicService)]

/-- 第二十三条：核验国家设立的基层农机技术推广机构是否合规无偿提供公益性推广培训服务。
参数：`feeChargedFen` 为实际收取费用（单位：分，精确非负整数），`some 0` 为无偿，`some (n+1)` 违反无偿要求，`none` 保持未定。 -/
@[legal_model] def art23GrassrootsFreeService :
    LegalModel (FactStatus → FactStatus → (Beneficiary → FactStatus) → FactStatus →
      (PublicExtensionService → FactStatus) → Option Nat → FactStatus) :=
  art23PublicServices.withExpected
    (fun isStateGrassroots reliesOnDemoBase beneficiary isPublicInterest services feeChargedFen =>
      FactStatus.all
        [isStateGrassroots, reliesOnDemoBase,
         anyFact (art1Beneficiaries.expected.map beneficiary),
         isPublicInterest,
         anyFact (art23PublicServices.expected.map services),
         feeIsZero feeChargedFen])
    "国家设立的基层农机技术推广机构须以试验示范基地为依托，面向农民或农业生产经营组织，零收费（0分）提供公益性推广、培训等服务。"
    "收取任何非零费用（哪怕1分）即违反本条“无偿”要求；收费情况未核实时结果保持未定。"

theorem art23_free_service_iff (g b p : FactStatus)
    (ben : Beneficiary → FactStatus) (sv : PublicExtensionService → FactStatus)
    (fee : Option Nat) :
    (art23GrassrootsFreeService.expected g b ben p sv fee = .established ↔
      g = .established ∧ b = .established ∧
      (ben .farmer = .established ∨ ben .agriOrg = .established) ∧
      p = .established ∧
      (sv .promotion = .established ∨ sv .training = .established ∨ sv .otherPublicService = .established) ∧
      fee = some 0) ∧
    (art23GrassrootsFreeService.expected g b ben p sv fee = .negated ↔
      g = .negated ∨ b = .negated ∨
      (ben .farmer = .negated ∧ ben .agriOrg = .negated) ∨
      p = .negated ∨
      (sv .promotion = .negated ∧ sv .training = .negated ∧ sv .otherPublicService = .negated) ∨
      ∃ n, fee = some (n + 1)) := by
  have hfee : feeIsZero fee = .established ↔ fee = some 0 := by
    cases fee with
    | none => simp [feeIsZero]
    | some n => cases n <;> simp [feeIsZero]
  have hfeeNeg : feeIsZero fee = .negated ↔ ∃ n, fee = some (n + 1) := by
    cases fee with
    | none => simp [feeIsZero]
    | some n => cases n <;> simp [feeIsZero]
  simp [art23GrassrootsFreeService, art23PublicServices, art1Beneficiaries,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff, hfee, hfeeNeg]

/-- 第23条精确“无偿”边界：0分确立合规，1分即否定合规，收费未知保持未定。 -/
theorem art23_zero_vs_one_fen_boundary :
    let ben : Beneficiary → FactStatus := fun r => if r = .farmer then .established else .negated
    let sv : PublicExtensionService → FactStatus := fun s => if s = .training then .established else .negated
    art23GrassrootsFreeService.expected .established .established ben .established sv (some 0) = .established ∧
    art23GrassrootsFreeService.expected .established .established ben .established sv (some 1) = .negated ∧
    art23GrassrootsFreeService.expected .established .established ben .established sv none = .undetermined := by
  decide

/-! ## 第二十四条：农机维修资质条件、免费重修与致损赔偿 -/

/-- 第二十四条明列的农机维修质量不合格可能引发的两类法定损害（人身伤害、财产损失）。 -/
@[legal_model, legal_non_action] inductive RepairHarmKind where
  | personalInjury
  | propertyLoss
  deriving DecidableEq, Repr

@[legal_model] def art24HarmKinds : LegalModel (List RepairHarmKind) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 24, "1"⟩, "从事农业机械维修，应当具备与维修业务相适应的仪器、设备和具有农业机械维修职业技能的技术人员，保证维修质量。维修质量不合格的，维修者应当免费重新修理；造成人身伤害或者财产损失的，维修者应当依法承担赔偿责任。"⟩ : SourceText).literalModel
    "第二十四条列明人身伤害与财产损失两类触发维修者赔偿责任的损害形态。"
    "具体赔偿范围与过错/因果认定依民法典及相关法律另行核定。"
    [.personalInjury, .propertyLoss]

@[legal_model] def art24HarmKindsMapping : EnumerationMapping art24HarmKinds :=
  art24HarmKinds.mapAtoms [("人身伤害", .personalInjury), ("财产损失", .propertyLoss)]

/-- 第二十四条四项核验输出：
1. `qualificationCompliant`：是否具备相适应仪器设备、职业技能技术人员并保证维修质量；
2. `freeReRepairDuty`：维修质量不合格触发免费重修义务；
3. `freeReRepairFeeViolated`：应免费重修却收取正费用（≥1分）；
4. `compensationDuty`：维修质量不合格且造成人身伤害或财产损失触发依法赔偿责任。 -/
@[legal_model] structure RepairAssessment where
  qualificationCompliant : FactStatus
  freeReRepairDuty : FactStatus
  freeReRepairFeeViolated : FactStatus
  compensationDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第二十四条：统一核验农机维修资质、免费重修触发与收费违约以及损害赔偿责任。
参数：`reRepairFeeFen` 为重修收费额（单位：分）；`harms` 为该不合格维修造成人身伤害或财产损失的事实状态。 -/
@[legal_model] def art24RepairRules :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Option Nat → (RepairHarmKind → FactStatus) → RepairAssessment) :=
  art24HarmKinds.withExpected
    (fun commensurateEquip skilledTechs guaranteesQual repairQualOk reRepairFeeFen harms =>
      let qualOk := FactStatus.all [commensurateEquip, skilledTechs, guaranteesQual]
      let unqualified := repairQualOk.not
      let feeViolated := unqualified.and (feeIsPositive reRepairFeeFen)
      let compDuty := unqualified.and (anyFact (art24HarmKinds.expected.map harms))
      ⟨qualOk, unqualified, feeViolated, compDuty⟩)
    "从事农机维修须具备相适应仪器设备、职业技能技术人员并保证质量；维修质量不合格即触发免费重修（收取哪怕1分重修费即违背免费义务），致人身伤害或财产损失另触发依法赔偿责任。"
    "将“造成人身伤害或者财产损失”承接同句前段“维修质量不合格的”前提；若维修质量本身合格但作业过程另生侵权，依民法典一般侵权处理而不属本条该分句范围。"

theorem art24_repair_iff (eq tk gq rq : FactStatus) (fee : Option Nat)
    (h : RepairHarmKind → FactStatus) :
    let r := art24RepairRules.expected eq tk gq rq fee h
    (r.qualificationCompliant = .established ↔
      eq = .established ∧ tk = .established ∧ gq = .established) ∧
    (r.qualificationCompliant = .negated ↔
      eq = .negated ∨ tk = .negated ∨ gq = .negated) ∧
    (r.freeReRepairDuty = .established ↔ rq = .negated) ∧
    (r.freeReRepairDuty = .negated ↔ rq = .established) ∧
    (r.freeReRepairFeeViolated = .established ↔
      rq = .negated ∧ ∃ n, fee = some (n + 1)) ∧
    (r.freeReRepairFeeViolated = .negated ↔
      rq = .established ∨ fee = some 0) ∧
    (r.compensationDuty = .established ↔
      rq = .negated ∧ (h .personalInjury = .established ∨ h .propertyLoss = .established)) ∧
    (r.compensationDuty = .negated ↔
      rq = .established ∨ (h .personalInjury = .negated ∧ h .propertyLoss = .negated)) := by
  have hpos : feeIsPositive fee = .established ↔ ∃ n, fee = some (n + 1) := by
    cases fee with
    | none => simp [feeIsPositive]
    | some m => cases m <;> simp [feeIsPositive]
  have hposNeg : feeIsPositive fee = .negated ↔ fee = some 0 := by
    cases fee with
    | none => simp [feeIsPositive]
    | some m => cases m <;> simp [feeIsPositive]
  simp [art24RepairRules, art24HarmKinds,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    factStatus_not_eq_established_iff, factStatus_not_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff, hpos, hposNeg]

/-- 第24条边界：维修不合格但无致损时仍须免费重修（收1分即违规）；维修质量未定时免费重修与赔偿均保持未定（无致损时赔偿为否定）。 -/
theorem art24_unqualified_no_harm_and_one_fen_violation :
    let r1 := art24RepairRules.expected .established .established .established .negated (some 1) (fun _ => .negated)
    let r2 := art24RepairRules.expected .established .established .established .negated (some 0)
      (fun k => if k = .propertyLoss then .established else .negated)
    let r3 := art24RepairRules.expected .established .established .established .undetermined none
      (fun k => if k = .personalInjury then .established else .negated)
    r1 = ⟨.established, .established, .established, .negated⟩ ∧
    r2 = ⟨.established, .established, .negated, .established⟩ ∧
    r3 = ⟨.established, .undetermined, .undetermined, .undetermined⟩ := by
  decide

/-! ## 第二十五条：农机行业协会自愿设立与法定职能 -/

/-- 第二十五条明列有权自愿成立行业协会的三类主体（生产者、经营者、维修者）。 -/
@[legal_model, legal_non_action] inductive AssocMemberKind where
  | producer
  | dealer
  | repairer
  deriving DecidableEq, Repr

/-- 第二十五条明列的行业协会三项法定职能。 -/
@[legal_model, legal_non_action] inductive AssocFunction where
  | selfRegulation
  | memberService
  | rightsProtection
  deriving DecidableEq, Repr

@[legal_model] def art25MemberKinds : LegalModel (List AssocMemberKind) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 25, "1"⟩, "农业机械生产者、经营者、维修者可以依照法律、行政法规的规定，自愿成立行业协会，实行行业自律，为会员提供服务，维护会员的合法权益。"⟩ : SourceText).literalModel
    "第二十五条明确生产者、经营者、维修者均可自愿成立农业机械行业协会。"
    "社会团体登记管理等具体设立程序依有关法律、行政法规核验。"
    [.producer, .dealer, .repairer]

@[legal_model] def art25MemberKindsMapping : EnumerationMapping art25MemberKinds :=
  art25MemberKinds.mapAtoms
    [("农业机械生产者", .producer), ("经营者", .dealer), ("维修者", .repairer)]

@[legal_model] def art25AssocFunctions : LegalModel (List AssocFunction) :=
  art25MemberKinds.withExpected
    [.selfRegulation, .memberService, .rightsProtection]
    "第二十五条界定行业协会职能为实行行业自律、为会员提供服务、维护会员合法权益。"
    "行业协会不得违反反垄断法及市场公平竞争规定，本模型仅查本条设立与职能要件。"

@[legal_model] def art25AssocFunctionsMapping : EnumerationMapping art25AssocFunctions :=
  art25AssocFunctions.mapAtoms
    [("实行行业自律", .selfRegulation), ("为会员提供服务", .memberService),
     ("维护会员的合法权益", .rightsProtection)]

/-- 第二十五条：核验农机行业协会自愿依法设立及法定职能完备性。 -/
@[legal_model] def art25IndustryAssociation :
    LegalModel ((AssocMemberKind → FactStatus) → FactStatus → FactStatus →
      (AssocFunction → FactStatus) → FactStatus) :=
  art25MemberKinds.withExpected
    (fun members followsLawAndAdminReg voluntary funcs =>
      FactStatus.all
        ([anyFact (art25MemberKinds.expected.map members),
          followsLawAndAdminReg, voluntary] ++
         art25AssocFunctions.expected.map funcs))
    "须有生产者、经营者或维修者参与，依照法律、行政法规并坚持自愿原则，履行行业自律、会员服务与权益维护三项职能。"
    "强迫入会或强行摊派成立违背“自愿”要件，不能确立符合第二十五条。"

theorem art25_assoc_iff (m : AssocMemberKind → FactStatus) (law vol : FactStatus)
    (f : AssocFunction → FactStatus) :
    (art25IndustryAssociation.expected m law vol f = .established ↔
      (m .producer = .established ∨ m .dealer = .established ∨ m .repairer = .established) ∧
      law = .established ∧ vol = .established ∧
      f .selfRegulation = .established ∧ f .memberService = .established ∧
      f .rightsProtection = .established) ∧
    (art25IndustryAssociation.expected m law vol f = .negated ↔
      (m .producer = .negated ∧ m .dealer = .negated ∧ m .repairer = .negated) ∨
      law = .negated ∨ vol = .negated ∨
      f .selfRegulation = .negated ∨ f .memberService = .negated ∨
      f .rightsProtection = .negated) := by
  simp [art25IndustryAssociation, art25MemberKinds, art25AssocFunctions,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art25_involuntary_formation_rejected (v : FactStatus) :
    art25IndustryAssociation.expected
      (fun k => if k = .repairer then .established else .negated)
      .established v (fun _ => .established) = v := by
  cases v <;> decide

/-! ## 第二十六条：研发投入税收优惠与财政科技开发资金支持 -/

/-- 第二十六条第一款明列的研发投入三类标的（新产品、新技术、新工艺）。 -/
@[legal_model, legal_non_action] inductive RdFocus where
  | newProduct
  | newTech
  | newProcess
  deriving DecidableEq, Repr

/-- 第二十六条第一款明列实施税收优惠的两类农机环节（科研开发、制造）。 -/
@[legal_model, legal_non_action] inductive Art26TaxScope where
  | rd
  | manufacturing
  deriving DecidableEq, Repr

@[legal_model] def art26RdFocuses : LegalModel (List RdFocus) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 26, "1"⟩, "国家采取措施，鼓励和支持农业机械生产者增加新产品、新技术、新工艺的研究开发投入，并对农业机械的科研开发和制造实施税收优惠政策。"⟩ : SourceText).literalModel
    "第二十六条第一款明确鼓励生产者增加新产品、新技术、新工艺的研发投入。"
    "具体研发费用加计扣除等优惠额度依税收法律法规执行。"
    [.newProduct, .newTech, .newProcess]

@[legal_model] def art26RdFocusesMapping : EnumerationMapping art26RdFocuses :=
  art26RdFocuses.mapAtoms
    [("新产品", .newProduct), ("新技术", .newTech), ("新工艺", .newProcess)]

@[legal_model] def art26TaxScopes : LegalModel (List Art26TaxScope) :=
  art26RdFocuses.withExpected
    [.rd, .manufacturing]
    "第二十六条第一款税收优惠明确指向农业机械的科研开发与制造环节。"
    "农机生产作业服务收入的税收优惠另见第二十八条第一款；单纯商贸零售不落入本款范围。"

@[legal_model] def art26TaxScopesMapping : EnumerationMapping art26TaxScopes :=
  art26TaxScopes.mapAtoms [("科研开发", .rd), ("制造", .manufacturing)]

/-- 第二十六条第一款：双轨核验（1）生产者研发投入鼓励；（2）农机科研开发/制造税收优惠范围资格。 -/
@[legal_model] def art26Para1RdAndTax :
    LegalModel (FactStatus → FactStatus → (RdFocus → FactStatus) →
      FactStatus → (Art26TaxScope → FactStatus) → FactStatus × FactStatus) :=
  art26RdFocuses.withExpected
    (fun isProducer increasesRdInput rdFocus isAgriMachField taxScope =>
      let rdEnc := FactStatus.all
        [isProducer, increasesRdInput, anyFact (art26RdFocuses.expected.map rdFocus)]
      let taxElig := isAgriMachField.and (anyFact (art26TaxScopes.expected.map taxScope))
      (rdEnc, taxElig))
    "第一项核验农业机械生产者增加三类新研投入；第二项核验活动是否属于农业机械科研开发或制造税收优惠范围。"
    "是否实际享受某税种减免仍需核对国家现行具体税收优惠规范。"

/-- 第二十六条第二款明列的财政预算层级（中央、地方）。 -/
@[legal_model, legal_non_action] inductive BudgetFundTier where
  | centralBudget
  | localBudget
  deriving DecidableEq, Repr

@[legal_model] def art26BudgetTiers : LegalModel (List BudgetFundTier) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 26, "2"⟩, "中央和地方财政预算安排的科技开发资金应当对农业机械工业的技术创新给予支持。"⟩ : SourceText).literalModel
    "第二十六条第二款同时覆盖中央与地方财政预算安排的科技开发资金。"
    "具体预算额度与申报评审规则由财政及科技部门另行规定。"
    [.centralBudget, .localBudget]

@[legal_model] def art26BudgetTiersMapping : EnumerationMapping art26BudgetTiers :=
  art26BudgetTiers.mapAtoms [("中央", .centralBudget), ("地方", .localBudget)]

/-- 第二十六条第二款：核验中央或地方财政预算科技开发资金对农机工业技术创新的法定支持适用要件。 -/
@[legal_model] def art26Para2TechFund :
    LegalModel ((BudgetFundTier → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  art26BudgetTiers.withExpected
    (fun tier isBudgetTechFund targetsAgriMachInnovation =>
      FactStatus.all
        [anyFact (art26BudgetTiers.expected.map tier),
         isBudgetTechFund, targetsAgriMachInnovation])
    "中央或地方财政预算安排的科技开发资金，面向农业机械工业技术创新的，适用本款支持规定。"
    "与第二十七条购机专项补贴资金（仅中央、省级财政安排）分属不同资金渠道。"

theorem art26_iff (prod inc field tf inno : FactStatus)
    (rf : RdFocus → FactStatus) (ts : Art26TaxScope → FactStatus)
    (bt : BudgetFundTier → FactStatus) :
    ((art26Para1RdAndTax.expected prod inc rf field ts).1 = .established ↔
      prod = .established ∧ inc = .established ∧
      (rf .newProduct = .established ∨ rf .newTech = .established ∨ rf .newProcess = .established)) ∧
    ((art26Para1RdAndTax.expected prod inc rf field ts).1 = .negated ↔
      prod = .negated ∨ inc = .negated ∨
      (rf .newProduct = .negated ∧ rf .newTech = .negated ∧ rf .newProcess = .negated)) ∧
    ((art26Para1RdAndTax.expected prod inc rf field ts).2 = .established ↔
      field = .established ∧ (ts .rd = .established ∨ ts .manufacturing = .established)) ∧
    ((art26Para1RdAndTax.expected prod inc rf field ts).2 = .negated ↔
      field = .negated ∨ (ts .rd = .negated ∧ ts .manufacturing = .negated)) ∧
    (art26Para2TechFund.expected bt tf inno = .established ↔
      (bt .centralBudget = .established ∨ bt .localBudget = .established) ∧
      tf = .established ∧ inno = .established) ∧
    (art26Para2TechFund.expected bt tf inno = .negated ↔
      (bt .centralBudget = .negated ∧ bt .localBudget = .negated) ∨
      tf = .negated ∨ inno = .negated) := by
  simp [art26Para1RdAndTax, art26Para2TechFund, art26RdFocuses, art26TaxScopes, art26BudgetTiers,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第二十九条：地方各级政府机耕道路等基建维护 vs 县级以上地方免费信息服务 -/

/-- 第二十九条第一款明列的农业机械化基础设施两项工作（建设、维护）。 -/
@[legal_model, legal_non_action] inductive InfraWork where
  | construction
  | maintenance
  deriving DecidableEq, Repr

@[legal_model] def art29InfraWorks : LegalModel (List InfraWork) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 29, "1"⟩, "地方各级人民政府应当采取措施加强农村机耕道路等农业机械化基础设施的建设和维护，为农业机械化创造条件。"⟩ : SourceText).literalModel
    "第二十九条第一款要求地方各级人民政府（含乡级）同时加强农村机耕道路等基础设施的建设与维护。"
    "“等”字涵盖机库、农机通行桥涵等其他农业机械化基础设施；中央政府不属“地方各级人民政府”。"
    [.construction, .maintenance]

@[legal_model] def art29InfraWorksMapping : EnumerationMapping art29InfraWorks :=
  art29InfraWorks.mapAtoms [("建设", .construction), ("维护", .maintenance)]

/-- 第二十九条第一款：核验地方各级人民政府加强农村机耕道路等基础设施建设与维护履职。 -/
@[legal_model] def art29Para1LocalInfra :
    LegalModel (FactStatus → FactStatus → (InfraWork → FactStatus) → FactStatus) :=
  art29InfraWorks.withExpected
    (fun isLocalPeoplesGov isAgriMechInfra works =>
      FactStatus.all
        ([isLocalPeoplesGov, isAgriMechInfra] ++ art29InfraWorks.expected.map works))
    "地方各级人民政府（含乡级）须对农村机耕道路等农机基础设施同时加强建设与维护，重建设轻维护不满足完整履职要求。"
    "基础设施具体权属与资金分担由地方配套法规确定。"

/-- 第二十九条第二款明列的农业机械化信息制度三环节（搜集、整理、发布）。 -/
@[legal_model, legal_non_action] inductive InfoSystemStage where
  | collection
  | organization
  | publication
  deriving DecidableEq, Repr

@[legal_model] def art29InfoStages : LegalModel (List InfoSystemStage) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 29, "2"⟩, "县级以上地方人民政府主管农业机械化工作的部门应当建立农业机械化信息搜集、整理、发布制度，为农民和农业生产经营组织免费提供信息服务。"⟩ : SourceText).literalModel
    "第二十九条第二款要求建立包含搜集、整理、发布三环节的完整信息制度。"
    "本款义务主体限定为县级以上地方人民政府主管农业机械化工作的部门，不包含乡级政府与国务院部门。"
    [.collection, .organization, .publication]

@[legal_model] def art29InfoStagesMapping : EnumerationMapping art29InfoStages :=
  art29InfoStages.mapAtoms [("搜集", .collection), ("整理", .organization), ("发布", .publication)]

/-- 第二十九条第二款：核验县级以上地方农机主管部门信息制度建设及免费提供信息服务合规性。
参数：`feeChargedFen` 为向农民或农业生产经营组织收取的信息服务费（单位：分），`some 0` 为免费，`some (n+1)` 违规，`none` 未定。 -/
@[legal_model] def art29Para2FreeInfoService :
    LegalModel (FactStatus → (InfoSystemStage → FactStatus) →
      (Beneficiary → FactStatus) → Option Nat → FactStatus) :=
  art29InfoStages.withExpected
    (fun isCountyAboveLocalDept stages beneficiary feeChargedFen =>
      FactStatus.all
        ([isCountyAboveLocalDept] ++
         art29InfoStages.expected.map stages ++
         [anyFact (art1Beneficiaries.expected.map beneficiary),
          feeIsZero feeChargedFen]))
    "县级以上地方农机主管部门须同时建立搜集、整理、发布制度，并向农民或农业生产经营组织零收费（0分）提供信息服务。"
    "收取任何费用（≥1分）或缺失发布等任一环节均阻断本款合规；收费额未知时保持未定。"

theorem art29_iff (loc infra dept : FactStatus)
    (w : InfraWork → FactStatus) (st : InfoSystemStage → FactStatus)
    (ben : Beneficiary → FactStatus) (fee : Option Nat) :
    (art29Para1LocalInfra.expected loc infra w = .established ↔
      loc = .established ∧ infra = .established ∧
      w .construction = .established ∧ w .maintenance = .established) ∧
    (art29Para1LocalInfra.expected loc infra w = .negated ↔
      loc = .negated ∨ infra = .negated ∨
      w .construction = .negated ∨ w .maintenance = .negated) ∧
    (art29Para2FreeInfoService.expected dept st ben fee = .established ↔
      dept = .established ∧
      st .collection = .established ∧ st .organization = .established ∧ st .publication = .established ∧
      (ben .farmer = .established ∨ ben .agriOrg = .established) ∧
      fee = some 0) ∧
    (art29Para2FreeInfoService.expected dept st ben fee = .negated ↔
      dept = .negated ∨
      st .collection = .negated ∨ st .organization = .negated ∨ st .publication = .negated ∨
      (ben .farmer = .negated ∧ ben .agriOrg = .negated) ∨
      ∃ n, fee = some (n + 1)) := by
  have hfee : feeIsZero fee = .established ↔ fee = some 0 := by
    cases fee with
    | none => simp [feeIsZero]
    | some n => cases n <;> simp [feeIsZero]
  have hfeeNeg : feeIsZero fee = .negated ↔ ∃ n, fee = some (n + 1) := by
    cases fee with
    | none => simp [feeIsZero]
    | some n => cases n <;> simp [feeIsZero]
  simp [art29Para1LocalInfra, art29Para2FreeInfoService, art29InfraWorks, art29InfoStages,
    art1Beneficiaries, LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff, hfee, hfeeNeg]

/-- 第29条跨款层级对比与免费边界：乡级政府承担第1款基建维护职责而不承担第2款信息制度职责；县级以上部门收1分信息费即违背第2款“免费”要求。 -/
theorem art29_tier_asymmetry_and_free_boundary :
    let ben : Beneficiary → FactStatus := fun r => if r = .agriOrg then .established else .negated
    art29Para1LocalInfra.expected .established .established (fun _ => .established) = .established ∧
    art29Para2FreeInfoService.expected .negated (fun _ => .established) ben (some 0) = .negated ∧
    art29Para2FreeInfoService.expected .established (fun _ => .established) ben (some 1) = .negated ∧
    art29Para2FreeInfoService.expected .established (fun _ => .established) ben none = .undetermined := by
  decide

/-! ## 逐条原文—规则机器核验（NormVerify）完整原文映射 -/

/-- 第 11 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt11P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt11P1Scope : LegalModel (List NVArt11P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 11) "1" "国家加强农业机械化标准体系建设，制定和完善农业机械产品质量、维修质量和作业质量等标准。对农业机械产品涉及人身安全、农产品质量安全和环境保护的技术要求，应当按照有关法律、行政法规的规定制定强制执行的技术规范。")
    "第 11 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 11 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt11P1Mapping : LegalModel.EnumerationMapping nvArt11P1Scope :=
  nvArt11P1Scope.mapSingle "国家加强农业机械化标准体系建设，制定和完善农业机械产品质量、维修质量和作业质量等标准。对农业机械产品涉及人身安全、农产品质量安全和环境保护的技术要求，应当按照有关法律、行政法规的规定制定强制执行的技术规范。"

/-- 第 12 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt12P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt12P1Scope : LegalModel (List NVArt12P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 12) "1" "市场监督管理部门应当依法组织对农业机械产品质量的监督抽查，加强对农业机械产品市场的监督管理工作。")
    "第 12 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 12 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt12P1Mapping : LegalModel.EnumerationMapping nvArt12P1Scope :=
  nvArt12P1Scope.mapSingle "市场监督管理部门应当依法组织对农业机械产品质量的监督抽查，加强对农业机械产品市场的监督管理工作。"

/-- 第 12 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt12P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt12P2Scope : LegalModel (List NVArt12P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 12) "2" "国务院农业行政主管部门和省级人民政府主管农业机械化工作的部门根据农业机械使用者的投诉情况和农业生产的实际需要，可以组织对在用的特定种类农业机械产品的适用性、安全性、可靠性和售后服务状况进行调查，并公布调查结果。")
    "第 12 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 12 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt12P2Mapping : LegalModel.EnumerationMapping nvArt12P2Scope :=
  nvArt12P2Scope.mapSingle "国务院农业行政主管部门和省级人民政府主管农业机械化工作的部门根据农业机械使用者的投诉情况和农业生产的实际需要，可以组织对在用的特定种类农业机械产品的适用性、安全性、可靠性和售后服务状况进行调查，并公布调查结果。"

/-- 第 13 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt13P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt13P1Scope : LegalModel (List NVArt13P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 13) "1" "农业机械生产者、销售者应当对其生产、销售的农业机械产品质量负责，并按照国家有关规定承担零配件供应和培训等售后服务责任。")
    "第 13 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 13 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt13P1Mapping : LegalModel.EnumerationMapping nvArt13P1Scope :=
  nvArt13P1Scope.mapSingle "农业机械生产者、销售者应当对其生产、销售的农业机械产品质量负责，并按照国家有关规定承担零配件供应和培训等售后服务责任。"

/-- 第 13 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt13P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt13P2Scope : LegalModel (List NVArt13P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 13) "2" "农业机械生产者应当按照国家标准、行业标准和保障人身安全的要求，在其生产的农业机械产品上设置必要的安全防护装置、警示标志和中文警示说明。")
    "第 13 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 13 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt13P2Mapping : LegalModel.EnumerationMapping nvArt13P2Scope :=
  nvArt13P2Scope.mapSingle "农业机械生产者应当按照国家标准、行业标准和保障人身安全的要求，在其生产的农业机械产品上设置必要的安全防护装置、警示标志和中文警示说明。"

/-- 第 17 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt17P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt17P1Scope : LegalModel (List NVArt17P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 17) "1" "县级以上人民政府可以根据实际情况，在不同的农业区域建立农业机械化示范基地，并鼓励农业机械生产者、经营者等建立农业机械示范点，引导农民和农业生产经营组织使用先进适用的农业机械。")
    "第 17 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 17 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt17P1Mapping : LegalModel.EnumerationMapping nvArt17P1Scope :=
  nvArt17P1Scope.mapSingle "县级以上人民政府可以根据实际情况，在不同的农业区域建立农业机械化示范基地，并鼓励农业机械生产者、经营者等建立农业机械示范点，引导农民和农业生产经营组织使用先进适用的农业机械。"

/-- 第 19 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt19P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt19P1Scope : LegalModel (List NVArt19P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 19) "1" "国家鼓励和支持农民合作使用农业机械，提高农业机械利用率和作业效率，降低作业成本。")
    "第 19 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 19 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt19P1Mapping : LegalModel.EnumerationMapping nvArt19P1Scope :=
  nvArt19P1Scope.mapSingle "国家鼓励和支持农民合作使用农业机械，提高农业机械利用率和作业效率，降低作业成本。"

/-- 第 19 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt19P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt19P2Scope : LegalModel (List NVArt19P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 19) "2" "国家支持和保护农民在坚持家庭承包经营的基础上，自愿组织区域化、标准化种植，提高农业机械的作业水平。任何单位和个人不得以区域化、标准化种植为借口，侵犯农民的土地承包经营权。")
    "第 19 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 19 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt19P2Mapping : LegalModel.EnumerationMapping nvArt19P2Scope :=
  nvArt19P2Scope.mapSingle "国家支持和保护农民在坚持家庭承包经营的基础上，自愿组织区域化、标准化种植，提高农业机械的作业水平。任何单位和个人不得以区域化、标准化种植为借口，侵犯农民的土地承包经营权。"

/-- 第 22 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt22P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt22P1Scope : LegalModel (List NVArt22P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 22) "1" "各级人民政府应当采取措施，鼓励和扶持发展多种形式的农业机械服务组织，推进农业机械化信息网络建设，完善农业机械化服务体系。农业机械服务组织应当根据农民、农业生产经营组织的需求，提供农业机械示范推广、实用技术培训、维修、信息、中介等社会化服务。")
    "第 22 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 22 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt22P1Mapping : LegalModel.EnumerationMapping nvArt22P1Scope :=
  nvArt22P1Scope.mapSingle "各级人民政府应当采取措施，鼓励和扶持发展多种形式的农业机械服务组织，推进农业机械化信息网络建设，完善农业机械化服务体系。农业机械服务组织应当根据农民、农业生产经营组织的需求，提供农业机械示范推广、实用技术培训、维修、信息、中介等社会化服务。"

/-- 第 23 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt23P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt23P1Scope : LegalModel (List NVArt23P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 23) "1" "国家设立的基层农业机械技术推广机构应当以试验示范基地为依托，为农民和农业生产经营组织无偿提供公益性农业机械技术的推广、培训等服务。")
    "第 23 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 23 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt23P1Mapping : LegalModel.EnumerationMapping nvArt23P1Scope :=
  nvArt23P1Scope.mapSingle "国家设立的基层农业机械技术推广机构应当以试验示范基地为依托，为农民和农业生产经营组织无偿提供公益性农业机械技术的推广、培训等服务。"

/-- 第 24 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt24P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt24P1Scope : LegalModel (List NVArt24P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 24) "1" "从事农业机械维修，应当具备与维修业务相适应的仪器、设备和具有农业机械维修职业技能的技术人员，保证维修质量。维修质量不合格的，维修者应当免费重新修理；造成人身伤害或者财产损失的，维修者应当依法承担赔偿责任。")
    "第 24 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 24 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt24P1Mapping : LegalModel.EnumerationMapping nvArt24P1Scope :=
  nvArt24P1Scope.mapSingle "从事农业机械维修，应当具备与维修业务相适应的仪器、设备和具有农业机械维修职业技能的技术人员，保证维修质量。维修质量不合格的，维修者应当免费重新修理；造成人身伤害或者财产损失的，维修者应当依法承担赔偿责任。"

/-- 第 25 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt25P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt25P1Scope : LegalModel (List NVArt25P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 25) "1" "农业机械生产者、经营者、维修者可以依照法律、行政法规的规定，自愿成立行业协会，实行行业自律，为会员提供服务，维护会员的合法权益。")
    "第 25 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 25 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt25P1Mapping : LegalModel.EnumerationMapping nvArt25P1Scope :=
  nvArt25P1Scope.mapSingle "农业机械生产者、经营者、维修者可以依照法律、行政法规的规定，自愿成立行业协会，实行行业自律，为会员提供服务，维护会员的合法权益。"

/-- 第 26 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt26P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt26P1Scope : LegalModel (List NVArt26P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 26) "1" "国家采取措施，鼓励和支持农业机械生产者增加新产品、新技术、新工艺的研究开发投入，并对农业机械的科研开发和制造实施税收优惠政策。")
    "第 26 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 26 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt26P1Mapping : LegalModel.EnumerationMapping nvArt26P1Scope :=
  nvArt26P1Scope.mapSingle "国家采取措施，鼓励和支持农业机械生产者增加新产品、新技术、新工艺的研究开发投入，并对农业机械的科研开发和制造实施税收优惠政策。"

/-- 第 26 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt26P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt26P2Scope : LegalModel (List NVArt26P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 26) "2" "中央和地方财政预算安排的科技开发资金应当对农业机械工业的技术创新给予支持。")
    "第 26 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 26 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt26P2Mapping : LegalModel.EnumerationMapping nvArt26P2Scope :=
  nvArt26P2Scope.mapSingle "中央和地方财政预算安排的科技开发资金应当对农业机械工业的技术创新给予支持。"

/-- 第 29 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt29P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt29P1Scope : LegalModel (List NVArt29P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 29) "1" "地方各级人民政府应当采取措施加强农村机耕道路等农业机械化基础设施的建设和维护，为农业机械化创造条件。")
    "第 29 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 29 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt29P1Mapping : LegalModel.EnumerationMapping nvArt29P1Scope :=
  nvArt29P1Scope.mapSingle "地方各级人民政府应当采取措施加强农村机耕道路等农业机械化基础设施的建设和维护，为农业机械化创造条件。"

/-- 第 29 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt29P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt29P2Scope : LegalModel (List NVArt29P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 29) "2" "县级以上地方人民政府主管农业机械化工作的部门应当建立农业机械化信息搜集、整理、发布制度，为农民和农业生产经营组织免费提供信息服务。")
    "第 29 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 29 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt29P2Mapping : LegalModel.EnumerationMapping nvArt29P2Scope :=
  nvArt29P2Scope.mapSingle "县级以上地方人民政府主管农业机械化工作的部门应当建立农业机械化信息搜集、整理、发布制度，为农民和农业生产经营组织免费提供信息服务。"

end CnLaw.Semantics.Economic.AgriculturalMechanization.StandardsAndServices
