import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公职人员政务处分法》第四十九条纠错与第六十条恢复、补偿

2020 年 7 月 1 日施行的现行文本（`cn_02_046`），官方来源国家法律法规数据库
https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块依次核验第四十九条三款（刑事责任、行政处罚、原生效裁判改变后的重新处理）
以及第六十条（变更调整、撤销恢复、错误没收追缴返还、第五十七、五十八条情形补偿）。
第五十七、五十八条所列具体事由未在本专题法源文本中展开，仅作外部事实输入，不编造。
第六十条第一款“恢复薪酬待遇”是否当然包含补发被开除期间工资，与第二款补偿限定之间
的关系以并列候选解释建模，全部标为 `unverified`，不进入现行规则集，不擅自定性。
-/
namespace CnLaw.Semantics.PublicOfficeRestoration

open CnLaw CnLaw.Organization

/-- 纯三值逻辑辅助判据：析取确定为真当且仅当至少一支确定为真。 -/
@[legal_auxiliary "三值逻辑析取判据，用于分解第六十条补偿条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第四十九条：刑事责任、行政处罚与改判纠错 -/

/-- 第四十九条三款所需输入。各事实是否成立分别由外部核定；
“应当给予政务处分”“经立案调查核实”与“对原政务处分决定产生影响”在条文中分列。 -/
@[legal_model] structure CorrectionFacts where
  criminalAccountability : FactStatus
  adminPenalty : FactStatus
  shouldSanction : FactStatus
  verifiedThroughInvestigation : FactStatus
  sanctionMade : FactStatus
  originalChanged : FactStatus
  affectsSanction : FactStatus

/-- 第四十九条第一款：依法受到刑事责任追究的，监察机关应当给予政务处分。 -/
@[legal_model] def criminalSanctionDuty (f : CorrectionFacts) : FactStatus :=
  f.criminalAccountability

@[legal_source] def article49p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_046", "2020-06-20", ArticleId.ordinary 49, "1"⟩
  quotation := "公职人员依法受到刑事责任追究的，监察机关应当根据司法机关的生效判决、裁定、决定及其认定的事实和情节，依照本法规定给予政务处分。"

@[legal_model] def criminalSanctionModel : LegalModel (CorrectionFacts → FactStatus) :=
  ⟨{ source := article49p1
     methods := [.literal]
     conclusion := "依法受到刑事责任追究是给予政务处分的法定触发事实；处分种类和幅度另依本法规定。"
     scopeNote := "只判断触发状态，不把刑事责任追究事实直接等同于岗位处分结果，也不判断司法文书效力。"
     externalFacts := ["是否依法受到刑事责任追究，以及生效判决、裁定、决定认定的事实和情节。"] },
   criminalSanctionDuty⟩

/-- 第四十九条第二款：受到行政处罚且应当给予政务处分的，经立案调查核实后可以给予处分。 -/
@[legal_model] def adminSanctionBasis (f : CorrectionFacts) : FactStatus :=
  (f.adminPenalty.and f.shouldSanction).and f.verifiedThroughInvestigation

@[legal_source] def article49p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_046", "2020-06-20", ArticleId.ordinary 49, "2"⟩
  quotation := "公职人员依法受到行政处罚，应当给予政务处分的，监察机关可以根据行政处罚决定认定的事实和情节，经立案调查核实后，依照本法给予政务处分。"

@[legal_model] def adminSanctionModel : LegalModel (CorrectionFacts → FactStatus) :=
  ⟨{ source := article49p2
     methods := [.literal]
     conclusion := "行政处罚、应当给予政务处分与经立案调查核实三者同时具备，才进入可以给予政务处分的范围；行政处罚决定认定的事实和情节仍须核实。"
     scopeNote := "“可以”不改变条件判断，本模型不推定监察机关实际作出处分或必须作出处分。"
     externalFacts := ["是否依法受到行政处罚、是否应当给予政务处分及是否经立案调查核实。"] },
   adminSanctionBasis⟩

/-- 第四十九条第三款：已依前两款作出处分后，原生效裁判改变且影响原处分的，
应予重新作出相应处理。 -/
@[legal_model] def correctionRedeterminationDuty (f : CorrectionFacts) : FactStatus :=
  f.sanctionMade.and (f.originalChanged.and f.affectsSanction)

@[legal_source] def article49p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_046", "2020-06-20", ArticleId.ordinary 49, "3"⟩
  quotation := "监察机关根据本条第一款、第二款的规定作出政务处分后，司法机关、行政机关依法改变原生效判决、裁定、决定等，对原政务处分决定产生影响的，监察机关应当根据改变后的判决、裁定、决定等重新作出相应处理。"

@[legal_model] def correctionRedeterminationModel : LegalModel (CorrectionFacts → FactStatus) :=
  ⟨{ source := article49p3
     methods := [.literal, .systematic]
     supporting := [⟨article49p1, .relatedProvision, "前提之一是依第一款作出的政务处分。"⟩,
       ⟨article49p2, .relatedProvision, "前提之二是依第二款作出的政务处分。"⟩]
     conclusion := "已经依前两款作出政务处分、原生效裁判被依法改变且影响原处分，三者同时具备时监察机关应当重新作出相应处理；该机制独立于第六十条的复审、复核补偿条款。"
     scopeNote := "只判断重新处理的触发条件，不决定重新处理后处分种类，也不把“重新处理”直接等同于撤销原处分或补发工资。"
     externalFacts := ["是否已依前两款作出处分、原生效裁判是否被依法改变及其对原处分的影响。"] },
   correctionRedeterminationDuty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem criminalSanction_iff (f : CorrectionFacts) :
    criminalSanctionModel.expected f = .established ↔
      f.criminalAccountability = .established := by
  simp [criminalSanctionModel, criminalSanctionDuty]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem adminSanction_iff (f : CorrectionFacts) :
    adminSanctionModel.expected f = .established ↔
      f.adminPenalty = .established ∧ f.shouldSanction = .established ∧
        f.verifiedThroughInvestigation = .established := by
  simp [adminSanctionModel, adminSanctionBasis, FactStatus.and_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem correctionRedetermination_iff (f : CorrectionFacts) :
    correctionRedeterminationModel.expected f = .established ↔
      f.sanctionMade = .established ∧ f.originalChanged = .established ∧
        f.affectsSanction = .established := by
  simp [correctionRedeterminationModel, correctionRedeterminationDuty,
    FactStatus.and_eq_established_iff]

/-! ## 第六十条：变更调整、撤销恢复与薪酬损失补偿 -/

/-- 第六十条所需事实。`under57or58` 指属于第五十七条、第五十八条规定情形；
`under49p3` 指属于第四十九条第三款改判纠错情形；两者可分别存在。 -/
@[legal_model] structure RemedyFacts where
  changed : FactStatus
  needsAdjustment : FactStatus
  revoked : FactStatus
  mitigated : FactStatus
  under57or58 : FactStatus
  under49p3 : FactStatus
  confiscationWrong : FactStatus

/-- 第六十条第一款三项法律效果：变更时调整、撤销时恢复、错误没收追缴时返还赔偿。 -/
@[legal_model] structure GeneralRemedyResult where
  adjustmentDuty : FactStatus
  restorationDuty : FactStatus
  propertyReturnDuty : FactStatus

@[legal_model] def generalRemedyRules (f : RemedyFacts) : GeneralRemedyResult where
  adjustmentDuty := f.changed.and f.needsAdjustment
  restorationDuty := f.revoked
  propertyReturnDuty := f.confiscationWrong

@[legal_source] def article60p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_046", "2020-06-20", ArticleId.ordinary 60, "1"⟩
  quotation := "公职人员的政务处分决定被变更，需要调整该公职人员的职务、职级、衔级、级别、岗位和职员等级或者薪酬待遇等的，应当按照规定予以调整。政务处分决定被撤销的，应当恢复该公职人员的级别、薪酬待遇，按照原职务、职级、衔级、岗位和职员等级安排相应的职务、职级、衔级、岗位和职员等级，并在原政务处分决定公布范围内为其恢复名誉。没收、追缴财物错误的，应当依法予以返还、赔偿。"

@[legal_model] def generalRemedyModel :
    LegalModel (RemedyFacts → GeneralRemedyResult) :=
  ⟨{ source := article60p1
     methods := [.literal]
     conclusion := "处分决定被变更且需要调整的，应当调整；被撤销的，应当恢复级别与薪酬待遇、安排相应职务并恢复名誉；错误没收、追缴财物的，应当返还、赔偿。"
     scopeNote := "第一款未明定“恢复薪酬待遇”是否包含补发被开除期间工资，本模型只输出恢复义务是否触发，不将其扩张解释为当然补发。"
     externalFacts := ["处分是否被变更、是否需要调整、是否被撤销，以及没收追缴是否错误。"] },
   generalRemedyRules⟩

/-- 第六十条第二款：仅在第五十七条、第五十八条情形下被撤销或减轻处分的，
对其薪酬待遇损失予以补偿。 -/
@[legal_model] def remunerationLossCompensation (f : RemedyFacts) : FactStatus :=
  f.under57or58.and (f.revoked.or f.mitigated)

@[legal_source] def article60p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_046", "2020-06-20", ArticleId.ordinary 60, "2"⟩
  quotation := "公职人员因有本法第五十七条、第五十八条规定的情形被撤销政务处分或者减轻政务处分的，应当对其薪酬待遇受到的损失予以补偿。"

@[legal_model] def remunerationCompensationModel : LegalModel (RemedyFacts → FactStatus) :=
  ⟨{ source := article60p2
     methods := [.literal, .systematic]
     supporting := [⟨article49p3, .relatedProvision, "第四十九条第三款另设改判纠错后的重新处理机制，并非第五十七、五十八条的复审、复核情形。"⟩]
     conclusion := "薪酬待遇损失补偿的法定触发限于第五十七条、第五十八条情形且处分被撤销或减轻；第四十九条第三款改判纠错不在该明示限定内。"
     scopeNote := "只判断补偿条件是否具备，不判断补发标准、金额或是否与其他救济竞合。"
     externalFacts := ["是否属于第五十七条或第五十八条规定情形、处分是否被撤销或减轻以及薪酬损失范围。"] },
   remunerationLossCompensation⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem generalRemedy_iff (f : RemedyFacts) :
    (generalRemedyModel.expected f).adjustmentDuty = .established ↔
      f.changed = .established ∧ f.needsAdjustment = .established := by
  simp [generalRemedyModel, generalRemedyRules, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。撤销处分即触发第一款的恢复义务。 -/
theorem restorationDuty_iff (f : RemedyFacts) :
    (generalRemedyModel.expected f).restorationDuty = .established ↔
      f.revoked = .established := by
  simp [generalRemedyModel, generalRemedyRules]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem propertyReturn_iff (f : RemedyFacts) :
    (generalRemedyModel.expected f).propertyReturnDuty = .established ↔
      f.confiscationWrong = .established := by
  simp [generalRemedyModel, generalRemedyRules]

/-- 防误报；不作为缺陷入库；待法学复核。薪酬损失补偿须有第五十七、五十八条情形，
并同时具备撤销或减轻之一。 -/
theorem remunerationCompensation_iff (f : RemedyFacts) :
    remunerationCompensationModel.expected f = .established ↔
      f.under57or58 = .established ∧
        (f.revoked = .established ∨ f.mitigated = .established) := by
  simp [remunerationCompensationModel, remunerationLossCompensation,
    FactStatus.and_eq_established_iff, or_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。核心文本落差：第四十九条第三款改判纠错后
处分被撤销，第六十条第一款的恢复义务成立，但若不同时属于第五十七、五十八条情形，
第六十条第二款的薪酬损失补偿条件不成立；本定理不断言补发工资必然被排除。 -/
theorem correction_revocation_without_57_58_compensation (f : RemedyFacts)
    (hrevoked : f.revoked = .established)
    (_hcorrect : f.under49p3 = .established)
    (hno : f.under57or58 = .negated) :
    (generalRemedyModel.expected f).restorationDuty = .established ∧
      remunerationCompensationModel.expected f = .negated := by
  constructor
  · simp [generalRemedyModel, generalRemedyRules, hrevoked]
  · simp [remunerationCompensationModel, remunerationLossCompensation, hno,
      FactStatus.and]

/-- 合成对照：仅依第四十九条第三款纠错撤销、不属于第五十七或五十八条时，
恢复义务成立而补偿触发条件否定；若同时属于第五十七或五十八条并减轻处分，则补偿成立。 -/
theorem remedy_boundaries :
    let base : RemedyFacts :=
      { changed := .negated, needsAdjustment := .negated, revoked := .established
        mitigated := .negated, under57or58 := .negated, under49p3 := .established
        confiscationWrong := .negated }
    (generalRemedyModel.expected base).restorationDuty = .established ∧
    remunerationCompensationModel.expected base = .negated ∧
    remunerationCompensationModel.expected
      ({ base with under57or58 := .established } : RemedyFacts) = .established ∧
    remunerationCompensationModel.expected
      ({ base with under57or58 := .established, revoked := .negated, mitigated := .negated } :
        RemedyFacts) = .negated ∧
    remunerationCompensationModel.expected
      ({ base with under57or58 := .undetermined } : RemedyFacts) = .undetermined := by
  decide

/-! ## 恢复薪酬待遇是否含补发期间工资：并列候选解释，均未核验 -/

/-- `broad = true` 表示第六十条第一款“恢复薪酬待遇”当然包含补发被开除期间工资；
`broad = false` 表示补发限于第二款明示的第五十七、五十八条情形。两者均标 `unverified`。 -/
@[legal_auxiliary "第六十条恢复薪酬待遇是否含补发工资的未核验候选解释"]
def backPayCandidate (broad : Bool) : Interpretation.Candidate RemedyFacts where
  id := if broad then "publicOffice.restoration.broadBackPay"
    else "publicOffice.restoration.compensationLimited"
  provisionId := "cn_02_046:60"
  methods := if broad then [.literal, .systematic] else [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国公职人员政务处分法》第六十条"
    scopeNote := "比较第一款恢复薪酬待遇与第二款损失补偿限定之间的关系；第四十九条第三款纠错情形未列入第二款。" }
  status := .unverified
  applies := fun (_ : RemedyFacts) => True
  holds := fun (f : RemedyFacts) =>
    if broad then f.revoked = .established
    else f.revoked = .established ∧ f.under57or58 = .established

/-- 防误报；不作为缺陷入库；待法学复核。两个补发口径候选均未核验，并在第四十九条
第三款纠错撤销且不属于第五十七、五十八条时产生分歧；调用方须保留未决，不得择一。 -/
theorem backPay_candidates_unverified_and_disagree :
    (backPayCandidate true).isCurrent = false ∧
    (backPayCandidate false).isCurrent = false ∧
    (generalRemedyModel.expected
      ({ changed := .negated, needsAdjustment := .negated, revoked := .established,
         mitigated := .negated, under57or58 := .negated, under49p3 := .established,
         confiscationWrong := .negated } : RemedyFacts)).restorationDuty = .established ∧
    Interpretation.DisagreeOn
      (fun (f : RemedyFacts) => f.revoked = .established ∧ f.under49p3 = .established ∧
        f.under57or58 = .negated)
      (fun (f : RemedyFacts) => (generalRemedyModel.expected f).restorationDuty = .established)
      (fun (f : RemedyFacts) => (generalRemedyModel.expected f).restorationDuty = .established ∧
        remunerationCompensationModel.expected f = .established) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [generalRemedyModel, generalRemedyRules]
  · refine ⟨({ changed := .negated, needsAdjustment := .negated, revoked := .established,
                mitigated := .negated, under57or58 := .negated, under49p3 := .established,
                confiscationWrong := .negated } : RemedyFacts),
      ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
    intro h
    exact absurd h.2 (by decide)

/-! ## 逐条原文—规则机器核验投影（第 49、60 条） -/

/-- 第 49、60 条规范分句。 -/
@[legal_model, legal_non_action] inductive RestorationClause where
  | art49Para1CriminalSanction
  | art49Para2AdminSanction
  | art49Para3Redetermination
  | art60Para1AdjustDuty
  | art60Para1RestoreDuty
  | art60Para1ReturnPropertyDuty
  | art60Para2CompensationDuty
  deriving DecidableEq, Repr

@[legal_model] def art49Para1Model : LegalModel (List RestorationClause) :=
  article49p1.literalModel
    "公职人员依法受刑事责任追究的，监察机关根据生效裁判给予政务处分。"
    "仅核对第 49 条第 1 款。"
    [.art49Para1CriminalSanction]
@[legal_model] def art49Para1Map : LegalModel.EnumerationMapping art49Para1Model :=
  art49Para1Model.mapSingleExplicit
    "公职人员依法受到刑事责任追究的，监察机关应当根据司法机关的生效判决、裁定、决定及其认定的事实和情节，依照本法规定给予政务处分"
    [.art49Para1CriminalSanction]
@[norm_projection] def art49Para1Projection : LegalModel.EnumerationProjection art49Para1Model :=
  art49Para1Map.statement .duty "监察机关"
    (decode := art49Para1Map.decodeExact
      "根据司法机关的生效判决、裁定、决定及其认定的事实和情节，依照本法规定给予政务处分"
      "公职人员依法受到刑事责任追究的，监察机关应当根据司法机关的生效判决、裁定、决定及其认定的事实和情节，依照本法规定给予政务处分")
    (prerequisites := ["公职人员依法受到刑事责任追究"])

@[legal_model] def art49Para2Model : LegalModel (List RestorationClause) :=
  article49p2.literalModel
    "受行政处罚且应予政务处分的，监察机关经立案调查核实后可给予政务处分。"
    "仅核对第 49 条第 2 款。"
    [.art49Para2AdminSanction]
@[legal_model] def art49Para2Map : LegalModel.EnumerationMapping art49Para2Model :=
  art49Para2Model.mapSingleExplicit
    "公职人员依法受到行政处罚，应当给予政务处分的，监察机关可以根据行政处罚决定认定的事实和情节，经立案调查核实后，依照本法给予政务处分"
    [.art49Para2AdminSanction]
@[norm_projection] def art49Para2Projection : LegalModel.EnumerationProjection art49Para2Model :=
  art49Para2Map.statement .authority "监察机关"
    (decode := art49Para2Map.decodeExact
      "根据行政处罚决定认定的事实和情节，经立案调查核实后，依照本法给予政务处分"
      "公职人员依法受到行政处罚，应当给予政务处分的，监察机关可以根据行政处罚决定认定的事实和情节，经立案调查核实后，依照本法给予政务处分")
    (prerequisites := ["公职人员依法受到行政处罚", "应当给予政务处分"])

@[legal_model] def art49Para3Model : LegalModel (List RestorationClause) :=
  article49p3.literalModel
    "原生效裁判决定被依法改变影响原政务处分的，监察机关须重新作出相应处理。"
    "仅核对第 49 条第 3 款。"
    [.art49Para3Redetermination]
@[legal_model] def art49Para3Map : LegalModel.EnumerationMapping art49Para3Model :=
  art49Para3Model.mapSingleExplicit
    "监察机关根据本条第一款、第二款的规定作出政务处分后，司法机关、行政机关依法改变原生效判决、裁定、决定等，对原政务处分决定产生影响的，监察机关应当根据改变后的判决、裁定、决定等重新作出相应处理"
    [.art49Para3Redetermination]
@[norm_projection] def art49Para3Projection : LegalModel.EnumerationProjection art49Para3Model :=
  art49Para3Map.statement .duty "监察机关"
    (decode := art49Para3Map.decodeExact
      "根据改变后的判决、裁定、决定等重新作出相应处理"
      "监察机关根据本条第一款、第二款的规定作出政务处分后，司法机关、行政机关依法改变原生效判决、裁定、决定等，对原政务处分决定产生影响的，监察机关应当根据改变后的判决、裁定、决定等重新作出相应处理")
    (prerequisites := ["司法机关、行政机关依法改变原生效判决、裁定、决定等", "对原政务处分决定产生影响"])

@[legal_model] def art60Para1AdjModel : LegalModel (List RestorationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 60 "1"
    "公职人员的政务处分决定被变更，需要调整该公职人员的职务、职级、衔级、级别、岗位和职员等级或者薪酬待遇等的，应当按照规定予以调整。").literalModel
    "政务处分决定被变更需要调整职务薪酬等的按规定予以调整。"
    "仅核对第 60 条第 1 款第 1 句。"
    [.art60Para1AdjustDuty]
@[legal_model] def art60Para1AdjMap : LegalModel.EnumerationMapping art60Para1AdjModel :=
  art60Para1AdjModel.mapSingleExplicit
    "公职人员的政务处分决定被变更，需要调整该公职人员的职务、职级、衔级、级别、岗位和职员等级或者薪酬待遇等的，应当按照规定予以调整"
    [.art60Para1AdjustDuty]
@[norm_projection] def art60Para1AdjProjection : LegalModel.EnumerationProjection art60Para1AdjModel :=
  art60Para1AdjMap.statement .duty "有关机关"
    (decode := art60Para1AdjMap.decodeExact
      "按照规定予以调整职务、职级、衔级、级别、岗位和职员等级或者薪酬待遇等"
      "公职人员的政务处分决定被变更，需要调整该公职人员的职务、职级、衔级、级别、岗位和职员等级或者薪酬待遇等的，应当按照规定予以调整")
    (prerequisites := ["政务处分决定被变更", "需要调整该公职人员的职务、职级、衔级、级别、岗位和职员等级或者薪酬待遇等"])

@[legal_model] def art60Para1RestModel : LegalModel (List RestorationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 60 "1"
    "政务处分决定被撤销的，应当恢复该公职人员的级别、薪酬待遇，按照原职务、职级、衔级、岗位和职员等级安排相应的职务、职级、衔级、岗位和职员等级，并在原政务处分决定公布范围内为其恢复名誉。").literalModel
    "政务处分决定被撤销的恢复级别薪酬待遇、安排相应职务并恢复名誉。"
    "仅核对第 60 条第 1 款第 2 句。"
    [.art60Para1RestoreDuty]
@[legal_model] def art60Para1RestMap : LegalModel.EnumerationMapping art60Para1RestModel :=
  art60Para1RestModel.mapSingleExplicit
    "政务处分决定被撤销的，应当恢复该公职人员的级别、薪酬待遇，按照原职务、职级、衔级、岗位和职员等级安排相应的职务、职级、衔级、岗位和职员等级，并在原政务处分决定公布范围内为其恢复名誉"
    [.art60Para1RestoreDuty]
@[norm_projection] def art60Para1RestProjection : LegalModel.EnumerationProjection art60Para1RestModel :=
  art60Para1RestMap.statement .duty "有关机关"
    (decode := art60Para1RestMap.decodeExact
      "恢复该公职人员的级别、薪酬待遇，按照原职务、职级、衔级、岗位和职员等级安排相应的职务、职级、衔级、岗位和职员等级，并在原政务处分决定公布范围内为其恢复名誉"
      "政务处分决定被撤销的，应当恢复该公职人员的级别、薪酬待遇，按照原职务、职级、衔级、岗位和职员等级安排相应的职务、职级、衔级、岗位和职员等级，并在原政务处分决定公布范围内为其恢复名誉")
    (prerequisites := ["政务处分决定被撤销"])

@[legal_model] def art60Para1RetModel : LegalModel (List RestorationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 60 "1"
    "没收、追缴财物错误的，应当依法予以返还、赔偿。").literalModel
    "没收、追缴财物错误的依法予以返还、赔偿。"
    "仅核对第 60 条第 1 款第 3 句。"
    [.art60Para1ReturnPropertyDuty]
@[legal_model] def art60Para1RetMap : LegalModel.EnumerationMapping art60Para1RetModel :=
  art60Para1RetModel.mapSingleExplicit "没收、追缴财物错误的，应当依法予以返还、赔偿" [.art60Para1ReturnPropertyDuty]
@[norm_projection] def art60Para1RetProjection : LegalModel.EnumerationProjection art60Para1RetModel :=
  art60Para1RetMap.statement .duty "有关机关"
    (decode := art60Para1RetMap.decodeExact
      "依法予以返还、赔偿"
      "没收、追缴财物错误的，应当依法予以返还、赔偿")
    (prerequisites := ["没收、追缴财物错误"])

@[legal_model] def art60Para2Model : LegalModel (List RestorationClause) :=
  article60p2.literalModel
    "因第 57、58 条情形被撤销或减轻政务处分的对薪酬待遇损失予以补偿。"
    "仅核对第 60 条第 2 款。"
    [.art60Para2CompensationDuty]
@[legal_model] def art60Para2Map : LegalModel.EnumerationMapping art60Para2Model :=
  art60Para2Model.mapSingleExplicit "公职人员因有本法第五十七条、第五十八条规定的情形被撤销政务处分或者减轻政务处分的，应当对其薪酬待遇受到的损失予以补偿"
  [.art60Para2CompensationDuty]
@[norm_projection] def art60Para2Projection : LegalModel.EnumerationProjection art60Para2Model :=
  art60Para2Map.statement .duty "有关机关"
    (decode := art60Para2Map.decodeExact
      "对其薪酬待遇受到的损失予以补偿"
      "公职人员因有本法第五十七条、第五十八条规定的情形被撤销政务处分或者减轻政务处分的，应当对其薪酬待遇受到的损失予以补偿")
    (prerequisites := ["公职人员因有本法第五十七条、第五十八条规定的情形被撤销政务处分或者减轻政务处分"])

end CnLaw.Semantics.PublicOfficeRestoration
