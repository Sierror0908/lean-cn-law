import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十六、六十四条：被害人赔偿优先与违法所得追缴退赔

2023 年修正、2024-03-01 施行的现行《中华人民共和国刑法》总则文本
（`cn_08_001`，`corpus/criminal_law_general.md`）第三十六条、第六十四条：
因犯罪行为使被害人遭受经济损失的，应当根据情况判处赔偿经济损失；
承担民事赔偿责任同时被判处罚金而财产不足以全部支付，或者被判处没收财产的，
应当先承担对被害人的民事赔偿责任；违法所得的一切财物应当追缴或者责令退赔，
被害人的合法财产应当及时返还，违禁品和供犯罪所用的本人财物应当予以没收，
没收的财物和罚金一律上缴国库，不得挪用和自行处理。

本模块只核第三十六、六十四条明列的赔偿、优先承担、财物类别、法定处理义务与
上缴/禁止挪用义务；违法所得与被害人合法财产竞合时的具体顺序、追缴与责令退赔
的选择、退赔范围、赔偿数额、没收执行程序与个案裁量由外部规范或事实核定。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CriminalProceedsRecovery

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定的通用展开"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为否定的通用展开"]
private theorem not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

/-! ## 一、第六十四条前段：违法所得、被害人合法财产、违禁品与犯罪所用本人财物 -/

@[legal_model] structure PropertyFacts where
  /-- 是否属于犯罪分子违法所得的一切财物。 -/
  illegalGain : FactStatus
  /-- 是否属于被害人的合法财产。 -/
  victimLawfulProperty : FactStatus
  /-- 是否属于违禁品。 -/
  contraband : FactStatus
  /-- 是否属于供犯罪所用的本人财物。 -/
  personalPropertyUsedInCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64Disposition :
    LegalModel (PropertyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 64 "1"
       "犯罪分子违法所得的一切财物，应当予以追缴或者责令退赔；对被害人的合法财产，应当及时返还；违禁品和供犯罪所用的本人财物，应当予以没收。"
     methods := [.literal]
     conclusion := "违法所得的一切财物应当追缴或者责令退赔；被害人的合法财产应当及时返还；违禁品或者供犯罪所用的本人财物应当予以没收。三个分量分别记录三项处理义务。"
     scopeNote := "第一分量记录追缴或责令退赔的义务，不自行选择追缴还是责令退赔；第二分量记录被害人合法财产的及时返还义务；第三分量记录没收义务，违禁品与供犯罪所用的本人财物任一成立即触发。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 64 "1"
         "违禁品和供犯罪所用的本人财物，应当予以没收。",
         .relatedProvision, "第四句明确违禁品与供犯罪所用的本人财物应当没收。"⟩]
     externalFacts := ["财物是否属于违法所得、被害人合法财产、违禁品或供犯罪所用的本人财物；追缴、责令退赔、返还与没收的具体执行。"] },
   fun f =>
     (f.illegalGain, f.victimLawfulProperty,
       f.contraband.or f.personalPropertyUsedInCrime)⟩

theorem art64_disposition_exact (f : PropertyFacts) :
    art64Disposition.expected f =
      (f.illegalGain, f.victimLawfulProperty,
        f.contraband.or f.personalPropertyUsedInCrime) := rfl

theorem art64_disposition_negated_iff (f : PropertyFacts) :
    ((art64Disposition.expected f).1 = .negated ↔
      f.illegalGain = .negated) ∧
    ((art64Disposition.expected f).2.1 = .negated ↔
      f.victimLawfulProperty = .negated) ∧
    ((art64Disposition.expected f).2.2 = .negated ↔
      f.contraband = .negated ∧
        f.personalPropertyUsedInCrime = .negated) := by
  simp [art64Disposition, or_negated_iff]

theorem art64_disposition_iff (f : PropertyFacts) :
    ((art64Disposition.expected f).1 = .established ↔
      f.illegalGain = .established) ∧
    ((art64Disposition.expected f).2.1 = .established ↔
      f.victimLawfulProperty = .established) ∧
    ((art64Disposition.expected f).2.2 = .established ↔
      f.contraband = .established ∨
        f.personalPropertyUsedInCrime = .established) := by
  unfold art64Disposition
  simp only [either_iff]
  grind

theorem art64_disposition_edges :
    ((art64Disposition.expected
      ⟨.established, .negated, .negated, .negated⟩).1 = .established) ∧
    ((art64Disposition.expected
      ⟨.negated, .established, .negated, .negated⟩).2.1 = .established) ∧
    ((art64Disposition.expected
      ⟨.negated, .negated, .established, .negated⟩).2.2 = .established) ∧
    ((art64Disposition.expected
      ⟨.negated, .negated, .negated, .established⟩).2.2 = .established) ∧
    ((art64Disposition.expected
      ⟨.negated, .negated, .negated, .negated⟩).2.2 = .negated) := by
  decide

/-- 同一财物同时属于违法所得与被害人合法财产时，追缴或责令退赔义务与返还义务
可以同时成立；条文未规定二者先后顺序。 -/
theorem art64_illegal_gain_and_victim_return_coexist :
    ((art64Disposition.expected
      ⟨.established, .established, .negated, .negated⟩).1 = .established) ∧
    ((art64Disposition.expected
      ⟨.established, .established, .negated, .negated⟩).2.1 = .established) := by
  decide

/-! ## 二、第六十四条后段：没收财物和罚金上缴国库、禁止挪用和自行处理 -/

@[legal_model] structure TreasuryFacts where
  /-- 是否属于没收的财物或者罚金。 -/
  confiscatedPropertyOrFine : FactStatus
  /-- 是否上缴国库。 -/
  paidToTreasury : FactStatus
  /-- 是否挪用或者自行处理。 -/
  misappropriatedOrSelfDisposed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64TreasuryCompliance :
    LegalModel (TreasuryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 64 "1"
       "没收的财物和罚金，一律上缴国库，不得挪用和自行处理。"
     methods := [.literal]
     conclusion := "属于没收的财物或者罚金的，应当一律上缴国库，并不得挪用或者自行处理；符合上缴国库且未挪用、未自行处理的，遵守本句。"
     scopeNote := "只核第六十四条后段的上缴与禁止挪用、自行处理义务；上缴期限、上缴机关、罚金执行程序与违反义务的后果由外部规范核定。"
     externalFacts := ["标的是否属于没收的财物或者罚金、是否上缴国库、是否挪用或者自行处理。"] },
   fun f =>
     f.confiscatedPropertyOrFine.and
       (f.paidToTreasury.and f.misappropriatedOrSelfDisposed.not)⟩

theorem art64_treasury_compliance_exact (f : TreasuryFacts) :
    art64TreasuryCompliance.expected f =
      f.confiscatedPropertyOrFine.and
        (f.paidToTreasury.and f.misappropriatedOrSelfDisposed.not) := rfl

theorem art64_treasury_compliance_negated_iff (f : TreasuryFacts) :
    art64TreasuryCompliance.expected f = .negated ↔
      f.confiscatedPropertyOrFine = .negated ∨
        f.paidToTreasury = .negated ∨
        f.misappropriatedOrSelfDisposed = .established := by
  simp [art64TreasuryCompliance, and_negated_iff, not_negated_iff]

theorem art64_treasury_compliance_iff (f : TreasuryFacts) :
    art64TreasuryCompliance.expected f = .established ↔
      f.confiscatedPropertyOrFine = .established ∧
        f.paidToTreasury = .established ∧
        f.misappropriatedOrSelfDisposed = .negated := by
  unfold art64TreasuryCompliance
  simp only [FactStatus.and_eq_established_iff, not_established_iff]

theorem art64_treasury_compliance_edges :
    art64TreasuryCompliance.expected
      ⟨.established, .established, .negated⟩ = .established ∧
    art64TreasuryCompliance.expected
      ⟨.established, .established, .established⟩ = .negated ∧
    art64TreasuryCompliance.expected
      ⟨.established, .negated, .negated⟩ = .negated ∧
    art64TreasuryCompliance.expected
      ⟨.negated, .established, .negated⟩ = .negated ∧
    art64TreasuryCompliance.expected
      ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

/-- 违禁品待核且非本人犯罪工具时没收位未定；确认违禁品后为是。 -/
theorem art64_confiscation_undetermined_edges :
    ((art64Disposition.expected
      ⟨.negated, .negated, .undetermined, .negated⟩).2.2 = .undetermined) ∧
    ((art64Disposition.expected
      ⟨.negated, .negated, .established, .negated⟩).2.2 = .established) := by
  decide

/-! ## 三、第三十六条：经济损失赔偿与民事赔偿优先 -/

@[legal_model] structure LossCompensationFacts where
  /-- 因犯罪行为使被害人遭受经济损失。 -/
  victimEconomicLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36Compensation :
    LegalModel (LossCompensationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 36 "1"
       "由于犯罪行为而使被害人遭受经济损失的，对犯罪分子除依法给予刑事处罚外，并应根据情况判处赔偿经济损失。"
     methods := [.literal]
     conclusion := "因犯罪行为使被害人遭受经济损失的，除依法给予刑事处罚外，还应当根据情况判处赔偿经济损失；损失事实成立时，赔偿判处义务即产生。"
     scopeNote := "只核第三十六条第一款的赔偿经济损失义务前提；赔偿数额、损失范围、根据情况的具体判断与刑事处罚并存关系另核。"
     externalFacts := ["被害人是否因犯罪行为遭受经济损失，具体损失数额与赔偿范围。"] },
   fun f => f.victimEconomicLoss⟩

theorem art36_compensation_iff (f : LossCompensationFacts) :
    art36Compensation.expected f = .established ↔
      f.victimEconomicLoss = .established := by
  simp [art36Compensation]

@[legal_model] structure PriorityFacts where
  /-- 是否承担民事赔偿责任。 -/
  civilCompensationLiability : FactStatus
  /-- 是否同时被判处罚金。 -/
  fined : FactStatus
  /-- 其财产不足以全部支付。 -/
  propertyInsufficientForAll : FactStatus
  /-- 是否被判处没收财产刑（须由第36条第二款刑罚事实核定，不能由第64条对犯罪工具或违禁品的没收自动推定）。 -/
  confiscation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36CivilPriority :
    LegalModel (PriorityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 36 "2"
       "承担民事赔偿责任的犯罪分子，同时被判处罚金，其财产不足以全部支付的，或者被判处没收财产的，应当先承担对被害人的民事赔偿责任。"
     methods := [.literal]
     conclusion := "承担民事赔偿责任，同时被判处罚金且财产不足以全部支付，或者被判处没收财产的，应当先承担对被害人的民事赔偿责任。"
     scopeNote := "只核第三十六条第二款的民事赔偿优先条件；第64条对犯罪工具、违禁品的没收不自动构成本款所称没收财产刑；罚金与没收财产的执行顺序、财产不足以全部支付的认定及其他债权竞合另核。"
     externalFacts := ["是否承担民事赔偿责任，是否同时被判处罚金且财产不足以全部支付，是否被判处没收财产。"] },
   fun f =>
     let fineBranch := f.fined.and f.propertyInsufficientForAll
     f.civilCompensationLiability.and (fineBranch.or f.confiscation)⟩

theorem art36_civil_priority_exact (f : PriorityFacts) :
    art36CivilPriority.expected f =
      f.civilCompensationLiability.and
        ((f.fined.and f.propertyInsufficientForAll).or f.confiscation) := rfl

theorem art36_civil_priority_negated_iff (f : PriorityFacts) :
    art36CivilPriority.expected f = .negated ↔
      f.civilCompensationLiability = .negated ∨
        ((f.fined = .negated ∨
          f.propertyInsufficientForAll = .negated) ∧
          f.confiscation = .negated) := by
  simp [art36CivilPriority, and_negated_iff, or_negated_iff]

theorem art36_civil_priority_iff (f : PriorityFacts) :
    art36CivilPriority.expected f = .established ↔
      f.civilCompensationLiability = .established ∧
        ((f.fined = .established ∧ f.propertyInsufficientForAll = .established) ∨
          f.confiscation = .established) := by
  unfold art36CivilPriority
  simp only [FactStatus.and_eq_established_iff, either_iff]

theorem art36_civil_priority_edges :
    art36CivilPriority.expected
      ⟨.established, .established, .established, .negated⟩ = .established ∧
    art36CivilPriority.expected
      ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art36CivilPriority.expected
      ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art36CivilPriority.expected
      ⟨.negated, .established, .established, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号与主要辅助来源，防止条文错位。
example :
    [(art64Disposition.reading.source.provision.article.base,
        art64Disposition.reading.source.provision.paragraph),
      (art64TreasuryCompliance.reading.source.provision.article.base,
        art64TreasuryCompliance.reading.source.provision.paragraph),
      (art36Compensation.reading.source.provision.article.base,
        art36Compensation.reading.source.provision.paragraph),
      (art36CivilPriority.reading.source.provision.article.base,
        art36CivilPriority.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(64, "1"), (64, "1"), (36, "1"), (36, "2")] := rfl

example :
    [art64Disposition.reading, art64TreasuryCompliance.reading,
      art36Compensation.reading, art36CivilPriority.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(64, "1")], [], [], []] := rfl

end CnLaw.Semantics.CriminalProceedsRecovery
