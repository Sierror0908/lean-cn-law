import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百八十九、一百九十三、一百九十八条：诉讼时效特别规则

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百八十九条、第一百九十三条、第一百九十八条：
当事人约定同一债务分期履行的，诉讼时效期间自最后一期履行期限届满之日起计算；
人民法院不得主动适用诉讼时效的规定；
法律对仲裁时效有规定的，依照其规定；没有规定的，适用诉讼时效的规定。

本模块只核上述条文明列的起算锚点、法院不得主动适用和仲裁时效适用关系；
分期履行约定是否存在、最后一期届满日、当事人是否提出时效抗辩、法院是否主动适用、
法律是否规定仲裁时效及具体期间计算由外部事实或审理者核定。第188、192、195、199条等
既有 `CivilTimeLimits` 及第190、191、194、196、197条既有专题另核，本模块不重复。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.CivilPrescriptionSpecialRules

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值否定为否定的通用展开"]
private theorem not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 一、第一百八十九条：同一债务分期履行的最后一期起算 -/

@[legal_model] structure InstallmentStartFacts where
  /-- 当事人约定同一债务分期履行。 -/
  agreedInstallmentSameDebt : FactStatus
  /-- 起算日等于最后一期履行期限届满日。 -/
  startDayEqualsLastDueDay : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录第189条分期履行起算规则是否适用；第二分量记录起算日是否符合最后一期届满日要求。 -/
@[legal_model] def art189InstallmentStart :
    LegalModel (InstallmentStartFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 189 "1"
       "当事人约定同一债务分期履行的，诉讼时效期间自最后一期履行期限届满之日起计算。"
     methods := [.literal]
     conclusion := "当事人约定同一债务分期履行的，诉讼时效期间自最后一期履行期限届满之日起计算；起算日应等于最后一期履行期限届满日，未约定同一债务分期履行时本条不以最后一期作为起算锚点。"
     scopeNote := "只核同一债务分期履行约定是否触发本条起算规则及起算日是否等于最后一期届满日；约定是否存在、是否同一债务、各期履行期限及届满日的具体计算由外部事实或审理者核定。"
     externalFacts := ["当事人是否约定同一债务分期履行，起算日是否等于最后一期履行期限届满日。"] },
   fun f =>
     (f.agreedInstallmentSameDebt,
       f.agreedInstallmentSameDebt.not.or f.startDayEqualsLastDueDay)⟩

theorem art189_installment_start_exact (f : InstallmentStartFacts) :
    art189InstallmentStart.expected f =
      (f.agreedInstallmentSameDebt,
        f.agreedInstallmentSameDebt.not.or f.startDayEqualsLastDueDay) := rfl

theorem art189_rule_applicable_iff (f : InstallmentStartFacts) :
    (art189InstallmentStart.expected f).1 = .established ↔
      f.agreedInstallmentSameDebt = .established := by
  simp [art189InstallmentStart]

theorem art189_rule_applicable_negated_iff (f : InstallmentStartFacts) :
    (art189InstallmentStart.expected f).1 = .negated ↔
      f.agreedInstallmentSameDebt = .negated := by
  simp [art189InstallmentStart]

theorem art189_start_compliant_iff (f : InstallmentStartFacts) :
    (art189InstallmentStart.expected f).2 = .established ↔
      f.agreedInstallmentSameDebt = .negated ∨
        f.startDayEqualsLastDueDay = .established := by
  unfold art189InstallmentStart
  simp [either_iff, not_established_iff]

theorem art189_start_compliant_negated_iff (f : InstallmentStartFacts) :
    (art189InstallmentStart.expected f).2 = .negated ↔
      f.agreedInstallmentSameDebt = .established ∧
        f.startDayEqualsLastDueDay = .negated := by
  unfold art189InstallmentStart
  simp [FactStatus.or_eq_negated_iff, not_negated_iff]

theorem art189_edges :
    (art189InstallmentStart.expected ⟨.negated, .negated⟩).2 = .established ∧
    (art189InstallmentStart.expected ⟨.established, .established⟩).2 = .established ∧
    (art189InstallmentStart.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art189InstallmentStart.expected ⟨.established, .undetermined⟩).2 = .undetermined ∧
    (art189InstallmentStart.expected ⟨.undetermined, .negated⟩).2 = .undetermined := by
  decide

/-! ## 二、第一百九十三条：人民法院不得主动适用诉讼时效 -/

@[legal_model] structure LimitationApplicationFacts where
  /-- 当事人提出诉讼时效抗辩。 -/
  partyRaisesLimitationDefense : FactStatus
  /-- 人民法院主动适用诉讼时效。 -/
  courtAppliesOnOwnMotion : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录法院适用诉讼时效是否以当事人提出抗辩为前提；第二分量记录主动适用且无抗辩的违反状态。 -/
@[legal_model] def art193LimitationApplication :
    LegalModel (LimitationApplicationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 193 "1"
       "人民法院不得主动适用诉讼时效的规定。"
     methods := [.literal]
     conclusion := "人民法院不得主动适用诉讼时效的规定；诉讼时效适用应以当事人提出时效抗辩为前提，法院主动适用且无当事人抗辩的构成违反。"
     scopeNote := "第一分量记录法院适用诉讼时效的许可条件（以当事人提出时效抗辩为前提）；第二分量记录法院主动适用且无抗辩的违反状态；当事人是否提出抗辩、法院是否主动适用由外部事实或审理者核定。"
     externalFacts := ["当事人是否提出诉讼时效抗辩，人民法院是否主动适用诉讼时效。"] },
   fun f =>
     let courtMayApply := f.partyRaisesLimitationDefense
     let activeApplicationViolation :=
       f.courtAppliesOnOwnMotion.and f.partyRaisesLimitationDefense.not
     (courtMayApply, activeApplicationViolation)⟩

theorem art193_limitation_application_exact (f : LimitationApplicationFacts) :
    art193LimitationApplication.expected f =
      (f.partyRaisesLimitationDefense,
        f.courtAppliesOnOwnMotion.and
          f.partyRaisesLimitationDefense.not) := rfl

theorem art193_court_may_apply_iff (f : LimitationApplicationFacts) :
    (art193LimitationApplication.expected f).1 = .established ↔
      f.partyRaisesLimitationDefense = .established := by
  simp [art193LimitationApplication]

theorem art193_court_may_apply_negated_iff (f : LimitationApplicationFacts) :
    (art193LimitationApplication.expected f).1 = .negated ↔
      f.partyRaisesLimitationDefense = .negated := by
  simp [art193LimitationApplication]

theorem art193_active_violation_iff (f : LimitationApplicationFacts) :
    (art193LimitationApplication.expected f).2 = .established ↔
      f.courtAppliesOnOwnMotion = .established ∧
        f.partyRaisesLimitationDefense = .negated := by
  simp [art193LimitationApplication, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem art193_active_violation_negated_iff (f : LimitationApplicationFacts) :
    (art193LimitationApplication.expected f).2 = .negated ↔
      f.courtAppliesOnOwnMotion = .negated ∨
        f.partyRaisesLimitationDefense = .established := by
  simp [art193LimitationApplication, and_negated_iff, not_negated_iff]

theorem art193_edges :
    (art193LimitationApplication.expected ⟨.established, .negated⟩).1 = .established ∧
    (art193LimitationApplication.expected ⟨.negated, .established⟩).2 = .established ∧
    (art193LimitationApplication.expected ⟨.negated, .negated⟩).2 = .negated ∧
    (art193LimitationApplication.expected ⟨.undetermined, .established⟩).2 = .undetermined ∧
    (art193LimitationApplication.expected ⟨.negated, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第一百九十八条：仲裁时效的法律规定与诉讼时效补充适用 -/

@[legal_model] structure ArbitrationLimitationFacts where
  /-- 法律对仲裁时效有规定。 -/
  lawProvidesArbitrationLimitation : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录适用法律对仲裁时效的特别规定；第二分量记录没有特别规定时适用诉讼时效规定。 -/
@[legal_model] def art198ArbitrationLimitation :
    LegalModel (ArbitrationLimitationFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 198 "1"
       "法律对仲裁时效有规定的，依照其规定；没有规定的，适用诉讼时效的规定。"
     methods := [.literal]
     conclusion := "法律对仲裁时效有规定的，依照其规定；没有规定的，适用诉讼时效的规定。两分量在成立、否定与待定三态下互补。"
     scopeNote := "只核仲裁时效特别规定与诉讼时效规定之间的适用关系；法律是否对仲裁时效作出规定、具体仲裁时效期间及起算由外部规范或审理者核定。"
     externalFacts := ["法律是否对仲裁时效作出规定。"] },
   fun f =>
     (f.lawProvidesArbitrationLimitation,
       f.lawProvidesArbitrationLimitation.not)⟩

theorem art198_arbitration_limitation_exact (f : ArbitrationLimitationFacts) :
    art198ArbitrationLimitation.expected f =
      (f.lawProvidesArbitrationLimitation,
        f.lawProvidesArbitrationLimitation.not) := rfl

theorem art198_special_rule_iff (f : ArbitrationLimitationFacts) :
    (art198ArbitrationLimitation.expected f).1 = .established ↔
      f.lawProvidesArbitrationLimitation = .established := by
  simp [art198ArbitrationLimitation]

theorem art198_special_rule_negated_iff (f : ArbitrationLimitationFacts) :
    (art198ArbitrationLimitation.expected f).1 = .negated ↔
      f.lawProvidesArbitrationLimitation = .negated := by
  simp [art198ArbitrationLimitation]

theorem art198_general_rule_iff (f : ArbitrationLimitationFacts) :
    (art198ArbitrationLimitation.expected f).2 = .established ↔
      f.lawProvidesArbitrationLimitation = .negated := by
  simp [art198ArbitrationLimitation, not_established_iff]

theorem art198_general_rule_negated_iff (f : ArbitrationLimitationFacts) :
    (art198ArbitrationLimitation.expected f).2 = .negated ↔
      f.lawProvidesArbitrationLimitation = .established := by
  simp [art198ArbitrationLimitation, not_negated_iff]

theorem art198_components_complementary (f : ArbitrationLimitationFacts) :
    (art198ArbitrationLimitation.expected f).1 =
      (art198ArbitrationLimitation.expected f).2.not := by
  rcases f with ⟨d⟩
  unfold art198ArbitrationLimitation
  dsimp only
  cases d <;> rfl

theorem art198_edges :
    (art198ArbitrationLimitation.expected ⟨.established⟩).1 = .established ∧
    (art198ArbitrationLimitation.expected ⟨.established⟩).2 = .negated ∧
    (art198ArbitrationLimitation.expected ⟨.negated⟩).1 = .negated ∧
    (art198ArbitrationLimitation.expected ⟨.negated⟩).2 = .established ∧
    (art198ArbitrationLimitation.expected ⟨.undetermined⟩).1 = .undetermined ∧
    (art198ArbitrationLimitation.expected ⟨.undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art189InstallmentStart.reading.source.provision.article.base,
        art189InstallmentStart.reading.source.provision.paragraph),
      (art193LimitationApplication.reading.source.provision.article.base,
        art193LimitationApplication.reading.source.provision.paragraph),
      (art198ArbitrationLimitation.reading.source.provision.article.base,
        art198ArbitrationLimitation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(189, "1"), (193, "1"), (198, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.CivilPrescriptionSpecialRules
