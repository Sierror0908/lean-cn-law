import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十、三十一条：单位犯罪的主体范围与双罚制例外

2023 年修正、2024-03-01 施行的现行《中华人民共和国刑法》总则文本
（`cn_08_001`，`corpus/criminal_law_general.md`）第三十条、第三十一条：
公司、企业、事业单位、机关、团体实施的危害社会行为，法律规定为单位犯罪的，
应当负刑事责任；单位犯罪的，对单位判处罚金，并对直接负责的主管人员和其他
直接责任人员判处刑罚；本法分则和其他法律另有规定的，依照规定。

本模块只核第三十、三十一条明列的单位类型、危害社会行为、法律规定为单位犯罪、
单位罚金与直接责任人员刑罚及分则或其他法律另有规定的例外；
具体单位人格、危害行为、罪名、直接责任人员范围、分则或其他法律的特别规定
及个案裁量由外部规范或事实核定。本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CriminalUnitCrime

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

/-! ## 一、第三十条：单位犯罪的主体范围与刑事责任 -/

@[legal_model, legal_non_action] inductive UnitKind where
  | company
  | enterprise
  | institution
  | organ
  | group
  deriving DecidableEq, Repr

@[legal_model] def unitSubjects : LegalModel (List UnitKind) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 30 "1"
       "公司、企业、事业单位、机关、团体实施的危害社会的行为，法律规定为单位犯罪的，应当负刑事责任。"
     methods := [.literal]
     conclusion := "单位犯罪的主体类型包括公司、企业、事业单位、机关、团体；实施危害社会的行为且法律规定为单位犯罪的，应当负刑事责任。"
     scopeNote := "只列第三十条明列的五类单位；单位内部机构、分支机构的单位犯罪主体资格、单位人格否认及具体罪名由外部规范核定。"
     externalFacts := ["行为人是否属于第三十条所列单位、行为是否危害社会、法律是否规定为单位犯罪。"] },
   [.company, .enterprise, .institution, .organ, .group]⟩

@[legal_model] def unitSubjectsMapping : LegalModel.EnumerationMapping unitSubjects where
  entries := [
    ("公司", [.company]),
    ("企业", [.enterprise]),
    ("事业单位", [.institution]),
    ("机关", [.organ]),
    ("团体", [.group])]

theorem unit_subjects_exact (u : UnitKind) :
    u ∈ unitSubjects.expected ↔
      u = .company ∨ u = .enterprise ∨ u = .institution ∨
        u = .organ ∨ u = .group := by
  cases u <;> simp [unitSubjects]

@[legal_model] structure UnitCrimeFacts where
  /-- 是否属于第三十条所列的公司、企业、事业单位、机关、团体。 -/
  listedUnit : FactStatus
  /-- 是否实施危害社会的行为。 -/
  harmfulSocialAct : FactStatus
  /-- 法律是否规定为单位犯罪。 -/
  lawProvidesUnitCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30UnitLiability :
    LegalModel (UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 30 "1"
       "公司、企业、事业单位、机关、团体实施的危害社会的行为，法律规定为单位犯罪的，应当负刑事责任。"
     methods := [.literal]
     conclusion := "属于第三十条所列单位之一、实施危害社会的行为，且法律规定为单位犯罪的，应当负刑事责任；任一要件不成立即不成立本条的单位犯罪责任。"
     scopeNote := "只核第三十条的单位刑事责任成立要件；“法律规定为单位犯罪”的具体分则或其他法律依据由外部核对。"
     supporting := [
       ⟨unitSubjects.reading.source, .relatedProvision, "第三十条所列五类单位类型见本模块枚举模型。"⟩]
     externalFacts := ["是否属于所列单位、是否实施危害社会的行为、法律是否规定为单位犯罪。"] },
   fun f => f.listedUnit.and (f.harmfulSocialAct.and f.lawProvidesUnitCrime)⟩

theorem art30_unit_liability_exact (f : UnitCrimeFacts) :
    art30UnitLiability.expected f =
      f.listedUnit.and (f.harmfulSocialAct.and f.lawProvidesUnitCrime) := rfl

/-- 主体和行为成立、法定依据待核时，第30条责任必须保持未定。 -/
theorem art30_unit_liability_undetermined_edges :
    art30UnitLiability.expected ⟨.established, .established, .undetermined⟩ =
      .undetermined := by
  decide

theorem art30_unit_liability_iff (f : UnitCrimeFacts) :
    art30UnitLiability.expected f = .established ↔
      f.listedUnit = .established ∧ f.harmfulSocialAct = .established ∧
        f.lawProvidesUnitCrime = .established := by
  unfold art30UnitLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art30_unit_liability_edges :
    art30UnitLiability.expected ⟨.established, .established, .established⟩ = .established ∧
    art30UnitLiability.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art30UnitLiability.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art30UnitLiability.expected ⟨.established, .established, .negated⟩ = .negated := by
  decide

/-! ## 二、第三十一条：双罚制与分则/其他法律另有规定的例外 -/

@[legal_model] structure UnitPenaltyFacts where
  unitCrimeEstablished : FactStatus
  /-- 本法分则和其他法律另有规定。 -/
  specialProvisionExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31Punishment :
    LegalModel (UnitPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 31 "1"
       "单位犯罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员判处刑罚。本法分则和其他法律另有规定的，依照规定。"
     methods := [.literal]
     conclusion := "单位犯罪成立的，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员判处刑罚；本法分则和其他法律另有规定的，依照规定。"
     scopeNote := "第一、第二分量记录一般双罚制（单位罚金与直接责任人员刑罚）的适用，第三分量记录分则或其他法律另有规定时的特别规定优先；不评价特别规定的具体内容。"
     externalFacts := ["单位犯罪是否成立，本法分则或者其他法律是否另有规定。"] },
   fun f =>
     let general := f.unitCrimeEstablished.and f.specialProvisionExists.not
     let special := f.unitCrimeEstablished.and f.specialProvisionExists
     (general, general, special)⟩

theorem art31_punishment_exact (f : UnitPenaltyFacts) :
    art31Punishment.expected f =
      (f.unitCrimeEstablished.and f.specialProvisionExists.not,
        f.unitCrimeEstablished.and f.specialProvisionExists.not,
        f.unitCrimeEstablished.and f.specialProvisionExists) := rfl

/-- 单位犯罪成立而特别规定是否存在待核时，三个分量必须全部保持未定。 -/
theorem art31_punishment_undetermined_edges :
    art31Punishment.expected ⟨.established, .undetermined⟩ =
      (.undetermined, .undetermined, .undetermined) := by
  decide

theorem art31_punishment_iff (f : UnitPenaltyFacts) :
    ((art31Punishment.expected f).1 = .established ↔
      f.unitCrimeEstablished = .established ∧
        f.specialProvisionExists = .negated) ∧
    ((art31Punishment.expected f).2.1 = .established ↔
      f.unitCrimeEstablished = .established ∧
        f.specialProvisionExists = .negated) ∧
    ((art31Punishment.expected f).2.2 = .established ↔
      f.unitCrimeEstablished = .established ∧
        f.specialProvisionExists = .established) := by
  unfold art31Punishment
  simp only [FactStatus.and_eq_established_iff, not_established_iff]
  grind

theorem art31_punishment_edges :
    ((art31Punishment.expected ⟨.established, .negated⟩).1 = .established) ∧
    ((art31Punishment.expected ⟨.established, .negated⟩).2.1 = .established) ∧
    ((art31Punishment.expected ⟨.established, .negated⟩).2.2 = .negated) ∧
    ((art31Punishment.expected ⟨.established, .established⟩).1 = .negated) ∧
    ((art31Punishment.expected ⟨.established, .established⟩).2.1 = .negated) ∧
    ((art31Punishment.expected ⟨.established, .established⟩).2.2 = .established) := by
  decide

/-- 分则或者其他法律另有规定时，一般双罚制不直接适用，特别规定优先。 -/
theorem art31_special_displaces_general (f : UnitPenaltyFacts)
    (hcrime : f.unitCrimeEstablished = .established)
    (hspecial : f.specialProvisionExists = .established) :
    (art31Punishment.expected f).1 = .negated ∧
      (art31Punishment.expected f).2.1 = .negated ∧
      (art31Punishment.expected f).2.2 = .established := by
  simp [art31Punishment, hcrime, hspecial, FactStatus.not, FactStatus.and]

/-- 单位犯罪不成立时，第三十一条的一般双罚制与特别规定优先均不产生。 -/
theorem art31_no_unit_crime (f : UnitPenaltyFacts)
    (h : f.unitCrimeEstablished = .negated) :
    (art31Punishment.expected f).1 = .negated ∧
      (art31Punishment.expected f).2.1 = .negated ∧
      (art31Punishment.expected f).2.2 = .negated := by
  unfold art31Punishment
  simp [h, FactStatus.and]

-- 逐模型核对主法源条号、款号与主要辅助来源，防止条文错位。
example :
    [(unitSubjects.reading.source.provision.article.base,
        unitSubjects.reading.source.provision.paragraph),
      (art30UnitLiability.reading.source.provision.article.base,
        art30UnitLiability.reading.source.provision.paragraph),
      (art31Punishment.reading.source.provision.article.base,
        art31Punishment.reading.source.provision.paragraph)].map (fun p => (p.1, p.2)) =
      [(30, "1"), (30, "1"), (31, "1")] := rfl

example :
    [unitSubjects.reading, art30UnitLiability.reading, art31Punishment.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[], [(30, "1")], []] := rfl

end CnLaw.Semantics.CriminalUnitCrime
