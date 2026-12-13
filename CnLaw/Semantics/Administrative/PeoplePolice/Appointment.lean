import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国人民警察法》第四章第26至28条

1995-02-28 通过，2012-10-26 修正，修正决定自 2013-01-01 施行。
按全国目录施行日定位。原文见衡阳市人民检察院所载修正本第4页：
https://www.hengyang.jcy.gov.cn/ycyw1/fgwj/202312/P020231215499452341460.pdf#page=4

依次检查任职条件与禁任、录用程序、领导职务追加条件。仅核验本法列举要件，
不推定职位资格、其他法上的限制或实际录用结果。事实未核定保留第三值。
-/

namespace CnLaw.Semantics.PeoplePolice
open CnLaw CnLaw.Organization

/-- 已满周岁未知用 none。文化程度与第28条学历分别核定。末两项记录禁任事由本身。 -/
@[legal_model] structure Candidate where
  age : Option Nat
  citizen : FactStatus
  supportsConstitution : FactStatus
  politicalQuality : FactStatus
  professionalQuality : FactStatus
  goodConduct : FactStatus
  healthy : FactStatus
  highSchoolLevelOrAbove : FactStatus
  willing : FactStatus
  punishedForCrime : FactStatus
  dismissedFromPublicOffice : FactStatus

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_023", "2013-01-01", ⟨26, 0⟩, "1"⟩
  quotation := "担任人民警察应当具备下列条件：\n（一）年满十八岁的公民；\n（二）拥护中华人民共和国宪法；\n（三）有良好的政治、业务素质和良好的品行；\n（四）身体健康；\n（五）具有高中毕业以上文化程度；\n（六）自愿从事人民警察工作。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_023", "2013-01-01", ⟨26, 0⟩, "2"⟩
  quotation := "有下列情形之一的，不得担任人民警察：\n（一）曾因犯罪受过刑事处罚的；\n（二）曾被开除公职的。"

/-- 年满含本数。已知任一要件不符或任一禁任成立，均足以否定本条条件。 -/
@[legal_model] def eligible (c : Candidate) : FactStatus :=
  let adult := match c.age with
    | some years => FactStatus.ofBool (decide (18 ≤ years))
    | none => .undetermined
  FactStatus.all [adult, c.citizen, c.supportsConstitution, c.politicalQuality,
    c.professionalQuality, c.goodConduct, c.healthy, c.highSchoolLevelOrAbove,
    c.willing, c.punishedForCrime.not, c.dismissedFromPublicOffice.not]

@[legal_model] def appointment : LegalModel (Candidate → FactStatus) :=
  ⟨{ source := art26p1
     methods := [.literal, .systematic]
     supporting := [⟨art26p2, .relatedProvision, "同版第二款的两项禁任事由分别排除任职。"⟩]
     conclusion := "六项须同时具备，且两项曾有的经历均须排除。满十八岁即通过年龄一项。"
     assumptions := ["输入核定时点的已满周岁，不从生日推算。"]
     externalFacts := ["公民身份、年龄、素质品行、健康、文化程度、意愿、拥护宪法及两项经历分别核定。"]
     scopeNote := "仅第26条。刑事处罚与开除公职不能用一般违法或离职替代。" },
   eligible⟩

private theorem absent (s : FactStatus) : s.not = .established ↔ s = .negated := by
  cases s <;> decide

/-- 对任意候选人完整刻画通过条件，年龄缺证不能作为已成年。 -/
theorem eligible_iff (c : Candidate) :
    appointment.expected c = .established ↔
      (∃ n, c.age = some n ∧ 18 ≤ n) ∧ c.citizen = .established ∧
      c.supportsConstitution = .established ∧ c.politicalQuality = .established ∧
      c.professionalQuality = .established ∧ c.goodConduct = .established ∧
      c.healthy = .established ∧ c.highSchoolLevelOrAbove = .established ∧
      c.willing = .established ∧ c.punishedForCrime = .negated ∧
      c.dismissedFromPublicOffice = .negated := by
  cases h : c.age with
  | none => simp [appointment, eligible, h, FactStatus.all_eq_established_iff]
  | some n =>
    by_cases hn : 18 ≤ n <;>
      simp [appointment, eligible, h, hn, FactStatus.ofBool, FactStatus.all_eq_established_iff, absent]

private theorem failure (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ FactStatus.negated ∈ xs := by
  have step (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    cases a <;> cases b <;> decide
  induction xs with
  | nil => simp [FactStatus.all]
  | cons a xs ih => simp [FactStatus.all, step, ih, eq_comm]

/-- 即使年龄或其他事实未明，一项禁任已足够。 -/
theorem either_bar (c : Candidate)
    (h : c.punishedForCrime = .established ∨ c.dismissedFromPublicOffice = .established) :
    appointment.expected c = .negated := by
  rcases h with h | h <;> simp [appointment, eligible, failure, h, FactStatus.not]

/-- 年龄未核定时，其他项有明确失败则否定，否则保持未定。 -/
theorem age_unknown (c : Candidate) (h : c.age = none) :
    appointment.expected c = .undetermined ↔
      .negated ∉ [c.citizen, c.supportsConstitution, c.politicalQuality, c.professionalQuality,
        c.goodConduct, c.healthy, c.highSchoolLevelOrAbove, c.willing,
        c.punishedForCrime.not, c.dismissedFromPublicOffice.not] := by
  have tri (s : FactStatus) : s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated := by
    cases s <;> decide
  simp only [tri (appointment.expected c), ne_eq, eligible_iff]
  simp [appointment, eligible, failure, h]

/-- 第27条仅在录用环节适用。依国家规定办理与三项明列要求均须核实。 -/
@[legal_model] def recruitment : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := {
       provision := ⟨.registered "cn_04_023", "2013-01-01", ⟨27, 0⟩, "1"⟩
       quotation := "录用人民警察，必须按照国家规定，公开考试，严格考核，择优选用。" }
     methods := [.literal]
     conclusion := "必须支配三项并列要求，公开考试不能替代考核或择优。"
     externalFacts := ["适用国家规定的遵守情况及考试、考核、选用事实。"]
     scopeNote := "只检验录用程序，不把录用当作每次任职变动的必经程序。" },
   fun compliant publicExam strictAssessment meritSelection =>
     FactStatus.all [compliant, publicExam, strictAssessment, meritSelection]⟩

/-- 任何单项缺证都不能确认程序齐备。 -/
theorem recruitment_iff (rules exam assessment merit : FactStatus) :
    recruitment.expected rules exam assessment merit = .established ↔
      rules = .established ∧ exam = .established ∧ assessment = .established ∧
      merit = .established := by
  simp [recruitment, FactStatus.all_eq_established_iff]

/-- 领导职务追加条件。政法工作经验、组织管理能力和指挥能力分别核定。 -/
@[legal_model] structure Leadership where
  legalKnowledge : FactStatus
  politicalLegalExperience : FactStatus
  organizationalAbility : FactStatus
  commandAbility : FactStatus
  juniorCollegeOrAbove : FactStatus
  policeCollegeTraining : FactStatus
  passedExam : FactStatus

@[legal_model] def leadership : LegalModel (Candidate → Leadership → FactStatus) :=
  ⟨{ source := {
       provision := ⟨.registered "cn_04_023", "2013-01-01", ⟨28, 0⟩, "1"⟩
       quotation := "担任人民警察领导职务的人员，应当具备下列条件：\n（一）具有法律专业知识；\n（二）具有政法工作经验和一定的组织管理、指挥能力；\n（三）具有大学专科以上学历；\n（四）经人民警察院校培训，考试合格。" }
     methods := [.literal, .systematic]
     supporting := [⟨art26p1, .relatedProvision, "同版一般任职条件。"⟩,
                    ⟨art26p2, .relatedProvision, "同版禁任事由仍适用于领导职务。"⟩]
     conclusion := "领导职务也是担任人民警察，四项追加条件不能抵销一般禁任；培训与考试合格须兼备。"
     assumptions := ["不由学历自动填入文化程度，不将培训考试与录用考试合并。"]
     externalFacts := ["职务性质、专业知识、经验、能力是否达到要求、学历、培训与考试结果。"]
     scopeNote := "仅对已确定属于人民警察领导职务者，合并核验第26、28条。" },
   fun c l => FactStatus.all [eligible c, l.legalKnowledge, l.politicalLegalExperience,
     l.organizationalAbility, l.commandAbility, l.juniorCollegeOrAbove,
     l.policeCollegeTraining, l.passedExam]⟩

/-- 领导职务须同时通过一般条件和全部追加条件。 -/
theorem leadership_iff (c : Candidate) (l : Leadership) :
    leadership.expected c l = .established ↔ appointment.expected c = .established ∧
      l.legalKnowledge = .established ∧ l.politicalLegalExperience = .established ∧
      l.organizationalAbility = .established ∧ l.commandAbility = .established ∧
      l.juniorCollegeOrAbove = .established ∧ l.policeCollegeTraining = .established ∧
      l.passedExam = .established := by
  simp [leadership, appointment, FactStatus.all_eq_established_iff]

/-- 一般条件不符时，追加条件无论如何都不能补正。 -/
theorem leadership_exclusion (c : Candidate) (l : Leadership)
    (h : appointment.expected c = .negated) : leadership.expected c l = .negated := by
  change eligible c = .negated at h
  simp [leadership, failure, h]

/-! 合成回归。除明确改变的输入外，一般条件和追加条件均已满足。 -/
section
open FactStatus

@[legal_auxiliary "第26条合成回归的已核定输入，无独立规则。"] private def baseline : Candidate := (Candidate.mk (some 18) established established established
  established established established established established negated negated)
@[legal_auxiliary "第28条合成回归的已核定输入，无独立规则。"] private def trained : Leadership := (Leadership.mk established established established established
  established established established)

example : appointment.expected { baseline with age := some 17 } = negated ∧
    appointment.expected baseline = established ∧
    appointment.expected { baseline with age := some 19 } = established ∧
    appointment.expected { baseline with age := none } = undetermined ∧
    appointment.expected { baseline with citizen := negated } = negated ∧
    appointment.expected { baseline with punishedForCrime := undetermined } = undetermined := by
  decide

example : recruitment.expected established established established established = established ∧
    recruitment.expected established established negated established = negated ∧
    recruitment.expected established established established undetermined = undetermined := by
  decide

example : leadership.expected baseline trained = established ∧
    leadership.expected baseline { trained with juniorCollegeOrAbove := negated } = negated ∧
    leadership.expected baseline { trained with policeCollegeTraining := negated } = negated ∧
    leadership.expected baseline { trained with passedExam := undetermined } = undetermined ∧
    leadership.expected { baseline with dismissedFromPublicOffice := established } trained = negated := by
  decide

end
end CnLaw.Semantics.PeoplePolice
