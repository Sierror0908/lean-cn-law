import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 残疾学生的教育支持、分学段接收与拒收救济
《中华人民共和国残疾人保障法》2018-10-26 修正并施行。
https://www.longyang.gov.cn/info/3549/8431939.htm
-/

namespace CnLaw.Semantics.Social.DisabilityEducation.AdmissionAndRelief
open CnLaw CnLaw.Organization

@[legal_auxiliary "展开三值析取的成立条件，供学生、机构与救济主体的不同范围使用"]
private theorem orTrue (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 就同一在学阶段核对。第一项为免费教科书及费用补助路径，第二项为按国家规定资助路径。 -/
@[legal_model] def assistance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_004", "2018-10-26", 21, "4"⟩,
        "各级人民政府对接受义务教育的残疾学生、贫困残疾人家庭的学生提供免费教科书，并给予寄宿生活费等费用补助；对接受义务教育以外其他教育的残疾学生、贫困残疾人家庭的学生按照国家有关规定给予资助。"⟩
     methods := [.literal]
     conclusion := "残疾学生、贫困残疾人家庭的学生分别列入。义务教育与其他教育适用不同支持路径。"
     scopeNote := "限已在接受教育者，第二类家庭的学生无须本人也有残疾。不核定各项金额或寄宿事实。"
     externalFacts := ["本人残疾、贫困残疾人家庭身份、当前是否接受义务教育。"] },
   fun disabled poorDisabledFamily compulsory =>
     let covered := disabled.or poorDisabledFamily
     (covered.and compulsory, covered.and compulsory.not)⟩

theorem textbook_iff (d p c : FactStatus) :
    (assistance.expected d p c).1 = .established ↔
      (d = .established ∨ p = .established) ∧ c = .established := by
  simp only [assistance, FactStatus.and_eq_established_iff, orTrue]

theorem other_education_iff (d p c : FactStatus) :
    (assistance.expected d p c).2 = .established ↔
      (d = .established ∨ p = .established) ∧ c = .negated := by
  cases c <;> simp [assistance, FactStatus.and_eq_established_iff, orTrue, FactStatus.not]

theorem family_only (c : FactStatus) :
    assistance.expected .negated .established c = (c, c.not) := by
  cases c <;> rfl

/-- 对残疾儿童、少年的义务教育，普通教育能力与对某一学校学习生活的适应分别核验。 -/
@[legal_model] def education :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_004", "2018-10-26", 26, "2"⟩,
        "初级中等以下特殊教育机构和普通教育机构附设的特殊教育班，对不具有接受普通教育能力的残疾儿童、少年实施义务教育。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_004", "2018-10-26", 25, "1"⟩,
        "普通教育机构对具有接受普通教育能力的残疾人实施教育，并为其学习提供便利和帮助。"⟩, .relatedProvision, "普通教育及学习便利、帮助的适用前提。"⟩]
     conclusion := "有普通教育能力时核普通机构教育及便利帮助，无此能力时核初级中等以下特殊教育机构或普通机构附设特殊教育班。"
     scopeNote := "按义务教育阶段的一名残疾儿童或少年核对两类教育职责。不能从单校拒收推断不具备能力。"
     externalFacts := ["普通教育能力、普通机构、初级中等以下特殊教育机构及附设特教班分别查证。"] },
   fun able ordinary special attached =>
     (able.and ordinary, able.not.and (special.or attached))⟩

theorem special_iff (a o s t : FactStatus) :
    (education.expected a o s t).2 = .established ↔
      a = .negated ∧ (s = .established ∨ t = .established) := by
  cases a <;> simp [education, FactStatus.and_eq_established_iff, orTrue, FactStatus.not]

theorem attached_class (a s : FactStatus) :
    education.expected a .established s .established = (a, a.not) := by
  cases a <;> cases s <;> rfl

@[legal_model] def preschool :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_004", "2018-10-26", 25, "3"⟩,
        "普通幼儿教育机构应当接收能适应其生活的残疾幼儿。"⟩
     methods := [.literal]
     conclusion := "普通幼儿教育机构应接收能适应该机构生活的残疾幼儿。"
     scopeNote := "只核接收义务，不向幼儿套用考生录取要求。"
     externalFacts := ["普通幼教机构、残疾幼儿身份及生活适应性。"] },
   fun institution child adapts => institution.and (child.and adapts)⟩

theorem preschool_iff (i c a : FactStatus) :
    preschool.expected i c a = .established ↔
      i = .established ∧ c = .established ∧ a = .established := by
  simp only [preschool, FactStatus.and_eq_established_iff]

@[legal_model] structure Application where
  ordinaryPrimary : FactStatus
  ordinaryJunior : FactStatus
  disabledChildOrYouth : FactStatus
  adaptsToStudyAndLife : FactStatus
  ordinarySenior : FactStatus
  secondaryVocational : FactStatus
  higherEducation : FactStatus
  disabledCandidate : FactStatus
  meetsNationalStandards : FactStatus

@[legal_model] def mustAdmit : LegalModel (Application → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_004", "2018-10-26", 25, "2"⟩,
        "普通小学、初级中等学校，必须招收能适应其学习生活的残疾儿童、少年入学；普通高级中等学校、中等职业学校和高等学校，必须招收符合国家规定的录取要求的残疾考生入学，不得因其残疾而拒绝招收；拒绝招收的，当事人或者其亲属、监护人可以要求有关部门处理，有关部门应当责令该学校招收。"⟩
     methods := [.literal]
     conclusion := "普通小学和初中看残疾儿童、少年的学习生活适应，普通高中、中职、高校看残疾考生是否符合国家录取要求。"
     scopeNote := "按实际招生学段核对，不把同校其他学段算入。这里只判断本款的招收义务。"
     externalFacts := ["具体招生主体和学段、学生身份、适应情况和国家规定的录取条件，须考虑适用支持及安置安排。"] },
   fun a =>
     let basic := (a.ordinaryPrimary.or a.ordinaryJunior).and
       (a.disabledChildOrYouth.and a.adaptsToStudyAndLife)
     let upper := (a.ordinarySenior.or (a.secondaryVocational.or a.higherEducation)).and
       (a.disabledCandidate.and a.meetsNationalStandards)
     basic.or upper⟩

theorem admission_iff (a : Application) :
    mustAdmit.expected a = .established ↔
      ((a.ordinaryPrimary = .established ∨ a.ordinaryJunior = .established) ∧
        a.disabledChildOrYouth = .established ∧ a.adaptsToStudyAndLife = .established) ∨
      ((a.ordinarySenior = .established ∨ a.secondaryVocational = .established ∨
        a.higherEducation = .established) ∧ a.disabledCandidate = .established ∧
        a.meetsNationalStandards = .established) := by
  simp only [mustAdmit, orTrue, FactStatus.and_eq_established_iff]

theorem stage_difference (adapts national : FactStatus) :
    mustAdmit.expected ⟨.negated, .established, .established, adapts,
      .negated, .negated, .negated, .established, national⟩ = adapts ∧
    mustAdmit.expected ⟨.negated, .negated, .established, adapts,
      .negated, .established, .negated, .established, national⟩ = national := by
  cases adapts <;> cases national <;> exact ⟨rfl, rfl⟩

@[legal_model] structure Requester where
  party : FactStatus
  relative : FactStatus
  guardian : FactStatus

@[legal_model] structure Remedies where
  mayRequest : FactStatus
  orderAdmission : FactStatus

@[legal_model] def afterRefusal :
    LegalModel (Application → FactStatus → Requester → Remedies) :=
  ⟨{ source := mustAdmit.reading.source
     methods := [.literal, .systematic]
     conclusion := "第2款招收义务成立而拒绝招收的，核列明主体请求处理的权利与有关部门责令招收的职责。"
     scopeNote := "按该款两组学校共同适用拒收救济核对。责令招收限有关部门已经查明情形时，不评价启动方式及具体管辖。"
     externalFacts := ["入学条件、拒收事实与拟请求人的身份。不得把未录取一概认定为违法拒收。"] },
   fun a refused r =>
     let breach := (mustAdmit.expected a).and refused
     ⟨breach.and (r.party.or (r.relative.or r.guardian)), breach⟩⟩

theorem request_iff (a : Application) (f : FactStatus) (r : Requester) :
    (afterRefusal.expected a f r).mayRequest = .established ↔
      (mustAdmit.expected a = .established ∧ f = .established) ∧
      (r.party = .established ∨ r.relative = .established ∨ r.guardian = .established) := by
  simp only [afterRefusal, FactStatus.and_eq_established_iff, orTrue]

theorem order_iff (a : Application) (f : FactStatus) (r : Requester) :
    (afterRefusal.expected a f r).orderAdmission = .established ↔
      mustAdmit.expected a = .established ∧ f = .established :=
  FactStatus.and_eq_established_iff _ _

theorem relative_alone (a : Application) (f : FactStatus) :
    let r : Requester := ⟨.negated, .established, .negated⟩
    (afterRefusal.expected a f r).mayRequest = (afterRefusal.expected a f r).orderAdmission := by
  simp only [afterRefusal]
  cases (mustAdmit.expected a).and f <;> rfl

/-- 拒不接收与附加条件限制就学是两条路径。处分按每一名人员的直接责任另核。 -/
@[legal_model] structure Conduct where
  unlawfulRefusal : FactStatus
  additionalCondition : FactStatus
  restrictsSchooling : FactStatus
  directlyResponsibleSupervisor : FactStatus
  otherDirectlyResponsible : FactStatus

@[legal_model] def response : LegalModel (Conduct → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_004", "2018-10-26", 63, "1"⟩,
        "违反本法规定，有关教育机构拒不接收残疾学生入学，或者在国家规定的录取要求以外附加条件限制残疾学生就学的，由有关主管部门责令改正，并依法对直接负责的主管人员和其他直接责任人员给予处分。"⟩
     methods := [.literal]
     conclusion := "违反本法拒不接收，或者在国家规定外附加条件限制就学，有关主管部门应责令改正，并依法处分直接负责的主管人员和其他直接责任人员。"
     scopeNote := "对有关教育机构和残疾学生核对责令改正与一名人员的处分对象范围，不认定具体处分种类。"
     externalFacts := ["拒不接收是否违反本法、是否附加国家要求之外的条件、该条件是否限制就学、人员直接责任及职务。"] },
   fun f =>
     let breach := f.unlawfulRefusal.or (f.additionalCondition.and f.restrictsSchooling)
     (breach, breach.and (f.directlyResponsibleSupervisor.or f.otherDirectlyResponsible))⟩

theorem correction_iff (c : Conduct) :
    (response.expected c).1 = .established ↔ c.unlawfulRefusal = .established ∨
      c.additionalCondition = .established ∧ c.restrictsSchooling = .established := by
  simp only [response, orTrue, FactStatus.and_eq_established_iff]

theorem discipline_iff (c : Conduct) :
    (response.expected c).2 = .established ↔ (response.expected c).1 = .established ∧
      (c.directlyResponsibleSupervisor = .established ∨ c.otherDirectlyResponsible = .established) := by
  simp only [response, FactStatus.and_eq_established_iff, orTrue]

theorem restriction_without_refusal (limit responsibility : FactStatus) :
    response.expected ⟨.negated, .established, limit, .negated, responsibility⟩ =
      (limit, limit.and responsibility) := by
  cases limit <;> cases responsibility <;> rfl

example : response.expected ⟨.negated, .established, .established, .negated, .undetermined⟩ =
    (.established, .undetermined) := rfl

end CnLaw.Semantics.Social.DisabilityEducation.AdmissionAndRelief
