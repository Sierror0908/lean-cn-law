import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国义务教育法》入学保障、随班就读与开除禁令
2018-12-29 施行（本次核对 2026-12-15）
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3517364.html

第12条以同一儿童和同一受教育地为单位。第19、27条分别检验随班就读与学生管理。
第57条只追踪已核实的法定行为，不把学习帮助缺失当作拒收，不以学生违纪程度
替代对学校行为严重性的判断。
-/

namespace CnLaw.Semantics.CompulsoryEducation.SchoolAccess
open CnLaw CnLaw.Organization

/-- 适龄举证、户籍地匹配、监护人工作地匹配、居住地匹配。
后两项中的人员须为父母或其他法定监护人，地点均与本次接受义务教育地点比较。 -/
@[legal_model] structure Locality where
  schoolAge : FactStatus
  registeredHere : FactStatus
  guardianWorksHere : FactStatus
  guardianLivesHere : FactStatus

/-- 三项为免试、户籍地就近入学、非户籍地平等条件的适用。 -/
@[legal_model] def access : LegalModel (Locality → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 12, "1"⟩,
        "适龄儿童、少年免试入学。地方各级人民政府应当保障适龄儿童、少年在户籍所在地学校就近入学。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_008", "2018-12-29", 12, "2"⟩,
        "父母或者其他法定监护人在非户籍所在地工作或者居住的适龄儿童、少年，在其父母或者其他法定监护人工作或者居住地接受义务教育的，当地人民政府应当为其提供平等接受义务教育的条件。具体办法由省、自治区、直辖市规定。"⟩, .relatedProvision, "非户籍地平等条件及地方实施办法。"⟩]
     conclusion := "免试不以户籍地为限。户籍地保障就近入学，在监护人工作地或居住地异地就学时当地政府提供平等条件。"
     scopeNote := "不指定具体学校，不判断省级实施办法中的材料要求及第3款另行保障。"
     externalFacts := ["适龄、户籍地及法定监护人与本次受教育地的工作或居住联系。"] },
   fun f => (f.schoolAge, f.schoolAge.and f.registeredHere,
     (f.schoolAge.and f.registeredHere.not).and (f.guardianWorksHere.or f.guardianLivesHere))⟩

theorem home_access (w r : FactStatus) :
    access.expected ⟨.established, .established, w, r⟩ =
      (.established, .established, .negated) := rfl

theorem nonlocal_links (w r : FactStatus) :
    access.expected ⟨.established, .negated, w, r⟩ =
      (.established, .negated, .established) ↔ w = .established ∨ r = .established := by
  cases w <;> cases r <;> decide

theorem unknown_home (r : FactStatus) :
    access.expected ⟨.established, .undetermined, .established, r⟩ =
      (.established, .undetermined, .undetermined) := rfl

theorem no_double_location (f : Locality) (h : (access.expected f).2.1 = .established) :
    (access.expected f).2.2 = .negated := by
  obtain ⟨_, hr⟩ := (FactStatus.and_eq_established_iff _ _).mp
    (show f.schoolAge.and f.registeredHere = .established from h)
  change ((f.schoolAge.and f.registeredHere.not).and _) = .negated
  rw [hr]
  cases f.schoolAge <;> rfl

/-- 逐一核对同一普通学校与适龄儿童、少年的随班就读事实。
拒收须有独立证据，尚在办理与拒收不同。 -/
@[legal_model] structure Inclusion where
  disability : FactStatus
  ableToAttend : FactStatus
  refused : FactStatus
  learningHelp : FactStatus
  rehabilitationHelp : FactStatus

/-- 第一项为接收义务，第二项为违反该义务的拒收，第三项为两类帮助都已提供。 -/
@[legal_model] def inclusion : LegalModel (Inclusion → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 19, "2"⟩,
        "普通学校应当接收具有接受普通教育能力的残疾适龄儿童、少年随班就读，并为其学习、康复提供帮助。"⟩
     methods := [.literal]
     conclusion := "普通学校应接收具有接受普通教育能力的残疾适龄儿童、少年随班就读，另需提供学习和康复帮助。"
     scopeNote := "在负有相应招生职责的普通学校核对。第三项为帮助事实，并不判断在特定个案中的义务是否已发生。"
     externalFacts := ["残疾、接受普通教育能力、是否实际拒收、两种帮助是否提供。"] },
   fun f =>
     let eligible := f.disability.and f.ableToAttend
     (eligible, eligible.and f.refused, f.learningHelp.and f.rehabilitationHelp)⟩

theorem refusal_iff (f : Inclusion) :
    (inclusion.expected f).2.1 = .established ↔
      (f.disability = .established ∧ f.ableToAttend = .established) ∧ f.refused = .established := by
  simp only [inclusion, FactStatus.and_eq_established_iff]

theorem missing_capacity (a b : FactStatus) :
    (inclusion.expected ⟨.established, .undetermined, .established, a, b⟩).2.1 =
      .undetermined := rfl

theorem support_separate (r : FactStatus) :
    inclusion.expected ⟨.established, .established, .negated, .established, r⟩ =
      (.established, .negated, r) := by
  cases r <;> rfl

/-- 第一项为应批评教育而未予批评教育，第二项为本条所禁的开除。
按学校对该次违反管理制度行为的处置审查。 -/
@[legal_model] def discipline :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 27, "1"⟩,
        "对违反学校管理制度的学生，学校应当予以批评教育，不得开除。"⟩
     methods := [.literal]
     conclusion := "学校须批评教育违反学校管理制度的学生，并受不得开除的独立约束。"
     scopeNote := "仅核义务教育阶段第27条场景，其他情形的开除是否合法另查。"
     externalFacts := ["违反管理制度、是否已予批评教育、学校有无就该事开除学生。"] },
   fun breach educated expelled => (breach.and educated.not, breach.and expelled)⟩

theorem education_no_defence (e : FactStatus) :
    (discipline.expected .established e .established).2 = .established := rfl

theorem omission_without_expulsion :
    discipline.expected .established .negated .negated = (.established, .negated) := by decide

/-- 同一学校的相关事实。其他违反本法的开除单独举证。
严重性和特定人员的直接责任均针对已核行为，不能从学生违纪反推。 -/
@[legal_model] structure Incident where
  pupil : Inclusion
  tracking : FactStatus
  breach : FactStatus
  educated : FactStatus
  expelledForBreach : FactStatus
  otherUnlawfulExpulsion : FactStatus
  unapprovedText : FactStatus
  serious : FactStatus
  directlyResponsible : FactStatus

/-- 输出限期改正的触发和对特定人员依法处分的触发。 -/
@[legal_model] def response : LegalModel (Incident → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1"⟩,
        "学校有下列情形之一的，由县级人民政府教育行政部门责令限期改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分："⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.1"⟩,
        "（一）拒绝接收具有接受普通教育能力的残疾适龄儿童、少年随班就读的；"⟩, .relatedProvision, "随班就读拒收。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.2"⟩,
        "（二）分设重点班和非重点班的；"⟩, .relatedProvision, "分设重点班、非重点班。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.3"⟩,
        "（三）违反本法规定开除学生的；"⟩, .relatedProvision, "违反本法开除。"⟩,
       ⟨⟨⟨.registered "cn_04_008", "2018-12-29", 57, "1.4"⟩,
        "（四）选用未经审定的教科书的。"⟩, .relatedProvision, "选用未经审定的教科书。"⟩,
       ⟨inclusion.reading.source, .relatedProvision, "接收义务范围。"⟩,
       ⟨discipline.reading.source, .relatedProvision, "违纪处置中的开除禁令。"⟩]
     conclusion := "任一行为触发县级政府教育行政部门责令限期改正。情节严重时依法处分直接负责的主管人员和其他直接责任人员。"
     scopeNote := "每次核对一组相关行为和一名人员。未核处分种类、履行期限及其他条文后果。"
     externalFacts := ["学校各项行为、情节是否严重，以及当事人是否为直接负责的主管人员或其他直接责任人员。"] },
   fun i =>
     let unlawful := (discipline.expected i.breach i.educated i.expelledForBreach).2.or
       i.otherUnlawfulExpulsion
     let action := ((inclusion.expected i.pupil).2.1.or i.tracking).or
       (unlawful.or i.unapprovedText)
     (action, (action.and i.serious).and i.directlyResponsible)⟩

theorem sanction_iff (i : Incident) :
    (response.expected i).2 = .established ↔
      ((response.expected i).1 = .established ∧ i.serious = .established) ∧
         i.directlyResponsible = .established := by
  simp only [response, FactStatus.and_eq_established_iff]

theorem refusal_correction (i : Incident)
    (h : (inclusion.expected i.pupil).2.1 = .established) :
    (response.expected i).1 = .established := by
  change (((inclusion.expected i.pupil).2.1.or i.tracking).or _) = .established
  rw [h]
  rfl

theorem expulsion_correction (i : Incident) (hb : i.breach = .established)
    (he : i.expelledForBreach = .established) :
    (response.expected i).1 = .established := by
  change (((inclusion.expected i.pupil).2.1.or i.tracking).or
    (((i.breach.and i.expelledForBreach).or i.otherUnlawfulExpulsion).or i.unapprovedText)) =
      .established
  rw [hb, he]
  cases (inclusion.expected i.pupil).2.1.or i.tracking <;> rfl

theorem correction_without_sanction (i : Incident) (h : i.tracking = .established)
    (m : i.serious = .negated) :
    response.expected i = (.established, .negated) := by
  simp only [response, h, m]
  cases (inclusion.expected i.pupil).2.1 <;> rfl

theorem textbook_missing_responsibility (i : Incident)
    (h : i.unapprovedText = .established) (s : i.serious = .established)
    (u : i.directlyResponsible = .undetermined) :
    response.expected i = (.established, .undetermined) := by
  simp only [response, h, s, u]
  cases ((discipline.expected i.breach i.educated i.expelledForBreach).2.or
      i.otherUnlawfulExpulsion) <;>
    cases ((inclusion.expected i.pupil).2.1.or i.tracking) <;> rfl

end CnLaw.Semantics.CompulsoryEducation.SchoolAccess
