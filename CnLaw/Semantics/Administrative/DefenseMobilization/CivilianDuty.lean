import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 中华人民共和国国防动员法第九章 · 公民担负国防勤务
2026-08-28 修订公布，依第82条自 2026-10-01 施行。仅讨论本版。
国防部刊载全文 https://www.mod.gov.cn/gfbw/fgwx/16482045.html
先核第58条周岁、特定勤务与七项免予，再接第57条第1款的动员权限。
输入针对同一公民、同一项已核属国防勤务的任务。未核事实保留未定。
不判断组织义务、具体人员是否已被确定或其他法律的限制。
-/

namespace CnLaw.Semantics.DefenseMobilization
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

@[legal_source] def article58p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_055", "2026-08-28", 58, "1"⟩
  quotation := "十八周岁至六十周岁的男性公民和十八周岁至五十五周岁的女性公民，应当依法担负国防勤务；但有下列情形之一的，免予担负国防勤务：\n（一）在托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等从事管理和服务工作的公民；\n（二）从事义务教育阶段学校教学、管理和服务工作的公民；\n（三）在孕产期或者哺乳期内的女性公民；\n（四）患病无法担负国防勤务的公民；\n（五）丧失劳动能力的公民；\n（六）在联合国等政府间国际组织任职，并且根据我国缔结或者参加的有关条约、协定免予担负国防勤务的公民；\n（七）其他经县级以上人民政府决定免予担负国防勤务的公民。"

/-- 第一款两种公民类别。未知类别不默认适用较长区间。 -/
@[legal_model, legal_non_action] inductive Category where
  | male | female
  deriving DecidableEq

@[legal_model] def bands : LegalModel (List (Category × Nat × Nat)) :=
  ⟨{ source := article58p1, methods := [.literal]
     conclusion := "按各自定语配对公民类别、起始周岁和终止周岁。"
     scopeNote := "仅第一款一般年龄范围，不含第二款特例。" },
   [(.male, 18, 60), (.female, 18, 55)]⟩

@[legal_model] def bandMapping : LegalModel.EnumerationMapping bands where
  entries := [("十八周岁至六十周岁的男性公民", [(.male, 18, 60)]),
              ("十八周岁至五十五周岁的女性公民", [(.female, 18, 55)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 以已满周岁计，输入年龄缺失时不代入零。 -/
@[legal_model] def ordinary (category : Option Category) (age : Option Nat) : FactStatus :=
  match category, age with
  | some c, some a =>
    let basis : Basis := ⟨"公民", "已满周岁"⟩
    .ofBool (bands.expected.any fun (k, lo, hi) =>
      decide (c = k) && Bound.holds ⟨.ge, lo, .count, basis⟩ a &&
        Bound.holds ⟨.le, hi, .count, basis⟩ a)
  | _, _ => .undetermined

@[legal_model] def ordinaryModel : LegalModel (Option Category → Option Nat → FactStatus) :=
  ⟨{ source := article58p1, methods := [.literal]
     conclusion := "将至连接的两个周岁数均计入相应区间。"
     scopeNote := "仅一般年龄条件。任一输入缺失时暂不作分类。"
     externalFacts := ["公民类别和已满周岁。"] }, ordinary⟩

/-- 两组完整区间，同时排除两端外所有年龄。 -/
theorem ordinary_iff (c : Category) (a : Nat) :
    ordinary (some c) (some a) = .established ↔
      18 ≤ a ∧ a ≤ (match c with | .male => 60 | .female => 55) := by
  cases c <;> simp [ordinary, bands, Bound.holds, FactStatus.ofBool] <;> split <;> simp_all

/-- 缺少周岁只影响一般路径，第二款另查。 -/
theorem missing_age (c : Option Category) : ordinary c none = .undetermined := by
  cases c <;> rfl

example : ordinary (some .male) (some 17) = .negated ∧
    ordinary (some .female) (some 18) = .established ∧
    ordinary (some .female) (some 55) = .established ∧
    ordinary (some .female) (some 56) = .negated ∧
    ordinary (some .male) (some 60) = .established ∧
    ordinary (some .male) (some 61) = .negated := by decide

/-- 七个免予事由，第一项的机构外延保留给个案核定。 -/
@[legal_model, legal_non_action] inductive Ground where
  | care | education | maternity | illness | incapacity | international | decision
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := article58p1, methods := [.literal]
     conclusion := "按七项分别核验，其他情形须有相应政府免予决定。"
     scopeNote := "列举的是免予事由，不封闭第一项的机构名单。" },
   [.care, .education, .maternity, .illness, .incapacity, .international, .decision]⟩

@[legal_model] def groundMapping : LegalModel.EnumerationMapping grounds where
  entries := [("托育机构、幼儿园", [.care]),
              ("义务教育阶段学校", [.education]),
              ("在孕产期或者哺乳期内的女性公民", [.maternity]),
              ("患病无法担负国防勤务的公民", [.illness]),
              ("丧失劳动能力的公民", [.incapacity]),
              ("政府间国际组织任职", [.international]),
              ("县级以上人民政府决定", [.decision])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 各字段对应完整的法定事实。第六项拆分为任职和适用条约、协定免予两项。 -/
@[legal_model] structure Evidence where
  careWork : FactStatus
  compulsoryEducationWork : FactStatus
  femalePregnantMaternityOrNursing : FactStatus
  unableDueToIllness : FactStatus
  lostCapacity : FactStatus
  intergovernmentalPost : FactStatus
  treatyExemption : FactStatus
  countyOrHigherExemption : FactStatus

@[legal_model] def groundStatus (e : Evidence) : Ground → FactStatus
  | .care => e.careWork
  | .education => e.compulsoryEducationWork
  | .maternity => e.femalePregnantMaternityOrNursing
  | .illness => e.unableDueToIllness
  | .incapacity => e.lostCapacity
  | .international => e.intergovernmentalPost.and e.treatyExemption
  | .decision => e.countyOrHigherExemption

@[legal_model] def groundModel : LegalModel (Evidence → Ground → FactStatus) :=
  ⟨{ source := article58p1, methods := [.literal]
     conclusion := "第六项并且连接两个必要条件，单有任职不能证成此项。其余各项逐项采完整事实。"
     scopeNote := "不从任职机构名称、一般患病或仅提出申请推定免予。"
     externalFacts := ["岗位与工作内容、女性及孕产或哺乳状态、履职能力、任职与条约适用、政府决定。"] },
   groundStatus⟩

/-- 第六项的两个事实缺一不可。 -/
theorem international_iff (e : Evidence) :
    groundStatus e .international = .established ↔
      e.intergovernmentalPost = .established ∧ e.treatyExemption = .established :=
  FactStatus.and_eq_established_iff _ _

@[legal_source] def article58p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_055", "2026-08-28", 58, "2"⟩
  quotation := "有特殊专长的专业技术、专业技能人员担负特定的国防勤务，不受前款规定的年龄限制。"

/-- 专业技术或专业技能人员具有特殊专长，且本次担负特定勤务，才可走第二款路径。 -/
@[legal_model] def duty (c : Option Category) (age : Option Nat)
    (specialist specificTask : FactStatus) (e : Evidence) : FactStatus :=
  ((ordinary c age).or (specialist.and specificTask)).and
    (FactStatus.all (grounds.expected.map fun g => (groundStatus e g).not))

@[legal_model] def dutyModel : LegalModel
    (Option Category → Option Nat → FactStatus → FactStatus → Evidence → FactStatus) :=
  ⟨{ source := article58p1, methods := [.literal, .systematic]
     supporting := [⟨article58p2, .relatedProvision, "第二款仅解除前款年龄限制。"⟩]
     conclusion := "通常年龄范围与专长人员特定勤务择一。任何一项免予均阻却本条义务，包括第二款情形。"
     scopeNote := "仅第58条公民义务，不从年龄限制的解除推导个案动员决定。"
     externalFacts := ["专长人员资格、特定勤务及各项免予事实须就同一公民核定。"] }, duty⟩

/-- 所有年龄路径共用同一组免予审查，未定不能当作排除。 -/
theorem duty_iff (c a s t e) :
    duty c a s t e = .established ↔
      (ordinary c a = .established ∨ (s = .established ∧ t = .established)) ∧
      ∀ g, groundStatus e g = .negated := by
  have hor (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [duty, FactStatus.and_eq_established_iff, hor, FactStatus.all_eq_established_iff,
    List.forall_mem_map, hn]
  have mem (g : Ground) : g ∈ grounds.expected := by cases g <;> decide
  exact and_congr_right fun _ => ⟨fun h g => h g (mem g), fun h g _ => h g⟩

/-- 一般年龄条件不能证成（包括未定）时，仍须分别核定专长、任务和全部免予。 -/
theorem special_route_iff (c a s t e) (h : ordinary c a ≠ .established) :
    duty c a s t e = .established ↔
      (s = .established ∧ t = .established) ∧ ∀ g, groundStatus e g = .negated := by
  rw [duty_iff, or_iff_right h]

/-- 任一免予成立时，即使年龄、专长或其他免予事由未定，结果仍是否定。 -/
theorem exemption_blocks (c a s t e) (g : Ground) (h : groundStatus e g = .established) :
    duty c a s t e = .negated := by
  have block (xs : List FactStatus) (hx : .negated ∈ xs) : FactStatus.all xs = .negated := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases List.mem_cons.mp hx with rfl | hm
      · rfl
      · rw [FactStatus.all, ih hm]; cases x <;> rfl
  have mem : g ∈ grounds.expected := by cases g <;> decide
  unfold duty
  rw [block _ (List.mem_map.mpr ⟨g, mem, by rw [h]; rfl⟩)]
  cases (ordinary c a).or (s.and t) <;> rfl

@[legal_source] def article57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_055", "2026-08-28", 57, "1"⟩
  quotation := "国家决定实施国防动员后，县级以上人民政府根据国防动员实施的需要，可以动员符合本法规定条件的组织和公民担负国防勤务。"

/-- 第57条公民路径。前三项依次为国家已决定实施、主体为县级以上人民政府、存在实施需要。 -/
@[legal_model] def mayMobilize (decided competent needed : FactStatus) (c : Option Category)
    (a : Option Nat) (s t : FactStatus) (e : Evidence) : FactStatus :=
  FactStatus.all [decided, competent, needed, duty c a s t e]

@[legal_model] def powerModel : LegalModel
    (FactStatus → FactStatus → FactStatus → Option Category → Option Nat →
      FactStatus → FactStatus → Evidence → FactStatus) :=
  ⟨{ source := article57p1, methods := [.literal, .systematic]
     supporting := [⟨article58p1, .relatedProvision, "公民一般范围与免予。"⟩,
                    ⟨article58p2, .relatedProvision, "特定勤务年龄例外。"⟩]
     conclusion := "国家决定实施后，县级以上人民政府依需要可以动员符合第58条的公民。"
     scopeNote := "仅检验这两条的许可条件，不推定已行使权限或必须动员。"
     externalFacts := ["国家决定、政府身份及实施需要。"] }, mayMobilize⟩

/-- 即便公民条件满足，权限仍取决于国家决定、政府层级与需要。 -/
theorem mayMobilize_iff (d k n c a s t e) :
    mayMobilize d k n c a s t e = .established ↔
      d = .established ∧ k = .established ∧ n = .established ∧
      duty c a s t e = .established := by
  simp [mayMobilize, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 61岁、有专长且承担特定勤务。切换任务、条约依据和动员决定。 -/
example :
    let e : Evidence := ⟨.negated, .negated, .negated, .negated, .negated,
                          .established, .negated, .negated⟩
    let check := duty (some .male) (some 61) .established
    check .established e = .established ∧ check .negated e = .negated ∧
    check .established { e with treatyExemption := .undetermined } = .undetermined ∧
    check .established { e with treatyExemption := .established } = .negated ∧
    mayMobilize .negated .established .established (some .male) (some 61)
      .established .established e = .negated := by decide

/-- 同一名18岁女性公民，逐次只改变一项。免予决定未定时，不能据此排除免予。 -/
example :
    let e : Evidence := ⟨.negated, .negated, .negated, .negated, .negated,
                          .negated, .established, .negated⟩
    let check := duty (some .female) (some 18) .negated .negated
    check e = .established ∧
    check { e with careWork := .established } = .negated ∧
    check { e with compulsoryEducationWork := .established } = .negated ∧
    check { e with femalePregnantMaternityOrNursing := .established } = .negated ∧
    check { e with unableDueToIllness := .established } = .negated ∧
    check { e with lostCapacity := .established } = .negated ∧
    check { e with intergovernmentalPost := .established } = .negated ∧
    check { e with countyOrHigherExemption := .established } = .negated ∧
    check { e with countyOrHigherExemption := .undetermined } = .undetermined := by decide

/-! ## 逐条原文—规则机器核验投影（第 57、58 条） -/

/-- 第 57、58 条各规范分句的语义枚举。 -/
@[legal_model, legal_non_action] inductive CivilianDutyClause where
  | art57p1MobilizePower
  | art57p2DefenseServiceDefinition
  | art58p1GeneralDutyStem
  | art58p2SpecialistExemption
  deriving DecidableEq, Repr

@[legal_model] def art57p1Clause : LegalModel (List CivilianDutyClause) :=
  article57p1.literalModel
    "国家决定实施国防动员后，县级以上人民政府根据需要可以动员符合条件的组织和公民担负国防勤务。"
    "仅第 57 条第 1 款。" [.art57p1MobilizePower]
@[legal_model] def art57p1Map : LegalModel.EnumerationMapping art57p1Clause :=
  art57p1Clause.mapSingleExplicit "国家决定实施国防动员后，县级以上人民政府根据国防动员实施的需要，可以动员符合本法规定条件的组织和公民担负国防勤务" [.art57p1MobilizePower]
@[norm_projection] def art57p1Projection : LegalModel.EnumerationProjection art57p1Clause :=
  art57p1Map.statement .authority "县级以上人民政府"
    (decode := art57p1Map.decodeExact "动员符合本法规定条件的组织和公民担负国防勤务"
      "国家决定实施国防动员后，县级以上人民政府根据国防动员实施的需要，可以动员符合本法规定条件的组织和公民担负国防勤务")
    (prerequisites := ["国家决定实施国防动员后", "根据国防动员实施的需要"])

@[legal_model] def art57p2Clause : LegalModel (List CivilianDutyClause) :=
  (article57p1.atPosition 57 "2"
    "本法所称国防勤务，是指支援保障军队作战、承担预防与救助战争灾害以及协助维护社会秩序的任务。").literalModel
    "界定国防勤务包含支援保障军队作战、预防救助战争灾害与协助维护社会秩序三类任务。"
    "仅第 57 条第 2 款。" [.art57p2DefenseServiceDefinition]
@[legal_model] def art57p2Map : LegalModel.EnumerationMapping art57p2Clause :=
  art57p2Clause.mapSingleExplicit "本法所称国防勤务，是指支援保障军队作战、承担预防与救助战争灾害以及协助维护社会秩序的任务" [.art57p2DefenseServiceDefinition]
@[norm_projection] def art57p2Projection : LegalModel.EnumerationProjection art57p2Clause :=
  art57p2Map.statement .composition "本法"
    (decode := art57p2Map.decodeExact "界定国防勤务是指支援保障军队作战、承担预防与救助战争灾害以及协助维护社会秩序的任务"
      "本法所称国防勤务，是指支援保障军队作战、承担预防与救助战争灾害以及协助维护社会秩序的任务")
    (territorialScope := some "国防勤务")

@[legal_model] def art58p1StemClause : LegalModel (List CivilianDutyClause) :=
  (article58p1.atPosition 58 "1"
    "十八周岁至六十周岁的男性公民和十八周岁至五十五周岁的女性公民，应当依法担负国防勤务；但有下列情形之一的，免予担负国防勤务：").literalModel
    "一般公民担负国防勤务的年龄范围及免予情形统领句。" "仅第 58 条第 1 款统领句。" [.art58p1GeneralDutyStem]
@[legal_model] def art58p1StemMap : LegalModel.EnumerationMapping art58p1StemClause :=
  art58p1StemClause.mapSingleExplicit "十八周岁至六十周岁的男性公民和十八周岁至五十五周岁的女性公民，应当依法担负国防勤务；但有下列情形之一的，免予担负国防勤务"
  [.art58p1GeneralDutyStem]
@[norm_projection] def art58p1StemProjection : LegalModel.EnumerationProjection art58p1StemClause :=
  art58p1StemMap.statement .duty "十八周岁至六十周岁的男性公民和十八周岁至五十五周岁的女性公民"
    (decode := art58p1StemMap.decodeExact "依法担负国防勤务"
      "十八周岁至六十周岁的男性公民和十八周岁至五十五周岁的女性公民，应当依法担负国防勤务；但有下列情形之一的，免予担负国防勤务")
    (exceptions := [
      "在托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等从事管理和服务工作的公民",
      "从事义务教育阶段学校教学、管理和服务工作的公民",
      "在孕产期或者哺乳期内的女性公民",
      "患病无法担负国防勤务的公民",
      "丧失劳动能力的公民",
      "在联合国等政府间国际组织任职，并且根据我国缔结或者参加的有关条约、协定免予担负国防勤务的公民"])

@[legal_model] def art58Item1 : LegalModel (List Ground) :=
  (article58p1.atPosition 58 "1.1"
    "（一）在托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等从事管理和服务工作的公民；").literalModel
    "照护与福利救助机构管理服务人员免予担负国防勤务。" "第 58 条第 1 款第（一）项。" [.care]
@[legal_model] def art58Item1Map : LegalModel.EnumerationMapping art58Item1 :=
  art58Item1.mapSingleExplicit "在托育机构、幼儿园、儿童福利机构、养老机构、残疾人康复机构、救助管理机构等从事管理和服务工作的公民" [.care]

@[legal_model] def art58Item2 : LegalModel (List Ground) :=
  (article58p1.atPosition 58 "1.2"
    "（二）从事义务教育阶段学校教学、管理和服务工作的公民；").literalModel
    "义务教育阶段学校教学、管理与服务人员免予担负国防勤务。" "第 58 条第 1 款第（二）项。" [.education]
@[legal_model] def art58Item2Map : LegalModel.EnumerationMapping art58Item2 :=
  art58Item2.mapSingleExplicit "从事义务教育阶段学校教学、管理和服务工作的公民" [.education]

@[legal_model] def art58Item3 : LegalModel (List Ground) :=
  (article58p1.atPosition 58 "1.3"
    "（三）在孕产期或者哺乳期内的女性公民；").literalModel
    "孕产期或者哺乳期内女性公民免予担负国防勤务。" "第 58 条第 1 款第（三）项。" [.maternity]
@[legal_model] def art58Item3Map : LegalModel.EnumerationMapping art58Item3 :=
  art58Item3.mapSingleExplicit "在孕产期或者哺乳期内的女性公民" [.maternity]

@[legal_model] def art58Item4 : LegalModel (List Ground) :=
  (article58p1.atPosition 58 "1.4"
    "（四）患病无法担负国防勤务的公民；").literalModel
    "患病无法担负国防勤务的公民免予担负国防勤务。" "第 58 条第 1 款第（四）项。" [.illness]
@[legal_model] def art58Item4Map : LegalModel.EnumerationMapping art58Item4 :=
  art58Item4.mapSingleExplicit "患病无法担负国防勤务的公民" [.illness]

@[legal_model] def art58Item5 : LegalModel (List Ground) :=
  (article58p1.atPosition 58 "1.5"
    "（五）丧失劳动能力的公民；").literalModel
    "丧失劳动能力的公民免予担负国防勤务。" "第 58 条第 1 款第（五）项。" [.incapacity]
@[legal_model] def art58Item5Map : LegalModel.EnumerationMapping art58Item5 :=
  art58Item5.mapSingleExplicit "丧失劳动能力的公民" [.incapacity]

@[legal_model] def art58Item6 : LegalModel (List Ground) :=
  (article58p1.atPosition 58 "1.6"
    "（六）在联合国等政府间国际组织任职，并且根据我国缔结或者参加的有关条约、协定免予担负国防勤务的公民；").literalModel
    "依国际条约协定免予担负国防勤务的国际组织任职公民免予担负。" "第 58 条第 1 款第（六）项。" [.international]
@[legal_model] def art58Item6Map : LegalModel.EnumerationMapping art58Item6 :=
  art58Item6.mapSingleExplicit "在联合国等政府间国际组织任职，并且根据我国缔结或者参加的有关条约、协定免予担负国防勤务的公民" [.international]

@[legal_model] def art58Item7 : LegalModel (List Ground) :=
  (article58p1.atPosition 58 "1.7"
    "（七）其他经县级以上人民政府决定免予担负国防勤务的公民。").literalModel
    "其他经县级以上人民政府决定免予担负国防勤务的公民免予担负。" "第 58 条第 1 款第（七）项。" [.decision]
@[legal_model] def art58Item7Map : LegalModel.EnumerationMapping art58Item7 :=
  art58Item7.mapSingleExplicit "其他经县级以上人民政府决定免予担负国防勤务的公民" [.decision]

@[legal_model] def art58p2Clause : LegalModel (List CivilianDutyClause) :=
  article58p2.literalModel
    "有特殊专长的专业技术、专业技能人员担负特定国防勤务不受年龄限制。" "仅第 58 条第 2 款。" [.art58p2SpecialistExemption]
@[legal_model] def art58p2Map : LegalModel.EnumerationMapping art58p2Clause :=
  art58p2Clause.mapSingleExplicit "有特殊专长的专业技术、专业技能人员担负特定的国防勤务，不受前款规定的年龄限制" [.art58p2SpecialistExemption]
@[norm_projection] def art58p2Projection : LegalModel.EnumerationProjection art58p2Clause :=
  art58p2Map.statement .exemption "有特殊专长的专业技术、专业技能人员"
    (decode := art58p2Map.decodeExact "担负特定的国防勤务，不受年龄限制"
      "有特殊专长的专业技术、专业技能人员担负特定的国防勤务，不受前款规定的年龄限制")

end CnLaw.Semantics.DefenseMobilization
