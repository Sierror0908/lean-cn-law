import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国预备役人员法》服役期间的义务、保障与退出
2022-12-30 通过，2023-03-01 施行。第16条、第36条第2款、第45、51、52条。
https://tyjrswj.beijing.gov.cn/fwzl/yjyf/202301/t20230103_2889927.html

先分军衔处理事由，再查报到、离开与单位处理，最后联读年限、年龄和第54条限制。
每次针对同一人、同一事项。三值仅表示具体要件或法律效果的触发情况。
身份不明、证据矛盾须按相应事实未核处理。各项输出不代表已执行。
-/

namespace CnLaw.Semantics.Reservists.Service
open CnLaw CnLaw.Organization

/-- 第16条第1款只给出降低等级的可能性。 -/
@[legal_model] def reduction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 16 "1"
       "对违反军队纪律的预备役人员，按照中央军事委员会的有关规定，可以降低其预备役军衔等级。"
     methods := [.literal]
     conclusion := "违纪且符合中央军事委员会有关规定时可降衔，仍留有裁量。"
     scopeNote := "限预备役人员，不判断降至何级。"
     externalFacts := ["违纪事实和有关规定的适用条件。"] },
   fun breach rules => breach.and rules⟩

/-- 同一人可能既被取消身份又被判刑。两项结果依次为相应取消、应当剥夺。 -/
@[legal_model] def rankLoss :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 16 "2"
       "依照本法规定取消预备役人员身份的，相应取消其预备役军衔；预备役人员犯罪或者退出预备役后犯罪，被依法判处剥夺政治权利或者有期徒刑以上刑罚的，应当剥夺其预备役军衔。"
     methods := [.literal]
     conclusion := "身份依法取消独立触发取消军衔。服役时或退出后犯罪，且对应刑罚命中任一类，触发剥夺。"
     scopeNote := "仅核事由，不推断两者执行顺序。两项犯罪事实可涉及不同时期，刑罚只计对应犯罪。"
     externalFacts := ["依本法取消身份、两时期犯罪事实、依法判处剥夺政治权利或有期徒刑以上刑罚。"] },
   fun cancelled during after political prison =>
     (cancelled, (during.or after).and (political.or prison))⟩

/-- 查拟审批者对相应军衔的授予批准权限，分别返回取消与剥夺的权限。 -/
@[legal_model] def approvalPower : LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 16 "3"
       "批准取消或者剥夺预备役军衔的权限，与批准授予相应预备役军衔的权限相同。"
     methods := [.literal]
     conclusion := "两种批准权限都随相应军衔的授予批准权限确定。"
     scopeNote := "不推定实际作出批准，也不外推至降衔。" },
   fun grant => (grant, grant)⟩

theorem deprivation_iff (c d a p i : FactStatus) :
    (rankLoss.expected c d a p i).2 = .established ↔
      (d = .established ∨ a = .established) ∧ (p = .established ∨ i = .established) := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp only [rankLoss, FactStatus.and_eq_established_iff, disj]

theorem separate_grounds (p : FactStatus) :
    rankLoss.expected .established .established .negated p .negated = (.established, p) ∧
    rankLoss.expected .negated .negated .established p .established = (.negated, .established) ∧
    reduction.expected .established p = p ∧ approvalPower.expected p = (p, p) := by
  cases p <;> decide

/-- 第36条第2款。报到义务与尚未按照要求按时到指定地点报到分开。
第三项针对仍在登记地者。末两项并列检验批准条件是否也修饰已离开的情形。 -/
@[legal_model] structure NoticeResult where
  report : FactStatus
  reportOutstanding : FactStatus
  departureBar : FactStatus
  returnOrWait : FactStatus
  returnIfUnapproved : FactStatus
  deriving DecidableEq

@[legal_model] def notice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → NoticeResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 36 "2"
       "预备役人员接到征召通知后，必须按照要求在规定时间到指定地点报到。国家发布动员令后，尚未接到征召通知的预备役人员，未经部队和预备役登记地兵役机关批准，不得离开预备役登记地；已经离开的，应当立即返回或者原地待命。"
     methods := [.literal]
     conclusion := "接通知即须按要求报到。动员令后未接通知者，离开须两方批准。已离开者的立即返回或原地待命义务分别按分号后独立成句、承接未经批准条件计算。"
     scopeNote := "仅核本款。两种语法范围供复核，未择一。暂缓征召另核。"
     externalFacts := ["国家已发布动员令、接到通知、按要求在规定时间到指定地点报到、已离开、部队批准、登记地兵役机关批准。"] },
   fun order received complied away unit localOffice =>
     let pending := order.and received.not
     let lacksApproval := (unit.and localOffice).not
     let outside := pending.and away
     ⟨received, received.and complied.not, (pending.and away.not).and lacksApproval,
       outside, outside.and lacksApproval⟩⟩

theorem dual_approval (u l : FactStatus) :
    (notice.expected .established .negated .undetermined .negated u l).departureBar =
      .established ↔ u = .negated ∨ l = .negated := by
  cases u <;> cases l <;> decide

theorem location_switch (u l : FactStatus) :
    (notice.expected .established .negated .undetermined .established u l).returnOrWait =
      .established ∧
    (notice.expected .negated .negated .undetermined .negated u l).departureBar = .negated ∧
    (notice.expected .established .established .negated .negated u l) =
      ⟨.established, .established, .negated, .negated, .negated⟩ := by
  cases u <;> cases l <;> decide

/-- 确认已在外时，两种范围产生相反确定结果恰在两方均批准时。 -/
theorem approved_absence (u l : FactStatus) :
    let result := notice.expected .established .negated .undetermined .established u l
    (result.returnOrWait = .established ∧ result.returnIfUnapproved = .negated) ↔
      u = .established ∧ l = .established := by
  cases u <;> cases l <;> decide

/-- 在审批事实已核定的共同范围内，两个候选读法并不等价。
只比较已发布动员令、尚未接通知、已离开者，没有假定哪一种读法获采纳。 -/
theorem absence_disagreement :
    Interpretation.DisagreeOn
      (fun x : FactStatus × FactStatus => x.1 ≠ .undetermined ∧ x.2 ≠ .undetermined)
      (fun x => (notice.expected .established .negated .undetermined .established
        x.1 x.2).returnOrWait = .established)
      (fun x => (notice.expected .established .negated .undetermined .established
        x.1 x.2).returnIfUnapproved = .established) := by
  exact ⟨(.established, .established), by decide⟩

theorem receipt_controls (o c a u l : FactStatus) :
    (notice.expected o .established c a u l).report = .established ∧
    (notice.expected o .established c a u l).reportOutstanding = c.not ∧
    (notice.expected o .undetermined c a u l).report = .undetermined := by
  exact ⟨rfl, FactStatus.established_and _, rfl⟩

example : (notice.expected .established .negated .undetermined .negated .established
    .undetermined).departureBar = .undetermined := by decide

/-- 第45条的明列处理。其余处理是否同类另核。 -/
@[legal_model, legal_action] inductive Measure where
  | dismiss | endAppointment | endEmployment | removeOffice | cutBenefits | discipline
  deriving DecidableEq

@[legal_model] def measures : LegalModel (List Measure) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 45 "1"
       "预备役人员所在单位不得因预备役人员履行预备役职责，对其作出辞退、解聘或者解除劳动关系、免职、降低待遇、处分等处理。"
     methods := [.literal]
     conclusion := "逐一保留六种明列处理。"
     scopeNote := "不从等字直接推定任何未列处理均属禁止。" },
   [.dismiss, .endAppointment, .endEmployment, .removeOffice, .cutBenefits, .discipline]⟩

@[legal_model] def measureTerms : LegalModel.EnumerationMapping measures where
  entries := [("辞退", [.dismiss]), ("解聘", [.endAppointment]), ("解除劳动关系", [.endEmployment]),
    ("免职", [.removeOffice]), ("降低待遇", [.cutBenefits]), ("处分", [.discipline])]

@[legal_model] def actions : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := measures.reading.source
     methods := [.literal]
     conclusion := "按人员去留、关系或待遇变更及纪律处理归类。"
     scopeNote := "仅投影抽象动作，具体处理保留原分类。" },
   fun
    | .dismiss | .endAppointment | .removeOffice => [.remove]
    | .endEmployment | .cutBenefits => [.change]
    | .discipline => [.discipline]⟩

/-- some 表示已识别的明列处理。none 时只据外部核定的同类性判断。 -/
@[legal_model] def employerBar :
    LegalModel (FactStatus → FactStatus → Option Measure → FactStatus → FactStatus) :=
  ⟨{ source := measures.reading.source
     methods := [.literal]
     conclusion := "须由本人所在单位因履行预备役职责作出明列或经核实属同类的处理。"
     scopeNote := "主体不符或未核时不评价。否定本条事由不等于认定处理合法。"
     externalFacts := ["所在单位身份、履职因果关系、处理种类及明列以外的同类性。"] },
   fun own because kind similar =>
     if own = .established then
       because.and (match kind with
         | some k => .ofBool (decide (k ∈ measures.expected))
         | none => similar)
     else .undetermined⟩

theorem listed_measures (k : Measure) (s b : FactStatus) :
    employerBar.expected .established b (some k) s = .established ↔ b = .established := by
  cases k <;> cases b <;> cases s <;> decide

theorem open_scope (b s : FactStatus) (k : Option Measure) :
    (employerBar.expected .established b none s = .established ↔
      b = .established ∧ s = .established) ∧
    employerBar.expected .negated b k s = .undetermined ∧
    employerBar.expected .undetermined b k s = .undetermined := by
  exact ⟨FactStatus.and_eq_established_iff b s, rfl, rfl⟩

/-- 第51条。输入已核定的完整年数，军官、军士按本衔级计算。 -/
@[legal_model] def minimum : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 51 "1"
       "预备役军官、预备役军士在本衔级服预备役的最低年限为四年。"
     methods := [.literal]
     conclusion := "满四年含四年本数。"
     scopeNote := "不把其他衔级年限计入本衔级。" },
   fun years => match years with
     | none => .undetermined
     | some n => .ofBool (decide (4 ≤ n))⟩

/-- 首项是禁止申请，次项是经申请批准可退出。 -/
@[legal_model] def voluntary :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 51 "2"
       "预备役军官、预备役军士服预备役未满本衔级最低年限的，不得申请退出预备役；满最低年限的，本人提出申请、经批准可以退出预备役。"
     methods := [.literal]
     supporting := [⟨minimum.reading.source, .relatedProvision, "本衔级最低年限。"⟩]
     conclusion := "未满禁止申请。满年限还须本人申请并获批准，才具备本款退出许可条件。"
     scopeNote := "限预备役军官、军士的一般程序。批准指对本次本人申请的批准。"
     externalFacts := ["本衔级年数、本人提出申请和批准事实。"] },
   fun years requested approved =>
     let met := minimum.expected years
     (met.not, if requested = .negated ∧ approved = .established then .undetermined
       else met.and (requested.and approved))⟩

/-- 兵按总年数核算。首项是禁止申请，次项是未选改应退出。 -/
@[legal_model] def soldier :
    LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 51 "3"
       "预备役兵服预备役年限为四年，其中，预备役列兵、上等兵各为二年。预备役兵服预备役未满四年的，不得申请退出预备役。预备役兵服预备役满四年未被选改为预备役军士的，应当退出预备役。"
     methods := [.literal]
     conclusion := "列兵、上等兵各二年。禁止申请与未选改应退出均以总计四年划界。"
     scopeNote := "只查兵的期满分流。选改后新衔级另计，不由满期推出已经选改。"
     supporting := [⟨.inEdition ⟨"cn_04_078", "2023-03-01"⟩ 29 "2"
       "预备役兵服预备役满规定年限，根据军队需要和本人自愿，经批准可以选改为预备役军士。", .relatedProvision, "未满规定年限与已经选改的记录须复核。"⟩]
     externalFacts := ["兵的总年数、是否被选改为预备役军士。"] },
   fun years selected => match years with
     | none => (.undetermined, if selected = .established then .negated else .undetermined)
     | some n =>
       if n < 4 then (.established, if selected = .established then .undetermined else .negated)
       else (.negated, selected.not)⟩

/-- 两个兵衔的法定年限。不能把在一个兵衔服满二年当作兵的总期已满。 -/
@[legal_model, legal_non_action] inductive SoldierGrade where
  | privateGrade | seniorPrivate
  deriving DecidableEq

@[legal_model] def gradeTerms : LegalModel (List (SoldierGrade × Nat)) :=
  ⟨{ source := soldier.reading.source
     methods := [.literal]
     conclusion := "各为二年分别修饰列兵和上等兵。"
     scopeNote := "不据此自动晋衔。" },
   [(.privateGrade, 2), (.seniorPrivate, 2)]⟩

@[legal_model] def gradeWords : LegalModel.EnumerationMapping gradeTerms where
  entries := [("预备役列兵", [(.privateGrade, 2)]), ("上等兵", [(.seniorPrivate, 2)])]

theorem single_grade_short (g : SoldierGrade) (n : Nat) (h : (g, n) ∈ gradeTerms.expected) :
    soldier.expected (some n) .negated = (.established, .negated) ∧
    soldier.expected (some (n + n)) .negated = (.negated, .established) := by
  simp [gradeTerms] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

theorem four_year_routes (n : Nat) (r a s : FactStatus) :
    (voluntary.expected (some n) r a).1 = (soldier.expected (some n) s).1 ∧
    ((voluntary.expected (some n) r a).2 = .established ↔
      4 ≤ n ∧ r = .established ∧ a = .established) ∧
    ((soldier.expected (some n) s).2 = .established ↔ 4 ≤ n ∧ s = .negated) := by
  by_cases h : n < 4
  · simp [voluntary, minimum, soldier, h, Nat.not_le.mpr h, FactStatus.ofBool, FactStatus.not]
    <;> split <;> cases s <;> simp_all [FactStatus.and]
  · have le := Nat.le_of_not_lt h
    simp [voluntary, minimum, soldier, h, le, FactStatus.ofBool, FactStatus.not]
    <;> cases r <;> cases a <;> cases s <;> decide

theorem term_edges (s : FactStatus) :
    (soldier.expected (some 3) s).1 = .established ∧
    soldier.expected (some 4) s = (.negated, s.not) ∧
    soldier.expected (some 5) s = (.negated, s.not) ∧
    voluntary.expected (some 3) .established s = (.established, .negated) ∧
    voluntary.expected (some 4) .established s = (.negated, s) ∧
    voluntary.expected (some 5) .established s = (.negated, s) := by
  cases s <;> decide

theorem unverified_service (r a : FactStatus) :
    (voluntary.expected none r a).1 = .undetermined ∧
    (voluntary.expected none r a).2 ≠ .established ∧
    (soldier.expected none r).1 = .undetermined ∧
    (soldier.expected none r).2 =
      (if r = .established then .negated else .undetermined) ∧
    (soldier.expected (some 3) .established).2 = .undetermined ∧
    (voluntary.expected (some 4) .negated .established).2 = .undetermined := by
  cases r <;> cases a <;> decide

/-- 第52条的年龄分类。前四类分指挥管理与专业技术的尉、校官，
随后按第3项顺序列七种军士，最后是兵。 -/
@[legal_model, legal_non_action] inductive Grade where
  | commandJunior | commandField | technicalJunior | technicalField
  | corporal | sergeant | upperTwo | upperOne | chiefThree | chiefTwo | chiefOne
  | enlisted
  deriving DecidableEq

/-- 周岁。各项的词义映射独立核验本表给出的配对。 -/
@[legal_model] def ceiling : Grade → Nat
  | .commandJunior | .corporal | .sergeant | .upperTwo => 45
  | .technicalJunior => 50
  | .commandField | .technicalField => 60
  | .upperOne | .chiefThree | .chiefTwo | .chiefOne => 55
  | .enlisted => 30

@[legal_model] def command : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 52 "1.1"
       "预备役指挥管理军官：预备役尉官为四十五周岁，预备役校官为六十周岁；"
     methods := [.literal]
     conclusion := "将预备役指挥管理军官与相应最高周岁逐一配对。"
     scopeNote := "仅适用第1项所列类别。" },
   [(.commandJunior, ceiling .commandJunior),
    (.commandField, ceiling .commandField)]⟩

@[legal_model] def commandTerms : LegalModel.EnumerationMapping command where
  entries := [("预备役尉官", [(.commandJunior, 45)]),
    ("预备役校官", [(.commandField, 60)])]

@[legal_model] def technical : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 52 "1.2"
       "预备役专业技术军官：预备役尉官为五十周岁，预备役校官为六十周岁；"
     methods := [.literal]
     conclusion := "将预备役专业技术军官与相应最高周岁逐一配对。"
     scopeNote := "仅适用第2项所列类别。" },
   [(.technicalJunior, ceiling .technicalJunior),
    (.technicalField, ceiling .technicalField)]⟩

@[legal_model] def technicalTerms : LegalModel.EnumerationMapping technical where
  entries := [("预备役尉官", [(.technicalJunior, 50)]),
    ("预备役校官", [(.technicalField, 60)])]

@[legal_model] def ncos : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 52 "1.3"
       "预备役军士：预备役下士、中士、二级上士均为四十五周岁，预备役一级上士、三级军士长、二级军士长、一级军士长均为五十五周岁；"
     methods := [.literal]
     conclusion := "将预备役军士与相应最高周岁逐一配对。"
     scopeNote := "仅适用第3项所列类别。" },
   [(.corporal, ceiling .corporal),
    (.sergeant, ceiling .sergeant),
    (.upperTwo, ceiling .upperTwo),
    (.upperOne, ceiling .upperOne),
    (.chiefThree, ceiling .chiefThree),
    (.chiefTwo, ceiling .chiefTwo),
    (.chiefOne, ceiling .chiefOne)]⟩

@[legal_model] def ncosTerms : LegalModel.EnumerationMapping ncos where
  entries := [("预备役下士", [(.corporal, 45)]),
    ("中士", [(.sergeant, 45)]),
    ("二级上士", [(.upperTwo, 45)]),
    ("预备役一级上士", [(.upperOne, 55)]),
    ("三级军士长", [(.chiefThree, 55)]),
    ("二级军士长", [(.chiefTwo, 55)]),
    ("一级军士长", [(.chiefOne, 55)])]

@[legal_model] def troops : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 52 "1.4"
       "预备役兵为三十周岁。"
     methods := [.literal]
     conclusion := "将预备役兵与相应最高周岁逐一配对。"
     scopeNote := "仅适用第4项所列类别。" },
   [(.enlisted, ceiling .enlisted)]⟩

@[legal_model] def troopsTerms : LegalModel.EnumerationMapping troops where
  entries := [("预备役兵", [(.enlisted, 30)])]

@[legal_model] def ageDuty : LegalModel (Option Grade → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 52 "1"
       "预备役人员服预备役达到最高年龄的，应当退出预备役。预备役人员服预备役的最高年龄："
     methods := [.literal]
     conclusion := "达到含本数，超过后仍在服役者也已达到。无需先满最低年限。"
     scopeNote := "只查年龄退出事由，不判实际退出日期。"
     supporting := [
       ⟨command.reading.source, .relatedProvision, "指挥管理军官。"⟩,
       ⟨technical.reading.source, .relatedProvision, "专业技术军官。"⟩,
       ⟨ncos.reading.source, .relatedProvision, "军士。"⟩,
       ⟨troops.reading.source, .relatedProvision, "兵。"⟩]
     externalFacts := ["当前预备役类别及已满周岁。"] },
   fun grade age => match grade, age with
     | some g, some n => .ofBool (decide (ceiling g ≤ n))
     | _, _ => .undetermined⟩

theorem age_edges (g : Grade) :
    ageDuty.expected (some g) (some (ceiling g - 1)) = .negated ∧
    ageDuty.expected (some g) (some (ceiling g)) = .established ∧
    ageDuty.expected (some g) (some (ceiling g + 1)) = .established := by
  cases g <;> decide

theorem unidentified (g : Option Grade) (a : Option Nat) :
    ageDuty.expected none a = .undetermined ∧ ageDuty.expected g none = .undetermined := by
  cases g <;> cases a <;> exact ⟨rfl, rfl⟩

theorem officer_difference (n : Nat) :
    (ageDuty.expected (some .commandJunior) (some n) = .established ∧
     ageDuty.expected (some .technicalJunior) (some n) = .negated) ↔ 45 ≤ n ∧ n < 50 := by
  simp [ageDuty, ceiling, FactStatus.ofBool]
  by_cases h : 45 ≤ n <;> by_cases k : 50 ≤ n <;> simp [h, k] <;> omega

/-- 以第51条禁止申请和第52条年龄事由为输入，联查第54条。
曾受限制指此前确有第54条第1款适用，当前情形另查，不把从未发生当作消失。 -/
@[legal_model] structure Interaction where
  applicationBar : FactStatus
  ageGround : FactStatus
  exitBar : FactStatus
  renewedApplication : FactStatus
  deriving DecidableEq

@[legal_model] def interaction :
    LegalModel (Option Grade → Option Nat → Option Nat → FactStatus → FactStatus → Interaction) :=
  ⟨{ source := .inEdition ⟨"cn_04_078", "2023-03-01"⟩ 52 "1"
       "预备役人员服预备役达到最高年龄的，应当退出预备役。预备役人员服预备役的最高年龄："
     methods := [.literal, .systematic]
     conclusion := "到龄与未满年限可并存。分别保留禁止申请、年龄退出事由、不得退出和限制消失后可申请。"
     scopeNote := "不裁断规范优先性，不把申请资格当作批准。"
     supporting := [
       ⟨voluntary.reading.source, .relatedProvision, "军官军士本衔级。"⟩,
       ⟨soldier.reading.source, .relatedProvision, "兵的总年限。"⟩,
       ⟨.inEdition ⟨"cn_04_078", "2023-03-01"⟩ 54 "1"
       "预备役军官、预备役军士服预备役满本衔级最低年限或者达到最高年龄，预备役兵服预备役满规定年限或者达到最高年龄，有下列情形之一的，不得退出预备役：", .relatedProvision, "仅引用总括句，所列情形是否存在另核。"⟩,
       ⟨.inEdition ⟨"cn_04_078", "2023-03-01"⟩ 54 "2"
       "前款规定的情形消失的，预备役人员可以提出申请，经批准后退出预备役。", .relatedProvision, "限制消失后的申请。"⟩]
     externalFacts := ["类别、周岁、该类别适用年数、第54条所列情形现在是否存在、此前是否曾适用该限制。"] },
   fun grade age years present prior =>
     let barred := match grade with
       | none => FactStatus.undetermined
       | some .enlisted => (soldier.expected years .undetermined).1
       | some _ => (voluntary.expected years .undetermined .undetermined).1
     let reached := ageDuty.expected grade age
     ⟨barred, reached, (barred.not.or reached).and present, prior.and present.not⟩⟩

/-- 对任何类别，年数不足时，当前限制存在、已消失、从未适用分别产生不同组合。 -/
theorem early_ceiling (g : Grade) (years age : Nat) (short : years < 4)
    (old : ceiling g ≤ age) (now before : FactStatus) :
    interaction.expected (some g) (some age) (some years) now before =
      ⟨.established, .established, now, before.and now.not⟩ := by
  cases g <;> simp_all [interaction, soldier, voluntary, minimum, ageDuty, Nat.not_le.mpr short,
    FactStatus.ofBool, FactStatus.not, FactStatus.or, FactStatus.established_and]

/-- 限制消失才出现许可与禁止申请并列。单有到龄事实不足以推出该许可。 -/
theorem release_matters (g : Grade) (n : Nat) (h : n < 4) (p : FactStatus) :
    let result := interaction.expected (some g) (some (ceiling g)) (some n) .negated p
    (result.applicationBar = .established ∧ result.renewedApplication = .established) ↔
      p = .established := by
  dsimp only
  rw [early_ceiling g n _ h (Nat.le_refl _)]
  cases p <;> decide

theorem unknown_years (g : Grade) (now before : FactStatus) :
    interaction.expected (some g) (some (ceiling g)) none now before =
      ⟨.undetermined, .established, now, before.and now.not⟩ := by
  cases g <;> cases now <;> cases before <;> decide

example : interaction.expected (some .enlisted) (some 30) (some 3) .negated .established =
    ⟨.established, .established, .negated, .established⟩ := by decide

/-- 法源定位回归。计算结果不能检出条号错位，逐一核对条款项。 -/
example :
    let position := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    [reduction.reading.source, rankLoss.reading.source, approvalPower.reading.source,
     notice.reading.source, measures.reading.source, minimum.reading.source,
     voluntary.reading.source, soldier.reading.source, command.reading.source,
     technical.reading.source, ncos.reading.source, troops.reading.source,
     ageDuty.reading.source, interaction.reading.source].map position =
    [(16, "1"), (16, "2"), (16, "3"), (36, "2"), (45, "1"), (51, "1"), (51, "2"),
     (51, "3"), (52, "1.1"), (52, "1.2"), (52, "1.3"), (52, "1.4"), (52, "1"), (52, "1")] := by
  decide

end CnLaw.Semantics.Reservists.Service
