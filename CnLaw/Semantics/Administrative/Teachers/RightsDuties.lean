import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国教师法》高校教师资格申请、工资保障与履职责任
2009-08-27 修正施行。https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2014/05/1601761496653503.htm

第11、13条查同一公民的高校申请，第7、25、38条区分个人工资与群体平均，
第37条逐事核查处分或解聘事由及刑责转引。事实未定保留第三值。
-/

namespace CnLaw.Semantics.Teachers.RightsDuties
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的肯定条件"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 高校教师资格的毕业学历类别。 -/
@[legal_model, legal_non_action] inductive Diploma where
  | postgraduate
  | undergraduate
  deriving DecidableEq

@[legal_model] def diplomas : LegalModel (List Diploma) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 11, "1.5"⟩,
        "研究生或者大学本科毕业学历"⟩
     methods := [.literal]
     conclusion := "分别核实两类毕业学历。"
     scopeNote := "仅限高等学校教师资格，不以学位替代学历。" },
   [.postgraduate, .undergraduate]⟩

@[legal_model] def diplomaTerms : LegalModel.EnumerationMapping diplomas where
  entries := [("研究生", [.postgraduate]), ("大学本科毕业学历", [.undergraduate])]

/-- 同一申请人可同时具备两类学历，各自核实。 -/
@[legal_model] def educated : LegalModel ((Diploma → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 11, "1.5"⟩,
        "取得高等学校教师资格，应当具备研究生或者大学本科毕业学历；"⟩
     methods := [.literal]
     conclusion := "任一毕业学历核实即可满足本项。"
     scopeNote := "仅核学历，不判断能否取得资格。"
     externalFacts := ["各类毕业学历的核定结果。"] },
   fun evidence => diplomas.expected.foldr (fun d rest => (evidence d).or rest) .negated⟩

@[legal_model] def examRequired : LegalModel ((Diploma → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 11, "2"⟩,
        "不具备本法规定的教师资格学历的公民，申请获取教师资格，必须通过国家教师资格考试。"⟩
     methods := [.systematic]
     supporting := [⟨educated.reading.source, .relatedProvision, "高校学历条件。"⟩]
     conclusion := "申请且欠缺相应学历时，本款要求通过国家教师资格考试。"
     scopeNote := "只核本款要求，不推断实际报考资格或其他考试要求。"
     externalFacts := ["公民的高校学历证据及是否申请。"] },
   fun e applied => applied.and (educated.expected e).not⟩

theorem exam_required_iff (e : Diploma → FactStatus) (a : FactStatus) :
    examRequired.expected e a = .established ↔ a = .established ∧
      e .postgraduate = .negated ∧ e .undergraduate = .negated := by
  simp only [examRequired, FactStatus.and_eq_established_iff, educated, diplomas, List.foldr]
  cases e .postgraduate <;> cases e .undergraduate <;> simp [FactStatus.or, FactStatus.not]

@[legal_model] def recognition :
    LegalModel ((Diploma → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 13, "2"⟩,
        "具备本法规定的学历或者经国家教师资格考试合格的公民，要求有关部门认定其教师资格的，有关部门应当依照本法规定的条件予以认定。"⟩
     methods := [.systematic]
     supporting := [⟨educated.reading.source, .relatedProvision, "高校学历条件。"⟩]
     conclusion := "向有关部门提出认定请求，学历或国考合格至少一项成立，触发依法按条件认定的职责。"
     scopeNote := "不预测认定结果，不判定机关管辖。"
     externalFacts := ["公民的学历、国考合格情况及是否向有关部门提出认定请求。"] },
   fun e passed requested => requested.and ((educated.expected e).or passed)⟩

theorem recognition_iff (e : Diploma → FactStatus) (p r : FactStatus) :
    recognition.expected e p r = .established ↔ r = .established ∧
      ((e .postgraduate = .established ∨ e .undergraduate = .established) ∨ p = .established) := by
  simp [recognition, educated, diplomas, FactStatus.and_eq_established_iff, or_yes]

theorem exam_controls_request (e : Diploma → FactStatus) (p : FactStatus)
    (h : examRequired.expected e .established = .established) :
    recognition.expected e p .established = p := by
  obtain ⟨_, hg, hu⟩ := (exam_required_iff e _).mp h
  simp only [recognition, educated, diplomas, List.foldr, hg, hu]
  cases p <;> rfl

/-- 已届支付时点的同一笔工资。金额单位为分，累计实付只计截至该时点的部分。 -/
@[legal_model] def shortfall : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 7, "1.4"⟩,
        "按时获取工资报酬"⟩
     methods := [.literal]
     conclusion := "截至应付时点，归属该笔的实付不足应付时，按时获酬权存在未满足部分。"
     scopeNote := "只核支付差额，不确定应付日期、拖欠定性或后续清偿。"
     externalFacts := ["已确认适用本法的教师，结算口径一致的应付和按时实付金额。"] },
   fun due paid => match due, paid with
   | some d, some p => .ofBool (decide (p < d))
   | _, _ => .undetermined⟩

theorem pay_boundary (n : Nat) :
    shortfall.expected (some n) (some n) = .negated ∧
    shortfall.expected (some (n+1)) (some n) = .established ∧
    shortfall.expected (some n) (some (n+1)) = .negated := by
  simp [shortfall, FactStatus.ofBool, show ¬ n + 1 < n by omega]

theorem missing_pay (x : Option Nat) :
    shortfall.expected none x = .undetermined ∧ shortfall.expected x none = .undetermined := by
  cases x <;> exact ⟨rfl, rfl⟩

/-- 每组用工资总分数和人数表示精确均值。未核实或人数为零时不可比。 -/
@[legal_model] def averageFloor :
    LegalModel (Option (Nat × Nat) → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 25, "1"⟩,
        "教师的平均工资水平应当不低于或者高于国家公务员的平均工资水平"⟩
     methods := [.literal]
     conclusion := "不低于包含相等，高于落在不低于之内。正人数下交叉相乘比较。"
     scopeNote := "只比较同期可比群体，不推定个人底薪或逐步提高的履行情况。"
     externalFacts := ["教师和国家公务员同口径工资总额及人数，不可比时传入空值。"] },
   fun teachers officials => match teachers, officials with
   | some (t, n+1), some (c, m+1) => .ofBool (decide (c * (n+1) ≤ t * (m+1)))
   | _, _ => .undetermined⟩

theorem average_boundary (x n m : Nat) :
    averageFloor.expected (some (x*(n+1), n+1)) (some (x*(m+1), m+1)) = .established ∧
    averageFloor.expected (some (x*(n+1), n+1)) (some (x*(m+1)+1, m+1)) = .negated ∧
    averageFloor.expected (some (x*(n+1)+1, n+1)) (some (x*(m+1), m+1)) = .established := by
  simp only [averageFloor, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm x (m+1) (n+1)]
  simp [FactStatus.ofBool, Nat.not_le.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos n))]

theorem incomparable (x : Option (Nat × Nat)) (s : Nat) :
    averageFloor.expected none x = .undetermined ∧ averageFloor.expected x none = .undetermined ∧
    averageFloor.expected (some (s, 0)) x = .undetermined ∧
    averageFloor.expected x (some (s, 0)) = .undetermined := by
  rcases x with _ | ⟨_, _ | _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 两名教师中一人到期未领，另一人领取两倍基准，群体均值仍可达标。 -/
theorem average_masks_shortfall (x : Nat) :
    averageFloor.expected (some ((x+1)*2, 2)) (some (x+1, 1)) = .established ∧
    shortfall.expected (some (x+1)) (some 0) = .established := by
  simp [averageFloor, shortfall, FactStatus.ofBool]

@[legal_model] def correction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 38, "1"⟩,
        "地方人民政府对违反本法规定，拖欠教师工资或者侵犯教师其他合法权益的，应当责令其限期改正。"⟩
     methods := [.literal]
     conclusion := "违反本法且存在拖欠工资或侵犯其他合法权益，触发地方人民政府责令限期改正的职责。"
     scopeNote := "只查第一款。事由不成立不表示免责，不推断第二款挪用经费。"
     externalFacts := ["同一事项是否违反本法、拖欠教师工资、侵犯教师其他合法权益。"] },
   fun violation arrears other => violation.and (arrears.or other)⟩

theorem correction_iff (v a o : FactStatus) :
    correction.expected v a o = .established ↔ v = .established ∧
      (a = .established ∨ o = .established) := by
  simp only [correction, FactStatus.and_eq_established_iff, or_yes]

theorem pending_arrears (v : FactStatus) :
    correction.expected .established .undetermined .negated = .undetermined ∧
    correction.expected v .undetermined .established = v := by
  cases v <;> exact ⟨rfl, rfl⟩

/-! 第37条。只在同一事实单元内组合要件。教育不改和恶劣影响各有自己的归属。 -/

@[legal_model] def failure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1.1"⟩,
        "故意不完成教育教学任务给教育教学工作造成损失的"⟩
     methods := [.literal]
     conclusion := "须有故意不完成和由不完成造成的损失。"
     scopeNote := "只查第一项。"
     externalFacts := ["是否故意不完成任务，任务未完成与教育教学工作损失的因果事实。"] },
   FactStatus.and⟩

@[legal_model] def punishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1.2"⟩,
        "体罚学生，经教育不改的"⟩
     methods := [.literal]
     conclusion := "第二项要求体罚学生且经教育仍不改。"
     scopeNote := "只查本项，不判断其他依据的处理。"
     externalFacts := ["行为是否属于体罚学生，针对该行为经教育不改是否成立。"] },
   FactStatus.and⟩

@[legal_model] structure Conduct where
  poorCharacter : FactStatus
  insult : FactStatus
  adverseImpact : FactStatus

/-- true 表示两者兼具，false 表示择一。两种假设均要求影响恶劣。 -/
@[legal_model] def misconduct : LegalModel (Bool → Conduct → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1.3"⟩,
        "品行不良、侮辱学生，影响恶劣的。"⟩
     methods := [.literal]
     conclusion := "顿号前后按合取或列举分别试算，逗号后为共同限制。"
     scopeNote := "两种句法假设均待核，不把个案评价固化为法定解释。"
     externalFacts := ["同一行为的品行评价、是否侮辱学生及影响是否恶劣。"] },
   fun both c => (if both then c.poorCharacter.and c.insult else
     c.poorCharacter.or c.insult).and c.adverseImpact⟩

@[legal_model] def readings : LegalModel (Bool → Interpretation.Candidate Conduct) :=
  ⟨{ source := misconduct.reading.source
     methods := [.literal]
     conclusion := "比较恶劣影响已核实的案件中两种读法的肯定范围。"
     scopeNote := "只作法学复核对照，两者均未获确认。" },
   fun both =>
     { id := if both then "both" else "either"
       provisionId := "cn_04_020:2009-08-27:37.1.3"
       methods := [.literal]
       basis := { kind := .statutoryText, sourceTitle := "教师法第37条第一款第三项"
                  scopeNote := if both then "共同描述一种情形" else "并列两类情形" }
       status := .unverified
       applies := fun c => c.adverseImpact = .established
       holds := fun c => misconduct.expected both c = .established }⟩

theorem impact_required (b : Bool) (p i : FactStatus) :
    misconduct.expected b ⟨p, i, .negated⟩ = .negated := by
  cases b <;> cases p <;> cases i <;> rfl

theorem reading_split (a b : FactStatus) :
    let c : Conduct := ⟨a, b, .established⟩
    (misconduct.expected true c = .negated ∧ misconduct.expected false c = .established) ↔
      (a = .established ∧ b = .negated) ∨ (a = .negated ∧ b = .established) := by
  cases a <;> cases b <;> decide

example : (readings.expected true).isCurrent = false ∧
    (readings.expected false).isCurrent = false := by decide

/-- 同一教师、同一事项。主体待核、范围外或证据自相矛盾时，不能据此给出处理结论。 -/
@[legal_model] structure Incident where
  teacher : FactStatus
  coherent : FactStatus
  intentionalFailure : FactStatus
  resultingLoss : FactStatus
  corporal : FactStatus
  persistsAfterEducation : FactStatus
  conduct : Conduct

/-- 第一款的三种事由。 -/
@[legal_model, legal_non_action] inductive Ground where
  | taskLoss
  | uncorrectedPunishment
  | adverseConduct
  deriving DecidableEq

@[legal_model] def listed : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1"⟩, "下列情形之一"⟩
     methods := [.literal]
     supporting := [⟨failure.reading.source, .relatedProvision, "第一项。"⟩,
       ⟨punishment.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "第三项。"⟩]
     conclusion := "三项是并列事由。"
     scopeNote := "只列第一款范围。" },
   [.taskLoss, .uncorrectedPunishment, .adverseConduct]⟩

@[legal_model] def listedTerms : LegalModel.EnumerationMapping listed where
  entries := [("故意不完成教育教学任务给教育教学工作造成损失的", [.taskLoss]),
    ("体罚学生，经教育不改的", [.uncorrectedPunishment]),
    ("品行不良、侮辱学生，影响恶劣的", [.adverseConduct])]

@[legal_model] def referred : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "2"⟩, "前款第（二）项、第（三）项"⟩
     methods := [.literal]
     supporting := [⟨punishment.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "第三项。"⟩]
     conclusion := "只转引后两项。"
     scopeNote := "仅指第二款转引范围。" },
   [.uncorrectedPunishment, .adverseConduct]⟩

@[legal_model] def referredTerms : LegalModel.EnumerationMapping referred where
  entries := [("前款第（二）项", [.uncorrectedPunishment]), ("第（三）项", [.adverseConduct])]

/-- 逐项核事实，主体和证据一致性在适用时另核。 -/
@[legal_model] def grounds : LegalModel (Bool → Incident → Ground → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "1"⟩,
        "教师有下列情形之一的，由所在学校、其他教育机构或者教育行政部门给予行政处分或者解聘："⟩
     methods := [.literal]
     supporting := listed.reading.supporting
     conclusion := "各项只用本项所需事实，不能用第一项的损失代替第三项的影响。"
     scopeNote := "只查事由。"
     externalFacts := ["故意不完成与损失、体罚与经教育不改、品行与侮辱及影响。"] },
   fun both i g => match g with
   | .taskLoss => failure.expected i.intentionalFailure i.resultingLoss
   | .uncorrectedPunishment => punishment.expected i.corporal i.persistsAfterEducation
   | .adverseConduct => misconduct.expected both i.conduct⟩

@[legal_model] def discipline : LegalModel (Bool → Incident → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "任一项成立即具备行政处分或者解聘事由。"
     scopeNote := "不选定具体处理机关、措施或程序，不判断资格丧失。"
     assumptions := ["教师身份未确认或证据未经一致性核查时暂不适用。"]
     externalFacts := ["教师身份、同一事项的证据一致性及三项事实。"] },
   fun both i => if i.teacher.and i.coherent = .established then
     listed.expected.foldr (fun g acc => (grounds.expected both i g).or acc) .negated else .undetermined⟩

@[legal_model] def criminal : LegalModel (Bool → Incident → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_020", "2009-08-27", 37, "2"⟩,
        "教师有前款第（二）项、第（三）项所列情形之一，情节严重，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨punishment.reading.source, .relatedProvision, "第二项。"⟩,
       ⟨misconduct.reading.source, .relatedProvision, "第三项。"⟩]
     conclusion := "第二或第三项成立，还须该事项情节严重且构成犯罪。"
     scopeNote := "只核第二款转引，不独立定罪，也不排除刑法另有依据。"
     assumptions := ["身份和证据一致性核查涵盖本次输入的全部事实。"]
     externalFacts := ["教师身份、事实一致性、第二及第三项事实、同一事项严重性和犯罪构成。"] },
   fun both i serious crime => if i.teacher.and i.coherent = .established then
     ((referred.expected.foldr (fun g acc => (grounds.expected both i g).or acc) .negated).and serious).and crime else .undetermined⟩

theorem discipline_iff (b : Bool) (i : Incident) :
    discipline.expected b i = .established ↔
      i.teacher = .established ∧ i.coherent = .established ∧
      ((i.intentionalFailure = .established ∧ i.resultingLoss = .established) ∨
       (i.corporal = .established ∧ i.persistsAfterEducation = .established) ∨
       misconduct.expected b i.conduct = .established) := by
  simp [discipline, listed, grounds, failure, punishment,
    apply_ite (fun x : FactStatus => x = .established), or_yes, FactStatus.and_eq_established_iff,
    and_assoc]

theorem criminal_iff (b : Bool) (i : Incident) (s c : FactStatus) :
    criminal.expected b i s c = .established ↔
      i.teacher = .established ∧ i.coherent = .established ∧
      ((i.corporal = .established ∧ i.persistsAfterEducation = .established) ∨
       misconduct.expected b i.conduct = .established) ∧ s = .established ∧ c = .established := by
  simp [criminal, referred, grounds, punishment,
    apply_ite (fun x : FactStatus => x = .established), or_yes, FactStatus.and_eq_established_iff, and_assoc]

theorem unresolved_scope (b : Bool) (i : Incident) (s c : FactStatus)
    (h : i.teacher ≠ .established ∨ i.coherent ≠ .established) :
    discipline.expected b i = .undetermined ∧ criminal.expected b i s c = .undetermined := by
  rcases h with h | h <;> simp [discipline, criminal, FactStatus.and_eq_established_iff, h]

theorem first_only (b : Bool) (s c : FactStatus) :
    let i : Incident := ⟨.established, .established, .established, .established,
      .negated, .negated, ⟨.negated, .negated, .negated⟩⟩
    discipline.expected b i = .established ∧ criminal.expected b i s c = .negated := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem corporal_boundary (b : Bool) (p : FactStatus) :
    let i : Incident := ⟨.established, .established, .negated, .negated,
      .established, p, ⟨.negated, .negated, .negated⟩⟩
    discipline.expected b i = p ∧ criminal.expected b i .established .established = p := by
  cases b <;> cases p <;> exact ⟨rfl, rfl⟩

theorem reading_changes_referral (s c : FactStatus) :
    let i : Incident := ⟨.established, .established, .negated, .negated,
      .negated, .negated, ⟨.established, .negated, .established⟩⟩
    criminal.expected true i s c = .negated ∧ criminal.expected false i s c = s.and c := by
  cases s <;> cases c <;> exact ⟨rfl, rfl⟩

-- 核对按时获酬、学历分项与刑责转引等易错的条款位置。
example :
    [shortfall.reading, diplomas.reading, educated.reading, examRequired.reading,
     recognition.reading, averageFloor.reading, failure.reading, punishment.reading,
     misconduct.reading, listed.reading, grounds.reading, discipline.reading,
     referred.reading, criminal.reading, correction.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(7, "1.4"), (11, "1.5"), (11, "1.5"), (11, "2"), (13, "2"), (25, "1"),
     (37, "1.1"), (37, "1.2"), (37, "1.3"), (37, "1"), (37, "1"), (37, "1"),
     (37, "2"), (37, "2"), (38, "1")] := by decide

/-! ## NormVerify 逐条原文—规则对照投影（第 7、11、13、25、37、38 条） -/

/-- 第 7、11、13、25、37、38 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive RightsDutiesNormClause where
  | art7p1Intro
  | art7p1Item1Teaching
  | art7p1Item2Research
  | art7p1Item3StudentGuidance
  | art7p1Item4SalaryLeave
  | art7p1Item5DemocraticMgmt
  | art7p1Item6Training
  | art11p1Intro
  | art11p1Item1Kindergarten
  | art11p1Item2Primary
  | art11p1Item3JuniorHigh
  | art11p1Item4SeniorHigh
  | art11p1Item4PracticeRules
  | art11p1Item5HigherEd
  | art11p1Item6AdultEd
  | art11p2ExamDuty
  | art11p2ExamSystem
  | art13p1PrimarySecondary
  | art13p1Vocational
  | art13p1HigherEd
  | art13p2RecognitionDuty
  | art13p3Probation
  | art25p1AverageSalary
  | art25p1PromotionSystem
  | art37p1DisciplineIntro
  | art37p1Item1TaskLoss
  | art37p1Item2CorporalPunishment
  | art37p1Item3AdverseConduct
  | art37p2CriminalLiability
  | art38p1LocalGovOrder
  | art38p2MisappropriationPremise
  | art38p2SuperiorOrder
  | art38p2CriminalLiability
  deriving DecidableEq

-- 第 7 条（全款及 6 项）
@[legal_model] def art7p1IntroModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 7 "1"
    "教师享有下列权利：").literalModel
    "第 7 条第 1 款统领句确立教师依法享有下列六项法定权利。"
    "仅核对第 7 条第 1 款统领句。"
    [.art7p1Intro]

@[legal_model] def art7p1IntroMapping : LegalModel.EnumerationMapping art7p1IntroModel :=
  art7p1IntroModel.mapSingleExplicit "教师享有下列权利：" [.art7p1Intro]

@[norm_projection] def art7p1IntroProjection : LegalModel.EnumerationProjection art7p1IntroModel :=
  art7p1IntroMapping.intro .right "教师" "享有下列权利："

@[legal_model] def art7p1Item1Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 7 "1.1"
    "（一）进行教育教学活动，开展教育教学改革和实验；").literalModel
    "教师享有进行教育教学活动并开展教育教学改革和实验的权利。"
    "仅核对第 7 条第 1 款第 1 项。"
    [.art7p1Item1Teaching]

@[legal_model] def art7p1Item1Mapping : LegalModel.EnumerationMapping art7p1Item1Model :=
  art7p1Item1Model.mapSingleExplicit "进行教育教学活动，开展教育教学改革和实验" [.art7p1Item1Teaching]

@[norm_projection] def art7p1Item1Projection : LegalModel.EnumerationProjection art7p1Item1Model :=
  art7p1Item1Mapping.statement .right "教师"

@[legal_model] def art7p1Item2Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 7 "1.2"
    "（二）从事科学研究、学术交流，参加专业的学术团体，在学术活动中充分发表意见；").literalModel
    "教师享有从事科学研究、学术交流、参加专业学术团体并在学术活动中充分发表意见的权利。"
    "仅核对第 7 条第 1 款第 2 项。"
    [.art7p1Item2Research]

@[legal_model] def art7p1Item2Mapping : LegalModel.EnumerationMapping art7p1Item2Model :=
  art7p1Item2Model.mapSingleExplicit "从事科学研究、学术交流，参加专业的学术团体，在学术活动中充分发表意见" [.art7p1Item2Research]

@[norm_projection] def art7p1Item2Projection : LegalModel.EnumerationProjection art7p1Item2Model :=
  art7p1Item2Mapping.statement .right "教师"

@[legal_model] def art7p1Item3Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 7 "1.3"
    "（三）指导学生的学习和发展，评定学生的品行和学业成绩；").literalModel
    "教师享有指导学生学习和发展、评定学生品行和学业成绩的权利。"
    "仅核对第 7 条第 1 款第 3 项。"
    [.art7p1Item3StudentGuidance]

@[legal_model] def art7p1Item3Mapping : LegalModel.EnumerationMapping art7p1Item3Model :=
  art7p1Item3Model.mapSingleExplicit "指导学生的学习和发展，评定学生的品行和学业成绩" [.art7p1Item3StudentGuidance]

@[norm_projection] def art7p1Item3Projection : LegalModel.EnumerationProjection art7p1Item3Model :=
  art7p1Item3Mapping.statement .right "教师"

@[legal_model] def art7p1Item4Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 7 "1.4"
    "（四）按时获取工资报酬，享受国家规定的福利待遇以及寒暑假期的带薪休假；").literalModel
    "教师享有按时获取工资报酬、享受国家规定福利待遇及寒暑假带薪休假的权利。"
    "仅核对第 7 条第 1 款第 4 项。"
    [.art7p1Item4SalaryLeave]

@[legal_model] def art7p1Item4Mapping : LegalModel.EnumerationMapping art7p1Item4Model :=
  art7p1Item4Model.mapSingleExplicit "按时获取工资报酬，享受国家规定的福利待遇以及寒暑假期的带薪休假" [.art7p1Item4SalaryLeave]

@[norm_projection] def art7p1Item4Projection : LegalModel.EnumerationProjection art7p1Item4Model :=
  art7p1Item4Mapping.statement .right "教师"
    (proceduralTiming := some "按时")

@[legal_model] def art7p1Item5Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 7 "1.5"
    "（五）对学校教育教学、管理工作和教育行政部门的工作提出意见和建议，通过教职工代表大会或者其他形式，参与学校的民主管理；").literalModel
    "教师享有提出意见建议并通过教职工代表大会或其他形式参与学校民主管理的权利。"
    "仅核对第 7 条第 1 款第 5 项。"
    [.art7p1Item5DemocraticMgmt]

@[legal_model] def art7p1Item5Mapping : LegalModel.EnumerationMapping art7p1Item5Model :=
  art7p1Item5Model.mapSingleExplicit
    "对学校教育教学、管理工作和教育行政部门的工作提出意见和建议，通过教职工代表大会或者其他形式，参与学校的民主管理"
    [.art7p1Item5DemocraticMgmt]

@[norm_projection] def art7p1Item5Projection : LegalModel.EnumerationProjection art7p1Item5Model :=
  art7p1Item5Mapping.statement .right "教师"

@[legal_model] def art7p1Item6Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 7 "1.6"
    "（六）参加进修或者其他方式的培训。").literalModel
    "教师享有参加进修或者其他方式培训的权利。"
    "仅核对第 7 条第 1 款第 6 项。"
    [.art7p1Item6Training]

@[legal_model] def art7p1Item6Mapping : LegalModel.EnumerationMapping art7p1Item6Model :=
  art7p1Item6Model.mapSingleExplicit "参加进修或者其他方式的培训" [.art7p1Item6Training]

@[norm_projection] def art7p1Item6Projection : LegalModel.EnumerationProjection art7p1Item6Model :=
  art7p1Item6Mapping.statement .right "教师"

-- 第 11 条（全两款及 6 项；上游抽取未覆盖第 1 款导语，本地仍完整映射）
@[legal_model] def art11p1IntroModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1"
    "取得教师资格应当具备的相应学历是：").literalModel
    "第 11 条第 1 款导语引出各类教师资格应当具备的相应学历要求。"
    "仅核对第 11 条第 1 款导语。"
    [.art11p1Intro]

@[legal_model] def art11p1IntroMapping : LegalModel.EnumerationMapping art11p1IntroModel :=
  art11p1IntroModel.mapSingleExplicit "取得教师资格应当具备的相应学历是" [.art11p1Intro]

@[legal_model] def art11p1Item1Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1.1"
    "（一）取得幼儿园教师资格，应当具备幼儿师范学校毕业及其以上学历；").literalModel
    "取得幼儿园教师资格应当具备幼儿师范学校毕业及其以上学历。"
    "仅核对第 11 条第 1 款第 1 项。"
    [.art11p1Item1Kindergarten]

@[legal_model] def art11p1Item1Mapping : LegalModel.EnumerationMapping art11p1Item1Model :=
  art11p1Item1Model.mapSingleExplicit "取得幼儿园教师资格，应当具备幼儿师范学校毕业及其以上学历" [.art11p1Item1Kindergarten]

@[norm_projection] def art11p1Item1Projection : LegalModel.EnumerationProjection art11p1Item1Model :=
  art11p1Item1Mapping.statement .duty "取得教师资格的公民"
    (decode := art11p1Item1Mapping.decodeExact "应当具备幼儿师范学校毕业及其以上学历"
      "取得幼儿园教师资格，应当具备幼儿师范学校毕业及其以上学历")
    (prerequisites := ["取得幼儿园教师资格"])

@[legal_model] def art11p1Item2Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1.2"
    "（二）取得小学教师资格，应当具备中等师范学校毕业及其以上学历；").literalModel
    "取得小学教师资格应当具备中等师范学校毕业及其以上学历。"
    "仅核对第 11 条第 1 款第 2 项。"
    [.art11p1Item2Primary]

@[legal_model] def art11p1Item2Mapping : LegalModel.EnumerationMapping art11p1Item2Model :=
  art11p1Item2Model.mapSingleExplicit "取得小学教师资格，应当具备中等师范学校毕业及其以上学历" [.art11p1Item2Primary]

@[norm_projection] def art11p1Item2Projection : LegalModel.EnumerationProjection art11p1Item2Model :=
  art11p1Item2Mapping.statement .duty "取得教师资格的公民"
    (decode := art11p1Item2Mapping.decodeExact "应当具备中等师范学校毕业及其以上学历"
      "取得小学教师资格，应当具备中等师范学校毕业及其以上学历")
    (prerequisites := ["取得小学教师资格"])

@[legal_model] def art11p1Item3Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1.3"
    "（三）取得初级中学教师、初级职业学校文化、专业课教师资格，应当具备高等师范专科学校或者其他大学专科毕业及其以上学历；").literalModel
    "取得初级中学及初级职业学校文化、专业课教师资格应当具备专科毕业及其以上学历。"
    "仅核对第 11 条第 1 款第 3 项。"
    [.art11p1Item3JuniorHigh]

@[legal_model] def art11p1Item3Mapping : LegalModel.EnumerationMapping art11p1Item3Model :=
  art11p1Item3Model.mapSingleExplicit
    "取得初级中学教师、初级职业学校文化、专业课教师资格，应当具备高等师范专科学校或者其他大学专科毕业及其以上学历"
    [.art11p1Item3JuniorHigh]

@[norm_projection] def art11p1Item3Projection : LegalModel.EnumerationProjection art11p1Item3Model :=
  art11p1Item3Mapping.statement .duty "取得教师资格的公民"
    (decode := art11p1Item3Mapping.decodeExact
      "应当具备高等师范专科学校或者其他大学专科毕业及其以上学历"
      "取得初级中学教师、初级职业学校文化、专业课教师资格，应当具备高等师范专科学校或者其他大学专科毕业及其以上学历")
    (prerequisites := ["取得初级中学教师、初级职业学校文化、专业课教师资格"])

@[legal_model] def art11p1Item4Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1.4"
    "（四）取得高级中学教师资格和中等专业学校、技工学校、职业高中文化课、专业课教师资格，应当具备高等师范院校本科或者其他大学本科毕业及其以上学历；").literalModel
    "取得高级中学及中等专业、技工、职业高中文化课与专业课教师资格应当具备本科毕业及其以上学历。"
    "仅核对第 11 条第 1 款第 4 项前句。"
    [.art11p1Item4SeniorHigh]

@[legal_model] def art11p1Item4Mapping : LegalModel.EnumerationMapping art11p1Item4Model :=
  art11p1Item4Model.mapSingleExplicit
    "取得高级中学教师资格和中等专业学校、技工学校、职业高中文化课、专业课教师资格，应当具备高等师范院校本科或者其他大学本科毕业及其以上学历"
    [.art11p1Item4SeniorHigh]

@[norm_projection] def art11p1Item4Projection : LegalModel.EnumerationProjection art11p1Item4Model :=
  art11p1Item4Mapping.statement .duty "取得教师资格的公民"
    (decode := art11p1Item4Mapping.decodeExact
      "应当具备高等师范院校本科或者其他大学本科毕业及其以上学历"
      "取得高级中学教师资格和中等专业学校、技工学校、职业高中文化课、专业课教师资格，应当具备高等师范院校本科或者其他大学本科毕业及其以上学历")
    (prerequisites := ["取得高级中学教师资格和中等专业学校、技工学校、职业高中文化课、专业课教师资格"])

@[legal_model] def art11p1Item4RulesModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1"
    "取得中等专业学校、技工学校和职业高中学生实习指导教师资格应当具备的学历，由国务院教育行政部门规定；").literalModel
    "中等专业、技工学校和职业高中学生实习指导教师资格学历由国务院教育行政部门规定。"
    "仅核对第 11 条第 1 款第 4 项后句。"
    [.art11p1Item4PracticeRules]

@[legal_model] def art11p1Item4RulesMapping : LegalModel.EnumerationMapping art11p1Item4RulesModel :=
  art11p1Item4RulesModel.mapSingleExplicit
    "取得中等专业学校、技工学校和职业高中学生实习指导教师资格应当具备的学历，由国务院教育行政部门规定"
    [.art11p1Item4PracticeRules]

@[norm_projection] def art11p1Item4RulesProjection :
    LegalModel.EnumerationProjection art11p1Item4RulesModel :=
  art11p1Item4RulesMapping.statement .authority "国务院教育行政部门"
    (decode := art11p1Item4RulesMapping.decodeExact
      "规定取得中等专业学校、技工学校和职业高中学生实习指导教师资格应当具备的学历"
      "取得中等专业学校、技工学校和职业高中学生实习指导教师资格应当具备的学历，由国务院教育行政部门规定")

@[legal_model] def art11p1Item5Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1.5"
    "（五）取得高等学校教师资格，应当具备研究生或者大学本科毕业学历；").literalModel
    "取得高等学校教师资格应当具备研究生或者大学本科毕业学历。"
    "仅核对第 11 条第 1 款第 5 项。"
    [.art11p1Item5HigherEd]

@[legal_model] def art11p1Item5Mapping : LegalModel.EnumerationMapping art11p1Item5Model :=
  art11p1Item5Model.mapSingleExplicit "取得高等学校教师资格，应当具备研究生或者大学本科毕业学历" [.art11p1Item5HigherEd]

@[norm_projection] def art11p1Item5Projection : LegalModel.EnumerationProjection art11p1Item5Model :=
  art11p1Item5Mapping.statement .duty "取得教师资格的公民"
    (decode := art11p1Item5Mapping.decodeExact "应当具备研究生或者大学本科毕业学历"
      "取得高等学校教师资格，应当具备研究生或者大学本科毕业学历")
    (prerequisites := ["取得高等学校教师资格"])

@[legal_model] def art11p1Item6Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "1.6"
    "（六）取得成人教育教师资格，应当按照成人教育的层次、类别，分别具备高等、中等学校毕业及其以上学历。").literalModel
    "取得成人教育教师资格应当按成人教育层次类别具备相应高等或中等学校毕业及以上学历。"
    "仅核对第 11 条第 1 款第 6 项。"
    [.art11p1Item6AdultEd]

@[legal_model] def art11p1Item6Mapping : LegalModel.EnumerationMapping art11p1Item6Model :=
  art11p1Item6Model.mapSingleExplicit
    "取得成人教育教师资格，应当按照成人教育的层次、类别，分别具备高等、中等学校毕业及其以上学历"
    [.art11p1Item6AdultEd]

@[norm_projection] def art11p1Item6Projection : LegalModel.EnumerationProjection art11p1Item6Model :=
  art11p1Item6Mapping.statement .duty "取得教师资格的公民"
    (decode := art11p1Item6Mapping.decodeExact
      "应当按照成人教育的层次、类别，分别具备高等、中等学校毕业及其以上学历"
      "取得成人教育教师资格，应当按照成人教育的层次、类别，分别具备高等、中等学校毕业及其以上学历")
    (prerequisites := ["取得成人教育教师资格"])

@[legal_model] def art11p2ExamModel : LegalModel (List RightsDutiesNormClause) :=
  examRequired.reading.source.literalModel
    "不具备本法规定学历的公民申请获取教师资格必须通过国家教师资格考试。"
    "仅核对第 11 条第 2 款第一句。"
    [.art11p2ExamDuty]

@[legal_model] def art11p2ExamMapping : LegalModel.EnumerationMapping art11p2ExamModel :=
  art11p2ExamModel.mapSingleExplicit "不具备本法规定的教师资格学历的公民，申请获取教师资格，必须通过国家教师资格考试" [.art11p2ExamDuty]

@[norm_projection] def art11p2ExamProjection : LegalModel.EnumerationProjection art11p2ExamModel :=
  art11p2ExamMapping.statement .duty "不具备本法规定的教师资格学历的公民"
    (decode := art11p2ExamMapping.decodeExact "必须通过国家教师资格考试"
      "不具备本法规定的教师资格学历的公民，申请获取教师资格，必须通过国家教师资格考试")
    (prerequisites := ["申请获取教师资格"])

@[legal_model] def art11p2SystemModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 11 "2"
    "国家教师资格考试制度由国务院规定。").literalModel
    "国家教师资格考试制度由国务院规定。"
    "仅核对第 11 条第 2 款第二句。"
    [.art11p2ExamSystem]

@[legal_model] def art11p2SystemMapping : LegalModel.EnumerationMapping art11p2SystemModel :=
  art11p2SystemModel.mapSingleExplicit "国家教师资格考试制度由国务院规定" [.art11p2ExamSystem]

@[norm_projection] def art11p2SystemProjection : LegalModel.EnumerationProjection art11p2SystemModel :=
  art11p2SystemMapping.statement .authority "国务院"
    (decode := art11p2SystemMapping.decodeExact "规定国家教师资格考试制度"
      "国家教师资格考试制度由国务院规定")

-- 第 13 条（全三款）
@[legal_model] def art13p1PrimaryModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 13 "1"
    "中小学教师资格由县级以上地方人民政府教育行政部门认定。").literalModel
    "中小学教师资格由县级以上地方人民政府教育行政部门认定。"
    "仅核对第 13 条第 1 款第一句。"
    [.art13p1PrimarySecondary]

@[legal_model] def art13p1PrimaryMapping : LegalModel.EnumerationMapping art13p1PrimaryModel :=
  art13p1PrimaryModel.mapSingleExplicit
    "中小学教师资格由县级以上地方人民政府教育行政部门认定"
    [.art13p1PrimarySecondary]

@[norm_projection] def art13p1PrimaryProjection : LegalModel.EnumerationProjection art13p1PrimaryModel :=
  art13p1PrimaryMapping.statement .authority "县级以上地方人民政府教育行政部门"
    (decode := art13p1PrimaryMapping.decodeExact "认定中小学教师资格"
      "中小学教师资格由县级以上地方人民政府教育行政部门认定")
    (territorialScope := some "中小学教师资格")

@[legal_model] def art13p1VocationalModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 13 "1"
    "中等专业学校、技工学校的教师资格由县级以上地方人民政府教育行政部门组织有关主管部门认定。").literalModel
    "中等专业学校和技工学校教师资格由县级以上地方人民政府教育行政部门组织有关主管部门认定。"
    "仅核对第 13 条第 1 款第二句。"
    [.art13p1Vocational]

@[legal_model] def art13p1VocationalMapping : LegalModel.EnumerationMapping art13p1VocationalModel :=
  art13p1VocationalModel.mapSingleExplicit
    "中等专业学校、技工学校的教师资格由县级以上地方人民政府教育行政部门组织有关主管部门认定"
    [.art13p1Vocational]

@[norm_projection] def art13p1VocationalProjection :
    LegalModel.EnumerationProjection art13p1VocationalModel :=
  art13p1VocationalMapping.statement .authority "县级以上地方人民政府教育行政部门"
    (decode := art13p1VocationalMapping.decodeExact "组织有关主管部门认定中等专业学校、技工学校的教师资格"
      "中等专业学校、技工学校的教师资格由县级以上地方人民政府教育行政部门组织有关主管部门认定")
    (territorialScope := some "中等专业学校、技工学校的教师资格")

@[legal_model] def art13p1HigherEdModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 13 "1"
    "普通高等学校的教师资格由国务院或者省、自治区、直辖市教育行政部门或者由其委托的学校认定。").literalModel
    "普通高等学校教师资格由国务院或省级教育行政部门或其委托的学校认定。"
    "仅核对第 13 条第 1 款第三句。"
    [.art13p1HigherEd]

@[legal_model] def art13p1HigherEdMapping : LegalModel.EnumerationMapping art13p1HigherEdModel :=
  art13p1HigherEdModel.mapSingleExplicit
    "普通高等学校的教师资格由国务院或者省、自治区、直辖市教育行政部门或者由其委托的学校认定"
    [.art13p1HigherEd]

@[norm_projection] def art13p1HigherEdProjection :
    LegalModel.EnumerationProjection art13p1HigherEdModel :=
  art13p1HigherEdMapping.statement .authority "国务院或者省、自治区、直辖市教育行政部门或者由其委托的学校"
    (decode := art13p1HigherEdMapping.decodeExact "认定普通高等学校的教师资格"
      "普通高等学校的教师资格由国务院或者省、自治区、直辖市教育行政部门或者由其委托的学校认定")
    (territorialScope := some "普通高等学校的教师资格")

/-- 独立锚定第 13 条第 1 款同一县级以上地方教育行政部门下中小学直接认定与中专、技工学校组织有关主管部门认定的逐条解码结果，
确保仅互换 `art13p1PrimarySecondary` 与 `art13p1Vocational` 时在映射与解码处均被拒绝；高校认定分支保持原样。 -/
theorem art13p1_accreditation_decode_pinned :
    art13p1PrimaryProjection.decode "认定中小学教师资格" =
      some [.art13p1PrimarySecondary] ∧
    art13p1VocationalProjection.decode "组织有关主管部门认定中等专业学校、技工学校的教师资格" =
      some [.art13p1Vocational] ∧
    art13p1HigherEdProjection.decode "认定普通高等学校的教师资格" =
      some [.art13p1HigherEd] ∧
    art13p1PrimaryProjection.decode "组织有关主管部门认定中等专业学校、技工学校的教师资格" = none ∧
    art13p1VocationalProjection.decode "认定中小学教师资格" = none := by
  simp [art13p1PrimaryProjection, art13p1VocationalProjection, art13p1HigherEdProjection,
    art13p1PrimaryMapping, art13p1VocationalMapping, art13p1HigherEdMapping,
    art13p1HigherEdModel, LegalModel.literal, LawSource.SourceText.literalModel,
    LegalModel.EnumerationMapping.statement, LegalModel.EnumerationProjection.statement,
    LegalModel.EnumerationMapping.decodeExact, LegalModel.EnumerationMapping.decode,
    LegalModel.mapSingleExplicit, LegalModel.EnumerationMapping.singleExplicit, guard]

@[legal_model] def art13p2Model : LegalModel (List RightsDutiesNormClause) :=
  recognition.reading.source.literalModel
    "具备学历或考试合格的公民要求认定时，有关部门应当依法定条件予以认定。"
    "仅核对第 13 条第 2 款。"
    [.art13p2RecognitionDuty]

@[legal_model] def art13p2Mapping : LegalModel.EnumerationMapping art13p2Model :=
  art13p2Model.mapSingleExplicit
    "具备本法规定的学历或者经国家教师资格考试合格的公民，要求有关部门认定其教师资格的，有关部门应当依照本法规定的条件予以认定"
    [.art13p2RecognitionDuty]

@[norm_projection] def art13p2Projection : LegalModel.EnumerationProjection art13p2Model :=
  art13p2Mapping.statement .duty "有关部门"
    (decode := art13p2Mapping.decodeExact "依照本法规定的条件予以认定教师资格"
      "具备本法规定的学历或者经国家教师资格考试合格的公民，要求有关部门认定其教师资格的，有关部门应当依照本法规定的条件予以认定")
    (prerequisites := ["具备本法规定的学历或者经国家教师资格考试合格的公民要求有关部门认定其教师资格"])

@[legal_model] def art13p3Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 13 "3"
    "取得教师资格的人员首次任教时，应当有试用期。").literalModel
    "取得教师资格的人员首次任教时应当有试用期。"
    "仅核对第 13 条第 3 款。"
    [.art13p3Probation]

@[legal_model] def art13p3Mapping : LegalModel.EnumerationMapping art13p3Model :=
  art13p3Model.mapSingleExplicit "取得教师资格的人员首次任教时，应当有试用期" [.art13p3Probation]

@[norm_projection] def art13p3Projection : LegalModel.EnumerationProjection art13p3Model :=
  art13p3Mapping.statement .duty "取得教师资格的人员"
    (decode := art13p3Mapping.decodeExact "首次任教时应当有试用期"
      "取得教师资格的人员首次任教时，应当有试用期")
    (prerequisites := ["首次任教"])
    (proceduralTiming := some "首次任教时")

-- 第 25 条（全一款）
@[legal_model] def art25p1SalaryModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 25 "1"
    "教师的平均工资水平应当不低于或者高于国家公务员的平均工资水平，并逐步提高。").literalModel
    "教师平均工资水平应当不低于或者高于国家公务员平均工资水平并逐步提高。"
    "仅核对第 25 条第 1 款第一句。"
    [.art25p1AverageSalary]

@[legal_model] def art25p1SalaryMapping : LegalModel.EnumerationMapping art25p1SalaryModel :=
  art25p1SalaryModel.mapSingleExplicit "教师的平均工资水平应当不低于或者高于国家公务员的平均工资水平，并逐步提高" [.art25p1AverageSalary]

@[norm_projection] def art25p1SalaryProjection : LegalModel.EnumerationProjection art25p1SalaryModel :=
  art25p1SalaryMapping.statement .duty "国家"
    (decode := art25p1SalaryMapping.decodeExact
      "保障教师的平均工资水平不低于或者高于国家公务员的平均工资水平，并逐步提高"
      "教师的平均工资水平应当不低于或者高于国家公务员的平均工资水平，并逐步提高")

@[legal_model] def art25p1PromotionModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 25 "1"
    "建立正常晋级增薪制度，具体办法由国务院规定。").literalModel
    "建立正常晋级增薪制度，具体办法由国务院规定。"
    "仅核对第 25 条第 1 款第二句。"
    [.art25p1PromotionSystem]

@[legal_model] def art25p1PromotionMapping : LegalModel.EnumerationMapping art25p1PromotionModel :=
  art25p1PromotionModel.mapSingleExplicit "建立正常晋级增薪制度，具体办法由国务院规定" [.art25p1PromotionSystem]

@[norm_projection] def art25p1PromotionProjection :
    LegalModel.EnumerationProjection art25p1PromotionModel :=
  art25p1PromotionMapping.statement .duty "国家"
    (decode := art25p1PromotionMapping.decodeExact "建立正常晋级增薪制度"
      "建立正常晋级增薪制度，具体办法由国务院规定")

-- 第 37 条（全两款；上游抽取截断第 1 款三项正文，本地由 `listedTerms` 完整映射三项）
@[legal_model] def art37p1IntroModel : LegalModel (List RightsDutiesNormClause) :=
  grounds.reading.source.literalModel
    "教师有第 37 条第 1 款所列情形之一的，由所在学校、其他教育机构或者教育行政部门给予行政处分或者解聘。"
    "仅核对第 37 条第 1 款统领句。"
    [.art37p1DisciplineIntro]

@[legal_model] def art37p1IntroMapping : LegalModel.EnumerationMapping art37p1IntroModel :=
  art37p1IntroModel.mapSingleExplicit "教师有下列情形之一的，由所在学校、其他教育机构或者教育行政部门给予行政处分或者解聘" [.art37p1DisciplineIntro]

@[norm_projection] def art37p1IntroProjection : LegalModel.EnumerationProjection art37p1IntroModel :=
  art37p1IntroMapping.statement .penalty "教师"
    (decode := art37p1IntroMapping.decodeExact
      "由所在学校、其他教育机构或者教育行政部门给予行政处分或者解聘"
      "教师有下列情形之一的，由所在学校、其他教育机构或者教育行政部门给予行政处分或者解聘")
    (prerequisites := [
      "故意不完成教育教学任务给教育教学工作造成损失的",
      "体罚学生，经教育不改的",
      "品行不良、侮辱学生，影响恶劣的"])

@[legal_model] def art37p1Item1Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 37 "1.1"
    "（一）故意不完成教育教学任务给教育教学工作造成损失的；").literalModel
    "第 37 条第 1 款第 1 项处分或解聘事由：故意不完成教育教学任务给教育教学工作造成损失。"
    "仅核对第 37 条第 1 款第 1 项上游抽取截断原文。"
    [.art37p1Item1TaskLoss]

@[legal_model] def art37p1Item1Mapping : LegalModel.EnumerationMapping art37p1Item1Model :=
  art37p1Item1Model.mapSingleExplicit "故意不完成教育教学任务给教育教学工作造成损失的" [.art37p1Item1TaskLoss]

@[legal_model] def art37p1Item2Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 37 "1.2"
    "（二）体罚学生，经教育不改的；").literalModel
    "第 37 条第 1 款第 2 项处分或解聘事由：体罚学生，经教育不改。"
    "仅核对第 37 条第 1 款第 2 项上游抽取截断原文。"
    [.art37p1Item2CorporalPunishment]

@[legal_model] def art37p1Item2Mapping : LegalModel.EnumerationMapping art37p1Item2Model :=
  art37p1Item2Model.mapSingleExplicit "体罚学生，经教育不改的" [.art37p1Item2CorporalPunishment]

@[legal_model] def art37p1Item3Model : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 37 "1.3"
    "（三）品行不良、侮辱学生，影响恶劣的。").literalModel
    "第 37 条第 1 款第 3 项处分或解聘事由：品行不良、侮辱学生，影响恶劣。"
    "仅核对第 37 条第 1 款第 3 项上游抽取截断原文。"
    [.art37p1Item3AdverseConduct]

@[legal_model] def art37p1Item3Mapping : LegalModel.EnumerationMapping art37p1Item3Model :=
  art37p1Item3Model.mapSingleExplicit "品行不良、侮辱学生，影响恶劣的" [.art37p1Item3AdverseConduct]

@[legal_model] def art37p2Model : LegalModel (List RightsDutiesNormClause) :=
  criminal.reading.source.literalModel
    "教师有第 37 条第 1 款第 2、3 项情形之一且情节严重构成犯罪的，依法追究刑事责任。"
    "仅核对第 37 条第 2 款。"
    [.art37p2CriminalLiability]

@[legal_model] def art37p2Mapping : LegalModel.EnumerationMapping art37p2Model :=
  art37p2Model.mapSingleExplicit "教师有前款第（二）项、第（三）项所列情形之一，情节严重，构成犯罪的，依法追究刑事责任" [.art37p2CriminalLiability]

@[norm_projection] def art37p2Projection : LegalModel.EnumerationProjection art37p2Model :=
  art37p2Mapping.statement .penalty "教师"
    (decode := art37p2Mapping.decodeExact "依法追究刑事责任"
      "教师有前款第（二）项、第（三）项所列情形之一，情节严重，构成犯罪的，依法追究刑事责任")
    (prerequisites := ["有前款第（二）项、第（三）项所列情形之一", "情节严重", "构成犯罪"])

-- 第 38 条（全两款；上游抽取截断第 2 款前半条件句，本地仍完整映射）
@[legal_model] def art38p1Model : LegalModel (List RightsDutiesNormClause) :=
  correction.reading.source.literalModel
    "地方人民政府对违反本法规定拖欠工资或侵犯教师其他合法权益的应当责令限期改正。"
    "仅核对第 38 条第 1 款。"
    [.art38p1LocalGovOrder]

@[legal_model] def art38p1Mapping : LegalModel.EnumerationMapping art38p1Model :=
  art38p1Model.mapSingleExplicit "地方人民政府对违反本法规定，拖欠教师工资或者侵犯教师其他合法权益的，应当责令其限期改正" [.art38p1LocalGovOrder]

@[norm_projection] def art38p1Projection : LegalModel.EnumerationProjection art38p1Model :=
  art38p1Mapping.statement .duty "地方人民政府"
    (decode := art38p1Mapping.decodeExact "责令其限期改正"
      "地方人民政府对违反本法规定，拖欠教师工资或者侵犯教师其他合法权益的，应当责令其限期改正")
    (prerequisites := ["违反本法规定，拖欠教师工资或者侵犯教师其他合法权益"])
    (proceduralTiming := some "限期")

@[legal_model] def art38p2PremiseModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 38 "2"
    "违反国家财政制度、财务制度，挪用国家财政用于教育的经费，严重妨碍教育教学工作，拖欠教师工资，损害教师合法权益的，").literalModel
    "第 38 条第 2 款挪用教育经费并拖欠工资损害教师合法权益的前提条件。"
    "仅核对第 38 条第 2 款上游抽取截断的条件分句。"
    [.art38p2MisappropriationPremise]

@[legal_model] def art38p2PremiseMapping : LegalModel.EnumerationMapping art38p2PremiseModel :=
  art38p2PremiseModel.mapSingleExplicit
    "违反国家财政制度、财务制度，挪用国家财政用于教育的经费，严重妨碍教育教学工作，拖欠教师工资，损害教师合法权益的"
    [.art38p2MisappropriationPremise]

@[legal_model] def art38p2OrderModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 38 "2"
    "由上级机关责令限期归还被挪用的经费，并对直接责任人员给予行政处分").literalModel
    "上级机关责令限期归还被挪用经费并对直接责任人员给予行政处分。"
    "仅核对第 38 条第 2 款行政处理分句。"
    [.art38p2SuperiorOrder]

@[legal_model] def art38p2OrderMapping : LegalModel.EnumerationMapping art38p2OrderModel :=
  art38p2OrderModel.mapSingleExplicit "由上级机关责令限期归还被挪用的经费，并对直接责任人员给予行政处分" [.art38p2SuperiorOrder]

@[norm_projection] def art38p2OrderProjection : LegalModel.EnumerationProjection art38p2OrderModel :=
  art38p2OrderMapping.statement .penalty "上级机关"
    (decode := art38p2OrderMapping.decodeExact "责令限期归还被挪用的经费，并对直接责任人员给予行政处分"
      "由上级机关责令限期归还被挪用的经费，并对直接责任人员给予行政处分")
    (prerequisites := ["违反国家财政制度、财务制度，挪用国家财政用于教育的经费，严重妨碍教育教学工作，拖欠教师工资，损害教师合法权益"])
    (proceduralTiming := some "限期")

@[legal_model] def art38p2CriminalModel : LegalModel (List RightsDutiesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_020", "2009-08-27"⟩ 38 "2"
    "情节严重，构成犯罪的，依法追究刑事责任。").literalModel
    "挪用教育经费情节严重构成犯罪的，依法追究刑事责任。"
    "仅核对第 38 条第 2 款刑事责任分句。"
    [.art38p2CriminalLiability]

@[legal_model] def art38p2CriminalMapping : LegalModel.EnumerationMapping art38p2CriminalModel :=
  art38p2CriminalModel.mapSingleExplicit "情节严重，构成犯罪的，依法追究刑事责任" [.art38p2CriminalLiability]

@[norm_projection] def art38p2CriminalProjection :
    LegalModel.EnumerationProjection art38p2CriminalModel :=
  art38p2CriminalMapping.statement .penalty "直接责任人员"
    (decode := art38p2CriminalMapping.decodeExact "依法追究刑事责任"
      "情节严重，构成犯罪的，依法追究刑事责任")
    (prerequisites := ["情节严重", "构成犯罪"])

end CnLaw.Semantics.Teachers.RightsDuties
