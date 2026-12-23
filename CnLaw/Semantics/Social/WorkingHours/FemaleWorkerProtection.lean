import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.LaborContract.BreastfeedingProtection
import CnLaw.Semantics.Social.LaborContract.MaternityLeave

/-!
# 女职工岗位、排班限制与生育产假下限

《中华人民共和国劳动法》（2018-12-29 修正施行）第 59 至 63 条。
限已确认适用本法的用人单位及女职工。按同一时点核对一份拟安排的劳动及实际安排。
《女职工劳动保护特别规定》（国务院令第 619 号，2012-04-28 施行）第 7、9 条
仅在两法均适用时，调用已有专题对照生育产假天数和哺乳期排班限制。
-/

namespace CnLaw.Semantics.Social.WorkingHours.FemaleWorkerProtection

open CnLaw CnLaw.Organization

/-- 同一份安排可含多种作业。逐项核实是否包含该种劳动。三项“其他禁忌”各有适用范围。 -/
@[legal_model] structure Tasks where
  undergroundMine : FactStatus
  gradeIV : FactStatus
  otherGeneral : FactStatus
  atHeight : FactStatus
  lowTemperature : FactStatus
  coldWater : FactStatus
  gradeIII : FactStatus
  otherPregnancy : FactStatus
  otherNursing : FactStatus

@[legal_model] def general : LegalModel (Tasks → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 59 "1"
       "禁止安排女职工从事矿山井下、国家规定的第四级体力劳动强度的劳动和其他禁忌从事的劳动。"
     methods := [.literal]
     conclusion := "三类劳动分别受禁。任一成立即可确定该份安排受限，无需查明生理阶段。"
     scopeNote := "只核适用于女职工的一般禁令。特定期间的其他禁忌分开核实。"
     externalFacts := ["按适用标准分别核实矿山井下、第四级体力劳动强度及其他禁忌劳动。"] },
   fun t => t.undergroundMine.or (t.gradeIV.or t.otherGeneral)⟩

theorem general_iff (t : Tasks) :
    (general.expected t = .established ↔ t.undergroundMine = .established ∨
      t.gradeIV = .established ∨ t.otherGeneral = .established) ∧
    (general.expected t = .negated ↔ t.undergroundMine = .negated ∧
      t.gradeIV = .negated ∧ t.otherGeneral = .negated) := by
  simp only [general, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, and_self]

/-- 经期与孕期取同一时点的互斥状态。哺乳事实另查。 -/
@[legal_model, legal_non_action] inductive Stage where
  | neither
  | menstruating
  | pregnant (months : Option Nat)
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "同一时点确认既不在经期也不在孕期"] Stage.neither
attribute [legal_auxiliary "已核实处于经期"] Stage.menstruating
attribute [legal_auxiliary "已核实怀孕，已满月数可以待核"] Stage.pregnant
attribute [legal_auxiliary "经期和孕期事实尚未查明"] Stage.unknown

@[legal_model] def menstrual : LegalModel (Stage → Tasks → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 60 "1"
       "不得安排女职工在经期从事高处、低温、冷水作业和国家规定的第三级体力劳动强度的劳动。"
     methods := [.literal]
     conclusion := "经期内四类作业各自受限。四类均已排除时，无须查明经期即可排除本条禁令。"
     scopeNote := "只审本条列出的作业。第四级另按第五十九条处理。"
     externalFacts := ["经期以及按适用标准核实的高处、低温、冷水作业和第三级体力劳动强度。"] },
   fun stage t =>
     let listed := t.atHeight.or (t.lowTemperature.or (t.coldWater.or t.gradeIII))
     match stage with
     | .menstruating => listed
     | .unknown => FactStatus.undetermined.and listed
     | _ => .negated⟩

theorem menstrual_iff (s : Stage) (t : Tasks) :
    (menstrual.expected s t = .established ↔ s = .menstruating ∧
      (t.atHeight = .established ∨ t.lowTemperature = .established ∨
       t.coldWater = .established ∨ t.gradeIII = .established)) ∧
    (menstrual.expected s t = .negated ↔
      (s ≠ .menstruating ∧ s ≠ .unknown) ∨
      (t.atHeight = .negated ∧ t.lowTemperature = .negated ∧
       t.coldWater = .negated ∧ t.gradeIII = .negated)) := by
  cases s <;> simp [menstrual, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 两个禁令的触发条件可以不同。schedule 同时约束延长工时和夜班，任一项均受禁。 -/
@[legal_model] structure Restrictions where
  tasks : FactStatus
  schedule : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def pregnancy : LegalModel (Stage → Tasks → Restrictions) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 61 "1"
       "不得安排女职工在怀孕期间从事国家规定的第三级体力劳动强度的劳动和孕期禁忌从事的劳动。对怀孕七个月以上的女职工，不得安排其延长工作时间和夜班劳动。"
     methods := [.literal]
     conclusion := "第三级或其他孕期禁忌劳动在整个孕期受限。七个月以上含本数，此时延长工时、夜班分别受禁。"
     scopeNote := "孕月待核不影响已确认怀孕时的岗位保护。未满七个月只排除本条第二句的限制。"
     externalFacts := ["怀孕事实、经核定的已满孕月数、第三级劳动及其他孕期禁忌作业。"] },
   fun s t =>
     let listed := t.gradeIII.or t.otherPregnancy
     match s with
     | .pregnant (some months) => ⟨listed, .ofBool (decide (7 ≤ months))⟩
     | .pregnant none => ⟨listed, .undetermined⟩
     | .unknown => ⟨FactStatus.undetermined.and listed, .undetermined⟩
     | _ => ⟨.negated, .negated⟩⟩

theorem pregnancy_iff (s : Stage) (t : Tasks) :
    let r := pregnancy.expected s t
    (r.tasks = .established ↔ (∃ m, s = .pregnant m) ∧
      (t.gradeIII = .established ∨ t.otherPregnancy = .established)) ∧
    (r.tasks = .negated ↔ (s = .neither ∨ s = .menstruating) ∨
      (t.gradeIII = .negated ∧ t.otherPregnancy = .negated)) ∧
    (r.schedule = .established ↔ ∃ m, s = .pregnant (some m) ∧ 7 ≤ m) ∧
    (r.schedule = .negated ↔ s = .neither ∨ s = .menstruating ∨
      ∃ m, s = .pregnant (some m) ∧ m < 7) := by
  cases s with
  | pregnant months =>
    cases months <;> simp [pregnancy, FactStatus.or_eq_established_iff,
      FactStatus.or_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff]
  | _ => simp [pregnancy, FactStatus.or_eq_negated_iff,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 仅在生育事实已核实的情形核对给予的产假总日数。 -/
@[legal_model] def leaveFloor : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 62 "1"
       "女职工生育享受不少于九十天的产假。"
     methods := [.literal]
     conclusion := "九十天满足本条下限。日数未核实时保留待核。"
     scopeNote := "本条下限不能代替特别规定或地方规定的具体产假天数。流产假另核。"
     externalFacts := ["已核实生育，核对用人单位给予的产假总日数。"] },
   fun days => match days with
     | some n => .ofBool (decide (90 ≤ n))
     | none => .undetermined⟩

theorem leave_iff (days : Option Nat) :
    (leaveFloor.expected days = .established ↔ ∃ n, days = some n ∧ 90 ≤ n) ∧
    (leaveFloor.expected days = .negated ↔ ∃ n, days = some n ∧ n < 90) ∧
    (leaveFloor.expected days = .undetermined ↔ days = none) := by
  cases days <;> simp [leaveFloor, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, FactStatus.ofBool_ne_undetermined]

/-- 特别规定第七条第一款下，任意正婴儿数的生育产假均满足劳动法下限。 -/
theorem special_leave_meets_floor (extra : Nat) (difficult : Bool) :
    ∃ n, MaternityLeave.totalDays (extra + 1) difficult = some n ∧
      98 ≤ n ∧ leaveFloor.expected (some n) = .established := by
  simp [MaternityLeave.totalDays, (leave_iff _).1]
  omega

/-- 以单胎非难产为例，能通过劳动法下限检查却未达特别规定基本天数的恰好是九十至九十七天。 -/
theorem singleton_gap_iff (n : Nat) :
    (leaveFloor.expected (some n) = .established ∧
      ∃ d, MaternityLeave.totalDays 1 false = some d ∧ n < d) ↔ 90 ≤ n ∧ n ≤ 97 := by
  simp [MaternityLeave.totalDays, (leave_iff _).1]
  omega

/-- ages 只列实际哺乳且月龄已经核实的婴儿。名单及全部月龄均核实才置 complete 为真。 -/
@[legal_model] def nursing : LegalModel (Bool → List Nat → Tasks → Restrictions) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 63 "1"
       "不得安排女职工在哺乳未满一周岁的婴儿期间从事国家规定的第三级体力劳动强度的劳动和哺乳期禁忌从事的其他劳动，不得安排其延长工作时间和夜班劳动。"
     methods := [.literal]
     conclusion := "至少哺乳一名未满周岁的婴儿即触发两项排班限制。岗位限制还要求第三级或其他哺乳期禁忌劳动。"
     scopeNote := "以满十二个月对应满一周岁。名单未核全且尚未找到未满周岁者时，保留待核。哺乳时间另核。"
     externalFacts := ["当前哺乳情况、婴儿已满月龄、记录完整性、第三级劳动和其他哺乳期禁忌作业。"] },
   fun complete ages t =>
     let found := FactStatus.any (ages.map fun age => .ofBool (decide (age < 12)))
     let covered := if complete then found else found.or .undetermined
     ⟨covered.and (t.gradeIII.or t.otherNursing), covered⟩⟩

theorem nursing_iff (complete : Bool) (ages : List Nat) (t : Tasks) :
    let r := nursing.expected complete ages t
    let covered := ∃ age ∈ ages, age < 12
    let outside := complete = true ∧ ∀ age ∈ ages, 12 ≤ age
    (r.schedule = .established ↔ covered) ∧ (r.schedule = .negated ↔ outside) ∧
    (r.tasks = .established ↔ covered ∧
      (t.gradeIII = .established ∨ t.otherNursing = .established)) ∧
    (r.tasks = .negated ↔ outside ∨
      (t.gradeIII = .negated ∧ t.otherNursing = .negated)) := by
  cases complete <;> simp [nursing, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, FactStatus.any_eq_established_iff,
    FactStatus.any_eq_negated_iff, FactStatus.ofBool_eq_established_iff, FactStatus.ofBool_eq_negated_iff]

/-- 一名婴儿且资料齐全时，本条排班限制与特别规定第九条的现有专题交叉核验。 -/
theorem single_infant_agreement (age : Nat) (t : Tasks) :
    let r := nursing.expected true [age] t
    let special := BreastfeedingProtection.assess (some true) (some [age]) none
    (r.schedule = .established ↔ special = .applies ⟨true, true, 1⟩) ∧
    (r.schedule = .negated ↔ special = .notApplicable) := by
  by_cases h : age < 12
  · simp [(nursing_iff true [age] t).1, (nursing_iff true [age] t).2.1,
      BreastfeedingProtection.one_infant_under_one age none h, h, Nat.not_le.mpr h]
  · simp [(nursing_iff true [age] t).1, (nursing_iff true [age] t).2.1,
      BreastfeedingProtection.one_infant_at_or_above_one age none (Nat.le_of_not_lt h),
      h, Nat.le_of_not_lt h]

/-- 同一份劳动安排是否确已实施，以及用人单位有无安排延长工时、夜班。 -/
@[legal_model] structure Arrangements where
  assigned : FactStatus
  extended : FactStatus
  night : FactStatus

/-- 分别报告三项违反。未安排某项只能排除该项违反。 -/
@[legal_model] structure Breaches where
  tasks : FactStatus
  extension : FactStatus
  night : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def review :
    LegalModel (Tasks → Stage → Bool → List Nat → Arrangements → Breaches) :=
  ⟨{ general.reading with
     methods := [.literal, .systematic]
     supporting := [
       ⟨menstrual.reading.source, .relatedProvision, "经期禁忌可独立限制岗位安排。"⟩,
       ⟨pregnancy.reading.source, .relatedProvision, "怀孕和怀孕满七个月分别触发岗位与排班保护。"⟩,
       ⟨nursing.reading.source, .relatedProvision, "哺乳期限制可与其他保护同时适用。"⟩]
     conclusion := "各项禁止分别适用。对受限劳动、延长工时和夜班分别核对有无相应安排。"
     scopeNote := "只核第五十九、六十、六十一、六十三条下的安排行为。部分安排时对已安排部分另行核对，不判定处罚。"
     externalFacts := ["同一劳动安排的作业种类、生理阶段、哺乳名单及月龄完整性、三项实际安排。"] },
   fun t s complete ages acts =>
     let p := pregnancy.expected s t
     let n := nursing.expected complete ages t
     let jobs := FactStatus.any [general.expected t, menstrual.expected s t, p.tasks, n.tasks]
     let shifts := p.schedule.or n.schedule
     ⟨jobs.and acts.assigned, shifts.and acts.extended, shifts.and acts.night⟩⟩

/-- 将全部三项输出还原到各条独立验证的禁令和相应安排，防止混用延时与夜班事实。 -/
theorem review_exact (t : Tasks) (s : Stage) (complete : Bool) (ages : List Nat) (a : Arrangements) :
    let p := pregnancy.expected s t
    let n := nursing.expected complete ages t
    let jobs := (general.expected t).or ((menstrual.expected s t).or (p.tasks.or n.tasks))
    let shifts := p.schedule.or n.schedule
    review.expected t s complete ages a =
      ⟨jobs.and a.assigned, shifts.and a.extended, shifts.and a.night⟩ := by
  simp [review, FactStatus.any, FactStatus.or_negated]

/-- 第三级劳动整个孕期均受限。只安排夜班时，六个月、七个月和孕月待核给出三种结果。 -/
theorem seventh_month :
    let t : Tasks := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .established, .negated, .negated⟩
    let a : Arrangements := ⟨.established, .negated, .established⟩
    review.expected t (.pregnant (some 6)) true [] a = ⟨.established, .negated, .negated⟩ ∧
    review.expected t (.pregnant (some 7)) true [] a = ⟨.established, .negated, .established⟩ ∧
    review.expected t (.pregnant none) true [] a = ⟨.established, .negated, .undetermined⟩ := by
  decide

/-- 已核一名未满周岁者即足以触发排班保护。只查到已满周岁者时还要看名单是否齐全。 -/
theorem nursing_records :
    let t : Tasks := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .undetermined⟩
    let a : Arrangements := ⟨.negated, .established, .negated⟩
    review.expected t .neither false [12, 11] a = ⟨.negated, .established, .negated⟩ ∧
    review.expected t .neither false [12] a = ⟨.negated, .undetermined, .negated⟩ ∧
    review.expected t .neither true [12] a = ⟨.negated, .negated, .negated⟩ := by
  decide

/-! ## 岗位、排班和产假条文的结构化核对

第 61、63 条各有两条同一主体的禁令，以各自的原文分句区分。
提取中的“其”已展开为受保护的女职工，须核实完整条件后才能还原原文。 -/

open CnLaw.LegalModel

/-- 只表示各条中的作业类型、适用期间和权利范围，不把整条引文当成单个词项。 -/
@[legal_model, legal_non_action] inductive ProtectionClause where
  | generalScope | undergroundMine | gradeIV | otherGeneral
  | menstruation | atHeight | lowTemperature | coldWater | gradeIII
  | pregnancy | otherPregnancy | seventhMonth | extendedHours | nightWork
  | birth | leavePeriod | maternityLeave | nursing | otherNursing | nursingSchedule
  deriving DecidableEq, Repr

@[legal_model] def generalClauses : LegalModel (List ProtectionClause) :=
  ⟨general.reading, [.generalScope, .undergroundMine, .gradeIV, .otherGeneral]⟩

@[legal_model] def generalTerms : EnumerationMapping generalClauses :=
  generalClauses.mapAtoms
    [("禁止安排女职工从事", .generalScope), ("矿山井下", .undergroundMine),
     ("国家规定的第四级体力劳动强度的劳动", .gradeIV), ("和其他禁忌从事的劳动", .otherGeneral)]

@[norm_projection] def generalProjection : EnumerationProjection generalClauses :=
  generalTerms.statement .prohibition "用人单位"
    (decode := fun text => do
      let [head, tail] := text.splitOn "、" | none
      let first ← generalTerms.decodeChain ["禁止安排女职工从事"] ("禁止" ++ head)
      let last ← generalTerms.decodeChain ["国家规定的第四级体力劳动强度的劳动"] tail
      return first ++ last)
    (variants := [(fun s => s.replace "第四级" "第三级", none),
                  (fun s => s.replace "和其他禁忌从事的劳动" "", none)])
    (wrongActors := ["女职工"])

@[legal_model] def menstrualClauses : LegalModel (List ProtectionClause) :=
  ⟨menstrual.reading, [.menstruation, .atHeight, .lowTemperature, .coldWater, .gradeIII]⟩

@[legal_model] def menstrualTerms : EnumerationMapping menstrualClauses :=
  menstrualClauses.mapAtoms
    [("不得安排女职工在经期从事", .menstruation), ("高处", .atHeight), ("低温", .lowTemperature),
     ("冷水作业", .coldWater), ("和国家规定的第三级体力劳动强度的劳动", .gradeIII)]

@[norm_projection] def menstrualProjection : EnumerationProjection menstrualClauses :=
  menstrualTerms.statement .prohibition "用人单位"
    (prerequisites := ["女职工在经期"])
    (decode := fun text => do
      let [head, middle, tail] := text.splitOn "、" | none
      let first ← menstrualTerms.decodeChain ["不得安排女职工在经期从事"] ("不得" ++ head)
      let second ← menstrualTerms.decode middle
      let last ← menstrualTerms.decodeChain ["冷水作业"] tail
      return first ++ second ++ last)
    (variants := [(fun s => s.replace "低温、" "", none),
                  (fun s => s.replace "冷水作业" "高温作业", none)])
    (wrongActors := ["女职工"])

@[legal_model] def pregnancyTasks : LegalModel (List ProtectionClause) :=
  ⟨{ pregnancy.reading with
     source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 61 "1"
       "不得安排女职工在怀孕期间从事国家规定的第三级体力劳动强度的劳动和孕期禁忌从事的劳动。"
     scopeNote := "第六十一条第一句，整个孕期的岗位禁令。" },
   [.pregnancy, .gradeIII, .otherPregnancy]⟩

@[legal_model] def pregnancyTaskTerms : EnumerationMapping pregnancyTasks :=
  pregnancyTasks.mapAtoms
    [("不得安排女职工在怀孕期间从事", .pregnancy), ("国家规定的第三级体力劳动强度的劳动", .gradeIII),
     ("和孕期禁忌从事的劳动", .otherPregnancy)]

@[norm_projection] def pregnancyTaskProjection : EnumerationProjection pregnancyTasks :=
  pregnancyTaskTerms.statement .prohibition "用人单位"
    (prerequisites := ["女职工怀孕期间"])
    (decode := fun text => pregnancyTaskTerms.decodeChain
      ["不得安排女职工在怀孕期间从事", "国家规定的第三级体力劳动强度的劳动"] ("不得" ++ text))
    (variants := [(fun s => s.replace "怀孕期间" "怀孕七个月以上", none)])
    (wrongActors := ["女职工"])

@[legal_model] def pregnancyShifts : LegalModel (List ProtectionClause) :=
  ⟨{ pregnancy.reading with
     source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 61 "1"
       "对怀孕七个月以上的女职工，不得安排其延长工作时间和夜班劳动。"
     scopeNote := "第六十一条第二句，单独核对孕月条件及两项排班限制。" },
   [.seventhMonth, .extendedHours, .nightWork]⟩

@[legal_model] def pregnancyShiftTerms : EnumerationMapping pregnancyShifts :=
  pregnancyShifts.mapAtoms
    [("对怀孕七个月以上的女职工", .seventhMonth), ("不得安排其延长工作时间", .extendedHours),
     ("和夜班劳动", .nightWork)]

@[norm_projection] def pregnancyShiftProjection : EnumerationProjection pregnancyShifts :=
  pregnancyShiftTerms.statement .prohibition "用人单位"
    (prerequisites := ["女职工怀孕七个月以上"])
    (decode := fun text => do
      let [who, shifts] := text.splitOn "女职工" | none
      let period ← pregnancyShiftTerms.decodeStripped "安排" "" "对" "女职工" who
      let hours ← pregnancyShiftTerms.decodeChain ["不得安排其延长工作时间"] ("不得安排其" ++ shifts)
      return period ++ hours)
    (variants := [(fun s => s.replace "七个月以上" "超过七个月", none),
                  (fun s => s.replace "和夜班劳动" "", none)])
    (wrongActors := ["女职工"])

@[legal_model] def leaveClauses : LegalModel (List ProtectionClause) :=
  ⟨leaveFloor.reading, [.birth, .leavePeriod, .maternityLeave]⟩

@[legal_model] def leaveTerms : EnumerationMapping leaveClauses :=
  leaveClauses.mapAtoms
    [("女职工生育", .birth), ("享受不少于九十天", .leavePeriod), ("的产假", .maternityLeave)]

@[norm_projection] def leaveProjection : EnumerationProjection leaveClauses :=
  let condition := "女职工生育"
  leaveTerms.statement .right "女职工"
    (prerequisites := [condition]) (quantityConstraint := some "不少于九十天")
    (decode := fun text => leaveTerms.decodeChain [condition, "享受不少于九十天"] (condition ++ text))
    (variants := [(fun s => s.replace "不少于九十天" "九十八天", none),
                  (fun s => s.replace "不少于" "超过", none)])
    (wrongActors := ["用人单位"])

@[legal_model] def nursingTasks : LegalModel (List ProtectionClause) :=
  ⟨{ nursing.reading with
     source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 63 "1"
       "不得安排女职工在哺乳未满一周岁的婴儿期间从事国家规定的第三级体力劳动强度的劳动和哺乳期禁忌从事的其他劳动"
     scopeNote := "第六十三条前半句，哺乳期限制的两类作业。" },
   [.nursing, .gradeIII, .otherNursing]⟩

@[legal_model] def nursingTaskTerms : EnumerationMapping nursingTasks :=
  nursingTasks.mapAtoms
    [("不得安排女职工在哺乳未满一周岁的婴儿期间从事", .nursing),
     ("国家规定的第三级体力劳动强度的劳动", .gradeIII), ("和哺乳期禁忌从事的其他劳动", .otherNursing)]

@[norm_projection] def nursingTaskProjection : EnumerationProjection nursingTasks :=
  nursingTaskTerms.statement .prohibition "用人单位"
    (prerequisites := ["女职工哺乳未满一周岁的婴儿期间"])
    (decode := fun text => nursingTaskTerms.decodeChain
      ["不得安排女职工在哺乳未满一周岁的婴儿期间从事", "国家规定的第三级体力劳动强度的劳动"] ("不得" ++ text))
    (variants := [(fun s => s.replace "未满一周岁" "一周岁以下", none),
                  (fun s => s.replace "哺乳期禁忌" "孕期禁忌", none)])
    (wrongActors := ["女职工"])

@[legal_model] def nursingShifts : LegalModel (List ProtectionClause) :=
  ⟨{ nursing.reading with
     source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 63 "1" "不得安排其延长工作时间和夜班劳动。"
     scopeNote := "第六十三条后半句，代词指向同条前半句所指的女职工。" },
   [.nursingSchedule, .extendedHours, .nightWork]⟩

@[legal_model] def nursingShiftTerms : EnumerationMapping nursingShifts :=
  nursingShifts.mapAtoms
    [("不得安排其", .nursingSchedule), ("延长工作时间", .extendedHours), ("和夜班劳动", .nightWork)]

@[norm_projection] def nursingShiftProjection : EnumerationProjection nursingShifts :=
  nursingShiftTerms.statement .prohibition "用人单位"
    (prerequisites := ["女职工哺乳未满一周岁的婴儿期间"])
    (decode := fun text => do
      let hours ← text.dropPrefix? "安排女职工在哺乳未满一周岁的婴儿期间"
      nursingShiftTerms.decodeChain ["不得安排其", "延长工作时间"] ("不得安排其" ++ hours.toString))
    (variants := [(fun s => s.replace "未满一周岁" "已满一周岁", none),
                  (fun s => s.replace "延长工作时间和" "", none)])
    (wrongActors := ["女职工"])

end CnLaw.Semantics.Social.WorkingHours.FemaleWorkerProtection
