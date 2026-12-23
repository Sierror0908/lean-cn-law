import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国劳动法》工作时间和休息休假：标准工时、计件定额、周休、其他工作休息办法、法定节日休假、加班例外、禁止违法延长与带薪年休假

本文件核对 1994-07-05 通过、2018-12-29 修正并施行的《中华人民共和国劳动法》（`cn_06_010`）第四章“工作时间和休息休假”中尚无既有专题覆盖的条文：第36条标准工时上限、第37条计件工作劳动定额和计件报酬标准、第38条每周至少休息一日、第39条经批准实行其他工作和休息办法、第40条法定节日安排休假、第42条延长工作时间不受第41条限制的例外情形、第43条不得违反本法规定延长工作时间、第45条连续工作一年以上享受带薪年休假。第41条延长工作时间上限与第44条延长工作时间工资报酬已由本仓既有专题（`CnLaw/Semantics/Social/LaborContract/OvertimeHoursCap.lean`、`CnLaw/Semantics/Social/LaborContract/Overtime.lean`）覆盖，本文件不重复建模，只在与第42条、第43条衔接处说明适用关系。

每个模型只覆盖条文的一个义务、禁止或者状态结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

open CnLaw CnLaw.Organization

namespace CnLaw.Semantics.Social.WorkingHours.WorkingHoursAndRest

/-- 第36条：每日工作时间不超过八小时、平均每周工作时间不超过四十四小时 -/
@[legal_model] def art36StandardHours :
    LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 36 "1"
       "国家实行劳动者每日工作时间不超过八小时、平均每周工作时间不超过四十四小时的工时制度。"
     methods := [.literal]
     conclusion := "每日工作时间（`dailyHours`）不超过八小时，且平均每周工作时间（`weeklyAverageHours`）不超过四十四小时的，第36条标准工时制度下的合规状态（输出）成立；任一项明确超过的，状态否定；一项未超过而另一项未提供的，或者两项都未提供的，状态未定。"
     scopeNote := "只核第36条每日工作时间不超过八小时、平均每周工作时间不超过四十四小时的工时上限。`averageWeeklyHours` 指平均每周工作时间，统计周期和平均方法由适用者核实，不在本模型范围。国务院《关于职工工作时间的规定》关于每周四十小时标准工时的规定与第36条的关系及适用顺序不在本模型范围，本模型只按第36条文义上限建模。第37条计件工作的劳动定额和计件报酬标准另设义务模型；第39条经批准实行其他工作和休息办法另设模型；第41条延长工作时间上限与第44条加班工资已有既有专题，不在本专题范围；第42条例外情形另设模型。"
     externalFacts := [
       "劳动者每日工作时间的小时数；未核定的填 none",
       "劳动者平均每周工作时间的小时数（按适用统计口径计算）；未核定的填 none"
     ] },
   fun dailyHours weeklyAverageHours =>
     match dailyHours, weeklyAverageHours with
     | none, none => .undetermined
     | some d, none => if 8 < d then .negated else .undetermined
     | none, some w => if 44 < w then .negated else .undetermined
     | some d, some w => FactStatus.ofBool (d ≤ 8 ∧ w ≤ 44)⟩

-- `dailyHours`：劳动者每日工作时间的小时数
-- `weeklyAverageHours`：劳动者平均每周工作时间的小时数

theorem art36_spec_none :
    art36StandardHours.expected none none = .undetermined := by
  rfl

theorem art36_spec_both (d w : Nat) :
    art36StandardHours.expected (some d) (some w) =
      FactStatus.ofBool (d ≤ 8 ∧ w ≤ 44) := by
  rfl

theorem art36_spec_daily_only (d : Nat) :
    art36StandardHours.expected (some d) none =
      if 8 < d then .negated else .undetermined := by
  rfl

theorem art36_spec_weekly_only (w : Nat) :
    art36StandardHours.expected none (some w) =
      if 44 < w then .negated else .undetermined := by
  rfl

theorem art36_boundaries :
    art36StandardHours.expected (some 8) (some 44) = .established ∧
      art36StandardHours.expected (some 9) (some 44) = .negated ∧
      art36StandardHours.expected (some 8) (some 45) = .negated ∧
      art36StandardHours.expected (some 0) (some 0) = .established ∧
      art36StandardHours.expected none none = .undetermined := by
  decide

theorem art36_unknown_boundaries :
    art36StandardHours.expected (some 9) none = .negated ∧
      art36StandardHours.expected (some 8) none = .undetermined ∧
      art36StandardHours.expected none (some 45) = .negated ∧
      art36StandardHours.expected none (some 44) = .undetermined := by
  decide

theorem art36_over_daily (d : Nat) (h : 8 < d) :
    art36StandardHours.expected (some d) none = .negated := by
  rw [art36_spec_daily_only, ite_eq_left h]

theorem art36_within_daily (d : Nat) (h : d ≤ 8) :
    art36StandardHours.expected (some d) none = .undetermined := by
  rw [art36_spec_daily_only, ite_eq_right (Nat.not_lt.mpr h)]

theorem art36_over_weekly (w : Nat) (h : 44 < w) :
    art36StandardHours.expected none (some w) = .negated := by
  rw [art36_spec_weekly_only, ite_eq_left h]

theorem art36_within_weekly (w : Nat) (h : w ≤ 44) :
    art36StandardHours.expected none (some w) = .undetermined := by
  rw [art36_spec_weekly_only, ite_eq_right (Nat.not_lt.mpr h)]

theorem art36_within_both (d w : Nat) (hd : d ≤ 8) (hw : w ≤ 44) :
    art36StandardHours.expected (some d) (some w) = .established := by
  rw [art36_spec_both, decide_eq_true (And.intro hd hw)]
  rfl

theorem art36_over_daily_both (d w : Nat) (h : 8 < d) :
    art36StandardHours.expected (some d) (some w) = .negated := by
  rw [art36_spec_both, decide_eq_false (fun hc => Nat.not_le.mpr h hc.1)]
  rfl

theorem art36_over_weekly_both (d w : Nat) (h : 44 < w) :
    art36StandardHours.expected (some d) (some w) = .negated := by
  rw [art36_spec_both, decide_eq_false (fun hc => Nat.not_le.mpr h hc.2)]
  rfl

/-- 第37条：计件工作合理确定劳动定额和计件报酬标准的义务 -/
@[legal_model] structure Art37PieceRateOutcome where
  /-- 实行计件工作的义务成立 -/
  dutyApplies : FactStatus
  /-- 未合理确定劳动定额和计件报酬标准 -/
  violated : FactStatus

@[legal_model] def art37PieceRateQuota :
    LegalModel (FactStatus → FactStatus → Art37PieceRateOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 37 "1"
       "对实行计件工作的劳动者，用人单位应当根据本法第三十六条规定的工时制度合理确定其劳动定额和计件报酬标准。"
     methods := [.literal]
     conclusion := "对实行计件工作的劳动者（`pieceRateWorkApplies`），用人单位根据第36条工时制度合理确定劳动定额和计件报酬标准的义务（`dutyApplies`）成立；义务成立而未合理确定劳动定额和计件报酬标准（`reasonableQuotaAndRateDetermined` 明确否定）的，违反（`violated`）成立；义务成立而是否合理确定未定时未定。"
     scopeNote := "只核第37条对实行计件工作的劳动者合理确定劳动定额和计件报酬标准的义务。劳动定额和计件报酬标准是否'合理'、是否符合第36条工时制度属于外部评价，由适用者核实后作为事实提供；本模型只按该事实对照义务，不自行计算定额或者报酬标准。劳动者是否实行计件工作作为外部事实提供；第36条标准工时模型另设，本模型不自动调用。"
     externalFacts := [
       "劳动者实行计件工作的事实",
       "用人单位已根据第36条工时制度合理确定劳动定额和计件报酬标准的事实"
     ] },
   fun pieceRateWorkApplies reasonableQuotaAndRateDetermined =>
     { dutyApplies := pieceRateWorkApplies
       violated := pieceRateWorkApplies.and reasonableQuotaAndRateDetermined.not }⟩

-- `pieceRateWorkApplies`：对实行计件工作的劳动者
-- `reasonableQuotaAndRateDetermined`：用人单位已根据第36条工时制度合理确定劳动定额和计件报酬标准

theorem art37_duty_iff (a b : FactStatus) :
    (art37PieceRateQuota.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art37_duty_negated_iff (a b : FactStatus) :
    (art37PieceRateQuota.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art37_duty_undetermined_iff (a b : FactStatus) :
    (art37PieceRateQuota.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art37_violation_iff (a b : FactStatus) :
    (art37PieceRateQuota.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art37_violation_negated_iff (a b : FactStatus) :
    (art37PieceRateQuota.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art37_violation_undetermined_iff (a b : FactStatus) :
    (art37PieceRateQuota.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art37_boundaries :
    (art37PieceRateQuota.expected .established .negated).violated = .established ∧
      (art37PieceRateQuota.expected .established .established).violated = .negated ∧
      (art37PieceRateQuota.expected .established .undetermined).violated = .undetermined ∧
      (art37PieceRateQuota.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art37_unknown_boundaries :
    (art37PieceRateQuota.expected .undetermined .negated).violated = .undetermined ∧
      (art37PieceRateQuota.expected .undetermined .established).violated = .negated ∧
      (art37PieceRateQuota.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art37PieceRateQuota.expected .negated .undetermined).violated = .negated ∧
      (art37PieceRateQuota.expected .established .undetermined).violated = .undetermined := by
  decide

/-- 第38条：用人单位应当保证劳动者每周至少休息一日 -/
@[legal_model] def art38WeeklyRest :
    LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 38 "1"
       "用人单位应当保证劳动者每周至少休息一日。"
     methods := [.literal]
     conclusion := "用人单位保证劳动者每周至少休息一日的状态：`weeklyRestDays` 为每周休息日数，达到一日以上的，状态成立；不足一日的，状态否定；每周休息日数未提供（`none`）的，状态未定。"
     scopeNote := "只核第38条用人单位保证劳动者每周至少休息一日的下限。每周休息日数由适用者按日核算，以一日以上为满足；休息是否连续满一日、休息日的具体安排以及实行其他工作和休息办法（第39条）的情形不在本模型范围。第39条经批准实行其他工作和休息办法另设模型；第41条延长工作时间上限已有既有专题，不在本专题范围。"
     externalFacts := [
       "劳动者每周休息日数（按日计）；未核定的填 none"
     ] },
   fun weeklyRestDays =>
     match weeklyRestDays with
     | none => .undetermined
     | some days => FactStatus.ofBool (1 ≤ days)⟩

-- `weeklyRestDays`：劳动者每周休息日数（按日计）

theorem art38_none :
    art38WeeklyRest.expected none = .undetermined := by
  decide

theorem art38_boundaries :
    art38WeeklyRest.expected (some 1) = .established ∧
      art38WeeklyRest.expected (some 0) = .negated ∧
      art38WeeklyRest.expected (some 2) = .established ∧
      art38WeeklyRest.expected none = .undetermined := by
  decide

theorem art38_spec_none :
    art38WeeklyRest.expected none = .undetermined := by
  rfl

theorem art38_spec_some (n : Nat) :
    art38WeeklyRest.expected (some n) = FactStatus.ofBool (1 ≤ n) := by
  rfl

theorem art38_rest_met (n : Nat) (h : 1 ≤ n) :
    art38WeeklyRest.expected (some n) = .established := by
  rw [art38_spec_some, decide_eq_true h]
  rfl

theorem art38_rest_short (n : Nat) (h : ¬ 1 ≤ n) :
    art38WeeklyRest.expected (some n) = .negated := by
  rw [art38_spec_some, decide_eq_false h]
  rfl

/-- 第39条：企业因生产特点不能实行第36条、第38条规定，经劳动行政部门批准，可以实行其他工作和休息办法 -/
@[legal_model] def art39AlternativeArrangement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 39 "1"
       "企业因生产特点不能实行本法第三十六条、第三十八条规定的，经劳动行政部门批准，可以实行其他工作和休息办法。"
     methods := [.literal]
     conclusion := "企业因生产特点不能实行第36条、第38条规定（`cannotApplyStandardRules`）且经劳动行政部门批准（`approvedByLaborAdministration`）的，实行其他工作和休息办法的状态（输出）成立；任一前提否定的，状态否定；前提未定的，状态未定。"
     scopeNote := "只核第39条企业实行其他工作和休息办法的两项前提：因生产特点不能实行第36条、第38条规定，并经劳动行政部门批准。两项前提是否成立以及批准是否有效由适用者核实，作为外部事实提供；批准的程序、期限以及'其他工作和休息办法'的具体内容不在本模型范围。未经批准实行其他工作和休息办法是否构成其他法律责任，本模型不评价。第36条、第38条的通常标准分别另设模型。"
     externalFacts := [
       "企业因生产特点不能实行第36条、第38条规定的事实",
       "企业经劳动行政部门批准实行其他工作和休息办法的事实"
     ] },
   fun cannotApplyStandardRules approvedByLaborAdministration =>
     cannotApplyStandardRules.and approvedByLaborAdministration⟩

-- `cannotApplyStandardRules`：企业因生产特点不能实行第36条、第38条规定
-- `approvedByLaborAdministration`：企业经劳动行政部门批准

theorem art39_iff (a b : FactStatus) :
    art39AlternativeArrangement.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art39_negated_iff (a b : FactStatus) :
    art39AlternativeArrangement.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art39_undetermined_iff (a b : FactStatus) :
    art39AlternativeArrangement.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art39_boundaries :
    art39AlternativeArrangement.expected .established .established = .established ∧
      art39AlternativeArrangement.expected .established .negated = .negated ∧
      art39AlternativeArrangement.expected .negated .established = .negated ∧
      art39AlternativeArrangement.expected .established .undetermined = .undetermined ∧
      art39AlternativeArrangement.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art39_unknown_boundaries :
    art39AlternativeArrangement.expected .undetermined .established = .undetermined ∧
      art39AlternativeArrangement.expected .undetermined .negated = .negated ∧
      art39AlternativeArrangement.expected .established .undetermined = .undetermined ∧
      art39AlternativeArrangement.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第40条：用人单位在法定节日期间应当依法安排劳动者休假 -/
@[legal_model] structure Art40HolidayLeaveOutcome where
  /-- 法定节日期间安排休假的义务成立 -/
  dutyApplies : FactStatus
  /-- 未依法安排劳动者休假 -/
  violated : FactStatus

@[legal_model] def art40HolidayLeave :
    LegalModel (FactStatus → FactStatus → Art40HolidayLeaveOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 40 "1"
       "用人单位在下列节日期间应当依法安排劳动者休假：（一）元旦；（二）春节；（三）国际劳动节；（四）国庆节；（五）法律、法规规定的其他休假节日。"
     methods := [.literal]
     conclusion := "在法定休假节日期间（`statutoryHoliday`），用人单位依法安排劳动者休假的义务（`dutyApplies`）成立；义务成立而未依法安排劳动者休假（`arrangedHolidayLeave` 明确否定）的，违反（`violated`）成立；义务成立而是否依法安排休假未定时未定。"
     scopeNote := "只核第40条用人单位在法定节日期间依法安排劳动者休假的义务。某日是否属于第40条所列法定休假节日（包括法律、法规规定的其他休假节日）以及是否'依法安排'由适用者核实，作为外部事实提供。劳动者在法定休假日提供劳动时，用人单位是否仍构成违反第40条以及第44条第3项加班工资的适用，应当依相关法律法规另行判断，本模型只按外部提供的'依法安排休假'事实对照义务，不评价提供劳动本身的合法性。"
     externalFacts := [
       "该日属于第40条所列法定休假节日的事实",
       "用人单位依法安排劳动者休假的事实"
     ] },
   fun statutoryHoliday arrangedHolidayLeave =>
     { dutyApplies := statutoryHoliday
       violated := statutoryHoliday.and arrangedHolidayLeave.not }⟩

-- `statutoryHoliday`：该日属于第40条所列法定休假节日
-- `arrangedHolidayLeave`：用人单位依法安排劳动者休假

theorem art40_duty_iff (a b : FactStatus) :
    (art40HolidayLeave.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art40_duty_negated_iff (a b : FactStatus) :
    (art40HolidayLeave.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art40_duty_undetermined_iff (a b : FactStatus) :
    (art40HolidayLeave.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art40_violation_iff (a b : FactStatus) :
    (art40HolidayLeave.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art40_violation_negated_iff (a b : FactStatus) :
    (art40HolidayLeave.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art40_violation_undetermined_iff (a b : FactStatus) :
    (art40HolidayLeave.expected a b).violated = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art40_boundaries :
    (art40HolidayLeave.expected .established .negated).violated = .established ∧
      (art40HolidayLeave.expected .established .established).violated = .negated ∧
      (art40HolidayLeave.expected .established .undetermined).violated = .undetermined ∧
      (art40HolidayLeave.expected .negated .negated).dutyApplies = .negated := by
  decide

theorem art40_unknown_boundaries :
    (art40HolidayLeave.expected .undetermined .negated).violated = .undetermined ∧
      (art40HolidayLeave.expected .undetermined .established).violated = .negated ∧
      (art40HolidayLeave.expected .undetermined .undetermined).dutyApplies = .undetermined ∧
      (art40HolidayLeave.expected .negated .undetermined).violated = .negated ∧
      (art40HolidayLeave.expected .established .undetermined).violated = .undetermined := by
  decide

/-- 第42条：延长工作时间不受第41条限制的例外情形 -/
@[legal_model] def art42OvertimeExemption :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 42 "1"
       "有下列情形之一的，延长工作时间不受本法第四十一条规定的限制：（一）发生自然灾害、事故或者因其他原因，威胁劳动者生命健康和财产安全，需要紧急处理的；（二）生产设备、交通运输线路、公共设施发生故障，影响生产和公众利益，必须及时抢修的；（三）法律、行政法规规定的其他情形。"
     methods := [.literal]
     conclusion := "属于第42条所列情形之一（`exemptCircumstance`）的，延长工作时间不受本法第41条规定的限制（输出）成立；不属于的，否定；是否属于所列情形未定的，未定。"
     scopeNote := "只判断第42条'延长工作时间不受本法第四十一条规定的限制'的例外情形是否成立及其后果。`exemptCircumstance` 是已经综合判断是否属于第42条第（一）项至第（三）项所列情形后的外部事实；各项的具体认定（自然灾害、事故或者其他原因是否威胁劳动者生命健康和财产安全并需要紧急处理，生产设备、交通运输线路、公共设施故障是否影响生产和公众利益并必须及时抢修，以及是否属于法律、行政法规规定的其他情形）由适用者核实。第41条延长工作时间上限与第44条加班工资已由既有专题（`CnLaw/Semantics/Social/LaborContract/OvertimeHoursCap.lean`、`CnLaw/Semantics/Social/LaborContract/Overtime.lean`）覆盖，本模块不重复建模；适用第42条的，延长工作时间不受第41条限制。适用第42条不排除第43条禁止性规定和第44条工资报酬标准的适用，本模型不评价其他条款的后果，也不评价其他法律的规定。"
     externalFacts := [
       "属于第42条第（一）项至第（三）项所列延长工作时间例外情形之一的事实"
     ] },
   fun exemptCircumstance => exemptCircumstance⟩

-- `exemptCircumstance`：属于第42条所列延长工作时间例外情形之一

theorem art42_iff (a : FactStatus) :
    art42OvertimeExemption.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem art42_negated_iff (a : FactStatus) :
    art42OvertimeExemption.expected a = .negated ↔ a = .negated := by
  cases a <;> decide

theorem art42_undetermined_iff (a : FactStatus) :
    art42OvertimeExemption.expected a = .undetermined ↔ a = .undetermined := by
  cases a <;> decide

theorem art42_boundaries :
    art42OvertimeExemption.expected .established = .established ∧
      art42OvertimeExemption.expected .negated = .negated ∧
      art42OvertimeExemption.expected .undetermined = .undetermined := by
  decide

theorem art42_unknown_boundaries :
    art42OvertimeExemption.expected .undetermined = .undetermined ∧
      art42OvertimeExemption.expected .undetermined ≠ .established ∧
      art42OvertimeExemption.expected .undetermined ≠ .negated := by
  decide

/-- 第43条：用人单位不得违反本法规定延长劳动者的工作时间 -/
@[legal_model] def art43Prohibition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 43 "1"
       "用人单位不得违反本法规定延长劳动者的工作时间。"
     methods := [.literal]
     conclusion := "用人单位延长了劳动者的工作时间（`extendedWorkingHours`）且该延长不符合本法规定（`extensionCompliesWithThisLaw` 明确否定）的，违反第43条禁止性规定的状态（输出）成立；未延长或者延长符合本法规定的，状态否定；任一事实未定的，状态未定。"
     scopeNote := "只表达第43条'用人单位不得违反本法规定延长劳动者的工作时间'的禁止结构，输出为违反禁止性规定的状态。'该延长符合本法规定'（`extensionCompliesWithThisLaw`）是适用者依本法相关条款（包括第41条延长工作时间上限、第42条例外情形、第44条工资报酬等）判断后提供的外部事实，本模型不自动组合其他模型的结论；'本法规定'以外的其他法律、行政法规对延长工作时间的限制不在本模型范围。"
     externalFacts := [
       "用人单位延长了劳动者的工作时间的事实",
       "该延长符合本法规定的事实（由适用者依相关条款判断）"
     ] },
   fun extendedWorkingHours extensionCompliesWithThisLaw =>
     extendedWorkingHours.and extensionCompliesWithThisLaw.not⟩

-- `extendedWorkingHours`：用人单位延长了劳动者的工作时间
-- `extensionCompliesWithThisLaw`：该延长符合本法规定

theorem art43_iff (a b : FactStatus) :
    art43Prohibition.expected a b = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art43_negated_iff (a b : FactStatus) :
    art43Prohibition.expected a b = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art43_undetermined_iff (a b : FactStatus) :
    art43Prohibition.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art43_boundaries :
    art43Prohibition.expected .established .negated = .established ∧
      art43Prohibition.expected .established .established = .negated ∧
      art43Prohibition.expected .established .undetermined = .undetermined ∧
      art43Prohibition.expected .negated .negated = .negated ∧
      art43Prohibition.expected .undetermined .established = .negated ∧
      art43Prohibition.expected .undetermined .undetermined = .undetermined := by
  decide

theorem art43_unknown_boundaries :
    art43Prohibition.expected .undetermined .negated = .undetermined ∧
      art43Prohibition.expected .undetermined .established = .negated ∧
      art43Prohibition.expected .undetermined .undetermined = .undetermined ∧
      art43Prohibition.expected .established .undetermined = .undetermined := by
  decide

/-- 第45条：劳动者连续工作一年以上的，享受带薪年休假 -/
@[legal_model] def art45PaidAnnualLeave :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 45 "2"
       "劳动者连续工作一年以上的，享受带薪年休假。具体办法由国务院规定。"
     methods := [.literal]
     conclusion := "劳动者连续工作一年以上（`continuousWorkAtLeastOneYear`）的，享受带薪年休假（输出）成立；未连续工作一年以上的，否定；连续工作年限未定的，未定。"
     scopeNote := "只核第45条第2句'劳动者连续工作一年以上的，享受带薪年休假'的享受条件。'连续工作一年以上'的起算、中断和累计工龄认定由适用者依相关规范核实后作为外部事实提供；年休假天数、未休年休假工资报酬以及不享受年休假的情形由国务院《职工带薪年休假条例》等具体规定另行处理，不在本模型范围。"
     externalFacts := [
       "劳动者连续工作一年以上的事实"
     ] },
   fun continuousWorkAtLeastOneYear => continuousWorkAtLeastOneYear⟩

-- `continuousWorkAtLeastOneYear`：劳动者连续工作一年以上

theorem art45_iff (a : FactStatus) :
    art45PaidAnnualLeave.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem art45_negated_iff (a : FactStatus) :
    art45PaidAnnualLeave.expected a = .negated ↔ a = .negated := by
  cases a <;> decide

theorem art45_undetermined_iff (a : FactStatus) :
    art45PaidAnnualLeave.expected a = .undetermined ↔ a = .undetermined := by
  cases a <;> decide

theorem art45_boundaries :
    art45PaidAnnualLeave.expected .established = .established ∧
      art45PaidAnnualLeave.expected .negated = .negated ∧
      art45PaidAnnualLeave.expected .undetermined = .undetermined := by
  decide

theorem art45_unknown_boundaries :
    art45PaidAnnualLeave.expected .negated = .negated ∧
      art45PaidAnnualLeave.expected .undetermined = .undetermined ∧
      art45PaidAnnualLeave.expected .undetermined ≠ .established := by
  decide

end CnLaw.Semantics.Social.WorkingHours.WorkingHoursAndRest
