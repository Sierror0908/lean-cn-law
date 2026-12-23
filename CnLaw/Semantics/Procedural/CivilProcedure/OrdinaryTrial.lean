import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.CivilProcedure.CivilAppearance

/-!
# 《中华人民共和国民事诉讼法》国内一审普通程序的管辖与期限
2023年修正，2024-01-01施行。https://ipc.court.gov.cn/zh-cn/news/view-6231.html
第35、130条核同一受诉法院。第103、104条区分诉中与诉前申请。
第126、128、130、152条分别核立案、答辩、异议和审限。
每次只查法定主体在相应阶段的单项条件。否定只排除该依据，不决定案件最终处理。
-/

namespace CnLaw.Semantics.CivilProcedure.OrdinaryTrial
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取成立的逻辑消去规则"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑消去规则"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 依次为被告住所、履行、签订、原告住所和标的物所在地点。 -/
@[legal_model, legal_non_action] inductive Place where
  | defendant | performance | signing | plaintiff | subjectMatter
  deriving DecidableEq, Repr

@[legal_model] def places : LegalModel (List Place) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 35, "1"⟩,
       "被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地"⟩
     methods := [.literal]
     conclusion := "列出五种示例地点，等字后的实际联系标准另核。"
     scopeNote := "仅作明列地点索引，不封闭可选地点。" },
   [.defendant, .performance, .signing, .plaintiff, .subjectMatter]⟩

@[legal_model] def placeTerms : LegalModel.EnumerationMapping places :=
  { entries := [("被告住所地", [.defendant]), ("合同履行地", [.performance]),
                ("合同签订地", [.signing]), ("原告住所地", [.plaintiff]),
                ("标的物所在地", [.subjectMatter])] }

/-- 两项均为正向合规事实。即使没有适用的专属管辖规定，也须核实后才填符合。 -/
@[legal_model] structure Limits where
  levelOK : FactStatus
  exclusiveOK : FactStatus

@[legal_model] def agreement : LegalModel
    (Limits → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 35, "1"⟩,
       "合同或者其他财产权益纠纷的当事人可以书面协议选择被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地等与争议有实际联系的地点的人民法院管辖，但不得违反本法对级别管辖和专属管辖的规定。"⟩
     methods := [.literal]
     conclusion := "合同或其他财产权益纠纷须有当事人书面选择和实际联系，两项管辖限制均须满足。"
     scopeNote := "仅检验本条要件。列举之外也可核实联系，不推定格式条款有效。"
     externalFacts := ["纠纷性质、书面协议选择该院、地点与争议的实际联系及两项管辖合规性。"] },
   fun l contract property written connected =>
     ((contract.or property).and (written.and connected)).and (l.levelOK.and l.exclusiveOK)⟩

theorem agreement_iff (l : Limits) (c p w x : FactStatus) :
    agreement.expected l c p w x = .established ↔
      ((c = .established ∨ p = .established) ∧ w = .established ∧ x = .established) ∧
      l.levelOK = .established ∧ l.exclusiveOK = .established := by
  simp only [agreement, FactStatus.and_eq_established_iff, either]

/-- 以第85条的开始时、日不计为起点。输入为外部已核算的计入单位数，
已处理适用的顺延、在途和交邮规则。缺记录或时间倒置均传 none。 -/
@[legal_model] def withinLimit (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if n ≤ limit then .established else .negated

@[legal_source] def counting : LawSource.SourceText where
  provision := ⟨.registered "cn_09_003", "2023-09-01", 85, "2"⟩
  quotation := "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。"

/-- 输出依次为本款48小时义务触发、该义务适用且裁定按时、立即开始执行义务触发。
仅核已接受申请的裁定，裁定结果独立于用时。 -/
@[legal_model] def pendingCase :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 103, "3"⟩,
       "人民法院接受申请后，对情况紧急的，必须在四十八小时内作出裁定；裁定采取保全措施的，应当立即开始执行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "从接受申请后计时。"⟩]
     conclusion := "紧急限定裁定时限，立即开始执行取决于裁定采取措施。"
     scopeNote := "诉中依申请保全，不推断非紧急申请的其他期限。"
     externalFacts := ["紧急性、从接受到裁定的计入小时数、是否裁定采取措施。"] },
   fun urgent hours granted => (urgent, urgent.and (withinLimit 48 hours), granted)⟩

@[legal_model] def beforeCase :
    LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 104, "2"⟩,
       "人民法院接受申请后，必须在四十八小时内作出裁定；裁定采取保全措施的，应当立即开始执行。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "从接受申请后计时。"⟩]
     conclusion := "诉前申请一经接受即核裁定时限，另按裁定内容核立即开始执行义务。"
     scopeNote := "限已接受的诉前保全申请，不重审申请条件或推算措施采取日。"
     externalFacts := ["从接受到裁定的计入小时数、是否裁定采取措施。"] },
   fun hours granted => (withinLimit 48 hours, granted)⟩

theorem urgent_timely (u g : FactStatus) (h : Option Nat) :
    (pendingCase.expected u h g).2.1 = .established ↔
      u = .established ∧ ∃ n, h = some n ∧ n ≤ 48 := by
  cases h <;> simp [pendingCase, FactStatus.and_eq_established_iff, withinLimit]

theorem pretrial_clock (n : Nat) (g : FactStatus) :
    beforeCase.expected (some n) g = (if n ≤ 48 then .established else .negated, g) ∧
    (pendingCase.expected .negated (some n) g).2 = (.negated, g) := by
  simp [beforeCase, pendingCase, withinLimit, FactStatus.and]

theorem ruling_edges (g : FactStatus) :
    beforeCase.expected (some 47) g = (.established, g) ∧
    beforeCase.expected (some 48) g = (.established, g) ∧
    beforeCase.expected (some 49) g = (.negated, g) ∧
    beforeCase.expected none g = (.undetermined, g) ∧
    pendingCase.expected .established none g = (.established, .undetermined, g) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 只对照本应采取的处理与实际完成时间。两项分别表示按期立案、按期作出不予受理裁定书。
时间为相应行为的计入日数。未核定起诉条件时不能由所用天数倒推分流。 -/
@[legal_model] def filing :
    LegalModel (FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 126, "1"⟩,
       "符合起诉条件的，应当在七日内立案，并通知当事人；不符合起诉条件的，应当在七日内作出裁定书，不予受理；"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "核准起算事件后按日计。"⟩]
     conclusion := "两种处理各有七日上限，起诉条件是否具备决定适用哪一种。"
     scopeNote := "只核对应分支及时性，不核通知、补正起算和上诉。"
     externalFacts := ["法定起诉条件、起算事件和对应处理的计入日数。"] },
   fun qualified days =>
     let timely := withinLimit 7 days
     (qualified.and timely, qualified.not.and timely)⟩

theorem filing_routes (q : FactStatus) (t : Option Nat) :
    ((filing.expected q t).1 = .established ↔
      q = .established ∧ ∃ n, t = some n ∧ n ≤ 7) ∧
    ((filing.expected q t).2 = .established ↔
      q = .negated ∧ ∃ n, t = some n ∧ n ≤ 7) := by
  cases t <;> simp [filing, FactStatus.and_eq_established_iff, negative, withinLimit]

theorem filing_edges (q : FactStatus) :
    filing.expected q (some 6) = (q, q.not) ∧
    filing.expected q (some 7) = (q, q.not) ∧
    filing.expected q (some 8) = (.negated, .negated) ∧
    filing.expected q none = (q.and .undetermined, q.not.and .undetermined) := by
  cases q <;> decide

/-- 两段独立用时，发送不代表收到。 -/
@[legal_model] def defence :
    LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 128, "1"⟩,
       "人民法院应当在立案之日起五日内将起诉状副本发送被告，被告应当在收到之日起十五日内提出答辩状。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "立案和收到副本分别起算。"⟩]
     conclusion := "法院发送副本与被告提交答辩状各有独立期限。"
     scopeNote := "限适用通常答辩期的被告，不核答辩状内容或向原告发送副本。"
     externalFacts := ["立案至发送、收到副本至提交的计入日数。"] },
   fun sent submitted => (withinLimit 5 sent, withinLimit 15 submitted)⟩

theorem separate_periods (s d : Option Nat) :
    ((defence.expected s d).1 = .established ↔ ∃ n, s = some n ∧ n ≤ 5) ∧
    ((defence.expected s d).2 = .established ↔ ∃ n, d = some n ∧ n ≤ 15) := by
  cases s <;> cases d <;> simp [defence, withinLimit]

theorem dispatch_edges (d : Option Nat) :
    (defence.expected (some 4) d).1 = .established ∧
    (defence.expected (some 5) d).1 = .established ∧
    (defence.expected (some 6) d).1 = .negated ∧
    (defence.expected none d).1 = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 对已受理案件，被告提出管辖异议的时间套用同一答辩期间。
后两项仅就已经审查的异议给出移送和驳回分流，未获审查结论时输入未定。 -/
@[legal_model] def objection :
    LegalModel (Option Nat → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 130, "1"⟩,
       "人民法院受理案件后，当事人对管辖权有异议的，应当在提交答辩状期间提出。人民法院对当事人提出的异议，应当审查。异议成立的，裁定将案件移送有管辖权的人民法院；异议不成立的，裁定驳回。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨defence.reading.source, .relatedProvision, "借用通常答辩期间的起点和长度。"⟩]
     conclusion := "异议应在答辩期间提出。经审查成立则裁定移送有管辖权的法院，否则裁定驳回。"
     scopeNote := "不从超期推断异议不成立或已经放弃，不判断逾期异议是否进入审查。"
     externalFacts := ["收到副本至提出异议的计入日数、法院审查认定异议是否成立。"] },
   fun days sustained => ((defence.expected none days).2, sustained, sustained.not)⟩

theorem objection_edges (v : FactStatus) :
    objection.expected (some 14) v = (.established, v, v.not) ∧
    objection.expected (some 15) v = (.established, v, v.not) ∧
    objection.expected (some 16) v = (.negated, v, v.not) ∧
    objection.expected none v = (.undetermined, v, v.not) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 异议在通常期间内且审查成立才同时得到及时与应移送两个肯定结论。 -/
theorem timely_transfer (days : Option Nat) (v : FactStatus) :
    ((objection.expected days v).1 = .established ∧
     (objection.expected days v).2.1 = .established) ↔
      (∃ n, days = some n ∧ n ≤ 15) ∧ v = .established := by
  cases days <;> simp [objection, defence, withinLimit]

theorem ruling_exclusive (days : Option Nat) (v : FactStatus) :
    (objection.expected days v).2.1 = .established →
      (objection.expected days v).2.2 = .negated := by
  cases v <;> simp [objection, FactStatus.not]

/-- 复用原专题的已核实记录。只有此处的布尔值均已查清，才将其转成合规事实。
无异议时，原模型的 none 表示确无异议。记录缺证时不生成该记录。 -/
@[legal_model] def jointVenue : LegalModel (CivilAppearance.Record → FactStatus →
    FactStatus → FactStatus → FactStatus → FactStatus × CivilAppearance.Result) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 130, "2"⟩,
       "当事人未提出管辖异议，并应诉答辩或者提出反诉的，视为受诉人民法院有管辖权，但违反级别管辖和专属管辖规定的除外。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨agreement.reading.source, .relatedProvision, "同一法院的两项限制须一致。"⟩,
       ⟨objection.reading.source, .relatedProvision, "沿用已有异议审查分流。"⟩]
     conclusion := "同一法院违反级别或专属管辖时，书面协议和无异议应诉均不能补足该项限制。"
     scopeNote := "限答辩期届满后核实的同一被告记录。迟提的程序效果沿用未决分支。"
     externalFacts := ["答辩期末日和首次异议按期间首日为零的偏移记录，实体应诉认定、反诉和管辖事实均已核清。"] },
   fun r a b w x =>
     (agreement.expected ⟨.ofBool (!r.wrongLevel), .ofBool (!r.exclusiveViolation)⟩ a b w x,
      CivilAppearance.assess r)⟩

theorem common_bar (r : CivilAppearance.Record) (a b w x : FactStatus)
    (h : r.wrongLevel = true ∨ r.exclusiveViolation = true)
    (o : r.firstObjection = none) :
    jointVenue.expected r a b w x = (.negated, .mandatoryBar) := by
  apply Prod.ext
  · have stop (s : FactStatus) : s.and .negated = .negated := by cases s <;> rfl
    cases hl : r.wrongLevel <;> cases he : r.exclusiveViolation <;>
      simp [hl, he, jointVenue, agreement] at h ⊢ <;> apply stop
  · exact (CivilAppearance.mandatory_bar_iff r).mpr ⟨o, h⟩

/-- 没有书面选择仍可能由反诉补足地域管辖。 -/
theorem counterclaim_without_writing (r : CivilAppearance.Record) (a b x : FactStatus)
    (hl : r.wrongLevel = false) (he : r.exclusiveViolation = false) (hv : r.wrongVenue = true) :
    jointVenue.expected { r with firstObjection := none, counterclaim := true } a b .negated x =
      (.negated, .deemed true) := by
  apply Prod.ext
  · change agreement.expected _ a b .negated x = .negated
    cases ha : a.or b <;> simp [agreement, ha, FactStatus.and]
  · exact CivilAppearance.counterclaim_cures_venue r hl he hv

/-- 一段六个月的日历基准。第一段从立案起，获准延长时从核实的原届满日起另算。
不在此函数内加计扣除期间或休假顺延。 -/
@[legal_model] def sixMonths : LegalModel (Ymd → Option Ymd) :=
  ⟨{ source := ⟨⟨.registered "cn_09_003", "2023-09-01", 152, "1"⟩,
       "人民法院适用普通程序审理的案件，应当在立案之日起六个月内审结。有特殊情况需要延长的，经本院院长批准，可以延长六个月；还需要延长的，报请上级人民法院批准。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨counting, .relatedProvision, "以公历月计，不计开始日。"⟩]
     conclusion := "通常审限与首次获准延长的长度均按六个公历月计算。"
     assumptions := ["以对应日为基准，无对应日取月末。"]
     scopeNote := "只算单段基准日，不确定是否批准、实际扣除期间或再次延长的长度。"
     externalFacts := ["立案日或经核准的延长起算基准日。"] },
   fun start => start.addMonthsClamped? 6⟩

theorem invalid_start (start : Ymd) :
    sixMonths.expected start = none ↔ start.valid = false := by
  simp [sixMonths, Ymd.addMonthsClamped?]

/-- 即使目标月没有对应日，年、月合计仍精确前进六个月。 -/
theorem six_calendar_months (s last : Ymd) (h : sixMonths.expected s = some last) :
    (last.year - 1) * 12 + last.month = (s.year - 1) * 12 + s.month + 6 ∧
    last.day = min s.day (daysInMonth last.year last.month) := by
  have valid : s.valid = true := by
    cases v : s.valid with
    | true => rfl
    | false => simp [(invalid_start s).mpr v] at h
  simp [sixMonths, Ymd.addMonthsClamped?, valid] at h
  subst last
  simp [Ymd.valid] at valid
  constructor
  · simp only [Nat.add_sub_cancel]
    omega
  · rfl

example : sixMonths.expected ⟨2024, 8, 31⟩ = some ⟨2025, 2, 28⟩ := by decide
example : sixMonths.expected ⟨2025, 2, 29⟩ = none := by decide

/-- 在有效日期和已核实加计日数下检查单段上限。比较序日前拒绝逆序。
extra 为经核定的不计入期间及适用顺延合计，不重复累计重叠天数。 -/
@[legal_model] def segment : LegalModel (Ymd → Option Nat → Ymd → FactStatus) :=
  ⟨{ source := sixMonths.reading.source
     methods := [.literal, .systematic]
     conclusion := "比较审结日与六个月基准加计后的末日，末日仍在期内。"
     scopeNote := "只核本段时间，不由第一段超期推出最终逾期。"
     externalFacts := ["本段基准日、核准加计日数、审结日。"] },
   fun start extra closed =>
     match sixMonths.expected start, extra with
     | some last, some n =>
       if closed.valid && decide (start.toOrdinal ≤ closed.toOrdinal) then
         if closed.toOrdinal ≤ last.toOrdinal + n then .established else .negated
       else .undetermined
     | _, _ => .undetermined⟩

theorem segment_unknown (s c : Ymd) (e : Option Nat) :
    segment.expected s e c = .undetermined ↔
      s.valid = false ∨ e = none ∨ c.valid = false ∨ c.toOrdinal < s.toOrdinal := by
  rw [← invalid_start s]
  cases h : sixMonths.expected s <;> cases e <;> simp [segment, h]
  cases v : c.valid <;> simp
  split <;> simp

theorem month_edges (s last c : Ymd) (n : Nat) (h : sixMonths.expected s = some last)
    (v : c.valid = true) (ord : s.toOrdinal ≤ c.toOrdinal) :
    (c.toOrdinal + 1 = last.toOrdinal + n → segment.expected s (some n) c = .established) ∧
    (c.toOrdinal = last.toOrdinal + n → segment.expected s (some n) c = .established) ∧
    (c.toOrdinal = last.toOrdinal + n + 1 → segment.expected s (some n) c = .negated) := by
  simp [segment, h, v, ord] <;> omega

/-- 首次延长的许可条件与首次延长后再延所需的上级批准分别核验。 -/
@[legal_model] def extensions : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := sixMonths.reading.source
     methods := [.literal]
     conclusion := "特殊情况需要延长且本院院长批准才可首次延长，再延还需继续延长的必要和上级法院批准。"
     scopeNote := "核审批条件链，不推定已使用许可或再延仍为六个月。"
     externalFacts := ["特殊情况需要延长、本院院长批准、仍需延长、上级法院批准。"] },
   fun special president further higher =>
     let first := special.and president
     (first, first.and (further.and higher))⟩

theorem further_iff (s p f h : FactStatus) :
    (extensions.expected s p f h).2 = .established ↔
      (s = .established ∧ p = .established) ∧ f = .established ∧ h = .established := by
  simp only [extensions, FactStatus.and_eq_established_iff]

theorem president_alone (h : FactStatus) :
    extensions.expected .established .established .established h = (.established, h) := by
  cases h <;> rfl

-- 按本版条款顺序核对，防止相似的保全或管辖条文串款、沿用旧条号。
example :
    [places.reading.source, agreement.reading.source, counting, pendingCase.reading.source,
     beforeCase.reading.source, filing.reading.source, defence.reading.source,
     objection.reading.source, jointVenue.reading.source, sixMonths.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(35, "1"), (35, "1"), (85, "2"), (103, "3"), (104, "2"), (126, "1"),
     (128, "1"), (130, "1"), (130, "2"), (152, "1")] := rfl


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive OrdinaryTrialNormClause where
  | art35_r0
  | art85_r0
  | art85_r1
  | art85_r2
  | art85_r3
  | art103_r0
  | art103_r1
  | art103_r2
  | art103_r3
  | art103_r4
  | art103_r5
  | art104_r0
  | art104_r1
  | art104_r2
  | art104_r3
  | art104_r4
  | art104_r5
  | art126_u0
  | art126_r0
  | art126_r1
  | art128_u0
  | art128_r0
  | art128_r1
  | art128_r2
  | art130_r0
  | art130_r1
  | art130_r2
  | art152_r0
  | art152_r1
  | art152_r2
  deriving DecidableEq

@[legal_model] def cpotArt35R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 35 "1"
    "合同或者其他财产权益纠纷的当事人可以书面协议选择被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地等与争议有实际联系的地点的人民法院管辖，但不得违反本法对级别管辖和专属管辖的规定。").literalModel
    "第35条第1款规定：合同或者其他财产权益纠纷的当事人——可以书面协议选择被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地等与争议有实际联系的地点的人民法院管辖。"
    "仅核对第35条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art35_r0]

@[legal_model] def cpotArt35R0Mapping : LegalModel.EnumerationMapping cpotArt35R0Model :=
  cpotArt35R0Model.mapSingleExplicit "合同或者其他财产权益纠纷的当事人可以书面协议选择被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地等与争议有实际联系的地点的人民法院管辖，但不得违反本法对级别管辖和专属管辖的规定"
  [.art35_r0]

@[norm_projection] def cpotArt35R0Projection : LegalModel.EnumerationProjection cpotArt35R0Model :=
  cpotArt35R0Mapping.statement .permission "合同或者其他财产权益纠纷的当事人"
    (decode := cpotArt35R0Mapping.decodeExact "可以书面协议选择被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地等与争议有实际联系的地点的人民法院管辖"
      "合同或者其他财产权益纠纷的当事人可以书面协议选择被告住所地、合同履行地、合同签订地、原告住所地、标的物所在地等与争议有实际联系的地点的人民法院管辖，但不得违反本法对级别管辖和专属管辖的规定")
    (prerequisites := ["合同或者其他财产权益纠纷"])
    (exceptions := ["不得违反本法对级别管辖和专属管辖的规定"])

@[legal_model] def cpotArt85R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 85 "1"
    "期间包括法定期间和人民法院指定的期间。").literalModel
    "第85条第1款规定：期间——包括法定期间和人民法院指定的期间。"
    "仅核对第85条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art85_r0]

@[legal_model] def cpotArt85R0Mapping : LegalModel.EnumerationMapping cpotArt85R0Model :=
  cpotArt85R0Model.mapSingleExplicit "期间包括法定期间和人民法院指定的期间" [.art85_r0]

@[norm_projection] def cpotArt85R0Projection : LegalModel.EnumerationProjection cpotArt85R0Model :=
  cpotArt85R0Mapping.statement .composition "期间"
    (decode := cpotArt85R0Mapping.decodeExact "包括法定期间和人民法院指定的期间"
      "期间包括法定期间和人民法院指定的期间")

@[legal_model] def cpotArt85R1Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 85 "2"
    "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。").literalModel
    "第85条第2款规定：期间——以时、日、月、年计算；期间开始的时和日不计算在期间内。"
    "仅核对第85条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art85_r1]

@[legal_model] def cpotArt85R1Mapping : LegalModel.EnumerationMapping cpotArt85R1Model :=
  cpotArt85R1Model.mapSingleExplicit "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内" [.art85_r1]

@[norm_projection] def cpotArt85R1Projection : LegalModel.EnumerationProjection cpotArt85R1Model :=
  cpotArt85R1Mapping.statement .procedure "期间"
    (decode := cpotArt85R1Mapping.decodeExact "以时、日、月、年计算；期间开始的时和日不计算在期间内"
      "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内")

@[legal_model] def cpotArt85R2Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 85 "3"
    "期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期。").literalModel
    "第85条第3款规定：期间届满的最后一日——是法定休假日的，以法定休假日后的第一日为期间届满的日期。"
    "仅核对第85条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art85_r2]

@[legal_model] def cpotArt85R2Mapping : LegalModel.EnumerationMapping cpotArt85R2Model :=
  cpotArt85R2Model.mapSingleExplicit "期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期" [.art85_r2]

@[norm_projection] def cpotArt85R2Projection : LegalModel.EnumerationProjection cpotArt85R2Model :=
  cpotArt85R2Mapping.statement .procedure "期间届满的最后一日"
    (decode := cpotArt85R2Mapping.decodeExact "是法定休假日的，以法定休假日后的第一日为期间届满的日期"
      "期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期")
    (prerequisites := ["期间届满的最后一日是法定休假日"])
    (proceduralTiming := some "法定休假日后的第一日")

@[legal_model] def cpotArt85R3Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 85 "4"
    "期间不包括在途时间，诉讼文书在期满前交邮的，不算过期。").literalModel
    "第85条第4款规定：期间——不包括在途时间；诉讼文书在期满前交邮的，不算过期。"
    "仅核对第85条第4款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art85_r3]

@[legal_model] def cpotArt85R3Mapping : LegalModel.EnumerationMapping cpotArt85R3Model :=
  cpotArt85R3Model.mapSingleExplicit "期间不包括在途时间，诉讼文书在期满前交邮的，不算过期" [.art85_r3]

@[norm_projection] def cpotArt85R3Projection : LegalModel.EnumerationProjection cpotArt85R3Model :=
  cpotArt85R3Mapping.statement .procedure "期间"
    (decode := cpotArt85R3Mapping.decodeExact "不包括在途时间；诉讼文书在期满前交邮的，不算过期"
      "期间不包括在途时间，诉讼文书在期满前交邮的，不算过期")
    (prerequisites := ["诉讼文书在期满前交邮"])
    (proceduralTiming := some "期满前")

@[legal_model] def cpotArt103R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 103 "1"
    "人民法院对于可能因当事人一方的行为或者其他原因，使判决难以执行或者造成当事人其他损害的案件，根据对方当事人的申请，可以裁定对其财产进行保全、责令其作出一定行为或者禁止其作出一定行为；").literalModel
    "第103条第1款规定：人民法院——根据对方当事人的申请，可以裁定对其财产进行保全、责令其作出一定行为或者禁止其作出一定行为。"
    "仅核对第103条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art103_r0]

@[legal_model] def cpotArt103R0Mapping : LegalModel.EnumerationMapping cpotArt103R0Model :=
  cpotArt103R0Model.mapSingleExplicit "人民法院对于可能因当事人一方的行为或者其他原因，使判决难以执行或者造成当事人其他损害的案件，根据对方当事人的申请，可以裁定对其财产进行保全、责令其作出一定行为或者禁止其作出一定行为"
  [.art103_r0]

@[norm_projection] def cpotArt103R0Projection : LegalModel.EnumerationProjection cpotArt103R0Model :=
  cpotArt103R0Mapping.statement .authority "人民法院"
    (decode := cpotArt103R0Mapping.decodeExact "根据对方当事人的申请，可以裁定对其财产进行保全、责令其作出一定行为或者禁止其作出一定行为"
      "人民法院对于可能因当事人一方的行为或者其他原因，使判决难以执行或者造成当事人其他损害的案件，根据对方当事人的申请，可以裁定对其财产进行保全、责令其作出一定行为或者禁止其作出一定行为")
    (prerequisites := ["可能因当事人一方的行为或者其他原因，使判决难以执行或者造成当事人其他损害的案件", "根据对方当事人的申请"])

@[legal_model] def cpotArt103R1Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 103 "1"
    "当事人没有提出申请的，人民法院在必要时也可以裁定采取保全措施。").literalModel
    "第103条第1款规定：人民法院——在必要时也可以裁定采取保全措施。"
    "仅核对第103条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art103_r1]

@[legal_model] def cpotArt103R1Mapping : LegalModel.EnumerationMapping cpotArt103R1Model :=
  cpotArt103R1Model.mapSingleExplicit "当事人没有提出申请的，人民法院在必要时也可以裁定采取保全措施" [.art103_r1]

@[norm_projection] def cpotArt103R1Projection : LegalModel.EnumerationProjection cpotArt103R1Model :=
  cpotArt103R1Mapping.statement .authority "人民法院"
    (decode := cpotArt103R1Mapping.decodeExact "在必要时也可以裁定采取保全措施"
      "当事人没有提出申请的，人民法院在必要时也可以裁定采取保全措施")
    (prerequisites := ["当事人没有提出申请", "必要时"])

@[legal_model] def cpotArt103R2Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 103 "2"
    "人民法院采取保全措施，可以责令申请人提供担保，").literalModel
    "第103条第2款规定：人民法院——采取保全措施，可以责令申请人提供担保。"
    "仅核对第103条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art103_r2]

@[legal_model] def cpotArt103R2Mapping : LegalModel.EnumerationMapping cpotArt103R2Model :=
  cpotArt103R2Model.mapSingleExplicit "人民法院采取保全措施，可以责令申请人提供担保" [.art103_r2]

@[norm_projection] def cpotArt103R2Projection : LegalModel.EnumerationProjection cpotArt103R2Model :=
  cpotArt103R2Mapping.statement .authority "人民法院"
    (decode := cpotArt103R2Mapping.decodeExact "采取保全措施，可以责令申请人提供担保"
      "人民法院采取保全措施，可以责令申请人提供担保")
    (prerequisites := ["采取保全措施"])

@[legal_model] def cpotArt103R3Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 103 "2"
    "申请人不提供担保的，裁定驳回申请。").literalModel
    "第103条第2款规定：人民法院——申请人不提供担保的，裁定驳回申请。"
    "仅核对第103条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art103_r3]

@[legal_model] def cpotArt103R3Mapping : LegalModel.EnumerationMapping cpotArt103R3Model :=
  cpotArt103R3Model.mapSingleExplicit "申请人不提供担保的，裁定驳回申请" [.art103_r3]

@[norm_projection] def cpotArt103R3Projection : LegalModel.EnumerationProjection cpotArt103R3Model :=
  cpotArt103R3Mapping.statement .procedure "人民法院"
    (decode := cpotArt103R3Mapping.decodeExact "申请人不提供担保的，裁定驳回申请"
      "申请人不提供担保的，裁定驳回申请")
    (prerequisites := ["申请人不提供担保"])

@[legal_model] def cpotArt103R4Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 103 "3"
    "人民法院接受申请后，对情况紧急的，必须在四十八小时内作出裁定；").literalModel
    "第103条第3款规定：人民法院——对情况紧急的，必须在四十八小时内作出裁定。"
    "仅核对第103条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art103_r4]

@[legal_model] def cpotArt103R4Mapping : LegalModel.EnumerationMapping cpotArt103R4Model :=
  cpotArt103R4Model.mapSingleExplicit "人民法院接受申请后，对情况紧急的，必须在四十八小时内作出裁定" [.art103_r4]

@[norm_projection] def cpotArt103R4Projection : LegalModel.EnumerationProjection cpotArt103R4Model :=
  cpotArt103R4Mapping.statement .duty "人民法院"
    (decode := cpotArt103R4Mapping.decodeExact "对情况紧急的，必须在四十八小时内作出裁定"
      "人民法院接受申请后，对情况紧急的，必须在四十八小时内作出裁定")
    (prerequisites := ["接受申请后", "情况紧急"])
    (proceduralTiming := some "四十八小时内")
    (quantityConstraint := some "四十八小时")

@[legal_model] def cpotArt103R5Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 103 "3"
    "裁定采取保全措施的，应当立即开始执行。").literalModel
    "第103条第3款规定：人民法院——裁定采取保全措施的，应当立即开始执行。"
    "仅核对第103条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art103_r5]

@[legal_model] def cpotArt103R5Mapping : LegalModel.EnumerationMapping cpotArt103R5Model :=
  cpotArt103R5Model.mapSingleExplicit "裁定采取保全措施的，应当立即开始执行" [.art103_r5]

@[norm_projection] def cpotArt103R5Projection : LegalModel.EnumerationProjection cpotArt103R5Model :=
  cpotArt103R5Mapping.statement .duty "人民法院"
    (decode := cpotArt103R5Mapping.decodeExact "裁定采取保全措施的，应当立即开始执行"
      "裁定采取保全措施的，应当立即开始执行")
    (prerequisites := ["裁定采取保全措施"])
    (proceduralTiming := some "立即")

@[legal_model] def cpotArt104R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 104 "1"
    "利害关系人因情况紧急，不立即申请保全将会使其合法权益受到难以弥补的损害的，可以在提起诉讼或者申请仲裁前向被保全财产所在地、被申请人住所地或者对案件有管辖权的人民法院申请采取保全措施。").literalModel
    "第104条第1款规定：利害关系人——可以在提起诉讼或者申请仲裁前向被保全财产所在地、被申请人住所地或者对案件有管辖权的人民法院申请采取保全措施。"
    "仅核对第104条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art104_r0]

@[legal_model] def cpotArt104R0Mapping : LegalModel.EnumerationMapping cpotArt104R0Model :=
  cpotArt104R0Model.mapSingleExplicit "利害关系人因情况紧急，不立即申请保全将会使其合法权益受到难以弥补的损害的，可以在提起诉讼或者申请仲裁前向被保全财产所在地、被申请人住所地或者对案件有管辖权的人民法院申请采取保全措施"
  [.art104_r0]

@[norm_projection] def cpotArt104R0Projection : LegalModel.EnumerationProjection cpotArt104R0Model :=
  cpotArt104R0Mapping.statement .permission "利害关系人"
    (decode := cpotArt104R0Mapping.decodeExact "可以在提起诉讼或者申请仲裁前向被保全财产所在地、被申请人住所地或者对案件有管辖权的人民法院申请采取保全措施"
      "利害关系人因情况紧急，不立即申请保全将会使其合法权益受到难以弥补的损害的，可以在提起诉讼或者申请仲裁前向被保全财产所在地、被申请人住所地或者对案件有管辖权的人民法院申请采取保全措施")
    (prerequisites := ["因情况紧急，不立即申请保全将会使其合法权益受到难以弥补的损害"])
    (proceduralTiming := some "提起诉讼或者申请仲裁前")

@[legal_model] def cpotArt104R1Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 104 "1"
    "申请人应当提供担保，").literalModel
    "第104条第1款规定：申请人——应当提供担保。"
    "仅核对第104条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art104_r1]

@[legal_model] def cpotArt104R1Mapping : LegalModel.EnumerationMapping cpotArt104R1Model :=
  cpotArt104R1Model.mapSingleExplicit "申请人应当提供担保" [.art104_r1]

@[norm_projection] def cpotArt104R1Projection : LegalModel.EnumerationProjection cpotArt104R1Model :=
  cpotArt104R1Mapping.statement .duty "申请人"
    (decode := cpotArt104R1Mapping.decodeExact "应当提供担保"
      "申请人应当提供担保")
    (prerequisites := ["申请采取保全措施"])

@[legal_model] def cpotArt104R2Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 104 "1"
    "不提供担保的，裁定驳回申请。").literalModel
    "第104条第1款规定：人民法院——不提供担保的，裁定驳回申请。"
    "仅核对第104条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art104_r2]

@[legal_model] def cpotArt104R2Mapping : LegalModel.EnumerationMapping cpotArt104R2Model :=
  cpotArt104R2Model.mapSingleExplicit "不提供担保的，裁定驳回申请" [.art104_r2]

@[norm_projection] def cpotArt104R2Projection : LegalModel.EnumerationProjection cpotArt104R2Model :=
  cpotArt104R2Mapping.statement .procedure "人民法院"
    (decode := cpotArt104R2Mapping.decodeExact "不提供担保的，裁定驳回申请"
      "不提供担保的，裁定驳回申请")
    (prerequisites := ["申请人不提供担保"])

@[legal_model] def cpotArt104R3Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 104 "2"
    "人民法院接受申请后，必须在四十八小时内作出裁定；").literalModel
    "第104条第2款规定：人民法院——必须在四十八小时内作出裁定。"
    "仅核对第104条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art104_r3]

@[legal_model] def cpotArt104R3Mapping : LegalModel.EnumerationMapping cpotArt104R3Model :=
  cpotArt104R3Model.mapSingleExplicit "人民法院接受申请后，必须在四十八小时内作出裁定" [.art104_r3]

@[norm_projection] def cpotArt104R3Projection : LegalModel.EnumerationProjection cpotArt104R3Model :=
  cpotArt104R3Mapping.statement .duty "人民法院"
    (decode := cpotArt104R3Mapping.decodeExact "必须在四十八小时内作出裁定"
      "人民法院接受申请后，必须在四十八小时内作出裁定")
    (prerequisites := ["接受申请后"])
    (proceduralTiming := some "四十八小时内")
    (quantityConstraint := some "四十八小时")

@[legal_model] def cpotArt104R4Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 104 "2"
    "裁定采取保全措施的，应当立即开始执行。").literalModel
    "第104条第2款规定：人民法院——裁定采取保全措施的，应当立即开始执行。"
    "仅核对第104条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art104_r4]

@[legal_model] def cpotArt104R4Mapping : LegalModel.EnumerationMapping cpotArt104R4Model :=
  cpotArt104R4Model.mapSingleExplicit "裁定采取保全措施的，应当立即开始执行" [.art104_r4]

@[norm_projection] def cpotArt104R4Projection : LegalModel.EnumerationProjection cpotArt104R4Model :=
  cpotArt104R4Mapping.statement .duty "人民法院"
    (decode := cpotArt104R4Mapping.decodeExact "裁定采取保全措施的，应当立即开始执行"
      "裁定采取保全措施的，应当立即开始执行")
    (prerequisites := ["裁定采取保全措施"])
    (proceduralTiming := some "立即")

@[legal_model] def cpotArt104R5Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 104 "3"
    "申请人在人民法院采取保全措施后三十日内不依法提起诉讼或者申请仲裁的，人民法院应当解除保全。").literalModel
    "第104条第3款规定：人民法院——应当解除保全。"
    "仅核对第104条第3款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art104_r5]

@[legal_model] def cpotArt104R5Mapping : LegalModel.EnumerationMapping cpotArt104R5Model :=
  cpotArt104R5Model.mapSingleExplicit "申请人在人民法院采取保全措施后三十日内不依法提起诉讼或者申请仲裁的，人民法院应当解除保全" [.art104_r5]

@[norm_projection] def cpotArt104R5Projection : LegalModel.EnumerationProjection cpotArt104R5Model :=
  cpotArt104R5Mapping.statement .duty "人民法院"
    (decode := cpotArt104R5Mapping.decodeExact "应当解除保全"
      "申请人在人民法院采取保全措施后三十日内不依法提起诉讼或者申请仲裁的，人民法院应当解除保全")
    (prerequisites := ["申请人在人民法院采取保全措施后三十日内不依法提起诉讼或者申请仲裁"])
    (proceduralTiming := some "三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def cpotArt126U0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 126 "1"
    "对符合本法第一百二十二条的起诉，必须受理。符合起诉条件的，应当在七日内立案，并通知当事人；不符合起诉条件的，应当在七日内作出裁定书，不予受理；").literalModel
    "第126条第1款（项）原文规范内容：对符合本法第一百二十二条的起诉，必须受理。符合起诉条件的，应当在七日内立案，并通知当事人；不符合起诉条件的，应当在七日内作出裁定书，不予受理。"
    "补齐第126条第1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art126_u0]

@[legal_model] def cpotArt126U0Mapping : LegalModel.EnumerationMapping cpotArt126U0Model :=
  cpotArt126U0Model.mapSingleExplicit "对符合本法第一百二十二条的起诉，必须受理。符合起诉条件的，应当在七日内立案，并通知当事人；不符合起诉条件的，应当在七日内作出裁定书，不予受理"
  [.art126_u0]

@[legal_model] def cpotArt126R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 126 "1"
    "人民法院应当保障当事人依照法律规定享有的起诉权利。").literalModel
    "第126条第1款规定：人民法院——保障当事人起诉权利；对符合起诉条件的起诉必须受理并在七日内立案；不符合的七日内裁定不予受理。"
    "仅核对第126条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art126_r0]

@[legal_model] def cpotArt126R0Mapping : LegalModel.EnumerationMapping cpotArt126R0Model :=
  cpotArt126R0Model.mapSingleExplicit "人民法院应当保障当事人依照法律规定享有的起诉权利" [.art126_r0]

@[norm_projection] def cpotArt126R0Projection : LegalModel.EnumerationProjection cpotArt126R0Model :=
  cpotArt126R0Mapping.statement .duty "人民法院"
    (decode := cpotArt126R0Mapping.decodeExact "保障当事人起诉权利；对符合起诉条件的起诉必须受理并在七日内立案；不符合的七日内裁定不予受理"
      "人民法院应当保障当事人依照法律规定享有的起诉权利")
    (prerequisites := ["当事人起诉"])
    (proceduralTiming := some "七日内")

@[legal_model] def cpotArt126R1Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 126 "1"
    "原告对裁定不服的，可以提起上诉。").literalModel
    "第126条第1款规定：原告——对不予受理裁定不服的，可以提起上诉。"
    "仅核对第126条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art126_r1]

@[legal_model] def cpotArt126R1Mapping : LegalModel.EnumerationMapping cpotArt126R1Model :=
  cpotArt126R1Model.mapSingleExplicit "原告对裁定不服的，可以提起上诉" [.art126_r1]

@[norm_projection] def cpotArt126R1Projection : LegalModel.EnumerationProjection cpotArt126R1Model :=
  cpotArt126R1Mapping.statement .right "原告"
    (decode := cpotArt126R1Mapping.decodeExact "对不予受理裁定不服的，可以提起上诉"
      "原告对裁定不服的，可以提起上诉")
    (prerequisites := ["原告对不予受理裁定不服"])

@[legal_model] def cpotArt128U0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 128 "1"
    "答辩状应当记明被告的姓名、性别、年龄、民族、职业、工作单位、住所、联系方式；法人或者其他组织的名称、住所和法定代表人或者主要负责人的姓名、职务、联系方式。人民法院应当在收到答辩状之日起五日内将答辩状副本发送原告。").literalModel
    "第128条第1款（项）原文规范内容：答辩状应当记明被告的姓名、性别、年龄、民族、职业、工作单位、住所、联系方式；法人或者其他组织的名称、住所和法定代表人或者主要负责人的姓名、职务、联系方式。人民法院应当在收到答辩状之日起五日内将答辩状副本发送原告。"
    "补齐第128条第1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art128_u0]

@[legal_model] def cpotArt128U0Mapping : LegalModel.EnumerationMapping cpotArt128U0Model :=
  cpotArt128U0Model.mapSingleExplicit "答辩状应当记明被告的姓名、性别、年龄、民族、职业、工作单位、住所、联系方式；法人或者其他组织的名称、住所和法定代表人或者主要负责人的姓名、职务、联系方式。人民法院应当在收到答辩状之日起五日内将答辩状副本发送原告"
  [.art128_u0]

@[legal_model] def cpotArt128R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 128 "1"
    "人民法院应当在立案之日起五日内将起诉状副本发送被告，被告应当在收到之日起十五日内提出答辩状。").literalModel
    "第128条第1款规定：人民法院——在立案之日起五日内将起诉状副本发送被告；在收到答辩状之日起五日内将答辩状副本发送原告。"
    "仅核对第128条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art128_r0]

@[legal_model] def cpotArt128R0Mapping : LegalModel.EnumerationMapping cpotArt128R0Model :=
  cpotArt128R0Model.mapSingleExplicit "人民法院应当在立案之日起五日内将起诉状副本发送被告，被告应当在收到之日起十五日内提出答辩状" [.art128_r0]

@[norm_projection] def cpotArt128R0Projection : LegalModel.EnumerationProjection cpotArt128R0Model :=
  cpotArt128R0Mapping.statement .duty "人民法院"
    (decode := cpotArt128R0Mapping.decodeExact "在立案之日起五日内将起诉状副本发送被告；在收到答辩状之日起五日内将答辩状副本发送原告"
      "人民法院应当在立案之日起五日内将起诉状副本发送被告，被告应当在收到之日起十五日内提出答辩状")
    (prerequisites := ["立案"])
    (proceduralTiming := some "五日内")

@[legal_model] def cpotArt128R1Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 128 "1"
    "被告应当在收到之日起十五日内提出答辩状。").literalModel
    "第128条第1款规定：被告——在收到起诉状副本之日起十五日内提出答辩状，并记明法定事项。"
    "仅核对第128条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art128_r1]

@[legal_model] def cpotArt128R1Mapping : LegalModel.EnumerationMapping cpotArt128R1Model :=
  cpotArt128R1Model.mapSingleExplicit "被告应当在收到之日起十五日内提出答辩状" [.art128_r1]

@[norm_projection] def cpotArt128R1Projection : LegalModel.EnumerationProjection cpotArt128R1Model :=
  cpotArt128R1Mapping.statement .duty "被告"
    (decode := cpotArt128R1Mapping.decodeExact "在收到起诉状副本之日起十五日内提出答辩状，并记明法定事项"
      "被告应当在收到之日起十五日内提出答辩状")
    (prerequisites := ["收到起诉状副本"])
    (proceduralTiming := some "十五日内")

@[legal_model] def cpotArt128R2Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 128 "2"
    "被告不提出答辩状的，不影响人民法院审理。").literalModel
    "第128条第2款规定：被告——不提出答辩状不影响人民法院审理。"
    "仅核对第128条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art128_r2]

@[legal_model] def cpotArt128R2Mapping : LegalModel.EnumerationMapping cpotArt128R2Model :=
  cpotArt128R2Model.mapSingleExplicit "被告不提出答辩状的，不影响人民法院审理" [.art128_r2]

@[norm_projection] def cpotArt128R2Projection : LegalModel.EnumerationProjection cpotArt128R2Model :=
  cpotArt128R2Mapping.statement .other "被告"
    (decode := cpotArt128R2Mapping.decodeExact "不提出答辩状不影响人民法院审理"
      "被告不提出答辩状的，不影响人民法院审理")
    (prerequisites := ["被告不提出答辩状"])

@[legal_model] def cpotArt130R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 130 "1"
    "人民法院受理案件后，当事人对管辖权有异议的，应当在提交答辩状期间提出。").literalModel
    "第130条第1款规定：当事人——对管辖权有异议的，应当在提交答辩状期间提出。"
    "仅核对第130条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art130_r0]

@[legal_model] def cpotArt130R0Mapping : LegalModel.EnumerationMapping cpotArt130R0Model :=
  cpotArt130R0Model.mapSingleExplicit "人民法院受理案件后，当事人对管辖权有异议的，应当在提交答辩状期间提出" [.art130_r0]

@[norm_projection] def cpotArt130R0Projection : LegalModel.EnumerationProjection cpotArt130R0Model :=
  cpotArt130R0Mapping.statement .duty "当事人"
    (decode := cpotArt130R0Mapping.decodeExact "对管辖权有异议的，应当在提交答辩状期间提出"
      "人民法院受理案件后，当事人对管辖权有异议的，应当在提交答辩状期间提出")
    (prerequisites := ["人民法院受理案件后", "当事人对管辖权有异议"])
    (proceduralTiming := some "提交答辩状期间")

@[legal_model] def cpotArt130R1Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 130 "1"
    "人民法院对当事人提出的异议，应当审查。异议成立的，裁定将案件移送有管辖权的人民法院；异议不成立的，裁定驳回。").literalModel
    "第130条第1款规定：人民法院——对当事人提出的管辖权异议进行审查，异议成立的裁定移送，不成立的裁定驳回。"
    "仅核对第130条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art130_r1]

@[legal_model] def cpotArt130R1Mapping : LegalModel.EnumerationMapping cpotArt130R1Model :=
  cpotArt130R1Model.mapSingleExplicit "人民法院对当事人提出的异议，应当审查。异议成立的，裁定将案件移送有管辖权的人民法院；异议不成立的，裁定驳回" [.art130_r1]

@[norm_projection] def cpotArt130R1Projection : LegalModel.EnumerationProjection cpotArt130R1Model :=
  cpotArt130R1Mapping.statement .authority "人民法院"
    (decode := cpotArt130R1Mapping.decodeExact "对当事人提出的管辖权异议进行审查，异议成立的裁定移送，不成立的裁定驳回"
      "人民法院对当事人提出的异议，应当审查。异议成立的，裁定将案件移送有管辖权的人民法院；异议不成立的，裁定驳回")
    (prerequisites := ["当事人提出管辖权异议"])

@[legal_model] def cpotArt130R2Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 130 "2"
    "当事人未提出管辖异议，并应诉答辩或者提出反诉的，视为受诉人民法院有管辖权，但违反级别管辖和专属管辖规定的除外。").literalModel
    "第130条第2款规定：当事人——未提出管辖异议并应诉答辩或者提出反诉的，视为受诉人民法院有管辖权。"
    "仅核对第130条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art130_r2]

@[legal_model] def cpotArt130R2Mapping : LegalModel.EnumerationMapping cpotArt130R2Model :=
  cpotArt130R2Model.mapSingleExplicit "当事人未提出管辖异议，并应诉答辩或者提出反诉的，视为受诉人民法院有管辖权，但违反级别管辖和专属管辖规定的除外" [.art130_r2]

@[norm_projection] def cpotArt130R2Projection : LegalModel.EnumerationProjection cpotArt130R2Model :=
  cpotArt130R2Mapping.statement .other "当事人"
    (decode := cpotArt130R2Mapping.decodeExact "未提出管辖异议并应诉答辩或者提出反诉的，视为受诉人民法院有管辖权"
      "当事人未提出管辖异议，并应诉答辩或者提出反诉的，视为受诉人民法院有管辖权，但违反级别管辖和专属管辖规定的除外")
    (prerequisites := ["当事人未提出管辖异议", "应诉答辩或者提出反诉"])
    (exceptions := ["违反级别管辖和专属管辖规定"])

@[legal_model] def cpotArt152R0Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 152 "1"
    "人民法院适用普通程序审理的案件，应当在立案之日起六个月内审结。").literalModel
    "第152条第1款规定：人民法院——在立案之日起六个月内审结案件。"
    "仅核对第152条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art152_r0]

@[legal_model] def cpotArt152R0Mapping : LegalModel.EnumerationMapping cpotArt152R0Model :=
  cpotArt152R0Model.mapSingleExplicit "人民法院适用普通程序审理的案件，应当在立案之日起六个月内审结" [.art152_r0]

@[norm_projection] def cpotArt152R0Projection : LegalModel.EnumerationProjection cpotArt152R0Model :=
  cpotArt152R0Mapping.statement .duty "人民法院"
    (decode := cpotArt152R0Mapping.decodeExact "在立案之日起六个月内审结案件"
      "人民法院适用普通程序审理的案件，应当在立案之日起六个月内审结")
    (prerequisites := ["适用普通程序审理的案件"])
    (proceduralTiming := some "立案之日起六个月内")
    (quantityConstraint := some "六个月")

@[legal_model] def cpotArt152R1Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 152 "1"
    "有特殊情况需要延长的，经本院院长批准，可以延长六个月").literalModel
    "第152条第1款规定：人民法院——延长审理期限六个月。"
    "仅核对第152条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art152_r1]

@[legal_model] def cpotArt152R1Mapping : LegalModel.EnumerationMapping cpotArt152R1Model :=
  cpotArt152R1Model.mapSingleExplicit "有特殊情况需要延长的，经本院院长批准，可以延长六个月" [.art152_r1]

@[norm_projection] def cpotArt152R1Projection : LegalModel.EnumerationProjection cpotArt152R1Model :=
  cpotArt152R1Mapping.statement .permission "人民法院"
    (decode := cpotArt152R1Mapping.decodeExact "延长审理期限六个月"
      "有特殊情况需要延长的，经本院院长批准，可以延长六个月")
    (prerequisites := ["有特殊情况需要延长", "经本院院长批准"])
    (quantityConstraint := some "六个月")

@[legal_model] def cpotArt152R2Model : LegalModel (List OrdinaryTrialNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_003", "2023-09-01"⟩ 152 "1"
    "还需要延长的，报请上级人民法院批准。").literalModel
    "第152条第1款规定：人民法院——报请上级人民法院批准延长审理期限。"
    "仅核对第152条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art152_r2]

@[legal_model] def cpotArt152R2Mapping : LegalModel.EnumerationMapping cpotArt152R2Model :=
  cpotArt152R2Model.mapSingleExplicit "还需要延长的，报请上级人民法院批准" [.art152_r2]

@[norm_projection] def cpotArt152R2Projection : LegalModel.EnumerationProjection cpotArt152R2Model :=
  cpotArt152R2Mapping.statement .procedure "人民法院"
    (decode := cpotArt152R2Mapping.decodeExact "报请上级人民法院批准延长审理期限"
      "还需要延长的，报请上级人民法院批准")
    (prerequisites := ["还需要延长"])

end CnLaw.Semantics.CivilProcedure.OrdinaryTrial
