import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 报刊投稿、转载与修改的权限边界
《中华人民共和国著作权法》2020年第三次修正，2021年6月1日起施行，第35、36条。
https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html
《中华人民共和国民法典》2021年1月1日起施行，第201、203、204条。
https://www.court.gov.cn/zixun/xiangqing/233181.html

依次核对著作权人能否另投、其他报刊转载时有无本款依据及付酬义务、
出版者修改作品是否取得本条许可。作者与著作权人须分别核实。
-/
namespace CnLaw.Semantics.PressSubmissions
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 第35条第1款的默认期间。只处理已确认的原收稿方，journal 为真表示期刊社，
为假表示报社。sent 为发出日，event 为核查日或刊登决定通知的实际收到日。
末日 clock 为（事件分钟，适用截止分钟），从零时算起，1440 表示二十四时。 -/
@[legal_model] def submissionWindow (journal : Bool) (sent event : Ymd)
    (sched : DaySchedule) (clock : Option (Nat × Nat)) : TimeOutcome DeadlineStatus :=
  (computePeriodEnd sent (.days (if journal then 30 else 15)) .excludeStartDay
    .rolloverToNextWorkday sched).bind fun last => checkDeadline sent last event clock

@[legal_model] def windowRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 35, "1"⟩
                quotation := "著作权人向报社、期刊社投稿的，自稿件发出之日起十五日内未收到报社通知决定刊登的，或者自稿件发出之日起三十日内未收到期刊社通知决定刊登的，可以将同一作品向其他报社、期刊社投稿。双方另有约定的除外。" }
    supporting := [
      ⟨{ provision := ⟨.registered "cn_03_001", "2020-05-28", 201, "1"⟩
         quotation := "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。" },
       .relatedProvision, "按日计，从发稿次日计数。"⟩,
      ⟨{ provision := ⟨.registered "cn_03_001", "2020-05-28", 203, "1"⟩
         quotation := "期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。" },
       .relatedProvision, "只对末日作法定休假日顺延。"⟩,
      ⟨{ provision := ⟨.registered "cn_03_001", "2020-05-28", 203, "2"⟩
         quotation := "期间的最后一日的截止时间为二十四时；有业务时间的，停止业务活动的时间为截止时间。" },
       .relatedProvision, "核对末日时刻，等于截止时仍在期间内。"⟩,
      ⟨{ provision := ⟨.registered "cn_03_001", "2020-05-28", 204, "1"⟩
         quotation := "期间的计算方法依照本法的规定，但是法律另有规定或者当事人另有约定的除外。" },
       .relatedProvision, "本计算仅给出一般规则下的比较基准。"⟩]
    methods := [.literal, .systematic]
    conclusion := "原收稿方决定十五日或三十日。按民事期间通则比较事件时点与顺延后的末日。"
    scopeNote := "仅算默认期间。另有约定时不据此肯定另投权。"
    assumptions := ["将发出日作为起算事件日，适用民事期间一般算法，未假定特别计日规则。"]
    externalFacts := ["原收稿方、发稿日、实际收到通知或核查的时点、法定休假表及适用截止时间。"] }
  submissionWindow

/-- 两个原始末日都是工作日时，分别以发出日后第十五日、第三十日为界。
同一核查时点与同一日历下，原收稿方决定使用哪个末日。 -/
theorem ordinary_windows (s event d15 d30 : Ymd) (sched : DaySchedule)
    (clock : Option (Nat × Nat)) (hs : s.valid = true)
    (h15 : s.addDays? 15 = some d15) (h30 : s.addDays? 30 = some d30)
    (v15 : d15.valid = true) (v30 : d30.valid = true)
    (w15 : sched d15 = .workday) (w30 : sched d30 = .workday) :
    submissionWindow false s event sched clock = checkDeadline s d15 event clock ∧
    submissionWindow true s event sched clock = checkDeadline s d30 event clock := by
  have h (n : Nat) (d : Ymd) (hd : s.addDays? (n + 1) = some d)
      (hv : d.valid = true) (hw : sched d = .workday) :
      computePeriodEnd s (.days (n + 1)) .excludeStartDay .rolloverToNextWorkday sched =
        .determined d := by
    simp [computePeriodEnd, computeRawPeriodEnd, hs, hd, adjustForHoliday_workday_unchanged hv hw]
  constructor
  · change (computePeriodEnd s (.days (14 + 1)) .excludeStartDay .rolloverToNextWorkday sched).bind
        (fun last => checkDeadline s last event clock) = _
    rw [h 14 d15 h15 v15 w15]
    rfl
  · change (computePeriodEnd s (.days (29 + 1)) .excludeStartDay .rolloverToNextWorkday sched).bind
        (fun last => checkDeadline s last event clock) = _
    rw [h 29 d30 h30 v30 w30]
    rfl

/-- 即使前面日期资料齐全，末日截止时刻缺证仍须待核。 -/
theorem last_day_clock_required (j : Bool) (s last : Ymd) (sched : DaySchedule)
    (h : computePeriodEnd s (.days (if j then 30 else 15)) .excludeStartDay
      .rolloverToNextWorkday sched = .determined last)
    (hs : s.valid = true) (hl : last.valid = true) (ho : s.le last = true) :
    submissionWindow j s last sched none = .unknown .missingLastDayClock := by
  rw [submissionWindow, h]
  exact checkDeadline_last_day_requires_clock hs hl ho

/-- 核查时点用 submissionWindow 计算。notice 是期间内收到决定刊登通知的事实，
不含普通收稿回执；未查到记录应填待核。agreement 指双方就另投另有适用约定。 -/
@[legal_model] def otherSubmission (window : TimeOutcome DeadlineStatus)
    (notice agreement : FactStatus) : FactStatus :=
  let expired : FactStatus := match window with
    | .determined .expired => .established
    | .determined .timely => .negated
    | .unknown _ => .undetermined
  (expired.and notice.not).and agreement.not

@[legal_model] def submissionRule := LegalModel.mk
  { source := windowRule.reading.source
    methods := [.literal]
    conclusion := "届满仍未收到决定刊登的通知且排除另约，才肯定本款默认另投许可。"
    scopeNote := "仅限著作权人将同一作品另投其他报社或期刊社。排除默认许可时仍需另查约定或其他依据。"
    externalFacts := ["核查时点的期间状态、期内是否实际收到决定刊登的通知、是否另有适用约定。"] }
  otherSubmission

theorem other_submission_iff (w : TimeOutcome DeadlineStatus) (n a : FactStatus) :
    otherSubmission w n a = .established ↔
      w = .determined .expired ∧ n = .negated ∧ a = .negated := by
  cases w with
  | unknown r => cases n <;> cases a <;> simp [otherSubmission, FactStatus.not, FactStatus.and]
  | determined d => cases d <;> cases n <;> cases a <;> decide

/-- 即使日历待核，另有约定也排除本款默认路径，不判断协议允许还是禁止另投。 -/
theorem exception_blocks (w : TimeOutcome DeadlineStatus) (n : FactStatus) :
    otherSubmission w n .established = .negated := by
  have h (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  exact h _

theorem uncertain_receipt (a : FactStatus) :
    otherSubmission (.determined .expired) .undetermined a = .undetermined ↔
      a ≠ .established := by cases a <;> decide

/-- 第35条第2款，同一作品和拟议使用。published 指作品已经刊登，bar 指著作权人
声明禁止此次转载或摘编，used 指其他报刊已经实施本款所列使用。
依次输出本款许可和依该许可实际使用时的付酬义务。 -/
@[legal_model] def reuse (published bar used : FactStatus) : FactStatus × FactStatus :=
  let permitted := published.and bar.not
  (permitted, permitted.and used)

@[legal_model] def reuseRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 35, "2"⟩
                quotation := "作品刊登后，除著作权人声明不得转载、摘编的外，其他报刊可以转载或者作为文摘、资料刊登，但应当按照规定向著作权人支付报酬。" }
    methods := [.literal]
    conclusion := "刊登及未禁止决定其他报刊的法定许可，依此实际使用另触发付酬。"
    scopeNote := "限转载或作为文摘、资料刊登。未获本款许可的使用须另查授权、报酬与责任。"
    externalFacts := ["刊登事实、声明主体与范围、实际使用方式。"] }
  reuse

theorem reuse_and_pay_iff (p b u : FactStatus) :
    ((reuse p b u).1 = .established ↔ p = .established ∧ b = .negated) ∧
    ((reuse p b u).2 = .established ↔ p = .established ∧ b = .negated ∧ u = .established) := by
  cases p <;> cases b <;> cases u <;> decide

/-- 第36条，同一拟议修改或删节。press 为真表示报社、期刊社，为假表示图书出版者。
textOnly 成立限于纯文字性处理，否定表示涉及内容，分类存疑填待核。
permission 是作者对本次修改的许可。 -/
@[legal_model] def edit (press : Bool) (textOnly permission : FactStatus) : FactStatus :=
  if press then textOnly.or permission else permission

@[legal_model] def editRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2020-11-11", 36, "2"⟩
                quotation := "报社、期刊社可以对作品作文字性修改、删节。对内容的修改，应当经作者许可。" }
    supporting := [
      ⟨{ provision := ⟨.registered "cn_03_004", "2020-11-11", 36, "1"⟩
         quotation := "图书出版者经作者许可，可以对作品修改、删节。" },
       .relatedProvision, "图书出版者不适用第二款文字性修改规则。"⟩]
    methods := [.literal, .systematic]
    conclusion := "报刊的纯文字性修改有本款依据；涉及内容及图书出版者的修改均须核实作者许可。"
    scopeNote := "只核本条修改权限，不判断作者身份、修改性质或其他权利是否受侵害。"
    externalFacts := ["出版主体属于上述哪一类、拟修改范围及作者许可。"] }
  edit

theorem press_edit_iff (t p : FactStatus) :
    edit true t p = .established ↔ t = .established ∨ p = .established := by
  cases t <;> cases p <;> decide

theorem book_or_content (t p : FactStatus) :
    edit false t p = p ∧ edit true .negated p = p := by
  cases p <;> constructor <;> rfl

-- 合成日历，只为比较同一次发稿的两个末日。末日截止时仍可收到通知。
example :
    let s : Ymd := ⟨2025, 3, 1⟩
    let day := fun j d m => submissionWindow j s ⟨2025, 3, d⟩
      (fun _ => .workday) (some (m, 1020))
    day false 16 1020 = .determined .timely ∧
    otherSubmission (day false 16 1021) .negated .negated = .established ∧
    otherSubmission (day false 16 1021) .established .negated = .negated ∧
    day true 16 1021 = .determined .timely ∧
    day true 31 1020 = .determined .timely ∧
    day true 31 1021 = .determined .expired := by decide

-- 合成末日休假与日历缺证。不能把第十五日机械当作最后一天。
example :
    let s : Ymd := ⟨2025, 3, 1⟩
    let sched : DaySchedule := fun d => if d.day == 16 then .statutoryHoliday else .workday
    submissionWindow false s ⟨2025, 3, 17⟩ sched (some (1020, 1020)) = .determined .timely ∧
    submissionWindow false s ⟨2025, 3, 17⟩ (fun _ => .unknown) none =
      .unknown .missingHolidayData := by decide

example :
    reuse .established .negated .negated = (.established, .negated) ∧
    reuse .established .established .established = (.negated, .negated) ∧
    edit true .established .undetermined = .established ∧
    edit true .negated .undetermined = .undetermined ∧
    edit false .established .undetermined = .undetermined := by decide


/-! ## NormVerify 逐条结构化对照投影 -/

/-- 本模块已建模条款的逐条结构化规范分句索引（供 NormVerify 机器对照核验）。 -/
@[legal_model, legal_non_action] inductive PressSubmissionsNormClause where
  | art35_u0
  | art35_r0
  | art35_r1
  | art35_r2
  | art36_r0
  | art36_r1
  | art36_r2
  deriving DecidableEq

@[legal_model] def cpressArt35U0Model : LegalModel (List PressSubmissionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 35 "1"
    "双方另有约定的除外。").literalModel
    "第35条第1款（项）原文规范内容：双方另有约定的除外。"
    "补齐第35条第1款（项）未被上游抽取引文覆盖的原文文字映射；如实保留上游抽取边界。"
    [.art35_u0]

@[legal_model] def cpressArt35U0Mapping : LegalModel.EnumerationMapping cpressArt35U0Model :=
  cpressArt35U0Model.mapSingleExplicit "双方另有约定的除外" [.art35_u0]

@[legal_model] def cpressArt35R0Model : LegalModel (List PressSubmissionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 35 "1"
    "著作权人向报社、期刊社投稿的，自稿件发出之日起十五日内未收到报社通知决定刊登的，或者自稿件发出之日起三十日内未收到期刊社通知决定刊登的，可以将同一作品向其他报社、期刊社投稿。").literalModel
    "第35条第1款：著作权人向报社、期刊社投稿的，自稿件发出之日起十五日内未收到报社通知决定刊登的，或者自稿件发出之日起三十日内未收到期刊社通知决定刊登的，可以将同一作品向其他报社、期刊社投稿；双方另有约定的除外。"
    "仅核对第35条第1款默认另投规则：报社适用十五日、期刊社适用三十日等待期，且双方另有约定排除本款默认路径；期间计算与临界边界见 windowRule、submissionRule 与 ordinary_windows。"
    [.art35_r0]

@[legal_model] def cpressArt35R0Mapping : LegalModel.EnumerationMapping cpressArt35R0Model :=
  cpressArt35R0Model.mapSingleExplicit "著作权人向报社、期刊社投稿的，自稿件发出之日起十五日内未收到报社通知决定刊登的，或者自稿件发出之日起三十日内未收到期刊社通知决定刊登的，可以将同一作品向其他报社、期刊社投稿"
  [.art35_r0]

@[norm_projection] def cpressArt35R0Projection : LegalModel.EnumerationProjection cpressArt35R0Model :=
  cpressArt35R0Mapping.statement .permission "著作权人"
    (decode := cpressArt35R0Mapping.decodeExact "将同一作品向其他报社、期刊社投稿"
      "著作权人向报社、期刊社投稿的，自稿件发出之日起十五日内未收到报社通知决定刊登的，或者自稿件发出之日起三十日内未收到期刊社通知决定刊登的，可以将同一作品向其他报社、期刊社投稿")
    (prerequisites := ["自稿件发出之日起十五日内未收到报社通知决定刊登的，或者自稿件发出之日起三十日内未收到期刊社通知决定刊登的"])
    (exceptions := ["双方另有约定的除外"])
    (proceduralTiming := some "自稿件发出之日起十五日内（报社）或三十日内（期刊社）")

@[legal_model] def cpressArt35R1Model : LegalModel (List PressSubmissionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 35 "2"
    "作品刊登后，除著作权人声明不得转载、摘编的外，其他报刊可以转载或者作为文摘、资料刊登").literalModel
    "第35条第2款：作品刊登后，除著作权人声明不得转载、摘编的外，其他报刊可以转载或者作为文摘、资料刊登（实际使用须按后句规定支付报酬）。"
    "仅核对第35条第2款法定转载与摘编许可分句，以作品刊登且无禁止声明为前提；依该许可实际使用的付酬义务见 cpressArt35R2Model 及 reuseRule。"
    [.art35_r1]

@[legal_model] def cpressArt35R1Mapping : LegalModel.EnumerationMapping cpressArt35R1Model :=
  cpressArt35R1Model.mapSingleExplicit "作品刊登后，除著作权人声明不得转载、摘编的外，其他报刊可以转载或者作为文摘、资料刊登" [.art35_r1]

@[norm_projection] def cpressArt35R1Projection : LegalModel.EnumerationProjection cpressArt35R1Model :=
  cpressArt35R1Mapping.statement .permission "其他报刊"
    (decode := cpressArt35R1Mapping.decodeExact "转载或者作为文摘、资料刊登作品"
      "作品刊登后，除著作权人声明不得转载、摘编的外，其他报刊可以转载或者作为文摘、资料刊登")
    (prerequisites := ["作品刊登后"])
    (exceptions := ["著作权人声明不得转载、摘编的除外"])

@[legal_model] def cpressArt35R2Model : LegalModel (List PressSubmissionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 35 "2"
    "但应当按照规定向著作权人支付报酬。").literalModel
    "第35条第2款：其他报刊依前句转载或者作为文摘、资料刊登作品的，应当按照规定向著作权人支付报酬。"
    "仅核对第35条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art35_r2]

@[legal_model] def cpressArt35R2Mapping : LegalModel.EnumerationMapping cpressArt35R2Model :=
  cpressArt35R2Model.mapSingleExplicit "但应当按照规定向著作权人支付报酬" [.art35_r2]

@[norm_projection] def cpressArt35R2Projection : LegalModel.EnumerationProjection cpressArt35R2Model :=
  cpressArt35R2Mapping.statement .duty "其他报刊"
    (decode := cpressArt35R2Mapping.decodeExact "按照规定向著作权人支付报酬"
      "但应当按照规定向著作权人支付报酬")
    (prerequisites := ["转载或者作为文摘、资料刊登作品"])

@[legal_model] def cpressArt36R0Model : LegalModel (List PressSubmissionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 36 "1"
    "图书出版者经作者许可，可以对作品修改、删节。").literalModel
    "第36条第1款规定：图书出版者——对作品修改、删节。"
    "仅核对第36条第1款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art36_r0]

@[legal_model] def cpressArt36R0Mapping : LegalModel.EnumerationMapping cpressArt36R0Model :=
  cpressArt36R0Model.mapSingleExplicit "图书出版者经作者许可，可以对作品修改、删节" [.art36_r0]

@[norm_projection] def cpressArt36R0Projection : LegalModel.EnumerationProjection cpressArt36R0Model :=
  cpressArt36R0Mapping.statement .permission "图书出版者"
    (decode := cpressArt36R0Mapping.decodeExact "对作品修改、删节"
      "图书出版者经作者许可，可以对作品修改、删节")
    (prerequisites := ["经作者许可"])

@[legal_model] def cpressArt36R1Model : LegalModel (List PressSubmissionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 36 "2"
    "报社、期刊社可以对作品作文字性修改、删节。").literalModel
    "第36条第2款规定：报社、期刊社——对作品作文字性修改、删节。"
    "仅核对第36条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art36_r1]

@[legal_model] def cpressArt36R1Mapping : LegalModel.EnumerationMapping cpressArt36R1Model :=
  cpressArt36R1Model.mapSingleExplicit "报社、期刊社可以对作品作文字性修改、删节" [.art36_r1]

@[norm_projection] def cpressArt36R1Projection : LegalModel.EnumerationProjection cpressArt36R1Model :=
  cpressArt36R1Mapping.statement .permission "报社、期刊社"
    (decode := cpressArt36R1Mapping.decodeExact "对作品作文字性修改、删节"
      "报社、期刊社可以对作品作文字性修改、删节")

@[legal_model] def cpressArt36R2Model : LegalModel (List PressSubmissionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ 36 "2"
    "对内容的修改，应当经作者许可。").literalModel
    "第36条第2款规定：报社、期刊社——经作者许可。"
    "仅核对第36条第2款该规范分句的法定要件与法律效果，不替代具体个案事实核定。"
    [.art36_r2]

@[legal_model] def cpressArt36R2Mapping : LegalModel.EnumerationMapping cpressArt36R2Model :=
  cpressArt36R2Model.mapSingleExplicit "对内容的修改，应当经作者许可" [.art36_r2]

@[norm_projection] def cpressArt36R2Projection : LegalModel.EnumerationProjection cpressArt36R2Model :=
  cpressArt36R2Mapping.statement .duty "报社、期刊社"
    (decode := cpressArt36R2Mapping.decodeExact "经作者许可"
      "对内容的修改，应当经作者许可")
    (prerequisites := ["对内容的修改"])

end CnLaw.Semantics.PressSubmissions
