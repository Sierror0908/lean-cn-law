import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国英雄烈士保护法（2018年4月27日通过，2018年5月1日起施行）

依全国目录施行日标识版别。第23条依次判断监管要求、境外通知、运营者义务及处罚转致，
第24条区分举报权与接报处理。每次考察同一信息或同一举报，事实未核定保留未定。
否定仅指该项触发条件不成立，不能推出其他法律不适用。
-/

namespace CnLaw.Semantics.HeroesMartyrs.OnlineProtection
open CnLaw CnLaw.Organization

/-! ## 第23条第一款 -/

@[legal_source] def regulatorSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_045", "2018-05-01", ⟨23, 0⟩, "1"⟩
  quotation := "网信和电信、公安等有关部门在对网络信息进行依法监督管理工作中，发现发布或者传输以侮辱、诽谤或者其他方式侵害英雄烈士的姓名、肖像、名誉、荣誉的信息的，应当要求网络运营者停止传输，采取消除等处置措施和其他必要措施；对来源于中华人民共和国境外的上述信息，应当通知有关机构采取技术措施和其他必要措施阻断传播。"

/-- 要求运营者停传、处置并采取其他必要措施，或通知有关机构采取技术及其他必要措施阻断传播。 -/
@[legal_model] inductive Direction where
  | requireMeasures
  | notifyBlocking
  deriving DecidableEq

/-- 发布、传输均指有关部门在本次依法监管中发现的行为。境外指信息来源。 -/
@[legal_model] def directionDue (supervision covered published transmitted abroad : FactStatus)
    (action : Direction) : FactStatus :=
  let found := supervision.and (covered.and (published.or transmitted))
  match action with
  | .requireMeasures => found
  | .notifyBlocking => found.and abroad

@[legal_model] def regulatorRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Direction → FactStatus) :=
  ⟨{ source := regulatorSource
     methods := [.literal]
     conclusion := "发布、传输任一即可。前句未限来源，境外的上述信息还须通知阻断。"
     scopeNote := "判断有关部门应发出的要求或通知，不判断阻断结果。"
     assumptions := ["行为及来源均针对同一信息。"]
     externalFacts := ["有关部门身份及依法监管情境", "信息是否以侮辱、诽谤或其他方式侵害英雄烈士姓名、肖像、名誉、荣誉中任一权益", "发现的行为与信息来源"] },
    directionDue⟩

/-- 监管要求不取决于来源。只发现传输也足够。 -/
theorem requireMeasures_iff (s c p t a : FactStatus) :
    directionDue s c p t a .requireMeasures = .established ↔
      s = .established ∧ c = .established ∧ (p = .established ∨ t = .established) := by
  simp only [directionDue, FactStatus.and_eq_established_iff]
  cases p <;> cases t <;> simp [FactStatus.or]

/-- 通知是附加义务。即使来源未定，已否定的共同条件仍足以排除本款触发。 -/
theorem blocking_iff (s c p t a : FactStatus) :
    directionDue s c p t a .notifyBlocking = .established ↔
      directionDue s c p t a .requireMeasures = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff _ _

theorem unknownOrigin (s c p t : FactStatus) :
    directionDue s c p t .undetermined .notifyBlocking =
      if directionDue s c p t .undetermined .requireMeasures = .negated
      then .negated else .undetermined := by
  unfold directionDue
  cases s.and (c.and (p.or t)) <;> rfl

/-! ## 第23条第二款 -/

@[legal_source] def operatorSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_045", "2018-05-01", ⟨23, 0⟩, "2"⟩
  quotation := "网络运营者发现其用户发布前款规定的信息的，应当立即停止传输该信息，采取消除等处置措施，防止信息扩散，保存有关记录，并向有关主管部门报告。网络运营者未采取停止传输、消除等处置措施的，依照《中华人民共和国网络安全法》的规定处罚。"

/-- 前五项分别为立即停传、消除等处置、防扩散、保存记录、向主管部门报告。
最后一项仅标识本款明示的处罚转致。 -/
@[legal_model] inductive OperatorEffect where
  | stopImmediately | dispose | preventSpread | preserveRecords | report | penaltyReferral
  deriving DecidableEq

/-- 自行发现其用户发布与监管部门发现相互独立。未处置按第二句整体核定。 -/
@[legal_model] def operatorEffect (operator covered foundUserPost omitted : FactStatus)
    (effect : OperatorEffect) : FactStatus :=
  let trigger := operator.and (covered.and foundUserPost)
  match effect with
  | .penaltyReferral => trigger.and omitted
  | _ => trigger

@[legal_model] def operatorRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → OperatorEffect → FactStatus) :=
  ⟨{ source := operatorSource
     methods := [.literal, .systematic]
     supporting := [⟨regulatorSource, .relatedProvision, "前款规定的信息限定侵害内容，未要求先有监管通知。"⟩]
     conclusion := "发现其用户发布即触发五项义务。就此情形，第二句转致另看未采取处置措施，不能仅凭漏报推定。"
     scopeNote := "只分析首句情形下的转致，不判断其他处罚依据、处罚成立或幅度。"
     assumptions := ["未处置作为整体事实输入，不设部分履行标准或具体分钟数。"]
     externalFacts := ["网络运营者身份、前款侵害内容、发现其用户发布、是否未采取停止传输、消除等处置措施"] },
    operatorEffect⟩

/-- 各义务与转致的成立条件，包括遗漏事实未定时仍须履行的义务。 -/
theorem operatorEffect_iff (o c u m : FactStatus) (e : OperatorEffect) :
    operatorEffect o c u m e = .established ↔
      (o = .established ∧ c = .established ∧ u = .established) ∧
      (e = .penaltyReferral → m = .established) := by
  cases e <;> simp [operatorEffect, FactStatus.and_eq_established_iff]

theorem referralBoundary (m : FactStatus) :
    operatorEffect .established .established .established m .report = .established ∧
    operatorEffect .established .established .established m .penaltyReferral = m := by
  cases m <;> decide

/-! ## 第24条 -/

@[legal_source] def reportSource : LawSource.SourceText where
  provision := ⟨.registered "cn_02_045", "2018-05-01", ⟨24, 0⟩, "1"⟩
  quotation := "任何组织和个人有权对侵害英雄烈士合法权益和其他违反本法规定的行为，向负责英雄烈士保护工作的部门、网信、公安等有关部门举报，接到举报的部门应当依法及时处理。"

/-- 对任何组织或个人，判断向有关部门举报的权利。 -/
@[legal_model] def mayReport (department infringement otherViolation : FactStatus) : FactStatus :=
  department.and (infringement.or otherViolation)

/-- 接到本条举报后依法及时处理，不以先证实举报内容为前提。 -/
@[legal_model] def mustHandle (department receivedReport : FactStatus) : FactStatus :=
  department.and receivedReport

@[legal_model] def reportRule := LegalModel.mk
  { source := reportSource
    methods := [.literal]
    conclusion := "两类举报事项并列，举报人不限近亲属。处理义务以接到举报为触发点，区别于最终查实。"
    scopeNote := "不限网络行为，不裁断处理结果及及时性的具体期限。"
    assumptions := ["举报人域为一切组织和个人，接报指收到涉及本条事项的举报。"]
    externalFacts := ["有关部门身份、事项类别以及接报情况"] }
  (mayReport, mustHandle)

theorem mayReport_iff (d i v : FactStatus) :
    mayReport d i v = .established ↔
      d = .established ∧ (i = .established ∨ v = .established) := by
  rw [mayReport, FactStatus.and_eq_established_iff]
  cases i <;> cases v <;> simp [FactStatus.or]

theorem mustHandle_iff (d r : FactStatus) :
    mustHandle d r = .established ↔ d = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff _ _

theorem receiptBoundary (r : FactStatus) :
    mustHandle .established r = r ∧
    mayReport .established .undetermined .undetermined = .undetermined := by
  cases r <;> decide

/-- 合成对照：仅见传输，境内外改变通知义务，不能据此认定运营者已发现其用户发布。 -/
theorem transmissionOnly :
    directionDue .established .established .negated .established .negated .requireMeasures = .established ∧
    directionDue .established .established .negated .established .negated .notifyBlocking = .negated ∧
    directionDue .established .established .negated .established .established .notifyBlocking = .established ∧
    operatorEffect .established .established .undetermined .negated .stopImmediately = .undetermined := by
  decide

/-- 合成对照：其他违法也可举报，有权举报不表示部门已收到。 -/
theorem otherViolationOnly :
    mayReport .established .negated .established = .established ∧
    mayReport .established .negated .negated = .negated ∧
    mustHandle .established .negated = .negated ∧
    mustHandle .established .established = .established := by
  decide

end CnLaw.Semantics.HeroesMartyrs.OnlineProtection
