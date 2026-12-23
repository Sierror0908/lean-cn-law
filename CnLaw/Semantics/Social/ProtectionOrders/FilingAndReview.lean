import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 人身安全保护令的申请方式、管辖、裁定期限与复议
《中华人民共和国反家庭暴力法》2015-12-27 通过，2016-03-01 施行。
https://www.szgm.gov.cn/xxgk/qbmbscxxgkml/qtgzb_118011/xxgk/zcfg_118017/gjsszcfg_118018/content/post_4536164.html
-/

namespace CnLaw.Semantics.Social.ProtectionOrders.FilingAndReview
open CnLaw CnLaw.Organization

@[legal_auxiliary "仅展开三值析取的真值表，供管辖与复议的不同事实使用"]
private theorem eitherEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 允许的提出方式、触发记入笔录的事实、应记而漏记分开观察。 -/
@[legal_model] structure FilingCheck where
  route : FactStatus
  dutyToRecord : FactStatus
  missingRecord : FactStatus

@[legal_model] def filing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FilingCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 24, "1"⟩,
        "申请人身安全保护令应当以书面方式提出；书面申请确有困难的，可以口头申请，由人民法院记入笔录。"⟩
     methods := [.literal]
     conclusion := "书面为一般方式。确有书面困难且口头申请时，法院须记入笔录。漏记不改写申请人的行为。"
     scopeNote := "只判断两种提出途径、法定口头路径的笔录义务和漏记，不判断受理或签发。"
     externalFacts := ["是否书面提出、是否口头提出、书面确有困难、法院有无记入该口头申请。"] },
   fun written oral difficulty recorded =>
     let alternative := difficulty.and oral
     ⟨written.or alternative, alternative, alternative.and recorded.not⟩⟩

theorem oral_route (d r : FactStatus) :
    (filing.expected .negated .established d r).route = d ∧
    (filing.expected .negated .established d r).dutyToRecord = d := by
  cases d <;> exact ⟨rfl, rfl⟩

theorem omission_iff (w o d r : FactStatus) :
    (filing.expected w o d r).missingRecord = .established ↔
      (d = .established ∧ o = .established) ∧ r = .negated := by
  cases r <;> simp [filing, FactStatus.and_eq_established_iff, FactStatus.not]

theorem written_suffices (o d r : FactStatus) :
    (filing.expected .established o d r).route = .established := rfl

@[legal_model] def venue :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 25, "1"⟩,
        "人身安全保护令案件由申请人或者被申请人居住地、家庭暴力发生地的基层人民法院管辖。"⟩
     methods := [.literal]
     conclusion := "同一基层法院与申请人居住地、被申请人居住地或事件发生地有一个法定连接点即可。"
     scopeNote := "只判断第25条管辖依据，多个法院均有管辖权时不作选择。"
     externalFacts := ["是否基层人民法院，辖区是否分别覆盖双方居住地、家庭暴力发生地。"] },
   fun basic applicant respondent occurrence =>
     basic.and (applicant.or (respondent.or occurrence))⟩

theorem venue_iff (b a r x : FactStatus) :
    venue.expected b a r x = .established ↔
      b = .established ∧ (a = .established ∨ r = .established ∨ x = .established) := by
  simp only [venue, FactStatus.and_eq_established_iff, eitherEstablished]

theorem occurrence_alone (b a r : FactStatus) :
    venue.expected b a r .established = b := by
  cases b <;> cases a <;> cases r <;> rfl

/-- 已受理且已作出决定的案件。按法定口径核准经过时间，精确到秒，不能截去不足一小时部分。 -/
@[legal_model] def decisionTime : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 28, "1"⟩,
        "人民法院受理申请后，应当在七十二小时内作出人身安全保护令或者驳回申请；情况紧急的，应当在二十四小时内作出。"⟩
     methods := [.literal]
     conclusion := "受理后无论作出保护令或驳回，普通七十二小时，紧急二十四小时，两者均含端点。"
     scopeNote := "只核已决定案件的时限。不推定紧急性，不以申请提交或裁定送达为起止。"
     assumptions := ["一小时按3600秒换算。只输入已按适用期间规则处理起算和调整且先后顺序正确的计入秒数。"]
     externalFacts := ["受理、决定时点、紧急情形、依法计入期间的确切秒数。"] },
   fun urgent seconds =>
     if seconds ≤ 24 * 3600 then .established
     else if seconds ≤ 72 * 3600 then urgent.not
     else .negated⟩

theorem timely_iff (u : FactStatus) (s : Nat) :
    decisionTime.expected u s = .established ↔
      s ≤ 24 * 3600 ∨ (s ≤ 72 * 3600 ∧ u = .negated) := by
  unfold decisionTime
  dsimp
  split <;> simp_all
  split <;> cases u <;> simp_all [FactStatus.not]

theorem late_iff (u : FactStatus) (s : Nat) :
    decisionTime.expected u s = .negated ↔
      72 * 3600 < s ∨ (24 * 3600 < s ∧ u = .established) := by
  simp only [decisionTime]
  split
  · simp; omega
  · split <;> cases u <;> simp_all [FactStatus.not] <;> omega

theorem urgency_matters (s : Nat) :
    decisionTime.expected .undetermined s = .undetermined ↔
      24 * 3600 < s ∧ s ≤ 72 * 3600 := by
  simp only [decisionTime]
  split
  · simp_all; omega
  · split <;> simp_all [FactStatus.not]

@[legal_model] def orderProcedure : LegalModel (FactStatus → Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 26, "1"⟩,
        "人身安全保护令由人民法院以裁定形式作出。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨decisionTime.reading.source, .relatedProvision, "受理后的决定时限。"⟩]
     conclusion := "已作出保护令时，裁定形式和作出时限须同时符合。"
     scopeNote := "只核发令分支的两项要求，不以程序不符推断裁定失效。"
     externalFacts := ["是否由法院以裁定形式作出保护令，紧急性和受理后计入秒数。"] },
   fun urgent seconds byRuling => byRuling.and (decisionTime.expected urgent seconds)⟩

theorem order_iff (u r : FactStatus) (s : Nat) :
    orderProcedure.expected u s r = .established ↔
      r = .established ∧ (s ≤ 86400 ∨ (s ≤ 259200 ∧ u = .negated)) := by
  simp only [orderProcedure, FactStatus.and_eq_established_iff, timely_iff]

theorem late_regardless_of_form (u r : FactStatus) (s : Nat) (h : 72 * 3600 < s) :
    orderProcedure.expected u s r = .negated := by
  simp only [orderProcedure, (late_iff u s).mpr (Or.inl h)]
  cases r <;> rfl

example : decisionTime.expected .established 86400 = .established ∧
    decisionTime.expected .established 86401 = .negated ∧
    decisionTime.expected .negated 259200 = .established ∧
    decisionTime.expected .negated 259201 = .negated := by decide

@[legal_model] structure ReviewFacts where
  applicantObjecting : FactStatus
  respondentObjecting : FactStatus
  rejection : FactStatus
  protectionOrder : FactStatus
  originalCourt : FactStatus
  noEarlierUse : FactStatus
  withinFiveDaysOfEffect : FactStatus

@[legal_model] def reconsider : LegalModel (ReviewFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_023", "2015-12-27", 31, "1"⟩,
        "申请人对驳回申请不服或者被申请人对人身安全保护令不服的，可以自裁定生效之日起五日内向作出裁定的人民法院申请复议一次。人民法院依法作出人身安全保护令的，复议期间不停止人身安全保护令的执行。"⟩
     methods := [.literal]
     conclusion := "申请人不服驳回或被申请人不服保护令，可在裁定生效日起五日内向原法院申请一次复议。"
     scopeNote := "每一裁定、当事人分别审查。期限从生效核定，不以知悉或送达日替换。"
     externalFacts := ["本次异议人及其不服的裁定种类，原法院、是否未用过本次复议权、是否处在法定五日内（含末日）。"] },
   fun f =>
     let standing := (f.applicantObjecting.and f.rejection).or
       (f.respondentObjecting.and f.protectionOrder)
     f.noEarlierUse.and (f.originalCourt.and (f.withinFiveDaysOfEffect.and standing))⟩

theorem reconsider_iff (f : ReviewFacts) :
    reconsider.expected f = .established ↔
      f.noEarlierUse = .established ∧ f.originalCourt = .established ∧
      f.withinFiveDaysOfEffect = .established ∧
      ((f.applicantObjecting = .established ∧ f.rejection = .established) ∨
       (f.respondentObjecting = .established ∧ f.protectionOrder = .established)) := by
  simp only [reconsider, FactStatus.and_eq_established_iff, eitherEstablished]

theorem spent_right (f : ReviewFacts) :
    reconsider.expected { f with noEarlierUse := .negated } = .negated := rfl

theorem respondent_against_rejection (court unused timely : FactStatus) :
    reconsider.expected ⟨.negated, .established, .established, .negated,
      court, unused, timely⟩ = .negated := by
  cases court <;> cases unused <;> cases timely <;> rfl

theorem applicant_against_rejection (t : FactStatus) :
    reconsider.expected ⟨.established, .negated, .established, .negated,
      .established, .established, t⟩ = t := by
  cases t <;> rfl

/-- 只问复议本身能否中止执行，不由复议申请权推定已在复议期间。 -/
@[legal_model] def nonSuspension : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := reconsider.reading.source
     methods := [.literal]
     conclusion := "依法作出保护令且处于复议期间时适用复议不停止执行规则。"
     scopeNote := "否定只表示该款不停止执行规则的前提未齐，不表示应当停止或延长有效期。"
     externalFacts := ["保护令是否依法作出、复议期间是否实际开始且尚未结束。"] },
   fun lawfulOrder pending => lawfulOrder.and pending⟩

theorem non_suspension_iff (o p : FactStatus) :
    nonSuspension.expected o p = .established ↔ o = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff _ _

theorem review_and_execution (p : FactStatus) :
    reconsider.expected ⟨.negated, .established, .negated, .established,
      .established, .established, .established⟩ = .established ∧
    nonSuspension.expected .established p = p := by
  cases p <;> exact ⟨rfl, rfl⟩


/-! ## NormVerify 逐条原文—规则对照投影（第 24、25、26、28、31 条） -/

/-- 第 24、25、26、28、31 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive ProtectionOrdersFilingNormClause where
  | art24p1r0
  | art25p1r0
  | art26p1r0
  | art28p1r0
  | art31p1r0
  | art31p1r1
  deriving DecidableEq

-- 第 24 条
@[legal_model] def nvart24p1r0Model : LegalModel (List ProtectionOrdersFilingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 24 "1" "申请人身安全保护令应当以书面方式提出；书面申请确有困难的，可以口头申请，由人民法院记入笔录。").literalModel
    "第 24 条第 1 款/项规范（记录 0）。"
    "仅核对第 24 条第 1 款/项对应规范。"
    [.art24p1r0]

@[legal_model] def nvart24p1r0Mapping : LegalModel.EnumerationMapping nvart24p1r0Model :=
  nvart24p1r0Model.mapSingleExplicit "申请人身安全保护令应当以书面方式提出；书面申请确有困难的，可以口头申请，由人民法院记入笔录" [.art24p1r0]

@[norm_projection] def nvart24p1r0Projection : LegalModel.EnumerationProjection nvart24p1r0Model :=
  nvart24p1r0Mapping.statement .procedure "申请人"
    (decode := nvart24p1r0Mapping.decodeExact "以书面方式提出人身安全保护令申请；书面申请确有困难的，可以口头申请，由人民法院记入笔录" "申请人身安全保护令应当以书面方式提出；书面申请确有困难的，可以口头申请，由人民法院记入笔录")
    (exceptions := ["书面申请确有困难"])

-- 第 25 条
@[legal_model] def nvart25p1r0Model : LegalModel (List ProtectionOrdersFilingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 25 "1" "人身安全保护令案件由申请人或者被申请人居住地、家庭暴力发生地的基层人民法院管辖。").literalModel
    "第 25 条第 1 款/项规范（记录 0）。"
    "仅核对第 25 条第 1 款/项对应规范。"
    [.art25p1r0]

@[legal_model] def nvart25p1r0Mapping : LegalModel.EnumerationMapping nvart25p1r0Model :=
  nvart25p1r0Model.mapSingleExplicit "人身安全保护令案件由申请人或者被申请人居住地、家庭暴力发生地的基层人民法院管辖" [.art25p1r0]

@[norm_projection] def nvart25p1r0Projection : LegalModel.EnumerationProjection nvart25p1r0Model :=
  nvart25p1r0Mapping.statement .procedure "基层人民法院"
    (decode := nvart25p1r0Mapping.decodeExact "管辖人身安全保护令案件" "人身安全保护令案件由申请人或者被申请人居住地、家庭暴力发生地的基层人民法院管辖")
    (prerequisites := ["申请人或者被申请人居住地、家庭暴力发生地在辖区内"])
    (territorialScope := some "人身安全保护令案件")

-- 第 26 条
@[legal_model] def nvart26p1r0Model : LegalModel (List ProtectionOrdersFilingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 26 "1" "人身安全保护令由人民法院以裁定形式作出。").literalModel
    "第 26 条第 1 款/项规范（记录 0）。"
    "仅核对第 26 条第 1 款/项对应规范。"
    [.art26p1r0]

@[legal_model] def nvart26p1r0Mapping : LegalModel.EnumerationMapping nvart26p1r0Model :=
  nvart26p1r0Model.mapSingleExplicit "人身安全保护令由人民法院以裁定形式作出" [.art26p1r0]

@[norm_projection] def nvart26p1r0Projection : LegalModel.EnumerationProjection nvart26p1r0Model :=
  nvart26p1r0Mapping.statement .procedure "人民法院"
    (decode := nvart26p1r0Mapping.decodeExact "以裁定形式作出人身安全保护令" "人身安全保护令由人民法院以裁定形式作出")
    (territorialScope := some "人身安全保护令")

-- 第 28 条
@[legal_model] def nvart28p1r0Model : LegalModel (List ProtectionOrdersFilingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 28 "1" "人民法院受理申请后，应当在七十二小时内作出人身安全保护令或者驳回申请；情况紧急的，应当在二十四小时内作出。").literalModel
    "第 28 条第 1 款/项规范（记录 0）。"
    "仅核对第 28 条第 1 款/项对应规范。"
    [.art28p1r0]

@[legal_model] def nvart28p1r0Mapping : LegalModel.EnumerationMapping nvart28p1r0Model :=
  nvart28p1r0Model.mapSingleExplicit "人民法院受理申请后，应当在七十二小时内作出人身安全保护令或者驳回申请；情况紧急的，应当在二十四小时内作出" [.art28p1r0]

@[norm_projection] def nvart28p1r0Projection : LegalModel.EnumerationProjection nvart28p1r0Model :=
  nvart28p1r0Mapping.statement .procedure "人民法院"
    (decode := nvart28p1r0Mapping.decodeExact "受理申请后作出人身安全保护令或者驳回申请" "人民法院受理申请后，应当在七十二小时内作出人身安全保护令或者驳回申请；情况紧急的，应当在二十四小时内作出")
    (prerequisites := ["受理申请"])
    (territorialScope := some "人身安全保护令")
    (proceduralTiming := some "七十二小时内；情况紧急的，二十四小时内")
    (quantityConstraint := some "七十二小时；二十四小时")

-- 第 31 条
@[legal_model] def nvart31p1r0Model : LegalModel (List ProtectionOrdersFilingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 31 "1" "申请人对驳回申请不服或者被申请人对人身安全保护令不服的，可以自裁定生效之日起五日内向作出裁定的人民法院申请复议一次。").literalModel
    "第 31 条第 1 款/项规范（记录 0）。"
    "仅核对第 31 条第 1 款/项对应规范。"
    [.art31p1r0]

@[legal_model] def nvart31p1r0Mapping : LegalModel.EnumerationMapping nvart31p1r0Model :=
  nvart31p1r0Model.mapSingleExplicit "申请人对驳回申请不服或者被申请人对人身安全保护令不服的，可以自裁定生效之日起五日内向作出裁定的人民法院申请复议一次" [.art31p1r0]

@[norm_projection] def nvart31p1r0Projection : LegalModel.EnumerationProjection nvart31p1r0Model :=
  nvart31p1r0Mapping.statement .right "申请人、被申请人"
    (decode := nvart31p1r0Mapping.decodeExact "对驳回申请或人身安全保护令不服的，可以申请复议一次" "申请人对驳回申请不服或者被申请人对人身安全保护令不服的，可以自裁定生效之日起五日内向作出裁定的人民法院申请复议一次")
    (prerequisites := ["对驳回申请不服或者对人身安全保护令不服"])
    (territorialScope := some "复议")
    (proceduralTiming := some "自裁定生效之日起五日内")
    (quantityConstraint := some "五日")

@[legal_model] def nvart31p1r1Model : LegalModel (List ProtectionOrdersFilingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_023", "2015-12-27"⟩ 31 "1" "人民法院依法作出人身安全保护令的，复议期间不停止人身安全保护令的执行。").literalModel
    "第 31 条第 1 款/项规范（记录 1）。"
    "仅核对第 31 条第 1 款/项对应规范。"
    [.art31p1r1]

@[legal_model] def nvart31p1r1Mapping : LegalModel.EnumerationMapping nvart31p1r1Model :=
  nvart31p1r1Model.mapSingleExplicit "人民法院依法作出人身安全保护令的，复议期间不停止人身安全保护令的执行" [.art31p1r1]

@[norm_projection] def nvart31p1r1Projection : LegalModel.EnumerationProjection nvart31p1r1Model :=
  nvart31p1r1Mapping.statement .procedure "人民法院"
    (decode := nvart31p1r1Mapping.decodeExact "复议期间不停止人身安全保护令的执行" "人民法院依法作出人身安全保护令的，复议期间不停止人身安全保护令的执行")
    (prerequisites := ["人民法院依法作出人身安全保护令", "复议期间"])
    (territorialScope := some "人身安全保护令执行")
    (proceduralTiming := some "复议期间")

end CnLaw.Semantics.Social.ProtectionOrders.FilingAndReview
