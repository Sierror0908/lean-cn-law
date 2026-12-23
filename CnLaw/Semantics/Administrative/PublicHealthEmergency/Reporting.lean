import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国突发公共卫生事件应对法（2025-09-12 通过，第65条规定 2025-11-01 施行）
国家市场监督管理总局刊载全文 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e8dee9361eaa4d83a63f0c603dbf2df1.html

依次核对第30条第3款检验检测机构的报告、第4款本单位事件的双向报告、
第31条一般报告和第32条调查排除后的责任。各条分别输出，不推定特别义务排除一般义务。
事实采用三值，未核定不作否定。只计算已知精确秒差，不把“立即”换算成秒数。
-/

namespace CnLaw.Semantics.PublicHealthEmergency.Reporting
open CnLaw CnLaw.Organization

@[legal_source] def testingSource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_081", "2025-09-12", 30, "3"⟩
  quotation := "检验检测机构发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时，应当于两小时内向所在地疾病预防控制机构报告。"

/-- 检验检测机构身份、发现规范要求报告的情形、发现事件已发生或可能发生。 -/
@[legal_model] def testingDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := testingSource
     methods := [.literal]
     conclusion := "以及连接两个发现情形，各自足以触发检验检测机构的报告义务。"
     scopeNote := "只判断第三款，不将第二款的网络条件移入。"
     externalFacts := ["机构身份、报告规范涵摄和事件发现事实分别核定。"] },
   fun testing specified event => testing.and (specified.or event)⟩

/-- 规范情形与事件风险无需同时查明。 -/
theorem testingDuty_iff (t s e : FactStatus) :
    testingDuty.expected t s e = .established ↔
      t = .established ∧ (s = .established ∨ e = .established) := by
  change t.and (s.or e) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases s <;> cases e <;> simp [FactStatus.or]

/-- 对已触发的单次发现，核查一份报告的对象与时限。秒差缺证不等同于未报告。 -/
@[legal_model] def testingReport : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := testingSource
     methods := [.literal]
     conclusion := "向所在地疾控机构报告与两小时内须并存，内含届满点。"
     scopeNote := "仅核对该份报告，不从单份不符推断机构违法。"
     assumptions := ["自对应发现至报告的精确非负秒差，两小时为7200秒，不取整。"]
     externalFacts := ["向所在地疾控机构报告的事实及两时点。"] },
   fun localCDC elapsed => localCDC.and (match elapsed with
     | none => .undetermined
     | some seconds => FactStatus.ofBool (decide (seconds ≤ 7200)))⟩

/-- 端点计入，超时或对象错误均不能通过。 -/
theorem testingReport_iff (cdc : FactStatus) (seconds : Nat) :
    testingReport.expected cdc (some seconds) = .established ↔
      cdc = .established ∧ seconds ≤ 7200 := by
  by_cases h : seconds ≤ 7200 <;> simp [testingReport, FactStatus.and_eq_established_iff, FactStatus.ofBool, h]

/-- 时间未知时，只有已否定的报告对象能直接排除符合。 -/
theorem missingTime (cdc : FactStatus) :
    testingReport.expected cdc none =
      if cdc = .negated then .negated else .undetermined := by
  cases cdc <;> decide

example : testingDuty.expected .established .established .negated = .established ∧
    testingDuty.expected .established .negated .undetermined = .undetermined ∧
    testingReport.expected .established (some 7199) = .established ∧
    testingReport.expected .established (some 7200) = .established ∧
    testingReport.expected .established (some 7201) = .negated ∧
    testingReport.expected .negated (some 0) = .negated := by decide

@[legal_source] def unitSource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_081", "2025-09-12", 30, "4"⟩
  quotation := "有关单位发现本单位发生或者可能发生突发公共卫生事件时，应当立即采取措施防止危害扩大，并立即向所在地疾病预防控制机构和有关行业主管部门报告。"

/-- 第30条第4款的两个报告对象，不能用一般报告对象名单替换。 -/
@[legal_model, legal_non_action] inductive UnitRecipient where
  | localCDC -- 所在地疾病预防控制机构
  | industry -- 有关行业主管部门
  deriving DecidableEq

@[legal_model] def unitRecipients : LegalModel (List UnitRecipient) :=
  ⟨{ source := unitSource
     methods := [.literal]
     conclusion := "和连接两个并列必报对象。"
     scopeNote := "适用于发现本单位事件或风险的有关单位。" },
   [.localCDC, .industry]⟩

@[legal_model] def unitMapping : LegalModel.EnumerationMapping unitRecipients :=
  { entries := [("所在地疾病预防控制机构", [.localCDC]), ("有关行业主管部门", [.industry])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 有关单位发现本单位事件或风险后，能否确认三项要求全部落实。 -/
@[legal_model] def unitResponse :
    LegalModel (FactStatus → (UnitRecipient → FactStatus) → FactStatus) :=
  ⟨{ source := unitSource
     methods := [.literal]
     conclusion := "并连接防止危害扩大与报告，和连接两个报告对象，三者均须立即履行。"
     scopeNote := "限已发现本单位发生或可能发生事件的有关单位。"
     externalFacts := ["立即采取防扩措施、立即向所在地疾控机构及有关行业主管部门报告分别核定。"] },
   fun containment sent => containment.and (FactStatus.all (unitRecipients.expected.map sent))⟩

/-- 单报疾控机构不能替代向行业主管部门报告，报告也不能替代防扩措施。 -/
theorem unitResponse_iff (m : FactStatus) (sent : UnitRecipient → FactStatus) :
    unitResponse.expected m sent = .established ↔
      m = .established ∧ sent .localCDC = .established ∧ sent .industry = .established := by
  simp [unitResponse, unitRecipients, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_source] def generalSource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_081", "2025-09-12", 31, "1"⟩
  quotation := "任何单位和个人发现发生或者可能发生突发公共卫生事件时，应当立即通过热线电话等渠道向所在地人民政府、有关主管部门或者疾病预防控制机构报告。"

/-- 已核定主体为单位或个人，输入发现已发生、可能发生的事实。 -/
@[legal_model] def generalDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := generalSource
     methods := [.literal]
     conclusion := "可能发生即足以触发立即报告，无须等待确认发生。"
     scopeNote := "只核对一般报告触发条件，不确定与其他义务的优先关系。"
     externalFacts := ["发现已发生、可能发生的事实。"] }, FactStatus.or⟩

/-- 检验检测机构发现可能发生事件时，两条的文字触发条件并存。 -/
theorem concurrentTriggers (specified occurred : FactStatus) :
    generalDuty.expected occurred .established = .established ∧
    testingDuty.expected .established specified
      (occurred.or .established) = .established := by
  cases occurred <;> cases specified <;> decide

/-- 第31条的报告对象类别。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | localGovernment -- 所在地人民政府
  | competentDepartment -- 有关主管部门
  | diseaseControl -- 疾病预防控制机构
  deriving DecidableEq

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := generalSource
     methods := [.literal]
     conclusion := "或者连接三类可选报告对象。"
     scopeNote := "只列对象，不将热线电话作为唯一渠道。" },
   [.localGovernment, .competentDepartment, .diseaseControl]⟩

@[legal_model] def recipientMapping : LegalModel.EnumerationMapping recipients :=
  { entries := [("所在地人民政府", [.localGovernment]), ("有关主管部门", [.competentDepartment]),
      ("疾病预防控制机构", [.diseaseControl])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 对每类对象输入是否已通过适当渠道立即报告。 -/
@[legal_model] def generalReport : LegalModel ((Recipient → FactStatus) → FactStatus) :=
  ⟨{ source := generalSource
     methods := [.literal]
     conclusion := "至少向一类对象立即报告即可满足本条报告要求。"
     scopeNote := "限发现事件发生或可能发生的单位和个人，不据此免除第三十条义务。"
     externalFacts := ["各对象的对应性、渠道适当性及立即性。"] },
   fun sent => recipients.expected.foldr (fun r acc => (sent r).or acc) .negated⟩

/-- 任一成立即可，其他对象未明不妨碍确认。 -/
theorem generalReport_iff (sent : Recipient → FactStatus) :
    generalReport.expected sent = .established ↔
      sent .localGovernment = .established ∨ sent .competentDepartment = .established ∨
      sent .diseaseControl = .established := by
  simp only [generalReport, recipients, List.foldr]
  cases sent .localGovernment <;> cases sent .competentDepartment <;>
    cases sent .diseaseControl <;> decide

/-- 同一单位仅立即报告所在地疾控机构时，两条的履行判断分离，不裁断适用优先。 -/
theorem cdcOnly (measures : FactStatus) :
    generalReport.expected (fun r => if r = .diseaseControl then .established else .negated)
      = .established ∧ unitResponse.expected measures
        (fun r => if r = .localCDC then .established else .negated) = .negated := by
  cases measures <;> decide

@[legal_source] def exclusionSource : LawSource.SourceText where
  provision := ⟨.registered "cn_04_081", "2025-09-12", 32, "1"⟩
  quotation := "对单位和个人的报告，经调查不属于突发公共卫生事件的，报告的单位和个人不承担法律责任。"

/-- 是否可援引本条对该报告免责。调查排除是一项完整事实，调查未结为未定。 -/
@[legal_model] def protection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := exclusionSource
     methods := [.literal]
     conclusion := "单位或个人作出报告且经调查排除事件时，该报告受免责保护。"
     scopeNote := "仅及报告本身，未触发本条不反推有责。"
     externalFacts := ["报告行为和调查排除结论。"] },
   fun reported ruledOut => reported.and ruledOut⟩

theorem protection_iff (reported ruledOut : FactStatus) :
    protection.expected reported ruledOut = .established ↔
      reported = .established ∧ ruledOut = .established :=
  FactStatus.and_eq_established_iff _ _

example : protection.expected .established .undetermined = .undetermined ∧
    protection.expected .established .established = .established ∧
    protection.expected .negated .established = .negated := by decide

/-! ### 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive ReportingClause where
  | art30Para1ReportingSystem
  | art30Para1ReportingSpec
  | art30Para2MedicalReport
  | art30Para3TestingReport
  | art30Para4UnitImmediateResponse
  | art31Para1GeneralReport
  | art32Para1GoodFaithExemption
  deriving DecidableEq

@[legal_model] def art30Para1SysModel : LegalModel (List ReportingClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 30 "1"
    "国家建立健全突发公共卫生事件报告制度。").literalModel
    "国家建立健全突发公共卫生事件报告制度。"
    "仅核对第 30 条第 1 款第 1 句。"
    [.art30Para1ReportingSystem]
@[legal_model] def art30Para1SysMap : LegalModel.EnumerationMapping art30Para1SysModel :=
  art30Para1SysModel.mapSingleExplicit "国家建立健全突发公共卫生事件报告制度" [.art30Para1ReportingSystem]

@[legal_model] def art30Para1SpecModel : LegalModel (List ReportingClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 30 "1"
    "国务院卫生健康主管部门会同国务院疾病预防控制部门制定突发公共卫生事件报告规范。").literalModel
    "国务院卫生健康主管部门会同国务院疾病预防控制部门制定突发公共卫生事件报告规范。"
    "仅核对第 30 条第 1 款第 2 句。"
    [.art30Para1ReportingSpec]
@[legal_model] def art30Para1SpecMap : LegalModel.EnumerationMapping art30Para1SpecModel :=
  art30Para1SpecModel.mapSingleExplicit "国务院卫生健康主管部门会同国务院疾病预防控制部门制定突发公共卫生事件报告规范" [.art30Para1ReportingSpec]
@[norm_projection] def art30Para1SpecProjection : LegalModel.EnumerationProjection art30Para1SpecModel :=
  art30Para1SpecMap.statement .duty "国务院卫生健康主管部门会同国务院疾病预防控制部门"
    (decode := art30Para1SpecMap.decodeExact
      "制定突发公共卫生事件报告规范"
      "国务院卫生健康主管部门会同国务院疾病预防控制部门制定突发公共卫生事件报告规范")

@[legal_model] def art30Para2Model : LegalModel (List ReportingClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_081", "2025-09-12"⟩ 30 "2"
    "医疗卫生机构及其执行职务的人员发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时，应当于两小时内通过网络直报系统进行报告；不具备网络直报条件的，应当通过电话、传真等方式向所在地疾病预防控制机构报告。").literalModel
    "医疗卫生机构及其执行职务人员须于两小时内通过网络直报或备选方式报告。"
    "仅核对第 30 条第 2 款。"
    [.art30Para2MedicalReport]
@[legal_model] def art30Para2Map : LegalModel.EnumerationMapping art30Para2Model :=
  art30Para2Model.mapSingleExplicit
    "医疗卫生机构及其执行职务的人员发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时，应当于两小时内通过网络直报系统进行报告；不具备网络直报条件的，应当通过电话、传真等方式向所在地疾病预防控制机构报告"
    [.art30Para2MedicalReport]
@[norm_projection] def art30Para2Projection : LegalModel.EnumerationProjection art30Para2Model :=
  art30Para2Map.statement .duty "医疗卫生机构及其执行职务的人员"
    (decode := art30Para2Map.decodeExact
      "于两小时内通过网络直报系统进行报告；不具备网络直报条件的，应当通过电话、传真等方式向所在地疾病预防控制机构报告"
      "医疗卫生机构及其执行职务的人员发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时，应当于两小时内通过网络直报系统进行报告；不具备网络直报条件的，应当通过电话、传真等方式向所在地疾病预防控制机构报告")
    (prerequisites := ["发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时"])
    (proceduralTiming := some "两小时内")

@[legal_model] def art30Para3Model : LegalModel (List ReportingClause) :=
  testingSource.literalModel
    "检验检测机构发现规定情形或突发公共卫生事件须于两小时内向所在地疾控机构报告。"
    "仅核对第 30 条第 3 款。"
    [.art30Para3TestingReport]
@[legal_model] def art30Para3Map : LegalModel.EnumerationMapping art30Para3Model :=
  art30Para3Model.mapSingleExplicit
    "检验检测机构发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时，应当于两小时内向所在地疾病预防控制机构报告"
    [.art30Para3TestingReport]
@[norm_projection] def art30Para3Projection : LegalModel.EnumerationProjection art30Para3Model :=
  art30Para3Map.statement .duty "检验检测机构"
    (decode := art30Para3Map.decodeExact
      "于两小时内向所在地疾病预防控制机构报告"
      "检验检测机构发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时，应当于两小时内向所在地疾病预防控制机构报告")
    (prerequisites := ["发现突发公共卫生事件报告规范规定应当报告的有关情形，以及发现发生或者可能发生突发公共卫生事件时"])
    (proceduralTiming := some "两小时内")

@[legal_model] def art30Para4Model : LegalModel (List ReportingClause) :=
  unitSource.literalModel
    "有关单位发现本单位事件或风险须立即防扩并向所在地疾控机构和行业主管部门报告。"
    "仅核对第 30 条第 4 款。"
    [.art30Para4UnitImmediateResponse]
@[legal_model] def art30Para4Map : LegalModel.EnumerationMapping art30Para4Model :=
  art30Para4Model.mapSingleExplicit
    "有关单位发现本单位发生或者可能发生突发公共卫生事件时，应当立即采取措施防止危害扩大，并立即向所在地疾病预防控制机构和有关行业主管部门报告"
    [.art30Para4UnitImmediateResponse]
@[norm_projection] def art30Para4Projection : LegalModel.EnumerationProjection art30Para4Model :=
  art30Para4Map.statement .duty "有关单位"
    (decode := art30Para4Map.decodeExact
      "立即采取措施防止危害扩大，并立即向所在地疾病预防控制机构和有关行业主管部门报告"
      "有关单位发现本单位发生或者可能发生突发公共卫生事件时，应当立即采取措施防止危害扩大，并立即向所在地疾病预防控制机构和有关行业主管部门报告")
    (prerequisites := ["发现本单位发生或者可能发生突发公共卫生事件时"])
    (proceduralTiming := some "立即")

@[legal_model] def art31Para1Model : LegalModel (List ReportingClause) :=
  generalSource.literalModel
    "任何单位和个人发现突发公共卫生事件或风险须立即通过热线电话等渠道向列明对象报告。"
    "仅核对第 31 条第 1 款。"
    [.art31Para1GeneralReport]
@[legal_model] def art31Para1Map : LegalModel.EnumerationMapping art31Para1Model :=
  art31Para1Model.mapSingleExplicit
    "任何单位和个人发现发生或者可能发生突发公共卫生事件时，应当立即通过热线电话等渠道向所在地人民政府、有关主管部门或者疾病预防控制机构报告"
    [.art31Para1GeneralReport]
@[norm_projection] def art31Para1Projection : LegalModel.EnumerationProjection art31Para1Model :=
  art31Para1Map.statement .duty "任何单位和个人"
    (decode := art31Para1Map.decodeExact
      "立即通过热线电话等渠道向所在地人民政府、有关主管部门或者疾病预防控制机构报告"
      "任何单位和个人发现发生或者可能发生突发公共卫生事件时，应当立即通过热线电话等渠道向所在地人民政府、有关主管部门或者疾病预防控制机构报告")
    (prerequisites := ["发现发生或者可能发生突发公共卫生事件时"])
    (proceduralTiming := some "立即")

@[legal_model] def art32Para1Model : LegalModel (List ReportingClause) :=
  exclusionSource.literalModel
    "经调查不属于突发公共卫生事件的，报告的单位和个人不承担法律责任。"
    "仅核对第 32 条第 1 款。"
    [.art32Para1GoodFaithExemption]
@[legal_model] def art32Para1Map : LegalModel.EnumerationMapping art32Para1Model :=
  art32Para1Model.mapSingleExplicit "对单位和个人的报告，经调查不属于突发公共卫生事件的，报告的单位和个人不承担法律责任" [.art32Para1GoodFaithExemption]
@[norm_projection] def art32Para1Projection : LegalModel.EnumerationProjection art32Para1Model :=
  art32Para1Map.statement .exemption "报告的单位和个人"
    (decode := art32Para1Map.decodeExact
      "不承担法律责任"
      "对单位和个人的报告，经调查不属于突发公共卫生事件的，报告的单位和个人不承担法律责任")
    (prerequisites := ["对单位和个人的报告，经调查不属于突发公共卫生事件的"])

end CnLaw.Semantics.PublicHealthEmergency.Reporting
