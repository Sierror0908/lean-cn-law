import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海警法》第四章 海上行政案件快速办理
2021-01-22 通过并公布，依第84条自 2021-02-01 施行。按全国目录施行日定位。
外交部所载主席令第七十一号及全文
https://www.mfa.gov.cn/wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/hyfxzhxfl/202303/P020230313590000926661.pdf

先查第31条排除事由，再合并第30条第1款准入条件。
第30条第4款另查实际快速办理案件的处理决定时限，不由准入推断已选择程序。
不涉及第2、3款取证及笔录规则。
-/

namespace CnLaw.Semantics.Administrative.CoastGuard.Expedited
open CnLaw CnLaw.Organization

@[legal_source] def art31 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_073", "2021-01-22", 31, "1"⟩
  quotation := "海上行政案件有下列情形之一，不适用快速办理：\n（一）依法应当适用听证程序的；\n（二）可能作出十日以上行政拘留处罚的；\n（三）有重大社会影响的；\n（四）可能涉嫌犯罪的；\n（五）其他不宜快速办理的。"

/-- 依次为法定听证、可能拘留达到门槛、重大社会影响、可能涉嫌犯罪和兜底事由。 -/
@[legal_model, legal_non_action] inductive Bar where
  | hearing | detention | impact | crime | other
  deriving DecidableEq

@[legal_model] def bars : LegalModel (List Bar) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "各项均能独立排除快速办理，末项保留开放判断。"
     scopeNote := "列全五项类别，不穷举不宜快速办理的事实。" },
   [.hearing, .detention, .impact, .crime, .other]⟩

@[legal_model] def barMapping : LegalModel.EnumerationMapping bars where
  entries := [("依法应当适用听证程序", [.hearing]), ("可能作出十日以上行政拘留处罚", [.detention]),
              ("有重大社会影响", [.impact]), ("可能涉嫌犯罪", [.crime]), ("其他不宜快速办理", [.other])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 同一海上行政案件的事前评估。已知不可能拘留记零日，可能上限未核定记 none。 -/
@[legal_model] structure Risks where
  hearingRequired : FactStatus
  maxPossibleDays : Option Nat
  majorImpact : FactStatus
  possibleCrime : FactStatus
  otherwiseUnsuitable : FactStatus

/-- 逐项核查，第二项取可能判处的最高日数，不用最终实处日数。 -/
@[legal_model] def applies (r : Risks) : Bar → FactStatus
  | .hearing => r.hearingRequired
  | .detention => match r.maxPossibleDays with
    | none => .undetermined
    | some d => .ofBool (decide (10 ≤ d))
  | .impact => r.majorImpact
  | .crime => r.possibleCrime
  | .other => r.otherwiseUnsuitable

@[legal_model] def clearOfBars : LegalModel (Risks → FactStatus) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "任一项成立即排除，故须逐项否定才能通过。十日以上含十日。"
     scopeNote := "通过排除检查不能单独确立快速办理资格。"
     assumptions := ["以个案可能作出的最高行政拘留日数表示是否可能达到十日，无拘留可能记零。"]
     externalFacts := ["法定听证要求、拘留可能范围、重大影响、可能涉罪及其他不宜情形分别核定。"] },
   fun r => FactStatus.all (bars.expected.map fun b => (applies r b).not)⟩

/-- 不论其余事实是否查清，任何一项成立都足以否定通过。 -/
theorem any_bar_blocks (r : Risks) (b : Bar) (h : applies r b = .established) :
    clearOfBars.expected r = .negated := by
  have blocked (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  change FactStatus.all [(applies r .hearing).not, (applies r .detention).not,
    (applies r .impact).not, (applies r .crime).not, (applies r .other).not] = _
  have stop (x : FactStatus) : FactStatus.negated.and x = .negated := rfl
  cases b <;> simp only [h, FactStatus.all, FactStatus.not, blocked, stop]

/-- 其余四项均排除时，可能拘留日数的完整边界，包括未核定。 -/
theorem detention_boundary (d : Option Nat) :
    clearOfBars.expected ⟨.negated, d, .negated, .negated, .negated⟩ =
      match d with
      | none => .undetermined
      | some n => if n < 10 then .established else .negated := by
  cases d with
  | none => rfl
  | some n =>
    by_cases h : 10 ≤ n
    · simp [clearOfBars, bars, applies, h, Nat.not_lt.mpr h, FactStatus.all,
        FactStatus.ofBool, FactStatus.not, FactStatus.and]
    · simp [clearOfBars, bars, applies, h, Nat.lt_of_not_ge h, FactStatus.all,
        FactStatus.ofBool, FactStatus.not, FactStatus.and]

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_073", "2021-01-22", 30, "1"⟩
  quotation := "对不适用当场处罚，但事实清楚，当事人自愿认错认罚，且对违法事实和法律适用没有异议的海上行政案件，海警机构征得当事人书面同意后，可以通过简化取证方式和审核审批等措施快速办理。"

/-- 当场处罚的可适用性、事实清楚、自愿认错认罚、两类异议、书面同意各自核定。 -/
@[legal_model] structure CaseFacts where
  onSpotApplicable : FactStatus
  factsClear : FactStatus
  voluntaryAdmissionAndAcceptance : FactStatus
  factualObjection : FactStatus
  legalObjection : FactStatus
  writtenConsent : FactStatus
  risks : Risks

@[legal_model] def eligible : LegalModel (CaseFacts → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal, .systematic]
     supporting := [⟨art31, .relatedProvision, "同版第31条任一排除事由优先阻却许可。"⟩]
     conclusion := "不适用当场处罚区别于未实际当场处罚。无异议须兼及事实与法律，书面同意独立于认错认罚。"
     scopeNote := "仅判断海警机构对海上行政案件的快速办理许可，不强制选择。"
     externalFacts := ["当场处罚适用性须综合其他规定核定，另查事实清楚程度、当事人意思表示和各排除事由。"] },
   fun c => FactStatus.all [c.onSpotApplicable.not, c.factsClear,
     c.voluntaryAdmissionAndAcceptance, c.factualObjection.not, c.legalObjection.not,
     c.writtenConsent, clearOfBars.expected c.risks]⟩

/-- 许可成立要求所有正面要件齐备并逐项排除第31条各事由。 -/
theorem eligible_iff (c : CaseFacts) :
    eligible.expected c = .established ↔
      c.onSpotApplicable = .negated ∧ c.factsClear = .established ∧
      c.voluntaryAdmissionAndAcceptance = .established ∧ c.factualObjection = .negated ∧
      c.legalObjection = .negated ∧ c.writtenConsent = .established ∧
      ∀ b : Bar, applies c.risks b = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have exhaustive (p : Bar → Prop) : (∀ b, p b) ↔
      p .hearing ∧ p .detention ∧ p .impact ∧ p .crime ∧ p .other :=
    ⟨fun h => ⟨h _, h _, h _, h _, h _⟩, by
      rintro ⟨a,b,c',d,e⟩ x
      cases x <;> assumption⟩
  rw [exhaustive]
  simp [eligible, clearOfBars, bars, FactStatus.all, FactStatus.and_eq_established_iff, neg]

-- 其他条件不变，十日即排除；欠缺书面同意或法律适用有异议亦不能快速办理。
example :
    let r : Risks := ⟨.negated, some 9, .negated, .negated, .negated⟩
    let c : CaseFacts := ⟨.negated, .established, .established, .negated, .negated, .established, r⟩
    eligible.expected c = .established ∧
    eligible.expected {c with risks := {r with maxPossibleDays := some 10}} = .negated ∧
    eligible.expected {c with risks := {r with maxPossibleDays := none}} = .undetermined ∧
    eligible.expected {c with writtenConsent := .negated} = .negated ∧
    eligible.expected {c with legalObjection := .established} = .negated := by decide

@[legal_source] def art30p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_073", "2021-01-22", 30, "4"⟩
  quotation := "对快速办理的海上行政案件，海警机构应当在当事人到案后四十八小时内作出处理决定。"

/-- 已快速办理且已有处理决定的案件。输入为依法计入期间的秒数，未核定时不判断迟延。 -/
@[legal_model] def timely : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art30p4
     methods := [.literal]
     conclusion := "到案触发时限，作出决定为终点，四十八小时内包含上限。"
     scopeNote := "仅检查决定是否及时，不判断程序选择是否合法或逾期后果。"
     assumptions := ["一小时折合3600秒。"]
     externalFacts := ["当事人到案至海警机构作出处理决定之间依法计入的秒数由外部核定。"] },
   fun elapsed => match elapsed with
   | none => .undetermined
   | some s => .ofBool (decide (s ≤ 48 * 3600))⟩

theorem late_iff (s : Nat) : timely.expected (some s) = .negated ↔ 172800 < s := by
  simp [timely, FactStatus.ofBool]
  split <;> simp_all <;> omega

theorem timing_unknown_iff (elapsed : Option Nat) :
    timely.expected elapsed = .undetermined ↔ elapsed = none := by
  cases elapsed with
  | none => decide
  | some s =>
    simp [timely, FactStatus.ofBool]
    split <;> simp

example : timely.expected (some 172799) = .established ∧
    timely.expected (some 172800) = .established ∧
    timely.expected (some 172801) = .negated := by decide


/-! ## NormVerify 逐条原文—规则机器对照投影（第30、31条） -/

/-- 第31条第1.1款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt31p1_1Item1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt31p1_1Item1Scope : LegalModel (List NvArt31p1_1Item1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 31) "1.1"
    "（一）依法应当适用听证程序的；").literalModel
    "对应第31条第1.1款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt31p1_1Item1Mapping : LegalModel.EnumerationMapping nvArt31p1_1Item1Scope :=
  nvArt31p1_1Item1Scope.mapSingle "（一）依法应当适用听证程序的；"

/-- 第31条第1.2款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt31p1_2Item2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt31p1_2Item2Scope : LegalModel (List NvArt31p1_2Item2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 31) "1.2"
    "（二）可能作出十日以上行政拘留处罚的；").literalModel
    "对应第31条第1.2款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt31p1_2Item2Mapping : LegalModel.EnumerationMapping nvArt31p1_2Item2Scope :=
  nvArt31p1_2Item2Scope.mapSingle "（二）可能作出十日以上行政拘留处罚的；"

/-- 第31条第1.3款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt31p1_3Item3Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt31p1_3Item3Scope : LegalModel (List NvArt31p1_3Item3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 31) "1.3"
    "（三）有重大社会影响的；").literalModel
    "对应第31条第1.3款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt31p1_3Item3Mapping : LegalModel.EnumerationMapping nvArt31p1_3Item3Scope :=
  nvArt31p1_3Item3Scope.mapSingle "（三）有重大社会影响的；"

/-- 第31条第1.4款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt31p1_4Item4Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt31p1_4Item4Scope : LegalModel (List NvArt31p1_4Item4Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 31) "1.4"
    "（四）可能涉嫌犯罪的；").literalModel
    "对应第31条第1.4款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt31p1_4Item4Mapping : LegalModel.EnumerationMapping nvArt31p1_4Item4Scope :=
  nvArt31p1_4Item4Scope.mapSingle "（四）可能涉嫌犯罪的；"

/-- 第31条第1.5款（项）补齐原文字符映射（上游抽取记录省略该段原文）。 -/
@[legal_model, legal_non_action] inductive NvArt31p1_5Item5Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt31p1_5Item5Scope : LegalModel (List NvArt31p1_5Item5Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 31) "1.5"
    "（五）其他不宜快速办理的。").literalModel
    "对应第31条第1.5款（项）原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt31p1_5Item5Mapping : LegalModel.EnumerationMapping nvArt31p1_5Item5Scope :=
  nvArt31p1_5Item5Scope.mapSingle "（五）其他不宜快速办理的。"

/-- 第30条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt30p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt30p1Scope : LegalModel (List NvArt30p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 30) "1"
    "对不适用当场处罚，但事实清楚，当事人自愿认错认罚，且对违法事实和法律适用没有异议的海上行政案件，海警机构征得当事人书面同意后，可以通过简化取证方式和审核审批等措施快速办理。").literalModel
    "对应第30条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt30p1Mapping : LegalModel.EnumerationMapping nvArt30p1Scope :=
  nvArt30p1Scope.mapSingle "对不适用当场处罚，但事实清楚，当事人自愿认错认罚，且对违法事实和法律适用没有异议的海上行政案件，海警机构征得当事人书面同意后，可以通过简化取证方式和审核审批等措施快速办理。"

@[norm_projection] def nvArt30p1Projection :
    LegalModel.EnumerationProjection nvArt30p1Scope :=
  nvArt30p1Mapping.statement .permission "海警机构"
    (decode := nvArt30p1Mapping.decodeExact
      "通过简化取证方式和审核审批等措施快速办理海上行政案件"
      "对不适用当场处罚，但事实清楚，当事人自愿认错认罚，且对违法事实和法律适用没有异议的海上行政案件，海警机构征得当事人书面同意后，可以通过简化取证方式和审核审批等措施快速办理。")
    (prerequisites := ["不适用当场处罚，但事实清楚，当事人自愿认错认罚，且对违法事实和法律适用没有异议", "征得当事人书面同意"])

/-- 第30条第2款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt30p2Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt30p2Scope : LegalModel (List NvArt30p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 30) "2"
    "对符合快速办理条件的海上行政案件，当事人在自行书写材料或者询问笔录中承认违法事实、认错认罚，并有视听资料、电子数据、检查笔录等关键证据能够相互印证的，海警机构可以不再开展其他调查取证工作。").literalModel
    "对应第30条第2款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt30p2Mapping : LegalModel.EnumerationMapping nvArt30p2Scope :=
  nvArt30p2Scope.mapSingle "对符合快速办理条件的海上行政案件，当事人在自行书写材料或者询问笔录中承认违法事实、认错认罚，并有视听资料、电子数据、检查笔录等关键证据能够相互印证的，海警机构可以不再开展其他调查取证工作。"

@[norm_projection] def nvArt30p2Projection :
    LegalModel.EnumerationProjection nvArt30p2Scope :=
  nvArt30p2Mapping.statement .permission "海警机构"
    (decode := nvArt30p2Mapping.decodeExact
      "不再开展其他调查取证工作"
      "对符合快速办理条件的海上行政案件，当事人在自行书写材料或者询问笔录中承认违法事实、认错认罚，并有视听资料、电子数据、检查笔录等关键证据能够相互印证的，海警机构可以不再开展其他调查取证工作。")
    (prerequisites := ["符合快速办理条件的海上行政案件", "当事人在自行书写材料或者询问笔录中承认违法事实、认错认罚", "有视听资料、电子数据、检查笔录等关键证据能够相互印证"])

/-- 第30条第3款第1项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt30p3aClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt30p3aScope : LegalModel (List NvArt30p3aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 30) "3"
    "使用执法记录仪等设备对询问过程录音录像的，可以替代书面询问笔录。").literalModel
    "对应第30条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt30p3aMapping : LegalModel.EnumerationMapping nvArt30p3aScope :=
  nvArt30p3aScope.mapSingle "使用执法记录仪等设备对询问过程录音录像的，可以替代书面询问笔录。"

@[norm_projection] def nvArt30p3aProjection :
    LegalModel.EnumerationProjection nvArt30p3aScope :=
  nvArt30p3aMapping.statement .permission "海警机构"
    (decode := nvArt30p3aMapping.decodeExact
      "使用执法记录仪等设备对询问过程录音录像替代书面询问笔录"
      "使用执法记录仪等设备对询问过程录音录像的，可以替代书面询问笔录。")
    (prerequisites := ["使用执法记录仪等设备对询问过程录音录像"])

/-- 第30条第3款第2项规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt30p3bClause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt30p3bScope : LegalModel (List NvArt30p3bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 30) "3"
    "必要时，对视听资料的关键内容和相应时间段等作文字说明。").literalModel
    "对应第30条第3款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt30p3bMapping : LegalModel.EnumerationMapping nvArt30p3bScope :=
  nvArt30p3bScope.mapSingle "必要时，对视听资料的关键内容和相应时间段等作文字说明。"

@[norm_projection] def nvArt30p3bProjection :
    LegalModel.EnumerationProjection nvArt30p3bScope :=
  nvArt30p3bMapping.statement .permission "海警机构"
    (decode := nvArt30p3bMapping.decodeExact
      "对视听资料的关键内容和相应时间段等作文字说明"
      "必要时，对视听资料的关键内容和相应时间段等作文字说明。")
    (prerequisites := ["必要时"])

/-- 第30条第4款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt30p4Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt30p4Scope : LegalModel (List NvArt30p4Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 30) "4"
    "对快速办理的海上行政案件，海警机构应当在当事人到案后四十八小时内作出处理决定。").literalModel
    "对应第30条第4款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt30p4Mapping : LegalModel.EnumerationMapping nvArt30p4Scope :=
  nvArt30p4Scope.mapSingle "对快速办理的海上行政案件，海警机构应当在当事人到案后四十八小时内作出处理决定。"

@[norm_projection] def nvArt30p4Projection :
    LegalModel.EnumerationProjection nvArt30p4Scope :=
  nvArt30p4Mapping.statement .duty "海警机构"
    (decode := nvArt30p4Mapping.decodeExact
      "在当事人到案后四十八小时内作出处理决定"
      "对快速办理的海上行政案件，海警机构应当在当事人到案后四十八小时内作出处理决定。")
    (prerequisites := ["对快速办理的海上行政案件"])
    (proceduralTiming := some "当事人到案后四十八小时内")
    (quantityConstraint := some "四十八小时")

/-- 第31条第1款规范投影。 -/
@[legal_model, legal_non_action] inductive NvArt31p1Clause where
  | clause
  deriving DecidableEq, Repr

@[legal_model] def nvArt31p1Scope : LegalModel (List NvArt31p1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_073", "2021-01-22"⟩ (.ordinary 31) "1"
    "海上行政案件有下列情形之一，不适用快速办理").literalModel
    "对应第31条第1款原文规范对照。"
    "逐条原文—规则机器核验投影。"
    [.clause]

@[legal_model] def nvArt31p1Mapping : LegalModel.EnumerationMapping nvArt31p1Scope :=
  nvArt31p1Scope.mapSingle "海上行政案件有下列情形之一，不适用快速办理"

@[norm_projection] def nvArt31p1Projection :
    LegalModel.EnumerationProjection nvArt31p1Scope :=
  nvArt31p1Mapping.statement .exemption "海警机构"
    (decode := nvArt31p1Mapping.decodeExact
      "不适用快速办理"
      "海上行政案件有下列情形之一，不适用快速办理")
    (prerequisites := ["海上行政案件有下列情形之一：依法应当适用听证程序的；可能作出十日以上行政拘留处罚的；有重大社会影响的；可能涉嫌犯罪的；其他不宜快速办理的"])

end CnLaw.Semantics.Administrative.CoastGuard.Expedited
