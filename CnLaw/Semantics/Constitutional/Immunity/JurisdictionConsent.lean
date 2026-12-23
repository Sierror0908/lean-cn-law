import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
/-!
# 《中华人民共和国外国国家豁免法》第3、4、5、6、9条的管辖豁免边界

2023-09-01 通过并公布，2024-01-01 施行。
https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/202309/t20230901_11137076.shtml

第3条确立管辖豁免原则及本法另有规定的例外通道；第4条明示接受管辖的五类方式
（第五项为开放列举）；第5条第一款四类拟制接受情形与第二款补救窗口；第6条三类
不视为接受管辖的边界；第9条境内相关行为侵权赔偿诉讼的例外。

各模型结论值均指**该条自身规范结论**的状态：established 为该条结论成立，
negated 为该条结论被否定，undetermined 为事实或适用前提未决。第5条第二款的
两种读法并行建模并比较分歧点。事实与行为定性均须另核，未决不作否定使用。
-/
namespace CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent
open CnLaw CnLaw.Organization

/-- 适用条件已核实时输出条内判断，否则保持未决。 -/
@[legal_auxiliary "通用适用门：适用条件未核实时不输出任何条内结论"]
def gate (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_auxiliary "适用门的三值展开：仅适用条件成立时输出条内结论"]
private theorem gate_eq_established_iff (scope result : FactStatus) :
    gate scope result = .established ↔ scope = .established ∧ result = .established := by
  cases scope <;> cases result <;> simp [gate]

@[legal_auxiliary "适用门的三值展开：适用条件成立与否决定否定结论"]
private theorem gate_eq_negated_iff (scope result : FactStatus) :
    gate scope result = .negated ↔ scope = .established ∧ result = .negated := by
  cases scope <;> cases result <;> simp [gate]

@[legal_auxiliary "适用门的三值展开：适用条件未成立时为未决"]
private theorem gate_eq_undetermined_iff (scope result : FactStatus) :
    gate scope result = .undetermined ↔ scope ≠ .established ∨ result = .undetermined := by
  cases scope <;> cases result <;> simp [gate]

@[legal_auxiliary "五路三值析取的成立条件展开"]
private theorem any5_eq_established_iff (a b c d e : FactStatus) :
    FactStatus.any [a, b, c, d, e] = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
        d = .established ∨ e = .established := by
  simp [FactStatus.any, FactStatus.or_eq_established_iff]

@[legal_auxiliary "五路三值析取的否定条件展开：全部否定才得到否定"]
private theorem any5_eq_negated_iff (a b c d e : FactStatus) :
    FactStatus.any [a, b, c, d, e] = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧
        d = .negated ∧ e = .negated := by
  simp [FactStatus.any, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "五路三值析取的未决条件展开：无成立且至少一项未决"]
private theorem any5_eq_undetermined_iff (a b c d e : FactStatus) :
    FactStatus.any [a, b, c, d, e] = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧
        d ≠ .established ∧ e ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined ∨ e = .undetermined) := by
  simp [FactStatus.any, FactStatus.or_eq_undetermined_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

@[legal_auxiliary "四路三值析取的成立条件展开"]
private theorem any4_eq_established_iff (a b c d : FactStatus) :
    FactStatus.any [a, b, c, d] = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  simp [FactStatus.any, FactStatus.or_eq_established_iff]

@[legal_auxiliary "四路三值析取的否定条件展开：全部否定才得到否定"]
private theorem any4_eq_negated_iff (a b c d : FactStatus) :
    FactStatus.any [a, b, c, d] = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated := by
  simp [FactStatus.any, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "四路三值析取的未决条件展开：无成立且至少一项未决"]
private theorem any4_eq_undetermined_iff (a b c d : FactStatus) :
    FactStatus.any [a, b, c, d] = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧ d ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨ d = .undetermined) := by
  simp [FactStatus.any, FactStatus.or_eq_undetermined_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[legal_auxiliary "三路三值析取的成立条件展开"]
private theorem any3_eq_established_iff (a b c : FactStatus) :
    FactStatus.any [a, b, c] = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  simp [FactStatus.any, FactStatus.or_eq_established_iff]

@[legal_auxiliary "三路三值析取的否定条件展开：全部否定才得到否定"]
private theorem any3_eq_negated_iff (a b c : FactStatus) :
    FactStatus.any [a, b, c] = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  simp [FactStatus.any, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "三路三值析取的未决条件展开：无成立且至少一项未决"]
private theorem any3_eq_undetermined_iff (a b c : FactStatus) :
    FactStatus.any [a, b, c] = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  simp [FactStatus.any, FactStatus.or_eq_undetermined_iff]
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第三条：管辖豁免原则与例外通道 -/

@[legal_model] def defaultImmunity : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 3 "1"
       "外国国家及其财产在中华人民共和国的法院享有管辖豁免，本法另有规定的除外。"
     methods := [.literal]
     conclusion := "豁免为默认规则：本法其他条文未设例外时豁免成立（established），例外成立时豁免被否定（negated）。"
     scopeNote := "限中华人民共和国的法院的管辖豁免，不预断执行豁免及其他法域。"
     externalFacts := ["本法其他条文是否设立例外、该例外是否适用于本案。"] },
   fun otherProvision => otherProvision.not⟩

theorem default_immunity_established_iff (o : FactStatus) :
    defaultImmunity.expected o = .established ↔ o = .negated :=
  FactStatus.not_eq_established_iff o

theorem default_immunity_negated_iff (o : FactStatus) :
    defaultImmunity.expected o = .negated ↔ o = .established :=
  FactStatus.not_eq_negated_iff o

theorem default_immunity_undetermined_iff (o : FactStatus) :
    defaultImmunity.expected o = .undetermined ↔ o = .undetermined :=
  FactStatus.not_eq_undetermined_iff o

/-! ## 第四条：明示接受管辖的五类方式 -/

/-- 明示方式的类型。第五项是开放列举的残余项，保留原文开放性。 -/
@[legal_model, legal_non_action] inductive ExpressMode where
  | treaty | writtenAgreement | courtDocument | diplomaticChannel | otherExpress
  deriving DecidableEq, Repr

@[legal_model] def expressModes : LegalModel (List ExpressMode) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1"
       "外国国家通过下列方式之一明示就特定事项或者案件接受中华人民共和国的法院管辖的，对于就该事项或者案件提起的诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免：（一）国际条约；（二）书面协议；（三）向处理案件的中华人民共和国的法院提交书面文件；（四）通过外交渠道等方式向中华人民共和国提交书面文件；（五）其他明示接受中华人民共和国的法院管辖的方式。"
     methods := [.literal]
     conclusion := "五类明示方式择一即属明示接受管辖；第五项按原文为开放列举的兜底表述。"
     scopeNote := "只固定原文五类词项及第五项开放列举结构，方式是否成立另核；未列明明示方式是否归入第五项须外部归类。"
     assumptions := ["第五项为开放列举的残余项，未列明的明示方式是否构成明示接受须外部核定，本模型不预设归类。"]
     externalFacts := ["各方式是否成立、是否针对特定事项或者案件、未列明明示方式是否归入第五项。"] },
   [.treaty, .writtenAgreement, .courtDocument, .diplomaticChannel, .otherExpress]⟩

@[legal_model] def expressModeMapping : LegalModel.EnumerationMapping expressModes :=
  { entries := [("国际条约", [.treaty]), ("书面协议", [.writtenAgreement]),
                ("向处理案件的中华人民共和国的法院提交书面文件", [.courtDocument]),
                ("通过外交渠道等方式向中华人民共和国提交书面文件", [.diplomaticChannel]),
                ("其他明示接受中华人民共和国的法院管辖的方式", [.otherExpress])] }

/-- 第五项为开放列举的残余项：若某项明示方式经外部归类为 otherExpress，则五路析取包含它；
本定理不证明未列明行为应归入第五项，归类本身须外部核定。 -/
@[legal_auxiliary "第五项开放列举的残余语义：经外部归类为 otherExpress 的明示方式落入五路析取，不证明未分类行为的归类"]
theorem express_open_ended (m : FactStatus) (f : ExpressMode → FactStatus)
    (hOther : m = f .otherExpress) :
    FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
      f .diplomaticChannel, m] =
      FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
        f .diplomaticChannel, f .otherExpress] := by
  simp only [hOther]

@[legal_model] def expressConsent : LegalModel
    (FactStatus → FactStatus → (ExpressMode → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1"
       "外国国家通过下列方式之一明示就特定事项或者案件接受中华人民共和国的法院管辖的，对于就该事项或者案件提起的诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.1"
       "（一）国际条约；", .relatedProvision, "明示方式之一。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.2"
       "（二）书面协议；", .relatedProvision, "明示方式之二。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.3"
       "（三）向处理案件的中华人民共和国的法院提交书面文件；", .relatedProvision, "明示方式之三。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.4"
       "（四）通过外交渠道等方式向中华人民共和国提交书面文件；", .relatedProvision, "明示方式之四。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.5"
       "（五）其他明示接受中华人民共和国的法院管辖的方式。", .relatedProvision, "明示方式之五，开放列举的残余项。"⟩]
     conclusion := "诉讼就该事项或者案件提起且五类明示方式择一成立时，该外国国家不享有管辖豁免（established）。"
     scopeNote := "限明示接受，拟制接受见第五条；不预断方式的有效性与范围解释。"
     assumptions := ["「就该事项或者案件提起的诉讼」与说接受的事项对应性须单独核定。",
       "未列明的明示方式归入第五项属外部归类，本模型不证明该归类。"]
     externalFacts := ["各方式是否成立、是否针对特定事项或者案件、起诉是否对应同一事项或案件。"] },
   fun particular scope mode =>
     gate scope (particular.and (FactStatus.any
       [mode .treaty, mode .writtenAgreement, mode .courtDocument,
        mode .diplomaticChannel, mode .otherExpress]))⟩

theorem express_consent_established_iff (p s : FactStatus) (f : ExpressMode → FactStatus) :
    expressConsent.expected p s f = .established ↔
      s = .established ∧ p = .established ∧
        (f .treaty = .established ∨ f .writtenAgreement = .established ∨
          f .courtDocument = .established ∨ f .diplomaticChannel = .established ∨
          f .otherExpress = .established) := by
  simp only [expressConsent, gate_eq_established_iff, FactStatus.and_eq_established_iff,
    any5_eq_established_iff]

theorem express_consent_negated_iff (p s : FactStatus) (f : ExpressMode → FactStatus) :
    expressConsent.expected p s f = .negated ↔
      s = .established ∧
        (p = .negated ∨
          (f .treaty = .negated ∧ f .writtenAgreement = .negated ∧
            f .courtDocument = .negated ∧ f .diplomaticChannel = .negated ∧
            f .otherExpress = .negated)) := by
  simp only [expressConsent, gate_eq_negated_iff, FactStatus.and_eq_negated_iff,
    any5_eq_negated_iff]

theorem express_consent_undetermined_iff (p s : FactStatus) (f : ExpressMode → FactStatus) :
    expressConsent.expected p s f = .undetermined ↔
      s ≠ .established ∨
        (p = .undetermined ∧
          FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
            f .diplomaticChannel, f .otherExpress] ≠ .negated) ∨
        (p ≠ .negated ∧
          FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
            f .diplomaticChannel, f .otherExpress] = .undetermined) := by
  simp only [expressConsent, gate_eq_undetermined_iff, FactStatus.and_eq_undetermined_iff]

/-! ## 第五条第一款：拟制接受管辖的四类情形 -/

/-- 第5条第一款：四类拟制接受情形。第二项以参加诉讼为共同前提，答辩与反诉为择一。 -/
@[legal_model] def deemedConsent : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1"
       "外国国家有下列情形之一的，视为就特定事项或者案件接受中华人民共和国的法院管辖："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.1"
       "（一）作为原告向中华人民共和国的法院提起诉讼；", .relatedProvision, "情形之一。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.2"
       "（二）作为被告参加中华人民共和国的法院受理的诉讼，并就案件实体问题答辩或者提出反诉；", .relatedProvision, "情形之二：参加诉讼为共同前提，答辩与反诉择一。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.3"
       "（三）作为第三人参加中华人民共和国的法院受理的诉讼；", .relatedProvision, "情形之三。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.4"
       "（四）在中华人民共和国的法院作为原告提起诉讼或者作为第三人提出诉讼请求时，由于与该起诉或者该诉讼请求相同的法律关系或者事实被提起反诉。", .relatedProvision, "情形之四：相同法律关系或者事实的反诉为独立参数。"⟩]
     conclusion := "四类情形成立任一即视为就特定事项或者案件接受管辖（established）。"
     scopeNote := "第二款为第二项情形提供补救窗口，另见 reliefReading1、reliefReading2。"
     assumptions := ["第二项拆为参加诉讼与实体答辩或者反诉的合取；第四项的相同法律关系或者事实作为独立参数传入。"]
     externalFacts := ["各项情形事实、诉讼是否针对特定事项或者案件。"] },
   fun scope plaintiff participate answer counterclaim thirdParty sameBasisCounterclaim =>
     gate scope (FactStatus.any
       [plaintiff,
        participate.and (answer.or counterclaim),
        thirdParty,
        sameBasisCounterclaim])⟩

theorem deemed_consent_established_iff (s pl pa an cc tp sb : FactStatus) :
    deemedConsent.expected s pl pa an cc tp sb = .established ↔
      s = .established ∧
        (pl = .established ∨
          (pa = .established ∧ (an = .established ∨ cc = .established)) ∨
          tp = .established ∨ sb = .established) := by
  simp only [deemedConsent, gate_eq_established_iff, any4_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem deemed_consent_negated_iff (s pl pa an cc tp sb : FactStatus) :
    deemedConsent.expected s pl pa an cc tp sb = .negated ↔
      s = .established ∧ pl = .negated ∧
        (pa = .negated ∨ (an = .negated ∧ cc = .negated)) ∧
        tp = .negated ∧ sb = .negated := by
  simp only [deemedConsent, gate_eq_negated_iff, any4_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem deemed_consent_undetermined_iff (s pl pa an cc tp sb : FactStatus) :
    deemedConsent.expected s pl pa an cc tp sb = .undetermined ↔
      s ≠ .established ∨
        (pl ≠ .established ∧ (pa.and (an.or cc)) ≠ .established ∧
          tp ≠ .established ∧ sb ≠ .established ∧
          (pl = .undetermined ∨ (pa.and (an.or cc)) = .undetermined ∨
            tp = .undetermined ∨ sb = .undetermined)) := by
  simp only [deemedConsent, gate_eq_undetermined_iff, any4_eq_undetermined_iff]

/-! ## 第五条第二款：主张豁免的补救窗口与两种读法 -/

/-- 读法一：补救窗口仅及于实体答辩，合理时间为资格要件。
「不可能知道」以作出实体答辩之前为时间参照；仅有反诉而无实体答辩时，本读法无补救窗口。 -/
@[legal_model] def reliefReading1 : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "2"
       "外国国家有前款第二项规定的情形，但能够证明其作出上述答辩之前不可能知道有可主张豁免的事实的，可以在知道或者应当知道该事实后的合理时间内主张管辖豁免。"
     methods := [.literal]
     conclusion := "前款第二项情形成立、作出实体答辩前不可能知道可主张豁免的事实且在合理时间内主张时，补救成立（established）。"
     scopeNote := "本读法将「上述答辩」限读为就案件实体问题答辩，合理时间作资格要件；比较读法，不判司法解释立场。"
     assumptions := ["「上述答辩」仅指就案件实体问题答辩；反诉触发而实体答辩被否定时无补救。",
       "不可能知道以作出实体答辩之前为时间参照；仅有反诉而无实体答辩时，本读法下无补救。",
       "不可能知道与合理时间均为补救成立的要件。"]
     externalFacts := ["是否属于前款第二项情形、作出答辩前是否不可能知道可主张豁免的事实、是否在知道或者应当知道后的合理时间内主张。"] },
   fun participate answer counterclaim impossible withinTime =>
     gate (participate.and (answer.or counterclaim))
       ((answer.and impossible).and withinTime)⟩

/-- 读法二：补救窗口及于第二项全部情形；合理时间作程序指引。
「不可能知道」以作出答辩或者提出反诉之前为时间参照；仅有反诉时以提出反诉之前为准。 -/
@[legal_model] def reliefReading2 : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "2"
       "外国国家有前款第二项规定的情形，但能够证明其作出上述答辩之前不可能知道有可主张豁免的事实的，可以在知道或者应当知道该事实后的合理时间内主张管辖豁免。"
     methods := [.literal]
     conclusion := "前款第二项任一情形成立且作出答辩前不可能知道可主张豁免的事实时，补救成立（established）。"
     scopeNote := "本读法将「上述答辩」及于反诉触发情形，合理时间作程序指引；比较读法，不判司法解释立场。"
     assumptions := ["「上述答辩」及于第二项全部情形；合理时间不影响补救成立。",
       "不可能知道以作出答辩或者提出反诉之前为时间参照；仅有反诉时以提出反诉之前为准。"]
     externalFacts := ["是否属于前款第二项情形、作出答辩前是否不可能知道可主张豁免的事实。"] },
   fun participate answer counterclaim impossible _withinTime =>
     gate (participate.and (answer.or counterclaim)) impossible⟩

/-- 两种读法共有的事实输入：参加诉讼、实体答辩、反诉、作出答辩前不可能知道可主张豁免的事实、
在知道或者应当知道后的合理时间内主张。 -/
@[legal_model] structure ReliefCase where
  participate : FactStatus
  answer : FactStatus
  counterclaim : FactStatus
  impossible : FactStatus
  withinTime : FactStatus

/-- 两种补救读法共用的事实输入域：前款第二项情形（参加诉讼且实体答辩或者反诉）成立。 -/
@[legal_auxiliary "两种补救读法共用的事实输入域：前款第二项情形成立"]
private def reliefCaseDomain (c : ReliefCase) : Prop :=
  (c.participate.and (c.answer.or c.counterclaim)) = .established

theorem relief_reading1_established_iff (pa an cc imp wt : FactStatus) :
    reliefReading1.expected pa an cc imp wt = .established ↔
      pa = .established ∧ an = .established ∧ imp = .established ∧ wt = .established := by
  simp only [reliefReading1, gate_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]
  constructor
  · intro h
    exact ⟨h.1.1, h.2.1.1, h.2.1.2, h.2.2⟩
  · intro h
    exact ⟨⟨h.1, Or.inl h.2.1⟩, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- 读法一的域内否定充要式：前款第二项情形（参加诉讼且实体答辩或者反诉）成立，
且实体答辩、不可能知道或者合理时间三项中至少一项被否定，补救始得否定。 -/
theorem relief_reading1_negated_iff (pa an cc imp wt : FactStatus) :
    reliefReading1.expected pa an cc imp wt = .negated ↔
      (pa = .established ∧ (an = .established ∨ cc = .established)) ∧
        ((an = .negated ∨ imp = .negated) ∨ wt = .negated) := by
  simp only [reliefReading1, gate_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 读法一的三值完整刻画：仅在成立充要式与否定充要式均不满足时为未决，
未决不会被误报为否定。 -/
theorem relief_reading1_undetermined_iff (pa an cc imp wt : FactStatus) :
    reliefReading1.expected pa an cc imp wt = .undetermined ↔
      ¬ (pa = .established ∧ an = .established ∧ imp = .established ∧ wt = .established) ∧
      ¬ ((pa = .established ∧ (an = .established ∨ cc = .established)) ∧
        ((an = .negated ∨ imp = .negated) ∨ wt = .negated)) :=
  FactStatus.eq_undetermined_iff_of_established_negated
    (relief_reading1_established_iff pa an cc imp wt)
    (relief_reading1_negated_iff pa an cc imp wt)

theorem relief_reading2_established_iff (pa an cc imp wt : FactStatus) :
    reliefReading2.expected pa an cc imp wt = .established ↔
      pa = .established ∧ (an = .established ∨ cc = .established) ∧ imp = .established := by
  simp only [reliefReading2, gate_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- 读法二的域内否定充要式：前款第二项情形成立且不可能知道被否定，补救即被否定；
合理时间不影响本读法。 -/
theorem relief_reading2_negated_iff (pa an cc imp wt : FactStatus) :
    reliefReading2.expected pa an cc imp wt = .negated ↔
      (pa = .established ∧ (an = .established ∨ cc = .established)) ∧ imp = .negated := by
  simp only [reliefReading2, gate_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

/-- 读法二的三值完整刻画：仅在成立充要式与否定充要式均不满足时为未决。 -/
theorem relief_reading2_undetermined_iff (pa an cc imp wt : FactStatus) :
    reliefReading2.expected pa an cc imp wt = .undetermined ↔
      ¬ (pa = .established ∧ (an = .established ∨ cc = .established) ∧ imp = .established) ∧
      ¬ ((pa = .established ∧ (an = .established ∨ cc = .established)) ∧ imp = .negated) :=
  FactStatus.eq_undetermined_iff_of_established_negated
    (relief_reading2_established_iff pa an cc imp wt)
    (relief_reading2_negated_iff pa an cc imp wt)

/-- 适用范围内待核情形不得输出否定：前款第二项情形成立、仅某一要件待核时，
两种读法均保持未决；未采纳替代实现把未定改作否定。 -/
theorem relief_pending_not_negated :
    reliefReading1.expected .established .established .negated .undetermined .established = .undetermined ∧
      reliefReading2.expected .established .established .negated .undetermined .established = .undetermined ∧
      reliefReading1.expected .established .negated .negated .established .established = .undetermined ∧
      reliefReading2.expected .established .negated .negated .established .established = .undetermined := by
  decide

/-- 读法一的解释候选：将「上述答辩」限读为就案件实体问题答辩、合理时间作资格要件。
仅有反诉而无实体答辩时，本读法以实体答辩之前为「不可能知道」的时间参照，故无补救。 -/
@[legal_model] def reliefReading1Candidate : CnLaw.Interpretation.Candidate ReliefCase where
  id := "foreign-state-immunity-art5p2-entity-answer"
  provisionId := "cn_02_052:2024-01-01:5.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国外国国家豁免法》第5条第2款"
             effectiveDate := some 20240101
             scopeNote := "可接受候选读法，无有权确认；待法学复核。" }
  status := .admissibleOpen
  applies := reliefCaseDomain
  holds := fun c =>
    reliefReading1.expected c.participate c.answer c.counterclaim c.impossible c.withinTime = .established

/-- 读法二的解释候选：「上述答辩」及于第二项全部情形，合理时间作程序指引。
仅有反诉时，本读法以提出反诉之前为「不可能知道」的时间参照。 -/
@[legal_model] def reliefReading2Candidate : CnLaw.Interpretation.Candidate ReliefCase where
  id := "foreign-state-immunity-art5p2-all-item2"
  provisionId := "cn_02_052:2024-01-01:5.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国外国国家豁免法》第5条第2款"
             effectiveDate := some 20240101
             scopeNote := "可接受候选读法，无有权确认；待法学复核。" }
  status := .admissibleOpen
  applies := reliefCaseDomain
  holds := fun c =>
    reliefReading2.expected c.participate c.answer c.counterclaim c.impossible c.withinTime = .established

/-- 第5条第二款两种读法的候选绑定：并列登记，不预选其一。 -/
@[legal_model] def reliefCandidates :
    LegalModel (CnLaw.Interpretation.Candidate ReliefCase × CnLaw.Interpretation.Candidate ReliefCase) :=
  ⟨{ source := reliefReading1.reading.source
     methods := [.literal]
     conclusion := "并列登记「上述答辩」限实体答辩与及于第二项全部情形两种读法候选，不预选其一。"
     scopeNote := "两种候选均为可接受读法，无有权确认；同事实分歧由 relief_candidates_diverge 固定，法律取舍留待法学复核。"
     externalFacts := ["前款第二项情形、作出答辩前是否不可能知道可主张豁免的事实、是否在合理时间内主张。"] },
   (reliefReading1Candidate, reliefReading2Candidate)⟩

/-- 两种补救读法的候选登记约束：候选顺序、有效期起点、现行规则集资格与元数据固定；
任一候选的登记元数据被改动即被本定理拒绝。 -/
theorem relief_candidates_registry :
    reliefCandidates.expected.1 = reliefReading1Candidate ∧
      reliefCandidates.expected.2 = reliefReading2Candidate ∧
      reliefReading1Candidate.isCurrent = true ∧ reliefReading2Candidate.isCurrent = true ∧
      reliefReading1Candidate.basis.effectiveDate = some 20240101 ∧
      reliefReading2Candidate.basis.effectiveDate = some 20240101 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 候选域谓词固定：前款第二项情形为「参加诉讼 ∧（实体答辩 ∨ 反诉）」，参加诉讼单独否定或仅一方成立均不属该域。 -/
theorem relief_case_domain_iff (c : ReliefCase) :
    reliefCaseDomain c ↔
      (c.participate = .established ∧ (c.answer = .established ∨ c.counterclaim = .established)) := by
  simp [reliefCaseDomain, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

/-- 同一事实（前款第二项情形成立、仅有反诉、实体答辩被否定、不可能知道成立）下，
两种候选读法对补救是否成立得出相反结论。 -/
theorem relief_candidates_diverge :
    CnLaw.Interpretation.DisagreeOn reliefCaseDomain
      reliefReading1Candidate.holds reliefReading2Candidate.holds := by
  refine ⟨⟨.established, .negated, .established, .established, .established⟩, rfl,
    Or.inr ⟨?_, ?_⟩⟩
  · change reliefReading2.expected .established .negated .established .established .established =
      .established
    decide
  · intro h
    change reliefReading1.expected .established .negated .established .established .established =
      .established at h
    exact absurd h (by decide)

/-- 两种读法的分歧点：反诉触发、实体答辩被否定且不可能知道成立时，读法一否定补救，读法二肯定补救。 -/
theorem relief_readings_diverge :
    reliefReading1.expected .established .negated .established .established .established = .negated ∧
      reliefReading2.expected .established .negated .established .established .established = .established := by
  decide

/-- 前款第二项情形未成立时，两读法均保持未决而不输出否定。 -/
theorem relief_outside_undetermined (pa an cc imp wt : FactStatus)
    (h : (pa.and (an.or cc)) ≠ .established) :
    reliefReading1.expected pa an cc imp wt = .undetermined ∧
      reliefReading2.expected pa an cc imp wt = .undetermined := by
  simp [reliefReading1, reliefReading2, gate, h]

/-! ## 第六条：不视为接受管辖的三类情形 -/

/-- 不视为接受的三类情形类型。 -/
@[legal_model, legal_non_action] inductive NonDeemedMode where
  | immunityPlea | representativeTestimony | agreedChineseLaw
  deriving DecidableEq, Repr

@[legal_model] def nonDeemedModes : LegalModel (List NonDeemedMode) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1"
       "外国国家有下列情形之一的，不视为接受中华人民共和国的法院管辖：（一）仅为主张豁免而应诉答辩；（二）外国国家的代表在中华人民共和国的法院出庭作证；（三）同意在特定事项或者案件中适用中华人民共和国的法律。"
     methods := [.literal]
     conclusion := "三类情形择一即不视为接受管辖；第一项限「仅为主张豁免」。"
     scopeNote := "本条界定拟制接受的边界，不规定何种情形构成接受管辖。"
     externalFacts := ["各项情形是否成立。"] },
   [.immunityPlea, .representativeTestimony, .agreedChineseLaw]⟩

@[legal_model] def nonDeemedModeMapping : LegalModel.EnumerationMapping nonDeemedModes :=
  { entries := [("仅为主张豁免而应诉答辩", [.immunityPlea]),
                ("外国国家的代表在中华人民共和国的法院出庭作证", [.representativeTestimony]),
                ("同意在特定事项或者案件中适用中华人民共和国的法律", [.agreedChineseLaw])] }

@[legal_model] def noDeemedConsent : LegalModel
    (FactStatus → (NonDeemedMode → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1"
       "外国国家有下列情形之一的，不视为接受中华人民共和国的法院管辖："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1.1"
       "（一）仅为主张豁免而应诉答辩；", .relatedProvision, "情形之一；「仅为」排除其他目的的应诉答辩。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1.2"
       "（二）外国国家的代表在中华人民共和国的法院出庭作证；", .relatedProvision, "情形之二。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1.3"
       "（三）同意在特定事项或者案件中适用中华人民共和国的法律。", .relatedProvision, "情形之三。"⟩]
     conclusion := "三类情形成立任一即不视为接受管辖（established）。"
     scopeNote := "本条为拟制接受的边界：三类情形均不成立时（negated）仅表示本条不适用，不当然等于视为接受，拟制接受仍按第五条另行判断。"
     assumptions := ["三类情形并行，不预断与第四、五条的关系。"]
     externalFacts := ["各项情形是否成立。"] },
   fun scope mode =>
     gate scope (FactStatus.any
       [mode .immunityPlea, mode .representativeTestimony, mode .agreedChineseLaw])⟩

theorem no_deemed_established_iff (s : FactStatus) (f : NonDeemedMode → FactStatus) :
    noDeemedConsent.expected s f = .established ↔
      s = .established ∧
        (f .immunityPlea = .established ∨ f .representativeTestimony = .established ∨
          f .agreedChineseLaw = .established) := by
  simp only [noDeemedConsent, gate_eq_established_iff, any3_eq_established_iff]

theorem no_deemed_negated_iff (s : FactStatus) (f : NonDeemedMode → FactStatus) :
    noDeemedConsent.expected s f = .negated ↔
      s = .established ∧ f .immunityPlea = .negated ∧
        f .representativeTestimony = .negated ∧ f .agreedChineseLaw = .negated := by
  simp only [noDeemedConsent, gate_eq_negated_iff, any3_eq_negated_iff]

theorem no_deemed_undetermined_iff (s : FactStatus) (f : NonDeemedMode → FactStatus) :
    noDeemedConsent.expected s f = .undetermined ↔
      s ≠ .established ∨
        (f .immunityPlea ≠ .established ∧ f .representativeTestimony ≠ .established ∧
          f .agreedChineseLaw ≠ .established ∧
          (f .immunityPlea = .undetermined ∨ f .representativeTestimony = .undetermined ∨
            f .agreedChineseLaw = .undetermined)) := by
  simp only [noDeemedConsent, gate_eq_undetermined_iff, any3_eq_undetermined_iff]

/-! ## 第九条：境内相关行为侵权赔偿诉讼的例外 -/

/-- 第9条的逐项事实输入。四项损害各自区分「损害类型」与「由该境内相关行为造成」两层事实；
请求种类单列「是否属于赔偿诉讼」，未入赔偿诉讼范围者由适用门排除在条外。
「相关行为」与境内要件的合并定性仍留待外部核定。 -/
@[legal_model] structure TortCase where
  /-- 相关行为在中华人民共和国领域内并属于「相关行为」。 -/
  inChinaRelated : FactStatus
  /-- 本诉求偿的人身伤害。 -/
  personalInjury : FactStatus
  /-- 人身伤害由该境内相关行为造成。 -/
  causedPersonal : FactStatus
  /-- 本诉求偿的死亡。 -/
  death : FactStatus
  /-- 死亡由该境内相关行为造成。 -/
  causedDeath : FactStatus
  /-- 本诉求偿的动产损失。 -/
  movableLoss : FactStatus
  /-- 动产损失由该境内相关行为造成。 -/
  causedMovable : FactStatus
  /-- 本诉求偿的不动产损失。 -/
  immovableLoss : FactStatus
  /-- 不动产损失由该境内相关行为造成。 -/
  causedImmovable : FactStatus
  /-- 本诉属于原文所称「赔偿诉讼」，请求停止行为等其他种类不适用本条。 -/
  compensationSuit : FactStatus

/-- 第9条：境内相关行为造成人身伤害、死亡或者动产、不动产损失引起的赔偿诉讼例外。
在境内相关行为与赔偿诉讼双要件下，四类损害各自须同时成立该行为造成与本诉求偿。 -/
@[legal_model] def tortLiability : LegalModel (TortCase → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 9 "1"
       "对于外国国家在中华人民共和国领域内的相关行为造成人身伤害、死亡或者造成动产、不动产损失引起的赔偿诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免。"
     methods := [.literal]
     conclusion := "境内相关行为成立、本诉属于赔偿诉讼，且四类损害中任一类同时由该行为造成并为本案所请求时，该外国国家不享有管辖豁免（established）。"
     scopeNote := "「相关行为」的界定留待个案审查，不预设；赔偿诉讼范围以原文所列损害为限，请求停止行为等其他请求由适用门排除在条外。"
     assumptions := ["四项损害分别区分损害类型与由该境内相关行为造成两层事实，两层均成立才计入。",
       "请求种类非赔偿诉讼时由适用门保持未决，不输出本条结论。"]
     externalFacts := ["相关行为是否发生在中华人民共和国领域内并属于「相关行为」、各类损害是否存在、是否由该行为造成、本案是否就该损害请求赔偿。"] },
   fun c =>
     gate (c.inChinaRelated.and c.compensationSuit)
       (FactStatus.any [c.personalInjury.and c.causedPersonal,
         c.death.and c.causedDeath,
         c.movableLoss.and c.causedMovable,
         c.immovableLoss.and c.causedImmovable])⟩

theorem tort_liability_established_iff (c : TortCase) :
    tortLiability.expected c = .established ↔
      (c.inChinaRelated = .established ∧ c.compensationSuit = .established) ∧
        ((c.personalInjury = .established ∧ c.causedPersonal = .established) ∨
          (c.death = .established ∧ c.causedDeath = .established) ∨
          (c.movableLoss = .established ∧ c.causedMovable = .established) ∨
          (c.immovableLoss = .established ∧ c.causedImmovable = .established)) := by
  simp only [tortLiability, gate_eq_established_iff, FactStatus.and_eq_established_iff,
    any4_eq_established_iff]

theorem tort_liability_negated_iff (c : TortCase) :
    tortLiability.expected c = .negated ↔
      (c.inChinaRelated = .established ∧ c.compensationSuit = .established) ∧
        (c.personalInjury = .negated ∨ c.causedPersonal = .negated) ∧
        (c.death = .negated ∨ c.causedDeath = .negated) ∧
        (c.movableLoss = .negated ∨ c.causedMovable = .negated) ∧
        (c.immovableLoss = .negated ∨ c.causedImmovable = .negated) := by
  simp only [tortLiability, gate_eq_negated_iff, FactStatus.and_eq_established_iff,
    any4_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem tort_liability_undetermined_iff (c : TortCase) :
    tortLiability.expected c = .undetermined ↔
      ¬ ((c.inChinaRelated = .established ∧ c.compensationSuit = .established) ∧
        ((c.personalInjury = .established ∧ c.causedPersonal = .established) ∨
          (c.death = .established ∧ c.causedDeath = .established) ∨
          (c.movableLoss = .established ∧ c.causedMovable = .established) ∨
          (c.immovableLoss = .established ∧ c.causedImmovable = .established))) ∧
      ¬ ((c.inChinaRelated = .established ∧ c.compensationSuit = .established) ∧
        (c.personalInjury = .negated ∨ c.causedPersonal = .negated) ∧
        (c.death = .negated ∨ c.causedDeath = .negated) ∧
        (c.movableLoss = .negated ∨ c.causedMovable = .negated) ∧
        (c.immovableLoss = .negated ∨ c.causedImmovable = .negated)) :=
  FactStatus.eq_undetermined_iff_of_established_negated
    (tort_liability_established_iff c)
    (tort_liability_negated_iff c)

/-- 复验：固定动产受损成立、其余损害及其因果均否定，只改动产受损的因果归属证据。
因果证据为未定时维持未决，为否定时输出否定，均不得输出肯定。 -/
theorem tort_movable_causation_boundary :
    tortLiability.expected
        { inChinaRelated := .established, personalInjury := .negated,
          causedPersonal := .negated, death := .negated, causedDeath := .negated,
          movableLoss := .established, causedMovable := .undetermined,
          immovableLoss := .negated, causedImmovable := .negated,
          compensationSuit := .established } = .undetermined ∧
      tortLiability.expected
        { inChinaRelated := .established, personalInjury := .negated,
          causedPersonal := .negated, death := .negated, causedDeath := .negated,
          movableLoss := .established, causedMovable := .negated,
          immovableLoss := .negated, causedImmovable := .negated,
          compensationSuit := .established } = .negated ∧
      tortLiability.expected
        { inChinaRelated := .established, personalInjury := .negated,
          causedPersonal := .negated, death := .negated, causedDeath := .negated,
          movableLoss := .established, causedMovable := .established,
          immovableLoss := .negated, causedImmovable := .negated,
          compensationSuit := .established } = .established := by
  decide

/-- 请求停止行为等非赔偿诉讼由适用门排除在条外，不输出本条结论。 -/
theorem tort_non_compensation_out_of_domain (c : TortCase)
    (h : c.compensationSuit ≠ .established) :
    tortLiability.expected c = .undetermined := by
  have hnot : (c.inChinaRelated.and c.compensationSuit) ≠ .established := by
    intro hest
    exact h (FactStatus.and_eq_established_iff _ _ |>.mp hest).2
  simp [tortLiability, gate, hnot]

/-! ## 跨条对照与法源位置锁定 -/

-- 第4条明示接受与第9条境内侵权例外要件不同：明示方式俱全不入第9条的境内要件。
example :
    expressConsent.expected .established .established (fun _ => .established) = .established ∧
      tortLiability.expected
        { inChinaRelated := .undetermined, personalInjury := .negated,
          causedPersonal := .negated, death := .negated, causedDeath := .negated,
          movableLoss := .negated, causedMovable := .negated,
          immovableLoss := .negated, causedImmovable := .negated,
          compensationSuit := .established } = .undetermined := by
  decide

-- 第6条不视为接受不推翻第4条明示接受的事实认定。
example :
    noDeemedConsent.expected .established (fun _ => .established) = .established ∧
      expressConsent.expected .established .established (fun _ => .established) = .established := by
  decide

-- 第5条第一款第二项以参加诉讼为共同前提：仅实体答辩而无参加诉讼不构成拟制接受。
example :
    deemedConsent.expected .established .negated .negated .established .negated .negated .negated =
      .negated := rfl

-- 第9条：境内相关行为、动产受损及其因果归属均成立且本诉为赔偿诉讼时不享有豁免；
-- 四类损害（含因果）均否定时不成立。
example :
    tortLiability.expected
        { inChinaRelated := .established, personalInjury := .negated,
          causedPersonal := .negated, death := .negated, causedDeath := .negated,
          movableLoss := .established, causedMovable := .established,
          immovableLoss := .negated, causedImmovable := .negated,
          compensationSuit := .established } = .established ∧
      tortLiability.expected
        { inChinaRelated := .established, personalInjury := .negated,
          causedPersonal := .negated, death := .negated, causedDeath := .negated,
          movableLoss := .negated, causedMovable := .negated,
          immovableLoss := .negated, causedImmovable := .negated,
          compensationSuit := .established } = .negated := by
  decide

-- 按原文顺序锁定主引文及全部辅引文位置。
example :
    let pos := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    [defaultImmunity.reading, expressModes.reading, expressConsent.reading,
     deemedConsent.reading, reliefReading1.reading, reliefReading2.reading,
     nonDeemedModes.reading, noDeemedConsent.reading, tortLiability.reading].map
      (fun r => (pos r.source, r.supporting.map (fun x => pos x.source))) =
    [((3, "1"), []),
     ((4, "1"), []),
     ((4, "1"), [(4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"), (4, "1.5")]),
     ((5, "1"), [(5, "1.1"), (5, "1.2"), (5, "1.3"), (5, "1.4")]),
     ((5, "2"), []),
     ((5, "2"), []),
     ((6, "1"), []),
     ((6, "1"), [(6, "1.1"), (6, "1.2"), (6, "1.3")]),
     ((9, "1"), [])] := rfl

end CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent
