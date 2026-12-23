import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公职人员政务处分法》处分选择与解除
2020-06-20 通过，2020-07-01 施行。第8、26条按单项决定联读，随后核对
第11、12、14条的事由，第16、18条的并行限制，第22、23、27条的身份分流。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_ab57f6e13fa04bb0be9401980ae52af5.html

逐项判断法定条件。输入须对应同一人、同一事项。互斥事实未能核清时使用未定。
只给出各条的局部效果，不裁决个案，也不把某条未授权视为全法免责。
-/

namespace CnLaw.Semantics.PublicOffice.SanctionChoices
open CnLaw CnLaw.Organization

/-- 处分种类。开除在第26条另有即时效果。 -/
@[legal_model, legal_non_action] inductive Grade where
  | warning | demerit | major | downgrade | removal | expulsion
  deriving DecidableEq

@[legal_model] def periods : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 8, "1"⟩,
        "政务处分的期间为："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 8, "1.1"⟩,
        "（一）警告，六个月；"⟩, .relatedProvision, "警告期间"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 8, "1.2"⟩,
        "（二）记过，十二个月；"⟩, .relatedProvision, "记过期间"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 8, "1.3"⟩,
        "（三）记大过，十八个月；"⟩, .relatedProvision, "记大过期间"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 8, "1.4"⟩,
        "（四）降级、撤职，二十四个月。"⟩, .relatedProvision, "降级和撤职期间"⟩]
     conclusion := "各项以月为单位，第四项两种处分同长。"
     scopeNote := "只核单项期间，不计算第15条的合并期间。" },
   [(.warning, 6), (.demerit, 12), (.major, 18), (.downgrade, 24), (.removal, 24)]⟩

@[legal_model] def periodsMapping : LegalModel.EnumerationMapping periods :=
  { entries := [("警告，六个月", [(.warning, 6)]),
      ("记过，十二个月", [(.demerit, 12)]),
      ("记大过，十八个月", [(.major, 18)]),
      ("降级、撤职，二十四个月", [(.downgrade, 24), (.removal, 24)])] }

@[legal_model] def immediate : LegalModel (List Grade) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 26, "1"⟩,
        "公职人员被开除的，自政务处分决定生效之日起，应当解除其与所在机关、单位的人事关系或者劳动关系。"⟩
     methods := [.literal]
     conclusion := "开除自生效日起要求解除人事或劳动关系。"
     scopeNote := "不推断实际解除时间。" },
   [.expulsion]⟩

@[legal_model] def immediateMapping : LegalModel.EnumerationMapping immediate :=
  { entries := [("开除", [.expulsion])] }

@[legal_model] def noReturn : LegalModel (List Grade) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 26, "2"⟩,
        "公职人员受到开除以外的政务处分，在政务处分期内有悔改表现，并且没有再发生应当给予政务处分的违法行为的，政务处分期满后自动解除，晋升职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇不再受原政务处分影响。但是，解除降级、撤职的，不恢复原职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇。"⟩
     methods := [.literal]
     conclusion := "这两类解除后不恢复原有职务等待遇。"
     scopeNote := "不涉及错误决定被撤销后的恢复。" },
   [.downgrade, .removal]⟩

@[legal_model] def noReturnMapping : LegalModel.EnumerationMapping noReturn :=
  { entries := [("降级", [.downgrade]),
      ("撤职", [.removal])] }

/-- 生效、应解除关系、自动解除且晋升不再受原处分影响、解除时明文不恢复原状。 -/
@[legal_model] structure Effects where
  effective : FactStatus
  severanceDue : FactStatus
  released : FactStatus
  noRestoration : FactStatus
  deriving DecidableEq

@[legal_model] def effects : LegalModel (Grade → FactStatus → Nat → FactStatus → FactStatus → Effects) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 8, "2"⟩,
        "政务处分决定自作出之日起生效，政务处分期自政务处分决定生效之日起计算。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨periods.reading.source, .relatedProvision, "期限表"⟩,
       ⟨immediate.reading.source, .relatedProvision, "开除的关系解除义务"⟩,
       ⟨noReturn.reading.source, .relatedProvision, "自动解除条件与例外"⟩]
     conclusion := "作出当日生效并起算。期满、期内悔改且未再发生应处分违法行为才自动解除。"
     scopeNote := "月数为从决定作出日起已届满的完整日历月数。月数是待检验的时间点，不能据此推定已作出。开除没有定期解除。"
     externalFacts := ["决定是否已经作出、已满月数、期内悔改和再次发生应处分违法行为的事实。"] },
   fun g made elapsed repentance repeatOffence =>
     let due := (periods.expected.any fun (kind, months) =>
       decide (kind = g ∧ months ≤ elapsed))
     let released := made.and ((FactStatus.ofBool due).and (repentance.and repeatOffence.not))
     ⟨made, made.and (.ofBool (immediate.expected.contains g)), released,
      released.and (.ofBool (noReturn.expected.contains g))⟩⟩

theorem release_iff (g : Grade) (made repent again : FactStatus) (m : Nat) :
    (effects.expected g made m repent again).released = .established ↔
      made = .established ∧ repent = .established ∧ again = .negated ∧
      (match g with
       | .warning => 6 ≤ m
       | .demerit => 12 ≤ m
       | .major => 18 ≤ m
       | .downgrade | .removal => 24 ≤ m
       | .expulsion => False) := by
  have neg (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  have yes (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  cases g <;> simp [effects, periods, List.any_cons, FactStatus.and_eq_established_iff,
    neg, yes, and_assoc, and_comm]

theorem immediate_separation (m : Nat) (r a : FactStatus) :
    effects.expected .expulsion .established m r a =
      ⟨.established, .established, .negated, .negated⟩ := by rfl

theorem release_without_restoration (g : Grade) (m : Nat)
    (h : g = .downgrade ∨ g = .removal) :
    (effects.expected g .established m .established .negated).noRestoration = .established ↔
      24 ≤ m := by
  rcases h with rfl | rfl <;> by_cases e : 24 ≤ m <;>
    simp [effects, periods, noReturn, List.any_cons, e, FactStatus.ofBool, FactStatus.and, FactStatus.not]

/-! ## 从轻、减轻及免予或不予处分 -/

/-- 每项按完整法定事实核定，第七项须有法律、法规依据。 -/
@[legal_model, legal_non_action] inductive Ground where
  | disclosure | cooperation | verifiedReport | mitigation | secondary | surrender | statutory
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1"⟩,
        "公职人员有下列情形之一的，可以从轻或者减轻给予政务处分："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1.1"⟩,
        "（一）主动交代本人应当受到政务处分的违法行为的；"⟩, .relatedProvision, "主动交代"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1.2"⟩,
        "（二）配合调查，如实说明本人违法事实的；"⟩, .relatedProvision, "配合调查"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1.3"⟩,
        "（三）检举他人违纪违法行为，经查证属实的；"⟩, .relatedProvision, "检举他人"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1.4"⟩,
        "（四）主动采取措施，有效避免、挽回损失或者消除不良影响的；"⟩, .relatedProvision, "主动采取措施"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1.5"⟩,
        "（五）在共同违法行为中起次要或者辅助作用的；"⟩, .relatedProvision, "次要或者辅助作用"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1.6"⟩,
        "（六）主动上交或者退赔违法所得的；"⟩, .relatedProvision, "主动上交或者退赔"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1.7"⟩,
        "（七）法律、法规规定的其他从轻或者减轻情节。"⟩, .relatedProvision, "法律、法规规定的其他从轻或者减轻情节"⟩]
     conclusion := "任一完整事由即可进入从轻或减轻裁量。"
     scopeNote := "词项只作定位，不能省略如实说明、查证属实、实际效果等项内条件。" },
   [.disclosure, .cooperation, .verifiedReport, .mitigation, .secondary, .surrender, .statutory]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds :=
  { entries := [("主动交代", [.disclosure]),
      ("配合调查", [.cooperation]),
      ("检举他人", [.verifiedReport]),
      ("主动采取措施", [.mitigation]),
      ("次要或者辅助作用", [.secondary]),
      ("主动上交或者退赔", [.surrender]),
      ("法律、法规规定的其他从轻或者减轻情节", [.statutory])] }

@[legal_model] def leniency : LegalModel ((Ground → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 11, "1"⟩,
        "公职人员有下列情形之一的，可以从轻或者减轻给予政务处分："⟩
     methods := [.literal]
     conclusion := "七项取析取，有一项确定成立即足够。"
     scopeNote := "不确定处分幅度。"
     externalFacts := ["各项完整事实。"] },
   fun f => (grounds.expected.map f).foldr FactStatus.or .negated⟩

@[legal_model] def minorRelief : LegalModel (FactStatus → (Ground → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 12, "1"⟩,
        "公职人员违法行为情节轻微，且具有本法第十一条规定的情形之一的，可以对其进行谈话提醒、批评教育、责令检查或者予以诫勉，免予或者不予政务处分。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨grounds.reading.source, .relatedProvision, "承接全部事由"⟩]
     conclusion := "情节轻微和至少一项第11条事由须并存。"
     scopeNote := "只核免予或不予的裁量入口，不选择教育措施。"
     externalFacts := ["违法情节轻微与各项事由。"] },
   fun minor f => minor.and (leniency.expected f)⟩

@[legal_model] def participation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 12, "2"⟩,
        "公职人员因不明真相被裹挟或者被胁迫参与违法活动，经批评教育后确有悔改表现的，可以减轻、免予或者不予政务处分。"⟩
     methods := [.literal]
     conclusion := "因不明真相被裹挟或被胁迫参与，还须经批评教育后确有悔改。"
     scopeNote := "独立核对减轻、免予或不予的入口。"
     externalFacts := ["两种参与情形、批评教育及其后悔改表现。"] },
   fun drawn coerced educated laterRepentance =>
     (drawn.or coerced).and (educated.and laterRepentance)⟩

theorem ground_iff (f : Ground → FactStatus) :
    leniency.expected f = .established ↔ ∃ g, f g = .established := by
  have step (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established :=
    by cases a <;> cases b <;> decide
  simp [leniency, grounds, step]
  constructor
  · rintro (h|h|h|h|h|h|h)
    · exact ⟨.disclosure, h⟩
    · exact ⟨.cooperation, h⟩
    · exact ⟨.verifiedReport, h⟩
    · exact ⟨.mitigation, h⟩
    · exact ⟨.secondary, h⟩
    · exact ⟨.surrender, h⟩
    · exact ⟨.statutory, h⟩
  · rintro ⟨g,h⟩
    cases g <;> simp [h]

theorem minor_iff (m : FactStatus) (f : Ground → FactStatus) :
    minorRelief.expected m f = .established ↔
      m = .established ∧ ∃ g, f g = .established := by
  exact (FactStatus.and_eq_established_iff m (leniency.expected f)).trans
    (and_congr_right fun _ => ground_iff f)

theorem separate_route (d c e r : FactStatus) :
    participation.expected d c e r = .established ↔
      (d = .established ∨ c = .established) ∧ e = .established ∧ r = .established := by
  cases d <;> cases c <;> cases e <;> cases r <;> decide

example : minorRelief.expected .established (fun _ => .undetermined) = .undetermined := by decide


/-! ## 第14条。先按刑事处理分支，再看开除例外。 -/

/-- 管制、拘役和有期徒刑分属两款共同讨论的刑种。 -/
@[legal_model, legal_non_action] inductive Sentence where
  | control | detention | fixedTerm
  deriving DecidableEq

@[legal_model] def shortKinds : LegalModel (List Sentence) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 14, "2"⟩,
        "因过失犯罪被判处管制、拘役或者三年以下有期徒刑的，一般应当予以开除；案件情况特殊，予以撤职更为适当的，可以不予开除，但是应当报请上一级机关批准。"⟩
     methods := [.literal]
     conclusion := "三种刑种中只有有期徒刑要比较三年。"
     scopeNote := "本表只列刑种，过失及刑期另核。" },
   [.control, .detention, .fixedTerm]⟩

@[legal_model] def shortKindsMapping : LegalModel.EnumerationMapping shortKinds :=
  { entries := [("管制", [.control]),
      ("拘役", [.detention]),
      ("有期徒刑", [.fixedTerm])] }

/-- 第一款开除、第二款一般开除、第二款例外手续和实体条件齐备。并处剥夺政治权利
时分别显示两款触发情况，不用第二款的批准消除第一款的独立依据。 -/
@[legal_model] structure CriminalEffects where
  mandatory : FactStatus
  ordinary : FactStatus
  paragraphTwoConditions : FactStatus
  deriving DecidableEq

/-- 对已确认的管制、拘役或有期徒刑，故意否定表示已核实过失。
有期徒刑按覆盖宣告刑期所需的最少整月数比较，零表示未取得有效刑期。
其余两种刑罚不使用月数。 -/

@[legal_model] def sentenceRule : LegalModel (Sentence → Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → CriminalEffects) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 14, "1"⟩,
        "公职人员犯罪，有下列情形之一的，予以开除："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 14, "1.1"⟩,
        "（一）因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的；"⟩, .relatedProvision, "故意含缓刑"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 14, "1.2"⟩,
        "（二）因过失犯罪被判处有期徒刑，刑期超过三年的；"⟩, .relatedProvision, "过失超过三年"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 14, "1.3"⟩,
        "（三）因犯罪被单处或者并处剥夺政治权利的。"⟩, .relatedProvision, "剥夺政治权利"⟩,
       ⟨shortKinds.reading.source, .relatedProvision, "第二款一般规则和例外"⟩]
     conclusion := "故意含缓刑。过失有期徒刑超过三年入第一款，三年以下含本数。并处剥夺政治权利独立触发开除。"
     scopeNote := "只核三种已判刑种。不把一般应当开除或可不开除视为已作决定。"
     externalFacts := ["宣告刑种及刑期、故意或过失、是否并处剥夺政治权利、案件特殊、撤职更适当、已报请上一级机关批准。"] },
   fun kind months intentional deprived special moreSuitable approved =>
     let long := match kind with
       | .fixedTerm => if months = 0 then FactStatus.undetermined else .ofBool (decide (36 < months))
       | _ => .negated
     let ordinary := intentional.not.and (long.not.and (.ofBool (shortKinds.expected.contains kind)))
     ⟨deprived.or (intentional.or long), ordinary,
      ordinary.and (special.and (moreSuitable.and approved))⟩⟩

@[legal_model] def otherMandatory : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 14, "1"⟩,
        "公职人员犯罪，有下列情形之一的，予以开除："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 14, "1.1"⟩,
        "（一）因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的；"⟩, .relatedProvision, "有期徒刑以上"⟩,
       ⟨⟨⟨.registered "cn_02_046", "2020-06-20", 14, "1.3"⟩,
        "（三）因犯罪被单处或者并处剥夺政治权利的。"⟩, .relatedProvision, "单处或并处"⟩]
     conclusion := "故意且判处比有期徒刑更重的刑罚，或单处剥夺政治权利，也有开除依据。"
     scopeNote := "单核三种刑种之外的第一款依据，输入第三项也包括并处。"
     externalFacts := ["故意、较重刑罚、剥夺政治权利。"] },
   fun intentional higher deprived => (intentional.and higher).or deprived⟩

theorem intentional_or_deprived (k : Sentence) (n : Nat) (i d s r a : FactStatus)
    (h : i = .established ∨ d = .established) :
    (sentenceRule.expected k n i d s r a).mandatory = .established := by
  rcases h with rfl | rfl
  · cases d <;> rfl
  · rfl

theorem negligence_split (n : Nat) (s r a : FactStatus) :
    sentenceRule.expected .fixedTerm n .negated .negated s r a =
      if n = 0 then ⟨.undetermined, .undetermined, FactStatus.undetermined.and (s.and (r.and a))⟩
      else if n ≤ 36 then ⟨.negated, .established, s.and (r.and a)⟩
      else ⟨.established, .negated, .negated⟩ := by
  by_cases z : n = 0
  · subst n
    cases s <;> cases r <;> cases a <;> rfl
  by_cases h : n ≤ 36
  · have e : ¬36 < n := by omega
    simp only [sentenceRule, z, e, h, ite_true, ite_false, decide_false]
    cases s <;> cases r <;> cases a <;> rfl
  · have e : 36 < n := by omega
    simp only [sentenceRule, z, e, h, ite_false, decide_true]
    rfl

theorem exception_iff (k : Sentence) (n : Nat) (s r a : FactStatus) :
    (sentenceRule.expected k n .negated .negated s r a).paragraphTwoConditions = .established ↔
      (k ≠ .fixedTerm ∨ (0 < n ∧ n ≤ 36)) ∧
      s = .established ∧ r = .established ∧ a = .established := by
  cases k
  · simp [sentenceRule, shortKinds, FactStatus.and_eq_established_iff, FactStatus.not, FactStatus.ofBool]
  · simp [sentenceRule, shortKinds, FactStatus.and_eq_established_iff, FactStatus.not, FactStatus.ofBool]
  · rw [negligence_split]
    split
    · subst n
      simp [FactStatus.and_eq_established_iff]
    · split <;> simp [FactStatus.and_eq_established_iff] <;> omega

example : otherMandatory.expected .undetermined .negated .established = .established := by decide

/-- 第三款按同一案件的司法处理互斥选取。 -/
@[legal_model, legal_non_action] inductive Disposition where
  | fineAlone | nonProsecution | exemption
  deriving DecidableEq

@[legal_model] def dispositions : LegalModel (List Disposition) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 14, "3"⟩,
        "公职人员因犯罪被单处罚金，或者犯罪情节轻微，人民检察院依法作出不起诉决定或者人民法院依法免予刑事处罚的，予以撤职；造成不良影响的，予以开除。"⟩
     methods := [.literal]
     conclusion := "单处罚金单列，不起诉或免刑须核犯罪情节轻微。"
     scopeNote := "仅限依法作出的相应处理。" },
   [.fineAlone, .nonProsecution, .exemption]⟩

@[legal_model] def dispositionsMapping : LegalModel.EnumerationMapping dispositions :=
  { entries := [("单处罚金", [.fineAlone]),
      ("依法作出不起诉决定", [.nonProsecution]),
      ("依法免予刑事处罚", [.exemption])] }

@[legal_model] def minorCrime : LegalModel (Disposition → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 14, "3"⟩,
        "公职人员因犯罪被单处罚金，或者犯罪情节轻微，人民检察院依法作出不起诉决定或者人民法院依法免予刑事处罚的，予以撤职；造成不良影响的，予以开除。"⟩
     methods := [.literal]
     conclusion := "依次核撤职与开除。造成不良影响转开除。"
     scopeNote := "不推断其他不起诉事由的后果。"
     externalFacts := ["处理种类、犯罪情节轻微、不良影响。"] },
   fun outcome minor adverse =>
     let trigger := (FactStatus.ofBool (dispositions.expected.contains outcome)).and
       ((FactStatus.ofBool (decide (outcome = .fineAlone))).or minor)
     (trigger.and adverse.not, trigger.and adverse)⟩

theorem adverse_switch (o : Disposition) (m a : FactStatus) :
    ((minorCrime.expected o m a).1 = .established ↔
      (o = .fineAlone ∨ m = .established) ∧ a = .negated) ∧
    ((minorCrime.expected o m a).2 = .established ↔
      (o = .fineAlone ∨ m = .established) ∧ a = .established) := by
  cases o <;> cases m <;> cases a <;> decide

example : minorCrime.expected .nonProsecution .established .undetermined =
    (.undetermined, .undetermined) := by decide

/-! ## 第16、18条。领导职务变化与任免机关处分分别输入。 -/

@[legal_model, legal_non_action] inductive LeadershipLoss where
  | recalled | revoked | relieved | resigned
  deriving DecidableEq

@[legal_model] def losses : LegalModel (List LeadershipLoss) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 18, "1"⟩,
        "担任领导职务的公职人员有违法行为，被罢免、撤销、免去或者辞去领导职务的，监察机关可以同时给予政务处分。"⟩
     methods := [.literal]
     conclusion := "四种离开领导职务的原因均能与政务处分并行。"
     scopeNote := "限担任领导职务且有违法行为的公职人员。" },
   [.recalled, .revoked, .relieved, .resigned]⟩

@[legal_model] def lossesMapping : LegalModel.EnumerationMapping losses :=
  { entries := [("罢免", [.recalled]),
      ("撤销", [.revoked]),
      ("免去", [.relieved]),
      ("辞去领导职务", [.resigned])] }

@[legal_model] def duplicateBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 16, "1"⟩,
        "对公职人员的同一违法行为，监察机关和公职人员任免机关、单位不得重复给予政务处分和处分。"⟩
     methods := [.literal]
     conclusion := "监察机关与任免机关、单位之间，就同一违法行为已有另一方处分时禁止重复。"
     scopeNote := "从拟作出决定的一方观察，不推断其他处分是否合法。"
     externalFacts := ["是否同一违法行为、另一方是否已给予相应处分。"] },
   fun same prior => same.and prior⟩

@[legal_model] def parallel : LegalModel (FactStatus → FactStatus → LeadershipLoss → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 18, "1"⟩,
        "担任领导职务的公职人员有违法行为，被罢免、撤销、免去或者辞去领导职务的，监察机关可以同时给予政务处分。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨duplicateBar.reading.source, .relatedProvision, "另核同一行为是否已有任免机关、单位处分"⟩]
     conclusion := "领导职务变动可与政务处分并行，仍受同一行为重复处分禁令约束。"
     scopeNote := "超出领导人员范围返回未定。职务变动本身不代替对另一方处分的查证。"
     externalFacts := ["领导身份、违法、职务变动原因、行为同一性、任免机关或单位处分。"] },
   fun leader violation loss same prior =>
     if leader = .established then
       violation.and ((FactStatus.ofBool (losses.expected.contains loss)).and
         (duplicateBar.expected same prior).not)
     else .undetermined⟩

theorem duplicate_iff (s p : FactStatus) :
    duplicateBar.expected s p = .established ↔ s = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff s p

theorem office_loss_not_discipline (l : LeadershipLoss) (p : FactStatus) :
    parallel.expected .established .established l .established p = p.not ∧
    parallel.expected .established .established l .negated p = .established := by
  cases l <;> cases p <;> decide


/-! ## 第22、23条。分别核对监察机关明列的处分和严重情节下另行处理。 -/

@[legal_model] def grassroots : LegalModel (List Grade) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 22, "1"⟩,
        "基层群众性自治组织中从事管理的人员有违法行为的，监察机关可以予以警告、记过、记大过。"⟩
     methods := [.literal]
     conclusion := "监察机关本款可给的政务处分限三种。"
     scopeNote := "限基层群众性自治组织中从事管理的人员。" },
   [.warning, .demerit, .major]⟩

@[legal_model] def grassrootsMapping : LegalModel.EnumerationMapping grassroots :=
  { entries := [("警告", [.warning]),
      ("记过", [.demerit]),
      ("记大过", [.major])] }

@[legal_model] def sixth : LegalModel (List Grade) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 23, "1"⟩,
        "《中华人民共和国监察法》第十五条第六项规定的人员有违法行为的，监察机关可以予以警告、记过、记大过。情节严重的，由所在单位直接给予或者监察机关建议有关机关、单位给予降低薪酬待遇、调离岗位、解除人事关系或者劳动关系等处理。"⟩
     methods := [.literal]
     conclusion := "监察机关明列三种政务处分。严重情节的其他处理另核。"
     scopeNote := "限第六项及第二款转入人员。" },
   [.warning, .demerit, .major]⟩

@[legal_model] def sixthMapping : LegalModel.EnumerationMapping sixth :=
  { entries := [("警告", [.warning]),
      ("记过", [.demerit]),
      ("记大过", [.major])] }

@[legal_model] def grassrootsChoice : LegalModel (FactStatus → FactStatus → Grade → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 22, "1"⟩,
        "基层群众性自治组织中从事管理的人员有违法行为的，监察机关可以予以警告、记过、记大过。"⟩
     methods := [.literal]
     conclusion := "已核实管理身份才对违法行为查三种处分。"
     scopeNote := "仅判本款授权，不核第二款补贴、奖金。"
     externalFacts := ["基层群众性自治组织管理身份、违法事实、拟处分种类。"] },
   fun manages violation g =>
     if manages = .established then violation.and (.ofBool (grassroots.expected.contains g))
     else .undetermined⟩

/-- 第23条第二款排除转用前款的四类任职。 -/
@[legal_model, legal_non_action] inductive Post where
  | civil | comparable | institution | enterprise
  deriving DecidableEq

@[legal_model] def posts : LegalModel (List Post) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 23, "2"⟩,
        "《中华人民共和国监察法》第十五条第二项规定的人员，未担任公务员、参照《中华人民共和国公务员法》管理的人员、事业单位工作人员或者国有企业人员职务的，对其违法行为依照前款规定处理。"⟩
     methods := [.literal]
     conclusion := "四类职务一项也未担任才转入。"
     scopeNote := "适用于监察法第十五条第二项人员。" },
   [.civil, .comparable, .institution, .enterprise]⟩

@[legal_model] def postsMapping : LegalModel.EnumerationMapping posts :=
  { entries := [("公务员", [.civil]),
      ("参照《中华人民共和国公务员法》管理的人员", [.comparable]),
      ("事业单位工作人员", [.institution]),
      ("国有企业人员", [.enterprise])] }

@[legal_model] def specialChoice : LegalModel (FactStatus → FactStatus → (Post → FactStatus) → FactStatus → FactStatus → Grade → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 23, "2"⟩,
        "《中华人民共和国监察法》第十五条第二项规定的人员，未担任公务员、参照《中华人民共和国公务员法》管理的人员、事业单位工作人员或者国有企业人员职务的，对其违法行为依照前款规定处理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨sixth.reading.source, .relatedProvision, "第一款处分种类及严重情节处理"⟩]
     conclusion := "按同一履职身份分类，第六项直接适用。第二项须排除四类任职。分别输出本条处分授权和严重情节处理条件。"
     scopeNote := "同一身份同时归入第二项与兜底第六项，或未确认范围时均未定。不在其他处理措施中作选择。"
     externalFacts := ["监察法第十五条第六项和第二项身份、各项任职、违法、情节严重、拟处分种类。"] },
   fun itemSix itemTwo holds violation serious g =>
     let absent := FactStatus.all (posts.expected.map fun p => (holds p).not)
     if itemSix = .established ∧ itemTwo = .established then
       (.undetermined, .undetermined)
     else if itemSix.or (itemTwo.and absent) = .established then
       (violation.and (.ofBool (sixth.expected.contains g)), violation.and serious)
     else (.undetermined, .undetermined)⟩

theorem grassroots_limits (g : Grade) (v : FactStatus) :
    grassrootsChoice.expected .established v g = .established ↔
      v = .established ∧ (g = .warning ∨ g = .demerit ∨ g = .major) := by
  cases g <;> cases v <;> decide

theorem serious_separate (g : Grade) (holds : Post → FactStatus) (s : FactStatus) :
    specialChoice.expected .established .negated holds .established s g =
      (grassrootsChoice.expected .established .established g, s) := by
  cases g <;> cases s <;> rfl

theorem referral_iff (holds : Post → FactStatus) :
    (specialChoice.expected .negated .established holds .established .established .warning).1 =
      .established ↔ ∀ p, holds p = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have complete : ∀ p : Post, p ∈ posts.expected := by intro p; cases p <;> decide
  simp only [specialChoice, FactStatus.established_and, reduceCtorEq, false_and, ite_false]
  have left (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl
  rw [left]
  simp [FactStatus.all_eq_established_iff, neg, complete]
  split <;> simp_all [sixth, FactStatus.ofBool, FactStatus.all_eq_established_iff]

/-- 同一案件仅凭第14条得出的开除依据不能作为第22、23条列有开除的证明。 -/
theorem expulsion_outside_lists (n : Nat) (h : 36 < n) (s r a : FactStatus)
    (holds : Post → FactStatus) :
    (sentenceRule.expected .fixedTerm n .negated .negated s r a).mandatory = .established ∧
    grassrootsChoice.expected .established .established .expulsion = .negated ∧
    specialChoice.expected .established .negated holds .established .established .expulsion =
      (.negated, .established) := by
  rw [negligence_split, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第27条。拟处分的轻重仅用于待遇调整。 -/

@[legal_model, legal_non_action] inductive Exit where
  | retired | departed | deceased
  deriving DecidableEq

@[legal_model] def retirees : LegalModel (List Exit) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 27, "1"⟩,
        "已经退休的公职人员退休前或者退休后有违法行为的，不再给予政务处分，但是可以对其立案调查；依法应当予以降级、撤职、开除的，应当按照规定相应调整其享受的待遇，对其违法取得的财物和用于违法行为的本人财物依照本法第二十五条的规定处理。"⟩
     methods := [.literal]
     conclusion := "退休前后违法均可进入。"
     scopeNote := "限已退休人员。" },
   [.retired]⟩

@[legal_model] def retireesMapping : LegalModel.EnumerationMapping retirees :=
  { entries := [("已经退休", [.retired])] }

@[legal_model] def former : LegalModel (List Exit) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 27, "2"⟩,
        "已经离职或者死亡的公职人员在履职期间有违法行为的，依照前款规定处理。"⟩
     methods := [.literal]
     conclusion := "离职与死亡均限履职期间违法。"
     scopeNote := "不推定其他时期行为也准用。" },
   [.departed, .deceased]⟩

@[legal_model] def formerMapping : LegalModel.EnumerationMapping former :=
  { entries := [("离职", [.departed]),
      ("死亡", [.deceased])] }

@[legal_model] def adjustment : LegalModel (List Grade) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 27, "1"⟩,
        "已经退休的公职人员退休前或者退休后有违法行为的，不再给予政务处分，但是可以对其立案调查；依法应当予以降级、撤职、开除的，应当按照规定相应调整其享受的待遇，对其违法取得的财物和用于违法行为的本人财物依照本法第二十五条的规定处理。"⟩
     methods := [.literal]
     conclusion := "依法应予这三种处分之一才触发待遇调整。"
     scopeNote := "不据此直接作出处分。" },
   [.downgrade, .removal, .expulsion]⟩

@[legal_model] def adjustmentMapping : LegalModel.EnumerationMapping adjustment :=
  { entries := [("降级", [.downgrade]),
      ("撤职", [.removal]),
      ("开除", [.expulsion])] }

/-- 不再给予政务处分、可以立案调查、应当调整待遇。 -/
@[legal_model] structure ExitEffects where
  bar : FactStatus
  investigation : FactStatus
  adjust : FactStatus
  deriving DecidableEq

@[legal_model] def afterExit : LegalModel (Exit → FactStatus → FactStatus → Option Grade → ExitEffects) :=
  ⟨{ source := ⟨⟨.registered "cn_02_046", "2020-06-20", 27, "1"⟩,
        "已经退休的公职人员退休前或者退休后有违法行为的，不再给予政务处分，但是可以对其立案调查；依法应当予以降级、撤职、开除的，应当按照规定相应调整其享受的待遇，对其违法取得的财物和用于违法行为的本人财物依照本法第二十五条的规定处理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨former.reading.source, .relatedProvision, "履职期间限制"⟩]
     conclusion := "退休不再区分违法在退休前或后。离职、死亡须在履职期间违法。应处分档次未知只影响调整判断。"
     scopeNote := "仅在查明本条适用后输出效果。财物处理另依第25条。"
     externalFacts := ["已核实的退出身份、违法、是否在履职期间、依法应予的处分档次。"] },
   fun status violation duringService grade =>
     let covered := (FactStatus.ofBool (retirees.expected.contains status)).or
       ((FactStatus.ofBool (former.expected.contains status)).and duringService)
     if covered.and violation = .established then
       ⟨.established, .established, match grade with
         | some g => .ofBool (adjustment.expected.contains g)
         | none => .undetermined⟩
     else ⟨.undetermined, .undetermined, .undetermined⟩⟩

theorem retirement_adjustment (during : FactStatus) (g : Grade) :
    afterExit.expected .retired .established during (some g) =
      ⟨.established, .established,
       .ofBool (decide (g = .downgrade ∨ g = .removal ∨ g = .expulsion))⟩ := by
  cases g <;> cases during <;> decide

theorem service_required (x : Exit) (h : x ≠ .retired) (during : FactStatus) (g : Option Grade) :
    afterExit.expected x .established during g =
      if during = .established then afterExit.expected .retired .established during g
      else ⟨.undetermined, .undetermined, .undetermined⟩ := by
  cases x <;> cases during <;> first | rfl | contradiction

theorem unknown_grade (x : Exit) (v d : FactStatus) :
    (afterExit.expected x v d none).adjust = .undetermined ∧
    ((afterExit.expected x v d none).bar = .established ↔
      v = .established ∧ (x = .retired ∨ d = .established)) := by
  cases x <;> cases v <;> cases d <;> decide


example (holds : Post → FactStatus) (v s : FactStatus) (g : Grade) :
    specialChoice.expected .established .established holds v s g =
      (.undetermined, .undetermined) := by rfl

-- 同一案件中两款依据同时触发时，批准不使第一款依据消失。
example : sentenceRule.expected .detention 0 .negated .established
    .established .established .established = ⟨.established, .established, .established⟩ := by decide

example : specialChoice.expected .negated .established
    (fun p => if p = .comparable then .undetermined else .negated)
    .established .established .warning = (.undetermined, .undetermined) := by decide

example : parallel.expected .negated .established .resigned .negated .negated =
    .undetermined := by decide

-- 同一条下分款、分项登记，独立锁定主法源的条款位置。

example : [periods.reading.source.provision,
           effects.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 8, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 8, "2"⟩] := by decide

example : [grounds.reading.source.provision,
           leniency.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 11, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 11, "1"⟩] := by decide

example : [minorRelief.reading.source.provision,
           participation.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 12, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 12, "2"⟩] := by decide

example : [shortKinds.reading.source.provision,
           sentenceRule.reading.source.provision,
           otherMandatory.reading.source.provision,
           dispositions.reading.source.provision,
           minorCrime.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 14, "2"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 14, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 14, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 14, "3"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 14, "3"⟩] := by decide

example : [duplicateBar.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 16, "1"⟩] := by decide

example : [losses.reading.source.provision,
           parallel.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 18, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 18, "1"⟩] := by decide

example : [grassroots.reading.source.provision,
           grassrootsChoice.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 22, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 22, "1"⟩] := by decide

example : [sixth.reading.source.provision,
           posts.reading.source.provision,
           specialChoice.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 23, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 23, "2"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 23, "2"⟩] := by decide

example : [immediate.reading.source.provision,
           noReturn.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 26, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 26, "2"⟩] := by decide

example : [retirees.reading.source.provision,
           former.reading.source.provision,
           adjustment.reading.source.provision,
           afterExit.reading.source.provision] =
    [⟨.registered "cn_02_046", "2020-06-20", 27, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 27, "2"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 27, "1"⟩,
     ⟨.registered "cn_02_046", "2020-06-20", 27, "1"⟩] := by decide

/-! ## 逐条原文—规则机器核验投影（第 8、11、12、14、16、18、22、23、26、27 条） -/

/-- 第 8、11、12、14、16、18、22、23、26、27 条规范分句与列举项。 -/
@[legal_model, legal_non_action] inductive SanctionChoicesClause where
  | art8Para1Stem
  | art8Item1
  | art8Item2
  | art8Item3
  | art8Item4
  | art8Para2Effective
  | art11Para1Stem
  | art11Item1
  | art11Item2
  | art11Item3
  | art11Item4
  | art11Item5
  | art11Item6
  | art11Item7
  | art12Para1MinorRelief
  | art12Para2CoercedRelief
  | art14Para1Stem
  | art14Item1Intentional
  | art14Item2NegligentOver3Y
  | art14Item3PoliticalRights
  | art14Para2GeneralExpulsion
  | art14Para2SpecialException
  | art14Para3Removal
  | art14Para3AdverseExpulsion
  | art16NoDuplicateSanction
  | art18LeadershipParallel
  | art22Para1GrassrootsSanction
  | art22Para2SubsidyReduction
  | art23Para1Item6Sanction
  | art23Para1SeriousMeasures
  | art23Para2Item2Referral
  | art26Para1ExpulsionSeverance
  | art26Para2AutoRelease
  | art26Para2NoRestoration
  | art27Para1RetiredNoSanction
  | art27Para1RetiredInvestigate
  | art27Para1RetiredAdjust
  | art27Para1RetiredProperty
  | art27Para2FormerApply
  deriving DecidableEq, Repr

@[legal_model] def art8Para1StemModel : LegalModel (List SanctionChoicesClause) :=
  periods.reading.source.literalModel
    "政务处分期间按警告、记过、记大过及降级撤职分四档规定。"
    "仅核对第 8 条第 1 款统领句。"
    [.art8Para1Stem]
@[legal_model] def art8Para1StemMap : LegalModel.EnumerationMapping art8Para1StemModel :=
  art8Para1StemModel.mapSingleExplicit "政务处分的期间为" [.art8Para1Stem]
@[norm_projection] def art8Para1StemProjection : LegalModel.EnumerationProjection art8Para1StemModel :=
  art8Para1StemMap.statement .procedure "政务处分决定"
    (decode := art8Para1StemMap.decodeExact
      "政务处分的期间为：警告六个月；记过十二个月；记大过十八个月；降级、撤职二十四个月"
      "政务处分的期间为")
    (quantityConstraint := some "警告六个月；记过十二个月；记大过十八个月；降级、撤职二十四个月")

@[legal_model] def art8ItemsModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 8 "1"
    "政务处分的期间为：\n（一）警告，六个月；\n（二）记过，十二个月；\n（三）记大过，十八个月；\n（四）降级、撤职，二十四个月。").literalModel
    "第 8 条第 1 款四项列明各政务处分期间。"
    "核对第 8 条第 1 款全部四项全文。"
    [.art8Item1, .art8Item2, .art8Item3, .art8Item4]
@[legal_model] def art8ItemsMap : LegalModel.EnumerationMapping art8ItemsModel :=
  art8ItemsModel.mapAtoms [
    ("（一）警告，六个月", .art8Item1),
    ("（二）记过，十二个月", .art8Item2),
    ("（三）记大过，十八个月", .art8Item3),
    ("（四）降级、撤职，二十四个月", .art8Item4)
  ]

@[legal_model] def art8Para2Model : LegalModel (List SanctionChoicesClause) :=
  effects.reading.source.literalModel
    "政务处分决定自作出之日起生效，处分期自生效之日起计算。"
    "仅核对第 8 条第 2 款。"
    [.art8Para2Effective]
@[legal_model] def art8Para2Map : LegalModel.EnumerationMapping art8Para2Model :=
  art8Para2Model.mapSingleExplicit "政务处分决定自作出之日起生效，政务处分期自政务处分决定生效之日起计算" [.art8Para2Effective]
@[norm_projection] def art8Para2Projection : LegalModel.EnumerationProjection art8Para2Model :=
  art8Para2Map.statement .effect "政务处分决定"
    (decode := art8Para2Map.decode)
    (proceduralTiming := some "自作出之日起")

@[legal_model] def art11Para1StemModel : LegalModel (List SanctionChoicesClause) :=
  grounds.reading.source.literalModel
    "公职人员有第 11 条列明七项情形之一的，可以从轻或减轻给予政务处分。"
    "仅核对第 11 条统领句。"
    [.art11Para1Stem]
@[legal_model] def art11Para1StemMap : LegalModel.EnumerationMapping art11Para1StemModel :=
  art11Para1StemModel.mapSingleExplicit "公职人员有下列情形之一的，可以从轻或者减轻给予政务处分" [.art11Para1Stem]
@[norm_projection] def art11Para1StemProjection : LegalModel.EnumerationProjection art11Para1StemModel :=
  art11Para1StemMap.statement .permission "监察机关"
    (decode := art11Para1StemMap.decodeExact
      "可以从轻或者减轻给予政务处分"
      "公职人员有下列情形之一的，可以从轻或者减轻给予政务处分")
    (prerequisites := ["公职人员有下列情形之一的：主动交代本人应当受到政务处分的违法行为的；配合调查，如实说明本人违法事实的；检举他人违纪违法行为，经查证属实的；主动采取措施，有效避免、挽回损失或者消除不良影响的；在共同违法行为中起次要或者辅助作用的；主动上交或者退赔违法所得的；法律、法规规定的其他从轻或者减轻情节"])

@[legal_model] def art11ItemsModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 11 "1"
    "公职人员有下列情形之一的，可以从轻或者减轻给予政务处分：\n（一）主动交代本人应当受到政务处分的违法行为的；\n（二）配合调查，如实说明本人违法事实的；\n（三）检举他人违纪违法行为，经查证属实的；\n（四）主动采取措施，有效避免、挽回损失或者消除不良影响的；\n（五）在共同违法行为中起次要或者辅助作用的；\n（六）主动上交或者退赔违法所得的；\n（七）法律、法规规定的其他从轻或者减轻情节。").literalModel
    "第 11 条七项列明从轻或者减轻给予政务处分的情形。"
    "核对第 11 条全部七项全文。"
    [.art11Item1, .art11Item2, .art11Item3, .art11Item4, .art11Item5, .art11Item6, .art11Item7]
@[legal_model] def art11ItemsMap : LegalModel.EnumerationMapping art11ItemsModel :=
  art11ItemsModel.mapAtoms [
    ("（一）主动交代本人应当受到政务处分的违法行为的", .art11Item1),
    ("（二）配合调查，如实说明本人违法事实的", .art11Item2),
    ("（三）检举他人违纪违法行为，经查证属实的", .art11Item3),
    ("（四）主动采取措施，有效避免、挽回损失或者消除不良影响的", .art11Item4),
    ("（五）在共同违法行为中起次要或者辅助作用的", .art11Item5),
    ("（六）主动上交或者退赔违法所得的", .art11Item6),
    ("（七）法律、法规规定的其他从轻或者减轻情节", .art11Item7)
  ]

@[legal_model] def art12Para1Model : LegalModel (List SanctionChoicesClause) :=
  minorRelief.reading.source.literalModel
    "违法行为情节轻微且具第 11 条情形之一的，可谈话提醒等并免予或不予处分。"
    "仅核对第 12 条第 1 款。"
    [.art12Para1MinorRelief]
@[legal_model] def art12Para1Map : LegalModel.EnumerationMapping art12Para1Model :=
  art12Para1Model.mapSingleExplicit
    "公职人员违法行为情节轻微，且具有本法第十一条规定的情形之一的，可以对其进行谈话提醒、批评教育、责令检查或者予以诫勉，免予或者不予政务处分"
    [.art12Para1MinorRelief]
@[norm_projection] def art12Para1Projection : LegalModel.EnumerationProjection art12Para1Model :=
  art12Para1Map.statement .permission "监察机关"
    (decode := art12Para1Map.decodeExact
      "可以对其进行谈话提醒、批评教育、责令检查或者予以诫勉，免予或者不予政务处分"
      "公职人员违法行为情节轻微，且具有本法第十一条规定的情形之一的，可以对其进行谈话提醒、批评教育、责令检查或者予以诫勉，免予或者不予政务处分")
    (prerequisites := ["公职人员违法行为情节轻微，且具有本法第十一条规定的情形之一"])

@[legal_model] def art12Para2Model : LegalModel (List SanctionChoicesClause) :=
  participation.reading.source.literalModel
    "因不明真相被裹挟或胁迫参与违法活动经批评教育确有悔改的，可减轻免予或不予处分。"
    "仅核对第 12 条第 2 款。"
    [.art12Para2CoercedRelief]
@[legal_model] def art12Para2Map : LegalModel.EnumerationMapping art12Para2Model :=
  art12Para2Model.mapSingleExplicit
    "公职人员因不明真相被裹挟或者被胁迫参与违法活动，经批评教育后确有悔改表现的，可以减轻、免予或者不予政务处分"
    [.art12Para2CoercedRelief]
@[norm_projection] def art12Para2Projection : LegalModel.EnumerationProjection art12Para2Model :=
  art12Para2Map.statement .permission "监察机关"
    (decode := art12Para2Map.decodeExact
      "可以减轻、免予或者不予政务处分"
      "公职人员因不明真相被裹挟或者被胁迫参与违法活动，经批评教育后确有悔改表现的，可以减轻、免予或者不予政务处分")
    (prerequisites := ["公职人员因不明真相被裹挟或者被胁迫参与违法活动，经批评教育后确有悔改表现"])

@[legal_model] def art14Para1StemModel : LegalModel (List SanctionChoicesClause) :=
  sentenceRule.reading.source.literalModel
    "公职人员犯罪具有法定情形之一的予以开除。"
    "仅核对第 14 条第 1 款统领句。"
    [.art14Para1Stem]
@[legal_model] def art14Para1StemMap : LegalModel.EnumerationMapping art14Para1StemModel :=
  art14Para1StemModel.mapSingleExplicit "公职人员犯罪，有下列情形之一的，予以开除" [.art14Para1Stem]
@[norm_projection] def art14Para1StemProjection : LegalModel.EnumerationProjection art14Para1StemModel :=
  art14Para1StemMap.statement .duty "监察机关"
    (decode := art14Para1StemMap.decodeExact
      "对具有法定情形的犯罪公职人员予以开除"
      "公职人员犯罪，有下列情形之一的，予以开除")
    (prerequisites := ["公职人员犯罪", "具有本条所列情形之一"])

@[legal_model] def art14Item1Model : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "1"
    "因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的；").literalModel
    "因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的予以开除。"
    "仅核对第 14 条第 1 款第 1 项。"
    [.art14Item1Intentional]
@[legal_model] def art14Item1Map : LegalModel.EnumerationMapping art14Item1Model :=
  art14Item1Model.mapSingleExplicit "因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的" [.art14Item1Intentional]
@[norm_projection] def art14Item1Projection : LegalModel.EnumerationProjection art14Item1Model :=
  art14Item1Map.statement .composition "公职人员"
    (decode := art14Item1Map.decodeExact
      "因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的，予以开除"
      "因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的")
    (prerequisites := ["因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）"])

@[legal_model] def art14Item2Model : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "1"
    "因过失犯罪被判处有期徒刑，刑期超过三年的；").literalModel
    "因过失犯罪被判处有期徒刑刑期超过三年的予以开除。"
    "仅核对第 14 条第 1 款第 2 项。"
    [.art14Item2NegligentOver3Y]
@[legal_model] def art14Item2Map : LegalModel.EnumerationMapping art14Item2Model :=
  art14Item2Model.mapSingleExplicit "因过失犯罪被判处有期徒刑，刑期超过三年的" [.art14Item2NegligentOver3Y]
@[norm_projection] def art14Item2Projection : LegalModel.EnumerationProjection art14Item2Model :=
  art14Item2Map.statement .composition "公职人员"
    (decode := art14Item2Map.decodeExact
      "因过失犯罪被判处有期徒刑，刑期超过三年的，予以开除"
      "因过失犯罪被判处有期徒刑，刑期超过三年的")
    (prerequisites := ["因过失犯罪被判处有期徒刑", "刑期超过三年"])

@[legal_model] def art14Item3Model : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "1"
    "因犯罪被单处或者并处剥夺政治权利的。").literalModel
    "因犯罪被单处或者并处剥夺政治权利的予以开除。"
    "仅核对第 14 条第 1 款第 3 项。"
    [.art14Item3PoliticalRights]
@[legal_model] def art14Item3Map : LegalModel.EnumerationMapping art14Item3Model :=
  art14Item3Model.mapSingleExplicit "因犯罪被单处或者并处剥夺政治权利的" [.art14Item3PoliticalRights]
@[norm_projection] def art14Item3Projection : LegalModel.EnumerationProjection art14Item3Model :=
  art14Item3Map.statement .composition "公职人员"
    (decode := art14Item3Map.decodeExact
      "因犯罪被单处或者并处剥夺政治权利的，予以开除"
      "因犯罪被单处或者并处剥夺政治权利的")
    (prerequisites := ["因犯罪被单处或者并处剥夺政治权利"])

@[legal_model] def art14ItemsFullModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "1"
    "公职人员犯罪，有下列情形之一的，予以开除：\n（一）因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的；\n（二）因过失犯罪被判处有期徒刑，刑期超过三年的；\n（三）因犯罪被单处或者并处剥夺政治权利的。").literalModel
    "第 14 条第 1 款三项列明公职人员犯罪予以开除的法定情形。"
    "核对第 14 条第 1 款全部三项编号全文。"
    [.art14Item1Intentional, .art14Item2NegligentOver3Y, .art14Item3PoliticalRights]
@[legal_model] def art14ItemsFullMap : LegalModel.EnumerationMapping art14ItemsFullModel :=
  art14ItemsFullModel.mapAtoms [
    ("（一）因故意犯罪被判处管制、拘役或者有期徒刑以上刑罚（含宣告缓刑）的", .art14Item1Intentional),
    ("（二）因过失犯罪被判处有期徒刑，刑期超过三年的", .art14Item2NegligentOver3Y),
    ("（三）因犯罪被单处或者并处剥夺政治权利的", .art14Item3PoliticalRights)
  ]

@[legal_model] def art14Para2GeneralModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "2"
    "因过失犯罪被判处管制、拘役或者三年以下有期徒刑的，一般应当予以开除；").literalModel
    "因过失犯罪被判处管制、拘役或者三年以下有期徒刑的一般应当予以开除。"
    "仅核对第 14 条第 2 款前半。"
    [.art14Para2GeneralExpulsion]
@[legal_model] def art14Para2GeneralMap : LegalModel.EnumerationMapping art14Para2GeneralModel :=
  art14Para2GeneralModel.mapSingleExplicit "因过失犯罪被判处管制、拘役或者三年以下有期徒刑的，一般应当予以开除" [.art14Para2GeneralExpulsion]
@[norm_projection] def art14Para2GeneralProjection : LegalModel.EnumerationProjection art14Para2GeneralModel :=
  art14Para2GeneralMap.statement .duty "监察机关"
    (decode := art14Para2GeneralMap.decodeExact
      "对因过失犯罪被判处管制、拘役或者三年以下有期徒刑的公职人员，一般应当予以开除"
      "因过失犯罪被判处管制、拘役或者三年以下有期徒刑的，一般应当予以开除")
    (prerequisites := ["因过失犯罪被判处管制、拘役或者三年以下有期徒刑"])
    (exceptions := ["案件情况特殊，予以撤职更为适当的，可以不予开除，但是应当报请上一级机关批准"])

@[legal_model] def art14Para2ExcModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "2"
    "案件情况特殊，予以撤职更为适当的，可以不予开除，但是应当报请上一级机关批准。").literalModel
    "案件情况特殊予以撤职更为适当的可以不予开除，须报请上一级机关批准。"
    "仅核对第 14 条第 2 款后半。"
    [.art14Para2SpecialException]
@[legal_model] def art14Para2ExcMap : LegalModel.EnumerationMapping art14Para2ExcModel :=
  art14Para2ExcModel.mapSingleExplicit "案件情况特殊，予以撤职更为适当的，可以不予开除，但是应当报请上一级机关批准" [.art14Para2SpecialException]
@[norm_projection] def art14Para2ExcProjection : LegalModel.EnumerationProjection art14Para2ExcModel :=
  art14Para2ExcMap.statement .permission "监察机关"
    (decode := art14Para2ExcMap.decode)
    (prerequisites := ["案件情况特殊", "予以撤职更为适当"])

@[legal_model] def art14Para3RemovalModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "3"
    "公职人员因犯罪被单处罚金，或者犯罪情节轻微，人民检察院依法作出不起诉决定或者人民法院依法免予刑事处罚的，予以撤职；").literalModel
    "单处罚金或轻微犯罪不起诉、免予刑事处罚的予以撤职。"
    "仅核对第 14 条第 3 款前半。"
    [.art14Para3Removal]
@[legal_model] def art14Para3RemovalMap : LegalModel.EnumerationMapping art14Para3RemovalModel :=
  art14Para3RemovalModel.mapSingleExplicit
    "公职人员因犯罪被单处罚金，或者犯罪情节轻微，人民检察院依法作出不起诉决定或者人民法院依法免予刑事处罚的，予以撤职"
    [.art14Para3Removal]
@[norm_projection] def art14Para3RemovalProjection : LegalModel.EnumerationProjection art14Para3RemovalModel :=
  art14Para3RemovalMap.statement .duty "监察机关"
    (decode := art14Para3RemovalMap.decodeExact
      "对因犯罪被单处罚金，或者犯罪情节轻微，人民检察院依法作出不起诉决定或者人民法院依法免予刑事处罚的公职人员，予以撤职"
      "公职人员因犯罪被单处罚金，或者犯罪情节轻微，人民检察院依法作出不起诉决定或者人民法院依法免予刑事处罚的，予以撤职")
    (prerequisites := ["因犯罪被单处罚金，或者犯罪情节轻微，人民检察院依法作出不起诉决定或者人民法院依法免予刑事处罚"])

@[legal_model] def art14Para3AdverseModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 14 "3"
    "造成不良影响的，予以开除。").literalModel
    "造成不良影响的予以开除。"
    "仅核对第 14 条第 3 款后半。"
    [.art14Para3AdverseExpulsion]
@[legal_model] def art14Para3AdverseMap : LegalModel.EnumerationMapping art14Para3AdverseModel :=
  art14Para3AdverseModel.mapSingleExplicit "造成不良影响的，予以开除" [.art14Para3AdverseExpulsion]
@[norm_projection] def art14Para3AdverseProjection : LegalModel.EnumerationProjection art14Para3AdverseModel :=
  art14Para3AdverseMap.statement .duty "监察机关"
    (decode := art14Para3AdverseMap.decode)
    (prerequisites := ["造成不良影响"])

@[legal_model] def art16ClauseModel : LegalModel (List SanctionChoicesClause) :=
  duplicateBar.reading.source.literalModel
    "对同一违法行为，监察机关和任免机关、单位不得重复给予政务处分和处分。"
    "仅核对第 16 条全文。"
    [.art16NoDuplicateSanction]
@[legal_model] def art16ClauseMap : LegalModel.EnumerationMapping art16ClauseModel :=
  art16ClauseModel.mapSingleExplicit "对公职人员的同一违法行为，监察机关和公职人员任免机关、单位不得重复给予政务处分和处分" [.art16NoDuplicateSanction]
@[norm_projection] def art16ClauseProjection : LegalModel.EnumerationProjection art16ClauseModel :=
  art16ClauseMap.statement .prohibition "监察机关和公职人员任免机关、单位"
    (decode := art16ClauseMap.decodeExact
      "不得对公职人员的同一违法行为重复给予政务处分和处分"
      "对公职人员的同一违法行为，监察机关和公职人员任免机关、单位不得重复给予政务处分和处分")
    (prerequisites := ["对公职人员的同一违法行为"])

@[legal_model] def art18ClauseModel : LegalModel (List SanctionChoicesClause) :=
  parallel.reading.source.literalModel
    "担任领导职务的公职人员违法并失去领导职务的，监察机关可以同时给予政务处分。"
    "仅核对第 18 条全文。"
    [.art18LeadershipParallel]
@[legal_model] def art18ClauseMap : LegalModel.EnumerationMapping art18ClauseModel :=
  art18ClauseModel.mapSingleExplicit "担任领导职务的公职人员有违法行为，被罢免、撤销、免去或者辞去领导职务的，监察机关可以同时给予政务处分" [.art18LeadershipParallel]
@[norm_projection] def art18ClauseProjection : LegalModel.EnumerationProjection art18ClauseModel :=
  art18ClauseMap.statement .permission "监察机关"
    (decode := art18ClauseMap.decodeExact
      "可以同时给予政务处分"
      "担任领导职务的公职人员有违法行为，被罢免、撤销、免去或者辞去领导职务的，监察机关可以同时给予政务处分")
    (prerequisites := ["担任领导职务的公职人员有违法行为", "被罢免、撤销、免去或者辞去领导职务"])

@[legal_model] def art22Para1Model : LegalModel (List SanctionChoicesClause) :=
  grassroots.reading.source.literalModel
    "基层群众性自治组织中从事管理的人员有违法行为的，监察机关可予警告、记过、记大过。"
    "仅核对第 22 条第 1 款。"
    [.art22Para1GrassrootsSanction]
@[legal_model] def art22Para1Map : LegalModel.EnumerationMapping art22Para1Model :=
  art22Para1Model.mapSingleExplicit "基层群众性自治组织中从事管理的人员有违法行为的，监察机关可以予以警告、记过、记大过" [.art22Para1GrassrootsSanction]
@[norm_projection] def art22Para1Projection : LegalModel.EnumerationProjection art22Para1Model :=
  art22Para1Map.statement .permission "监察机关"
    (decode := art22Para1Map.decodeExact
      "可以予以警告、记过、记大过"
      "基层群众性自治组织中从事管理的人员有违法行为的，监察机关可以予以警告、记过、记大过")
    (prerequisites := ["基层群众性自治组织中从事管理的人员有违法行为"])

@[legal_model] def art22Para2Model : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 22 "2"
    "基层群众性自治组织中从事管理的人员受到政务处分的，应当由县级或者乡镇人民政府根据具体情况减发或者扣发补贴、奖金。").literalModel
    "受政务处分的基层管理人员由县级或乡镇政府减发或扣发补贴奖金。"
    "仅核对第 22 条第 2 款。"
    [.art22Para2SubsidyReduction]
@[legal_model] def art22Para2Map : LegalModel.EnumerationMapping art22Para2Model :=
  art22Para2Model.mapSingleExplicit
    "基层群众性自治组织中从事管理的人员受到政务处分的，应当由县级或者乡镇人民政府根据具体情况减发或者扣发补贴、奖金"
    [.art22Para2SubsidyReduction]
@[norm_projection] def art22Para2Projection : LegalModel.EnumerationProjection art22Para2Model :=
  art22Para2Map.statement .duty "县级或者乡镇人民政府"
    (decode := art22Para2Map.decodeExact
      "根据具体情况减发或者扣发补贴、奖金"
      "基层群众性自治组织中从事管理的人员受到政务处分的，应当由县级或者乡镇人民政府根据具体情况减发或者扣发补贴、奖金")
    (prerequisites := ["基层群众性自治组织中从事管理的人员受到政务处分"])

@[legal_model] def art23Para1SanctionModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 23 "1"
    "《中华人民共和国监察法》第十五条第六项规定的人员有违法行为的，监察机关可以予以警告、记过、记大过。").literalModel
    "监察法第 15 条第 6 项人员违法的，监察机关可予警告、记过、记大过。"
    "仅核对第 23 条第 1 款前句。"
    [.art23Para1Item6Sanction]
@[legal_model] def art23Para1SanctionMap : LegalModel.EnumerationMapping art23Para1SanctionModel :=
  art23Para1SanctionModel.mapSingleExplicit
    "《中华人民共和国监察法》第十五条第六项规定的人员有违法行为的，监察机关可以予以警告、记过、记大过"
    [.art23Para1Item6Sanction]
@[norm_projection] def art23Para1SanctionProjection : LegalModel.EnumerationProjection art23Para1SanctionModel :=
  art23Para1SanctionMap.statement .permission "监察机关"
    (decode := art23Para1SanctionMap.decodeExact
      "可以予以警告、记过、记大过"
      "《中华人民共和国监察法》第十五条第六项规定的人员有违法行为的，监察机关可以予以警告、记过、记大过")
    (prerequisites := ["《中华人民共和国监察法》第十五条第六项规定的人员有违法行为"])

@[legal_model] def art23Para1SeriousModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 23 "1"
    "情节严重的，由所在单位直接给予或者监察机关建议有关机关、单位给予降低薪酬待遇、调离岗位、解除人事关系或者劳动关系等处理。").literalModel
    "情节严重的由所在单位直接给予或监察机关建议给予降薪调离解除关系等处理。"
    "仅核对第 23 条第 1 款后句。"
    [.art23Para1SeriousMeasures]
@[legal_model] def art23Para1SeriousMap : LegalModel.EnumerationMapping art23Para1SeriousModel :=
  art23Para1SeriousModel.mapSingleExplicit
    "情节严重的，由所在单位直接给予或者监察机关建议有关机关、单位给予降低薪酬待遇、调离岗位、解除人事关系或者劳动关系等处理"
    [.art23Para1SeriousMeasures]
@[norm_projection] def art23Para1SeriousProjection : LegalModel.EnumerationProjection art23Para1SeriousModel :=
  art23Para1SeriousMap.statement .duty "所在单位或者有关机关、单位"
    (decode := art23Para1SeriousMap.decodeExact
      "直接给予或者建议给予降低薪酬待遇、调离岗位、解除人事关系或者劳动关系等处理"
      "情节严重的，由所在单位直接给予或者监察机关建议有关机关、单位给予降低薪酬待遇、调离岗位、解除人事关系或者劳动关系等处理")
    (prerequisites := ["情节严重"])

@[legal_model] def art23Para2Model : LegalModel (List SanctionChoicesClause) :=
  posts.reading.source.literalModel
    "监察法第 15 条第 2 项人员未担任四类职务的依照前款处理。"
    "仅核对第 23 条第 2 款。"
    [.art23Para2Item2Referral]
@[legal_model] def art23Para2Map : LegalModel.EnumerationMapping art23Para2Model :=
  art23Para2Model.mapSingleExplicit
    "《中华人民共和国监察法》第十五条第二项规定的人员，未担任公务员、参照《中华人民共和国公务员法》管理的人员、事业单位工作人员或者国有企业人员职务的，对其违法行为依照前款规定处理"
    [.art23Para2Item2Referral]
@[norm_projection] def art23Para2Projection : LegalModel.EnumerationProjection art23Para2Model :=
  art23Para2Map.statement .procedure "监察机关"
    (decode := art23Para2Map.decodeExact
      "对其违法行为依照前款规定处理"
      "《中华人民共和国监察法》第十五条第二项规定的人员，未担任公务员、参照《中华人民共和国公务员法》管理的人员、事业单位工作人员或者国有企业人员职务的，对其违法行为依照前款规定处理")
    (prerequisites := ["《中华人民共和国监察法》第十五条第二项规定的人员", "未担任公务员、参照《中华人民共和国公务员法》管理的人员、事业单位工作人员或者国有企业人员职务"])

@[legal_model] def art26Para1Model : LegalModel (List SanctionChoicesClause) :=
  immediate.reading.source.literalModel
    "公职人员被开除的自处分决定生效之日起解除人事关系或劳动关系。"
    "仅核对第 26 条第 1 款。"
    [.art26Para1ExpulsionSeverance]
@[legal_model] def art26Para1Map : LegalModel.EnumerationMapping art26Para1Model :=
  art26Para1Model.mapSingleExplicit "公职人员被开除的，自政务处分决定生效之日起，应当解除其与所在机关、单位的人事关系或者劳动关系" [.art26Para1ExpulsionSeverance]
@[norm_projection] def art26Para1Projection : LegalModel.EnumerationProjection art26Para1Model :=
  art26Para1Map.statement .duty "被开除的公职人员所在机关、单位"
    (decode := art26Para1Map.decodeExact
      "解除人事关系或者劳动关系"
      "公职人员被开除的，自政务处分决定生效之日起，应当解除其与所在机关、单位的人事关系或者劳动关系")
    (prerequisites := ["公职人员被开除", "自政务处分决定生效之日起"])
    (proceduralTiming := some "自政务处分决定生效之日起")

@[legal_model] def art26Para2ReleaseModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 26 "2"
    "公职人员受到开除以外的政务处分，在政务处分期内有悔改表现，并且没有再发生应当给予政务处分的违法行为的，政务处分期满后自动解除，晋升职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇不再受原政务处分影响。").literalModel
    "开除以外处分期满且具悔改表现未再违法的自动解除，晋升不再受原处分影响。"
    "仅核对第 26 条第 2 款前句。"
    [.art26Para2AutoRelease]
@[legal_model] def art26Para2ReleaseMap : LegalModel.EnumerationMapping art26Para2ReleaseModel :=
  art26Para2ReleaseModel.mapSingleExplicit
    "公职人员受到开除以外的政务处分，在政务处分期内有悔改表现，并且没有再发生应当给予政务处分的违法行为的，政务处分期满后自动解除，晋升职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇不再受原政务处分影响"
    [.art26Para2AutoRelease]
@[norm_projection] def art26Para2ReleaseProjection : LegalModel.EnumerationProjection art26Para2ReleaseModel :=
  art26Para2ReleaseMap.statement .effect "受到开除以外政务处分的公职人员"
    (decode := art26Para2ReleaseMap.decodeExact
      "政务处分期满后自动解除，晋升职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇不再受原政务处分影响"
      "公职人员受到开除以外的政务处分，在政务处分期内有悔改表现，并且没有再发生应当给予政务处分的违法行为的，政务处分期满后自动解除，晋升职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇不再受原政务处分影响")
    (prerequisites := ["在政务处分期内有悔改表现", "没有再发生应当给予政务处分的违法行为"])
    (exceptions := ["解除降级、撤职的，不恢复原职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇"])
    (proceduralTiming := some "政务处分期满后")

@[legal_model] def art26Para2NoRestModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 26 "2"
    "但是，解除降级、撤职的，不恢复原职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇。").literalModel
    "解除降级、撤职的不恢复原职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇。"
    "仅核对第 26 条第 2 款后句。"
    [.art26Para2NoRestoration]
@[legal_model] def art26Para2NoRestMap : LegalModel.EnumerationMapping art26Para2NoRestModel :=
  art26Para2NoRestModel.mapSingleExplicit "但是，解除降级、撤职的，不恢复原职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇" [.art26Para2NoRestoration]
@[norm_projection] def art26Para2NoRestProjection : LegalModel.EnumerationProjection art26Para2NoRestModel :=
  art26Para2NoRestMap.statement .exemption "受到降级、撤职处分的公职人员"
    (decode := art26Para2NoRestMap.decodeExact
      "不恢复原职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇"
      "但是，解除降级、撤职的，不恢复原职务、职级、衔级、级别、岗位和职员等级、职称、薪酬待遇")
    (prerequisites := ["解除降级、撤职处分"])

@[legal_model] def art27Para1NoSanctionModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 27 "1"
    "已经退休的公职人员退休前或者退休后有违法行为的，不再给予政务处分").literalModel
    "已退休公职人员有违法行为的不再给予政务处分。"
    "仅核对第 27 条第 1 款第 1 分句。"
    [.art27Para1RetiredNoSanction]
@[legal_model] def art27Para1NoSanctionMap : LegalModel.EnumerationMapping art27Para1NoSanctionModel :=
  art27Para1NoSanctionModel.mapSingleExplicit "已经退休的公职人员退休前或者退休后有违法行为的，不再给予政务处分" [.art27Para1RetiredNoSanction]
@[norm_projection] def art27Para1NoSanctionProjection : LegalModel.EnumerationProjection art27Para1NoSanctionModel :=
  art27Para1NoSanctionMap.statement .exemption "已经退休的公职人员"
    (decode := art27Para1NoSanctionMap.decodeExact
      "不再给予政务处分"
      "已经退休的公职人员退休前或者退休后有违法行为的，不再给予政务处分")
    (prerequisites := ["退休前或者退休后有违法行为"])

@[legal_model] def art27Para1InvModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 27 "1" "但是可以对其立案调查；").literalModel
    "但可以对已退休违法公职人员立案调查。"
    "仅核对第 27 条第 1 款第 2 分句。"
    [.art27Para1RetiredInvestigate]
@[legal_model] def art27Para1InvMap : LegalModel.EnumerationMapping art27Para1InvModel :=
  art27Para1InvModel.mapSingleExplicit "但是可以对其立案调查" [.art27Para1RetiredInvestigate]
@[norm_projection] def art27Para1InvProjection : LegalModel.EnumerationProjection art27Para1InvModel :=
  art27Para1InvMap.statement .permission "监察机关"
    (decode := art27Para1InvMap.decodeExact "可以对其立案调查" "但是可以对其立案调查")
    (prerequisites := ["已经退休的公职人员退休前或者退休后有违法行为"])

@[legal_model] def art27Para1AdjModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 27 "1"
    "依法应当予以降级、撤职、开除的，应当按照规定相应调整其享受的待遇").literalModel
    "依法应予降级撤职开除的按规定相应调整其享受待遇。"
    "仅核对第 27 条第 1 款第 3 分句。"
    [.art27Para1RetiredAdjust]
@[legal_model] def art27Para1AdjMap : LegalModel.EnumerationMapping art27Para1AdjModel :=
  art27Para1AdjModel.mapSingleExplicit "依法应当予以降级、撤职、开除的，应当按照规定相应调整其享受的待遇" [.art27Para1RetiredAdjust]
@[norm_projection] def art27Para1AdjProjection : LegalModel.EnumerationProjection art27Para1AdjModel :=
  art27Para1AdjMap.statement .duty "有关机关"
    (decode := art27Para1AdjMap.decodeExact
      "按照规定相应调整其享受的待遇"
      "依法应当予以降级、撤职、开除的，应当按照规定相应调整其享受的待遇")
    (prerequisites := ["依法应当予以降级、撤职、开除"])

@[legal_model] def art27Para1PropModel : LegalModel (List SanctionChoicesClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_046", "2020-06-20"⟩ 27 "1"
    "对其违法取得的财物和用于违法行为的本人财物依照本法第二十五条的规定处理。").literalModel
    "违法取得及用于违法行为的财物依第 25 条处理。"
    "仅核对第 27 条第 1 款第 4 分句。"
    [.art27Para1RetiredProperty]
@[legal_model] def art27Para1PropMap : LegalModel.EnumerationMapping art27Para1PropModel :=
  art27Para1PropModel.mapSingleExplicit "对其违法取得的财物和用于违法行为的本人财物依照本法第二十五条的规定处理" [.art27Para1RetiredProperty]
@[norm_projection] def art27Para1PropProjection : LegalModel.EnumerationProjection art27Para1PropModel :=
  art27Para1PropMap.statement .procedure "监察机关"
    (decode := art27Para1PropMap.decodeExact
      "对违法取得的财物和用于违法行为的本人财物依照本法第二十五条的规定处理"
      "对其违法取得的财物和用于违法行为的本人财物依照本法第二十五条的规定处理")
    (prerequisites := ["已经退休的公职人员退休前或者退休后有违法行为"])

@[legal_model] def art27Para2Model : LegalModel (List SanctionChoicesClause) :=
  former.reading.source.literalModel
    "已离职或死亡公职人员履职期间违法的依照前款规定处理。"
    "仅核对第 27 条第 2 款。"
    [.art27Para2FormerApply]
@[legal_model] def art27Para2Map : LegalModel.EnumerationMapping art27Para2Model :=
  art27Para2Model.mapSingleExplicit "已经离职或者死亡的公职人员在履职期间有违法行为的，依照前款规定处理" [.art27Para2FormerApply]
@[norm_projection] def art27Para2Projection : LegalModel.EnumerationProjection art27Para2Model :=
  art27Para2Map.statement .procedure "监察机关"
    (decode := art27Para2Map.decodeExact
      "依照前款规定处理"
      "已经离职或者死亡的公职人员在履职期间有违法行为的，依照前款规定处理")
    (prerequisites := ["已经离职或者死亡的公职人员在履职期间有违法行为"])

end CnLaw.Semantics.PublicOffice.SanctionChoices
