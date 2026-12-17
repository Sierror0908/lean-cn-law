import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政诉讼法》复议后起诉与立案审查
2017-07-01 施行版，第44、45、49–52条。按同一当事人、同一请求、同一轮审查核对。
依次查首次路径、复议后期间、起诉要件、递状、补正与上一级救济。
日数由外部依起算、扣除及顺延规则核定，不输入日历日期。未知事实不作否定。
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_58ff765df1624075b6da5507fe438b38.html
https://www.court.gov.cn/zixun/xiangqing/80342.html
https://www.court.gov.cn/zixun/xiangqing/498801.html
https://www.court.gov.cn/fabu/xiangqing/14175.html
-/

namespace CnLaw.Semantics.AdministrativeLitigation.FilingReview
open CnLaw CnLaw.Organization

/-- 尚未申请复议，分别核对能否直接选择诉讼、直接起诉是否触发前置障碍。 -/
@[legal_model] def firstChoice : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 44, "1"⟩,
       "对属于人民法院受案范围的行政案件，公民、法人或者其他组织可以先向行政机关申请复议，对复议决定不服的，再向人民法院提起诉讼；也可以直接向人民法院提起诉讼。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_09_002", "2017-07-01", 44, "2"⟩,
       "法律、法规规定应当先向行政机关申请复议，对复议决定不服再向人民法院提起诉讼的，依照法律、法规的规定。"⟩, .relatedProvision, "先查有无前置规范。"⟩,
       ⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释",
           "2018-02-08", 56, "1"⟩,
           "法律、法规规定应当先申请复议，公民、法人或者其他组织未申请复议直接提起诉讼的，人民法院裁定不予立案。"⟩,
         .authoritativeInterpretation, "未申请即起诉的前置障碍。"⟩]
     conclusion := "属受案范围且无前置时可径诉，有前置时未申请即径诉触发不予立案事由。"
     scopeNote := "仅核首次选择，不含已申请复议、并行立案或撤回复议。"
     externalFacts := ["受案范围及依法适用的复议前置要求。"] },
   fun withinScope mandatory => (withinScope.and mandatory.not, withinScope.and mandatory)⟩

theorem prerequisite_switch (m : FactStatus) :
    (firstChoice.expected .established m).1 = .established ↔ m = .negated := by
  cases m <;> decide

theorem bypass_iff (scope m : FactStatus) :
    (firstChoice.expected scope m).2 = .established ↔
      scope = .established ∧ m = .established := FactStatus.and_eq_established_iff _ _

/-- 以诉讼所针对的事件区分决定与逾期不决定。两者均报或均未确定时不能任选起算点。 -/
@[legal_model] structure Review where
  challengesDecision : FactStatus
  challengesSilence : FactStatus
  specialLaw : FactStatus
  omittedNotice : FactStatus
  /-- 各分支候选计日值，仅取经核定的起算事件对应项。 -/
  fromService : Option Nat
  fromExpiry : Option Nat

/-- 只问通常十五日规则是否合限。转用特别规定或告知欠缺规则时不作超期判断。 -/
@[legal_model] def reviewTime : LegalModel (Review → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 45, "1"⟩,
       "公民、法人或者其他组织不服复议决定的，可以在收到复议决定书之日起十五日内向人民法院提起诉讼。复议机关逾期不作决定的，申请人可以在复议期满之日起十五日内向人民法院提起诉讼。法律另有规定的除外。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "admin-filing-period-2026" "最高人民法院关于适用行政诉讼起诉期限若干问题的解释",
           "2026-05-01", 6, "1"⟩,
           "复议机关作出不予受理决定、驳回申请决定或者复议决定后，公民、法人或者其他组织对不予受理决定、驳回申请决定和复议决定提起诉讼的期限为十五日，从决定书送达之日起计算。法律另有规定的除外。"⟩,
         .authoritativeInterpretation, "决定书以送达起算。"⟩,
       ⟨⟨⟨.pending "admin-filing-period-2026" "最高人民法院关于适用行政诉讼起诉期限若干问题的解释",
           "2026-05-01", 6, "2"⟩,
           "复议机关作出前款规定的不予受理决定、驳回申请决定或者复议决定时，应当告知而未告知公民、法人或者其他组织提起诉讼的权利或者期限的，起诉期限适用行政诉讼法司法解释第六十四条第一款的规定。"⟩,
         .authoritativeInterpretation, "应告未告另核起算与上限。"⟩]
     conclusion := "不服复议决定按送达，申请人诉逾期不决定按复议期满，十五日内含末日。"
     scopeNote := "仅比较通常期间。未计算另有规定、应告未告和个案延长的最终期限。"
     externalFacts := ["两项争议须分别核实主体与触发事实，另核特别法、应告未告和依法计入日数。"] },
   fun r =>
     let days := match r.specialLaw, r.challengesDecision, r.challengesSilence with
       | .negated, .established, .negated =>
         if r.omittedNotice = .negated then r.fromService else none
       | .negated, .negated, .established => r.fromExpiry
       | _, _, _ => none
     match days with
     | none => .undetermined
     | some n => .ofBool (decide (n ≤ 15))⟩

theorem service_days (r : Review) (n : Nat) :
    reviewTime.expected {r with
      challengesDecision := .established, challengesSilence := .negated,
      specialLaw := .negated, omittedNotice := .negated, fromService := some n} =
      if n < 16 then .established else .negated := by
  by_cases h : n ≤ 15
  · simp [reviewTime, h, show n < 16 by omega, FactStatus.ofBool]
  · simp [reviewTime, h, show ¬ n < 16 by omega, FactStatus.ofBool]

theorem expiry_days (r : Review) (n : Nat) :
    reviewTime.expected {r with
      challengesDecision := .negated, challengesSilence := .established,
      specialLaw := .negated, fromExpiry := some n} =
      if n < 16 then .established else .negated := by
  by_cases h : n ≤ 15
  · simp [reviewTime, h, show n < 16 by omega, FactStatus.ofBool]
  · simp [reviewTime, h, show ¬ n < 16 by omega, FactStatus.ofBool]

theorem missing_clocks (r : Review) :
    reviewTime.expected {r with fromService := none, fromExpiry := none} = .undetermined := by
  rcases r with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem conflicting_trigger (r : Review) (t : FactStatus) :
    reviewTime.expected {r with challengesDecision := t, challengesSilence := t} = .undetermined := by
  cases t <;> simp [reviewTime]

example (n : Option Nat) :
    reviewTime.expected ⟨.established,.negated,.negated,.negated,none,n⟩ = .undetermined ∧
    reviewTime.expected ⟨.negated,.established,.negated,.undetermined,n,none⟩ = .undetermined := by
  exact ⟨rfl,rfl⟩

example :
    let r : Review := ⟨.established,.negated,.negated,.negated,some 15,some 16⟩
    reviewTime.expected r = .established ∧
    reviewTime.expected {r with omittedNotice := .established} = .undetermined ∧
    reviewTime.expected {r with specialLaw := .established} = .undetermined ∧
    reviewTime.expected {r with challengesDecision := .negated, challengesSilence := .established}
      = .negated := by decide

/-- 第49条四项中的六个独立条件。 -/
@[legal_model, legal_non_action] inductive Requirement where
  | standing | defendant | claim | basis | cognizable | venue
  deriving DecidableEq, Repr

@[legal_model] def plaintiff : LegalModel (List Requirement) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 49, "1.1"⟩,
       "原告是符合本法第二十五条规定的公民、法人或者其他组织"⟩
     methods := [.literal]
     conclusion := "原告资格按转致条文另核。"
     scopeNote := "仅列第49条第1项的条件。" },
   [.standing]⟩

@[legal_model] def plaintiffTerms : LegalModel.EnumerationMapping plaintiff :=
  { entries := [("原告是符合本法第二十五条规定的公民、法人或者其他组织", [.standing])] }

@[legal_model] def respondent : LegalModel (List Requirement) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 49, "1.2"⟩,
       "有明确的被告"⟩
     methods := [.literal]
     conclusion := "明确与否不等于最终适格。"
     scopeNote := "仅列第49条第2项的条件。" },
   [.defendant]⟩

@[legal_model] def respondentTerms : LegalModel.EnumerationMapping respondent :=
  { entries := [("有明确的被告", [.defendant])] }

@[legal_model] def relief : LegalModel (List Requirement) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 49, "1.3"⟩,
       "有具体的诉讼请求和事实根据"⟩
     methods := [.literal]
     conclusion := "请求具体与事实根据必须兼具。"
     scopeNote := "仅列第49条第3项的条件。" },
   [.claim, .basis]⟩

@[legal_model] def reliefTerms : LegalModel.EnumerationMapping relief :=
  { entries := [("有具体的诉讼请求", [.claim]), ("事实根据", [.basis])] }

@[legal_model] def jurisdiction : LegalModel (List Requirement) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 49, "1.4"⟩,
       "属于人民法院受案范围和受诉人民法院管辖"⟩
     methods := [.literal]
     conclusion := "受案范围和本院管辖分别查明。"
     scopeNote := "仅列第49条第4项的条件。" },
   [.cognizable, .venue]⟩

@[legal_model] def jurisdictionTerms : LegalModel.EnumerationMapping jurisdiction :=
  { entries := [("属于人民法院受案范围", [.cognizable]), ("受诉人民法院管辖", [.venue])] }

@[legal_model] def conditions : LegalModel ((Requirement → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 49, "1"⟩,
       "提起诉讼应当符合下列条件："⟩
     methods := [.literal]
     supporting := [⟨plaintiff.reading.source, .relatedProvision, "原告。"⟩,
       ⟨respondent.reading.source, .relatedProvision, "被告。"⟩,
       ⟨relief.reading.source, .relatedProvision, "诉请及根据。"⟩,
       ⟨jurisdiction.reading.source, .relatedProvision, "受案与管辖。"⟩]
     conclusion := "逐项合取，已知缺一即未满足，仅有待核项则未定。"
     scopeNote := "不代替前置程序或期限判断。"
     externalFacts := ["法院逐条件的判断。"] },
   fun f => .all ((plaintiff.expected ++ respondent.expected ++ relief.expected ++
     jurisdiction.expected).map f)⟩

theorem all_required (f : Requirement → FactStatus) :
    conditions.expected f = .established ↔ ∀ x, f x = .established := by
  unfold conditions
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h x
    apply h
    cases x <;> simp [plaintiff, respondent, relief, jurisdiction]
  · intro h a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact h x

/-- 同一份书面起诉状的副本数。少交才构成数量短缺，多交不推断其他手续齐备。 -/
@[legal_model] def shortCopies : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 50, "1"⟩,
       "起诉应当向人民法院递交起诉状，并按照被告人数提出副本。"⟩
     methods := [.literal]
     conclusion := "按被告人数逐人一份核对缺额。"
     scopeNote := "无明确被告人数或人数为零时先核被告，不按零份满足处理。"
     externalFacts := ["被告人数和实交副本数。"] },
   fun defendants copies => match defendants, copies with
     | some (n+1), some k => .ofBool (decide (k < n+1))
     | _, _ => .undetermined⟩

theorem copies_boundary (n : Nat) :
    let check := shortCopies.expected (some (n+1))
    check (some n) = .established ∧ check (some (n+1)) = .negated ∧
      check (some (n+2)) = .negated := by
  simp [shortCopies, FactStatus.ofBool]

theorem copies_unknown (n : Option Nat) :
    shortCopies.expected none n = .undetermined ∧ shortCopies.expected (some 0) n = .undetermined ∧
    shortCopies.expected n none = .undetermined := by
  cases n with
  | none => decide
  | some n => cases n <;> exact ⟨rfl,rfl,rfl⟩

/-- 口头起诉时分别输出本款许可与法院三项手续是否均已完成。 -/
@[legal_model] def oral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 50, "2"⟩,
       "书写起诉状确有困难的，可以口头起诉，由人民法院记入笔录，出具注明日期的书面凭证，并告知对方当事人。"⟩
     methods := [.literal]
     conclusion := "确有困难可口诉。法院记录、出具注明日期凭证、告知对方三项不能相互替代。"
     scopeNote := "第二项只在许可明确且已口诉的场景核对，手续欠缺不消灭许可。"
     externalFacts := ["书写困难、记入笔录、出具注明日期的书面凭证和告知对方。"] },
   fun difficulty recorded dated notified =>
     (difficulty, if difficulty = .established then recorded.and (dated.and notified)
                  else .undetermined)⟩

theorem oral_steps (a b c : FactStatus) :
    (oral.expected .established a b c).2 = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp [oral, FactStatus.and_eq_established_iff]

/-- 就收状时能确定符合条件的案件，查即时登记依据。 -/
@[legal_model] def register :
    LegalModel ((Requirement → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 51, "1"⟩,
       "人民法院在接到起诉状时对符合本法规定的起诉条件的，应当登记立案。"⟩
     methods := [.systematic]
     supporting := [⟨conditions.reading.source, .relatedProvision, "四项起诉条件。"⟩,
       ⟨⟨⟨.pending "admin-filing-period-2026" "最高人民法院关于适用行政诉讼起诉期限若干问题的解释",
           "2026-05-01", 1, "1"⟩,
           "公民、法人或者其他组织提起诉讼，符合行政诉讼法第四十九条规定的起诉条件，且未超过法定起诉期限的，人民法院应当依法立案。"⟩,
         .authoritativeInterpretation, "另核法定期间。"⟩]
     conclusion := "四项均满足、合限且其余法定条件具备时应登记。"
     scopeNote := "判断正面依据，不能据否定直接拒收。"
     externalFacts := ["逐要件事实、最终合限判断和包括复议程序在内的其余条件。"] },
   fun f timely other => (conditions.expected f).and (timely.and other)⟩

theorem registration_iff (f : Requirement → FactStatus) (t p : FactStatus) :
    register.expected f t p = .established ↔
      (∀ x, f x = .established) ∧ t = .established ∧ p = .established := by
  simp only [register, FactStatus.and_eq_established_iff, all_required]

/-- 第51条第三款。分别问是否须指导释明并一次告知，以及是否仍欠该组手续。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 51, "3"⟩,
       "起诉状内容欠缺或者有其他错误的，应当给予指导和释明，并一次性告知当事人需要补正的内容。不得未经指导和释明即以起诉不符合条件为由不接收起诉状。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释",
           "2018-02-08", 55, "2"⟩,
           "起诉状内容或者材料欠缺的，人民法院应当给予指导和释明，并一次性全面告知当事人需要补正的内容、补充的材料及期限。"⟩,
       .authoritativeInterpretation, "材料欠缺也须处理，告知须覆盖期限。"⟩]
     conclusion := "内容或材料欠缺、其他错误均触发手续，单有指导不能替代一次性全面告知。"
     scopeNote := "仅查补正告知，不判定补正结果。"
     externalFacts := ["欠缺、其他错误、已指导释明、已一次全面告知。"] },
   fun missing error guided told =>
     let duty := missing.or error
     (duty, duty.and (guided.and told).not)⟩

theorem guidance_alone (e : FactStatus) :
    (correction.expected .established e .established .negated).2 = .established ∧
    (correction.expected .established e .established .undetermined).2 = .undetermined ∧
    (correction.expected .established e .established .established).2 = .negated := by
  cases e <;> decide

/-- 本轮当场不能判断时，原收状或按期补正收件后，依法已完整经过的日数。
    补正待办、未按期补正或是否适用补正起算未明，均不给出替代日数。 -/
@[legal_model] structure Clock where
  needsCorrection : FactStatus
  /-- 仅在要求补正时读取。 -/
  timelyCure : FactStatus
  /-- 未转入补正时的计日快照，转入后不再更新。 -/
  originalDays : Option Nat
  correctedDays : Option Nat

@[legal_model] def sevenElapsed : LegalModel (Clock → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 51, "2"⟩,
       "对当场不能判定是否符合本法规定的起诉条件的，应当接收起诉状，出具注明收到日期的书面凭证，并在七日内决定是否立案。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "registration-spc-2015" "最高人民法院关于人民法院登记立案若干问题的规定",
           "2015-05-01", 7, "2"⟩,
           "当事人在指定期限内补正的，人民法院决定是否立案的期间，自收到补正材料之日起计算。"⟩,
       .companionNorm, "按期补正的期间重算。"⟩]
     conclusion := "七日内含第七日，满七个计入日才到审查期末。按期补正从收到补正材料算。"
     scopeNote := "只查期间是否已满，不把第七日进行中当作已经届满。"
     externalFacts := ["本轮是否要求补正、要求后是否按期补正与两起点各自经过的完整计入日数。"] },
   fun c =>
     let days := match c.needsCorrection with
       | .negated => c.originalDays
       | .established => if c.timelyCure = .established then c.correctedDays else none
       | .undetermined => none
     match days with
     | none => .undetermined
     | some n => .ofBool (decide (7 ≤ n))⟩

/-- 当场不能判定的案件。前项是收状、出具注明收件日期凭证是否均完成，后项是先予立案义务。 -/
@[legal_model] def deferred :
    LegalModel (Clock → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := sevenElapsed.reading.source
     methods := [.systematic]
     supporting := [⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释",
           "2018-02-08", 53, "2"⟩,
           "当场不能判断是否符合起诉条件的，应当在接收起诉状后七日内决定是否立案；七日内仍不能作出判断的，应当先予立案。"⟩,
       .authoritativeInterpretation, "届满仍不能判断必须先予立案。"⟩]
     conclusion := "收状出证和期满后先予立案分开核验，漏发凭证不延长期间。"
     scopeNote := "仍不能判断是法院审查状态，区别于外部不知法院判断。未收状不推算期间。"
     externalFacts := ["已收状、出具注明日期凭证、期满仍不能判断。"] },
   fun clock received dated unresolved =>
     (received.and dated, if received = .established then
       (sevenElapsed.expected clock).and unresolved else .undetermined)⟩

theorem initial_days (c : Clock) (n : Nat) :
    sevenElapsed.expected {c with needsCorrection := .negated, originalDays := some n} =
      if n > 6 then .established else .negated := by
  by_cases h : 7 ≤ n
  · simp [sevenElapsed, h, show n > 6 by omega, FactStatus.ofBool]
  · simp [sevenElapsed, h, show ¬ n > 6 by omega, FactStatus.ofBool]

theorem correction_restarts (days : Option Nat) (n : Nat) (dated : FactStatus) :
    (deferred.expected ⟨.established,.established,days,some n⟩ .established dated .established).2 =
      if n > 6 then .established else .negated := by
  by_cases h : 7 ≤ n
  · simp [deferred, sevenElapsed, h, show n > 6 by omega, FactStatus.ofBool, FactStatus.and]
  · simp [deferred, sevenElapsed, h, show ¬ n > 6 by omega, FactStatus.ofBool, FactStatus.and]

theorem no_fallback (n : Option Nat) (c : FactStatus) :
    sevenElapsed.expected ⟨.established,c,n,none⟩ = .undetermined ∧
    sevenElapsed.expected ⟨.negated,c,none,n⟩ = .undetermined ∧
    sevenElapsed.expected ⟨.undetermined,c,n,n⟩ = .undetermined ∧
    sevenElapsed.expected ⟨.established,.negated,n,n⟩ = .undetermined := by
  cases c <;> exact ⟨rfl,rfl,rfl,rfl⟩

example :
    let a := deferred.expected ⟨.established,.established,some 8,some 6⟩
    let b := deferred.expected ⟨.established,.established,some 9,some 7⟩
    a .established .negated .established = (.negated,.negated) ∧
    b .established .negated .established = (.negated,.established) ∧
    b .established .negated .undetermined = (.negated,.undetermined) := by decide

/-- 第51条第四款列举的是投诉事由。 -/
@[legal_model, legal_non_action] inductive Grievance where
  | refusal | receiptMissing | noticeIncomplete
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Grievance) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 51, "4"⟩,
       "不接收起诉状、接收起诉状后不出具书面凭证，以及不一次性告知当事人需要补正的起诉状内容"⟩
     methods := [.literal]
     conclusion := "三种程序瑕疵可分别成立。"
     scopeNote := "只列本款投诉事由。" },
   [.refusal, .receiptMissing, .noticeIncomplete]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [("不接收起诉状", [.refusal]), ("接收起诉状后不出具书面凭证", [.receiptMissing]),
                ("不一次性告知当事人需要补正的起诉状内容", [.noticeIncomplete])] }

@[legal_model] def complaint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 51, "4"⟩,
       "对于不接收起诉状、接收起诉状后不出具书面凭证，以及不一次性告知当事人需要补正的起诉状内容的，当事人可以向上级人民法院投诉，上级人民法院应当责令改正，并对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     supporting := [⟨grounds.reading.source, .relatedProvision, "任一事由即可。"⟩]
     conclusion := "拒收、收状未出书面凭证或应一次告知而未告知，均可向上级法院投诉。"
     scopeNote := "凭证是否注明日期与完全未出具不同。仅核当事人投诉，不评价处分。"
     externalFacts := ["收状或拒收、收状后是否出具书面凭证、本应一次告知却未做到。"] },
   fun accepted written missed =>
     grounds.expected.foldr (fun g rest =>
       let hit := match g with
         | .refusal => accepted.not
         | .receiptMissing => accepted.and written.not
         | .noticeIncomplete => missed
       hit.or rest) .negated⟩

theorem without_receipt (missed : FactStatus) :
    complaint.expected .established .negated missed = .established ∧
    complaint.expected .established .established missed = missed := by
  cases missed <;> decide

/-- 第一项只核既未立案又无不予立案裁定。第二项核当事人向上一级起诉的依据，第三项核上一级法院承担立案审理或指定职责的条件。
    处理义务是否已到须另核，不能把收状瞬间的等待认定为不作为。 -/
@[legal_model] def superior :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", 52, "1"⟩,
       "人民法院既不立案，又不作出不予立案裁定的，当事人可以向上一级人民法院起诉。上一级人民法院认为符合起诉条件的，应当立案、审理，也可以指定其他下级人民法院立案、审理。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨sevenElapsed.reading.source, .relatedProvision, "另核是否仍在审查期。"⟩]
     conclusion := "应处理而两者皆无，当事人可向上一级起诉。上一级认定符合时应立案审理，也可指定其他下级法院办理。"
     scopeNote := "第三项在当事人已循此途径起诉的场景核对，不决定具体法院。相斥记录待核。"
     externalFacts := ["同一轮立案和不予立案裁定记录、应处理时点是否已到、上一级对条件的认定。"] },
   fun filed refusal due qualifies =>
     if filed = .established ∧ refusal = .established then (.undetermined, .undetermined, .undetermined)
     else
       let neither := filed.not.and refusal.not
       (neither, neither.and due, (neither.and due).and qualifies)⟩

theorem neither_iff (a b d q : FactStatus) :
    (superior.expected a b d q).1 = .established ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [superior, FactStatus.not, FactStatus.and]

theorem upper_duty (a b d q : FactStatus) :
    (superior.expected a b d q).2.2 = .established ↔
      ((a = .negated ∧ b = .negated) ∧ d = .established) ∧ q = .established := by
  cases a <;> cases b <;> simp [superior, FactStatus.not, FactStatus.and_eq_established_iff]

theorem incompatible_records (d q : FactStatus) :
    superior.expected .established .established d q = (.undetermined,.undetermined,.undetermined) := by rfl

/-- 即便已立案，收状却未给书面凭证仍可投诉。 -/
theorem complaint_without_silence (m d q : FactStatus) :
    complaint.expected .established .negated m = .established ∧
    (superior.expected .established .negated d q).2.1 = .negated := by
  exact ⟨(without_receipt m).1, rfl⟩

example (q : FactStatus) :
    (superior.expected .negated .negated .undetermined q).2.1 = .undetermined ∧
    (superior.expected .negated .negated .established q).2.1 = .established ∧
    (superior.expected .negated .established .established q).2.1 = .negated := by
  exact ⟨rfl,rfl,rfl⟩

-- 防止更换条号而计算不变，分别核对主引和解释所据条号。
example :
    [firstChoice.reading, reviewTime.reading, plaintiff.reading, respondent.reading,
      relief.reading, jurisdiction.reading, conditions.reading, shortCopies.reading,
      oral.reading, register.reading, correction.reading, sevenElapsed.reading,
      deferred.reading, grounds.reading, complaint.reading, superior.reading].map
      (fun r => r.source.provision.article) =
      [44,45,49,49,49,49,49,50,50,51,51,51,51,51,51,52] := by rfl

example :
    [firstChoice.reading, reviewTime.reading, register.reading, correction.reading,
      sevenElapsed.reading, deferred.reading].map
      (fun r => r.supporting.map (fun s => s.source.provision.article)) =
      [[44,56],[6,6],[49,1],[55],[7],[53]] := by rfl

end CnLaw.Semantics.AdministrativeLitigation.FilingReview
