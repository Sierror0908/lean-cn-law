import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.Reconsideration.ReconsiderationSummary

/-!
# 《中华人民共和国行政复议法》机构发送、被申请人答复举证及第三人例外

2023 年 9 月 1 日修订，2024 年 1 月 1 日施行。全国库行政法 S036。
按第 48 条、第 54 条第 1 款、第 88 条第 2 款分别审查书面答复与材料，
再判断第 70 条所定视为没有证据、依据的规则是否适用。
机构发送从受理起算。被申请人逾期判断以收件及答复期届满均已核实为前提。
-/

namespace CnLaw.Semantics.Administrative.Reconsideration.EvidenceDefault
open CnLaw CnLaw.Organization

/-- 取已核定并持续适用的程序。true 为简易程序，false 为普通程序。 -/
@[legal_model] def replyLimit : LegalModel (Bool → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2024-01-01"⟩ 48 "1"
        "被申请人应当自收到行政复议申请书副本或者行政复议申请笔录复印件之日起十日内，提出书面答复，并提交作出行政行为的证据、依据和其他有关材料。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 54 "1"
          "被申请人应当自收到行政复议申请书副本或者行政复议申请笔录复印件之日起五日内，提出书面答复，并提交作出行政行为的证据、依据和其他有关材料。",
          .relatedProvision, "简易程序适用五日。"⟩,
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 88 "2"
          "本法关于行政复议期间有关“三日”、“五日”、“七日”、“十日”的规定是指工作日，不含法定休假日。",
          .relatedProvision, "两种期限均按工作日计算。"⟩]
     conclusion := "起点均为被申请人收到相应文书，普通程序十个工作日，简易程序五个工作日。"
     scopeNote := "这里只取收件后的提交期限。机构发送另核，程序转换不在本模型范围内。"
     externalFacts := ["文书收讫、程序类别及工作日历。"] },
   fun summary => if summary then 5 else 10⟩

/-- 普通与简易程序适用各自的工作日限值。 -/
theorem limits : replyLimit.expected false = 10 ∧ replyLimit.expected true = 5 := by
  decide

/-- 一类材料的记录。filed 表示该类材料交齐，日数自收件起依法计算。
missing 表示期限届满后查明确未提交，unknown 包括是否已交齐尚待核查。 -/
@[legal_model, legal_non_action] inductive Record where
  | filed (workdays : Nat)
  | missing
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "期限届满未查到提交且经确认未提交的证据状态"] Record.missing
attribute [legal_auxiliary "提交记录的外核工作日数，不预判有无迟交"] Record.filed
attribute [legal_auxiliary "书面答复或材料提交情况尚未核定的证据状态"] Record.unknown

/-- 同一计日规则分别用于书面答复与作出行政行为的材料。 -/
@[legal_model] def onTime : LegalModel (Bool → Record → FactStatus) :=
  ⟨{ replyLimit.reading with
     conclusion := "期限内含最后一日。已证实未交或迟交为否，事实不明待核。"
     scopeNote := "只查在相应期限内有无提交该类文件，不裁断证明力。"
     externalFacts := ["书面答复或材料是否已提交、完成提交时依法计入的工作日数。"] },
   fun summary entry => match entry with
     | .filed d => .ofBool (decide (d ≤ replyLimit.expected summary))
     | .missing => .negated
     | .unknown => .undetermined⟩

theorem on_time_iff (s : Bool) (x : Record) :
    (onTime.expected s x = .established ↔ ∃ k, x = .filed k ∧ k ≤ (if s then 5 else 10)) ∧
    (onTime.expected s x = .negated ↔
      x = .missing ∨ ∃ k, x = .filed k ∧ (if s then 5 else 10) < k) ∧
    (onTime.expected s x = .undetermined ↔ x = .unknown) := by
  cases s <;> cases x <;> simp [onTime, replyLimit, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, FactStatus.ofBool_ne_undetermined]

/-- 一行对应一人。affected 专指行政行为涉及该第三人的合法权益。
provided 指该人提供了本条所指证据，是否属于该类证据存疑时保留未定。 -/
@[legal_model] structure Party where
  affected : FactStatus
  provided : FactStatus
  deriving DecidableEq, Repr

/-- 把同一人的两项事实相与，再在人员间取或。仅当人员范围已核全时才能从无人符合推出例外不成立。 -/
@[legal_model] def exceptionApplies : LegalModel (Bool → List Party → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2024-01-01"⟩ 70 "1"
        "但是行政行为涉及第三人合法权益，第三人提供证据的除外。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 16 "1"
         "申请人以外的同被申请行政复议的行政行为或者行政复议案件处理结果有利害关系的公民、法人或者其他组织，可以作为第三人申请参加行政复议，或者由行政复议机构通知其作为第三人参加行政复议。",
         .relatedProvision, "仅与案件处理结果有利害关系，不能自动证明行政行为涉及其合法权益。"⟩]
     conclusion := "须由行政行为涉及其合法权益的第三人提供证据。将两次提及的第三人理解为同一人。"
     scopeNote := "只判断第七十条但书条件。申请参加或通知参加本身不能代替提供证据。"
     assumptions := ["逐人列出。人员范围已核全时输入 true，否则即使列表为空也保留未定。"]
     externalFacts := ["行政行为对各人合法权益的影响、各人提供证据的事实。"] },
   fun complete parties =>
     let known := FactStatus.any (parties.map fun p => p.affected.and p.provided)
     if complete then known else known.or .undetermined⟩

theorem exception_iff (complete : Bool) (ps : List Party) :
    (exceptionApplies.expected complete ps = .established ↔
      ∃ p ∈ ps, p.affected = .established ∧ p.provided = .established) ∧
    (exceptionApplies.expected complete ps = .negated ↔
      complete = true ∧ ∀ p ∈ ps, p.affected = .negated ∨ p.provided = .negated) := by
  cases complete <;> simp [exceptionApplies, FactStatus.any_eq_established_iff,
    FactStatus.any_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] structure Assessment where
  answerOnTime : FactStatus
  materialsOnTime : FactStatus
  respondentDefault : FactStatus
  thirdPartyException : FactStatus
  deemedWithoutEvidenceOrBasis : FactStatus
  deriving DecidableEq, Repr

/-- 按第 48、54 条两项提交义务均应按期完成的读法审查第 70 条。 -/
@[legal_model] def assess :
    LegalModel (Bool → Record → Record → Bool → List Party → Assessment) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2024-01-01"⟩ 70 "1"
        "被申请人不按照本法第四十八条、第五十四条的规定提出书面答复、提交作出行政行为的证据、依据和其他有关材料的，视为该行政行为没有证据、依据，行政复议机关决定撤销、部分撤销该行政行为，确认该行政行为违法、无效或者决定被申请人在一定期限内履行，但是行政行为涉及第三人合法权益，第三人提供证据的除外。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨replyLimit.reading.source, .relatedProvision, "普通程序答复和举证须在共同期限内完成。"⟩,
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 54 "1"
         "被申请人应当自收到行政复议申请书副本或者行政复议申请笔录复印件之日起五日内，提出书面答复，并提交作出行政行为的证据、依据和其他有关材料。",
         .relatedProvision, "简易程序也用“并”连接两项提交义务。"⟩]
     conclusion := "依两条的并列要求，任一项未按期完成即未按规定提交。但书阻断拟制，不改变被申请人的履行记录。"
     scopeNote := "仅核期限与拟制。不能据此选定撤销等具体决定，亦不推断人员处分或行政行为最终是否合法。"
     externalFacts := ["两类文件分开核实，第三人按人核实，未查明的事实保留待核。"] },
   fun s answer materials complete parties =>
     let a := onTime.expected s answer
     let m := onTime.expected s materials
     let late := (a.and m).not
     let excepted := exceptionApplies.expected complete parties
     ⟨a, m, late, excepted, late.and excepted.not⟩⟩

/-- 四个中间结果和最终拟制分别刻画。前两项的日数与第三人条件见 on_time_iff 和 exception_iff。 -/
theorem assessment_iff (s : Bool) (a m : Record) (complete : Bool) (ps : List Party) :
    let result := assess.expected s a m complete ps
    let missed := (a = .missing ∨ ∃ k, a = .filed k ∧ (if s then 5 else 10) < k) ∨
      (m = .missing ∨ ∃ k, m = .filed k ∧ (if s then 5 else 10) < k)
    let met := (∃ k, a = .filed k ∧ k ≤ (if s then 5 else 10)) ∧
      (∃ k, m = .filed k ∧ k ≤ (if s then 5 else 10))
    let supported := ∃ p ∈ ps, p.affected = .established ∧ p.provided = .established
    let excluded := complete = true ∧ ∀ p ∈ ps, p.affected = .negated ∨ p.provided = .negated
    result.answerOnTime = onTime.expected s a ∧
    result.materialsOnTime = onTime.expected s m ∧
    (result.respondentDefault = .established ↔ missed) ∧
    (result.respondentDefault = .negated ↔ met) ∧
    (result.thirdPartyException = .established ↔ supported) ∧
    (result.thirdPartyException = .negated ↔ excluded) ∧
    (result.deemedWithoutEvidenceOrBasis = .established ↔ missed ∧ excluded) ∧
    (result.deemedWithoutEvidenceOrBasis = .negated ↔ met ∨ supported) := by
  simp only [assess, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    (on_time_iff s a).1, (on_time_iff s a).2.1, (on_time_iff s m).1,
    (on_time_iff s m).2.1, (exception_iff complete ps).1, (exception_iff complete ps).2, and_self]

/-- 同一份第五日答复、第六日材料，换程序会改变结果。第三人提供证据只改变拟制。 -/
theorem sixth_day_materials :
    assess.expected false (.filed 5) (.filed 6) true [] =
      ⟨.established, .established, .negated, .negated, .negated⟩ ∧
    assess.expected true (.filed 5) (.filed 6) true [] =
      ⟨.established, .negated, .established, .negated, .established⟩ ∧
    assess.expected true (.filed 5) (.filed 6) true [⟨.established, .established⟩] =
      ⟨.established, .negated, .established, .established, .negated⟩ := by decide

/-- 甲受影响却没提交，乙提交但其合法权益不受该行为影响，不满足同一人要件。 -/
theorem different_people_do_not_combine :
    (assess.expected false (.filed 10) (.filed 11) true
      [⟨.established, .negated⟩, ⟨.negated, .established⟩]).deemedWithoutEvidenceOrBasis =
      .established ∧
    (assess.expected false (.filed 10) (.filed 11) true
      [⟨.established, .undetermined⟩, ⟨.negated, .established⟩]).deemedWithoutEvidenceOrBasis =
      .undetermined := by decide

/-- 未查全名单时，缺少已确认的正例只能待核。已有同一人符合则无需等待其余人。 -/
theorem incomplete_file :
    (assess.expected true .missing .missing false []).deemedWithoutEvidenceOrBasis =
      .undetermined ∧
    (assess.expected true .missing .missing false
      [⟨.established, .established⟩]).deemedWithoutEvidenceOrBasis = .negated := by decide

/-- 机构的发送记录。sent 从受理起计，既不记录在途天数，也不证明被申请人已经收到。
unsent 表示截至发送期届满时查明尚未发送，unknown 表示是否按期发送待核。 -/
@[legal_model, legal_non_action] inductive Dispatch where
  | sent (workdaysFromAcceptance : Nat)
  | unsent
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "自受理起至发送时依法计入的工作日数"] Dispatch.sent
attribute [legal_auxiliary "发送期限届满时经核实尚未发送的记录"] Dispatch.unsent
attribute [legal_auxiliary "尚不能确定有无按期发送的证据状态"] Dispatch.unknown

@[legal_model] def dispatchOnTime : LegalModel (Bool → Dispatch → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2024-01-01"⟩ 48 "1"
        "行政复议机构应当自行政复议申请受理之日起七日内，将行政复议申请书副本或者行政复议申请笔录复印件发送被申请人。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 54 "1"
         "适用简易程序审理的行政复议案件，行政复议机构应当自受理行政复议申请之日起三日内，将行政复议申请书副本或者行政复议申请笔录复印件发送被申请人。",
         .relatedProvision, "持续简易程序使用三日，仍从受理起算。"⟩,
       ⟨.inEdition ⟨"cn_04_036", "2024-01-01"⟩ 88 "2"
         "本法关于行政复议期间有关“三日”、“五日”、“七日”、“十日”的规定是指工作日，不含法定休假日。",
         .relatedProvision, "三日、七日均用工作日。"⟩]
     conclusion := "以发送作为履行节点。普通程序七个工作日内发送，简易程序三个工作日内发送，均含末日。"
     scopeNote := "限已受理且程序未转换的案件。只查发送时间，不判断送达效力。"
     externalFacts := ["程序类别、受理和发送记录、核定的工作日数。"] },
   fun summary entry => match entry with
     | .sent d => .ofBool (decide (d ≤ if summary then 3 else 7))
     | .unsent => .negated
     | .unknown => .undetermined⟩

theorem dispatch_iff (s : Bool) (entry : Dispatch) :
    (dispatchOnTime.expected s entry = .established ↔
      ∃ k, entry = .sent k ∧ k ≤ (if s then 3 else 7)) ∧
    (dispatchOnTime.expected s entry = .negated ↔
      entry = .unsent ∨ ∃ k, entry = .sent k ∧ (if s then 3 else 7) < k) ∧
    (dispatchOnTime.expected s entry = .undetermined ↔ entry = .unknown) := by
  cases s <;> cases entry <;> simp [dispatchOnTime, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, FactStatus.ofBool_ne_undetermined]

/-- 机构按期发送与被申请人按期提交分列。 -/
@[legal_model] structure Timeline where
  dispatchedOnTime : FactStatus
  respondent : Assessment
  deriving DecidableEq, Repr

/-- some (a, m) 仅供已核收件且答复期已满的记录。none 表示收件起算或期限届满
尚未核实，保留两项提交的待核状态。第三人是否提供证据仍可独立判断。 -/
@[legal_model] def reviewTimeline :
    LegalModel (Bool → Dispatch → Option (Record × Record) → Bool → List Party → Timeline) :=
  ⟨{ assess.reading with
     supporting := ⟨dispatchOnTime.reading.source, .relatedProvision,
        "机构受理起算和被申请人收件起算分别核定。"⟩ :: assess.reading.supporting
     conclusion := "第七十条以被申请人未按规定提交为条件。机构迟发或发送待核本身不能认定被申请人迟交。"
     scopeNote := "程序全程不变。收件起点或届满待核时，不认定被申请人未按期提交。"
     externalFacts := ["受理后发送记录、收件及答复期届满、两类提交记录及逐人核实的第三人证据。"] },
   fun s entry filings complete ps =>
     let (a, m) := filings.getD (.unknown, .unknown)
     ⟨dispatchOnTime.expected s entry, assess.expected s a m complete ps⟩⟩

/-- 发送与提交可独立查证。同一程序及各自的证据确定后，另一端的记录不进入本端判断。 -/
theorem separate_clocks (s : Bool) (entry : Dispatch) (filings : Option (Record × Record))
    (complete : Bool) (ps : List Party) :
    (reviewTimeline.expected s entry filings complete ps).dispatchedOnTime =
      dispatchOnTime.expected s entry ∧
    (reviewTimeline.expected s entry filings complete ps).respondent =
      match filings with
      | some (a, m) => assess.expected s a m complete ps
      | none => assess.expected s .unknown .unknown complete ps := by
  cases filings <;> exact ⟨rfl, rfl⟩

/-- 即使已经查明发送逾期，也不能用受理日期代替收件日期来认定被申请人违期。 -/
theorem unverified_receipt (s : Bool) (entry : Dispatch) (complete : Bool) (ps : List Party) :
    let r := (reviewTimeline.expected s entry none complete ps).respondent
    r.answerOnTime = .undetermined ∧ r.materialsOnTime = .undetermined ∧
    r.respondentDefault = .undetermined ∧ r.deemedWithoutEvidenceOrBasis ≠ .established := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [reviewTimeline, assess, onTime, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 持续简易程序且三份记录齐全时，以答复、举证中较晚一项复核原简易程序专题。
前三项用工作日。决定期间 d 仍按该专题第六十二条的独立口径计。 -/
theorem summary_timely_iff (sent answer materials d : Nat) (complete : Bool) (ps : List Party) :
    let r := reviewTimeline.expected true (.sent sent)
      (some (.filed answer, .filed materials)) complete ps
    CnLaw.Semantics.ReconsiderationSummary.timely ⟨sent, max answer materials, d⟩ = true ↔
      r.dispatchedOnTime = .established ∧ r.respondent.respondentDefault = .negated ∧ d ≤ 30 := by
  simp [CnLaw.Semantics.ReconsiderationSummary.timely, reviewTimeline, dispatchOnTime,
    assess, onTime, replyLimit, FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff, Nat.max_le]

/-- 普通程序受理后第八个工作日才发送，被申请人收件后第十个工作日交齐。
反过来，即使发送及时，收件后第十一个工作日交材料仍然逾期。 -/
theorem opposite_delays :
    reviewTimeline.expected false (.sent 8) (some (.filed 10, .filed 10)) true [] =
      ⟨.negated, ⟨.established, .established, .negated, .negated, .negated⟩⟩ ∧
    reviewTimeline.expected false (.sent 7) (some (.filed 10, .filed 11)) true [] =
      ⟨.established, ⟨.established, .negated, .established, .negated, .established⟩⟩ := by
  decide

/-! ## 两个起算事件、两项提交义务与第七十条的原文词项

条文对照使用各模型已有的法源。第七十条列出的几种复议决定只保留其原文范围，
并不从期限与第三人事实推导应当作出哪一种决定。 -/

open CnLaw.LegalModel

@[legal_model, legal_non_action] inductive TimelineClause where
  | office | acceptance | sendPeriod (days : Nat) | applicationCopy | recordCopy | addressee
  | respondent | receipt | replyPeriod (days : Nat) | writtenReply | evidence | grounds | materials
  | noncompliance | deemedAbsence | revocation | partialRevocation | illegality | invalidity
  | performanceOrder | affectedInterests | thirdPartyEvidence
  deriving DecidableEq, Repr

@[legal_model] def dispatchClauses : LegalModel (List TimelineClause) :=
  ⟨dispatchOnTime.reading,
   [.office, .acceptance, .sendPeriod 7, .applicationCopy, .recordCopy, .addressee]⟩

@[legal_model] def dispatchTerms : EnumerationMapping dispatchClauses :=
  dispatchClauses.mapAtoms
    [("行政复议机构应当", .office), ("自行政复议申请受理之日起", .acceptance), ("七日内", .sendPeriod 7),
     ("将行政复议申请书副本", .applicationCopy), ("或者行政复议申请笔录复印件", .recordCopy),
     ("发送被申请人", .addressee)]

@[legal_model] def replyClauses : LegalModel (List TimelineClause) :=
  ⟨replyLimit.reading,
   [.respondent, .receipt, .applicationCopy, .recordCopy, .replyPeriod 10,
    .writtenReply, .evidence, .grounds, .materials]⟩

@[legal_model] def replyTerms : EnumerationMapping replyClauses :=
  replyClauses.mapAtoms
    [("被申请人应当", .respondent), ("自收到", .receipt), ("行政复议申请书副本", .applicationCopy),
     ("或者行政复议申请笔录复印件", .recordCopy), ("之日起十日内", .replyPeriod 10),
     ("提出书面答复", .writtenReply), ("并提交作出行政行为的证据", .evidence),
     ("依据", .grounds), ("和其他有关材料", .materials)]

@[legal_model] def exceptionClauses : LegalModel (List TimelineClause) :=
  ⟨exceptionApplies.reading, [.affectedInterests, .thirdPartyEvidence]⟩

@[legal_model] def exceptionTerms : EnumerationMapping exceptionClauses :=
  exceptionClauses.mapAtoms
    [("但是行政行为涉及第三人合法权益", .affectedInterests), ("第三人提供证据的除外", .thirdPartyEvidence)]

@[legal_model] def defaultClauses : LegalModel (List TimelineClause) :=
  ⟨{ assess.reading with
     scopeNote := "以违期条件、拟制、决定范围、例外分列原文。决定类型仅作定位，不作个案选择。" },
   [.noncompliance, .writtenReply, .evidence, .grounds, .materials, .deemedAbsence,
    .revocation, .partialRevocation, .illegality, .invalidity, .performanceOrder,
    .affectedInterests, .thirdPartyEvidence]⟩

@[legal_model] def defaultTerms : EnumerationMapping defaultClauses :=
  defaultClauses.mapAtoms
    [("被申请人不按照本法第四十八条、第五十四条的规定", .noncompliance),
     ("提出书面答复", .writtenReply), ("提交作出行政行为的证据", .evidence),
     ("依据", .grounds), ("和其他有关材料的", .materials),
     ("视为该行政行为没有证据、依据", .deemedAbsence),
     ("行政复议机关决定撤销", .revocation), ("部分撤销该行政行为", .partialRevocation),
     ("确认该行政行为违法", .illegality), ("无效", .invalidity),
     ("或者决定被申请人在一定期限内履行", .performanceOrder),
     ("但是行政行为涉及第三人合法权益", .affectedInterests), ("第三人提供证据的除外", .thirdPartyEvidence)]

end CnLaw.Semantics.Administrative.Reconsideration.EvidenceDefault
