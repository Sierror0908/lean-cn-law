import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.VotingThreshold

/-!
# 《中华人民共和国国家赔偿法》决定、救济与赔偿委员会
2012年修正，2013-01-01施行。第13、14、23至25、29条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c51fa794e71343f2b1ff9f42502df99a.html

先核决定与通知，再分别检查届满和已有决定两条路径，最后核人数与票数。
每次只核适格主体的一段程序。经过日数为从指定事件至所查行为的日历日差，
同日为零，逆序、缺证传 none。按对应日、无对应日取月末，暂不计顺延。
输出只回答本段条件，不能推断案件应否赔偿、是否最终失权。
-/

namespace CnLaw.Semantics.StateCompensationProcedure
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.VotingThreshold

/-- 已经过的日数与所查期间长度。缺证不推定逾期。 -/
@[legal_model] def withinDays (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (decide (n ≤ limit))

/-- 从本段起算日求日历月跨度，不能把一个月固定作三十天。 -/
@[legal_model] def monthSpan (months : Nat) (start : Option Ymd) : Option Nat := do
  let d ← start
  let last ← d.addMonthsClamped? months
  return last.toOrdinal - d.toOrdinal

@[legal_model] def withinMonths (months : Nat) (start : Option Ymd)
    (elapsed : Option Nat) : FactStatus :=
  match monthSpan months start with
  | none => .undetermined
  | some limit => withinDays limit elapsed

/-! ## 赔偿义务机关收到申请至决定，作出决定至送达或通知 -/

@[legal_model] def adminDecision : LegalModel (Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 13 "1"
        "赔偿义务机关应当自收到申请之日起两个月内，作出是否赔偿的决定"
     methods := [.literal]
     conclusion := "收到申请后两个月内作出决定，末日计入。"
     scopeNote := "行政赔偿决定期限，不判断听取意见与协商。"
     externalFacts := ["收到申请日及至作出决定的日差。"] },
   withinMonths 2⟩

@[legal_model] def adminAward : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 13 "2"
        "赔偿义务机关决定赔偿的，应当制作赔偿决定书，并自作出决定之日起十日内送达赔偿请求人。"
     methods := [.literal]
     conclusion := "制作决定书且从决定日起十日内送达。"
     scopeNote := "行政决定赔偿，所查送达对象为赔偿请求人。"
     externalFacts := ["制书事实及从决定至送达的日差。"] },
   fun written days => written.and (withinDays 10 days)⟩

@[legal_model] def adminRefusal : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 13 "3"
        "赔偿义务机关决定不予赔偿的，应当自作出决定之日起十日内书面通知赔偿请求人，并说明不予赔偿的理由。"
     methods := [.literal]
     conclusion := "书面通知须在决定后十日内，另须说明理由。"
     scopeNote := "行政不予赔偿，不推定通知日就是决定日。"
     externalFacts := ["书面形式、理由说明、决定至通知请求人的日差。"] },
   fun written reasons days => (written.and reasons).and (withinDays 10 days)⟩

@[legal_model] def criminalDecision : LegalModel (Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 23 "1"
        "赔偿义务机关应当自收到申请之日起两个月内，作出是否赔偿的决定"
     methods := [.literal]
     conclusion := "收到申请后两个月内作出决定，末日计入。"
     scopeNote := "刑事赔偿决定期限，不判断听取意见与协商。"
     externalFacts := ["收到申请日及至作出决定的日差。"] },
   withinMonths 2⟩

@[legal_model] def criminalAward : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 23 "2"
        "赔偿义务机关决定赔偿的，应当制作赔偿决定书，并自作出决定之日起十日内送达赔偿请求人。"
     methods := [.literal]
     conclusion := "制作决定书且从决定日起十日内送达。"
     scopeNote := "刑事决定赔偿，所查送达对象为赔偿请求人。"
     externalFacts := ["制书事实及从决定至送达的日差。"] },
   fun written days => written.and (withinDays 10 days)⟩

@[legal_model] def criminalRefusal : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 23 "3"
        "赔偿义务机关决定不予赔偿的，应当自作出决定之日起十日内书面通知赔偿请求人，并说明不予赔偿的理由。"
     methods := [.literal]
     conclusion := "书面通知须在决定后十日内，另须说明理由。"
     scopeNote := "刑事不予赔偿，不推定通知日就是决定日。"
     externalFacts := ["书面形式、理由说明、决定至通知请求人的日差。"] },
   fun written reasons days => (written.and reasons).and (withinDays 10 days)⟩

@[legal_model] def reviewDecision : LegalModel (Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 25 "1"
        "复议机关应当自收到申请之日起两个月内作出决定。"
     methods := [.literal]
     conclusion := "复议机关收件另起两个月。"
     scopeNote := "只核刑事赔偿复议决定的时间。"
     externalFacts := ["复议机关收到复议申请日及至作出复议决定的日差。"] },
   withinMonths 2⟩

/-- 末日前一日、末日及次日，适用于本专题的日数与日历月换算结果。 -/
theorem last_day (n : Nat) :
    withinDays n (some (n - 1)) = .established ∧
    withinDays n (some n) = .established ∧
    withinDays n (some (n + 1)) = .negated ∧ withinDays n none = .undetermined := by
  simp [withinDays, Nat.not_succ_le_self, FactStatus.ofBool]

theorem decision_limits (start : Option Ymd) (n : Nat) (h : monthSpan 2 start = some n) :
    adminDecision.expected start (some (n - 1)) = .established ∧
    criminalDecision.expected start (some n) = .established ∧
    reviewDecision.expected start (some (n + 1)) = .negated := by
  simp [adminDecision, criminalDecision, reviewDecision, withinMonths, h, withinDays,
    Nat.not_succ_le_self, FactStatus.ofBool]

theorem missing_calendar (m : Nat) (d : Ymd) (days : Option Nat) (h : d.valid = false) :
    withinMonths m (some d) days = .undetermined ∧
    withinMonths m none days = .undetermined ∧ withinMonths m (some d) none = .undetermined := by
  simp [withinMonths, monthSpan, Ymd.addMonthsClamped?, h]

/-- 缺经过日数时期间未定，日历跨度缺失恰因缺日期或日期无效。 -/
theorem month_missing (m : Nat) (d : Option Ymd) :
    withinMonths m d none = .undetermined ∧
    (monthSpan m d = none ↔ ∀ start, d = some start → start.valid = false) := by
  constructor
  · unfold withinMonths
    cases monthSpan m d <;> rfl
  · cases d with
    | none => simp [monthSpan]
    | some start =>
      cases h : start.valid <;> simp [monthSpan, Ymd.addMonthsClamped?, h]

theorem refusal_requirements (w r : FactStatus) (n : Nat) :
    (adminRefusal.expected w r (some n) = .established ↔
      w = .established ∧ r = .established ∧ n ≤ 10) ∧
    criminalRefusal.expected w r (some n) = adminRefusal.expected w r (some n) := by
  by_cases h : n ≤ 10 <;> cases w <;> cases r <;>
    simp [adminRefusal, criminalRefusal, withinDays, h, FactStatus.ofBool, FactStatus.and]

theorem notice_edges (r : FactStatus) :
    adminAward.expected .established (some 9) = .established ∧
    criminalAward.expected .established (some 10) = .established ∧
    adminRefusal.expected .established r (some 11) = .negated ∧
    criminalRefusal.expected .established r (some 10) = r ∧
    adminAward.expected .established none = .undetermined := by
  cases r <;> decide

/-! ## 逾期未决定。起算事件为决定期届满，输入仍从该机关收件日计 -/

/-- 未按期决定须另核，迟作决定不抹去逾期事实。到期日当天尚不能认定逾期。 -/
@[legal_model] def afterExpiry (window : Option Ymd → Option Nat → FactStatus)
    (noTimelyDecision : FactStatus) (received : Option Ymd) (filed : Option Nat) : FactStatus :=
  match received, monthSpan 2 received, filed with
  | some d, some span, some n =>
    if span < n then noTimelyDecision.and (window (d.addMonthsClamped? 2) (some (n - span)))
    else .negated
  | _, _, _ => .undetermined

@[legal_model] def adminSilence :
    LegalModel (FactStatus → Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 14 "1"
        "赔偿义务机关在规定期限内未作出是否赔偿的决定，赔偿请求人可以自期限届满之日起三个月内，向人民法院提起诉讼。"
     methods := [.literal, .systematic]
     supporting := [⟨adminDecision.reading.source, .relatedProvision, "届满日由第十三条确定。"⟩]
     conclusion := "从决定期届满日另算三个月，分别处理两段月末。"
     scopeNote := "先行请求后的单独行政赔偿诉讼。"
     externalFacts := ["未按期决定、收到赔偿申请日及至起诉的日差。"] },
   afterExpiry (withinMonths 3)⟩

@[legal_model] def criminalSilence :
    LegalModel (FactStatus → Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 24 "1"
        "赔偿义务机关在规定期限内未作出是否赔偿的决定，赔偿请求人可以自期限届满之日起三十日内向赔偿义务机关的上一级机关申请复议。"
     methods := [.literal, .systematic]
     supporting := [⟨criminalDecision.reading.source, .relatedProvision, "按第二十三条确定届满日。"⟩]
     conclusion := "逾期后另算三十日。"
     scopeNote := "只判时间与逾期事实，法院路径另分流。"
     externalFacts := ["未按期决定、收到赔偿申请日及至申请救济的日差。"] },
   afterExpiry (fun _ => withinDays 30)⟩

/-! ## 已有赔偿或不予赔偿决定。只对赔偿决定要求有法定异议 -/

@[legal_model, legal_non_action] inductive Dispute where
  | method | item | amount
  deriving DecidableEq, Repr

@[legal_model] def adminGrounds : LegalModel (List Dispute) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 14 "2"
        "赔偿请求人对赔偿的方式、项目、数额有异议的"
     methods := [.literal]
     conclusion := "三类异议任一即可。"
     scopeNote := "行政赔偿决定异议范围，不含不予赔偿分支。"
     externalFacts := ["各项异议是否提出。"] },
   [.method, .item, .amount]⟩

@[legal_model] def adminTerms : LegalModel.EnumerationMapping adminGrounds where
  entries := [("方式", [.method]), ("项目", [.item]), ("数额", [.amount])]

@[legal_model] def criminalGrounds : LegalModel (List Dispute) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 24 "2"
        "赔偿请求人对赔偿的方式、项目、数额有异议的"
     methods := [.literal]
     conclusion := "三类异议任一即可。"
     scopeNote := "刑事赔偿决定异议范围，不含不予赔偿分支。"
     externalFacts := ["各项异议是否提出。"] },
   [.method, .item, .amount]⟩

@[legal_model] def criminalTerms : LegalModel.EnumerationMapping criminalGrounds where
  entries := [("方式", [.method]), ("项目", [.item]), ("数额", [.amount])]

/-- 同一决定。拒赔时无须证明对具体赔偿内容有异议。 -/
@[legal_model] def contested (grounds : List Dispute) (refused : FactStatus)
    (objects : Dispute → FactStatus) : FactStatus :=
  refused.or (grounds.foldr (fun g rest => (objects g).or rest) .negated)

@[legal_model] def adminSuit :
    LegalModel (FactStatus → (Dispute → FactStatus) → Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 14 "2"
        "赔偿请求人对赔偿的方式、项目、数额有异议的，或者赔偿义务机关作出不予赔偿决定的，赔偿请求人可以自赔偿义务机关作出赔偿或者不予赔偿决定之日起三个月内，向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "拒赔或具备任一异议，从作出决定日起算三个月。"
     scopeNote := "单独起诉，未合并行政复议或行政诉讼。"
     externalFacts := ["是否拒赔、各项异议、决定日、决定至起诉日差。"] },
   fun refused objects made days =>
     (contested adminGrounds.expected refused objects).and (withinMonths 3 made days)⟩

@[legal_model] def criminalChallenge :
    LegalModel (FactStatus → (Dispute → FactStatus) → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 24 "2"
        "赔偿请求人对赔偿的方式、项目、数额有异议的，或者赔偿义务机关作出不予赔偿决定的，赔偿请求人可以自赔偿义务机关作出赔偿或者不予赔偿决定之日起三十日内，向赔偿义务机关的上一级机关申请复议。"
     methods := [.literal]
     conclusion := "拒赔或具备任一异议，通常期间为作出决定之日起三十日。"
     scopeNote := "只核通常路径的理由和期间，未依法告知另核。"
     externalFacts := ["是否拒赔、各项异议、决定至申请日差。"] },
   fun refused objects days =>
     (contested criminalGrounds.expected refused objects).and (withinDays 30 days)⟩

/-- 输入前两款任一路径核验结果与法院身份。依次为上一级机关复议、上一级法院赔偿委员会。 -/
@[legal_model] def destinations : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 24 "3"
        "赔偿义务机关是人民法院的，赔偿请求人可以依照本条规定向其上一级人民法院赔偿委员会申请作出赔偿决定。"
     methods := [.systematic]
     supporting := [⟨criminalSilence.reading.source, .relatedProvision, "未按期决定。"⟩,
       ⟨criminalChallenge.reading.source, .relatedProvision, "对已作决定申请救济。"⟩]
     conclusion := "法院作为赔偿义务机关时直接申请上一级法院赔偿委员会，其他机关走上级复议。"
     scopeNote := "仅在机关适格时核对通常去向，不判断具体上级机关是否存在。"
     externalFacts := ["所查路径条件、义务机关是否为法院。"] },
   fun eligible court => (eligible.and court.not, eligible.and court)⟩

/-- 两高刑事赔偿解释第四条。只核特别受理条款中的告知与期间。 -/
@[legal_model] def omittedAdvice :
    LegalModel (FactStatus → Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "criminal-compensation-2015-24"
          "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释",
          "2016-01-01", 4, "1"⟩,
        "赔偿义务机关未依法告知，赔偿请求人收到赔偿决定之日起两年内提出复议申请的，复议机关应当受理。"⟩
     methods := [.systematic]
     supporting := [⟨criminalChallenge.reading.source, .relatedProvision, "区别通常三十日。"⟩,
       ⟨⟨⟨.pending "criminal-compensation-2015-24"
          "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释",
          "2016-01-01", 4, "2"⟩, "人民法院赔偿委员会处理赔偿申请，适用前款规定。"⟩,
         .relatedProvision, "赔偿委员会处理申请亦适用。"⟩]
     conclusion := "未依法告知时，从收到赔偿决定算两年。"
     scopeNote := "限已核定适用解释第四条的申请，不把两年移用于单纯逾期未决定。"
     assumptions := ["两年按二十四个日历月计算。"]
     externalFacts := ["是否依法告知复议权与期限、收到赔偿决定日、收件至申请日差。"] },
   fun advised receipt days => advised.not.and (withinMonths 24 receipt days)⟩

/-- 复议机关所在地同级法院赔偿委员会。收到复议决定与复议期届满分别核验。 -/
@[legal_model] def afterReview :
    LegalModel ((FactStatus → Option Nat → FactStatus) ×
      (FactStatus → Option Ymd → Option Nat → FactStatus)) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 25 "2"
        "赔偿请求人不服复议决定的，可以在收到复议决定之日起三十日内向复议机关所在地的同级人民法院赔偿委员会申请作出赔偿决定；复议机关逾期不作决定的，赔偿请求人可以自期限届满之日起三十日内向复议机关所在地的同级人民法院赔偿委员会申请作出赔偿决定。"
     methods := [.literal, .systematic]
     supporting := [⟨reviewDecision.reading.source, .relatedProvision, "复议期限由第一款确定。"⟩]
     conclusion := "不服时按收到复议决定计算，逾期时按复议期届满计算，均三十日。"
     scopeNote := "复议后的两项独立审查，不指定迟作决定时何者优先。"
     externalFacts := ["第一项为不服及收到复议决定至申请日差，第二项为未按期决定、复议机关收件日及至申请日差。"] },
   (fun objects days => objects.and (withinDays 30 days),
    afterExpiry (fun _ => withinDays 30))⟩

theorem silence_window (d : Ymd) (span n : Nat) (h : monthSpan 2 (some d) = some span)
    (late : FactStatus) :
    (criminalSilence.expected late (some d) (some n) = .established ↔
      late = .established ∧ span < n ∧ n ≤ span + 30) ∧
    afterReview.expected.2 late (some d) (some n) =
      criminalSilence.expected late (some d) (some n) := by
  by_cases a : span < n <;> by_cases b : n - span ≤ 30 <;> cases late <;>
    simp [criminalSilence, afterReview, afterExpiry, h, a, b, withinDays, FactStatus.and,
      FactStatus.ofBool] <;> omega

/-- 两段期间分别计算。未按期决定时，末日从第一段届满日向后推三个月。 -/
theorem separate_months (d : Ymd) (a b n : Nat)
    (ha : monthSpan 2 (some d) = some a)
    (hb : monthSpan 3 (d.addMonthsClamped? 2) = some b) :
    adminSilence.expected .established (some d) (some n) = .established ↔
      a < n ∧ n ≤ a + b := by
  by_cases h : a < n <;> by_cases k : n - a ≤ b <;>
    simp [adminSilence, afterExpiry, ha, h, withinMonths, hb, withinDays, k,
      FactStatus.ofBool, FactStatus.and] <;> omega

theorem silence_missing (d : Option Ymd) (f : FactStatus) (n : Option Nat) :
    adminSilence.expected f d none = .undetermined ∧
    criminalSilence.expected f none n = .undetermined ∧
    afterReview.expected.2 f d none = .undetermined := by
  cases d <;> simp [adminSilence, criminalSilence, afterReview, afterExpiry] <;>
    split <;> rfl

theorem suit_deadline (d : Ymd) (n : Nat) (h : monthSpan 3 (some d) = some n)
    (o : Dispute → FactStatus) :
    adminSuit.expected .established o (some d) (some (n - 1)) = .established ∧
    adminSuit.expected .established o (some d) (some n) = .established ∧
    adminSuit.expected .established o (some d) (some (n + 1)) = .negated := by
  simp [adminSuit, contested, FactStatus.or, FactStatus.established_and, withinMonths, h,
    withinDays, Nat.not_succ_le_self, FactStatus.ofBool]

theorem challenge_iff (r : FactStatus) (o : Dispute → FactStatus) (n : Nat) :
    criminalChallenge.expected r o (some n) = .established ↔
      (r = .established ∨ o .method = .established ∨ o .item = .established ∨
        o .amount = .established) ∧ n ≤ 30 := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have conj (x y : FactStatus) : x.and y = .established ↔
      x = .established ∧ y = .established := by cases x <;> cases y <;> decide
  by_cases h : n ≤ 30 <;>
    simp [criminalChallenge, contested, criminalGrounds, withinDays, h, FactStatus.ofBool,
      conj, disj]

theorem court_fork (court : FactStatus) :
    destinations.expected .established court = (court.not, court) ∧
    destinations.expected .negated court = (.negated, .negated) ∧
    destinations.expected .established .undetermined = (.undetermined, .undetermined) := by
  cases court <;> decide

theorem review_receipt (objects : FactStatus) (n : Nat) :
    afterReview.expected.1 objects (some n) = .established ↔
      objects = .established ∧ n ≤ 30 := by
  by_cases h : n ≤ 30 <;> cases objects <;>
    simp [afterReview, withinDays, h, FactStatus.ofBool, FactStatus.and]

theorem advice_exception (d : Ymd) (n : Nat) (h : monthSpan 24 (some d) = some n)
    (long : 30 < n) (o : Dispute → FactStatus) :
    criminalChallenge.expected .established o (some n) = .negated ∧
    omittedAdvice.expected .negated (some d) (some (n - 1)) = .established ∧
    omittedAdvice.expected .negated (some d) (some n) = .established ∧
    omittedAdvice.expected .negated (some d) (some (n + 1)) = .negated ∧
    omittedAdvice.expected .undetermined (some d) (some n) = .undetermined := by
  simp [criminalChallenge, contested, omittedAdvice, withinMonths, h, withinDays,
    Nat.not_succ_le_self, Nat.not_le.mpr long, FactStatus.ofBool, FactStatus.or, FactStatus.not, FactStatus.and]

/-- 同一申请在届满次日被拒赔。届满后第三十一日申请，距决定恰好三十日。
只证明两项通常期间判断不同，不选定迟作决定时的最终救济期限。 -/
theorem late_refusal (d : Ymd) (span : Nat) (h : monthSpan 2 (some d) = some span)
    (o : Dispute → FactStatus) :
    criminalDecision.expected (some d) (some (span + 1)) = .negated ∧
    criminalSilence.expected .established (some d) (some (span + 31)) = .negated ∧
    criminalChallenge.expected .established o (some ((span + 31) - (span + 1))) =
      .established := by
  have sub : span + 31 - (span + 1) = 30 := by omega
  simp [criminalDecision, withinMonths, h, criminalSilence, afterExpiry, sub,
    criminalChallenge, contested, withinDays, Nat.not_succ_le_self, FactStatus.ofBool,
    FactStatus.and, FactStatus.or]

-- 12月31日收件，次年2月28日届满，另三个月到5月28日，并非5月31日。
example : adminSilence.expected .established (some ⟨2024,12,31⟩) (some 148) = .established ∧
    adminSilence.expected .established (some ⟨2024,12,31⟩) (some 149) = .negated := by decide

example : adminDecision.expected (some ⟨2024,2,30⟩) (some 1) = .undetermined ∧
    reviewDecision.expected (some ⟨2023,12,31⟩) (some 60) = .established ∧
    reviewDecision.expected (some ⟨2023,12,31⟩) (some 61) = .negated ∧
    criminalDecision.expected (some ⟨2025,1,1⟩) (some 60) = .negated := by decide

/-! ## 赔偿委员会的组成及最高人民法院的表决门槛 -/

/-- 所查法院已核定为中级以上，成员均为审判员。只判总人数。 -/
@[legal_model] def composition : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 29 "1"
        "由人民法院三名以上审判员组成，组成人员的人数应当为单数。"
     methods := [.literal]
     conclusion := "三名以上包含三人，另须为奇数。"
     scopeNote := "只判组成人数，不以出席人数代替。"
     externalFacts := ["审判员总人数。"] },
   fun total => match total with
     | none => .undetermined
     | some n => .ofBool (decide (3 ≤ n ∧ n % 2 = 1))⟩

/-- 仅核最高人民法院赔偿委员会普通案件的出席与通过条件。
不合人数、出席或票数矛盾、数据未核定时不输出通过与否。 -/
@[legal_model] def supremeVote :
    LegalModel (Option Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_025", "2013-01-01"⟩ 29 "2"
        "赔偿委员会作赔偿决定，实行少数服从多数的原则。"
     methods := [.systematic]
     supporting := [⟨composition.reading.source, .relatedProvision, "先核法定人数。"⟩,
       ⟨⟨⟨.pending "spc-compensation-rules-2014" "最高人民法院赔偿委员会工作规则",
          "2014-12-04", 3, "2"⟩, "赔偿委员会开会应有过半数的委员出席。"⟩,
         .companionNorm, "仅用于最高人民法院开会人数。"⟩,
       ⟨⟨⟨.pending "spc-compensation-rules-2014" "最高人民法院赔偿委员会工作规则",
          "2014-12-04", 7, "1"⟩, "赔偿委员会讨论的案件，必须获得全体委员半数以上同意方能通过。"⟩,
         .companionNorm, "分母为全体委员。"⟩]
     conclusion := "出席须严格过半，同意须达到全体半数。"
     scopeNote := "限最高人民法院，未判第八条提交审判委员会等程序。"
     externalFacts := ["全体委员数、出席委员数、同意票数。"] },
   fun total present yes =>
     match total, present, yes with
     | some t, some p, some y =>
       if composition.expected (some t) = .established ∧ p ≤ t ∧ y ≤ p ∧
           strictHalf.meets p t then .ofBool (atLeastHalf.meets y t)
       else .undetermined
     | _, _, _ => .undetermined⟩

theorem judges_iff (n : Nat) :
    composition.expected (some n) = .established ↔ 3 ≤ n ∧ n % 2 = 1 := by
  by_cases a : 3 ≤ n <;> by_cases b : n % 2 = 1 <;> simp [composition, a, b, FactStatus.ofBool]

theorem vote_iff (t p y : Nat) :
    supremeVote.expected (some t) (some p) (some y) = .established ↔
      3 ≤ t ∧ t % 2 = 1 ∧ p ≤ t ∧ y ≤ p ∧ t < 2 * y := by
  by_cases h : 3 ≤ t ∧ t % 2 = 1 ∧ p ≤ t ∧ y ≤ p ∧ t < 2*p
  · have a := (judges_iff t).mpr ⟨h.1, h.2.1⟩
    by_cases b : t ≤ 2*y <;>
      simp [supremeVote, strictHalf, atLeastHalf, RatioThreshold.meets, a, h.2.2.1,
        h.2.2.2.1, h.2.2.2.2, b, FactStatus.ofBool] <;> omega
  · have bad : ¬ (composition.expected (some t) = .established ∧ p ≤ t ∧ y ≤ p ∧
        strictHalf.meets p t) := by
      simp [judges_iff, strictHalf, RatioThreshold.meets]
      omega
    simp only [supremeVote, ite_eq_right bad]
    simp
    omega

theorem vote_missing (t p y : Option Nat) :
    composition.expected none = .undetermined ∧
    supremeVote.expected none p y = .undetermined ∧
    supremeVote.expected t none y = .undetermined ∧
    supremeVote.expected t p none = .undetermined := by
  cases t <;> cases p <;> simp [composition, supremeVote]

theorem majority_edges (k : Nat) :
    let vote := supremeVote.expected (some (2*k+3))
    vote (some (k+1)) (some (k+1)) = .undetermined ∧
    vote (some (k+2)) (some (k+1)) = .negated ∧
    vote (some (k+2)) (some (k+2)) = .established ∧
    vote (some (k+3)) (some (k+3)) = .established := by
  have a := (judges_iff (2*k+3)).mpr (by omega)
  simp [supremeVote, strictHalf, atLeastHalf, RatioThreshold.meets, a,
    show k+1 ≤ 2*k+3 by omega, show k+2 ≤ 2*k+3 by omega,
    show k+3 ≤ 2*k+3 by omega, show ¬ 2*k+3 < 2*(k+1) by omega,
    show 2*k+3 < 2*(k+2) by omega, show 2*k+3 < 2*(k+3) by omega,
    show ¬ 2*k+3 ≤ 2*(k+1) by omega, show 2*k+3 ≤ 2*(k+2) by omega,
    show 2*k+3 ≤ 2*(k+3) by omega, FactStatus.ofBool]

/-- 人数或票数自相矛盾不能归作表决未通过。 -/
theorem inconsistent_vote (t p y : Nat) (h : t < p ∨ p < y) :
    supremeVote.expected (some t) (some p) (some y) = .undetermined := by
  have bad : ¬ (composition.expected (some t) = .established ∧ p ≤ t ∧ y ≤ p ∧
      strictHalf.meets p t) := by omega
  simp only [supremeVote, ite_eq_right bad]

-- 同文的送达、拒赔通知不得串用条号。连同两条程序的救济依据逐款核对。
example :
    [adminDecision.reading.source, adminAward.reading.source, adminRefusal.reading.source,
     adminSilence.reading.source, adminGrounds.reading.source, adminSuit.reading.source,
     criminalDecision.reading.source, criminalAward.reading.source, criminalRefusal.reading.source,
     criminalSilence.reading.source, criminalGrounds.reading.source, criminalChallenge.reading.source,
     destinations.reading.source, reviewDecision.reading.source, afterReview.reading.source,
     composition.reading.source, supremeVote.reading.source].map
       (fun s => (s.provision.article, s.provision.paragraph)) =
    [(13,"1"), (13,"2"), (13,"3"), (14,"1"), (14,"2"), (14,"2"),
     (23,"1"), (23,"2"), (23,"3"), (24,"1"), (24,"2"), (24,"2"), (24,"3"),
     (25,"1"), (25,"2"), (29,"1"), (29,"2")] := by decide

example : adminAward.expected .established (some 10) = .established ∧
    adminAward.expected .established (some 11) = .negated ∧
    criminalAward.expected .established (some 11) = .negated ∧
    criminalAward.expected .negated (some 9) = .negated := by decide

-- 复议决定作出后第5日收到，第35日申请，收件至申请恰为30日。
example : afterReview.expected.1 .established (some (35 - 5)) = .established ∧
    afterReview.expected.1 .established (some (36 - 5)) = .negated ∧
    omittedAdvice.expected .negated (some ⟨2024,2,29⟩) (some 730) = .established ∧
    omittedAdvice.expected .negated (some ⟨2024,2,29⟩) (some 731) = .negated := by decide

-- 单有项目异议即可，异议未核时不能按无异议处理。
example : adminSuit.expected .negated (fun g => .ofBool (decide (g = .item)))
      (some ⟨2025,1,31⟩) (some 89) = .established ∧
    adminSuit.expected .negated (fun _ => .undetermined)
      (some ⟨2025,1,31⟩) (some 89) = .undetermined ∧
    adminSuit.expected .negated (fun _ => .negated)
      (some ⟨2025,1,31⟩) (some 89) = .negated := by decide

end CnLaw.Semantics.StateCompensationProcedure
