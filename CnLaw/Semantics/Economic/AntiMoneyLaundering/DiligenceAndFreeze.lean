import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反洗钱法》客户尽调与临时冻结
2024年修订，2025-01-01施行。第29、30、32、34条限金融机构。
第43至45条依次核对调查权限、拒绝事由、封存及冻结。各判断只回答所列要件。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_cfcc31edf0a64744bb5d7ff1307c0356.html
配套办法限2026-01-01起适用该办法的机构与业务。
https://www.shanghai.gov.cn/gwk/search/content/18143bfe9fd14a36b3bc422a2895d593
-/

namespace CnLaw.Semantics.Economic.AntiMoneyLaundering.DiligenceAndFreeze
open CnLaw CnLaw.Organization

/-- 从已核实的数值提取比较结果。未查明数值保留未定。 -/
@[legal_auxiliary "通用可选数值比较"] def testNat (p : Nat → Bool) : Option Nat → FactStatus
  | some n => .ofBool (p n)
  | none => .undetermined

/-- 三项独立事由。第一项内部再分两条路径。 -/
@[legal_model, legal_non_action] inductive Ground where
  | business | suspicion | doubts
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 29, "1"⟩,
        "有下列情形之一的，金融机构应当开展客户尽职调查："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_039", "2025-01-01", 29, "1.1"⟩,
        "（一）与客户建立业务关系或者为客户提供规定金额以上的一次性金融服务；"⟩, .relatedProvision, "业务关系与一次性服务择一。"⟩,
       ⟨⟨⟨.registered "cn_05_039", "2025-01-01", 29, "1.2"⟩,
        "（二）有合理理由怀疑客户及其交易涉嫌洗钱活动；"⟩, .relatedProvision, "怀疑须有合理理由。"⟩,
       ⟨⟨⟨.registered "cn_05_039", "2025-01-01", 29, "1.3"⟩,
        "（三）对先前获得的客户身份资料的真实性、有效性、完整性存在疑问。"⟩, .relatedProvision, "限先前取得的身份资料。"⟩]
     conclusion := "第一款任一项成立即触发尽调。"
     scopeNote := "不决定措施强度或配套例外。" },
   [.business, .suspicion, .doubts]⟩

@[legal_model] def groundTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [("与客户建立业务关系或者为客户提供规定金额以上的一次性金融服务", [.business]),
                ("有合理理由怀疑客户及其交易涉嫌洗钱活动", [.suspicion]),
                ("对先前获得的客户身份资料的真实性、有效性、完整性存在疑问", [.doubts])] }

@[legal_model] structure Contact where
  opens : FactStatus
  oneOff : FactStatus
  amountFen : Option Nat
  thresholdFen : Option Nat
  suspicion : FactStatus
  doubts : FactStatus

@[legal_model] def trigger : LegalModel (Contact → FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     supporting := grounds.reading.supporting
     conclusion := "以上含本数，金额门槛仅修饰一次性服务。"
     scopeNote := "仅判断本法触发要件。"
     externalFacts := ["建立关系、一次性服务、按适用规则核算的金额及门槛（分）、合理怀疑、身份资料疑问。"] },
   fun c =>
     let enough := match c.thresholdFen with
       | none => FactStatus.undetermined
       | some t => testNat (fun n => decide (t ≤ n)) c.amountFen
     grounds.expected.foldr (fun g acc => FactStatus.or (match g with
       | .business => c.opens.or (c.oneOff.and enough)
       | .suspicion => c.suspicion
       | .doubts => c.doubts) acc) .negated⟩

/-- 未查明金额或门槛不构成肯定证据，也不能抹去其他独立事由。 -/
theorem trigger_iff (c : Contact) :
    trigger.expected c = .established ↔
      (c.opens = .established ∨ (c.oneOff = .established ∧
        ∃ n t, c.amountFen = some n ∧ c.thresholdFen = some t ∧ t ≤ n)) ∨
      c.suspicion = .established ∨ c.doubts = .established := by
  have either (a b : FactStatus) : a.or b = .established ↔
      a = .established ∨ b = .established := by cases a <;> cases b <;> decide
  cases c with
  | mk o f n t s d =>
    cases t <;> cases n <;>
      simp [trigger, grounds, either, FactStatus.and_eq_established_iff, testNat,
        show ∀ b, FactStatus.ofBool b = .established ↔ b = true from by intro b; cases b <;> decide]

theorem service_boundary (t : Nat) :
    let check := fun n => trigger.expected ⟨.negated, .established, n, some (t+1), .negated, .negated⟩
    check (some t) = .negated ∧ check (some (t+1)) = .established ∧
    check (some (t+2)) = .established ∧ check none = .undetermined := by
  simp [trigger, grounds, testNat, Nat.not_succ_le_self, FactStatus.ofBool, FactStatus.and, FactStatus.or]

theorem missing_threshold (n : Option Nat) :
    trigger.expected ⟨.negated, .established, n, none, .negated, .negated⟩ = .undetermined ∧
    trigger.expected ⟨.established, .negated, n, none, .negated, .negated⟩ = .established ∧
    trigger.expected ⟨.negated, .negated, n, none, .negated, .established⟩ = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 输出依次是本法触发、低风险简化条件联核。此前低风险评估不能抵消新出现的怀疑。 -/
@[legal_model] def diligence : LegalModel (Contact → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 29, "3"⟩,
        "金融机构开展客户尽职调查，应当根据客户特征和交易活动的性质、风险状况进行，对于涉及较低洗钱风险的，金融机构应当根据情况简化客户尽职调查。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨trigger.reading.source, .relatedProvision, "分别核定是否触发与如何实施。"⟩,
       ⟨⟨⟨.pending "pbc-cdd-2025-11" "金融机构客户尽职调查和客户身份资料及交易记录保存管理办法",
           "2026-01-01", 29, "1"⟩,
         "金融机构结合客户特征、业务关系或者交易目的和性质，经过风险评估且具有充足理由判断其洗钱、恐怖融资风险为低风险时，根据情形采取适当的简化客户尽职调查措施。当怀疑客户或者交易涉嫌洗钱、恐怖融资等高风险情形的，金融机构不得采取简化尽职调查措施。"⟩,
         .companionNorm, "适用办法时，怀疑等高风险情形排除简化。"⟩]
     conclusion := "低风险评估有充足理由且不存在怀疑等高风险时才满足简化的风险条件。"
     scopeNote := "第二项只核正在开展尽调时的风险条件，不处理泄密例外。"
     externalFacts := ["接触事实、有充分依据的低风险评估、除本法第二项外的其他禁简化情形。"] },
   fun c low other => (trigger.expected c, low.and (c.suspicion.or other).not)⟩

theorem suspicion_blocks (c : Contact) (other : FactStatus) :
    diligence.expected { c with suspicion := .established } .established other =
      (.established, .negated) := by
  have absorb (x : FactStatus) : x.or .established = .established := by cases x <;> rfl
  exact Prod.ext (absorb (c.opens.or (c.oneOff.and (match c.thresholdFen with
    | none => .undetermined
    | some t => testNat (fun n => decide (t ≤ n)) c.amountFen)))) rfl

example : diligence.expected ⟨.established, .negated, none, none, .negated, .negated⟩
    .established .negated = (.established, .established) := rfl

/-- 存续期间进一步核实的义务与高风险措施的必要性审查各自独立。 -/
@[legal_model] def monitoring :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 30, "1"⟩,
        "在业务关系存续期间，金融机构应当持续关注并评估客户整体状况及交易情况，了解客户的洗钱风险。发现客户进行的交易与金融机构所掌握的客户身份、风险状况等不符的，应当进一步核实客户及其交易有关情况；对存在洗钱高风险情形的，必要时可以采取限制交易方式、金额或者频次，限制业务类型，拒绝办理业务，终止业务关系等洗钱风险管理措施。"⟩
     methods := [.literal]
     conclusion := "不符触发进一步核实，高风险且必要才满足措施启动条件。"
     scopeNote := "启动条件不证明具体措施符合第二款的权限、程序、相称性和基本服务保障。"
     externalFacts := ["关系存续、发现不符、高风险、必要性。"] },
   fun live mismatch high necessary => (live.and mismatch, live.and (high.and necessary))⟩

theorem independent_checks (m h n : FactStatus) :
    (monitoring.expected .established m h n).1 = m ∧
    ((monitoring.expected .established m h n).2 = .established ↔
      h = .established ∧ n = .established) := by
  simp [monitoring, FactStatus.established_and, FactStatus.and_eq_established_iff]

/-- 第一项为禁用事由，第二项为实际依托后的责任归属。 -/
@[legal_model] def reliance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 32, "2"⟩,
        "金融机构应当确保第三方已经采取符合本法要求的客户尽职调查措施。第三方未采取符合本法要求的客户尽职调查措施的，由该金融机构承担未履行客户尽职调查义务的法律责任。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_05_039", "2025-01-01", 32, "1"⟩,
        "金融机构依托第三方开展客户尽职调查的，应当评估第三方的风险状况及其履行反洗钱义务的能力。第三方具有较高风险情形或者不具备履行反洗钱义务能力的，金融机构不得依托其开展客户尽职调查。"⟩, .relatedProvision, "分别审查风险与履行能力。"⟩]
     conclusion := "较高风险或能力欠缺均禁止依托。即使违反该禁令，实际依托且措施不合规仍由金融机构担责。"
     scopeNote := "否定仅指本项事由不成立，不推断全面免责。"
     externalFacts := ["第三方较高风险、履行能力、实际依托、措施合规。"] },
   fun high able used compliant => (high.or able.not, used.and compliant.not)⟩

theorem attribution (h a u c : FactStatus) :
    ((reliance.expected h a u c).1 = .negated ↔ h = .negated ∧ a = .established) ∧
    ((reliance.expected h a u c).2 = .established ↔ u = .established ∧ c = .negated) := by
  simp only [reliance, FactStatus.or_eq_negated_iff, FactStatus.and_eq_established_iff]
  cases a <;> cases c <;> simp [FactStatus.not]

example : reliance.expected .established .negated .established .undetermined =
    (.established, .undetermined) := rfl

/-- 分别输入关系结束后、交易结束后已连续保存的完整年数，未核起点或期间用 none。 -/
@[legal_model] def minima : LegalModel (Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 34, "3"⟩,
        "客户身份资料在业务关系结束后、客户交易信息在交易结束后，应当至少保存十年。"⟩
     methods := [.literal]
     conclusion := "至少含十年本数。两类资料起点各异，不能互借保存期间。"
     scopeNote := "只查已结束的业务关系与交易，不以达到下限推定可销毁。"
     externalFacts := ["按各自起点核定的连续保存年数。"] },
   fun relationship transaction =>
     (testNat (fun y => decide (10 ≤ y)) relationship, testNat (fun y => decide (10 ≤ y)) transaction)⟩

theorem separate_clocks (y : Option Nat) :
    let id := fun n => (minima.expected n y).1
    let tx := fun n => (minima.expected y n).2
    (∀ f ∈ [id, tx], f (some 9) = .negated ∧ f (some 10) = .established ∧
      f (some 11) = .established ∧ f none = .undetermined) ∧
    minima.expected y none = (id y, .undetermined) ∧
    minima.expected none y = (.undetermined, tx y) := by
  refine ⟨?_, rfl, rfl⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 针对同一批关联资料，另核最低期限届满时是否触发延长义务。 -/
@[legal_model] def extension :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := minima.reading.source
     methods := [.systematic]
     supporting := [⟨⟨⟨.pending "pbc-cdd-2025-11" "金融机构客户尽职调查和客户身份资料及交易记录保存管理办法",
       "2026-01-01", 44, "2"⟩,
       "如客户身份资料及交易记录涉及正在被反洗钱调查的可疑交易活动，且反洗钱调查工作在前款规定的最低保存期限届满时仍未结束的，金融机构应当将相关客户身份资料及交易记录保存至反洗钱调查工作结束。"⟩,
       .companionNorm, "两类期限届满时分别查同一关联调查是否未结。"⟩]
     conclusion := "自起点已过最低期限且届满时关联调查未结，须续存至调查结束。"
     scopeNote := "限适用办法且两类资料均涉及该可疑交易的情形。判断是否曾触发，不推断当前未结。"
     externalFacts := ["从关系和交易各自结束起经过的完整年数（不受保存中断影响）及届满时相关调查未结事实。"] },
   fun r t ir it =>
     let pair := minima.expected r t
     (pair.1.and ir, pair.2.and it)⟩

theorem extension_at_minimum (i j : FactStatus) :
    extension.expected (some 10) (some 9) i j = (i, .negated) ∧
    extension.expected (some 9) (some 10) i j = (.negated, j) := by
  cases i <;> cases j <;> decide

/-- 限主管部门本身及达到法定层级的派出机构。未知或范围外另用 none。 -/
@[legal_model, legal_non_action] inductive Authority where
  | central | branch
  deriving DecidableEq, Repr

@[legal_model] def investigators : LegalModel (List Authority) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 43, "1"⟩,
        "国务院反洗钱行政主管部门或者其设区的市级以上派出机构发现涉嫌洗钱的可疑交易活动或者违反本法规定的其他行为，需要调查核实的，经国务院反洗钱行政主管部门或者其设区的市级以上派出机构负责人批准，可以向金融机构、特定非金融机构发出调查通知书，开展反洗钱调查。"⟩
     methods := [.literal]
     conclusion := "派出机构须为设区的市级以上，含本级。"
     scopeNote := "主管部门与国务院本身有别。机构身份、层级及具体管辖另核。" },
   [.central, .branch]⟩

@[legal_model] def investigatorsTerms : LegalModel.EnumerationMapping investigators :=
  { entries := [("国务院反洗钱行政主管部门", [.central]), ("其设区的市级以上派出机构", [.branch])] }

/-- 同一次调查的启动条件。批准指法定负责人批准。 -/
@[legal_model] def investigation :
    LegalModel (Option Authority → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := investigators.reading.source
     methods := [.literal]
     conclusion := "两类线索任一成立仍须调查核实需要及负责人批准。"
     scopeNote := "仅核向金融机构或特定非金融机构发通知开展调查的条件，未确认适格机关时未决。"
     externalFacts := ["机关、涉嫌洗钱的可疑交易、其他违反本法行为、核实需要、批准。"] },
   fun actor suspicious violation needed approved =>
     match actor with
     | none => .undetermined
     | some a => if a ∈ investigators.expected then
         ((suspicious.or violation).and needed).and approved else .undetermined⟩

theorem approval_needed (a : Authority) (s v n : FactStatus) :
    investigation.expected (some a) s v n .negated = .negated ∧
    investigation.expected (some a) .negated .established .established .established = .established := by
  cases a <;> cases s <;> cases v <;> cases n <;> decide

/-- 以两段措辞为解释起点，分别检验未完整出示与两者均未出示。 -/
@[legal_model, legal_non_action] inductive DocumentReading where
  | completeSet | neither
  deriving DecidableEq, Repr

@[legal_model] def documentClauses : LegalModel (List DocumentReading) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 43, "4"⟩,
        "开展反洗钱调查，调查人员不得少于二人，并应当出示执法证件和调查通知书；调查人员少于二人或者未出示执法证件和调查通知书的，金融机构、特定非金融机构有权拒绝接受调查。"⟩
     methods := [.literal, .systematic]
     conclusion := "前段要求同时出示，后段否定的作用范围可作对照检验。"
     scopeNote := "列出两种读法各自所据的语句，不认定二者同具效力。" },
   [.completeSet, .neither]⟩

@[legal_model] def clauseTerms : LegalModel.EnumerationMapping documentClauses :=
  { entries := [("应当出示执法证件和调查通知书", [.completeSet]),
                ("未出示执法证件和调查通知书", [.neither])] }

@[legal_model] def refusal :
    LegalModel (DocumentReading → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := documentClauses.reading.source
     methods := [.literal, .systematic]
     conclusion := "少于二人独立触发拒绝权。证件和通知书须同时出示，另对照将拒绝事由限于均未出示的窄读。"
     scopeNote := "限金融机构、特定非金融机构接受调查。窄读仅作待核假设，不改变出示义务。"
     externalFacts := ["调查人员实到人数、执法证件和调查通知书各自出示情况。"] },
   fun reading count credentials notice =>
     (testNat (fun n => decide (n < 2)) count).or (match reading with
       | .completeSet => (credentials.and notice).not
       | .neither => (credentials.or notice).not)⟩

theorem headcount (r : DocumentReading) (c d : FactStatus) :
    refusal.expected r (some 1) c d = .established ∧
    refusal.expected r (some 2) .established .established = .negated ∧
    refusal.expected r (some 3) .established .established = .negated ∧
    refusal.expected r none .established .established = .undetermined ∧
    refusal.expected r none .negated .negated = .established := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem one_document (n : Nat) (h : 2 ≤ n) :
    ∀ c d : FactStatus, (c = .established ∧ d = .negated) ∨ (c = .negated ∧ d = .established) →
    refusal.expected .completeSet (some n) c d = .established ∧
    refusal.expected .neither (some n) c d = .negated := by
  intro c d hd
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [refusal, testNat, Nat.not_lt.mpr h, FactStatus.ofBool, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 已在法定调查中，另查文件、资料面临的风险和实际封存时的清单手续。 -/
@[legal_model] structure Inventory where
  jointCount : FactStatus
  onSite : FactStatus
  copies : Option Nat
  investigatorsSignedOrSealed : FactStatus
  staffSignedOrSealed : FactStatus
  delivered : FactStatus
  filed : FactStatus

@[legal_model] def sealing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Inventory → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 44, "3"⟩,
        "调查人员封存文件、资料，应当会同金融机构、特定非金融机构的工作人员查点清楚，当场开列清单一式二份，由调查人员和金融机构、特定非金融机构的工作人员签名或者盖章，一份交金融机构或者特定非金融机构，一份附卷备查。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_039", "2025-01-01", 44, "1"⟩,
        "国务院反洗钱行政主管部门或者其设区的市级以上派出机构开展反洗钱调查，可以采取下列措施："⟩, .relatedProvision, "限定调查主体与程序。"⟩,
       ⟨⟨⟨.registered "cn_05_039", "2025-01-01", 44, "1.3"⟩,
        "（三）对可能被转移、隐匿、篡改或者毁损的文件、资料予以封存。"⟩, .relatedProvision, "任一风险即可满足对象条件。"⟩]
     conclusion := "分别核封存对象与手续。清单双份、双方签章及交付和附卷均须满足。"
     scopeNote := "限法定机关已开展的调查。签章指各方签名或盖章，份数只计正式清单。"
     externalFacts := ["转移、隐匿、篡改、毁损可能性，会同查点、当场开列、份数、双方签章及两份去向。"] },
   fun move hide alter damage i =>
     ((move.or hide).or (alter.or damage),
       .all [i.jointCount, i.onSite, testNat (fun n => decide (n = 2)) i.copies,
         i.investigatorsSignedOrSealed, i.staffSignedOrSealed, i.delivered, i.filed])⟩

theorem inventory_iff (a b c d : FactStatus) (i : Inventory) :
    (sealing.expected a b c d i).2 = .established ↔
      i.jointCount = .established ∧ i.onSite = .established ∧ i.copies = some 2 ∧
      i.investigatorsSignedOrSealed = .established ∧ i.staffSignedOrSealed = .established ∧
      i.delivered = .established ∧ i.filed = .established := by
  have eq (x : Option Nat) : testNat (fun n => decide (n = 2)) x = .established ↔ x = some 2 := by
    cases x with
    | none => simp [testNat]
    | some k => by_cases h : k = 2 <;> simp [testNat, h, FactStatus.ofBool]
  simp [sealing, FactStatus.all, FactStatus.and_eq_established_iff, eq]

theorem inventory_edges (a b c d : FactStatus) :
    let check := fun n => (sealing.expected a b c d
      ⟨.established, .established, n, .established, .established, .established, .established⟩).2
    check (some 1) = .negated ∧ check (some 2) = .established ∧
    check (some 3) = .negated ∧ check none = .undetermined ∧
    (sealing.expected a b c .established
      ⟨a, b, none, c, d, a, b⟩).1 = .established := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change ((a.or b).or (c.or .established)) = .established
  cases a.or b <;> cases c <;> rfl

/-- 先查调查后移送义务，再查接收机关收到线索后是否须决定续冻。 -/
@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 45, "1"⟩,
        "经调查仍不能排除洗钱嫌疑或者发现其他违法犯罪线索的，应当及时向有管辖权的机关移送。接受移送的机关应当按照有关规定反馈处理结果。"⟩
     methods := [.systematic]
     supporting := [⟨⟨⟨.registered "cn_05_039", "2025-01-01", 45, "3"⟩,
        "接受移送的机关接到线索后，对已依照前款规定临时冻结的资金，应当及时决定是否继续冻结。接受移送的机关认为需要继续冻结的，依照相关法律规定采取冻结措施；认为不需要继续冻结的，应当立即通知国务院反洗钱行政主管部门，国务院反洗钱行政主管部门应当立即通知金融机构解除冻结。"⟩, .relatedProvision, "接到移送线索且已依法临冻才进入续冻决定程序。"⟩]
     conclusion := "移送义务不能替代实际接到线索的事实，决定是否续冻不等于继续冻结。"
     scopeNote := "限调查后及接受移送机关，不判断及时性。"
     externalFacts := ["仍不能排除嫌疑、发现其他违法犯罪线索、接到移送线索、资金已依第二款临冻。"] },
   fun remains other received frozen => (remains.or other, received.and frozen)⟩

theorem referral_not_receipt (f : FactStatus) :
    referral.expected .negated .established .negated f = (.established, .negated) ∧
    referral.expected .established .negated .established f = (.established, f) := by
  cases f <;> decide

@[legal_model] def freeze :
    LegalModel (Option Authority → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 45, "2"⟩,
        "客户转移调查所涉及的账户资金的，国务院反洗钱行政主管部门认为必要时，经其负责人批准，可以采取临时冻结措施。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨investigators.reading.source, .relatedProvision, "与调查主体范围对照。"⟩]
     conclusion := "本款只列主管部门。客户转移涉查账户资金、该部门认为必要和其负责人批准须兼备。"
     scopeNote := "派出机构不在本款授权内。身份不明或范围外未决，不判断其他法源。"
     externalFacts := ["机关、客户转移涉查账户资金、必要性判断及负责人批准。"] },
   fun a transfer needed approved =>
     match a with
     | none => .undetermined
     | some .branch => .negated
     | some .central => (transfer.and needed).and approved⟩

theorem separate_powers (t n p : FactStatus) :
    investigation.expected (some .branch) .established .negated .established .established = .established ∧
    freeze.expected (some .branch) t n p = .negated ∧
    (freeze.expected (some .central) t n p = .established ↔
      (t = .established ∧ n = .established) ∧ p = .established) := by
  exact ⟨rfl, rfl, by simp [freeze, FactStatus.and_eq_established_iff]⟩

theorem outside_scope (s v n p : FactStatus) :
    investigation.expected none s v n p = .undetermined ∧
    freeze.expected none s n p = .undetermined := ⟨rfl, rfl⟩

/-- 从金融机构实际采取措施起算的已过整秒。两项分别是已届上限、因未获续冻通知须立即解除。 -/
@[legal_model] def expiry : LegalModel (Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 45, "4"⟩,
        "临时冻结不得超过四十八小时。金融机构在按照国务院反洗钱行政主管部门的要求采取临时冻结措施后四十八小时内，未接到国家有关机关继续冻结通知的，应当立即解除冻结。"⟩
     methods := [.literal]
     conclusion := "届满即查期限内有无续冻通知。迟到通知不回溯消灭届满时的义务。"
     scopeNote := "限金融机构按主管部门要求实际采取的临冻。续冻另依法办理，不延长临冻上限。"
     assumptions := ["每小时3600秒，计至届满瞬间。未届满时第二项仅表示超时解除事由尚未发生。"]
     externalFacts := ["自采取措施起已过整秒、截至观察时且在期限内是否接到国家有关机关继续冻结通知。"] },
   fun seconds timely =>
     let due := testNat (fun n => decide (48 * 3600 ≤ n)) seconds
     (due, due.and timely.not)⟩

theorem deadline (notice : FactStatus) :
    expiry.expected (some 172799) notice = (.negated, .negated) ∧
    expiry.expected (some 172800) notice = (.established, notice.not) ∧
    expiry.expected (some 172801) notice = (.established, notice.not) ∧
    expiry.expected none notice =
      (.undetermined, if notice = .established then .negated else .undetermined) := by
  cases notice <;> decide

theorem release_iff (s : Nat) (notice : FactStatus) :
    (expiry.expected (some s) notice).2 = .established ↔
      172800 ≤ s ∧ notice = .negated := by
  by_cases h : 172800 ≤ s <;> cases notice <;>
    simp [expiry, testNat, h, FactStatus.ofBool, FactStatus.and, FactStatus.not]

example : expiry.expected (some 172800) .undetermined = (.established, .undetermined) := rfl

/-- 续冻决定与两次通知分开。下游机关实际获悉不以推断代替。 -/
@[legal_model] def negativeDecision :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 45, "3"⟩,
        "接受移送的机关接到线索后，对已依照前款规定临时冻结的资金，应当及时决定是否继续冻结。接受移送的机关认为需要继续冻结的，依照相关法律规定采取冻结措施；认为不需要继续冻结的，应当立即通知国务院反洗钱行政主管部门，国务院反洗钱行政主管部门应当立即通知金融机构解除冻结。"⟩
     methods := [.literal]
     conclusion := "决定无需续冻即须立即通知主管部门，主管部门接到该通知须立即通知金融机构解冻。"
     scopeNote := "限前款临冻资金，第二项以实际收到该决定的通知为准。相互矛盾的证据不裁断。"
     externalFacts := ["接收机关认为无需继续冻结、主管部门已接到该项通知。"] },
   fun noNeed received =>
     match noNeed, received with
     | .negated, .established => (.undetermined, .undetermined)
     | _, _ => (noNeed, received)⟩

theorem early_notice (s : Nat) (h : s < 172800) :
    negativeDecision.expected .established .negated = (.established, .negated) ∧
    negativeDecision.expected .established .established = (.established, .established) ∧
    expiry.expected (some s) .negated = (.negated, .negated) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [expiry, testNat, Nat.not_le.mpr h, FactStatus.ofBool, FactStatus.and]

example : negativeDecision.expected .negated .established = (.undetermined, .undetermined) := rfl

-- 独立核对主条款和配套条款的定位，捕获不影响计算结果的条号误改。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [grounds.reading, diligence.reading, monitoring.reading, reliance.reading,
      minima.reading, extension.reading, investigators.reading, documentClauses.reading,
      sealing.reading, referral.reading, freeze.reading, expiry.reading,
      negativeDecision.reading].map positions =
    [[(29,"1"), (29,"1.1"), (29,"1.2"), (29,"1.3")],
     [(29,"3"), (29,"1"), (29,"1")], [(30,"1")], [(32,"2"), (32,"1")],
     [(34,"3")], [(34,"3"), (44,"2")], [(43,"1")], [(43,"4")],
     [(44,"3"), (44,"1"), (44,"1.3")], [(45,"1"), (45,"3")],
     [(45,"2"), (43,"1")], [(45,"4")], [(45,"3")]] := by decide

end CnLaw.Semantics.Economic.AntiMoneyLaundering.DiligenceAndFreeze
