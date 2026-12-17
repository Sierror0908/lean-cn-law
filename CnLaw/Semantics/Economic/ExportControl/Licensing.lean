import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国出口管制法》从列管到受罚后的限制
2020-12-01 施行。第9、10条查权限与期限，第12、18条区分许可与名单交易，
第19条查放行障碍，第39条区分裁量和强制。条例仅在相应两用物项范围内适用。
每次核对同一物项、交易和对应主体。事实冲突先记未定。期间按依法核定的
日历月向上取整，余一天也进一月，仅用于比较整年上限，不推算起止日期。
-/

namespace CnLaw.Semantics.ExportControl.Licensing
open CnLaw CnLaw.Organization

/-- 既有清单制定或调整的程序核对。 -/
@[legal_model] def listProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 9 "1"
        "国家出口管制管理部门依据本法和有关法律、行政法规的规定，根据出口管制政策，按照规定程序会同有关部门制定、调整管制物项出口管制清单，并及时公布。"
     methods := [.literal]
     conclusion := "依法并根据管制政策、履行规定程序、会同有关部门和及时公布缺一不可。"
     scopeNote := "核对国家出口管制管理部门的清单程序，不判断个别物项是否已经列入。"
     externalFacts := ["法律及政策依据、规定程序、会同和及时公布事实。"] },
   fun basis procedure joint published => FactStatus.all [basis, procedure, joint, published]⟩

theorem list_steps (a b c d : FactStatus) :
    listProcedure.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [listProcedure, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 分别核实本案可适用且已取得的国务院单独批准、国务院与中央军委共同批准。
首项是临时管制权限，次项是有权实施且已公告。 -/
@[legal_model] def temporary :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 9 "2"
        "根据维护国家安全和利益、履行防扩散等国际义务的需要，经国务院批准，或者经国务院、中央军事委员会批准，国家出口管制管理部门可以对出口管制清单以外的货物、技术和服务实施临时管制，并予以公告。临时管制的实施期限不超过二年。临时管制实施期限届满前应当及时进行评估，根据评估结果决定取消临时管制、延长临时管制或者将临时管制物项列入出口管制清单。"
     methods := [.literal]
     conclusion := "有法定需要且批准路径之一成立，只能对清单外货物、技术和服务启动临时管制。另核公告。"
     scopeNote := "国家出口管制管理部门的权限。公告不能补正缺少批准。"
     externalFacts := ["法定需要、按分工适用且已完成的批准、是否在清单内、公告。"] },
   fun need solo both listed announced =>
     let power := need.and ((solo.or both).and listed.not)
     (power, power.and announced)⟩

theorem temporary_notice (n s b a : FactStatus) :
    (temporary.expected n s b .negated a).2 = .established ↔
      (n = .established ∧ (s = .established ∨ b = .established)) ∧ a = .established := by
  cases s <;> cases b <;> simp [temporary, FactStatus.and_eq_established_iff,
    FactStatus.or, FactStatus.not]

theorem listed_blocks_temporary (n s b a : FactStatus) :
    temporary.expected n s b .established a = (.negated, .negated) := by
  cases n <;> cases s <;> cases b <;> rfl

/-- 分栏核查本期上限与拟延长的次数及评估条件。次数含本次，不计首次实施。 -/
@[legal_model] def termCheck :
    LegalModel (Option Nat → FactStatus → Option Nat → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := temporary.reading.source
     supporting := [⟨.inEdition ⟨"1735", "2024-12-01"⟩ 12 "1"
        "根据维护国家安全和利益、履行防扩散等国际义务的需要，经国务院批准，或者经国务院、中央军事委员会批准，国务院商务主管部门可以对两用物项出口管制清单以外的货物、技术和服务实施临时管制，并予以公告。临时管制的实施期限每次不超过2年。临时管制实施期限届满前应当及时进行评估，根据评估结果作出以下决定：", .companionNorm, "两用物项每次分别核算。"⟩,
       ⟨.inEdition ⟨"1735", "2024-12-01"⟩ 12 "1.2"
        "（二）需要继续实施管制但不宜列入两用物项出口管制清单的，延长临时管制，延长临时管制不超过2次；", .companionNorm, "仅在条例适用时核对延长条件与次数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "二年包含本数。两用物项须届满前及时评估，需继续但不宜列入清单，最多延长两次。"
     scopeNote := "首项核首次或条例下单期上限。次项仅核条例延长条件，其他领域次数未决。"
     assumptions := ["一年按十二个日历月，零月只满足上限，不代表有效期间。"]
     externalFacts := ["向上取整月数、条例适用、延长序号、届满前及时评估及评估结论。"] },
   fun months dual number assessed continueOffList =>
     (match months with
      | none => .undetermined
      | some m => .ofBool (decide (m ≤ 24)),
      match dual, number with
      | .established, some (k+1) =>
        (FactStatus.ofBool (decide (k < 2))).and (assessed.and continueOffList)
      | _, _ => .undetermined)⟩

theorem period_limit (m : Nat) (d a c : FactStatus) (k : Option Nat) :
    (termCheck.expected (some m) d k a c).1 = .established ↔ m < 25 := by
  by_cases h : m ≤ 24 <;> simp [termCheck, h, FactStatus.ofBool] <;> omega

theorem extension_limit (m : Option Nat) (k : Nat) (a c : FactStatus) :
    (termCheck.expected m .established (some (k+1)) a c).2 = .established ↔
      k + 1 ≤ 2 ∧ a = .established ∧ c = .established := by
  simp [termCheck, FactStatus.and_eq_established_iff]
  by_cases h : k < 2 <;> simp [h, FactStatus.ofBool] <;> omega

theorem unknown_term (m k : Option Nat) (d a c : FactStatus) :
    (termCheck.expected none d k a c).1 = .undetermined ∧
    (termCheck.expected m d none a c).2 = .undetermined ∧
    (termCheck.expected m d (some 0) a c).2 = .undetermined ∧
    (termCheck.expected m .negated k a c).2 = .undetermined := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第10条。前四项核权限，后三项核拟禁止范围是否覆盖本次出口。 -/
@[legal_model] def prohibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 10 "1"
        "根据维护国家安全和利益、履行防扩散等国际义务的需要，经国务院批准，或者经国务院、中央军事委员会批准，国家出口管制管理部门会同有关部门可以禁止相关管制物项的出口，或者禁止相关管制物项向特定目的国家和地区、特定组织和个人出口。"
     methods := [.literal]
     conclusion := "法定需要和适用批准之外还须会同有关部门。全面禁止或特定目的地、对象命中均可覆盖。"
     scopeNote := "限相关管制物项，判断主管部门可否按拟定范围禁止，不证明禁令已发布。"
     externalFacts := ["需要、国务院单独或与中央军委共同批准的适用及取得、会同、全面范围、特定国家地区或组织个人命中。"] },
   fun need solo both joint general destination party =>
     (need.and (solo.or both)).and (joint.and (general.or (destination.or party)))⟩

theorem targeted_power (s b j d p : FactStatus) :
    prohibition.expected .established s b j .negated d p = .established ↔
      (s = .established ∨ b = .established) ∧ j = .established ∧
      (d = .established ∨ p = .established) := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp [prohibition, FactStatus.and_eq_established_iff, disj]


@[legal_model, legal_non_action] inductive Risk where
  | security | proliferation | terror
  deriving DecidableEq, Repr

@[legal_model] def risks : LegalModel (List Risk) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 12 "3"
        "出口管制清单所列管制物项以及临时管制物项之外的货物、技术和服务，出口经营者知道或者应当知道，或者得到国家出口管制管理部门通知，相关货物、技术和服务可能存在以下风险的，应当向国家出口管制管理部门申请许可："
     supporting := [⟨.inEdition ⟨"cn_05_059", "2020-12-01"⟩ 12 "3.1"
        "（一）危害国家安全和利益；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_05_059", "2020-12-01"⟩ 12 "3.2"
        "（二）被用于设计、开发、生产或者使用大规模杀伤性武器及其运载工具；", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_05_059", "2020-12-01"⟩ 12 "3.3"
        "（三）被用于恐怖主义目的。", .relatedProvision, "第3项。"⟩]
     methods := [.literal]
     conclusion := "三类可能风险分别核对，无须损害已经发生。"
     scopeNote := "按各项分别核定，同一事实可涉及多项。" },
   [.security, .proliferation, .terror]⟩

@[legal_model] def risksMapping : LegalModel.EnumerationMapping risks :=
  { entries := [("危害国家安全和利益", [.security]),
      ("被用于设计、开发、生产或者使用大规模杀伤性武器及其运载工具", [.proliferation]),
      ("被用于恐怖主义目的", [.terror])] }

/-- 每一项均指向该物项可能存在该项风险，通知须来自国家出口管制管理部门。 -/
@[legal_model] structure Awareness where
  knows : FactStatus
  shouldKnow : FactStatus
  notified : FactStatus

@[legal_model] def riskTrigger : LegalModel ((Risk → Awareness) → FactStatus) :=
  ⟨{ source := risks.reading.source
     methods := [.literal]
     conclusion := "逐项判断实际知道、应当知道或收到风险通知，任一项的任一途径即足。"
     scopeNote := "限第三款的风险认识或通知，不包括与该物项风险无关的通知。"
     externalFacts := ["每项可能风险所对应的实际认识、应知和通知事实。"] },
   fun evidence => risks.expected.foldr (fun r acc =>
     let e := evidence r
     (e.knows.or (e.shouldKnow.or e.notified)).or acc) .negated⟩

/-- 输入同一时点的列单与临时管制状态。两项同报成立时须核对清单转换时间。 -/
@[legal_model] def mustApply :
    LegalModel (FactStatus → FactStatus → (Risk → Awareness) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 12 "2"
        "出口管制清单所列管制物项或者临时管制物项，出口经营者应当向国家出口管制管理部门申请许可。"
     supporting := [⟨risks.reading.source, .relatedProvision, "两者之外的风险途径。"⟩,
       ⟨temporary.reading.source, .relatedProvision, "临时管制限清单外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "列单或临时管制直接触发。两者之外另查风险；归类未核时若两种归类均须申请，仍可确定义务。"
     scopeNote := "限出口经营者向主管部门申请许可的义务，不判断可否出口或其他特别规则。"
     externalFacts := ["同一时点的列单、临时管制及逐项风险证据。"] },
   fun listed temp e => match listed, temp with
     | .established, .established => .undetermined
     | _, _ => (listed.or temp).or (riskTrigger.expected e)⟩

theorem direct_routes (e : Risk → Awareness) :
    mustApply.expected .established .negated e = .established ∧
    mustApply.expected .negated .established e = .established ∧
    mustApply.expected .established .established e = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem outside_iff (e : Risk → Awareness) :
    mustApply.expected .negated .negated e = .established ↔
      ∃ r, (e r).knows = .established ∨ (e r).shouldKnow = .established ∨
        (e r).notified = .established := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have anyRisk (P : Risk → Prop) : (∃ r, P r) ↔ P .security ∨ P .proliferation ∨ P .terror := by
    constructor
    · rintro ⟨r,h⟩
      cases r <;> simp [h]
    · rintro (h|h|h)
      · exact ⟨.security,h⟩
      · exact ⟨.proliferation,h⟩
      · exact ⟨.terror,h⟩
  simp [mustApply, riskTrigger, risks, disj, anyRisk]

example : mustApply.expected .negated .negated (fun r =>
    ⟨.negated, .negated, if r = .terror then .established else .negated⟩) = .established := by decide

example : mustApply.expected .negated .negated (fun _ =>
    ⟨.negated, .negated, .undetermined⟩) = .undetermined := by decide

@[legal_model, legal_non_action] inductive Ground where
  | endControl | security | terror
  deriving DecidableEq, Repr

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 18 "1"
        "国家出口管制管理部门对有下列情形之一的进口商和最终用户，建立管控名单："
     supporting := [⟨.inEdition ⟨"cn_05_059", "2020-12-01"⟩ 18 "1.1"
        "（一）违反最终用户或者最终用途管理要求的；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_05_059", "2020-12-01"⟩ 18 "1.2"
        "（二）可能危害国家安全和利益的；", .relatedProvision, "第2项。"⟩,
       ⟨.inEdition ⟨"cn_05_059", "2020-12-01"⟩ 18 "1.3"
        "（三）将管制物项用于恐怖主义目的的。", .relatedProvision, "第3项。"⟩]
     methods := [.literal]
     conclusion := "进口商或最终用户仍有任一情形即未消除全部事由。"
     scopeNote := "按各项分别核定，同一事实可涉及多项。" },
   [.endControl, .security, .terror]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds :=
  { entries := [("违反最终用户或者最终用途管理要求的", [.endControl]),
      ("可能危害国家安全和利益的", [.security]),
      ("将管制物项用于恐怖主义目的的", [.terror])] }

/-- 两项分别为违反规定交易的禁止条件、特殊情况下提出申请的资格。 -/
@[legal_model] def trade :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 18 "3"
        "出口经营者不得违反规定与列入管控名单的进口商、最终用户进行交易。出口经营者在特殊情况下确需与列入管控名单的进口商、最终用户进行交易的，可以向国家出口管制管理部门提出申请。"
     supporting := [⟨.inEdition ⟨"1735", "2024-12-01"⟩ 29 "2"
        "出口经营者不得违反规定与列入管控名单的进口商、最终用户进行有关两用物项交易。特殊情况下确需进行有关交易的，出口经营者应当向国务院商务主管部门提出申请，经批准后可以与该进口商、最终用户进行相应的交易并按要求报告。", .companionNorm, "两用物项另有申请、批准和报告要求。"⟩]
     methods := [.literal]
     conclusion := "特殊情况下确需交易可申请，申请资格本身不解除违规交易禁令。"
     scopeNote := "限出口经营者与进口商或最终用户。违规性须核对适用措施、批准和范围。"
     externalFacts := ["对方在名单内、拟交易违反规定、特殊情况及确有需要。"] },
   fun listed contrary special necessary =>
     (listed.and contrary, listed.and (special.and necessary))⟩

theorem trade_separation (v s n : FactStatus) :
    trade.expected .established v s n = (.established, .established) ↔
      v = .established ∧ s = .established ∧ n = .established := by
  simp [trade, FactStatus.established_and, FactStatus.and_eq_established_iff]

/-- 申请资格、主管部门可决定移出、实际已决定移出分别记录。名单状态取决定前。 -/
@[legal_model] def removal :
    LegalModel (FactStatus → FactStatus → (Ground → FactStatus) → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 18 "4"
        "列入管控名单的进口商、最终用户经采取措施，不再有第一款规定情形的，可以向国家出口管制管理部门申请移出管控名单；国家出口管制管理部门可以根据实际情况，决定将列入管控名单的进口商、最终用户移出管控名单。"
     supporting := [⟨grounds.reading.source, .relatedProvision, "逐项排查第一款事由。"⟩,
       ⟨.inEdition ⟨"1735", "2024-12-01"⟩ 30 "1"
        "列入管控名单的进口商、最终用户配合国务院商务主管部门调查，如实陈述有关事实，停止违法行为，主动采取措施，消除危害后果，按要求作出并履行承诺，不再有本条例第二十八条规定情形的，可以向国务院商务主管部门申请移出管控名单。国务院商务主管部门可以根据实际情况，作出将其移出管控名单的决定。", .companionNorm, "两用物项还须另查条例条件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "采取措施且全部事由消失才有本款申请资格。机关根据实际情况裁量，未以提出申请为决定前提。"
     scopeNote := "限本法层面的进口商、最终用户。只记录决定事实，不审查决定合法性。"
     externalFacts := ["决定前名单状态、措施、现存事由以及机关是否作出移出决定。"] },
   fun listed remedied remains decided =>
     let clear := FactStatus.all (grounds.expected.map fun g => (remains g).not)
     (listed.and (remedied.and clear), listed,
       if listed = .established then decided else .undetermined)⟩

theorem removal_iff (l m d : FactStatus) (g : Ground → FactStatus) :
    (removal.expected l m g d).1 = .established ↔
      l = .established ∧ m = .established ∧ g .endControl = .negated ∧
      g .security = .negated ∧ g .terror = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [removal, grounds, FactStatus.all, FactStatus.and_eq_established_iff, neg]

theorem no_automatic_removal (d : FactStatus) :
    removal.expected .established .established (fun _ => .negated) d =
      (.established, .established, d) := by rfl


/-- 未交验和证据触发质疑义务。正在进行的程序另按实际状态核定。 -/
@[legal_model] def customs :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 19 "2"
        "出口货物的发货人未向海关交验由国家出口管制管理部门颁发的许可证件，海关有证据表明出口货物可能属于出口管制范围的，应当向出口货物发货人提出质疑；海关可以向国家出口管制管理部门提出组织鉴别，并根据国家出口管制管理部门作出的鉴别结论依法处置。在鉴别或者质疑期间，海关对出口货物不予放行。"
     supporting := [⟨.inEdition ⟨"1735", "2024-12-01"⟩ 22 "1"
        "出口货物的发货人未向海关提交或者未如实交验由国务院商务主管部门颁发的出口许可证件，海关有证据表明出口货物可能属于两用物项出口管制范围的，应当向出口货物发货人提出质疑，出口货物发货人应当向海关提供出口货物合同、性能指标、主要用途等证明材料。在质疑期间，海关可以向国务院商务主管部门提出组织鉴别，并根据国务院商务主管部门作出的鉴别结论依法处置。在质疑、鉴别期间，海关对出口货物不予放行。", .companionNorm, "两用物项另查未如实交验等情形。"⟩]
     methods := [.literal]
     conclusion := "发货人未交验证件且海关有可能受控的证据时应质疑。质疑或鉴别中任一成立即不予放行。"
     scopeNote := "仅核同一出口货物。可提出组织鉴别，不推定已启动。无本款障碍不推出应放行。"
     externalFacts := ["发货人未交验法定许可证件、海关证据、实际质疑和鉴别期间。"] },
   fun missing evidence questioning identifying =>
     (missing.and evidence, questioning.or identifying)⟩

theorem customs_grounds (m e q i : FactStatus) :
    ((customs.expected m e q i).1 = .established ↔ m = .established ∧ e = .established) ∧
    ((customs.expected m e q i).2 = .established ↔ q = .established ∨ i = .established) := by
  refine ⟨FactStatus.and_eq_established_iff m e, ?_⟩
  cases q <;> cases i <;> simp [customs, FactStatus.or]

example : customs.expected .established .established .negated .negated =
    (.established, .negated) := by decide

/-- 同一受罚经营者及所查自然人。两种身份分别核实。 -/
@[legal_model] structure SanctionFacts where
  /-- 出口经营者因违反本法受罚且处罚决定已生效。 -/
  effective : FactStatus
  /-- 自决定生效日起依法计入的月数，未核定用 none。 -/
  elapsed : Option Nat
  /-- 是否为该经营者直接负责的主管人员。 -/
  supervisor : FactStatus
  /-- 是否为该经营者其他直接责任人员。 -/
  otherResponsible : FactStatus
  /-- 该人因出口管制违法行为受刑事处罚。 -/
  criminal : FactStatus

@[legal_model] structure Restrictions where
  mayDecline : FactStatus
  mayBar : FactStatus
  mustBarForLife : FactStatus
  deriving DecidableEq

/-- 分别回答能否不受理申请、能否限期禁业、是否终身禁业。 -/
@[legal_model] def restrictions : LegalModel (SanctionFacts → Restrictions) :=
  ⟨{ source := .inEdition ⟨"cn_05_059", "2020-12-01"⟩ 39 "1"
        "违反本法规定受到处罚的出口经营者，自处罚决定生效之日起，国家出口管制管理部门可以在五年内不受理其提出的出口许可申请；对其直接负责的主管人员和其他直接责任人员，可以禁止其在五年内从事有关出口经营活动，因出口管制违法行为受到刑事处罚的，终身不得从事有关出口经营活动。"
     methods := [.literal]
     conclusion := "两项五年裁量分别针对经营者和直接责任人员，后者因出口管制违法受刑罚时终身禁业，不随五年届满消失。"
     scopeNote := "只在两类直接责任人员范围内给出个人结论，其他人的终身禁业范围待核。两项禁业不相加。"
     assumptions := ["两项五年均从经营者处罚决定生效起算，至依法核定的五年末日止。"]
     externalFacts := ["经营者受罚及生效、计入期间、与经营者的责任关系、本人受刑罚的原因。"] },
   fun f =>
     let window := match f.effective, f.elapsed with
       | .established, some m => FactStatus.ofBool (decide (m ≤ 60))
       | _, _ => .undetermined
     match f.supervisor, f.otherResponsible with
     | .established, .established => ⟨window, .undetermined, .undetermined⟩
     | .established, _ | _, .established => ⟨window, window, f.criminal⟩
     | _, _ => ⟨window, .undetermined, .undetermined⟩⟩

theorem refusal_window (f : SanctionFacts) (m : Nat) :
    (restrictions.expected {f with elapsed := some m}).mayDecline = .established ↔
      f.effective = .established ∧ m < 61 := by
  rcases f with ⟨e, _, s, o, c⟩
  have limit : FactStatus.ofBool (decide (m ≤ 60)) = .established ↔ m < 61 := by
    by_cases h : m ≤ 60 <;> simp [FactStatus.ofBool, h] <;> omega
  cases s <;> cases o <;> cases e <;> simp [restrictions, limit]

theorem personnel_window (m : Nat) (c : FactStatus) :
    restrictions.expected ⟨.established, some m, .established, .negated, c⟩ =
      (if m < 61 then ⟨.established, .established, c⟩ else ⟨.negated, .negated, c⟩) ∧
    restrictions.expected ⟨.established, some m, .negated, .established, c⟩ =
      (if m < 61 then ⟨.established, .established, c⟩ else ⟨.negated, .negated, c⟩) := by
  by_cases h : m ≤ 60
  · have h' : m < 61 := by omega
    simp [restrictions, h, h', FactStatus.ofBool]
  · have h' : ¬ m < 61 := by omega
    simp [restrictions, h, h', FactStatus.ofBool]

theorem missing_clock (f : SanctionFacts) :
    (restrictions.expected {f with elapsed := none}).mayDecline = .undetermined ∧
    (restrictions.expected {f with elapsed := none}).mayBar = .undetermined := by
  rcases f with ⟨e, _, s, o, c⟩
  cases s <;> cases o <;> cases e <;> exact ⟨rfl, rfl⟩

theorem unresolved_roles (e c : FactStatus) (m : Option Nat) :
    (restrictions.expected ⟨e,m,.negated,.negated,c⟩).mustBarForLife = .undetermined ∧
    (restrictions.expected ⟨e,m,.established,.established,c⟩).mayBar = .undetermined ∧
    (restrictions.expected ⟨e,m,.established,.established,c⟩).mustBarForLife = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩


/-- 只对身份和刑罚已查明的自然人比较末句主语。候选均待核，不用于自动定案。 -/
@[legal_model] def lifeReadings : LegalModel
    (Interpretation.Candidate SanctionFacts × Interpretation.Candidate SanctionFacts) :=
  ⟨{ source := restrictions.reading.source
     methods := [.literal]
     conclusion := "末句可检验承接前列人员和独立以受刑罚者为主语两种假设。"
     scopeNote := "只比较终身禁业的触发范围，未核实有权解释，不对其他人员作处罚判断。"
     externalFacts := ["自然人与受罚经营者的关系及其刑罚原因。"] },
   let common : SanctionFacts → Prop := fun f =>
     f.criminal ≠ .undetermined ∧ f.supervisor ≠ .undetermined ∧
     f.otherResponsible ≠ .undetermined ∧
     ¬ (f.supervisor = .established ∧ f.otherResponsible = .established)
   let narrow : Interpretation.Candidate SanctionFacts :=
     { id := "listedPersonnel"
       provisionId := "cn_05_059#art39.1"
       methods := [.literal]
       basis := { kind := .statutoryText, sourceTitle := "中华人民共和国出口管制法",
                  scopeNote := "2020年通过文本第39条第1款末句。" }
       status := .unverified
       applies := common
       holds := fun f => (restrictions.expected f).mustBarForLife = .established }
   (narrow, { narrow with id := "criminalClause", holds := fun f => f.criminal = .established })⟩

/-- 只有刑罚事实已核且责任身份属于三个相容组合之一时，才比较候选。 -/
theorem comparison_domain (e c s o : FactStatus) (m : Option Nat) :
    lifeReadings.expected.1.applies ⟨e,m,s,o,c⟩ ↔
      c ≠ .undetermined ∧
        ((s = .established ∧ o = .negated) ∨ (s = .negated ∧ o = .established) ∨
         (s = .negated ∧ o = .negated)) := by
  cases c <;> cases s <;> cases o <;> simp [lifeReadings]

theorem life_scope_diverges (m : Option Nat) :
    let f : SanctionFacts := ⟨.established, m, .negated, .negated, .established⟩
    lifeReadings.expected.1.applies f ∧ lifeReadings.expected.2.applies f ∧
    ¬ lifeReadings.expected.1.holds f ∧ lifeReadings.expected.2.holds f ∧
    (restrictions.expected f).mustBarForLife = .undetermined := by
  simp [lifeReadings, restrictions]

/-- 各项及配套条例条号独立回归，防止条号错移而计算未变。 -/
example :
    let readings := [listProcedure.reading, temporary.reading, termCheck.reading,
      prohibition.reading, risks.reading, mustApply.reading, grounds.reading,
      trade.reading, removal.reading, customs.reading, restrictions.reading]
    readings.map (fun r => (r.source.provision.article.base,
      r.supporting.map fun s => s.source.provision.article.base)) =
      [(9, []), (9, []), (9, [12,12]), (10, []), (12, [12,12,12]), (12, [12,9]),
       (18, [18,18,18]), (18, [29]), (18, [18,30]), (19, [22]), (39, [])] := by rfl

end CnLaw.Semantics.ExportControl.Licensing
