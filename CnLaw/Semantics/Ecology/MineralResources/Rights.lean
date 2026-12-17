import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国矿产资源法》矿业权与作业许可
2024年修订，2025-07-01施行。先查出让与设立登记（17、22），再查计期、
续期、转采、保留与收回（24–26），最后区分免取权和作业前手续（28、29、33）。
按同一权利或同一次作业核实事实。仅核整年期间，未核定或矛盾的期间不作截断。
https://www.mee.gov.cn/ywgz/fgbz/fl/202511/t20251107_1132286.shtml
-/

namespace CnLaw.Semantics.MineralResources.Rights
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 第17条允许例外的依据类别。 -/
@[legal_model, legal_non_action] inductive Authority where
  | statute | regulation | council
  deriving DecidableEq, Repr

@[legal_model] def authorities : LegalModel (List Authority) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 17, "1"⟩,
       "矿业权应当通过招标、拍卖、挂牌等竞争性方式出让，法律、行政法规或者国务院规定可以通过协议出让或者其他方式设立的除外。"⟩
     methods := [.literal]
     conclusion := "协议出让或其他设立方式须有列明层级的规定允许。"
     scopeNote := "识别例外依据，不评价文件实际效力。" },
   [.statute, .regulation, .council]⟩

@[legal_model] def authorityTerms : LegalModel.EnumerationMapping authorities :=
  { entries := [("法律", [.statute]), ("行政法规", [.regulation]), ("国务院", [.council])] }

@[legal_model, legal_organization_use] def authorityRefs : OrganizationReferences authorityTerms :=
  ⟨fun a => if a = .council then some (.organization stateCouncilOrgId) else none⟩

/-- 出让方式分类，第三项以后仍允许外部核实其他竞争性方式。 -/
@[legal_model, legal_non_action] inductive MethodKind where
  | tender | auction | listing | agreement | other
  deriving DecidableEq, Repr

@[legal_model] def methodsListed : LegalModel (List MethodKind) :=
  ⟨{ source := authorities.reading.source
     methods := [.literal]
     conclusion := "前三种属于竞争性方式，协议和其他方式另查依据。"
     scopeNote := "其他方式不当然排除竞争性。" },
   [.tender, .auction, .listing, .agreement, .other]⟩

@[legal_model] def methodTerms : LegalModel.EnumerationMapping methodsListed :=
  { entries := [("招标", [.tender]), ("拍卖", [.auction]), ("挂牌", [.listing]),
                ("协议出让", [.agreement]), ("其他方式", [.other])] }

@[legal_model] def grant : LegalModel (MethodKind → FactStatus → (Authority → FactStatus) → FactStatus) :=
  ⟨{ source := authorities.reading.source
     methods := [.literal]
     conclusion := "竞争性方式满足本款，协议须有具体授权，其他方式可由竞争性或具体授权支持。"
     scopeNote := "只核方式，不推断出让权限、交易平台或合同效力。"
     externalFacts := ["其他方式的竞争性，各层级规定是否允许本次所用方式。"] },
   fun kind competitive allows =>
     let basis := authorities.expected.foldr (fun a r => (allows a).or r) .negated
     match kind with
     | .agreement => basis
     | .other => competitive.or basis
     | _ => .established⟩

theorem grant_routes (c : FactStatus) (f : Authority → FactStatus) :
    (grant.expected .agreement c f = .negated ↔
      f .statute = .negated ∧ f .regulation = .negated ∧ f .council = .negated) ∧
    grant.expected .other .established f = .established := by
  simp [grant, authorities, FactStatus.or_eq_negated_iff] <;> rfl

example : grant.expected .agreement .established (fun _ => .undetermined) = .undetermined ∧
    grant.expected .listing .negated (fun _ => .negated) = .established := by decide

/-- 仅查设立。依法记入登记簿与发放权利证书是两件事。 -/
@[legal_model] def creation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 22, "3"⟩,
       "矿业权的设立、变更、转让、抵押和消灭，经依法登记，发生效力；未经登记，不发生效力，法律另有规定的除外。"⟩
     supporting := [⟨⟨⟨.registered "cn_07_005", "2025-07-01", 22, "1"⟩,
       "设立矿业权的，应当向矿业权出让部门申请矿业权登记。符合登记条件的，矿业权出让部门应当将相关事项记载于矿业权登记簿，并向矿业权人发放矿业权证书。"⟩, .relatedProvision, "符合登记条件后的两项办理义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别核设立登记的生效效果与记簿发证两步是否齐备。"
     scopeNote := "符合登记条件的设立申请。法律另定未登记效果时转交另核，不判断合同。"
     externalFacts := ["依法记簿、已发矿业权证书、法律另定未登记效果。"] },
   fun entry issued special =>
     (match entry, special with
      | .established, _ => .established
      | .negated, .negated => .negated
      | _, _ => .undetermined, entry.and issued)⟩

theorem entry_controls (s i : FactStatus) :
    creation.expected .established .negated s = (.established, .negated) ∧
    creation.expected .negated i .negated = (.negated, .negated) ∧
    creation.expected .negated i .undetermined = (.undetermined, .negated) := by
  cases s <;> cases i <;> decide

/-! ## 探矿权的累计计期与届满
输入为同一权利已完成的续期次数、已经过的整年数和其中实际保留的整年数。
仅在这些期间可精确按整年表示时计算，未满整年的余数不得舍去。 -/

@[legal_model] def explorationYears : LegalModel (FactStatus → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 24, "1"⟩,
       "探矿权的期限为五年。探矿权期限届满，可以续期，续期最多不超过三次，每次期限为五年；续期时应当按照规定核减勘查区域面积。法律、行政法规另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "通常初期和每次续期各五年，三次在限内。"
     scopeNote := "仅求通常累计授予年数。另有规定、依据不清或次数不合通常规则均不输出年数。"
     externalFacts := ["是否另有适用的法律或行政法规，实际获准续期次数。"] },
   fun special count => match special, count with
     | .negated, some n => if n ≤ 3 then some (5 + 5 * n) else none
     | _, _ => none⟩

theorem ordinary_ceiling (n y : Nat) :
    (explorationYears.expected .negated (some n) = some y ↔ n ≤ 3 ∧ y = 5 + 5 * n) ∧
    (explorationYears.expected .negated (some n) = some y → y ≤ 20) := by
  simp only [explorationYears]
  split <;> simp_all <;> omega

theorem exceptional_or_missing (s : FactStatus) (n : Option Nat) :
    explorationYears.expected s n = none ↔
      s ≠ .negated ∨ n = none ∨ ∃ k, n = some k ∧ 4 ≤ k := by
  cases s <;> cases n <;> simp [explorationYears] <;> omega

example : [0, 2, 3, 4].map (fun n => explorationYears.expected .negated (some n)) =
    [some 5, some 15, some 20, none] := by decide

@[legal_model] def reached :
    LegalModel (Option Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 25, "2"⟩,
       "为了公共利益的需要，或者因不可抗力或者其他特殊情形，探矿权暂时不能转为采矿权的，探矿权人可以申请办理探矿权保留，原矿业权出让部门应当为其办理。探矿权保留期间，探矿权期限中止计算。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨explorationYears.reading.source, .relatedProvision, "累计授予期可用通常年数或另核的特别年数。"⟩]
     conclusion := "实际保留期间不计入探矿权期限。累计计入时间达到授予期时已到达期限终点。"
     scopeNote := "核至届满界点或以后，不计算具体日期，不判断权利是否已经消灭。"
     externalFacts := ["授予期、经过期、其中依法保留的期间。"] },
   fun term elapsed held => match term, elapsed, held with
     | some t, some e, some h =>
       if t = 0 ∨ e < h then .undetermined else .ofBool (decide (t + h ≤ e))
     | _, _, _ => .undetermined⟩

theorem clock_unknown (t e h : Option Nat) :
    reached.expected t e h = .undetermined ↔
      t = none ∨ e = none ∨ h = none ∨ t = some 0 ∨
        ∃ a b, e = some a ∧ h = some b ∧ a < b := by
  cases t <;> cases e <;> cases h <;> simp [reached, FactStatus.ofBool] <;>
    split <;> simp_all <;> omega

theorem suspended_endpoint (h : Nat) :
    let t := explorationYears.expected .negated (some 3)
    reached.expected t (some (19 + h)) (some h) = .negated ∧
    reached.expected t (some (20 + h)) (some h) = .established ∧
    reached.expected t (some (21 + h)) (some h) = .established := by
  simp [reached, explorationYears, FactStatus.ofBool] <;> omega

/-- 未开展也属于没有实质性工作。正当理由须针对该欠缺。 -/
@[legal_model] def refusal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 24, "2"⟩,
       "探矿权人应当按照探矿权出让合同的约定及时开展勘查工作，并每年向原矿业权出让部门报告有关情况；无正当理由未开展或者未实质性开展勘查工作的，探矿权期限届满时不予续期。"⟩
     methods := [.literal]
     conclusion := "到达届满点、缺少实质勘查且无正当理由才触发本款不予续期。"
     scopeNote := "仅查这一拒绝事由。未触发不等于获准续期，年度报告另核。"
     externalFacts := ["是否到达届满点、是否有实质工作、是否有正当理由。"] },
   fun due work justified => due.and (work.not.and justified.not)⟩

theorem refusal_iff (d w j : FactStatus) :
    refusal.expected d w j = .established ↔
      d = .established ∧ w = .negated ∧ j = .negated := by
  cases d <;> cases w <;> cases j <;> decide

/-- 在届满节点合查通常次数与工作条件，不代替申请、核减和批准。
已续三次是有效历史，但不再有通常名额。超出三次的历史不套用普通规则。 -/
@[legal_model] def renewalScreen : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := explorationYears.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨refusal.reading.source, .relatedProvision, "无正当理由欠缺实质工作时不得续期。"⟩]
     conclusion := "普通规则下尚有次数且未触发工作欠缺事由才通过这两项。"
     scopeNote := "仅核届满节点。特别规定下仍可单查第二款事由。"
     externalFacts := ["特别规定、此前续期次数、实质勘查、正当理由。"] },
   fun special count work reason =>
     match explorationYears.expected special count, count with
     | some _, some n =>
       (FactStatus.ofBool (decide (n < 3))).and (refusal.expected .established work reason).not
     | _, _ => .undetermined⟩

theorem renewal_boundary (w j : FactStatus) :
    (renewalScreen.expected .negated (some 2) w j = .established ↔
      w = .established ∨ j = .established) ∧
    renewalScreen.expected .negated (some 3) w j = .negated ∧
    renewalScreen.expected .negated (some 4) w j = .undetermined ∧
    renewalScreen.expected .established (some 3) w j = .undetermined ∧
    renewalScreen.expected .negated none w j = .undetermined := by
  cases w <;> cases j <;> decide

theorem suspension_delays_review (h : Nat) (work reason : FactStatus) :
    refusal.expected (reached.expected (some 5) (some (5 + h)) (some (h + 1))) work reason = .negated ∧
    refusal.expected (reached.expected (some 5) (some (6 + h)) (some (h + 1))) work reason =
      work.not.and reason.not := by
  have a : reached.expected (some 5) (some (5 + h)) (some (h + 1)) = .negated := by
    simp only [reached]
    split
    · omega
    · simp [FactStatus.ofBool] <;> split <;> simp_all <;> omega
  have b : reached.expected (some 5) (some (6 + h)) (some (h + 1)) = .established := by
    simp only [reached]
    split
    · omega
    · simp [FactStatus.ofBool] <;> split <;> simp_all <;> omega
  rw [a, b]
  cases work <;> cases reason <;> decide

/-- 采矿权的单期年数上限和届满续期条件分别核定。 -/
@[legal_model] def mining : LegalModel
    (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 24, "3"⟩,
       "采矿权的期限结合矿产资源储量和矿山建设规模确定，最长不超过三十年。采矿权期限届满，登记的开采区域内仍有可供开采的矿产资源的，可以续期；法律、行政法规另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "单期不超过三十年。普通续期须届满且登记区内尚有可采资源。"
     scopeNote := "不确定具体授予年数，不以单期上限限制续期后的累计长度。"
     externalFacts := ["按储量与建设规模核定的整年期、届满、区内剩余可采资源、续期另有规定。"] },
   fun years due remains special =>
     let cap := match years with
       | none | some 0 => FactStatus.undetermined
       | some n => .ofBool (decide (n ≤ 30))
     (cap, if special = .negated then due.and remains else .undetermined)⟩

theorem mining_limits (d r s : FactStatus) (n : Nat) :
    (mining.expected none d r s).1 = .undetermined ∧
    (mining.expected (some 0) d r s).1 = .undetermined ∧
    ((mining.expected (some (n+1)) d r s).1 = .established ↔ n < 30) ∧
    ((mining.expected (some (n+1)) d r s).2 = .established ↔
      s = .negated ∧ d = .established ∧ r = .established) := by
  cases s <;> simp [mining, FactStatus.and_eq_established_iff, FactStatus.ofBool] <;>
    split <;> simp_all <;> omega

example (d r s : FactStatus) :
    [29, 30, 31].map (fun n => (mining.expected (some n) d r s).1) =
      [.established, .established, .negated] := by rfl

@[legal_model] def lapse : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 24, "4"⟩,
       "期限届满未申请续期或者依法不予续期的，矿业权消灭。"⟩
     methods := [.literal]
     conclusion := "届满时未申请或依法不予续期，分别构成消灭事由。"
     scopeNote := "仅核法定事由，不推断注销登记完成。无申请却有针对该申请的拒绝决定时待核。"
     externalFacts := ["届满、申请续期、对该申请依法不予续期。"] },
   fun due applied denied =>
     match applied, denied with
     | .negated, .established => .undetermined
     | _, _ => due.and (applied.not.or denied)⟩

theorem expiry_routes (d a r : FactStatus) :
    lapse.expected d .negated .established = .undetermined ∧
    (lapse.expected d a r = .established ↔ d = .established ∧
      ((a = .negated ∧ r ≠ .established) ∨ (a ≠ .negated ∧ r = .established))) := by
  cases d <;> cases a <;> cases r <;> decide

@[legal_model] def conversion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 25, "1"⟩,
       "探矿权人探明可供开采的矿产资源后可以在探矿权期限内申请将其探矿权转为采矿权；法律、行政法规另有规定的除外。原矿业权出让部门应当与该探矿权人签订采矿权出让合同，设立采矿权。"⟩
     methods := [.literal]
     conclusion := "普通路径要求探明可采资源且在权利期限内提出申请。"
     scopeNote := "仅核探矿权人申请资格。合同签订例外与采矿权设立登记另核。"
     externalFacts := ["已探明可采资源、尚在期内、法律或行政法规另有规定。"] },
   fun found within special => if special = .negated then found.and within else .undetermined⟩

@[legal_model] structure Obstacle where
  /-- 分别核实各原因与暂不能转采之间的因果关系。 -/
  publicNeed : FactStatus
  forceMajeure : FactStatus
  otherSpecial : FactStatus
  temporary : FactStatus

@[legal_model] def retention : LegalModel (Obstacle → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := reached.reading.source
     methods := [.literal]
     conclusion := "有列举原因导致暂不能转采可申请保留，提出该申请才触发原出让部门办理义务。"
     scopeNote := "对象为探矿权人。保留申请、应予办理均不直接作为实际保留期间。"
     externalFacts := ["暂时不能转采、对应原因、已申请保留。"] },
   fun o requested =>
     let eligible := o.temporary.and (o.publicNeed.or (o.forceMajeure.or o.otherSpecial))
     (eligible, eligible.and requested)⟩

theorem conversion_and_retention (f w s a : FactStatus) :
    (conversion.expected f w s = .established ↔
      s = .negated ∧ f = .established ∧ w = .established) ∧
    (retention.expected ⟨.negated, .established, .negated, .established⟩ a =
      (.established, a)) := by
  cases s <;> simp [conversion, FactStatus.and_eq_established_iff] <;> cases a <;> decide

example (p m o a : FactStatus) :
    retention.expected ⟨p, m, o, .negated⟩ a = (.negated, .negated) := by rfl

/-- 先核原部门依法收回的权限，再对已经发生的本款收回核补偿义务。 -/
@[legal_model] def recovery : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 26, "1"⟩,
       "矿业权期限届满前，为了公共利益的需要，原矿业权出让部门可以依法收回矿业权；矿业权被收回的，应当依法给予公平、合理的补偿。"⟩
     methods := [.literal]
     conclusion := "期前、公共利益需要及原出让部门共同限定收回权限，实际收回触发公平合理补偿。"
     scopeNote := "只核本款。主体、时点或原因不符时不能据此免除实际收回后的责任。"
     externalFacts := ["届满前、公共利益需要、原出让部门、实际收回。"] },
   fun early need original taken =>
     let power := early.and (need.and original)
     (power, if power = .established then taken else .undetermined)⟩

theorem recovery_boundary (e n o t : FactStatus) :
    ((recovery.expected e n o t).2 = .established ↔
      (e = .established ∧ n = .established ∧ o = .established) ∧ t = .established) ∧
    (recovery.expected e n .negated t).2 = .undetermined := by
  cases e <;> cases n <;> cases o <;> cases t <;> decide

/-! ## 两类免取权规则
第28、29条第三项均按已经核实适用的规定判断。未查到依据不等于证实没有依据。 -/
@[legal_model, legal_non_action] inductive RuleIssuer where
  | council | resourcesDepartment
  deriving DecidableEq, Repr

@[legal_model] def issuers28 : LegalModel (List RuleIssuer) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 28, "1.3"⟩,
       "（三）国务院和国务院自然资源主管部门规定的其他情形。"⟩
     methods := [.literal]
     conclusion := "核对本项所列规定来源。"
     scopeNote := "须有适用于本条具体活动的其他情形规定，机关身份本身不创设例外。" },
   [.council, .resourcesDepartment]⟩

@[legal_model] def issuerTerms28 : LegalModel.EnumerationMapping issuers28 :=
  { entries := [("国务院", [.council]), ("国务院自然资源主管部门", [.resourcesDepartment])] }

@[legal_model, legal_organization_use] def issuerRefs28 : OrganizationReferences issuerTerms28 :=
  ⟨fun a => if a = .council then some (.organization stateCouncilOrgId) else none⟩

@[legal_model] def issuers29 : LegalModel (List RuleIssuer) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 29, "1.3"⟩,
       "（三）国务院和国务院自然资源主管部门规定的其他情形。"⟩
     methods := [.literal]
     conclusion := "核对本项所列规定来源。"
     scopeNote := "须有适用于本条具体活动的其他情形规定，机关身份本身不创设例外。" },
   [.council, .resourcesDepartment]⟩

@[legal_model] def issuerTerms29 : LegalModel.EnumerationMapping issuers29 :=
  { entries := [("国务院", [.council]), ("国务院自然资源主管部门", [.resourcesDepartment])] }

@[legal_model, legal_organization_use] def issuerRefs29 : OrganizationReferences issuerTerms29 :=
  ⟨fun a => if a = .council then some (.organization stateCouncilOrgId) else none⟩

@[legal_model] structure Survey where
  stateFunded : FactStatus
  miningHolder : FactStatus
  inRegisteredArea : FactStatus
  neededForMining : FactStatus
  otherBasis : RuleIssuer → FactStatus

@[legal_model] def noExplorationRightNeeded : LegalModel (Survey → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 28, "1"⟩,
       "有下列情形之一的，无需取得探矿权："⟩
     supporting := [
       ⟨⟨⟨.registered "cn_07_005", "2025-07-01", 28, "1.1"⟩,
       "（一）国家出资勘查矿产资源；"⟩, .relatedProvision, "国家出资路径。"⟩,
       ⟨⟨⟨.registered "cn_07_005", "2025-07-01", 28, "1.2"⟩,
       "（二）采矿权人在登记的开采区域内为开采活动需要进行勘查；"⟩, .relatedProvision, "采矿权人、区域、目的须同时符合。"⟩,
       ⟨issuers28.reading.source, .relatedProvision, "另核适用规定。"⟩]
     methods := [.literal]
     conclusion := "任一项成立即免取探矿权。"
     scopeNote := "只判断勘查所需权利。深部、上部等另有规定的情形从第三项核入。"
     externalFacts := ["国家出资的法定属性、采矿权人身份、登记范围、开采需要、另有规定。"] },
   fun x =>
     let other := issuers28.expected.foldr (fun a r => (x.otherBasis a).or r) .negated
     x.stateFunded.or ((x.miningHolder.and (x.inRegisteredArea.and x.neededForMining)).or other)⟩

theorem survey_inside (m i n : FactStatus) :
    noExplorationRightNeeded.expected ⟨.negated, m, i, n, fun _ => .negated⟩ = .established ↔
      m = .established ∧ i = .established ∧ n = .established := by
  cases m <;> cases i <;> cases n <;> decide

example (x : Survey) :
    noExplorationRightNeeded.expected { x with stateFunded := .established } = .established := by rfl

@[legal_model, legal_non_action] inductive Material where
  | sand | stone | clay
  deriving DecidableEq, Repr

@[legal_model] def materials1 : LegalModel (List Material) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 29, "1.1"⟩,
       "（一）个人为生活自用采挖只能用作普通建筑材料的砂、石、黏土；"⟩
     methods := [.literal]
     conclusion := "三类材料还须只能用作普通建筑材料。"
     scopeNote := "仅本项的材料范围，另核用途与主体。" },
   [.sand, .stone, .clay]⟩

@[legal_model] def materialTerms1 : LegalModel.EnumerationMapping materials1 :=
  { entries := [("砂", [.sand]), ("石", [.stone]), ("黏土", [.clay])] }

@[legal_model] def materials2 : LegalModel (List Material) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 29, "1.2"⟩,
       "（二）建设项目施工单位在批准的作业区域和建设工期内，因施工需要采挖只能用作普通建筑材料的砂、石、黏土；"⟩
     methods := [.literal]
     conclusion := "三类材料还须只能用作普通建筑材料。"
     scopeNote := "仅本项的材料范围，另核用途与主体。" },
   [.sand, .stone, .clay]⟩

@[legal_model] def materialTerms2 : LegalModel.EnumerationMapping materials2 :=
  { entries := [("砂", [.sand]), ("石", [.stone]), ("黏土", [.clay])] }

/-- 每次核一类采挖对象。混合采挖须按材料分开核实。 -/
@[legal_model] structure Dig where
  material : Material → FactStatus
  buildingOnly : FactStatus
  individual : FactStatus
  domesticUse : FactStatus
  contractor : FactStatus
  approvedArea : FactStatus
  duringConstruction : FactStatus
  constructionNeed : FactStatus
  otherBasis : RuleIssuer → FactStatus

/-- 分别给出免取采矿权与第二款监管义务的触发情况。 -/
@[legal_model] def extraction : LegalModel (Dig → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 29, "1"⟩,
       "有下列情形之一的，无需取得采矿权："⟩
     supporting := [
       ⟨materials1.reading.source, .relatedProvision, "个人生活自用。"⟩,
       ⟨materials2.reading.source, .relatedProvision, "施工单位在批准区域和工期内因施工需要采挖。"⟩,
       ⟨issuers29.reading.source, .relatedProvision, "另有依据的情形。"⟩,
       ⟨⟨⟨.registered "cn_07_005", "2025-07-01", 29, "2"⟩,
       "有前款第一项、第二项规定情形的，应当遵守省、自治区、直辖市规定的监督管理要求。"⟩, .relatedProvision, "省级监督管理要求仅由前两项在本款触发。"⟩]
     methods := [.literal, .systematic]
     conclusion := "先分别核对前两项，再合并第三项判断免取权。个人和施工单位身份相互冲突时待核。"
     scopeNote := "第二项输出仅指本条第二款，不排除其他监管义务。"
     externalFacts := ["材料类别及用途限制、主体、自用、批准区域、工期、施工需要与其他规定。"] },
   fun x =>
     let fits := fun (ms : List Material) =>
       x.buildingOnly.and (ms.foldr (fun a r => (x.material a).or r) .negated)
     let home := x.individual.and (x.domesticUse.and (fits materials1.expected))
     let site := x.contractor.and (x.approvedArea.and (x.duringConstruction.and
       (x.constructionNeed.and (fits materials2.expected))))
     let localDuty := home.or site
     let other := issuers29.expected.foldr (fun a r => (x.otherBasis a).or r) .negated
     if x.individual = .established ∧ x.contractor = .established then
       (.undetermined, .undetermined)
     else (localDuty.or other, localDuty)⟩

theorem construction_limits (area time need only : FactStatus) :
    (extraction.expected ⟨fun k => .ofBool (decide (k = .stone)), only, .negated, .negated,
      .established, area, time, need, fun _ => .negated⟩).1 = .established ↔
      area = .established ∧ time = .established ∧ need = .established ∧ only = .established := by
  cases area <;> cases time <;> cases need <;> cases only <;> decide

theorem separate_supervision (x : Dig) :
    extraction.expected { x with
      individual := .negated, contractor := .negated,
      otherBasis := fun _ => .established } = (.established, .negated) ∧
    extraction.expected { x with individual := .established, contractor := .established } =
      (.undetermined, .undetermined) := by constructor <;> rfl

example (x : Dig) :
    extraction.expected { x with
      individual := .established, contractor := .negated,
      domesticUse := .established, material := fun k => .ofBool (decide (k = .clay)), buildingOnly := .established } =
      (.established, .established) := by rfl

/-! ## 第33条
首句以取得相应权利的矿业权人为主体。后段禁令分别按承接该主体、
以及独立约束所有作业者两种文义假说检验。仅问无证禁令是否命中。 -/

@[legal_model, legal_non_action] inductive Permit where
  | survey | mining
  deriving DecidableEq, Repr

@[legal_model] def permits : LegalModel (List Permit) :=
  ⟨{ source := ⟨⟨.registered "cn_07_005", "2025-07-01", 33, "1"⟩,
       "矿业权人依照本法有关规定取得矿业权后，进行矿产资源勘查、开采作业前，应当按照矿业权出让合同以及相关标准、技术规范等，分别编制勘查方案、开采方案，报原矿业权出让部门批准，取得勘查许可证、采矿许可证；未取得许可证的，不得进行勘查、开采作业。"⟩
     methods := [.literal]
     conclusion := "勘查与采矿各有相应的许可证。"
     scopeNote := "按本次作业选择相应证种，矿业权证书不替代许可证。" },
   [.survey, .mining]⟩

@[legal_model] def permitTerms : LegalModel.EnumerationMapping permits :=
  { entries := [("勘查许可证", [.survey]), ("采矿许可证", [.mining])] }

/-- 已取得权利者的作业前核查。prepared 与 approved 针对同一相应方案。 -/
@[legal_model] def preflight :
    LegalModel (Permit → FactStatus → FactStatus → (Permit → FactStatus) → FactStatus) :=
  ⟨{ source := permits.reading.source
     methods := [.literal]
     conclusion := "相应方案依约依规编制、获原出让部门批准并取得对应许可，才满足本款作业前要求。"
     scopeNote := "仅限已取得相应矿业权、适用一般程序的权利人。不要求分次申请，不评价其他开工条件。"
     externalFacts := ["对应证种、合规编制、获批、作业前各证持有情况。"] },
   fun kind prepared approved has => prepared.and (approved.and (has kind))⟩

theorem registration_without_permit (p a : FactStatus) :
    (creation.expected .established .established .negated).1 = .established ∧
    preflight.expected .mining p a (fun k => .ofBool (decide (k = .survey))) = .negated := by
  cases p <;> cases a <;> decide

theorem prerequisites (k : Permit) (p a : FactStatus) (h : Permit → FactStatus) :
    preflight.expected k p a h = .established ↔
      p = .established ∧ a = .established ∧ h k = .established := by
  simp [preflight, FactStatus.and_eq_established_iff]

/-- extend 表示假设后段独立适用于免取权且未持相应权者。未选读法时保留未决。 -/
@[legal_model] def unlicensed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := permits.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨noExplorationRightNeeded.reading.source, .relatedProvision, "免探矿权。"⟩,
       ⟨extraction.reading.source, .relatedProvision, "免采矿权。"⟩]
     conclusion := "持相应权者适用无证禁令。免取且未持相应权者分读后段是否延伸，其他未持权者另核。"
     scopeNote := "两种文义假说不代表有权解释。未命中本款不代表许可作业。"
     externalFacts := ["是否持有相应权、是否免取该权、是否持相应许可证。"] },
   fun extend holder exempt licensed =>
     match holder, exempt with
     | .established, _ => licensed.not
     | .negated, .established => extend.and licensed.not
     | _, _ => .undetermined⟩

/-- 国家出资勘查和个人生活自用采砂各提供一个见证。两种假说对持权人一致。 -/
theorem exempt_divergence :
    Interpretation.DisagreeOn
      (fun x : Survey => noExplorationRightNeeded.expected x = .established)
      (fun x => unlicensed.expected .established .negated
        (noExplorationRightNeeded.expected x) .negated = .established)
      (fun x => unlicensed.expected .negated .negated
        (noExplorationRightNeeded.expected x) .negated = .established) ∧
    Interpretation.DisagreeOn
      (fun y : Dig => (extraction.expected y).1 = .established)
      (fun y => unlicensed.expected .established .negated
        (extraction.expected y).1 .negated = .established)
      (fun y => unlicensed.expected .negated .negated
        (extraction.expected y).1 .negated = .established) ∧
    (∀ r e, unlicensed.expected r .established e .negated = .established) ∧
    unlicensed.expected .undetermined .negated .established .negated = .undetermined := by
  refine ⟨⟨⟨.established, .negated, .negated, .negated, fun _ => .negated⟩, ?_⟩,
    ⟨⟨fun k => .ofBool (decide (k = .sand)), .established, .established, .established,
      .negated, .negated, .negated, .negated, fun _ => .negated⟩, ?_⟩, ?_, rfl⟩
  · decide
  · decide
  · intros; rfl

-- 防止把依据层级同主管部门混同，或把条号变异误当成计算结果不变。
example :
    authorityRefs.referent .council = some (.organization stateCouncilOrgId) ∧
    issuerRefs28.referent .council = some (.organization stateCouncilOrgId) ∧
    issuerRefs29.referent .council = some (.organization stateCouncilOrgId) ∧
    issuerRefs28.referent .resourcesDepartment = none ∧
    issuerRefs29.referent .resourcesDepartment = none := by decide

example :
    [authorities.reading, creation.reading, explorationYears.reading, reached.reading,
     refusal.reading, mining.reading, lapse.reading, conversion.reading, recovery.reading,
     issuers28.reading, issuers29.reading, noExplorationRightNeeded.reading,
     materials1.reading, materials2.reading, extraction.reading, permits.reading].map
       (fun r => r.source.provision.article) =
    [17, 22, 24, 25, 24, 24, 24, 25, 26, 28, 29, 28, 29, 29, 29, 33] := by rfl

example :
    [creation.reading, noExplorationRightNeeded.reading, extraction.reading].map
      (fun r => r.supporting.map (fun item => item.source.provision.article)) =
    [[22], [28, 28, 28], [29, 29, 29, 29]] := by rfl

end CnLaw.Semantics.MineralResources.Rights
