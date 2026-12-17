import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 有限合伙的五种约定边界

《中华人民共和国合伙企业法》2006-08-27 修订，2007-06-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html

第69条核有限合伙企业的利润分配禁令，第70至72条核有限合伙人的三项许可。
第73条将协议条件与逐一提前通知并列。限同一家依法设立的有限合伙企业。
只查这些条文的局部条件，不判定合同效力或其他合伙人的优先购买权。
-/

namespace CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms
open CnLaw CnLaw.Organization

@[legal_auxiliary "在本专题的三值析取证明中拆分已证成的备选事实"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "把本专题中已证成的否定条件还原为有证据支持的否定事实"]
private theorem not_yes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_source] def priorityText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 60, "1"⟩
  quotation := "有限合伙企业及其合伙人适用本章规定；本章未作规定的，适用本法第二章第一节至第五节关于普通合伙企业及其合伙人的规定。"

@[legal_source] def profitText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 69, "1"⟩
  quotation := "有限合伙企业不得将全部利润分配给部分合伙人；但是，合伙协议另有约定的除外。"

/-- 对同一分配方案计数。总人数含普通和有限合伙人，受分配人数按实际受益人去重。
受益人数与合伙人名册明显矛盾时，部分合伙人这一要件待查。 -/
@[legal_model] def profitBar :
    LegalModel (Nat → Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := profitText
     methods := [.literal, .systematic]
     supporting := [⟨priorityText, .relatedProvision, "第三章已专门规定有限合伙的利润分配例外。"⟩]
     conclusion := "全部利润给部分合伙人且无相反约定，触发第69条禁止。"
     scopeNote := "限有利润且有受益人的分配方案。排除本条禁止不代表分配合法，不延伸至亏损分担。"
     externalFacts := ["全体合伙人数和受益合伙人数", "是否分配全部利润", "是否另有适用约定"] },
   fun total recipients allProfit contrary =>
     allProfit.and (contrary.not.and
       (if recipients = 0 ∨ total < recipients then .undetermined
        else FactStatus.ofBool (decide (recipients < total))))⟩

theorem profit_bar_iff (n r : Nat) (a c : FactStatus) :
    profitBar.expected n r a c = .established ↔
      a = .established ∧ c = .negated ∧ 0 < r ∧ r < n := by
  simp only [profitBar, FactStatus.and_eq_established_iff, not_yes]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  split
  · simp
    omega
  · by_cases h : r < n <;> simp [FactStatus.ofBool, h] <;> omega

theorem profit_scope (n : Nat) (h : 0 < n) :
    profitBar.expected (n+1) n .established .negated = .established ∧
    profitBar.expected (n+1) n .established .established = .negated ∧
    profitBar.expected (n+1) n .negated .negated = .negated := by
  refine ⟨(profit_bar_iff ..).mpr ⟨rfl, rfl, h, by omega⟩, ?_, ?_⟩ <;> rfl

theorem malformed_profit_tally (n r : Nat) (h : r = 0 ∨ n < r) :
    profitBar.expected n r .established .negated = .undetermined := by
  simp [profitBar, h, FactStatus.not, FactStatus.and]

@[legal_source] def dealingText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 70, "1"⟩
  quotation := "有限合伙人可以同本有限合伙企业进行交易；但是，合伙协议另有约定的除外。"

@[legal_source] def competitionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 71, "1"⟩
  quotation := "有限合伙人可以自营或者同他人合作经营与本有限合伙企业相竞争的业务；但是，合伙协议另有约定的除外。"

@[legal_source] def pledgeText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 72, "1"⟩
  quotation := "有限合伙人可以将其在有限合伙企业中的财产份额出质；但是，合伙协议另有约定的除外。"

/-- 逐事项核定另有约定及其在本案中的效果。约定可能附条件，
第二项表示适用该约定后拟议行为是否被允许。 -/
@[legal_model] structure Term where
  variesDefault : FactStatus
  allowedUnderTerm : FactStatus

/-- 分别代入同本企业交易、竞争业务或本企业份额出质的约定。
确认无另约时才直接适用法定许可，存在另约则按其内容，是否另约不清则待核。 -/
@[legal_model] def termPermission : LegalModel (Term → FactStatus) :=
  ⟨{ source := dealingText
     methods := [.literal, .systematic]
     supporting := [⟨competitionText, .relatedProvision, "第71条对竞争业务采取相同的许可与另约结构。"⟩,
       ⟨pledgeText, .relatedProvision, "第72条对份额出质采取相同结构。"⟩,
       ⟨priorityText, .relatedProvision, "这些事项在第三章已有专门规定。"⟩]
     conclusion := "第70至72条逐项允许另约，存在约定本身不能推出本次行为被禁止。"
     scopeNote := "限有限合伙人。未决的另约存在性不按无约定处理。"
     externalFacts := ["针对该事项是否另有有效约定", "适用该项约定后的许可判断"] },
   fun t => match t.variesDefault with
     | .negated => .established
     | .established => t.allowedUnderTerm
     | .undetermined => .undetermined⟩

theorem permission_iff (t : Term) :
    termPermission.expected t = .established ↔
      t.variesDefault = .negated ∨
      (t.variesDefault = .established ∧ t.allowedUnderTerm = .established) := by
  rcases t with ⟨v, a⟩
  cases v <;> cases a <;> decide

theorem uncertain_clause (a : FactStatus) :
    termPermission.expected ⟨.negated, a⟩ = .established ∧
    termPermission.expected ⟨.undetermined, a⟩ = .undetermined := by
  constructor <;> rfl

/-- 并排核对三项提案，各自使用自己的条款。竞争方式须分别核实，
竞争条款的适用效果以本次具体方式为准。 -/
@[legal_model] def proposals : LegalModel
    (Term → Term → Term → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := competitionText
     methods := [.literal, .systematic]
     supporting := [⟨dealingText, .relatedProvision, "第一项是有限合伙人同本企业交易。"⟩,
       ⟨pledgeText, .relatedProvision, "第三项是有限合伙人以其在该企业的财产份额出质。"⟩]
     conclusion := "三项许可各看本项另约。自营或与他人合作经营竞争业务均纳入第二项。"
     scopeNote := "第二项否定也可能是没有竞争行为。交易许可不产生代表权，出质许可不等于设立质权。"
     externalFacts := ["本企业交易、竞争、份额出质各自的条款及适用结果", "自营或合作经营竞争业务"] },
   fun trade competition pledge solo joint =>
     (termPermission.expected trade, (solo.or joint).and (termPermission.expected competition),
       termPermission.expected pledge)⟩

theorem competition_iff (t c p : Term) (s j : FactStatus) :
    (proposals.expected t c p s j).2.1 = .established ↔
      (s = .established ∨ j = .established) ∧
      (c.variesDefault = .negated ∨
        (c.variesDefault = .established ∧ c.allowedUnderTerm = .established)) := by
  simp only [proposals, FactStatus.and_eq_established_iff, or_yes, permission_iff]

theorem trade_terms_independent (t t' c p : Term) (s j : FactStatus) :
    (proposals.expected t c p s j).2 = (proposals.expected t' c p s j).2 := by rfl

theorem pledge_terms_independent (t c p p' : Term) (s j : FactStatus) :
    (proposals.expected t c p s j).1 = (proposals.expected t c p' s j).1 ∧
    (proposals.expected t c p s j).2.1 = (proposals.expected t c p' s j).2.1 := by
  constructor <;> rfl

theorem mixed_terms :
    let openTerm : Term := ⟨.negated, .undetermined⟩
    let conditionalYes : Term := ⟨.established, .established⟩
    let restricted : Term := ⟨.established, .negated⟩
    proposals.expected restricted openTerm conditionalYes .negated .established =
      (.negated, .established, .established) ∧
    proposals.expected openTerm conditionalYes restricted .established .negated =
      (.established, .established, .negated) := by decide

@[legal_source] def transferText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 73, "1"⟩
  quotation := "有限合伙人可以按照合伙协议的约定向合伙人以外的人转让其在有限合伙企业中的财产份额，但应当提前三十日通知其他合伙人。"

/-- 名册中每一其他合伙人占一行。天数为该次通知在拟转让前依法核定的提前日数。
未通知与已经通知但无法查清日数必须分开。 -/
@[legal_model] structure Notice where
  given : FactStatus
  daysAhead : Option Nat

@[legal_model] def timely : LegalModel (Notice → FactStatus) :=
  ⟨{ source := transferText
     methods := [.literal]
     conclusion := "向该合伙人通知且至少提前三十日，才满足对该人的通知要求。"
     scopeNote := "核定日数由外部输入，转让当日或之后通知的提前日数按零计。"
     externalFacts := ["该其他合伙人是否获通知", "依法核定的提前日数"] },
   fun r => r.given.and (match r.daysAhead with
     | none => .undetermined
     | some d => FactStatus.ofBool (decide (30 ≤ d)))⟩

theorem timely_iff (r : Notice) :
    timely.expected r = .established ↔
      r.given = .established ∧ ∃ d, r.daysAhead = some d ∧ 30 ≤ d := by
  rcases r with ⟨g, _ | d⟩
  · simp [timely, FactStatus.and_eq_established_iff]
  · by_cases h : 30 ≤ d <;> simp [timely, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

/-- 限向合伙人以外的人转让本企业份额。约定符合性、名册完整性与逐人通知独立核验。
空表不能产生全部通知的结论，缺项不抹去已知迟延。 -/
@[legal_model] def outsideTransfer :
    LegalModel (FactStatus → FactStatus → List Notice → FactStatus) :=
  ⟨{ source := transferText
     methods := [.literal, .systematic]
     supporting := [⟨priorityText, .relatedProvision, "仅检验第三章专门规定的对外转让要件。"⟩]
     conclusion := "依约对外转让仍须提前三十日通知其他合伙人，逐人核验。"
     scopeNote := "名册待补本身仅留下不确定性。协议缺漏时适用规则、通知瑕疵效力及优先购买另查。"
     externalFacts := ["拟转让是否依约", "记录是否逐一覆盖全部其他合伙人", "每个人的通知及提前日数"] },
   fun compliant complete rows =>
     compliant.and ((if rows.isEmpty || complete != .established
       then FactStatus.undetermined else .established).and
         (FactStatus.all (rows.map timely.expected)))⟩

theorem transfer_iff (a c : FactStatus) (xs : List Notice) :
    outsideTransfer.expected a c xs = .established ↔
      a = .established ∧ (xs ≠ [] ∧ c = .established) ∧
        ∀ r ∈ xs, r.given = .established ∧ ∃ d, r.daysAhead = some d ∧ 30 ≤ d := by
  cases xs <;> cases c <;>
    simp [outsideTransfer, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
      timely_iff]

theorem transfer_days :
    outsideTransfer.expected .established .established
      [⟨.established, some 31⟩, ⟨.established, some 30⟩] = .established ∧
    outsideTransfer.expected .established .established
      [⟨.established, some 31⟩, ⟨.established, some 29⟩] = .negated := by decide

theorem missing_vs_no_notice :
    outsideTransfer.expected .established .established [⟨.established, none⟩] = .undetermined ∧
    outsideTransfer.expected .established .established [⟨.negated, none⟩] = .negated ∧
    outsideTransfer.expected .established .established [] = .undetermined := by decide

theorem incomplete_register :
    outsideTransfer.expected .established .negated [⟨.established, some 30⟩] = .undetermined ∧
    outsideTransfer.expected .established .negated [⟨.established, some 29⟩] = .negated := by
  decide

theorem notice_cannot_cure (c : FactStatus) (xs : List Notice) :
    outsideTransfer.expected .negated c xs = .negated := by rfl

end CnLaw.Semantics.CivilCommercial.Partnership.LimitedPartnerTerms
