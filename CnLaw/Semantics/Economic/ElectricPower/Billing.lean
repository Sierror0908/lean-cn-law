import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国电力法（2018-12-29 第三次修正并施行）电价与电费
国家能源局原文 https://www.nea.gov.cn/2021-01/01/c_136723002.htm

先核对第33、43、44条的行为和例外，再依第66条明列的三类行为核验处理方案。
事实均用三值表示。未核实不等于否定。金额为整数分，违法收取额由外部核定。
-/
namespace CnLaw.Semantics.ElectricPower.Billing
open CnLaw CnLaw.Organization

@[legal_source] def art33 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", ⟨33, 0⟩, "1"⟩
  quotation := "供电企业应当按照国家核准的电价和用电计量装置的记录，向用户计收电费。"

/-- 首项为供电企业向用户计收电费这一行为，其余两项是分别符合两项依据的事实。 -/
@[legal_model] def misbilling (supplierBills tariffOK meterOK : FactStatus) : FactStatus :=
  supplierBills.and (tariffOK.and meterOK).not

@[legal_model] def billingRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art33, methods := [.literal]
     conclusion := "两项计费依据须同时符合，任一项已知不符即可认定该行为违反本款。"
     scopeNote := "仅核验供电企业计费，不涉及用户缴费期限。"
     externalFacts := ["主体和计费行为、适用的国家核准电价、计量记录及各自符合性。"] }, misbilling⟩

theorem misbilling_iff (s t m : FactStatus) :
    misbilling s t m = .established ↔ s = .established ∧ (t = .negated ∨ m = .negated) := by
  cases s <;> cases t <;> cases m <;> decide

@[legal_source] def art43 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", ⟨43, 0⟩, "1"⟩
  quotation := "任何单位不得超越电价管理权限制定电价。供电企业不得擅自变更电价。"

/-- 分列单位越权定价和供电企业擅改电价，后者不直接充当前者。 -/
@[legal_model] def pricing (unitSets exceeds supplier changesWithoutLeave : FactStatus) :=
  (unitSets.and exceeds, supplier.and changesWithoutLeave)

@[legal_model] def pricingRule := LegalModel.mk
  { source := art43, methods := [.literal]
    conclusion := "两句主体和行为各异，应分别认定，且可能并存。"
    scopeNote := "不判断定价权限具体归属。"
    externalFacts := ["单位制定电价、超越权限、供电企业身份及擅自变更行为。"] } pricing

theorem pricing_iff (u e s c : FactStatus) :
    ((pricing u e s c).1 = .established ↔ u = .established ∧ e = .established) ∧
    ((pricing u e s c).2 = .established ↔ s = .established ∧ c = .established) :=
  ⟨FactStatus.and_eq_established_iff u e, FactStatus.and_eq_established_iff s c⟩

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", ⟨44, 0⟩, "1"⟩
  quotation := "禁止任何单位和个人在电费中加收其他费用；但是，法律、行政法规另有规定的，按照规定执行。"

@[legal_source] def art44p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", ⟨44, 0⟩, "2"⟩
  quotation := "地方集资办电在电费中加收费用的，由省、自治区、直辖市人民政府依照国务院有关规定制定办法。"

@[legal_source] def art44p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", ⟨44, 0⟩, "3"⟩
  quotation := "禁止供电企业在收取电费时，代收其他费用。"

/-- allowed 是经核实本次加收符合适用特别规定。代收单独判断，不继受加收例外。 -/
@[legal_model] def charges (added allowed supplier collectsForOthers : FactStatus) :=
  (added.and allowed.not, supplier.and collectsForOthers)

@[legal_model] def chargesRule := LegalModel.mk
  { source := art44p1, methods := [.literal, .systematic]
    conclusion := "任何单位和个人加收均须核对特别依据及遵守情况。供电企业收电费时代收另受禁止。"
    scopeNote := "地方集资办电须另查办法及依据，制定办法的权限本身不能证明特定收费合法。"
    supporting := [⟨art44p2, .relatedProvision, "地方集资办电的办法制定主体和依据。"⟩,
      ⟨art44p3, .relatedProvision, "代收的主体及行为限制。"⟩]
    externalFacts := ["电费中加收、法律或行政法规另有规定且本次符合、供电企业身份、收电费时代收。"] } charges

theorem charges_iff (a l s d : FactStatus) :
    ((charges a l s d).1 = .established ↔ a = .established ∧ l = .negated) ∧
    ((charges a l s d).2 = .established ↔ s = .established ∧ d = .established) := by
  refine ⟨?_, FactStatus.and_eq_established_iff s d⟩
  change a.and l.not = .established ↔ _
  cases a <;> cases l <;> decide

theorem exception_pending (s d : FactStatus) :
    (charges .established .undetermined s d).1 = .undetermined := by rfl

@[legal_source] def art66 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", ⟨66, 0⟩, "1"⟩
  quotation := "违反本法第三十三条、第四十三条、第四十四条规定，未按照国家核准的电价和用电计量装置的记录向用户计收电费、超越权限制定电价或者在电费中加收其他费用的，由物价行政主管部门给予警告，责令返还违法收取的费用，可以并处违法收取费用五倍以下的罚款；情节严重的，对有关主管人员和直接责任人员给予行政处分。"

/-- 三个输入依次取 misbilling、pricing 第一项、charges 第一项。 -/
@[legal_model] def trigger (bill excess extra : FactStatus) :=
  bill.or (excess.or extra)

/-- 物价行政主管部门警告、责令返还及人员处分的触发状态。 -/
@[legal_model] structure Measures where
  warning : FactStatus
  returnOrder : FactStatus
  discipline : FactStatus
  deriving DecidableEq

@[legal_model] def measures (hit serious : FactStatus) : Measures :=
  ⟨hit, hit, hit.and serious⟩

/-- 仅核验第66条路径。0 表示不并罚，正数才是拟并处罚款。 -/
@[legal_model] def fineFits (hit : FactStatus) (collected fine : Nat) : FactStatus :=
  hit.and (.ofBool (decide (fine ≤ 5 * collected)))

@[legal_model] def remediesRule := LegalModel.mk
  { source := art66, methods := [.literal, .systematic]
    conclusion := "三行为择一触发警告与责令返还，严重时另处分有关主管人员和直接责任人员。并罚可选且含五倍。"
    scopeNote := "只核验明列行为及金额上限，不决定是否并罚或认定擅改、代收是否同时构成明列行为。"
    supporting := [⟨art33, .relatedProvision, "核对计费依据。"⟩,
      ⟨art43, .relatedProvision, "取越权制定电价一项。"⟩,
      ⟨art44p1, .relatedProvision, "排除符合特别规定的加收。"⟩]
    assumptions := ["金额为非负整数分，0 表示不并罚，无违法收费时仍检验其他措施。"]
    externalFacts := ["三项违法事实、情节严重程度及违法收取费用总额，均须独立核实。"] }
  (trigger, measures, fineFits)

theorem trigger_iff (b e a : FactStatus) :
    trigger b e a = .established ↔ b = .established ∨ e = .established ∨ a = .established := by
  cases b <;> cases e <;> cases a <;> decide

theorem measures_iff (h s : FactStatus) :
    (measures h s).warning = h ∧ (measures h s).returnOrder = h ∧
    ((measures h s).discipline = .established ↔ h = .established ∧ s = .established) :=
  ⟨rfl, rfl, FactStatus.and_eq_established_iff h s⟩

theorem fineFits_iff (h : FactStatus) (base n : Nat) :
    fineFits h base n = .established ↔ h = .established ∧ n ≤ 5 * base := by
  by_cases hn : n ≤ 5 * base <;> simp [hn, fineFits, FactStatus.and_eq_established_iff, FactStatus.ofBool]

theorem fine_edges (base : Nat) :
    fineFits .established base 0 = .established ∧
    fineFits .established base (5 * base) = .established ∧
    fineFits .established base (5 * base + 1) = .negated := by
  have over : ¬ 5 * base + 1 ≤ 5 * base := by omega
  simp [over, fineFits, FactStatus.ofBool, FactStatus.and]

/-- 其余两项已排除时，同一实际加收的特别依据状态决定处罚路径，且不受代收事实影响。 -/
theorem surcharge_path (l s d : FactStatus) :
    trigger (misbilling .established .established .established)
      (pricing .established .negated s .negated).1
      (charges .established l s d).1 = l.not := by
  cases l <;> rfl

/-- 只有擅改和代收事实，不能代替对三项行为的核定。 -/
theorem separate_prohibitions :
    let p := pricing .negated .negated .established .established
    let c := charges .negated .negated .established .established
    p.2 = .established ∧ c.2 = .established ∧ trigger .negated p.1 c.1 = .negated := by decide

example : fineFits .established 0 1 = .negated ∧
    fineFits .established 1 4 = .established ∧ fineFits .established 1 5 = .established ∧
    fineFits .established 1 6 = .negated := by decide

end CnLaw.Semantics.ElectricPower.Billing
