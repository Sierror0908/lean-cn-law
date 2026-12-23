import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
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
  provision := ⟨.registered "cn_05_025", "2018-12-29", .ordinary 33, "1"⟩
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
  provision := ⟨.registered "cn_05_025", "2018-12-29", .ordinary 43, "1"⟩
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
  provision := ⟨.registered "cn_05_025", "2018-12-29", .ordinary 44, "1"⟩
  quotation := "禁止任何单位和个人在电费中加收其他费用；但是，法律、行政法规另有规定的，按照规定执行。"

@[legal_source] def art44p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", .ordinary 44, "2"⟩
  quotation := "地方集资办电在电费中加收费用的，由省、自治区、直辖市人民政府依照国务院有关规定制定办法。"

@[legal_source] def art44p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_025", "2018-12-29", .ordinary 44, "3"⟩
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
  provision := ⟨.registered "cn_05_025", "2018-12-29", .ordinary 66, "1"⟩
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

/-! ## NormVerify 逐条原文—规则机器对照投影（第33、43、44、66条） -/

/-- 第33条第1款：供电企业按照国家核准电价和计量装置记录计收电费。 -/
@[legal_model, legal_non_action] inductive Art33p1Clause where
  | billByTariffAndMeter
  deriving DecidableEq, Repr

@[legal_model] def art33p1Scope : LegalModel (List Art33p1Clause) :=
  art33.literalModel
    "供电企业应当按照国家核准的电价和用电计量装置的记录向用户计收电费。"
    "对应第33条第1款。"
    [.billByTariffAndMeter]

@[legal_model] def art33p1Mapping : LegalModel.EnumerationMapping art33p1Scope :=
  art33p1Scope.mapSingle "供电企业应当按照国家核准的电价和用电计量装置的记录，向用户计收电费。"

@[norm_projection] def art33p1Projection :
    LegalModel.EnumerationProjection art33p1Scope :=
  art33p1Mapping.statement .duty "供电企业"
    (decode := art33p1Mapping.decodeExact
      "按照国家核准的电价和用电计量装置的记录，向用户计收电费"
      "供电企业应当按照国家核准的电价和用电计量装置的记录，向用户计收电费。")

/-- 第33条第2款：查电人员和抄表收费人员入户检查或抄表收费应当出示证件。 -/
@[legal_model, legal_non_action] inductive Art33p2Clause where
  | presentCredentialsOnEntry
  deriving DecidableEq, Repr

@[legal_model] def art33p2Scope : LegalModel (List Art33p2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 33) "2"
    "供电企业查电人员和抄表收费人员进入用户，进行用电安全检查或者抄表收费时，应当出示有关证件。").literalModel
    "查电人员和抄表收费人员入户进行安全检查或抄表收费时应当出示有关证件。"
    "对应第33条第2款。"
    [.presentCredentialsOnEntry]

@[legal_model] def art33p2Mapping : LegalModel.EnumerationMapping art33p2Scope :=
  art33p2Scope.mapSingle "供电企业查电人员和抄表收费人员进入用户，进行用电安全检查或者抄表收费时，应当出示有关证件。"

@[norm_projection] def art33p2Projection :
    LegalModel.EnumerationProjection art33p2Scope :=
  art33p2Mapping.statement .duty "供电企业查电人员和抄表收费人员"
    (decode := art33p2Mapping.decodeExact
      "出示有关证件"
      "供电企业查电人员和抄表收费人员进入用户，进行用电安全检查或者抄表收费时，应当出示有关证件。")
    (prerequisites := ["进入用户进行用电安全检查或者抄表收费"])

/-- 第33条第3款前句：用户按照核准电价和计量记录按时交纳电费。 -/
@[legal_model, legal_non_action] inductive Art33p3aClause where
  | payElectricityBillOnTime
  deriving DecidableEq, Repr

@[legal_model] def art33p3aScope : LegalModel (List Art33p3aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 33) "3"
    "用户应当按照国家核准的电价和用电计量装置的记录，按时交纳电费").literalModel
    "用户应当按照国家核准的电价和用电计量装置的记录按时交纳电费。"
    "对应第33条第3款前句。"
    [.payElectricityBillOnTime]

@[legal_model] def art33p3aMapping : LegalModel.EnumerationMapping art33p3aScope :=
  art33p3aScope.mapSingle "用户应当按照国家核准的电价和用电计量装置的记录，按时交纳电费"

@[norm_projection] def art33p3aProjection :
    LegalModel.EnumerationProjection art33p3aScope :=
  art33p3aMapping.statement .duty "用户"
    (decode := art33p3aMapping.decodeExact
      "按照国家核准的电价和用电计量装置的记录，按时交纳电费"
      "用户应当按照国家核准的电价和用电计量装置的记录，按时交纳电费")
    (proceduralTiming := some "按时")

/-- 第33条第3款后句：用户对查电及抄表收费人员依法履职提供方便。 -/
@[legal_model, legal_non_action] inductive Art33p3bClause where
  | facilitateLawfulInspection
  deriving DecidableEq, Repr

@[legal_model] def art33p3bScope : LegalModel (List Art33p3bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 33) "3"
    "对供电企业查电人员和抄表收费人员依法履行职责，应当提供方便。").literalModel
    "用户对查电人员和抄表收费人员依法履行职责应当提供方便。"
    "对应第33条第3款后句。"
    [.facilitateLawfulInspection]

@[legal_model] def art33p3bMapping : LegalModel.EnumerationMapping art33p3bScope :=
  art33p3bScope.mapSingle "对供电企业查电人员和抄表收费人员依法履行职责，应当提供方便。"

@[norm_projection] def art33p3bProjection :
    LegalModel.EnumerationProjection art33p3bScope :=
  art33p3bMapping.statement .duty "用户"
    (decode := art33p3bMapping.decodeExact
      "对供电企业查电人员和抄表收费人员依法履行职责，提供方便"
      "对供电企业查电人员和抄表收费人员依法履行职责，应当提供方便。")

/-- 第43条第1款前句：任何单位不得超越电价管理权限制定电价。 -/
@[legal_model, legal_non_action] inductive Art43p1aClause where
  | banUltraViresTariffSetting
  deriving DecidableEq, Repr

@[legal_model] def art43p1aScope : LegalModel (List Art43p1aClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 43) "1"
    "任何单位不得超越电价管理权限制定电价。").literalModel
    "任何单位不得超越电价管理权限制定电价。"
    "对应第43条第1款前句。"
    [.banUltraViresTariffSetting]

@[legal_model] def art43p1aMapping : LegalModel.EnumerationMapping art43p1aScope :=
  art43p1aScope.mapSingle "任何单位不得超越电价管理权限制定电价。"

@[norm_projection] def art43p1aProjection :
    LegalModel.EnumerationProjection art43p1aScope :=
  art43p1aMapping.statement .prohibition "任何单位"
    (decode := art43p1aMapping.decodeExact
      "不得超越电价管理权限制定电价"
      "任何单位不得超越电价管理权限制定电价。")

/-- 第43条第1款后句：供电企业不得擅自变更电价。 -/
@[legal_model, legal_non_action] inductive Art43p1bClause where
  | banUnauthorizedTariffChange
  deriving DecidableEq, Repr

@[legal_model] def art43p1bScope : LegalModel (List Art43p1bClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_025", "2018-12-29"⟩ (.ordinary 43) "1"
    "供电企业不得擅自变更电价。").literalModel
    "供电企业不得擅自变更电价。"
    "对应第43条第1款后句。"
    [.banUnauthorizedTariffChange]

@[legal_model] def art43p1bMapping : LegalModel.EnumerationMapping art43p1bScope :=
  art43p1bScope.mapSingle "供电企业不得擅自变更电价。"

@[norm_projection] def art43p1bProjection :
    LegalModel.EnumerationProjection art43p1bScope :=
  art43p1bMapping.statement .prohibition "供电企业"
    (decode := art43p1bMapping.decodeExact
      "不得擅自变更电价"
      "供电企业不得擅自变更电价。")

/-- 第44条第1款：禁止在电费中加收其他费用及法律行政法规另有规定例外。 -/
@[legal_model, legal_non_action] inductive Art44p1Clause where
  | banExtraSurcharges
  deriving DecidableEq, Repr

@[legal_model] def art44p1Scope : LegalModel (List Art44p1Clause) :=
  art44p1.literalModel
    "禁止任何单位和个人在电费中加收其他费用，法律、行政法规另有规定的从其规定。"
    "对应第44条第1款。"
    [.banExtraSurcharges]

@[legal_model] def art44p1Mapping : LegalModel.EnumerationMapping art44p1Scope :=
  art44p1Scope.mapSingle "禁止任何单位和个人在电费中加收其他费用；但是，法律、行政法规另有规定的，按照规定执行。"

@[norm_projection] def art44p1Projection :
    LegalModel.EnumerationProjection art44p1Scope :=
  art44p1Mapping.statement .prohibition "任何单位和个人"
    (decode := art44p1Mapping.decodeExact
      "禁止在电费中加收其他费用"
      "禁止任何单位和个人在电费中加收其他费用；但是，法律、行政法规另有规定的，按照规定执行。")
    (exceptions := ["法律、行政法规另有规定的，按照规定执行"])

/-- 第44条第2款：省级人民政府依照国务院有关规定制定地方集资办电加收费用办法。 -/
@[legal_model, legal_non_action] inductive Art44p2Clause where
  | formulateLocalPowerFundRules
  deriving DecidableEq, Repr

@[legal_model] def art44p2Scope : LegalModel (List Art44p2Clause) :=
  art44p2.literalModel
    "地方集资办电在电费中加收费用的由省级人民政府依照国务院有关规定制定办法。"
    "对应第44条第2款。"
    [.formulateLocalPowerFundRules]

@[legal_model] def art44p2Mapping : LegalModel.EnumerationMapping art44p2Scope :=
  art44p2Scope.mapSingle "地方集资办电在电费中加收费用的，由省、自治区、直辖市人民政府依照国务院有关规定制定办法。"

@[norm_projection] def art44p2Projection :
    LegalModel.EnumerationProjection art44p2Scope :=
  art44p2Mapping.statement .authority "省、自治区、直辖市人民政府"
    (decode := art44p2Mapping.decodeExact
      "依照国务院有关规定制定地方集资办电在电费中加收费用的办法"
      "地方集资办电在电费中加收费用的，由省、自治区、直辖市人民政府依照国务院有关规定制定办法。")
    (prerequisites := ["地方集资办电在电费中加收费用"])

/-- 第44条第3款：禁止供电企业在收取电费时代收其他费用。 -/
@[legal_model, legal_non_action] inductive Art44p3Clause where
  | banProxyFeeCollection
  deriving DecidableEq, Repr

@[legal_model] def art44p3Scope : LegalModel (List Art44p3Clause) :=
  art44p3.literalModel
    "禁止供电企业在收取电费时代收其他费用。"
    "对应第44条第3款。"
    [.banProxyFeeCollection]

@[legal_model] def art44p3Mapping : LegalModel.EnumerationMapping art44p3Scope :=
  art44p3Scope.mapSingle "禁止供电企业在收取电费时，代收其他费用。"

@[norm_projection] def art44p3Projection :
    LegalModel.EnumerationProjection art44p3Scope :=
  art44p3Mapping.statement .prohibition "供电企业"
    (decode := art44p3Mapping.decodeExact
      "禁止在收取电费时代收其他费用"
      "禁止供电企业在收取电费时，代收其他费用。")

/-- 第66条第1款：违法计费、越权定价或加收费用的警告、责令返还、罚款与处分。 -/
@[legal_model, legal_non_action] inductive Art66p1Clause where
  | penalizeTariffAndBillingBreach
  deriving DecidableEq, Repr

@[legal_model] def art66p1Scope : LegalModel (List Art66p1Clause) :=
  art66.literalModel
    "违反第33、43、44条规定的警告、责令返还、五倍以下罚款及严重情节处分。"
    "对应第66条第1款；下方投影的 proceduralTiming 槽位「情节严重时」仅用于对齐上游快照字段，实际处分触发与罚额边界见本文件业务定理。"
    [.penalizeTariffAndBillingBreach]

@[legal_model] def art66p1Mapping : LegalModel.EnumerationMapping art66p1Scope :=
  art66p1Scope.mapSingle
    "违反本法第三十三条、第四十三条、第四十四条规定，未按照国家核准的电价和用电计量装置的记录向用户计收电费、超越权限制定电价或者在电费中加收其他费用的，由物价行政主管部门给予警告，责令返还违法收取的费用，可以并处违法收取费用五倍以下的罚款；情节严重的，对有关主管人员和直接责任人员给予行政处分。"

@[norm_projection] def art66p1Projection :
    LegalModel.EnumerationProjection art66p1Scope :=
  art66p1Mapping.statement .penalty "物价行政主管部门"
    (decode := art66p1Mapping.decodeExact
      "给予警告，责令返还违法收取的费用，可以并处违法收取费用五倍以下的罚款；情节严重的，对有关主管人员和直接责任人员给予行政处分"
      "违反本法第三十三条、第四十三条、第四十四条规定，未按照国家核准的电价和用电计量装置的记录向用户计收电费、超越权限制定电价或者在电费中加收其他费用的，由物价行政主管部门给予警告，责令返还违法收取的费用，可以并处违法收取费用五倍以下的罚款；情节严重的，对有关主管人员和直接责任人员给予行政处分。")
    (prerequisites := [
      "违反本法第三十三条、第四十三条、第四十四条规定",
      "未按照国家核准的电价和用电计量装置的记录向用户计收电费、超越权限制定电价或者在电费中加收其他费用"
    ])
    (proceduralTiming := some "情节严重时")
    (quantityConstraint := some "违法收取费用五倍以下")

end CnLaw.Semantics.ElectricPower.Billing
