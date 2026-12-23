import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第十五章法律责任（上：投资、制造适航、人员培训、机场与空管飞行，第233–244条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第十五章法律责任前半部分全部 **12 条**（第233–244条）。
- 建模要点：
  1. 全部行政罚款数额严格以精确整数“分”（`Nat`，1万元 = `1_000_000` 分）建模，零浮点近似；
  2. 第233条违规投资民航业三阶梯度处罚（2–20万、逾期20–50万、情节特别严重吊销证照）及外商投资转致，并列 `.unverified` 双候选解释核验“逾期未改正，并处20–50万”系替代初次罚款（总额封顶50万）抑或累计叠加（总额可达70万）；
  3. 第234–236条无证制造维修化油、持证企业质量严重事故、无适航/特许证或超期超范围飞行；
  4. 第237条航空人员无证与超范围精准区分（**吊销执照/取消训练合格证书仅适用于超范围人员**）及所属单位连带罚款与吊证；
  5. 第238–240条无证培训/不合格模拟机、机场净空/电磁环境禁止行为（县级以上地方政府执法、单位5–50万 vs 个人2千–2万）、无证开放运输/公众通用机场与未备案非公众通用机场；
  6. 第241–244条未经空管许可飞行（所有人/承租人1–3月暂扣与机长1–6月暂扣，附精确公历校验）、第242条机长六项违法与第243条机组三项违法完整枚举及**按飞行次线性倍增罚款**（`inScaledClosedRange`）、第244条空管员超时与酒药履职处罚。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.LiabilityManufacturingLicensingAndAirport

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Interpretation
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第233–236条：民航投资、制造维修油料、质量事故与适航飞行违法责任 -/

/-- 第233条投资民航业违规核验输入（罚款以整数分为单位）。 -/
@[legal_model] structure Art233InvestmentPenaltyFacts where
  violatedCaacInvestmentRules : FactStatus
  overdueRectification : FactStatus
  especiallySerious : FactStatus
  isForeignInvestmentViolation : FactStatus
  fineFen : Option Nat

/-- 第233条四输出：普通档罚款合规（2万–20万元）、逾期档罚款合规（20万–50万元）、可吊销相关许可证件、外商投资转致适用外商投资法规。 -/
@[legal_auxiliary "第233条违规投资四输出结构"]
structure Art233InvestmentPenaltyOutcome where
  baseFineInRange : FactStatus
  overdueFineInRange : FactStatus
  mayRevokePermit : FactStatus
  governedByForeignInvestmentLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第233条第1–2款：投资民航业违规责令限改没收并处2–20万、逾期未改并处20–50万、情节特别严重可吊证；外商投资违规依有关外商投资法律法规追责。 -/
@[legal_model] def art233AviationInvestmentLiability :
    LegalModel (Art233InvestmentPenaltyFacts → Art233InvestmentPenaltyOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 233, "1"⟩, "投资民用航空业违反国务院民用航空主管部门有关规定的，由国务院民用航空主管部门责令限期改正，没收违法所得，并处二万元以上二十万元以下的罚款；逾期未改正的，并处二十万元以上五十万元以下的罚款；情节特别严重的，可以吊销公共航空运输企业、通用航空企业、民用机场的相关许可证件。"⟩
    "违规投资民航业初阶罚款为 2,000,000–20,000,000 分，逾期未改正为 20,000,000–50,000,000 分，情节特别严重方可吊销相关许可证件；外商投资违规转致外商投资法律法规。"
    "逾期罚款系替代抑或叠加初次罚款另设双候选解释。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 233, "2"⟩, "外商投资民用航空业违反有关外商投资的法律、行政法规或者国家有关规定的，依照相关法律、行政法规的规定追究法律责任。"⟩ "第2款外商投资转致规则。"])
    (externalFacts := ["违反民航主管部门投资规定、逾期未改正、情节特别严重、属于外商投资违规、罚款金额（分）。"])
    (fun f =>
      let baseOk := f.violatedCaacInvestmentRules.and
        (f.overdueRectification.not.and (inClosedRange 2000000 20000000 f.fineFen))
      let overdueOk := f.violatedCaacInvestmentRules.and
        (f.overdueRectification.and (inClosedRange 20000000 50000000 f.fineFen))
      let revokeOk := f.violatedCaacInvestmentRules.and f.especiallySerious
      ⟨baseOk, overdueOk, revokeOk, f.isForeignInvestmentViolation⟩)

/-- 第233条全称充要刻画。 -/
theorem art233_investment_liability_iff (f : Art233InvestmentPenaltyFacts) :
    ((art233AviationInvestmentLiability.expected f).baseFineInRange = .established ↔
      f.violatedCaacInvestmentRules = .established ∧ f.overdueRectification = .negated ∧
      ∃ n, f.fineFen = some n ∧ 2000000 ≤ n ∧ n ≤ 20000000) ∧
    ((art233AviationInvestmentLiability.expected f).baseFineInRange = .negated ↔
      f.violatedCaacInvestmentRules = .negated ∨ f.overdueRectification = .established ∨
      ∃ n, f.fineFen = some n ∧ (n < 2000000 ∨ 20000000 < n)) ∧
    ((art233AviationInvestmentLiability.expected f).overdueFineInRange = .established ↔
      f.violatedCaacInvestmentRules = .established ∧ f.overdueRectification = .established ∧
      ∃ n, f.fineFen = some n ∧ 20000000 ≤ n ∧ n ≤ 50000000) ∧
    ((art233AviationInvestmentLiability.expected f).overdueFineInRange = .negated ↔
      f.violatedCaacInvestmentRules = .negated ∨ f.overdueRectification = .negated ∨
      ∃ n, f.fineFen = some n ∧ (n < 20000000 ∨ 50000000 < n)) ∧
    ((art233AviationInvestmentLiability.expected f).mayRevokePermit = .established ↔
      f.violatedCaacInvestmentRules = .established ∧ f.especiallySerious = .established) ∧
    ((art233AviationInvestmentLiability.expected f).mayRevokePermit = .negated ↔
      f.violatedCaacInvestmentRules = .negated ∨ f.especiallySerious = .negated) ∧
    ((art233AviationInvestmentLiability.expected f).governedByForeignInvestmentLaw = .established ↔
      f.isForeignInvestmentViolation = .established) ∧
    ((art233AviationInvestmentLiability.expected f).governedByForeignInvestmentLaw = .negated ↔
      f.isForeignInvestmentViolation = .negated) := by
  simp [art233AviationInvestmentLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, inClosedRange_eq_established_iff,
    inClosedRange_eq_negated_iff]

/-- 第233条第1款逾期加罚累计总额双候选核验输入（总计实罚金额，单位：整数分）。 -/
@[legal_model] structure Art233OverdueStackingCase where
  overdueRectification : Bool
  totalCombinedFineFen : Nat
  deriving DecidableEq, Repr

/-- 第233条第1款逾期并处累计总额双候选输出：替代档封顶50万（`50_000_000`分） vs. 叠加初次20万与逾期50万（22万–70万元即 `22_000_000..70_000_000`分）。 -/
@[legal_auxiliary "第233条逾期罚款替代与叠加双候选输出"]
structure Art233OverdueStackingDualOutcome where
  validUnderReplacementCap : Bool
  validUnderCumulativeStacking : Bool
  deriving DecidableEq, Repr

/-- 第233条第1款“并处二万元以上二十万元以下；逾期未改正的，并处二十万元以上五十万元以下”双候选求值函数。 -/
@[legal_model] def art233OverdueStackingDualEval :
    LegalModel (Art233OverdueStackingCase → Art233OverdueStackingDualOutcome) :=
  LegalModel.literal
    art233AviationInvestmentLiability.reading.source
    "并行刻画逾期未改正时两阶段罚款总额按替代封顶（20万–50万元，即 `20_000_000..50_000_000` 分）与按先后两次并处累计叠加（22万–70万元，即 `22_000_000..70_000_000` 分）两项口径。"
    "均保持 `.unverified` 留交法学复核（对照行政处罚法一事不再罚与按日/二次违令实务）。"
    (methods := [.literal, .systematic])
    (fun c =>
      let repl := c.overdueRectification &&
        decide (20000000 ≤ c.totalCombinedFineFen ∧ c.totalCombinedFineFen ≤ 50000000)
      let cum := c.overdueRectification &&
        decide (22000000 ≤ c.totalCombinedFineFen ∧ c.totalCombinedFineFen ≤ 70000000)
      ⟨repl, cum⟩)

/-- 候选解释一：替代档封顶口径——逾期未改正时适用升格档位，总罚款落在 20–50 万元（`20_000_000..50_000_000` 分）。 -/
@[legal_model] def art233ReplacementCapCandidate :
    Interpretation.Candidate Art233OverdueStackingCase where
  id := "cn_05_024-art233-overdue-replacement-cap"
  provisionId := "cn_05_024:2026-07-01:233.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第233条第1款（逾期罚款升格替代、总额封顶50万元口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.overdueRectification = true
  holds := fun c => (art233OverdueStackingDualEval.expected c).validUnderReplacementCap = true

/-- 候选解释二：两阶段累计叠加口径——责令限改同时初次并处 2–20 万、逾期未改再次并处 20–50 万，合计 22–70 万元（`22_000_000..70_000_000` 分）。 -/
@[legal_model] def art233CumulativeStackingCandidate :
    Interpretation.Candidate Art233OverdueStackingCase where
  id := "cn_05_024-art233-overdue-cumulative-stacking"
  provisionId := "cn_05_024:2026-07-01:233.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《民用航空法》第233条第1款（初次与逾期两次并处累计22–70万元口径）"
             scopeNote := "待法学复核，不自动选边。" }
  status := .unverified
  applies := fun c => c.overdueRectification = true
  holds := fun c => (art233OverdueStackingDualEval.expected c).validUnderCumulativeStacking = true

/-- 第233条双候选容器与绑定。 -/
@[legal_model] structure Art233StackingCandidatePair where
  replacementCap : Interpretation.Candidate Art233OverdueStackingCase
  cumulativeStacking : Interpretation.Candidate Art233OverdueStackingCase

@[legal_model] def art233StackingCandidates : LegalModel Art233StackingCandidatePair :=
  LegalModel.literal
    art233AviationInvestmentLiability.reading.source
    "并列绑定第233条第1款逾期未改正罚款总额替代与叠加两项未核验候选解释。"
    "均保持 `.unverified` 状态。"
    (methods := [.literal, .systematic])
    ⟨art233ReplacementCapCandidate, art233CumulativeStackingCandidate⟩

/-- 第233条双候选双向全称精确分歧域定理（低于22万仅替代档接受，超50万至70万仅叠加档接受）。 -/
theorem art233_overdue_stacking_disagreement_iff (c : Art233OverdueStackingCase) :
    ((art233ReplacementCapCandidate.holds c ∧ ¬ art233CumulativeStackingCandidate.holds c) ↔
      c.overdueRectification = true ∧ 20000000 ≤ c.totalCombinedFineFen ∧ c.totalCombinedFineFen < 22000000) ∧
    ((¬ art233ReplacementCapCandidate.holds c ∧ art233CumulativeStackingCandidate.holds c) ↔
      c.overdueRectification = true ∧ 50000000 < c.totalCombinedFineFen ∧ c.totalCombinedFineFen ≤ 70000000) := by
  cases c with
  | mk ov tot =>
    cases ov <;>
      simp [art233ReplacementCapCandidate, art233CumulativeStackingCandidate,
        art233OverdueStackingDualEval] <;> omega

/-- 第233条双向非重言见证（21万仅替代、40万均接受、60万仅叠加、80万均拒绝）。 -/
theorem art233_overdue_stacking_bidirectional_witness :
    DisagreeOn (fun c => c.overdueRectification = true)
      art233ReplacementCapCandidate.holds
      art233CumulativeStackingCandidate.holds ∧
    art233OverdueStackingDualEval.expected ⟨true, 21000000⟩ = ⟨true, false⟩ ∧
    art233OverdueStackingDualEval.expected ⟨true, 40000000⟩ = ⟨true, true⟩ ∧
    art233OverdueStackingDualEval.expected ⟨true, 60000000⟩ = ⟨false, true⟩ ∧
    art233OverdueStackingDualEval.expected ⟨true, 80000000⟩ = ⟨false, false⟩ := by
  refine ⟨⟨⟨true, 60000000⟩, rfl,
    Or.inr ⟨by simp [art233CumulativeStackingCandidate]; decide,
            by simp [art233ReplacementCapCandidate]; decide⟩⟩,
    by decide, by decide, by decide, by decide⟩

/-- 第234条：未经许可从事民航产品零部件设计生产维修、航空化学产品设计生产或民航油料供应测试，责令停止没收并处10–50万，情节严重50–200万。 -/
@[legal_model] def art234UnlicensedManufacturingFuelLiability :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 234, "1"⟩, "违反本法规定，未经许可从事民用航空产品和零部件设计、生产、维修活动，民用航空化学产品设计、生产或者民用航空油料供应、测试活动的，由国务院民用航空主管部门责令停止违法活动，没收违法所得，并处十万元以上五十万元以下的罚款；情节严重的，并处五十万元以上二百万元以下的罚款。"⟩
    "无证从事六类制造维修化油活动，一般情形罚款 10,000,000–50,000,000 分，情节严重 50,000,000–200,000,000 分，并须责令停止与没收违法所得。"
    "两输出分别对应一般档与情节严重档罚款区间。"
    (externalFacts := ["未经许可从事本条所列民航制造维修化油活动、情节严重、罚款金额（分）。"])
    (fun unlicensedActivity serious fineFen =>
      (unlicensedActivity.and (serious.not.and (inClosedRange 10000000 50000000 fineFen)),
       unlicensedActivity.and (serious.and (inClosedRange 50000000 200000000 fineFen))))

/-- 第234条全称充要刻画。 -/
theorem art234_unlicensed_mfg_fuel_iff (u s : FactStatus) (fine : Option Nat) :
    ((art234UnlicensedManufacturingFuelLiability.expected u s fine).1 = .established ↔
      u = .established ∧ s = .negated ∧ ∃ n, fine = some n ∧ 10000000 ≤ n ∧ n ≤ 50000000) ∧
    ((art234UnlicensedManufacturingFuelLiability.expected u s fine).1 = .negated ↔
      u = .negated ∨ s = .established ∨ ∃ n, fine = some n ∧ (n < 10000000 ∨ 50000000 < n)) ∧
    ((art234UnlicensedManufacturingFuelLiability.expected u s fine).2 = .established ↔
      u = .established ∧ s = .established ∧ ∃ n, fine = some n ∧ 50000000 ≤ n ∧ n ≤ 200000000) ∧
    ((art234UnlicensedManufacturingFuelLiability.expected u s fine).2 = .negated ↔
      u = .negated ∨ s = .negated ∨ ∃ n, fine = some n ∧ (n < 50000000 ∨ 200000000 < n)) := by
  simp [art234UnlicensedManufacturingFuelLiability, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第235条：持证设计生产维修及化油企业因质量问题造成严重事故，责令停业整顿；情节严重的可以吊销相关许可证件。 -/
@[legal_model] def art235QualityAccidentLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 235, "1"⟩, "取得本法规定的设计、生产、维修许可证书，民用航空化学产品设计、生产或者民用航空油料供应、测试相关许可证书的企业，因质量问题造成严重事故的，由国务院民用航空主管部门责令停业整顿；情节严重的，可以吊销相关许可证件。"⟩
    "持证企业因质量问题造成严重事故触发责令停业整顿；情节严重的进一步触发可吊销相关许可证件。"
    "未造成严重事故不触发本条停业整顿或吊证。"
    (externalFacts := ["取得相关许可证书企业、因质量问题造成严重事故、情节严重。"])
    (fun licensedEnterprise qualityCausedSeriousAccident serious =>
      let base := licensedEnterprise.and qualityCausedSeriousAccident
      (base, base.and serious))

/-- 第235条全称充要刻画。 -/
theorem art235_quality_accident_iff (e q s : FactStatus) :
    ((art235QualityAccidentLiability.expected e q s).1 = .established ↔
      e = .established ∧ q = .established) ∧
    ((art235QualityAccidentLiability.expected e q s).1 = .negated ↔
      e = .negated ∨ q = .negated) ∧
    ((art235QualityAccidentLiability.expected e q s).2 = .established ↔
      e = .established ∧ q = .established ∧ s = .established) ∧
    ((art235QualityAccidentLiability.expected e q s).2 = .negated ↔
      e = .negated ∨ q = .negated ∨ s = .negated) := by
  simp [art235QualityAccidentLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_assoc, or_assoc]

/-- 第236条：未取得适航证/特许飞行证或超有效期/规定范围飞行，责令停飞没收并处20–200万；情节严重可吊证。 -/
@[legal_model] def art236UnairworthyFlightLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 236, "1"⟩, "违反本法规定，未取得适航证书、特许飞行证书，或者超出证书有效期、规定范围进行飞行活动的，由国务院民用航空主管部门责令停止飞行，没收违法所得，并处二十万元以上二百万元以下的罚款；情节严重的，可以吊销相关许可证件。"⟩
    "无适航/特许飞行证或超有效期/规定范围飞行任一情形触发责令停飞、没收违法所得与 20,000,000–200,000,000 分罚款；情节严重可吊销相关许可证件。"
    "两输出分别对应罚款合法与可吊销许可证件。"
    (externalFacts := ["未取得适航证书或特许飞行证书、超出证书有效期或规定范围飞行、情节严重、罚款金额（分）。"])
    (fun noCert exceededValidityOrScope serious fineFen =>
      let violated := noCert.or exceededValidityOrScope
      (violated.and (inClosedRange 20000000 200000000 fineFen), violated.and serious))

/-- 第236条全称充要刻画。 -/
theorem art236_unairworthy_flight_iff (nc ex s : FactStatus) (fine : Option Nat) :
    ((art236UnairworthyFlightLiability.expected nc ex s fine).1 = .established ↔
      (nc = .established ∨ ex = .established) ∧
      ∃ n, fine = some n ∧ 20000000 ≤ n ∧ n ≤ 200000000) ∧
    ((art236UnairworthyFlightLiability.expected nc ex s fine).1 = .negated ↔
      (nc = .negated ∧ ex = .negated) ∨
      ∃ n, fine = some n ∧ (n < 20000000 ∨ 200000000 < n)) ∧
    ((art236UnairworthyFlightLiability.expected nc ex s fine).2 = .established ↔
      (nc = .established ∨ ex = .established) ∧ s = .established) ∧
    ((art236UnairworthyFlightLiability.expected nc ex s fine).2 = .negated ↔
      (nc = .negated ∧ ex = .negated) ∨ s = .negated) := by
  simp [art236UnairworthyFlightLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-! ## 第237–240条：航空人员无证/超范围双罚、训练机构与模拟机、机场保护区及机场许可备案 -/

/-- 第237条航空人员及所属单位双罚核验输入（罚款均为整数分）。 -/
@[legal_model] structure Art237PersonnelLicenseFacts where
  unlicensedPersonnel : FactStatus
  exceededLicenseScope : FactStatus
  serious : FactStatus
  especiallySerious : FactStatus
  individualFineFen : Option Nat
  employerFineFen : Option Nat

/-- 第237条五输出：个人一般档（1–5万）、个人严重档（5–20万）、个人吊销执照/取消训练证（**仅超范围适用**）、单位罚款档（10–50万/50–200万）、单位情节特别严重吊证。 -/
@[legal_auxiliary "第237条航空人员与所属单位双罚五输出"]
structure Art237PersonnelLicenseOutcome where
  individualBaseFineOk : FactStatus
  individualSeriousFineOk : FactStatus
  mayRevokeIndividualLicense : FactStatus
  employerFineOk : FactStatus
  mayRevokeEmployerPermit : FactStatus
  deriving DecidableEq, Repr

/-- 第237条第1–2款：无证或超范围从事民航活动对个人罚1–5万/严重5–20万，**仅对超范围人员可吊销执照或责令取消训练合格证书**；对其所属单位罚10–50万/严重50–200万/特别严重吊证。 -/
@[legal_model] def art237PersonnelAndEmployerLiability :
    LegalModel (Art237PersonnelLicenseFacts → Art237PersonnelLicenseOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 237, "1"⟩, "违反本法规定，未取得相关航空人员执照、证书，或者超出执照、证书载明事项范围从事民用航空活动的，由国务院民用航空主管部门责令停止民用航空活动，处一万元以上五万元以下的罚款；情节严重的，处五万元以上二十万元以下的罚款；对超出执照、证书载明事项范围从事民用航空活动的航空人员，可以吊销相关执照或者责令所属单位取消训练合格证书。"⟩
    "无证与超范围均触发个人及所属单位两级梯度罚款；但吊销个人执照/取消训练合格证书严格限定于超出载明事项范围者；所属单位达情节特别严重可吊销公航/通航企业许可证件。"
    "精确刻画个人与所属单位四组整数分罚款区间与吊证作用域差异。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 237, "2"⟩, "航空人员有前款情形的，对其所属单位处十万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款；情节特别严重的，可以吊销公共航空运输企业或者通用航空企业的相关许可证件。"⟩ "第2款所属单位两级罚款与情节特别严重吊证。"])
    (externalFacts := ["未取得执照证书、超出执照证书载明事项范围、情节严重、情节特别严重、个人罚款（分）、所属单位罚款（分）。"])
    (fun f =>
      let violated := f.unlicensedPersonnel.or f.exceededLicenseScope
      let indBase := violated.and (f.serious.not.and (inClosedRange 1000000 5000000 f.individualFineFen))
      let indSer := violated.and (f.serious.and (inClosedRange 5000000 20000000 f.individualFineFen))
      let indRevoke := f.exceededLicenseScope
      let empFine := violated.and
        ((f.serious.not.and (inClosedRange 10000000 50000000 f.employerFineFen)).or
         (f.serious.and (inClosedRange 50000000 200000000 f.employerFineFen)))
      let empRevoke := violated.and f.especiallySerious
      ⟨indBase, indSer, indRevoke, empFine, empRevoke⟩)

/-- 第237条全称充要刻画。 -/
theorem art237_personnel_employer_iff (f : Art237PersonnelLicenseFacts) :
    ((art237PersonnelAndEmployerLiability.expected f).individualBaseFineOk = .established ↔
      (f.unlicensedPersonnel = .established ∨ f.exceededLicenseScope = .established) ∧
      f.serious = .negated ∧
      ∃ n, f.individualFineFen = some n ∧ 1000000 ≤ n ∧ n ≤ 5000000) ∧
    ((art237PersonnelAndEmployerLiability.expected f).individualBaseFineOk = .negated ↔
      (f.unlicensedPersonnel = .negated ∧ f.exceededLicenseScope = .negated) ∨
      f.serious = .established ∨
      ∃ n, f.individualFineFen = some n ∧ (n < 1000000 ∨ 5000000 < n)) ∧
    ((art237PersonnelAndEmployerLiability.expected f).individualSeriousFineOk = .established ↔
      (f.unlicensedPersonnel = .established ∨ f.exceededLicenseScope = .established) ∧
      f.serious = .established ∧
      ∃ n, f.individualFineFen = some n ∧ 5000000 ≤ n ∧ n ≤ 20000000) ∧
    ((art237PersonnelAndEmployerLiability.expected f).individualSeriousFineOk = .negated ↔
      (f.unlicensedPersonnel = .negated ∧ f.exceededLicenseScope = .negated) ∨
      f.serious = .negated ∨
      ∃ n, f.individualFineFen = some n ∧ (n < 5000000 ∨ 20000000 < n)) ∧
    ((art237PersonnelAndEmployerLiability.expected f).mayRevokeIndividualLicense = .established ↔
      f.exceededLicenseScope = .established) ∧
    ((art237PersonnelAndEmployerLiability.expected f).mayRevokeIndividualLicense = .negated ↔
      f.exceededLicenseScope = .negated) ∧
    ((art237PersonnelAndEmployerLiability.expected f).employerFineOk = .established ↔
      (f.unlicensedPersonnel = .established ∨ f.exceededLicenseScope = .established) ∧
      ((f.serious = .negated ∧ ∃ n, f.employerFineFen = some n ∧ 10000000 ≤ n ∧ n ≤ 50000000) ∨
       (f.serious = .established ∧ ∃ n, f.employerFineFen = some n ∧ 50000000 ≤ n ∧ n ≤ 200000000))) ∧
    ((art237PersonnelAndEmployerLiability.expected f).employerFineOk = .negated ↔
      (f.unlicensedPersonnel = .negated ∧ f.exceededLicenseScope = .negated) ∨
      ((f.serious = .established ∨ ∃ n, f.employerFineFen = some n ∧ (n < 10000000 ∨ 50000000 < n)) ∧
       (f.serious = .negated ∨ ∃ n, f.employerFineFen = some n ∧ (n < 50000000 ∨ 200000000 < n)))) ∧
    ((art237PersonnelAndEmployerLiability.expected f).mayRevokeEmployerPermit = .established ↔
      (f.unlicensedPersonnel = .established ∨ f.exceededLicenseScope = .established) ∧
      f.especiallySerious = .established) ∧
    ((art237PersonnelAndEmployerLiability.expected f).mayRevokeEmployerPermit = .negated ↔
      (f.unlicensedPersonnel = .negated ∧ f.exceededLicenseScope = .negated) ∨
      f.especiallySerious = .negated) := by
  simp [art237PersonnelAndEmployerLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff, inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第238条第1–2款：无证提供驾驶员/维修人员/签派员训练罚10–100万；使用未经鉴定合格飞行模拟训练设备罚10–50万（均责令停止并没收违法所得）。 -/
@[legal_model] def art238TrainingAndSimulatorLiability :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 238, "1"⟩, "违反本法规定，未经许可为民用航空器驾驶员、维修人员、飞行签派员提供执照和资格训练的，由国务院民用航空主管部门责令停止违法行为，没收违法所得，并处十万元以上一百万元以下的罚款。"⟩
    "无证提供法定三类航空人员训练罚款 10,000,000–100,000,000 分；使用未鉴定合格飞行模拟训练设备罚款 10,000,000–50,000,000 分。"
    "两款上限分别为一百万元与五十万元，精确区分。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 238, "2"⟩, "违反本法规定，使用未经鉴定合格的飞行模拟训练设备的，由国务院民用航空主管部门责令停止违法行为，没收违法所得，并处十万元以上五十万元以下的罚款。"⟩ "第2款不合格模拟训练设备罚款上限五十万元。"])
    (externalFacts := ["未经许可提供三类航空人员训练、使用未经鉴定合格飞行模拟训练设备、罚款金额（分）。"])
    (fun unlicensedTraining unqualifiedSimulator fineFen =>
      (unlicensedTraining.and (inClosedRange 10000000 100000000 fineFen),
       unqualifiedSimulator.and (inClosedRange 10000000 50000000 fineFen)))

/-- 第238条全称充要刻画。 -/
theorem art238_training_simulator_iff (t s : FactStatus) (fine : Option Nat) :
    ((art238TrainingAndSimulatorLiability.expected t s fine).1 = .established ↔
      t = .established ∧ ∃ n, fine = some n ∧ 10000000 ≤ n ∧ n ≤ 100000000) ∧
    ((art238TrainingAndSimulatorLiability.expected t s fine).1 = .negated ↔
      t = .negated ∨ ∃ n, fine = some n ∧ (n < 10000000 ∨ 100000000 < n)) ∧
    ((art238TrainingAndSimulatorLiability.expected t s fine).2 = .established ↔
      s = .established ∧ ∃ n, fine = some n ∧ 10000000 ≤ n ∧ n ≤ 50000000) ∧
    ((art238TrainingAndSimulatorLiability.expected t s fine).2 = .negated ↔
      s = .negated ∨ ∃ n, fine = some n ∧ (n < 10000000 ∨ 50000000 < n)) := by
  simp [art238TrainingAndSimulatorLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第239条：在机场范围、净空保护区或电磁环境保护区从事禁止性活动，由机场所在地县级以上地方人民政府责令停止、通报批评；情节严重对生产经营单位罚5–50万、对个人罚2千–2万。 -/
@[legal_model] def art239AirportProtectionZoneLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 239, "1"⟩, "违反本法规定，在依法划定的民用机场范围内和民用机场净空保护区域、电磁环境保护区域内从事禁止性活动的，由机场所在地县级以上地方人民政府责令停止违法行为，给予通报批评；情节严重的，对生产经营单位处五万元以上五十万元以下的罚款，对个人处二千元以上二万元以下的罚款。"⟩
    "机场保护区禁止活动由县级以上地方人民政府（非民航主管部门）责令停止并通报批评；情节严重时，生产经营单位罚 5,000,000–50,000,000 分，个人罚 200,000–2,000,000 分。"
    "三输出分别对应基础执法成立、单位严重罚款合法、个人严重罚款合法。"
    (externalFacts := ["在机场或净空/电磁保护区从事禁止活动、由机场所在地县级以上地方人民政府执法、情节严重、主体为生产经营单位（否则为个人）、罚款金额（分）。"])
    (fun violatedZone isCountyPlusLocalGov serious isBusinessUnit fineFen =>
      let base := violatedZone.and isCountyPlusLocalGov
      let unitFine := base.and (serious.and (isBusinessUnit.and (inClosedRange 5000000 50000000 fineFen)))
      let personFine := base.and (serious.and (isBusinessUnit.not.and (inClosedRange 200000 2000000 fineFen)))
      (base, unitFine, personFine))

/-- 第239条全称充要刻画。 -/
theorem art239_airport_zone_liability_iff (v g s u : FactStatus) (fine : Option Nat) :
    ((art239AirportProtectionZoneLiability.expected v g s u fine).1 = .established ↔
      v = .established ∧ g = .established) ∧
    ((art239AirportProtectionZoneLiability.expected v g s u fine).1 = .negated ↔
      v = .negated ∨ g = .negated) ∧
    ((art239AirportProtectionZoneLiability.expected v g s u fine).2.1 = .established ↔
      v = .established ∧ g = .established ∧ s = .established ∧ u = .established ∧
      ∃ n, fine = some n ∧ 5000000 ≤ n ∧ n ≤ 50000000) ∧
    ((art239AirportProtectionZoneLiability.expected v g s u fine).2.1 = .negated ↔
      v = .negated ∨ g = .negated ∨ s = .negated ∨ u = .negated ∨
      ∃ n, fine = some n ∧ (n < 5000000 ∨ 50000000 < n)) ∧
    ((art239AirportProtectionZoneLiability.expected v g s u fine).2.2 = .established ↔
      v = .established ∧ g = .established ∧ s = .established ∧ u = .negated ∧
      ∃ n, fine = some n ∧ 200000 ≤ n ∧ n ≤ 2000000) ∧
    ((art239AirportProtectionZoneLiability.expected v g s u fine).2.2 = .negated ↔
      v = .negated ∨ g = .negated ∨ s = .negated ∨ u = .established ∨
      ∃ n, fine = some n ∧ (n < 200000 ∨ 2000000 < n)) := by
  simp [art239AirportProtectionZoneLiability, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff, and_assoc, or_assoc]

/-- 第240条第1–2款：运输机场或对公众开放通用机场无证开放运营罚10–100万；不对公众开放通用机场未备案罚1–3万、逾期未改罚3–10万。 -/
@[legal_model] def art240AirportPermitAndRecordalLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 240, "1"⟩, "违反本法规定，运输机场或者对公众开放的通用机场未取得机场运营许可证开放运营的，由国务院民用航空主管部门责令停止开放运营，没收违法所得，并处十万元以上一百万元以下的罚款。"⟩
    "运输机场或对公众开放通用机场无证开放罚款 10,000,000–100,000,000 分；不对公众开放通用机场未备案初阶罚款 1,000,000–3,000,000 分、逾期未改 3,000,000–10,000,000 分。"
    "三输出对应三档处罚罚款合法性。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 240, "2"⟩, "违反本法规定，不对公众开放的通用机场未按照国务院民用航空主管部门的规定进行备案的，由国务院民用航空主管部门责令限期改正，处一万元以上三万元以下的罚款；逾期未改正的，处三万元以上十万元以下的罚款。"⟩ "第2款非公众开放通用机场未备案两档罚款。"])
    (externalFacts := ["运输或公众通用机场无证开放、非公众通用机场未备案、逾期未改正、罚款金额（分）。"])
    (fun unlicensedPublicAirport unfiledNonPublicAirport overdue fineFen =>
      (unlicensedPublicAirport.and (inClosedRange 10000000 100000000 fineFen),
       unfiledNonPublicAirport.and (overdue.not.and (inClosedRange 1000000 3000000 fineFen)),
       unfiledNonPublicAirport.and (overdue.and (inClosedRange 3000000 10000000 fineFen))))

/-- 第240条全称充要刻画。 -/
theorem art240_airport_permit_recordal_iff (p np ov : FactStatus) (fine : Option Nat) :
    ((art240AirportPermitAndRecordalLiability.expected p np ov fine).1 = .established ↔
      p = .established ∧ ∃ n, fine = some n ∧ 10000000 ≤ n ∧ n ≤ 100000000) ∧
    ((art240AirportPermitAndRecordalLiability.expected p np ov fine).1 = .negated ↔
      p = .negated ∨ ∃ n, fine = some n ∧ (n < 10000000 ∨ 100000000 < n)) ∧
    ((art240AirportPermitAndRecordalLiability.expected p np ov fine).2.1 = .established ↔
      np = .established ∧ ov = .negated ∧ ∃ n, fine = some n ∧ 1000000 ≤ n ∧ n ≤ 3000000) ∧
    ((art240AirportPermitAndRecordalLiability.expected p np ov fine).2.1 = .negated ↔
      np = .negated ∨ ov = .established ∨ ∃ n, fine = some n ∧ (n < 1000000 ∨ 3000000 < n)) ∧
    ((art240AirportPermitAndRecordalLiability.expected p np ov fine).2.2 = .established ↔
      np = .established ∧ ov = .established ∧ ∃ n, fine = some n ∧ 3000000 ≤ n ∧ n ≤ 10000000) ∧
    ((art240AirportPermitAndRecordalLiability.expected p np ov fine).2.2 = .negated ↔
      np = .negated ∨ ov = .negated ∨ ∃ n, fine = some n ∧ (n < 3000000 ∨ 10000000 < n)) := by
  simp [art240AirportPermitAndRecordalLiability, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-! ## 第241–244条：无空管许可飞行、机长与机组违法（含按飞行次倍增罚款）及空管员责任 -/

/-- 第241条未经空管许可飞行双主责核验输入（含精确公历暂扣期校验）。 -/
@[legal_model] structure Art241UnapprovedFlightFacts where
  flewWithoutAtcClearance : FactStatus
  serious : FactStatus
  ownerFineFen : Option Nat
  ownerSuspendMonths : Option Nat
  captainFineFen : Option Nat
  captainSuspendMonths : Option Nat

/-- 第241条四输出：所有人/承租人罚款与1–3月暂扣合法、所有人/承租人严重吊证、机长罚款与1–6月暂扣合法、机长严重吊照。 -/
@[legal_auxiliary "第241条未经空管许可飞行四输出"]
structure Art241UnapprovedFlightOutcome where
  ownerPenaltyOk : FactStatus
  ownerRevocationTriggered : FactStatus
  captainPenaltyOk : FactStatus
  captainRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

/-- 第241条：未经空管许可飞行，对所有人/承租人罚5–50万并暂扣证照1–3月（严重吊证），对机长警告、罚1–5万并暂扣执照1–6月（严重吊照）。 -/
@[legal_model] def art241UnapprovedFlightLiability :
    LegalModel (Art241UnapprovedFlightFacts → Art241UnapprovedFlightOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 241, "1"⟩, "违反本法规定，民用航空器未按照有关规定经空中交通管制单位许可进行飞行活动的，由国务院民用航空主管部门责令停止飞行，对该民用航空器所有人或者承租人处五万元以上五十万元以下的罚款，暂扣相关许可证件一个月至三个月，情节严重的，吊销相关许可证件；对机长给予警告，处一万元以上五万元以下的罚款，暂扣执照一个月至六个月，情节严重的，吊销执照。"⟩
    "未经空管许可飞行实行所有人/承租人与机长双罚：前者罚款 5,000,000–50,000,000 分且暂扣 1–3 个自然月，后者罚款 1,000,000–5,000,000 分且暂扣 1–6 个自然月；情节严重均触发吊销证照。"
    "自然月暂扣期可由 `TimePeriod.computePeriodEnd` 核算精确届满日。"
    (externalFacts := ["未经空管许可飞行、情节严重、所有人/承租人罚款（分）与暂扣月数、机长罚款（分）与暂扣月数。"])
    (fun f =>
      let ownerOk := f.flewWithoutAtcClearance.and
        ((inClosedRange 5000000 50000000 f.ownerFineFen).and
         (inClosedRange 1 3 f.ownerSuspendMonths))
      let capOk := f.flewWithoutAtcClearance.and
        ((inClosedRange 1000000 5000000 f.captainFineFen).and
         (inClosedRange 1 6 f.captainSuspendMonths))
      ⟨ownerOk, f.flewWithoutAtcClearance.and f.serious,
       capOk, f.flewWithoutAtcClearance.and f.serious⟩)

/-- 第241条全称充要刻画与自然月暂扣精确公历校验（2026-11-30 起三个月 2027-02-28、2023-11-30 起三个月 2024-02-29）。 -/
theorem art241_unapproved_flight_iff (f : Art241UnapprovedFlightFacts) :
    ((art241UnapprovedFlightLiability.expected f).ownerPenaltyOk = .established ↔
      f.flewWithoutAtcClearance = .established ∧
      (∃ n, f.ownerFineFen = some n ∧ 5000000 ≤ n ∧ n ≤ 50000000) ∧
      (∃ m, f.ownerSuspendMonths = some m ∧ 1 ≤ m ∧ m ≤ 3)) ∧
    ((art241UnapprovedFlightLiability.expected f).ownerPenaltyOk = .negated ↔
      f.flewWithoutAtcClearance = .negated ∨
      (∃ n, f.ownerFineFen = some n ∧ (n < 5000000 ∨ 50000000 < n)) ∨
      (∃ m, f.ownerSuspendMonths = some m ∧ (m < 1 ∨ 3 < m))) ∧
    ((art241UnapprovedFlightLiability.expected f).ownerRevocationTriggered = .established ↔
      f.flewWithoutAtcClearance = .established ∧ f.serious = .established) ∧
    ((art241UnapprovedFlightLiability.expected f).ownerRevocationTriggered = .negated ↔
      f.flewWithoutAtcClearance = .negated ∨ f.serious = .negated) ∧
    ((art241UnapprovedFlightLiability.expected f).captainPenaltyOk = .established ↔
      f.flewWithoutAtcClearance = .established ∧
      (∃ n, f.captainFineFen = some n ∧ 1000000 ≤ n ∧ n ≤ 5000000) ∧
      (∃ m, f.captainSuspendMonths = some m ∧ 1 ≤ m ∧ m ≤ 6)) ∧
    ((art241UnapprovedFlightLiability.expected f).captainPenaltyOk = .negated ↔
      f.flewWithoutAtcClearance = .negated ∨
      (∃ n, f.captainFineFen = some n ∧ (n < 1000000 ∨ 5000000 < n)) ∨
      (∃ m, f.captainSuspendMonths = some m ∧ (m < 1 ∨ 6 < m))) ∧
    ((art241UnapprovedFlightLiability.expected f).captainRevocationTriggered = .established ↔
      f.flewWithoutAtcClearance = .established ∧ f.serious = .established) ∧
    ((art241UnapprovedFlightLiability.expected f).captainRevocationTriggered = .negated ↔
      f.flewWithoutAtcClearance = .negated ∨ f.serious = .negated) := by
  simp [art241UnapprovedFlightLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第241条暂扣月数（1–3月/1–6月）模型边界与精确公历届满日闰年/平年校验。 -/
theorem art241_suspension_calendar_exact :
    (art241UnapprovedFlightLiability.expected
      { flewWithoutAtcClearance := .established, serious := .negated,
        ownerFineFen := some 5000000, ownerSuspendMonths := some 3,
        captainFineFen := some 1000000, captainSuspendMonths := some 6 }).ownerPenaltyOk = .established ∧
    (art241UnapprovedFlightLiability.expected
      { flewWithoutAtcClearance := .established, serious := .negated,
        ownerFineFen := some 5000000, ownerSuspendMonths := some 4,
        captainFineFen := some 1000000, captainSuspendMonths := some 6 }).ownerPenaltyOk = .negated ∧
    (art241UnapprovedFlightLiability.expected
      { flewWithoutAtcClearance := .established, serious := .negated,
        ownerFineFen := some 5000000, ownerSuspendMonths := some 3,
        captainFineFen := some 1000000, captainSuspendMonths := some 6 }).captainPenaltyOk = .established ∧
    exactPeriodEnd ⟨2023, 11, 30⟩ (.months 3) = .determined ⟨2024, 2, 29⟩ ∧
    exactPeriodEnd ⟨2026, 11, 30⟩ (.months 3) = .determined ⟨2027, 2, 28⟩ ∧
    exactPeriodEnd ⟨2026, 8, 31⟩ (.months 6) = .determined ⟨2027, 2, 28⟩ := by
  decide

/-- 第242条明列的机长六项违法情形。 -/
@[legal_model, legal_non_action] inductive Art242CaptainViolation where
  | takeoffWithoutAircraftInspection
  | failureToReportAccidentTimelyAndTruthfully
  | deviateFromAtcRouteOrAltitude
  | violateAirportFlightProceduresOrStandards
  | unlawfulOverflightOfCity
  | unlawfulDroppingOfObjectsInFlight
  deriving DecidableEq, Repr

/-- 第242条机长六项违法情形清单。 -/
@[legal_model] def art242CaptainViolations : LegalModel (List Art242CaptainViolation) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 242, "1"⟩, "违反本法规定，有下列情形之一的，由国务院民用航空主管部门对民用航空器的机长给予警告，暂扣执照一个月至六个月；情节严重的，吊销执照："⟩
    "机长实施六项违法行为之一触发警告及暂扣执照 1–6 个月，情节严重的吊销执照。"
    "六项事由独立触发。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 242, "1.1"⟩, "（一）未对民用航空器实施检查而起飞；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 242, "1.2"⟩, "（二）民用航空器发生事故，未将事故情况及时、如实报告国务院民用航空主管部门；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 242, "1.3"⟩, "（三）民用航空器未按照空中交通管制单位指定的航路和飞行高度飞行；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 242, "1.4"⟩, "（四）民用航空器未遵守国务院民用航空主管部门规定的机场飞行程序和运行标准；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 242, "1.5"⟩, "（五）民用航空器违规飞越城市上空；"⟩ "第五项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 242, "1.6"⟩, "（六）民用航空器在飞行中违规投掷物品。"⟩ "第六项。"])
    [.takeoffWithoutAircraftInspection, .failureToReportAccidentTimelyAndTruthfully,
     .deviateFromAtcRouteOrAltitude, .violateAirportFlightProceduresOrStandards,
     .unlawfulOverflightOfCity, .unlawfulDroppingOfObjectsInFlight]

/-- 第242条六项违法词项映射。 -/
@[legal_model] def art242CaptainViolationTerms :
    LegalModel.EnumerationMapping art242CaptainViolations :=
  art242CaptainViolations.mapAtoms [
    ("未对民用航空器实施检查而起飞", .takeoffWithoutAircraftInspection),
    ("民用航空器发生事故，未将事故情况及时、如实报告国务院民用航空主管部门", .failureToReportAccidentTimelyAndTruthfully),
    ("民用航空器未按照空中交通管制单位指定的航路和飞行高度飞行", .deviateFromAtcRouteOrAltitude),
    ("民用航空器未遵守国务院民用航空主管部门规定的机场飞行程序和运行标准", .violateAirportFlightProceduresOrStandards),
    ("民用航空器违规飞越城市上空", .unlawfulOverflightOfCity),
    ("民用航空器在飞行中违规投掷物品", .unlawfulDroppingOfObjectsInFlight)
  ]

/-- 第242条：机长六项违法行为处罚（1–6月暂扣；情节严重吊销执照）。 -/
@[legal_model] def art242CaptainViolationLiability :
    LegalModel ((Art242CaptainViolation → FactStatus) → FactStatus → Option Nat →
      FactStatus × FactStatus) :=
  LegalModel.literal
    art242CaptainViolations.reading.source
    "六项机长违法任一成立时，合法暂扣期限为 1–6 个月；情节严重则吊销执照。"
    "第一输出为1–6月暂扣合法，第二输出为吊销执照触发。"
    (externalFacts := ["六项违法行为逐项核定状态、情节严重、暂扣执照月数。"])
    (fun violationPresent serious suspendMonths =>
      let violated := anyStatus (art242CaptainViolations.expected.map violationPresent)
      (violated.and (inClosedRange 1 6 suspendMonths), violated.and serious))

/-- 第242条全称充要刻画。 -/
theorem art242_captain_violation_iff
    (v : Art242CaptainViolation → FactStatus) (s : FactStatus) (m : Option Nat) :
    ((art242CaptainViolationLiability.expected v s m).1 = .established ↔
      (∃ k ∈ art242CaptainViolations.expected, v k = .established) ∧
      ∃ n, m = some n ∧ 1 ≤ n ∧ n ≤ 6) ∧
    ((art242CaptainViolationLiability.expected v s m).1 = .negated ↔
      (∀ k ∈ art242CaptainViolations.expected, v k = .negated) ∨
      ∃ n, m = some n ∧ (n < 1 ∨ 6 < n)) ∧
    ((art242CaptainViolationLiability.expected v s m).2 = .established ↔
      (∃ k ∈ art242CaptainViolations.expected, v k = .established) ∧ s = .established) ∧
    ((art242CaptainViolationLiability.expected v s m).2 = .negated ↔
      (∀ k ∈ art242CaptainViolations.expected, v k = .negated) ∨ s = .negated) := by
  simp [art242CaptainViolationLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    anyStatus_eq_established_iff, anyStatus_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第243条第1款明列的机长或机组其他人员三项违法情形。 -/
@[legal_model, legal_non_action] inductive Art243CrewViolation where
  | flightWithoutCarryingCertificates
  | failureToActOrAbandonAircraftInDistress
  | flightImpairedByAlcoholNarcoticsOrDrugs
  deriving DecidableEq, Repr

/-- 第243条三项机组违法清单。 -/
@[legal_model] def art243CrewViolations : LegalModel (List Art243CrewViolation) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 243, "1"⟩, "违反本法规定，民用航空器的机长或者机组其他人员有下列情形之一的，由国务院民用航空主管部门给予警告，暂扣相关执照或者训练合格证书一个月至六个月；情节严重的，吊销相关执照或者责令所属单位取消训练合格证书："⟩
    "机长或机组其他人员实施三项违法之一触发警告及1–6月暂扣证照，情节严重吊销执照或责令取消训练合格证书。"
    "第2款另规定超时飞行/值勤/休息违规按次双罚。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 243, "1.1"⟩, "（一）从事飞行活动时，未携带执照、训练合格证书或者体格检查合格证书；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 243, "1.2"⟩, "（二）民用航空器遇险时未采取必要处置措施，或者擅自离开民用航空器；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 243, "1.3"⟩, "（三）受到酒精类饮料、麻醉剂或者其他药物的影响，损及工作能力时从事飞行活动。"⟩ "第三项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 243, "2"⟩, "机组人员违反国务院民用航空主管部门关于飞行时间、值勤时间、休息时间规定的，对公共航空运输企业或者通用航空企业处每次飞行一万元以上十万元以下的罚款；对公共航空运输企业或者通用航空企业直接负责的主管人员和其他直接责任人员给予警告，处每次飞行一千元以上五千元以下的罚款。"⟩ "第2款超时飞行/值勤/休息按次双罚。"])
    [.flightWithoutCarryingCertificates, .failureToActOrAbandonAircraftInDistress,
     .flightImpairedByAlcoholNarcoticsOrDrugs]

/-- 第243条三项机组违法词项映射。 -/
@[legal_model] def art243CrewViolationTerms :
    LegalModel.EnumerationMapping art243CrewViolations :=
  art243CrewViolations.mapAtoms [
    ("从事飞行活动时，未携带执照、训练合格证书或者体格检查合格证书", .flightWithoutCarryingCertificates),
    ("民用航空器遇险时未采取必要处置措施，或者擅自离开民用航空器", .failureToActOrAbandonAircraftInDistress),
    ("受到酒精类饮料、麻醉剂或者其他药物的影响，损及工作能力时从事飞行活动", .flightImpairedByAlcoholNarcoticsOrDrugs)
  ]

/-- 第243条核验输入（含第2款违规飞行次数与按次总额整数分罚款）。 -/
@[legal_model] structure Art243CrewLiabilityFacts where
  p1Violation : Art243CrewViolation → FactStatus
  p1Serious : FactStatus
  p1SuspendMonths : Option Nat
  p2DutyRestViolated : FactStatus
  p2FlightCount : Option Nat
  p2EnterpriseTotalFineFen : Option Nat
  p2ResponsibleTotalFineFen : Option Nat

/-- 第243条四输出：第1款1–6月暂扣合法、第1款情节严重吊销/取消证书、第2款企业按次罚款合法（每次1–10万）、第2款责任人员按次罚款合法（每次1千–5千）。 -/
@[legal_auxiliary "第243条机组违法与超时按次双罚四输出"]
structure Art243CrewLiabilityOutcome where
  p1SuspendOk : FactStatus
  p1RevocationTriggered : FactStatus
  p2EnterprisePerFlightFineOk : FactStatus
  p2ResponsiblePerFlightFineOk : FactStatus
  deriving DecidableEq, Repr

/-- 第243条第1–2款：机组三项违法暂扣/吊证与飞行/值勤/休息时间违规按次线性倍增双罚。 -/
@[legal_model] def art243CrewAndDutyRestLiability :
    LegalModel (Art243CrewLiabilityFacts → Art243CrewLiabilityOutcome) :=
  LegalModel.literal
    art243CrewViolations.reading.source
    "第1款三项违法处警告及1–6月暂扣（严重吊证/取消证书）；第2款飞行/值勤/休息时间违规按违规飞行次数 `k ≥ 1` 线性计算罚款：企业每次 1,000,000–10,000,000 分，直接负责主管与责任人员每次 100,000–500,000 分。"
    "精确核验按次线性倍增上下界，防止将单次上限错套多次飞行。"
    (externalFacts := ["第1款三项违法状态、情节严重、暂扣月数、第2款超时违规、违规飞行次数、企业总罚款（分）、责任人总罚款（分）。"])
    (fun f =>
      let p1v := anyStatus (art243CrewViolations.expected.map f.p1Violation)
      ⟨p1v.and (inClosedRange 1 6 f.p1SuspendMonths),
       p1v.and f.p1Serious,
       f.p2DutyRestViolated.and (inScaledClosedRange 1000000 10000000 f.p2FlightCount f.p2EnterpriseTotalFineFen),
       f.p2DutyRestViolated.and (inScaledClosedRange 100000 500000 f.p2FlightCount f.p2ResponsibleTotalFineFen)⟩)

/-- 第243条全称充要刻画。 -/
theorem art243_crew_duty_rest_iff (f : Art243CrewLiabilityFacts) :
    ((art243CrewAndDutyRestLiability.expected f).p1SuspendOk = .established ↔
      (∃ k ∈ art243CrewViolations.expected, f.p1Violation k = .established) ∧
      ∃ m, f.p1SuspendMonths = some m ∧ 1 ≤ m ∧ m ≤ 6) ∧
    ((art243CrewAndDutyRestLiability.expected f).p1SuspendOk = .negated ↔
      (∀ k ∈ art243CrewViolations.expected, f.p1Violation k = .negated) ∨
      ∃ m, f.p1SuspendMonths = some m ∧ (m < 1 ∨ 6 < m)) ∧
    ((art243CrewAndDutyRestLiability.expected f).p1RevocationTriggered = .established ↔
      (∃ k ∈ art243CrewViolations.expected, f.p1Violation k = .established) ∧ f.p1Serious = .established) ∧
    ((art243CrewAndDutyRestLiability.expected f).p1RevocationTriggered = .negated ↔
      (∀ k ∈ art243CrewViolations.expected, f.p1Violation k = .negated) ∨ f.p1Serious = .negated) ∧
    ((art243CrewAndDutyRestLiability.expected f).p2EnterprisePerFlightFineOk = .established ↔
      f.p2DutyRestViolated = .established ∧
      ∃ k n, f.p2FlightCount = some k ∧ f.p2EnterpriseTotalFineFen = some n ∧
        1 ≤ k ∧ k * 1000000 ≤ n ∧ n ≤ k * 10000000) ∧
    ((art243CrewAndDutyRestLiability.expected f).p2EnterprisePerFlightFineOk = .negated ↔
      f.p2DutyRestViolated = .negated ∨
      ∃ k n, f.p2FlightCount = some k ∧ f.p2EnterpriseTotalFineFen = some n ∧
        (k = 0 ∨ n < k * 1000000 ∨ k * 10000000 < n)) ∧
    ((art243CrewAndDutyRestLiability.expected f).p2ResponsiblePerFlightFineOk = .established ↔
      f.p2DutyRestViolated = .established ∧
      ∃ k n, f.p2FlightCount = some k ∧ f.p2ResponsibleTotalFineFen = some n ∧
        1 ≤ k ∧ k * 100000 ≤ n ∧ n ≤ k * 500000) ∧
    ((art243CrewAndDutyRestLiability.expected f).p2ResponsiblePerFlightFineOk = .negated ↔
      f.p2DutyRestViolated = .negated ∨
      ∃ k n, f.p2FlightCount = some k ∧ f.p2ResponsibleTotalFineFen = some n ∧
        (k = 0 ∨ n < k * 100000 ∨ k * 500000 < n)) := by
  simp [art243CrewAndDutyRestLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    anyStatus_eq_established_iff, anyStatus_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff,
    inScaledClosedRange_eq_established_iff, inScaledClosedRange_eq_negated_iff]

/-- 第244条第1–2款：空管员值勤超时对空管单位罚1–10万；空管员受酒精/麻醉剂/药物影响损及能力工作给予警告并暂扣执照1–6月，情节严重吊销执照并对空管单位罚1–10万。 -/
@[legal_model] def art244AtcControllerLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 244, "1"⟩, "违反本法规定，空中交通管制员值勤时间超过规定时限的，由国务院民用航空主管部门对民用航空空中交通管制单位处一万元以上十万元以下的罚款。"⟩
    "值勤超时直接对空管单位处 1,000,000–10,000,000 分罚款；酒药受损履职对空管员警告及1–6月暂扣执照，仅达情节严重时同时吊销执照并对空管单位处 1,000,000–10,000,000 分罚款。"
    "三输出分别对应：空管员1–6月暂扣合法、空管员吊照触发、空管单位1–10万罚款合法（超时或酒药严重均可触发）。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 244, "2"⟩, "违反本法规定，空中交通管制员从事空中交通管制工作时，受到酒精类饮料、麻醉剂或者其他药物的影响，损及工作能力的，由国务院民用航空主管部门给予警告，暂扣执照一个月至六个月；情节严重的，吊销执照，对民用航空空中交通管制单位处一万元以上十万元以下的罚款。"⟩ "第2款空管员酒药受损履职及情节严重单位罚款。"])
    (externalFacts := ["空管员值勤超时、空管员受酒药影响损及能力工作、第2款情节严重、暂扣执照月数、空管单位罚款（分）。"])
    (fun dutyOvertime impairedWork impairedSerious suspendMonths unitFineFen =>
      let unitTrigger := dutyOvertime.or (impairedWork.and impairedSerious)
      (impairedWork.and (inClosedRange 1 6 suspendMonths),
       impairedWork.and impairedSerious,
       unitTrigger.and (inClosedRange 1000000 10000000 unitFineFen)))

/-- 第244条全称充要刻画。 -/
theorem art244_atc_controller_liability_iff
    (ot imp ser : FactStatus) (m fine : Option Nat) :
    ((art244AtcControllerLiability.expected ot imp ser m fine).1 = .established ↔
      imp = .established ∧ ∃ k, m = some k ∧ 1 ≤ k ∧ k ≤ 6) ∧
    ((art244AtcControllerLiability.expected ot imp ser m fine).1 = .negated ↔
      imp = .negated ∨ ∃ k, m = some k ∧ (k < 1 ∨ 6 < k)) ∧
    ((art244AtcControllerLiability.expected ot imp ser m fine).2.1 = .established ↔
      imp = .established ∧ ser = .established) ∧
    ((art244AtcControllerLiability.expected ot imp ser m fine).2.1 = .negated ↔
      imp = .negated ∨ ser = .negated) ∧
    ((art244AtcControllerLiability.expected ot imp ser m fine).2.2 = .established ↔
      (ot = .established ∨ (imp = .established ∧ ser = .established)) ∧
      ∃ n, fine = some n ∧ 1000000 ≤ n ∧ n ≤ 10000000) ∧
    ((art244AtcControllerLiability.expected ot imp ser m fine).2.2 = .negated ↔
      (ot = .negated ∧ (imp = .negated ∨ ser = .negated)) ∨
      ∃ n, fine = some n ∧ (n < 1000000 ∨ 10000000 < n)) := by
  simp [art244AtcControllerLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.LiabilityManufacturingLicensingAndAirport
