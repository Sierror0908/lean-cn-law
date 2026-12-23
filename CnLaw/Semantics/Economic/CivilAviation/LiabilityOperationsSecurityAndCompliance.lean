import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第十五章法律责任（下：通导设备、危险品安检、无证运营、旅客权益、乘机限制与刑纪衔接，第245–256条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第十五章法律责任后半部分全部 **12 条**（第245–256条）。
- 建模要点：
  1. 全部罚款均采用精确整数“分”（`Nat`）；
  2. 第245–248条：未经许可或未校验合格通导监设备（5–20万）、违禁品/无证危险品运输（50–200万+严重吊证）、运输机场/公航企业不依法安检双罚三阶（单位10–50/50–200万、责任人1–5/5–20万、特别严重吊证）、无证公共航空运输（50–200万）/无证经营性通航（10–50万）/未备案非经营性通航逾期（3–5万）；
  3. 第249–250条：运行效率低/安全能力不足暂停受理或限缩业务、已获许可不符合条件限期整改逾期必吊证、未制安保方案并备案逾期1–10万/严重10–20万；
  4. 第251条：**六项旅客权益与应急援救违法完整枚举**及第2款精准主体切分（民用机场运营人仅就**第三项至第六项**受罚，排除第一、二项）；
  5. 第252–256条：严重妨害民航安全秩序限期限制乘机、统计与安全信息报告逾期5–20万、监管人员违纪处分、治安处罚与刑事责任衔接、航空人员因**故意犯罪**（排除过失犯罪）被判刑罚由民航主管部门吊销执照。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.LiabilityOperationsSecurityAndCompliance

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第245–248条：通导监设备、禁运危险品、安检双罚与三类无证/未备案运营 -/

/-- 第245条：使用未经许可或未经飞行校验验证合格的通信、导航、监视设备，责令限改并处5–20万元罚款。 -/
@[legal_model] def art245CnsEquipmentLiability :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 245, "1"⟩, "违反本法规定，使用未经许可或者未经飞行校验验证合格的通信、导航、监视设备的，由国务院民用航空主管部门责令限期改正，处五万元以上二十万元以下的罚款。"⟩
    "使用未经许可或未经飞行校验验证合格的通导监设备任一情形，触发责令限期改正并处 5,000,000–20,000,000 分罚款。"
    "两项设备缺陷构成析取触发。"
    (externalFacts := ["使用未经许可通导监设备、使用未经飞行校验验证合格通导监设备、罚款金额（分）。"])
    (fun unlicensed unverifiedByFlightCheck fineFen =>
      (unlicensed.or unverifiedByFlightCheck).and (inClosedRange 5000000 20000000 fineFen))

/-- 第245条全称充要刻画。 -/
theorem art245_cns_equipment_iff (u v : FactStatus) (fine : Option Nat) :
    (art245CnsEquipmentLiability.expected u v fine = .established ↔
      (u = .established ∨ v = .established) ∧
      ∃ n, fine = some n ∧ 5000000 ≤ n ∧ n ≤ 20000000) ∧
    (art245CnsEquipmentLiability.expected u v fine = .negated ↔
      (u = .negated ∧ v = .negated) ∨
      ∃ n, fine = some n ∧ (n < 5000000 ∨ 20000000 < n)) := by
  simp [art245CnsEquipmentLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第246条：运输禁运物品或未经许可从事危险品航空运输，责令停止没收并处50–200万元；情节严重可吊销公航/通航企业许可证件。 -/
@[legal_model] def art246ProhibitedAndDangerousGoodsLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 246, "1"⟩, "违反本法规定，运输法律、行政法规禁止运输的物品，或者未经许可从事危险品航空运输活动的，由国务院民用航空主管部门责令停止违法行为，没收违法所得，并处五十万元以上二百万元以下的罚款；情节严重的，可以吊销违法公共航空运输企业、通用航空企业的相关许可证件。"⟩
    "运输法定禁运品或无证从事危险品空运任一情形触发责令停止、没收违法所得及 50,000,000–200,000,000 分罚款；情节严重可吊销相关企业许可证件。"
    "两输出分别对应罚款合法与可吊销许可证件。"
    (externalFacts := ["运输法律法规禁止运输物品、未经许可从事危险品航空运输、情节严重、罚款金额（分）。"])
    (fun prohibitedGoods unlicensedDangerousGoods serious fineFen =>
      let violated := prohibitedGoods.or unlicensedDangerousGoods
      (violated.and (inClosedRange 50000000 200000000 fineFen), violated.and serious))

/-- 第246条全称充要刻画。 -/
theorem art246_dangerous_goods_iff (p d s : FactStatus) (fine : Option Nat) :
    ((art246ProhibitedAndDangerousGoodsLiability.expected p d s fine).1 = .established ↔
      (p = .established ∨ d = .established) ∧
      ∃ n, fine = some n ∧ 50000000 ≤ n ∧ n ≤ 200000000) ∧
    ((art246ProhibitedAndDangerousGoodsLiability.expected p d s fine).1 = .negated ↔
      (p = .negated ∧ d = .negated) ∨
      ∃ n, fine = some n ∧ (n < 50000000 ∨ 200000000 < n)) ∧
    ((art246ProhibitedAndDangerousGoodsLiability.expected p d s fine).2 = .established ↔
      (p = .established ∨ d = .established) ∧ s = .established) ∧
    ((art246ProhibitedAndDangerousGoodsLiability.expected p d s fine).2 = .negated ↔
      (p = .negated ∧ d = .negated) ∨ s = .negated) := by
  simp [art246ProhibitedAndDangerousGoodsLiability, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第247条安检违法双罚三阶核验输入（罚款均为整数分）。 -/
@[legal_model] structure Art247SecurityScreeningLiabilityFacts where
  failedLawfulScreening : FactStatus
  serious : FactStatus
  especiallySerious : FactStatus
  unitFineFen : Option Nat
  responsiblePersonFineFen : Option Nat

/-- 第247条三输出：单位罚款合法（10–50万/严重50–200万）、责任人员罚款合法（1–5万/严重5–20万）、情节特别严重可吊证。 -/
@[legal_auxiliary "第247条安检违法双罚三输出"]
structure Art247SecurityScreeningLiabilityOutcome where
  unitFineOk : FactStatus
  responsibleFineOk : FactStatus
  mayRevokePermit : FactStatus
  deriving DecidableEq, Repr

/-- 第247条：运输机场、公共航空运输企业不依法开展安检工作，实行单位与直接负责主管/责任人员两级双罚及特别严重吊证。 -/
@[legal_model] def art247SecurityScreeningLiability :
    LegalModel (Art247SecurityScreeningLiabilityFacts → Art247SecurityScreeningLiabilityOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 247, "1"⟩, "违反本法规定，运输机场、公共航空运输企业不依法开展安全检查工作的，由国务院民用航空主管部门责令改正，处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员，处一万元以上五万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款，对直接负责的主管人员和其他直接责任人员，处五万元以上二十万元以下的罚款；情节特别严重的，可以吊销违法运输机场、公共航空运输企业的相关许可证件。"⟩
    "不依法开展安检触发责令改正与双罚：一般档单位 10,000,000–50,000,000 分、责任人 1,000,000–5,000,000 分；情节严重单位 50,000,000–200,000,000 分、责任人 5,000,000–20,000,000 分；情节特别严重可吊销相关许可证件。"
    "衔接第165、166条安检实务规范。"
    (externalFacts := ["运输机场或公航企业不依法开展安检、情节严重、情节特别严重、单位罚款（分）、责任人罚款（分）。"])
    (fun f =>
      let unitOk := f.failedLawfulScreening.and
        ((f.serious.not.and (inClosedRange 10000000 50000000 f.unitFineFen)).or
         (f.serious.and (inClosedRange 50000000 200000000 f.unitFineFen)))
      let respOk := f.failedLawfulScreening.and
        ((f.serious.not.and (inClosedRange 1000000 5000000 f.responsiblePersonFineFen)).or
         (f.serious.and (inClosedRange 5000000 20000000 f.responsiblePersonFineFen)))
      ⟨unitOk, respOk, f.failedLawfulScreening.and f.especiallySerious⟩)

/-- 第247条全称充要刻画。 -/
theorem art247_security_screening_liability_iff (f : Art247SecurityScreeningLiabilityFacts) :
    ((art247SecurityScreeningLiability.expected f).unitFineOk = .established ↔
      f.failedLawfulScreening = .established ∧
      ((f.serious = .negated ∧ ∃ n, f.unitFineFen = some n ∧ 10000000 ≤ n ∧ n ≤ 50000000) ∨
       (f.serious = .established ∧ ∃ n, f.unitFineFen = some n ∧ 50000000 ≤ n ∧ n ≤ 200000000))) ∧
    ((art247SecurityScreeningLiability.expected f).unitFineOk = .negated ↔
      f.failedLawfulScreening = .negated ∨
      ((f.serious = .established ∨ ∃ n, f.unitFineFen = some n ∧ (n < 10000000 ∨ 50000000 < n)) ∧
       (f.serious = .negated ∨ ∃ n, f.unitFineFen = some n ∧ (n < 50000000 ∨ 200000000 < n)))) ∧
    ((art247SecurityScreeningLiability.expected f).responsibleFineOk = .established ↔
      f.failedLawfulScreening = .established ∧
      ((f.serious = .negated ∧ ∃ n, f.responsiblePersonFineFen = some n ∧ 1000000 ≤ n ∧ n ≤ 5000000) ∨
       (f.serious = .established ∧ ∃ n, f.responsiblePersonFineFen = some n ∧ 5000000 ≤ n ∧ n ≤ 20000000))) ∧
    ((art247SecurityScreeningLiability.expected f).responsibleFineOk = .negated ↔
      f.failedLawfulScreening = .negated ∨
      ((f.serious = .established ∨ ∃ n, f.responsiblePersonFineFen = some n ∧ (n < 1000000 ∨ 5000000 < n)) ∧
       (f.serious = .negated ∨ ∃ n, f.responsiblePersonFineFen = some n ∧ (n < 5000000 ∨ 20000000 < n)))) ∧
    ((art247SecurityScreeningLiability.expected f).mayRevokePermit = .established ↔
      f.failedLawfulScreening = .established ∧ f.especiallySerious = .established) ∧
    ((art247SecurityScreeningLiability.expected f).mayRevokePermit = .negated ↔
      f.failedLawfulScreening = .negated ∨ f.especiallySerious = .negated) := by
  simp [art247SecurityScreeningLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
    not_eq_negated_iff, inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第248条第1–3款：无证公共航空运输（50–200万）、无证经营性通用航空（10–50万）、未备案非经营性通用航空逾期（3–5万）。 -/
@[legal_model] def art248UnlicensedAviationOpsLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 248, "1"⟩, "违反本法规定，未经许可从事公共航空运输的，由国务院民用航空主管部门责令停止违法行为，没收违法所得，并处五十万元以上二百万元以下的罚款。"⟩
    "三款依次区分无证公共航空运输（50,000,000–200,000,000 分）、无证经营性通航（10,000,000–50,000,000 分）与未备案非经营性通航逾期未改（3,000,000–5,000,000 分）。"
    "注意非经营性通航未备案须先责令限期改正，仅逾期未改正方处 3–5 万元罚款。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 248, "2"⟩, "违反本法规定，未经许可从事经营性通用航空活动的，由国务院民用航空主管部门责令停止违法行为，没收违法所得，并处十万元以上五十万元以下的罚款。"⟩ "第2款无证经营性通航罚款10–50万元。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 248, "3"⟩, "违反本法规定，从事非经营性通用航空活动未向国务院民用航空主管部门备案的，由国务院民用航空主管部门责令限期改正；逾期未改正的，处三万元以上五万元以下的罚款。"⟩ "第3款非经营性通航未备案逾期3–5万元。"])
    (externalFacts := ["无证从事公共航空运输、无证从事经营性通航、非经营性通航未备案、逾期未改正、罚款金额（分）。"])
    (fun unlicensedPublic unlicensedCommercialGa unfiledNonCommercialGa overdue fineFen =>
      (unlicensedPublic.and (inClosedRange 50000000 200000000 fineFen),
       unlicensedCommercialGa.and (inClosedRange 10000000 50000000 fineFen),
       unfiledNonCommercialGa.and (overdue.and (inClosedRange 3000000 5000000 fineFen))))

/-- 第248条全称充要刻画。 -/
theorem art248_unlicensed_ops_iff (pub cga nga ov : FactStatus) (fine : Option Nat) :
    ((art248UnlicensedAviationOpsLiability.expected pub cga nga ov fine).1 = .established ↔
      pub = .established ∧ ∃ n, fine = some n ∧ 50000000 ≤ n ∧ n ≤ 200000000) ∧
    ((art248UnlicensedAviationOpsLiability.expected pub cga nga ov fine).1 = .negated ↔
      pub = .negated ∨ ∃ n, fine = some n ∧ (n < 50000000 ∨ 200000000 < n)) ∧
    ((art248UnlicensedAviationOpsLiability.expected pub cga nga ov fine).2.1 = .established ↔
      cga = .established ∧ ∃ n, fine = some n ∧ 10000000 ≤ n ∧ n ≤ 50000000) ∧
    ((art248UnlicensedAviationOpsLiability.expected pub cga nga ov fine).2.1 = .negated ↔
      cga = .negated ∨ ∃ n, fine = some n ∧ (n < 10000000 ∨ 50000000 < n)) ∧
    ((art248UnlicensedAviationOpsLiability.expected pub cga nga ov fine).2.2 = .established ↔
      nga = .established ∧ ov = .established ∧ ∃ n, fine = some n ∧ 3000000 ≤ n ∧ n ≤ 5000000) ∧
    ((art248UnlicensedAviationOpsLiability.expected pub cga nga ov fine).2.2 = .negated ↔
      nga = .negated ∨ ov = .negated ∨ ∃ n, fine = some n ∧ (n < 3000000 ∨ 5000000 < n)) := by
  simp [art248UnlicensedAviationOpsLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-! ## 第249–251条：能力不足限缩、证后不符吊证、安保方案未备与旅客权益六项处罚（含机场运营人范围切分） -/

/-- 第249条第1–2款：运行效率低/不符合航班正常要求/安全保障能力不足可暂停受理新增业务或限缩范围；已获许可不再符合许可条件限期整改并可暂停/限缩，逾期仍不符必吊销许可证件。 -/
@[legal_model] def art249CapacityRestrictionAndPostPermitRevocation :
    LegalModel (FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 249, "1"⟩, "公共航空运输企业、通用航空企业、民用机场航班运行效率较低、不符合航班正常管理要求或者安全运营保障能力不足的，国务院民用航空主管部门可以暂停受理其新增业务申请或者限缩其业务范围。"⟩
    "效率/正常/安全能力任一不足可暂停受理或限缩业务；已持证单位/个人出现不符合许可条件时，责令限期整改且可暂停或限缩，逾期仍不符合许可条件的应当吊销相关许可证件。"
    "三输出分别对应：可暂停受理或限缩业务、触发限期整改、触发逾期吊销许可证件。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 249, "2"⟩, "已经取得许可的从事民用航空生产经营活动的单位或者个人出现不符合许可条件的情形的，由国务院民用航空主管部门限期整改，可以暂停受理其新增业务申请或者限缩其业务范围；逾期仍不符合许可条件的，吊销相关许可证件。"⟩ "第2款持证后不符合许可条件限期整改及逾期吊证。"])
    (externalFacts := ["运行效率低/不符航班正常要求/安全保障能力不足、已持证主体不再符合许可条件、逾期整改仍不符合许可条件。"])
    (fun operationalDeficiency licensedEntityNonCompliant stillNonCompliantAfterDeadline =>
      (operationalDeficiency.or licensedEntityNonCompliant,
       licensedEntityNonCompliant,
       licensedEntityNonCompliant.and stillNonCompliantAfterDeadline))

/-- 第249条全称充要刻画。 -/
theorem art249_capacity_revocation_iff (op nc ov : FactStatus) :
    ((art249CapacityRestrictionAndPostPermitRevocation.expected op nc ov).1 = .established ↔
      op = .established ∨ nc = .established) ∧
    ((art249CapacityRestrictionAndPostPermitRevocation.expected op nc ov).1 = .negated ↔
      op = .negated ∧ nc = .negated) ∧
    ((art249CapacityRestrictionAndPostPermitRevocation.expected op nc ov).2.1 = .established ↔
      nc = .established) ∧
    ((art249CapacityRestrictionAndPostPermitRevocation.expected op nc ov).2.1 = .negated ↔
      nc = .negated) ∧
    ((art249CapacityRestrictionAndPostPermitRevocation.expected op nc ov).2.2 = .established ↔
      nc = .established ∧ ov = .established) ∧
    ((art249CapacityRestrictionAndPostPermitRevocation.expected op nc ov).2.2 = .negated ↔
      nc = .negated ∨ ov = .negated) := by
  simp [art249CapacityRestrictionAndPostPermitRevocation, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第250条：未制定民航安保方案并备案，责令限期改正；逾期未改处1–10万元；情节严重处10–20万元。 -/
@[legal_model] def art250SecurityProgramFilingLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 250, "1"⟩, "违反本法规定，未制定民用航空安全保卫方案并备案的，由国务院民用航空主管部门责令限期改正；逾期未改正的，处一万元以上十万元以下的罚款；情节严重的，处十万元以上二十万元以下的罚款。"⟩
    "未制定并备案安保方案须先责令限期改正；逾期未改一般处 1,000,000–10,000,000 分，情节严重处 10,000,000–20,000,000 分。"
    "未逾期时不触发罚款。"
    (externalFacts := ["未制定安保方案并备案、逾期未改正、情节严重、罚款金额（分）。"])
    (fun unfiled overdue serious fineFen =>
      let base := unfiled.and overdue
      (base.and (serious.not.and (inClosedRange 1000000 10000000 fineFen)),
       base.and (serious.and (inClosedRange 10000000 20000000 fineFen))))

/-- 第250条全称充要刻画。 -/
theorem art250_security_program_liability_iff (u ov s : FactStatus) (fine : Option Nat) :
    ((art250SecurityProgramFilingLiability.expected u ov s fine).1 = .established ↔
      u = .established ∧ ov = .established ∧ s = .negated ∧
      ∃ n, fine = some n ∧ 1000000 ≤ n ∧ n ≤ 10000000) ∧
    ((art250SecurityProgramFilingLiability.expected u ov s fine).1 = .negated ↔
      u = .negated ∨ ov = .negated ∨ s = .established ∨
      ∃ n, fine = some n ∧ (n < 1000000 ∨ 10000000 < n)) ∧
    ((art250SecurityProgramFilingLiability.expected u ov s fine).2 = .established ↔
      u = .established ∧ ov = .established ∧ s = .established ∧
      ∃ n, fine = some n ∧ 10000000 ≤ n ∧ n ≤ 20000000) ∧
    ((art250SecurityProgramFilingLiability.expected u ov s fine).2 = .negated ↔
      u = .negated ∨ ov = .negated ∨ s = .negated ∨
      ∃ n, fine = some n ∧ (n < 10000000 ∨ 20000000 < n)) := by
  simp [art250SecurityProgramFilingLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff, and_assoc, or_assoc]

/-- 第251条第1款明列的六项旅客权益、保险与应急援救违法情形。 -/
@[legal_model, legal_non_action] inductive Art251Violation where
  | lackPassengerCargoOrThirdPartyInsurance
  | nonCompliantGeneralConditions
  | delayNoticeOrServiceFailure
  | complaintChannelOrHandlingFailure
  | familyAssistancePlanOrExecutionFailure
  | accidentEmergencyRescueFailure
  deriving DecidableEq, Repr

/-- 第251条六项违法清单。 -/
@[legal_model] def art251Violations : LegalModel (List Art251Violation) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "1"⟩, "违反本法规定，公共航空运输企业和从事定期运输的通用航空企业有下列情形之一的，由国务院民用航空主管部门责令限期改正；逾期未改正的，处五万元以上二十万元以下的罚款；情节严重的，处二十万元以上一百万元以下的罚款；情节特别严重的，可以吊销相关许可证件："⟩
    "公共航空运输企业与从事定期运输的通用航空企业适用全部六项违法；民用机场运营人依据第2款仅就第三项至第六项受罚。"
    "精确锁定第2款对机场运营人排除第一、二项的适用边界。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "1.1"⟩, "（一）未就所从事的运输的旅客、行李、货物以及可能对第三人承担的赔偿责任依法投保责任保险或者取得相应的财务担保；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "1.2"⟩, "（二）未按规定制定、发布、备案或者告知运输总条件等格式条款，或者未在售票等环节中明确告知旅客；"⟩ "第二项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "1.3"⟩, "（三）航班延误或者取消，未按规定发布信息通告，或者未按要求开展处置和旅客服务工作；"⟩ "第三项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "1.4"⟩, "（四）未向社会公布投诉受理方式等信息，未按要求受理、处理旅客投诉或者未及时向投诉人反馈相关情况；"⟩ "第四项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "1.5"⟩, "（五）未依法制定民用航空器事故家属援助计划，或者未按计划做好家属援助工作；"⟩ "第五项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "1.6"⟩, "（六）发生民用航空器事故，未按规定开展应急援救。"⟩ "第六项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "2"⟩, "民用机场运营人有前款第三项至第六项情形的，依照前款规定处罚。"⟩ "第2款民用机场运营人仅适用第三项至第六项。"])
    [.lackPassengerCargoOrThirdPartyInsurance, .nonCompliantGeneralConditions,
     .delayNoticeOrServiceFailure, .complaintChannelOrHandlingFailure,
     .familyAssistancePlanOrExecutionFailure, .accidentEmergencyRescueFailure]

/-- 第251条六项违法词项映射。 -/
@[legal_model] def art251ViolationTerms :
    LegalModel.EnumerationMapping art251Violations :=
  art251Violations.mapAtoms [
    ("未就所从事的运输的旅客、行李、货物以及可能对第三人承担的赔偿责任依法投保责任保险或者取得相应的财务担保", .lackPassengerCargoOrThirdPartyInsurance),
    ("未按规定制定、发布、备案或者告知运输总条件等格式条款，或者未在售票等环节中明确告知旅客", .nonCompliantGeneralConditions),
    ("航班延误或者取消，未按规定发布信息通告，或者未按要求开展处置和旅客服务工作", .delayNoticeOrServiceFailure),
    ("未向社会公布投诉受理方式等信息，未按要求受理、处理旅客投诉或者未及时向投诉人反馈相关情况", .complaintChannelOrHandlingFailure),
    ("未依法制定民用航空器事故家属援助计划，或者未按计划做好家属援助工作", .familyAssistancePlanOrExecutionFailure),
    ("发生民用航空器事故，未按规定开展应急援救", .accidentEmergencyRescueFailure)
  ]

/-- 第251条区分两类受罚主体：公共/定期通航企业 vs. 民用机场运营人。 -/
@[legal_model, legal_non_action] inductive Art251SubjectKind where
  | publicOrScheduledGaEnterprise
  | civilAirportOperator
  deriving DecidableEq, Repr

/-- 第251条主体类别清单。 -/
@[legal_model] def art251SubjectKinds : LegalModel (List Art251SubjectKind) :=
  LegalModel.literal
    art251Violations.reading.source
    "区分第1款公共航空运输企业/从事定期运输的通用航空企业与第2款民用机场运营人两类受罚主体。"
    "两类主体的应罚事项范围不同。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 251, "2"⟩, "民用机场运营人有前款第三项至第六项情形的，依照前款规定处罚。"⟩ "第2款民用机场运营人。"])
    [.publicOrScheduledGaEnterprise, .civilAirportOperator]

/-- 第251条主体词项映射。 -/
@[legal_model] def art251SubjectKindTerms :
    LegalModel.EnumerationMapping art251SubjectKinds :=
  art251SubjectKinds.mapAtoms [
    ("公共航空运输企业和从事定期运输的通用航空企业", .publicOrScheduledGaEnterprise),
    ("民用机场运营人", .civilAirportOperator)
  ]

/-- 第251条核验输入。 -/
@[legal_model] structure Art251LiabilityFacts where
  subject : Art251SubjectKind
  violation : Art251Violation
  violationCommitted : FactStatus
  overdueRectification : FactStatus
  serious : FactStatus
  especiallySerious : FactStatus
  fineFen : Option Nat

/-- 第251条三输出：属于该主体的法定受罚事项且成立、逾期/严重档罚款合法（5–20万/20–100万）、情节特别严重可吊证。 -/
@[legal_auxiliary "第251条旅客权益与应急援救违法三输出"]
structure Art251LiabilityOutcome where
  actionableViolation : FactStatus
  fineInRange : FactStatus
  mayRevokePermit : FactStatus
  deriving DecidableEq, Repr

/-- 判断该项违法是否属于指定主体的第251条法定受罚范围（机场运营人仅含第3–6项）。 -/
@[legal_auxiliary "判定第251条违法项对不同主体的适用范围"]
def art251ApplicableToSubject (s : Art251SubjectKind) (v : Art251Violation) : Bool :=
  match s, v with
  | .publicOrScheduledGaEnterprise, _ => true
  | .civilAirportOperator, .lackPassengerCargoOrThirdPartyInsurance => false
  | .civilAirportOperator, .nonCompliantGeneralConditions => false
  | .civilAirportOperator, _ => true

/-- 第251条第1–2款：按主体与违法事项切分触发、逾期5–20万、情节严重20–100万、情节特别严重可吊证。 -/
@[legal_model] def art251PassengerRightsAndRescueLiability :
    LegalModel (Art251LiabilityFacts → Art251LiabilityOutcome) :=
  LegalModel.literal
    art251Violations.reading.source
    "公共/定期通航企业涵盖六项违法，民用机场运营人仅涵盖第3–6项；逾期未改正处 5,000,000–20,000,000 分，情节严重处 20,000,000–100,000,000 分，情节特别严重可吊销相关许可证件。"
    "对机场运营人主张第1或第2项时，本条直接输出 `.negated`。"
    (externalFacts := ["主体类型、违法项、违法事实成立、逾期未改正、情节严重、情节特别严重、罚款金额（分）。"])
    (fun f =>
      let actionable :=
        (FactStatus.ofBool (art251ApplicableToSubject f.subject f.violation)).and f.violationCommitted
      let fineOk := actionable.and
        (f.overdueRectification.and
          ((f.serious.not.and (inClosedRange 5000000 20000000 f.fineFen)).or
           (f.serious.and (inClosedRange 20000000 100000000 f.fineFen))))
      let revokeOk := actionable.and f.especiallySerious
      ⟨actionable, fineOk, revokeOk⟩)

/-- 第251条全称充要刻画（锁定机场运营人排除第1–2项与三阶处罚区间）。 -/
theorem art251_passenger_rights_liability_iff (f : Art251LiabilityFacts) :
    ((art251PassengerRightsAndRescueLiability.expected f).actionableViolation = .established ↔
      art251ApplicableToSubject f.subject f.violation = true ∧ f.violationCommitted = .established) ∧
    ((art251PassengerRightsAndRescueLiability.expected f).actionableViolation = .negated ↔
      art251ApplicableToSubject f.subject f.violation = false ∨ f.violationCommitted = .negated) ∧
    ((art251PassengerRightsAndRescueLiability.expected f).fineInRange = .established ↔
      art251ApplicableToSubject f.subject f.violation = true ∧
      f.violationCommitted = .established ∧ f.overdueRectification = .established ∧
      ((f.serious = .negated ∧ ∃ n, f.fineFen = some n ∧ 5000000 ≤ n ∧ n ≤ 20000000) ∨
       (f.serious = .established ∧ ∃ n, f.fineFen = some n ∧ 20000000 ≤ n ∧ n ≤ 100000000))) ∧
    ((art251PassengerRightsAndRescueLiability.expected f).fineInRange = .negated ↔
      art251ApplicableToSubject f.subject f.violation = false ∨
      f.violationCommitted = .negated ∨ f.overdueRectification = .negated ∨
      ((f.serious = .established ∨ ∃ n, f.fineFen = some n ∧ (n < 5000000 ∨ 20000000 < n)) ∧
       (f.serious = .negated ∨ ∃ n, f.fineFen = some n ∧ (n < 20000000 ∨ 100000000 < n)))) ∧
    ((art251PassengerRightsAndRescueLiability.expected f).mayRevokePermit = .established ↔
      art251ApplicableToSubject f.subject f.violation = true ∧
      f.violationCommitted = .established ∧ f.especiallySerious = .established) ∧
    ((art251PassengerRightsAndRescueLiability.expected f).mayRevokePermit = .negated ↔
      art251ApplicableToSubject f.subject f.violation = false ∨
      f.violationCommitted = .negated ∨ f.especiallySerious = .negated) := by
  simp [art251PassengerRightsAndRescueLiability, FactStatus.and_eq_established_iff,
    and_eq_negated_iff, or_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, ofBool_eq_established_iff, ofBool_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第252–256条：限期限制乘机、信息报告处罚、监管人员处分、治安刑事衔接与故意犯罪吊照 -/

/-- 第252条：实施妨害民用航空运输安全和秩序的行为情节严重的，民航主管部门可以在一定期限内限制其乘坐民用航空器。 -/
@[legal_model] def art252FlightRestrictionMeasure :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 252, "1"⟩, "违反本法规定，实施妨害民用航空运输安全和秩序的行为情节严重的，国务院民用航空主管部门可以在一定期限内限制其乘坐民用航空器。"⟩
    "实施第171条等妨害民航运输安全秩序行为且达情节严重程度时，民航主管部门方可对其实施限期限制乘机措施。"
    "一般轻微妨害行为不触发限期限制乘机。"
    (externalFacts := ["实施妨害民航运输安全和秩序行为、情节严重。"])
    (fun committedDisruptiveAct serious => committedDisruptiveAct.and serious)

/-- 第252条全称充要刻画。 -/
theorem art252_flight_restriction_iff (a s : FactStatus) :
    (art252FlightRestrictionMeasure.expected a s = .established ↔
      a = .established ∧ s = .established) ∧
    (art252FlightRestrictionMeasure.expected a s = .negated ↔
      a = .negated ∨ s = .negated) := by
  simp [art252FlightRestrictionMeasure, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第253条明列的两项民航资料与安全信息报送违法情形。 -/
@[legal_model, legal_non_action] inductive Art253ReportingViolation where
  | failureToProvideStatisticalData
  | failureInSafetyInfoSystemOrReporting
  deriving DecidableEq, Repr

/-- 第253条两项报送违法清单。 -/
@[legal_model] def art253ReportingViolations : LegalModel (List Art253ReportingViolation) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 253, "1"⟩, "违反本法规定，从事民用航空生产经营活动的单位有下列情形之一的，由国务院民用航空主管部门责令限期改正；逾期未改正的，处五万元以上二十万元以下的罚款："⟩
    "民航生产经营单位未按统计调查制度报送资料，或未建安全信息制度/未按规定报告发布安全信息的，责令限改；逾期未改处 5,000,000–20,000,000 分罚款。"
    "直接衔接第230条第2款与第231条义务。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 253, "1.1"⟩, "（一）未按照民用航空统计调查制度等规定，向国务院民用航空主管部门提供相关资料；"⟩ "第一项。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 253, "1.2"⟩, "（二）未建立民用航空安全信息收集、分析和发布制度，或者未按照规定报告或者发布安全信息。"⟩ "第二项。"])
    [.failureToProvideStatisticalData, .failureInSafetyInfoSystemOrReporting]

/-- 第253条报送违法词项映射。 -/
@[legal_model] def art253ReportingViolationTerms :
    LegalModel.EnumerationMapping art253ReportingViolations :=
  art253ReportingViolations.mapAtoms [
    ("未按照民用航空统计调查制度等规定，向国务院民用航空主管部门提供相关资料", .failureToProvideStatisticalData),
    ("未建立民用航空安全信息收集、分析和发布制度，或者未按照规定报告或者发布安全信息", .failureInSafetyInfoSystemOrReporting)
  ]

/-- 第253条：两项信息报送违法限期改正与逾期5–20万元罚款。 -/
@[legal_model] def art253ReportingLiability :
    LegalModel ((Art253ReportingViolation → FactStatus) → FactStatus → Option Nat → FactStatus) :=
  LegalModel.literal
    art253ReportingViolations.reading.source
    "两项报送违法任一成立且经责令限期改正逾期未改的，处 5,000,000–20,000,000 分罚款。"
    "未逾期时不触发罚款。"
    (externalFacts := ["两项报送违法状态、逾期未改正、罚款金额（分）。"])
    (fun violationPresent overdue fineFen =>
      (anyStatus (art253ReportingViolations.expected.map violationPresent)).and
        (overdue.and (inClosedRange 5000000 20000000 fineFen)))

/-- 第253条全称充要刻画。 -/
theorem art253_reporting_liability_iff
    (v : Art253ReportingViolation → FactStatus) (ov : FactStatus) (fine : Option Nat) :
    (art253ReportingLiability.expected v ov fine = .established ↔
      (∃ k ∈ art253ReportingViolations.expected, v k = .established) ∧
      ov = .established ∧ ∃ n, fine = some n ∧ 5000000 ≤ n ∧ n ≤ 20000000) ∧
    (art253ReportingLiability.expected v ov fine = .negated ↔
      (∀ k ∈ art253ReportingViolations.expected, v k = .negated) ∨
      ov = .negated ∨ ∃ n, fine = some n ∧ (n < 5000000 ∨ 20000000 < n)) := by
  simp [art253ReportingLiability, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    anyStatus_eq_established_iff, anyStatus_eq_negated_iff,
    inClosedRange_eq_established_iff, inClosedRange_eq_negated_iff]

/-- 第254条：民航主管部门和地区民航管理机构工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分。 -/
@[legal_model] def art254RegulatorOfficialDiscipline :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 254, "1"⟩, "国务院民用航空主管部门和地区民用航空管理机构的工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分。"⟩
    "民航主管部门或地区民航管理机构工作人员实施玩忽职守、滥用职权或徇私舞弊任一行为即依法给予处分。"
    "构成犯罪者另依刑法追责。"
    (externalFacts := ["系民航主管部门或地区民航管理机构工作人员、玩忽职守、滥用职权、徇私舞弊。"])
    (fun isAviationOfficial dereliction abuseOfPower favoritism =>
      isAviationOfficial.and (dereliction.or (abuseOfPower.or favoritism)))

/-- 第254条全称充要刻画。 -/
theorem art254_regulator_discipline_iff (o d a f : FactStatus) :
    (art254RegulatorOfficialDiscipline.expected o d a f = .established ↔
      o = .established ∧ (d = .established ∨ a = .established ∨ f = .established)) ∧
    (art254RegulatorOfficialDiscipline.expected o d a f = .negated ↔
      o = .negated ∨ (d = .negated ∧ a = .negated ∧ f = .negated)) := by
  simp [art254RegulatorOfficialDiscipline, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第255条：危害民航安全或扰乱民航秩序行为构成违反治安管理行为的由公安机关给予治安管理处罚；构成犯罪的依法追究刑事责任。 -/
@[legal_model] def art255PublicSecurityAndCriminalLink :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 255, "1"⟩, "违反本法规定，实施危害民用航空安全或者扰乱民用航空秩序的行为，构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"⟩
    "实施危害民航安全或扰乱民航秩序行为，构成违反治安管理行为的由公安机关依法治安处罚，构成犯罪的依法追究刑事责任。"
    "第一输出为触发公安机关治安管理处罚，第二输出为触发刑事追责。"
    (externalFacts := ["实施危害民航安全或扰乱民航秩序行为、构成违反治安管理行为、构成犯罪。"])
    (fun endangeredSafetyOrOrder isPublicSecurityOffense constitutesCrime =>
      (endangeredSafetyOrOrder.and isPublicSecurityOffense,
       endangeredSafetyOrOrder.and constitutesCrime))

/-- 第255条全称充要刻画。 -/
theorem art255_public_security_criminal_iff (e ps cr : FactStatus) :
    ((art255PublicSecurityAndCriminalLink.expected e ps cr).1 = .established ↔
      e = .established ∧ ps = .established) ∧
    ((art255PublicSecurityAndCriminalLink.expected e ps cr).1 = .negated ↔
      e = .negated ∨ ps = .negated) ∧
    ((art255PublicSecurityAndCriminalLink.expected e ps cr).2 = .established ↔
      e = .established ∧ cr = .established) ∧
    ((art255PublicSecurityAndCriminalLink.expected e ps cr).2 = .negated ↔
      e = .negated ∨ cr = .negated) := by
  simp [art255PublicSecurityAndCriminalLink, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第256条：航空人员因故意犯罪被判处刑罚的，由国务院民用航空主管部门吊销相关执照（排除过失犯罪）。 -/
@[legal_model] def art256IntentionalCrimeLicenseRevocation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 256, "1"⟩, "航空人员因故意犯罪被判处刑罚的，由国务院民用航空主管部门吊销相关执照。"⟩
    "航空人员须同时满足系故意犯罪（非过失犯罪）且被判处刑罚，方触发国务院民用航空主管部门强制吊销相关执照。"
    "过失犯罪或免予刑事处罚不落入本条强制吊照条件。"
    (externalFacts := ["属于航空人员、构成故意犯罪、已被判处刑罚。"])
    (fun isAviationPersonnel isIntentionalCrime sentencedToCriminalPunishment =>
      isAviationPersonnel.and (isIntentionalCrime.and sentencedToCriminalPunishment))

/-- 第256条全称充要刻画。 -/
theorem art256_intentional_crime_revocation_iff (p i s : FactStatus) :
    (art256IntentionalCrimeLicenseRevocation.expected p i s = .established ↔
      p = .established ∧ i = .established ∧ s = .established) ∧
    (art256IntentionalCrimeLicenseRevocation.expected p i s = .negated ↔
      p = .negated ∨ i = .negated ∨ s = .negated) := by
  simp [art256IntentionalCrimeLicenseRevocation, FactStatus.and_eq_established_iff,
    and_eq_negated_iff]

end CnLaw.Semantics.Economic.CivilAviation.LiabilityOperationsSecurityAndCompliance
