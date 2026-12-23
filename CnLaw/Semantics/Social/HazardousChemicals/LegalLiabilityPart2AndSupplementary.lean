import CnLaw.Semantics.Social.HazardousChemicals.Common

/-!
# 《中华人民共和国危险化学品安全法》第九章（下）与第十章 附则（不含第 120、124 条：第 108–119、121–123、125–127 条）

本模块基于 2025 年 12 月 27 日通过、2026 年 5 月 1 日施行的《中华人民共和国危险化学品安全法》
（`cn_06_030`）官方原文，严格避开在途开放 PR 已覆盖的第 120、124 条，对第九章后半段 12 条（第 108–119 条）
及第十章附则其余 6 条（第 121–123、125–127 条）共 18 条进行纯内核三态建模、精确整数分罚款验证、
港区内储罐监管分界分析及 `TimePeriod.Ymd` 精确施行日期边界证明。
-/

namespace CnLaw.Semantics.Social.HazardousChemicals.LegalLiabilityPart2AndSupplementary

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Social.HazardousChemicals.Common

/-! ## 第九章后半段：运输、伪造倒卖许可证与公职人员法律责任（第 108–119 条） -/

/-- 第一百零八条：未依法取得道路/水路危险货物运输许可或未备案从事运输转致道路/水路运输法律法规处罚。 -/
@[legal_model] def art108UnlicensedTransportCrossRefModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 108, "1"⟩
      "未依法取得危险货物道路运输许可、相应危险货物水路运输许可或者未办理备案手续，从事危险化学品道路运输、水路运输的，分别依照有关道路运输、水路运输的法律、行政法规的规定处理、处罚。")
    "未取得相应道路或水路危险货物运输许可或未办理备案即从事危险化学品道路水路运输的，触发道路运输/水路运输专门法律法规处罚转致。"
    "两项前提合取判定转致触发。"
    (fun engagesRoadOrWaterwayHazchemTransport lacksRequiredPermitOrFiling =>
      engagesRoadOrWaterwayHazchemTransport.and lacksRequiredPermitOrFiling)
    (externalFacts := ["是否从事危险化学品道路或水路运输、是否未取得相应许可或未办理备案手续。"])

/-- 第一百零八条：无证运输专门法转致全称充要条件。 -/
theorem art108_unlicensed_transport_cross_ref_iff (tr lack : FactStatus) :
    (art108UnlicensedTransportCrossRefModel.expected tr lack = .established ↔
      tr = .established ∧ lack = .established) ∧
    (art108UnlicensedTransportCrossRefModel.expected tr lack = .negated ↔
      tr = .negated ∨ lack = .negated) := by
  simp [art108UnlicensedTransportCrossRefModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百零九条：交通部门十项运输违规（`[5万, 50万]`、逾期停产整顿及个人 `[1万, 5万]`）及水路申报员/装箱检查员警告暂停吊销资格。 -/
@[legal_model] def art109TransportTenViolationsLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1"⟩
      "有下列情形之一的，由交通运输主管部门责令限期改正，处五万元以上五十万元以下的罚款；逾期不改正的，责令停产停业整顿，对其直接负责的主管人员和其他直接责任人员处一万元以上五万元以下的罚款：")
    "十项运输从业资格、装卸监控、集装箱装箱、安全防护、实时监控、内河适装证、单船限量、内河码头泊位、托运清单说明书标签、稳定剂违规由交通部门罚 5–50 万元，逾期停产整顿并罚个人 1–5 万元；第二款水路申报员与装箱检查员违规警告、情节严重暂停直至吊销资格。"
    "六元组分别刻画第一款触发、逾期升格触发、第二款警告触发、第二款情节严重暂停吊销触发、单位罚款幅度与个人罚款幅度。"
    (fun anyTenViolations overdue declarantOrInspectorViol seriousP2 unitFineFen personFineFen =>
      (anyTenViolations, anyTenViolations.and overdue,
       declarantOrInspectorViol, declarantOrInspectorViol.and seriousP2,
       inRangeLimit 5000000 50000000 unitFineFen,
       inRangeLimit 1000000 5000000 personFineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.1"⟩ "（一）危险化学品道路运输企业、水路运输企业的驾驶人员、船员、装卸管理人员、押运人员、申报人员、集装箱装箱现场检查员未取得从业资格上岗作业；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.2"⟩ "（二）危险化学品的装卸作业未遵守安全作业标准、规程和制度，或者未在装卸管理人员的现场指挥或者监控下进行；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.3"⟩ "（三）水路运输危险化学品的集装箱装箱作业未在集装箱装箱现场检查员的指挥或者监控下进行，或者不符合积载、隔离的规范和要求；")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.4"⟩ "（四）运输危险化学品，未根据危险化学品的危险特性采取相应的安全防护措施，或者未配备必要的防护用品和应急救援器材、装备、设备和物资；")
        "第一款第四项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.5"⟩ "（五）危险化学品道路运输企业未对运输车辆、驾驶人员的作业状态进行实时监控、管理；")
        "第一款第五项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.6"⟩ "（六）使用未依法取得危险货物适装证书的船舶，通过内河运输危险化学品；")
        "第一款第六项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.7"⟩ "（七）通过内河运输危险化学品的承运人违反国务院交通运输主管部门对单船运输的危险化学品数量的限制性规定运输危险化学品；")
        "第一款第七项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.8"⟩ "（八）用于危险化学品运输作业的内河码头、泊位不符合国家有关安全规范，未与饮用水取水口保持国家规定的安全距离，或者未按照国家有关规定验收合格投入使用；")
        "第一款第八项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.9"⟩ "（九）托运人未向承运人提交电子或者纸质的危险货物托运清单说明所托运的危险化学品相关情况，未提供化学品安全技术说明书，或者未按照国家有关规定对所托运的危险化学品妥善包装并在危险化学品包装上粘贴、印刷、拴挂与包装内危险化学品相符的化学品安全标签；")
        "第一款第九项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "1.10"⟩ "（十）运输危险化学品需要添加抑制剂或者稳定剂，托运人未按照规定添加或者未将有关情况告知承运人。")
        "第一款第十项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 109, "2"⟩ "水路运输企业的申报人员、集装箱装箱现场检查员违反法律、行政法规或者规章关于危险化学品安全管理规定的，由交通运输主管部门责令限期改正，给予警告；情节严重的，责令暂停从业活动直至吊销其从业资格。")
        "第二款：水路申报员与集装箱装箱现场检查员违规阶梯处罚。"])
    (externalFacts := ["是否触犯十项交通违规之一、是否逾期不改正、申报员或检查员是否违规、是否情节严重、拟处单位与个人罚款（分）。"])

/-- 第一百零九条：六输出全称充要条件。 -/
theorem art109_transport_ten_violations_liability_iff
    (v10 ov di sp2 : FactStatus) (uf pf : Option Nat) :
    let r := art109TransportTenViolationsLiabilityModel.expected v10 ov di sp2 uf pf
    (r.1 = .established ↔ v10 = .established) ∧
    (r.1 = .negated ↔ v10 = .negated) ∧
    (r.2.1 = .established ↔ v10 = .established ∧ ov = .established) ∧
    (r.2.1 = .negated ↔ v10 = .negated ∨ ov = .negated) ∧
    (r.2.2.1 = .established ↔ di = .established) ∧
    (r.2.2.1 = .negated ↔ di = .negated) ∧
    (r.2.2.2.1 = .established ↔ di = .established ∧ sp2 = .established) ∧
    (r.2.2.2.1 = .negated ↔ di = .negated ∨ sp2 = .negated) ∧
    (r.2.2.2.2.1 = .established ↔ ∃ u, uf = some u ∧ 5000000 ≤ u ∧ u ≤ 50000000) ∧
    (r.2.2.2.2.1 = .negated ↔ ∃ u, uf = some u ∧ (u < 5000000 ∨ 50000000 < u)) ∧
    (r.2.2.2.2.2 = .established ↔ ∃ p, pf = some p ∧ 1000000 ≤ p ∧ p ≤ 5000000) ∧
    (r.2.2.2.2.2 = .negated ↔ ∃ p, pf = some p ∧ (p < 1000000 ∨ 5000000 < p)) := by
  simp [art109TransportTenViolationsLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百一十条：五项严重运输违规（`[20万, 30万]` + 没收违法所得、逾期停产整顿及个人 `[1万, 5万]`）及邮政快递收寄转致邮政法。 -/
@[legal_model] def art110SeriousTransportAndPostalLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 110, "1"⟩
      "有下列情形之一的，由交通运输主管部门责令限期改正，处二十万元以上三十万元以下的罚款，有违法所得的，没收违法所得；逾期不改正的，责令停产停业整顿，对其直接负责的主管人员和其他直接责任人员处一万元以上五万元以下的罚款：")
    "委托无证承运、内河封闭水域运剧毒、内河运禁运危化品、过通航建筑物未报或不服管理、普通货物夹带匿报谎报五项严重违规由交通部门罚 20–30 万元并没收违法所得，逾期停产整顿并罚个人 1–5 万元；邮政快递企业收寄危化品转致邮政法。"
    "六元组分别刻画五项违规触发、违法所得没收触发、逾期升格触发、邮政法转致触发、单位罚款与个人罚款幅度。"
    (fun anyFiveSerious hasIllegalGains overdue postalOrExpressAccepted unitFineFen personFineFen =>
      (anyFiveSerious, anyFiveSerious.and hasIllegalGains, anyFiveSerious.and overdue,
       postalOrExpressAccepted,
       inRangeLimit 20000000 30000000 unitFineFen,
       inRangeLimit 1000000 5000000 personFineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 110, "1.1"⟩ "（一）委托未依法取得相应许可或者办理备案手续的单位或者个人承运危险化学品；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 110, "1.2"⟩ "（二）通过内河封闭水域运输剧毒化学品；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 110, "1.3"⟩ "（三）通过内河水域运输国家规定禁止通过内河运输的危险化学品；")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 110, "1.4"⟩ "（四）载运危险化学品的船舶在内河航行时通过通航建筑物，未提前向通航建筑物运行单位报告，或者不服从交通运输主管部门管理；")
        "第一款第四项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 110, "1.5"⟩ "（五）在托运的普通货物中夹带危险化学品，或者将危险化学品匿报、谎报为普通货物托运。")
        "第一款第五项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 110, "2"⟩ "邮政企业、快递企业收寄危险化学品的，依照《中华人民共和国邮政法》的规定处理、处罚。")
        "第二款：邮政企业、快递企业收寄危化品依邮政法处理处罚。"])
    (externalFacts := ["是否触犯五项严重运输违规、是否有违法所得、是否逾期、邮政快递企业是否收寄、拟处单位与个人罚款（分）。"])

/-- 第一百一十条：六输出全称充要条件。 -/
theorem art110_serious_transport_and_postal_liability_iff
    (v5 ig ov post : FactStatus) (uf pf : Option Nat) :
    let r := art110SeriousTransportAndPostalLiabilityModel.expected v5 ig ov post uf pf
    (r.1 = .established ↔ v5 = .established) ∧
    (r.1 = .negated ↔ v5 = .negated) ∧
    (r.2.1 = .established ↔ v5 = .established ∧ ig = .established) ∧
    (r.2.1 = .negated ↔ v5 = .negated ∨ ig = .negated) ∧
    (r.2.2.1 = .established ↔ v5 = .established ∧ ov = .established) ∧
    (r.2.2.1 = .negated ↔ v5 = .negated ∨ ov = .negated) ∧
    (r.2.2.2.1 = .established ↔ post = .established) ∧
    (r.2.2.2.1 = .negated ↔ post = .negated) ∧
    (r.2.2.2.2.1 = .established ↔ ∃ u, uf = some u ∧ 20000000 ≤ u ∧ u ≤ 30000000) ∧
    (r.2.2.2.2.1 = .negated ↔ ∃ u, uf = some u ∧ (u < 20000000 ∨ 30000000 < u)) ∧
    (r.2.2.2.2.2 = .established ↔ ∃ p, pf = some p ∧ 1000000 ≤ p ∧ p ≤ 5000000) ∧
    (r.2.2.2.2.2 = .negated ↔ ∃ p, pf = some p ∧ (p < 1000000 ∨ 5000000 < p)) := by
  simp [art110SeriousTransportAndPostalLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百一十一条：公安机关四项道路运输重违（超载、不合格车辆、未经批准入限行区、无剧毒道路通行证）罚则 `[10万, 20万]`。 -/
@[legal_model] def art111PoliceRoadHeavyLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 111, "1"⟩ "有下列情形之一的，由公安机关责令限期改正，处十万元以上二十万元以下的罚款：")
    "超载、使用不合格车辆、未经公安批准进入限行区或无剧毒化学品道路运输通行证运剧毒任一情形，均由公安机关责令限期改正并处 10–20 万元罚款。"
    "两项输出分别刻画四项析取触发与 `[10_000_000, 20_000_000]` 分罚款幅度合规。"
    (fun overloaded unsafeVehicle unapprovedZoneEntry noToxicRoadPass fineFen =>
      (overloaded.or (unsafeVehicle.or (unapprovedZoneEntry.or noToxicRoadPass)),
       inRangeLimit 10000000 20000000 fineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 111, "1.1"⟩ "（一）超过运输车辆的核定载质量装载危险化学品；")
        "第一款第一项：超载。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 111, "1.2"⟩ "（二）使用安全技术条件不符合国家标准要求的车辆运输危险化学品；")
        "第一款第二项：车辆安全技术条件不合国标。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 111, "1.3"⟩ "（三）运输危险化学品的车辆未经公安机关批准进入危险化学品运输车辆限制通行的区域；")
        "第一款第三项：未经公安批准入限行区。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 111, "1.4"⟩ "（四）未取得剧毒化学品道路运输通行证，通过道路运输剧毒化学品。")
        "第一款第四项：无剧毒化学品道路运输通行证道路运剧毒。"])
    (externalFacts := ["是否超载、车辆是否不合国标、是否未经批准入限行区、是否无通行证运剧毒、拟处罚款（分）。"])

/-- 第一百一十一条：公安四项道路重违触发与 10–20 万元幅度全称充要条件。 -/
theorem art111_police_road_heavy_liability_iff
    (ov veh zn pass : FactStatus) (fn : Option Nat) :
    ((art111PoliceRoadHeavyLiabilityModel.expected ov veh zn pass fn).1 = .established ↔
      ov = .established ∨ veh = .established ∨ zn = .established ∨ pass = .established) ∧
    ((art111PoliceRoadHeavyLiabilityModel.expected ov veh zn pass fn).1 = .negated ↔
      ov = .negated ∧ veh = .negated ∧ zn = .negated ∧ pass = .negated) ∧
    ((art111PoliceRoadHeavyLiabilityModel.expected ov veh zn pass fn).2 = .established ↔
      ∃ x, fn = some x ∧ 10000000 ≤ x ∧ x ≤ 20000000) ∧
    ((art111PoliceRoadHeavyLiabilityModel.expected ov veh zn pass fn).2 = .negated ↔
      ∃ x, fn = some x ∧ (x < 10000000 ∨ 20000000 < x)) := by
  simp [art111PoliceRoadHeavyLiabilityModel, LegalModel.literal, or_est_iff, or_neg_iff,
    inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百一十二条：公安机关四项道路警示、押运、长停报告与途中事故警示报告违规罚则 `[5万, 10万]`。 -/
@[legal_model] def art112PoliceRoadGeneralLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 112, "1"⟩ "有下列情形之一的，由公安机关责令限期改正，处五万元以上十万元以下的罚款：")
    "车辆警示标志违规、不按要求配备押运员、剧毒易制爆较长停车不报公安、途中丢失被盗被抢流散泄漏不采取措施或不报公安，由公安机关责令限期改正并处 5–10 万元罚款。"
    "两项输出分别刻画四项析取触发与 `[5_000_000, 10_000_000]` 分罚款幅度合规。"
    (fun badSign noEscort noLongStopReport noIncidentActionOrReport fineFen =>
      (badSign.or (noEscort.or (noLongStopReport.or noIncidentActionOrReport)),
       inRangeLimit 5000000 10000000 fineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 112, "1.1"⟩ "（一）危险化学品运输车辆未悬挂、喷涂或者遮挡、拆除警示标志，或者警示标志不符合国家标准要求；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 112, "1.2"⟩ "（二）通过道路运输危险化学品，不按照要求配备押运人员；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 112, "1.3"⟩ "（三）运输剧毒化学品或者易制爆危险化学品途中需要较长时间停车，驾驶人员、押运人员不向当地公安机关报告；")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 112, "1.4"⟩ "（四）剧毒化学品、易制爆危险化学品在道路运输途中丢失、被盗、被抢或者出现流散、泄漏等情况，驾驶人员、押运人员不采取相应的警示措施和安全措施，或者不向当地公安机关报告。")
        "第一款第四项。"])
    (externalFacts := ["是否警示标志违规、是否未按要求配押运员、是否长停未报公安、是否途中突发事件未采取措施或未报公安、拟处罚款（分）。"])

/-- 第一百一十二条：公安四项道路违规与 5–10 万元幅度全称充要条件。 -/
theorem art112_police_road_general_liability_iff
    (sg esc st inc : FactStatus) (fn : Option Nat) :
    ((art112PoliceRoadGeneralLiabilityModel.expected sg esc st inc fn).1 = .established ↔
      sg = .established ∨ esc = .established ∨ st = .established ∨ inc = .established) ∧
    ((art112PoliceRoadGeneralLiabilityModel.expected sg esc st inc fn).1 = .negated ↔
      sg = .negated ∧ esc = .negated ∧ st = .negated ∧ inc = .negated) ∧
    ((art112PoliceRoadGeneralLiabilityModel.expected sg esc st inc fn).2 = .established ↔
      ∃ x, fn = some x ∧ 5000000 ≤ x ∧ x ≤ 10000000) ∧
    ((art112PoliceRoadGeneralLiabilityModel.expected sg esc st inc fn).2 = .negated ↔
      ∃ x, fn = some x ∧ (x < 5000000 ∨ 10000000 < x)) := by
  simp [art112PoliceRoadGeneralLiabilityModel, LegalModel.literal, or_est_iff, or_neg_iff,
    inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百一十三条：发生交通事故负全责或主责的危化品道路运输企业，公安责令消除隐患，未消除隐患车辆禁止上道路行驶。 -/
@[legal_model] def art113TrafficAccidentHazardBanModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 113, "1"⟩
      "对发生交通事故负有全部责任或者主要责任的危险化学品道路运输企业，由公安机关责令消除安全隐患，未消除安全隐患的危险化学品运输车辆，禁止上道路行驶。")
    "道路运输企业发生交通事故负全责或主责时触发公安机关责令消除安全隐患；在安全隐患消除前，相关危险化学品运输车辆禁止上道路行驶。"
    "输出二元组分别刻画（1）责令消除隐患触发；（2）车辆禁止上道路行驶门禁触发。"
    (fun fullLiability primaryLiability hazardEliminated =>
      let liab := fullLiability.or primaryLiability
      (liab, liab.and hazardEliminated.not))
    (externalFacts := ["企业对交通事故是否负全部责任或主要责任、车辆安全隐患是否已消除。"])

/-- 第一百一十三条：全责主责消除隐患与禁驶门禁双输出全称充要条件。 -/
theorem art113_traffic_accident_hazard_ban_iff (fl pr el : FactStatus) :
    ((art113TrafficAccidentHazardBanModel.expected fl pr el).1 = .established ↔
      fl = .established ∨ pr = .established) ∧
    ((art113TrafficAccidentHazardBanModel.expected fl pr el).1 = .negated ↔
      fl = .negated ∧ pr = .negated) ∧
    ((art113TrafficAccidentHazardBanModel.expected fl pr el).2 = .established ↔
      (fl = .established ∨ pr = .established) ∧ el = .negated) ∧
    ((art113TrafficAccidentHazardBanModel.expected fl pr el).2 = .negated ↔
      (fl = .negated ∧ pr = .negated) ∨ el = .established) := by
  simp [art113TrafficAccidentHazardBanModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百一十四条：交通部门对未配专职安全管理人员或内河码头泊位缺应急预案器材的二档罚则（初犯 `≤ 5万` / 逾期 `[5万, 10万]`）。 -/
@[legal_model] def art114TransportMgrAndDockEmergencyLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 114, "1"⟩
      "有下列情形之一的，由交通运输主管部门责令限期改正，可以处五万元以下的罚款；逾期不改正的，处五万元以上十万元以下的罚款：")
    "运输企业未配专职安全管理人员或内河码头泊位管理单位未制订应急预案配足器材，初犯由交通部门责令限期改正可处 5 万元以下罚款；逾期不改正处 5–10 万元罚款。"
    "三元组分别刻画基础违规触发、逾期升格触发及对应阶段精确分罚款幅度。"
    (fun noFullTimeSafetyMgr noDockEmergencyPlanOrGear overdue fineFen =>
      let viol := noFullTimeSafetyMgr.or noDockEmergencyPlanOrGear
      let band :=
        match overdue with
        | .negated => withinLimit 5000000 fineFen
        | .established => inRangeLimit 5000000 10000000 fineFen
        | .undetermined => .undetermined
      (viol, viol.and overdue, band))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 114, "1.1"⟩ "（一）危险化学品道路运输企业、水路运输企业未配备专职安全生产管理人员；")
        "第一款第一项：未配备专职安全生产管理人员。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 114, "1.2"⟩ "（二）用于危险化学品运输作业的内河码头、泊位的管理单位未制定码头、泊位危险化学品事故应急预案，或者未为码头、泊位配备充足、有效的应急救援器材、装备、设备和物资。")
        "第一款第二项：内河码头泊位未制定应急预案或未配足有效器材物资。"])
    (externalFacts := ["是否未配专职安全管理人员、内河码头泊位是否缺应急预案或器材、是否逾期不改正、拟处罚款（分）。"])

/-- 第一百一十四条：三输出全称充要条件。 -/
theorem art114_transport_mgr_and_dock_emergency_liability_iff
    (mgr dock ov : FactStatus) (fn : Option Nat) :
    let r := art114TransportMgrAndDockEmergencyLiabilityModel.expected mgr dock ov fn
    (r.1 = .established ↔ mgr = .established ∨ dock = .established) ∧
    (r.1 = .negated ↔ mgr = .negated ∧ dock = .negated) ∧
    (r.2.1 = .established ↔ (mgr = .established ∨ dock = .established) ∧ ov = .established) ∧
    (r.2.1 = .negated ↔ (mgr = .negated ∧ dock = .negated) ∨ ov = .negated) ∧
    (r.2.2 = .established ↔
      (ov = .negated ∧ ∃ x, fn = some x ∧ x ≤ 5000000) ∨
      (ov = .established ∧ ∃ x, fn = some x ∧ 5000000 ≤ x ∧ x ≤ 10000000)) ∧
    (r.2.2 = .negated ↔
      (ov = .negated ∧ ∃ x, fn = some x ∧ 5000000 < x) ∨
      (ov = .established ∧ ∃ x, fn = some x ∧ (x < 5000000 ∨ 10000000 < x))) := by
  cases ho : ov <;>
    simp [art114TransportMgrAndDockEmergencyLiabilityModel, LegalModel.literal,
      and_est_iff, and_neg_iff, or_est_iff, or_neg_iff,
      withinLimit_est_iff, withinLimit_neg_iff, inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百一十五条：四项内河船舶运输违规转致内河交通安全管理法律法规，及未经港口行政管理同意装卸过驳转致港口法。 -/
@[legal_model] def art115InlandAndPortLawCrossRefModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 115, "1"⟩ "有下列情形之一的，依照有关内河交通安全管理法律、行政法规的规定处理、处罚：")
    "内河船舶缺应急预案器材、无污染保险或担保、进出港未经海事同意、未挂专用标志信号或未申请引航四项违规转致内河交通安全管理法律法规；未经港口行政管理同意港内装卸过驳转致港口法。"
    "两项输出严格区分内河交通安全管理法转致与港口法转致。"
    (fun noVesselEmergency noInsuranceOrGuarantee noMsaEntryApproval badSignalOrNoPilotage noPortAdminLoadingApproval =>
      (noVesselEmergency.or (noInsuranceOrGuarantee.or (noMsaEntryApproval.or badSignalOrNoPilotage)),
       noPortAdminLoadingApproval))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 115, "1.1"⟩ "（一）通过内河运输危险化学品的水路运输企业未制定运输船舶危险化学品事故应急救援预案，或者未为运输船舶配备充足、有效的应急救援器材、装备、设备和物资；")
        "第一款第一项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 115, "1.2"⟩ "（二）通过内河运输危险化学品的船舶的所有人或者经营人未取得船舶污染损害责任保险证书或者财务担保证明；")
        "第一款第二项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 115, "1.3"⟩ "（三）船舶载运危险化学品进出内河港口，未依照法律、行政法规的规定报告海事管理机构并经其同意；")
        "第一款第三项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 115, "1.4"⟩ "（四）载运危险化学品的船舶在内河航行、装卸或者停泊，未悬挂专用的警示标志，未按照规定显示专用信号，或者未按照规定申请引航。")
        "第一款第四项。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 115, "2"⟩ "未向港口行政管理部门报告并经其同意，在内河港口内进行危险化学品的装卸、过驳作业的，依照《中华人民共和国港口法》的规定处理、处罚。")
        "第二款：未经港口行政管理部门同意港内装卸过驳依港口法处理处罚。"])
    (externalFacts := ["是否触犯四项内河航行船舶违规之一、是否未经港口行政管理部门同意港内装卸过驳。"])

/-- 第一百一十五条：内河交通安全法与港口法双轨转致全称充要条件。 -/
theorem art115_inland_and_port_law_cross_ref_iff (em ins msa sig port : FactStatus) :
    ((art115InlandAndPortLawCrossRefModel.expected em ins msa sig port).1 = .established ↔
      em = .established ∨ ins = .established ∨ msa = .established ∨ sig = .established) ∧
    ((art115InlandAndPortLawCrossRefModel.expected em ins msa sig port).1 = .negated ↔
      em = .negated ∧ ins = .negated ∧ msa = .negated ∧ sig = .negated) ∧
    ((art115InlandAndPortLawCrossRefModel.expected em ins msa sig port).2 = .established ↔
      port = .established) ∧
    ((art115InlandAndPortLawCrossRefModel.expected em ins msa sig port).2 = .negated ↔
      port = .negated) := by
  simp [art115InlandAndPortLawCrossRefModel, LegalModel.literal, or_est_iff, or_neg_iff]

/-- 第一百一十六条：伪造变造出租出借转让或使用伪造变造许可证双轨罚则（生产许可/工业产品许可转致专门法；本法其他许可证 `[20万, 30万]` + 没收违法所得）。 -/
@[legal_model] def art116ForgedOrTransferredPermitLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 116, "2"⟩
      "伪造、变造或者出租、出借、转让本法规定的其他许可证，或者使用伪造、变造的本法规定的其他许可证的，分别由相关许可证的颁发管理机关处二十万元以上三十万元以下的罚款，有违法所得的，没收违法所得。")
    "涉安全生产许可证或工业产品生产许可证的伪造变造倒卖转致专门许可法律法规；涉本法其他许可证（安全使用、经营、剧毒购买、道路通行等）由颁发管理机关处 20–30 万元罚款并没收违法所得（如有）。"
    "四元组分别刻画第一款专门许可法转致、第二款本法其他许可证处罚触发、第二款没收违法所得触发及 20–30 万元精确分幅度。"
    (fun prodOrIndustrialPermitAbuse otherPermitAbuse hasIllegalGains fineFen =>
      (prodOrIndustrialPermitAbuse, otherPermitAbuse, otherPermitAbuse.and hasIllegalGains,
       inRangeLimit 20000000 30000000 fineFen))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 116, "1"⟩
        "伪造、变造或者出租、出借、转让危险化学品安全生产许可证、工业产品生产许可证，或者使用伪造、变造的危险化学品安全生产许可证、工业产品生产许可证的，分别依照有关安全生产许可、工业产品生产许可法律、行政法规的规定处理、处罚。")
        "第一款：安全生产许可证与工业产品生产许可证伪造倒卖转致专门许可法律法规。"])
    (externalFacts := ["是否伪造变造出租出借转让或使用伪造变造的生产/工业产品许可证、是否涉本法其他许可证、是否有违法所得、拟处罚款（分）。"])

/-- 第一百一十六条：许可证伪造倒卖双轨罚则四输出全称充要条件。 -/
theorem art116_forged_or_transferred_permit_liability_iff
    (pi oth ig : FactStatus) (fn : Option Nat) :
    let r := art116ForgedOrTransferredPermitLiabilityModel.expected pi oth ig fn
    (r.1 = .established ↔ pi = .established) ∧
    (r.1 = .negated ↔ pi = .negated) ∧
    (r.2.1 = .established ↔ oth = .established) ∧
    (r.2.1 = .negated ↔ oth = .negated) ∧
    (r.2.2.1 = .established ↔ oth = .established ∧ ig = .established) ∧
    (r.2.2.1 = .negated ↔ oth = .negated ∨ ig = .negated) ∧
    (r.2.2.2 = .established ↔ ∃ x, fn = some x ∧ 20000000 ≤ x ∧ x ≤ 30000000) ∧
    (r.2.2.2 = .negated ↔ ∃ x, fn = some x ∧ (x < 20000000 ∨ 30000000 < x)) := by
  simp [art116ForgedOrTransferredPermitLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff,
    inRangeLimit_est_iff, inRangeLimit_neg_iff]

/-- 第一百一十七条：事故主要负责人不立即救援或报告转致事故调查法、失职致事故依安全生产法限制从业、事故致人损财损民事赔偿责任。 -/
@[legal_model] def art117AccidentLeaderAndCivilLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 117, "1"⟩
      "危险化学品单位发生危险化学品事故，其主要负责人不立即组织救援或者不立即向有关部门报告的，依照有关生产安全事故报告和调查处理法律、行政法规的规定处理、处罚。")
    "主要负责人发生事故不立即救援或报告触发事故报告调查法处罚；未履行安全管理职责致发生生产安全事故触发安全生产法从业限制；事故造成他人人身伤害或财产损失触发民事赔偿责任。"
    "三元组分别刻画第一款行政责任转致、第二款从业限制触发与第三款民事赔偿责任触发。"
    (fun accidentOccurred leaderFailedRescueOrReport leaderBreachCausedAccident causedInjuryOrLoss =>
      (accidentOccurred.and leaderFailedRescueOrReport,
       leaderBreachCausedAccident,
       accidentOccurred.and causedInjuryOrLoss))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 117, "2"⟩ "危险化学品单位的主要负责人未履行安全生产管理职责，导致发生生产安全事故的，依照《中华人民共和国安全生产法》的规定限制从业。")
        "第二款：未履职致事故依安全生产法限制从业。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 117, "3"⟩ "危险化学品单位发生危险化学品事故，造成他人人身伤害或者财产损失的，依法承担赔偿责任。")
        "第三款：致他人人身伤害或财产损失依法承担民事赔偿责任。"])
    (externalFacts := ["是否发生危化品事故、主要负责人是否不立即救援或报告、是否因未履职导致事故、是否造成他人人身伤害或财产损失。"])

/-- 第一百一十七条：事故行政转致、从业限制与民事赔偿三输出全称充要条件。 -/
theorem art117_accident_leader_and_civil_liability_iff (acc fail br inj : FactStatus) :
    let r := art117AccidentLeaderAndCivilLiabilityModel.expected acc fail br inj
    (r.1 = .established ↔ acc = .established ∧ fail = .established) ∧
    (r.1 = .negated ↔ acc = .negated ∨ fail = .negated) ∧
    (r.2.1 = .established ↔ br = .established) ∧
    (r.2.1 = .negated ↔ br = .negated) ∧
    (r.2.2 = .established ↔ acc = .established ∧ inj = .established) ∧
    (r.2.2 = .negated ↔ acc = .negated ∨ inj = .negated) := by
  simp [art117AccidentLeaderAndCivilLiabilityModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百一十八条：地方政府及有关部门发生事故不立即组织救援或不采取必要处置措施，对领导与直接责任人员依法处分。 -/
@[legal_model] def art118GovtRescueFailureSanctionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 118, "1"⟩
      "发生危险化学品事故，有关地方人民政府及其有关部门不立即组织实施救援，或者不采取必要的应急处置措施减少事故损失，防止事故蔓延、扩大的，对负有责任的领导人员和直接责任人员依法给予处分。")
    "事故发生后，有关地方政府或部门不立即组织救援或不采取必要处置措施防蔓延扩大的，对负有责任的领导人员和直接责任人员依法给予处分。"
    "未发生事故或两者皆履职时不触发本条处分责任。"
    (fun accidentOccurred failedImmediateRescue failedNecessaryMeasures =>
      accidentOccurred.and (failedImmediateRescue.or failedNecessaryMeasures))
    (externalFacts := ["是否发生危化品事故、地方政府或部门是否不立即组织救援、是否不采取必要应急处置措施。"])

/-- 第一百一十八条：政府救援失职处分全称充要条件。 -/
theorem art118_govt_rescue_failure_sanction_iff (acc fr fm : FactStatus) :
    (art118GovtRescueFailureSanctionModel.expected acc fr fm = .established ↔
      acc = .established ∧ (fr = .established ∨ fm = .established)) ∧
    (art118GovtRescueFailureSanctionModel.expected acc fr fm = .negated ↔
      acc = .negated ∨ (fr = .negated ∧ fm = .negated)) := by
  simp [art118GovtRescueFailureSanctionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-- 第一百一十九条：监管部门工作人员滥用职权、玩忽职守、徇私舞弊依法给予处分。 -/
@[legal_model] def art119RegulatorMisconductSanctionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 119, "1"⟩
      "负有危险化学品安全监督管理职责的部门的工作人员，在危险化学品安全监督管理工作中滥用职权、玩忽职守、徇私舞弊的，依法给予处分。")
    "负有监管职责部门工作人员在危化品安全监管工作中存在滥用职权、玩忽职守或徇私舞弊任一行为的，依法给予处分。"
    "主体与职务关联叠加三类失职行为析取。"
    (fun isRegulatorInWork abusedPower neglectedDuty favoritismFraud =>
      isRegulatorInWork.and (abusedPower.or (neglectedDuty.or favoritismFraud)))
    (externalFacts := ["是否负有监管职责部门工作人员履行监管工作、是否存在滥用职权/玩忽职守/徇私舞弊。"])

/-- 第一百一十九条：监管人员渎职处分全称充要条件。 -/
theorem art119_regulator_misconduct_sanction_iff (reg ab ng fv : FactStatus) :
    (art119RegulatorMisconductSanctionModel.expected reg ab ng fv = .established ↔
      reg = .established ∧ (ab = .established ∨ ng = .established ∨ fv = .established)) ∧
    (art119RegulatorMisconductSanctionModel.expected reg ab ng fv = .negated ↔
      reg = .negated ∨ (ab = .negated ∧ ng = .negated ∧ fv = .negated)) := by
  simp [art119RegulatorMisconductSanctionModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff]

/-! ## 第十章 附则（第 121–123、125–127 条；严格互斥第 120、124 条） -/

/-- 第一百二十一条：特殊品类适用与排除规则（监控化学品/药品/农药特别法优先、五类绝对排除、燃气特别法优先、特种设备容器转致）。 -/
@[legal_model] structure SpecialCategoryScopeFacts where
  isFiveExcludedCategories : FactStatus
  isControlledChemDrugOrPesticide : FactStatus
  hasOtherLawForControlledDrugPest : FactStatus
  isGasWithOtherLaw : FactStatus
  isSpecialEquipmentContainer : FactStatus

/-- 第一百二十一条：输出三元组分别刻画（1）是否绝对排除适用本法（民爆、烟花爆竹、放射性物品、核能物质、国防科研生产危化品）；
（2）是否适用特别法律法规优先（监控化学品/药品/农药另有规定、燃气另有规定或特种设备容器）；
（3）一般落入本法继续适用（既不属五类绝对排除，也不属上述特别法优先）。 -/
@[legal_model] def art121SpecialCategoryExclusionsModel :
    LegalModel (SpecialCategoryScopeFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 121, "2"⟩ "民用爆炸物品、烟花爆竹、放射性物品、核能物质以及用于国防科研生产的危险化学品的安全管理，不适用本法。")
    "民爆、烟花爆竹、放射性、核能物质及国防科研生产危化品绝对不适用本法；监控化学品/属危化品的药品与农药、燃气及特种设备危化品容器在法律行政法规另有规定时依特别法优先。"
    "三输出严格区分绝对排除、特别法优先与本法适用三层规范边界。"
    (fun f =>
      let lexSpecialis :=
        (f.isControlledChemDrugOrPesticide.and f.hasOtherLawForControlledDrugPest).or
          (f.isGasWithOtherLaw.or f.isSpecialEquipmentContainer)
      let governedByThisLaw := f.isFiveExcludedCategories.not.and lexSpecialis.not
      (f.isFiveExcludedCategories, lexSpecialis, governedByThisLaw))
    (supporting :=
      [.related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 121, "1"⟩ "监控化学品、属于危险化学品的药品和农药的安全管理，依照本法的规定执行；法律、行政法规另有规定的，依照其规定。")
        "第一款：监控化学品、危化品药品和农药原则适用本法，特别法优先。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 121, "3"⟩ "法律、行政法规对燃气的安全管理另有规定的，依照其规定。")
        "第三款：燃气另有规定的依其规定。",
       .related (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 121, "4"⟩ "危险化学品容器属于特种设备的，其安全管理依照有关特种设备安全的法律、行政法规的规定执行。")
        "第四款：属于特种设备的危化品容器依特种设备安全法律法规执行。"])
    (externalFacts := ["是否属五类绝对排除品类、是否属监控化学品/药品/农药及有无特别法、是否属另有规定的燃气、容器是否属特种设备。"])

/-- 第一百二十一条：五类绝对排除、特别法优先与本法适用三输出全称充要条件。 -/
theorem art121_special_category_exclusions_iff (f : SpecialCategoryScopeFacts) :
    let r := art121SpecialCategoryExclusionsModel.expected f
    (r.1 = .established ↔ f.isFiveExcludedCategories = .established) ∧
    (r.1 = .negated ↔ f.isFiveExcludedCategories = .negated) ∧
    (r.2.1 = .established ↔
      (f.isControlledChemDrugOrPesticide = .established ∧ f.hasOtherLawForControlledDrugPest = .established) ∨
      f.isGasWithOtherLaw = .established ∨ f.isSpecialEquipmentContainer = .established) ∧
    (r.2.1 = .negated ↔
      (f.isControlledChemDrugOrPesticide = .negated ∨ f.hasOtherLawForControlledDrugPest = .negated) ∧
      f.isGasWithOtherLaw = .negated ∧ f.isSpecialEquipmentContainer = .negated) ∧
    (r.2.2 = .established ↔ r.1 = .negated ∧ r.2.1 = .negated) ∧
    (r.2.2 = .negated ↔ r.1 = .established ∨ r.2.1 = .established) := by
  simp [art121SpecialCategoryExclusionsModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百二十二条：进出口对外贸易与出口管制法衔接，及进口危险化学品境内储存使用经营运输适用本法。 -/
@[legal_model] def art122ImportExportAndControlModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 122, "1"⟩
      "危险化学品的进出口管理，依照有关对外贸易的法律、行政法规、规章的规定执行；出口危险化学品涉及《中华人民共和国出口管制法》规定的管制物项的，依照有关出口管制的法律、行政法规、规章的规定执行；进口的危险化学品的储存、使用、经营、运输的安全管理，依照本法的规定执行。")
    "危化品进出口管理适用外贸法律法规，出口涉管制物项叠加适用出口管制法，进口危化品进入境内后的储存、使用、经营、运输安全管理全面适用本法。"
    "三输出分别刻画外贸法适用、出口管制法适用与进口后境内全链条适用本法。"
    (fun isImportOrExport isControlledExport isImportedDomesticOps =>
      (isImportOrExport, isImportOrExport.and isControlledExport, isImportedDomesticOps))
    (externalFacts := ["是否属危化品进出口环节、出口是否涉及出口管制法管制物项、是否属进口危化品境内储存使用经营运输环节。"])

/-- 第一百二十二条：外贸、出口管制与进口境内适用本法三输出全称充要条件。 -/
theorem art122_import_export_and_control_iff (ie ce dom : FactStatus) :
    let r := art122ImportExportAndControlModel.expected ie ce dom
    (r.1 = .established ↔ ie = .established) ∧
    (r.1 = .negated ↔ ie = .negated) ∧
    (r.2.1 = .established ↔ ie = .established ∧ ce = .established) ∧
    (r.2.1 = .negated ↔ ie = .negated ∨ ce = .negated) ∧
    (r.2.2 = .established ↔ dom = .established) ∧
    (r.2.2 = .negated ↔ dom = .negated) := by
  simp [art122ImportExportAndControlModel, LegalModel.literal, and_est_iff, and_neg_iff]

/-- 第一百二十三条：无主危化品由公安或应急管理接收、接收或依法没收需处置的交生态环境部门认定专业单位或有关生产企业处置、费用政府负担。 -/
@[legal_model] def art123OwnerlessAndConfiscatedDisposalModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 123, "1"⟩
      "公众发现、捡拾的无主危险化学品，由公安机关或者应急管理部门接收。有关部门接收或者依法没收的危险化学品，需要进行处置的，交由生态环境主管部门组织其认定的专业单位进行处置，或者交由有关危险化学品生产企业进行处置。处置所需费用由政府负担。")
    "公众发现捡拾的无主危化品由公安或应急管理部门接收；接收或依法没收且需处置的，交由生态环境部门组织认定专业单位或有关生产企业处置，处置费用由政府负担。"
    "两项输出分别核验（1）无主危化品接收主体合规；（2）需处置危化品交办处置主体与政府负担费用合规。"
    (fun isOwnerlessFound receivedByPoliceOrEm receivedOrConfiscatedNeedsDisposal
         disposedByEcoUnitOrProducer costBorneByGovt =>
      (isOwnerlessFound.not.or receivedByPoliceOrEm,
       receivedOrConfiscatedNeedsDisposal.not.or (disposedByEcoUnitOrProducer.and costBorneByGovt)))
    (externalFacts := ["是否公众发现捡拾无主危化品、是否由公安或应急接收、接收或没收品是否需处置、是否交生态部门认定专业单位或生产企业处置、费用是否由政府负担。"])

/-- 第一百二十三条：无主接收与没收品处置费用负担双输出全称充要条件。 -/
theorem art123_ownerless_and_confiscated_disposal_iff (own rec disp byUnit govt : FactStatus) :
    ((art123OwnerlessAndConfiscatedDisposalModel.expected own rec disp byUnit govt).1 = .established ↔
      own = .negated ∨ rec = .established) ∧
    ((art123OwnerlessAndConfiscatedDisposalModel.expected own rec disp byUnit govt).1 = .negated ↔
      own = .established ∧ rec = .negated) ∧
    ((art123OwnerlessAndConfiscatedDisposalModel.expected own rec disp byUnit govt).2 = .established ↔
      disp = .negated ∨ (byUnit = .established ∧ govt = .established)) ∧
    ((art123OwnerlessAndConfiscatedDisposalModel.expected own rec disp byUnit govt).2 = .negated ↔
      disp = .established ∧ (byUnit = .negated ∨ govt = .negated)) := by
  simp [art123OwnerlessAndConfiscatedDisposalModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百二十五条：港区内危化品储罐法定监管机关枚举（条文未明示的独立未连接储罐以 `none` 表达）。 -/
@[legal_model, legal_non_action] inductive PortTankSupervisor where
  | emergencyManagement       -- 与生产或使用危险化学品的生产装置相连
  | portAdministration        -- 仅与危险化学品码头相连
  deriving DecidableEq, Repr

/-- 第一百二十五条明列的港区内两类储罐监管机关清单。 -/
@[legal_model] def art125PortTankSupervisorsModel : LegalModel (List PortTankSupervisor) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 125, "1"⟩
      "港区内危险化学品生产和使用危险化学品的生产装置及相连储罐部分，由应急管理部门负责安全监督管理；仅与危险化学品码头相连的储罐部分，由港口行政管理部门负责安全监督管理。")
    "明列应急管理部门与港口行政管理部门两类港区内储罐监管机关。"
    "锚定第 125 条两类法定机关枚举。"
    [.emergencyManagement, .portAdministration]

/-- 第一百二十五条港区内储罐监管机关逐字词项映射。 -/
@[legal_model] def art125PortTankSupervisorsMapping :
    LegalModel.EnumerationMapping art125PortTankSupervisorsModel :=
  art125PortTankSupervisorsModel.mapAtoms
    [("应急管理部门", .emergencyManagement),
     ("港口行政管理部门", .portAdministration)]

/-- 第一百二十五条：港区内生产及使用危化品生产装置与相连储罐归应急管理部门；仅与危化品码头相连的储罐归港口行政管理部门；
既不连装置亦不连码头的独立储罐超出本条明示二分域，失败关闭返回 `none`。 -/
@[legal_model] def art125PortTankSupervisionSplitModel :
    LegalModel (Bool → Bool → Option PortTankSupervisor) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 125, "1"⟩
      "港区内危险化学品生产和使用危险化学品的生产装置及相连储罐部分，由应急管理部门负责安全监督管理；仅与危险化学品码头相连的储罐部分，由港口行政管理部门负责安全监督管理。")
    "精确划定港区内储罐监管权：凡与生产或使用危化品的生产装置相连（无论是否同时连接码头）均归应急管理部门；仅与危化品码头相连者归港口行政管理部门；既不连装置亦不连码头的独立储罐超出本条明示二分域，返回 `none`。"
    "显性保留 `none` 分支以忠实呈现条文二分覆盖边界，不擅自强行归类。"
    (fun connectedToProdOrUseUnit connectedToHazchemDock =>
      if connectedToProdOrUseUnit then some .emergencyManagement
      else if connectedToHazchemDock then some .portAdministration
      else none)
    (externalFacts := ["港区内储罐是否与生产或使用危化品的生产装置相连、是否与危化品码头相连。"])

/-- 第一百二十五条：港区内储罐三态精确分区定理（显性刻画独立未连接储罐的条文边界 `none`）。 -/
theorem art125_port_tank_supervision_split_iff (prodConn dockConn : Bool) :
    (art125PortTankSupervisionSplitModel.expected prodConn dockConn = some .emergencyManagement ↔
      prodConn = true) ∧
    (art125PortTankSupervisionSplitModel.expected prodConn dockConn = some .portAdministration ↔
      prodConn = false ∧ dockConn = true) ∧
    (art125PortTankSupervisionSplitModel.expected prodConn dockConn = none ↔
      prodConn = false ∧ dockConn = false) := by
  cases prodConn <;> cases dockConn <;> decide

/-- 第一百二十六条：中国人民解放军、中国人民武装警察部队危险化学品安全管理依照本法有关规定与中央军委规定执行。 -/
@[legal_model] def art126MilitaryHazchemMgmtModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 126, "1"⟩ "中国人民解放军、中国人民武装警察部队的危险化学品安全管理，依照本法有关规定和中央军事委员会的规定执行。")
    "涉及解放军或武警部队的危险化学品安全管理，须同时遵循本法有关规定及中央军事委员会的规定。"
    "非军警单位不触发本条双轨规定。"
    (fun isPlaOrPap compliesThisLawRelevant compliesCmcRules =>
      isPlaOrPap.not.or (compliesThisLawRelevant.and compliesCmcRules))
    (externalFacts := ["主体是否属解放军或武警部队、是否遵守本法有关规定、是否遵守中央军委规定。"])

/-- 第一百二十六条：军警危化品安全管理双轨合规全称充要条件。 -/
theorem art126_military_hazchem_mgmt_iff (mil law cmc : FactStatus) :
    (art126MilitaryHazchemMgmtModel.expected mil law cmc = .established ↔
      mil = .negated ∨ (law = .established ∧ cmc = .established)) ∧
    (art126MilitaryHazchemMgmtModel.expected mil law cmc = .negated ↔
      mil = .established ∧ (law = .negated ∨ cmc = .negated)) := by
  simp [art126MilitaryHazchemMgmtModel, LegalModel.literal, and_est_iff, and_neg_iff,
    or_est_iff, or_neg_iff, not_est_iff, not_neg_iff]

/-- 第一百二十七条：本法自 2026 年 5 月 1 日起施行（`TimePeriod.Ymd` 精确公历日期生效判定）。 -/
@[legal_model] def art127EffectiveDateModel :
    LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    (SourceText.mk ⟨.registered "cn_06_030", "2026-05-01", .ordinary 127, "1"⟩ "本法自2026年5月1日起施行。")
    "对任意有效公历日期，自 2026-05-01（含当日）起本法生效；2026-04-30 及此前尚未施行；非法公历日期失败关闭返回 `.undetermined`。"
    "直接复用 `TimePeriod.Ymd.valid` 与 `TimePeriod.Ymd.le`，精确锁定施行边界。"
    (fun day =>
      if !day.valid then .undetermined
      else FactStatus.ofBool ((⟨2026, 5, 1⟩ : Ymd).le day))
    (externalFacts := ["待判定的公历日期 `Ymd`。"])

/-- 第一百二十七条：2026-05-01 施行日精确全称充要条件与边界见证。 -/
theorem art127_effective_date_iff (d : Ymd) :
    (art127EffectiveDateModel.expected d = .established ↔
      d.valid = true ∧ (⟨2026, 5, 1⟩ : Ymd).le d = true) ∧
    (art127EffectiveDateModel.expected d = .negated ↔
      d.valid = true ∧ (⟨2026, 5, 1⟩ : Ymd).le d = false) ∧
    art127EffectiveDateModel.expected ⟨2026, 4, 30⟩ = .negated ∧
    art127EffectiveDateModel.expected ⟨2026, 5, 1⟩ = .established ∧
    art127EffectiveDateModel.expected ⟨2026, 2, 29⟩ = .undetermined := by
  unfold art127EffectiveDateModel LegalModel.literal
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · by_cases hv : d.valid = true
    · simp [hv, ofBool_est_iff]
    · simp [hv]
  · by_cases hv : d.valid = true
    · simp [hv, ofBool_neg_iff]
    · simp [hv]

end CnLaw.Semantics.Social.HazardousChemicals.LegalLiabilityPart2AndSupplementary
