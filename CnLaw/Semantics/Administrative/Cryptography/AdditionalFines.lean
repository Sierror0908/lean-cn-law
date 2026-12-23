import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国密码法》商用密码违法所得与可选并罚
2019 年通过，2020-01-01 施行（第44条），版本键取全国目录施行日。
国家密码管理局转载中国人大网 https://www.oscca.gov.cn/sca/xxgk/2023-06/04/content_1057225.shtml
先核验共同金额规则，再按第35、36、39条分别核验适用条件。仅检查本条并罚选项，
不决定处罚机关、没收、警告、吊销资质或个案减免。金额均为整数分。
-/

namespace CnLaw.Semantics.Cryptography.AdditionalFines
open CnLaw CnLaw.Organization

/-- 每条的固定档上限也是转入倍数档的起点。 -/
@[legal_model, legal_non_action] inductive Schedule where
  | testingOrEGov
  | productOrService
  deriving DecidableEq, Repr

@[legal_model] def cutoff : Schedule → Nat
  | .testingOrEGov => 30_000_000
  | .productOrService => 10_000_000

@[legal_model] def fixedMin : Schedule → Nat
  | .testingOrEGov => 10_000_000
  | .productOrService => 3_000_000

/-- 已核定没有违法所得时输入 0。区间两端都包含，仅在决定并罚时使用。 -/
@[legal_model] def band (s : Schedule) (gain : Nat) : Nat × Nat :=
  if gain < cutoff s then (fixedMin s, cutoff s) else (gain, 3 * gain)

/-- gain 缺证时不能核定金额。fine 为 none 明示不并罚，some 0 表示提出零额罚款。
结果表示该条适用且选项符合本条，否定不表示其他条款也不适用。 -/
@[legal_model] def check (s : Schedule) (applies : FactStatus)
    (gain fine : Option Nat) : FactStatus :=
  match fine, gain with
  | none, _ => applies
  | some _, none => applies.and .undetermined
  | some f, some g =>
    let b := band s g
    applies.and (.ofBool (decide (b.1 ≤ f ∧ f ≤ b.2)))

theorem omission (s : Schedule) (a : FactStatus) (g : Option Nat) :
    check s a g none = a := by cases g <;> rfl

theorem missing_gain (s : Schedule) (a : FactStatus) (f : Nat) :
    check s a none (some f) = (if a = .negated then .negated else .undetermined) := by
  cases a <;> rfl

@[legal_auxiliary "布尔判定嵌入三值事实的确证等价式"]
private theorem of_decide (P : Prop) [Decidable P] :
    FactStatus.ofBool (decide P) = .established ↔ P := by
  by_cases h : P <;> simp [h, FactStatus.ofBool]

theorem amount_iff (s : Schedule) (a : FactStatus) (g f : Nat) :
    check s a (some g) (some f) = .established ↔ a = .established ∧
      ((g < cutoff s ∧ fixedMin s ≤ f ∧ f ≤ cutoff s) ∨
       (cutoff s ≤ g ∧ g ≤ f ∧ f ≤ 3 * g)) := by
  simp only [check, FactStatus.and_eq_established_iff, of_decide]
  unfold band
  by_cases h : g < cutoff s
  · rw [ite_eq_left h]; simp [h, Nat.not_le.mpr h]
  · rw [ite_eq_right h]; simp [h, Nat.le_of_not_lt h]

/-- 所有所得均有正额闭区间，且两端之外相邻一分均不可选。 -/
theorem endpoints (s : Schedule) (g : Nat) :
    let b := band s g
    0 < b.1 ∧ b.1 ≤ b.2 ∧
    check s .established (some g) (some b.1) = .established ∧
    check s .established (some g) (some b.2) = .established ∧
    check s .established (some g) (some (b.1 - 1)) = .negated ∧
    check s .established (some g) (some (b.2 + 1)) = .negated := by
  have hb : 0 < (band s g).1 ∧ (band s g).1 ≤ (band s g).2 := by
    unfold band
    split <;> cases s <;> simp_all [fixedMin, cutoff] <;> omega
  have lo : ¬ (band s g).1 ≤ (band s g).1 - 1 := by omega
  have hi : ¬ (band s g).2 + 1 ≤ (band s g).2 := by omega
  simp [check, hb.1, hb.2, lo, hi, FactStatus.ofBool, FactStatus.and]

/-- 两档跨线时仅共享一个正额，所得再增一分即失去这个交点。 -/
theorem crossing (s : Schedule) (f : Nat) :
    (check s .established (some (cutoff s - 1)) (some f) = .established ∧
     check s .established (some (cutoff s)) (some f) = .established ↔ f = cutoff s) ∧
    check s .established (some (cutoff s + 1)) (some (cutoff s)) = .negated := by
  cases s <;> simp [amount_iff, cutoff, fixedMin] <;> constructor <;> first | omega | decide

/-! ## 第35条　开展检测认证的机构 -/
@[legal_source] def art25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 25, "2"⟩
  quotation := "商用密码检测、认证机构应当依法取得相关资质，并依照法律、行政法规的规定和商用密码检测认证技术规范、规则开展商用密码检测认证。"

@[legal_source] def art25p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 25, "3"⟩
  quotation := "商用密码检测、认证机构应当对其在商用密码检测认证中所知悉的国家秘密和商业秘密承担保密义务。"

@[legal_source] def art35p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 35, "1"⟩
  quotation := "商用密码检测、认证机构违反本法第二十五条第二款、第三款规定开展商用密码检测认证的，由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款；情节严重的，依法吊销相关资质。"

/-- 按违反任一款义务处理。事实须对应同一机构的检测认证活动。 -/
@[legal_model] def art35 (agencyAct breachP2 breachP3 : FactStatus) :=
  check .testingOrEGov (agencyAct.and (breachP2.or breachP3))

@[legal_model] def model35 := LegalModel.mk
  { source := art35p1, methods := [.literal, .systematic]
    supporting := [⟨art25p2, .relatedProvision, "资质及开展活动的要求"⟩,
                   ⟨art25p3, .relatedProvision, "保密义务"⟩]
    conclusion := "机构开展检测认证违反所引任一款，可不并罚，或不足三十万元时并罚十至三十万元，达到时并罚所得一至三倍。"
    assumptions := ["按分计，零为查明无所得，情节严重的吊销另论。"]
    externalFacts := ["机构身份、检测认证活动、各款违反事实和所得。"]
    scopeNote := "仅第35条并罚，不判断具体资质或保密义务是否违反。" } art35

theorem art35_iff (a p q : FactStatus) (g f : Nat) :
    art35 a p q (some g) (some f) = .established ↔
      (a = .established ∧ (p = .established ∨ q = .established)) ∧
      ((g < 30000000 ∧ 10000000 ≤ f ∧ f ≤ 30000000) ∨
       (30000000 ≤ g ∧ g ≤ f ∧ f ≤ 3 * g)) := by
  unfold art35
  rw [amount_iff, FactStatus.and_eq_established_iff]
  cases p <;> cases q <;> simp [FactStatus.or, fixedMin, cutoff]

/-! ## 第36条　产品和服务分别审查 -/
@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 26, "1"⟩
  quotation := "涉及国家安全、国计民生、社会公共利益的商用密码产品，应当依法列入网络关键设备和网络安全专用产品目录，由具备资格的机构检测认证合格后，方可销售或者提供。商用密码产品检测认证适用《中华人民共和国网络安全法》的有关规定，避免重复检测认证。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 26, "2"⟩
  quotation := "商用密码服务使用网络关键设备和网络安全专用产品的，应当经商用密码认证机构对该商用密码服务认证合格。"

@[legal_source] def art36p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 36, "1"⟩
  quotation := "违反本法第二十六条规定，销售或者提供未经检测认证或者检测认证不合格的商用密码产品，或者提供未经认证或者认证不合格的商用密码服务的，由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足十万元的，可以并处三万元以上十万元以下罚款。"

/-- 每次就一个对象核验。产品为销售或提供，服务为提供。范围与行为须分别成立。 -/
@[legal_model, legal_non_action] inductive Supply where
  | product (withinP1 sold provided : FactStatus)
  | service (withinP2 provided : FactStatus)
  deriving DecidableEq

@[legal_model] def supplied : Supply → FactStatus
  | .product scope sold provided => scope.and (sold.or provided)
  | .service scope provided => scope.and provided

@[legal_model] def art36 (item : Supply) (missing failed : FactStatus) :=
  check .productOrService ((supplied item).and (missing.or failed))

@[legal_model] def model36 := LegalModel.mk
  { source := art36p1, methods := [.literal, .systematic]
    supporting := [⟨art26p1, .relatedProvision, "产品检测认证范围"⟩,
                   ⟨art26p2, .relatedProvision, "服务认证范围"⟩]
    conclusion := "范围内产品销售或提供、服务提供，欠缺相应检测认证或认证、或结果不合格时，可不并罚，或所得不足十万元并罚三至十万元，达到时并罚所得一至三倍。"
    assumptions := ["按分计，单一对象的认证状态与行为配对。"]
    externalFacts := ["各款适用范围、销售或提供事实、相应检测认证或认证状态、所得。"]
    scopeNote := "不从商用密码名称推定强制认证范围，不合计多个行为。" } art36

theorem art36_iff (item : Supply) (m r : FactStatus) (g f : Nat) :
    art36 item m r (some g) (some f) = .established ↔
      (supplied item = .established ∧ (m = .established ∨ r = .established)) ∧
      ((g < 10000000 ∧ 3000000 ≤ f ∧ f ≤ 10000000) ∨
       (10000000 ≤ g ∧ g ≤ f ∧ f ≤ 3 * g)) := by
  unfold art36
  rw [amount_iff, FactStatus.and_eq_established_iff]
  cases m <;> cases r <;> simp [FactStatus.or, fixedMin, cutoff]

/-! ## 第39条　电子政务电子认证服务 -/
@[legal_source] def art29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 29, "1"⟩
  quotation := "国家密码管理部门对采用商用密码技术从事电子政务电子认证服务的机构进行认定，会同有关部门负责政务活动中使用电子签名、数据电文的管理。"

@[legal_source] def art39p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_070", "2019-10-26", .ordinary 39, "1"⟩
  quotation := "违反本法第二十九条规定，未经认定从事电子政务电子认证服务的，由密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款。"

@[legal_model] def art39 (eGovService recognized : FactStatus) :=
  check .testingOrEGov (eGovService.and recognized.not)

@[legal_model] def model39 := LegalModel.mk
  { source := art39p1, methods := [.literal, .systematic]
    supporting := [⟨art29p1, .relatedProvision, "认定对象及认定机关"⟩]
    conclusion := "未经认定从事相应服务，可不并罚，或所得不足三十万元时并罚十至三十万元，达到时并罚所得一至三倍。"
    assumptions := ["按分计，认定情况不明保留未定。"]
    externalFacts := ["是否从事采用商用密码技术的电子政务电子认证服务、认定状态及所得。"]
    scopeNote := "限第29条所指服务，不延伸到一般电子认证。" } art39

theorem art39_iff (e r : FactStatus) (g f : Nat) :
    art39 e r (some g) (some f) = .established ↔
      (e = .established ∧ r = .negated) ∧
      ((g < 30000000 ∧ 10000000 ≤ f ∧ f ≤ 30000000) ∨
       (30000000 ≤ g ∧ g ≤ f ∧ f ≤ 3 * g)) := by
  unfold art39
  rw [amount_iff, FactStatus.and_eq_established_iff]
  cases r <;> simp [FactStatus.not, fixedMin, cutoff]

/-! ## 全国初筛线索 5ed3161833a9、a23b9f128b45 的一分边界复算 -/

/-- 决定并罚时的最低额跳升；同时列出上限，避免把最低额当作唯一结果。 -/
theorem positive_jumps :
    band .testingOrEGov 29999999 = (10000000, 30000000) ∧
    band .testingOrEGov 30000000 = (30000000, 90000000) ∧
    band .testingOrEGov 30000001 = (30000001, 90000003) ∧
    band .productOrService 9999999 = (3000000, 10000000) ∧
    band .productOrService 10000000 = (10000000, 30000000) ∧
    band .productOrService 10000001 = (10000001, 30000003) := by decide

theorem agency_cases :
    art35 .established .negated .established (some 0) (some 10000000) = .established ∧
    art35 .established .established .negated (some 1) (some 0) = .negated ∧
    art35 .negated .established .established (some 0) (some 10000000) = .negated ∧
    art35 .established .established .negated (some 30000000) none = .established := by decide

theorem supply_cases :
    art36 (.product .established .established .negated) .established .negated
      (some 0) (some 3000000) = .established ∧
    art36 (.product .negated .established .negated) .established .negated
      (some 0) (some 3000000) = .negated ∧
    art36 (.service .established .established) .negated .established
      (some 1) (some 3000000) = .established ∧
    art36 (.service .established .negated) .negated .established
      (some 1) (some 3000000) = .negated := by decide

theorem recognition_cases :
    art39 .established .negated (some 30000000) (some 30000000) = .established ∧
    art39 .established .established (some 30000000) (some 30000000) = .negated ∧
    art39 .established .undetermined (some 30000000) (some 30000000) = .undetermined ∧
    art39 .established .negated none (some 30000000) = .undetermined := by decide

/-! ## 逐条原文—规则机器核验投影（第 35、36、39 条） -/

/-- 第 35、36、39 条行政处罚与可选并罚规范。 -/
@[legal_model, legal_non_action] inductive AdditionalFineClause where
  | art35Para1AgencyPenalty
  | art36Para1ProductServicePenalty
  | art39Para1EGovPenalty
  deriving DecidableEq, Repr

@[legal_model] def scheduleTestingModel : LegalModel (List Schedule) :=
  art35p1.literalModel
    "第 35 条检测认证机构及第 39 条电子政务电子认证服务的三十万元分档。"
    "绑定 Schedule.testingOrEGov 至第 35 条原文。"
    [.testingOrEGov]
@[legal_model] def scheduleTestingMap : LegalModel.EnumerationMapping scheduleTestingModel :=
  scheduleTestingModel.mapSingleExplicit "没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款" [.testingOrEGov]

@[legal_model] def scheduleProductModel : LegalModel (List Schedule) :=
  art36p1.literalModel
    "第 36 条商用密码产品及服务的十万元分档。"
    "绑定 Schedule.productOrService 至第 36 条原文。"
    [.productOrService]
@[legal_model] def scheduleProductMap : LegalModel.EnumerationMapping scheduleProductModel :=
  scheduleProductModel.mapSingleExplicit "没有违法所得或者违法所得不足十万元的，可以并处三万元以上十万元以下罚款" [.productOrService]

@[legal_model] def supplyScopeModel : LegalModel (List Supply) :=
  art36p1.literalModel
    "第 36 条商用密码产品与商用密码服务两类受规制供给对象。"
    "绑定 Supply 法定构造子至第 36 条原文。"
    [.product .established .established .negated, .service .established .established]
@[legal_model] def supplyScopeMap : LegalModel.EnumerationMapping supplyScopeModel :=
  supplyScopeModel.mapAtoms [
    ("销售或者提供未经检测认证或者检测认证不合格的商用密码产品", .product .established .established .negated),
    ("提供未经认证或者认证不合格的商用密码服务", .service .established .established)
  ]

@[legal_model] def art35Para1Model : LegalModel (List AdditionalFineClause) :=
  art35p1.literalModel
    "第 35 条第 1 款分三层后果：（1）基础处罚：商用密码检测、认证机构违反第 25 条第 2 款、第 3 款规定开展检测认证的，责令改正或者停止违法行为，给予警告，没收违法所得；（2）可选分级并罚：违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款（两档均为“可以并处”，可决定不并罚）；（3）严重情节独立后果：仅在情节严重时，依法吊销相关资质；情节严重独立于违法所得档次，吊销资质不是罚款的可选替代。"
    "仅核对第 35 条第 1 款。投影中 quantityConstraint 逐字保留上游锁定提取字段的“并处”措辞，仅用于比对决定选处罚款后的法定数额区间，不得据此导出必须并罚；在无违法所得、不足三十万元及三十万元以上各档均保留不并罚裁量（见 omission 与 art35_iff），且不得仅凭违法所得达到三十万元推定吊销资质。"
    [.art35Para1AgencyPenalty]
@[legal_model] def art35Para1Map : LegalModel.EnumerationMapping art35Para1Model :=
  art35Para1Model.mapSingleExplicit "商用密码检测、认证机构违反本法第二十五条第二款、第三款规定开展商用密码检测认证的，由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款；情节严重的，依法吊销相关资质"
  [.art35Para1AgencyPenalty]
@[norm_projection] def art35Para1Projection : LegalModel.EnumerationProjection art35Para1Model :=
  art35Para1Map.statement .penalty "违反本法第二十五条第二款、第三款规定开展商用密码检测认证的商用密码检测、认证机构"
    (decode := art35Para1Map.decodeExact
      "由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款；情节严重的，依法吊销相关资质"
      "商用密码检测、认证机构违反本法第二十五条第二款、第三款规定开展商用密码检测认证的，由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款；情节严重的，依法吊销相关资质")
    (prerequisites := ["违反本法第二十五条第二款、第三款规定开展商用密码检测认证"])
    -- 逐字对齐上游锁定提取字段；仅约束选处罚款时的数额区间，原文两档均为“可以并处”而非必须并罚。
    (quantityConstraint := some "违法所得三十万元以上的，并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，并处十万元以上三十万元以下罚款")

@[legal_model] def art36Para1Model : LegalModel (List AdditionalFineClause) :=
  art36p1.literalModel
    "第 36 条第 1 款分两层后果：（1）基础处罚：违反第 26 条规定销售或者提供未经检测认证或者检测认证不合格的商用密码产品，或者提供未经认证或者认证不合格的商用密码服务的，责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；（2）可选分级并罚：违法所得十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足十万元的，可以并处三万元以上十万元以下罚款（两档均为“可以并处”，可决定不并罚）。"
    "仅核对第 36 条第 1 款。投影中 quantityConstraint 逐字保留上游锁定提取字段的“并处”措辞，仅用于比对决定选处罚款后的法定数额区间，不得据此导出必须并罚；在无违法所得、不足十万元及十万元以上各档均保留不并罚裁量（见 omission 与 art36_iff）。"
    [.art36Para1ProductServicePenalty]
@[legal_model] def art36Para1Map : LegalModel.EnumerationMapping art36Para1Model :=
  art36Para1Model.mapSingleExplicit "违反本法第二十六条规定，销售或者提供未经检测认证或者检测认证不合格的商用密码产品，或者提供未经认证或者认证不合格的商用密码服务的，由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足十万元的，可以并处三万元以上十万元以下罚款"
  [.art36Para1ProductServicePenalty]
@[norm_projection] def art36Para1Projection : LegalModel.EnumerationProjection art36Para1Model :=
  art36Para1Map.statement .penalty "违反本法第二十六条规定，销售或者提供未经检测认证或者检测认证不合格的商用密码产品，或者提供未经认证或者认证不合格的商用密码服务的单位或个人"
    (decode := art36Para1Map.decodeExact
      "由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足十万元的，可以并处三万元以上十万元以下罚款"
      "违反本法第二十六条规定，销售或者提供未经检测认证或者检测认证不合格的商用密码产品，或者提供未经认证或者认证不合格的商用密码服务的，由市场监督管理部门会同密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足十万元的，可以并处三万元以上十万元以下罚款")
    (prerequisites := ["违反本法第二十六条规定，销售或者提供未经检测认证或者检测认证不合格的商用密码产品，或者提供未经认证或者认证不合格的商用密码服务"])
    -- 逐字对齐上游锁定提取字段；仅约束选处罚款时的数额区间，原文两档均为“可以并处”而非必须并罚。
    (quantityConstraint := some "违法所得十万元以上的，并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足十万元的，并处三万元以上十万元以下罚款")

@[legal_model] def art39Para1Model : LegalModel (List AdditionalFineClause) :=
  art39p1.literalModel
    "未经认定从事电子政务电子认证服务的由密码管理部门责令改正或停止、警告、没收产品及所得并可分级罚款。"
    "仅核对第 39 条第 1 款。"
    [.art39Para1EGovPenalty]
@[legal_model] def art39Para1Map : LegalModel.EnumerationMapping art39Para1Model :=
  art39Para1Model.mapSingleExplicit "违反本法第二十九条规定，未经认定从事电子政务电子认证服务的，由密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款"
  [.art39Para1EGovPenalty]
@[norm_projection] def art39Para1Projection : LegalModel.EnumerationProjection art39Para1Model :=
  art39Para1Map.statement .penalty "未经认定从事电子政务电子认证服务的当事人"
    (decode := art39Para1Map.decodeExact
      "由密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款"
      "违反本法第二十九条规定，未经认定从事电子政务电子认证服务的，由密码管理部门责令改正或者停止违法行为，给予警告，没收违法产品和违法所得；违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款")
    (prerequisites := ["违反本法第二十九条规定，未经认定从事电子政务电子认证服务"])
    (quantityConstraint := some "违法所得三十万元以上的，可以并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足三十万元的，可以并处十万元以上三十万元以下罚款")

end CnLaw.Semantics.Cryptography.AdditionalFines
