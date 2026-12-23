import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 电子商务合同的订单成立规则与交付时点
《中华人民共和国电子商务法》2018-08-31 通过，2019-01-01 施行，第49、51条。
https://www.samr.gov.cn/wljys/gzzd/art/2023/art_3e75434c954b4cb9bd14867dacff26d1.html

针对同一交易。第49条核对特定内容无效和默认成立依据。第51条按实际适用的
交付方式选择分支，另有约定优先。时间使用同一时钟下可比较的事件时标。
-/
namespace CnLaw.Semantics.Economic.ECommerce.FormationDelivery
open CnLaw CnLaw.Organization

@[legal_source] def banText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2018-08-31", 49, "2"⟩
  quotation := "电子商务经营者不得以格式条款等方式约定消费者支付价款后合同不成立；格式条款等含有该内容的，其内容无效。"

/-- 审查约定内容本身。“支付价款后”是所约定的情形，不要求先核实付款行为。 -/
@[legal_model] def invalidContent (consumer coveredMeans denialAfterPayment : FactStatus) :
    FactStatus :=
  consumer.and (coveredMeans.and denialAfterPayment)

@[legal_model] def banRule := LegalModel.mk
  { source := banText
    methods := [.literal]
    conclusion := "经营者以格式条款等方式约定消费者付款后合同不成立，该项内容无效。"
    scopeNote := "仅查这项内容，不推断其他约定的效力，也不从内容无效推断合同成立。"
    externalFacts := ["消费者身份、经营者是否采用本款所称格式条款等方式、条款具体含义。"] }
  invalidContent

theorem invalid_iff (c m d : FactStatus) :
    invalidContent c m d = .established ↔
      c = .established ∧ m = .established ∧ d = .established := by
  simp only [invalidContent, FactStatus.and_eq_established_iff]

theorem no_denial (c m : FactStatus) :
    invalidContent c m .negated = .negated := by
  cases c <;> cases m <;> rfl

@[legal_source] def orderText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2018-08-31", 49, "1"⟩
  quotation := "电子商务经营者发布的商品或者服务信息符合要约条件的，用户选择该商品或者服务并提交订单成功，合同成立。当事人另有约定的，从其约定。"

/-- 仅问第1款首句可否直接支持成立。至多一项可能排除默认规则的约定，
otherwiseBinding 指除第2款禁令外其余适用和效力条件均满足，无此约定填否。 -/
@[legal_model] def byOrder (offer selected submitted otherwiseBinding
    consumer coveredMeans denialAfterPayment : FactStatus) : FactStatus :=
  let barred := invalidContent consumer coveredMeans denialAfterPayment
  let overrides := otherwiseBinding.and barred.not
  offer.and (selected.and (submitted.and overrides.not))

@[legal_model] def orderRule := LegalModel.mk
  { source := orderText
    supporting := [⟨banText, .relatedProvision, "第2款无效的内容不能作为排除首句的有效另约。"⟩]
    methods := [.literal, .systematic]
    conclusion := "信息符合要约条件、用户选择并提交订单成功，且无可排除该规则的有效另约，适用订单成立规则。"
    scopeNote := "否定只排除此默认依据。另约成立条件及其他成立路径另核。"
    assumptions := ["按一项可分的候选约定核对，不存在其他可能改变成立规则的约定。"]
    externalFacts := ["要约条件、用户选择、提交成功及候选约定在第2款禁令之外是否有约束力、是否排除默认规则。"] }
  byOrder

theorem without_alternative (o s t c m d : FactStatus) :
    byOrder o s t .negated c m d = .established ↔
      o = .established ∧ s = .established ∧ t = .established := by
  change o.and (s.and (t.and .established)) = .established ↔ _
  simp [FactStatus.and_eq_established_iff]

theorem prohibited_cannot_override (o s t b : FactStatus) :
    byOrder o s t b .established .established .established = o.and (s.and t) := by
  cases b <;> cases t <;> rfl

theorem invalid_but_submission_failed (o s b : FactStatus) :
    byOrder o s .negated b .established .established .established = .negated := by
  rw [prohibited_cannot_override]
  cases o <;> cases s <;> rfl

theorem other_agreement_controls (o s t c m : FactStatus) :
    byOrder o s t .established c m .negated = .negated := by
  unfold byOrder
  rw [no_denial]
  cases o <;> cases s <;> cases t <;> rfl

theorem consumer_unverified (d : FactStatus) (h : d ≠ .negated) :
    byOrder .established .established .established .established
      .undetermined .established d = .undetermined := by
  cases d <;> first | contradiction | rfl

@[legal_source] def receiptServiceText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2018-08-31", 51, "1"⟩
  quotation := "合同标的为交付商品并采用快递物流方式交付的，收货人签收时间为交付时间。合同标的为提供服务的，生成的电子凭证或者实物凭证中载明的时间为交付时间；前述凭证没有载明时间或者载明时间与实际提供服务时间不一致的，实际提供服务的时间为交付时间。"

/-- 快递物流交付商品。已记录的事件须认定为收货人签收才能用其时标。 -/
@[legal_model] def express (recipientSigned : FactStatus) (eventTime : Option Nat) :
    Option Nat :=
  match recipientSigned with
  | .established => eventTime
  | _ => none

@[legal_model] def expressRule := LegalModel.mk
  { source := receiptServiceText
    methods := [.literal]
    conclusion := "采用快递物流交付商品，以收货人签收时间为默认交付时间。"
    scopeNote := "仅查首句，未确定时间不等于未交付。代收效力及第3款另约另核。"
    externalFacts := ["快递物流方式、收货人签收的认定及事件时标。"] }
  express

theorem express_iff (s : FactStatus) (event : Option Nat) (t : Nat) :
    express s event = some t ↔ s = .established ∧ event = some t := by
  cases s <;> simp [express]

/-- 已生成凭证。第一项指能否确认以凭证载时为据，第二项是可最终确认的时点。
stamp 为 none 指已查明未载时。actual 为 none 指实际服务时间尚未查明。 -/
@[legal_model] def service (stamp actual : Option Nat) : FactStatus × Option Nat :=
  match stamp, actual with
  | none, a => (.negated, a)
  | some _, none => (.undetermined, none)
  | some v, some a =>
    if v = a then (.established, some v) else (.negated, some a)

@[legal_model] def serviceRule := LegalModel.mk
  { source := receiptServiceText
    methods := [.literal]
    conclusion := "已生成凭证的服务按凭证载时交付，未载时或与实际不符则按实际提供服务时间。"
    scopeNote := "仅查第二句的最终核验。不处理未生成凭证或多凭证冲突。第3款另约另核。"
    assumptions := ["有载时但实际时间未知时，是否适用不一致例外待核，不作最终确认。"]
    externalFacts := ["电子或实物凭证是否载时、载明时点及实际提供服务的时点。"] }
  service

theorem stamp_controls_iff (v a : Nat) :
    (service (some v) (some a)).1 = .established ↔ v = a := by
  by_cases h : v = a <;> simp [service, h]

theorem service_time_known (stamp : Option Nat) (a : Nat) :
    (service stamp (some a)).2 = some a := by
  cases stamp with
  | none => rfl
  | some v => by_cases h : v = a <;> simp [service, h]

theorem mismatch_and_missing (v a : Nat) (h : v ≠ a) :
    service (some v) (some a) = (.negated, some a) ∧
    service none (some a) = (.negated, some a) := by
  simp [service, h]

theorem actual_pending (v : Nat) :
    service (some v) none = (.undetermined, none) := rfl

@[legal_source] def onlineText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2018-08-31", 51, "2"⟩
  quotation := "合同标的为采用在线传输方式交付的，合同标的进入对方当事人指定的特定系统并且能够检索识别的时间为交付时间。"

/-- 完整时序中的每项同时记录时标、已进入指定系统、能够检索识别。
在最早未能排除的时刻，两项均确证才可锁定首个交付时点。 -/
@[legal_model] def online : List (Nat × FactStatus × FactStatus) → Option Nat
  | [] => none
  | (t, entered, retrievable) :: rest =>
    match entered.and retrievable with
    | .established => some t
    | .negated => online rest
    | .undetermined => none

@[legal_model] def onlineRule := LegalModel.mk
  { source := onlineText
    methods := [.literal]
    conclusion := "在线传输以首次同时满足进入对方指定的特定系统和能够检索识别的时点为交付时间。"
    scopeNote := "求唯一可确认的最早时点。空结果也可能是既往记录不明，不据此断定未交付。第3款另约另核。"
    assumptions := ["从传输开始按严格升序列全相关状态变化，缺失证据的时段须显式保留待核。"]
    externalFacts := ["系统指定、每次状态变化的时标及当时标的是否已进入且能检索识别。"] }
  online

theorem first_joint (t : Nat) (rest : List (Nat × FactStatus × FactStatus)) :
    online ((t, .established, .established) :: rest) = some t := rfl

theorem missing_one (t : Nat) (s : FactStatus) (rest : List (Nat × FactStatus × FactStatus)) :
    online ((t, .negated, s) :: rest) = online rest ∧
    online ((t, s, .negated) :: rest) = online rest := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem first_after_prefix (earlier rest : List (Nat × FactStatus × FactStatus)) (t : Nat)
    (h : ∀ e ∈ earlier, e.2.1 = .negated ∨ e.2.2 = .negated) :
    online (earlier ++ (t, .established, .established) :: rest) = some t := by
  induction earlier with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a, f, g⟩
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have head : f = .negated ∨ g = .negated := h _ (List.mem_cons_self ..)
    rw [List.cons_append]
    rcases head with hf | hg
    · rw [hf, (missing_one _ _ _).1, htail]
    · rw [hg, (missing_one _ _ _).2, htail]

theorem earlier_possible (t u : Nat) (rest : List (Nat × FactStatus × FactStatus)) :
    online ((t, .established, .undetermined) :: (u, .established, .established) :: rest) =
      none := rfl

@[legal_source] def agreementText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2018-08-31", 51, "3"⟩
  quotation := "合同当事人对交付方式、交付时间另有约定的，从其约定。"

/-- 已按有效约定选定交付方式。再查是否有优先的时点约定，分别输入依约和依默认规则的结果。 -/
@[legal_model] def delivery (specialTime : FactStatus) (agreed ordinary : Option Nat) :
    Option Nat :=
  match specialTime with
  | .established => agreed
  | .negated => ordinary
  | .undetermined => if agreed = ordinary then agreed else none

@[legal_model] def agreementRule := LegalModel.mk
  { source := agreementText
    methods := [.literal, .systematic]
    supporting := [⟨receiptServiceText, .relatedProvision, "快递物流与服务的默认时点。"⟩,
      ⟨onlineText, .relatedProvision, "在线传输的默认时点。"⟩]
    conclusion := "交付方式先遵从有效约定。另有有效交付时点约定的按约，否则依相应默认规则。"
    scopeNote := "时点约定适用性待核时，只在两路均能确定同一时点时确认该时点。"
    assumptions := ["交付方式已经依法确定，候选时点约定至多一个。"]
    externalFacts := ["方式和时间另约的内容、适用性与效力，按约可确定的交付时点。"] }
  delivery

theorem agreement_pending_iff (a b : Option Nat) (t : Nat) :
    delivery .undetermined a b = some t ↔ a = some t ∧ b = some t := by
  by_cases h : a = b
  · simp [delivery, h]
  · simp [delivery, h]
    intro ha hb
    exact h (ha.trans hb.symm)

theorem no_fallback (ordinary : Option Nat) :
    delivery .established none ordinary = none := rfl

theorem agreement_vs_receipt (a t : Nat) :
    delivery .established (some a) (express .established (some t)) = some a ∧
    delivery .negated (some a) (express .established (some t)) = some t := ⟨rfl, rfl⟩

/-! ## NormVerify 逐条核验投影（第 49、51 条） -/

/-- 第49条合同成立、另有约定及格式条款禁止与无效规则。 -/
@[legal_model, legal_non_action] inductive Art49ContractFormation where
  | orderFormationDefault
  | alternativeAgreementPermission
  | noPostPaymentNonFormationClause
  | invalidClauseEffect
  deriving DecidableEq, Repr

@[legal_model] def art49p1DefaultScope : LegalModel (List Art49ContractFormation) :=
  (orderText.atPosition 49 "1"
    "电子商务经营者发布的商品或者服务信息符合要约条件的，用户选择该商品或者服务并提交订单成功，合同成立。").literalModel
    "符合要约条件的信息经用户选择并提交订单成功时合同成立。"
    "对应第49条第1款前句。"
    [.orderFormationDefault]

@[legal_model] def art49p1DefaultMapping : LegalModel.EnumerationMapping art49p1DefaultScope :=
  art49p1DefaultScope.mapSingleExplicit "电子商务经营者发布的商品或者服务信息符合要约条件的，用户选择该商品或者服务并提交订单成功，合同成立" [.orderFormationDefault]

@[norm_projection] def art49p1DefaultProjection : LegalModel.EnumerationProjection art49p1DefaultScope :=
  art49p1DefaultMapping.statement .composition "电子商务经营者与用户"
    (decode := art49p1DefaultMapping.decodeExact
      "商品或服务信息符合要约条件，用户提交订单成功时合同成立"
      "电子商务经营者发布的商品或者服务信息符合要约条件的，用户选择该商品或者服务并提交订单成功，合同成立")
    (prerequisites := ["商品或者服务信息符合要约条件", "用户选择该商品或者服务并提交订单成功"])
    (exceptions := ["当事人另有约定"])
    (proceduralTiming := some "提交订单成功时")

@[legal_model] def art49p1AgreeScope : LegalModel (List Art49ContractFormation) :=
  (orderText.atPosition 49 "1" "当事人另有约定的，从其约定。").literalModel
    "当事人可对合同成立另行约定。"
    "对应第49条第1款后句。"
    [.alternativeAgreementPermission]

@[legal_model] def art49p1AgreeMapping : LegalModel.EnumerationMapping art49p1AgreeScope :=
  art49p1AgreeScope.mapSingleExplicit "当事人另有约定的，从其约定" [.alternativeAgreementPermission]

@[norm_projection] def art49p1AgreeProjection : LegalModel.EnumerationProjection art49p1AgreeScope :=
  art49p1AgreeMapping.statement .permission "当事人"
    (decode := art49p1AgreeMapping.decodeExact
      "可以另行约定合同成立相关事项"
      "当事人另有约定的，从其约定")

@[legal_model] def art49p2BanScope : LegalModel (List Art49ContractFormation) :=
  (banText.atPosition 49 "2"
    "电子商务经营者不得以格式条款等方式约定消费者支付价款后合同不成立").literalModel
    "电子商务经营者不得以格式条款等方式约定消费者付款后合同不成立。"
    "对应第49条第2款前句。"
    [.noPostPaymentNonFormationClause]

@[legal_model] def art49p2BanMapping : LegalModel.EnumerationMapping art49p2BanScope :=
  art49p2BanScope.mapSingleExplicit "电子商务经营者不得以格式条款等方式约定消费者支付价款后合同不成立" [.noPostPaymentNonFormationClause]

@[norm_projection] def art49p2BanProjection : LegalModel.EnumerationProjection art49p2BanScope :=
  art49p2BanMapping.statement .prohibition "电子商务经营者"
    (decode := art49p2BanMapping.decodeWrapped "电子商务经营者")
    (proceduralTiming := some "消费者支付价款后")

@[legal_model] def art49p2EffectScope : LegalModel (List Art49ContractFormation) :=
  (banText.atPosition 49 "2" "格式条款等含有该内容的，其内容无效。").literalModel
    "格式条款等含有付款后合同不成立内容的，其内容无效。"
    "对应第49条第2款后句。"
    [.invalidClauseEffect]

@[legal_model] def art49p2EffectMapping : LegalModel.EnumerationMapping art49p2EffectScope :=
  art49p2EffectScope.mapSingleExplicit "格式条款等含有该内容的，其内容无效" [.invalidClauseEffect]

@[norm_projection] def art49p2EffectProjection : LegalModel.EnumerationProjection art49p2EffectScope :=
  art49p2EffectMapping.statement .effect "格式条款等"
    (decode := art49p2EffectMapping.decodeExact
      "含有消费者支付价款后合同不成立内容的格式条款无效"
      "格式条款等含有该内容的，其内容无效")
    (prerequisites := ["格式条款等含有该内容"])

/-- 第51条商品快递签收、服务凭证、在线传输交付时间与另约规则。 -/
@[legal_model, legal_non_action] inductive Art51DeliveryTiming where
  | expressAndServiceTiming
  | onlineTransmissionTiming
  | alternativeDeliveryAgreement
  deriving DecidableEq, Repr

@[legal_model] def art51p1Scope : LegalModel (List Art51DeliveryTiming) :=
  expressRule.withExpected [.expressAndServiceTiming]

@[legal_model] def art51p1Mapping : LegalModel.EnumerationMapping art51p1Scope :=
  art51p1Scope.mapSingleExplicit "合同标的为交付商品并采用快递物流方式交付的，收货人签收时间为交付时间。合同标的为提供服务的，生成的电子凭证或者实物凭证中载明的时间为交付时间；前述凭证没有载明时间或者载明时间与实际提供服务时间不一致的，实际提供服务的时间为交付时间"
  [.expressAndServiceTiming]

@[norm_projection] def art51p1Projection : LegalModel.EnumerationProjection art51p1Scope :=
  art51p1Mapping.statement .composition "收货人、合同当事人"
    (decode := art51p1Mapping.decodeExact
      "交付时间：快递物流方式为收货人签收时间；提供服务为电子凭证或实物凭证载明的时间，没有载明或与实际不一致的，为实际提供服务的时间"
      "合同标的为交付商品并采用快递物流方式交付的，收货人签收时间为交付时间。合同标的为提供服务的，生成的电子凭证或者实物凭证中载明的时间为交付时间；前述凭证没有载明时间或者载明时间与实际提供服务时间不一致的，实际提供服务的时间为交付时间")
    (prerequisites := ["合同标的为交付商品并采用快递物流方式交付", "合同标的为提供服务"])

@[legal_model] def art51p2Scope : LegalModel (List Art51DeliveryTiming) :=
  onlineRule.withExpected [.onlineTransmissionTiming]

@[legal_model] def art51p2Mapping : LegalModel.EnumerationMapping art51p2Scope :=
  art51p2Scope.mapSingleExplicit "合同标的为采用在线传输方式交付的，合同标的进入对方当事人指定的特定系统并且能够检索识别的时间为交付时间" [.onlineTransmissionTiming]

@[norm_projection] def art51p2Projection : LegalModel.EnumerationProjection art51p2Scope :=
  art51p2Mapping.statement .composition "合同当事人"
    (decode := art51p2Mapping.decodeWrapped "合同标的为")
    (prerequisites := ["合同标的为采用在线传输方式交付"])

@[legal_model] def art51p3Scope : LegalModel (List Art51DeliveryTiming) :=
  agreementRule.withExpected [.alternativeDeliveryAgreement]

@[legal_model] def art51p3Mapping : LegalModel.EnumerationMapping art51p3Scope :=
  art51p3Scope.mapSingleExplicit "合同当事人对交付方式、交付时间另有约定的，从其约定" [.alternativeDeliveryAgreement]

@[norm_projection] def art51p3Projection : LegalModel.EnumerationProjection art51p3Scope :=
  art51p3Mapping.statement .permission "合同当事人"
    (decode := art51p3Mapping.decodeExact
      "可以另行约定交付方式、交付时间"
      "合同当事人对交付方式、交付时间另有约定的，从其约定")

end CnLaw.Semantics.Economic.ECommerce.FormationDelivery
