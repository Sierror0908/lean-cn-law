import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国循环经济促进法》废物利用、回收和交付
2018-10-26 修正施行。https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673624.shtml

第2条第3、4款和第4条第2款核对实际用途及过程保障，第15条第1至3款区分
生产者、受托人和消费者，第33条与第36条第2款对照欠缺综合利用条件时的去向。
每次核同一批废物。三值分别表示证实、否定和未核定。未触发某款不推出其他法律许可。
-/

namespace CnLaw.Semantics.Ecology.WasteRecovery.Duties
open CnLaw CnLaw.Organization

/-- 同一批废物的实际用途。加工事实与加工后继续作为产品使用分别查明。 -/
@[legal_model] structure ProductUse where
  direct : FactStatus
  repaired : FactStatus
  refurbished : FactStatus
  remanufactured : FactStatus
  continued : FactStatus
  wholeAsPart : FactStatus
  portionAsPart : FactStatus

@[legal_model] def reuse : LegalModel (ProductUse → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 2, "3"⟩,
        "本法所称再利用，是指将废物直接作为产品或者经修复、翻新、再制造后继续作为产品使用，或者将废物的全部或者部分作为其他产品的部件予以使用。"⟩
     methods := [.literal]
     conclusion := "直接作为产品、加工后继续作为产品、全部或部分用作其他产品部件，三路择一。"
     scopeNote := "仅核废物的再利用，不判断产品能否销售。"
     externalFacts := ["实际加工方式、加工后用途、直接使用或作为部件的事实。"] },
   fun x =>
     let processed := x.repaired.or (x.refurbished.or x.remanufactured)
     x.direct.or ((processed.and x.continued).or (x.wholeAsPart.or x.portionAsPart))⟩

theorem processing_requires_use (a b c u : FactStatus) :
    reuse.expected ⟨.negated, a, b, c, u, .negated, .negated⟩ = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) ∧ u = .established := by
  cases a <;> cases b <;> cases c <;> cases u <;> decide

theorem direct_or_whole (x : ProductUse) :
    reuse.expected { x with direct := .established } = .established ∧
    reuse.expected { x with wholeAsPart := .established } = .established := by
  have right (a : FactStatus) : a.or .established = .established := by cases a <;> rfl
  have left (a : FactStatus) : FactStatus.established.or a = .established := by cases a <;> rfl
  simp [reuse, right, left]

theorem part_suffices (x : ProductUse) :
    reuse.expected { x with portionAsPart := .established } = .established := by
  have right (a : FactStatus) : a.or .established = .established := by cases a <;> rfl
  simp [reuse, right]

@[legal_model] def recovery : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 2, "4"⟩,
        "本法所称资源化，是指将废物直接作为原料进行利用或者对废物进行再生利用。"⟩
     methods := [.literal]
     conclusion := "直接用作原料和再生利用各自足以构成资源化。"
     scopeNote := "不把资源化和综合利用视作同一概念。"
     externalFacts := ["废物直接作原料、再生利用的事实。"] },
   fun raw recycled => raw.or recycled⟩

theorem recovery_iff (r c : FactStatus) :
    recovery.expected r c = .established ↔ r = .established ∨ c = .established := by
  cases r <;> cases c <;> decide

/-- 输出过程保障是否适用、是否已触发且至少一项保障欠缺。 -/
@[legal_model] def safeguards :
    LegalModel (ProductUse → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 4, "2"⟩,
        "在废物再利用和资源化过程中，应当保障生产安全，保证产品质量符合国家规定的标准，并防止产生再次污染。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨reuse.reading.source, .relatedProvision, "再利用定义。"⟩,
                    ⟨recovery.reading.source, .relatedProvision, "资源化定义。"⟩]
     conclusion := "两类过程各受约束，生产安全、质量达标和防止再次污染须同时满足。"
     scopeNote := "不据此推定损害、过错或具体罚则。"
     externalFacts := ["废物用途、生产安全保障、产品符合国家规定标准、防止再次污染情况。"] },
   fun x raw recycled safe quality prevention =>
     let applies := (reuse.expected x).or (recovery.expected raw recycled)
     (applies, applies.and (safe.and (quality.and prevention)).not)⟩

theorem recovery_alone (r s q p : FactStatus) :
    safeguards.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
      r .established s q p = (.established, (s.and (q.and p)).not) := by
  cases r <;> exact congrArg (Prod.mk FactStatus.established) (FactStatus.established_and _)

theorem missing_safeguard (x : ProductUse) (a b s q p : FactStatus)
    (h : reuse.expected x = .established) :
    (safeguards.expected x a b s q p).2 = .established ↔
      s = .negated ∨ q = .negated ∨ p = .negated := by
  simp only [safeguards, h, FactStatus.or, FactStatus.established_and]
  cases s <;> cases q <;> cases p <;> decide

/-- 本批产品或包装物与生产企业的对应关系只用于核定该企业的责任。 -/
@[legal_model] structure Batch where
  listed : FactStatus
  discarded : FactStatus
  madeByEnterprise : FactStatus

/-- 依次为回收、利用、无害化处置责任。保留可能相互矛盾的事实输入。 -/
@[legal_model] def producer :
    LegalModel (Batch → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 15, "1"⟩,
        "生产列入强制回收名录的产品或者包装物的企业，必须对废弃的产品或者包装物负责回收；对其中可以利用的，由各该生产企业负责利用；对因不具备技术经济条件而不适合利用的，由各该生产企业负责无害化处置。"⟩
     methods := [.literal]
     conclusion := "回收以生产关系、列名和废弃为条件。利用和无害化处置各查自己的事实依据。"
     scopeNote := "不从不能利用反推具体原因，不因委托自动免除责任。"
     externalFacts := ["本企业生产、列名、废弃、可以利用、因不具备技术经济条件而不适合利用。"] },
   fun x usable unsuitableForLack =>
     let duty := x.madeByEnterprise.and (x.listed.and x.discarded)
     (duty, duty.and usable, duty.and unsuitableForLack)⟩

theorem collect_iff (x : Batch) (u t : FactStatus) :
    (producer.expected x u t).1 = .established ↔
      x.madeByEnterprise = .established ∧ x.listed = .established ∧ x.discarded = .established := by
  simp [producer, FactStatus.and_eq_established_iff]

theorem separate_grounds (u t : FactStatus) :
    producer.expected ⟨.established, .established, .established⟩ u t =
      (.established, u, t) := by
  simp [producer, FactStatus.established_and]

example : producer.expected ⟨.established, .established, .established⟩ .negated .undetermined =
    (.established, .negated, .undetermined) := by decide

/-- 同一受托方。各委托事实均指该生产者就本批物品交办的具体事项。 -/
@[legal_model] structure Mandate where
  seller : FactStatus
  otherOrganization : FactStatus
  wasteEnterprise : FactStatus
  collect : FactStatus
  utilize : FactStatus
  dispose : FactStatus

@[legal_model] def entrusted :
    LegalModel (Batch → Mandate → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 15, "2"⟩,
        "对前款规定的废弃产品或者包装物，生产者委托销售者或者其他组织进行回收的，或者委托废物利用或者处置企业进行利用或者处置的，受托方应当依照有关法律、行政法规的规定和合同的约定负责回收或者利用、处置。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨producer.reading.source, .relatedProvision, "限定前款废弃物及其生产者。"⟩]
     conclusion := "依次查受托回收、利用、处置责任。回收与后两项的受托主体范围不同。"
     scopeNote := "履行内容另依法律、行政法规和合同确定。"
     externalFacts := ["受托人是否为销售者、其他组织、废物利用或处置企业，各事项是否受托。"] },
   fun x m =>
     let covered := x.madeByEnterprise.and (x.listed.and x.discarded)
     let handler := covered.and m.wasteEnterprise
     (covered.and ((m.seller.or m.otherOrganization).and m.collect),
      handler.and m.utilize, handler.and m.dispose)⟩

theorem collection_mandate (x : Batch) (m : Mandate) :
    (entrusted.expected x m).1 = .established ↔
      (x.madeByEnterprise = .established ∧ x.listed = .established ∧ x.discarded = .established) ∧
      (m.seller = .established ∨ m.otherOrganization = .established) ∧ m.collect = .established := by
  simp only [entrusted, FactStatus.and_eq_established_iff]
  cases m.seller <;> cases m.otherOrganization <;> simp [FactStatus.or]

theorem seller_only (u d : FactStatus) :
    entrusted.expected ⟨.established, .established, .established⟩
      ⟨.established, .negated, .negated, .established, u, d⟩ =
        (.established, .negated, .negated) := by rfl

theorem handler_scope (m : Mandate) :
    (entrusted.expected ⟨.established, .established, .established⟩
      { m with wasteEnterprise := .established }).2 = (m.utilize, m.dispose) := by
  simp [entrusted, FactStatus.established_and]

/-- 消费者交付义务与本次实际交付符合去向要求的事实分列。 -/
@[legal_model] def handover :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 15, "3"⟩,
        "对列入强制回收名录的产品和包装物，消费者应当将废弃的产品或者包装物交给生产者或者其委托回收的销售者或者其他组织。"⟩
     methods := [.literal]
     conclusion := "列名且废弃即应交付。交给生产者可直接满足，交给销售者或其他组织须有生产者回收委托。"
     scopeNote := "以消费者为主体。只核本次收件人，不要求消费者查验后续利用。"
     externalFacts := ["列名、废弃、实际交给生产者、销售者或其他组织、该收件人受托回收。"] },
   fun listed discarded maker seller org authorized =>
     let due := listed.and discarded
     (due, due.and (maker.or ((seller.or org).and authorized)))⟩

theorem intermediary (s o a : FactStatus) :
    (handover.expected .established .established .negated s o a).2 = .established ↔
      (s = .established ∨ o = .established) ∧ a = .established := by
  cases s <;> cases o <;> cases a <;> decide

theorem direct_return (s o a : FactStatus) :
    handover.expected .established .established .established s o a =
      (.established, .established) := by rfl

/-- 针对同一经营者、同一拟定用途核定条件。委托与实际提供分别取证。 -/
@[legal_model] structure Transfer where
  qualified : FactStatus
  commissioned : FactStatus
  supplied : FactStatus
  comprehensive : FactStatus
  harmless : FactStatus

/-- 依次核对一般综合利用要求、欠缺条件时的委托义务及该委托路径是否满足。 -/
@[legal_model] def construction :
    LegalModel (FactStatus → FactStatus → Transfer → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 33, "1"⟩,
        "建设单位应当对工程施工中产生的建筑废物进行综合利用；不具备综合利用条件的，应当委托具备条件的生产经营者进行综合利用或者无害化处置。"⟩
     methods := [.literal]
     conclusion := "建设单位有条件时应综合利用，欠缺时须委托具备条件者，目的可为综合利用或无害化处置。"
     scopeNote := "首项仅表示一般路径适用，不要求建设单位亲自作业。末项不证明已完成作业。"
     externalFacts := ["建设单位与工程施工所生建筑废物、具备综合利用条件、受托方条件、委托及目的。"] },
   fun scope capable t =>
     let duty := scope.and capable.not
     (scope.and capable, duty, duty.and (t.qualified.and
       (t.commissioned.and (t.comprehensive.or t.harmless))))⟩

theorem construction_switch (t : Transfer) :
    (construction.expected .established .established t).1 = .established ∧
    (construction.expected .established .established t).2 = (.negated, .negated) ∧
    (construction.expected .established .negated t).1 = .negated ∧
    (construction.expected .established .negated t).2.1 = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem commission_iff (t : Transfer) :
    (construction.expected .established .negated t).2.2 = .established ↔
      t.qualified = .established ∧ t.commissioned = .established ∧
      (t.comprehensive = .established ∨ t.harmless = .established) := by
  simp only [construction, FactStatus.and_eq_established_iff]
  cases t.comprehensive <;> cases t.harmless <;> simp [FactStatus.not, FactStatus.or]

/-- 依次核对提供义务及是否已向符合条件者提供用于综合利用。 -/
@[legal_model] def production :
    LegalModel (FactStatus → FactStatus → Transfer → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_015", "2018-10-26", 36, "2"⟩,
        "企业对生产过程中产生的废物不具备综合利用条件的，应当提供给具备条件的生产经营者进行综合利用。"⟩
     methods := [.literal]
     conclusion := "企业欠缺综合利用条件时须向具备条件的生产经营者提供生产废物用于综合利用。"
     scopeNote := "本款不要求特定委托形式，未满足本款不直接推出处罚。"
     externalFacts := ["企业与生产过程所生废物、综合利用条件、接收方条件、提供事实与目的。"] },
   fun scope capable t =>
     let duty := scope.and capable.not
     (duty, duty.and (t.qualified.and (t.supplied.and t.comprehensive)))⟩

theorem supply_iff (s c : FactStatus) (t : Transfer) :
    (production.expected s c t).2 = .established ↔
      (s = .established ∧ c = .negated) ∧ t.qualified = .established ∧
        t.supplied = .established ∧ t.comprehensive = .established := by
  cases c <;> simp [production, FactStatus.and_eq_established_iff, FactStatus.not]

theorem capacity_unknown (t : Transfer) :
    (construction.expected .established .undetermined t).1 = .undetermined ∧
    (construction.expected .established .undetermined t).2.1 = .undetermined ∧
    (production.expected .established .undetermined t).1 = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 条件对照。即使已经交付，仅委托无害化处置也不能替代第36条的综合利用目的。 -/
theorem disposal_only (given : FactStatus) :
    let t : Transfer := ⟨.established, .established, given, .negated, .established⟩
    construction.expected .established .negated t = (.negated, .established, .established) ∧
    production.expected .established .negated t = (.established, .negated) := by
  cases given <;> decide

/-- 假设两种适用事实均成立，向合格受托方实际提供用于综合利用可同时满足两项要求。 -/
theorem joint_route (h : FactStatus) :
    let t : Transfer := ⟨.established, .established, .established, .established, h⟩
    (construction.expected .established .negated t).2.2 = .established ∧
    (production.expected .established .negated t).2 = .established := by
  exact ⟨rfl, rfl⟩

-- 对照双语映射的条款顺序，防止规则结果未变而法源定位错移。
example :
    [reuse.reading.source, recovery.reading.source, safeguards.reading.source,
     producer.reading.source, entrusted.reading.source, handover.reading.source,
     construction.reading.source, production.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(2, "3"), (2, "4"), (4, "2"), (15, "1"), (15, "2"), (15, "3"), (33, "1"), (36, "2")] := by
  decide

example : handover.expected .established .established .negated .established .negated .undetermined =
    (.established, .undetermined) := by decide

example : safeguards.expected
    ⟨.negated, .established, .negated, .negated, .undetermined, .negated, .negated⟩
      .negated .negated .negated .established .established =
        (.undetermined, .undetermined) := by decide

/-! ## 逐条机器核验投影（第2、4、15、33、36条） -/

@[legal_model, legal_non_action] inductive WasteRecoveryNormClause where
  | art2p1CircularEconomyDef
  | art2p2ReductionDef
  | art2p3ReuseDef
  | art2p4ResourceRecoveryDef
  | art4p1ReductionFirstPrinciple
  | art4p2ProcessSafeguards
  | art15p1ProducerMandatoryRecovery
  | art15p2EntrustedRecovery
  | art15p3ConsumerHandover
  | art15p4MandatoryCatalogueAuthority
  | art33p1ConstructionSelfUtilize
  | art33p1ConstructionEntrust
  | art36p1WasteExchangeInfoSystem
  | art36p2EnterpriseSupplyWaste
  deriving DecidableEq, Repr

@[legal_model] def art2p1Model : LegalModel (List WasteRecoveryNormClause) :=
  (reuse.reading.source.atPosition 2 "1"
    "本法所称循环经济，是指在生产、流通和消费等过程中进行的减量化、再利用、资源化活动的总称。").literalModel
    "循环经济是指在生产、流通和消费等过程中进行的减量化、再利用、资源化活动的总称。"
    "仅核对第2条第1款。"
    [.art2p1CircularEconomyDef]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit "本法所称循环经济，是指在生产、流通和消费等过程中进行的减量化、再利用、资源化活动的总称" [.art2p1CircularEconomyDef]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .composition "本法"
    (decode := art2p1Mapping.decodeExact
      "循环经济是指在生产、流通和消费等过程中进行的减量化、再利用、资源化活动的总称"
      "本法所称循环经济，是指在生产、流通和消费等过程中进行的减量化、再利用、资源化活动的总称")

@[legal_model] def art2p2Model : LegalModel (List WasteRecoveryNormClause) :=
  (reuse.reading.source.atPosition 2 "2"
    "本法所称减量化，是指在生产、流通和消费等过程中减少资源消耗和废物产生。").literalModel
    "减量化是指在生产、流通和消费等过程中减少资源消耗和废物产生。"
    "仅核对第2条第2款。"
    [.art2p2ReductionDef]

@[legal_model] def art2p2Mapping : LegalModel.EnumerationMapping art2p2Model :=
  art2p2Model.mapSingleExplicit "本法所称减量化，是指在生产、流通和消费等过程中减少资源消耗和废物产生" [.art2p2ReductionDef]

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2Model :=
  art2p2Mapping.statement .composition "本法"
    (decode := art2p2Mapping.decodeExact
      "减量化是指在生产、流通和消费等过程中减少资源消耗和废物产生"
      "本法所称减量化，是指在生产、流通和消费等过程中减少资源消耗和废物产生")

@[legal_model] def art2p3Model : LegalModel (List WasteRecoveryNormClause) :=
  reuse.reading.source.literalModel
    "再利用是指将废物直接作为产品、经加工后继续作为产品使用，或将全部或部分作为其他产品部件使用。"
    "仅核对第2条第3款。"
    [.art2p3ReuseDef]

@[legal_model] def art2p3Mapping : LegalModel.EnumerationMapping art2p3Model :=
  art2p3Model.mapSingleExplicit "本法所称再利用，是指将废物直接作为产品或者经修复、翻新、再制造后继续作为产品使用，或者将废物的全部或者部分作为其他产品的部件予以使用" [.art2p3ReuseDef]

@[norm_projection] def art2p3Projection : LegalModel.EnumerationProjection art2p3Model :=
  art2p3Mapping.statement .composition "本法"
    (decode := art2p3Mapping.decodeExact
      "再利用是指将废物直接作为产品或者经修复、翻新、再制造后继续作为产品使用，或者将废物的全部或者部分作为其他产品的部件予以使用"
      "本法所称再利用，是指将废物直接作为产品或者经修复、翻新、再制造后继续作为产品使用，或者将废物的全部或者部分作为其他产品的部件予以使用")

@[legal_model] def art2p4Model : LegalModel (List WasteRecoveryNormClause) :=
  recovery.reading.source.literalModel
    "资源化是指将废物直接作为原料进行利用或者对废物进行再生利用。"
    "仅核对第2条第4款。"
    [.art2p4ResourceRecoveryDef]

@[legal_model] def art2p4Mapping : LegalModel.EnumerationMapping art2p4Model :=
  art2p4Model.mapSingleExplicit "本法所称资源化，是指将废物直接作为原料进行利用或者对废物进行再生利用" [.art2p4ResourceRecoveryDef]

@[norm_projection] def art2p4Projection : LegalModel.EnumerationProjection art2p4Model :=
  art2p4Mapping.statement .composition "本法"
    (decode := art2p4Mapping.decodeExact
      "资源化是指将废物直接作为原料进行利用或者对废物进行再生利用"
      "本法所称资源化，是指将废物直接作为原料进行利用或者对废物进行再生利用")

@[legal_model] def art4p1Model : LegalModel (List WasteRecoveryNormClause) :=
  (reuse.reading.source.atPosition 4 "1"
    "发展循环经济应当在技术可行、经济合理和有利于节约资源、保护环境的前提下，按照减量化优先的原则实施。").literalModel
    "发展循环经济应当在技术可行、经济合理和有利于节约资源、保护环境的前提下按减量化优先原则实施。"
    "仅核对第4条第1款。"
    [.art4p1ReductionFirstPrinciple]

@[legal_model] def art4p1Mapping : LegalModel.EnumerationMapping art4p1Model :=
  art4p1Model.mapSingleExplicit "发展循环经济应当在技术可行、经济合理和有利于节约资源、保护环境的前提下，按照减量化优先的原则实施" [.art4p1ReductionFirstPrinciple]

@[norm_projection] def art4p1Projection : LegalModel.EnumerationProjection art4p1Model :=
  art4p1Mapping.statement .duty "发展循环经济的单位和个人"
    (decode := art4p1Mapping.decodeExact
      "按照减量化优先的原则实施"
      "发展循环经济应当在技术可行、经济合理和有利于节约资源、保护环境的前提下，按照减量化优先的原则实施")
    (prerequisites := ["技术可行", "经济合理", "有利于节约资源、保护环境"])

@[legal_model] def art4p2Model : LegalModel (List WasteRecoveryNormClause) :=
  safeguards.reading.source.literalModel
    "在废物再利用和资源化过程中，应当保障生产安全，保证产品质量符合国家规定标准并防止产生再次污染。"
    "仅核对第4条第2款。"
    [.art4p2ProcessSafeguards]

@[legal_model] def art4p2Mapping : LegalModel.EnumerationMapping art4p2Model :=
  art4p2Model.mapSingleExplicit "在废物再利用和资源化过程中，应当保障生产安全，保证产品质量符合国家规定的标准，并防止产生再次污染" [.art4p2ProcessSafeguards]

@[norm_projection] def art4p2Projection : LegalModel.EnumerationProjection art4p2Model :=
  art4p2Mapping.statement .duty "从事废物再利用和资源化活动的单位和个人"
    (decode := art4p2Mapping.decodeExact
      "保障生产安全，保证产品质量符合国家规定的标准，并防止产生再次污染"
      "在废物再利用和资源化过程中，应当保障生产安全，保证产品质量符合国家规定的标准，并防止产生再次污染")
    (prerequisites := ["在废物再利用和资源化过程中"])

@[legal_model] def art15p1Model : LegalModel (List WasteRecoveryNormClause) :=
  producer.reading.source.literalModel
    "生产列入强制回收名录的产品或包装物的企业必须负责回收，并分别负责利用或无害化处置。"
    "仅核对第15条第1款。"
    [.art15p1ProducerMandatoryRecovery]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit "生产列入强制回收名录的产品或者包装物的企业，必须对废弃的产品或者包装物负责回收；对其中可以利用的，由各该生产企业负责利用；对因不具备技术经济条件而不适合利用的，由各该生产企业负责无害化处置"
  [.art15p1ProducerMandatoryRecovery]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .duty "生产列入强制回收名录的产品或者包装物的企业"
    (decode := art15p1Mapping.decodeExact
      "对废弃的产品或者包装物负责回收；对其中可以利用的，由各该生产企业负责利用；对因不具备技术经济条件而不适合利用的，由各该生产企业负责无害化处置"
      "生产列入强制回收名录的产品或者包装物的企业，必须对废弃的产品或者包装物负责回收；对其中可以利用的，由各该生产企业负责利用；对因不具备技术经济条件而不适合利用的，由各该生产企业负责无害化处置")
    (prerequisites := ["生产列入强制回收名录的产品或者包装物"])

@[legal_model] def art15p2Model : LegalModel (List WasteRecoveryNormClause) :=
  entrusted.reading.source.literalModel
    "受托负责回收或利用、处置的受托方应当依法和依约履行相应义务。"
    "仅核对第15条第2款。"
    [.art15p2EntrustedRecovery]

@[legal_model] def art15p2Mapping : LegalModel.EnumerationMapping art15p2Model :=
  art15p2Model.mapSingleExplicit "对前款规定的废弃产品或者包装物，生产者委托销售者或者其他组织进行回收的，或者委托废物利用或者处置企业进行利用或者处置的，受托方应当依照有关法律、行政法规的规定和合同的约定负责回收或者利用、处置"
  [.art15p2EntrustedRecovery]

@[norm_projection] def art15p2Projection : LegalModel.EnumerationProjection art15p2Model :=
  art15p2Mapping.statement .duty "受托方"
    (decode := art15p2Mapping.decodeExact
      "依照有关法律、行政法规的规定和合同的约定负责回收或者利用、处置"
      "对前款规定的废弃产品或者包装物，生产者委托销售者或者其他组织进行回收的，或者委托废物利用或者处置企业进行利用或者处置的，受托方应当依照有关法律、行政法规的规定和合同的约定负责回收或者利用、处置")
    (prerequisites := ["生产者委托销售者或者其他组织进行回收的，或者委托废物利用或者处置企业进行利用或者处置的"])

@[legal_model] def art15p3Model : LegalModel (List WasteRecoveryNormClause) :=
  handover.reading.source.literalModel
    "对列入强制回收名录的产品和包装物，消费者应当将废弃物交给生产者或其委托回收的销售者或其他组织。"
    "仅核对第15条第3款。"
    [.art15p3ConsumerHandover]

@[legal_model] def art15p3Mapping : LegalModel.EnumerationMapping art15p3Model :=
  art15p3Model.mapSingleExplicit "对列入强制回收名录的产品和包装物，消费者应当将废弃的产品或者包装物交给生产者或者其委托回收的销售者或者其他组织" [.art15p3ConsumerHandover]

@[norm_projection] def art15p3Projection : LegalModel.EnumerationProjection art15p3Model :=
  art15p3Mapping.statement .duty "消费者"
    (decode := art15p3Mapping.decodeExact
      "将废弃的产品或者包装物交给生产者或者其委托回收的销售者或者其他组织"
      "对列入强制回收名录的产品和包装物，消费者应当将废弃的产品或者包装物交给生产者或者其委托回收的销售者或者其他组织")
    (prerequisites := ["对列入强制回收名录的产品和包装物"])

@[legal_model] def art15p4Model : LegalModel (List WasteRecoveryNormClause) :=
  (reuse.reading.source.atPosition 15 "4"
    "强制回收的产品和包装物的名录及管理办法，由国务院循环经济发展综合管理部门规定。").literalModel
    "强制回收的产品和包装物名录及管理办法由国务院循环经济发展综合管理部门规定。"
    "仅核对第15条第4款。"
    [.art15p4MandatoryCatalogueAuthority]

@[legal_model] def art15p4Mapping : LegalModel.EnumerationMapping art15p4Model :=
  art15p4Model.mapSingleExplicit "强制回收的产品和包装物的名录及管理办法，由国务院循环经济发展综合管理部门规定" [.art15p4MandatoryCatalogueAuthority]

@[norm_projection] def art15p4Projection : LegalModel.EnumerationProjection art15p4Model :=
  art15p4Mapping.statement .authority "国务院循环经济发展综合管理部门"
    (decode := art15p4Mapping.decodeExact
      "规定强制回收的产品和包装物的名录及管理办法"
      "强制回收的产品和包装物的名录及管理办法，由国务院循环经济发展综合管理部门规定")

@[legal_model] def art33p1Clause1Model : LegalModel (List WasteRecoveryNormClause) :=
  (reuse.reading.source.atPosition 33 "1"
    "建设单位应当对工程施工中产生的建筑废物进行综合利用；").literalModel
    "建设单位应当对工程施工中产生的建筑废物进行综合利用。"
    "仅核对第33条第1款前分句。"
    [.art33p1ConstructionSelfUtilize]

@[legal_model] def art33p1Clause1Mapping : LegalModel.EnumerationMapping art33p1Clause1Model :=
  art33p1Clause1Model.mapSingleExplicit "建设单位应当对工程施工中产生的建筑废物进行综合利用" [.art33p1ConstructionSelfUtilize]

@[norm_projection] def art33p1Clause1Projection : LegalModel.EnumerationProjection art33p1Clause1Model :=
  art33p1Clause1Mapping.statement .duty "建设单位"
    (decode := art33p1Clause1Mapping.decodeExact
      "对工程施工中产生的建筑废物进行综合利用"
      "建设单位应当对工程施工中产生的建筑废物进行综合利用")

@[legal_model] def art33p1Clause2Model : LegalModel (List WasteRecoveryNormClause) :=
  (reuse.reading.source.atPosition 33 "1"
    "不具备综合利用条件的，应当委托具备条件的生产经营者进行综合利用或者无害化处置。").literalModel
    "不具备综合利用条件的建设单位应当委托具备条件的生产经营者进行综合利用或无害化处置。"
    "仅核对第33条第1款后分句。"
    [.art33p1ConstructionEntrust]

@[legal_model] def art33p1Clause2Mapping : LegalModel.EnumerationMapping art33p1Clause2Model :=
  art33p1Clause2Model.mapSingleExplicit "不具备综合利用条件的，应当委托具备条件的生产经营者进行综合利用或者无害化处置" [.art33p1ConstructionEntrust]

@[norm_projection] def art33p1Clause2Projection : LegalModel.EnumerationProjection art33p1Clause2Model :=
  art33p1Clause2Mapping.statement .duty "建设单位"
    (decode := art33p1Clause2Mapping.decodeExact
      "委托具备条件的生产经营者进行综合利用或者无害化处置"
      "不具备综合利用条件的，应当委托具备条件的生产经营者进行综合利用或者无害化处置")
    (prerequisites := ["不具备综合利用条件"])

@[legal_model] def art36p1Model : LegalModel (List WasteRecoveryNormClause) :=
  (reuse.reading.source.atPosition 36 "1"
    "国家支持生产经营者建立产业废物交换信息系统，促进企业交流产业废物信息。").literalModel
    "国家支持生产经营者建立产业废物交换信息系统并促进企业交流产业废物信息。"
    "仅核对第36条第1款。"
    [.art36p1WasteExchangeInfoSystem]

@[legal_model] def art36p1Mapping : LegalModel.EnumerationMapping art36p1Model :=
  art36p1Model.mapSingleExplicit "国家支持生产经营者建立产业废物交换信息系统，促进企业交流产业废物信息" [.art36p1WasteExchangeInfoSystem]

@[norm_projection] def art36p1Projection : LegalModel.EnumerationProjection art36p1Model :=
  art36p1Mapping.statement .purpose "国家"
    (decode := art36p1Mapping.decodeExact
      "支持生产经营者建立产业废物交换信息系统，促进企业交流产业废物信息"
      "国家支持生产经营者建立产业废物交换信息系统，促进企业交流产业废物信息")

@[legal_model] def art36p2Model : LegalModel (List WasteRecoveryNormClause) :=
  production.reading.source.literalModel
    "企业对生产过程中产生的废物不具备综合利用条件的，应当提供给具备条件的生产经营者进行综合利用。"
    "仅核对第36条第2款。"
    [.art36p2EnterpriseSupplyWaste]

@[legal_model] def art36p2Mapping : LegalModel.EnumerationMapping art36p2Model :=
  art36p2Model.mapSingleExplicit "企业对生产过程中产生的废物不具备综合利用条件的，应当提供给具备条件的生产经营者进行综合利用" [.art36p2EnterpriseSupplyWaste]

@[norm_projection] def art36p2Projection : LegalModel.EnumerationProjection art36p2Model :=
  art36p2Mapping.statement .duty "企业"
    (decode := art36p2Mapping.decodeExact
      "提供给具备条件的生产经营者进行综合利用"
      "企业对生产过程中产生的废物不具备综合利用条件的，应当提供给具备条件的生产经营者进行综合利用")
    (prerequisites := ["对生产过程中产生的废物不具备综合利用条件"])

end CnLaw.Semantics.Ecology.WasteRecovery.Duties
