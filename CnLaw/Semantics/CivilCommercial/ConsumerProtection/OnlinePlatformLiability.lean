import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 网络消费中的直播营销与餐饮平台责任

《最高人民法院关于审理网络消费纠纷案件适用法律若干问题的规定（一）》
第15至19条，法释〔2022〕8号，2022年2月15日通过，2022年3月15日起施行。
原文见 corpus/online_consumer_interp1.md。各条转引依据对具体交易的适用另核。

第15至18条分别核验消费者就特定双方提出的连带责任请求。第19条只判断
餐饮服务提供者的特定抗辩能否被排除。每项肯定或否定都只针对该条事由。
第12至14条的标明、平台自营、身份信息与追偿见 LivestreamDisclosure。
-/

namespace CnLaw.Semantics.OnlinePlatformLiability

open CnLaw CnLaw.Organization

/-! ## 第15条 食品经营资质审核 -/

/-- 就同一直播间和同一笔消费，分别核对许可要求、法定审核义务违反、因果及请求。 -/
@[legal_model] def foodReview : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 15, "1"⟩
                 quotation := "网络直播营销平台经营者对依法需取得食品经营许可的网络直播间的食品经营资质未尽到法定审核义务，使消费者的合法权益受到损害，消费者依据食品安全法第一百三十一条等规定主张网络直播营销平台经营者与直播间运营者承担连带责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "须依法取得食品经营许可、平台违反资质审核义务且因此致损，才支持消费者据此向平台和直播间运营者提出的连带责任请求。"
     scopeNote := "实际持证与平台是否尽到法定审核义务分别审查，不以无证推定审核失职。"
     externalFacts := ["许可要求、审核违反、该违反与权益受损的因果、消费者依食品安全法第131条等提出的请求。"] },
   fun required failed caused claim => required.and (failed.and (caused.and claim))⟩

theorem food_review_iff (r f h c : FactStatus) :
    foodReview.expected r f h c = .established ↔
      r = .established ∧ f = .established ∧ h = .established ∧ c = .established := by
  simp only [foodReview, FactStatus.and_eq_established_iff]

theorem food_review_negated_iff (r f h c : FactStatus) :
    foodReview.expected r f h c = .negated ↔
      r = .negated ∨ f = .negated ∨ h = .negated ∨ c = .negated := by
  simp only [foodReview, FactStatus.and_eq_negated_iff]

/-! ## 第16、17条 对同一侵害的认知与后续行为 -/

/-- 每个记录只指同一主体、同一项行为。知情与应知分别认定，不能借用另一行为的证据。 -/
@[legal_model] structure Incident where
  occurred : FactStatus
  knew : FactStatus
  shouldKnow : FactStatus

/-- 按同一主体、同一侵害分别记录认知、后续行为及相应请求。 -/
@[legal_model] structure PlatformCase where
  incident : Incident
  omittedForIncident : FactStatus
  claim : FactStatus

/-- 第16条问平台是否未采取必要措施。每个输入对应一项商品安全问题或其他侵害。 -/
@[legal_model] def platform : LegalModel
    (PlatformCase → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 16, "1"⟩
                 quotation := "网络直播营销平台经营者知道或者应当知道网络直播间销售的商品不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施，消费者依据电子商务法第三十八条等规定主张网络直播营销平台经营者与直播间运营者承担连带责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "对不符人身、财产安全要求或其他侵害行为，平台知情或应知，未采取必要措施，支持消费者对平台和直播间运营者的连带责任请求。"
     scopeNote := "按每一项侵害核对该项措施。不得移入第17条的继续推广要件。"
     externalFacts := ["本次直播销售中的具体侵害、平台的认知、对此侵害未采取必要措施、依据电子商务法第38条等提出的请求。"] },
   fun r => r.incident.occurred.and ((r.incident.knew.or r.incident.shouldKnow).and (r.omittedForIncident.and r.claim))⟩

theorem platform_iff (r : PlatformCase) :
    platform.expected r = .established ↔
      r.incident.occurred = .established ∧ (r.incident.knew = .established ∨ r.incident.shouldKnow = .established) ∧
      r.omittedForIncident = .established ∧ r.claim = .established := by
  simp only [platform, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem platform_negated_iff (r : PlatformCase) :
    platform.expected r = .negated ↔
      r.incident.occurred = .negated ∨ (r.incident.knew = .negated ∧ r.incident.shouldKnow = .negated) ∨
      r.omittedForIncident = .negated ∨ r.claim = .negated := by
  simp only [platform, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 必须存在同一条完整记录，分别存在知情记录与遗漏记录不够。 -/
theorem common_witness (records : List PlatformCase) :
    FactStatus.any (records.map platform.expected) = .established ↔
      ∃ r ∈ records, r.incident.occurred = .established ∧
        (r.incident.knew = .established ∨ r.incident.shouldKnow = .established) ∧
        r.omittedForIncident = .established ∧ r.claim = .established := by
  simp [FactStatus.any_eq_established_iff, platform_iff]

/-- 按同一主体、同一侵害分别记录认知、后续行为及相应请求。 -/
@[legal_model] structure PromotionCase where
  incident : Incident
  continued : FactStatus
  causedByPromotion : FactStatus
  claim : FactStatus

/-- 第17条另问直播间运营者对供货经营者的行为是否知情或应知，仍推广并因此致损。 -/
@[legal_model] def promotion : LegalModel
    (PromotionCase → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 17, "1"⟩
                 quotation := "直播间运营者知道或者应当知道经营者提供的商品不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，仍为其推广，给消费者造成损害，消费者依据民法典第一千一百六十八条等规定主张直播间运营者与提供该商品的经营者承担连带责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "直播间运营者知情或应知仍推广且因此致损，支持消费者对运营者和供货经营者的连带责任请求。"
     scopeNote := "对商品安全问题或其他侵害逐项审查。平台知情不能替代直播间运营者知情。"
     externalFacts := ["供货经营者的具体侵害、运营者的认知、仍为其推广、推广致损、依据民法典第1168条等提出的请求。"] },
   fun r =>
     r.incident.occurred.and ((r.incident.knew.or r.incident.shouldKnow).and (r.continued.and (r.causedByPromotion.and r.claim)))⟩

theorem promotion_iff (r : PromotionCase) :
    promotion.expected r = .established ↔
      r.incident.occurred = .established ∧ (r.incident.knew = .established ∨ r.incident.shouldKnow = .established) ∧
      r.continued = .established ∧ r.causedByPromotion = .established ∧ r.claim = .established := by
  simp only [promotion, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem promotion_negated_iff (r : PromotionCase) :
    promotion.expected r = .negated ↔
      r.incident.occurred = .negated ∨ (r.incident.knew = .negated ∧ r.incident.shouldKnow = .negated) ∨
      r.continued = .negated ∨ r.causedByPromotion = .negated ∨ r.claim = .negated := by
  simp only [promotion, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 两主体各自应知且分别满足其余条件，推广与损害的因果待核只影响第17条。 -/
theorem promotion_causation_separate (h : FactStatus) :
    platform.expected ⟨⟨.established, .undetermined, .established⟩, .established, .established⟩ =
      .established ∧
    promotion.expected ⟨⟨.established, .negated, .established⟩, .established, h, .established⟩ = h := by
  cases h <;> decide

/-- 第一项已采取措施，第二项未采取措施但既不知也不应知，不能跨行为拼接要件。 -/
theorem no_borrowed_knowledge (a b : FactStatus) :
    FactStatus.any ([
      ⟨⟨.established, .established, a⟩, .negated, .established⟩,
      ⟨⟨b, .negated, .negated⟩, .established, .established⟩
    ].map platform.expected) = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第18、19条 网络餐饮 -/

/-- 每次判断只对应同一项法定义务。义务是否已触发、是否履行以及不履行是否致损分别取证。 -/
@[legal_model] structure Duty where
  owed : FactStatus
  performed : FactStatus
  omissionCausedHarm : FactStatus

@[legal_model] def harmfulOmission (d : Duty) : FactStatus :=
  d.owed.and (d.performed.not.and d.omissionCausedHarm)

/-- 报告与停止服务分别核实。其他义务只收依法确认属于本条的情形。 -/
@[legal_model] structure CateringBreach where
  realNameRegistration : Duty
  permitReview : Duty
  report : Duty
  stopService : Duty
  otherDuty : Duty

/-- 各项单独核实因果，避免用甲项违反配乙项损害。 -/
@[legal_model] def catering : LegalModel (CateringBreach → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 18, "1"⟩
                 quotation := "网络餐饮服务平台经营者违反食品安全法第六十二条和第一百三十一条规定，未对入网餐饮服务提供者进行实名登记、审查许可证，或者未履行报告、停止提供网络交易平台服务等义务，使消费者的合法权益受到损害，消费者主张网络餐饮服务平台经营者与入网餐饮服务提供者承担连带责任的，人民法院应予支持。" }
     methods := [.literal, .systematic]
     conclusion := "对实名登记、许可证审查、报告、停止服务或其他法定义务，任一违反致损即满足本条责任事由，另核消费者的连带责任请求。"
     scopeNote := "各项只计违反食品安全法第62、131条且因此侵害消费者权益的遗漏。未触发义务不算违反，其他义务须有法定依据。"
     externalFacts := ["逐项核定违反及其致损，包括依法应报告或停止服务的条件、消费者对平台与入网餐饮服务提供者的请求。"] },
   fun b claim => claim.and ((harmfulOmission b.realNameRegistration).or
     ((harmfulOmission b.permitReview).or ((harmfulOmission b.report).or
       ((harmfulOmission b.stopService).or (harmfulOmission b.otherDuty)))))⟩

theorem omission_iff (d : Duty) :
    harmfulOmission d = .established ↔
      d.owed = .established ∧ d.performed = .negated ∧ d.omissionCausedHarm = .established := by
  simp only [harmfulOmission, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem omission_negated_iff (d : Duty) :
    harmfulOmission d = .negated ↔
      d.owed = .negated ∨ d.performed = .established ∨ d.omissionCausedHarm = .negated := by
  simp only [harmfulOmission, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem catering_iff (b : CateringBreach) (c : FactStatus) :
    catering.expected b c = .established ↔
      c = .established ∧ (harmfulOmission b.realNameRegistration = .established ∨
      harmfulOmission b.permitReview = .established ∨ harmfulOmission b.report = .established ∨
      harmfulOmission b.stopService = .established ∨ harmfulOmission b.otherDuty = .established) := by
  simp only [catering, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem catering_negated_iff (b : CateringBreach) (c : FactStatus) :
    catering.expected b c = .negated ↔
      c = .negated ∨ (harmfulOmission b.realNameRegistration = .negated ∧
      harmfulOmission b.permitReview = .negated ∧ harmfulOmission b.report = .negated ∧
      harmfulOmission b.stopService = .negated ∧ harmfulOmission b.otherDuty = .negated) := by
  simp only [catering, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 报告已履行不代替停止服务。即使其他项待核，确定的致损违反也足以支持该项请求。 -/
theorem reporting_does_not_replace_stopping (registration permit other : Duty) :
    catering.expected ⟨registration, permit, ⟨.established, .established, .negated⟩,
      ⟨.established, .negated, .established⟩, other⟩ .established = .established := by
  exact (catering_iff _ _).2 ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- 第19条只排除以委托加工为由的抗辩，不以平台责任成立为前提。 -/
@[legal_model] def rejectOutsourcing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 19, "1"⟩
                 quotation := "入网餐饮服务提供者所经营食品损害消费者合法权益，消费者主张入网餐饮服务提供者承担经营者责任，入网餐饮服务提供者以订单系委托他人加工制作为由抗辩的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "食品致损且消费者向入网餐饮服务提供者主张经营者责任时，不支持其以委托他人加工制作为由的抗辩。"
     scopeNote := "不判断受托加工者责任或其他抗辩。不以实际委托关系已查明作为提出该抗辩的条件。"
     externalFacts := ["经营食品致损、消费者主张经营者责任、提供者提出该项抗辩。"] },
   fun harm claim defence => harm.and (claim.and defence)⟩

theorem defence_rejected_iff (h c d : FactStatus) :
    rejectOutsourcing.expected h c d = .established ↔
      h = .established ∧ c = .established ∧ d = .established := by
  simp only [rejectOutsourcing, FactStatus.and_eq_established_iff]

theorem defence_not_rejected_here_iff (h c d : FactStatus) :
    rejectOutsourcing.expected h c d = .negated ↔
      h = .negated ∨ c = .negated ∨ d = .negated := by
  simp only [rejectOutsourcing, FactStatus.and_eq_negated_iff]

theorem catering_independent (defence : FactStatus) :
    let done : Duty := ⟨.established, .established, .negated⟩
    let inapplicable : Duty := ⟨.negated, .negated, .undetermined⟩
    catering.expected ⟨done, done, inapplicable, inapplicable, inapplicable⟩ .established = .negated ∧
    rejectOutsourcing.expected .established .established defence = defence := by
  cases defence <;> decide

theorem provision_locations :
    [foodReview.provision, platform.provision, promotion.provision,
     catering.provision, rejectOutsourcing.provision].map (fun p => (p.article, p.paragraph)) =
    [(.ordinary 15, "1"), (.ordinary 16, "1"), (.ordinary 17, "1"),
     (.ordinary 18, "1"), (.ordinary 19, "1")] := by
  decide

end CnLaw.Semantics.OnlinePlatformLiability
