import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Economic.Tourism.ScenicEntry
import CnLaw.Semantics.Economic.Tourism.PackageTourContract

/-!
# 《中华人民共和国旅游法》包价旅游的订约、履行与求偿
2018-10-26 第二次修正并施行。复用 ScenicEntry 的版别及 PackageTourContract 的期间判断。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html
第35、58、63、69至71条。按第111条核实角色及包价合同关系后逐笔判断。
主体、归因或材料互相冲突时，对应事实传未定。否定仅针对所查要件。
日期沿用既有模型的已核公历日序（从1起），不接收年月日编码。金额单位为分。
-/
namespace CnLaw.Semantics.Tourism.ContractPerformance
open CnLaw CnLaw.Organization CnLaw.Semantics.PackageTourContract

/-! ## 低价招徕及与该违法行为有关的请求 -/

/-- 后两项分别是经购物、经另行付费项目取得不正当利益的事实。 -/
@[legal_model] def lowPrice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 35 "1"
       "旅行社不得以不合理的低价组织旅游活动，诱骗旅游者，并通过安排购物或者另行付费旅游项目获取回扣等不正当利益。"
     methods := [.literal]
     conclusion := "不合理低价组织、诱骗、经至少一种所列途径获不正当利益须并存。"
     scopeNote := "限旅行社同次组织行为。不以低于成本直接认定违法。"
     externalFacts := ["低价的不合理性、诱骗及两种获利因果关系。"] },
   fun low lure goods project => low.and (lure.and (goods.or project))⟩

theorem low_price_iff (l i g p : FactStatus) :
    lowPrice.expected l i g p = .established ↔
      l = .established ∧ i = .established ∧ (g = .established ∨ p = .established) := by
  simp only [lowPrice, FactStatus.and_eq_established_iff]
  cases g <;> cases p <;> simp [FactStatus.or]

/-- 针对所请求的商品或项目分别核实关联。第二款违法可独立触发，不要求兼有低价。 -/
@[legal_model] def requestGround : LegalModel (FactStatus → FactStatus → FactStatus → Option Bool) :=
  ⟨{ source := ScenicEntry.family.source .v2018 35 "3"
       "发生违反前两款规定情形的，旅游者有权在旅游行程结束后三十日内，要求旅行社为其办理退货并先行垫付退货货款，或者退还另行付费旅游项目的费用。"
     supporting := [⟨lowPrice.reading.source, .relatedProvision, "第一款违法。"⟩,
       ⟨ScenicEntry.family.source .v2018 35 "2"
         "旅行社组织、接待旅游者，不得指定具体购物场所，不得安排另行付费旅游项目。但是，经双方协商一致或者旅游者要求，且不影响其他旅游者行程安排的除外。",
        .relatedProvision, "另核指定购物或另行付费及其例外。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第一款违法与请求有关，或已有相关第二款违法，即具备请求的违法前提。"
     scopeNote := "仅向既有退货退费期间模型提供前提。未核定关联不能径作有关。"
     externalFacts := ["第一款判定、与本请求的关联、已计及例外的相关第二款违法。"] },
   fun first linked second => match (first.and linked).or second with
     | .established => some true
     | .negated => some false
     | .undetermined => none⟩

theorem independent_grounds (a b : FactStatus) :
    requestGround.expected a b .established = some true ∧
    requestGround.expected .established .undetermined .negated = none ∧
    requestGround.expected a .negated .negated = some false := by
  cases a <;> cases b <;> decide

/-- 无顺延且末日未过截止时刻。以行程结束日的次日为第1日。 -/
theorem linked_request_window (s : RemedySubject) (d : Nat) (hd : 0 < d) (second : FactStatus) :
    let v := requestGround.expected (lowPrice.expected .established .established
      .established .undetermined) .established second
    shoppingRemedy s v (some ⟨d, d+29, d+30, none⟩) = .applies (remedyFor s) ∧
    shoppingRemedy s v (some ⟨d, d+30, d+30, some false⟩) = .applies (remedyFor s) ∧
    shoppingRemedy s v (some ⟨d, d+31, d+30, none⟩) = .outside := by
  have h : requestGround.expected (lowPrice.expected .established .established
      .established .undetermined) .established second = some true := by cases second <;> rfl
  simp only [h]
  exact ⟨shopping_before_last_day s _ hd (by simp) (by simp) (by simp),
    shopping_last_day s d (d+30) (some false) hd (by omega),
    shopping_after_last_day s _ hd (by simp) (by simp)⟩

/-! ## 合同应载事项及订约时详细说明的范围 -/

/-- 按印刷项号排列，每项以完整内容为核定单位。 -/
@[legal_model, legal_non_action] inductive Term where
  | parties | itinerary | minimum | services | activities | freeTime | payment | remedies | other
  deriving DecidableEq

@[legal_model] def terms : LegalModel (List Term) :=
  ⟨{ source := ScenicEntry.family.source .v2018 58 "1" "包价旅游合同应当采用书面形式，包括下列内容："
     supporting := [
       ⟨ScenicEntry.family.source .v2018 58 "1.1" "（一）旅行社、旅游者的基本信息；", .relatedProvision, "第1项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.2" "（二）旅游行程安排；", .relatedProvision, "第2项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.3" "（三）旅游团成团的最低人数；", .relatedProvision, "第3项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.4" "（四）交通、住宿、餐饮等旅游服务安排和标准；", .relatedProvision, "第4项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.5" "（五）游览、娱乐等项目的具体内容和时间；", .relatedProvision, "第5项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.6" "（六）自由活动时间安排；", .relatedProvision, "第6项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.7" "（七）旅游费用及其交纳的期限和方式；", .relatedProvision, "第7项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.8" "（八）违约责任和解决纠纷的方式；", .relatedProvision, "第8项。"⟩,
       ⟨ScenicEntry.family.source .v2018 58 "1.9" "（九）法律、法规规定和双方约定的其他事项。", .relatedProvision, "第9项。"⟩]
     methods := [.literal]
     conclusion := "按原序核对九类内容，开放事项随适用规范和约定确定。"
     scopeNote := "限包价旅游合同，不判断欠缺的效力。" },
   [.parties, .itinerary, .minimum, .services, .activities, .freeTime, .payment, .remedies, .other]⟩

@[legal_model] def termMap : LegalModel.EnumerationMapping terms where
  entries := [
    ("旅行社、旅游者的基本信息", [.parties]),
    ("旅游行程安排", [.itinerary]),
    ("旅游团成团的最低人数", [.minimum]),
    ("交通、住宿、餐饮等旅游服务安排和标准", [.services]),
    ("游览、娱乐等项目的具体内容和时间", [.activities]),
    ("自由活动时间安排", [.freeTime]),
    ("旅游费用及其交纳的期限和方式", [.payment]),
    ("违约责任和解决纠纷的方式", [.remedies]),
    ("法律、法规规定和双方约定的其他事项", [.other])]

@[legal_model] def document : LegalModel (FactStatus → (Term → FactStatus) → FactStatus) :=
  ⟨{ source := terms.reading.source
     supporting := terms.reading.supporting
     methods := [.literal]
     conclusion := "书面形式与各项内容均满足才通过。"
     scopeNote := "第九项经核实无其他应载事项时视为满足。"
     externalFacts := ["书面形式及逐项完整性。"] },
   fun written present => written.and (FactStatus.all (terms.expected.map present))⟩

@[legal_model] def explanation : LegalModel ((Term → FactStatus) → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 58 "2" "订立包价旅游合同时，旅行社应当向旅游者详细说明前款第二项至第八项所载内容。"
     supporting := [⟨terms.reading.source, .relatedProvision, "依前款项序确定范围。"⟩] ++
       terms.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "从第二项起连续取七项，包含第八项。"
     scopeNote := "只核订约时旅行社向旅游者详细说明的特定义务。"
     externalFacts := ["逐项说明是否达到详细程度。"] },
   fun explained => FactStatus.all (((terms.expected.drop 1).take 7).map explained)⟩

theorem written_complete_iff (w : FactStatus) (f : Term → FactStatus) :
    document.expected w f = .established ↔ w = .established ∧ ∀ t, f t = .established := by
  simp only [document, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    List.forall_mem_map]
  exact and_congr_right fun _ => ⟨fun h t => h t (by cases t <;> decide), fun h t _ => h t⟩

theorem explanation_iff (f : Term → FactStatus) :
    explanation.expected f = .established ↔
      ∀ t, t ≠ .parties → t ≠ .other → f t = .established := by
  simp only [explanation, FactStatus.all_eq_established_iff, List.forall_mem_map]
  constructor
  · intro h t hp ho
    apply h
    cases t <;> first | contradiction | decide
  · intro h t ht
    apply h t <;> intro he <;> subst t <;> revert ht <;> decide

example : let f : Term → FactStatus := fun t => if t = .other then .undetermined else .established
          document.expected .established f = .undetermined ∧
          explanation.expected f = .established := by decide

/-! ## 不成团时分别审查解除通知和委托可能性 -/

/-- 同一不能成团事实下并排比较两个方案，不表示已同时解除和委托。 -/
@[legal_model] def alternatives : LegalModel (Option Bool → Option TripKind → Nat →
    Option Notice → Option DelegationConsent → Result Bool × Result Delegation) :=
  ⟨{ source := ScenicEntry.family.source .v2018 63 "1" "旅行社招徕旅游者组团旅游，因未达到约定人数不能出团的，组团社可以解除合同。但是，境内旅游应当至少提前七日通知旅游者，出境旅游应当至少提前三十日通知旅游者。"
     supporting := [⟨ScenicEntry.family.source .v2018 63 "2" "因未达到约定人数不能出团的，组团社经征得旅游者书面同意，可以委托其他旅行社履行合同。组团社对旅游者承担责任，受委托的旅行社对组团社承担责任。旅游者不同意的，可以解除合同。",
       .relatedProvision, "另查委托及不同意时的解除选择。"⟩]
     methods := [.literal, .systematic]
     conclusion := "至少包括本数。通知及时与否不代替书面同意。"
     scopeNote := "限旅行社招徕组团，首项仅核组团社解除通知，不判断解除效力。"
     externalFacts := ["因未达约定人数不能出团、行程类别、出发与有效通知日序、同意形式。"] },
   fun short kind departure notice consent =>
     (shortfallNotice short kind departure notice, shortfallDelegation short consent)⟩

/-- 固定法定日数，防止阈值函数与测试一起漂移。 -/
theorem notice_days (d : Nat) (hd : 0 < d) (c : Option DelegationConsent) :
    let ok := fun k n => (alternatives.expected (some true) (some k) (d+n)
      (some (.given d)) c).1 = .applies true
    ¬ ok .domestic 6 ∧ ok .domestic 7 ∧ ok .domestic 8 ∧
    ¬ ok .outbound 29 ∧ ok .outbound 30 ∧ ok .outbound 31 := by
  have step (k : TripKind) (n : Nat) := notice_timely_iff k (d+n) d (by omega) (by omega)
  simp only [alternatives, step, noticeDays]
  omega

theorem consent_routes (k : Option TripKind) (d : Nat) (n : Option Notice) :
    let route := fun c => (alternatives.expected (some true) k d n c).2
    route (some .written) = .applies (.allowed [.organizerToTourist, .delegateToOrganizer]) ∧
    route (some .oralOnly) = .applies .writtenConsentMissing ∧
    route (some .disagrees) = .applies .touristMayCancel ∧ route none = .pending := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 委托接待的书面合同、副本和付款 -/

/-- 已实际委托接待业务。逐项核查本款列举的手续和给付，未满足适用前提时不推出免责。 -/
@[legal_model] structure Reception where
  consent : FactStatus
  qualified : FactStatus
  writtenMandate : FactStatus
  rightsAndDuties : FactStatus
  copyDelivered : FactStatus
  paid : Option Nat
  cost : Option Nat

@[legal_model] def reception : LegalModel (Reception → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 69 "2" "经旅游者同意，旅行社将包价旅游合同中的接待业务委托给其他具有相应资质的地接社履行的，应当与地接社订立书面委托合同，约定双方的权利和义务，向地接社提供与旅游者订立的包价旅游合同的副本，并向地接社支付不低于接待和服务成本的费用。"
     methods := [.literal]
     conclusion := "经同意并具备相应资质时，委托合同须书面且约定权利义务，另须交副本和足额付款。"
     scopeNote := "只核旅行社对地接社的手续及给付。不套用不能成团时的书面同意要求。"
     externalFacts := ["旅游者同意、地接社资质、合同及副本事实、实付额与接待和服务成本（分）。"] },
   fun r => match r.consent, r.qualified with
     | .established, .established =>
       let enough := match r.paid, r.cost with
         | some p, some c => FactStatus.ofBool (decide (c ≤ p))
         | _, _ => .undetermined
       FactStatus.all [r.writtenMandate, r.rightsAndDuties, r.copyDelivered, enough]
     | _, _ => .undetermined⟩

theorem reception_iff (r : Reception) :
    reception.expected r = .established ↔
      r.consent = .established ∧ r.qualified = .established ∧
      r.writtenMandate = .established ∧ r.rightsAndDuties = .established ∧
      r.copyDelivered = .established ∧ ∃ p c, r.paid = some p ∧ r.cost = some c ∧ c ≤ p := by
  rcases r with ⟨a,b,w,t,f,p,c⟩
  cases a <;> cases b <;> simp [reception, FactStatus.all, FactStatus.and_eq_established_iff]
  cases p <;> cases c <;> simp [FactStatus.ofBool]
  split <;> simp_all

theorem reception_floor (n : Nat) :
    let check := fun p c => reception.expected
      ⟨.established, .established, .established, .established, .established, p, c⟩
    check (some n) (some (n+1)) = .negated ∧ check (some n) (some n) = .established ∧
    check (some (n+1)) (some n) = .established ∧
    check none (some n) = .undetermined ∧ check (some n) none = .undetermined ∧
    check none none = .undetermined := by
  simp [reception, FactStatus.all, FactStatus.established_and, FactStatus.and_established, Nat.not_succ_le_self, FactStatus.ofBool]

theorem reception_scope (r : Reception) (h : r.consent ≠ .established ∨ r.qualified ≠ .established) :
    reception.expected r = .undetermined := by
  simp only [reception]
  split <;> simp_all

/-! ## 自行活动、违约与人身或财产损害分开核查 -/

/-- 同一损害。自身原因指第2款排除事由，不把旅游者有过失直接等同于该事由。 -/
@[legal_model] def selfActivity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 70 "3" "在旅游者自行安排活动期间，旅行社未尽到安全提示、救助义务的，应当对旅游者的人身损害、财产损失承担相应责任。"
     supporting := [⟨ScenicEntry.family.source .v2018 70 "2" "由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失的，旅行社不承担责任。",
       .relatedProvision, "核对同一损害的自身原因抗辩。"⟩]
     methods := [.literal, .systematic]
     conclusion := "自行活动期间有相关损害且未尽义务时，另核自身原因。两项依据并存不直接裁定。"
     scopeNote := "仅查相应责任，否定表示本款积极要件不齐，不推断一般免责或赔偿比例。"
     externalFacts := ["自行安排活动期间、未尽安全提示或救助义务的综合认定、相关人身或财产损害、自身原因。"] },
   fun during failure harm own =>
     let basis := during.and (failure.and harm)
     match own, basis with
     | .negated, _ => basis
     | _, .negated => .negated
     | _, _ => .undetermined⟩

theorem activity_liability_iff (d f h o : FactStatus) :
    selfActivity.expected d f h o = .established ↔
    d = .established ∧ f = .established ∧ h = .established ∧ o = .negated := by
  cases d <;> cases f <;> cases h <;> cases o <;> decide

theorem competing_causes (own : FactStatus) (h : own ≠ .negated) :
    selfActivity.expected .established .established .established own = .undetermined := by
  cases own <;> first | contradiction | rfl

/-- 输入分别为地接社原因致违约、履行辅助人原因致违约、组团社已就此承担责任。
第二项只核本款追偿条件。 -/
@[legal_model] def breach : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 71 "1" "由于地接社、履行辅助人的原因导致违约的，由组团社承担责任；组团社承担责任后可以向地接社、履行辅助人追偿。"
     methods := [.literal]
     conclusion := "任一所列原因致违约，组团社承担责任。其后方核对致责方的追偿。"
     scopeNote := "只查违约及其追偿，不据此给出损害赔偿对象的选择权。"
     externalFacts := ["各主体原因致违约的归因、组团社已承担该责任。"] },
   fun localCause assistant borne =>
     let basis := localCause.or assistant
     (basis, basis.and borne)⟩

theorem breach_recourse (l a b : FactStatus) :
    (breach.expected l a b).2 = .established ↔
      (l = .established ∨ a = .established) ∧ b = .established := by
  simp only [breach, FactStatus.and_eq_established_iff]
  cases l <;> cases a <;> simp [FactStatus.or]

/-- 对同一项人身损害或财产损失。选择权指致害地接社或辅助人与组团社之间的选择。
公共交通一栏单列经营者赔偿及旅行社协助索赔的触发事实，不分配最终责任。 -/
@[legal_model] structure Claims where
  choice : FactStatus
  recourse : FactStatus
  carrierAndAssistance : FactStatus
  deriving DecidableEq

@[legal_model] def injury : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus → Claims) :=
  ⟨{ source := ScenicEntry.family.source .v2018 71 "2" "由于地接社、履行辅助人的原因造成旅游者人身损害、财产损失的，旅游者可以要求地接社、履行辅助人承担赔偿责任，也可以要求组团社承担赔偿责任；组团社承担责任后可以向地接社、履行辅助人追偿。但是，由于公共交通经营者的原因造成旅游者人身损害、财产损失的，由公共交通经营者依法承担赔偿责任，旅行社应当协助旅游者向公共交通经营者索赔。"
     supporting := [⟨ScenicEntry.family.source .v2018 70 "2" "由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失的，旅行社不承担责任。",
       .relatedProvision, "同一损害有自身原因争议时不径定旅行社责任。"⟩]
     methods := [.literal, .systematic]
     conclusion := "非公共交通的地接社或辅助人致害可择一请求，组团社承担后可追偿。公共交通致害另走经营者赔偿及旅行社协助路径。"
     scopeNote := "公共交通按特别规定归类，不重复计入一般原因。多因并存时不判最终分担。不由未触发推定免责。"
     externalFacts := ["地接社、辅助人的非公共交通致害原因，公共交通经营者致害，自身原因，组团社已承担责任。"] },
   fun localCause assistant publicCause own borne =>
     match localCause.or assistant, publicCause, own with
     | .established, .negated, .negated => ⟨.established, borne, .negated⟩
     | .negated, _, _ => ⟨.negated, .negated, publicCause⟩
     | _, _, _ => ⟨.undetermined, .undetermined, publicCause⟩⟩

theorem choice_iff (l a p o b : FactStatus) :
    (injury.expected l a p o b).choice = .established ↔
      (l = .established ∨ a = .established) ∧ p = .negated ∧ o = .negated := by
  cases b <;> cases l <;> cases a <;> cases p <;> cases o <;> decide

theorem injury_routes (b : FactStatus) :
    injury.expected .negated .established .negated .negated b = ⟨.established, b, .negated⟩ ∧
    injury.expected .negated .negated .established .negated b = ⟨.negated, .negated, .established⟩ ∧
    injury.expected .established .negated .established .negated b =
      ⟨.undetermined, .undetermined, .established⟩ ∧
    injury.expected .established .negated .negated .established b =
      ⟨.undetermined, .undetermined, .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 交叉核对主引和辅引位置，防止同法相邻条款误挂。 -/
example :
    let readings := [lowPrice.reading, requestGround.reading, terms.reading, explanation.reading,
      alternatives.reading, reception.reading, selfActivity.reading, breach.reading, injury.reading]
    let key := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    readings.map (fun r => key r.source) =
      [(35,"1"), (35,"3"), (58,"1"), (58,"2"), (63,"1"), (69,"2"), (70,"3"), (71,"1"), (71,"2")] ∧
    terms.reading.supporting.map (fun e => key e.source) =
      [(58,"1.1"), (58,"1.2"), (58,"1.3"), (58,"1.4"), (58,"1.5"),
       (58,"1.6"), (58,"1.7"), (58,"1.8"), (58,"1.9")] ∧
    [requestGround.reading, alternatives.reading, selfActivity.reading, injury.reading].map
      (fun r => r.supporting.map (fun e => key e.source)) =
      [[(35,"1"), (35,"2")], [(63,"2")], [(70,"2")], [(70,"2")]] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## NormVerify 逐条逐款结构化对照投影（第 35、58、63、69、70、71 条） -/

/-- 第 63 条第 3 款：因未达到约定成团人数解除合同的，组团社应当向旅游者退还已收取的全部费用。 -/
@[legal_model] def shortfallFullRefund : LegalModel (FactStatus → Option Nat → Option Nat) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 63 "3"
      "因未达到约定的成团人数解除合同的，组团社应当向旅游者退还已收取的全部费用。")
    "因未达约定成团人数解除合同的，组团社须全额退还已收取费用。"
    "限第 63 条第 3 款全额退费义务，不扣减费用。"
    (fun terminatedForShortfall collected =>
      match terminatedForShortfall with
      | .established => collected
      | _ => none)
    (externalFacts := ["是否因未达约定成团人数解除合同、已收取全部费用（分）。"])

/-- 第 69 条第 1 款：旅行社应当按照包价旅游合同约定履行义务，不得擅自变更旅游行程安排。 -/
@[legal_model] def performanceCompliance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 69 "1"
      "旅行社应当按照包价旅游合同的约定履行义务，不得擅自变更旅游行程安排。")
    "旅行社须按合同约定履约且不得擅自变更旅游行程安排。"
    "限第 69 条第 1 款一般履约与禁止擅自变更义务。"
    (fun performedAsAgreed unilateralChange => performedAsAgreed.and unilateralChange.not)
    (externalFacts := ["是否按包价旅游合同约定履行义务、是否擅自变更旅游行程安排。"])

/-- 第 70 条第 1 款：旅行社违约责任与具备条件仍拒履造成严重后果的一至三倍赔偿金。 -/
@[legal_model] def agencyBreachAndPunitive :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 70 "1"
      "旅行社不履行包价旅游合同义务或者履行合同义务不符合约定的，应当依法承担继续履行、采取补救措施或者赔偿损失等违约责任；造成旅游者人身损害、财产损失的，应当依法承担赔偿责任。旅行社具备履行条件，经旅游者要求仍拒绝履行合同，造成旅游者人身损害、滞留等严重后果的，旅游者还可以要求旅行社支付旅游费用一倍以上三倍以下的赔偿金。")
    "旅行社违约须担违约或损害赔偿责任；具备条件经要求仍拒履致严重后果的另触发一至三倍赔偿金。"
    "限第 70 条第 1 款触发条件，不裁量具体赔偿倍数。"
    (fun breached capable refused seriousConsequence =>
      (breached, capable.and (refused.and seriousConsequence)))
    (externalFacts := ["旅行社是否违约、是否具备履行条件、经旅游者要求是否仍拒绝履行、是否造成人身损害或滞留等严重后果。"])

@[legal_model] def art58FullTerms : LegalModel (List Term) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 58 "1"
      "包价旅游合同应当采用书面形式，包括下列内容：\n（一）旅行社、旅游者的基本信息；\n（二）旅游行程安排；\n（三）旅游团成团的最低人数；\n（四）交通、住宿、餐饮等旅游服务安排和标准；\n（五）游览、娱乐等项目的具体内容和时间；\n（六）自由活动时间安排；\n（七）旅游费用及其交纳的期限和方式；\n（八）违约责任和解决纠纷的方式；\n（九）法律、法规规定和双方约定的其他事项。")
    "第 58 条第 1 款完整列举包价旅游合同应当载明的九项法定内容。"
    "完整覆盖第 58 条第 1 款统领句及全部九项，实体判断见 document。"
    [.parties, .itinerary, .minimum, .services, .activities, .freeTime, .payment, .remedies, .other]

@[legal_model] def art58FullTermsMapping : LegalModel.EnumerationMapping art58FullTerms :=
  art58FullTerms.mapAtoms [
    ("旅行社、旅游者的基本信息", .parties),
    ("旅游行程安排", .itinerary),
    ("旅游团成团的最低人数", .minimum),
    ("交通、住宿、餐饮等旅游服务安排和标准", .services),
    ("游览、娱乐等项目的具体内容和时间", .activities),
    ("自由活动时间安排", .freeTime),
    ("旅游费用及其交纳的期限和方式", .payment),
    ("违约责任和解决纠纷的方式", .remedies),
    ("法律、法规规定和双方约定的其他事项", .other)
  ]

/-- 《旅游法》包价旅游订约与履行专题逐款对照条款标记。 -/
@[legal_model, legal_non_action] inductive ContractPerfNormClause where
  | art35p1LowPrice
  | art35p2ShoppingBan
  | art35p3RefundRight
  | art58p1Intro
  | art58p2Explain
  | art63p1Cancel
  | art63p1Notice
  | art63p2Delegate
  | art63p2Liability
  | art63p2TouristCancel
  | art63p3FullRefund
  | art69p1Perform
  | art69p1NoChange
  | art69p2Mandate
  | art69p2LocalService
  | art70p1Breach
  | art70p1Punitive
  | art70p2OwnCause
  | art70p3SelfActivity
  | art71p1OrganizerLiable
  | art71p1Recourse
  | art71p2TouristChoice
  | art71p2Recourse
  | art71p2CarrierExempt
  | art71p2CarrierAssist
  deriving DecidableEq

@[legal_model] def art35p1Clause : LegalModel (List ContractPerfNormClause) :=
  lowPrice.withExpected [.art35p1LowPrice]
    (conclusion := "第 35 条第 1 款：旅行社不得以不合理低价组织旅游活动诱骗旅游者并获取回扣等不正当利益。")
    (scopeNote := "对照第 35 条第 1 款全文，实体判断见 lowPrice。")

@[legal_model] def art35p1Mapping : LegalModel.EnumerationMapping art35p1Clause :=
  art35p1Clause.mapSingleExplicit
    "旅行社不得以不合理的低价组织旅游活动，诱骗旅游者，并通过安排购物或者另行付费旅游项目获取回扣等不正当利益"
    [.art35p1LowPrice]

@[norm_projection] def art35p1Projection : LegalModel.EnumerationProjection art35p1Clause :=
  art35p1Mapping.statement .prohibition "旅行社"
    (decode := art35p1Mapping.decodeWrapped "旅行社不得")

@[legal_model] def art35p2Clause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 35 "2"
      "旅行社组织、接待旅游者，不得指定具体购物场所，不得安排另行付费旅游项目。但是，经双方协商一致或者旅游者要求，且不影响其他旅游者行程安排的除外。")
    "第 35 条第 2 款：旅行社不得指定具体购物场所或安排另行付费项目，法定例外除外。"
    "对照第 35 条第 2 款全文，实体衔接见 requestGround。"
    [.art35p2ShoppingBan]

@[legal_model] def art35p2Mapping : LegalModel.EnumerationMapping art35p2Clause :=
  art35p2Clause.mapSingleExplicit
    "旅行社组织、接待旅游者，不得指定具体购物场所，不得安排另行付费旅游项目。但是，经双方协商一致或者旅游者要求，且不影响其他旅游者行程安排的除外"
    [.art35p2ShoppingBan]

@[norm_projection] def art35p2Projection : LegalModel.EnumerationProjection art35p2Clause :=
  art35p2Mapping.statement .prohibition "旅行社"
    (decode := art35p2Mapping.decodeExact
      "指定具体购物场所，安排另行付费旅游项目"
      "旅行社组织、接待旅游者，不得指定具体购物场所，不得安排另行付费旅游项目。但是，经双方协商一致或者旅游者要求，且不影响其他旅游者行程安排的除外")
    (prerequisites := ["组织、接待旅游者"])
    (exceptions := ["经双方协商一致或者旅游者要求，且不影响其他旅游者行程安排"])

@[legal_model] def art35p3Clause : LegalModel (List ContractPerfNormClause) :=
  requestGround.withExpected [.art35p3RefundRight]
    (conclusion := "第 35 条第 3 款：发生旅行社违反前两款规定的情形时，旅游者有权在旅游行程结束后 30 日内要求旅行社办理退货并先行垫付退货货款，或者退还另行付费旅游项目的费用。")
    (scopeNote := "对照第 35 条第 3 款全文，实体判断见 requestGround。")

@[legal_model] def art35p3Mapping : LegalModel.EnumerationMapping art35p3Clause :=
  art35p3Clause.mapSingleExplicit
    "发生违反前两款规定情形的，旅游者有权在旅游行程结束后三十日内，要求旅行社为其办理退货并先行垫付退货货款，或者退还另行付费旅游项目的费用"
    [.art35p3RefundRight]

@[norm_projection] def art35p3Projection : LegalModel.EnumerationProjection art35p3Clause :=
  art35p3Mapping.statement .right "旅游者"
    (decode := art35p3Mapping.decodeWrapped "发生违反前两款规定情形的，旅游者有权在旅游行程结束后三十日内，")
    (prerequisites := ["发生违反前两款规定情形"])
    (proceduralTiming := some "旅游行程结束后三十日内")

/-- 第 35 条第 3 款边界检验：旅行社违反第 2 款时旅游者于行程结束次日即可主张退货垫付；
正常购物且旅行社无前两款违反情形时，不单凭购物事实触发退货或退费请求前提。 -/
theorem art35p3_agency_violation_and_normal_shopping_boundary
    (lure project linked : FactStatus) (d : Nat) (hd : 0 < d) :
    requestGround.expected .negated linked .established = some true ∧
    shoppingRemedy .goods (requestGround.expected .negated linked .established)
      (some ⟨d, d + 1, d + 30, none⟩) = .applies (remedyFor .goods) ∧
    requestGround.expected (lowPrice.expected .negated lure .established project) linked .negated =
      some false := by
  refine ⟨by cases linked <;> rfl, ?_, ?_⟩
  · have h : requestGround.expected .negated linked .established = some true := by
      cases linked <;> rfl
    rw [h]
    exact shopping_before_last_day .goods _ hd (by simp) (by simp) (by simp)
  · cases lure <;> cases project <;> cases linked <;> rfl

@[legal_model] def art58p1IntroClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 58 "1" "包价旅游合同应当采用书面形式，包括下列内容：")
    "第 58 条第 1 款统领句：包价旅游合同应当采用书面形式并包括所列九项内容。"
    "对照第 58 条第 1 款统领句，九项明细见 art58FullTermsMapping。"
    [.art58p1Intro]

@[legal_model] def art58p1IntroMapping : LegalModel.EnumerationMapping art58p1IntroClause :=
  art58p1IntroClause.mapSingleExplicit "包价旅游合同应当采用书面形式，包括下列内容" [.art58p1Intro]

@[norm_projection] def art58p1IntroProjection : LegalModel.EnumerationProjection art58p1IntroClause :=
  art58p1IntroMapping.statement .duty "旅行社"
    (decode := art58p1IntroMapping.decodeExact
      "包价旅游合同应当采用书面形式，包括下列内容：（一）旅行社、旅游者的基本信息；（二）旅游行程安排；（三）旅游团成团的最低人数；（四）交通、住宿、餐饮等旅游服务安排和标准；（五）游览、娱乐等项目的具体内容和时间；（六）自由活动时间安排；（七）旅游费用及其交纳的期限和方式；（八）违约责任和解决纠纷的方式；（九）法律、法规规定和双方约定的其他事项"
      "包价旅游合同应当采用书面形式，包括下列内容")

@[legal_model] def art58p2Clause : LegalModel (List ContractPerfNormClause) :=
  explanation.withExpected [.art58p2Explain]
    (conclusion := "第 58 条第 2 款：订立包价旅游合同时旅行社应当详细说明前款第 2 至第 8 项内容。")
    (scopeNote := "对照第 58 条第 2 款全文，实体判断见 explanation。")

@[legal_model] def art58p2Mapping : LegalModel.EnumerationMapping art58p2Clause :=
  art58p2Clause.mapSingleExplicit "订立包价旅游合同时，旅行社应当向旅游者详细说明前款第二项至第八项所载内容" [.art58p2Explain]

@[norm_projection] def art58p2Projection : LegalModel.EnumerationProjection art58p2Clause :=
  art58p2Mapping.statement .duty "旅行社"
    (decode := art58p2Mapping.decodeWrapped "订立包价旅游合同时，旅行社")
    (prerequisites := ["订立包价旅游合同时"])

@[legal_model] def art63p1CancelClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 63 "1"
      "旅行社招徕旅游者组团旅游，因未达到约定人数不能出团的，组团社可以解除合同。")
    "第 63 条第 1 款首句：未达约定人数不能出团的组团社可以解除合同。"
    "对照第 63 条第 1 款首句，实体判断见 alternatives。"
    [.art63p1Cancel]

@[legal_model] def art63p1CancelMapping : LegalModel.EnumerationMapping art63p1CancelClause :=
  art63p1CancelClause.mapSingleExplicit "旅行社招徕旅游者组团旅游，因未达到约定人数不能出团的，组团社可以解除合同" [.art63p1Cancel]

@[norm_projection] def art63p1CancelProjection : LegalModel.EnumerationProjection art63p1CancelClause :=
  art63p1CancelMapping.statement .permission "组团社"
    (decode := art63p1CancelMapping.decodeWrapped "旅行社招徕旅游者组团旅游，因未达到约定人数不能出团的，组团社可以")
    (prerequisites := ["招徕旅游者组团旅游", "因未达到约定人数不能出团"])

@[legal_model] def art63p1NoticeClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 63 "1"
      "但是，境内旅游应当至少提前七日通知旅游者，出境旅游应当至少提前三十日通知旅游者。")
    "第 63 条第 1 款次句：境内旅游至少提前 7 日、出境旅游至少提前 30 日通知旅游者。"
    "对照第 63 条第 1 款次句，实体判断见 alternatives。"
    [.art63p1Notice]

@[legal_model] def art63p1NoticeMapping : LegalModel.EnumerationMapping art63p1NoticeClause :=
  art63p1NoticeClause.mapSingleExplicit "但是，境内旅游应当至少提前七日通知旅游者，出境旅游应当至少提前三十日通知旅游者" [.art63p1Notice]

@[norm_projection] def art63p1NoticeProjection : LegalModel.EnumerationProjection art63p1NoticeClause :=
  art63p1NoticeMapping.statement .duty "组团社"
    (decode := art63p1NoticeMapping.decodeExact "提前通知旅游者"
      "但是，境内旅游应当至少提前七日通知旅游者，出境旅游应当至少提前三十日通知旅游者")
    (prerequisites := ["因未达到约定人数不能出团并解除合同"])
    (proceduralTiming := some "境内旅游至少提前七日；出境旅游至少提前三十日")
    (quantityConstraint := some "七日；三十日")

@[legal_model] def art63p2DelegateClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 63 "2"
      "因未达到约定人数不能出团的，组团社经征得旅游者书面同意，可以委托其他旅行社履行合同。")
    "第 63 条第 2 款首句：经旅游者书面同意可委托其他旅行社履行合同。"
    "对照第 63 条第 2 款首句，实体判断见 alternatives。"
    [.art63p2Delegate]

@[legal_model] def art63p2DelegateMapping : LegalModel.EnumerationMapping art63p2DelegateClause :=
  art63p2DelegateClause.mapSingleExplicit "因未达到约定人数不能出团的，组团社经征得旅游者书面同意，可以委托其他旅行社履行合同" [.art63p2Delegate]

@[norm_projection] def art63p2DelegateProjection : LegalModel.EnumerationProjection art63p2DelegateClause :=
  art63p2DelegateMapping.statement .permission "组团社"
    (decode := art63p2DelegateMapping.decodeWrapped "因未达到约定人数不能出团的，组团社经征得旅游者书面同意，可以")
    (prerequisites := ["因未达到约定人数不能出团", "经征得旅游者书面同意"])

@[legal_model] def art63p2LiabClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 63 "2"
      "组团社对旅游者承担责任，受委托的旅行社对组团社承担责任。")
    "第 63 条第 2 款中句：组团社对旅游者担责，受托旅行社对组团社担责。"
    "对照第 63 条第 2 款中句，实体判断见 alternatives。"
    [.art63p2Liability]

@[legal_model] def art63p2LiabMapping : LegalModel.EnumerationMapping art63p2LiabClause :=
  art63p2LiabClause.mapSingleExplicit "组团社对旅游者承担责任，受委托的旅行社对组团社承担责任" [.art63p2Liability]

@[norm_projection] def art63p2LiabProjection : LegalModel.EnumerationProjection art63p2LiabClause :=
  art63p2LiabMapping.statement .duty "组团社"
    (decode := art63p2LiabMapping.decodeWrapped "组团社" "，受委托的旅行社对组团社承担责任")
    (prerequisites := ["委托其他旅行社履行合同"])

@[legal_model] def art63p2CancelClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 63 "2" "旅游者不同意的，可以解除合同。")
    "第 63 条第 2 款末句：旅游者不同意委托的可以解除合同。"
    "对照第 63 条第 2 款末句，实体判断见 alternatives。"
    [.art63p2TouristCancel]

@[legal_model] def art63p2CancelMapping : LegalModel.EnumerationMapping art63p2CancelClause :=
  art63p2CancelClause.mapSingleExplicit "旅游者不同意的，可以解除合同" [.art63p2TouristCancel]

@[norm_projection] def art63p2CancelProjection : LegalModel.EnumerationProjection art63p2CancelClause :=
  art63p2CancelMapping.statement .permission "旅游者"
    (decode := art63p2CancelMapping.decodeWrapped "旅游者不同意的，可以")
    (prerequisites := ["旅游者不同意委托其他旅行社履行合同"])

@[legal_model] def art63p3Clause : LegalModel (List ContractPerfNormClause) :=
  shortfallFullRefund.withExpected [.art63p3FullRefund]
    (conclusion := "第 63 条第 3 款：因未达成团人数解除合同的应当退还已收取全部费用。")
    (scopeNote := "对照第 63 条第 3 款全文，实体判断见 shortfallFullRefund。")

@[legal_model] def art63p3Mapping : LegalModel.EnumerationMapping art63p3Clause :=
  art63p3Clause.mapSingleExplicit "因未达到约定的成团人数解除合同的，组团社应当向旅游者退还已收取的全部费用" [.art63p3FullRefund]

@[norm_projection] def art63p3Projection : LegalModel.EnumerationProjection art63p3Clause :=
  art63p3Mapping.statement .duty "组团社"
    (decode := art63p3Mapping.decodeWrapped "因未达到约定的成团人数解除合同的，组团社应当")
    (prerequisites := ["因未达到约定的成团人数解除合同"])
    (quantityConstraint := some "全部费用")

@[legal_model] def art69p1PerformClause : LegalModel (List ContractPerfNormClause) :=
  performanceCompliance.withExpected [.art69p1Perform]
    (conclusion := "第 69 条第 1 款主句：旅行社应当按照包价旅游合同约定履行义务。")
    (scopeNote := "对照第 69 条第 1 款首条记录（覆盖全款引文），实体判断见 performanceCompliance。")

@[legal_model] def art69p1PerformMapping : LegalModel.EnumerationMapping art69p1PerformClause :=
  art69p1PerformClause.mapSingleExplicit "旅行社应当按照包价旅游合同的约定履行义务，不得擅自变更旅游行程安排" [.art69p1Perform]

@[norm_projection] def art69p1PerformProjection : LegalModel.EnumerationProjection art69p1PerformClause :=
  art69p1PerformMapping.statement .duty "旅行社"
    (decode := art69p1PerformMapping.decodeWrapped "旅行社应当" "，不得擅自变更旅游行程安排")

@[legal_model] def art69p1NoChangeClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 69 "1" "不得擅自变更旅游行程安排。")
    "第 69 条第 1 款禁令分句：不得擅自变更旅游行程安排。"
    "对照第 69 条第 1 款第二条记录，实体判断见 performanceCompliance。"
    [.art69p1NoChange]

@[legal_model] def art69p1NoChangeMapping : LegalModel.EnumerationMapping art69p1NoChangeClause :=
  art69p1NoChangeClause.mapSingleExplicit "不得擅自变更旅游行程安排" [.art69p1NoChange]

@[norm_projection] def art69p1NoChangeProjection : LegalModel.EnumerationProjection art69p1NoChangeClause :=
  art69p1NoChangeMapping.statement .prohibition "旅行社"
    (decode := art69p1NoChangeMapping.decodeWrapped "不得")

@[legal_model] def art69p2MandateClause : LegalModel (List ContractPerfNormClause) :=
  reception.withExpected [.art69p2Mandate]
    (conclusion := "第 69 条第 2 款首句：委托地接社须订立书面委托合同、提供副本并支付不低于成本费用。")
    (scopeNote := "对照第 69 条第 2 款首句，实体判断见 reception。")

@[legal_model] def art69p2MandateMapping : LegalModel.EnumerationMapping art69p2MandateClause :=
  art69p2MandateClause.mapSingleExplicit
    "经旅游者同意，旅行社将包价旅游合同中的接待业务委托给其他具有相应资质的地接社履行的，应当与地接社订立书面委托合同，约定双方的权利和义务，向地接社提供与旅游者订立的包价旅游合同的副本，并向地接社支付不低于接待和服务成本的费用"
    [.art69p2Mandate]

@[norm_projection] def art69p2MandateProjection : LegalModel.EnumerationProjection art69p2MandateClause :=
  art69p2MandateMapping.statement .duty "旅行社"
    (decode := art69p2MandateMapping.decodeWrapped
      "经旅游者同意，旅行社将包价旅游合同中的接待业务委托给其他具有相应资质的地接社履行的，应当")
    (prerequisites := ["经旅游者同意", "将包价旅游合同中的接待业务委托给其他具有相应资质的地接社履行"])
    (quantityConstraint := some "不低于接待和服务成本")

@[legal_model] def art69p2ServiceClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 69 "2" "地接社应当按照包价旅游合同和委托合同提供服务。")
    "第 69 条第 2 款次句：地接社应当按照包价旅游合同和委托合同提供服务。"
    "对照第 69 条第 2 款次句。"
    [.art69p2LocalService]

@[legal_model] def art69p2ServiceMapping : LegalModel.EnumerationMapping art69p2ServiceClause :=
  art69p2ServiceClause.mapSingleExplicit "地接社应当按照包价旅游合同和委托合同提供服务" [.art69p2LocalService]

@[norm_projection] def art69p2ServiceProjection : LegalModel.EnumerationProjection art69p2ServiceClause :=
  art69p2ServiceMapping.statement .duty "地接社"
    (decode := art69p2ServiceMapping.decodeWrapped "地接社应当")
    (prerequisites := ["接受委托"])

@[legal_model] def art70p1BreachClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 70 "1"
      "旅行社不履行包价旅游合同义务或者履行合同义务不符合约定的，应当依法承担继续履行、采取补救措施或者赔偿损失等违约责任；造成旅游者人身损害、财产损失的，应当依法承担赔偿责任。")
    "第 70 条第 1 款首句：旅行社违约依法承担违约责任及人身财产损害赔偿责任。"
    "对照第 70 条第 1 款首句，实体判断见 agencyBreachAndPunitive。"
    [.art70p1Breach]

@[legal_model] def art70p1BreachMapping : LegalModel.EnumerationMapping art70p1BreachClause :=
  art70p1BreachClause.mapSingleExplicit
    "旅行社不履行包价旅游合同义务或者履行合同义务不符合约定的，应当依法承担继续履行、采取补救措施或者赔偿损失等违约责任；造成旅游者人身损害、财产损失的，应当依法承担赔偿责任"
    [.art70p1Breach]

@[norm_projection] def art70p1BreachProjection : LegalModel.EnumerationProjection art70p1BreachClause :=
  art70p1BreachMapping.statement .duty "旅行社"
    (decode := art70p1BreachMapping.decodeExact
      "依法承担继续履行、采取补救措施或者赔偿损失等违约责任；造成旅游者人身损害、财产损失的，依法承担赔偿责任"
      "旅行社不履行包价旅游合同义务或者履行合同义务不符合约定的，应当依法承担继续履行、采取补救措施或者赔偿损失等违约责任；造成旅游者人身损害、财产损失的，应当依法承担赔偿责任")
    (prerequisites := ["不履行包价旅游合同义务或者履行合同义务不符合约定"])

@[legal_model] def art70p1PunitiveClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 70 "1"
      "旅行社具备履行条件，经旅游者要求仍拒绝履行合同，造成旅游者人身损害、滞留等严重后果的，旅游者还可以要求旅行社支付旅游费用一倍以上三倍以下的赔偿金。")
    "第 70 条第 1 款次句：具备履行条件仍拒履造成严重后果的旅游者可要求一至三倍赔偿金。"
    "对照第 70 条第 1 款次句，实体判断见 agencyBreachAndPunitive。"
    [.art70p1Punitive]

@[legal_model] def art70p1PunitiveMapping : LegalModel.EnumerationMapping art70p1PunitiveClause :=
  art70p1PunitiveClause.mapSingleExplicit
    "旅行社具备履行条件，经旅游者要求仍拒绝履行合同，造成旅游者人身损害、滞留等严重后果的，旅游者还可以要求旅行社支付旅游费用一倍以上三倍以下的赔偿金"
    [.art70p1Punitive]

@[norm_projection] def art70p1PunitiveProjection : LegalModel.EnumerationProjection art70p1PunitiveClause :=
  art70p1PunitiveMapping.statement .right "旅游者"
    (decode := art70p1PunitiveMapping.decodeWrapped
      "旅行社具备履行条件，经旅游者要求仍拒绝履行合同，造成旅游者人身损害、滞留等严重后果的，旅游者还可以")
    (prerequisites := ["旅行社具备履行条件，经旅游者要求仍拒绝履行合同，造成旅游者人身损害、滞留等严重后果"])
    (quantityConstraint := some "旅游费用一倍以上三倍以下")

@[legal_model] def art70p2Clause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 70 "2"
      "由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失的，旅行社不承担责任。")
    "第 70 条第 2 款：因旅游者自身原因致不能履约或受损的旅行社不承担责任。"
    "对照第 70 条第 2 款全文，实体衔接见 selfActivity 与 injury。"
    [.art70p2OwnCause]

@[legal_model] def art70p2Mapping : LegalModel.EnumerationMapping art70p2Clause :=
  art70p2Clause.mapSingleExplicit
    "由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失的，旅行社不承担责任"
    [.art70p2OwnCause]

@[norm_projection] def art70p2Projection : LegalModel.EnumerationProjection art70p2Clause :=
  art70p2Mapping.statement .exemption "旅行社"
    (decode := art70p2Mapping.decodeWrapped
      "由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失的，旅行社")
    (prerequisites := ["由于旅游者自身原因导致包价旅游合同不能履行或者不能按照约定履行，或者造成旅游者人身损害、财产损失"])

@[legal_model] def art70p3Clause : LegalModel (List ContractPerfNormClause) :=
  selfActivity.withExpected [.art70p3SelfActivity]
    (conclusion := "第 70 条第 3 款：旅游者自行安排活动期间旅行社未尽安全提示、救助义务承担相应责任。")
    (scopeNote := "对照第 70 条第 3 款全文，实体判断见 selfActivity。")

@[legal_model] def art70p3Mapping : LegalModel.EnumerationMapping art70p3Clause :=
  art70p3Clause.mapSingleExplicit
    "在旅游者自行安排活动期间，旅行社未尽到安全提示、救助义务的，应当对旅游者的人身损害、财产损失承担相应责任"
    [.art70p3SelfActivity]

@[norm_projection] def art70p3Projection : LegalModel.EnumerationProjection art70p3Clause :=
  art70p3Mapping.statement .duty "旅行社"
    (decode := art70p3Mapping.decodeWrapped
      "在旅游者自行安排活动期间，旅行社未尽到安全提示、救助义务的，应当")
    (prerequisites := ["在旅游者自行安排活动期间，旅行社未尽到安全提示、救助义务"])
    (proceduralTiming := some "旅游者自行安排活动期间")

@[legal_model] def art71p1LiableClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 71 "1"
      "由于地接社、履行辅助人的原因导致违约的，由组团社承担责任；")
    "第 71 条第 1 款前分句：因地接社、履行辅助人原因违约由组团社承担责任。"
    "对照第 71 条第 1 款前分句，实体判断见 breach。"
    [.art71p1OrganizerLiable]

@[legal_model] def art71p1LiableMapping : LegalModel.EnumerationMapping art71p1LiableClause :=
  art71p1LiableClause.mapSingleExplicit "由于地接社、履行辅助人的原因导致违约的，由组团社承担责任" [.art71p1OrganizerLiable]

@[norm_projection] def art71p1LiableProjection : LegalModel.EnumerationProjection art71p1LiableClause :=
  art71p1LiableMapping.statement .duty "组团社"
    (decode := art71p1LiableMapping.decodeWrapped "由于地接社、履行辅助人的原因导致违约的，由组团社")
    (prerequisites := ["由于地接社、履行辅助人的原因导致违约"])

@[legal_model] def art71p1RecourseClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 71 "1" "组团社承担责任后可以向地接社、履行辅助人追偿。")
    "第 71 条第 1 款后分句：组团社承担责任后可向地接社、履行辅助人追偿。"
    "对照第 71 条第 1 款后分句，实体判断见 breach。"
    [.art71p1Recourse]

@[legal_model] def art71p1RecourseMapping : LegalModel.EnumerationMapping art71p1RecourseClause :=
  art71p1RecourseClause.mapSingleExplicit "组团社承担责任后可以向地接社、履行辅助人追偿" [.art71p1Recourse]

@[norm_projection] def art71p1RecourseProjection : LegalModel.EnumerationProjection art71p1RecourseClause :=
  art71p1RecourseMapping.statement .right "组团社"
    (decode := art71p1RecourseMapping.decodeWrapped "组团社承担责任后可以")
    (prerequisites := ["组团社承担责任后"])

@[legal_model] def art71p2ChoiceClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 71 "2"
      "由于地接社、履行辅助人的原因造成旅游者人身损害、财产损失的，旅游者可以要求地接社、履行辅助人承担赔偿责任，也可以要求组团社承担赔偿责任；")
    "第 71 条第 2 款首分句：旅游者可择一要求地接社、履行辅助人或组团社担责。"
    "对照第 71 条第 2 款首条记录，实体判断见 injury。"
    [.art71p2TouristChoice]

@[legal_model] def art71p2ChoiceMapping : LegalModel.EnumerationMapping art71p2ChoiceClause :=
  art71p2ChoiceClause.mapSingleExplicit
    "由于地接社、履行辅助人的原因造成旅游者人身损害、财产损失的，旅游者可以要求地接社、履行辅助人承担赔偿责任，也可以要求组团社承担赔偿责任"
    [.art71p2TouristChoice]

@[norm_projection] def art71p2ChoiceProjection : LegalModel.EnumerationProjection art71p2ChoiceClause :=
  art71p2ChoiceMapping.statement .right "旅游者"
    (decode := art71p2ChoiceMapping.decodeWrapped
      "由于地接社、履行辅助人的原因造成旅游者人身损害、财产损失的，旅游者可以")
    (prerequisites := ["由于地接社、履行辅助人的原因造成旅游者人身损害、财产损失"])

@[legal_model] def art71p2RecourseClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 71 "2" "组团社承担责任后可以向地接社、履行辅助人追偿。")
    "第 71 条第 2 款第 2 分句：组团社承担损害赔偿责任后可向地接社、履行辅助人追偿。"
    "对照第 71 条第 2 款第二条记录，实体判断见 injury。"
    [.art71p2Recourse]

@[legal_model] def art71p2RecourseMapping : LegalModel.EnumerationMapping art71p2RecourseClause :=
  art71p2RecourseClause.mapSingleExplicit "组团社承担责任后可以向地接社、履行辅助人追偿" [.art71p2Recourse]

@[norm_projection] def art71p2RecourseProjection : LegalModel.EnumerationProjection art71p2RecourseClause :=
  art71p2RecourseMapping.statement .right "组团社"
    (decode := art71p2RecourseMapping.decodeWrapped "组团社承担责任后可以")
    (prerequisites := ["组团社承担责任后"])

@[legal_model] def art71p2CarrierClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 71 "2"
      "但是，由于公共交通经营者的原因造成旅游者人身损害、财产损失的，由公共交通经营者依法承担赔偿责任，旅行社应当协助旅游者向公共交通经营者索赔。")
    "第 71 条第 2 款但书：公共交通经营者致损由其依法担责，旅行社不承担赔偿责任并协助索赔。"
    "对照第 71 条第 2 款第三条记录（覆盖但书全句引文），实体判断见 injury。"
    [.art71p2CarrierExempt]

@[legal_model] def art71p2CarrierMapping : LegalModel.EnumerationMapping art71p2CarrierClause :=
  art71p2CarrierClause.mapSingleExplicit
    "但是，由于公共交通经营者的原因造成旅游者人身损害、财产损失的，由公共交通经营者依法承担赔偿责任，旅行社应当协助旅游者向公共交通经营者索赔"
    [.art71p2CarrierExempt]

@[norm_projection] def art71p2CarrierProjection : LegalModel.EnumerationProjection art71p2CarrierClause :=
  art71p2CarrierMapping.statement .exemption "旅行社"
    (decode := art71p2CarrierMapping.decodeExact "不承担赔偿责任"
      "但是，由于公共交通经营者的原因造成旅游者人身损害、财产损失的，由公共交通经营者依法承担赔偿责任，旅行社应当协助旅游者向公共交通经营者索赔")
    (prerequisites := ["由于公共交通经营者的原因造成旅游者人身损害、财产损失"])

@[legal_model] def art71p2AssistClause : LegalModel (List ContractPerfNormClause) :=
  LegalModel.literal
    (ScenicEntry.family.source .v2018 71 "2" "旅行社应当协助旅游者向公共交通经营者索赔。")
    "第 71 条第 2 款末分句：旅行社应当协助旅游者向公共交通经营者索赔。"
    "对照第 71 条第 2 款第四条记录，实体判断见 injury。"
    [.art71p2CarrierAssist]

@[legal_model] def art71p2AssistMapping : LegalModel.EnumerationMapping art71p2AssistClause :=
  art71p2AssistClause.mapSingleExplicit "旅行社应当协助旅游者向公共交通经营者索赔" [.art71p2CarrierAssist]

@[norm_projection] def art71p2AssistProjection : LegalModel.EnumerationProjection art71p2AssistClause :=
  art71p2AssistMapping.statement .duty "旅行社"
    (decode := art71p2AssistMapping.decodeWrapped "旅行社应当")
    (prerequisites := ["由于公共交通经营者的原因造成旅游者人身损害、财产损失"])

end CnLaw.Semantics.Tourism.ContractPerformance
