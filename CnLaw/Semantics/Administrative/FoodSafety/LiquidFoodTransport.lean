import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国食品安全法》重点液态食品道路散装运输许可与三方义务
2025年第三次修正，2025-12-01 施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202603/t20260325_4565776.html

核对第41条第2至5款和第132条第3款的罚款区间。每次核对同一批运输。
是否属于重点液态食品目录、主体身份及“等”所留其他要求须外部核实。
否定只否定所查条件，不能直接推出处罚成立或者免责。
-/

namespace CnLaw.Semantics.FoodSafety.LiquidFoodTransport
open CnLaw CnLaw.Organization

-- Art 41(2)
@[legal_model] structure ScopeFacts where
  roadCarrier : FactStatus
  inCatalog : FactStatus
  bulkRoadTransport : FactStatus
  dedicatedContainer : FactStatus
  qualifiedPersonnel : FactStatus
  managementSystem : FactStatus
  otherRequirements : FactStatus
  permitObtained : FactStatus
  deriving DecidableEq

/-- 道路运输经营者从事重点液态食品道路散装运输，须具备明列条件、其他法定要求和准运证。 -/
@[legal_model] def permitCondition : LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 41 "2"
        "国家对重点液态食品道路散装运输实行许可制度。道路运输经营者从事重点液态食品散装运输，应当有符合保障食品安全要求的专用运输容器、作业人员和管理制度等，依法取得县级以上地方人民政府食品安全监督管理部门核发的准运证。"
     methods := [.literal]
     conclusion := "道路运输经营者从事目录内重点液态食品道路散装运输，须同时具备专用容器、作业人员、管理制度、等字所涵其他要求，并取得县级以上地方食品安全监管部门核发的准运证。"
     scopeNote := "重点液态食品目录按第41条第5款由国务院有关部门制定并报批公布，是否属于目录输入核实。等字保留开放条件，不视为仅限明列三项。"
     externalFacts := ["道路运输经营者身份、是否列入重点液态食品目录、是否从事道路散装运输、专用容器、作业人员、管理制度、其他要求及准运证。"] },
   fun f =>
     let scope := f.roadCarrier.and (f.inCatalog.and f.bulkRoadTransport)
     if scope = .established then
       f.dedicatedContainer.and (f.qualifiedPersonnel.and
         (f.managementSystem.and (f.otherRequirements.and f.permitObtained)))
     else .undetermined⟩

theorem permit_condition_iff (f : ScopeFacts) :
    permitCondition.expected f = .established ↔
      f.roadCarrier = .established ∧ f.inCatalog = .established ∧
      f.bulkRoadTransport = .established ∧ f.dedicatedContainer = .established ∧
      f.qualifiedPersonnel = .established ∧ f.managementSystem = .established ∧
      f.otherRequirements = .established ∧ f.permitObtained = .established := by
  by_cases h : (f.roadCarrier.and (f.inCatalog.and f.bulkRoadTransport)) = .established
  · have hs := (FactStatus.and_eq_established_iff _ _).mp h
    have hi := (FactStatus.and_eq_established_iff _ _).mp hs.2
    simp [permitCondition, FactStatus.and_eq_established_iff, hs.1, hi.1, hi.2]
  · constructor
    · intro hx
      simp [permitCondition, h] at hx
    · intro x
      have hs : (f.roadCarrier.and (f.inCatalog.and f.bulkRoadTransport)) = .established := by
        simp only [FactStatus.and_eq_established_iff]
        exact ⟨x.1, x.2.1, x.2.2.1⟩
      exact (h hs).elim

theorem permit_missing_edges :
    let full : ScopeFacts := ⟨.established, .established, .established,
      .established, .established, .established, .established, .established⟩
    permitCondition.expected full = .established ∧
    permitCondition.expected { full with dedicatedContainer := .negated } = .negated ∧
    permitCondition.expected { full with otherRequirements := .undetermined } = .undetermined ∧
    permitCondition.expected { full with permitObtained := .negated } = .negated ∧
    permitCondition.expected { full with inCatalog := .undetermined } = .undetermined := by
  decide

-- Art 41(3)
/-- 第41条第3款明文出现三类运输角色，各有不同义务。 -/
@[legal_model, legal_non_action] inductive Role where
  | shipper
  | receiver
  | carrier
  deriving DecidableEq, Repr

@[legal_model] def roles : LegalModel (List Role) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 41 "3"
        "道路散装运输重点液态食品，发货方应当查验承运的道路运输经营者的准运证，核验运输容器是否符合保障食品安全的要求；收货方应当查验承运的道路运输经营者的准运证、运输记录，核验运输容器铅封是否完整；承运的道路运输经营者应当在运输容器显著位置喷涂食品专用标识，按照国家有关规定使用运输容器并及时清洗，严禁装运食品以外的其他物质。"
     methods := [.literal]
     conclusion := "本款明列发货方、收货方和承运的道路运输经营者三类角色，各自义务分别核验。"
     scopeNote := "只列本款直接出现的角色，不把监督管理部门或其他主体加入本款义务人。" },
   [.shipper, .receiver, .carrier]⟩

@[legal_model] def roleTerms : LegalModel.EnumerationMapping roles where
  entries := [("发货方", [.shipper]), ("收货方", [.receiver]),
    ("承运的道路运输经营者", [.carrier])]

-- containerChecked 记录是否实际实施核验，containerMeets 记录容器客观状态，二者分列。
@[legal_model] structure ShipperFacts where
  permitChecked : FactStatus
  containerChecked : FactStatus
  containerMeets : FactStatus
  deriving DecidableEq

@[legal_model] def shipperCheck : LegalModel (ShipperFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 41 "3"
        "道路散装运输重点液态食品，发货方应当查验承运的道路运输经营者的准运证，核验运输容器是否符合保障食品安全的要求"
     methods := [.literal]
     conclusion := "发货方须同时查验承运人的准运证，并实际实施运输容器核验；containerMeets 记录容器客观是否符合要求，不替代实际核验行为。"
     scopeNote := "只核本句发货方是否履行查验、核验行为；containerMeets 为另列客观事实，不能以容器客观合格代替核验，核验发现不合格也不等于未核验。" },
   fun f => f.permitChecked.and f.containerChecked⟩

theorem shipper_check_iff (f : ShipperFacts) :
    shipperCheck.expected f = .established ↔
      f.permitChecked = .established ∧ f.containerChecked = .established := by
  simp [shipperCheck, FactStatus.and_eq_established_iff]

theorem shipper_unchecked_ne_established (f : ShipperFacts)
    (h : f.containerChecked ≠ .established) :
    shipperCheck.expected f ≠ .established := by
  intro hx
  exact h ((shipper_check_iff f).mp hx).2

theorem shipper_check_edges :
    shipperCheck.expected ⟨.established, .established, .negated⟩ = .established ∧
    shipperCheck.expected ⟨.established, .negated, .established⟩ = .negated ∧
    shipperCheck.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    shipperCheck.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

-- sealChecked 记录是否实际核验铅封，sealIntact 记录铅封客观状态，二者分列。
@[legal_model] structure ReceiverFacts where
  permitChecked : FactStatus
  recordChecked : FactStatus
  sealChecked : FactStatus
  sealIntact : FactStatus
  deriving DecidableEq

@[legal_model] def receiverCheck : LegalModel (ReceiverFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 41 "3"
        "收货方应当查验承运的道路运输经营者的准运证、运输记录，核验运输容器铅封是否完整"
     methods := [.literal]
     conclusion := "收货方须同时查验承运人的准运证和运输记录，并实际实施容器铅封核验；sealIntact 记录铅封客观状态，不替代核验行为。"
     scopeNote := "只核本句收货方是否履行查验、核验行为；不把准运证和运输记录合并成一项。sealIntact 为另列客观事实，铅封完好不能替代核验，核验发现破损也不等于未核验。" },
   fun f => f.permitChecked.and (f.recordChecked.and f.sealChecked)⟩

theorem receiver_check_iff (f : ReceiverFacts) :
    receiverCheck.expected f = .established ↔
      f.permitChecked = .established ∧ f.recordChecked = .established ∧
      f.sealChecked = .established := by
  simp [receiverCheck, FactStatus.and_eq_established_iff]

theorem receiver_unchecked_seal_ne_established (f : ReceiverFacts)
    (h : f.sealChecked ≠ .established) :
    receiverCheck.expected f ≠ .established := by
  intro hx
  exact h ((receiver_check_iff f).mp hx).2.2

theorem receiver_check_edges :
    receiverCheck.expected ⟨.established, .established, .established, .negated⟩ = .established ∧
    receiverCheck.expected ⟨.established, .established, .established, .undetermined⟩ = .established ∧
    receiverCheck.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    receiverCheck.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined ∧
    receiverCheck.expected ⟨.negated, .undetermined, .undetermined, .established⟩ = .negated := by
  decide

@[legal_model] structure CarrierDutyFacts where
  markSprayed : FactStatus
  usedPerRule : FactStatus
  cleanedTimely : FactStatus
  onlyFood : FactStatus
  deriving DecidableEq

@[legal_model] def carrierPractice : LegalModel (CarrierDutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 41 "3"
        "承运的道路运输经营者应当在运输容器显著位置喷涂食品专用标识，按照国家有关规定使用运输容器并及时清洗，严禁装运食品以外的其他物质。"
     methods := [.literal]
     conclusion := "承运人须在容器显著位置喷涂食品专用标识，按规定使用并及时清洗，且不得装运食品以外的其他物质。"
     scopeNote := "只核本句承运人义务；装运食品以外物质属于禁止性条件，不是可用其他措施替代的义务。" },
   fun f =>
     f.markSprayed.and (f.usedPerRule.and (f.cleanedTimely.and f.onlyFood))⟩

theorem carrier_practice_iff (f : CarrierDutyFacts) :
    carrierPractice.expected f = .established ↔
      f.markSprayed = .established ∧ f.usedPerRule = .established ∧
      f.cleanedTimely = .established ∧ f.onlyFood = .established := by
  simp [carrierPractice, FactStatus.and_eq_established_iff]

theorem carrier_nonfood_edge :
    carrierPractice.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    carrierPractice.expected ⟨.established, .established, .established, .undetermined⟩ =
      .undetermined := by
  decide

-- Art 41(4)
@[legal_model] structure DocumentFacts where
  forged : FactStatus
  altered : FactStatus
  usedForged : FactStatus
  usedAltered : FactStatus
  deriving DecidableEq

/-- 任何单位和个人均不得伪造、变造或者使用伪造、变造的相关单据。 -/
@[legal_model] def documentCompliance : LegalModel (DocumentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 41 "4"
        "任何单位和个人不得伪造、变造或者使用伪造、变造的重点液态食品道路散装运输记录、运输容器清洗凭证等单据。"
     methods := [.literal]
     conclusion := "伪造、变造、使用伪造单据、使用变造单据四种行为均被禁止；任何一种确证成立即不符合本款，四项均否定才符合，无确证但有未知则为未定。"
     scopeNote := "主体为任何单位和个人，不另加经营者身份要件；本款明列运输记录、运输容器清洗凭证，等字按同类解释仅指向与重点液态食品道路散装运输直接相关的同类单据，不扩张为任意单据。" },
   fun f =>
     (f.forged.or (f.altered.or (f.usedForged.or f.usedAltered))).not⟩

theorem document_compliance_iff (f : DocumentFacts) :
    documentCompliance.expected f = .established ↔
      f.forged = .negated ∧ f.altered = .negated ∧
      f.usedForged = .negated ∧ f.usedAltered = .negated := by
  cases f with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem document_compliance_negated_iff (f : DocumentFacts) :
    documentCompliance.expected f = .negated ↔
      f.forged = .established ∨ f.altered = .established ∨
      f.usedForged = .established ∨ f.usedAltered = .established := by
  cases f with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem document_compliance_undetermined_iff (f : DocumentFacts) :
    documentCompliance.expected f = .undetermined ↔
      f.forged ≠ .established ∧ f.altered ≠ .established ∧
      f.usedForged ≠ .established ∧ f.usedAltered ≠ .established ∧
      (f.forged = .undetermined ∨ f.altered = .undetermined ∨
        f.usedForged = .undetermined ∨ f.usedAltered = .undetermined) := by
  cases f with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

-- Art 132(3)
@[legal_model] def unlicensedPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 132 "3"
        "违反本法规定，未取得准运证从事重点液态食品道路散装运输的，由县级以上人民政府食品安全监督管理部门责令停止重点液态食品道路散装运输经营，没收违法所得，并处五万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "未取得准运证从事重点液态食品道路散装运输，须由县级以上食品安全监管部门责令停止经营、没收违法所得，并处五万元以上五十万元以下罚款；两端含本数，罚款金额以分计。"
     scopeNote := "只核本款对应情形及罚款区间，不判断违法所得计算、情节轻重或其他法律责任。违法事实和执法机关均确证时，缺少责令停止经营或没收违法所得，或罚款金额越界，即判不符合；违法事实或执法机关未确证时才为未定。"
     assumptions := ["五万元折合5,000,000分，五十万元折合50,000,000分。"]
     externalFacts := ["未取得准运证从事重点液态食品道路散装运输、县级以上食品安全监管部门作出责令停止和没收违法所得、罚款金额。"] },
   fun violation authority stop confiscate fineFen =>
     if violation.and authority = .established then
       stop.and (confiscate.and
         (FactStatus.ofBool (decide (5_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000))))
     else .undetermined⟩

theorem unlicensed_penalty_iff (v a s c : FactStatus) (n : Nat) :
    unlicensedPenalty.expected v a s c n = .established ↔
      v = .established ∧ a = .established ∧ s = .established ∧ c = .established ∧
      5_000_000 ≤ n ∧ n ≤ 50_000_000 := by
  by_cases h : (v.and a) = .established
  · have hv := (FactStatus.and_eq_established_iff _ _).mp h
    by_cases h1 : 5_000_000 ≤ n <;> by_cases h2 : n ≤ 50_000_000 <;>
      simp [unlicensedPenalty, hv.1, hv.2, h1, h2,
        FactStatus.and_eq_established_iff, FactStatus.ofBool]
  · constructor
    · intro hx
      simp [unlicensedPenalty, h] at hx
    · intro x
      have hv : v = .established := x.1
      have ha : a = .established := x.2.1
      have hcon : (v.and a) = .established := by
        simp only [FactStatus.and_eq_established_iff]
        exact ⟨hv, ha⟩
      exact (h hcon).elim

theorem unlicensed_penalty_negated_iff (v a s c : FactStatus) (n : Nat) :
    unlicensedPenalty.expected v a s c n = .negated ↔
      v = .established ∧ a = .established ∧
        (s = .negated ∨ c = .negated ∨ ¬ (5_000_000 ≤ n ∧ n ≤ 50_000_000)) := by
  by_cases h : (v.and a) = .established
  · have hv := (FactStatus.and_eq_established_iff v a).mp h
    cases s <;> cases c <;> by_cases h1 : 5_000_000 ≤ n <;> by_cases h2 : n ≤ 50_000_000
    all_goals simp [unlicensedPenalty, h1, h2, FactStatus.and, FactStatus.ofBool, hv.1, hv.2]
  · constructor
    · intro hx
      have hbad : unlicensedPenalty.expected v a s c n = .undetermined := by
        simp [unlicensedPenalty, h]
      rw [hbad] at hx
      exact absurd hx (by decide)
    · intro hx
      have hv : v = .established := hx.1
      have ha : a = .established := hx.2.1
      have hcon : (v.and a) = .established := by
        simp only [FactStatus.and_eq_established_iff]
        exact ⟨hv, ha⟩
      exact (h hcon).elim

theorem unlicensed_penalty_edges :
    unlicensedPenalty.expected .established .established .negated .established 5_000_000 =
      .negated ∧
    unlicensedPenalty.expected .established .established .established .negated 5_000_000 =
      .negated ∧
    unlicensedPenalty.expected .established .established .established .established 4_999_999 =
      .negated ∧
    unlicensedPenalty.expected .established .established .established .established 5_000_000 =
      .established ∧
    unlicensedPenalty.expected .established .established .established .established 50_000_000 =
      .established ∧
    unlicensedPenalty.expected .established .established .established .established 50_000_001 =
      .negated ∧
    unlicensedPenalty.expected .established .negated .established .established 5_000_000 =
      .undetermined ∧
    unlicensedPenalty.expected .negated .established .established .established 5_000_000 =
      .undetermined := by
  decide

-- 回归检查条款定位，避免把第41条各款和第132条罚款引文互换。
example :
    let location := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    [permitCondition.reading.source, roles.reading.source, shipperCheck.reading.source,
     receiverCheck.reading.source, carrierPractice.reading.source,
     documentCompliance.reading.source, unlicensedPenalty.reading.source].map location =
    [(41,"2"), (41,"3"), (41,"3"), (41,"3"), (41,"3"), (41,"4"), (132,"3")] := by rfl

end CnLaw.Semantics.FoodSafety.LiquidFoodTransport