import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》车辆处置与当场决定
2021-04-29 第三次修正并施行。第92、95、96、97、98、100、107条的特定判断。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html

每次只查同一车辆的一项依据。扣留义务与实际扣留分开取证，退还只针对该项依据。
三态否定只否定所查条件。金额单位为分，拟处罚款须为正数。
-/

namespace CnLaw.Semantics.RoadTraffic.VehicleMeasures
open CnLaw CnLaw.Organization

/-- 分别核实上路、缺牌及本款其余缺失事由中是否至少一项成立。 -/
@[legal_model] def holdNotice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 95 "1"
       "上道路行驶的机动车未悬挂机动车号牌，未放置检验合格标志、保险标志，或者未随车携带行驶证、驾驶证的，公安机关交通管理部门应当扣留机动车，通知当事人提供相应的牌证、标志或者补办相应手续，并可以依照本法第九十条的规定予以处罚。当事人提供相应的牌证、标志或者补办相应手续的，应当及时退还机动车。"
     methods := [.literal]
     conclusion := "上路且存在任一缺失事由，公安机关交通管理部门应扣车并通知。"
     scopeNote := "仅查两项义务的共同触发条件，不判断是否已执行或是否另处罚。"
     externalFacts := ["机动车上路、未悬挂号牌、其余标志或随车证件缺失事由的合并核定结果。"] },
   fun road missingPlate otherGround => road.and (missingPlate.or otherGround)⟩

theorem traffic_hold_notice_test (r p o : FactStatus) :
    (holdNotice.expected r p o = .established ↔
      r = .established ∧ (p = .established ∨ o = .established)) ∧
    (holdNotice.expected r p o = .negated ↔
      r = .negated ∨ (p = .negated ∧ o = .negated)) := by
  cases r <;> cases p <;> cases o <;> decide

/-- 第95条实际扣车后，查当事人提供相应的牌证、标志或补办手续。 -/
@[legal_model] def returnDocuments : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 95 "1"
       "当事人提供相应的牌证、标志或者补办相应手续的，应当及时退还机动车。"
     methods := [.literal]
     conclusion := "提供相应的牌证、标志和补办相应手续任一路径足以触发本条及时退还义务。"
     scopeNote := "未按本条扣车或依据不清时不评价退车。其他扣车依据另查。"
     externalFacts := ["本条扣车事实、已提供相应的牌证、标志、已补办相应手续。"] },
   fun held supplied replaced =>
     if held = .established then supplied.or replaced else .undetermined⟩

theorem traffic_return_95_test (h s b : FactStatus) :
    (returnDocuments.expected h s b = .established ↔
      h = .established ∧ (s = .established ∨ b = .established)) ∧
    (returnDocuments.expected h s b = .negated ↔
      h = .established ∧ s = .negated ∧ b = .negated) := by
  cases h <;> cases s <;> cases b <;> decide

/-- 第96条实际扣车后，查当事人提供相应的合法证明或补办手续。 -/
@[legal_model] def returnEvidence : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 96 "4"
       "当事人提供相应的合法证明或者补办相应手续的，应当及时退还机动车。"
     methods := [.literal]
     conclusion := "提供相应的合法证明和补办相应手续任一路径足以触发本条及时退还义务。"
     scopeNote := "未按本条扣车或依据不清时不评价退车。其他扣车依据另查。"
     externalFacts := ["本条扣车事实、已提供相应的合法证明、已补办相应手续。"] },
   fun held supplied replaced =>
     if held = .established then supplied.or replaced else .undetermined⟩

theorem traffic_return_96_test (h s b : FactStatus) :
    (returnEvidence.expected h s b = .established ↔
      h = .established ∧ (s = .established ∨ b = .established)) ∧
    (returnEvidence.expected h s b = .negated ↔
      h = .established ∧ s = .negated ∧ b = .negated) := by
  cases h <;> cases s <;> cases b <;> decide

/-- 同样未补办时，两案材料的核定状态不同时，退车判断也不同。两个扣车案件分别核定。 -/
theorem traffic_distinct_release_evidence (docs proof : FactStatus) :
    returnDocuments.expected .established docs .negated ≠
      returnEvidence.expected .established proof .negated ↔ docs ≠ proof := by
  cases docs <;> cases proof <;> decide

/-- 两项输入各自包含安装事实和非法性。 -/
@[legal_model] def removeEquipment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 97 "1"
       "非法安装警报器、标志灯具的，由公安机关交通管理部门强制拆除，予以收缴，并处二百元以上二千元以下罚款。"
     methods := [.literal]
     conclusion := "任一种非法安装即触发公安机关交通管理部门强制拆除、收缴及并处罚款的共同条件。"
     scopeNote := "只核法定措施触发，不核安装许可或实际裁量。"
     externalFacts := ["分别核实非法安装警报器、非法安装标志灯具。"] },
   fun alarm light => alarm.or light⟩

theorem traffic_equipment_measures (a l : FactStatus) :
    (removeEquipment.expected a l = .established ↔ a = .established ∨ l = .established) ∧
    (removeEquipment.expected a l = .negated ↔ a = .negated ∧ l = .negated) := by
  cases a <;> cases l <;> decide

/-- 在第97条处罚事由成立时，单独核对拟罚款金额。 -/
@[legal_model] def equipmentFine : LegalModel (Nat → Prop) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 97 "1"
       "并处二百元以上二千元以下罚款。"
     methods := [.literal]
     conclusion := "以上、以下均含本数，二百元至二千元换算为整数分。"
     scopeNote := "只核金额，不据金额推定违法。"
     externalFacts := ["拟罚款分数。"] },
   fun fen => 20000 ≤ fen ∧ fen ≤ 200000⟩

theorem traffic_equipment_fine_bounds (f : Nat) :
    ¬ equipmentFine.expected f ↔ f < 20000 ∨ 200000 < f := by
  change ¬ (20000 ≤ f ∧ f ≤ 200000) ↔ _
  omega

/-- 先查原扣留事由，再查该事由是否持续。两个时点允许先未投保后补投。 -/
@[legal_model] def insuranceHold : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 98 "1"
       "机动车所有人、管理人未按照国家规定投保机动车第三者责任强制保险的，由公安机关交通管理部门扣留车辆至依照规定投保后，并处依照规定投保最低责任限额应缴纳的保险费的二倍罚款。"
     methods := [.literal]
     conclusion := "所有人或管理人原未依规投保，公安机关交通管理部门扣车。依规投保后该依据不再支持继续扣车。"
     scopeNote := "身份不明或不符时两项均待核。只查该项扣留依据，不计算罚款。"
     externalFacts := ["所有人、管理人身份，原未依规投保，复查时已依规投保。"] },
   fun owner manager uninsured insuredNow =>
     if owner.or manager = .established then (uninsured, uninsured.and insuredNow.not)
     else (.undetermined, .undetermined)⟩

theorem traffic_insurance_subject (o m u i : FactStatus) :
    insuranceHold.expected o m u i =
      if o = .established ∨ m = .established then (u, u.and i.not)
      else (.undetermined, .undetermined) := by
  cases o <;> cases m <;> rfl

theorem traffic_insurance_recheck (u i : FactStatus) :
    ((insuranceHold.expected .negated .established u i).2 = .established ↔
      u = .established ∧ i = .negated) ∧
    ((insuranceHold.expected .negated .established u i).2 = .negated ↔
      u = .negated ∨ i = .established) := by
  cases i <;> cases u <;> decide

/-- 针对行驶中的机动车核验收缴及强制报废的共同条件。 -/
@[legal_model] def scrapVehicle : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "1"
       "驾驶拼装的机动车或者已达到报废标准的机动车上道路行驶的，公安机关交通管理部门应当予以收缴，强制报废。"
     methods := [.literal]
     conclusion := "上路且拼装或已达报废标准，公安机关交通管理部门应收缴并强制报废。"
     scopeNote := "仅第一款驾驶情形，出售另查。"
     externalFacts := ["驾驶机动车上路、拼装、已达报废标准。"] },
   fun road assembled scrap => (assembled.or scrap).and road⟩

theorem traffic_scrapping_ground (r a s : FactStatus) :
    (scrapVehicle.expected r a s = .established ↔
      (a = .established ∨ s = .established) ∧ r = .established) ∧
    (scrapVehicle.expected r a s = .negated ↔
      (a = .negated ∧ s = .negated) ∨ r = .negated) := by
  cases r <;> cases a <;> cases s <;> decide

/-- 把车辆条件适用于待核当事人。 -/
@[legal_model] def driverSanctions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "2"
       "对驾驶前款所列机动车上道路行驶的驾驶人，处二百元以上二千元以下罚款，并吊销机动车驾驶证。"
     methods := [.literal, .systematic]
     supporting := [⟨scrapVehicle.reading.source, .relatedProvision, "前款所列车辆和上路事实决定本款驾驶人处罚的范围。"⟩]
     conclusion := "该次驾驶人满足前款条件时，罚款与吊销驾驶证并处。"
     scopeNote := "驾驶人身份不符或未核定时不对该人下结论。不判断证件现状和执行。"
     externalFacts := ["该人是否为该次驾驶人及前款三项事实。"] },
   fun driver road assembled scrap =>
     if driver = .established then scrapVehicle.expected road assembled scrap else .undetermined⟩

theorem traffic_driver_link (d r a s : FactStatus) :
    driverSanctions.expected d r a s =
      if d = .established then (a.or s).and r else .undetermined := by
  cases d <;> rfl

/-- 单独检验罚款数额，主体和其他处罚不改变这一数值判断。 -/
@[legal_model] def spotAmount : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 107 "1"
       "二百元以下罚款"
     methods := [.literal]
     conclusion := "以下包括二百元本数。"
     scopeNote := "只查金额，不能推断适用程序。"
     assumptions := ["零值不能表示有效罚款，按未核定处理。"]
     externalFacts := ["拟罚款分数。"] },
   fun amount =>
     match amount with
     | none | some 0 => .undetermined
     | some (n + 1) => if n + 1 ≤ 20000 then .established else .negated⟩

theorem traffic_spot_amount_domain (f : Option Nat) :
    spotAmount.expected f = .undetermined ↔ f = none ∨ f = some 0 := by
  cases f with
  | none => decide
  | some n =>
    cases n with
    | zero => decide
    | succ n =>
      change (if n + 1 ≤ 20000 then FactStatus.established else .negated) = _ ↔ _
      split <;> simp

/-- 只核交通警察对道路交通违法行为人单处罚款的当场决定条件。 -/
@[legal_model] def spotFine : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 107 "1"
       "对道路交通违法行为人予以警告、二百元以下罚款，交通警察可以当场作出行政处罚决定，并出具行政处罚决定书。"
     methods := [.literal]
     conclusion := "二百元以下含本数，符合金额条件时本款允许当场决定并出具决定书。"
     scopeNote := "主体组合或单处罚款场景不成立时待核。零值不是有效拟罚款，缺金额也待核。警告及其他程序要求另查。"
     externalFacts := ["交通警察和违法行为人身份组合、是否单处罚款、拟罚款分数。"] },
   fun parties fineOnly amount =>
     if parties.and fineOnly = .established then
       spotAmount.expected amount
     else .undetermined⟩

theorem traffic_spot_scope (p k : FactStatus) (f : Option Nat)
    (h : p ≠ .established ∨ k ≠ .established) :
    spotFine.expected p k f = .undetermined := by
  cases p <;> cases k <;> first | rfl | simp at h

theorem traffic_spot_missing (p k : FactStatus) :
    spotFine.expected p k none = .undetermined ∧
    spotFine.expected p k (some 0) = .undetermined := by
  cases p <;> cases k <;> decide

theorem traffic_spot_positive (n : Nat) :
    spotFine.expected .established .established (some (n + 1)) =
      if n < 20000 then .established else .negated := by
  change (if n + 1 ≤ 20000 then FactStatus.established else .negated) = _
  split <;> split <;> first | rfl | omega

/-- 在单处罚款的程序筛查中，两项金额条件只有一个公共点。 -/
theorem traffic_equipment_spot_intersection (f : Nat) :
    (equipmentFine.expected f ∧
      spotFine.expected .established .established (some f) = .established) ↔
      f = 20000 := by
  cases f with
  | zero =>
    rw [(traffic_spot_missing _ _).2]
    simp
  | succ n =>
    rw [traffic_spot_positive]
    change (20000 ≤ n + 1 ∧ n + 1 ≤ 200000) ∧ _ ↔ _
    split <;> simp <;> omega

example : spotFine.expected .established .established (some 19999) = .established ∧
    spotFine.expected .established .established (some 20000) = .established ∧
    spotFine.expected .established .established (some 20001) = .negated := by decide

-- 按条款顺序固定主引与全部辅引位置。
example :
    [((holdNotice.reading.source.provision.article, holdNotice.reading.source.provision.paragraph),
      holdNotice.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((returnDocuments.reading.source.provision.article, returnDocuments.reading.source.provision.paragraph),
      returnDocuments.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((returnEvidence.reading.source.provision.article, returnEvidence.reading.source.provision.paragraph),
      returnEvidence.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((removeEquipment.reading.source.provision.article, removeEquipment.reading.source.provision.paragraph),
      removeEquipment.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((equipmentFine.reading.source.provision.article, equipmentFine.reading.source.provision.paragraph),
      equipmentFine.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((insuranceHold.reading.source.provision.article, insuranceHold.reading.source.provision.paragraph),
      insuranceHold.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((scrapVehicle.reading.source.provision.article, scrapVehicle.reading.source.provision.paragraph),
      scrapVehicle.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((driverSanctions.reading.source.provision.article, driverSanctions.reading.source.provision.paragraph),
      driverSanctions.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((spotAmount.reading.source.provision.article, spotAmount.reading.source.provision.paragraph),
      spotAmount.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph))),
     ((spotFine.reading.source.provision.article, spotFine.reading.source.provision.paragraph),
      spotFine.reading.supporting.map (fun b => (b.source.provision.article, b.source.provision.paragraph)))] =
      [((95, "1"), []),
       ((95, "1"), []),
       ((96, "4"), []),
       ((97, "1"), []),
       ((97, "1"), []),
       ((98, "1"), []),
       ((100, "1"), []),
       ((100, "2"), [ (100, "1") ]),
       ((107, "1"), []),
       ((107, "1"), [])] := rfl

@[legal_model] def loadHold :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 92 "3"
        "有前两款行为的，由公安机关交通管理部门扣留机动车至违法状态消除。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 92 "1"
        "公路客运车辆载客超过额定乘员的，处二百元以上五百元以下罚款；超过额定乘员百分之二十或者违反规定载货的，处五百元以上二千元以下罚款。", .relatedProvision, "公路客运车辆行为。"⟩,
       ⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 92 "2"
        "货运机动车超过核定载质量的，处二百元以上五百元以下罚款；超过核定载质量百分之三十或者违反规定载客的，处五百元以上二千元以下罚款。", .relatedProvision, "货运机动车行为。"⟩]
     conclusion := "两款行为任一成立即有扣留依据，违法状态消除时该依据终止。"
     scopeNote := "按同一车次核定两款行为，消除指所涉违法状态全部消除。"
     externalFacts := ["客运超员或违规载货、货运超载或违规载客是否发生，至核查时是否已消除。"] },
    fun passenger freight cleared => (passenger.or freight).and cleared.not⟩

theorem load_hold_until_clearance (p f c : FactStatus) :
    (loadHold.expected p f c = .established ↔
      (p = .established ∨ f = .established) ∧ c = .negated) ∧
    (loadHold.expected p f c = .negated ↔
      (p = .negated ∧ f = .negated) ∨ c = .established) := by
  cases p <;> cases f <;> cases c <;> decide

example :
    loadHold.expected .established .negated .negated = .established ∧
    loadHold.expected .established .negated .undetermined = .undetermined ∧
    loadHold.expected .established .negated .established = .negated ∧
    loadHold.expected .negated .established .negated = .established := by decide

-- 未确认本条实际扣车时不评价退还。两种材料分别核实。
example :
    returnDocuments.expected .negated .established .negated = .undetermined ∧
    returnEvidence.expected .undetermined .negated .negated = .undetermined ∧
    returnDocuments.expected .established .established .negated = .established ∧
    returnEvidence.expected .established .undetermined .negated = .undetermined := by decide

@[legal_model, legal_non_action] inductive Device where
  | siren
  | signalLamp
  deriving DecidableEq, Repr

@[legal_model] def devices :
    LegalModel (List Device) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 97 "1"
        "警报器、标志灯具"
     methods := [.literal]
     conclusion := "按设备分别审查非法安装。"
     scopeNote := "只取拆除对象。"
     externalFacts := ["设备种类由外部核实。"] },
    [.siren, .signalLamp]⟩

@[legal_model] def deviceTerms : LegalModel.EnumerationMapping devices :=
  { entries := [("警报器", [.siren]), ("标志灯具", [.signalLamp])] }

@[legal_model] def removeDevice :
    LegalModel (Device → (Device → FactStatus) → (Device → FactStatus) → FactStatus) :=
  ⟨{ source := removeEquipment.reading.source
     methods := [.literal]
     conclusion := "非法安装哪种设备就强制拆除并收缴该设备。"
     scopeNote := "逐类核查。已安装而是否允许安装待核时，拆除依据未定。"
     externalFacts := ["各类设备是否实际安装，以及该车安装该类设备是否合法。"] },
    fun kind installed lawful => (installed kind).and (lawful kind).not⟩

/-- 每类设备只看本类安装事实和法律评价，另一类取任意值。 -/
theorem traffic_device_independence (k : Device) (i l : Device → FactStatus) :
    (removeDevice.expected k i l = .established ↔
      i k = .established ∧ l k = .negated) ∧
    (removeDevice.expected k i l = .negated ↔
      i k = .negated ∨ l k = .established) := by
  change ((i k).and (l k).not = .established ↔ _) ∧ ((i k).and (l k).not = .negated ↔ _)
  cases i k <;> cases l k <;> decide

example :
    let installed : Device → FactStatus := fun _ => .established
    let lawful : Device → FactStatus := fun | .siren => .negated | .signalLamp => .undetermined
    devices.expected.map (fun k => removeDevice.expected k installed lawful) =
      [.established, .undetermined] ∧
    removeEquipment.expected (removeDevice.expected .siren installed lawful)
      (removeDevice.expected .signalLamp installed lawful) = .established := by
  constructor <;> rfl

@[legal_model] def saleScrap :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "3"
        "出售已达到报废标准的机动车的，没收违法所得，处销售金额等额的罚款，对该机动车依照本条第一款的规定处理。"
     methods := [.literal, .systematic]
     supporting := [⟨scrapVehicle.reading.source, .relatedProvision, "收缴和强制报废。"⟩]
     conclusion := "出售已达报废标准的车辆也须收缴、强制报废，无须另证上路。"
     scopeNote := "按转引第一款处置方式的读法建模，转引范围待法学复核，不把拼装单独作为第三款条件。"
     externalFacts := ["是否出售、出售时是否已达报废标准。"] },
    fun sold expired => sold.and expired⟩

theorem traffic_sale_scrap_grounds (s e : FactStatus) :
    (saleScrap.expected s e = .established ↔ s = .established ∧ e = .established) ∧
    (saleScrap.expected s e = .negated ↔ s = .negated ∨ e = .negated) := by
  cases s <;> cases e <;> decide

theorem traffic_sale_without_road_use (a : FactStatus) :
    scrapVehicle.expected .negated a .established = .negated ∧
    saleScrap.expected .established .established = .established := by
  cases a <;> decide

example :
    saleScrap.expected .established .undetermined = .undetermined ∧
    saleScrap.expected .established .negated = .negated ∧
    scrapVehicle.expected .established .established .negated = .established := by decide

/-- 金额独立核定。只有主体与单处罚款场景都成立，才能采用金额结论。 -/
theorem traffic_spot_complete (p k : FactStatus) (f : Option Nat) :
    let result : FactStatus := match f with
      | none | some 0 => .undetermined
      | some (n + 1) => if n < 20000 then .established else .negated
    spotAmount.expected f = result ∧
    spotFine.expected p k f =
      if p = .established ∧ k = .established then result else .undetermined := by
  intro result
  have amount : spotAmount.expected f = result := by
    cases f with
    | none => rfl
    | some n =>
      cases n with
      | zero => rfl
      | succ n => exact traffic_spot_positive n
  refine ⟨amount, ?_⟩
  rw [← amount]
  change (if p.and k = .established then spotAmount.expected f else .undetermined) = _
  simp only [FactStatus.and_eq_established_iff]

-- 已补投时，已核实主体的两项结果不同。主体待核时不能径行判否。
example (o m : FactStatus) :
    insuranceHold.expected o m .established .established =
      if o = .established ∨ m = .established then (.established, .negated)
      else (.undetermined, .undetermined) := by
  change (if o.or m = .established then (FactStatus.established, FactStatus.negated)
    else (.undetermined, .undetermined)) = _
  simp only [FactStatus.or_eq_established_iff]

example :
    [loadHold.reading, devices.reading, removeDevice.reading, saleScrap.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph,
        r.supporting.map (fun x => (x.source.provision.article, x.source.provision.paragraph)))) =
    [(92, "3", [(92, "1"), (92, "2")]), (97, "1", []),
     (97, "1", []), (100, "3", [(100, "1")])] := rfl

end CnLaw.Semantics.RoadTraffic.VehicleMeasures
