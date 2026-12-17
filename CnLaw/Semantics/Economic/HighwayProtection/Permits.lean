import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国公路法》路政管理的同意、禁限与权限
2017-11-05 施行文本，第44、45、47、48、50、56、57条。第8条第4款仅作转引。
https://jtj.wuhan.gov.cn/bsfw/yjscjzt/djys/zcjj/202508/t20250819_2635037.shtml
《公路安全保护条例》（2011-07-01）第17、35条作对照。
https://xxgk.mot.gov.cn/jigou/fgs/202006/t20200623_3307992.html

逐项查同一工程或车辆。事实未核、证据矛盾均用未定。各输出只答所列问题，
不从单一条件推出合法通行、免责或处罚。距离精确到厘米，不对测量值取整。
-/

namespace CnLaw.Semantics.HighwayProtection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证条件，供各款证明化简"]
private theorem orYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def works : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 44, "2"⟩
  quotation := "因修建铁路、机场、电站、通信设施、水利工程和进行其他建设工程需要占用、挖掘公路或者使公路改线的，建设单位应当事先征得有关交通主管部门的同意；影响交通安全的，还须征得有关公安机关的同意。占用、挖掘公路或者使公路改线的，建设单位应当按照不低于该段公路原有的技术标准予以修复、改建或者给予相应的经济补偿。"

@[legal_model, legal_non_action] inductive Project where
  | rail | airport | power | communications | water | other
  deriving DecidableEq, Repr

@[legal_model] def projectList : LegalModel (List Project) :=
  ⟨{ source := works
     methods := [.literal]
     conclusion := "其他建设工程仍须有工程需要。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.rail, .airport, .power, .communications, .water, .other]⟩

@[legal_model] def projectListTerms : LegalModel.EnumerationMapping projectList :=
  { entries := [("铁路", [.rail]),
                ("机场", [.airport]),
                ("电站", [.power]),
                ("通信设施", [.communications]),
                ("水利工程", [.water]),
                ("其他建设工程", [.other])] }

@[legal_model, legal_action] inductive Interference where
  | occupy | dig | divert
  deriving DecidableEq, Repr

@[legal_model] def interferenceList : LegalModel (List Interference) :=
  ⟨{ source := works
     methods := [.literal]
     conclusion := "改线也触发同意程序。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.occupy, .dig, .divert]⟩

@[legal_model] def interferenceListTerms : LegalModel.EnumerationMapping interferenceList :=
  { entries := [("占用", [.occupy]),
                ("挖掘", [.dig]),
                ("使公路改线", [.divert])] }

@[legal_model] def interferenceListActions : LegalModel (Interference → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := works
     methods := [.literal]
     conclusion := "各项均为实施作业，具体方式保留在本条动作类型中。"
     scopeNote := "不由共同动作推出禁止范围。" },
   fun _ => [.conduct]⟩

/-- 先核交通同意，再看有无附加公安同意义务。 -/
@[legal_model] def consents (transport safety police : FactStatus) : FactStatus :=
  transport.and (safety.not.or police)

@[legal_model] def worksConsent :
    LegalModel ((Project → FactStatus) → (Interference → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := works
     methods := [.literal]
     conclusion := "建设单位因工程需要实施任一列明行为，影响交通安全时须同时取得两方同意。"
     scopeNote := "只核第二款同意手续，非适格场景不判合规。"
     externalFacts := ["同一工程类别、行为必要性、建设单位身份、事先交通同意、交通安全影响及公安同意。"] },
   fun project need builder transport safety police =>
     let covered := builder.and
       ((projectList.expected.map project).foldr FactStatus.or .negated |>.and
        ((interferenceList.expected.map need).foldr FactStatus.or .negated))
     if covered = .established then consents transport safety police else .undetermined⟩

theorem excavation_consent (p : Project → FactStatus) (h : p .other = .established)
    (n : Interference → FactStatus) (hn : n .dig = .established) (t s a : FactStatus) :
    worksConsent.expected p n .established t s a = .established ↔
      t = .established ∧ (s = .negated ∨ a = .established) := by
  have hp : (projectList.expected.map p).foldr FactStatus.or .negated = .established := by
    simp [projectList, orYes, h]
  have hd : (interferenceList.expected.map n).foldr FactStatus.or .negated = .established := by
    simp [interferenceList, orYes, hn]
  simp only [worksConsent, hp, hd]
  cases s <;> cases t <;> cases a <;> decide

example : worksConsent.expected (fun x => .ofBool (decide (x = .rail)))
    (fun x => .ofBool (decide (x = .occupy))) .established .established
    .established .negated = .negated := by decide

theorem wrong_builder (p n t s a) :
    worksConsent.expected p n .negated t s a = .undetermined := by rfl

@[legal_source] def facilities : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 45, "1"⟩
  quotation := "跨越、穿越公路修建桥梁、渡槽或者架设、埋设管线等设施的，以及在公路用地范围内架设、埋设管线、电缆等设施的，应当事先经有关交通主管部门同意，影响交通安全的，还须征得有关公安机关的同意；所修建、架设或者埋设的设施应当符合公路工程技术标准的要求。对公路造成损坏的，应当按照损坏程度给予补偿。"

@[legal_model, legal_action] inductive Installation where
  | cross | land
  deriving DecidableEq, Repr

@[legal_model] def installationList : LegalModel (List Installation) :=
  ⟨{ source := facilities
     methods := [.literal]
     conclusion := "两种作业各自保留地点、行为和对象的组合。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.cross, .land]⟩

@[legal_model] def installationListTerms : LegalModel.EnumerationMapping installationList :=
  { entries := [("跨越、穿越公路修建桥梁、渡槽或者架设、埋设管线等设施", [.cross]),
                ("在公路用地范围内架设、埋设管线、电缆等设施", [.land])] }

@[legal_model] def installationListActions : LegalModel (Installation → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := facilities
     methods := [.literal]
     conclusion := "各项均为实施作业，具体方式保留在本条动作类型中。"
     scopeNote := "不由共同动作推出禁止范围。" },
   fun _ => [.conduct]⟩

@[legal_model] def facilityCheck :
    LegalModel ((Installation → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := facilities
     methods := [.literal]
     conclusion := "跨穿公路和公路用地内两类工程任一成立，均须核同意及设施技术标准。"
     scopeNote := "只核前述要求，损坏补偿另计。"
     externalFacts := ["两类工程分别核实，等设施须另核归类。交通事先同意、安全影响、公安同意和工程标准。"] },
   fun work transport safety police standard =>
     if (work .cross).or (work .land) = .established then
       (consents transport safety police).and standard
     else .undetermined⟩

theorem facilities_safety (w : Installation → FactStatus) (t p q : FactStatus) :
    facilityCheck.expected w t .established p q = .established ↔
      (w .cross = .established ∨ w .land = .established) ∧
      (t = .established ∧ p = .established) ∧ q = .established := by
  by_cases h : (w .cross).or (w .land) = .established <;> simp [facilityCheck, h, ← orYes]
  cases t <;> cases p <;> cases q <;> decide

example : facilityCheck.expected (fun x => .ofBool (decide (x = .land))) .established
    .undetermined .negated .established = .undetermined := by decide

@[legal_source] def danger : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 47, "1"⟩
  quotation := "在大中型公路桥梁和渡口周围二百米、公路隧道上方和洞口外一百米范围内，以及在公路两侧一定距离内，不得挖砂、采石、取土、倾倒废弃物，不得进行爆破作业及其他危及公路、公路桥梁、公路隧道、公路渡口安全的活动。"

@[legal_source] def roadside : LawSource.SourceText where
  provision := ⟨.pending "moj-320" "公路安全保护条例", "2011-07-01", 17, "1.1"⟩
  quotation := "（一）国道、省道、县道的公路用地外缘起向外100米，乡道的公路用地外缘起向外50米；"

@[legal_model, legal_non_action] inductive Site where
  | bridge | ferry | portal
  deriving DecidableEq, Repr

@[legal_model] def siteList : LegalModel (List Site) :=
  ⟨{ source := danger
     methods := [.literal]
     conclusion := "桥与渡口取周围距离，洞口只取外侧。上方单独核定。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.bridge, .ferry, .portal]⟩

@[legal_model] def siteListTerms : LegalModel.EnumerationMapping siteList :=
  { entries := [("大中型公路桥梁", [.bridge]),
                ("渡口", [.ferry]),
                ("洞口外", [.portal])] }

@[legal_model, legal_non_action] inductive Road where
  | national | provincial | county | township
  deriving DecidableEq, Repr

@[legal_model] def roadList : LegalModel (List Road) :=
  ⟨{ source := roadside
     methods := [.literal]
     conclusion := "仅按本项所列道路从用地外缘起算。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.national, .provincial, .county, .township]⟩

@[legal_model] def roadListTerms : LegalModel.EnumerationMapping roadList :=
  { entries := [("国道", [.national]),
                ("省道", [.provincial]),
                ("县道", [.county]),
                ("乡道", [.township])] }

@[legal_model] def nearby : LegalModel (Site → Option Nat → FactStatus) :=
  ⟨{ source := danger
     methods := [.literal]
     conclusion := "范围内按包含本数理解，桥渡二百米，洞口外一百米。"
     scopeNote := "仅核已定位的距离分支。隧道上方不从洞口距离推断。" },
   fun site distance => match distance with
   | none => .undetermined
   | some cm => .ofBool (decide (cm ≤ match site with
       | .bridge | .ferry => 20000
       | .portal => 10000))⟩

@[legal_model] def beside : LegalModel (Road → Option Nat → FactStatus) :=
  ⟨{ source := roadside
     methods := [.literal]
     conclusion := "条例就列明活动具体划定两侧范围，乡道五十米，另三类一百米，均含端点。"
     scopeNote := "不把条例距离推广到未核适用的活动或建筑控制区。" },
   fun road distance => match distance with
   | none => .undetermined
   | some cm => .ofBool (decide (cm ≤ if road = .township then 5000 else 10000))⟩

/-- 每一距离分支从端点后第一厘米起为否。 -/
theorem distance_bounds (d : Nat) :
    (nearby.expected .bridge (some d) = .negated ↔ 20001 ≤ d) ∧
    (nearby.expected .ferry (some d) = .negated ↔ 20001 ≤ d) ∧
    (nearby.expected .portal (some d) = .negated ↔ 10001 ≤ d) ∧
    (beside.expected .township (some d) = .negated ↔ 5001 ≤ d) ∧
    (∀ r, r ≠ .township → (beside.expected r (some d) = .negated ↔ 10001 ≤ d)) := by
  have bound (b : Nat) : FactStatus.ofBool (decide (d ≤ b)) = .negated ↔ b + 1 ≤ d := by
    by_cases h : d ≤ b <;> simp [h, FactStatus.ofBool] <;> omega
  simp only [nearby, beside, bound]
  refine ⟨trivial, trivial, trivial, ?_, ?_⟩
  · simp
  intro r hr
  simp [hr]

/-- 含端点及其内侧全部距离。 -/
theorem distance_inside (d : Nat) :
    (nearby.expected .bridge (some d) = .established ↔ d ≤ 20000) ∧
    (nearby.expected .ferry (some d) = .established ↔ d ≤ 20000) ∧
    (nearby.expected .portal (some d) = .established ↔ d ≤ 10000) ∧
    (beside.expected .township (some d) = .established ↔ d ≤ 5000) ∧
    (∀ r, r ≠ .township → (beside.expected r (some d) = .established ↔ d ≤ 10000)) := by
  have bound (b : Nat) : FactStatus.ofBool (decide (d ≤ b)) = .established ↔ d ≤ b := by
    by_cases h : d ≤ b <;> simp [h, FactStatus.ofBool]
  simp [nearby, beside, bound]
  intro r hr
  simp [hr]

theorem unknown_distance (s r) :
    nearby.expected s none = .undetermined ∧ beside.expected r none = .undetermined := by
  exact ⟨rfl, rfl⟩

@[legal_model, legal_action] inductive Operation where
  | sand | quarry | soil | dump | blast
  deriving DecidableEq, Repr

@[legal_model] def operationList : LegalModel (List Operation) :=
  ⟨{ source := danger
     methods := [.literal]
     conclusion := "列明作业直接受限，其他活动须另证危及安全。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.sand, .quarry, .soil, .dump, .blast]⟩

@[legal_model] def operationListTerms : LegalModel.EnumerationMapping operationList :=
  { entries := [("挖砂", [.sand]),
                ("采石", [.quarry]),
                ("取土", [.soil]),
                ("倾倒废弃物", [.dump]),
                ("爆破作业", [.blast])] }

@[legal_model] def operationListActions : LegalModel (Operation → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := danger
     methods := [.literal]
     conclusion := "各项均为实施作业，具体方式保留在本条动作类型中。"
     scopeNote := "不由共同动作推出禁止范围。" },
   fun _ => [.conduct]⟩

@[legal_model] def prohibition :
    LegalModel (FactStatus → FactStatus → FactStatus → (Operation → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := danger
     methods := [.literal]
     conclusion := "任一区域命中且有明列作业或其他危及安全的活动，触发第一款。"
     scopeNote := "仅核一般禁令，第二款工程另核。"
     externalFacts := ["桥渡和洞口距离判断的析取、隧道上方范围认定、适用的两侧范围、作业事实与其他危险活动。"] },
   fun measured above side acts otherDanger =>
     ((measured.or above).or side).and
       (((operationList.expected.map acts).foldr FactStatus.or .negated).or otherDanger)⟩

theorem blasting_zone (m a s other : FactStatus) (ops : Operation → FactStatus)
    (h : ops .blast = .established) :
    prohibition.expected m a s ops other = .established ↔
      (m = .established ∨ a = .established) ∨ s = .established := by
  simp [prohibition, operationList, FactStatus.and_eq_established_iff, orYes, h]

@[legal_source] def emergency : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 47, "2"⟩
  quotation := "在前款范围内因抢险、防汛需要修筑堤坝、压缩或者拓宽河床的，应当事先报经省、自治区、直辖市人民政府交通主管部门会同水行政主管部门批准，并采取有效的保护有关的公路、公路桥梁、公路隧道、公路渡口安全的措施。"

@[legal_source] def basin : LawSource.SourceText where
  provision := ⟨.pending "moj-320" "公路安全保护条例", "2011-07-01", 17, "2"⟩
  quotation := "在前款规定的范围内，因抢险、防汛需要修筑堤坝、压缩或者拓宽河床的，应当经省、自治区、直辖市人民政府交通运输主管部门会同水行政主管部门或者流域管理机构批准，并采取安全防护措施方可进行。"

@[legal_model, legal_action] inductive RiverWork where
  | dam | narrow | widen
  deriving DecidableEq, Repr

@[legal_model] def riverWorkList : LegalModel (List RiverWork) :=
  ⟨{ source := emergency
     methods := [.literal]
     conclusion := "压缩与拓宽共用河床这一对象。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.dam, .narrow, .widen]⟩

@[legal_model] def riverWorkListTerms : LegalModel.EnumerationMapping riverWorkList :=
  { entries := [("修筑堤坝", [.dam]),
                ("压缩", [.narrow]),
                ("拓宽河床", [.widen])] }

@[legal_model] def riverWorkListActions : LegalModel (RiverWork → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := emergency
     methods := [.literal]
     conclusion := "各项均为实施作业，具体方式保留在本条动作类型中。"
     scopeNote := "不由共同动作推出禁止范围。" },
   fun _ => [.conduct]⟩

@[legal_model] def riverChecks :
    LegalModel (FactStatus → FactStatus → FactStatus → (RiverWork → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := emergency
     methods := [.literal, .systematic]
     conclusion := "共同适用场景下分别查法律与条例的事先会同批准和防护。条例另列流域管理机构。"
     scopeNote := "两项为各自手续和防护条件，不裁定机关职权等同或规范优先。"
     supporting := [⟨danger, .relatedProvision, "第一款区域。"⟩,
       ⟨basin, .companionNorm, "条例第17条第二款另列会同主体。"⟩]
     externalFacts := ["两规范共同适用的区域、抢险或防汛需要、对应工程。同一事先批准中的省级交通主管部门、水行政主管部门、流域管理机构参与及有效安全保护措施。"] },
   fun zone rescue flood work province water agency protection =>
     let trigger := (zone.and (rescue.or flood)).and
       ((riverWorkList.expected.map work).foldr FactStatus.or .negated)
     if trigger = .established then
       ((province.and water).and protection, (province.and (water.or agency)).and protection)
     else (.undetermined, .undetermined)⟩

/-- 在防汛筑堤中，精确刻画法律所列会同条件欠缺而条例所列条件齐备的情形。 -/
theorem joint_approval (p w b m : FactStatus) :
    riverChecks.expected .established .negated .established
      (fun x => .ofBool (decide (x = .dam))) p w b m = (.negated, .established) ↔
      p = .established ∧ w = .negated ∧ b = .established ∧ m = .established := by
  cases p <;> cases w <;> cases b <;> cases m <;> decide

theorem no_protection (p w b : FactStatus) :
    riverChecks.expected .established .established .negated
      (fun x => .ofBool (decide (x = .widen))) p w b .negated = (.negated, .negated) := by
  cases p <;> cases w <;> cases b <;> decide

@[legal_source] def machines : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 48, "1"⟩
  quotation := "铁轮车、履带车和其他可能损害公路路面的机具，不得在公路上行驶。"

@[legal_source] def exception : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 48, "2"⟩
  quotation := "农业机械因当地田间作业需要在公路上短距离行驶或者军用车辆执行任务需要在公路上行驶的，可以不受前款限制，但是应当采取安全保护措施。对公路造成损坏的，应当按照损坏程度给予补偿。"

@[legal_model, legal_non_action] inductive Machine where
  | iron | tracked | other
  deriving DecidableEq, Repr

@[legal_model] def machineList : LegalModel (List Machine) :=
  ⟨{ source := machines
     methods := [.literal]
     conclusion := "其他机具须另核路面损害可能性。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.iron, .tracked, .other]⟩

@[legal_model] def machineListTerms : LegalModel.EnumerationMapping machineList :=
  { entries := [("铁轮车", [.iron]),
                ("履带车", [.tracked]),
                ("其他可能损害公路路面的机具", [.other])] }

@[legal_model, legal_non_action] inductive Vehicle where
  | farm | military
  deriving DecidableEq, Repr

@[legal_model] def vehicleList : LegalModel (List Vehicle) :=
  ⟨{ source := exception
     methods := [.literal]
     conclusion := "农机须当地田间作业需要并短距离，军车须执行任务需要。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.farm, .military]⟩

@[legal_model] def vehicleListTerms : LegalModel.EnumerationMapping vehicleList :=
  { entries := [("农业机械", [.farm]),
                ("军用车辆", [.military])] }

@[legal_model] def vehicleCheck :
    LegalModel ((Machine → FactStatus) → (Vehicle → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := exception
     methods := [.literal, .systematic]
     conclusion := "依次给出第一款对象命中、第二款例外事由、例外事由成立但欠缺安全保护措施。"
     scopeNote := "限公路行驶。不从例外事由推出措施已落实或损害补偿消灭。"
     supporting := [⟨machines, .relatedProvision, "第一款禁行对象。"⟩]
     externalFacts := ["机具、车辆归类及当地田间作业需要、短距离、任务需要、安全保护措施。"] },
   fun kind vehicle localNeed short mission safe =>
     let ground := (((vehicle .farm).and localNeed).and short).or ((vehicle .military).and mission)
     ((machineList.expected.map kind).foldr FactStatus.or .negated, ground, ground.and safe.not)⟩

theorem vehicle_grounds (k v l s m a) :
    (vehicleCheck.expected k v l s m a).2.1 = .established ↔
      ((v .farm = .established ∧ l = .established) ∧ s = .established) ∨
      (v .military = .established ∧ m = .established) := by
  simp only [vehicleCheck, orYes, FactStatus.and_eq_established_iff]

theorem precautions_remain (k v l s m a)
    (h : (vehicleCheck.expected k v l s m a).2.1 = .established) :
    (vehicleCheck.expected k v l s m a).2.2 = a.not := by
  change ((vehicleCheck.expected k v l s m a).2.1).and a.not = _
  rw [h]
  cases a <;> rfl

example : vehicleCheck.expected (fun x => .ofBool (decide (x = .tracked)))
    (fun x => .ofBool (decide (x = .farm))) .established .negated .negated .established =
    (.established, .negated, .negated) := by decide

@[legal_source] def limits : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 50, "1"⟩
  quotation := "超过公路、公路桥梁、公路隧道或者汽车渡船的限载、限高、限宽、限长标准的车辆，不得在有限定标准的公路、公路桥梁上或者公路隧道内行驶，不得使用汽车渡船。超过公路或者公路桥梁限载标准确需行驶的，必须经县级以上地方人民政府交通主管部门批准，并按要求采取有效的防护措施；运载不可解体的超限物品的，应当按照指定的时间、路线、时速行驶，并悬挂明显标志。"

@[legal_source] def application : LawSource.SourceText where
  provision := ⟨.pending "moj-320" "公路安全保护条例", "2011-07-01", 35, "1"⟩
  quotation := "车辆载运不可解体物品，车货总体的外廓尺寸或者总质量超过公路、公路桥梁、公路隧道的限载、限高、限宽、限长标准，确需在公路、公路桥梁、公路隧道行驶的，从事运输的单位和个人应当向公路管理机构申请公路超限运输许可。"

@[legal_model, legal_non_action] inductive Facility where
  | road | bridge | tunnel | ferry
  deriving DecidableEq, Repr

@[legal_model] def facilityList : LegalModel (List Facility) :=
  ⟨{ source := limits
     methods := [.literal]
     conclusion := "按同一设施适用的标准逐项比较。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.road, .bridge, .tunnel, .ferry]⟩

@[legal_model] def facilityListTerms : LegalModel.EnumerationMapping facilityList :=
  { entries := [("公路", [.road]),
                ("公路桥梁", [.bridge]),
                ("公路隧道", [.tunnel]),
                ("汽车渡船", [.ferry])] }

@[legal_model, legal_non_action] inductive Limit where
  | load | height | width | length
  deriving DecidableEq, Repr

@[legal_model] def limitList : LegalModel (List Limit) :=
  ⟨{ source := limits
     methods := [.literal]
     conclusion := "四项独立，任何一项超过即命中一般禁令。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.load, .height, .width, .length]⟩

@[legal_model] def limitListTerms : LegalModel.EnumerationMapping limitList :=
  { entries := [("限载", [.load]),
                ("限高", [.height]),
                ("限宽", [.width]),
                ("限长", [.length])] }

@[legal_model] def excess : LegalModel (Option Int → FactStatus) :=
  ⟨{ source := limits
     methods := [.literal]
     conclusion := "以实测减适用标准的精确差值判断，等于不算超过。"
     scopeNote := "质量用克，尺寸用毫米。未核定差值不当作零。" },
   fun delta => match delta with
   | none => .undetermined
   | some d => .ofBool (decide (0 < d))⟩

@[legal_model] def routes :
    LegalModel (Facility → (Limit → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := limits
     methods := [.literal, .systematic]
     conclusion := "依次判断一般禁令、道路或桥梁超载确需行驶的审批条件触发、条例的申请义务。"
     scopeNote := "按单一设施判断。超载兼超尺寸仍触发超载审批，不推定其覆盖尺寸。渡船不在条例第35条申请范围内。"
     supporting := [⟨application, .companionNorm, "车货总体外廓尺寸或总质量超限的申请条件。"⟩]
     externalFacts := ["各项超限事实、确需行驶、载运不可解体物品。已确认无该项限制才可直接填否。"] },
   fun site over need indivisible =>
     let anyLimit := (limitList.expected.map over).foldr FactStatus.or .negated
     let loadCase := match site with
       | .road | .bridge => (over .load).and need
       | .tunnel | .ferry => .negated
     let applyCase := match site with
       | .ferry => .negated
       | _ => (anyLimit.and need).and indivisible
     (anyLimit, loadCase, applyCase)⟩

@[legal_model] def carriage :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := limits
     methods := [.literal]
     conclusion := "运载不可解体的超限物品须遵守指定时间、路线、时速并悬挂明显标志。"
     scopeNote := "仅核行驶要求，不能反推许可。"
     externalFacts := ["是否运载不可解体的超限物品及各项履行情况。"] },
   fun carrying time route speed sign =>
     if carrying = .established then FactStatus.all [time, route, speed, sign]
     else .undetermined⟩

theorem travel_conditions (t r v s) :
    carriage.expected .established t r v s = .established ↔
      t = .established ∧ r = .established ∧ v = .established ∧ s = .established := by
  simp [carriage, FactStatus.all_eq_established_iff]

@[legal_model] def loadSafeguards : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := limits
     methods := [.literal]
     conclusion := "公路或桥梁超载确需行驶时，批准与按要求有效防护缺一不可。"
     scopeNote := "首项使用超载审批触发判断，未触发时不作履行判断。"
     externalFacts := ["县级以上地方人民政府交通主管部门依法批准，防护有效且符合要求。"] },
   fun triggered approved effective asRequired =>
     if triggered = .established then approved.and (effective.and asRequired)
     else .undetermined⟩

theorem strict_excess (d : Int) :
    (excess.expected (some d) = .established ↔ 1 ≤ d) ∧
    (excess.expected (some d) = .negated ↔ d ≤ 0) := by
  by_cases h : 0 < d <;> simp [excess, h, FactStatus.ofBool] <;> omega

theorem unknown_limit (f n i) :
    (routes.expected f (fun _ => excess.expected none) n i).1 = .undetermined := by rfl

/-- 逐一遍历三项尺寸及四种设施，区分超限、超载审批和条例申请。 -/
theorem dimensions_only (f : Facility) (k : Limit) (h : k ≠ .load) :
    routes.expected f (fun x => .ofBool (decide (x = k))) .established .established =
      (.established, .negated, if f = .ferry then .negated else .established) := by
  cases f <;> cases k <;> first | contradiction | decide

-- 混合超限同时触发两条路径，不能据任一触发直接推断准行。
example : routes.expected .road (fun x => .ofBool (decide (x = .load ∨ x = .height)))
    .established .established = (.established, .established, .established) := by decide

theorem load_trigger (o n i) :
    (routes.expected .bridge o n i).2.1 = .established ↔
      o .load = .established ∧ n = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem approval_alone (p e r : FactStatus) :
    loadSafeguards.expected .established p e r = .established ↔
      p = .established ∧ e = .established ∧ r = .established := by
  simp [loadSafeguards, FactStatus.and_eq_established_iff]

@[legal_source] def control : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 56, "1"⟩
  quotation := "除公路防护、养护需要的以外，禁止在公路两侧的建筑控制区内修建建筑物和地面构筑物；需要在建筑控制区内埋设管线、电缆等设施的，应当事先经县级以上地方人民政府交通主管部门批准。"

@[legal_model, legal_non_action] inductive Building where
  | building | structureAboveGround
  deriving DecidableEq, Repr

@[legal_model] def buildingList : LegalModel (List Building) :=
  ⟨{ source := control
     methods := [.literal]
     conclusion := "两类建设对象均受禁止规则约束。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.building, .structureAboveGround]⟩

@[legal_model] def buildingListTerms : LegalModel.EnumerationMapping buildingList :=
  { entries := [("建筑物", [.building]),
                ("地面构筑物", [.structureAboveGround])] }

@[legal_model, legal_non_action] inductive Buried where
  | line | cable | similar
  deriving DecidableEq, Repr

@[legal_model] def buriedList : LegalModel (List Buried) :=
  ⟨{ source := control
     methods := [.literal]
     conclusion := "其他设施须核实属于本款同类设施。"
     scopeNote := "仅标记本款范围，具体归类另核。" },
   [.line, .cable, .similar]⟩

@[legal_model] def buriedListTerms : LegalModel.EnumerationMapping buriedList :=
  { entries := [("管线", [.line]),
                ("电缆", [.cable]),
                ("等设施", [.similar])] }

@[legal_model] def zoneCheck :
    LegalModel (FactStatus → (Building → FactStatus) → FactStatus → FactStatus → (Buried → FactStatus) → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := control
     methods := [.literal]
     conclusion := "分别核建设禁令、埋设须事先批准和应批未批。防护养护例外只修饰建设禁令。"
     scopeNote := "仅判本款义务。实际划界不能由一般最小距离替代。"
     externalFacts := ["是否在划定区内、修建对象、防护或养护需要、埋设需要及县级以上地方人民政府交通主管部门事先批准。"] },
   fun inside build protect maintain bury prior =>
     let construction := (buildingList.expected.map build).foldr FactStatus.or .negated
     let approval := inside.and ((buriedList.expected.map bury).foldr FactStatus.or .negated)
     ((inside.and construction).and (protect.or maintain).not, approval, approval.and prior.not)⟩

theorem maintenance_cable (build protect prior) :
    zoneCheck.expected .established build protect .established
      (fun x => .ofBool (decide (x = .cable))) prior = (.negated, .established, prior.not) := by
  change (((FactStatus.established.and _).and (protect.or .established).not),
    FactStatus.established, FactStatus.established.and prior.not) = _
  cases protect <;> cases prior <;>
    cases (buildingList.expected.map build).foldr FactStatus.or .negated <;> rfl

theorem construction_ban (i b p m u a) :
    (zoneCheck.expected i b p m u a).1 = .established ↔
      (i = .established ∧ (b .building = .established ∨ b .structureAboveGround = .established)) ∧
      p = .negated ∧ m = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [zoneCheck, buildingList, FactStatus.and_eq_established_iff, orYes, hn,
    FactStatus.or_eq_negated_iff]

@[legal_source] def allocation : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 57, "1"⟩
  quotation := "除本法第四十七条第二款的规定外，本章规定由交通主管部门行使的路政管理职责，可以依照本法第八条第四款的规定，由公路管理机构行使。"

@[legal_source] def decision : LawSource.SourceText where
  provision := ⟨.registered "cn_05_026", "2017-11-05", 8, "4"⟩
  quotation := "县级以上地方人民政府交通主管部门可以决定由公路管理机构依照本法规定行使公路行政管理职责。"

@[legal_model] def agencyPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := allocation
     methods := [.literal, .systematic]
     conclusion := "第47条第二款明确排除。其余须属本章交通主管部门路政职责且已有第8条第四款决定。"
     scopeNote := "只核第57条路径。排除优先，即使声称有决定也不能依本条取得该权。"
     supporting := [⟨decision, .relatedProvision, "县级以上地方人民政府交通主管部门决定。"⟩,
       ⟨emergency, .relatedProvision, "排除该款会同批准。"⟩]
     externalFacts := ["本章职责归属、是否为第四十七条第二款事项、有权机关依法作出的具体决定。"] },
   fun chapterDuty riverApproval assigned =>
     riverApproval.not.and (chapterDuty.and assigned)⟩

theorem reserved_power (d a : FactStatus) :
    agencyPower.expected d .established a = .negated ∧
    (agencyPower.expected d .negated a = .established ↔
      d = .established ∧ a = .established) := by
  cases d <;> cases a <;> decide

example : agencyPower.expected .established .negated .undetermined = .undetermined := by decide

-- 同一条不同款的角色不能对调。按核对清单回放法律与条例的定位。
example :
    [works, facilities, danger, emergency, machines, exception, limits, control, allocation, decision,
      roadside, basin, application].map (fun x => (x.provision.article, x.provision.paragraph)) =
    [(44, "2"), (45, "1"), (47, "1"), (47, "2"), (48, "1"), (48, "2"), (50, "1"),
      (56, "1"), (57, "1"), (8, "4"), (17, "1.1"), (17, "2"), (35, "1")] := by decide

end CnLaw.Semantics.HighwayProtection
