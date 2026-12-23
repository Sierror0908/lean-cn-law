import Init.Omega
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专属经济区和大陆架法》第2、3、4、6、11条 · 海域范围、资源与管辖列举、航行飞越自由

1998-06-26 通过、公布并施行（第16条自公布之日起施行）。全国目录按
施行日定位 cn_02_032。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Constitutional.S032）。

本专题只核第2条专属经济区二百海里外限与大陆架外缘（大陆边外缘不足
二百海里则扩展至二百海里）、第3条专属经济区自然资源两类与管辖事项、
第4条大陆架自然资源列举、第6条主管机关养护管理五类种群，以及第11条
航行飞越自由与铺设海底电缆管道的守法前提和路线同意门控。第5、7、9条
涉外活动审批已有既有专题登记（EEZContinentalShelf.Approval），本专题
不重证。点位距测算领海宽度基线的距离（海里，有理数）、点位是否在领海
以外、各类事实认定作为外部核定输入；主张重叠时的协议划界（第2条第3款）
与历史性权利（第14条）不在本专题内确定。
-/

namespace CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights
open CnLaw CnLaw.Organization

/-- 专属经济区地位（第2条第1款）：领海以外并邻接领海、从基线量起
延至二百海里。距离为负属非法输入返回 `none`；超过二百海里恒不在
专属经济区内（即使领海以外与否未定，外限已足以否定）；二百海里以内
则由“在领海以外并邻接领海”这一外部事实的三态决定，未定不坍缩。
二百海里界限线本身计入专属经济区一侧（待法学复核）。 -/
@[legal_model] def eezStatus :
    LegalModel (FactStatus → Rat → Option FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 2 "1"
        "中华人民共和国的专属经济区，为中华人民共和国领海以外并邻接领海的区域，从测算领海宽度的基线量起延至二百海里。"
     methods := [.literal]
     conclusion := "专属经济区地位须同时满足在领海以外并邻接领海、距基线不超过二百海里；超过二百海里恒不成立，二百海里以内未定事实保留未定。"
     scopeNote := "点位是否在领海以外并邻接领海、距基线距离由外部测绘核定；领海宽度本身按《领海及毗连区法》核定，本模型不跨法预设下限数值。主张重叠的协议划界另核。"
     externalFacts := ["点位是否在领海以外并邻接领海", "点位距测算领海宽度基线的距离（海里）"] },
   fun beyondTerritorialSea distanceNm =>
     if distanceNm < 0 then none
     else if 200 < distanceNm then some .negated
     else some beyondTerritorialSea⟩

theorem eezStatus_none_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = none ↔ d < 0 := by
  by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_established_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = some .established ↔
      b = .established ∧ 0 ≤ d ∧ d ≤ 200 := by
  cases b <;> by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_negated_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = some .negated ↔
      0 ≤ d ∧ (200 < d ∨ b = .negated) := by
  cases b <;> by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_undetermined_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = some .undetermined ↔
      b = .undetermined ∧ 0 ≤ d ∧ d ≤ 200 := by
  cases b <;> by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_boundaries :
    eezStatus.expected .established (399 / 2) = some .established ∧
    eezStatus.expected .established 200 = some .established ∧
    eezStatus.expected .established (401 / 2) = some .negated ∧
    eezStatus.expected .undetermined 200 = some .undetermined ∧
    eezStatus.expected .undetermined (401 / 2) = some .negated ∧
    eezStatus.expected .negated 100 = some .negated ∧
    eezStatus.expected .established (-1 / 2) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [eezStatus] <;> grind

/-- 大陆架外缘距基线的距离（第2条第2款）：大陆架扩展到大陆边外缘；
基线至大陆边外缘不足二百海里则扩展至二百海里。故外缘距离为大陆边
外缘距离与二百海里二者中较大者。距离为负属非法输入返回 `none`。 -/
@[legal_model] def shelfOuterLimitNm : LegalModel (Rat → Option Rat) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 2 "2"
        "中华人民共和国的大陆架，为中华人民共和国领海以外依本国陆地领土的全部自然延伸，扩展到大陆边外缘的海底区域的海床和底土；如果从测算领海宽度的基线量起至大陆边外缘的距离不足二百海里，则扩展至二百海里。"
     methods := [.literal]
     conclusion := "大陆架外缘距基线恒不小于二百海里；大陆边外缘不足二百海里时外缘为二百海里，达到或超过二百海里时外缘即大陆边外缘。"
     scopeNote := "大陆边外缘的测绘认定由外部事实核定；条文未设外缘上限，本模型不引入条文之外的封顶数值。主张重叠的协议划界另核。"
     externalFacts := ["基线至大陆边外缘的距离（海里）"] },
   fun continentalMarginEdgeNm =>
     if continentalMarginEdgeNm < 0 then none
     else some (max continentalMarginEdgeNm 200)⟩

theorem shelfOuterLimit_none_iff (e : Rat) :
    shelfOuterLimitNm.expected e = none ↔ e < 0 := by
  by_cases h : e < 0 <;> simp [shelfOuterLimitNm, h]

theorem shelfOuterLimit_ge_200 (e r : Rat)
    (h : shelfOuterLimitNm.expected e = some r) : 200 ≤ r := by
  by_cases he : e < 0
  · simp [shelfOuterLimitNm, he] at h
  · simp [shelfOuterLimitNm, he] at h
    rw [← h]
    grind

theorem shelfOuterLimit_eq_200_iff (e : Rat) :
    shelfOuterLimitNm.expected e = some 200 ↔ 0 ≤ e ∧ e ≤ 200 := by
  by_cases h : e < 0
  · simp [shelfOuterLimitNm, h] <;> grind
  · by_cases h2 : e ≤ 200
    · simp [shelfOuterLimitNm, h, show max e 200 = 200 by grind] <;> grind
    · have : max e 200 = e := by grind
      simp [shelfOuterLimitNm, h, this] <;> grind

theorem shelfOuterLimit_eq_edge_iff (e : Rat) :
    shelfOuterLimitNm.expected e = some e ↔ 200 ≤ e := by
  by_cases h : e < 0
  · simp [shelfOuterLimitNm, h] <;> grind
  · by_cases h2 : 200 ≤ e
    · simp [shelfOuterLimitNm, h, show max e 200 = e by grind] <;> grind
    · have : max e 200 = 200 := by grind
      simp [shelfOuterLimitNm, h, this] <;> grind

theorem shelfOuterLimit_mono (e₁ e₂ r₁ r₂ : Rat) (h : e₁ ≤ e₂)
    (h₁ : shelfOuterLimitNm.expected e₁ = some r₁)
    (h₂ : shelfOuterLimitNm.expected e₂ = some r₂) : r₁ ≤ r₂ := by
  by_cases he₁ : e₁ < 0
  · simp [shelfOuterLimitNm, he₁] at h₁
  · by_cases he₂ : e₂ < 0
    · simp [shelfOuterLimitNm, he₂] at h₂
    · simp [shelfOuterLimitNm, he₁] at h₁
      simp [shelfOuterLimitNm, he₂] at h₂
      rw [← h₁, ← h₂]
      grind

theorem shelfOuterLimit_boundaries :
    shelfOuterLimitNm.expected (399 / 2) = some 200 ∧
    shelfOuterLimitNm.expected 200 = some 200 ∧
    shelfOuterLimitNm.expected (401 / 2) = some (401 / 2) ∧
    shelfOuterLimitNm.expected 0 = some 200 ∧
    shelfOuterLimitNm.expected (-1 / 2) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [shelfOuterLimitNm] <;> grind

/-- 专属经济区的自然资源类别（第3条第3款）：生物资源和非生物资源。 -/
@[legal_model, legal_non_action] inductive EezResourceKind where
  | biological
  | nonBiological
  deriving DecidableEq

@[legal_model] def eezResourceKinds : LegalModel (List EezResourceKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 3 "3"
        "本法所称专属经济区的自然资源，包括生物资源和非生物资源。"
     methods := [.literal]
     conclusion := "专属经济区的自然资源包括生物资源和非生物资源两类。"
     scopeNote := "具体资源归入哪一类由外部事实核定。" },
   [.biological, .nonBiological]⟩

@[legal_model] def eezResourceKindsMapping :
    LegalModel.EnumerationMapping eezResourceKinds where
  entries := [("生物资源", [.biological]), ("非生物资源", [.nonBiological])]

theorem eezResourceKinds_count_nodup :
    eezResourceKinds.expected.length = 2 ∧
      eezResourceKinds.expected.Nodup := by decide

/-- 大陆架的自然资源列举（第4条第4款）：海床和底土的矿物和其他
非生物资源，以及属于定居种的生物。 -/
@[legal_model, legal_non_action] inductive ShelfResourceKind where
  | mineral
  | otherNonBiological
  | sedentarySpecies
  deriving DecidableEq

@[legal_model] def shelfResourceKinds :
    LegalModel (List ShelfResourceKind) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 4 "4"
        "本法所称大陆架的自然资源，包括海床和底土的矿物和其他非生物资源，以及属于定居种的生物，即在可捕捞阶段在海床上或者海床下不能移动或者其躯体须与海床或者底土保持接触才能移动的生物。"
     methods := [.literal]
     conclusion := "大陆架的自然资源列举为矿物、其他非生物资源与属于定居种的生物三项。"
     scopeNote := "矿物与其他非生物资源的区分、定居种的认定由外部事实核定。" },
   [.mineral, .otherNonBiological, .sedentarySpecies]⟩

@[legal_model] def shelfResourceKindsMapping :
    LegalModel.EnumerationMapping shelfResourceKinds where
  entries := [("矿物", [.mineral]), ("其他非生物资源", [.otherNonBiological]),
    ("属于定居种的生物", [.sedentarySpecies])]

theorem shelfResourceKinds_count_nodup :
    shelfResourceKinds.expected.length = 3 ∧
      shelfResourceKinds.expected.Nodup := by decide

/-- 专属经济区与大陆架共同的管辖事项（第3条第2款、第4条第2款）：
人工岛屿、设施和结构的建造、使用，海洋科学研究，海洋环境的保护
和保全。 -/
@[legal_model, legal_non_action] inductive JurisdictionMatter where
  | artificialIslandsFacilitiesStructures
  | marineScientificResearch
  | marineEnvironmentProtection
  deriving DecidableEq

@[legal_model] def jurisdictionMatters :
    LegalModel (List JurisdictionMatter) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 3 "2"
        "中华人民共和国对专属经济区的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权。"
     supporting :=
       [⟨.inEdition ⟨"cn_02_032", "1998-06-26"⟩ 4 "2"
          "中华人民共和国对大陆架的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权。",
         .relatedProvision, "大陆架上同三类事项行使管辖权。"⟩]
     methods := [.literal]
     conclusion := "专属经济区与大陆架的管辖事项均为人工岛屿设施结构的建造使用、海洋科学研究、海洋环境保护和保全三类。"
     scopeNote := "具体活动归入哪一类、是否另触发第5、7、9条审批，由外部事实与既有专题核定。" },
   [.artificialIslandsFacilitiesStructures, .marineScientificResearch,
    .marineEnvironmentProtection]⟩

@[legal_model] def jurisdictionMattersMapping :
    LegalModel.EnumerationMapping jurisdictionMatters where
  entries := [("人工岛屿、设施和结构的建造、使用",
      [.artificialIslandsFacilitiesStructures]),
    ("海洋科学研究", [.marineScientificResearch]),
    ("海洋环境的保护和保全", [.marineEnvironmentProtection])]

theorem jurisdictionMatters_count_nodup :
    jurisdictionMatters.expected.length = 3 ∧
      jurisdictionMatters.expected.Nodup := by decide

/-- 主管机关养护和管理对象（第6条第1款）：跨界种群、高度洄游鱼种、
海洋哺乳动物、源自中华人民共和国河流的溯河产卵种群、在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种五类。 -/
@[legal_model, legal_non_action] inductive ManagedSpecies where
  | transboundaryStocks
  | highlyMigratoryFish
  | marineMammals
  | anadromousStocks
  | catadromousSpecies
  deriving DecidableEq

@[legal_model] def managedSpecies : LegalModel (List ManagedSpecies) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 6 "1"
        "中华人民共和国主管机关有权对专属经济区的跨界种群、高度洄游鱼种、海洋哺乳动物、源自中华人民共和国河流的溯河产卵种群、在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种，进行养护和管理。"
     supporting :=
       [⟨.inEdition ⟨"cn_02_032", "1998-06-26"⟩ 6 "2"
          "中华人民共和国对源自本国河流的溯河产卵种群，享有主要利益。",
         .relatedProvision, "对源自本国河流的溯河产卵种群享有主要利益。"⟩]
     methods := [.literal]
     conclusion := "主管机关养护和管理对象为跨界种群、高度洄游鱼种、海洋哺乳动物、源自中华人民共和国河流的溯河产卵种群、在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种五类。"
     scopeNote := "溯河产卵种群限源自中华人民共和国河流者、降河产卵鱼种限在中华人民共和国水域内度过大部分生命周期者，种群归类由外部事实核定。" },
   [.transboundaryStocks, .highlyMigratoryFish, .marineMammals,
    .anadromousStocks, .catadromousSpecies]⟩

@[legal_model] def managedSpeciesMapping :
    LegalModel.EnumerationMapping managedSpecies where
  entries := [("跨界种群", [.transboundaryStocks]),
    ("高度洄游鱼种", [.highlyMigratoryFish]),
    ("海洋哺乳动物", [.marineMammals]),
    ("源自中华人民共和国河流的溯河产卵种群", [.anadromousStocks]),
    ("在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种",
      [.catadromousSpecies])]

theorem managedSpecies_count_nodup :
    managedSpecies.expected.length = 5 ∧
      managedSpecies.expected.Nodup := by decide

theorem managedSpecies_anadromous_mem :
    ManagedSpecies.anadromousStocks ∈ managedSpecies.expected ∧
      ManagedSpecies.catadromousSpecies ∈ managedSpecies.expected := by
  decide

/-- 航行、飞越自由的守法前提（第11条）：在遵守国际法和中华人民共和国
法律、法规的前提下，任何国家在专属经济区享有航行、飞越自由。两项
守法以强克莱尼合取组合，未定不坍缩为享有或不享有。 -/
@[legal_model] def freedomStatus :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 11 "1"
        "任何国家在遵守国际法和中华人民共和国的法律、法规的前提下，在中华人民共和国的专属经济区享有航行、飞越的自由，在中华人民共和国的专属经济区和大陆架享有铺设海底电缆和管道的自由，以及与上述自由有关的其他合法使用海洋的便利。铺设海底电缆和管道的路线，必须经中华人民共和国主管机关同意。"
     methods := [.literal]
     conclusion := "航行、飞越自由以同时遵守国际法与中华人民共和国法律、法规为前提；任一被否定即不按本条享有，无被否定而有未定则未定。"
     scopeNote := "是否遵守国际法与中国法律法规由外部事实核定；本模型只核本条前提门控，不推定具体航行活动的整体合法性。"
     externalFacts := ["是否遵守国际法", "是否遵守中华人民共和国的法律、法规"] },
   fun complianceIntl complianceChina =>
     complianceIntl.and complianceChina⟩

theorem freedom_iff (a b : FactStatus) :
    freedomStatus.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem freedom_negated_of_any_negated (a b : FactStatus)
    (h : a = .negated ∨ b = .negated) :
    freedomStatus.expected a b = .negated := by
  cases a <;> cases b <;> simp_all [freedomStatus, FactStatus.and]

theorem freedom_undetermined_propagates (a b : FactStatus)
    (h : (a = .undetermined ∨ b = .undetermined) ∧
      a ≠ .negated ∧ b ≠ .negated) :
    freedomStatus.expected a b = .undetermined := by
  cases a <;> cases b <;> simp_all [freedomStatus, FactStatus.and]

/-- 铺设海底电缆和管道的门控（第11条）：除守法前提外，铺设路线
必须经中华人民共和国主管机关同意。三要件强克莱尼合取。 -/
@[legal_model] def cableRouteStatus :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_032", "1998-06-26"⟩ 11 "1"
        "任何国家在遵守国际法和中华人民共和国的法律、法规的前提下，在中华人民共和国的专属经济区享有航行、飞越的自由，在中华人民共和国的专属经济区和大陆架享有铺设海底电缆和管道的自由，以及与上述自由有关的其他合法使用海洋的便利。铺设海底电缆和管道的路线，必须经中华人民共和国主管机关同意。"
     methods := [.literal]
     conclusion := "铺设海底电缆和管道须同时满足遵守国际法、遵守中国法律法规、路线经主管机关同意三要件；任一要件被否定即不按本条成立，无被否定而有未定（包括路线同意未定）才保留未定。"
     scopeNote := "路线同意的范围与守法认定由外部事实核定；路线同意未定仅在两项守法均未被否定时使整体未定，任一守法被否定则整体否定，不因路线同意未定而保留未定。"
     externalFacts := ["是否遵守国际法", "是否遵守中华人民共和国的法律、法规",
       "铺设路线是否经中华人民共和国主管机关同意"] },
   fun complianceIntl complianceChina routeConsent =>
     (complianceIntl.and complianceChina).and routeConsent⟩

theorem cableRoute_iff (a b c : FactStatus) :
    cableRouteStatus.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem cableRoute_consent_negated_blocks (a b : FactStatus) :
    cableRouteStatus.expected a b .negated = .negated := by
  cases a <;> cases b <;> rfl

/-- 任一守法条件被否定，铺设判断即为否定，路线同意取何值
（成立、否定或未定）都不改变该结论。 -/
theorem cableRoute_compliance_negated_blocks (a b c : FactStatus)
    (h : a = .negated ∨ b = .negated) :
    cableRouteStatus.expected a b c = .negated := by
  cases a <;> cases b <;> cases c <;> simp_all [cableRouteStatus, FactStatus.and]

theorem cableRoute_negated_iff (a b c : FactStatus) :
    cableRouteStatus.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem cableRoute_undetermined_iff (a b c : FactStatus) :
    cableRouteStatus.expected a b c = .undetermined ↔
      (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) ∧
        a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem cableRoute_undetermined_propagates (a b c : FactStatus)
    (h : (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) ∧
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated) :
    cableRouteStatus.expected a b c = .undetermined := by
  cases a <;> cases b <;> cases c <;>
    simp_all [cableRouteStatus, FactStatus.and]

/-- 路线同意只门控铺设电缆管道，不门控航行飞越自由：守法前提成立
而路线未获同意时，航行飞越自由成立、铺设门控不成立。 -/
theorem freedom_without_route_consent :
    freedomStatus.expected .established .established = .established ∧
      cableRouteStatus.expected .established .established .negated =
        .negated ∧
      cableRouteStatus.expected .established .established .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 回归断言 -/

example : eezStatus.expected .established 200 = some .established := by
  decide
example : eezStatus.expected .established 201 = some .negated := by decide
example : shelfOuterLimitNm.expected 150 = some 200 := by decide
example : shelfOuterLimitNm.expected 250 = some 250 := by decide
example : managedSpecies.expected.length = 5 := rfl
example : freedomStatus.expected .established .undetermined =
    .undetermined := rfl
example : cableRouteStatus.expected .established .established .established =
    .established := rfl
example : cableRouteStatus.expected .negated .established .established =
    .negated := rfl
example : cableRouteStatus.expected .negated .established .undetermined =
    .negated := rfl
example : cableRouteStatus.expected .established .negated .undetermined =
    .negated := rfl

end CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights
