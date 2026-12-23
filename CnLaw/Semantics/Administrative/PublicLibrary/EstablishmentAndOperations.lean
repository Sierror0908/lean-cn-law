import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公共图书馆法》设立、捐赠冠名与运行
2018-10-26 修正版。https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html

第15至17条分别核实设立条件、章程明列事项和登记。第20、24条区分设立主体。
第28、29条检查馆藏保护、处置和设施用途。每次针对同一拟设或已设公共图书馆，
未查清的事实保留未定。只核明列要求，不推定登记效力、其他许可或处罚。
-/

namespace CnLaw.Semantics.PublicLibrary.EstablishmentAndOperations
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive Requirement where
  | charter -- 章程
  | site -- 固定的馆址
  | resources -- 与其功能相适应的馆舍面积、阅览座席、文献信息和设施设备
  | staff -- 与其功能、馆藏规模等相适应的工作人员
  | finance -- 必要的办馆资金和稳定的运行经费来源
  | safety -- 安全保障设施、制度及应急预案
  deriving DecidableEq

@[legal_model] def requirements : LegalModel (List Requirement) :=
  ⟨{ source := .inEdition ⟨"cn_04_067", "2018-10-26"⟩ 15 "1" "设立公共图书馆应当具备下列条件："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_067", "2018-10-26"⟩ 15 "1.1" "（一）章程；", .relatedProvision, "第1项条件。"⟩,
       ⟨.inEdition ⟨"cn_04_067", "2018-10-26"⟩ 15 "1.2" "（二）固定的馆址；", .relatedProvision, "第2项条件。"⟩,
       ⟨.inEdition ⟨"cn_04_067", "2018-10-26"⟩ 15 "1.3" "（三）与其功能相适应的馆舍面积、阅览座席、文献信息和设施设备；", .relatedProvision, "第3项条件。"⟩,
       ⟨.inEdition ⟨"cn_04_067", "2018-10-26"⟩ 15 "1.4" "（四）与其功能、馆藏规模等相适应的工作人员；", .relatedProvision, "第4项条件。"⟩,
       ⟨.inEdition ⟨"cn_04_067", "2018-10-26"⟩ 15 "1.5" "（五）必要的办馆资金和稳定的运行经费来源；", .relatedProvision, "第5项条件。"⟩,
       ⟨.inEdition ⟨"cn_04_067", "2018-10-26"⟩ 15 "1.6" "（六）安全保障设施、制度及应急预案。", .relatedProvision, "第6项条件。"⟩]
     conclusion := "六项均为设立条件，复合项中的各部分须一并核对。"
     scopeNote := "只判断第15条。章程具体内容另查第16条。" },
   [.charter, .site, .resources, .staff, .finance, .safety]⟩

@[legal_model] def requirementsMapping : LegalModel.EnumerationMapping requirements :=
  { entries := [("章程", [.charter]),
                ("固定的馆址", [.site]),
                ("与其功能相适应的馆舍面积、阅览座席、文献信息和设施设备", [.resources]),
                ("与其功能、馆藏规模等相适应的工作人员", [.staff]),
                ("必要的办馆资金和稳定的运行经费来源", [.finance]),
                ("安全保障设施、制度及应急预案", [.safety])] }

/-- 第三项各字段均含功能适配，第四项按功能、馆藏规模等核定。 -/
@[legal_model] structure Foundation where
  charter : FactStatus
  fixedSite : FactStatus
  area : FactStatus
  seats : FactStatus
  holdings : FactStatus
  equipment : FactStatus
  staff : FactStatus
  funds : FactStatus
  stableSource : FactStatus
  safeguards : FactStatus
  safetySystem : FactStatus
  emergencyPlan : FactStatus

@[legal_model] def ready : LegalModel (Foundation → FactStatus) :=
  ⟨{ requirements.reading with
     externalFacts := ["分别核实适配性、资金必要性、经费来源稳定性和安全保障，不设数值下限。"] },
   fun x => FactStatus.all (requirements.expected.map fun
     | .charter => x.charter
     | .site => x.fixedSite
     | .resources => FactStatus.all [x.area, x.seats, x.holdings, x.equipment]
     | .staff => x.staff
     | .finance => x.funds.and x.stableSource
     | .safety => FactStatus.all [x.safeguards, x.safetySystem, x.emergencyPlan])⟩

theorem ready_iff (x : Foundation) :
    ready.expected x = .established ↔
      x.charter = .established ∧ x.fixedSite = .established ∧
      x.area = .established ∧ x.seats = .established ∧ x.holdings = .established ∧
      x.equipment = .established ∧ x.staff = .established ∧ x.funds = .established ∧
      x.stableSource = .established ∧ x.safeguards = .established ∧
      x.safetySystem = .established ∧ x.emergencyPlan = .established := by
  simp [ready, requirements, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc]

theorem funding_boundary (s : FactStatus) :
    ready.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established, s, .established, .established, .established⟩ = s := by
  cases s <;> rfl

@[legal_model, legal_non_action] inductive CharterMatter where
  | name -- 名称
  | address -- 馆址
  | purpose -- 办馆宗旨
  | business -- 业务范围
  | management -- 管理制度
  | rules -- 有关规则
  | termination -- 终止程序
  | assets -- 剩余财产的处理方案
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List CharterMatter) :=
  ⟨{ source := requirements.reading.source.atPosition 16 "1" "公共图书馆章程应当包括名称、馆址、办馆宗旨、业务范围、管理制度及有关规则、终止程序和剩余财产的处理方案等事项。"
     methods := [.literal]
     conclusion := "明列事项均须包括，终止程序和剩余财产方案分别检查。"
     scopeNote := "等事项不作封闭解释。" },
   [.name, .address, .purpose, .business, .management, .rules, .termination, .assets]⟩

@[legal_model] def mattersMapping : LegalModel.EnumerationMapping matters :=
  { entries := [("名称", [.name]),
                ("馆址", [.address]),
                ("办馆宗旨", [.purpose]),
                ("业务范围", [.business]),
                ("管理制度", [.management]),
                ("有关规则", [.rules]),
                ("终止程序", [.termination]),
                ("剩余财产的处理方案", [.assets])] }

@[legal_model] def charterCheck :
    LegalModel (Foundation → (CharterMatter → FactStatus) → FactStatus) :=
  ⟨{ matters.reading with
     methods := [.literal, .systematic]
     supporting := [⟨requirements.reading.source, .relatedProvision, "联查设立条件。"⟩]
     conclusion := "同时满足设立条件和章程明列要求，才通过这两项检查。"
     externalFacts := ["章程是否载明各事项。"] },
   fun x includesMatter =>
     (ready.expected x).and (FactStatus.all (matters.expected.map includesMatter))⟩

theorem charter_iff (x : Foundation) (f : CharterMatter → FactStatus) :
    charterCheck.expected x f = .established ↔
      ready.expected x = .established ∧ ∀ m, f m = .established := by
  simp only [charterCheck, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
    List.forall_mem_map]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun m => h' m (by cases m <;> decide)⟩
  · exact fun ⟨h, h'⟩ => ⟨h, fun m _ => h' m⟩

theorem missing_plan (x : Foundation) (f : CharterMatter → FactStatus)
    (h : f .assets = .negated) : charterCheck.expected x f = .negated := by
  simp only [charterCheck, matters, List.map_cons, List.map_nil, FactStatus.all, h]
  have right (v : FactStatus) : v.and .negated = .negated := by cases v <;> rfl
  simp only [right, FactStatus.and_established]

/-- 登记事由按所涉法律事件分类。登记行为本身对三类事由相同。 -/
@[legal_model, legal_non_action] inductive Occasion where
  | formation -- 设立
  | alteration -- 变更
  | termination -- 终止
  deriving DecidableEq

@[legal_model] def occasions : LegalModel (List Occasion) :=
  ⟨{ source := requirements.reading.source.atPosition 17 "1" "公共图书馆的设立、变更、终止应当按照国家有关规定办理登记手续。"
     methods := [.literal]
     conclusion := "三类事由分别产生办理登记手续的要求。"
     scopeNote := "同一事项分别核实事由与相应手续，不设登记时限。" },
   [.formation, .alteration, .termination]⟩

@[legal_model] def occasionsMapping : LegalModel.EnumerationMapping occasions :=
  { entries := [("设立", [.formation]),
                ("变更", [.alteration]),
                ("终止", [.termination])] }

@[legal_model] def registration :
    LegalModel ((Occasion → FactStatus) → (Occasion → FactStatus) → FactStatus) :=
  ⟨{ occasions.reading with
     conclusion := "任一事由成立且对应手续尚未办理，即存在待办登记。"
     externalFacts := ["各事由是否成立及是否按国家有关规定办理了对应手续。"] },
   fun occurs filed => (FactStatus.all (occasions.expected.map fun k =>
     (occurs k).not.or (filed k))).not⟩

theorem pending_iff (o f : Occasion → FactStatus) :
    registration.expected o f = .established ↔
      ∃ k, o k = .established ∧ f k = .negated := by
  have neg (l : List FactStatus) : (FactStatus.all l).not = .established ↔
      .negated ∈ l := by
    induction l with
    | nil => decide
    | cons a l ih =>
      rw [FactStatus.all, List.mem_cons, ← ih]
      cases a <;> cases FactStatus.all l <;> decide
  have inv (v : FactStatus) : v.not = .negated ↔ v = .established := by
    cases v <;> decide
  have mem (k : Occasion) : k ∈ occasions.expected := by cases k <;> decide
  simp [registration, neg, FactStatus.or_eq_negated_iff, inv, mem]

theorem change_after_formation (s : FactStatus) :
    registration.expected (fun | .termination => .negated | _ => .established)
      (fun | .alteration => s | _ => .established) = s.not := by
  cases s <;> rfl

/-- 冠名对象按两款分别列出。同一方案涉及多项时逐项查验。 -/
@[legal_model, legal_non_action] inductive Target where
  | collection -- 文献信息专藏
  | event -- 专题活动
  | library -- 公共图书馆
  | building -- 公共图书馆馆舍
  | facility -- 其他设施
  deriving DecidableEq

@[legal_model] def commonTargets : LegalModel (List Target) :=
  ⟨{ source := requirements.reading.source.atPosition 20 "1" "公共图书馆可以以捐赠者姓名、名称命名文献信息专藏或者专题活动。"
     methods := [.literal]
     conclusion := "专藏与专题活动不附设立主体限制。"
     scopeNote := "限捐赠者姓名、名称。" },
   [.collection, .event]⟩

@[legal_model] def commonTargetsMapping : LegalModel.EnumerationMapping commonTargets :=
  { entries := [("文献信息专藏", [.collection]),
                ("专题活动", [.event])] }

@[legal_model] def additionalTargets : LegalModel (List Target) :=
  ⟨{ source := requirements.reading.source.atPosition 20 "2" "公民、法人和其他组织设立的公共图书馆，可以以捐赠者的姓名、名称命名公共图书馆、公共图书馆馆舍或者其他设施。"
     methods := [.literal]
     conclusion := "馆、馆舍及其他设施另查第二款设立主体。"
     scopeNote := "只检查本款明示许可范围。" },
   [.library, .building, .facility]⟩

@[legal_model] def additionalTargetsMapping : LegalModel.EnumerationMapping additionalTargets :=
  { entries := [("公共图书馆", [.library]),
                ("公共图书馆馆舍", [.building]),
                ("其他设施", [.facility])] }

/-- 按第二款正面核定设立者资格，不以未证实政府设立替代。 -/
@[legal_model] structure Naming where
  specifiedFounder : FactStatus
  lawful : FactStatus
  nationalInterest : FactStatus
  publicInterest : FactStatus
  publicOrderAndMorals : FactStatus

@[legal_model] def naming : LegalModel (Target → Naming → FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 20 "3" "以捐赠者姓名、名称命名应当遵守有关法律、行政法规的规定，符合国家利益和社会公共利益，遵循公序良俗。"
     methods := [.literal, .systematic]
     supporting := [⟨commonTargets.reading.source, .relatedProvision, "各馆均可据此命名的对象。"⟩,
       ⟨additionalTargets.reading.source, .relatedProvision, "另有设立者限定的对象。"⟩]
     conclusion := "先核对象与设立者范围，再对两类冠名一并检查第三款。"
     scopeNote := "限使用捐赠者姓名或名称。未取得本条许可依据不推出全面禁止。"
     externalFacts := ["设立者是否属于公民、法人和其他组织，相关法律和行政法规、两项利益与公序良俗的符合情况。"] },
   fun t n =>
     let scope := (FactStatus.ofBool (commonTargets.expected.contains t)).or
       ((FactStatus.ofBool (additionalTargets.expected.contains t)).and n.specifiedFounder)
     FactStatus.all [scope, n.lawful, n.nationalInterest, n.publicInterest, n.publicOrderAndMorals]⟩

theorem naming_iff (t : Target) (n : Naming) :
    naming.expected t n = .established ↔
      (t = .collection ∨ t = .event ∨ n.specifiedFounder = .established) ∧
      n.lawful = .established ∧ n.nationalInterest = .established ∧
      n.publicInterest = .established ∧ n.publicOrderAndMorals = .established := by
  have scope (v : FactStatus) :
      (FactStatus.ofBool (commonTargets.expected.contains t)).or
        ((FactStatus.ofBool (additionalTargets.expected.contains t)).and v) = .established ↔
        t = .collection ∨ t = .event ∨ v = .established := by
    cases t <;> cases v <;> decide
  simp only [naming, FactStatus.all, FactStatus.and_eq_established_iff, scope, and_true]

theorem founder_boundary (s : FactStatus) :
    let n : Naming := ⟨s, .established, .established, .established, .established⟩
    naming.expected .collection n = .established ∧ naming.expected .building n = s := by
  cases s <;> decide

example (t : Target) (n : Naming) :
    naming.expected t {n with publicInterest := .negated} ≠ .established := by
  simp [naming_iff]

/-- 返回共通收集要求是否满足、政府设立馆是否尚欠地方文献专项工作。
第二项未触发不判断其他依据。 -/
@[legal_model] def collecting : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 24 "1" "公共图书馆应当根据办馆宗旨和服务对象的需求，广泛收集文献信息；政府设立的公共图书馆还应当系统收集地方文献信息，保存和传承地方文化。"
     methods := [.literal, .systematic]
     supporting := [⟨requirements.reading.source.atPosition 24 "2" "文献信息的收集应当遵守有关法律、行政法规的规定。", .relatedProvision,
       "收集的合法性适用于各馆。"⟩]
     conclusion := "广泛收集与合法性并查。政府设立馆另须系统收集地方文献、保存和传承地方文化。"
     scopeNote := "专项工作未完成须另核政府设立事实，不能从一般收集结果推断。"
     externalFacts := ["按宗旨和服务对象需求广泛收集、遵法、政府设立、系统收集地方文献、保存和传承地方文化。"] },
   fun broad lawful government localDocs culture =>
     (broad.and lawful, government.and (localDocs.and culture).not)⟩

theorem collection_checks (b l g d c : FactStatus) :
    collecting.expected b l g d c = (.established, .established) ↔
      b = .established ∧ l = .established ∧ g = .established ∧
        (d = .negated ∨ c = .negated) := by
  have gap : (d.and c).not = .established ↔ d = .negated ∨ c = .negated := by
    cases d <;> cases c <;> decide
  simp [collecting, FactStatus.and_eq_established_iff, gap, and_assoc]

theorem missing_local (g c : FactStatus) :
    collecting.expected .established .established g .negated c = (.established, g) := by
  cases g <;> rfl

/-- 分列保管不善、随意处置、确需处置时未遵守规定。后两项限同一次处置，
确有需要与是否随意分别核实，不互作否定。 -/
@[legal_model] structure Disposal where
  poorlyKept : FactStatus
  arbitraryDisposal : FactStatus
  rulesBreached : FactStatus
  deriving DecidableEq

@[legal_model] def custody : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Disposal) :=
  ⟨{ source := requirements.reading.source.atPosition 28 "1" "公共图书馆应当妥善保存馆藏文献信息，不得随意处置；确需处置的，应当遵守国务院文化主管部门有关处置文献信息的规定。"
     methods := [.literal]
     conclusion := "保存义务独立。随意处置受禁止，确需处置时另查是否遵守主管部门规定。"
     scopeNote := "后两项核对实际处置行为，不判断尚未实施的计划或处罚。"
     externalFacts := ["妥善保存、处置发生、方式随意、确需处置、符合国务院文化主管部门有关规定。"] },
   fun kept disposed arbitrary necessary compliant =>
     ⟨kept.not, disposed.and arbitrary, disposed.and (necessary.and compliant.not)⟩⟩

theorem breach_iff (k d a n c : FactStatus) :
    (custody.expected k d a n c).rulesBreached = .established ↔
      d = .established ∧ n = .established ∧ c = .negated := by
  have inv : c.not = .established ↔ c = .negated := by cases c <;> decide
  simp only [custody, FactStatus.and_eq_established_iff, inv]

theorem disposal_independence (k a n : FactStatus) :
    custody.expected k .established a n .negated = ⟨k.not, a, n⟩ ∧
    custody.expected k .negated a n .negated = ⟨k.not, .negated, .negated⟩ := by
  cases a <;> cases n <;> exact ⟨rfl, rfl⟩

/-- 第28条第二款。一般设施只核明列两项，专门措施按所查文献信息逐件核实。 -/
@[legal_model] def protection : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 28 "2" "公共图书馆应当配备防火、防盗等设施，并按照国家有关规定和标准对古籍和其他珍贵、易损文献信息采取专门的保护措施，确保安全。"
     methods := [.literal]
     conclusion := "防火与防盗设施并查。古籍、其他珍贵或易损文献信息任一类别触发专门保护。"
     scopeNote := "输出明列设施是否齐备和专门措施是否欠缺，不认定安全结果。"
     externalFacts := ["防火、防盗设施，古籍、珍贵、易损属性，按国家有关规定和标准采取专门措施的情况。"] },
   fun fire theft ancient rare fragile measures =>
     (fire.and theft, (ancient.or (rare.or fragile)).and measures.not)⟩

theorem special_gap (f t a r v m : FactStatus) :
    (protection.expected f t a r v m).2 = .established ↔
      (a = .established ∨ r = .established ∨ v = .established) ∧ m = .negated := by
  have either (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have inv : m.not = .established ↔ m = .negated := by cases m <;> decide
  simp only [protection, FactStatus.and_eq_established_iff, either, inv]

theorem fragile_item (t m : FactStatus) :
    protection.expected .established t .negated .negated .established m = (t, m.not) := by
  cases t <;> cases m <;> decide

/-- 对同一公共图书馆的设施设备场地核实经营性质与服务关联。 -/
@[legal_model] def unrelatedBusiness : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := requirements.reading.source.atPosition 29 "2" "公共图书馆的设施设备场地不得用于与其服务无关的商业经营活动。"
     methods := [.literal]
     conclusion := "商业经营与服务无关须同时成立才能确认触及本款禁令。"
     scopeNote := "只判断这一用途禁令，不授予经营或收费许可。"
     externalFacts := ["实际用途是否为商业经营，是否与本馆服务相关。"] },
   fun commercial related => commercial.and related.not⟩

theorem business_iff (c r : FactStatus) :
    unrelatedBusiness.expected c r = .established ↔ c = .established ∧ r = .negated := by
  cases c <;> cases r <;> decide

theorem relation_unverified (c : FactStatus) :
    unrelatedBusiness.expected c .undetermined = .undetermined ↔ c ≠ .negated := by
  cases c <;> decide

-- 数字变异会移动法源却不改变三值计算。单独锁定主引和各项、各款的位置。
example :
    let citations := [requirements.reading.source] ++
      requirements.reading.supporting.map (·.source) ++
      [matters.reading.source, occasions.reading.source, commonTargets.reading.source,
       additionalTargets.reading.source, naming.reading.source, collecting.reading.source] ++
      collecting.reading.supporting.map (·.source) ++
      [custody.reading.source, protection.reading.source, unrelatedBusiness.reading.source]
    citations.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(15, "1"), (15, "1.1"), (15, "1.2"), (15, "1.3"), (15, "1.4"), (15, "1.5"),
       (15, "1.6"), (16, "1"), (17, "1"), (20, "1"), (20, "2"), (20, "3"),
       (24, "1"), (24, "2"), (28, "1"), (28, "2"), (29, "2")] := by decide

/-! ## 逐条原文—规则机器核验投影（第 15–17、20、24、28–29 条） -/

/-- 第 15–17、20、24、28–29 条规范分句与设立条件列举项。 -/
@[legal_model, legal_non_action] inductive LibraryOpsClause where
  | art15Para1SetupStem
  | art15Para1Item1Charter
  | art15Para1Item2Site
  | art15Para1Item3Resources
  | art15Para1Item4Staff
  | art15Para1Item5Finance
  | art15Para1Item6Safety
  | art16Para1CharterContents
  | art17Para1Registration
  | art20Para1CommonNaming
  | art20Para2FounderNaming
  | art20Para3NamingLimits
  | art24Para1GeneralCollect
  | art24Para1LocalCollect
  | art24Para2CollectLawful
  | art28Para1Preserve
  | art28Para1NoArbitraryDisposal
  | art28Para1DisposalCompliance
  | art28Para2FireTheftFacilities
  | art28Para2SpecialProtection
  | art29Para1Maintenance
  | art29Para2NoUnrelatedBusiness
  deriving DecidableEq, Repr

@[legal_model] def art15Para1StemModel : LegalModel (List LibraryOpsClause) :=
  requirements.reading.source.literalModel
    "设立公共图书馆应当具备六项法定基本条件。"
    "仅核对第 15 条第 1 款统领句。"
    [.art15Para1SetupStem]
@[legal_model] def art15Para1StemMap : LegalModel.EnumerationMapping art15Para1StemModel :=
  art15Para1StemModel.mapSingleExplicit "设立公共图书馆应当具备下列条件" [.art15Para1SetupStem]
@[norm_projection] def art15Para1StemProjection : LegalModel.EnumerationProjection art15Para1StemModel :=
  art15Para1StemMap.statement .duty "设立公共图书馆的主体"
    (decode := art15Para1StemMap.decodeExact
      "具备下列条件：章程；固定的馆址；与其功能相适应的馆舍面积、阅览座席、文献信息和设施设备；与其功能、馆藏规模等相适应的工作人员；必要的办馆资金和稳定的运行经费来源；安全保障设施、制度及应急预案"
      "设立公共图书馆应当具备下列条件")
    (prerequisites := ["设立公共图书馆"])

@[legal_model] def art15Para1ItemsModel : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 15) "1"
    "设立公共图书馆应当具备下列条件：\n（一）章程；\n（二）固定的馆址；\n（三）与其功能相适应的馆舍面积、阅览座席、文献信息和设施设备；\n（四）与其功能、馆藏规模等相适应的工作人员；\n（五）必要的办馆资金和稳定的运行经费来源；\n（六）安全保障设施、制度及应急预案。").literalModel
    "第 15 条第 1 款六项公共图书馆设立条件全文。"
    "核对第 15 条第 1 款六项条件全文。"
    [.art15Para1Item1Charter, .art15Para1Item2Site, .art15Para1Item3Resources,
     .art15Para1Item4Staff, .art15Para1Item5Finance, .art15Para1Item6Safety]
@[legal_model] def art15Para1ItemsMap : LegalModel.EnumerationMapping art15Para1ItemsModel :=
  art15Para1ItemsModel.mapAtoms [
    ("（一）章程", .art15Para1Item1Charter),
    ("（二）固定的馆址", .art15Para1Item2Site),
    ("（三）与其功能相适应的馆舍面积、阅览座席、文献信息和设施设备", .art15Para1Item3Resources),
    ("（四）与其功能、馆藏规模等相适应的工作人员", .art15Para1Item4Staff),
    ("（五）必要的办馆资金和稳定的运行经费来源", .art15Para1Item5Finance),
    ("（六）安全保障设施、制度及应急预案", .art15Para1Item6Safety)
  ]

@[legal_model] def art16Para1Model : LegalModel (List LibraryOpsClause) :=
  matters.reading.source.literalModel
    "公共图书馆章程应当包括名称、馆址、办馆宗旨、业务范围、管理制度及有关规则、终止程序和剩余财产处理方案等事项。"
    "仅核对第 16 条第 1 款。"
    [.art16Para1CharterContents]
@[legal_model] def art16Para1Map : LegalModel.EnumerationMapping art16Para1Model :=
  art16Para1Model.mapSingleExplicit "公共图书馆章程应当包括名称、馆址、办馆宗旨、业务范围、管理制度及有关规则、终止程序和剩余财产的处理方案等事项"
  [.art16Para1CharterContents]
@[norm_projection] def art16Para1Projection : LegalModel.EnumerationProjection art16Para1Model :=
  art16Para1Map.statement .duty "公共图书馆"
    (decode := art16Para1Map.decodeExact
      "章程应当包括名称、馆址、办馆宗旨、业务范围、管理制度及有关规则、终止程序和剩余财产的处理方案等事项"
      "公共图书馆章程应当包括名称、馆址、办馆宗旨、业务范围、管理制度及有关规则、终止程序和剩余财产的处理方案等事项")

@[legal_model] def art17Para1Model : LegalModel (List LibraryOpsClause) :=
  occasions.reading.source.literalModel
    "公共图书馆设立、变更、终止应当按照国家有关规定办理登记手续。"
    "仅核对第 17 条第 1 款。"
    [.art17Para1Registration]
@[legal_model] def art17Para1Map : LegalModel.EnumerationMapping art17Para1Model :=
  art17Para1Model.mapSingleExplicit "公共图书馆的设立、变更、终止应当按照国家有关规定办理登记手续" [.art17Para1Registration]
@[norm_projection] def art17Para1Projection : LegalModel.EnumerationProjection art17Para1Model :=
  art17Para1Map.statement .procedure "公共图书馆"
    (decode := art17Para1Map.decodeExact
      "设立、变更、终止应当按照国家有关规定办理登记手续"
      "公共图书馆的设立、变更、终止应当按照国家有关规定办理登记手续")

@[legal_model] def art20Para1Model : LegalModel (List LibraryOpsClause) :=
  commonTargets.reading.source.literalModel
    "公共图书馆可以以捐赠者姓名、名称命名文献信息专藏或者专题活动。"
    "仅核对第 20 条第 1 款。"
    [.art20Para1CommonNaming]
@[legal_model] def art20Para1Map : LegalModel.EnumerationMapping art20Para1Model :=
  art20Para1Model.mapSingleExplicit "公共图书馆可以以捐赠者姓名、名称命名文献信息专藏或者专题活动" [.art20Para1CommonNaming]
@[norm_projection] def art20Para1Projection : LegalModel.EnumerationProjection art20Para1Model :=
  art20Para1Map.statement .permission "公共图书馆"
    (decode := art20Para1Map.decodeExact
      "以捐赠者姓名、名称命名文献信息专藏或者专题活动"
      "公共图书馆可以以捐赠者姓名、名称命名文献信息专藏或者专题活动")

@[legal_model] def art20Para2Model : LegalModel (List LibraryOpsClause) :=
  additionalTargets.reading.source.literalModel
    "公民、法人和其他组织设立的公共图书馆可以以捐赠者姓名、名称命名馆、馆舍或其他设施。"
    "仅核对第 20 条第 2 款。"
    [.art20Para2FounderNaming]
@[legal_model] def art20Para2Map : LegalModel.EnumerationMapping art20Para2Model :=
  art20Para2Model.mapSingleExplicit "公民、法人和其他组织设立的公共图书馆，可以以捐赠者的姓名、名称命名公共图书馆、公共图书馆馆舍或者其他设施" [.art20Para2FounderNaming]
@[norm_projection] def art20Para2Projection : LegalModel.EnumerationProjection art20Para2Model :=
  art20Para2Map.statement .permission "公民、法人和其他组织设立的公共图书馆"
    (decode := art20Para2Map.decodeExact
      "以捐赠者的姓名、名称命名公共图书馆、公共图书馆馆舍或者其他设施"
      "公民、法人和其他组织设立的公共图书馆，可以以捐赠者的姓名、名称命名公共图书馆、公共图书馆馆舍或者其他设施")

@[legal_model] def art20Para3Model : LegalModel (List LibraryOpsClause) :=
  naming.reading.source.literalModel
    "以捐赠者姓名、名称命名应当守法并符合国家利益、社会公共利益及公序良俗。"
    "仅核对第 20 条第 3 款。"
    [.art20Para3NamingLimits]
@[legal_model] def art20Para3Map : LegalModel.EnumerationMapping art20Para3Model :=
  art20Para3Model.mapSingleExplicit "以捐赠者姓名、名称命名应当遵守有关法律、行政法规的规定，符合国家利益和社会公共利益，遵循公序良俗" [.art20Para3NamingLimits]
@[norm_projection] def art20Para3Projection : LegalModel.EnumerationProjection art20Para3Model :=
  art20Para3Map.statement .duty "以捐赠者姓名、名称命名的公共图书馆"
    (decode := art20Para3Map.decodeExact
      "遵守有关法律、行政法规的规定，符合国家利益和社会公共利益，遵循公序良俗"
      "以捐赠者姓名、名称命名应当遵守有关法律、行政法规的规定，符合国家利益和社会公共利益，遵循公序良俗")

@[legal_model] def art24Para1GeneralModel : LegalModel (List LibraryOpsClause) :=
  collecting.reading.source.literalModel
    "公共图书馆应当根据办馆宗旨和服务对象需求广泛收集文献信息。"
    "仅核对第 24 条第 1 款前段一般收集义务。"
    [.art24Para1GeneralCollect]
@[legal_model] def art24Para1GeneralMap : LegalModel.EnumerationMapping art24Para1GeneralModel :=
  art24Para1GeneralModel.mapSingleExplicit "公共图书馆应当根据办馆宗旨和服务对象的需求，广泛收集文献信息" [.art24Para1GeneralCollect]
@[norm_projection] def art24Para1GeneralProjection : LegalModel.EnumerationProjection art24Para1GeneralModel :=
  art24Para1GeneralMap.statement .duty "公共图书馆"
    (decode := art24Para1GeneralMap.decodeExact
      "根据办馆宗旨和服务对象的需求，广泛收集文献信息"
      "公共图书馆应当根据办馆宗旨和服务对象的需求，广泛收集文献信息")

@[legal_model] def art24Para1LocalModel : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 24) "1"
    "政府设立的公共图书馆还应当系统收集地方文献信息，保存和传承地方文化。").literalModel
    "政府设立的公共图书馆还应当系统收集地方文献信息，保存和传承地方文化。"
    "仅核对第 24 条第 1 款后段地方文献收集义务。"
    [.art24Para1LocalCollect]
@[legal_model] def art24Para1LocalMap : LegalModel.EnumerationMapping art24Para1LocalModel :=
  art24Para1LocalModel.mapSingleExplicit "政府设立的公共图书馆还应当系统收集地方文献信息，保存和传承地方文化" [.art24Para1LocalCollect]
@[norm_projection] def art24Para1LocalProjection : LegalModel.EnumerationProjection art24Para1LocalModel :=
  art24Para1LocalMap.statement .duty "政府设立的公共图书馆"
    (decode := art24Para1LocalMap.decodeExact
      "系统收集地方文献信息，保存和传承地方文化"
      "政府设立的公共图书馆还应当系统收集地方文献信息，保存和传承地方文化")

@[legal_model] def art24Para2Model : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 24) "2"
    "文献信息的收集应当遵守有关法律、行政法规的规定。").literalModel
    "文献信息的收集应当遵守有关法律、行政法规的规定。"
    "仅核对第 24 条第 2 款。"
    [.art24Para2CollectLawful]
@[legal_model] def art24Para2Map : LegalModel.EnumerationMapping art24Para2Model :=
  art24Para2Model.mapSingleExplicit "文献信息的收集应当遵守有关法律、行政法规的规定" [.art24Para2CollectLawful]
@[norm_projection] def art24Para2Projection : LegalModel.EnumerationProjection art24Para2Model :=
  art24Para2Map.statement .duty "文献信息的收集"
    (decode := art24Para2Map.decodeExact
      "遵守有关法律、行政法规的规定"
      "文献信息的收集应当遵守有关法律、行政法规的规定")

@[legal_model] def art28Para1PreserveModel : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 28) "1"
    "公共图书馆应当妥善保存馆藏文献信息，不得随意处置").literalModel
    "公共图书馆应当妥善保存馆藏文献信息，不得随意处置。"
    "仅核对第 28 条第 1 款妥善保存义务分句。"
    [.art28Para1Preserve]
@[legal_model] def art28Para1PreserveMap : LegalModel.EnumerationMapping art28Para1PreserveModel :=
  art28Para1PreserveModel.mapSingleExplicit "公共图书馆应当妥善保存馆藏文献信息" [.art28Para1Preserve]
@[norm_projection] def art28Para1PreserveProjection : LegalModel.EnumerationProjection art28Para1PreserveModel :=
  art28Para1PreserveMap.statement .duty "公共图书馆"
    (decode := art28Para1PreserveMap.decodeExact
      "妥善保存馆藏文献信息，不得随意处置"
      "公共图书馆应当妥善保存馆藏文献信息")

@[legal_model] def art28Para1ProhibitModel : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 28) "1"
    "不得随意处置").literalModel
    "公共图书馆不得随意处置馆藏文献信息。"
    "仅核对第 28 条第 1 款禁止随意处置分句。"
    [.art28Para1NoArbitraryDisposal]
@[legal_model] def art28Para1ProhibitMap : LegalModel.EnumerationMapping art28Para1ProhibitModel :=
  art28Para1ProhibitModel.mapSingleExplicit "不得随意处置" [.art28Para1NoArbitraryDisposal]
@[norm_projection] def art28Para1ProhibitProjection : LegalModel.EnumerationProjection art28Para1ProhibitModel :=
  art28Para1ProhibitMap.statement .prohibition "公共图书馆"
    (decode := art28Para1ProhibitMap.decodeExact "随意处置馆藏文献信息" "不得随意处置")
    (exceptions := ["确需处置的，应当遵守国务院文化主管部门有关处置文献信息的规定"])

@[legal_model] def art28Para1ComplyModel : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 28) "1"
    "确需处置的，应当遵守国务院文化主管部门有关处置文献信息的规定。").literalModel
    "确需处置馆藏文献信息的，应当遵守国务院文化主管部门有关规定。"
    "仅核对第 28 条第 1 款确需处置义务分句。"
    [.art28Para1DisposalCompliance]
@[legal_model] def art28Para1ComplyMap : LegalModel.EnumerationMapping art28Para1ComplyModel :=
  art28Para1ComplyModel.mapSingleExplicit "确需处置的，应当遵守国务院文化主管部门有关处置文献信息的规定" [.art28Para1DisposalCompliance]
@[norm_projection] def art28Para1ComplyProjection : LegalModel.EnumerationProjection art28Para1ComplyModel :=
  art28Para1ComplyMap.statement .duty "公共图书馆"
    (decode := art28Para1ComplyMap.decodeExact
      "遵守国务院文化主管部门有关处置文献信息的规定"
      "确需处置的，应当遵守国务院文化主管部门有关处置文献信息的规定")
    (prerequisites := ["确需处置馆藏文献信息"])

@[legal_model] def art28Para2FacilitiesModel : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 28) "2"
    "公共图书馆应当配备防火、防盗等设施").literalModel
    "公共图书馆应当配备防火、防盗等设施。"
    "仅核对第 28 条第 2 款防火防盗设施分句。"
    [.art28Para2FireTheftFacilities]
@[legal_model] def art28Para2FacilitiesMap : LegalModel.EnumerationMapping art28Para2FacilitiesModel :=
  art28Para2FacilitiesModel.mapSingleExplicit "公共图书馆应当配备防火、防盗等设施" [.art28Para2FireTheftFacilities]
@[norm_projection] def art28Para2FacilitiesProjection : LegalModel.EnumerationProjection art28Para2FacilitiesModel :=
  art28Para2FacilitiesMap.statement .duty "公共图书馆"
    (decode := art28Para2FacilitiesMap.decodeExact
      "配备防火、防盗等设施"
      "公共图书馆应当配备防火、防盗等设施")

@[legal_model] def art28Para2SpecialModel : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 28) "2"
    "并按照国家有关规定和标准对古籍和其他珍贵、易损文献信息采取专门的保护措施，确保安全。").literalModel
    "公共图书馆应当按国家有关规定和标准对古籍及其他珍贵易损文献采取专门保护措施。"
    "仅核对第 28 条第 2 款专门保护措施分句。"
    [.art28Para2SpecialProtection]
@[legal_model] def art28Para2SpecialMap : LegalModel.EnumerationMapping art28Para2SpecialModel :=
  art28Para2SpecialModel.mapSingleExplicit "并按照国家有关规定和标准对古籍和其他珍贵、易损文献信息采取专门的保护措施，确保安全" [.art28Para2SpecialProtection]
@[norm_projection] def art28Para2SpecialProjection : LegalModel.EnumerationProjection art28Para2SpecialModel :=
  art28Para2SpecialMap.statement .duty "公共图书馆"
    (decode := art28Para2SpecialMap.decodeExact
      "对古籍和其他珍贵、易损文献信息采取专门的保护措施，确保安全"
      "并按照国家有关规定和标准对古籍和其他珍贵、易损文献信息采取专门的保护措施，确保安全")
    (prerequisites := ["按照国家有关规定和标准"])

@[legal_model] def art29Para1Model : LegalModel (List LibraryOpsClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_067", "2018-10-26"⟩ (.ordinary 29) "1"
    "公共图书馆应当定期对其设施设备进行检查维护，确保正常运行。").literalModel
    "公共图书馆应当定期对其设施设备进行检查维护，确保正常运行。"
    "仅核对第 29 条第 1 款。"
    [.art29Para1Maintenance]
@[legal_model] def art29Para1Map : LegalModel.EnumerationMapping art29Para1Model :=
  art29Para1Model.mapSingleExplicit "公共图书馆应当定期对其设施设备进行检查维护，确保正常运行" [.art29Para1Maintenance]
@[norm_projection] def art29Para1Projection : LegalModel.EnumerationProjection art29Para1Model :=
  art29Para1Map.statement .duty "公共图书馆"
    (decode := art29Para1Map.decodeExact
      "定期对其设施设备进行检查维护，确保正常运行"
      "公共图书馆应当定期对其设施设备进行检查维护，确保正常运行")
    (proceduralTiming := some "定期")

@[legal_model] def art29Para2Model : LegalModel (List LibraryOpsClause) :=
  unrelatedBusiness.reading.source.literalModel
    "公共图书馆的设施设备场地不得用于与其服务无关的商业经营活动。"
    "仅核对第 29 条第 2 款。"
    [.art29Para2NoUnrelatedBusiness]
@[legal_model] def art29Para2Map : LegalModel.EnumerationMapping art29Para2Model :=
  art29Para2Model.mapSingleExplicit "公共图书馆的设施设备场地不得用于与其服务无关的商业经营活动" [.art29Para2NoUnrelatedBusiness]
@[norm_projection] def art29Para2Projection : LegalModel.EnumerationProjection art29Para2Model :=
  art29Para2Map.statement .prohibition "公共图书馆"
    (decode := art29Para2Map.decodeExact
      "将设施设备场地用于与其服务无关的商业经营活动"
      "公共图书馆的设施设备场地不得用于与其服务无关的商业经营活动")

end CnLaw.Semantics.PublicLibrary.EstablishmentAndOperations
