import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国防洪法》建设限制与蓄滞洪区义务
1998-01-01 施行，采用 2016-07-02 第三次修正本。
https://www.shpt.gov.cn/zhengwu/flfg-yjjzcwj/2024/104/112838/0d419c4e838b4395bc574be2293d2cd8.pdf

第16、22、23条先核用地和行为，第27、33条区分办理手续与实际开工，
第32条另核居民外迁与直接受益者负担。每次查同一对象，均为三值判断。
否定仅排除所问条件。相互冲突的同一事实材料应录为未定，不推导许可或责任。
-/
namespace CnLaw.Semantics.FloodControl.Management
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType)

@[legal_auxiliary "将三值析取成立展开成命题析取，供多个条文证明复用"]
private theorem either (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

/-! ## 第16条第3、4款 -/

/-- 对拟建工矿工程，依次核一般禁令的文字范围、特殊程序触发、两项程序是否齐备。 -/
@[legal_model] def reserve : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 16 "3"
        "前款规划保留区内不得建设与防洪无关的工矿工程设施；在特殊情况下，国家工矿建设项目确需占用前款规划保留区内的土地的，应当按照国家规定的基本建设程序报请批准，并征求有关水行政主管部门的意见。"
     supporting := [⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 16 "4"
        "防洪规划确定的扩大或者开辟的人工排洪道用地范围内的土地，经省级以上人民政府土地管理部门和水行政主管部门会同有关部门、有关地区核定，报省级以上人民政府按照国务院规定的权限批准后，可以划定为规划保留区，适用前款规定。", .relatedProvision, "人工排洪道用地依法划定后也适用前款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无关性限定一般禁令。特殊情形下国家工矿项目确需占地时，报请批准与征求意见缺一不可。"
     scopeNote := "只核已划定区域的占地。两组条件分别输出，不把报请当成获批或直接解除禁令。"
     externalFacts := ["用地在区内、与防洪无关、特殊情况、国家工矿项目、确需占用、程序事实。"] },
   fun inside unrelated special national necessary submitted consulted =>
     let trigger := inside.and (special.and (national.and necessary))
     (inside.and unrelated, trigger, trigger.and (submitted.and consulted))⟩

theorem reserve_steps (i u s n c b w : FactStatus) :
    (reserve.expected i u s n c b w).2.2 = .established ↔
      (i = .established ∧ s = .established ∧ n = .established ∧ c = .established) ∧
      b = .established ∧ w = .established := by
  simp only [reserve, FactStatus.and_eq_established_iff]

/-- 即使已报请，缺少征求意见仍不能证成程序齐备。 -/
theorem reserve_overlap (w : FactStatus) :
    reserve.expected .established .established .established .established
      .established .established w = (.established, .established, w) := by
  cases w <;> rfl

/-! ## 第22条第2款前两类行为 -/

/-- 前两项查建设对象，后两项查倾倒物。 -/
@[legal_model, legal_non_action] inductive ObjectKind where
  | building | structureWork | rubbish | spoil
  deriving DecidableEq

@[legal_model] def objects : LegalModel (List ObjectKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 22 "2"
        "禁止在河道、湖泊管理范围内建设妨碍行洪的建筑物、构筑物，倾倒垃圾、渣土"
     methods := [.literal]
     conclusion := "按建设与倾倒分别列出对象。"
     scopeNote := "不含后续影响河势等活动。" },
   [.building, .structureWork, .rubbish, .spoil]⟩

@[legal_model] def objectTerms : LegalModel.EnumerationMapping objects :=
  { entries := [("建筑物", [.building]), ("构筑物", [.structureWork]),
                ("垃圾", [.rubbish]), ("渣土", [.spoil])] }

@[legal_model] def prohibited : LegalModel (ObjectKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := objects.reading.source
     methods := [.literal]
     conclusion := "妨碍行洪限定建设对象，不给倾倒另加阻洪条件。"
     scopeNote := "以相应建设或倾倒行为为查询对象，仅核本分句。"
     externalFacts := ["已识别的对象、是否在河道或湖泊管理范围、是否妨碍行洪。"] },
   fun kind inside blocks => match kind with
     | .building | .structureWork => inside.and blocks
     | .rubbish | .spoil => inside⟩

theorem obstruction_scope (i b : FactStatus) :
    (prohibited.expected .building i b = .established ↔ i = .established ∧ b = .established) ∧
    prohibited.expected .structureWork i b = prohibited.expected .building i b ∧
    prohibited.expected .rubbish i b = i ∧ prohibited.expected .spoil i b = i := by
  cases i <;> cases b <;> decide

/-! ## 第23条，两类禁止与河道报批 -/

/-- 河道围垦申请。层级按受报人民政府相对省级的高低输入，未核明传 none。
依次输出是否具备报请的前置条件、是否满足含顺序和层级的批准路径。 -/
@[legal_model] def riverReview : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      Option Ordering → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 23 "2"
        "禁止围垦河道。确需围垦的，应当进行科学论证，经水行政主管部门确认不妨碍行洪、输水后，报省级以上人民政府批准。"
     methods := [.literal]
     conclusion := "科学论证及水行政主管部门对行洪、输水两方面的确认均须具备。确认后报批，省级本身在内。"
     scopeNote := "仅查本款禁止的例外路径。层级达到下限不单独证明有权或已批准。"
     externalFacts := ["确需、科学论证、分别确认不妨碍行洪和输水、报请在确认之后、受报政府层级、该政府批准。"] },
   fun need study flood transfer afterConfirmation level approval =>
     let ready := need.and (study.and (flood.and transfer))
     let rank := match level with
       | none => FactStatus.undetermined
       | some .lt => .negated
       | some .eq | some .gt => .established
     (ready, ready.and (afterConfirmation.and (rank.and approval)))⟩

/-- 同一项目可同时涉及湖与河。分别输出围湖造地禁令和未满足例外条件的围河禁令。 -/
@[legal_model] def reclamation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → Option Ordering → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 23 "1" "禁止围湖造地。"
     supporting := [⟨riverReview.reading.source, .relatedProvision, "确需围垦的程序限于河道。"⟩]
     methods := [.literal, .systematic]
     conclusion := "河道确需围垦的报批路径不能扩张到围湖造地。"
     scopeNote := "只查拟实施项目，不评价已经围垦后的治理。"
     externalFacts := ["围湖造地、围垦河道及该河道的论证、确认、报批事实。"] },
   fun lake river n s f t a l p =>
     (lake, river.and (riverReview.expected n s f t a l p).2.not)⟩

theorem lake_independent (p : FactStatus) :
    reclamation.expected .established .established .established .established
      .established .established .established (some .eq) p = (.established, p.not) ∧
    reclamation.expected .established .established .established .established
      .established .established .established (some .lt) p = (.established, .established) := by
  cases p <;> decide

theorem river_path (n s f t a p : FactStatus) (l : Option Ordering) :
    (riverReview.expected n s f t a l p).2 = .established ↔
      (n = .established ∧ s = .established ∧ f = .established ∧ t = .established) ∧
      a = .established ∧ (l = some .eq ∨ l = some .gt) ∧ p = .established := by
  cases l with
  | none => simp [riverReview, FactStatus.and_eq_established_iff]
  | some l => cases l <;> simp [riverReview, FactStatus.and_eq_established_iff]

theorem unknown_rank (n s f t a p : FactStatus) :
    (riverReview.expected n s f t a none p).2 ≠ .established ∧
    (riverReview.expected .established .established .established .established
      .established none p).2 = FactStatus.undetermined.and p := by
  constructor
  · simp [river_path]
  · cases p <;> rfl

example : riverReview.expected .established .established .established .established
    .negated (some .eq) .established = (.established, .negated) := by decide

/-! ## 第27条，建设单位办理手续和开工的条件 -/

/-- 对同一工程依次查是否落入第1款、方案同意、占地、跨越、穿床和手续前位置界限批准。
输出开工禁令、位置界限审批准入要求及该要求未满足。 -/
@[legal_model] def works : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 27 "1"
        "建设跨河、穿河、穿堤、临河的桥梁、码头、道路、渡口、管道、缆线、取水、排水等工程设施，应当符合防洪标准、岸线规划、航运要求和其他技术要求，不得危害堤防安全、影响河势稳定、妨碍行洪畅通；其工程建设方案未经有关水行政主管部门根据前述防洪要求审查同意的，建设单位不得开工建设。"
     supporting := [⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 27 "2"
        "前款工程设施需要占用河道、湖泊管理范围内土地，跨越河道、湖泊空间或者穿越河床的，建设单位应当经有关水行政主管部门对该工程设施建设的位置和界限审查批准后，方可依法办理开工手续", .relatedProvision, "三类空间关系另触发办理开工手续的限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "方案未经审查同意不得开工。占地、跨越、穿床任一成立即另查位置和界限的事先批准。"
     scopeNote := "第1款工程范围含等字，由外部核定。未核施工安排和各项技术要求。"
     externalFacts := ["工程归类、有关水行政主管部门的方案同意、三种空间关系及办理手续前位置和界限获批。"] },
   fun covered scheme land span bed prior =>
     let site := covered.and (land.or (span.or bed))
     (covered.and scheme.not, site, site.and prior.not)⟩

theorem site_trigger (c s l x b p : FactStatus) :
    (works.expected c s l x b p).2.2 = .established ↔
      (c = .established ∧ (l = .established ∨ x = .established ∨ b = .established)) ∧
      p = .negated := by
  cases p <;> simp [works, FactStatus.and_eq_established_iff, either, FactStatus.not]

theorem distinct_reviews (l x : FactStatus) :
    works.expected .established .established l x .established .negated =
      (.negated, .established, .established) ∧
    works.expected .established .negated l x .established .established =
      (.established, .established, .negated) := by
  cases l <;> cases x <;> decide

/-! ## 第32条，安全建设和直接受益者义务 -/

@[legal_model] def organizers : LegalModel (List OrgType) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 32 "1"
        "洪泛区、蓄滞洪区所在地的省、自治区、直辖市人民政府应当组织有关地区和部门"
     methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府共用地方人民政府类别，层级与所在地另核。"
     scopeNote := "仅定位组织安全建设的机关类别。" }, [localGovernmentType]⟩

@[legal_model] def organizerTerms : LegalModel.EnumerationMapping organizers :=
  { entries := [("省、自治区、直辖市人民政府", [localGovernmentType])] }

@[legal_model, legal_organization_use] def organizerRefs :
    OrganizationReferences organizerTerms := ⟨fun t => some (.organizationType t)⟩

/-- 就一地及当地居民，分别查制定计划、控制人口增长和有计划组织外迁的义务。
主体身份未证实时不对该主体下结论。 -/
@[legal_model] def safety : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 32 "1"
        "洪泛区、蓄滞洪区所在地的省、自治区、直辖市人民政府应当组织有关地区和部门，按照防洪规划的要求，制定洪泛区、蓄滞洪区安全建设计划，控制蓄滞洪区人口增长，对居住在经常使用的蓄滞洪区的居民，有计划地组织外迁，并采取其他必要的安全保护措施。"
     methods := [.literal]
     conclusion := "两区均须组织制定安全建设计划。人口控制限于蓄滞洪区，居民外迁再看经常使用。"
     scopeNote := "只查所在地省、自治区、直辖市人民政府的组织义务，不直接命令个人迁出。"
     externalFacts := ["所在地省级政府身份、当地是否洪泛区、是否蓄滞洪区、是否经常使用。"] },
   fun actor plain detention frequent =>
     if actor = .established then
       (plain.or detention, detention, detention.and frequent)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem organizer_unverified (actor p d f : FactStatus) (h : actor ≠ .established) :
    safety.expected actor p d f = (.undetermined, .undetermined, .undetermined) := by
  simp [safety, h]

theorem relocation (p d f : FactStatus) :
    (safety.expected .established p d f).2.2 = .established ↔
      d = .established ∧ f = .established := by
  simp [safety, FactStatus.and_eq_established_iff]

theorem plain_only (f : FactStatus) :
    safety.expected .established .established .negated f =
      (.established, .negated, .negated) := by cases f <;> rfl

/-- 补偿、救助义务的候选主体。 -/
@[legal_model, legal_non_action] inductive Beneficiary where
  | region | unit
  deriving DecidableEq

@[legal_model] def beneficiaries : LegalModel (List Beneficiary) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 32 "2"
        "因蓄滞洪区而直接受益的地区和单位，应当对蓄滞洪区承担国家规定的补偿、救助义务。"
     methods := [.literal]
     conclusion := "地区与单位是并列的主体类别。"
     scopeNote := "仅查直接受益者义务，不涉及建立制度的机关。" }, [.region, .unit]⟩

@[legal_model] def beneficiaryTerms : LegalModel.EnumerationMapping beneficiaries :=
  { entries := [("地区", [.region]), ("单位", [.unit])] }

@[legal_model] def assistance : LegalModel
    (Option Beneficiary → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := beneficiaries.reading.source
     methods := [.literal]
     conclusion := "对两类主体均须核受益源于该蓄滞洪区且具有直接性。"
     scopeNote := "未能归入两类的主体留待核定，不计算金额。"
     externalFacts := ["主体归类、因该区受益、受益关系的直接性。"] },
   fun who benefit direct => match who with
     | none => .undetermined
     | some _ => if benefit = .negated ∧ direct = .established then .undetermined
                 else benefit.and direct⟩

theorem assistance_scope (b d : FactStatus) (k : Beneficiary) :
    assistance.expected none b d = .undetermined ∧
    (assistance.expected (some k) b d = .established ↔ b = .established ∧ d = .established) ∧
    assistance.expected (some k) .negated .established = .undetermined := by
  cases b <;> cases d <;> simp [assistance, FactStatus.and]

/-! ## 第33条第1款，与第27条第1款联核 -/

/-- 评价与报告的履行材料。批准仅指有关水行政主管部门在开工前的审查批准。 -/
@[legal_model] structure Report where
  floodOnProject : FactStatus
  projectOnControl : FactStatus
  compiled : FactStatus
  defenses : FactStatus
  approved : FactStatus

/-- 依次输出义务触发、四项工作齐备、建设单位受开工禁令约束。 -/
@[legal_model] def assessment : LegalModel
    (FactStatus → FactStatus → FactStatus → Report → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 33 "1"
        "在洪泛区、蓄滞洪区内建设非防洪建设项目，应当就洪水对建设项目可能产生的影响和建设项目对防洪可能产生的影响作出评价，编制洪水影响评价报告，提出防御措施。洪水影响评价报告未经有关水行政主管部门审查批准的，建设单位不得开工建设。"
     methods := [.literal]
     conclusion := "任一区内非防洪建设均须双向评价、编制报告、提出防御措施。开工禁令另看报告批准。"
     scopeNote := "未编却称获批时，批准事实待核。材料内容与审批事实分查，不裁判审批效力。"
     externalFacts := ["洪泛区、蓄滞洪区、非防洪项目、两向评价、报告编制、提出措施及审查批准。"] },
   fun plain detention nonFlood r =>
     let duty := (plain.or detention).and nonFlood
     let complete := (r.floodOnProject.and r.projectOnControl).and (r.compiled.and r.defenses)
     let bar := if r.compiled = .negated ∧ r.approved = .established then
                  FactStatus.undetermined else r.approved.not
     (duty, duty.and complete, duty.and bar)⟩

theorem assessment_complete (p d n : FactStatus) (r : Report) :
    (assessment.expected p d n r).2.1 = .established ↔
      ((p = .established ∨ d = .established) ∧ n = .established) ∧
      (r.floodOnProject = .established ∧ r.projectOnControl = .established) ∧
      r.compiled = .established ∧ r.defenses = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff, either]

theorem report_bar (p d n : FactStatus) (r : Report) :
    (assessment.expected p d n r).2.2 = .established ↔
      ((p = .established ∨ d = .established) ∧ n = .established) ∧ r.approved = .negated := by
  rcases r with ⟨a,b,c,m,v⟩
  cases v <;> cases c <;>
    simp [assessment, FactStatus.and_eq_established_iff, either, FactStatus.not]

theorem conflicting_report (a b m : FactStatus) :
    assessment.expected .negated .established .established
      ⟨a,b,.negated,m,.established⟩ = (.established, .negated, .undetermined) := by
  cases a <;> cases b <;> rfl

/-- 同时属于两条的项目，方案同意与报告批准不能互相代替。 -/
theorem independent_bars (l x b p : FactStatus) :
    (works.expected .established .established l x b p).1 = .negated ∧
    assessment.expected .established .negated .established
      ⟨.established,.established,.established,.established,.negated⟩ =
      (.established, .established, .established) ∧
    (works.expected .established .negated l x b p).1 = .established ∧
    (assessment.expected .established .negated .established
      ⟨.established,.established,.established,.established,.established⟩).2.2 = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example (a b c m : FactStatus) :
    (assessment.expected .established .negated .established
      ⟨a,b,c,m,.undetermined⟩).2.2 = .undetermined := by cases c <;> rfl

-- 主引和转引的条款路径分别回归，避免把相邻条文误作同一规则。
example :
    [reserve.reading.source, objects.reading.source, reclamation.reading.source,
     riverReview.reading.source, works.reading.source, organizers.reading.source,
     safety.reading.source, beneficiaries.reading.source, assessment.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(16,"3"), (22,"2"), (23,"1"), (23,"2"), (27,"1"), (32,"1"), (32,"1"),
     (32,"2"), (33,"1")] := by rfl

example :
    (reserve.reading.supporting ++ works.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
    [(16,"4"), (27,"2")] := by rfl

example : organizerRefs.referent localGovernmentType =
    some (.organizationType localGovernmentType) := by rfl

/-! ## NormVerify 逐条原文—规则机器对照投影（第16、22、23、27、32、33条） -/

/-- 第16条第1款前段：县级以上人民政府划定规划保留区权限。 -/
@[legal_model, legal_non_action] inductive Art16p1Designate where
  | designatePlanningReserve
  deriving DecidableEq, Repr

@[legal_model] def art16p1DesignateScope : LegalModel (List Art16p1Designate) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 16) "1"
    "防洪规划确定的河道整治计划用地和规划建设的堤防用地范围内的土地，经土地管理部门和水行政主管部门会同有关地区核定，报经县级以上人民政府按照国务院规定的权限批准后，可以划定为规划保留区；").literalModel
    "经核定报批后县级以上人民政府可将规划用地划定为规划保留区。"
    "对应第16条第1款前段。"
    [.designatePlanningReserve]

@[legal_model] def art16p1DesignateMapping : LegalModel.EnumerationMapping art16p1DesignateScope :=
  art16p1DesignateScope.mapSingle "防洪规划确定的河道整治计划用地和规划建设的堤防用地范围内的土地，经土地管理部门和水行政主管部门会同有关地区核定，报经县级以上人民政府按照国务院规定的权限批准后，可以划定为规划保留区"

@[norm_projection] def art16p1DesignateProjection : LegalModel.EnumerationProjection art16p1DesignateScope :=
  art16p1DesignateMapping.statement .permission "县级以上人民政府"
    (decode := art16p1DesignateMapping.decodeWrapped "防洪规划确定的河道整治计划用地和规划建设的堤防用地范围内的土地，经土地管理部门和水行政主管部门会同有关地区核定，报经县级以上人民政府按照国务院规定的权限批准后，")
    (prerequisites :=
      ["防洪规划确定的河道整治计划用地和规划建设的堤防用地范围内的土地",
       "经土地管理部门和水行政主管部门会同有关地区核定",
       "报经县级以上人民政府按照国务院规定的权限批准"])

/-- 第16条第1款后段：涉及其他项目用地核定时征求意见义务。 -/
@[legal_model, legal_non_action] inductive Art16p1Consult where
  | consultRelevantDepartments
  deriving DecidableEq, Repr

@[legal_model] def art16p1ConsultScope : LegalModel (List Art16p1Consult) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 16) "1"
    "该规划保留区范围内的土地涉及其他项目用地的，有关土地管理部门和水行政主管部门核定时，应当征求有关部门的意见。").literalModel
    "规划保留区土地涉及其他项目用地时核定部门应当征求意见。"
    "对应第16条第1款后段。"
    [.consultRelevantDepartments]

@[legal_model] def art16p1ConsultMapping : LegalModel.EnumerationMapping art16p1ConsultScope :=
  art16p1ConsultScope.mapSingle "该规划保留区范围内的土地涉及其他项目用地的，有关土地管理部门和水行政主管部门核定时，应当征求有关部门的意见"

@[norm_projection] def art16p1ConsultProjection : LegalModel.EnumerationProjection art16p1ConsultScope :=
  art16p1ConsultMapping.statement .duty "有关土地管理部门和水行政主管部门"
    (decode := art16p1ConsultMapping.decodeExact
      "核定时应当征求有关部门的意见"
      "该规划保留区范围内的土地涉及其他项目用地的，有关土地管理部门和水行政主管部门核定时，应当征求有关部门的意见")
    (prerequisites := ["规划保留区范围内的土地涉及其他项目用地"])

/-- 第16条第2款：划定规划保留区后公告义务。 -/
@[legal_model, legal_non_action] inductive Art16p2Notice where
  | announcePlanningReserve
  deriving DecidableEq, Repr

@[legal_model] def art16p2Scope : LegalModel (List Art16p2Notice) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 16) "2"
    "规划保留区依照前款规定划定后，应当公告。").literalModel
    "规划保留区划定后应当公告。"
    "对应第16条第2款。"
    [.announcePlanningReserve]

@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Scope :=
  art16p2Scope.mapSingle "规划保留区依照前款规定划定后，应当公告"

@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Scope :=
  art16p2Mapping.statement .duty "划定规划保留区的机关"
    (decode := art16p2Mapping.decodeWrapped "规划保留区依照前款规定划定后，")
    (prerequisites := ["规划保留区依照前款规定划定后"])

/-- 第16条第3款前段：规划保留区内不得建设与防洪无关工矿工程设施。 -/
@[legal_model, legal_non_action] inductive Art16p3Ban where
  | forbidUnrelatedIndustrialMining
  deriving DecidableEq, Repr

@[legal_model] def art16p3BanScope : LegalModel (List Art16p3Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 16) "3"
    "前款规划保留区内不得建设与防洪无关的工矿工程设施；").literalModel
    "前款规划保留区内不得建设与防洪无关的工矿工程设施。"
    "对应第16条第3款前段。"
    [.forbidUnrelatedIndustrialMining]

@[legal_model] def art16p3BanMapping : LegalModel.EnumerationMapping art16p3BanScope :=
  art16p3BanScope.mapSingle "前款规划保留区内不得建设与防洪无关的工矿工程设施"

@[norm_projection] def art16p3BanProjection : LegalModel.EnumerationProjection art16p3BanScope :=
  art16p3BanMapping.statement .prohibition "任何单位"
    (decode := art16p3BanMapping.decodeWrapped "前款规划保留区内")
    (prerequisites := ["前款规划保留区内"])

/-- 第16条第3款后段：特殊情况下国家工矿建设项目占地报批与征求意见程序。 -/
@[legal_model, legal_non_action] inductive Art16p3Proc where
  | submitAndConsultWaterAuthority
  deriving DecidableEq, Repr

@[legal_model] def art16p3ProcScope : LegalModel (List Art16p3Proc) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 16) "3"
    "在特殊情况下，国家工矿建设项目确需占用前款规划保留区内的土地的，应当按照国家规定的基本建设程序报请批准，并征求有关水行政主管部门的意见。").literalModel
    "特殊情况下国家工矿建设项目确需占用规划保留区土地须报批并征求水行政主管部门意见。"
    "对应第16条第3款后段。"
    [.submitAndConsultWaterAuthority]

@[legal_model] def art16p3ProcMapping : LegalModel.EnumerationMapping art16p3ProcScope :=
  art16p3ProcScope.mapSingle "在特殊情况下，国家工矿建设项目确需占用前款规划保留区内的土地的，应当按照国家规定的基本建设程序报请批准，并征求有关水行政主管部门的意见"

@[norm_projection] def art16p3ProcProjection : LegalModel.EnumerationProjection art16p3ProcScope :=
  art16p3ProcMapping.statement .procedure "国家工矿建设项目单位"
    (decode := art16p3ProcMapping.decodeWrapped "在特殊情况下，国家工矿建设项目确需占用前款规划保留区内的土地的，")
    (prerequisites := ["在特殊情况下，国家工矿建设项目确需占用前款规划保留区内的土地"])

/-- 第16条第4款：人工排洪道用地划定为规划保留区并适用前款。 -/
@[legal_model, legal_non_action] inductive Art16p4Channel where
  | designateArtificialFloodChannel
  deriving DecidableEq, Repr

@[legal_model] def art16p4Scope : LegalModel (List Art16p4Channel) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 16) "4"
    "防洪规划确定的扩大或者开辟的人工排洪道用地范围内的土地，经省级以上人民政府土地管理部门和水行政主管部门会同有关部门、有关地区核定，报省级以上人民政府按照国务院规定的权限批准后，可以划定为规划保留区，适用前款规定。").literalModel
    "人工排洪道用地经核定报省级以上人民政府批准后可划定为规划保留区并适用前款。"
    "对应第16条第4款。"
    [.designateArtificialFloodChannel]

@[legal_model] def art16p4Mapping : LegalModel.EnumerationMapping art16p4Scope :=
  art16p4Scope.mapSingle "防洪规划确定的扩大或者开辟的人工排洪道用地范围内的土地，经省级以上人民政府土地管理部门和水行政主管部门会同有关部门、有关地区核定，报省级以上人民政府按照国务院规定的权限批准后，可以划定为规划保留区，适用前款规定"

@[norm_projection] def art16p4Projection : LegalModel.EnumerationProjection art16p4Scope :=
  art16p4Mapping.statement .permission "省级以上人民政府"
    (decode := art16p4Mapping.decodeWrapped "防洪规划确定的扩大或者开辟的人工排洪道用地范围内的土地，经省级以上人民政府土地管理部门和水行政主管部门会同有关部门、有关地区核定，报省级以上人民政府按照国务院规定的权限批准后，")
    (prerequisites :=
      ["防洪规划确定的扩大或者开辟的人工排洪道用地范围内的土地",
       "经省级以上人民政府土地管理部门和水行政主管部门会同有关部门、有关地区核定",
       "报省级以上人民政府按照国务院规定的权限批准"])

/-- 第22条第1款：河道湖泊管理范围土地与岸线利用应符合行洪输水要求。 -/
@[legal_model, legal_non_action] inductive Art22p1Duty where
  | conformToFloodAndWaterTransfer
  deriving DecidableEq, Repr

@[legal_model] def art22p1Scope : LegalModel (List Art22p1Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 22) "1"
    "河道、湖泊管理范围内的土地和岸线的利用，应当符合行洪、输水的要求。").literalModel
    "河道湖泊管理范围内土地和岸线的利用应当符合行洪输水要求。"
    "对应第22条第1款。"
    [.conformToFloodAndWaterTransfer]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Scope :=
  art22p1Scope.mapSingle "河道、湖泊管理范围内的土地和岸线的利用，应当符合行洪、输水的要求"

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Scope :=
  art22p1Mapping.statement .duty "利用河道、湖泊管理范围内土地和岸线的单位或个人"
    (decode := art22p1Mapping.decodeWrapped "河道、湖泊管理范围内的土地和岸线的利用，")

/-- 第22条第2款：禁止在河道湖泊管理范围内建设阻洪建筑、倾倒渣土等活动。 -/
@[legal_model, legal_non_action] inductive Art22p2Ban where
  | forbidChannelObstructionAndDumping
  deriving DecidableEq, Repr

@[legal_model] def art22p2Scope : LegalModel (List Art22p2Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 22) "2"
    "禁止在河道、湖泊管理范围内建设妨碍行洪的建筑物、构筑物，倾倒垃圾、渣土，从事影响河势稳定、危害河岸堤防安全和其他妨碍河道行洪的活动。").literalModel
    "禁止在河道湖泊管理范围内建设妨碍行洪建筑、倾倒垃圾渣土及从事其他妨碍行洪活动。"
    "对应第22条第2款全文。"
    [.forbidChannelObstructionAndDumping]

@[legal_model] def art22p2Mapping : LegalModel.EnumerationMapping art22p2Scope :=
  art22p2Scope.mapSingle "禁止在河道、湖泊管理范围内建设妨碍行洪的建筑物、构筑物，倾倒垃圾、渣土，从事影响河势稳定、危害河岸堤防安全和其他妨碍河道行洪的活动"

@[norm_projection] def art22p2Projection : LegalModel.EnumerationProjection art22p2Scope :=
  art22p2Mapping.statement .prohibition "任何单位或个人"

/-- 第22条第3款：禁止在行洪河道内种植阻碍行洪的林木和高秆作物。 -/
@[legal_model, legal_non_action] inductive Art22p3Ban where
  | forbidObstructingTreesAndTallCrops
  deriving DecidableEq, Repr

@[legal_model] def art22p3Scope : LegalModel (List Art22p3Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 22) "3"
    "禁止在行洪河道内种植阻碍行洪的林木和高秆作物。").literalModel
    "禁止在行洪河道内种植阻碍行洪的林木和高秆作物。"
    "对应第22条第3款。"
    [.forbidObstructingTreesAndTallCrops]

@[legal_model] def art22p3Mapping : LegalModel.EnumerationMapping art22p3Scope :=
  art22p3Scope.mapSingle "禁止在行洪河道内种植阻碍行洪的林木和高秆作物"

@[norm_projection] def art22p3Projection : LegalModel.EnumerationProjection art22p3Scope :=
  art22p3Mapping.statement .prohibition "任何单位或个人"

/-- 第22条第4款前句：危及堤岸安全河段限定航速义务。 -/
@[legal_model, legal_non_action] inductive Art22p4Speed where
  | limitVesselSpeed
  deriving DecidableEq, Repr

@[legal_model] def art22p4SpeedScope : LegalModel (List Art22p4Speed) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 22) "4"
    "在船舶航行可能危及堤岸安全的河段，应当限定航速。").literalModel
    "船舶航行可能危及堤岸安全的河段应当限定航速。"
    "对应第22条第4款第1句。"
    [.limitVesselSpeed]

@[legal_model] def art22p4SpeedMapping : LegalModel.EnumerationMapping art22p4SpeedScope :=
  art22p4SpeedScope.mapSingle "在船舶航行可能危及堤岸安全的河段，应当限定航速"

@[norm_projection] def art22p4SpeedProjection : LegalModel.EnumerationProjection art22p4SpeedScope :=
  art22p4SpeedMapping.statement .duty "船舶航行单位或个人"
    (decode := art22p4SpeedMapping.decodeWrapped "在船舶航行可能危及堤岸安全的河段，")
    (prerequisites := ["在船舶航行可能危及堤岸安全的河段"])

/-- 第22条第4款后句：交通与水行政主管部门商定设置限速标志程序。 -/
@[legal_model, legal_non_action] inductive Art22p4Sign where
  | installSpeedLimitSigns
  deriving DecidableEq, Repr

@[legal_model] def art22p4SignScope : LegalModel (List Art22p4Sign) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 22) "4"
    "限定航速的标志，由交通主管部门与水行政主管部门商定后设置。").literalModel
    "限定航速标志由交通主管部门与水行政主管部门商定后设置。"
    "对应第22条第4款第2句。"
    [.installSpeedLimitSigns]

@[legal_model] def art22p4SignMapping : LegalModel.EnumerationMapping art22p4SignScope :=
  art22p4SignScope.mapSingle "限定航速的标志，由交通主管部门与水行政主管部门商定后设置"

@[norm_projection] def art22p4SignProjection : LegalModel.EnumerationProjection art22p4SignScope :=
  art22p4SignMapping.statement .procedure "交通主管部门与水行政主管部门"
    (decode := art22p4SignMapping.decodeExact
      "商定后设置限定航速的标志"
      "限定航速的标志，由交通主管部门与水行政主管部门商定后设置")

/-- 第23条第1款前句：禁止围湖造地。 -/
@[legal_model, legal_non_action] inductive Art23p1Ban where
  | forbidLakeReclamation
  deriving DecidableEq, Repr

@[legal_model] def art23p1BanScope : LegalModel (List Art23p1Ban) :=
  ⟨reclamation.reading, [.forbidLakeReclamation]⟩

@[legal_model] def art23p1BanMapping : LegalModel.EnumerationMapping art23p1BanScope :=
  art23p1BanScope.mapSingle "禁止围湖造地"

@[norm_projection] def art23p1BanProjection : LegalModel.EnumerationProjection art23p1BanScope :=
  art23p1BanMapping.statement .prohibition "任何单位或个人"

/-- 第23条第1款后句：已围垦湖泊的治理与退地还湖义务。 -/
@[legal_model, legal_non_action] inductive Art23p1Restore where
  | remediateAndReturnLake
  deriving DecidableEq, Repr

@[legal_model] def art23p1RestoreScope : LegalModel (List Art23p1Restore) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 23) "1"
    "已经围垦的，应当按照国家规定的防洪标准进行治理，有计划地退地还湖。").literalModel
    "已经围垦的应当按防洪标准治理并有计划地退地还湖。"
    "对应第23条第1款第2句。"
    [.remediateAndReturnLake]

@[legal_model] def art23p1RestoreMapping : LegalModel.EnumerationMapping art23p1RestoreScope :=
  art23p1RestoreScope.mapSingle "已经围垦的，应当按照国家规定的防洪标准进行治理，有计划地退地还湖"

@[norm_projection] def art23p1RestoreProjection : LegalModel.EnumerationProjection art23p1RestoreScope :=
  art23p1RestoreMapping.statement .duty "已经围垦的单位或个人"
    (decode := art23p1RestoreMapping.decodeWrapped "已经围垦的，")
    (prerequisites := ["已经围垦"])

/-- 第23条第2款前句：禁止围垦河道。 -/
@[legal_model, legal_non_action] inductive Art23p2Ban where
  | forbidRiverReclamation
  deriving DecidableEq, Repr

@[legal_model] def art23p2BanScope : LegalModel (List Art23p2Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 23) "2"
    "禁止围垦河道。").literalModel
    "禁止围垦河道。"
    "对应第23条第2款第1句。"
    [.forbidRiverReclamation]

@[legal_model] def art23p2BanMapping : LegalModel.EnumerationMapping art23p2BanScope :=
  art23p2BanScope.mapSingle "禁止围垦河道"

@[norm_projection] def art23p2BanProjection : LegalModel.EnumerationProjection art23p2BanScope :=
  art23p2BanMapping.statement .prohibition "任何单位或个人"

/-- 第23条第2款后句：确需围垦河道的科学论证、确认与报批程序。 -/
@[legal_model, legal_non_action] inductive Art23p2Proc where
  | studyConfirmAndApproveRiverReclamation
  deriving DecidableEq, Repr

@[legal_model] def art23p2ProcScope : LegalModel (List Art23p2Proc) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 23) "2"
    "确需围垦的，应当进行科学论证，经水行政主管部门确认不妨碍行洪、输水后，报省级以上人民政府批准。").literalModel
    "确需围垦河道的应当科学论证、经水行政主管部门确认后报省级以上人民政府批准。"
    "对应第23条第2款第2句。"
    [.studyConfirmAndApproveRiverReclamation]

@[legal_model] def art23p2ProcMapping : LegalModel.EnumerationMapping art23p2ProcScope :=
  art23p2ProcScope.mapSingle "确需围垦的，应当进行科学论证，经水行政主管部门确认不妨碍行洪、输水后，报省级以上人民政府批准"

@[norm_projection] def art23p2ProcProjection : LegalModel.EnumerationProjection art23p2ProcScope :=
  art23p2ProcMapping.statement .procedure "确需围垦河道的单位"
    (decode := art23p2ProcMapping.decodeWrapped "确需围垦的，")
    (prerequisites := ["确需围垦河道"])

/-- 第27条第1款前段：涉河工程设施应当符合防洪标准及技术要求。 -/
@[legal_model, legal_non_action] inductive Art27p1Std where
  | meetFloodStandardsAndSafety
  deriving DecidableEq, Repr

@[legal_model] def art27p1StdScope : LegalModel (List Art27p1Std) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 27) "1"
    "建设跨河、穿河、穿堤、临河的桥梁、码头、道路、渡口、管道、缆线、取水、排水等工程设施，应当符合防洪标准、岸线规划、航运要求和其他技术要求，不得危害堤防安全、影响河势稳定、妨碍行洪畅通；").literalModel
    "涉河工程设施应当符合防洪标准与技术要求并不得危害堤防安全或妨碍行洪。"
    "对应第27条第1款前段。"
    [.meetFloodStandardsAndSafety]

@[legal_model] def art27p1StdMapping : LegalModel.EnumerationMapping art27p1StdScope :=
  art27p1StdScope.mapSingle "建设跨河、穿河、穿堤、临河的桥梁、码头、道路、渡口、管道、缆线、取水、排水等工程设施，应当符合防洪标准、岸线规划、航运要求和其他技术要求，不得危害堤防安全、影响河势稳定、妨碍行洪畅通"

@[norm_projection] def art27p1StdProjection : LegalModel.EnumerationProjection art27p1StdScope :=
  art27p1StdMapping.statement .duty "建设单位"
    (decode := art27p1StdMapping.decodeExact
      "工程设施应当符合防洪标准、岸线规划、航运要求和其他技术要求，不得危害堤防安全、影响河势稳定、妨碍行洪畅通"
      "建设跨河、穿河、穿堤、临河的桥梁、码头、道路、渡口、管道、缆线、取水、排水等工程设施，应当符合防洪标准、岸线规划、航运要求和其他技术要求，不得危害堤防安全、影响河势稳定、妨碍行洪畅通")
    (prerequisites := ["建设跨河、穿河、穿堤、临河的桥梁、码头、道路、渡口、管道、缆线、取水、排水等工程设施"])

/-- 第27条第1款后段：工程建设方案未经审查同意不得开工建设。 -/
@[legal_model, legal_non_action] inductive Art27p1Ban where
  | forbidStartWithoutSchemeApproval
  deriving DecidableEq, Repr

@[legal_model] def art27p1BanScope : LegalModel (List Art27p1Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 27) "1"
    "其工程建设方案未经有关水行政主管部门根据前述防洪要求审查同意的，建设单位不得开工建设。").literalModel
    "工程建设方案未经有关水行政主管部门审查同意的建设单位不得开工建设。"
    "对应第27条第1款后段。"
    [.forbidStartWithoutSchemeApproval]

@[legal_model] def art27p1BanMapping : LegalModel.EnumerationMapping art27p1BanScope :=
  art27p1BanScope.mapSingle "其工程建设方案未经有关水行政主管部门根据前述防洪要求审查同意的，建设单位不得开工建设"

@[norm_projection] def art27p1BanProjection : LegalModel.EnumerationProjection art27p1BanScope :=
  art27p1BanMapping.statement .prohibition "建设单位"
    (decode := art27p1BanMapping.decodeWrapped "其工程建设方案未经有关水行政主管部门根据前述防洪要求审查同意的，建设单位")
    (prerequisites := ["工程建设方案未经有关水行政主管部门根据前述防洪要求审查同意"])

/-- 第27条第2款前段：占用跨越穿越河床工程位置和界限审查批准义务。 -/
@[legal_model, legal_non_action] inductive Art27p2Site where
  | obtainLocationBoundaryApproval
  deriving DecidableEq, Repr

@[legal_model] def art27p2SiteScope : LegalModel (List Art27p2Site) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 27) "2"
    "前款工程设施需要占用河道、湖泊管理范围内土地，跨越河道、湖泊空间或者穿越河床的，建设单位应当经有关水行政主管部门对该工程设施建设的位置和界限审查批准后，方可依法办理开工手续；").literalModel
    "占用河湖土地或跨越穿越河床的工程须经位置和界限审查批准后方可办理开工手续。"
    "对应第27条第2款前段。"
    [.obtainLocationBoundaryApproval]

@[legal_model] def art27p2SiteMapping : LegalModel.EnumerationMapping art27p2SiteScope :=
  art27p2SiteScope.mapSingle "前款工程设施需要占用河道、湖泊管理范围内土地，跨越河道、湖泊空间或者穿越河床的，建设单位应当经有关水行政主管部门对该工程设施建设的位置和界限审查批准后，方可依法办理开工手续"

@[norm_projection] def art27p2SiteProjection : LegalModel.EnumerationProjection art27p2SiteScope :=
  art27p2SiteMapping.statement .duty "建设单位"
    (decode := art27p2SiteMapping.decodeWrapped "前款工程设施需要占用河道、湖泊管理范围内土地，跨越河道、湖泊空间或者穿越河床的，建设单位")
    (prerequisites := ["工程设施需要占用河道、湖泊管理范围内土地，跨越河道、湖泊空间或者穿越河床"])

/-- 第27条第2款后段：按批准位置和界限施工义务。 -/
@[legal_model, legal_non_action] inductive Art27p2Build where
  | constructWithinApprovedBoundary
  deriving DecidableEq, Repr

@[legal_model] def art27p2BuildScope : LegalModel (List Art27p2Build) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 27) "2"
    "安排施工时，应当按照水行政主管部门审查批准的位置和界限进行。").literalModel
    "安排施工时应当按照水行政主管部门审查批准的位置和界限进行。"
    "对应第27条第2款后段。"
    [.constructWithinApprovedBoundary]

@[legal_model] def art27p2BuildMapping : LegalModel.EnumerationMapping art27p2BuildScope :=
  art27p2BuildScope.mapSingle "安排施工时，应当按照水行政主管部门审查批准的位置和界限进行"

@[norm_projection] def art27p2BuildProjection : LegalModel.EnumerationProjection art27p2BuildScope :=
  art27p2BuildMapping.statement .duty "建设单位"
    (decode := art27p2BuildMapping.decodeExact
      "应当按照水行政主管部门审查批准的位置和界限进行施工"
      "安排施工时，应当按照水行政主管部门审查批准的位置和界限进行")
    (prerequisites := ["安排施工时"])

/-- 第32条第1款：省级政府组织洪泛区、蓄滞洪区安全建设计划与外迁义务。 -/
@[legal_model, legal_non_action] inductive Art32p1Duty where
  | organizeSafetyPlanAndRelocation
  deriving DecidableEq, Repr

@[legal_model] def art32p1Scope : LegalModel (List Art32p1Duty) :=
  ⟨safety.reading, [.organizeSafetyPlanAndRelocation]⟩

@[legal_model] def art32p1Mapping : LegalModel.EnumerationMapping art32p1Scope :=
  art32p1Scope.mapSingle "洪泛区、蓄滞洪区所在地的省、自治区、直辖市人民政府应当组织有关地区和部门，按照防洪规划的要求，制定洪泛区、蓄滞洪区安全建设计划，控制蓄滞洪区人口增长，对居住在经常使用的蓄滞洪区的居民，有计划地组织外迁，并采取其他必要的安全保护措施"

@[norm_projection] def art32p1Projection : LegalModel.EnumerationProjection art32p1Scope :=
  art32p1Mapping.statement .duty "洪泛区、蓄滞洪区所在地的省、自治区、直辖市人民政府"
    (decode := art32p1Mapping.decodeWrapped "洪泛区、蓄滞洪区所在地的省、自治区、直辖市人民政府应当")

/-- 第32条第2款前句：直接受益地区和单位承担补偿救助义务。 -/
@[legal_model, legal_non_action] inductive Art32p2Beneficiary where
  | bearCompensationAndReliefDuty
  deriving DecidableEq, Repr

@[legal_model] def art32p2BeneficiaryScope : LegalModel (List Art32p2Beneficiary) :=
  ⟨beneficiaries.reading, [.bearCompensationAndReliefDuty]⟩

@[legal_model] def art32p2BeneficiaryMapping : LegalModel.EnumerationMapping art32p2BeneficiaryScope :=
  art32p2BeneficiaryScope.mapSingle "因蓄滞洪区而直接受益的地区和单位，应当对蓄滞洪区承担国家规定的补偿、救助义务"

@[norm_projection] def art32p2BeneficiaryProjection : LegalModel.EnumerationProjection art32p2BeneficiaryScope :=
  art32p2BeneficiaryMapping.statement .duty "因蓄滞洪区而直接受益的地区和单位"
    (decode := art32p2BeneficiaryMapping.decodeWrapped "因蓄滞洪区而直接受益的地区和单位，")

/-- 第32条第2款后句：国务院和有关省级政府建立扶持补偿救助制度义务。 -/
@[legal_model, legal_non_action] inductive Art32p2System where
  | establishSupportAndReliefSystem
  deriving DecidableEq, Repr

@[legal_model] def art32p2SystemScope : LegalModel (List Art32p2System) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 32) "2"
    "国务院和有关的省、自治区、直辖市人民政府应当建立对蓄滞洪区的扶持和补偿、救助制度。").literalModel
    "国务院和有关省级政府应当建立对蓄滞洪区的扶持和补偿救助制度。"
    "对应第32条第2款第2句。"
    [.establishSupportAndReliefSystem]

@[legal_model] def art32p2SystemMapping : LegalModel.EnumerationMapping art32p2SystemScope :=
  art32p2SystemScope.mapSingle "国务院和有关的省、自治区、直辖市人民政府应当建立对蓄滞洪区的扶持和补偿、救助制度"

@[norm_projection] def art32p2SystemProjection : LegalModel.EnumerationProjection art32p2SystemScope :=
  art32p2SystemMapping.statement .duty "国务院和有关的省、自治区、直辖市人民政府"
    (decode := art32p2SystemMapping.decodeWrapped "国务院和有关的省、自治区、直辖市人民政府")

/-- 第32条第3款：制定洪泛区、蓄滞洪区安全建设及扶持补偿救助办法权限。 -/
@[legal_model, legal_non_action] inductive Art32p3Rules where
  | formulateManagementAndReliefRules
  deriving DecidableEq, Repr

@[legal_model] def art32p3Scope : LegalModel (List Art32p3Rules) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 32) "3"
    "国务院和有关的省、自治区、直辖市人民政府可以制定洪泛区、蓄滞洪区安全建设管理办法以及对蓄滞洪区的扶持和补偿、救助办法。").literalModel
    "国务院和有关省级政府可以制定安全建设管理及扶持补偿救助办法。"
    "对应第32条第3款。"
    [.formulateManagementAndReliefRules]

@[legal_model] def art32p3Mapping : LegalModel.EnumerationMapping art32p3Scope :=
  art32p3Scope.mapSingle "国务院和有关的省、自治区、直辖市人民政府可以制定洪泛区、蓄滞洪区安全建设管理办法以及对蓄滞洪区的扶持和补偿、救助办法"

@[norm_projection] def art32p3Projection : LegalModel.EnumerationProjection art32p3Scope :=
  art32p3Mapping.statement .permission "国务院和有关的省、自治区、直辖市人民政府"
    (decode := art32p3Mapping.decodeWrapped "国务院和有关的省、自治区、直辖市人民政府")

/-- 第33条第1款前句：洪泛区蓄滞洪区非防洪建设项目洪水影响评价报告义务。 -/
@[legal_model, legal_non_action] inductive Art33p1Eval where
  | evaluateAndCompileFloodImpactReport
  deriving DecidableEq, Repr

@[legal_model] def art33p1EvalScope : LegalModel (List Art33p1Eval) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 33) "1"
    "在洪泛区、蓄滞洪区内建设非防洪建设项目，应当就洪水对建设项目可能产生的影响和建设项目对防洪可能产生的影响作出评价，编制洪水影响评价报告，提出防御措施。").literalModel
    "在洪泛区蓄滞洪区建设非防洪项目须作出双向评价、编制报告并提出防御措施。"
    "对应第33条第1款第1句。"
    [.evaluateAndCompileFloodImpactReport]

@[legal_model] def art33p1EvalMapping : LegalModel.EnumerationMapping art33p1EvalScope :=
  art33p1EvalScope.mapSingle "在洪泛区、蓄滞洪区内建设非防洪建设项目，应当就洪水对建设项目可能产生的影响和建设项目对防洪可能产生的影响作出评价，编制洪水影响评价报告，提出防御措施"

@[norm_projection] def art33p1EvalProjection : LegalModel.EnumerationProjection art33p1EvalScope :=
  art33p1EvalMapping.statement .duty "建设单位"
    (decode := art33p1EvalMapping.decodeWrapped "在洪泛区、蓄滞洪区内建设非防洪建设项目，")
    (prerequisites := ["在洪泛区、蓄滞洪区内建设非防洪建设项目"])

/-- 第33条第1款后句：评价报告未经批准不得开工建设。 -/
@[legal_model, legal_non_action] inductive Art33p1Ban where
  | forbidStartWithoutReportApproval
  deriving DecidableEq, Repr

@[legal_model] def art33p1BanScope : LegalModel (List Art33p1Ban) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 33) "1"
    "洪水影响评价报告未经有关水行政主管部门审查批准的，建设单位不得开工建设。").literalModel
    "洪水影响评价报告未经水行政主管部门审查批准的不得开工建设。"
    "对应第33条第1款第2句。"
    [.forbidStartWithoutReportApproval]

@[legal_model] def art33p1BanMapping : LegalModel.EnumerationMapping art33p1BanScope :=
  art33p1BanScope.mapSingle "洪水影响评价报告未经有关水行政主管部门审查批准的，建设单位不得开工建设"

@[norm_projection] def art33p1BanProjection : LegalModel.EnumerationProjection art33p1BanScope :=
  art33p1BanMapping.statement .prohibition "建设单位"
    (decode := art33p1BanMapping.decodeWrapped "洪水影响评价报告未经有关水行政主管部门审查批准的，建设单位")
    (prerequisites := ["洪水影响评价报告未经有关水行政主管部门审查批准"])

/-- 第33条第2款前句：蓄滞洪区重点设施评价报告应含自安排防洪避洪方案。 -/
@[legal_model, legal_non_action] inductive Art33p2Plan where
  | includeSelfArrangedFloodAvoidancePlan
  deriving DecidableEq, Repr

@[legal_model] def art33p2PlanScope : LegalModel (List Art33p2Plan) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 33) "2"
    "在蓄滞洪区内建设的油田、铁路、公路、矿山、电厂、电信设施和管道，其洪水影响评价报告应当包括建设单位自行安排的防洪避洪方案。").literalModel
    "蓄滞洪区内重点基础设施评价报告应包含建设单位自行安排的防洪避洪方案。"
    "对应第33条第2款第1句。"
    [.includeSelfArrangedFloodAvoidancePlan]

@[legal_model] def art33p2PlanMapping : LegalModel.EnumerationMapping art33p2PlanScope :=
  art33p2PlanScope.mapSingle "在蓄滞洪区内建设的油田、铁路、公路、矿山、电厂、电信设施和管道，其洪水影响评价报告应当包括建设单位自行安排的防洪避洪方案"

@[norm_projection] def art33p2PlanProjection : LegalModel.EnumerationProjection art33p2PlanScope :=
  art33p2PlanMapping.statement .duty "建设单位"
    (decode := art33p2PlanMapping.decodeWrapped "在蓄滞洪区内建设的油田、铁路、公路、矿山、电厂、电信设施和管道，其")
    (prerequisites := ["在蓄滞洪区内建设的油田、铁路、公路、矿山、电厂、电信设施和管道"])

/-- 第33条第2款后句：投入生产使用时防洪工程设施验收义务。 -/
@[legal_model, legal_non_action] inductive Art33p2Accept where
  | passFloodFacilityAcceptance
  deriving DecidableEq, Repr

@[legal_model] def art33p2AcceptScope : LegalModel (List Art33p2Accept) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 33) "2"
    "建设项目投入生产或者使用时，其防洪工程设施应当经水行政主管部门验收。").literalModel
    "建设项目投入生产或使用时其防洪工程设施应当经水行政主管部门验收。"
    "对应第33条第2款第2句。"
    [.passFloodFacilityAcceptance]

@[legal_model] def art33p2AcceptMapping : LegalModel.EnumerationMapping art33p2AcceptScope :=
  art33p2AcceptScope.mapSingle "建设项目投入生产或者使用时，其防洪工程设施应当经水行政主管部门验收"

@[norm_projection] def art33p2AcceptProjection : LegalModel.EnumerationProjection art33p2AcceptScope :=
  art33p2AcceptMapping.statement .duty "建设单位"
    (decode := art33p2AcceptMapping.decodeWrapped "建设项目投入生产或者使用时，其")
    (prerequisites := ["建设项目投入生产或者使用时"])

/-- 第33条第3款：蓄滞洪区内建造房屋应采用平顶式结构。 -/
@[legal_model, legal_non_action] inductive Art33p3Roof where
  | adoptFlatRoofStructure
  deriving DecidableEq, Repr

@[legal_model] def art33p3Scope : LegalModel (List Art33p3Roof) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_028", "2016-07-02"⟩ (.ordinary 33) "3"
    "在蓄滞洪区内建造房屋应当采用平顶式结构。").literalModel
    "在蓄滞洪区内建造房屋应当采用平顶式结构。"
    "对应第33条第3款。"
    [.adoptFlatRoofStructure]

@[legal_model] def art33p3Mapping : LegalModel.EnumerationMapping art33p3Scope :=
  art33p3Scope.mapSingle "在蓄滞洪区内建造房屋应当采用平顶式结构"

@[norm_projection] def art33p3Projection : LegalModel.EnumerationProjection art33p3Scope :=
  art33p3Mapping.statement .duty "建设单位"
    (decode := art33p3Mapping.decodeWrapped "在蓄滞洪区内")
    (prerequisites := ["在蓄滞洪区内建造房屋"])

end CnLaw.Semantics.FloodControl.Management
