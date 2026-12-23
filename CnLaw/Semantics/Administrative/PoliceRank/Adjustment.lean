import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国人民警察警衔条例（2009年8月27日修正施行）
第7条第1款定衔序，第8、9条定新职幅度，第16条、第20条第一句分别确定应达的下限、上限。
按中山法院网所载正文核对，列项保持法定换行。限已核定的人民警察、现衔和新职，
只算应调整目标，不断言已培训、获批或实际授衔。第7条第2款的冠称不作等级输入。
-/

namespace CnLaw.Semantics.Administrative.PoliceRank.Adjustment
open CnLaw CnLaw.Organization

/-- 第7条第一款的全部衔级，按高至低排列。 -/
@[legal_model, legal_non_action] inductive Rank where
  | «总警监» | «副总警监»
  | «一级警监» | «二级警监» | «三级警监»
  | «一级警督» | «二级警督» | «三级警督»
  | «一级警司» | «二级警司» | «三级警司»
  | «一级警员» | «二级警员»
  deriving DecidableEq, Repr

/-- 数值越大衔级越高，数字仅用于比较。 -/
@[legal_model] def level : Rank → Nat
  | .«总警监» => 13
  | .«副总警监» => 12
  | .«一级警监» => 11
  | .«二级警监» => 10
  | .«三级警监» => 9
  | .«一级警督» => 8
  | .«二级警督» => 7
  | .«三级警督» => 6
  | .«一级警司» => 5
  | .«二级警司» => 4
  | .«三级警司» => 3
  | .«一级警员» => 2
  | .«二级警员» => 1

@[legal_source] def art7 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_017", "2009-08-27", 7, "1"⟩
  quotation := "人民警察警衔设下列五等十三级：\n（一）总警监、副总警监；\n（二）警监：一级、二级、三级；\n（三）警督：一级、二级、三级；\n（四）警司：一级、二级、三级；\n（五）警员：一级、二级。"

@[legal_model] def rankOrder : LegalModel (Rank → Nat) :=
  ⟨{ source := art7, methods := [.literal, .systematic]
     conclusion := "按列举次序及各等内的级别比较高低，同等内一级高于二级。"
     scopeNote := "只比较本条例衔级，不判定职务隶属。"
     assumptions := ["以1至13从低至高编码。"] }, level⟩

/-- 不同衔级不能因数字编码被视为同级。 -/
theorem level_injective (r s : Rank) : level r = level s ↔ r = s := by
  cases r <;> cases s <;> decide

/-- 前十项按第8条顺序（厅、处、科含相应局级，科员含警长，办事员含警员），
后三项为第9条专业技术职务。 -/
@[legal_model, legal_non_action] inductive Post where
  | «部正» | «部副» | «厅正» | «厅副» | «处正» | «处副» | «科正» | «科副» | «科员» | «办事员»
  | «高级技术» | «中级技术» | «初级技术»
  deriving DecidableEq, Repr

/-- 每对依次给出最低、最高警衔，单衔职务两端相同。 -/
@[legal_model] def band : Post → Rank × Rank
  | .«部正» => (.«总警监», .«总警监»)
  | .«部副» => (.«副总警监», .«副总警监»)
  | .«厅正» => (.«二级警监», .«一级警监»)
  | .«厅副» => (.«三级警监», .«二级警监»)
  | .«处正» => (.«二级警督», .«三级警监»)
  | .«处副» => (.«三级警督», .«一级警督»)
  | .«科正» => (.«一级警司», .«一级警督»)
  | .«科副» => (.«二级警司», .«二级警督»)
  | .«科员» => (.«三级警司», .«三级警督»)
  | .«办事员» => (.«二级警员», .«一级警司»)
  | .«高级技术» => (.«二级警督», .«一级警监»)
  | .«中级技术» => (.«二级警司», .«一级警督»)
  | .«初级技术» => (.«一级警员», .«三级警督»)

/-- 已知衔级是否属于新职的闭区间。 -/
@[legal_model] def inBand (p : Post) (r : Rank) : Bool :=
  decide (level (band p).1 ≤ level r ∧ level r ≤ level (band p).2)

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_017", "2009-08-27", 8, "1"⟩
  quotation := "担任行政职务的人民警察实行下列职务等级编制警衔：\n（一）部级正职：总警监；\n（二）部级副职：副总警监；\n（三）厅（局）级正职：一级警监至二级警监；\n（四）厅（局）级副职：二级警监至三级警监；\n（五）处（局）级正职：三级警监至二级警督；\n（六）处（局）级副职：一级警督至三级警督；\n（七）科（局）级正职：一级警督至一级警司；\n（八）科（局）级副职：二级警督至二级警司；\n（九）科员（警长）职：三级警督至三级警司；\n（十）办事员（警员）职：一级警司至二级警员。"

@[legal_source] def art9 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_017", "2009-08-27", 9, "1"⟩
  quotation := "担任专业技术职务的人民警察实行下列职务等级编制警衔：\n（一）高级专业技术职务：一级警监至二级警督；\n（二）中级专业技术职务：一级警督至二级警司；\n（三）初级专业技术职务：三级警督至一级警员。"

@[legal_model] def ranges : LegalModel ((Post → Rank × Rank) × (Post → Rank → Bool)) :=
  ⟨{ source := art8, methods := [.literal, .systematic]
     supporting := [⟨art9, .relatedProvision, "专业技术职务另按第九条三档取值。"⟩,
                    ⟨art7, .relatedProvision, "按统一衔序展开两端之间的各级。"⟩]
     conclusion := "至包括两端，单列一衔仅容该衔。"
     scopeNote := "只判断编制幅度，不决定首次授衔。"
     externalFacts := ["已按相应条款核定新任职务类别。"] }, (band, inBand)⟩

/-- 所有职务的上下限均可达，含部级单衔。 -/
theorem endpoints (p : Post) :
    inBand p (band p).1 = true ∧ inBand p (band p).2 = true := by
  cases p <;> decide

/-- 不依赖端点函数，按第8条逐项展开各职务允许的全部衔级。 -/
theorem administrative_ranges (r : Rank) :
    (inBand .«部正» r = true ↔ r = .«总警监») ∧
    (inBand .«部副» r = true ↔ r = .«副总警监») ∧
    (inBand .«厅正» r = true ↔ r ∈ ([.«一级警监», .«二级警监»] : List Rank)) ∧
    (inBand .«厅副» r = true ↔ r ∈ ([.«二级警监», .«三级警监»] : List Rank)) ∧
    (inBand .«处正» r = true ↔ r ∈ ([.«三级警监», .«一级警督», .«二级警督»] : List Rank)) ∧
    (inBand .«处副» r = true ↔ r ∈ ([.«一级警督», .«二级警督», .«三级警督»] : List Rank)) ∧
    (inBand .«科正» r = true ↔
      r ∈ ([.«一级警督», .«二级警督», .«三级警督», .«一级警司»] : List Rank)) ∧
    (inBand .«科副» r = true ↔
      r ∈ ([.«二级警督», .«三级警督», .«一级警司», .«二级警司»] : List Rank)) ∧
    (inBand .«科员» r = true ↔
      r ∈ ([.«三级警督», .«一级警司», .«二级警司», .«三级警司»] : List Rank)) ∧
    (inBand .«办事员» r = true ↔
      r ∈ ([.«一级警司», .«二级警司», .«三级警司», .«一级警员», .«二级警员»] : List Rank)) := by
  cases r <;> decide

/-- 第9条三档逐衔对照，初级专业技术职务不含二级警员。 -/
theorem technical_ranges (r : Rank) :
    (inBand .«高级技术» r = true ↔
      r ∈ ([.«一级警监», .«二级警监», .«三级警监», .«一级警督», .«二级警督»] : List Rank)) ∧
    (inBand .«中级技术» r = true ↔
      r ∈ ([.«一级警督», .«二级警督», .«三级警督», .«一级警司», .«二级警司»] : List Rank)) ∧
    (inBand .«初级技术» r = true ↔
      r ∈ ([.«三级警督», .«一级警司», .«二级警司», .«三级警司», .«一级警员»] : List Rank)) := by
  cases r <;> decide

/-- 只表达本条的调整义务。未触发不表示禁止其他依据的晋级。 -/
@[legal_model, legal_non_action] inductive Duty where
  | required (target : Rank)
  | notTriggered
  | pending
  deriving DecidableEq, Repr

attribute [legal_auxiliary "未触发法定调整义务时的对照状态"] Duty.notTriggered
attribute [legal_auxiliary "事实尚未核定时的待决状态"] Duty.pending

/-- 低于下限时才需要核实职务提升事实。 -/
@[legal_model] def promotion (p : Post) (r : Rank) (promoted : FactStatus) : Duty :=
  if level r < level (band p).1 then
    match promoted with
    | .established => .required (band p).1
    | .negated => .notTriggered
    | .undetermined => .pending
  else .notTriggered

@[legal_source] def art16 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_017", "2009-08-27", 16, "1"⟩
  quotation := "人民警察由于职务提升，其警衔低于新任职务等级编制警衔的最低警衔的，应当晋升至新任职务等级编制警衔的最低警衔。"

@[legal_model] def promotionRule : LegalModel (Post → Rank → FactStatus → Duty) :=
  ⟨{ source := art16, methods := [.literal, .systematic]
     supporting := [⟨art8, .relatedProvision, "行政职务下限。"⟩,
                    ⟨art9, .relatedProvision, "专业技术职务下限。"⟩]
     conclusion := "职务提升且现衔严格低于新职下限时，应晋至该下限。"
     scopeNote := "不判断第十七条培训及第十八条批准手续是否完成。"
     externalFacts := ["现衔、新职及是否属于职务提升。"] }, promotion⟩

/-- 同时刻画触发条件与唯一目标，不将晋升限定为相邻一级。 -/
theorem promotion_iff (p : Post) (r t : Rank) (f : FactStatus) :
    promotion p r f = .required t ↔
      f = .established ∧ level r < level (band p).1 ∧ t = (band p).1 := by
  unfold promotion
  split <;> cases f <;> simp_all [eq_comm] <;> omega

/-- 两个事实分别表示被调任下级职务、该调任系因不胜任现任职务。 -/
@[legal_model] def reassignment (p : Post) (r : Rank) (lower dueToUnfitness : FactStatus) : Duty :=
  if level (band p).2 < level r then
    match lower.and dueToUnfitness with
    | .established => .required (band p).2
    | .negated => .notTriggered
    | .undetermined => .pending
  else .notTriggered

@[legal_source] def art20 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_017", "2009-08-27", 20, "1"⟩
  quotation := "人民警察因不胜任现任职务被调任下级职务，其警衔高于新任职务等级编制警衔的最高警衔的，应当调整至新任职务等级编制警衔的最高警衔。调整警衔的批准权限与原警衔的批准权限相同。"

@[legal_model] def reassignmentRule : LegalModel (Post → Rank → FactStatus → FactStatus → Duty) :=
  ⟨{ source := art20, methods := [.literal, .systematic]
     supporting := [⟨art8, .relatedProvision, "行政职务上限。"⟩,
                    ⟨art9, .relatedProvision, "专业技术职务上限。"⟩]
     conclusion := "因不胜任调任下级职务并严格超出新职上限才应调至该上限。"
     scopeNote := "仅第一句的目标，不计算第二句批准权限或第二十一条处分。"
     externalFacts := ["现衔、新职、是否调任下级职务及调任原因。"] }, reassignment⟩

/-- 超限本身不足以引起调整义务。 -/
theorem reassignment_iff (p : Post) (r t : Rank) (l u : FactStatus) :
    reassignment p r l u = .required t ↔
      l = .established ∧ u = .established ∧ level (band p).2 < level r ∧ t = (band p).2 := by
  unfold reassignment
  split <;> cases l <;> cases u <;> simp_all [FactStatus.and, eq_comm] <;> omega

/-- 仅在越界且相应事由仍不确定时待核，已否定的必要事实排除待核。 -/
theorem pending_iff (p : Post) (r : Rank) (f l u : FactStatus) :
    (promotion p r f = .pending ↔ level r < level (band p).1 ∧ f = .undetermined) ∧
    (reassignment p r l u = .pending ↔
      level (band p).2 < level r ∧ l.and u = .undetermined) := by
  constructor
  · unfold promotion
    split <;> cases f <;> simp_all
  · unfold reassignment
    split <;> cases l.and u <;> simp_all

/-- 在编制幅度内（含两端），不论变动事实如何，两条都不要求调整。 -/
theorem within_band (p : Post) (r : Rank) (f l u : FactStatus) (h : inBand p r = true) :
    promotion p r f = .notTriggered ∧ reassignment p r l u = .notTriggered := by
  simp only [inBand, decide_eq_true_eq] at h
  simp [promotion, reassignment, Nat.not_lt.mpr h.1, Nat.not_lt.mpr h.2]

/-- 处正下限二级警督，低一级触发，恰达下限或未提升均不触发。 -/
theorem promotion_boundary :
    promotion .«处正» .«三级警督» .established = .required .«二级警督» ∧
    promotion .«处正» .«二级警督» .established = .notTriggered ∧
    promotion .«处正» .«三级警督» .negated = .notTriggered := by decide

/-- 初级技术职务上限三级警督，保持超限事实只改变调任原因可得三种结果。 -/
theorem reassignment_boundary :
    reassignment .«初级技术» .«三级警督» .established .established = .notTriggered ∧
    reassignment .«初级技术» .«二级警督» .established .established = .required .«三级警督» ∧
    reassignment .«初级技术» .«二级警督» .established .negated = .notTriggered ∧
    reassignment .«初级技术» .«二级警督» .established .undetermined = .pending := by decide

/-! ## 逐条原文—规则机器核验投影（第 7、8、9、16、20 条） -/

/-- 第 7 条第 2 款与第 20 条第 1 款后句的补充规范分句。 -/
@[legal_model, legal_non_action] inductive AdjustmentClause where
  | technicalRankPrefix
  | reassignmentApprovalSameAsOriginal
  deriving DecidableEq, Repr

@[legal_model] def art7p1Ranks : LegalModel (List Rank) :=
  (art7.atPosition 7 "1" "人民警察警衔设下列五等十三级：").literalModel
    "第 7 条第 1 款统领句确立人民警察警衔五等十三级的完整等级集合。"
    "仅核对第 7 条第 1 款统领句与全部十三级警衔对应关系。"
    [.«总警监», .«副总警监», .«一级警监», .«二级警监», .«三级警监»,
     .«一级警督», .«二级警督», .«三级警督», .«一级警司», .«二级警司»,
     .«三级警司», .«一级警员», .«二级警员»]

@[legal_model] def art7p1RanksMapping : LegalModel.EnumerationMapping art7p1Ranks :=
  art7p1Ranks.mapSingleExplicit "人民警察警衔设下列五等十三级"
  [.«总警监», .«副总警监», .«一级警监», .«二级警监», .«三级警监», .«一级警督», .«二级警督», .«三级警督», .«一级警司», .«二级警司», .«三级警司», .«一级警员», .«二级警员»]

@[norm_projection] def art7p1RanksProjection : LegalModel.EnumerationProjection art7p1Ranks :=
  art7p1RanksMapping.statement .composition "人民警察警衔"
    (decode := art7p1RanksMapping.decodeExact
      "设下列五等十三级：总警监、副总警监；警监：一级、二级、三级；警督：一级、二级、三级；警司：一级、二级、三级；警员：一级、二级"
      "人民警察警衔设下列五等十三级")
    (quantityConstraint := some "五等十三级")

@[legal_model] def art7ItemsModel : LegalModel (List (List Rank)) :=
  art7.literalModel
    "第 7 条第 1 款五项列明人民警察警衔五等十三级分项构成。"
    "仅核对第 7 条第 1 款全部五项分项等级清单。"
    [[.«总警监», .«副总警监»],
     [.«一级警监», .«二级警监», .«三级警监»],
     [.«一级警督», .«二级警督», .«三级警督»],
     [.«一级警司», .«二级警司», .«三级警司»],
     [.«一级警员», .«二级警员»]]

@[legal_model] def art7ItemsMapping : LegalModel.EnumerationMapping art7ItemsModel :=
  art7ItemsModel.mapAtoms [
    ("（一）总警监、副总警监", [.«总警监», .«副总警监»]),
    ("（二）警监：一级、二级、三级", [.«一级警监», .«二级警监», .«三级警监»]),
    ("（三）警督：一级、二级、三级", [.«一级警督», .«二级警督», .«三级警督»]),
    ("（四）警司：一级、二级、三级", [.«一级警司», .«二级警司», .«三级警司»]),
    ("（五）警员：一级、二级", [.«一级警员», .«二级警员»])
  ]

@[legal_model] def art7p2Prefix : LegalModel (List AdjustmentClause) :=
  (art7.atPosition 7 "2" "担任专业技术职务的人民警察的警衔，在警衔前冠以“专业技术”。").literalModel
    "担任专业技术职务的人民警察警衔前冠以“专业技术”。"
    "仅核对第 7 条第 2 款冠称规范。"
    [.technicalRankPrefix]

@[legal_model] def art7p2PrefixMapping : LegalModel.EnumerationMapping art7p2Prefix :=
  art7p2Prefix.mapSingleExplicit "担任专业技术职务的人民警察的警衔，在警衔前冠以“专业技术”" [.technicalRankPrefix]

@[norm_projection] def art7p2PrefixProjection : LegalModel.EnumerationProjection art7p2Prefix :=
  art7p2PrefixMapping.statement .composition "担任专业技术职务的人民警察"
    (decode := art7p2PrefixMapping.decodeExact "警衔在警衔前冠以“专业技术”"
      "担任专业技术职务的人民警察的警衔，在警衔前冠以“专业技术”")

@[legal_model] def art8AdminPosts : LegalModel (List Post) :=
  (art8.atPosition 8 "1" "担任行政职务的人民警察实行下列职务等级编制警衔：").literalModel
    "第 8 条统领句界定行政职务人民警察十档职务等级编制警衔。"
    "仅核对第 8 条统领句与十档行政职务清单。"
    [.«部正», .«部副», .«厅正», .«厅副», .«处正», .«处副», .«科正», .«科副», .«科员», .«办事员»]

@[legal_model] def art8AdminPostsMapping : LegalModel.EnumerationMapping art8AdminPosts :=
  art8AdminPosts.mapSingleExplicit "担任行政职务的人民警察实行下列职务等级编制警衔"
  [.«部正», .«部副», .«厅正», .«厅副», .«处正», .«处副», .«科正», .«科副», .«科员», .«办事员»]

@[norm_projection] def art8AdminPostsProjection : LegalModel.EnumerationProjection art8AdminPosts :=
  art8AdminPostsMapping.statement .composition "担任行政职务的人民警察"
    (decode := art8AdminPostsMapping.decodeExact
      "实行下列职务等级编制警衔：部级正职：总警监；部级副职：副总警监；厅（局）级正职：一级警监至二级警监；厅（局）级副职：二级警监至三级警监；处（局）级正职：三级警监至二级警督；处（局）级副职：一级警督至三级警督；科（局）级正职：一级警督至一级警司；科（局）级副职：二级警督至二级警司；科员（警长）职：三级警督至三级警司；办事员（警员）职：一级警司至二级警员"
      "担任行政职务的人民警察实行下列职务等级编制警衔")

@[legal_model] def art8ItemsModel : LegalModel (List (Post × Rank × Rank)) :=
  art8.literalModel
    "第 8 条十项列明行政职务人民警察各职务等级编制警衔区间。"
    "仅核对第 8 条全部十项行政职务等级编制警衔区间。"
    [(.«部正», band .«部正»), (.«部副», band .«部副»),
     (.«厅正», band .«厅正»), (.«厅副», band .«厅副»),
     (.«处正», band .«处正»), (.«处副», band .«处副»),
     (.«科正», band .«科正»), (.«科副», band .«科副»),
     (.«科员», band .«科员»), (.«办事员», band .«办事员»)]

@[legal_model] def art8ItemsMapping : LegalModel.EnumerationMapping art8ItemsModel :=
  art8ItemsModel.mapAtoms [
    ("（一）部级正职：总警监", (.«部正», band .«部正»)),
    ("（二）部级副职：副总警监", (.«部副», band .«部副»)),
    ("（三）厅（局）级正职：一级警监至二级警监", (.«厅正», band .«厅正»)),
    ("（四）厅（局）级副职：二级警监至三级警监", (.«厅副», band .«厅副»)),
    ("（五）处（局）级正职：三级警监至二级警督", (.«处正», band .«处正»)),
    ("（六）处（局）级副职：一级警督至三级警督", (.«处副», band .«处副»)),
    ("（七）科（局）级正职：一级警督至一级警司", (.«科正», band .«科正»)),
    ("（八）科（局）级副职：二级警督至二级警司", (.«科副», band .«科副»)),
    ("（九）科员（警长）职：三级警督至三级警司", (.«科员», band .«科员»)),
    ("（十）办事员（警员）职：一级警司至二级警员", (.«办事员», band .«办事员»))
  ]

@[legal_model] def art9TechPosts : LegalModel (List Post) :=
  (art9.atPosition 9 "1" "担任专业技术职务的人民警察实行下列职务等级编制警衔：").literalModel
    "第 9 条统领句界定专业技术职务人民警察三档职务等级编制警衔。"
    "仅核对第 9 条统领句与三档专业技术职务清单。"
    [.«高级技术», .«中级技术», .«初级技术»]

@[legal_model] def art9TechPostsMapping : LegalModel.EnumerationMapping art9TechPosts :=
  art9TechPosts.mapSingleExplicit "担任专业技术职务的人民警察实行下列职务等级编制警衔" [.«高级技术», .«中级技术», .«初级技术»]

@[norm_projection] def art9TechPostsProjection : LegalModel.EnumerationProjection art9TechPosts :=
  art9TechPostsMapping.statement .composition "担任专业技术职务的人民警察"
    (decode := art9TechPostsMapping.decodeExact
      "实行下列职务等级编制警衔：高级专业技术职务：一级警监至二级警督；中级专业技术职务：一级警督至二级警司；初级专业技术职务：三级警督至一级警员"
      "担任专业技术职务的人民警察实行下列职务等级编制警衔")

@[legal_model] def art9ItemsModel : LegalModel (List (Post × Rank × Rank)) :=
  art9.literalModel
    "第 9 条三项列明专业技术职务人民警察各职务等级编制警衔区间。"
    "仅核对第 9 条全部三项专业技术职务等级编制警衔区间。"
    [(.«高级技术», band .«高级技术»),
     (.«中级技术», band .«中级技术»),
     (.«初级技术», band .«初级技术»)]

@[legal_model] def art9ItemsMapping : LegalModel.EnumerationMapping art9ItemsModel :=
  art9ItemsModel.mapAtoms [
    ("（一）高级专业技术职务：一级警监至二级警督", (.«高级技术», band .«高级技术»)),
    ("（二）中级专业技术职务：一级警督至二级警司", (.«中级技术», band .«中级技术»)),
    ("（三）初级专业技术职务：三级警督至一级警员", (.«初级技术», band .«初级技术»))
  ]

@[legal_model] def art16PromotionTargets : LegalModel (List Duty) :=
  art16.literalModel
    "因职务提升且现衔低于新任职务最低编制警衔时，应当晋升至相应新任职务的最低编制警衔。"
    "仅核对第 16 条全文及各职务最低警衔目标。"
    [.required (band .«部正»).1, .required (band .«部副»).1, .required (band .«厅正»).1,
     .required (band .«厅副»).1, .required (band .«处正»).1, .required (band .«处副»).1,
     .required (band .«科正»).1, .required (band .«科副»).1, .required (band .«科员»).1,
     .required (band .«办事员»).1, .required (band .«初级技术»).1]

@[legal_model] def art16PromotionTargetsMapping : LegalModel.EnumerationMapping art16PromotionTargets :=
  art16PromotionTargets.mapSingleExplicit
    "人民警察由于职务提升，其警衔低于新任职务等级编制警衔的最低警衔的，应当晋升至新任职务等级编制警衔的最低警衔"
    [.required (band .«部正»).1, .required (band .«部副»).1, .required (band .«厅正»).1, .required (band .«厅副»).1, .required (band .«处正»).1, .required (band .«处副»).1, .required (band .«科正»).1, .required (band .«科副»).1, .required (band .«科员»).1, .required (band .«办事员»).1, .required (band .«初级技术»).1]

@[norm_projection] def art16PromotionTargetsProjection : LegalModel.EnumerationProjection art16PromotionTargets :=
  art16PromotionTargetsMapping.statement .duty "人民警察"
    (decode := art16PromotionTargetsMapping.decodeExact
      "应当晋升至新任职务等级编制警衔的最低警衔"
      "人民警察由于职务提升，其警衔低于新任职务等级编制警衔的最低警衔的，应当晋升至新任职务等级编制警衔的最低警衔")
    (prerequisites := ["由于职务提升", "警衔低于新任职务等级编制警衔的最低警衔"])

@[legal_model] def art20ReassignmentTargets : LegalModel (List Duty) :=
  (art20.atPosition 20 "1"
    "人民警察因不胜任现任职务被调任下级职务，其警衔高于新任职务等级编制警衔的最高警衔的，应当调整至新任职务等级编制警衔的最高警衔。").literalModel
    "因不胜任调任下级职务且现衔高于新任职务最高编制警衔时，应当调整至相应最高编制警衔。"
    "仅核对第 20 条前句的调整义务及各职务最高警衔目标。"
    [.required (band .«部正»).2, .required (band .«部副»).2, .required (band .«厅正»).2,
     .required (band .«厅副»).2, .required (band .«处正»).2, .required (band .«处副»).2,
     .required (band .«科副»).2, .required (band .«科员»).2, .required (band .«办事员»).2]

@[legal_model] def art20ReassignmentTargetsMapping : LegalModel.EnumerationMapping art20ReassignmentTargets :=
  art20ReassignmentTargets.mapSingleExplicit
    "人民警察因不胜任现任职务被调任下级职务，其警衔高于新任职务等级编制警衔的最高警衔的，应当调整至新任职务等级编制警衔的最高警衔"
    [.required (band .«部正»).2, .required (band .«部副»).2, .required (band .«厅正»).2, .required (band .«厅副»).2, .required (band .«处正»).2, .required (band .«处副»).2, .required (band .«科副»).2, .required (band .«科员»).2, .required (band .«办事员»).2]

@[norm_projection] def art20ReassignmentTargetsProjection : LegalModel.EnumerationProjection art20ReassignmentTargets :=
  art20ReassignmentTargetsMapping.statement .duty "人民警察"
    (decode := art20ReassignmentTargetsMapping.decodeExact
      "应当调整至新任职务等级编制警衔的最高警衔"
      "人民警察因不胜任现任职务被调任下级职务，其警衔高于新任职务等级编制警衔的最高警衔的，应当调整至新任职务等级编制警衔的最高警衔")
    (prerequisites := ["因不胜任现任职务被调任下级职务", "警衔高于新任职务等级编制警衔的最高警衔"])

@[legal_model] def art20ApprovalClause : LegalModel (List AdjustmentClause) :=
  (art20.atPosition 20 "1" "调整警衔的批准权限与原警衔的批准权限相同。").literalModel
    "调整警衔的批准权限与原警衔批准权限相同。"
    "仅核对第 20 条后句批准权限转致。"
    [.reassignmentApprovalSameAsOriginal]

@[legal_model] def art20ApprovalClauseMapping : LegalModel.EnumerationMapping art20ApprovalClause :=
  art20ApprovalClause.mapSingleExplicit "调整警衔的批准权限与原警衔的批准权限相同" [.reassignmentApprovalSameAsOriginal]

@[norm_projection] def art20ApprovalClauseProjection : LegalModel.EnumerationProjection art20ApprovalClause :=
  art20ApprovalClauseMapping.statement .procedure "批准机关"
    (decode := art20ApprovalClauseMapping.decodeExact
      "调整警衔的批准权限与原警衔的批准权限相同"
      "调整警衔的批准权限与原警衔的批准权限相同")
    (prerequisites := ["调整警衔"])

end CnLaw.Semantics.Administrative.PoliceRank.Adjustment
