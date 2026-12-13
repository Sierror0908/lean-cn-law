import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国人民警察警衔条例（2009年8月27日修正施行）
第7条第1款定衔序，第8、9条定新职幅度，第16条、第20条第一句分别确定应达的下限、上限。
按中山法院网所载正文核对，列项仅合并排版空白。限已核定的人民警察、现衔和新职，
只算应调整目标，不断言已培训、获批或实际授衔。第7条第2款的冠称不作等级输入。
-/

namespace CnLaw.Semantics.Administrative.PoliceRank.Adjustment
open CnLaw CnLaw.Organization

/-- 第7条第一款的全部衔级，按高至低排列。 -/
@[legal_model] inductive Rank where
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
  provision := ⟨.registered "cn_04_017", "2009-08-27", ⟨7, 0⟩, "1"⟩
  quotation := "人民警察警衔设下列五等十三级：（一）总警监、副总警监；（二）警监：一级、二级、三级；（三）警督：一级、二级、三级；（四）警司：一级、二级、三级；（五）警员：一级、二级。"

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
@[legal_model] inductive Post where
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
  provision := ⟨.registered "cn_04_017", "2009-08-27", ⟨8, 0⟩, "1"⟩
  quotation := "担任行政职务的人民警察实行下列职务等级编制警衔：（一）部级正职：总警监；（二）部级副职：副总警监；（三）厅（局）级正职：一级警监至二级警监；（四）厅（局）级副职：二级警监至三级警监；（五）处（局）级正职：三级警监至二级警督；（六）处（局）级副职：一级警督至三级警督；（七）科（局）级正职：一级警督至一级警司；（八）科（局）级副职：二级警督至二级警司；（九）科员（警长）职：三级警督至三级警司；（十）办事员（警员）职：一级警司至二级警员。"

@[legal_source] def art9 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_017", "2009-08-27", ⟨9, 0⟩, "1"⟩
  quotation := "担任专业技术职务的人民警察实行下列职务等级编制警衔：（一）高级专业技术职务：一级警监至二级警督；（二）中级专业技术职务：一级警督至二级警司；（三）初级专业技术职务：三级警督至一级警员。"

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
@[legal_model] inductive Duty where
  | required (target : Rank)
  | notTriggered
  | pending
  deriving DecidableEq, Repr

/-- 低于下限时才需要核实职务提升事实。 -/
@[legal_model] def promotion (p : Post) (r : Rank) (promoted : FactStatus) : Duty :=
  if level r < level (band p).1 then
    match promoted with
    | .established => .required (band p).1
    | .negated => .notTriggered
    | .undetermined => .pending
  else .notTriggered

@[legal_source] def art16 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_017", "2009-08-27", ⟨16, 0⟩, "1"⟩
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
  provision := ⟨.registered "cn_04_017", "2009-08-27", ⟨20, 0⟩, "1"⟩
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

end CnLaw.Semantics.Administrative.PoliceRank.Adjustment
