import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国种子法》假、劣种子认定与生产经营处罚

2021-12-24 第三次修正，修正决定自 2022-03-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_3c122cd0aad3449ba5db0d64302f43c4.html
先按第48条逐项认定，再分别核对第74、75条第1款。两条均命中时保留两组候选，
不在此决定是否为同一违法行为、如何择罚或能否实际执行吊证。
-/

namespace CnLaw.Semantics.Economic.SeedLaw.Quality
open CnLaw CnLaw.Organization

@[legal_source] def art48p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_031", "2021-12-24", 48, "1"⟩
  quotation := "禁止生产经营假、劣种子。农业农村、林业草原主管部门和有关部门依法打击生产经营假、劣种子的违法行为，保护农民合法权益，维护公平竞争的市场秩序。"

@[legal_source] def art48p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_031", "2021-12-24", 48, "2"⟩
  quotation := "下列种子为假种子：\n（一）以非种子冒充种子或者以此种品种种子冒充其他品种种子的；\n（二）种子种类、品种与标签标注的内容不符或者没有标签的。"

@[legal_source] def art48p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_031", "2021-12-24", 48, "3"⟩
  quotation := "下列种子为劣种子：\n（一）质量低于国家规定标准的；\n（二）质量低于标签标注指标的；\n（三）带有国家规定的检疫性有害生物的。"

/-- 同一批次。各字段依次对应第2款两项中的四种情形和第3款三项。
标签不符仅指种类或品种；质量指标另查。无标签不能凭空推定低于标签指标。 -/
@[legal_model] structure Evidence where
  nonSeedPassedOff : FactStatus
  varietyPassedOff : FactStatus
  kindOrVarietyMismatch : FactStatus
  noLabel : FactStatus
  belowNational : FactStatus
  belowLabel : FactStatus
  quarantinePest : FactStatus

/-- 第48条第2、3款的认定条件。构造子表示待核查的事实，未定性由 FactStatus 表示。 -/
@[legal_model, legal_non_action] inductive Ground where
  | nonSeedPassedOff | varietyPassedOff | kindOrVarietyMismatch | noLabel
  | belowNational | belowLabel | quarantinePest
  deriving DecidableEq

@[legal_model] def fakeGrounds : LegalModel (List Ground) := LegalModel.mk
  { source := art48p2
    methods := [.literal]
    conclusion := "两项各按或者拆分，种类或品种与标签不符共用一项事实。"
    scopeNote := "限假种子认定条件，不含质量指标比较。"
    assumptions := ["同批次各条件可并存。"]
    externalFacts := ["冒充、标签有无及其标注与实际种类或品种的比对结果。"] }
  [.nonSeedPassedOff, .varietyPassedOff, .kindOrVarietyMismatch, .noLabel]

@[legal_model] def fakeMapping : LegalModel.EnumerationMapping fakeGrounds where
  entries := [("以非种子冒充种子", [.nonSeedPassedOff]),
              ("以此种品种种子冒充其他品种种子", [.varietyPassedOff]),
              ("种子种类、品种与标签标注的内容不符", [.kindOrVarietyMismatch]),
              ("没有标签", [.noLabel])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def inferiorGrounds : LegalModel (List Ground) := LegalModel.mk
  { source := art48p3
    methods := [.literal]
    conclusion := "分别核查两种质量比较及检疫性有害生物条件。"
    scopeNote := "限劣种子认定条件，不推导具体检验标准。"
    assumptions := ["同批次各条件可并存。"]
    externalFacts := ["质量与国家规定标准、标签标注指标的比较及检疫结果。"] }
  [.belowNational, .belowLabel, .quarantinePest]

@[legal_model] def inferiorMapping : LegalModel.EnumerationMapping inferiorGrounds where
  entries := [("质量低于国家规定标准", [.belowNational]),
              ("质量低于标签标注指标", [.belowLabel]),
              ("带有国家规定的检疫性有害生物", [.quarantinePest])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def Evidence.status (e : Evidence) : Ground → FactStatus
  | .nonSeedPassedOff => e.nonSeedPassedOff
  | .varietyPassedOff => e.varietyPassedOff
  | .kindOrVarietyMismatch => e.kindOrVarietyMismatch
  | .noLabel => e.noLabel
  | .belowNational => e.belowNational
  | .belowLabel => e.belowLabel
  | .quarantinePest => e.quarantinePest

/-- 分别输出假、劣两项认定，尚不判断是否生产经营。 -/
@[legal_model] def classify (e : Evidence) : FactStatus × FactStatus :=
  let check := fun (gs : List Ground) => gs.foldl (fun acc g => acc.or (e.status g)) .negated
  (check fakeGrounds.expected, check inferiorGrounds.expected)

@[legal_model] def classificationBinding := LegalModel.mk
  { source := art48p2
    supporting := [⟨art48p3, .relatedProvision, "劣种子的独立列举。"⟩]
    methods := [.literal, .systematic]
    conclusion := "款内任一列举情形成立即命中该款。两款没有写明相互排除，分别保存认定结果。"
    scopeNote := "限本法第48条。未核实不能当作已排除，不推导检验标准或标签例外。"
    assumptions := ["每项事实取成立、否定或未定；按同一批次核查。"]
    externalFacts := ["冒充、种类或品种标注不符、缺标签、两种质量比较及国家规定的检疫性有害生物均由外部核定。"] }
  classify

@[legal_auxiliary "三值析取的成立条件，供两款的充要性证明复用"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem fake_iff (e : Evidence) :
    (classify e).1 = .established ↔
      e.nonSeedPassedOff = .established ∨ e.varietyPassedOff = .established ∨
      e.kindOrVarietyMismatch = .established ∨ e.noLabel = .established := by
  simp [classify, fakeGrounds, Evidence.status, or_established, or_assoc]

theorem inferior_iff (e : Evidence) :
    (classify e).2 = .established ↔ e.belowNational = .established ∨
      e.belowLabel = .established ∨ e.quarantinePest = .established := by
  simp [classify, inferiorGrounds, Evidence.status, or_established, or_assoc]

/-- 仅标签指标比较待查，其他情形均排除时，劣种子认定随该比较变化。 -/
theorem label_quality_only (q : FactStatus) :
    classify ⟨.negated, .negated, .negated, .negated, .negated, q, .negated⟩ =
      (.negated, q) := by
  cases q <;> decide

@[legal_source] def art74p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_031", "2021-12-24", 74, "1"⟩
  quotation := "违反本法第四十八条规定，生产经营假种子的，由县级以上人民政府农业农村、林业草原主管部门责令停止生产经营，没收违法所得和种子，吊销种子生产经营许可证；违法生产经营的货值金额不足二万元的，并处二万元以上二十万元以下罚款；货值金额二万元以上的，并处货值金额十倍以上二十倍以下罚款。"

@[legal_source] def art75p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_031", "2021-12-24", 75, "1"⟩
  quotation := "违反本法第四十八条规定，生产经营劣种子的，由县级以上人民政府农业农村、林业草原主管部门责令停止生产经营，没收违法所得和种子；违法生产经营的货值金额不足二万元的，并处一万元以上十万元以下罚款；货值金额二万元以上的，并处货值金额五倍以上十倍以下罚款；情节严重的，吊销种子生产经营许可证。"

/-- 违法生产经营货值与闭区间端点均为整数分。先列假种子，再列劣种子。 -/
@[legal_model] def bands (v : Nat) : (Nat × Nat) × (Nat × Nat) :=
  if v < 2000000 then ((2000000, 20000000), (1000000, 10000000))
  else ((10 * v, 20 * v), (5 * v, 10 * v))

@[legal_model] def bandsBinding := LegalModel.mk
  { source := art74p1
    supporting := [⟨art75p1, .relatedProvision, "劣种子共用货值分界，固定额和倍数不同。"⟩]
    methods := [.literal]
    conclusion := "不足二万元才用固定额，恰达二万元即按货值乘法定倍数。以上、以下均含端点。"
    scopeNote := "仅计算法定并处罚款幅度，不确定个案裁量金额。"
    assumptions := ["金额为非负整数分，已核定零货值仍按不足二万元计算。"]
    externalFacts := ["违法生产经营的货值金额，不能用违法所得替代。"] }
  bands

theorem fixed_bands (v : Nat) (h : v < 2000000) :
    bands v = ((2000000, 20000000), (1000000, 10000000)) := by
  simp [bands, h]

theorem multiple_bands (v : Nat) (h : 2000000 ≤ v) :
    bands v = ((10 * v, 20 * v), (5 * v, 10 * v)) := by
  simp [bands, Nat.not_lt.mpr h]

/-- 两档内各自非空，货值增加时两个区间的上下界均不下降。 -/
theorem ordered_monotone (v w : Nat) (h : v ≤ w) :
    (bands v).1.1 ≤ (bands v).1.2 ∧ (bands v).2.1 ≤ (bands v).2.2 ∧
    (bands v).1.1 ≤ (bands w).1.1 ∧ (bands v).1.2 ≤ (bands w).1.2 ∧
    (bands v).2.1 ≤ (bands w).2.1 ∧ (bands v).2.2 ≤ (bands w).2.2 := by
  unfold bands
  split <;> split <;> simp <;> omega

/-- 同一货值下，比例档两区间仅在十倍相接；固定档交集为二万至十万元。 -/
theorem common_fine_iff (v n : Nat) :
    ((bands v).1.1 ≤ n ∧ n ≤ (bands v).1.2 ∧
     (bands v).2.1 ≤ n ∧ n ≤ (bands v).2.2) ↔
    (v < 2000000 ∧ 2000000 ≤ n ∧ n ≤ 10000000) ∨
    (2000000 ≤ v ∧ n = 10 * v) := by
  unfold bands
  split <;> simp <;> omega

-- 固定档起点、门槛及相邻分值。
example :
    bands 0 = ((2000000, 20000000), (1000000, 10000000)) ∧
    bands 1 = ((2000000, 20000000), (1000000, 10000000)) ∧
    bands 1999999 = ((2000000, 20000000), (1000000, 10000000)) ∧
    bands 2000000 = ((20000000, 40000000), (10000000, 20000000)) ∧
    bands 2000001 = ((20000010, 40000020), (10000005, 20000010)) := by decide

/-- trigger 同时表示该款责令停止生产经营、没收违法所得和种子、并处罚款的触发。
fine 只在触发已确定且货值已核定时给出。revoke 指条文吊证条件。 -/
@[legal_model] structure Consequence where
  trigger : FactStatus
  fine : Option (Nat × Nat)
  revoke : FactStatus
  deriving DecidableEq

/-- activity 表示对该批次实施生产经营，serious 为第75条情节严重。
货值缺证不阻断非金额判断。 -/
@[legal_model] def assess (e : Evidence) (activity serious : FactStatus) (value : Option Nat) :
    Consequence × Consequence :=
  let fake := activity.and (classify e).1
  let poor := activity.and (classify e).2
  (⟨fake, if fake = .established then value.map (fun v => (bands v).1) else none, fake⟩,
   ⟨poor, if poor = .established then value.map (fun v => (bands v).2) else none, poor.and serious⟩)

@[legal_model] def assessmentBinding := LegalModel.mk
  { source := art74p1
    supporting := [⟨art48p1, .relatedProvision, "禁止生产经营假、劣种子。"⟩,
                   ⟨art48p2, .relatedProvision, "第74条所指假种子。"⟩,
                   ⟨art48p3, .relatedProvision, "第75条所指劣种子。"⟩,
                   ⟨art75p1, .relatedProvision, "劣种子吊证另有情节要求。"⟩]
    methods := [.literal, .systematic]
    conclusion := "两款以生产经营及相应类别为前提。假种子吊证与没收并列，劣种子的情节严重要件仅限定吊证。"
    scopeNote := "供县级以上人民政府农业农村、林业草原主管部门逐款核查。未处理竞合、一般减免、许可证存续或刑罚后任职限制。"
    assumptions := ["同批次、同一货值口径，分别输出两款候选，不相加。"]
    externalFacts := ["生产经营事实、分类证据、违法货值及劣种子情节严重与否。"] }
  assess

theorem revocation_iff (e : Evidence) (a s : FactStatus) (v : Option Nat) :
    ((assess e a s v).1.revoke = .established ↔
      a = .established ∧ (classify e).1 = .established) ∧
    ((assess e a s v).2.revoke = .established ↔
      (a = .established ∧ (classify e).2 = .established) ∧ s = .established) := by
  simp [assess, FactStatus.and_eq_established_iff]

theorem fines_iff (e : Evidence) (a s : FactStatus) (v : Option Nat) (b : Nat × Nat) :
    ((assess e a s v).1.fine = some b ↔
      (a = .established ∧ (classify e).1 = .established) ∧
      ∃ n, v = some n ∧ (bands n).1 = b) ∧
    ((assess e a s v).2.fine = some b ↔
      (a = .established ∧ (classify e).2 = .established) ∧
      ∃ n, v = some n ∧ (bands n).2 = b) := by
  simp [assess, FactStatus.and_eq_established_iff, Option.map_eq_some_iff]

theorem no_range_iff (e : Evidence) (a s : FactStatus) (v : Option Nat) :
    ((assess e a s v).1.fine = none ↔
      a ≠ .established ∨ (classify e).1 ≠ .established ∨ v = none) ∧
    ((assess e a s v).2.fine = none ↔
      a ≠ .established ∨ (classify e).2 ≠ .established ∨ v = none) := by
  simp [assess, FactStatus.and_eq_established_iff]
  grind

theorem no_activity (e : Evidence) (s : FactStatus) (v : Option Nat) :
    assess e .negated s v =
      (⟨.negated, none, .negated⟩, ⟨.negated, none, .negated⟩) := by
  simp [assess, FactStatus.and]

/- 合成反例：无标签且低于国家标准。未认定情节严重仍触发两款罚款，
只有第74条吊证确定。证据相同而货值待查时，仍能判断吊证。 -/
example (s : FactStatus) :
    let e : Evidence := ⟨.negated, .negated, .negated, .established,
                         .established, .negated, .negated⟩
    assess e .established s (some 2000000) =
      (⟨.established, some (20000000, 40000000), .established⟩,
       ⟨.established, some (10000000, 20000000), s⟩) ∧
    assess e .established s none =
      (⟨.established, none, .established⟩, ⟨.established, none, s⟩) := by
  cases s <;> decide

/-! ## NormVerify 逐条核验投影（第 48、74、75 条） -/

/-- 第48条禁止生产经营假劣种子、执法打击义务与假劣种子定义统领句。 -/
@[legal_model, legal_non_action] inductive Art48FakeInferiorRule where
  | prohibitFakeOrInferiorSeeds
  | enforceAgainstViolations
  | fakeSeedLead
  | inferiorSeedLead
  deriving DecidableEq, Repr

@[legal_model] def art48p1BanScope : LegalModel (List Art48FakeInferiorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 48 "1" "禁止生产经营假、劣种子。").literalModel
    "禁止生产经营假、劣种子。"
    "对应第48条第1款前句。"
    [.prohibitFakeOrInferiorSeeds]

@[legal_model] def art48p1BanMapping : LegalModel.EnumerationMapping art48p1BanScope :=
  art48p1BanScope.mapSingleExplicit "禁止生产经营假、劣种子" [.prohibitFakeOrInferiorSeeds]

@[norm_projection] def art48p1BanProjection : LegalModel.EnumerationProjection art48p1BanScope :=
  art48p1BanMapping.statement .prohibition "任何单位和个人"
    (decode := art48p1BanMapping.decodeWrapped "禁止")

@[legal_model] def art48p1EnforceScope : LegalModel (List Art48FakeInferiorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 48 "1"
    "农业农村、林业草原主管部门和有关部门依法打击生产经营假、劣种子的违法行为，保护农民合法权益，维护公平竞争的市场秩序。").literalModel
    "农业农村、林业草原主管部门和有关部门依法打击假劣种子违法行为。"
    "对应第48条第1款后句。"
    [.enforceAgainstViolations]

@[legal_model] def art48p1EnforceMapping : LegalModel.EnumerationMapping art48p1EnforceScope :=
  art48p1EnforceScope.mapSingleExplicit "农业农村、林业草原主管部门和有关部门依法打击生产经营假、劣种子的违法行为，保护农民合法权益，维护公平竞争的市场秩序"
  [.enforceAgainstViolations]

@[norm_projection] def art48p1EnforceProjection : LegalModel.EnumerationProjection art48p1EnforceScope :=
  art48p1EnforceMapping.statement .duty "农业农村、林业草原主管部门和有关部门"
    (decode := art48p1EnforceMapping.decodeWrapped "农业农村、林业草原主管部门和有关部门")

@[legal_model] def art48p2LeadScope : LegalModel (List Art48FakeInferiorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 48 "2" "下列种子为假种子：").literalModel
    "下列种子为假种子（上游 N 截断第1、2项子项引文）。"
    "对应第48条第2款统领句。"
    [.fakeSeedLead]

@[legal_model] def art48p2LeadMapping : LegalModel.EnumerationMapping art48p2LeadScope :=
  art48p2LeadScope.mapSingleExplicit "下列种子为假种子" [.fakeSeedLead]

@[norm_projection] def art48p2LeadProjection : LegalModel.EnumerationProjection art48p2LeadScope :=
  art48p2LeadMapping.statement .composition "种子"
    (decode := art48p2LeadMapping.decodeExact
      "下列种子为假种子：（一）以非种子冒充种子或者以此种品种种子冒充其他品种种子的；（二）种子种类、品种与标签标注的内容不符或者没有标签的。"
      "下列种子为假种子")

@[legal_model] def art48p3LeadScope : LegalModel (List Art48FakeInferiorRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 48 "3" "下列种子为劣种子：").literalModel
    "下列种子为劣种子（上游 N 截断第1至3项子项引文）。"
    "对应第48条第3款统领句。"
    [.inferiorSeedLead]

@[legal_model] def art48p3LeadMapping : LegalModel.EnumerationMapping art48p3LeadScope :=
  art48p3LeadScope.mapSingleExplicit "下列种子为劣种子" [.inferiorSeedLead]

@[norm_projection] def art48p3LeadProjection : LegalModel.EnumerationProjection art48p3LeadScope :=
  art48p3LeadMapping.statement .composition "种子"
    (decode := art48p3LeadMapping.decodeExact
      "下列种子为劣种子：（一）质量低于国家规定标准的；（二）质量低于标签标注指标的；（三）带有国家规定的检疫性有害生物的。"
      "下列种子为劣种子")

/-- 第48条第2、3款假、劣种子整项完整法源词项映射（含“或者”及“的”等虚词）。 -/
@[legal_model, legal_non_action] inductive Art48ClauseItem where
  | fakeItem1
  | fakeItem2
  | inferiorItem1
  | inferiorItem2
  | inferiorItem3
  deriving DecidableEq, Repr

@[legal_model] def art48p2FullScope : LegalModel (List Art48ClauseItem) :=
  art48p2.literalModel
    "假种子两项法定情形整项词项映射。"
    "对应第48条第2款两项完整分句。"
    [.fakeItem1, .fakeItem2]

@[legal_model] def art48p2FullMapping : LegalModel.EnumerationMapping art48p2FullScope :=
  art48p2FullScope.mapAtoms
    [("以非种子冒充种子或者以此种品种种子冒充其他品种种子的", .fakeItem1),
     ("种子种类、品种与标签标注的内容不符或者没有标签的", .fakeItem2)]

@[legal_model] def art48p3FullScope : LegalModel (List Art48ClauseItem) :=
  art48p3.literalModel
    "劣种子三项法定情形整项词项映射。"
    "对应第48条第3款三项完整分句。"
    [.inferiorItem1, .inferiorItem2, .inferiorItem3]

@[legal_model] def art48p3FullMapping : LegalModel.EnumerationMapping art48p3FullScope :=
  art48p3FullScope.mapAtoms
    [("质量低于国家规定标准的", .inferiorItem1),
     ("质量低于标签标注指标的", .inferiorItem2),
     ("带有国家规定的检疫性有害生物的", .inferiorItem3)]

/-- 第74条假种子行政处罚与五年行业禁入。 -/
@[legal_model, legal_non_action] inductive Art74FakeSeedSanction where
  | adminPenaltyAndRevocation
  | fiveYearOfficeBar
  deriving DecidableEq, Repr

@[legal_model] def art74p1Scope : LegalModel (List Art74FakeSeedSanction) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 74 "1" art74p1.quotation).literalModel
    "生产经营假种子的责令停止、没收、吊销许可证及分档罚款处罚。"
    "对应第74条第1款。"
    [.adminPenaltyAndRevocation]

@[legal_model] def art74p1Mapping : LegalModel.EnumerationMapping art74p1Scope :=
  art74p1Scope.mapSingleExplicit "违反本法第四十八条规定，生产经营假种子的，由县级以上人民政府农业农村、林业草原主管部门责令停止生产经营，没收违法所得和种子，吊销种子生产经营许可证；违法生产经营的货值金额不足二万元的，并处二万元以上二十万元以下罚款；货值金额二万元以上的，并处货值金额十倍以上二十倍以下罚款"
  [.adminPenaltyAndRevocation]

@[norm_projection] def art74p1Projection : LegalModel.EnumerationProjection art74p1Scope :=
  art74p1Mapping.statement .penalty "县级以上人民政府农业农村、林业草原主管部门"
    (decode := art74p1Mapping.decodeExact
      "对生产经营假种子的，责令停止生产经营，没收违法所得和种子，吊销种子生产经营许可证，并处罚款"
      "违反本法第四十八条规定，生产经营假种子的，由县级以上人民政府农业农村、林业草原主管部门责令停止生产经营，没收违法所得和种子，吊销种子生产经营许可证；违法生产经营的货值金额不足二万元的，并处二万元以上二十万元以下罚款；货值金额二万元以上的，并处货值金额十倍以上二十倍以下罚款")
    (prerequisites := ["违反本法第四十八条规定，生产经营假种子"])
    (quantityConstraint := some "货值金额不足二万元的，并处二万元以上二十万元以下罚款；货值金额二万元以上的，并处货值金额十倍以上二十倍以下罚款")

@[legal_model] def art74p2Scope : LegalModel (List Art74FakeSeedSanction) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 74 "2"
    "因生产经营假种子犯罪被判处有期徒刑以上刑罚的，种子企业或者其他单位的法定代表人、直接负责的主管人员自刑罚执行完毕之日起五年内不得担任种子企业的法定代表人、高级管理人员。").literalModel
    "因生产经营假种子犯罪被判有期徒刑以上刑罚的责任人员五年内行业禁入。"
    "对应第74条第2款。"
    [.fiveYearOfficeBar]

@[legal_model] def art74p2Mapping : LegalModel.EnumerationMapping art74p2Scope :=
  art74p2Scope.mapSingleExplicit "因生产经营假种子犯罪被判处有期徒刑以上刑罚的，种子企业或者其他单位的法定代表人、直接负责的主管人员自刑罚执行完毕之日起五年内不得担任种子企业的法定代表人、高级管理人员"
  [.fiveYearOfficeBar]

@[norm_projection] def art74p2Projection : LegalModel.EnumerationProjection art74p2Scope :=
  art74p2Mapping.statement .prohibition "种子企业或者其他单位的法定代表人、直接负责的主管人员"
    (decode := art74p2Mapping.decodeWrapped "因生产经营假种子犯罪被判处有期徒刑以上刑罚的，种子企业或者其他单位的法定代表人、直接负责的主管人员自刑罚执行完毕之日起五年内")
    (prerequisites := ["因生产经营假种子犯罪被判处有期徒刑以上刑罚"])
    (proceduralTiming := some "自刑罚执行完毕之日起五年内")
    (quantityConstraint := some "五年内")

/-- 第75条劣种子行政处罚与五年行业禁入。 -/
@[legal_model, legal_non_action] inductive Art75InferiorSeedSanction where
  | adminPenaltyAndConditionalRevocation
  | fiveYearOfficeBar
  deriving DecidableEq, Repr

@[legal_model] def art75p1Scope : LegalModel (List Art75InferiorSeedSanction) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 75 "1" art75p1.quotation).literalModel
    "生产经营劣种子的责令停止、没收、分档罚款及情节严重吊销许可证处罚。"
    "对应第75条第1款。"
    [.adminPenaltyAndConditionalRevocation]

@[legal_model] def art75p1Mapping : LegalModel.EnumerationMapping art75p1Scope :=
  art75p1Scope.mapSingleExplicit "违反本法第四十八条规定，生产经营劣种子的，由县级以上人民政府农业农村、林业草原主管部门责令停止生产经营，没收违法所得和种子；违法生产经营的货值金额不足二万元的，并处一万元以上十万元以下罚款；货值金额二万元以上的，并处货值金额五倍以上十倍以下罚款；情节严重的，吊销种子生产经营许可证"
  [.adminPenaltyAndConditionalRevocation]

@[norm_projection] def art75p1Projection : LegalModel.EnumerationProjection art75p1Scope :=
  art75p1Mapping.statement .penalty "县级以上人民政府农业农村、林业草原主管部门"
    (decode := art75p1Mapping.decodeExact
      "对生产经营劣种子的，责令停止生产经营，没收违法所得和种子，并处罚款；情节严重的，吊销种子生产经营许可证"
      "违反本法第四十八条规定，生产经营劣种子的，由县级以上人民政府农业农村、林业草原主管部门责令停止生产经营，没收违法所得和种子；违法生产经营的货值金额不足二万元的，并处一万元以上十万元以下罚款；货值金额二万元以上的，并处货值金额五倍以上十倍以下罚款；情节严重的，吊销种子生产经营许可证")
    (prerequisites := ["违反本法第四十八条规定，生产经营劣种子"])
    (quantityConstraint := some "货值金额不足二万元的，并处一万元以上十万元以下罚款；货值金额二万元以上的，并处货值金额五倍以上十倍以下罚款")

@[legal_model] def art75p2Scope : LegalModel (List Art75InferiorSeedSanction) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_031", "2021-12-24"⟩ 75 "2"
    "因生产经营劣种子犯罪被判处有期徒刑以上刑罚的，种子企业或者其他单位的法定代表人、直接负责的主管人员自刑罚执行完毕之日起五年内不得担任种子企业的法定代表人、高级管理人员。").literalModel
    "因生产经营劣种子犯罪被判有期徒刑以上刑罚的责任人员五年内行业禁入。"
    "对应第75条第2款。"
    [.fiveYearOfficeBar]

@[legal_model] def art75p2Mapping : LegalModel.EnumerationMapping art75p2Scope :=
  art75p2Scope.mapSingleExplicit "因生产经营劣种子犯罪被判处有期徒刑以上刑罚的，种子企业或者其他单位的法定代表人、直接负责的主管人员自刑罚执行完毕之日起五年内不得担任种子企业的法定代表人、高级管理人员"
  [.fiveYearOfficeBar]

@[norm_projection] def art75p2Projection : LegalModel.EnumerationProjection art75p2Scope :=
  art75p2Mapping.statement .prohibition "种子企业或者其他单位的法定代表人、直接负责的主管人员"
    (decode := art75p2Mapping.decodeWrapped "因生产经营劣种子犯罪被判处有期徒刑以上刑罚的，种子企业或者其他单位的法定代表人、直接负责的主管人员自刑罚执行完毕之日起五年内")
    (prerequisites := ["因生产经营劣种子犯罪被判处有期徒刑以上刑罚"])
    (proceduralTiming := some "自刑罚执行完毕之日起五年内")
    (quantityConstraint := some "五年内")

end CnLaw.Semantics.Economic.SeedLaw.Quality
