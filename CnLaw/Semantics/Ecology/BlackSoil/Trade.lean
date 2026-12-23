import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国黑土地保护法（2022-06-24 通过，2022-08-01 施行）
生态环境部原文 https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019525.shtml

第20条第二句禁令 → 第37条参照入口 → 第32条分行为处罚及罚款区间。
按同一行为逐项核定。金额以分计，体积为正分母有理数（立方米）。
不推定黑土来源、管辖或裁量结果，不合并数个行为的处罚。
-/

namespace CnLaw.Semantics.BlackSoil
open CnLaw CnLaw.Organization

@[legal_source] def art20 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_021", "2022-06-24", ArticleId.ordinary 20, "1"⟩
  quotation := "任何组织和个人不得破坏黑土地资源和生态环境。禁止盗挖、滥挖和非法买卖黑土。国务院自然资源主管部门会同农业农村、水行政、公安、交通运输、市场监督管理等部门应当建立健全保护黑土地资源监督管理制度，提高对盗挖、滥挖、非法买卖黑土和其他破坏黑土地资源、生态环境行为的综合治理能力。"

/-- 任何组织或个人是否触及第二句中的至少一项禁令。 -/
@[legal_model] def prohibited (theft excessive illegalTrade : FactStatus) : FactStatus :=
  (theft.or excessive).or illegalTrade

@[legal_model] def ban : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art20
     methods := [.literal]
     conclusion := "三类行为逐项禁止，任一成立即触及第二句。"
     scopeNote := "仅判断本法直接适用范围内的第二句，不判断一般破坏行为或监管职责。"
     externalFacts := ["盗挖、滥挖、非法买卖黑土分别核定。"] }, prohibited⟩

theorem ban_iff (t e i : FactStatus) :
    ban.expected t e i = .established ↔
      t = .established ∨ e = .established ∨ i = .established := by
  cases t <;> cases e <;> cases i <;> decide

/-- 第37条的特殊范围须先查明有关法律是否就该行为作了规定。 -/
@[legal_model, legal_non_action] inductive Scope where
  | direct
  | special (coveredByOtherLaw : FactStatus)
  | outside
  | unresolved
  deriving DecidableEq

attribute [legal_auxiliary "本法适用范围外的技术分类状态"] Scope.outside
attribute [legal_auxiliary "适用范围尚待外部核定的技术状态"] Scope.unresolved

/-- 是否进入第32条（直接适用或参照）。否定只排除此路径。 -/
@[legal_model] def access : Scope → FactStatus
  | .direct => .established
  | .special covered => covered.not
  | .outside => .negated
  | .unresolved => .undetermined

@[legal_source] def art37 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_021", "2022-06-24", ArticleId.ordinary 37, "1"⟩
  quotation := "林地、草原、湿地、河湖等范围内黑土的保护，适用《中华人民共和国森林法》、《中华人民共和国草原法》、《中华人民共和国湿地保护法》、《中华人民共和国水法》等有关法律；有关法律对盗挖、滥挖、非法买卖黑土未作规定的，参照本法第三十二条的规定处罚。"

@[legal_model] def route : LegalModel (Scope → FactStatus) :=
  ⟨{ source := art37
     methods := [.literal]
     conclusion := "林地等范围仅在有关法律未规定该类行为时参照第32条，未查明不能代替未规定。"
     scopeNote := "限盗挖、滥挖、非法买卖黑土的处罚入口，不推导其他法律的后果。"
     externalFacts := ["直接适用、特殊范围、范围外或未定的分类及相关法律核查结果。"] }, access⟩

@[legal_model] def scopesModel : LegalModel (List Scope) :=
  LegalModel.literal art37
    "区分本法直接适用与林地、草原、湿地、河湖等范围参照适用两类法定路径。"
    "仅核对两类法定适用路径。"
    [.direct, .special .negated]
    (supporting := [.related art20 "本法直接适用的黑土保护范围。"])

@[legal_model] def scopesMapping : LegalModel.EnumerationMapping scopesModel :=
  scopesModel.mapAtoms [
    ("盗挖、滥挖和非法买卖黑土", .direct),
    ("林地、草原、湿地、河湖等范围内黑土", .special .negated)]

theorem access_iff (s : Scope) :
    route.expected s = .established ↔ s = .direct ∨ s = .special .negated := by
  cases s with
  | special c => cases c <;> decide
  | _ => decide

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_021", "2022-06-24", ArticleId.ordinary 32, "1"⟩
  quotation := "违反本法第二十条规定，盗挖、滥挖黑土的，依照土地管理等有关法律法规的规定从重处罚。"

/-- 盗挖或滥挖转致从重处罚，单有非法交易不能触发此款。 -/
@[legal_model] def aggravate (s : Scope) (theft excessive : FactStatus) : FactStatus :=
  (access s).and (theft.or excessive)

@[legal_model] def digging : LegalModel (Scope → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p1
     methods := [.literal, .systematic]
     conclusion := "仅取第20条禁令中的盗挖或滥挖，进入转致从重路径。"
     scopeNote := "不计算土地管理等法律法规中的具体处罚。"
     supporting := [⟨art20, .relatedProvision, "同版第20条第二句的两种挖取行为。"⟩,
                    ⟨art37, .relatedProvision, "同版第37条的参照条件。"⟩]
     externalFacts := ["范围及盗挖、滥挖黑土事实。"] }, aggravate⟩

theorem digging_iff (s : Scope) (t e : FactStatus) :
    digging.expected s t e = .established ↔
      (s = .direct ∨ s = .special .negated) ∧ (t = .established ∨ e = .established) := by
  change (route.expected s).and (t.or e) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, access_iff]
  cases t <;> cases e <;> simp [FactStatus.or]

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_021", "2022-06-24", ArticleId.ordinary 32, "2"⟩
  quotation := "非法出售黑土的，由县级以上地方人民政府市场监督管理、农业农村、自然资源等部门按照职责分工没收非法出售的黑土和违法所得，并处每立方米五百元以上五千元以下罚款；明知是非法出售的黑土而购买的，没收非法购买的黑土，并处货值金额一倍以上三倍以下罚款。"

/-- 同一笔黑土交易。买方须另查购买及明知，卖方不以买方明知为条件。 -/
@[legal_model, legal_non_action] inductive Party where
  | seller
  | buyer (purchased knew : FactStatus)
  deriving DecidableEq

/-- 本款明列的没收对象和并处罚款基准。 -/
@[legal_model, legal_non_action] inductive Sanction where
  | soilAndProceedsPerVolume
  | soilPerValue
  deriving DecidableEq

/-- 待核、未触发和已触发本款严格区分。 -/
@[legal_model, legal_non_action] inductive Outcome where
  | pending
  | excluded
  | applies (effect : Sanction)
  deriving DecidableEq

attribute [legal_auxiliary "触发条件尚待外部核定的技术状态"] Outcome.pending
attribute [legal_auxiliary "未触发本款处罚的技术状态"] Outcome.excluded

@[legal_model] def partiesModel : LegalModel (List Party) :=
  art32p2.literalModel
    "第 32 条第 2 款区分非法出售黑土与明知非法出售而购买两类违法交易相对方。"
    "仅核对两类交易相对方。"
    [.seller, .buyer .established .established]

@[legal_model] def partiesMapping : LegalModel.EnumerationMapping partiesModel :=
  partiesModel.mapAtoms [
    ("非法出售黑土的", .seller),
    ("明知是非法出售的黑土而购买的", .buyer .established .established)]

@[legal_model] def sanctionsModel : LegalModel (List Sanction) :=
  art32p2.literalModel
    "第 32 条第 2 款明列按体积与按货值两类没收及罚款组合。"
    "仅核对两类法定处罚组合。"
    [.soilAndProceedsPerVolume, .soilPerValue]

@[legal_model] def sanctionsMapping : LegalModel.EnumerationMapping sanctionsModel :=
  sanctionsModel.mapAtoms [
    ("没收非法出售的黑土和违法所得，并处每立方米五百元以上五千元以下罚款", .soilAndProceedsPerVolume),
    ("没收非法购买的黑土，并处货值金额一倍以上三倍以下罚款", .soilPerValue)]

@[legal_model] def outcomesModel : LegalModel (List Outcome) :=
  art32p2.literalModel
    "第 32 条第 2 款触发后适用两类对应的具体处罚结果。"
    "仅核对已触发状态下的两类法定处罚结果。"
    [.applies .soilAndProceedsPerVolume, .applies .soilPerValue]

@[legal_model] def outcomesMapping : LegalModel.EnumerationMapping outcomesModel :=
  outcomesModel.mapAtoms [
    ("没收非法出售的黑土和违法所得，并处每立方米五百元以上五千元以下罚款", .applies .soilAndProceedsPerVolume),
    ("没收非法购买的黑土，并处货值金额一倍以上三倍以下罚款", .applies .soilPerValue)]

@[legal_model] def impose (s : Scope) (illegalSale : FactStatus) (p : Party) : Outcome :=
  let common := (access s).and illegalSale
  let trigger := match p with
    | .seller => common
    | .buyer bought knew => common.and (bought.and knew)
  match trigger with
  | .undetermined => .pending
  | .negated => .excluded
  | .established => match p with
    | .seller => .applies .soilAndProceedsPerVolume
    | .buyer .. => .applies .soilPerValue

@[legal_model] def trade : LegalModel (Scope → FactStatus → Party → Outcome) :=
  ⟨{ source := art32p2
     methods := [.literal, .systematic]
     conclusion := "出售方没收黑土及违法所得并按体积处罚，购买方须明知且购买，没收黑土并按货值处罚。"
     scopeNote := "仅本款列明的效果，不判断部门分工、一般免责或刑事责任。"
     supporting := [⟨art37, .relatedProvision, "同版第37条的参照条件。"⟩]
     externalFacts := ["范围、非法出售、购买事实和买方明知分别核定。"] }, impose⟩

theorem seller_iff (s : Scope) (i : FactStatus) :
    trade.expected s i .seller = .applies .soilAndProceedsPerVolume ↔
      access s = .established ∧ i = .established := by
  change impose s i .seller = _ ↔ _
  unfold impose
  cases access s <;> cases i <;> decide

theorem buyer_iff (s : Scope) (i b k : FactStatus) :
    trade.expected s i (.buyer b k) = .applies .soilPerValue ↔
      access s = .established ∧ i = .established ∧ b = .established ∧ k = .established := by
  change impose s i (.buyer b k) = _ ↔ _
  unfold impose
  cases access s <;> cases i <;> cases b <;> cases k <;> decide

theorem knowledge_boundary (s : Scope) (h : access s = .established) :
    impose s .established (.buyer .established .undetermined) = .pending ∧
    impose s .established (.buyer .established .negated) = .excluded ∧
    impose s .established (.buyer .established .established) = .applies .soilPerValue := by
  unfold impose
  rw [h]
  decide

theorem special_boundary (p : Party) :
    impose (.special .established) .established p = .excluded ∧
    impose (.special .negated) .established p = impose .direct .established p := by
  cases p <;> exact ⟨rfl, rfl⟩

/-- 有关法律尚未核清，只要交易要件未被否定，也不能直接转入处罚。 -/
theorem special_pending (p : Party) (h : impose .direct .established p ≠ .excluded) :
    impose (.special .undetermined) .established p = .pending := by
  cases p with
  | seller => rfl
  | buyer b k => cases b <;> cases k <;> first | rfl | exact absurd rfl h

/-- 依处罚种类限定计量输入。卖方用分子和正分母，买方用整数分表示货值。 -/
@[legal_model] abbrev Basis : Sanction → Type
  | .soilAndProceedsPerVolume => Nat × {d : Nat // 0 < d}
  | .soilPerValue => Nat

/-- 在已核定的计量基数上检查拟罚款（分）。交叉相乘保留不足一立方米的部分。 -/
@[legal_model] def within : (effect : Sanction) → Basis effect → Nat → Bool
  | .soilAndProceedsPerVolume, (n, d), fine =>
    decide (50000 * n ≤ fine * d.val ∧ fine * d.val ≤ 500000 * n)
  | .soilPerValue, value, fine => decide (value ≤ fine ∧ fine ≤ 3 * value)

@[legal_model] def fineBand : LegalModel ((e : Sanction) → Basis e → Nat → Bool) :=
  ⟨{ source := art32p2
     methods := [.literal]
     conclusion := "两端均含。出售按每立方米500至5000元，明知购买按货值1至3倍。"
     scopeNote := "只验算已触发的罚款区间，零基数的算术结果不认定交易成立或应作零元处罚。"
     assumptions := ["按体积同比例计算，不取整体积，不指定实务舍入方法。"]
     externalFacts := ["非法出售体积或非法购买货值及拟罚金额已核定。"] }, within⟩

theorem volume_iff (n d f : Nat) (hd : 0 < d) :
    fineBand.expected .soilAndProceedsPerVolume (n, ⟨d, hd⟩) f = true ↔
      50000 * n ≤ f * d ∧ f * d ≤ 500000 * n := by
  exact decide_eq_true_iff

theorem volume_endpoints (n : Nat) :
    within .soilAndProceedsPerVolume (n, ⟨1, by decide⟩) (50000 * n) = true ∧
    within .soilAndProceedsPerVolume (n, ⟨1, by decide⟩) (500000 * n) = true ∧
    within .soilAndProceedsPerVolume (n, ⟨1, by decide⟩) (500000 * n + 1) = false := by
  simp [within] <;> omega

theorem value_outside_iff (v f : Nat) :
    fineBand.expected .soilPerValue v f = false ↔ f < v ∨ 3 * v < f := by
  change within .soilPerValue v f = false ↔ _
  simp [within, Basis] <;> omega

theorem value_endpoints (v : Nat) :
    within .soilPerValue v v = true ∧ within .soilPerValue v (3 * v) = true ∧
    within .soilPerValue v (3 * v + 1) = false ∧
    (0 < v → within .soilPerValue v (v - 1) = false) := by
  simp [within, Basis] <;> omega

/-- 合成计量边界。若按比例所得上限不足一分，整数分域中无可选金额。
这取决于计量与金额精度，不据此认定法条缺陷。 -/
theorem subFen_no_amount (n d f : Nat) (hd : 0 < d) (hn : 0 < n)
    (tiny : 500000 * n < d) :
    within .soilAndProceedsPerVolume (n, ⟨d, hd⟩) f = false := by
  by_cases h : f = 0
  · simp [within, h] <;> omega
  · have lower : d ≤ f * d := by
      simpa using Nat.mul_le_mul_right d (show 1 ≤ f by omega)
    simp [within] <;> omega

example : ∀ f, within .soilAndProceedsPerVolume (1, ⟨1000000, by decide⟩) f = false :=
  fun f => subFen_no_amount 1 1000000 f (by decide) (by decide) (by decide)

/-- 半立方米与等值表示，另验货值零分、一分。 -/
example :
    within .soilAndProceedsPerVolume (1, ⟨2, by decide⟩) 24999 = false ∧
    within .soilAndProceedsPerVolume (1, ⟨2, by decide⟩) 25000 = true ∧
    within .soilAndProceedsPerVolume (2, ⟨4, by decide⟩) 25000 = true ∧
    within .soilAndProceedsPerVolume (1, ⟨2, by decide⟩) 250000 = true ∧
    within .soilAndProceedsPerVolume (1, ⟨2, by decide⟩) 250001 = false ∧
    within .soilPerValue 0 1 = false ∧ within .soilPerValue 1 3 = true ∧
    within .soilPerValue 1 4 = false := by decide


/-! ## NormVerify 逐条原文—规则对照投影（第 20、32、37 条） -/

/-- 第 20、32、37 条逐条机器核验规范项。 -/
@[legal_model, legal_non_action] inductive BlackSoilTradeNormClause where
  | art20p1r0
  | art20p1r1
  | art20p1r2
  | art32p1r0
  | art32p2r0
  | art37p1r0
  | art37p1r1
  deriving DecidableEq

-- 第 20 条
@[legal_model] def nvart20p1r0Model : LegalModel (List BlackSoilTradeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_021", "2022-06-24"⟩ 20 "1" "任何组织和个人不得破坏黑土地资源和生态环境。").literalModel
    "第 20 条第 1 款/项规范（记录 0）。"
    "仅核对第 20 条第 1 款/项对应规范。"
    [.art20p1r0]

@[legal_model] def nvart20p1r0Mapping : LegalModel.EnumerationMapping nvart20p1r0Model :=
  nvart20p1r0Model.mapSingleExplicit "任何组织和个人不得破坏黑土地资源和生态环境" [.art20p1r0]

@[norm_projection] def nvart20p1r0Projection : LegalModel.EnumerationProjection nvart20p1r0Model :=
  nvart20p1r0Mapping.statement .prohibition "任何组织和个人"
    (decode := nvart20p1r0Mapping.decodeExact "不得破坏黑土地资源和生态环境" "任何组织和个人不得破坏黑土地资源和生态环境")

@[legal_model] def nvart20p1r1Model : LegalModel (List BlackSoilTradeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_021", "2022-06-24"⟩ 20 "1" "禁止盗挖、滥挖和非法买卖黑土。").literalModel
    "第 20 条第 1 款/项规范（记录 1）。"
    "仅核对第 20 条第 1 款/项对应规范。"
    [.art20p1r1]

@[legal_model] def nvart20p1r1Mapping : LegalModel.EnumerationMapping nvart20p1r1Model :=
  nvart20p1r1Model.mapSingleExplicit "禁止盗挖、滥挖和非法买卖黑土" [.art20p1r1]

@[norm_projection] def nvart20p1r1Projection : LegalModel.EnumerationProjection nvart20p1r1Model :=
  nvart20p1r1Mapping.statement .prohibition "任何组织和个人"

@[legal_model] def nvart20p1r2Model : LegalModel (List BlackSoilTradeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_021", "2022-06-24"⟩ 20 "1" "国务院自然资源主管部门会同农业农村、水行政、公安、交通运输、市场监督管理等部门应当建立健全保护黑土地资源监督管理制度，提高对盗挖、滥挖、非法买卖黑土和其他破坏黑土地资源、生态环境行为的综合治理能力。").literalModel
    "第 20 条第 1 款/项规范（记录 2）。"
    "仅核对第 20 条第 1 款/项对应规范。"
    [.art20p1r2]

@[legal_model] def nvart20p1r2Mapping : LegalModel.EnumerationMapping nvart20p1r2Model :=
  nvart20p1r2Model.mapSingleExplicit "国务院自然资源主管部门会同农业农村、水行政、公安、交通运输、市场监督管理等部门应当建立健全保护黑土地资源监督管理制度，提高对盗挖、滥挖、非法买卖黑土和其他破坏黑土地资源、生态环境行为的综合治理能力"
  [.art20p1r2]

@[norm_projection] def nvart20p1r2Projection : LegalModel.EnumerationProjection nvart20p1r2Model :=
  nvart20p1r2Mapping.statement .duty "国务院自然资源主管部门会同农业农村、水行政、公安、交通运输、市场监督管理等部门"
    (decode := nvart20p1r2Mapping.decodeExact "建立健全保护黑土地资源监督管理制度，提高对盗挖、滥挖、非法买卖黑土和其他破坏黑土地资源、生态环境行为的综合治理能力" "国务院自然资源主管部门会同农业农村、水行政、公安、交通运输、市场监督管理等部门应当建立健全保护黑土地资源监督管理制度，提高对盗挖、滥挖、非法买卖黑土和其他破坏黑土地资源、生态环境行为的综合治理能力")

-- 第 32 条
@[legal_model] def nvart32p1r0Model : LegalModel (List BlackSoilTradeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_021", "2022-06-24"⟩ 32 "1" "违反本法第二十条规定，盗挖、滥挖黑土的，依照土地管理等有关法律法规的规定从重处罚。").literalModel
    "第 32 条第 1 款/项规范（记录 0）。"
    "仅核对第 32 条第 1 款/项对应规范。"
    [.art32p1r0]

@[legal_model] def nvart32p1r0Mapping : LegalModel.EnumerationMapping nvart32p1r0Model :=
  nvart32p1r0Model.mapSingleExplicit "违反本法第二十条规定，盗挖、滥挖黑土的，依照土地管理等有关法律法规的规定从重处罚" [.art32p1r0]

@[norm_projection] def nvart32p1r0Projection : LegalModel.EnumerationProjection nvart32p1r0Model :=
  nvart32p1r0Mapping.statement .penalty "盗挖、滥挖黑土的行为人"
    (decode := nvart32p1r0Mapping.decodeExact "依照土地管理等有关法律法规的规定从重处罚" "违反本法第二十条规定，盗挖、滥挖黑土的，依照土地管理等有关法律法规的规定从重处罚")
    (prerequisites := ["违反本法第二十条规定，盗挖、滥挖黑土"])

@[legal_model] def nvart32p2r0Model : LegalModel (List BlackSoilTradeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_021", "2022-06-24"⟩ 32 "2" "非法出售黑土的，由县级以上地方人民政府市场监督管理、农业农村、自然资源等部门按照职责分工没收非法出售的黑土和违法所得，并处每立方米五百元以上五千元以下罚款；明知是非法出售的黑土而购买的，没收非法购买的黑土，并处货值金额一倍以上三倍以下罚款。").literalModel
    "第 32 条第 2 款/项规范（记录 0）。"
    "仅核对第 32 条第 2 款/项对应规范。"
    [.art32p2r0]

@[legal_model] def nvart32p2r0Mapping : LegalModel.EnumerationMapping nvart32p2r0Model :=
  nvart32p2r0Model.mapSingleExplicit "非法出售黑土的，由县级以上地方人民政府市场监督管理、农业农村、自然资源等部门按照职责分工没收非法出售的黑土和违法所得，并处每立方米五百元以上五千元以下罚款；明知是非法出售的黑土而购买的，没收非法购买的黑土，并处货值金额一倍以上三倍以下罚款"
  [.art32p2r0]

@[norm_projection] def nvart32p2r0Projection : LegalModel.EnumerationProjection nvart32p2r0Model :=
  nvart32p2r0Mapping.statement .penalty "县级以上地方人民政府市场监督管理、农业农村、自然资源等部门"
    (decode := nvart32p2r0Mapping.decodeExact "没收非法出售的黑土和违法所得，并处每立方米五百元以上五千元以下罚款；明知是非法出售的黑土而购买的，没收非法购买的黑土，并处货值金额一倍以上三倍以下罚款" "非法出售黑土的，由县级以上地方人民政府市场监督管理、农业农村、自然资源等部门按照职责分工没收非法出售的黑土和违法所得，并处每立方米五百元以上五千元以下罚款；明知是非法出售的黑土而购买的，没收非法购买的黑土，并处货值金额一倍以上三倍以下罚款")
    (prerequisites := ["非法出售黑土；明知是非法出售的黑土而购买"])
    (quantityConstraint := some "每立方米五百元以上五千元以下罚款；货值金额一倍以上三倍以下罚款")

-- 第 37 条
@[legal_model] def nvart37p1r0Model : LegalModel (List BlackSoilTradeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_021", "2022-06-24"⟩ 37 "1" "林地、草原、湿地、河湖等范围内黑土的保护，适用《中华人民共和国森林法》、《中华人民共和国草原法》、《中华人民共和国湿地保护法》、《中华人民共和国水法》等有关法律；").literalModel
    "第 37 条第 1 款/项规范（记录 0）。"
    "仅核对第 37 条第 1 款/项对应规范。"
    [.art37p1r0]

@[legal_model] def nvart37p1r0Mapping : LegalModel.EnumerationMapping nvart37p1r0Model :=
  nvart37p1r0Model.mapSingleExplicit "林地、草原、湿地、河湖等范围内黑土的保护，适用《中华人民共和国森林法》、《中华人民共和国草原法》、《中华人民共和国湿地保护法》、《中华人民共和国水法》等有关法律"
  [.art37p1r0]

@[norm_projection] def nvart37p1r0Projection : LegalModel.EnumerationProjection nvart37p1r0Model :=
  nvart37p1r0Mapping.statement .procedure "林地、草原、湿地、河湖等范围内黑土的保护"
    (decode := nvart37p1r0Mapping.decodeExact "适用《中华人民共和国森林法》、《中华人民共和国草原法》、《中华人民共和国湿地保护法》、《中华人民共和国水法》等有关法律" "林地、草原、湿地、河湖等范围内黑土的保护，适用《中华人民共和国森林法》、《中华人民共和国草原法》、《中华人民共和国湿地保护法》、《中华人民共和国水法》等有关法律")
    (territorialScope := some "林地、草原、湿地、河湖等范围内黑土的保护")

@[legal_model] def nvart37p1r1Model : LegalModel (List BlackSoilTradeNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_021", "2022-06-24"⟩ 37 "1" "有关法律对盗挖、滥挖、非法买卖黑土未作规定的，参照本法第三十二条的规定处罚。").literalModel
    "第 37 条第 1 款/项规范（记录 1）。"
    "仅核对第 37 条第 1 款/项对应规范。"
    [.art37p1r1]

@[legal_model] def nvart37p1r1Mapping : LegalModel.EnumerationMapping nvart37p1r1Model :=
  nvart37p1r1Model.mapSingleExplicit "有关法律对盗挖、滥挖、非法买卖黑土未作规定的，参照本法第三十二条的规定处罚" [.art37p1r1]

@[norm_projection] def nvart37p1r1Projection : LegalModel.EnumerationProjection nvart37p1r1Model :=
  nvart37p1r1Mapping.statement .procedure "有关法律对盗挖、滥挖、非法买卖黑土未作规定的"
    (decode := nvart37p1r1Mapping.decodeExact "参照本法第三十二条的规定处罚" "有关法律对盗挖、滥挖、非法买卖黑土未作规定的，参照本法第三十二条的规定处罚")
    (prerequisites := ["有关法律对盗挖、滥挖、非法买卖黑土未作规定"])

end CnLaw.Semantics.BlackSoil
