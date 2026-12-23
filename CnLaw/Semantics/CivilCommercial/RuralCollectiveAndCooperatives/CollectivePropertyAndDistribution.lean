import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国农村集体经济组织法》财产分类经营、收益量化分配、财务公开与审计监督

2024 年 6 月 28 日通过，2025 年 5 月 1 日起施行，现行有效（`cn_03_024`）。
官方文本来源：全国人大网（`http://www.npc.gov.cn/npc/c2/c30834/202406/t20240628_437883.html`），
逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/农村集体经济组织法`。

本模块建模并证明第五章尚未覆盖的全部 11 个条文（第 37–39、41–48 条）：
- 第 37–39、41 条：四类集体财产分类管理适用准据、非家庭承包土地经营方式、集体经营性建设用地优先保障与有偿使用、多样化新型集体经济发展途径；
- 第 42 条（联动第 40 条，覆盖总账线索 `fb163c0d6415`）：当年收益先按章程提取公积公益金，再按成员量化收益权份额进行精确整数有理数分配（单位：分，零浮点误差），
  严格证出配额守恒定理，并依据反隐藏冲突铁律证出“组织未行使第 40 条任意性量化权（份额和为零）时，第 42 条字面分配分母为零而无法执行”的规范衔接断裂，同时提供并列候选解释与守恒兜底补丁证明；
- 第 43–46 条：集体财产清查处置公开制度、财务会计核算与严禁集体资金存入个人账户、财务与重大事项公布及理事会真实性保证责任、会前十日提供年度经营/财务报告及收益分配方案查阅的精确临界边界；
- 第 47–48 条：农业农村/乡镇定期专项审计与审计机关对财政资金审计的二元职权分界，以及自觉接受监督义务。
-/

namespace CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectivePropertyAndDistribution

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的纯逻辑辅助定理，不承载独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "整数列表缩放求和恒等式，用于收益精确分配守恒证明"]
private theorem list_sum_map_mul (amount : Nat) (weights : List Nat) :
    (weights.map (amount * ·)).sum = amount * weights.sum := by
  induction weights with
  | nil => simp
  | cons w ws ih =>
    simp [ih, Nat.mul_add]

/-! ## 第 37–39、41 条：集体财产分类管理与多样化经营 -/

/-- 第 37 条：四类集体财产及其各自法定管理适用准据。 -/
@[legal_model, legal_non_action] inductive CollectivePropertyCategory where
  | agriculturalLand
  | homesteadAndConstructionLand
  | buildingsAndProductionFacilities
  | publicWelfareAndLivingFacilities
  deriving DecidableEq, Repr

@[legal_model] def collectivePropertyCategories : LegalModel (List CollectivePropertyCategory) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 37 "1"
       "集体所有和国家所有依法由农民集体使用的耕地、林地、草地以及其他依法用于农业的土地，依照农村土地承包的法律实行承包经营。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 37 "2"
          "集体所有的宅基地等建设用地，依照法律、行政法规和国家有关规定取得、使用、管理。",
        .relatedProvision, "第37条第2款"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 37 "3"
          "集体所有的建筑物、生产设施、农田水利设施，由农村集体经济组织按照国家有关规定和农村集体经济组织章程使用、管理。",
        .relatedProvision, "第37条第3款"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 37 "4"
          "集体所有的教育、科技、文化、卫生、体育、交通等设施和农村人居环境基础设施，依照法律法规、国家有关规定和农村集体经济组织章程使用、管理。",
        .relatedProvision, "第37条第4款"⟩]
     conclusion := "第37条按农用地、宅基地等建设用地、生产建筑物水利设施、科教文卫人居公益基础设施四类分设法定管理规则。"
     scopeNote := "仅判定四类财产对应准据的满足情况，不替代单行土地管理法或土地承包法的实体规则。" },
   [.agriculturalLand, .homesteadAndConstructionLand,
    .buildingsAndProductionFacilities, .publicWelfareAndLivingFacilities]⟩

@[legal_model] def collectivePropertyCategoriesMapping :
    LegalModel.EnumerationMapping collectivePropertyCategories :=
  { entries := [
      ("耕地、林地、草地以及其他依法用于农业的土地", [.agriculturalLand]),
      ("宅基地等建设用地", [.homesteadAndConstructionLand]),
      ("建筑物、生产设施、农田水利设施", [.buildingsAndProductionFacilities]),
      ("教育、科技、文化、卫生、体育、交通等设施和农村人居环境基础设施", [.publicWelfareAndLivingFacilities])] }

/-- 第 37 条：按财产类别核查对应法定准据是否满足（农用地核农村土地承包法，建设用地核法律法规及国家规定，生产/公益设施另核章程）。 -/
@[legal_model] def propertyRegimeCompliant :
    LegalModel (CollectivePropertyCategory → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := collectivePropertyCategories.reading.source
     methods := [.literal, .systematic]
     supporting := collectivePropertyCategories.reading.supporting
     conclusion := "农用地适用土地承包法；宅基地等建设用地适用法律、行政法规和国家有关规定；建筑物生产设施须符合国家有关规定和章程；公益及人居基础设施须同时符合法律法规、国家有关规定和章程。"
     scopeNote := "区分四类财产的章程与国家规定要求，避免混淆。"
     externalFacts := ["是否符合对应法律/行政法规、是否符合国家有关规定、是否符合本组织章程。"] },
   fun cat compliesLaw compliesStateRules compliesCharter =>
     match cat with
     | .agriculturalLand => compliesLaw
     | .homesteadAndConstructionLand => compliesLaw.and compliesStateRules
     | .buildingsAndProductionFacilities => compliesStateRules.and compliesCharter
     | .publicWelfareAndLivingFacilities => FactStatus.all [compliesLaw, compliesStateRules, compliesCharter]⟩

theorem art37_regime_distinctions (l s c : FactStatus) :
    propertyRegimeCompliant.expected .agriculturalLand l s c = l ∧
    propertyRegimeCompliant.expected .homesteadAndConstructionLand l s c = l.and s ∧
    propertyRegimeCompliant.expected .buildingsAndProductionFacilities l s c = s.and c ∧
    propertyRegimeCompliant.expected .publicWelfareAndLivingFacilities l s c = FactStatus.all [l, s, c] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第 38 条：依法应当实行家庭承包的耕地、林地、草地以外的其他农村土地的法定经营方式。 -/
@[legal_model, legal_non_action] inductive NonHouseholdLandMode where
  | directOperation
  | lawfulContracting
  | landRightLease
  | landRightEquityShare
  deriving DecidableEq, Repr

@[legal_model] def nonHouseholdLandModes : LegalModel (List NonHouseholdLandMode) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 38 "1"
       "依法应当实行家庭承包的耕地、林地、草地以外的其他农村土地，农村集体经济组织可以直接组织经营或者依法实行承包经营，也可以依法采取土地经营权出租、入股等方式经营。"
     methods := [.literal]
     conclusion := "非依法应当实行家庭承包的农村土地可由组织直接经营、依法承包经营，或以土地经营权出租、入股等方式经营。"
     scopeNote := "前提必须是“依法应当实行家庭承包的耕地、林地、草地以外的其他农村土地”，不得借本条规避法定家庭承包。" },
   [.directOperation, .lawfulContracting, .landRightLease, .landRightEquityShare]⟩

@[legal_model] def nonHouseholdLandModesMapping :
    LegalModel.EnumerationMapping nonHouseholdLandModes :=
  { entries := [
      ("直接组织经营", [.directOperation]),
      ("依法实行承包经营", [.lawfulContracting]),
      ("出租", [.landRightLease]),
      ("入股", [.landRightEquityShare])] }

@[legal_model] def nonHouseholdLandOperationPermitted :
    LegalModel (FactStatus → NonHouseholdLandMode → FactStatus → FactStatus) :=
  ⟨{ source := nonHouseholdLandModes.reading.source
     methods := [.literal]
     conclusion := "仅在土地不属于依法应当实行家庭承包的耕地林地草地，且符合对应法定条件时，方准采用本条四种方式之一经营。"
     scopeNote := "若属于依法应当实行家庭承包的耕地、林地、草地，则直接排除本条适用。"
     externalFacts := ["该土地是否属于依法应当实行家庭承包的耕地林地草地、具体经营方式是否依法办理。"] },
   fun subjectToHouseholdContract mode lawfulProcedure =>
     subjectToHouseholdContract.not.and
       ((FactStatus.ofBool (nonHouseholdLandModes.expected.contains mode)).and lawfulProcedure)⟩

theorem art38_household_contract_land_excluded (m : NonHouseholdLandMode) (p : FactStatus) :
    nonHouseholdLandOperationPermitted.expected .established m p = .negated := by
  cases m <;> rfl

/-- 第 39 条：集体经营性建设用地的合规使用与有偿流转条件。 -/
@[legal_model] structure CommercialLandUseFacts where
  meetsStateRegulations : FactStatus
  prioritizesRuralIndustryAndConstruction : FactStatus
  paidTransferByGrantOrLease : FactStatus
  lawfulProcedureCompleted : FactStatus

@[legal_model] def commercialConstructionLandUseCompliant :
    LegalModel (CommercialLandUseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 39 "1"
       "对符合国家规定的集体经营性建设用地，农村集体经济组织应当优先用于保障乡村产业发展和乡村建设，也可以依法通过出让、出租等方式交由单位或者个人有偿使用。"
     methods := [.literal]
     conclusion := "前提为符合国家规定；须优先保障乡村产业发展与乡村建设；通过出让、出租等方式交由单位或个人有偿使用时须依法履行程序。"
     scopeNote := "涉及出让、出租方案决策还须符合第26条第1款第9项成员大会职权。"
     externalFacts := ["是否符合国家规定、是否已满足优先保障乡村产业发展与乡村建设、是否涉及对外有偿出让出租及程序合法性。"] },
   fun f =>
     let transferOk := match f.paidTransferByGrantOrLease with
       | .established => f.lawfulProcedureCompleted
       | .negated => .established
       | .undetermined => .undetermined
     FactStatus.all [f.meetsStateRegulations, f.prioritizesRuralIndustryAndConstruction, transferOk]⟩

theorem art39_paid_transfer_requires_lawful_procedure :
    commercialConstructionLandUseCompliant.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    commercialConstructionLandUseCompliant.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    commercialConstructionLandUseCompliant.expected ⟨.established, .established, .negated, .negated⟩ = .established := by
  decide

/-- 第 41 条：发展新型农村集体经济的四类明列途径。 -/
@[legal_model, legal_non_action] inductive NewCollectivePathway where
  | resourceContracting
  | propertyLeasing
  | brokerageService
  | operatingPropertyEquity
  deriving DecidableEq, Repr

@[legal_model] def newCollectivePathways : LegalModel (List NewCollectivePathway) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 41 "1"
       "农村集体经济组织可以探索通过资源发包、物业出租、居间服务、经营性财产参股等多样化途径发展新型农村集体经济。"
     methods := [.literal]
     conclusion := "第41条明列资源发包、物业出租、居间服务、经营性财产参股四类法定发展途径并留有“等”字开放空间。"
     scopeNote := "属授权性规范，具体项目仍受第35条禁止性规范及第26条重大事项表决规则约束。" },
   [.resourceContracting, .propertyLeasing, .brokerageService, .operatingPropertyEquity]⟩

@[legal_model] def newCollectivePathwaysMapping :
    LegalModel.EnumerationMapping newCollectivePathways :=
  { entries := [
      ("资源发包", [.resourceContracting]),
      ("物业出租", [.propertyLeasing]),
      ("居间服务", [.brokerageService]),
      ("经营性财产参股", [.operatingPropertyEquity])] }

theorem art41_all_pathways_listed (p : NewCollectivePathway) :
    newCollectivePathways.expected.contains p = true := by
  cases p <;> decide

/-! ## 第 42 条（联动第 40 条）：当年收益两段分配引擎与未量化组织分母为零断裂（线索 `fb163c0d6415`） -/

/-- 精确有理数分配池：各成员分子列表与共用正分母，杜绝整数除法截断误差。 -/
@[legal_model] structure IncomeDistributionPool where
  numerators : List Nat
  denominator : Nat
  positive : 0 < denominator

/-- 第 42 条收益分配输入（金额单位：分）：
- `annualIncomeFen`：当年收益总额；
- `reserveFen`：按章程规定提取的公积公益金（用于弥补亏损、扩大生产经营等）；
- `memberQuantifiedShares`：依第 40 条量化给各成员的集体经营性财产收益权份额列表。 -/
@[legal_model] structure AnnualIncomeInput where
  annualIncomeFen : Nat
  reserveFen : Nat
  memberQuantifiedShares : List Nat

/-- 第 42 条字面规则：
1. 若提取公积公益金超过当年收益或成员列表为空，失败关闭返回 `none`；
2. `distributable = annualIncomeFen - reserveFen`；
3. 当 `distributable = 0` 时，各成员分配 `0/1`；
4. 当 `distributable > 0` 时，严格按成员量化份额之和 `totalShares = memberQuantifiedShares.sum` 作分母分配；
   若未量化（`totalShares = 0`），分母为零无计算依据，忠实返回 `none`（严禁擅自编造替代分母隐藏冲突）。 -/
@[legal_model] def allocateAnnualIncome :
    LegalModel (AnnualIncomeInput → Option IncomeDistributionPool) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 42 "1"
       "农村集体经济组织当年收益应当按照农村集体经济组织章程规定提取公积公益金，用于弥补亏损、扩大生产经营等，剩余的可分配收益按照量化给农村集体经济组织成员的集体经营性财产收益权份额进行分配。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 40 "1"
          "农村集体经济组织可以将集体所有的经营性财产的收益权以份额形式量化到本农村集体经济组织成员，作为其参与集体收益分配的基本依据。",
        .relatedProvision, "第40条第1款使用“可以”授权而非强制要求量化，导致未量化组织按第42条分配时分母为零。"⟩]
     conclusion := "当年收益先扣减按章程提取的公积公益金，剩余可分配收益严格按各成员量化份额比例分配；若存在正的可分配收益但组织尚未完成量化（总份额为零），字面规则因分母为零而无法算出任何成员份额。"
     scopeNote := "金额单位为分，采用精确有理数保留全部精度；不擅自虚构章程未规定的替代分配口径。"
     externalFacts := ["当年收益额、按章程提取的公积公益金额、各成员经确认的量化收益权份额。"] },
   fun inp =>
     if inp.memberQuantifiedShares.isEmpty || inp.reserveFen > inp.annualIncomeFen then none
     else
       let distributable := inp.annualIncomeFen - inp.reserveFen
       if distributable = 0 then
         some ⟨inp.memberQuantifiedShares.map (fun _ => 0), 1, by decide⟩
       else if hPos : 0 < inp.memberQuantifiedShares.sum then
         some ⟨inp.memberQuantifiedShares.map (distributable * ·),
               inp.memberQuantifiedShares.sum, hPos⟩
       else none⟩

/-- 精确守恒定理：凡第 42 条分配返回有效方案，成员人数对齐且各成员分子之和恰等于可分配收益乘以公共分母（零舍入损耗）。 -/
theorem art42_allocation_exact_conservation (inp : AnnualIncomeInput) (pool : IncomeDistributionPool)
    (h : allocateAnnualIncome.expected inp = some pool) :
    pool.numerators.length = inp.memberQuantifiedShares.length ∧
    pool.numerators.sum = (inp.annualIncomeFen - inp.reserveFen) * pool.denominator := by
  unfold allocateAnnualIncome at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i _ hZero
      cases h
      have hz : (inp.memberQuantifiedShares.map (fun _ => (0 : Nat))).sum = 0 := by
        induction inp.memberQuantifiedShares with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp [hz, hZero]
    · split at h
      · cases h
        exact ⟨by simp, list_sum_map_mul _ _⟩
      · cases h

/-- 充要不可算刻画：第 42 条分配失败关闭，当且仅当成员为空、公积公益金超过当年收益，或存在正可分配收益但总量化份额为零。 -/
theorem art42_allocate_none_iff (inp : AnnualIncomeInput) :
    allocateAnnualIncome.expected inp = none ↔
      inp.memberQuantifiedShares = [] ∨
      inp.annualIncomeFen < inp.reserveFen ∨
      (inp.reserveFen < inp.annualIncomeFen ∧ inp.memberQuantifiedShares.sum = 0) := by
  unfold allocateAnnualIncome
  dsimp only
  cases hMem : inp.memberQuantifiedShares with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_or, decide_eq_true_eq]
    by_cases hRes : inp.reserveFen > inp.annualIncomeFen
    · simp [hRes]
    · simp only [hRes, ↓reduceIte]
      by_cases hZero : inp.annualIncomeFen - inp.reserveFen = 0
      · simp [hZero]; omega
      · simp only [hZero, ↓reduceIte]
        by_cases hPos : 0 < (x :: xs).sum
        · simp; omega
        · simp; omega

/-- **反隐藏冲突核心缺陷定理（总账线索 `fb163c0d6415`）**：
由于第 40 条仅授权“可以”量化而未设强制义务，对任意拥有 `k ≥ 1` 名成员且尚未量化（全部份额为 `0`）的组织，
只要当年存在任意正的可分配收益（`reserveFen < annualIncomeFen`），第 42 条字面分配恒返回 `none`，无法计算出任何成员的可分配金额。 -/
theorem art42_unquantified_zero_denominator_gap (k annualFen reserveFen : Nat)
    (hk : 0 < k) (hPos : reserveFen < annualFen) :
    allocateAnnualIncome.expected ⟨annualFen, reserveFen, List.replicate k 0⟩ = none := by
  rw [art42_allocate_none_iff]
  right; right
  refine ⟨hPos, ?_⟩
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      have _ := ih (by omega)
      simp [List.replicate_succ]

/-- 候选修法/兜底补丁对照（仅作反事实/修法对照，不代表现行成文法）：
当未依第 40 条量化（总份额为零）且成员非空时，按在册成员人头均分（每户权重 `1`，分母为成员人数）。 -/
@[legal_auxiliary "第42条未量化情形按成员均分兜底补丁对照函数，不是现行法条明文"]
def allocateAnnualIncomePatched (inp : AnnualIncomeInput) : Option IncomeDistributionPool :=
  if hEmpty : inp.memberQuantifiedShares.isEmpty || inp.reserveFen > inp.annualIncomeFen then none
  else
    let distributable := inp.annualIncomeFen - inp.reserveFen
    if distributable = 0 then
      some ⟨inp.memberQuantifiedShares.map (fun _ => 0), 1, by decide⟩
    else if hPos : 0 < inp.memberQuantifiedShares.sum then
      some ⟨inp.memberQuantifiedShares.map (distributable * ·),
            inp.memberQuantifiedShares.sum, hPos⟩
    else
      have hLen : 0 < inp.memberQuantifiedShares.length := by
        cases hL : inp.memberQuantifiedShares with
        | nil => simp [hL] at hEmpty
        | cons _ _ => simp
      some ⟨inp.memberQuantifiedShares.map (fun _ => distributable),
            inp.memberQuantifiedShares.length, hLen⟩

/-- 补丁定理：引入均分兜底后，任意非空成员组织在合法提取公积公益金后恒能完成精确守恒分配，彻底消除零分母断裂。 -/
@[legal_auxiliary "第42条均分兜底候选补丁的守恒性质证明，不代表现行成文法结论"]
theorem art42_patched_always_allocates_and_conserves (inp : AnnualIncomeInput)
    (hMem : inp.memberQuantifiedShares ≠ []) (hRes : inp.reserveFen ≤ inp.annualIncomeFen) :
    ∃ pool, allocateAnnualIncomePatched inp = some pool ∧
      pool.numerators.length = inp.memberQuantifiedShares.length ∧
      pool.numerators.sum = (inp.annualIncomeFen - inp.reserveFen) * pool.denominator := by
  unfold allocateAnnualIncomePatched
  have hNotEmpty : (inp.memberQuantifiedShares.isEmpty || decide (inp.reserveFen > inp.annualIncomeFen)) = false := by
    cases hL : inp.memberQuantifiedShares with
    | nil => exact absurd hL hMem
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_or, decide_eq_false_iff_not]
      omega
  simp only [hNotEmpty, Bool.false_eq_true, ↓reduceDIte]
  by_cases hZero : inp.annualIncomeFen - inp.reserveFen = 0
  · simp only [hZero, ↓reduceIte]
    refine ⟨_, rfl, by simp, ?_⟩
    have hz : (inp.memberQuantifiedShares.map (fun _ => (0 : Nat))).sum = 0 := by
      induction inp.memberQuantifiedShares with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp [hz]
  · simp only [hZero, ↓reduceIte]
    by_cases hPos : 0 < inp.memberQuantifiedShares.sum
    · simp only [hPos, ↓reduceDIte]
      exact ⟨_, rfl, by simp, list_sum_map_mul _ _⟩
    · simp only [hPos, ↓reduceDIte]
      refine ⟨_, rfl, by simp, ?_⟩
      have hconst : ∀ (d : Nat) (xs : List Nat),
          (xs.map (fun _ => d)).sum = d * xs.length := by
        intro d xs
        induction xs with
        | nil => simp
        | cons _ _ ih => simp [ih, Nat.mul_succ, Nat.add_comm]
      exact hconst _ _

/-- 多解释分歧定理（`Interpretation.DisagreeOn`）：对未量化且当年可分配收益 100 万元的 5 户组织，
第 42 条字面规则无法分配（`none`），均分兜底方案给出有效守恒分配（`some`）。 -/
theorem art42_literal_vs_patched_disagree :
    Interpretation.DisagreeOn
      (fun inp : AnnualIncomeInput =>
        inp.memberQuantifiedShares ≠ [] ∧ inp.reserveFen < inp.annualIncomeFen)
      (fun inp => (allocateAnnualIncome.expected inp).isSome = true)
      (fun inp => (allocateAnnualIncomePatched inp).isSome = true) := by
  refine ⟨⟨100_000_000, 0, [0, 0, 0, 0, 0]⟩, ⟨by decide, by decide⟩, Or.inr ⟨by decide, by decide⟩⟩

/-! ## 第 43–46 条：财产管理制度、财务核算与个人账户禁止、财务公开及会前十日查阅 -/

/-- 第 43 条：集体财产管理的五项法定基础制度。 -/
@[legal_model, legal_non_action] inductive PropertyManagementSystemItem where
  | inventory
  | custody
  | use
  | disposal
  | disclosure
  deriving DecidableEq, Repr

@[legal_model] def propertyManagementSystemItems :
    LegalModel (List PropertyManagementSystemItem) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 43 "1"
       "农村集体经济组织应当加强集体财产管理，建立集体财产清查、保管、使用、处置、公开等制度，促进集体财产保值增值。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 43 "2"
          "省、自治区、直辖市可以根据实际情况，制定本行政区域农村集体财产管理具体办法，实现集体财产管理制度化、规范化和信息化。",
        .relatedProvision, "第43条第2款授权省级制定集体财产管理具体办法。"⟩]
     conclusion := "农村集体经济组织须建立清查、保管、使用、处置、公开五项明列集体财产管理制度。"
     scopeNote := "第1款含“等”字开放列举，具体信息化及清查周期由省级具体办法另行规定。" },
   [.inventory, .custody, .use, .disposal, .disclosure]⟩

@[legal_model] def propertyManagementSystemItemsMapping :
    LegalModel.EnumerationMapping propertyManagementSystemItems :=
  { entries := [
      ("清查", [.inventory]),
      ("保管", [.custody]),
      ("使用", [.use]),
      ("处置", [.disposal]),
      ("公开", [.disclosure])] }

@[legal_model] def propertyManagementCompliant :
    LegalModel ((PropertyManagementSystemItem → FactStatus) → FactStatus) :=
  ⟨{ source := propertyManagementSystemItems.reading.source
     methods := [.literal]
     conclusion := "五项明列管理制度齐备方满足第43条第1款基础合规要求。"
     scopeNote := "仅核制度建立情况，不评估具体保值增值经营绩效。"
     externalFacts := ["清查、保管、使用、处置、公开五项制度各自的建立状态。"] },
   fun has => FactStatus.all (propertyManagementSystemItems.expected.map has)⟩

theorem art43_systems_iff (has : PropertyManagementSystemItem → FactStatus) :
    propertyManagementCompliant.expected has = .established ↔
      ∀ i ∈ propertyManagementSystemItems.expected, has i = .established := by
  simp [propertyManagementCompliant, FactStatus.all_eq_established_iff]

/-- 第 44 条：财务会计核算合规与严禁集体资金存入个人账户。 -/
@[legal_model] structure FinancialAccountingFacts where
  followsStateAccountingSystem : FactStatus
  hasAccountingOrg : FactStatus
  hasAppointedAccountantsAndLead : FactStatus
  entrustedLawfulAgencyBookkeeping : FactStatus
  depositedInPersonalAccount : FactStatus

@[legal_model] def financialAccountingCompliant :
    LegalModel (FinancialAccountingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 44 "1"
       "农村集体经济组织应当按照国务院有关部门制定的农村集体经济组织财务会计制度进行财务管理和会计核算。"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 44 "2"
          "农村集体经济组织应当根据会计业务的需要，设置会计机构，或者设置会计人员并指定会计主管人员，也可以按照规定委托代理记账。",
        .relatedProvision, "第44条第2款给出三种可选会计配置路径。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 44 "3"
          "集体所有的资金不得存入以个人名义开立的账户。",
        .relatedProvision, "第44条第3款绝对禁止集体资金存入个人名义账户。"⟩]
     conclusion := "须同时满足执行国家农村集体经济组织财务会计制度、具备三种法定会计配置路径之一，且绝对不得将集体资金存入以个人名义开立的账户。"
     scopeNote := "任一笔集体资金存入个人名义账户即直接否定第44条合规性。"
     externalFacts := ["是否执行国务院有关部门财务会计制度、会计机构/会计人员与主管/合规代理记账状态、是否存在集体资金存入个人账户。"] },
   fun f =>
     let staffingOk := (f.hasAccountingOrg.or f.hasAppointedAccountantsAndLead).or
       f.entrustedLawfulAgencyBookkeeping
     FactStatus.all [f.followsStateAccountingSystem, staffingOk, f.depositedInPersonalAccount.not]⟩

theorem art44_personal_account_always_violates (f : FinancialAccountingFacts)
    (hPers : f.depositedInPersonalAccount = .established) :
    financialAccountingCompliant.expected f = .negated := by
  unfold financialAccountingCompliant
  dsimp only
  rw [hPers]
  cases f.followsStateAccountingSystem <;>
    cases ((f.hasAccountingOrg.or f.hasAppointedAccountantsAndLead).or f.entrustedLawfulAgencyBookkeeping) <;>
    rfl

theorem art44_compliant_iff (f : FinancialAccountingFacts) :
    financialAccountingCompliant.expected f = .established ↔
      f.followsStateAccountingSystem = .established ∧
      (f.hasAccountingOrg = .established ∨
       f.hasAppointedAccountantsAndLead = .established ∨
       f.entrustedLawfulAgencyBookkeeping = .established) ∧
      f.depositedInPersonalAccount = .negated := by
  simp only [financialAccountingCompliant, FactStatus.all_eq_established_iff,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    or_eq_established_iff, or_assoc]
  have hnot : f.depositedInPersonalAccount.not = .established ↔
      f.depositedInPersonalAccount = .negated := by
    cases f.depositedInPersonalAccount <;> decide
  rw [hnot]

/-- 第 45 条：定期公布财务情况、及时公布重大事项及理事会真实性保证责任。 -/
@[legal_model] def financialDisclosureCompliant :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 45 "1"
       "农村集体经济组织应当定期将财务情况向农村集体经济组织成员公布。集体财产使用管理情况、涉及农村集体经济组织及其成员利益的重大事项应当及时公布。农村集体经济组织理事会应当保证所公布事项的真实性。"
     methods := [.literal]
     conclusion := "定期向成员公布财务情况、及时公布集体财产使用管理及重大事项、且理事会保证所公布事项真实，三者缺一不可。"
     scopeNote := "定期公布的具体周期及公告渠道由章程和地方管理细则规定。"
     externalFacts := ["定期财务公布、财产使用管理及重大事项及时公布、所公布事项是否真实。"] },
   fun periodicPublished majorTimelyPublished truthfulGuaranteed =>
     FactStatus.all [periodicPublished, majorTimelyPublished, truthfulGuaranteed]⟩

theorem art45_disclosure_iff (a b c : FactStatus) :
    financialDisclosureCompliant.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  simp [financialDisclosureCompliant, FactStatus.all_eq_established_iff]

/-- 第 46 条：会前十日提供成员查阅的三类法定年度文件。 -/
@[legal_model, legal_non_action] inductive PreMeetingDocument where
  | annualOperatingReport
  | annualFinancialReport
  | incomeDistributionPlan
  deriving DecidableEq, Repr

@[legal_model] def preMeetingDocuments : LegalModel (List PreMeetingDocument) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 46 "1"
       "农村集体经济组织应当编制年度经营报告、年度财务会计报告和收益分配方案，并于成员大会、成员代表大会召开十日前，提供给农村集体经济组织成员查阅。"
     methods := [.literal]
     conclusion := "须齐备年度经营报告、年度财务会计报告和收益分配方案三份文件，并在会议召开十日前向成员提供查阅。"
     scopeNote := "对比《农民专业合作社法》第40条会前十五日置备要求，本法提前期为十日。" },
   [.annualOperatingReport, .annualFinancialReport, .incomeDistributionPlan]⟩

@[legal_model] def preMeetingDocumentsMapping :
    LegalModel.EnumerationMapping preMeetingDocuments :=
  { entries := [
      ("年度经营报告", [.annualOperatingReport]),
      ("年度财务会计报告", [.annualFinancialReport]),
      ("收益分配方案", [.incomeDistributionPlan])] }

/-- 第 46 条：三类文件齐备且提前至少十日提供成员查阅的边界核验（9 日不合限，10 日合限，日数未核定则待定）。 -/
@[legal_model] def preMeetingInspectionCompliant :
    LegalModel ((PreMeetingDocument → FactStatus) → Option Nat → FactStatus) :=
  ⟨{ source := preMeetingDocuments.reading.source
     methods := [.literal]
     conclusion := "三份文件均已编制提供且提前期不少于十日（含第十日）方满足第46条。"
     scopeNote := "自然日提前量由外部按期间规则核定，召开当日不计入提前量。"
     externalFacts := ["三份年度文件的编制与提供查阅状态、实际提前自然日数。"] },
   fun docReady daysBefore =>
     let timing := match daysBefore with
       | none => .undetermined
       | some d => FactStatus.ofBool (decide (10 ≤ d))
     (FactStatus.all (preMeetingDocuments.expected.map docReady)).and timing⟩

theorem art46_inspection_iff (docReady : PreMeetingDocument → FactStatus) (d : Nat) :
    preMeetingInspectionCompliant.expected docReady (some d) = .established ↔
      (∀ doc ∈ preMeetingDocuments.expected, docReady doc = .established) ∧ 10 ≤ d := by
  unfold preMeetingInspectionCompliant
  dsimp only
  rw [FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff]
  have hdec : FactStatus.ofBool (decide (10 ≤ d)) = .established ↔ 10 ≤ d := by
    by_cases h : 10 ≤ d <;> simp [h, FactStatus.ofBool]
  simp [hdec]

theorem art46_ten_day_boundary :
    preMeetingInspectionCompliant.expected (fun _ => .established) (some 9) = .negated ∧
    preMeetingInspectionCompliant.expected (fun _ => .established) (some 10) = .established ∧
    preMeetingInspectionCompliant.expected (fun _ => .established) none = .undetermined := by
  decide

/-! ## 第 47–48 条：二元审计监督与自觉接受监督义务 -/

/-- 第 47 条：二元审计监督触发结果。 -/
@[legal_model] structure AuditSupervisionScope where
  subjectToAgriRuralAndTownshipAudit : FactStatus
  subjectToStateAuditOfficeFiscalAudit : FactStatus

/-- 第 47 条第 1–3 款：农业农村部门及乡镇政府/街道办事处定期、专项审计（普遍适用）与国家审计机关财政资金审计（以接受、运用财政资金为触发条件）。 -/
@[legal_model] def auditSupervisionScope :
    LegalModel (FactStatus → FactStatus → AuditSupervisionScope) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 47 "1"
       "农村集体经济组织应当依法接受审计监督。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 47 "2"
          "县级以上地方人民政府农业农村主管部门和乡镇人民政府、街道办事处根据情况对农村集体经济组织开展定期审计、专项审计。审计办法由国务院农业农村主管部门制定。",
        .relatedProvision, "第47条第2款规定农业农村部门和乡镇/街道的定期、专项审计。"⟩,
       ⟨.inEdition ⟨"cn_03_024", "2025-05-01"⟩ 47 "3"
          "审计机关依法对农村集体经济组织接受、运用财政资金的真实、合法和效益情况进行审计监督。",
        .relatedProvision, "第47条第3款将国家审计机关的审计监督限定于接受、运用财政资金情形。"⟩]
     conclusion := "农村集体经济组织普遍接受农业农村部门和乡镇/街道的定期、专项审计；审计机关的法定审计监督仅在组织接受、运用财政资金时触发。"
     scopeNote := "不替代第32条内部监事会审计；具体定期与专项审计办法由国务院农业农村主管部门制定。"
     externalFacts := ["组织是否处于依法接受审计监督范围、是否接受或运用财政资金。"] },
   fun isCollectiveOrg usesFiscalFunds =>
     { subjectToAgriRuralAndTownshipAudit := isCollectiveOrg
       subjectToStateAuditOfficeFiscalAudit := isCollectiveOrg.and usesFiscalFunds }⟩

theorem art47_audit_office_requires_fiscal_funds (org fiscal : FactStatus) :
    (auditSupervisionScope.expected org fiscal).subjectToStateAuditOfficeFiscalAudit = .established ↔
      org = .established ∧ fiscal = .established :=
  FactStatus.and_eq_established_iff org fiscal

/-- 第 48 条：农村集体经济组织自觉接受有关机关和组织对集体财产使用管理情况监督的义务。 -/
@[legal_model] def propertySupervisionAccepted :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_024", "2025-05-01"⟩ 48 "1"
       "农村集体经济组织应当自觉接受有关机关和组织对集体财产使用管理情况的监督。"
     methods := [.literal]
     conclusion := "有关机关和组织依法对集体财产使用管理情况实施监督时，农村集体经济组织负有自觉接受并配合监督的义务。"
     scopeNote := "拒绝或阻碍依法监督即违背本条义务，未查明是否存在合法监督行为时保留未定。"
     externalFacts := ["是否属于有关机关或组织对集体财产使用管理情况的依法监督、组织是否自觉接受监督。"] },
   fun lawfulSupervision accepted =>
     match lawfulSupervision with
     | .established => accepted
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem art48_supervision_iff (a : FactStatus) :
    propertySupervisionAccepted.expected .established a = .established ↔ a = .established := Iff.rfl

/-! ### 匿名纯内核回归例 -/

example :
    (allocateAnnualIncome.expected ⟨100_000_000, 20_000_000, [1, 3]⟩).map
      (fun p => (p.numerators, p.denominator)) = some ([80_000_000, 240_000_000], 4) ∧
    (allocateAnnualIncome.expected ⟨100_000_000, 20_000_000, [0, 0]⟩).isNone = true ∧
    (allocateAnnualIncomePatched ⟨100_000_000, 20_000_000, [0, 0]⟩).isSome = true ∧
    financialAccountingCompliant.expected ⟨.established, .negated, .negated, .established, .negated⟩ = .established ∧
    financialAccountingCompliant.expected ⟨.established, .established, .negated, .negated, .established⟩ = .negated := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art38_nonHouseholdLand_tristate_iff (h : FactStatus) (m : NonHouseholdLandMode)
    (p : FactStatus) :
    (nonHouseholdLandOperationPermitted.expected h m p = .established ↔
      h = .negated ∧ p = .established) ∧
    (nonHouseholdLandOperationPermitted.expected h m p = .negated ↔
      h = .established ∨ p = .negated) := by
  cases m <;>
    simp [nonHouseholdLandOperationPermitted, nonHouseholdLandModes, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art39_commercialConstructionLand_tristate_iff (f : CommercialLandUseFacts) :
    (commercialConstructionLandUseCompliant.expected f = .established ↔
      f.meetsStateRegulations = .established ∧
      f.prioritizesRuralIndustryAndConstruction = .established ∧
      (f.paidTransferByGrantOrLease = .negated ∨
       (f.paidTransferByGrantOrLease = .established ∧ f.lawfulProcedureCompleted = .established))) ∧
    (commercialConstructionLandUseCompliant.expected f = .negated ↔
      f.meetsStateRegulations = .negated ∨
      f.prioritizesRuralIndustryAndConstruction = .negated ∨
      (f.paidTransferByGrantOrLease = .established ∧ f.lawfulProcedureCompleted = .negated)) := by
  cases hp : f.paidTransferByGrantOrLease <;>
    simp [commercialConstructionLandUseCompliant, hp, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art43_systems_negated_iff (has : PropertyManagementSystemItem → FactStatus) :
    propertyManagementCompliant.expected has = .negated ↔
      ∃ i ∈ propertyManagementSystemItems.expected, has i = .negated := by
  simp [propertyManagementCompliant, FactStatus.all_eq_negated_iff]

theorem art44_compliant_negated_iff (f : FinancialAccountingFacts) :
    financialAccountingCompliant.expected f = .negated ↔
      f.followsStateAccountingSystem = .negated ∨
      (f.hasAccountingOrg = .negated ∧
       f.hasAppointedAccountantsAndLead = .negated ∧
       f.entrustedLawfulAgencyBookkeeping = .negated) ∨
      f.depositedInPersonalAccount = .established := by
  simp [financialAccountingCompliant, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff, and_assoc]

theorem art45_disclosure_negated_iff (a b c : FactStatus) :
    financialDisclosureCompliant.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [financialDisclosureCompliant, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art46_inspection_tristate_iff (docReady : PreMeetingDocument → FactStatus)
    (days : Option Nat) :
    (preMeetingInspectionCompliant.expected docReady days = .established ↔
      (∀ doc ∈ preMeetingDocuments.expected, docReady doc = .established) ∧
      ∃ d, days = some d ∧ 10 ≤ d) ∧
    (preMeetingInspectionCompliant.expected docReady days = .negated ↔
      (∃ doc ∈ preMeetingDocuments.expected, docReady doc = .negated) ∨
      ∃ d, days = some d ∧ d < 10) := by
  cases days with
  | none =>
    simp [preMeetingInspectionCompliant, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.all_eq_negated_iff]
  | some d =>
    simp [preMeetingInspectionCompliant, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.all_eq_established_iff,
      FactStatus.all_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem art47_auditSupervisionScope_tristate_iff (org fiscal : FactStatus) :
    (auditSupervisionScope.expected org fiscal).subjectToAgriRuralAndTownshipAudit = org ∧
    ((auditSupervisionScope.expected org fiscal).subjectToStateAuditOfficeFiscalAudit = .negated ↔
      org = .negated ∨ fiscal = .negated) := by
  simp [auditSupervisionScope, FactStatus.and_eq_negated_iff]

theorem art48_supervision_tristate_iff (lawful accepted : FactStatus) :
    (propertySupervisionAccepted.expected lawful accepted = .established ↔
      lawful = .negated ∨ (lawful = .established ∧ accepted = .established)) ∧
    (propertySupervisionAccepted.expected lawful accepted = .negated ↔
      lawful = .established ∧ accepted = .negated) := by
  cases lawful <;> cases accepted <;> decide

end CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CollectivePropertyAndDistribution
