import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国农业机械化促进法》总则与科研开发（第1—3、5—10条）

- **正式法名与标识**：《中华人民共和国农业机械化促进法》（`cn_05_036`）
- **文本版别**：2004-11-01 起施行，本模块严格依据 2018-10-26 修正并施行文本（全国人大常委会决定，核对镜像 `lexifina/china-law@8cfb75cfc5/法律/农业机械化促进法`）
- **本模块覆盖条款**：第1条、第2条（第1—2款）、第3条、第5条、第6条（第1—2款）、第7条、第8条、第9条、第10条（第4条已见既有模块 `QualityAndUse`）
- **共用口径与边界**：
  1. 全部事实输入采用强 Kleene 三值逻辑 `FactStatus`（`established` / `negated` / `undetermined`），缺失或存疑事实严禁静默折叠为否定；
  2. 多项择一条件统一使用 `anyFact`（强 Kleene 析取），多项并列条件统一使用 `FactStatus.all`（强 Kleene 合取）；
  3. 开放性标准（如第9条“价格合理”、第3条“因地制宜”）与外部层级/资格认定均留作外部输入 `FactStatus`，不臆造法定原文之外的数值门槛；
  4. 本模块仅作法条构成要件的形式化表达，待法学复核，不构成有权解释。
-/

namespace CnLaw.Semantics.Economic.AgriculturalMechanization.GeneralAndResearch

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

/-- 强 Kleene 三值列表析取：任一项确立即确立，全部否定才否定，其余保持未定。 -/
@[legal_auxiliary "三值列表析取辅助函数，保持强 Kleene 语义且不引入独立法律判断"]
def anyFact : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (anyFact xs)

@[legal_auxiliary "三值析取确立当且仅当至少一项确立"]
theorem anyFact_eq_established_iff : ∀ (xs : List FactStatus),
    anyFact xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [anyFact]
  | x :: xs => by
    constructor
    · intro h
      cases hx : x with
      | established => exact ⟨.established, by simp, rfl⟩
      | negated =>
        simp [anyFact, hx, FactStatus.or] at h
        cases hxs : anyFact xs with
        | established =>
          rcases (anyFact_eq_established_iff xs).1 hxs with ⟨y, hy, rfl⟩
          exact ⟨.established, List.mem_cons_of_mem _ hy, rfl⟩
        | negated => simp [hxs] at h
        | undetermined => simp [hxs] at h
      | undetermined =>
        simp [anyFact, hx, FactStatus.or] at h
        cases hxs : anyFact xs with
        | established =>
          rcases (anyFact_eq_established_iff xs).1 hxs with ⟨y, hy, rfl⟩
          exact ⟨.established, List.mem_cons_of_mem _ hy, rfl⟩
        | negated => simp [hxs] at h
        | undetermined => simp [hxs] at h
    · rintro ⟨y, hy, rfl⟩
      rcases List.mem_cons.1 hy with rfl | hmem
      · simp [anyFact, FactStatus.or]
      · have hxs : anyFact xs = .established :=
          (anyFact_eq_established_iff xs).2 ⟨.established, hmem, rfl⟩
        cases x <;> simp [anyFact, hxs, FactStatus.or]

@[legal_auxiliary "三值映射析取确立当且仅当至少一项映射到确立"]
theorem anyFact_map_eq_established_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyFact (xs.map f) = .established ↔ ∃ x ∈ xs, f x = .established := by
  rw [anyFact_eq_established_iff]
  constructor
  · rintro ⟨_, hx, rfl⟩
    rcases List.mem_map.1 hx with ⟨a, ha, hfa⟩
    exact ⟨a, ha, hfa⟩
  · rintro ⟨a, ha, hfa⟩
    exact ⟨.established, List.mem_map.2 ⟨a, ha, hfa⟩, rfl⟩

@[legal_auxiliary "三值析取否定当且仅当全部否定"]
theorem anyFact_eq_negated_iff : ∀ (xs : List FactStatus),
    anyFact xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [anyFact]
  | x :: xs => by
    simp [anyFact, FactStatus.or_eq_negated_iff, anyFact_eq_negated_iff xs]

@[legal_auxiliary "三值二元析取确立当且仅当至少一项确立"]
theorem factStatus_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值二元合取否定当且仅当至少一项否定"]
theorem factStatus_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定确立当且仅当原状态否定"]
theorem factStatus_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定为否定当且仅当原状态确立"]
theorem factStatus_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-! ## 第一条：立法目的与受鼓励扶持主体 -/

/-- 第一条明列的受鼓励扶持使用农业机械的主体类别。 -/
@[legal_model, legal_non_action] inductive Beneficiary where
  | farmer
  | agriOrg
  deriving DecidableEq, Repr

@[legal_model] def art1Beneficiaries : LegalModel (List Beneficiary) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 1, "1"⟩, "为了鼓励、扶持农民和农业生产经营组织使用先进适用的农业机械，促进农业机械化，建设现代农业，制定本法。"⟩ : SourceText).literalModel
    "第一条明确将农民与农业生产经营组织列为鼓励、扶持使用先进适用农业机械的对象。"
    "仅列第一条明示的两类主体，具体身份由外部事实核定。"
    [.farmer, .agriOrg]

@[legal_model] def art1BeneficiariesMapping : EnumerationMapping art1Beneficiaries :=
  art1Beneficiaries.mapAtoms [("农民", .farmer), ("农业生产经营组织", .agriOrg)]

/-- 第一条：核验某项农业机械化促进措施是否契合立法目的的全部核心要件。
参数：`beneficiary` 为受惠主体身份状态，`advanced`/`suitable` 为机具先进性与适用性，
`promotesMechanization` 与 `buildsModernAgri` 分别为促进农业机械化及建设现代农业目的状态。 -/
@[legal_model] def art1PurposeAlignment :
    LegalModel ((Beneficiary → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  art1Beneficiaries.withExpected
    (fun beneficiary advanced suitable promotesMechanization buildsModernAgri =>
      FactStatus.all
        [anyFact (art1Beneficiaries.expected.map beneficiary),
         advanced, suitable, promotesMechanization, buildsModernAgri])
    "措施面向农民或农业生产经营组织使用先进适用的农业机械，且服务于促进农业机械化与建设现代农业，即符合第一条立法目的。"
    "仅检验第一条目的要件对齐，不直接创设具体给付请求权或行政处罚依据。"

theorem art1_purpose_iff (b : Beneficiary → FactStatus) (a s pm bm : FactStatus) :
    (art1PurposeAlignment.expected b a s pm bm = .established ↔
      (b .farmer = .established ∨ b .agriOrg = .established) ∧
      a = .established ∧ s = .established ∧ pm = .established ∧ bm = .established) ∧
    (art1PurposeAlignment.expected b a s pm bm = .negated ↔
      (b .farmer = .negated ∧ b .agriOrg = .negated) ∨
      a = .negated ∨ s = .negated ∨ pm = .negated ∨ bm = .negated) := by
  simp [art1PurposeAlignment, art1Beneficiaries, LegalModel.withExpected,
    SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art1_undetermined_beneficiary_preserves_undetermined :
    art1PurposeAlignment.expected (fun r => if r = .farmer then .undetermined else .negated)
      .established .established .established .established = .undetermined := by
  decide

/-! ## 第二条：农业机械与农业机械化的法定定义 -/

/-- 第二条第二款明列的农业机械形态（机械、设备）。 -/
@[legal_model, legal_non_action] inductive MachineryForm where
  | machine
  | equipment
  deriving DecidableEq, Repr

/-- 第二条第二款明列的农业机械用途范围（农业生产、产品初加工、相关农事活动）。 -/
@[legal_model, legal_non_action] inductive MachineryUseScope where
  | agriProduction
  | primaryProcessing
  | relatedFarming
  deriving DecidableEq, Repr

@[legal_model] def art2MachineryForms : LegalModel (List MachineryForm) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 2, "2"⟩, "本法所称农业机械，是指用于农业生产及其产品初加工等相关农事活动的机械、设备。"⟩ : SourceText).literalModel
    "第二条第二款明确农业机械涵盖机械与设备两类器物形态。"
    "仅列明法定形态词项，不扩大至纯软件或非器物设施。"
    [.machine, .equipment]

@[legal_model] def art2MachineryFormsMapping : EnumerationMapping art2MachineryForms :=
  art2MachineryForms.mapAtoms [("机械", .machine), ("设备", .equipment)]

@[legal_model] def art2MachineryUseScopes : LegalModel (List MachineryUseScope) :=
  art2MachineryForms.withExpected
    [.agriProduction, .primaryProcessing, .relatedFarming]
    "第二条第二款将用途界定为农业生产、农产品初加工及相关农事活动，排除与农事无关的工业深加工。"
    "仅列第二款法定用途类别，初加工与深加工的行业边界由外部事实核定。"

@[legal_model] def art2MachineryUseScopesMapping : EnumerationMapping art2MachineryUseScopes :=
  art2MachineryUseScopes.mapAtoms
    [("农业生产", .agriProduction), ("产品初加工", .primaryProcessing), ("相关农事活动", .relatedFarming)]

/-- 第二条第二款：核验器物是否属于本法所称“农业机械”。 -/
@[legal_model] def art2IsAgriMachinery :
    LegalModel ((MachineryForm → FactStatus) → (MachineryUseScope → FactStatus) → FactStatus) :=
  art2MachineryForms.withExpected
    (fun form useScope =>
      (anyFact (art2MachineryForms.expected.map form)).and
        (anyFact (art2MachineryUseScopes.expected.map useScope)))
    "兼具机械或设备属性，且用于农业生产、产品初加工或相关农事活动之一的，属于本法所称农业机械。"
    "用于非农事工业深加工的机械设备不落入本法农业机械定义；未核实用途时保持未定。"

/-- 第二条第一款明列的农业机械化应当不断提高的三项效益/水平维度。 -/
@[legal_model, legal_non_action] inductive MechanizationGain where
  | techLevel
  | economicBenefit
  | ecologicalBenefit
  deriving DecidableEq, Repr

@[legal_model] def art2MechanizationGains : LegalModel (List MechanizationGain) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 2, "1"⟩, "本法所称农业机械化，是指运用先进适用的农业机械装备农业，改善农业生产经营条件，不断提高农业的生产技术水平和经济效益、生态效益的过程。"⟩ : SourceText).literalModel
    "第二条第一款要求同时提升农业的生产技术水平、经济效益与生态效益。"
    "仅列明法定三项成效维度，不预设具体量化增幅。"
    [.techLevel, .economicBenefit, .ecologicalBenefit]

@[legal_model] def art2MechanizationGainsMapping : EnumerationMapping art2MechanizationGains :=
  art2MechanizationGains.mapAtoms
    [("生产技术水平", .techLevel), ("经济效益", .economicBenefit), ("生态效益", .ecologicalBenefit)]

/-- 第二条第一款：核验过程是否符合本法所称“农业机械化”定义（联动第二款农业机械界定）。 -/
@[legal_model] def art2IsAgriMechanization :
    LegalModel ((MachineryForm → FactStatus) → (MachineryUseScope → FactStatus) →
      FactStatus → FactStatus → FactStatus → FactStatus → (MechanizationGain → FactStatus) → FactStatus) :=
  (art2MechanizationGains.withRelatedSources
    [(art2MachineryForms.reading.source, "第二条第二款农业机械法定定义作为前置要件。")]
    (fun form useScope advanced suitable equipsAgri improvesConditions gains =>
      FactStatus.all
        ([art2IsAgriMachinery.expected form useScope,
          advanced, suitable, equipsAgri, improvesConditions] ++
         art2MechanizationGains.expected.map gains))
    "农业机械化须以符合第二条第二款的先进适用农业机械装备农业、改善生产经营条件，并同时提升生产技术水平、经济效益与生态效益。"
    "三项效益中任一项否定或未定均不能确立符合完整定义，防止以牺牲生态效益换取经济效益。")

theorem art2_machinery_iff (f : MachineryForm → FactStatus) (u : MachineryUseScope → FactStatus) :
    (art2IsAgriMachinery.expected f u = .established ↔
      (f .machine = .established ∨ f .equipment = .established) ∧
      (u .agriProduction = .established ∨ u .primaryProcessing = .established ∨
        u .relatedFarming = .established)) ∧
    (art2IsAgriMachinery.expected f u = .negated ↔
      (f .machine = .negated ∧ f .equipment = .negated) ∨
      (u .agriProduction = .negated ∧ u .primaryProcessing = .negated ∧
        u .relatedFarming = .negated)) := by
  simp [art2IsAgriMachinery, art2MachineryForms, art2MachineryUseScopes,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art2_mechanization_iff (f : MachineryForm → FactStatus) (u : MachineryUseScope → FactStatus)
    (a s eq imp : FactStatus) (g : MechanizationGain → FactStatus) :
    (art2IsAgriMechanization.expected f u a s eq imp g = .established ↔
      art2IsAgriMachinery.expected f u = .established ∧
      a = .established ∧ s = .established ∧ eq = .established ∧ imp = .established ∧
      g .techLevel = .established ∧ g .economicBenefit = .established ∧ g .ecologicalBenefit = .established) ∧
    (art2IsAgriMechanization.expected f u a s eq imp g = .negated ↔
      art2IsAgriMachinery.expected f u = .negated ∨
      a = .negated ∨ s = .negated ∨ eq = .negated ∨ imp = .negated ∨
      g .techLevel = .negated ∨ g .economicBenefit = .negated ∨ g .ecologicalBenefit = .negated) := by
  simp [art2IsAgriMechanization, art2MechanizationGains,
    LegalModel.withRelatedSources, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff]

/-- 非农事深加工设备不构成第2条第2款农业机械，并传导阻断第2条第1款农业机械化认定；生态效益缺失同理阻断。 -/
theorem art2_non_farming_and_ecology_boundary (e : FactStatus) :
    art2IsAgriMachinery.expected
      (fun m => if m = .machine then .established else .negated)
      (fun _ => .negated) = .negated ∧
    art2IsAgriMechanization.expected
      (fun m => if m = .machine then .established else .negated)
      (fun u => if u = .primaryProcessing then .established else .negated)
      .established .established .established .established
      (fun g => if g = .ecologicalBenefit then e else .established) = e := by
  cases e <;> decide

/-! ## 第三条：县级以上人民政府规划、投入与四项促进原则 -/

/-- 第三条明列的政府扶持政策工具。 -/
@[legal_model, legal_non_action] inductive PolicySupportTool where
  | fiscalSupport
  | taxPreference
  | financialSupport
  deriving DecidableEq, Repr

/-- 第三条明列的促进农业机械化发展四项法定原则。 -/
@[legal_model, legal_non_action] inductive PromotionPrinciple where
  | localSuitability
  | economicEffectiveness
  | safetyAssurance
  | environmentalProtection
  deriving DecidableEq, Repr

@[legal_model] def art3SupportTools : LegalModel (List PolicySupportTool) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 3, "1"⟩, "县级以上人民政府应当把推进农业机械化纳入国民经济和社会发展计划，采取财政支持和实施国家规定的税收优惠政策以及金融扶持等措施，逐步提高对农业机械化的资金投入，充分发挥市场机制的作用，按照因地制宜、经济有效、保障安全、保护环境的原则，促进农业机械化的发展。"⟩ : SourceText).literalModel
    "第三条列明财政支持、税收优惠与金融扶持三类核心政策措施（“等”字保留其他合法措施空间）。"
    "仅列第三条明示的三类核心工具，税收优惠仍须符合国家规定。"
    [.fiscalSupport, .taxPreference, .financialSupport]

@[legal_model] def art3SupportToolsMapping : EnumerationMapping art3SupportTools :=
  art3SupportTools.mapAtoms
    [("财政支持", .fiscalSupport), ("实施国家规定的税收优惠政策", .taxPreference), ("金融扶持", .financialSupport)]

@[legal_model] def art3PromotionPrinciples : LegalModel (List PromotionPrinciple) :=
  art3SupportTools.withExpected
    [.localSuitability, .economicEffectiveness, .safetyAssurance, .environmentalProtection]
    "第三条要求促进农业机械化发展同时遵循因地制宜、经济有效、保障安全、保护环境四项原则。"
    "四项原则并列适用，具体个案是否符合由外部事实核定。"

@[legal_model] def art3PromotionPrinciplesMapping : EnumerationMapping art3PromotionPrinciples :=
  art3PromotionPrinciples.mapAtoms
    [("因地制宜", .localSuitability), ("经济有效", .economicEffectiveness),
     ("保障安全", .safetyAssurance), ("保护环境", .environmentalProtection)]

/-- 第三条：核验县级以上人民政府是否处于本条法定义务主体范围并全面履行规划、政策、资金、市场与原则要求。
参数：`countyOrAboveGov` 为主体是否属县级以上人民政府（乡级政府取 `.negated`），
返回二元组 `(dutyApplies, dutyFulfilled)`：主体资格不成立不代表禁止乡级政府配合开展促进工作。 -/
@[legal_model] def art3GovPromotionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      (PolicySupportTool → FactStatus) → (PromotionPrinciple → FactStatus) → FactStatus × FactStatus) :=
  art3SupportTools.withExpected
    (fun countyOrAboveGov includedInPlan gradualFundingIncrease leveragesMarket tools principles =>
      let fulfilled := FactStatus.all
        ([countyOrAboveGov, includedInPlan, gradualFundingIncrease, leveragesMarket] ++
         art3SupportTools.expected.map tools ++
         art3PromotionPrinciples.expected.map principles)
      (countyOrAboveGov, fulfilled))
    "仅县级以上人民政府负有第三条法定规划与综合扶持义务；全面履职须同时满足纳入计划、三类核心政策、逐步增资、发挥市场机制与四项原则。"
    "第一项仅判第三条法定职责主体归属，不推定乡级政府无权开展其他协作；“等措施”允许额外合法扶持。"

theorem art3_duty_iff (g plan fund mkt : FactStatus)
    (t : PolicySupportTool → FactStatus) (p : PromotionPrinciple → FactStatus) :
    (art3GovPromotionDuty.expected g plan fund mkt t p).1 = g ∧
    ((art3GovPromotionDuty.expected g plan fund mkt t p).2 = .established ↔
      g = .established ∧ plan = .established ∧ fund = .established ∧ mkt = .established ∧
      t .fiscalSupport = .established ∧ t .taxPreference = .established ∧ t .financialSupport = .established ∧
      p .localSuitability = .established ∧ p .economicEffectiveness = .established ∧
      p .safetyAssurance = .established ∧ p .environmentalProtection = .established) ∧
    ((art3GovPromotionDuty.expected g plan fund mkt t p).2 = .negated ↔
      g = .negated ∨ plan = .negated ∨ fund = .negated ∨ mkt = .negated ∨
      t .fiscalSupport = .negated ∨ t .taxPreference = .negated ∨ t .financialSupport = .negated ∨
      p .localSuitability = .negated ∨ p .economicEffectiveness = .negated ∨
      p .safetyAssurance = .negated ∨ p .environmentalProtection = .negated) := by
  simp [art3GovPromotionDuty, art3SupportTools, art3PromotionPrinciples,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff]

theorem art3_township_outside_and_principle_decisive (env : FactStatus) :
    (art3GovPromotionDuty.expected .negated .established .established .established
      (fun _ => .established) (fun _ => .established)) = (.negated, .negated) ∧
    (art3GovPromotionDuty.expected .established .established .established .established
      (fun _ => .established)
      (fun pr => if pr = .environmentalProtection then env else .established)).2 = env := by
  cases env <;> decide

/-! ## 第五条：农业机械化科教、人才培养与信息服务 -/

/-- 第五条明列的国家能力建设三项举措。 -/
@[legal_model, legal_non_action] inductive CapacityPillar where
  | publicityAndEducation
  | talentTraining
  | infoService
  deriving DecidableEq, Repr

@[legal_model] def art5CapacityPillars : LegalModel (List CapacityPillar) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 5, "1"⟩, "国家采取措施，开展农业机械化科技知识的宣传和教育，培养农业机械化专业人才，推进农业机械化信息服务，提高农业机械化水平。"⟩ : SourceText).literalModel
    "第五条并列规定科技知识宣教、专业人才培养与信息服务三项国家举措。"
    "仅列明第五条三项举措，具体实施部门职责另见第六条与第二十九条。"
    [.publicityAndEducation, .talentTraining, .infoService]

@[legal_model] def art5CapacityPillarsMapping : EnumerationMapping art5CapacityPillars :=
  art5CapacityPillars.mapAtoms
    [("开展农业机械化科技知识的宣传和教育", .publicityAndEducation),
     ("培养农业机械化专业人才", .talentTraining),
     ("推进农业机械化信息服务", .infoService)]

/-- 第五条：核验国家农业机械化科教人才与信息服务措施的完整落实状态。 -/
@[legal_model] def art5CapacityCompliance :
    LegalModel ((CapacityPillar → FactStatus) → FactStatus → FactStatus) :=
  art5CapacityPillars.withExpected
    (fun pillars raisesLevel =>
      FactStatus.all (art5CapacityPillars.expected.map pillars ++ [raisesLevel]))
    "三项能力建设举措均落实且指向提高农业机械化水平，方确立全面符合第五条要求。"
    "单项举措未落实或未定不否定其余举措本身已开展。"

theorem art5_capacity_iff (p : CapacityPillar → FactStatus) (r : FactStatus) :
    (art5CapacityCompliance.expected p r = .established ↔
      p .publicityAndEducation = .established ∧ p .talentTraining = .established ∧
      p .infoService = .established ∧ r = .established) ∧
    (art5CapacityCompliance.expected p r = .negated ↔
      p .publicityAndEducation = .negated ∨ p .talentTraining = .negated ∨
      p .infoService = .negated ∨ r = .negated) := by
  simp [art5CapacityCompliance, art5CapacityPillars,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff]

theorem art5_missing_info_service (x : FactStatus) :
    art5CapacityCompliance.expected
      (fun c => if c = .infoService then x else .established) .established = x := by
  cases x <;> decide

/-! ## 第六条：中央与县级以上地方职责分工及行政区域边界 -/

/-- 第六条第一款明列的中央层面农业机械化促进工作部门类别。 -/
@[legal_model, legal_non_action] inductive CentralWorkDept where
  | stateCouncilAgriDept
  | otherCentralResponsibleDept
  deriving DecidableEq, Repr

/-- 第六条第二款明列的县级以上地方农业机械化促进工作部门类别。 -/
@[legal_model, legal_non_action] inductive LocalWorkDept where
  | countyAboveAgriMechDept
  | otherLocalRelevantDept
  deriving DecidableEq, Repr

@[legal_model] def art6CentralDepts : LegalModel (List CentralWorkDept) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 6, "1"⟩, "国务院农业行政主管部门和其他负责农业机械化有关工作的部门，按照各自的职责分工，密切配合，共同做好农业机械化促进工作。"⟩ : SourceText).literalModel
    "第六条第一款界定中央层面主管及配合部门为国务院农业行政主管部门与其他负责农业机械化有关工作的部门。"
    "具体职责分工由国务院三定方案及配套法规确定。"
    [.stateCouncilAgriDept, .otherCentralResponsibleDept]

@[legal_model] def art6CentralDeptsMapping : EnumerationMapping art6CentralDepts :=
  art6CentralDepts.mapAtoms
    [("国务院农业行政主管部门", .stateCouncilAgriDept),
     ("其他负责农业机械化有关工作的部门", .otherCentralResponsibleDept)]

/-- 第六条第一款：核验中央部门按职责分工密切配合履职状态。 -/
@[legal_model] def art6CentralCoordination :
    LegalModel ((CentralWorkDept → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  art6CentralDepts.withExpected
    (fun dept followsDivision closeCoordination =>
      FactStatus.all
        [anyFact (art6CentralDepts.expected.map dept), followsDivision, closeCoordination])
    "中央主管或配合部门须在各自职责分工内且密切配合，方符合第六条第一款履职要求。"
    "仅核对中央层级主体、职责分工与密切配合要件，不替代具体执法权限审查。"

@[legal_model] def art6LocalDepts : LegalModel (List LocalWorkDept) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 6, "2"⟩, "县级以上地方人民政府主管农业机械化工作的部门和其他有关部门，按照各自的职责分工，密切配合，共同做好本行政区域的农业机械化促进工作。"⟩ : SourceText).literalModel
    "第六条第二款界定地方农业机械化工作主管部门为县级以上地方人民政府主管农业机械化工作的部门及其他有关部门。"
    "乡级不设本款意义上的县级以上主管部门；具体辖区由外部事实核定。"
    [.countyAboveAgriMechDept, .otherLocalRelevantDept]

@[legal_model] def art6LocalDeptsMapping : EnumerationMapping art6LocalDepts :=
  art6LocalDepts.mapAtoms
    [("县级以上地方人民政府主管农业机械化工作的部门", .countyAboveAgriMechDept),
     ("其他有关部门", .otherLocalRelevantDept)]

/-- 第六条第二款：核验县级以上地方部门在本行政区域内按职责分工密切配合履职状态。 -/
@[legal_model] def art6LocalCoordination :
    LegalModel ((LocalWorkDept → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus) :=
  art6LocalDepts.withExpected
    (fun dept followsDivision closeCoordination withinOwnRegion =>
      FactStatus.all
        [anyFact (art6LocalDepts.expected.map dept),
         followsDivision, closeCoordination, withinOwnRegion])
    "县级以上地方主管部门及其他有关部门须按职责分工、密切配合，且限于本行政区域内履行促进工作职责。"
    "越出本行政区域不满足本款地域要件；跨区作业协助另见第二十一条第二款。"

theorem art6_coordination_iff (cd : CentralWorkDept → FactStatus) (ld : LocalWorkDept → FactStatus)
    (d c r : FactStatus) :
    (art6CentralCoordination.expected cd d c = .established ↔
      (cd .stateCouncilAgriDept = .established ∨ cd .otherCentralResponsibleDept = .established) ∧
      d = .established ∧ c = .established) ∧
    (art6CentralCoordination.expected cd d c = .negated ↔
      (cd .stateCouncilAgriDept = .negated ∧ cd .otherCentralResponsibleDept = .negated) ∨
      d = .negated ∨ c = .negated) ∧
    (art6LocalCoordination.expected ld d c r = .established ↔
      (ld .countyAboveAgriMechDept = .established ∨ ld .otherLocalRelevantDept = .established) ∧
      d = .established ∧ c = .established ∧ r = .established) ∧
    (art6LocalCoordination.expected ld d c r = .negated ↔
      (ld .countyAboveAgriMechDept = .negated ∧ ld .otherLocalRelevantDept = .negated) ∨
      d = .negated ∨ c = .negated ∨ r = .negated) := by
  simp [art6CentralCoordination, art6LocalCoordination, art6CentralDepts, art6LocalDepts,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art6_local_extraterritorial_rejected (r : FactStatus) :
    art6LocalCoordination.expected
      (fun d => if d = .countyAboveAgriMechDept then .established else .negated)
      .established .established r = r := by
  cases r <;> decide

/-! ## 第七条：省级以上人民政府科研攻关与示范组织职责 -/

/-- 第七条明列的组织实施措施类别。 -/
@[legal_model, legal_non_action] inductive ResearchMeasure where
  | techBreakthrough
  | trial
  | demonstration
  deriving DecidableEq, Repr

/-- 第七条明列的公益性科研攻关性质类别。 -/
@[legal_model, legal_non_action] inductive PublicResearchKind where
  | foundational
  | critical
  | publicInterest
  deriving DecidableEq, Repr

@[legal_model] def art7ResearchMeasures : LegalModel (List ResearchMeasure) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 7, "1"⟩, "省级以上人民政府及其有关部门应当组织有关单位采取技术攻关、试验、示范等措施，促进基础性、关键性、公益性农业机械科学研究和先进适用的农业机械的推广应用。"⟩ : SourceText).literalModel
    "第七条列明技术攻关、试验、示范三类组织措施（“等”字保留其他相近组织方式）。"
    "仅列明法定三类措施，不排除其他合规科研组织手段。"
    [.techBreakthrough, .trial, .demonstration]

@[legal_model] def art7ResearchMeasuresMapping : EnumerationMapping art7ResearchMeasures :=
  art7ResearchMeasures.mapAtoms
    [("技术攻关", .techBreakthrough), ("试验", .trial), ("示范", .demonstration)]

@[legal_model] def art7PublicResearchKinds : LegalModel (List PublicResearchKind) :=
  art7ResearchMeasures.withExpected
    [.foundational, .critical, .publicInterest]
    "第七条将省级以上政府重点组织的科研领域限定为基础性、关键性、公益性农业机械科学研究。"
    "一般纯商业竞争性改良未必然落入本款三类科研，但仍可适用第九条生产者支持条款。"

@[legal_model] def art7PublicResearchKindsMapping : EnumerationMapping art7PublicResearchKinds :=
  art7PublicResearchKinds.mapAtoms
    [("基础性", .foundational), ("关键性", .critical), ("公益性", .publicInterest)]

/-- 第七条：核验单个科研或推广组织项目是否符合省级以上人民政府及其有关部门的法定组织要件。 -/
@[legal_model] def art7ProvincialResearchOrg :
    LegalModel (FactStatus → FactStatus → (ResearchMeasure → FactStatus) →
      (PublicResearchKind → FactStatus) → FactStatus → FactStatus) :=
  art7ResearchMeasures.withExpected
    (fun provincialOrAbove organizesUnits measures researchKinds promotesAdvancedSuitable =>
      let hasMeasure := anyFact (art7ResearchMeasures.expected.map measures)
      let hasTarget := (anyFact (art7PublicResearchKinds.expected.map researchKinds)).or
        promotesAdvancedSuitable
      FactStatus.all [provincialOrAbove, organizesUnits, hasMeasure, hasTarget])
    "须为省级以上人民政府及其有关部门组织有关单位，采取至少一项法定攻关/试验/示范措施，且指向基础性、关键性、公益性科研或先进适用农机推广应用。"
    "市县级政府不在本条“省级以上”法定组织职责主体内，与第三条“县级以上”层级边界形成对比。"

theorem art7_provincial_org_iff (prov org promo : FactStatus)
    (m : ResearchMeasure → FactStatus) (k : PublicResearchKind → FactStatus) :
    (art7ProvincialResearchOrg.expected prov org m k promo = .established ↔
      prov = .established ∧ org = .established ∧
      (m .techBreakthrough = .established ∨ m .trial = .established ∨ m .demonstration = .established) ∧
      ((k .foundational = .established ∨ k .critical = .established ∨ k .publicInterest = .established) ∨
        promo = .established)) ∧
    (art7ProvincialResearchOrg.expected prov org m k promo = .negated ↔
      prov = .negated ∨ org = .negated ∨
      (m .techBreakthrough = .negated ∧ m .trial = .negated ∧ m .demonstration = .negated) ∨
      ((k .foundational = .negated ∧ k .critical = .negated ∧ k .publicInterest = .negated) ∧
        promo = .negated)) := by
  simp [art7ProvincialResearchOrg, art7ResearchMeasures, art7PublicResearchKinds,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

/-- 跨条层级对比（第3条 vs 第7条）：县级人民政府落入第3条“县级以上”义务范围，但不属于第7条“省级以上”法定组织主体。 -/
theorem art3_vs_art7_tier_separation :
    (art3GovPromotionDuty.expected .established .established .established .established
      (fun _ => .established) (fun _ => .established)).1 = .established ∧
    art7ProvincialResearchOrg.expected .negated .established
      (fun m => if m = .techBreakthrough then .established else .negated)
      (fun k => if k = .foundational then .established else .negated)
      .negated = .negated := by
  decide

/-! ## 第八条：科研机构与院校研发及产学研推结合 -/

/-- 第八条明列的受支持科研主体。 -/
@[legal_model, legal_non_action] inductive ResearchInstitutionKind where
  | researchInstitute
  | college
  deriving DecidableEq, Repr

/-- 第八条明列的产学研推结合四环节。 -/
@[legal_model, legal_non_action] inductive IntegrationSector where
  | research
  | teaching
  | production
  | promotion
  deriving DecidableEq, Repr

@[legal_model] def art8Institutions : LegalModel (List ResearchInstitutionKind) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 8, "1"⟩, "国家支持有关科研机构和院校加强农业机械化科学技术研究，根据不同的农业生产条件和农民需求，研究开发先进适用的农业机械；支持农业机械科研、教学与生产、推广相结合，促进农业机械与农业生产技术的发展要求相适应。"⟩ : SourceText).literalModel
    "第八条首分句明确受支持的研发主体为有关科研机构与院校。"
    "企业生产者研发支持另见第九条与第二十六条。"
    [.researchInstitute, .college]

@[legal_model] def art8InstitutionsMapping : EnumerationMapping art8Institutions :=
  art8Institutions.mapAtoms [("有关科研机构", .researchInstitute), ("院校", .college)]

@[legal_model] def art8IntegrationSectors : LegalModel (List IntegrationSector) :=
  art8Institutions.withExpected
    [.research, .teaching, .production, .promotion]
    "第八条次分句明确支持科研、教学与生产、推广四个环节相结合。"
    "仅核验四环节协同及与农业生产技术发展相适应，不限定具体合作合同形式。"

@[legal_model] def art8IntegrationSectorsMapping : EnumerationMapping art8IntegrationSectors :=
  art8IntegrationSectors.mapAtoms
    [("科研", .research), ("教学", .teaching), ("生产", .production), ("推广", .promotion)]

/-- 第八条：分别核验（1）科研机构/院校定向研发支持条件，与（2）科研教学与生产推广结合支持条件。 -/
@[legal_model] def art8ResearchAndIntegration :
    LegalModel ((ResearchInstitutionKind → FactStatus) → FactStatus → FactStatus →
      FactStatus → FactStatus → (IntegrationSector → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  art8Institutions.withExpected
    (fun inst adaptsConditions meetsDemand advanced suitable sectors adaptsTech =>
      let rdSupported := FactStatus.all
        [anyFact (art8Institutions.expected.map inst), adaptsConditions, meetsDemand, advanced, suitable]
      let integrationSupported := FactStatus.all
        (art8IntegrationSectors.expected.map sectors ++ [adaptsTech])
      (rdSupported, integrationSupported))
    "第一项核验科研机构或院校结合农业生产条件与农民需求研发先进适用农机；第二项核验科研、教学、生产、推广四环节结合并与农业生产技术发展相适应。"
    "两分句独立输出，单项不成立不掩盖另一分句的核验结果。"

theorem art8_iff (inst : ResearchInstitutionKind → FactStatus) (ac md a s atech : FactStatus)
    (sec : IntegrationSector → FactStatus) :
    ((art8ResearchAndIntegration.expected inst ac md a s sec atech).1 = .established ↔
      (inst .researchInstitute = .established ∨ inst .college = .established) ∧
      ac = .established ∧ md = .established ∧ a = .established ∧ s = .established) ∧
    ((art8ResearchAndIntegration.expected inst ac md a s sec atech).1 = .negated ↔
      (inst .researchInstitute = .negated ∧ inst .college = .negated) ∨
      ac = .negated ∨ md = .negated ∨ a = .negated ∨ s = .negated) ∧
    ((art8ResearchAndIntegration.expected inst ac md a s sec atech).2 = .established ↔
      sec .research = .established ∧ sec .teaching = .established ∧
      sec .production = .established ∧ sec .promotion = .established ∧ atech = .established) ∧
    ((art8ResearchAndIntegration.expected inst ac md a s sec atech).2 = .negated ↔
      sec .research = .negated ∨ sec .teaching = .negated ∨
      sec .production = .negated ∨ sec .promotion = .negated ∨ atech = .negated) := by
  simp [art8ResearchAndIntegration, art8Institutions, art8IntegrationSectors,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art8_missing_promotion_link_only_affects_integration (x : FactStatus) :
    art8ResearchAndIntegration.expected
      (fun i => if i = .college then .established else .negated)
      .established .established .established .established
      (fun k => if k = .promotion then x else .established)
      .established = (.established, x) := by
  cases x <;> decide

/-! ## 第九条：农业机械生产者技术创新与产品升级支持 -/

/-- 第九条明列的生产者采用三要素（先进技术、先进工艺、先进材料）。 -/
@[legal_model, legal_non_action] inductive UpgradeElement where
  | advancedTech
  | advancedProcess
  | advancedMaterial
  deriving DecidableEq, Repr

/-- 第九条明列的农机产品供给六项目标属性。 -/
@[legal_model, legal_non_action] inductive ProductTarget where
  | serialized
  | standardized
  | multifunctional
  | highQuality
  | energySaving
  | reasonablyPriced
  deriving DecidableEq, Repr

@[legal_model] def art9UpgradeElements : LegalModel (List UpgradeElement) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 9, "1"⟩, "国家支持农业机械生产者开发先进适用的农业机械，采用先进技术、先进工艺和先进材料，提高农业机械产品的质量和技术水平，降低生产成本，提供系列化、标准化、多功能和质量优良、节约能源、价格合理的农业机械产品。"⟩ : SourceText).literalModel
    "第九条明确支持生产者采用先进技术、先进工艺与先进材料。"
    "仅列明三项法定升级要素，具体技术标准由外部核定。"
    [.advancedTech, .advancedProcess, .advancedMaterial]

@[legal_model] def art9UpgradeElementsMapping : EnumerationMapping art9UpgradeElements :=
  art9UpgradeElements.mapAtoms
    [("先进技术", .advancedTech), ("先进工艺", .advancedProcess), ("先进材料", .advancedMaterial)]

@[legal_model] def art9ProductTargets : LegalModel (List ProductTarget) :=
  art9UpgradeElements.withExpected
    [.serialized, .standardized, .multifunctional, .highQuality, .energySaving, .reasonablyPriced]
    "第九条列明系列化、标准化、多功能、质量优良、节约能源、价格合理六项产品目标。"
    "“价格合理”属开放性市场/政策概念，由外部事实输入，不预设固定价格上限。"

@[legal_model] def art9ProductTargetsMapping : EnumerationMapping art9ProductTargets :=
  art9ProductTargets.mapAtoms
    [("系列化", .serialized), ("标准化", .standardized), ("多功能", .multifunctional),
     ("质量优良", .highQuality), ("节约能源", .energySaving), ("价格合理", .reasonablyPriced)]

/-- 第九条：核验农业机械生产者产品开发与升级项目是否完整契合第九条支持导向。 -/
@[legal_model] def art9ProducerUpgradeSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → (UpgradeElement → FactStatus) →
      FactStatus → FactStatus → (ProductTarget → FactStatus) → FactStatus) :=
  art9UpgradeElements.withExpected
    (fun isProducer advanced suitable upgrades improvesQualityTech reducesCost targets =>
      FactStatus.all
        ([isProducer, advanced, suitable, improvesQualityTech, reducesCost] ++
         art9UpgradeElements.expected.map upgrades ++
         art9ProductTargets.expected.map targets))
    "主体为农业机械生产者，开发先进适用农机，采用三项先进要素、提质降本并达到六项产品目标，确立完整符合第九条支持导向。"
    "不满足某项产品目标不代表禁止生产销售；强制禁售底线另见第十五条。"

theorem art9_producer_upgrade_iff (prod a s iq rc : FactStatus)
    (u : UpgradeElement → FactStatus) (t : ProductTarget → FactStatus) :
    (art9ProducerUpgradeSupport.expected prod a s u iq rc t = .established ↔
      prod = .established ∧ a = .established ∧ s = .established ∧
      iq = .established ∧ rc = .established ∧
      u .advancedTech = .established ∧ u .advancedProcess = .established ∧ u .advancedMaterial = .established ∧
      t .serialized = .established ∧ t .standardized = .established ∧ t .multifunctional = .established ∧
      t .highQuality = .established ∧ t .energySaving = .established ∧ t .reasonablyPriced = .established) ∧
    (art9ProducerUpgradeSupport.expected prod a s u iq rc t = .negated ↔
      prod = .negated ∨ a = .negated ∨ s = .negated ∨
      iq = .negated ∨ rc = .negated ∨
      u .advancedTech = .negated ∨ u .advancedProcess = .negated ∨ u .advancedMaterial = .negated ∨
      t .serialized = .negated ∨ t .standardized = .negated ∨ t .multifunctional = .negated ∨
      t .highQuality = .negated ∨ t .energySaving = .negated ∨ t .reasonablyPriced = .negated) := by
  simp [art9ProducerUpgradeSupport, art9UpgradeElements, art9ProductTargets,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff]

theorem art9_price_reasonableness_external_and_decisive (p : FactStatus) :
    art9ProducerUpgradeSupport.expected .established .established .established
      (fun _ => .established) .established .established
      (fun t => if t = .reasonablyPriced then p else .established) = p := by
  cases p <;> decide

/-! ## 第十条：先进农机技术引进利用与外资鼓励 -/

/-- 第十条第一分句明列的引进利用对象类别。 -/
@[legal_model, legal_non_action] inductive ImportCategory where
  | advancedMachinery
  | keyComponents
  | technology
  deriving DecidableEq, Repr

/-- 第十条第二分句明列的外资鼓励从事的农机环节。 -/
@[legal_model, legal_non_action] inductive ForeignCapActivity where
  | research
  | development
  | production
  | businessOperation
  deriving DecidableEq, Repr

@[legal_model] def art10ImportCategories : LegalModel (List ImportCategory) :=
  (⟨⟨.registered "cn_05_036", "2018-10-26", .ordinary 10, "1"⟩, "国家支持引进、利用先进的农业机械、关键零配件和技术，鼓励引进外资从事农业机械的研究、开发、生产和经营。"⟩ : SourceText).literalModel
    "第十条首分句明确支持引进、利用先进的农业机械、关键零配件与技术三类对象。"
    "进口须另符合第十五条第一款强制认证及海关/外贸法规，本模型不免除进口合规。"
    [.advancedMachinery, .keyComponents, .technology]

@[legal_model] def art10ImportCategoriesMapping : EnumerationMapping art10ImportCategories :=
  art10ImportCategories.mapAtoms
    [("先进的农业机械", .advancedMachinery), ("关键零配件", .keyComponents), ("技术", .technology)]

@[legal_model] def art10ForeignActivities : LegalModel (List ForeignCapActivity) :=
  art10ImportCategories.withExpected
    [.research, .development, .production, .businessOperation]
    "第十条次分句鼓励引进外资从事农业机械的研究、开发、生产与经营四类环节。"
    "外商投资准入负面清单及安全审查等一般外资法规另行核验。"

@[legal_model] def art10ForeignActivitiesMapping : EnumerationMapping art10ForeignActivities :=
  art10ForeignActivities.mapAtoms
    [("研究", .research), ("开发", .development), ("生产", .production), ("经营", .businessOperation)]

/-- 第十条：双轨核验（1）先进农机/关键零配件/技术引进利用支持；（2）外资农机研产销经营鼓励。 -/
@[legal_model] def art10OpennessSupport :
    LegalModel ((ImportCategory → FactStatus) → FactStatus → FactStatus →
      FactStatus → FactStatus → (ForeignCapActivity → FactStatus) → FactStatus × FactStatus) :=
  art10ImportCategories.withExpected
    (fun importCat imported utilized usesForeignCap agriMachField foreignAct =>
      let track1 := FactStatus.all
        [anyFact (art10ImportCategories.expected.map importCat), imported, utilized]
      let track2 := FactStatus.all
        [usesForeignCap, agriMachField, anyFact (art10ForeignActivities.expected.map foreignAct)]
      (track1, track2))
    "第一项要求对象属于先进农机、关键零配件或技术之一，且同时满足引进与利用；第二项要求引入外资并用于农机领域四类环节之一。"
    "两条开放路径相互独立核验；“引进”而未“利用”不能确立满足第一项的“引进、利用”双要件。"

theorem art10_openness_iff (ic : ImportCategory → FactStatus) (imp ut fc am : FactStatus)
    (fa : ForeignCapActivity → FactStatus) :
    ((art10OpennessSupport.expected ic imp ut fc am fa).1 = .established ↔
      (ic .advancedMachinery = .established ∨ ic .keyComponents = .established ∨ ic .technology = .established) ∧
      imp = .established ∧ ut = .established) ∧
    ((art10OpennessSupport.expected ic imp ut fc am fa).1 = .negated ↔
      (ic .advancedMachinery = .negated ∧ ic .keyComponents = .negated ∧ ic .technology = .negated) ∨
      imp = .negated ∨ ut = .negated) ∧
    ((art10OpennessSupport.expected ic imp ut fc am fa).2 = .established ↔
      fc = .established ∧ am = .established ∧
      (fa .research = .established ∨ fa .development = .established ∨
        fa .production = .established ∨ fa .businessOperation = .established)) ∧
    ((art10OpennessSupport.expected ic imp ut fc am fa).2 = .negated ↔
      fc = .negated ∨ am = .negated ∨
      (fa .research = .negated ∧ fa .development = .negated ∧
        fa .production = .negated ∧ fa .businessOperation = .negated)) := by
  simp [art10OpennessSupport, art10ImportCategories, art10ForeignActivities,
    LegalModel.withExpected, SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, factStatus_and_eq_negated_iff,
    anyFact, factStatus_or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art10_import_without_utilization_rejected (u : FactStatus) :
    art10OpennessSupport.expected
      (fun c => if c = .keyComponents then .established else .negated)
      .established u
      .established .established
      (fun a => if a = .production then .established else .negated) = (u, .established) := by
  cases u <;> decide

/-! ## 逐条原文—规则机器核验（NormVerify）完整原文映射 -/

/-- 第 1 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt1P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt1P1Scope : LegalModel (List NVArt1P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 1) "1" "为了鼓励、扶持农民和农业生产经营组织使用先进适用的农业机械，促进农业机械化，建设现代农业，制定本法。")
    "第 1 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 1 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt1P1Mapping : LegalModel.EnumerationMapping nvArt1P1Scope :=
  nvArt1P1Scope.mapSingle "为了鼓励、扶持农民和农业生产经营组织使用先进适用的农业机械，促进农业机械化，建设现代农业，制定本法。"

/-- 第 2 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt2P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt2P1Scope : LegalModel (List NVArt2P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 2) "1" "本法所称农业机械化，是指运用先进适用的农业机械装备农业，改善农业生产经营条件，不断提高农业的生产技术水平和经济效益、生态效益的过程。")
    "第 2 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 2 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt2P1Mapping : LegalModel.EnumerationMapping nvArt2P1Scope :=
  nvArt2P1Scope.mapSingle "本法所称农业机械化，是指运用先进适用的农业机械装备农业，改善农业生产经营条件，不断提高农业的生产技术水平和经济效益、生态效益的过程。"

/-- 第 2 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt2P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt2P2Scope : LegalModel (List NVArt2P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 2) "2" "本法所称农业机械，是指用于农业生产及其产品初加工等相关农事活动的机械、设备。")
    "第 2 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 2 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt2P2Mapping : LegalModel.EnumerationMapping nvArt2P2Scope :=
  nvArt2P2Scope.mapSingle "本法所称农业机械，是指用于农业生产及其产品初加工等相关农事活动的机械、设备。"

/-- 第 3 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt3P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt3P1Scope : LegalModel (List NVArt3P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 3) "1" "县级以上人民政府应当把推进农业机械化纳入国民经济和社会发展计划，采取财政支持和实施国家规定的税收优惠政策以及金融扶持等措施，逐步提高对农业机械化的资金投入，充分发挥市场机制的作用，按照因地制宜、经济有效、保障安全、保护环境的原则，促进农业机械化的发展。")
    "第 3 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 3 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt3P1Mapping : LegalModel.EnumerationMapping nvArt3P1Scope :=
  nvArt3P1Scope.mapSingle "县级以上人民政府应当把推进农业机械化纳入国民经济和社会发展计划，采取财政支持和实施国家规定的税收优惠政策以及金融扶持等措施，逐步提高对农业机械化的资金投入，充分发挥市场机制的作用，按照因地制宜、经济有效、保障安全、保护环境的原则，促进农业机械化的发展。"

/-- 第 5 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt5P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt5P1Scope : LegalModel (List NVArt5P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 5) "1" "国家采取措施，开展农业机械化科技知识的宣传和教育，培养农业机械化专业人才，推进农业机械化信息服务，提高农业机械化水平。")
    "第 5 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 5 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt5P1Mapping : LegalModel.EnumerationMapping nvArt5P1Scope :=
  nvArt5P1Scope.mapSingle "国家采取措施，开展农业机械化科技知识的宣传和教育，培养农业机械化专业人才，推进农业机械化信息服务，提高农业机械化水平。"

/-- 第 6 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt6P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt6P1Scope : LegalModel (List NVArt6P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 6) "1" "国务院农业行政主管部门和其他负责农业机械化有关工作的部门，按照各自的职责分工，密切配合，共同做好农业机械化促进工作。")
    "第 6 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 6 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt6P1Mapping : LegalModel.EnumerationMapping nvArt6P1Scope :=
  nvArt6P1Scope.mapSingle "国务院农业行政主管部门和其他负责农业机械化有关工作的部门，按照各自的职责分工，密切配合，共同做好农业机械化促进工作。"

/-- 第 6 条第 2 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt6P2Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt6P2Scope : LegalModel (List NVArt6P2Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 6) "2" "县级以上地方人民政府主管农业机械化工作的部门和其他有关部门，按照各自的职责分工，密切配合，共同做好本行政区域的农业机械化促进工作。")
    "第 6 条第 2 款完整原文条款范围逐字映射。"
    "仅用于核对第 6 条第 2 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt6P2Mapping : LegalModel.EnumerationMapping nvArt6P2Scope :=
  nvArt6P2Scope.mapSingle "县级以上地方人民政府主管农业机械化工作的部门和其他有关部门，按照各自的职责分工，密切配合，共同做好本行政区域的农业机械化促进工作。"

/-- 第 7 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt7P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt7P1Scope : LegalModel (List NVArt7P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 7) "1" "省级以上人民政府及其有关部门应当组织有关单位采取技术攻关、试验、示范等措施，促进基础性、关键性、公益性农业机械科学研究和先进适用的农业机械的推广应用。")
    "第 7 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 7 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt7P1Mapping : LegalModel.EnumerationMapping nvArt7P1Scope :=
  nvArt7P1Scope.mapSingle "省级以上人民政府及其有关部门应当组织有关单位采取技术攻关、试验、示范等措施，促进基础性、关键性、公益性农业机械科学研究和先进适用的农业机械的推广应用。"

/-- 第 8 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt8P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt8P1Scope : LegalModel (List NVArt8P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 8) "1" "国家支持有关科研机构和院校加强农业机械化科学技术研究，根据不同的农业生产条件和农民需求，研究开发先进适用的农业机械；支持农业机械科研、教学与生产、推广相结合，促进农业机械与农业生产技术的发展要求相适应。")
    "第 8 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 8 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt8P1Mapping : LegalModel.EnumerationMapping nvArt8P1Scope :=
  nvArt8P1Scope.mapSingle "国家支持有关科研机构和院校加强农业机械化科学技术研究，根据不同的农业生产条件和农民需求，研究开发先进适用的农业机械；支持农业机械科研、教学与生产、推广相结合，促进农业机械与农业生产技术的发展要求相适应。"

/-- 第 9 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt9P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt9P1Scope : LegalModel (List NVArt9P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 9) "1" "国家支持农业机械生产者开发先进适用的农业机械，采用先进技术、先进工艺和先进材料，提高农业机械产品的质量和技术水平，降低生产成本，提供系列化、标准化、多功能和质量优良、节约能源、价格合理的农业机械产品。")
    "第 9 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 9 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt9P1Mapping : LegalModel.EnumerationMapping nvArt9P1Scope :=
  nvArt9P1Scope.mapSingle "国家支持农业机械生产者开发先进适用的农业机械，采用先进技术、先进工艺和先进材料，提高农业机械产品的质量和技术水平，降低生产成本，提供系列化、标准化、多功能和质量优良、节约能源、价格合理的农业机械产品。"

/-- 第 10 条第 1 款原文分句逐字对照项。 -/
@[legal_model, legal_non_action] inductive NVArt10P1Clause where
  | clause1
  deriving DecidableEq, Repr

@[legal_model] def nvArt10P1Scope : LegalModel (List NVArt10P1Clause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_036", "2018-10-26"⟩ (.ordinary 10) "1" "国家支持引进、利用先进的农业机械、关键零配件和技术，鼓励引进外资从事农业机械的研究、开发、生产和经营。")
    "第 10 条第 1 款完整原文条款范围逐字映射。"
    "仅用于核对第 10 条第 1 款法定原文与模型法源逐字覆盖。"
    [.clause1]

@[legal_model] def nvArt10P1Mapping : LegalModel.EnumerationMapping nvArt10P1Scope :=
  nvArt10P1Scope.mapSingle "国家支持引进、利用先进的农业机械、关键零配件和技术，鼓励引进外资从事农业机械的研究、开发、生产和经营。"

end CnLaw.Semantics.Economic.AgriculturalMechanization.GeneralAndResearch
