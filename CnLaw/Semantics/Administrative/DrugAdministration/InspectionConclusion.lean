import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国药品管理法》第98、100、121条：假劣药认定与检验结论载明

2019年8月26日修订，2019年12月1日起施行（现行文本，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。

依次核验：
- 第98条：禁止生产（包括配制）、销售、使用假药、劣药；逐项列举假药四项、
  劣药七项；并禁止未取得药品批准证明文件生产、进口药品及使用未按照规定
  审评、审批的原料药、包装材料和容器生产药品；
- 第100条第1、2款：第1款规定药品监督管理部门可以根据监督管理需要抽查
  检验，抽查检验应按规定抽样、不得收取任何费用、抽样应当购买样品，所需
  费用按照国务院规定列支；第2款查封扣押与七日、十五日处理期限作为配套
  条文列明；
- 第121条：对假药、劣药的处罚决定，应当依法载明药品检验机构的质量检验
  结论。

建模边界：
- 第98条引文已按官方现行文本补齐第2、3款假药四项与劣药七项完整列举，
  并以枚举类型与 EnumerationMapping 逐项映射；末两项禁止同属第4款；
  各明列情形是否存在由外部核定，不自行扩张至未列明情形；
- 第121条是否适用于无需质量检验即可认定的假劣药案件存在多种候选解释：
  全称适用于所有假劣药处罚决定，或限缩为依法需要并已实际作出质量检验的情形。
  两项候选均标 `unverified`，不进入现行规则集，不擅自认定立法瑕疵、解释
  空白或有意留白；
- “应当依法载明”“质量检验结论”的具体认定及程序合法性保留外部核定，
  不自行设定检验项目或证明标准。
-/

namespace CnLaw.Semantics.DrugAdministrationInspection
open CnLaw CnLaw.Organization

@[legal_source] def art98p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-08-26", 98, "1"⟩
  quotation := "禁止生产（包括配制，下同）、销售、使用假药、劣药。"

@[legal_source] def art98p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-08-26", 98, "2"⟩
  quotation := "有下列情形之一的，为假药：\n（一）药品所含成份与国家药品标准规定的成份不符；\n（二）以非药品冒充药品或者以他种药品冒充此种药品；\n（三）变质的药品；\n（四）药品所标明的适应症或者功能主治超出规定范围。"

@[legal_source] def art98p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-08-26", 98, "3"⟩
  quotation := "有下列情形之一的，为劣药：\n（一）药品成份的含量不符合国家药品标准；\n（二）被污染的药品；\n（三）未标明或者更改有效期的药品；\n（四）未注明或者更改产品批号的药品；\n（五）超过有效期的药品；\n（六）擅自添加防腐剂、辅料的药品；\n（七）其他不符合药品标准的药品。"

@[legal_source] def art98p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-08-26", 98, "4"⟩
  quotation := "禁止未取得药品批准证明文件生产、进口药品；禁止使用未按照规定审评、审批的原料药、包装材料和容器生产药品。"

@[legal_source] def art100p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-08-26", 100, "1"⟩
  quotation := "药品监督管理部门根据监督管理的需要，可以对药品质量进行抽查检验。抽查检验应当按照规定抽样，并不得收取任何费用；抽样应当购买样品。所需费用按照国务院规定列支。"

@[legal_source] def art100p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-08-26", 100, "2"⟩
  quotation := "对有证据证明可能危害人体健康的药品及其有关材料，药品监督管理部门可以查封、扣押，并在七日内作出行政处理决定；药品需要检验的，应当自检验报告书发出之日起十五日内作出行政处理决定。"

@[legal_source] def art121 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-08-26", 121, "1"⟩
  quotation := "对假药、劣药的处罚决定，应当依法载明药品检验机构的质量检验结论。"

/-- 第98条假药四项明列情形。每项仅表示该法定列举情形是否存在。 -/
@[legal_model, legal_non_action] inductive FakeDrugItem where
  | compositionMismatch
  | disguisedAsDrug
  | deteriorated
  | indicationBeyondScope
  deriving DecidableEq, Repr

@[legal_model] def fakeDrugItems : LegalModel (List FakeDrugItem) :=
  LegalModel.mk
    { source := art98p2
      methods := [.literal]
      conclusion := "第98条明列四种假药情形：成份不符、非药品或他种药品冒充、变质、适应症或功能主治超出规定范围。"
      scopeNote := "仅列举第98条明列四项假药情形，不扩张至未列明情形。"
      externalFacts := ["具体药品是否落入任一明列假药情形。"] }
    [.compositionMismatch, .disguisedAsDrug, .deteriorated, .indicationBeyondScope]

@[legal_model] def fakeDrugItemMapping : LegalModel.EnumerationMapping fakeDrugItems where
  entries := [("药品所含成份与国家药品标准规定的成份不符", [.compositionMismatch]),
    ("以非药品冒充药品或者以他种药品冒充此种药品", [.disguisedAsDrug]),
    ("变质的药品", [.deteriorated]),
    ("药品所标明的适应症或者功能主治超出规定范围", [.indicationBeyondScope])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第98条劣药七项明列情形。第七项“其他不符合药品标准的药品”保留兜底范围。 -/
@[legal_model, legal_non_action] inductive SubstandardDrugItem where
  | contentNonconforming
  | contaminated
  | expiryNotStatedOrAltered
  | batchNotStatedOrAltered
  | expired
  | preservativeOrExcipientAdded
  | otherBelowStandard
  deriving DecidableEq, Repr

@[legal_model] def substandardDrugItems : LegalModel (List SubstandardDrugItem) :=
  LegalModel.mk
    { source := art98p3
      methods := [.literal]
      conclusion := "第98条明列七种劣药情形：成份含量不符合国家药品标准、被污染、未标明或更改有效期、未注明或更改产品批号、超过有效期、擅自添加防腐剂辅料、其他不符合药品标准。"
      scopeNote := "逐项列举劣药七项；第一项含量不符合标准包括低于或高于标准，第七项为明列兜底项，均以是否符合药品标准由外部核定。"
      externalFacts := ["具体药品是否落入任一明列劣药情形。"] }
    [.contentNonconforming, .contaminated, .expiryNotStatedOrAltered,
      .batchNotStatedOrAltered, .expired, .preservativeOrExcipientAdded, .otherBelowStandard]

@[legal_model] def substandardDrugItemMapping : LegalModel.EnumerationMapping substandardDrugItems where
  entries := [("药品成份的含量不符合国家药品标准", [.contentNonconforming]),
    ("被污染的药品", [.contaminated]),
    ("未标明或者更改有效期的药品", [.expiryNotStatedOrAltered]),
    ("未注明或者更改产品批号的药品", [.batchNotStatedOrAltered]),
    ("超过有效期的药品", [.expired]),
    ("擅自添加防腐剂、辅料的药品", [.preservativeOrExcipientAdded]),
    ("其他不符合药品标准的药品", [.otherBelowStandard])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 假药四项逐项事实。 -/
@[legal_model] structure FakeDrugFacts where
  compositionMismatch : FactStatus
  disguisedAsDrug : FactStatus
  deteriorated : FactStatus
  indicationBeyondScope : FactStatus

/-- 劣药七项逐项事实。 -/
@[legal_model] structure SubstandardDrugFacts where
  contentNonconforming : FactStatus
  contaminated : FactStatus
  expiryNotStatedOrAltered : FactStatus
  batchNotStatedOrAltered : FactStatus
  expired : FactStatus
  preservativeOrExcipientAdded : FactStatus
  otherBelowStandard : FactStatus

@[legal_model] def fakeDrugStatus (a : FakeDrugFacts) : FactStatus :=
  ((a.compositionMismatch.or a.disguisedAsDrug).or a.deteriorated).or a.indicationBeyondScope

@[legal_model] def substandardDrugStatus (b : SubstandardDrugFacts) : FactStatus :=
  (((b.contentNonconforming.or b.contaminated).or b.expiryNotStatedOrAltered).or
      (b.batchNotStatedOrAltered.or b.expired)).or
    (b.preservativeOrExcipientAdded.or b.otherBelowStandard)

/-- 第98条涉及的行为与药品定性事实。假药、劣药按明列各项分别核定。 -/
@[legal_model] structure Drug98Facts where
  production : FactStatus
  sale : FactStatus
  use : FactStatus
  fake : FakeDrugFacts
  substandard : SubstandardDrugFacts
  producesOrImports : FactStatus
  noApproval : FactStatus
  usesUnapprovedMaterials : FactStatus

@[legal_model] structure Violations98 where
  fakeSubstandardProduction : FactStatus
  fakeSubstandardSale : FactStatus
  fakeSubstandardUse : FactStatus
  unapprovedProductionOrImport : FactStatus
  unapprovedMaterialsUse : FactStatus

@[legal_model] def fakeOrSubstandard (f : Drug98Facts) : FactStatus :=
  (fakeDrugStatus f.fake).or (substandardDrugStatus f.substandard)

@[legal_model] def violations98 (f : Drug98Facts) : Violations98 :=
  let bad := fakeOrSubstandard f
  { fakeSubstandardProduction := f.production.and bad
    fakeSubstandardSale := f.sale.and bad
    fakeSubstandardUse := f.use.and bad
    unapprovedProductionOrImport := f.producesOrImports.and f.noApproval
    unapprovedMaterialsUse := f.usesUnapprovedMaterials }

@[legal_model] def art98Model : LegalModel (Drug98Facts → Violations98) :=
  LegalModel.mk
    { source := art98p1
      methods := [.literal, .systematic]
      supporting := [⟨art98p2, .relatedProvision, "第2款明列假药四项情形。"⟩,
        ⟨art98p3, .relatedProvision, "第3款明列劣药七项情形。"⟩,
        ⟨art98p4, .relatedProvision, "第4款同时禁止未取得药品批准证明文件生产、进口药品及使用未按照规定审评、审批的原料药、包装材料和容器生产药品。"⟩]
      conclusion := "生产、销售、使用假药或劣药的禁止分别按行为与药品定性合取；假药四项、劣药七项分别由逐项事实按析取确定；未取得批准证明文件生产进口与使用未审评审批原料药等另列禁止。"
      scopeNote := "仅核对第98条禁止行为与明列假劣药情形的触发结构，不判断未列明情形或其他责任，不建模刑事责任或罚款。"
      assumptions := ["假药四项、劣药七项按第98条明列范围逐项建模；各情形是否存在由外部核定。"]
      externalFacts := ["行为是否属于生产（含配制）、销售或使用，以及各明列假药、劣药情形是否存在、是否取得批准或使用已审评审批原料药等。"] }
    violations98

/-- 防误报；不作为缺陷入库；待法学复核。
假药四项任一成立即满足假药定性。 -/
theorem fakeDrug_iff (a : FakeDrugFacts) :
    fakeDrugStatus a = .established ↔
      a.compositionMismatch = .established ∨ a.disguisedAsDrug = .established ∨
      a.deteriorated = .established ∨ a.indicationBeyondScope = .established := by
  have hOr : ∀ x y : FactStatus,
      x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y
    cases x <;> cases y <;> decide
  simp only [fakeDrugStatus, hOr]
  grind

/-- 防误报；不作为缺陷入库；待法学复核。
劣药七项任一成立即满足劣药定性。 -/
theorem substandardDrug_iff (b : SubstandardDrugFacts) :
    substandardDrugStatus b = .established ↔
      b.contentNonconforming = .established ∨ b.contaminated = .established ∨
      b.expiryNotStatedOrAltered = .established ∨ b.batchNotStatedOrAltered = .established ∨
      b.expired = .established ∨ b.preservativeOrExcipientAdded = .established ∨
      b.otherBelowStandard = .established := by
  have hOr : ∀ x y : FactStatus,
      x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y
    cases x <;> cases y <;> decide
  simp only [substandardDrugStatus, hOr]
  grind

/-- 防误报；不作为缺陷入库；待法学复核。
假药或劣药任一成立即满足药品定性，与生产、销售、使用行为分别合取。 -/
theorem violations98_production_iff (f : Drug98Facts) :
    (violations98 f).fakeSubstandardProduction = .established ↔
      f.production = .established ∧
        (fakeDrugStatus f.fake = .established ∨
          substandardDrugStatus f.substandard = .established) := by
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b
    cases a <;> cases b <;> decide
  simp [violations98, fakeOrSubstandard, hOr, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
未取得批准证明文件的禁止须同时具备生产或进口行为与未取得批准事实。 -/
theorem violations98_unapproved_iff (f : Drug98Facts) :
    (violations98 f).unapprovedProductionOrImport = .established ↔
      f.producesOrImports = .established ∧ f.noApproval = .established := by
  simp [violations98, FactStatus.and_eq_established_iff]

/-- 第100条第1款抽查检验的程序义务：按照规定抽样、不得收费、应当购买样品，
所需费用按国务院规定列支。 -/
@[legal_model] structure SamplingDuty where
  lawfulSampling : FactStatus
  noFee : FactStatus
  boughtSample : FactStatus
  costsAllocated : FactStatus

@[legal_model] def samplingDuty (s : SamplingDuty) : FactStatus :=
  FactStatus.all [s.lawfulSampling, s.noFee, s.boughtSample, s.costsAllocated]

@[legal_model] def art100Model : LegalModel (SamplingDuty → FactStatus) :=
  LegalModel.mk
    { source := art100p1
      methods := [.literal, .systematic]
      supporting := [⟨art100p1, .relatedProvision, "第1款同时规定抽查检验应按规定抽样、不得收费、应当购买样品及费用按照国务院规定列支。"⟩,
        ⟨art100p2, .relatedProvision, "第2款规定查封扣押与七日、十五日行政处理期限；本模型仅核对第1款抽查检验程序义务。"⟩]
      conclusion := "抽查检验应当按照规定抽样、不得收取任何费用、抽样应当购买样品，所需费用按照国务院规定列支；四项同时满足才算符合第100条第1款程序。"
      scopeNote := "仅核对抽查检验依法抽样、收费、购样及费用列支义务，不判断抽查检验启动条件、第2款查封扣押或检验结果实体结论。"
      externalFacts := ["抽查检验是否按照规定抽样、是否收费、是否实际购买样品以及所需费用是否按照国务院规定列支。"] }
    samplingDuty

/-- 防误报；不作为缺陷入库；待法学复核。
抽查检验程序合规须同时满足按规定抽样、不收费、购买样品及费用依国务院规定列支。 -/
theorem samplingDuty_iff (s : SamplingDuty) :
    samplingDuty s = .established ↔
      s.lawfulSampling = .established ∧ s.noFee = .established ∧
      s.boughtSample = .established ∧ s.costsAllocated = .established := by
  simp [samplingDuty, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
三项费用事实全部肯定但抽样不合规时程序义务被否定；抽样待定时程序义务未定。 -/
theorem samplingDuty_lawful_sampling_counterexamples :
    samplingDuty ⟨.negated, .established, .established, .established⟩ = .negated ∧
    samplingDuty ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-- 第121条处罚决定的事实。inspectionRequired 表示依法需要质量检验；
inspectionPerformed 表示实际已作出质量检验；inspectionConclusionAvailable
表示已有药品检验机构的质量检验结论，与是否实际检验分列。 -/
@[legal_model] structure Decision121 where
  fakeOrSubstandard : FactStatus
  penaltyDecision : FactStatus
  inspectionRequired : FactStatus
  inspectionPerformed : FactStatus
  inspectionConclusionAvailable : FactStatus
  statedConclusion : FactStatus

@[legal_model] def duty121 (d : Decision121) : FactStatus :=
  d.fakeOrSubstandard.and d.penaltyDecision

@[legal_model] def stated121 (d : Decision121) : FactStatus :=
  (duty121 d).and d.statedConclusion

/-- 全称义务下，处罚决定应载明结论但质量检验结论不可得的状态。 -/
@[legal_model] def blocked121 (d : Decision121) : FactStatus :=
  (duty121 d).and (d.inspectionConclusionAvailable.not)

@[legal_model] def art121Model :
    LegalModel (Decision121 → FactStatus × FactStatus × FactStatus) :=
  LegalModel.mk
    { source := art121
      methods := [.literal, .systematic]
      supporting := [⟨art98p1, .relatedProvision, "第98条禁止生产、销售、使用假药、劣药，构成假劣药处罚决定的上位禁止规范。"⟩,
        ⟨art100p1, .relatedProvision, "第100条第1款规定药品质量抽查检验，作为质量检验结论的程序背景。"⟩]
      conclusion := "第121条就假药、劣药的处罚决定设定载明药品检验机构质量检验结论的义务；条文未明定仅适用于依法需要检验的案件。"
      scopeNote := "仅核对第121条义务触发、载明事实与结论不可得状态的组合；不判断应否作出处罚、检验结论实体正确性或程序合法性。"
      assumptions := ["假药、劣药定性按第98条明列情形由外部核定后作为本模型输入事实。"]
      externalFacts := ["是否属于假药、劣药，是否作出处罚决定，是否依法需要检验、是否实际检验，是否已有质量检验结论以及决定书是否载明。"] }
    (fun d => (duty121 d, stated121 d, blocked121 d))

/-- 防误报；不作为缺陷入库；待法学复核。
第121条全称义务在假劣药处罚决定成立时触发，与是否需要检验分列。 -/
theorem duty121_iff (d : Decision121) :
    duty121 d = .established ↔
      d.fakeOrSubstandard = .established ∧ d.penaltyDecision = .established := by
  simp [duty121, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
处罚决定应载明结论但检验结论不可得时，全称义务下出现无法满足的载明状态。 -/
theorem duty_without_conclusion (d : Decision121)
    (h1 : d.fakeOrSubstandard = .established)
    (h2 : d.penaltyDecision = .established)
    (h3 : d.inspectionConclusionAvailable = .negated) :
    duty121 d = .established ∧ blocked121 d = .established := by
  constructor
  · simp [duty121, FactStatus.and, h1, h2]
  · simp [blocked121, duty121, FactStatus.not, FactStatus.and, h1, h2, h3]

/-- 限缩候选解释：仅在依法需要并已实际作出质量检验时触发载明义务。
作为候选比较计算，不单独作为现行规则。 -/
@[legal_auxiliary "候选限缩解释的比较计算，不进入现行规则集"]
def narrowDuty121 (d : Decision121) : FactStatus :=
  ((duty121 d).and d.inspectionRequired).and d.inspectionPerformed

/-- 防误报；不作为缺陷入库；待法学复核。
限缩候选解释须同时满足处罚决定触发、依法需要检验且实际作出检验。 -/
theorem narrowDuty121_iff (d : Decision121) :
    narrowDuty121 d = .established ↔
      d.fakeOrSubstandard = .established ∧ d.penaltyDecision = .established ∧
      d.inspectionRequired = .established ∧ d.inspectionPerformed = .established := by
  simp only [narrowDuty121, duty121, FactStatus.and_eq_established_iff]
  constructor
  · intro h
    rcases h with ⟨⟨⟨a, b⟩, c⟩, d⟩
    exact ⟨a, b, c, d⟩
  · intro h
    rcases h with ⟨a, b, c, d⟩
    exact ⟨⟨⟨a, b⟩, c⟩, d⟩

@[legal_auxiliary "合成比较用例：无需检验即可认定假劣药且无质量检验结论"]
def noInspectionCase : Decision121 :=
  { fakeOrSubstandard := .established, penaltyDecision := .established,
    inspectionRequired := .negated, inspectionPerformed := .negated,
    inspectionConclusionAvailable := .negated, statedConclusion := .negated }

@[legal_auxiliary "合成比较用例：依法需要检验但尚未实际检验"]
def requiredNotPerformedCase : Decision121 :=
  { fakeOrSubstandard := .established, penaltyDecision := .established,
    inspectionRequired := .established, inspectionPerformed := .negated,
    inspectionConclusionAvailable := .negated, statedConclusion := .negated }

@[legal_auxiliary "候选解释合成作用域，不进入现行规则集"]
def noInspectionDomain (d : Decision121) : Prop :=
  d.fakeOrSubstandard = .established ∧ d.penaltyDecision = .established ∧
    d.inspectionRequired = .negated ∧ d.inspectionPerformed = .negated ∧
    d.inspectionConclusionAvailable = .negated ∧ d.statedConclusion = .negated

@[legal_model] def universalCandidate : Interpretation.Candidate Decision121 where
  id := "drug-inspection-art121-universal"
  provisionId := "cn_04_007:2019-08-26:121.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国药品管理法》第121条"
             scopeNote := "按“对假药、劣药的处罚决定”全称理解，不区分是否经过质量检验；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun d => duty121 d = .established

@[legal_model] def narrowCandidate : Interpretation.Candidate Decision121 where
  id := "drug-inspection-art121-inspection-required-only"
  provisionId := "cn_04_007:2019-08-26:121.1"
  methods := [.systematic, .purposive]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "第121条限缩为依法需要检验情形的假设"
             scopeNote := "假设无需质量检验即可认定的假劣药案件不触发载明义务；条文未设该例外，仅作候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun d => narrowDuty121 d = .established

@[legal_model] def art121Interpretations (_ : Decision121) :
    List (Interpretation.Candidate Decision121) :=
  [universalCandidate, narrowCandidate]

@[legal_model] def art121InterpretationModel :
    LegalModel (Decision121 → List (Interpretation.Candidate Decision121)) :=
  LegalModel.mk
    { source := art121
      methods := [.literal, .systematic]
      supporting := [⟨art98p2, .relatedProvision, "第98条第2款明列假药四项，其中适应症或功能主治超出规定范围等可依标签、说明书等核查；作为无需质量检验即可认定的背景。"⟩]
      conclusion := "第121条对无需检验即可认定假劣药的案件是否仍触发结论载明义务，存在全称适用与限缩适用两项并列候选解释，均待法学复核。"
      scopeNote := "两项候选均为未核验解释，均不进入现行规则集；本模型不选择任一作为现行结论，不认定规范空白或缺陷。"
      externalFacts := ["具体案件是否属于假药、劣药，是否依法需要质量检验以及是否已有检验结论。"] }
    art121Interpretations

/-- 防误报；不作为缺陷入库；待法学复核。
在无需检验且无质量检验结论的合成情形上，全称与限缩候选解释结论相反；
两项候选均未核验，不进入现行规则集。 -/
theorem art121Candidates_disagree_and_pending :
    art121InterpretationModel.expected noInspectionCase =
      [universalCandidate, narrowCandidate] ∧
    Interpretation.DisagreeOn noInspectionDomain
      universalCandidate.holds narrowCandidate.holds ∧
    universalCandidate.isCurrent = false ∧ narrowCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨noInspectionCase, by simp [noInspectionDomain, noInspectionCase], Or.inl ⟨?_, ?_⟩⟩
  · change duty121 noInspectionCase = .established
    decide
  · intro h
    change narrowDuty121 noInspectionCase = .established at h
    exact absurd h (by decide)

/-- 防误报；不作为缺陷入库；待法学复核。
依法需要检验但尚未实际检验时，全称候选义务成立而限缩候选义务不成立；
不得以已有检验结论的可得性替代实际检验事实。 -/
theorem art121Candidates_required_not_performed :
    universalCandidate.holds requiredNotPerformedCase ∧
    ¬ narrowCandidate.holds requiredNotPerformedCase := by
  constructor
  · change duty121 requiredNotPerformedCase = .established
    decide
  · intro h
    change narrowDuty121 requiredNotPerformedCase = .established at h
    exact absurd h (by decide)

/-! ## 逐条原文—规则机器核验投影（第98、100、121条） -/

/-- 第98、100、121条各款分句的规范核验标识。 -/
@[legal_model, legal_non_action] inductive InspectionClause where
  | art98Para1BanFakeSubstandard
  | art98Para2FakeStem
  | art98Para3SubstandardStem
  | art98Para4UnapprovedProdImport
  | art98Para4UnapprovedMaterials
  | art100Para1RandomInspection
  | art100Para1SamplingNoFeeBuy
  | art100Para1CostAllocation
  | art100Para2Seizure
  | art100Para2DecisionDeadlines
  | art121Para1StateConclusion
  deriving DecidableEq, Repr

@[legal_model] def art98Para1ClauseModel : LegalModel (List InspectionClause) :=
  art98p1.literalModel
    "第98条第1款禁止生产（包括配制）、销售、使用假药、劣药。"
    "仅核对第98条第1款全文。"
    [.art98Para1BanFakeSubstandard]
@[legal_model] def art98Para1ClauseMap : LegalModel.EnumerationMapping art98Para1ClauseModel :=
  art98Para1ClauseModel.mapSingleExplicit "禁止生产（包括配制，下同）、销售、使用假药、劣药" [.art98Para1BanFakeSubstandard]
@[norm_projection] def art98Para1Projection : LegalModel.EnumerationProjection art98Para1ClauseModel :=
  art98Para1ClauseMap.statement .prohibition "任何单位或个人"
    (decode := art98Para1ClauseMap.decodeExact
      "禁止生产、销售、使用假药、劣药"
      "禁止生产（包括配制，下同）、销售、使用假药、劣药")

@[legal_model] def art98Para2StemModel : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 98 "2"
    "有下列情形之一的，为假药：").literalModel
    "第98条第2款界定假药四项法定情形。"
    "仅核对第98条第2款统领句，四项具体情形由 fakeDrugItemMapping 完整映射。"
    [.art98Para2FakeStem]
@[legal_model] def art98Para2StemMap : LegalModel.EnumerationMapping art98Para2StemModel :=
  art98Para2StemModel.mapSingleExplicit "有下列情形之一的，为假药" [.art98Para2FakeStem]
@[norm_projection] def art98Para2Projection : LegalModel.EnumerationProjection art98Para2StemModel :=
  art98Para2StemMap.statement .composition "药品"
    (decode := art98Para2StemMap.decodeExact
      "有下列情形之一的，为假药：（一）药品所含成份与国家药品标准规定的成份不符；（二）以非药品冒充药品或者以他种药品冒充此种药品；（三）变质的药品；（四）药品所标明的适应症或者功能主治超出规定范围。"
      "有下列情形之一的，为假药")

@[legal_model] def art98Para3StemModel : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 98 "3"
    "有下列情形之一的，为劣药：").literalModel
    "第98条第3款界定劣药七项法定情形。"
    "仅核对第98条第3款统领句，七项具体情形由 substandardDrugItemMapping 完整映射。"
    [.art98Para3SubstandardStem]
@[legal_model] def art98Para3StemMap : LegalModel.EnumerationMapping art98Para3StemModel :=
  art98Para3StemModel.mapSingleExplicit "有下列情形之一的，为劣药" [.art98Para3SubstandardStem]
@[norm_projection] def art98Para3Projection : LegalModel.EnumerationProjection art98Para3StemModel :=
  art98Para3StemMap.statement .composition "药品"
    (decode := art98Para3StemMap.decodeExact
      "有下列情形之一的，为劣药：（一）药品成份的含量不符合国家药品标准；（二）被污染的药品；（三）未标明或者更改有效期的药品；（四）未注明或者更改产品批号的药品；（五）超过有效期的药品；（六）擅自添加防腐剂、辅料的药品；（七）其他不符合药品标准的药品。"
      "有下列情形之一的，为劣药")

@[legal_model] def art98Para4Rec1Model : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 98 "4"
    "禁止未取得药品批准证明文件生产、进口药品；").literalModel
    "禁止未取得药品批准证明文件生产、进口药品。"
    "仅核对第98条第4款第1句。"
    [.art98Para4UnapprovedProdImport]
@[legal_model] def art98Para4Rec1Map : LegalModel.EnumerationMapping art98Para4Rec1Model :=
  art98Para4Rec1Model.mapSingleExplicit "禁止未取得药品批准证明文件生产、进口药品" [.art98Para4UnapprovedProdImport]
@[norm_projection] def art98Para4Rec1Projection : LegalModel.EnumerationProjection art98Para4Rec1Model :=
  art98Para4Rec1Map.statement .prohibition "任何单位或个人"

@[legal_model] def art98Para4Rec2Model : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 98 "4"
    "禁止使用未按照规定审评、审批的原料药、包装材料和容器生产药品。").literalModel
    "禁止使用未按照规定审评、审批的原料药、包装材料和容器生产药品。"
    "仅核对第98条第4款第2句。"
    [.art98Para4UnapprovedMaterials]
@[legal_model] def art98Para4Rec2Map : LegalModel.EnumerationMapping art98Para4Rec2Model :=
  art98Para4Rec2Model.mapSingleExplicit "禁止使用未按照规定审评、审批的原料药、包装材料和容器生产药品" [.art98Para4UnapprovedMaterials]
@[norm_projection] def art98Para4Rec2Projection : LegalModel.EnumerationProjection art98Para4Rec2Model :=
  art98Para4Rec2Map.statement .prohibition "任何单位或个人"

@[legal_model] def art100Para1Rec1Model : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 100 "1"
    "药品监督管理部门根据监督管理的需要，可以对药品质量进行抽查检验。").literalModel
    "药品监督管理部门可根据监督管理需要对药品质量进行抽查检验。"
    "仅核对第100条第1款第1句。"
    [.art100Para1RandomInspection]
@[legal_model] def art100Para1Rec1Map : LegalModel.EnumerationMapping art100Para1Rec1Model :=
  art100Para1Rec1Model.mapSingleExplicit "药品监督管理部门根据监督管理的需要，可以对药品质量进行抽查检验" [.art100Para1RandomInspection]
@[norm_projection] def art100Para1Rec1Projection : LegalModel.EnumerationProjection art100Para1Rec1Model :=
  art100Para1Rec1Map.statement .authority "药品监督管理部门"
    (decode := art100Para1Rec1Map.decodeExact
      "对药品质量进行抽查检验"
      "药品监督管理部门根据监督管理的需要，可以对药品质量进行抽查检验")
    (prerequisites := ["根据监督管理的需要"])

@[legal_model] def art100Para1Rec2Model : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 100 "1"
    "抽查检验应当按照规定抽样，并不得收取任何费用；抽样应当购买样品。").literalModel
    "抽查检验应当按照规定抽样，不得收取任何费用，抽样应当购买样品。"
    "仅核对第100条第1款第2句。"
    [.art100Para1SamplingNoFeeBuy]
@[legal_model] def art100Para1Rec2Map : LegalModel.EnumerationMapping art100Para1Rec2Model :=
  art100Para1Rec2Model.mapSingleExplicit "抽查检验应当按照规定抽样，并不得收取任何费用；抽样应当购买样品" [.art100Para1SamplingNoFeeBuy]
@[norm_projection] def art100Para1Rec2Projection : LegalModel.EnumerationProjection art100Para1Rec2Model :=
  art100Para1Rec2Map.statement .procedure "药品监督管理部门"
    (decode := art100Para1Rec2Map.decodeExact
      "按照规定抽样，不得收取任何费用；抽样应当购买样品"
      "抽查检验应当按照规定抽样，并不得收取任何费用；抽样应当购买样品")

@[legal_model] def art100Para1CostModel : LegalModel (List InspectionClause) :=
  art100p1.literalModel
    "抽查检验所需费用按照国务院规定列支。"
    "补齐第100条第1款末句全文映射（上游规范抽取未覆盖该句）。"
    [.art100Para1CostAllocation]
@[legal_model] def art100Para1CostMap : LegalModel.EnumerationMapping art100Para1CostModel :=
  art100Para1CostModel.mapSingleExplicit "所需费用按照国务院规定列支" [.art100Para1CostAllocation]

@[legal_model] def art100Para2Rec1Model : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 100 "2"
    "对有证据证明可能危害人体健康的药品及其有关材料，药品监督管理部门可以查封、扣押，").literalModel
    "对有证据证明可能危害人体健康的药品及其有关材料，药品监督管理部门可以查封、扣押。"
    "仅核对第100条第2款前段。"
    [.art100Para2Seizure]
@[legal_model] def art100Para2Rec1Map : LegalModel.EnumerationMapping art100Para2Rec1Model :=
  art100Para2Rec1Model.mapSingleExplicit "对有证据证明可能危害人体健康的药品及其有关材料，药品监督管理部门可以查封、扣押" [.art100Para2Seizure]
@[norm_projection] def art100Para2Rec1Projection : LegalModel.EnumerationProjection art100Para2Rec1Model :=
  art100Para2Rec1Map.statement .authority "药品监督管理部门"
    (decode := art100Para2Rec1Map.decodeExact
      "对有证据证明可能危害人体健康的药品及其有关材料查封、扣押"
      "对有证据证明可能危害人体健康的药品及其有关材料，药品监督管理部门可以查封、扣押")
    (prerequisites := ["有证据证明可能危害人体健康"])

@[legal_model] def art100Para2Rec2Model : LegalModel (List InspectionClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_007", "2019-08-26"⟩ 100 "2"
    "并在七日内作出行政处理决定；药品需要检验的，应当自检验报告书发出之日起十五日内作出行政处理决定。").literalModel
    "查封扣押后应在七日内作出行政处理决定，需要检验的自检验报告书发出之日起十五日内作出。"
    "仅核对第100条第2款后段。"
    [.art100Para2DecisionDeadlines]
@[legal_model] def art100Para2Rec2Map : LegalModel.EnumerationMapping art100Para2Rec2Model :=
  art100Para2Rec2Model.mapSingleExplicit "并在七日内作出行政处理决定；药品需要检验的，应当自检验报告书发出之日起十五日内作出行政处理决定"
  [.art100Para2DecisionDeadlines]
@[norm_projection] def art100Para2Rec2Projection : LegalModel.EnumerationProjection art100Para2Rec2Model :=
  art100Para2Rec2Map.statement .procedure "药品监督管理部门"
    (decode := art100Para2Rec2Map.decodeExact
      "七日内作出行政处理决定；药品需要检验的，自检验报告书发出之日起十五日内作出行政处理决定"
      "并在七日内作出行政处理决定；药品需要检验的，应当自检验报告书发出之日起十五日内作出行政处理决定")
    (proceduralTiming := some "七日内；十五日内")

@[legal_model] def art121ClauseModel : LegalModel (List InspectionClause) :=
  art121.literalModel
    "对假药、劣药的处罚决定应当依法载明药品检验机构的质量检验结论。"
    "仅核对第121条全文。"
    [.art121Para1StateConclusion]
@[legal_model] def art121ClauseMap : LegalModel.EnumerationMapping art121ClauseModel :=
  art121ClauseModel.mapSingleExplicit "对假药、劣药的处罚决定，应当依法载明药品检验机构的质量检验结论" [.art121Para1StateConclusion]
@[norm_projection] def art121Projection : LegalModel.EnumerationProjection art121ClauseModel :=
  art121ClauseMap.statement .duty "作出处罚决定的机关"
    (decode := art121ClauseMap.decodeExact
      "对假药、劣药的处罚决定应当依法载明药品检验机构的质量检验结论"
      "对假药、劣药的处罚决定，应当依法载明药品检验机构的质量检验结论")
    (prerequisites := ["对假药、劣药作出处罚决定"])

end CnLaw.Semantics.DrugAdministrationInspection
