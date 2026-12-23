import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国民事诉讼法》第一编总则第一章：任务、适用范围和基本原则（第1—17条）

- 官方法源：《中华人民共和国民事诉讼法》（2023年9月1日第十四届全国人民代表大会常务委员会第五次会议修正，
  2024年1月1日起施行；全国目录编号 `cn_09_003`，固定镜像 `lexifina/china-law@8cfb75cfc5/法律/民事诉讼法`）。
- 覆盖范围：第一章任务、适用范围和基本原则全部 17 条（第1—17条），并提供本专题共用的三值 `FactStatus` 逻辑展开引理与无节假日纯公历辅助函数。
- 建模原则：
  1. 全部外部事实均采用三值 `FactStatus`（`.established` / `.negated` / `.undetermined`），绝不将未查明事实静默折叠为否定；
  2. 每条实质规则均提供覆盖全部输入与全部输出分量的全称 `= .established ↔ ...` 与 `= .negated ↔ ...`（或全状态）定理，锁定三态未决保留；
  3. 仅依赖 `CnLaw.Kernel` 纯内核组件，全量公理依赖严格限于标准逻辑公理集合。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod

/-! ## 共用三值逻辑与精确公历辅助定义（纯数学/技术工具） -/

/-- 三值事实强克林合取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林合取否定的纯逻辑展开引理"]
theorem factAnd_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林析取成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林析取成立的纯逻辑展开引理"]
theorem factOr_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林析取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林析取否定的纯逻辑展开引理"]
theorem factOr_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值事实强克林否定成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林否定成立的纯逻辑展开引理"]
theorem factNot_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 三值事实强克林否定为否的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实强克林否定为否的纯逻辑展开引理"]
theorem factNot_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-- 三值事实列表合取成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表合取成立的纯逻辑展开引理"]
theorem factAll_eq_established_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .established ↔ ∀ x ∈ xs, x = .established
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, List.mem_cons,
      forall_eq_or_imp]
    rw [factAll_eq_established_iff xs]

/-- 三值事实列表合取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表合取否定的纯逻辑展开引理"]
theorem factAll_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, factAnd_eq_negated_iff, List.mem_cons, exists_eq_or_imp]
    rw [factAll_eq_negated_iff xs]

/-- 三值事实列表强克林析取（空列表返回 `.negated`）。 -/
@[legal_auxiliary "三值事实列表强克林析取函数"]
def factAny : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (factAny xs)

/-- 三值事实列表析取成立的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表析取成立的纯逻辑展开引理"]
theorem factAny_eq_established_iff : ∀ (xs : List FactStatus),
    factAny xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [factAny]
  | x :: xs => by
    simp only [factAny, factOr_eq_established_iff, List.mem_cons, exists_eq_or_imp]
    rw [factAny_eq_established_iff xs]

/-- 三值事实列表析取否定的纯逻辑展开引理。 -/
@[legal_auxiliary "三值事实列表析取否定的纯逻辑展开引理"]
theorem factAny_eq_negated_iff : ∀ (xs : List FactStatus),
    factAny xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [factAny]
  | x :: xs => by
    simp only [factAny, factOr_eq_negated_iff, List.mem_cons, forall_eq_or_imp]
    rw [factAny_eq_negated_iff xs]

/-- 纯自然日工作日历基线（不触发节假日顺延，用于精确公历到期日对照）。 -/
@[legal_auxiliary "无节假日纯公历到期日核验日历基线"]
def calendarOnlySchedule : DaySchedule := fun _ => .workday

/-- 两个公历日期的有效性校验与序数先后比较（`a ≤ b`）。 -/
@[legal_auxiliary "公历日期有效性校验与序数先后比较"]
def ymdLe? (a b : Ymd) : Option Bool :=
  if a.valid && b.valid then some (decide (a.toOrdinal ≤ b.toOrdinal)) else none

/-- 将可选布尔值转换为三值 `FactStatus`（`none` 保持 `.undetermined`）。 -/
@[legal_auxiliary "可选布尔值转三值 FactStatus（none 保留未决）"]
def optBoolToFact : Option Bool → FactStatus
  | none => .undetermined
  | some true => .established
  | some false => .negated

/-- 按 `Option Nat` 核验计入数量不超过上限（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "可选自然数上限三值核验（none 保留未决）"]
def withinMaxOpt (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if n ≤ limit then .established else .negated

/-- 按 `Option Nat` 核验计入数量不少于下限（`none` 保留 `.undetermined`）。 -/
@[legal_auxiliary "可选自然数下限三值核验（none 保留未决）"]
def atLeastMinOpt (minVal : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if minVal ≤ n then .established else .negated

/-- `withinMaxOpt` 成立的充要条件。 -/
@[legal_auxiliary "withinMaxOpt 成立充要条件"]
theorem withinMaxOpt_eq_established_iff (limit : Nat) (x : Option Nat) :
    withinMaxOpt limit x = .established ↔ ∃ n, x = some n ∧ n ≤ limit := by
  cases x with
  | none => simp [withinMaxOpt]
  | some n =>
    by_cases h : n ≤ limit <;> simp [withinMaxOpt, h]

/-- `withinMaxOpt` 否定的充要条件。 -/
@[legal_auxiliary "withinMaxOpt 否定充要条件"]
theorem withinMaxOpt_eq_negated_iff (limit : Nat) (x : Option Nat) :
    withinMaxOpt limit x = .negated ↔ ∃ n, x = some n ∧ limit < n := by
  cases x with
  | none => simp [withinMaxOpt]
  | some n =>
    by_cases h : n ≤ limit
    · have h' : ¬ limit < n := Nat.not_lt.mpr h
      simp [withinMaxOpt, h, h']
    · have h' : limit < n := Nat.lt_of_not_ge h
      simp [withinMaxOpt, h, h']

/-- `atLeastMinOpt` 成立的充要条件。 -/
@[legal_auxiliary "atLeastMinOpt 成立充要条件"]
theorem atLeastMinOpt_eq_established_iff (minVal : Nat) (x : Option Nat) :
    atLeastMinOpt minVal x = .established ↔ ∃ n, x = some n ∧ minVal ≤ n := by
  cases x with
  | none => simp [atLeastMinOpt]
  | some n =>
    by_cases h : minVal ≤ n <;> simp [atLeastMinOpt, h]

/-- `atLeastMinOpt` 否定的充要条件。 -/
@[legal_auxiliary "atLeastMinOpt 否定充要条件"]
theorem atLeastMinOpt_eq_negated_iff (minVal : Nat) (x : Option Nat) :
    atLeastMinOpt minVal x = .negated ↔ ∃ n, x = some n ∧ n < minVal := by
  cases x with
  | none => simp [atLeastMinOpt]
  | some n =>
    by_cases h : minVal ≤ n
    · have h' : ¬ n < minVal := Nat.not_lt.mpr h
      simp [atLeastMinOpt, h, h']
    · have h' : n < minVal := Nat.lt_of_not_ge h
      simp [atLeastMinOpt, h, h']

/-! ## 第1条：制定依据 -/

/-- 第1条核验输入：宪法依据与结合我国民事审判工作经验及实际情况两项要素。 -/
@[legal_model] structure Art1Facts where
  basedOnConstitution : FactStatus
  reflectsDomesticCivilTrialExperienceAndReality : FactStatus

/-- 第1条：民事诉讼法以宪法为根据，结合我国民事审判工作的经验和实际情况制定。 -/
@[legal_model] def art1Model : LegalModel (Art1Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 1, "1"⟩,
      "中华人民共和国民事诉讼法以宪法为根据，结合我国民事审判工作的经验和实际情况制定。"⟩)
    "民事诉讼法规则及其配套解释须同时契合以宪法为根据、结合我国民事审判工作经验与实际情况两项制定基准。"
    "仅刻画第1条立法依据双要件合取结构，不替代合宪性审查或规范性文件备案审查决定。"
    (fun f => f.basedOnConstitution.and f.reflectsDomesticCivilTrialExperienceAndReality)
    (externalFacts := ["待核规则是否以宪法为根据并结合我国民事审判工作经验与实际情况。"])

/-- 第1条全称充要定理：同时锁定成立、否定与未决保留边界。 -/
theorem art1_enacting_basis_iff (f : Art1Facts) :
    (art1Model.expected f = .established ↔
      f.basedOnConstitution = .established ∧
      f.reflectsDomesticCivilTrialExperienceAndReality = .established) ∧
    (art1Model.expected f = .negated ↔
      f.basedOnConstitution = .negated ∨
      f.reflectsDomesticCivilTrialExperienceAndReality = .negated) := by
  simp only [art1Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第2条：民事诉讼法的任务 -/

/-- 第2条明列的民事诉讼法核心任务要素。 -/
@[legal_model, legal_non_action] inductive Art2Task where
  | protectLitigationRights
  | ascertainFactsAndApplyLawTimely
  | confirmCivilRelationsAndSanctionViolations
  | protectLawfulRightsAndEducateCitizens
  | maintainOrderAndSafeguardConstruction
  deriving DecidableEq, Repr

/-- 第2条法定任务明列清单。 -/
@[legal_model] def art2Tasks : LegalModel (List Art2Task) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 2, "1"⟩,
      "中华人民共和国民事诉讼法的任务，是保护当事人行使诉讼权利，保证人民法院查明事实，分清是非，正确适用法律，及时审理民事案件，确认民事权利义务关系，制裁民事违法行为，保护当事人的合法权益，教育公民自觉遵守法律，维护社会秩序、经济秩序，保障社会主义建设事业顺利进行。"⟩)
    "第2条系统界定保护诉讼权利、查明事实正确适用法律及时审理、确认民事权利义务并制裁违法、保护合法权益并教育公民守法、维护社会经济秩序并保障建设五组法定任务。"
    "仅刻画第2条法定任务对齐核验，不替代具体个案程序裁判结果。"
    [.protectLitigationRights, .ascertainFactsAndApplyLawTimely,
      .confirmCivilRelationsAndSanctionViolations, .protectLawfulRightsAndEducateCitizens,
      .maintainOrderAndSafeguardConstruction]

/-- 第2条任务原文词项映射。 -/
@[legal_model] def art2TasksMapping : LegalModel.EnumerationMapping art2Tasks :=
  art2Tasks.mapAtoms [
    ("保护当事人行使诉讼权利", .protectLitigationRights),
    ("保证人民法院查明事实，分清是非，正确适用法律，及时审理民事案件", .ascertainFactsAndApplyLawTimely),
    ("确认民事权利义务关系，制裁民事违法行为", .confirmCivilRelationsAndSanctionViolations),
    ("保护当事人的合法权益，教育公民自觉遵守法律", .protectLawfulRightsAndEducateCitizens),
    ("维护社会秩序、经济秩序，保障社会主义建设事业顺利进行", .maintainOrderAndSafeguardConstruction)
  ]

/-- 第2条核验输入：各项法定任务的对齐事实状态。 -/
@[legal_model] structure Art2Facts where
  taskAligned : Art2Task → FactStatus

/-- 第2条：检验民事审判机制是否全面契合全部五组法定任务。 -/
@[legal_model] def art2Model : LegalModel (Art2Facts → FactStatus) :=
  art2Tasks.withExpected (fun f => FactStatus.all (art2Tasks.expected.map f.taskAligned))
    (conclusion := "全部五组法定任务均经核定契合时整体成立，任一组否定即整体否定，其余保留未决。")

/-- 第2条全称充要定理：精确展开五组任务的成立与否定边界。 -/
theorem art2_statutory_tasks_iff (f : Art2Facts) :
    (art2Model.expected f = .established ↔ ∀ t : Art2Task, f.taskAligned t = .established) ∧
    (art2Model.expected f = .negated ↔ ∃ t : Art2Task, f.taskAligned t = .negated) := by
  constructor
  · simp only [art2Model, LegalModel.withExpected, art2Tasks, LegalModel.literal,
      factAll_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h t
      cases t <;> exact h _ ⟨_, by simp, rfl⟩
    · intro h x ⟨t, _, hx⟩
      rw [← hx]
      exact h t
  · simp only [art2Model, LegalModel.withExpected, art2Tasks, LegalModel.literal,
      factAll_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨t, _, rfl⟩, ht⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨f.taskAligned t, ⟨t, by cases t <;> simp, rfl⟩, ht⟩

/-! ## 第3条：受案范围（民事主体与财产/人身关系） -/

/-- 第3条明列的三类平等民事主体。 -/
@[legal_model, legal_non_action] inductive Art3SubjectType where
  | citizen
  | legalPerson
  | otherOrganization
  deriving DecidableEq, Repr

/-- 第3条明列的两类民事法律关系。 -/
@[legal_model, legal_non_action] inductive Art3RelationType where
  | propertyRelation
  | personalRelation
  deriving DecidableEq, Repr

/-- 第3条主体类型明列清单。 -/
@[legal_model] def art3Subjects : LegalModel (List Art3SubjectType) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 3, "1"⟩,
      "人民法院受理公民之间、法人之间、其他组织之间以及他们相互之间因财产关系和人身关系提起的民事诉讼，适用本法的规定。"⟩)
    "第3条明确民事诉讼主体涵盖公民、法人、其他组织及其相互之间。"
    "仅界定第3条主体类别清单，具体诉讼权利能力另依第51条与实体法核定。"
    [.citizen, .legalPerson, .otherOrganization]

/-- 第3条主体类型原文词项映射。 -/
@[legal_model] def art3SubjectsMapping : LegalModel.EnumerationMapping art3Subjects :=
  art3Subjects.mapAtoms [
    ("公民", .citizen),
    ("法人", .legalPerson),
    ("其他组织", .otherOrganization)
  ]

/-- 第3条民事关系类型明列清单。 -/
@[legal_model] def art3Relations : LegalModel (List Art3RelationType) :=
  art3Subjects.withExpected [.propertyRelation, .personalRelation]
    (conclusion := "第3条限定民事诉讼的争议对象为财产关系或人身关系。")

/-- 第3条民事关系原文词项映射。 -/
@[legal_model] def art3RelationsMapping : LegalModel.EnumerationMapping art3Relations :=
  art3Relations.mapAtoms [
    ("财产关系", .propertyRelation),
    ("人身关系", .personalRelation)
  ]

/-- 第3条核验输入：双方是否属平等民事主体以及争议是否属财产或人身关系。 -/
@[legal_model] structure Art3Facts where
  betweenEqualCivilSubjects : FactStatus
  isPropertyRelation : FactStatus
  isPersonalRelation : FactStatus

/-- 第3条：符合平等民事主体且因财产关系或人身关系提起民事诉讼时，适用本法。 -/
@[legal_model] def art3Model : LegalModel (Art3Facts → FactStatus) :=
  art3Subjects.withExpected
    (fun f => f.betweenEqualCivilSubjects.and (f.isPropertyRelation.or f.isPersonalRelation))
    (conclusion := "双方属公民、法人、其他组织及其相互之间且争议属于财产关系或人身关系的民事诉讼适用本法。")

/-- 第3条全称充要定理：锁定主体合取与财产/人身关系析取的成立与否定边界。 -/
theorem art3_scope_of_application_iff (f : Art3Facts) :
    (art3Model.expected f = .established ↔
      f.betweenEqualCivilSubjects = .established ∧
      (f.isPropertyRelation = .established ∨ f.isPersonalRelation = .established)) ∧
    (art3Model.expected f = .negated ↔
      f.betweenEqualCivilSubjects = .negated ∨
      (f.isPropertyRelation = .negated ∧ f.isPersonalRelation = .negated)) := by
  simp only [art3Model, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-! ## 第4条：空间效力（属地适用原则） -/

/-- 第4条核验输入：民事诉讼是否在中华人民共和国领域内进行。 -/
@[legal_model] structure Art4Facts where
  conductedWithinPRCTerritory : FactStatus

/-- 第4条：凡在中华人民共和国领域内进行民事诉讼，必须遵守本法。 -/
@[legal_model] def art4Model : LegalModel (Art4Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 4, "1"⟩, "凡在中华人民共和国领域内进行民事诉讼，必须遵守本法。"⟩)
    "凡在中华人民共和国领域内进行的民事诉讼，均受本法属地约束。"
    "仅判定属地适用触发状态；涉外特别程序另有规定的依第四编优先适用。"
    (fun f => f.conductedWithinPRCTerritory)
    (externalFacts := ["该民事诉讼活动是否在中华人民共和国领域内进行。"])

/-- 第4条全称充要定理。 -/
theorem art4_territorial_scope_iff (f : Art4Facts) :
    (art4Model.expected f = .established ↔ f.conductedWithinPRCTerritory = .established) ∧
    (art4Model.expected f = .negated ↔ f.conductedWithinPRCTerritory = .negated) := by
  simp [art4Model, LegalModel.literal]

/-! ## 第5条：同等原则与对等原则 -/

/-- 第5条第1款明列的四类涉外诉讼主体。 -/
@[legal_model, legal_non_action] inductive Art5ForeignSubject where
  | foreignNational
  | statelessPerson
  | foreignEnterprise
  | foreignOrganization
  deriving DecidableEq, Repr

/-- 第5条涉外主体清单。 -/
@[legal_model] def art5ForeignSubjects : LegalModel (List Art5ForeignSubject) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 5, "1"⟩,
      "外国人、无国籍人、外国企业和组织在人民法院起诉、应诉，同中华人民共和国公民、法人和其他组织有同等的诉讼权利义务。"⟩)
    "第5条第1款赋予外国人、无国籍人、外国企业和组织在人民法院起诉、应诉时同等的诉讼权利义务。"
    "仅刻画涉外同等原则与对等限制的切换结构，具体外国法院限制事实由外部核定。"
    [.foreignNational, .statelessPerson, .foreignEnterprise, .foreignOrganization]

/-- 第5条涉外主体原文词项映射。 -/
@[legal_model] def art5ForeignSubjectsMapping :
    LegalModel.EnumerationMapping art5ForeignSubjects :=
  art5ForeignSubjects.mapAtoms [
    ("外国人", .foreignNational),
    ("无国籍人", .statelessPerson),
    ("外国企业", .foreignEnterprise),
    ("组织", .foreignOrganization)
  ]

/-- 第5条核验输入：涉外主体在华起诉/应诉状态及该国法院是否限制中国当事人诉讼权利。 -/
@[legal_model] structure Art5Facts where
  isForeignLitigantInPRCCourt : FactStatus
  foreignCourtRestrictsPRCLitigants : FactStatus

/-- 第5条双轨输出：一般同等权利义务适用状态、对等原则限制适用状态。 -/
@[legal_model] structure Art5Result where
  equalTreatmentApplies : FactStatus
  reciprocityRestrictionApplies : FactStatus
  deriving DecidableEq, Repr

/-- 第5条：同时刻画第1款同等原则（未被该国限制时）与第2款对等原则（该国法院限制中国主体权利时）。 -/
@[legal_model] def art5Model : LegalModel (Art5Facts → Art5Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 5, "2"⟩,
      "外国法院对中华人民共和国公民、法人和其他组织的民事诉讼权利加以限制的，中华人民共和国人民法院对该国公民、企业和组织的民事诉讼权利，实行对等原则。"⟩)
    "涉外当事人在华起诉应诉原则上享有同等诉讼权利义务；若其所属国法院对中国主体诉讼权利加以限制，则转入对等原则轨道。"
    "第1款涵盖无国籍人，第2款仅针对存在外国法院限制的“该国公民、企业和组织”；二者互斥但保留未决状态。"
    (fun f =>
      { equalTreatmentApplies :=
          f.isForeignLitigantInPRCCourt.and f.foreignCourtRestrictsPRCLitigants.not
        reciprocityRestrictionApplies :=
          f.isForeignLitigantInPRCCourt.and f.foreignCourtRestrictsPRCLitigants })
    (supporting := [.related art5ForeignSubjects.reading.source "第5条第1款同等诉讼权利义务一般规则"])
    (externalFacts := ["当事人是否属涉外主体且在华起诉/应诉、该外国法院是否对我国当事人诉讼权利加以限制。"])

/-- 第5条全称双轨充要定理：锁定同等与对等两个输出分量的成立与否定条件。 -/
theorem art5_equal_and_reciprocity_iff (f : Art5Facts) :
    ((art5Model.expected f).equalTreatmentApplies = .established ↔
      f.isForeignLitigantInPRCCourt = .established ∧
      f.foreignCourtRestrictsPRCLitigants = .negated) ∧
    ((art5Model.expected f).equalTreatmentApplies = .negated ↔
      f.isForeignLitigantInPRCCourt = .negated ∨
      f.foreignCourtRestrictsPRCLitigants = .established) ∧
    ((art5Model.expected f).reciprocityRestrictionApplies = .established ↔
      f.isForeignLitigantInPRCCourt = .established ∧
      f.foreignCourtRestrictsPRCLitigants = .established) ∧
    ((art5Model.expected f).reciprocityRestrictionApplies = .negated ↔
      f.isForeignLitigantInPRCCourt = .negated ∨
      f.foreignCourtRestrictsPRCLitigants = .negated) := by
  simp only [art5Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第6条：独立审判原则 -/

/-- 第6条第2款明列的三类不得干涉审判的外部主体。 -/
@[legal_model, legal_non_action] inductive Art6ProhibitedInterferer where
  | administrativeOrgan
  | socialOrganization
  | individual
  deriving DecidableEq, Repr

/-- 第6条禁止干涉主体清单。 -/
@[legal_model] def art6ProhibitedInterferers : LegalModel (List Art6ProhibitedInterferer) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 6, "2"⟩,
      "人民法院依照法律规定对民事案件独立进行审判，不受行政机关、社会团体和个人的干涉。"⟩)
    "第6条第2款明确民事审判不受行政机关、社会团体和个人三类主体干涉。"
    "仅刻画第6条司法权归属与独立审判免受干涉要件。"
    [.administrativeOrgan, .socialOrganization, .individual]

/-- 第6条禁止干涉主体原文词项映射。 -/
@[legal_model] def art6ProhibitedInterferersMapping :
    LegalModel.EnumerationMapping art6ProhibitedInterferers :=
  art6ProhibitedInterferers.mapAtoms [
    ("行政机关", .administrativeOrgan),
    ("社会团体", .socialOrganization),
    ("个人", .individual)
  ]

/-- 第6条禁止干涉主体中的法定机关与社会团体组织类别关联。 -/
@[legal_model, legal_organization_use] def art6ProhibitedInterferersRefs :
    OrganizationReferences art6ProhibitedInterferersMapping :=
  art6ProhibitedInterferersMapping.orgRefs fun
    | .administrativeOrgan =>
        some (.organizationType CnLaw.Semantics.OrganizationAuthority.stateAdministrativeType)
    | .socialOrganization =>
        some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | .individual => none

/-- 第6条核验输入：审判权由人民法院行使、依法审判且未受三类主体干涉。 -/
@[legal_model] structure Art6Facts where
  exercisedByPeoplesCourt : FactStatus
  triedAccordingToLaw : FactStatus
  interferedBy : Art6ProhibitedInterferer → FactStatus

/-- 第6条：民事审判权专属人民法院并依法独立行使，不受行政机关、社会团体和个人干涉。 -/
@[legal_model] def art6Model : LegalModel (Art6Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 6, "1"⟩, "民事案件的审判权由人民法院行使。"⟩)
    "民事案件审判合法性要求由人民法院行使审判权、依照法律规定审判，且未受行政机关、社会团体或个人任何一方干涉。"
    "三类干涉只要任一存在即破坏独立审判合规性；未查明时保持未决。"
    (fun f =>
      f.exercisedByPeoplesCourt.and
        (f.triedAccordingToLaw.and
          (FactStatus.all (art6ProhibitedInterferers.expected.map (fun s => (f.interferedBy s).not)))))
    (supporting := [.related art6ProhibitedInterferers.reading.source "第6条第2款独立审判不受三类干涉"])
    (externalFacts := ["审判主体是否为人民法院、是否依法审判及是否存在行政机关/社会团体/个人干涉。"])

/-- 第6条全称充要定理。 -/
theorem art6_independent_adjudication_iff (f : Art6Facts) :
    (art6Model.expected f = .established ↔
      f.exercisedByPeoplesCourt = .established ∧
      f.triedAccordingToLaw = .established ∧
      ∀ s : Art6ProhibitedInterferer, f.interferedBy s = .negated) ∧
    (art6Model.expected f = .negated ↔
      f.exercisedByPeoplesCourt = .negated ∨
      f.triedAccordingToLaw = .negated ∨
      ∃ s : Art6ProhibitedInterferer, f.interferedBy s = .established) := by
  constructor
  · simp only [art6Model, LegalModel.literal, art6ProhibitedInterferers,
      FactStatus.and_eq_established_iff, factAll_eq_established_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun s => ?_⟩
      have hs := h3 _ ⟨s, by cases s <;> simp, rfl⟩
      exact (factNot_eq_established_iff _).mp hs
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      exact (factNot_eq_established_iff _).mpr (h3 s)
  · simp only [art6Model, LegalModel.literal, art6ProhibitedInterferers,
      factAnd_eq_negated_iff, factAll_eq_negated_iff, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h2 | ⟨_, ⟨s, _, rfl⟩, hs⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨s, (factNot_eq_negated_iff _).mp hs⟩)
    · rintro (h1 | h2 | ⟨s, hs⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨(f.interferedBy s).not, ⟨s, by cases s <;> simp, rfl⟩,
          (factNot_eq_negated_iff _).mpr hs⟩)

/-! ## 第7条：以事实为根据、以法律为准绳原则 -/

/-- 第7条核验输入。 -/
@[legal_model] structure Art7Facts where
  groundedInFacts : FactStatus
  governedByLaw : FactStatus

/-- 第7条：人民法院审理民事案件，必须以事实为根据，以法律为准绳。 -/
@[legal_model] def art7Model : LegalModel (Art7Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 7, "1"⟩, "人民法院审理民事案件，必须以事实为根据，以法律为准绳。"⟩)
    "民事审判合法性同时要求裁判结论以查明的事实为根据且以法律为准绳。"
    "仅刻画第7条双基准合取要件，不替代具体证据采信与法律适用推理。"
    (fun f => f.groundedInFacts.and f.governedByLaw)
    (externalFacts := ["裁判是否以查明事实为根据且以现行有效法律为准绳。"])

/-- 第7条全称充要定理。 -/
theorem art7_facts_and_law_iff (f : Art7Facts) :
    (art7Model.expected f = .established ↔
      f.groundedInFacts = .established ∧ f.governedByLaw = .established) ∧
    (art7Model.expected f = .negated ↔
      f.groundedInFacts = .negated ∨ f.governedByLaw = .negated) := by
  simp only [art7Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第8条：当事人诉讼权利平等与适用法律一律平等 -/

/-- 第8条核验输入。 -/
@[legal_model] structure Art8Facts where
  equalLitigationRightsGuaranteed : FactStatus
  convenientExerciseFacilitated : FactStatus
  equalApplicationOfLawObserved : FactStatus

/-- 第8条：保障和便利当事人行使平等诉讼权利，并对当事人在适用法律上一律平等。 -/
@[legal_model] def art8Model : LegalModel (Art8Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 8, "1"⟩,
      "民事诉讼当事人有平等的诉讼权利。人民法院审理民事案件，应当保障和便利当事人行使诉讼权利，对当事人在适用法律上一律平等。"⟩)
    "法院审理民事案件须同时满足保障平等诉讼权利、便利行使权利、适用法律一律平等三项义务。"
    "三项义务任一违反即构成第8条违背；未查明时保留未决。"
    (fun f =>
      f.equalLitigationRightsGuaranteed.and
        (f.convenientExerciseFacilitated.and f.equalApplicationOfLawObserved))
    (externalFacts := ["是否保障平等诉讼权利、便利行使权利以及在适用法律上对各方一视同仁。"])

/-- 第8条全称充要定理。 -/
theorem art8_equality_principle_iff (f : Art8Facts) :
    (art8Model.expected f = .established ↔
      f.equalLitigationRightsGuaranteed = .established ∧
      f.convenientExerciseFacilitated = .established ∧
      f.equalApplicationOfLawObserved = .established) ∧
    (art8Model.expected f = .negated ↔
      f.equalLitigationRightsGuaranteed = .negated ∨
      f.convenientExerciseFacilitated = .negated ∨
      f.equalApplicationOfLawObserved = .negated) := by
  simp only [art8Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第9条：自愿合法调解与调解不成及时判决 -/

/-- 第9条核验输入。 -/
@[legal_model] structure Art9Facts where
  partiesVoluntary : FactStatus
  contentLawful : FactStatus
  mediationSucceeded : FactStatus

/-- 第9条双轨输出：允许依自愿合法原则调解状态、应当及时判决触发状态。 -/
@[legal_model] structure Art9Result where
  mediationPermitted : FactStatus
  timelyJudgmentRequired : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：根据自愿和合法原则进行调解；调解不成的，应当及时判决。 -/
@[legal_model] def art9Model : LegalModel (Art9Facts → Art9Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 9, "1"⟩,
      "人民法院审理民事案件，应当根据自愿和合法的原则进行调解；调解不成的，应当及时判决。"⟩)
    "民事调解须同时满足自愿与合法两项前提；凡调解不成（含因不自愿、不合法或未达成合意而未成），均触发法院及时判决义务。"
    "具体调解书制作与反悔规则另见第八章第96—102条。"
    (fun f =>
      { mediationPermitted := f.partiesVoluntary.and f.contentLawful
        timelyJudgmentRequired := f.mediationSucceeded.not })
    (externalFacts := ["各方是否自愿调解、方案是否合法及调解是否达成。"])

/-- 第9条全称双轨充要定理。 -/
theorem art9_mediation_and_judgment_iff (f : Art9Facts) :
    ((art9Model.expected f).mediationPermitted = .established ↔
      f.partiesVoluntary = .established ∧ f.contentLawful = .established) ∧
    ((art9Model.expected f).mediationPermitted = .negated ↔
      f.partiesVoluntary = .negated ∨ f.contentLawful = .negated) ∧
    ((art9Model.expected f).timelyJudgmentRequired = .established ↔
      f.mediationSucceeded = .negated) ∧
    ((art9Model.expected f).timelyJudgmentRequired = .negated ↔
      f.mediationSucceeded = .established) := by
  simp only [art9Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-! ## 第10条：四项基本审判制度 -/

/-- 第10条明列的四项基本审判制度。 -/
@[legal_model, legal_non_action] inductive Art10TrialSystem where
  | collegialPanel
  | recusal
  | openTrial
  | twoInstanceFinality
  deriving DecidableEq, Repr

/-- 第10条四项基本审判制度明列清单。 -/
@[legal_model] def art10TrialSystems : LegalModel (List Art10TrialSystem) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 10, "1"⟩,
      "人民法院审理民事案件，依照法律规定实行合议、回避、公开审判和两审终审制度。"⟩)
    "第10条确立合议、回避、公开审判和两审终审四项基本审判制度（均依照法律规定及法定例外执行）。"
    "法定例外（如独任审理、法定不公开、一审终审特别程序与小额诉讼）分别由后续专门条款规范。"
    [.collegialPanel, .recusal, .openTrial, .twoInstanceFinality]

/-- 第10条基本审判制度原文词项映射。 -/
@[legal_model] def art10TrialSystemsMapping :
    LegalModel.EnumerationMapping art10TrialSystems :=
  art10TrialSystems.mapAtoms [
    ("合议", .collegialPanel),
    ("回避", .recusal),
    ("公开审判", .openTrial),
    ("两审终审", .twoInstanceFinality)
  ]

/-- 第10条核验输入：四项制度是否依法定规则及法定例外合规落实。 -/
@[legal_model] structure Art10Facts where
  systemObservedAsProvidedByLaw : Art10TrialSystem → FactStatus

/-- 第10条：四项基本审判制度均须依照法律规定得到落实。 -/
@[legal_model] def art10Model : LegalModel (Art10Facts → FactStatus) :=
  art10TrialSystems.withExpected
    (fun f => FactStatus.all (art10TrialSystems.expected.map f.systemObservedAsProvidedByLaw))
    (conclusion := "合议、回避、公开审判、两审终审四项制度均依法定规则落实则合规，任一违法即整体否定。")

/-- 第10条全称充要定理。 -/
theorem art10_basic_trial_systems_iff (f : Art10Facts) :
    (art10Model.expected f = .established ↔
      ∀ s : Art10TrialSystem, f.systemObservedAsProvidedByLaw s = .established) ∧
    (art10Model.expected f = .negated ↔
      ∃ s : Art10TrialSystem, f.systemObservedAsProvidedByLaw s = .negated) := by
  constructor
  · simp only [art10Model, LegalModel.withExpected, art10TrialSystems, LegalModel.literal,
      factAll_eq_established_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h s
      cases s <;> exact h _ ⟨_, by simp, rfl⟩
    · intro h x ⟨s, _, hx⟩
      rw [← hx]
      exact h s
  · simp only [art10Model, LegalModel.withExpected, art10TrialSystems, LegalModel.literal,
      factAll_eq_negated_iff, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨s, _, rfl⟩, hs⟩
      exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨f.systemObservedAsProvidedByLaw s, ⟨s, by cases s <;> simp, rfl⟩, hs⟩

/-! ## 第11条：民族语言文字诉讼权与翻译保障 -/

/-- 第11条核验输入。 -/
@[legal_model] structure Art11Facts where
  isPRCCitizenOfAnyEthnicity : FactStatus
  isEthnicCompactArea : FactStatus
  isMultiEthnicArea : FactStatus
  participantNotProficientInLocalCommonLang : FactStatus

/-- 第11条三款联动输出：使用本民族语言文字权、法院使用当地通用民族语言文字义务、提供翻译义务。 -/
@[legal_model] structure Art11Result where
  nativeLanguageLitigationRight : FactStatus
  courtMustUseLocalCommonLanguage : FactStatus
  courtMustProvideTranslation : FactStatus
  deriving DecidableEq, Repr

/-- 第11条：第1款民族语言文字权利、第2款聚居/多民族地区法院使用当地通用语义务、第3款翻译保障义务。 -/
@[legal_model] def art11Model : LegalModel (Art11Facts → Art11Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 11, "1"⟩, "各民族公民都有用本民族语言、文字进行民事诉讼的权利。"⟩)
    "各民族公民享有本民族语言文字诉讼权；少数民族聚居或多民族共同居住地区法院须用当地通用语审理发书；对不通晓当地通用语的诉讼参与人法院须提供翻译。"
    "三个输出分量相互独立，仅由各自法定前提触发。"
    (fun f =>
      { nativeLanguageLitigationRight := f.isPRCCitizenOfAnyEthnicity
        courtMustUseLocalCommonLanguage := f.isEthnicCompactArea.or f.isMultiEthnicArea
        courtMustProvideTranslation := f.participantNotProficientInLocalCommonLang })
    (supporting := [
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 11, "2"⟩,
        "在少数民族聚居或者多民族共同居住的地区，人民法院应当用当地民族通用的语言、文字进行审理和发布法律文书。"⟩)
        "第11条第2款当地通用民族语言文字审理及发书义务",
      .related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 11, "3"⟩,
        "人民法院应当对不通晓当地民族通用的语言、文字的诉讼参与人提供翻译。"⟩)
        "第11条第3款翻译保障义务"
    ])
    (externalFacts := ["主体民族公民身份、案发审理地区是否属少数民族聚居或多民族共同居住地区、诉讼参与人是否通晓当地通用语言文字。"])

/-- 第11条全称三款充要定理。 -/
theorem art11_ethnic_language_rights_iff (f : Art11Facts) :
    ((art11Model.expected f).nativeLanguageLitigationRight = .established ↔
      f.isPRCCitizenOfAnyEthnicity = .established) ∧
    ((art11Model.expected f).nativeLanguageLitigationRight = .negated ↔
      f.isPRCCitizenOfAnyEthnicity = .negated) ∧
    ((art11Model.expected f).courtMustUseLocalCommonLanguage = .established ↔
      f.isEthnicCompactArea = .established ∨ f.isMultiEthnicArea = .established) ∧
    ((art11Model.expected f).courtMustUseLocalCommonLanguage = .negated ↔
      f.isEthnicCompactArea = .negated ∧ f.isMultiEthnicArea = .negated) ∧
    ((art11Model.expected f).courtMustProvideTranslation = .established ↔
      f.participantNotProficientInLocalCommonLang = .established) ∧
    ((art11Model.expected f).courtMustProvideTranslation = .negated ↔
      f.participantNotProficientInLocalCommonLang = .negated) := by
  simp only [art11Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

/-! ## 第12条：辩论原则 -/

/-- 第12条核验输入。 -/
@[legal_model] structure Art12Facts where
  inCivilAdjudication : FactStatus
  isLitigationParty : FactStatus

/-- 第12条：人民法院审理民事案件时，当事人有权进行辩论。 -/
@[legal_model] def art12Model : LegalModel (Art12Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 12, "1"⟩, "人民法院审理民事案件时，当事人有权进行辩论。"⟩)
    "人民法院审理民事案件过程中，民事诉讼当事人依法享有辩论权。"
    "法庭辩论具体顺序另见第144条。"
    (fun f => f.inCivilAdjudication.and f.isLitigationParty)
    (externalFacts := ["案件是否处于人民法院审理阶段、主体是否为本案当事人。"])

/-- 第12条全称充要定理。 -/
theorem art12_debate_right_iff (f : Art12Facts) :
    (art12Model.expected f = .established ↔
      f.inCivilAdjudication = .established ∧ f.isLitigationParty = .established) ∧
    (art12Model.expected f = .negated ↔
      f.inCivilAdjudication = .negated ∨ f.isLitigationParty = .negated) := by
  simp only [art12Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第13条：诚信原则与处分原则 -/

/-- 第13条核验输入。 -/
@[legal_model] structure Art13Facts where
  goodFaithObserved : FactStatus
  disposalWithinStatutoryScope : FactStatus

/-- 第13条双轨输出：诚信原则合规状态、当事人处分权合法有效状态。 -/
@[legal_model] structure Art13Result where
  goodFaithCompliant : FactStatus
  disposalLawful : FactStatus
  deriving DecidableEq, Repr

/-- 第13条：民事诉讼应当遵循诚信原则；当事人有权在法律规定的范围内处分民事权利和诉讼权利。 -/
@[legal_model] def art13Model : LegalModel (Art13Facts → Art13Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 13, "2"⟩,
      "当事人有权在法律规定的范围内处分自己的民事权利和诉讼权利。"⟩)
    "民事诉讼须遵循诚信原则；当事人处分民事权利与诉讼权利须同时处于法律规定范围且不违背诚信原则。"
    "恶意串通或捏造基本事实的强制措施另见第115条。"
    (fun f =>
      { goodFaithCompliant := f.goodFaithObserved
        disposalLawful := f.goodFaithObserved.and f.disposalWithinStatutoryScope })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 13, "1"⟩, "民事诉讼应当遵循诚信原则。"⟩) "第13条第1款诚信原则"])
    (externalFacts := ["诉讼行为是否遵循诚信原则、处分行为是否在法律规定范围内。"])

/-- 第13条全称双轨充要定理。 -/
theorem art13_good_faith_and_disposal_iff (f : Art13Facts) :
    ((art13Model.expected f).goodFaithCompliant = .established ↔
      f.goodFaithObserved = .established) ∧
    ((art13Model.expected f).goodFaithCompliant = .negated ↔
      f.goodFaithObserved = .negated) ∧
    ((art13Model.expected f).disposalLawful = .established ↔
      f.goodFaithObserved = .established ∧ f.disposalWithinStatutoryScope = .established) ∧
    ((art13Model.expected f).disposalLawful = .negated ↔
      f.goodFaithObserved = .negated ∨ f.disposalWithinStatutoryScope = .negated) := by
  simp only [art13Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第14条：人民检察院法律监督权 -/

/-- 第14条核验输入。 -/
@[legal_model] structure Art14Facts where
  isPeoplesProcuratorate : FactStatus
  targetIsCivilLitigation : FactStatus

/-- 第14条：人民检察院有权对民事诉讼实行法律监督。 -/
@[legal_model] def art14Model : LegalModel (Art14Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 14, "1"⟩, "人民检察院有权对民事诉讼实行法律监督。"⟩)
    "人民检察院对民事诉讼依法享有法律监督权。"
    "具体抗诉、检察建议与公益诉讼职权由第58条及第十六章另行规范。"
    (fun f => f.isPeoplesProcuratorate.and f.targetIsCivilLitigation)
    (externalFacts := ["监督主体是否为人民检察院、监督对象是否为民事诉讼活动。"])

/-- 第14条全称充要定理。 -/
theorem art14_procuratorial_supervision_iff (f : Art14Facts) :
    (art14Model.expected f = .established ↔
      f.isPeoplesProcuratorate = .established ∧ f.targetIsCivilLitigation = .established) ∧
    (art14Model.expected f = .negated ↔
      f.isPeoplesProcuratorate = .negated ∨ f.targetIsCivilLitigation = .negated) := by
  simp only [art14Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第15条：支持起诉原则 -/

/-- 第15条明列的三类支持起诉主体。 -/
@[legal_model, legal_non_action] inductive Art15SupporterType where
  | stateOrgan
  | socialOrganization
  | enterpriseOrInstitution
  deriving DecidableEq, Repr

/-- 第15条明列的三类受损民事权益归属。 -/
@[legal_model, legal_non_action] inductive Art15HarmedInterest where
  | stateInterest
  | collectiveInterest
  | individualInterest
  deriving DecidableEq, Repr

/-- 第15条支持起诉主体清单。 -/
@[legal_model] def art15Supporters : LegalModel (List Art15SupporterType) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 15, "1"⟩,
      "机关、社会团体、企业事业单位对损害国家、集体或者个人民事权益的行为，可以支持受损害的单位或者个人向人民法院起诉。"⟩)
    "第15条规定机关、社会团体、企业事业单位可对损害国家、集体或个人民事权益的行为支持受损害方起诉。"
    "支持起诉以受损害单位或个人自行起诉为前提，不取代公益诉讼原告资格（见第58条）。"
    [.stateOrgan, .socialOrganization, .enterpriseOrInstitution]

/-- 第15条支持起诉主体原文词项映射。 -/
@[legal_model] def art15SupportersMapping :
    LegalModel.EnumerationMapping art15Supporters :=
  art15Supporters.mapAtoms [
    ("机关", .stateOrgan),
    ("社会团体", .socialOrganization),
    ("企业事业单位", .enterpriseOrInstitution)
  ]

/-- 第15条支持起诉主体中的社会团体组织类别关联。 -/
@[legal_model, legal_organization_use] def art15SupportersRefs :
    OrganizationReferences art15SupportersMapping :=
  art15SupportersMapping.orgRefs fun
    | .socialOrganization =>
        some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | .stateOrgan | .enterpriseOrInstitution => none

/-- 第15条受损权益类型清单。 -/
@[legal_model] def art15HarmedInterests : LegalModel (List Art15HarmedInterest) :=
  art15Supporters.withExpected [.stateInterest, .collectiveInterest, .individualInterest]
    (conclusion := "第15条涵盖损害国家、集体或者个人民事权益三类情形。")

/-- 第15条受损权益类型原文词项映射。 -/
@[legal_model] def art15HarmedInterestsMapping :
    LegalModel.EnumerationMapping art15HarmedInterests :=
  art15HarmedInterests.mapAtoms [
    ("国家", .stateInterest),
    ("集体", .collectiveInterest),
    ("个人", .individualInterest)
  ]

/-- 第15条核验输入。 -/
@[legal_model] structure Art15Facts where
  supporterQualified : Art15SupporterType → FactStatus
  harmedInterestPresent : Art15HarmedInterest → FactStatus
  victimFilesSuit : FactStatus

/-- 第15条：具备法定支持主体资格、存在损害国家/集体/个人民事权益行为且支持受损害方起诉。 -/
@[legal_model] def art15Model : LegalModel (Art15Facts → FactStatus) :=
  art15Supporters.withExpected
    (fun f =>
      (factAny (art15Supporters.expected.map f.supporterQualified)).and
        ((factAny (art15HarmedInterests.expected.map f.harmedInterestPresent)).and f.victimFilesSuit))
    (conclusion := "须满足属三类支持主体之一、存在三类受损权益之一且支持受损害单位或个人向法院起诉。")

/-- 第15条全称充要定理。 -/
theorem art15_support_to_sue_iff (f : Art15Facts) :
    (art15Model.expected f = .established ↔
      (∃ s : Art15SupporterType, f.supporterQualified s = .established) ∧
      (∃ h : Art15HarmedInterest, f.harmedInterestPresent h = .established) ∧
      f.victimFilesSuit = .established) ∧
    (art15Model.expected f = .negated ↔
      (∀ s : Art15SupporterType, f.supporterQualified s = .negated) ∨
      (∀ h : Art15HarmedInterest, f.harmedInterestPresent h = .negated) ∨
      f.victimFilesSuit = .negated) := by
  constructor
  · simp only [art15Model, LegalModel.withExpected, art15Supporters, art15HarmedInterests,
      LegalModel.literal, FactStatus.and_eq_established_iff, factAny_eq_established_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨_, ⟨s, _, rfl⟩, hs⟩, ⟨_, ⟨h, _, rfl⟩, hh⟩, hv⟩
      exact ⟨⟨s, hs⟩, ⟨h, hh⟩, hv⟩
    · rintro ⟨⟨s, hs⟩, ⟨h, hh⟩, hv⟩
      exact ⟨⟨_, ⟨s, by cases s <;> simp, rfl⟩, hs⟩,
        ⟨_, ⟨h, by cases h <;> simp, rfl⟩, hh⟩, hv⟩
  · simp only [art15Model, LegalModel.withExpected, art15Supporters, art15HarmedInterests,
      LegalModel.literal, factAnd_eq_negated_iff, factAny_eq_negated_iff,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h2 | h3)
      · exact Or.inl (fun s => h1 _ ⟨s, by cases s <;> simp, rfl⟩)
      · exact Or.inr (Or.inl (fun h => h2 _ ⟨h, by cases h <;> simp, rfl⟩))
      · exact Or.inr (Or.inr h3)
    · rintro (h1 | h2 | h3)
      · exact Or.inl (by rintro _ ⟨s, _, rfl⟩; exact h1 s)
      · exact Or.inr (Or.inl (by rintro _ ⟨h, _, rfl⟩; exact h2 h))
      · exact Or.inr (Or.inr h3)

/-! ## 第16条：在线民事诉讼规则及同等效力 -/

/-- 第16条核验输入。 -/
@[legal_model] structure Art16Facts where
  partyConsented : FactStatus
  viaInformationNetworkPlatform : FactStatus

/-- 第16条双轨输出：在线进行许可状态、与线下诉讼同等法律效力状态。 -/
@[legal_model] structure Art16Result where
  onlineLitigationPermitted : FactStatus
  hasEqualLegalEffectWithOffline : FactStatus
  deriving DecidableEq, Repr

/-- 第16条：经当事人同意可通过信息网络平台在线进行；在线进行与线下诉讼具有同等法律效力。 -/
@[legal_model] def art16Model : LegalModel (Art16Facts → Art16Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 16, "1"⟩, "经当事人同意，民事诉讼活动可以通过信息网络平台在线进行。"⟩)
    "在线民事诉讼以当事人同意及通过信息网络平台为前提，合法在线进行的诉讼活动与线下诉讼活动具有同等法律效力。"
    "两项输出均以当事人同意与信息网络平台实施为要件，防止未经同意强行在线化。"
    (fun f =>
      { onlineLitigationPermitted := f.partyConsented
        hasEqualLegalEffectWithOffline := f.partyConsented.and f.viaInformationNetworkPlatform })
    (supporting := [.related (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 16, "2"⟩,
      "民事诉讼活动通过信息网络平台在线进行的，与线下诉讼活动具有同等法律效力。"⟩)
      "第16条第2款在线与线下同等法律效力"])
    (externalFacts := ["当事人是否同意在线进行、诉讼活动是否通过信息网络平台实施。"])

/-- 第16条全称双轨充要定理。 -/
theorem art16_online_litigation_iff (f : Art16Facts) :
    ((art16Model.expected f).onlineLitigationPermitted = .established ↔
      f.partyConsented = .established) ∧
    ((art16Model.expected f).onlineLitigationPermitted = .negated ↔
      f.partyConsented = .negated) ∧
    ((art16Model.expected f).hasEqualLegalEffectWithOffline = .established ↔
      f.partyConsented = .established ∧ f.viaInformationNetworkPlatform = .established) ∧
    ((art16Model.expected f).hasEqualLegalEffectWithOffline = .negated ↔
      f.partyConsented = .negated ∨ f.viaInformationNetworkPlatform = .negated) := by
  simp only [art16Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-! ## 第17条：民族自治地方变通或补充规定的制定与批准备案 -/

/-- 第17条明列的民族自治地方层级类别（自治区 vs 自治州/自治县）。 -/
@[legal_model, legal_non_action] inductive Art17AutonomousTier where
  | autonomousRegion
  | autonomousPrefecture
  | autonomousCounty
  deriving DecidableEq, Repr

/-- 第17条民族自治地方层级清单。 -/
@[legal_model] def art17AutonomousTiers : LegalModel (List Art17AutonomousTier) :=
  LegalModel.literal
    (⟨⟨.registered "cn_09_003", "2024-01-01", .ordinary 17, "1"⟩,
      "民族自治地方的人民代表大会根据宪法和本法的原则，结合当地民族的具体情况，可以制定变通或者补充的规定。自治区的规定，报全国人民代表大会常务委员会批准。自治州、自治县的规定，报省或者自治区的人民代表大会常务委员会批准，并报全国人民代表大会常务委员会备案。"⟩)
    "第17条区分自治区与自治州、自治县两级审批备案路径。"
    "仅刻画民事诉讼法变通或补充规定的实体前提与层级批准备案程序，不替代立法法其他审议程序。"
    [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]

/-- 第17条民族自治地方层级原文词项映射。 -/
@[legal_model] def art17AutonomousTiersMapping :
    LegalModel.EnumerationMapping art17AutonomousTiers :=
  art17AutonomousTiers.mapAtoms [
    ("自治区", .autonomousRegion),
    ("自治州", .autonomousPrefecture),
    ("自治县", .autonomousCounty)
  ]

/-- 第17条核验输入。 -/
@[legal_model] structure Art17Facts where
  tier : Art17AutonomousTier
  enactedByAutonomousPeoplesCongress : FactStatus
  followsConstitutionAndLawPrinciples : FactStatus
  reflectsLocalEthnicConditions : FactStatus
  approvedByNPCSC : FactStatus
  approvedByProvincialOrRegionPCSC : FactStatus
  filedWithNPCSC : FactStatus

/-- 第17条：民族自治地方变通或补充规定的实体条件与分层级批准备案程序合法性判定。 -/
@[legal_model] def art17Model : LegalModel (Art17Facts → FactStatus) :=
  art17AutonomousTiers.withExpected
    (fun f =>
      let substantive :=
        f.enactedByAutonomousPeoplesCongress.and
          (f.followsConstitutionAndLawPrinciples.and f.reflectsLocalEthnicConditions)
      let procedural :=
        match f.tier with
        | .autonomousRegion => f.approvedByNPCSC
        | .autonomousPrefecture | .autonomousCounty =>
            f.approvedByProvincialOrRegionPCSC.and f.filedWithNPCSC
      substantive.and procedural)
    (conclusion := "须同时满足民族自治地方人大依法结合民族情况制定，以及自治区报全国人大常委会批准、自治州/自治县报省或自治区人大常委会批准并报全国人大常委会备案。")

/-- 第17条全称分层级充要定理：分别精确锁定自治区路径与自治州/自治县路径的成立与否定条件。 -/
theorem art17_autonomous_adaptation_iff (f : Art17Facts) :
    (art17Model.expected f = .established ↔
      f.enactedByAutonomousPeoplesCongress = .established ∧
      f.followsConstitutionAndLawPrinciples = .established ∧
      f.reflectsLocalEthnicConditions = .established ∧
      match f.tier with
      | .autonomousRegion => f.approvedByNPCSC = .established
      | .autonomousPrefecture | .autonomousCounty =>
          f.approvedByProvincialOrRegionPCSC = .established ∧ f.filedWithNPCSC = .established) ∧
    (art17Model.expected f = .negated ↔
      f.enactedByAutonomousPeoplesCongress = .negated ∨
      f.followsConstitutionAndLawPrinciples = .negated ∨
      f.reflectsLocalEthnicConditions = .negated ∨
      match f.tier with
      | .autonomousRegion => f.approvedByNPCSC = .negated
      | .autonomousPrefecture | .autonomousCounty =>
          f.approvedByProvincialOrRegionPCSC = .negated ∨ f.filedWithNPCSC = .negated) := by
  cases ht : f.tier <;>
    simp only [art17Model, LegalModel.withExpected, ht,
      FactStatus.and_eq_established_iff, factAnd_eq_negated_iff, and_assoc, or_assoc, and_self]

end CnLaw.Semantics.Procedural.CivilProcedurePart1.GeneralPrinciples
