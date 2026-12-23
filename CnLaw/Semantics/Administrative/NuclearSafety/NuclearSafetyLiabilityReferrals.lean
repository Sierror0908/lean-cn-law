import Init

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.NuclearSafety.NuclearSafetyCore
/-!
# CnLaw.Semantics.NuclearSafetyLiabilityReferrals — 《中华人民共和国核安全法》责任转致与赔偿分配（第 75、76、90、91、92 条）

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`）；逐字引文来源骨架
CnLawNational/N/Administrative/S066/Part002.lean：i_150（第 75 条）、i_151（第 76 条）、
i_165（第 90 条第 1 款）、i_166（第 90 条第 2 款）、i_167（第 90 条第 3 款）、
i_168（第 91 条）、i_169（第 92 条）。本模块 conventions 承
CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean 与 NuclearSafetyPenalties.lean：`import Init`、
中文逐字引文、外部认定 Bool 事实参数、iff 全称定理、`decide` 具体算例与 `demoOutput`。

分类总声明（本模块收口范围）：
- 第 75 条：转致（程序性指引，无量化）——对直接负责的主管人员和其他直接责任人员依法给予处分；
- 第 76 条：治安转致——构成违反治安管理行为的，由公安机关依法给予治安管理处罚；
- 第 90 条第 1–2 款：责任分配与追偿（民事分配规则）——营运单位赔偿责任、供应商不负赔偿、
  营运单位承担赔偿后的约定追偿；
- 第 90 条第 3 款：`constructiveLeave`（立法有意留白）——财务保证义务存在，但数额与方式
  无量化边界，仅作义务存在标注，不建模为谓词，不得升级认定为立法缺陷；
- 第 91 条：刑事转致——构成犯罪的，依法追究刑事责任；
- 第 92 条：范围衔接——军工、军事核安全另行规定的适用范围衔接条款，非责任条款。

与第 77–89 条罚款表的关系：本模块不主张与第 77–89 条罚款表的叠加关系。行政处罚
（第 77–89 条罚款）与处分（第 75 条）、治安管理处罚（第 76 条）、刑事责任（第 91 条）
可否并处，原文未明言，本模块不臆断。

建模边界：各外部认定要件（是否属列举情形、是否构成治安管理行为、是否构成犯罪、
除外情形是否成立等）均为 Bool 外部认定字段，由有权机关或外部事实认定，本模块只刻画
条文的合取／析取结构与转致要件的不可缺性，不判定外部要件本身。
-/

namespace CnLaw.Semantics.NuclearSafetyLiabilityReferrals

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel

/-! ## 第 75 条 — 转致处分（程序性指引，无量化） -/

/-- 第 75 条逐字文本（骨架 i_150，标题行）：
「违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分：」

诚信约束：骨架 Norm 只有此标题行，六项列举情形的逐字文本不在本仓库骨架 Norm 数据内
（骨架 s_75 枚举计数为 [1,1]–[1,6]，但条文文本未入库）。本模块不枚举、不臆断六项内容，
不声称为骨架分类核验；`hasEnumeratedCircumstance` 为外部认定：是否属第 75 条列举情形之一，
`isDirectlyResponsiblePerson` 为外部认定单 Bool：是否属直接负责的主管人员和其他直接责任人员。
本模块只刻画「有情形之一 ∧ 人员适格 → 处分对象成立」的标题结构。
与 `NuclearSafetyCore` 中第 75 条第（三）项／第 77 条第（五）项「未征求意见」的
窄口径单项触发谓词（`art75Item3Triggered`／`art77Item5Triggered`，并集
`art75Art77ListedItemTriggered`）并存：这些触发谓词不蕴含人员适格，
本标题结构也不断言任一单项情形，二者互不取代、互不蕴含。 -/
@[legal_auxiliary "外部事实输入记录：列举情形与责任人员适格的事实认定"]
structure Art75Facts where
  hasEnumeratedCircumstance : Bool
  isDirectlyResponsiblePerson : Bool
  deriving Repr, DecidableEq

/-- 第 75 条处分对象成立：有列举情形之一且人员适格（仅标题结构，不枚举六项）。 -/
@[legal_model]
def disciplinarySanctionApplies (f : Art75Facts) : Bool :=
  f.hasEnumeratedCircumstance && f.isDirectlyResponsiblePerson

/-- 第 75 条处分对象成立当且仅当有列举情形之一且人员适格。 -/
theorem art75_disciplinary_iff (f : Art75Facts) :
    disciplinarySanctionApplies f = true ↔
      f.hasEnumeratedCircumstance = true ∧ f.isDirectlyResponsiblePerson = true := by
  simp [disciplinarySanctionApplies]

/-- 边界算例：有情形且人员适格则成立；缺任一要件则不成立。 -/
theorem art75_boundary_concrete :
    disciplinarySanctionApplies ⟨true, true⟩ = true ∧
    disciplinarySanctionApplies ⟨true, false⟩ = false ∧
    disciplinarySanctionApplies ⟨false, true⟩ = false ∧
    disciplinarySanctionApplies ⟨false, false⟩ = false := by
  decide

/-! ## 第 76 条 — 治安管理处罚转致 -/

/-- 第 76 条逐字文本（骨架 i_151）：
「违反本法规定，危害核设施、核材料安全，或者编造、散布核安全虚假信息，构成违反治安管理
行为的，由公安机关依法给予治安管理处罚。」
三要件合取：触发（危害核设施核材料安全或编造散布虚假信息）∧ 构成违反治安管理行为
（`constitutesSecurityViolation` 为外部认定）。引文首「违反本法规定」为本条全部
要件的共同前提，折叠入触发字段的外部认定而不另设字段重复计入（与第 91 条显式
`violatesThisLaw` 字段的写法差异仅在明示程度，不在要件范围）。 -/
@[legal_auxiliary "外部事实输入记录：危害/虚假信息触发与治安违法构成的事实认定"]
structure Art76Facts where
  harmNuclearSafety : Bool
  fabricatesFalseInfo : Bool
  constitutesSecurityViolation : Bool
  deriving Repr, DecidableEq

/-- 第 76 条治安管理处罚成立：触发成立且构成违反治安管理行为。 -/
@[legal_model]
def publicSecurityPunishmentApplies (f : Art76Facts) : Bool :=
  (f.harmNuclearSafety || f.fabricatesFalseInfo) && f.constitutesSecurityViolation

/-- 治安管理处罚成立当且仅当触发成立（两支取一）且构成治安管理行为。 -/
theorem art76_public_security_iff (f : Art76Facts) :
    publicSecurityPunishmentApplies f = true ↔
      (f.harmNuclearSafety = true ∨ f.fabricatesFalseInfo = true) ∧
      f.constitutesSecurityViolation = true := by
  simp [publicSecurityPunishmentApplies]

/-- 危害支成立：仅危害触发且构成成立 → 治安管理处罚成立。 -/
theorem art76_harm_branch_applies (f : Art76Facts)
    (h1 : f.harmNuclearSafety = true) (h2 : f.constitutesSecurityViolation = true) :
    publicSecurityPunishmentApplies f = true := by
  simp [publicSecurityPunishmentApplies, h1, h2]

/-- 散布虚假信息支成立：仅编造散布虚假信息触发且构成成立 → 治安管理处罚成立。 -/
theorem art76_false_info_branch_applies (f : Art76Facts)
    (h1 : f.fabricatesFalseInfo = true) (h2 : f.constitutesSecurityViolation = true) :
    publicSecurityPunishmentApplies f = true := by
  simp [publicSecurityPunishmentApplies, h1, h2]

/-- 转致要件不可缺：触发成立但不构成治安管理行为 → 治安管理处罚不成立。 -/
theorem art76_trigger_without_violation_not_applies (f : Art76Facts)
    (h1 : f.harmNuclearSafety = true ∨ f.fabricatesFalseInfo = true)
    (h2 : f.constitutesSecurityViolation = false) :
    publicSecurityPunishmentApplies f = false := by
  cases h1 with
  | inl h => simp [publicSecurityPunishmentApplies, h, h2]
  | inr h => simp [publicSecurityPunishmentApplies, h, h2]

/-- 无触发 → 治安管理处罚不成立（即使构成要件字段为真）。 -/
theorem art76_no_trigger_not_applies (f : Art76Facts)
    (h1 : f.harmNuclearSafety = false) (h2 : f.fabricatesFalseInfo = false) :
    publicSecurityPunishmentApplies f = false := by
  simp [publicSecurityPunishmentApplies, h1, h2]

/-- 边界算例：危害支、虚假信息支、仅触发不构成、无触发四象限。 -/
theorem art76_boundary_concrete :
    publicSecurityPunishmentApplies ⟨true, false, true⟩ = true ∧
    publicSecurityPunishmentApplies ⟨false, true, true⟩ = true ∧
    publicSecurityPunishmentApplies ⟨true, true, false⟩ = false ∧
    publicSecurityPunishmentApplies ⟨false, false, true⟩ = false := by
  decide

/-! ## 第 90 条第 1 款 — 核设施营运单位赔偿责任 -/

/-- 第 90 条第 1 款逐字文本（骨架 i_165）：
「因核事故造成他人人身伤亡、财产损失或者环境损害的，核设施营运单位应当按照国家核损害
责任制度承担赔偿责任，但能够证明损害是因战争、武装冲突、暴乱等情形造成的除外。」
「等」字使除外情形列举非封闭：`warExceptionProven` 为涵盖「等」的外部认定 Bool，
是否属战争、武装冲突、暴乱等情形并能证明，由外部认定，本模块不封闭枚举。 -/
@[legal_auxiliary "外部事实输入记录：核事故因果、损害类型与战争等除外的事实认定"]
structure Art90Para1Facts where
  causedByNuclearAccident : Bool
  personalInjury : Bool
  propertyLoss : Bool
  environmentalDamage : Bool
  warExceptionProven : Bool
  deriving Repr, DecidableEq

/-- 营运单位赔偿责任：核事故因果 ∧ 损害类型之一 ∧ 除外未成立。 -/
@[legal_model]
def operatorCompensationLiable (f : Art90Para1Facts) : Bool :=
  f.causedByNuclearAccident &&
    (f.personalInjury || f.propertyLoss || f.environmentalDamage) &&
    !f.warExceptionProven

/-- 赔偿责任成立当且仅当核事故因果成立、损害类型至少一项成立且除外未成立。 -/
theorem art90para1_liable_iff (f : Art90Para1Facts) :
    operatorCompensationLiable f = true ↔
      f.causedByNuclearAccident = true ∧
      (f.personalInjury = true ∨ f.propertyLoss = true ∨ f.environmentalDamage = true) ∧
      f.warExceptionProven = false := by
  simp [operatorCompensationLiable, and_assoc, or_assoc]

/-- 除外成立则不负赔偿责任（本条意义上；不言及行政责任或刑事责任，本模块不判定）。 -/
theorem art90para1_war_exception_not_liable (f : Art90Para1Facts)
    (h : f.warExceptionProven = true) :
    operatorCompensationLiable f = false := by
  simp [operatorCompensationLiable, h]

/-- 无核事故因果则不负赔偿责任。 -/
theorem art90para1_no_causation_not_liable (f : Art90Para1Facts)
    (h : f.causedByNuclearAccident = false) :
    operatorCompensationLiable f = false := by
  simp [operatorCompensationLiable, h]

/-- 损害类型三项全假则不负赔偿责任。 -/
theorem art90para1_no_damage_type_not_liable (f : Art90Para1Facts)
    (h1 : f.personalInjury = false) (h2 : f.propertyLoss = false)
    (h3 : f.environmentalDamage = false) :
    operatorCompensationLiable f = false := by
  simp [operatorCompensationLiable, h1, h2, h3]

/-- 边界算例：无除外加人身伤亡成立、仅财产损失成立、除外成立不成立、
无核事故因果不成立、损害类型三项全假不成立（环境损害支一并钉定）。 -/
theorem art90para1_boundary_concrete :
    operatorCompensationLiable ⟨true, true, false, false, false⟩ = true ∧
    operatorCompensationLiable ⟨true, false, true, false, false⟩ = true ∧
    operatorCompensationLiable ⟨true, false, false, true, false⟩ = true ∧
    operatorCompensationLiable ⟨true, true, true, true, true⟩ = false ∧
    operatorCompensationLiable ⟨false, true, true, true, false⟩ = false ∧
    operatorCompensationLiable ⟨true, false, false, false, false⟩ = false := by
  decide

/-! ## 第 90 条第 2 款 — 供应商不负赔偿与营运单位追偿 -/

/- 第 90 条第 2 款逐字文本（骨架 i_166）：
「为核设施营运单位提供设备、工程以及服务等的单位不承担核损害赔偿责任。核设施营运单位
与其有约定的，在承担赔偿责任后，可以按照约定追偿。」
骨架 i_166 将本款拆为两个 Norm 条目（供货单位免责、营运单位追偿），此处按「款」合并引用。 -/

/-- 核损害赔偿责任主体的角色（第 90 条第 1、2 款）：营运单位、为其提供设备、工程以及服务
等的单位（供应商）、其他主体。角色归属为外部认定事实。 -/
@[legal_model, legal_non_action]
inductive DamageLiabilityRole where
  | operator
  | supplier
  | other
  deriving Repr, DecidableEq

/-- 第 90 条第 1、2 款的共同事实参数：责任主体角色、核事故因果、损害类型之一（人身伤亡、
财产损失或者环境损害）、除外情形是否成立。 -/
@[legal_auxiliary "外部事实输入记录：主体角色、因果、损害与除外的事实认定"]
structure DamageLiabilityFacts where
  role : DamageLiabilityRole
  causedByNuclearAccident : Bool
  damageType : Bool
  warExceptionProven : Bool
  deriving Repr, DecidableEq

/-- 第 90 条第 1 款营运单位责任要件（损害类型已折叠为单一 `damageType` 字段）。 -/
@[legal_model]
def operatorLiable (f : DamageLiabilityFacts) : Bool :=
  f.causedByNuclearAccident && f.damageType && !f.warExceptionProven

/-- 第 90 条第 1、2 款在责任主体维度上的结论分类，**不把「条文未表态」塌缩为「不承担」**：
- `liable`：营运单位角色且第 1 款要件齐备，应承担赔偿责任；
- `notLiable`：营运单位角色但第 1 款要件不齐备，本条下不承担赔偿责任；
- `exempt`：供应商角色，第 2 款明文「不承担核损害赔偿责任」；
- `notAddressed`：其他主体，第 90 条未直接表态。本模块不替立法者作「不承担」结论，
  channeling（营运单位集中责任）读法与一般侵权法读法并列留待法学复核。 -/
@[legal_auxiliary "结果分级枚举：承载/本条下不承担/明文免责/条文未表态；取值由第90条的来源绑定模型给出，枚举本身不含独立判断"]
inductive DamageLiabilityOutcome where
  | liable
  | notLiable
  | exempt
  | notAddressed
  deriving Repr, DecidableEq

/-- 第 90 条第 1、2 款的主体分支映射：其他主体返回 `notAddressed`（范围外另列），
不再与供应商的明文免责混为同一个 `false`；角色归属一律由外部认定。 -/
@[legal_model]
def nuclearDamageLiabilityOutcome (f : DamageLiabilityFacts) : DamageLiabilityOutcome :=
  match f.role with
  | .operator => if operatorLiable f then .liable else .notLiable
  | .supplier => .exempt
  | .other => .notAddressed

/-- 营运单位追偿可得：有约定 ∧ 已在承担赔偿责任后。 -/
@[legal_model]
def operatorRecourseAvailable (hasRecourseAgreement operatorPaidCompensation : Bool) : Bool :=
  hasRecourseAgreement && operatorPaidCompensation

/-- 第 90 条第 2 款：供应商角色明文不承担核损害赔偿责任——无论核事故因果、损害类型与
除外情形如何，结论恒为 `exempt`（与「其他主体未表态」分开）。 -/
theorem art90para2_supplier_exempt (f : DamageLiabilityFacts)
    (h : f.role = DamageLiabilityRole.supplier) :
    nuclearDamageLiabilityOutcome f = DamageLiabilityOutcome.exempt := by
  unfold nuclearDamageLiabilityOutcome
  rw [h]

/-- 第 90 条第 1 款在**责任主体角色**维度的充要刻画：角色为营运单位时，承担赔偿
当且仅当第 1 款要件齐备。 -/
theorem art90para1_operator_outcome_iff (f : DamageLiabilityFacts)
    (h : f.role = DamageLiabilityRole.operator) :
    nuclearDamageLiabilityOutcome f = DamageLiabilityOutcome.liable ↔
      operatorLiable f = true := by
  unfold nuclearDamageLiabilityOutcome
  rw [h]
  by_cases hl : operatorLiable f = true <;> simp [hl]

/-- 第 90 条第 1 款：营运单位角色承担的充要条件（核事故因果成立、损害类型成立且除外
情形成立时除外）。与 `art90para1_liable_iff` 的关系：后者按损害类型三项分别建模
（人身伤亡／财产损失／环境损害），本定理把三类折叠为单一 `damageType` 字段并引入
角色维度，两者是同一规则的不同读法，本模块不另证等价性。 -/
theorem art90para1_operator_role_liable_iff (f : DamageLiabilityFacts)
    (h : f.role = DamageLiabilityRole.operator) :
    nuclearDamageLiabilityOutcome f = DamageLiabilityOutcome.liable ↔
      f.causedByNuclearAccident = true ∧ f.damageType = true ∧
        f.warExceptionProven = false := by
  rw [art90para1_operator_outcome_iff f h]
  simp [operatorLiable, and_assoc]

/-- 第 90 条第 1 款：营运单位角色但要件不齐备时，本条下为 `notLiable`（与供应商的
明文 `exempt` 及其他主体的 `notAddressed` 区分）。 -/
theorem art90para1_operator_not_liable_iff (f : DamageLiabilityFacts)
    (h : f.role = DamageLiabilityRole.operator) :
    nuclearDamageLiabilityOutcome f = DamageLiabilityOutcome.notLiable ↔
      operatorLiable f = false := by
  unfold nuclearDamageLiabilityOutcome
  rw [h]
  by_cases hl : operatorLiable f = true <;> simp [hl]

/-- 第 90 条对营运单位、供应商之外的其他主体未直接表态：结论为 `notAddressed`
（范围外另列），既非 `exempt` 也非 `notLiable`。 -/
theorem art90para_other_not_addressed (f : DamageLiabilityFacts)
    (h : f.role = DamageLiabilityRole.other) :
    nuclearDamageLiabilityOutcome f = DamageLiabilityOutcome.notAddressed := by
  unfold nuclearDamageLiabilityOutcome
  rw [h]

/-- 追偿可得当且仅当有约定且营运单位已承担赔偿责任。 -/
theorem art90para2_recourse_iff (hasRecourseAgreement operatorPaidCompensation : Bool) :
    operatorRecourseAvailable hasRecourseAgreement operatorPaidCompensation = true ↔
      hasRecourseAgreement = true ∧ operatorPaidCompensation = true := by
  simp [operatorRecourseAvailable]

/-- 边界算例（角色 × 因果 × 损害 × 除外、追偿时序）：
供应商角色即使其余要件全备亦为明文免责 `exempt`；营运单位角色要件全备 `liable`、
除外成立时 `notLiable`；其他主体 `notAddressed`（不与免责混同）；未先承担赔偿
（或无约定）不可追偿，有约定且已赔偿可追偿。 -/
theorem art90para2_boundary_concrete :
    nuclearDamageLiabilityOutcome ⟨DamageLiabilityRole.supplier, true, true, false⟩ =
        DamageLiabilityOutcome.exempt ∧
    nuclearDamageLiabilityOutcome ⟨DamageLiabilityRole.operator, true, true, false⟩ =
        DamageLiabilityOutcome.liable ∧
    nuclearDamageLiabilityOutcome ⟨DamageLiabilityRole.operator, true, true, true⟩ =
        DamageLiabilityOutcome.notLiable ∧
    nuclearDamageLiabilityOutcome ⟨DamageLiabilityRole.other, true, true, false⟩ =
        DamageLiabilityOutcome.notAddressed ∧
    operatorRecourseAvailable true false = false ∧
    operatorRecourseAvailable false true = false ∧
    operatorRecourseAvailable true true = true := by
  decide

/-! ## 第 90 条第 3 款 — 财务保证（constructiveLeave，不建模为谓词） -/

/- 第 90 条第 3 款逐字文本（骨架 i_167）：
「核设施营运单位应当通过投保责任保险、参加互助机制等方式，作出适当的财务保证安排，
确保能够及时、有效履行核损害赔偿责任。」

处置（disposition）：本款审计分类为 `constructiveLeave`（立法有意留白），仅作义务存在标注，
不建模为谓词。财务保证的数额与方式、期限等均无量化边界（条文只言「适当的财务保证安排」），
无金额、无期限可钉定，故本模块不写谓词、不写量化 def，不得将此留白升级认定为立法缺陷。 -/

/-! ## 第 91 条 — 刑事责任转致 -/

/-- 第 91 条逐字文本（骨架 i_168）：
「违反本法规定，构成犯罪的，依法追究刑事责任。」
本法未在该条对犯罪构成要件化：`constitutesCrime`（构成犯罪）为外部认定，由刑法认定。 -/
@[legal_auxiliary "外部事实输入记录：违反本法与构成犯罪的事实认定"]
structure Art91Facts where
  violatesThisLaw : Bool
  constitutesCrime : Bool
  deriving Repr, DecidableEq

/-- 刑事责任转致成立：违反本法且构成犯罪。 -/
@[legal_model]
def criminalLiabilityReferral (f : Art91Facts) : Bool :=
  f.violatesThisLaw && f.constitutesCrime

/-- 刑事责任转致成立当且仅当违反本法且构成犯罪。 -/
theorem art91_criminal_referral_iff (f : Art91Facts) :
    criminalLiabilityReferral f = true ↔
      f.violatesThisLaw = true ∧ f.constitutesCrime = true := by
  simp [criminalLiabilityReferral]

/-- 违反本法但不构成犯罪 → 本条转致不成立。 -/
theorem art91_violates_without_crime_not_referred (f : Art91Facts)
    (h1 : f.violatesThisLaw = true) (h2 : f.constitutesCrime = false) :
    criminalLiabilityReferral f = false := by
  simp [criminalLiabilityReferral, h1, h2]

/-- 边界算例：违反且构成犯罪成立；仅违反、仅构成犯罪、无违反均不成立。 -/
theorem art91_boundary_concrete :
    criminalLiabilityReferral ⟨true, true⟩ = true ∧
    criminalLiabilityReferral ⟨true, false⟩ = false ∧
    criminalLiabilityReferral ⟨false, true⟩ = false ∧
    criminalLiabilityReferral ⟨false, false⟩ = false := by
  decide

/-! ## 第 92 条 — 军工、军事核安全范围衔接（非责任条款） -/

/-- 第 92 条逐字文本（骨架 i_169，以骨架原文为准）：
「军工、军事核安全，由国务院、中央军事委员会依照本法规定的原则另行规定。」
本条为适用范围衔接条款，非责任条款：事项属军工、军事核安全（`isMilitaryNuclearSafety`
为外部认定）即依照本法原则另行规定。 -/
@[legal_auxiliary "外部事实输入记录：军工、军事核安全归属的事实认定"]
structure Art92Facts where
  isMilitaryNuclearSafety : Bool
  deriving Repr, DecidableEq

/-- 军工、军事核安全事项依照本法原则另行规定。本谓词只是事项归属的记号投影
（条文本身为适用范围衔接、不含量化结构），故不另立与其定义同义的 iff 定理，
只保留一个决定算例钉定成员资格。 -/
@[legal_model]
def militaryNuclearSafetySeparatelyRegulated (f : Art92Facts) : Bool :=
  f.isMilitaryNuclearSafety

/-- 边界算例：军工、军事核安全事项适用另行规定；非该范围事项不适用本条衔接。 -/
theorem art92_boundary_concrete :
    militaryNuclearSafetySeparatelyRegulated ⟨true⟩ = true ∧
    militaryNuclearSafetySeparatelyRegulated ⟨false⟩ = false := by
  decide

/-- Main.lean 演示输出入口（可执行演示入口，可由 Main 接入调用；本专题 PR 不修改 Main.lean）：第 75 条处分结构、
第 76 条治安转致四象限、第 90 条第 1–2 款责任分配与追偿、第 91 条刑事转致、
第 92 条范围衔接算例。 -/
@[legal_auxiliary "可执行演示输出，不承载法律判断"]
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第75/76/90/91/92条责任转致与赔偿分配"
  IO.println s!"    - 第75条 有情形且人员适格/有情形不适格={disciplinarySanctionApplies ⟨true, true⟩}/{disciplinarySanctionApplies ⟨true, false⟩}"
  IO.println s!"    - 第76条 危害支/虚假信息支/仅触发不构成/无触发={publicSecurityPunishmentApplies ⟨true, false, true⟩}/{publicSecurityPunishmentApplies ⟨false, true, true⟩}/{publicSecurityPunishmentApplies ⟨true, true, false⟩}/{publicSecurityPunishmentApplies ⟨false, false, true⟩}"
  IO.println s!"    - 第90条第1款 人身伤亡成立/仅财产成立/除外成立/无因果/无损害类型={operatorCompensationLiable ⟨true, true, false, false, false⟩}/{operatorCompensationLiable ⟨true, false, true, false, false⟩}/{operatorCompensationLiable ⟨true, true, true, true, true⟩}/{operatorCompensationLiable ⟨false, true, true, true, false⟩}/{operatorCompensationLiable ⟨true, false, false, false, false⟩}"
  IO.println s!"    - 第90条第2款 供应商角色(其余要件全备)是否明文免责={decide (nuclearDamageLiabilityOutcome ⟨DamageLiabilityRole.supplier, true, true, false⟩ = DamageLiabilityOutcome.exempt)}; 营运单位角色同事实是否承担={decide (nuclearDamageLiabilityOutcome ⟨DamageLiabilityRole.operator, true, true, false⟩ = DamageLiabilityOutcome.liable)}; 其他主体同事实是否未表态={decide (nuclearDamageLiabilityOutcome ⟨DamageLiabilityRole.other, true, true, false⟩ = DamageLiabilityOutcome.notAddressed)}; 追偿 有约定未赔偿/无约定已赔偿/有约定已赔偿={operatorRecourseAvailable true false}/{operatorRecourseAvailable false true}/{operatorRecourseAvailable true true}; 第90条第3款财务保证=constructiveLeave仅作义务存在标注"
  IO.println s!"    - 第91条 违反且构成犯罪/违反不构成犯罪={criminalLiabilityReferral ⟨true, true⟩}/{criminalLiabilityReferral ⟨true, false⟩}; 第92条 军工军事核安全另行规定(是/否)={militaryNuclearSafetySeparatelyRegulated ⟨true⟩}/{militaryNuclearSafetySeparatelyRegulated ⟨false⟩}"


/-! ## 法源与解释绑定

第 75、76、90、91、92 条逐字原文取自仓内骨架 `CnLawNational/N/Administrative/S066/Part002.lean`
（i_150、i_151、i_165–i_169）。 -/

@[legal_source] def art75p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 75, "1"⟩, "违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分：\n（一）国务院核安全监督管理部门或者其他有关部门未依法对许可申请进行审批的；\n（二）国务院有关部门或者核设施所在地省、自治区、直辖市人民政府指定的部门未依法公开核安全相关信息的；\n（三）核设施所在地省、自治区、直辖市人民政府未就影响公众利益的重大核安全事项征求利益相关方意见的；\n（四）国务院核安全监督管理部门或者其他有关部门未将监督检查情况形成报告，或者未建立档案的；\n（五）核安全监督检查人员执行监督检查任务，未出示有效证件，或者对获知的国家秘密、商业秘密、个人信息未依法予以保密的；\n（六）国务院核安全监督管理部门或者其他有关部门，省、自治区、直辖市人民政府有关部门有其他滥用职权、玩忽职守、徇私舞弊行为的。"⟩
@[legal_source] def art76p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 76, "1"⟩, "违反本法规定，危害核设施、核材料安全，或者编造、散布核安全虚假信息，构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"⟩
@[legal_source] def art90p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 90, "1"⟩, "因核事故造成他人人身伤亡、财产损失或者环境损害的，核设施营运单位应当按照国家核损害责任制度承担赔偿责任，但能够证明损害是因战争、武装冲突、暴乱等情形造成的除外。"⟩
@[legal_source] def art90p2 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 90, "2"⟩, "为核设施营运单位提供设备、工程以及服务等的单位不承担核损害赔偿责任。核设施营运单位与其有约定的，在承担赔偿责任后，可以按照约定追偿。"⟩
@[legal_source] def art90p3 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 90, "3"⟩, "核设施营运单位应当通过投保责任保险、参加互助机制等方式，作出适当的财务保证安排，确保能够及时、有效履行核损害赔偿责任。"⟩
@[legal_source] def art91p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 91, "1"⟩, "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
@[legal_source] def art92p1 : SourceText :=
  ⟨⟨.registered "cn_04_066", "2017-09-01", 92, "1"⟩, "军工、军事核安全，由国务院、中央军事委员会依照本法规定的原则另行规定。"⟩

@[legal_model] def modelArt75 : LegalModel (Art75Facts → Bool) := LegalModel.mk
  { source := art75p1
    methods := [.literal]
    conclusion := "第75条处分对象成立为「有列举情形之一」与「属直接负责的主管人员和其他直接责任人员」的合取；六项情形原文未入骨架，本模型不枚举。"
    scopeNote := "只刻画条首结构；不枚举六项，也不判断处分种类与幅度。"
    assumptions := ["列举情形与人员适格由外部认定。"]
    externalFacts := ["是否属列举情形、人员是否适格。"] } disciplinarySanctionApplies

@[legal_model] def modelArt76 : LegalModel (Art76Facts → Bool) := LegalModel.mk
  { source := art76p1
    methods := [.literal, .systematic]
    conclusion := "第76条治安管理处罚为「危害核设施核材料安全或编造散布虚假信息」与「构成违反治安管理行为」的合取；「违反本法规定」折叠入外部认定。"
    scopeNote := "只刻画转致结构；治安违法构成与处罚幅度由治安管理规范认定。"
    assumptions := ["触发与构成均为外部事实。"]
    externalFacts := ["危害/虚假信息行为、治安违法构成。"] } publicSecurityPunishmentApplies

@[legal_model] def modelArt90p1 : LegalModel (Art90Para1Facts → Bool) := LegalModel.mk
  { source := art90p1
    methods := [.literal, .systematic]
    conclusion := "营运单位对「他人」人身伤亡、财产损失或环境损害的赔偿责任，为核事故因果与损害类型之一的合取，且战争、武装冲突、暴乱等除外证明不成立。"
    scopeNote := "「等」使除外非封闭，由外部认定；本模型不判断赔偿数额与基金机制。"
    assumptions := ["因果、损害类型与除外由外部认定；损害须为他人（第三人）损害。"]
    externalFacts := ["核事故因果、他人损害类型、除外证明。"] } operatorCompensationLiable

@[legal_model] def modelArt90Operator : LegalModel (DamageLiabilityFacts → Bool) := LegalModel.mk
  { source := art90p1
    methods := [.literal]
    conclusion := "营运单位角色下应承担赔偿责任当且仅当核事故因果成立、损害类型成立且除外不成立。"
    scopeNote := "损害类型折叠为单一标记，与三类型建模是同一规则的不同读法，不另证等价。"
    assumptions := ["角色与要件为外部事实。"]
    externalFacts := ["主体角色、核事故因果、他人损害与除外。"] } operatorLiable

@[legal_model] def modelArt90Outcome : LegalModel (DamageLiabilityFacts → DamageLiabilityOutcome) := LegalModel.mk
  { source := art90p1
    methods := [.literal, .systematic]
    supporting := [⟨art90p2, .relatedProvision, "供应商明文免责与追偿"⟩,
                   ⟨art90p3, .relatedProvision, "第3款财务保证义务另论，本模型不量化"⟩]
    conclusion := "第90条下：营运单位按要件得承担或本条下不承担；供应商为明文免责；其他主体条文未直接表态，单列为未表态，不塌缩为不承担。"
    scopeNote := "未表态不等于免责；营运单位集中责任读法与一般侵权法读法并列留待法学复核。"
    assumptions := ["角色归属由外部认定。"]
    externalFacts := ["责任主体角色与第1款要件。"] } nuclearDamageLiabilityOutcome

@[legal_model] def modelArt90Recourse : LegalModel (Bool → Bool → Bool) := LegalModel.mk
  { source := art90p2
    methods := [.literal]
    conclusion := "营运单位追偿以「有约定」与「已承担赔偿责任」为合取条件，未先赔偿不可追偿。"
    scopeNote := "只核验追偿时序；追偿范围与约定效力由合同法另行判断。"
    assumptions := ["约定存在与已赔偿为外部事实。"]
    externalFacts := ["是否存在约定、是否已承担赔偿。"] } operatorRecourseAvailable

@[legal_model] def modelArt91 : LegalModel (Art91Facts → Bool) := LegalModel.mk
  { source := art91p1
    methods := [.literal]
    conclusion := "刑事转致为「违反本法」与「构成犯罪」的合取；犯罪构成由刑法认定。"
    scopeNote := "只核验转致要件；具体罪名与刑罚不在本模型内。"
    assumptions := ["构成犯罪为外部认定。"]
    externalFacts := ["是否违反本法、是否构成犯罪。"] } criminalLiabilityReferral

@[legal_model] def modelArt92 : LegalModel (Art92Facts → Bool) := LegalModel.mk
  { source := art92p1
    methods := [.literal]
    conclusion := "军工、军事核安全事项按本法原则由国务院、中央军事委员会另行规定；该谓词仅为事项归属的记号投影。"
    scopeNote := "范围衔接条款，不承载实体责任判断；军工军事核安全的具体规则不在本模型内。"
    assumptions := ["事项归属由外部认定。"]
    externalFacts := ["是否属军工、军事核安全。"] } militaryNuclearSafetySeparatelyRegulated

/-! ### 第 90 条责任主体角色的枚举绑定（营运单位 / 供应商；其他主体不在条文列举内） -/

@[legal_model] def damageLiabilityRoles : List DamageLiabilityRole := [.operator, .supplier]

@[legal_model] def damageLiabilityRoleBinding : LegalModel (List DamageLiabilityRole) :=
  ⟨{ source := art90p1
     methods := [.literal, .systematic]
     supporting := [⟨art90p2, .relatedProvision, "第2款为供应商明文免责"⟩]
     conclusion := "第90条明列的主体为核设施营运单位（第1款）与为其提供设备、工程以及服务等的单位（第2款，明文免责）。"
     scopeNote := "条文未列举的第三类主体不进入本绑定；其未表态单列见 `DamageLiabilityOutcome.notAddressed`。"
     assumptions := ["主体身份由外部事实认定。"]
     externalFacts := ["责任主体是否营运单位或供应商。"] }, damageLiabilityRoles⟩

@[legal_model] def damageLiabilityRoleMapping :
    LegalModel.EnumerationMapping damageLiabilityRoleBinding :=
  { entries := [("核设施营运单位", [.operator]),
                ("提供设备、工程以及服务", [.supplier])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

attribute [legal_auxiliary "条文未列举的第三类主体，仅用于「条文未表态」分支"] DamageLiabilityRole.other

/-! ### 第 75、76、90、91、92 条全量官方条款单元映射与 NormVerify 结构化对照 -/

/-- 第 75、76、90、91、92 条全部官方款项规范单元标识。 -/
@[legal_model, legal_non_action]
inductive LiabilityReferralUnit where
  | art75p1Intro
  | art75p1Item1
  | art75p1Item2
  | art75p1Item3
  | art75p1Item4
  | art75p1Item5
  | art75p1Item6
  | art76p1
  | art90p1
  | art90p2SupplierExempt
  | art90p2OperatorRecourse
  | art90p3
  | art91p1
  | art92p1
  deriving DecidableEq, Repr

@[legal_model] def art75p1UnitModel : LegalModel (List LiabilityReferralUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 75, "1"⟩,
     "违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分："⟩
    "第75条条首规定有列举情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
    "仅核对第75条第1款导语与抽取记录对照；六项具体情形另按子项映射。"
    [.art75p1Intro]

@[legal_model] def art75p1UnitMapping : EnumerationMapping art75p1UnitModel :=
  art75p1UnitModel.mapSingleExplicit "违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分：" [.art75p1Intro]

@[norm_projection] def art75p1UnitProjection : EnumerationProjection art75p1UnitModel :=
  art75p1UnitMapping.statement .penalty "直接负责的主管人员和其他直接责任人员"
    (decode := art75p1UnitMapping.decodeWrapped "违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员" "：")
    (prerequisites := ["违反本法规定，有列举情形之一"])

@[legal_model] def art75p1ItemsModel : LegalModel (List LiabilityReferralUnit) :=
  LegalModel.literal art75p1
    "第75条第1款列明六项对直接负责的主管人员和其他直接责任人员依法给予处分的违法情形。"
    "逐项覆盖第75条第1款第（一）项至第（六）项全部实质原文。"
    [.art75p1Item1, .art75p1Item2, .art75p1Item3, .art75p1Item4, .art75p1Item5, .art75p1Item6]
    (supporting := [
      .related (art75p1.atPosition 75 "1.1" "（一）国务院核安全监督管理部门或者其他有关部门未依法对许可申请进行审批的；") "第75条第1款第（一）项",
      .related (art75p1.atPosition 75 "1.2" "（二）国务院有关部门或者核设施所在地省、自治区、直辖市人民政府指定的部门未依法公开核安全相关信息的；") "第75条第1款第（二）项",
      .related (art75p1.atPosition 75 "1.3" "（三）核设施所在地省、自治区、直辖市人民政府未就影响公众利益的重大核安全事项征求利益相关方意见的；") "第75条第1款第（三）项",
      .related (art75p1.atPosition 75 "1.4" "（四）国务院核安全监督管理部门或者其他有关部门未将监督检查情况形成报告，或者未建立档案的；") "第75条第1款第（四）项",
      .related (art75p1.atPosition 75 "1.5" "（五）核安全监督检查人员执行监督检查任务，未出示有效证件，或者对获知的国家秘密、商业秘密、个人信息未依法予以保密的；") "第75条第1款第（五）项",
      .related (art75p1.atPosition 75 "1.6" "（六）国务院核安全监督管理部门或者其他有关部门，省、自治区、直辖市人民政府有关部门有其他滥用职权、玩忽职守、徇私舞弊行为的。") "第75条第1款第（六）项"])

@[legal_model] def art75p1ItemsMapping : EnumerationMapping art75p1ItemsModel :=
  art75p1ItemsModel.mapAtoms [
    ("（一）国务院核安全监督管理部门或者其他有关部门未依法对许可申请进行审批的；", .art75p1Item1),
    ("（二）国务院有关部门或者核设施所在地省、自治区、直辖市人民政府指定的部门未依法公开核安全相关信息的；", .art75p1Item2),
    ("（三）核设施所在地省、自治区、直辖市人民政府未就影响公众利益的重大核安全事项征求利益相关方意见的；", .art75p1Item3),
    ("（四）国务院核安全监督管理部门或者其他有关部门未将监督检查情况形成报告，或者未建立档案的；", .art75p1Item4),
    ("（五）核安全监督检查人员执行监督检查任务，未出示有效证件，或者对获知的国家秘密、商业秘密、个人信息未依法予以保密的；", .art75p1Item5),
    ("（六）国务院核安全监督管理部门或者其他有关部门，省、自治区、直辖市人民政府有关部门有其他滥用职权、玩忽职守、徇私舞弊行为的。", .art75p1Item6)]

@[legal_model] def art76p1UnitModel : LegalModel (List LiabilityReferralUnit) :=
  art76p1.literalModel
    "第76条规定危害核安全或编造散布虚假信息构成违反治安管理行为的由公安机关依法处罚。"
    "仅核对第76条第1款全文与抽取记录对照。"
    [.art76p1]

@[legal_model] def art76p1UnitMapping : EnumerationMapping art76p1UnitModel :=
  art76p1UnitModel.mapSingleExplicit
    "违反本法规定，危害核设施、核材料安全，或者编造、散布核安全虚假信息，构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"
    [.art76p1]

@[norm_projection] def art76p1UnitProjection : EnumerationProjection art76p1UnitModel :=
  art76p1UnitMapping.statement .penalty "公安机关"
    (decode := art76p1UnitMapping.decodeWrapped
      "违反本法规定，危害核设施、核材料安全，或者编造、散布核安全虚假信息，构成违反治安管理行为的，由公安机关" "。")
    (prerequisites := ["违反本法规定，危害核设施、核材料安全，或者编造、散布核安全虚假信息，构成违反治安管理行为"])

@[legal_model] def art90p1UnitModel : LegalModel (List LiabilityReferralUnit) :=
  art90p1.literalModel
    "第90条第1款规定核事故致损时营运单位的赔偿责任及战争、武装冲突、暴乱等除外情形。"
    "仅核对第90条第1款全文与抽取记录对照。"
    [.art90p1]

@[legal_model] def art90p1UnitMapping : EnumerationMapping art90p1UnitModel :=
  art90p1UnitModel.mapSingleExplicit
    "因核事故造成他人人身伤亡、财产损失或者环境损害的，核设施营运单位应当按照国家核损害责任制度承担赔偿责任，但能够证明损害是因战争、武装冲突、暴乱等情形造成的除外。"
    [.art90p1]

@[norm_projection] def art90p1UnitProjection : EnumerationProjection art90p1UnitModel :=
  art90p1UnitMapping.statement .duty "核设施营运单位"
    (decode := art90p1UnitMapping.decodeWrapped
      "因核事故造成他人人身伤亡、财产损失或者环境损害的，核设施营运单位应当"
      "，但能够证明损害是因战争、武装冲突、暴乱等情形造成的除外。")
    (prerequisites := ["因核事故造成他人人身伤亡、财产损失或者环境损害"])
    (exceptions := ["能够证明损害是因战争、武装冲突、暴乱等情形造成的"])

@[legal_model] def art90p2SupplierModel : LegalModel (List LiabilityReferralUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 90, "2"⟩,
     "为核设施营运单位提供设备、工程以及服务等的单位不承担核损害赔偿责任。"⟩
    "第90条第2款前句规定供应商不承担核损害赔偿责任。"
    "仅核对第90条第2款前句与第一条抽取记录对照。"
    [.art90p2SupplierExempt]

@[legal_model] def art90p2SupplierMapping : EnumerationMapping art90p2SupplierModel :=
  art90p2SupplierModel.mapSingleExplicit "为核设施营运单位提供设备、工程以及服务等的单位不承担核损害赔偿责任。" [.art90p2SupplierExempt]

@[norm_projection] def art90p2SupplierProjection : EnumerationProjection art90p2SupplierModel :=
  art90p2SupplierMapping.statement .exemption "为核设施营运单位提供设备、工程以及服务等的单位"
    (decode := art90p2SupplierMapping.decodeWrapped "为核设施营运单位提供设备、工程以及服务等的单位" "。")

@[legal_model] def art90p2RecourseModel : LegalModel (List LiabilityReferralUnit) :=
  LegalModel.literal
    ⟨⟨.registered "cn_04_066", "2017-09-01", 90, "2"⟩,
     "核设施营运单位与其有约定的，在承担赔偿责任后，可以按照约定追偿。"⟩
    "第90条第2款后句规定营运单位有约定并在承担赔偿责任后可以追偿。"
    "仅核对第90条第2款后句与第二条抽取记录对照。"
    [.art90p2OperatorRecourse]

@[legal_model] def art90p2RecourseMapping : EnumerationMapping art90p2RecourseModel :=
  art90p2RecourseModel.mapSingleExplicit "核设施营运单位与其有约定的，在承担赔偿责任后，可以按照约定追偿。" [.art90p2OperatorRecourse]

@[norm_projection] def art90p2RecourseProjection : EnumerationProjection art90p2RecourseModel :=
  art90p2RecourseMapping.statement .right "核设施营运单位"
    (decode := art90p2RecourseMapping.decodeWrapped "核设施营运单位与其有约定的，" "。")
    (prerequisites := ["核设施营运单位与提供设备、工程以及服务等的单位有约定"])
    (proceduralTiming := some "承担赔偿责任后")

@[legal_model] def art90p3UnitModel : LegalModel (List LiabilityReferralUnit) :=
  art90p3.literalModel
    "第90条第3款规定核设施营运单位应当作出适当财务保证安排以确保履行核损害赔偿责任。"
    "仅核对第90条第3款全文与抽取记录对照；具体数额与方式属立法有意留白，不作量化断言。"
    [.art90p3]

@[legal_model] def art90p3UnitMapping : EnumerationMapping art90p3UnitModel :=
  art90p3UnitModel.mapSingleExplicit
    "核设施营运单位应当通过投保责任保险、参加互助机制等方式，作出适当的财务保证安排，确保能够及时、有效履行核损害赔偿责任。"
    [.art90p3]

@[norm_projection] def art90p3UnitProjection : EnumerationProjection art90p3UnitModel :=
  art90p3UnitMapping.statement .duty "核设施营运单位"
    (decode := art90p3UnitMapping.decodeWrapped "核设施营运单位应当" "。")

@[legal_model] def art91p1UnitModel : LegalModel (List LiabilityReferralUnit) :=
  art91p1.literalModel
    "第91条规定违反本法规定构成犯罪的依法追究刑事责任。"
    "仅核对第91条第1款全文与抽取记录对照。"
    [.art91p1]

@[legal_model] def art91p1UnitMapping : EnumerationMapping art91p1UnitModel :=
  art91p1UnitModel.mapSingleExplicit "违反本法规定，构成犯罪的，依法追究刑事责任。" [.art91p1]

@[norm_projection] def art91p1UnitProjection : EnumerationProjection art91p1UnitModel :=
  art91p1UnitMapping.statement .penalty "构成犯罪的单位或个人"
    (decode := art91p1UnitMapping.decodeWrapped "违反本法规定，构成犯罪的，" "。")
    (prerequisites := ["违反本法规定，构成犯罪"])

@[legal_model] def art92p1UnitModel : LegalModel (List LiabilityReferralUnit) :=
  art92p1.literalModel
    "第92条规定军工、军事核安全由国务院、中央军事委员会依照本法原则另行规定。"
    "仅核对第92条第1款全文与抽取记录对照。"
    [.art92p1]

@[legal_model] def art92p1UnitMapping : EnumerationMapping art92p1UnitModel :=
  art92p1UnitModel.mapSingleExplicit "军工、军事核安全，由国务院、中央军事委员会依照本法规定的原则另行规定。" [.art92p1]

@[norm_projection] def art92p1UnitProjection : EnumerationProjection art92p1UnitModel :=
  art92p1UnitMapping.statement .other "国务院、中央军事委员会"
    (decode := art92p1UnitMapping.decodeExact
      "依照本法规定的原则另行规定军工、军事核安全"
      "军工、军事核安全，由国务院、中央军事委员会依照本法规定的原则另行规定。")
    (territorialScope := some "军工、军事核安全")

end CnLaw.Semantics.NuclearSafetyLiabilityReferrals
