import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《海事诉讼特别程序法》第 86 条（2000-07-01 起施行）

全国骨架 CnLawNational.S.Procedural.S005.s_86。限已确认适用本条的船舶检验或估价，
包括法释〔2003〕3号第 60 条所指的其他海事海商案件。固定同一机构或个人、事项和时点。
a 为国家授权，p 为专业资格。两项均由外部核定，none 表示未查明。
以下仅检验主体条件和该主体所作结论的排除事由，不判定最终采纳。
-/

namespace CnLaw.Semantics.MaritimeEligibility

open CnLaw.Interpretation

@[legal_auxiliary "三值可选布尔析取辅助函数，独立于海事主体认定"]
private def either : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- 首句，按两条途径理解“其他具有专业资格”，只判断是否满足承担主体条件。 -/
@[legal_model] def meetsRequirement (a p : Option Bool) : Option Bool := either a p

/-- 次句，按两个否定分别作用的文义假设，任一项确定欠缺即排除。 -/
@[legal_model] def literalExclusion (a p : Option Bool) : Option Bool :=
  either (a.map Bool.not) (p.map Bool.not)

/-- 对照假设，若次句只排除两条途径均不满足者。 -/
@[legal_model] def jointAbsenceExclusion (a p : Option Bool) : Option Bool :=
  (meetsRequirement a p).map Bool.not

theorem requirement_spec (a p : Option Bool) :
    (meetsRequirement a p = some true ↔ a = some true ∨ p = some true) ∧
    (meetsRequirement a p = some false ↔ a = some false ∧ p = some false) ∧
    (meetsRequirement a p = none ↔
      (a = none ∨ p = none) ∧ a ≠ some true ∧ p ≠ some true) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

theorem literal_spec (a p : Option Bool) :
    (literalExclusion a p = some true ↔ a = some false ∨ p = some false) ∧
    (literalExclusion a p = some false ↔ a = some true ∧ p = some true) ∧
    (literalExclusion a p = none ↔
      (a = none ∨ p = none) ∧ a ≠ some false ∧ p ≠ some false) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

theorem joint_absence_spec (a p : Option Bool) :
    (jointAbsenceExclusion a p = some true ↔ a = some false ∧ p = some false) ∧
    (jointAbsenceExclusion a p = some false ↔ meetsRequirement a p = some true) ∧
    (jointAbsenceExclusion a p = none ↔ meetsRequirement a p = none) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

/-- 两道门槛同时触发恰在已查明仅具其一时。未查明的事实不能充当此类反例。 -/
theorem overlap_iff (a p : Option Bool) :
    (meetsRequirement a p = some true ∧ literalExclusion a p = some true) ↔
      (a = some true ∧ p = some false) ∨ (a = some false ∧ p = some true) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

/-- 两个分支只比较已查明的同一对事实，结论均指是否触发本项排除事由。 -/
@[legal_model] def literal : Candidate (Bool × Bool) where
  id := "maritime-86-literal"
  provisionId := "cn_09_005#art86"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第86条次句的文义假设（#449 第1项）"
             scopeNote := "待复核，法释〔2003〕3号第60条仅扩展适用范围" }
  status := .unverified
  applies := fun _ => True
  holds := fun (a, p) => literalExclusion (some a) (some p) = some true

@[legal_model] def jointAbsence : Candidate (Bool × Bool) where
  id := "maritime-86-joint-absence"
  provisionId := literal.provisionId
  methods := [.systematic]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "以第86条首句两条途径均不满足为排除条件的假设对照" }
  status := .counterfactual
  applies := fun _ => True
  holds := fun (a, p) => jointAbsenceExclusion (some a) (some p) = some true

theorem both_outside_current_rules : literal.isCurrent = false ∧ jointAbsence.isCurrent = false := by
  decide

/-- 由外部限定可行域。若授权与资格总是同真同假，则没有分歧见证。 -/
theorem disagreement_iff (feasible : Bool × Bool → Prop) :
    DisagreeOn feasible literal.holds jointAbsence.holds ↔
      feasible (true, false) ∨ feasible (false, true) := by
  simp [DisagreeOn, Prod.exists, Bool.exists_bool, literal, jointAbsence,
    literalExclusion, jointAbsenceExclusion, meetsRequirement, either, or_comm]

/-- 四格依次列出承担主体条件、文义排除和对照排除。中间两格反驳“满足首句就免于文义排除”。 -/
theorem four_cases :
    let row := fun a p : Bool =>
      (meetsRequirement (some a) (some p), literalExclusion (some a) (some p),
       jointAbsenceExclusion (some a) (some p))
    row false false = (some false, some true, some true) ∧
    row true false = (some true, some true, some false) ∧
    row false true = (some true, some true, some false) ∧
    row true true = (some true, some false, some false) := by
  decide

/-! ## 法源—解释绑定与 NormVerify 逐句结构化对照投影（第 86 条） -/

@[legal_model] def eligibilityRule :
    CnLaw.LegalModel (Option Bool → Option Bool → Option Bool × Option Bool × Option Bool) :=
  CnLaw.LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", 86, "1"⟩,
     "船舶检验、估价应当由国家授权或者其他具有专业资格的机构或者个人承担。非经国家授权或者未取得专业资格的机构或者个人所作的检验或者估价结论，海事法院不予采纳。"⟩
    "第 86 条首句规定国家授权或其他专业资格主体承担船舶检验、估价，次句排除不具资格主体结论，两种排除读法并列对照。"
    "限第 86 条主体条件与排除事由对照，不裁断采纳结论本身，两分支候选见 literal 与 jointAbsence。"
    (fun a p => (meetsRequirement a p, literalExclusion a p, jointAbsenceExclusion a p))
    (externalFacts := ["主体是否经国家授权、是否具有专业资格。"])

@[legal_model] def exclusionCandidates :
    CnLaw.LegalModel (Candidate (Bool × Bool) × Candidate (Bool × Bool)) :=
  eligibilityRule.withExpected (literal, jointAbsence)
    (conclusion := "并列保留文义否定排除与双缺排除两项待复核候选解释。")
    (scopeNote := "两项候选均未获采纳，仅作分歧域对照。")

/-- 《海事诉讼特别程序法》第 86 条逐句对照条款标记。 -/
@[legal_model, legal_non_action] inductive EligibilityNormClause where
  | art86UndertakingDuty
  | art86ExclusionEffect
  deriving DecidableEq

@[legal_model] def art86UndertakingClause : CnLaw.LegalModel (List EligibilityNormClause) :=
  CnLaw.LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", 86, "1"⟩,
     "船舶检验、估价应当由国家授权或者其他具有专业资格的机构或者个人承担。"⟩
    "第 86 条首句：船舶检验、估价应当由国家授权或其他具有专业资格的机构或个人承担。"
    "对照第 86 条首句，实体判断见 meetsRequirement。"
    [.art86UndertakingDuty]

@[legal_model] def art86UndertakingMapping : CnLaw.LegalModel.EnumerationMapping art86UndertakingClause :=
  art86UndertakingClause.mapSingleExplicit
    "船舶检验、估价应当由国家授权或者其他具有专业资格的机构或者个人承担"
    [.art86UndertakingDuty]

@[norm_projection] def art86UndertakingProjection :
    CnLaw.LegalModel.EnumerationProjection art86UndertakingClause :=
  art86UndertakingMapping.statement .duty "船舶检验、估价机构或个人"
    (decode := art86UndertakingMapping.decodeWrapped "船舶检验、估价应当")

@[legal_model] def art86ExclusionClause : CnLaw.LegalModel (List EligibilityNormClause) :=
  CnLaw.LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", 86, "1"⟩,
     "非经国家授权或者未取得专业资格的机构或者个人所作的检验或者估价结论，海事法院不予采纳。"⟩
    "第 86 条次句：非经国家授权或未取得专业资格的机构或个人所作结论海事法院不予采纳。"
    "对照第 86 条次句，实体判断见 literalExclusion 与 jointAbsenceExclusion。"
    [.art86ExclusionEffect]

@[legal_model] def art86ExclusionMapping : CnLaw.LegalModel.EnumerationMapping art86ExclusionClause :=
  art86ExclusionClause.mapSingleExplicit
    "非经国家授权或者未取得专业资格的机构或者个人所作的检验或者估价结论，海事法院不予采纳"
    [.art86ExclusionEffect]

@[norm_projection] def art86ExclusionProjection :
    CnLaw.LegalModel.EnumerationProjection art86ExclusionClause :=
  art86ExclusionMapping.statement .effect "海事法院"
    (decode := art86ExclusionMapping.decodeExact
      "对非经国家授权或者未取得专业资格的机构或者个人所作的检验或者估价结论不予采纳"
      "非经国家授权或者未取得专业资格的机构或者个人所作的检验或者估价结论，海事法院不予采纳")
    (prerequisites := ["非经国家授权或者未取得专业资格的机构或者个人所作的检验或者估价结论"])

end CnLaw.Semantics.MaritimeEligibility
