import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一百七十六、一百七十九条：民事义务依据与民事责任承担方式

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》总则编
（`cn_03_001`，`corpus/civil_code_general.md`）第一百七十六条、第一百七十九条：
民事主体依照法律规定或者按照当事人约定，履行民事义务，承担民事责任；
承担民事责任的方式主要有停止侵害、排除妨碍、消除危险、返还财产、恢复原状、
修理、重作、更换、继续履行、赔偿损失、支付违约金、消除影响、恢复名誉、赔礼道歉；
法律规定惩罚性赔偿的，依照其规定；本条规定的承担民事责任的方式，可以单独适用，也可以合并适用。

本模块只核第176条民事义务依据以及第179条责任方式枚举、惩罚性赔偿法定依据和单独或合并适用；
具体义务内容、是否构成违反义务、损害与责任范围、惩罚性赔偿的法定条件与数额、
各责任方式的实体要件由外部规范或审理者核定。既有 PropertyObstruction 等专题引用第179条
作为辅助来源，本模块只作一般规则枚举与适用方式建模，不重复具体物业服务或妨害排除判断。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.CivilLiabilityGeneralForms

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值否定为否定的通用展开"]
private theorem not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

/-! ## 一、第一百七十六条：民事义务的法定或约定依据 -/

@[legal_model] structure CivilObligationFacts where
  /-- 依照法律规定产生民事义务。 -/
  lawProvidesObligation : FactStatus
  /-- 按照当事人约定产生民事义务。 -/
  partiesAgreeObligation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art176ObligationBasis :
    LegalModel (CivilObligationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 176 "1"
       "民事主体依照法律规定或者按照当事人约定，履行民事义务，承担民事责任。"
     methods := [.literal]
     conclusion := "民事主体依照法律规定或者按照当事人约定履行民事义务、承担民事责任；法律规定与当事人约定任一成立即具有民事义务依据，二者均否定时无本条义务依据。"
     scopeNote := "只核民事义务的法定或约定依据；具体义务内容、是否已经履行、是否违反义务及民事责任的具体构成由外部规范与事实核定。"
     externalFacts := ["是否依照法律规定产生民事义务，是否按照当事人约定产生民事义务。"] },
   fun f => f.lawProvidesObligation.or f.partiesAgreeObligation⟩

theorem art176_obligation_basis_exact (f : CivilObligationFacts) :
    art176ObligationBasis.expected f =
      f.lawProvidesObligation.or f.partiesAgreeObligation := rfl

theorem art176_obligation_basis_iff (f : CivilObligationFacts) :
    art176ObligationBasis.expected f = .established ↔
      f.lawProvidesObligation = .established ∨
        f.partiesAgreeObligation = .established := by
  simp [art176ObligationBasis, either_iff]

theorem art176_obligation_basis_negated_iff (f : CivilObligationFacts) :
    art176ObligationBasis.expected f = .negated ↔
      f.lawProvidesObligation = .negated ∧
        f.partiesAgreeObligation = .negated := by
  simp [art176ObligationBasis, FactStatus.or_eq_negated_iff]

theorem art176_edges :
    art176ObligationBasis.expected ⟨.established, .negated⟩ = .established ∧
    art176ObligationBasis.expected ⟨.negated, .established⟩ = .established ∧
    art176ObligationBasis.expected ⟨.negated, .negated⟩ = .negated ∧
    art176ObligationBasis.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第一百七十九条：民事责任方式的法定枚举 -/

@[legal_model, legal_non_action] inductive LiabilityMethod where
  | stopInfringement
  | removeObstruction
  | eliminateDanger
  | returnProperty
  | restoreOriginal
  | repairReworkReplace
  | continuePerformance
  | compensateLoss
  | payLiquidatedDamages
  | eliminateImpactRestoreReputation
  | apologize
  deriving DecidableEq, Repr

@[legal_model] def art179Methods : LegalModel (List LiabilityMethod) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 179 "1"
       "承担民事责任的方式主要有：（一）停止侵害；（二）排除妨碍；（三）消除危险；（四）返还财产；（五）恢复原状；（六）修理、重作、更换；（七）继续履行；（八）赔偿损失；（九）支付违约金；（十）消除影响、恢复名誉；（十一）赔礼道歉。"
     methods := [.literal]
     conclusion := "承担民事责任的方式主要有十一种：停止侵害、排除妨碍、消除危险、返还财产、恢复原状、修理、重作、更换、继续履行、赔偿损失、支付违约金、消除影响、恢复名誉、赔礼道歉。"
     scopeNote := "只列第179条第1款明列的十一种民事责任方式，不自行扩张到其他责任形态；各责任方式的适用条件与实体效果由相应规范或审理者核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 179 "2"
         "法律规定惩罚性赔偿的，依照其规定。",
         .relatedProvision, "第2款另规定惩罚性赔偿依照法律规定。"⟩,
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 179 "3"
         "本条规定的承担民事责任的方式，可以单独适用，也可以合并适用。",
         .relatedProvision, "第3款规定本条第1款所列责任方式可以单独或合并适用。"⟩]
     externalFacts := ["具体责任方式是否由法律规定或当事人请求，并符合相应构成要件。"] },
   [.stopInfringement, .removeObstruction, .eliminateDanger, .returnProperty,
    .restoreOriginal, .repairReworkReplace, .continuePerformance,
    .compensateLoss, .payLiquidatedDamages,
    .eliminateImpactRestoreReputation, .apologize]⟩

@[legal_model] def art179MethodsMapping :
    LegalModel.EnumerationMapping art179Methods :=
  { entries :=
      [("停止侵害", [.stopInfringement]),
       ("排除妨碍", [.removeObstruction]),
       ("消除危险", [.eliminateDanger]),
       ("返还财产", [.returnProperty]),
       ("恢复原状", [.restoreOriginal]),
       ("修理、重作、更换", [.repairReworkReplace]),
       ("继续履行", [.continuePerformance]),
       ("赔偿损失", [.compensateLoss]),
       ("支付违约金", [.payLiquidatedDamages]),
       ("消除影响、恢复名誉", [.eliminateImpactRestoreReputation]),
       ("赔礼道歉", [.apologize])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem art179_methods_exact (m : LiabilityMethod) :
    m ∈ art179Methods.expected ↔
      m = .stopInfringement ∨ m = .removeObstruction ∨
        m = .eliminateDanger ∨ m = .returnProperty ∨
        m = .restoreOriginal ∨ m = .repairReworkReplace ∨
        m = .continuePerformance ∨ m = .compensateLoss ∨
        m = .payLiquidatedDamages ∨
        m = .eliminateImpactRestoreReputation ∨ m = .apologize := by
  cases m <;> simp [art179Methods]

/-! ## 三、第一百七十九条第二款：惩罚性赔偿的法定依据 -/

@[legal_model] structure PunitiveDamagesFacts where
  /-- 法律规定惩罚性赔偿。 -/
  lawProvidesPunitiveDamages : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art179PunitiveDamages :
    LegalModel (PunitiveDamagesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 179 "2"
       "法律规定惩罚性赔偿的，依照其规定。"
     methods := [.literal]
     conclusion := "法律规定惩罚性赔偿的，依照其规定；有法律规定的惩罚性赔偿规则时适用特别规定，没有时不得依第179条第1款一般责任方式直接推定惩罚性赔偿。"
     scopeNote := "只核惩罚性赔偿的法定依据是否成立；具体法律规定的构成要件、计算基数、倍数与上限由相应规范或审理者核定，不自行创设惩罚性赔偿。"
     externalFacts := ["法律是否规定惩罚性赔偿。"] },
   fun f => f.lawProvidesPunitiveDamages⟩

theorem art179_punitive_basis_exact (f : PunitiveDamagesFacts) :
    art179PunitiveDamages.expected f = f.lawProvidesPunitiveDamages := rfl

theorem art179_punitive_basis_iff (f : PunitiveDamagesFacts) :
    art179PunitiveDamages.expected f = .established ↔
      f.lawProvidesPunitiveDamages = .established := by
  simp [art179PunitiveDamages]

theorem art179_punitive_basis_negated_iff (f : PunitiveDamagesFacts) :
    art179PunitiveDamages.expected f = .negated ↔
      f.lawProvidesPunitiveDamages = .negated := by
  simp [art179PunitiveDamages]

theorem art179_punitive_edges :
    art179PunitiveDamages.expected ⟨.established⟩ = .established ∧
    art179PunitiveDamages.expected ⟨.negated⟩ = .negated ∧
    art179PunitiveDamages.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第一百七十九条第三款：责任方式的单独或合并适用 -/

/-- 输入为拟适用的责任方式列表；空列表未选择任何责任方式，非空列表可选择一项（单独适用）或
多项（合并适用）。本模型只核选择是否落入第179条允许的适用方式，不推定任一责任方式实体成立。 -/
@[legal_model] def art179MethodSelection :
    LegalModel (List LiabilityMethod → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 179 "3"
       "本条规定的承担民事责任的方式，可以单独适用，也可以合并适用。"
     methods := [.literal]
     conclusion := "第179条规定的承担民事责任方式可以单独适用，也可以合并适用；选择一项以上第179条所列责任方式符合本条适用方式要求，但不等同于各责任方式实体成立。"
     scopeNote := "只核适用方式：空列表不产生责任方式适用，非空列表允许单独或合并选择；各责任方式是否满足实体构成、是否应当支持及如何执行由外部规范或审理者核定。"
     externalFacts := ["拟单独或合并适用的民事责任方式清单及各方式实体要件是否成立。"] },
   fun methods => if methods.isEmpty then .negated else .established⟩

theorem art179_method_selection_exact (methods : List LiabilityMethod) :
    art179MethodSelection.expected methods =
      (if methods.isEmpty then .negated else .established) := rfl

theorem art179_method_selection_iff (methods : List LiabilityMethod) :
    art179MethodSelection.expected methods = .established ↔ methods ≠ [] := by
  cases methods <;> simp [art179MethodSelection]

theorem art179_method_selection_negated_iff (methods : List LiabilityMethod) :
    art179MethodSelection.expected methods = .negated ↔ methods = [] := by
  cases methods <;> simp [art179MethodSelection]

theorem art179_edges :
    art179MethodSelection.expected [.stopInfringement] = .established ∧
    art179MethodSelection.expected [.returnProperty, .compensateLoss] = .established ∧
    art179MethodSelection.expected [] = .negated := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art176ObligationBasis.reading.source.provision.article.base,
        art176ObligationBasis.reading.source.provision.paragraph),
      (art179Methods.reading.source.provision.article.base,
        art179Methods.reading.source.provision.paragraph),
      (art179PunitiveDamages.reading.source.provision.article.base,
        art179PunitiveDamages.reading.source.provision.paragraph),
      (art179MethodSelection.reading.source.provision.article.base,
        art179MethodSelection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(176, "1"), (179, "1"), (179, "2"), (179, "3")] := rfl

example :
    [art176ObligationBasis.reading, art179Methods.reading,
      art179PunitiveDamages.reading, art179MethodSelection.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[], [(179, "2"), (179, "3")], [], []] := rfl

end CnLaw.Semantics.CivilCommercial.CivilLiabilityGeneralForms
