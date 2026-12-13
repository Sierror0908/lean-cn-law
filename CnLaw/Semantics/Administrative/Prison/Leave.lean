import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国监狱法》第85、86条及第111条的离监条件

2026-04-30 修订（版别日），2026-11-01 施行。先判断成年犯基准，再处理未成年犯放宽空间。
准许事实独立于条件判断。探亲地公安机关相关义务与特许离监押解分别建模。
官方全文 https://sfj.sjz.gov.cn/columns/0e9966b3-edd0-4175-bd87-231efafe3778/202606/18/9265f6f2-b2f9-432e-9eaa-0acc6ad4c10c.html
-/

namespace CnLaw.Semantics.Administrative.Prison.Leave
open CnLaw CnLaw.Organization

private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第85条第一款 -/

@[legal_source] def art85p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_022", "2026-04-30", ⟨85, 0⟩, "1"⟩
  quotation := "被判处有期徒刑和被减为有期徒刑的罪犯，执行有期徒刑二分之一以上，在服刑期间一贯表现好，离开监狱没有再犯罪危险的，经本人书面承诺和亲属担保，监狱可以准其离监探亲。"

/-- 分别记录判处有期徒刑与减为有期徒刑的事实状态。 -/
@[legal_model] structure Sentence where
  imposed : FactStatus
  commuted : FactStatus

/-- 以同一精确单位计量。零分母或已执行量超过总量时，材料不足以判断比例。 -/
@[legal_model] def halfServed (served total : Nat) : FactStatus :=
  if total = 0 ∨ served > total then .undetermined
  else .ofBool (decide (total ≤ 2 * served))

@[legal_model] structure Visit where
  sentence : Sentence
  served : Nat
  total : Nat
  goodConduct : FactStatus
  noReoffendingRisk : FactStatus
  writtenUndertaking : FactStatus
  relativeGuarantee : FactStatus

@[legal_model] def visitBasis (v : Visit) : FactStatus :=
  .all [v.sentence.imposed.or v.sentence.commuted, halfServed v.served v.total,
    v.goodConduct, v.noReoffendingRisk, v.writtenUndertaking, v.relativeGuarantee]

@[legal_model] def visitModel : LegalModel ((Visit → FactStatus) × (Nat → Nat → FactStatus)) :=
  ⟨{ source := art85p1, methods := [.literal]
     conclusion := "两类有期徒刑任一均可，执行恰半计入。表现、风险、本人书面承诺与亲属担保须同时满足。"
     scopeNote := "只判断监狱可准许探亲的成年犯基准，不决定是否批准。"
     assumptions := ["用同一单位的整数比值，不把月折成固定天数。异常计量返回未定。"]
     externalFacts := ["刑种、减刑及刑期折抵后的计算基准和已执行量、表现、再犯罪危险、承诺和担保。"] },
    (visitBasis, halfServed)⟩

theorem half_invalid_iff (s t : Nat) :
    halfServed s t = .undetermined ↔ t = 0 ∨ t < s := by
  unfold halfServed
  split <;> simp_all [FactStatus.ofBool] <;> split <;> simp_all

theorem half_iff (s t : Nat) :
    halfServed s t = .established ↔ 0 < t ∧ s ≤ t ∧ t ≤ 2 * s := by
  unfold halfServed
  split
  · simp
    omega
  · cases h : decide (t ≤ 2 * s) <;> simp_all [FactStatus.ofBool] <;> omega

theorem visit_iff (v : Visit) :
    visitBasis v = .established ↔
      (v.sentence.imposed = .established ∨ v.sentence.commuted = .established) ∧
      (0 < v.total ∧ v.served ≤ v.total ∧ v.total ≤ 2 * v.served) ∧
      v.goodConduct = .established ∧ v.noReoffendingRisk = .established ∧
      v.writtenUndertaking = .established ∧ v.relativeGuarantee = .established := by
  simp [visitBasis, FactStatus.all, FactStatus.and_eq_established_iff, or_established, half_iff]

/-! ## 第85条第二款与第86条 -/

@[legal_source] def art85p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_022", "2026-04-30", ⟨85, 0⟩, "2"⟩
  quotation := "监狱应当根据情况合理设定罪犯离监探亲的次数和时间。监狱准许罪犯离监探亲的，应当将有关情况及时通知探亲地公安机关，罪犯应当及时向探亲地公安机关报到，主动接受公安机关监督。"

@[legal_source] def art86p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_022", "2026-04-30", ⟨86, 0⟩, "1"⟩
  quotation := "被判处有期徒刑和被减为有期徒刑的罪犯，其配偶、直系亲属或者监护人病危、死亡的，或者家中发生重大变故，确需本人离监处理的，经本人书面申请，监狱可以根据情况特许其离监探望或者处理，由监狱人民警察押解。"

/-- 亲属关系与病危或死亡须指向同一人。家庭变故单列，不能用一般变故替代重大变故。 -/
@[legal_model] structure Special where
  sentence : Sentence
  spouse : FactStatus
  directRelative : FactStatus
  guardian : FactStatus
  criticallyIll : FactStatus
  deceased : FactStatus
  majorFamilyEvent : FactStatus
  personalHandlingNecessary : FactStatus
  writtenApplication : FactStatus

@[legal_model] def specialBasis (c : Special) : FactStatus :=
  let person := c.spouse.or (c.directRelative.or c.guardian)
  let emergency := person.and (c.criticallyIll.or c.deceased)
  .all [c.sentence.imposed.or c.sentence.commuted,
    emergency.or (c.majorFamilyEvent.and c.personalHandlingNecessary), c.writtenApplication]

@[legal_model] def specialModel : LegalModel (Special → FactStatus) :=
  ⟨{ source := art86p1, methods := [.literal]
     conclusion := "按两个“的”分列事由。病危或死亡须涉及明列对象，家庭重大变故须确需本人离监处理。两支均须本人书面申请及相应刑种。"
     scopeNote := "监狱可根据情况特许，未将探亲的半刑期、承诺和担保移入特许条件。"
     assumptions := ["按同一事件、同一关系人核验病危或死亡。"]
     externalFacts := ["刑种、关系、病危或死亡、变故重大性、处理必要性、申请。"] },
    specialBasis⟩

theorem special_iff (c : Special) :
    specialBasis c = .established ↔
      (c.sentence.imposed = .established ∨ c.sentence.commuted = .established) ∧
      (((c.spouse = .established ∨ c.directRelative = .established ∨ c.guardian = .established) ∧
        (c.criticallyIll = .established ∨ c.deceased = .established)) ∨
       (c.majorFamilyEvent = .established ∧ c.personalHandlingNecessary = .established)) ∧
      c.writtenApplication = .established := by
  simp [specialBasis, FactStatus.all, FactStatus.and_eq_established_iff, or_established]

/-- 每项只问相应离监途径是否触发该义务，不推论其他法源下没有义务。 -/
@[legal_model] inductive Duty where
  | prisonNotifyPolice | prisonerReport | prisonerAcceptSupervision | prisonPoliceEscort
  deriving DecidableEq

@[legal_model] def triggered (visitApproved specialDeparture : FactStatus) : Duty → FactStatus
  | .prisonPoliceEscort => specialDeparture
  | _ => visitApproved

@[legal_model] def dutyModel : LegalModel (FactStatus → FactStatus → Duty → FactStatus) :=
  ⟨{ source := art85p2, methods := [.literal]
     conclusion := "准许探亲触发监狱及时通知、罪犯及时报到及主动接受监督，均对应探亲地公安机关。特许离监时由监狱人民警察押解。"
     supporting := [⟨art86p1, .relatedProvision, "同版第86条末句规定特许离监的押解主体。"⟩]
     scopeNote := "只判触发，不判履行、及时性或次数与时间的合理设定。"
     externalFacts := ["监狱是否准许探亲、是否实施特许离监，彼此独立。"] }, triggered⟩

theorem duties_iff (v s : FactStatus) (d : Duty) :
    triggered v s d = .established ↔
      (d = .prisonPoliceEscort ∧ s = .established) ∨
      (d ≠ .prisonPoliceEscort ∧ v = .established) := by
  cases d <;> simp [triggered]

/-! ## 第111条 -/

@[legal_source] def art111p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_022", "2026-04-30", ⟨111, 0⟩, "1"⟩
  quotation := "未成年犯的通信、会见、离监探亲和特许离监，条件可以比照成年犯适当放宽。"

/-- baseline 取相应成年犯条件判断。relaxed 是已核定适当放宽且放宽后满足条件的事实状态。 -/
@[legal_model] def withRelaxation (baseline juvenile relaxed : FactStatus) : FactStatus :=
  baseline.or (juvenile.and relaxed)

@[legal_model] def relaxationModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art111p1, methods := [.literal]
     conclusion := "未成年犯可比照成年犯适当放宽条件。原条件满足仍足够，仅凭未成年身份不能推定放宽后符合。"
     supporting := [⟨art85p1, .relatedProvision, "同版探亲基准。"⟩,
                    ⟨art86p1, .relatedProvision, "同版特许基准。"⟩]
     scopeNote := "仅限两类离监条件，不调整后续义务，不涉及通信、会见。"
     externalFacts := ["未成年犯身份、该途径是否依法适当放宽且符合放宽后的条件。无材料保留未定。"] },
    withRelaxation⟩

theorem relaxation_iff (b j r : FactStatus) :
    withRelaxation b j r = .established ↔
      b = .established ∨ j = .established ∧ r = .established := by
  rw [withRelaxation, or_established, FactStatus.and_eq_established_iff]

theorem adult_unchanged (b r : FactStatus) : withRelaxation b .negated r = b := by
  cases b <;> rfl

/-- 合成边界。其余条件齐备时，未核实的担保既不算满足，也不算已否定。 -/
theorem guarantee_status (g : FactStatus) :
    visitBasis ⟨⟨.negated, .established⟩, 5, 10, .established, .established, .established, g⟩ = g := by
  cases g <;> rfl

example : halfServed 0 0 = .undetermined ∧ halfServed 11 10 = .undetermined ∧
    halfServed 0 1 = .negated ∧ halfServed 1 1 = .established ∧
    halfServed 4 10 = .negated ∧ halfServed 5 10 = .established ∧
    halfServed 5 11 = .negated ∧ halfServed 6 11 = .established := by decide

/-- 同一判处有期徒刑者未过半，监护人病危且已书面申请，两个基准可得不同结果。 -/
example :
    visitBasis ⟨⟨.established, .negated⟩, 4, 10, .established, .established,
      .established, .established⟩ = .negated ∧
    specialBasis ⟨⟨.established, .negated⟩, .negated, .negated, .established, .established,
      .negated, .negated, .negated, .established⟩ = .established := by decide

/-- 只有家庭重大变故时，必要性与书面申请各自不可省略。 -/
example :
    let c : Special := ⟨⟨.negated, .established⟩, .negated, .negated, .negated, .negated,
      .negated, .established, .established, .established⟩
    specialBasis c = .established ∧
    specialBasis { c with personalHandlingNecessary := .negated } = .negated ∧
    specialBasis { c with writtenApplication := .negated } = .negated := by decide

example : withRelaxation .negated .established .undetermined = .undetermined ∧
    withRelaxation .negated .established .established = .established ∧
    withRelaxation .negated .negated .established = .negated := by decide

end CnLaw.Semantics.Administrative.Prison.Leave
