import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一千一百六十五至一千一百六十七条：过错责任、无过错责任与预防性侵权责任

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》侵权责任编
（`cn_03_001`，`corpus/civil_code_tort.md`）第一千一百六十五至一千一百六十七条：
行为人因过错侵害他人民事权益造成损害的，应当承担侵权责任；依照法律规定推定行为人有过错，
其不能证明自己没有过错的，应当承担侵权责任；行为人造成他人民事权益损害，不论有无过错，
法律规定应当承担侵权责任的，依照其规定；侵权行为危及他人人身、财产安全的，
被侵权人有权请求侵权人承担停止侵害、排除妨碍、消除危险等侵权责任。

本模块只核上述条文明列的过错责任、法定过错推定、法定无过错责任与预防性侵权责任成立要件；
过错、侵害民事权益、损害、法定推定与无过错责任依据、能否证明无过错、是否危及人身财产安全
及具体责任方式由外部规范或审理者核定。本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules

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

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 一、第一千一百六十五条：过错责任与法定过错推定 -/

@[legal_model] structure FaultLiabilityFacts where
  /-- 行为人有过错。 -/
  fault : FactStatus
  /-- 法律推定行为人有过错。 -/
  faultPresumedByLaw : FactStatus
  /-- 行为人不能证明自己没有过错。 -/
  cannotProveNoFault : FactStatus
  /-- 侵害他人民事权益。 -/
  infringesCivilRights : FactStatus
  /-- 造成损害。 -/
  causesDamage : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录一般过错责任；第二分量记录法定过错推定责任。 -/
@[legal_model] def art1165FaultLiability :
    LegalModel (FaultLiabilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1165 "1"
       "行为人因过错侵害他人民事权益造成损害的，应当承担侵权责任。"
     methods := [.literal, .systematic]
     conclusion := "行为人因过错侵害他人民事权益造成损害的，应当承担侵权责任；依照法律规定推定行为人有过错，其不能证明自己没有过错的，应当承担侵权责任。"
     scopeNote := "第一分量记录一般过错责任的过错、侵害民事权益与损害三项要件；第二分量记录法定过错推定路径，须有法律规定推定过错、不能证明自己没有过错、侵害民事权益并造成损害。过错、法定推定及损害认定由外部核定。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1165 "2"
         "依照法律规定推定行为人有过错，其不能证明自己没有过错的，应当承担侵权责任。",
         .relatedProvision, "第二款规定过错推定下的侵权责任。"⟩]
     externalFacts := ["行为人是否有过错，法律是否推定其有过错，行为人是否不能证明自己没有过错，是否侵害他人民事权益并造成损害。"] },
   fun f =>
     let ordinary :=
       (f.fault.and f.infringesCivilRights).and f.causesDamage
     let presumed :=
       ((f.faultPresumedByLaw.and f.cannotProveNoFault).and
         f.infringesCivilRights).and f.causesDamage
     (ordinary, presumed)⟩

theorem art1165_fault_liability_exact (f : FaultLiabilityFacts) :
    art1165FaultLiability.expected f =
      (((f.fault.and f.infringesCivilRights).and f.causesDamage),
       (((f.faultPresumedByLaw.and f.cannotProveNoFault).and
         f.infringesCivilRights).and f.causesDamage)) := rfl

theorem art1165_ordinary_fault_iff (f : FaultLiabilityFacts) :
    (art1165FaultLiability.expected f).1 = .established ↔
      f.fault = .established ∧ f.infringesCivilRights = .established ∧
        f.causesDamage = .established := by
  simp [art1165FaultLiability, FactStatus.and_eq_established_iff] <;> grind

theorem art1165_ordinary_fault_negated_iff (f : FaultLiabilityFacts) :
    (art1165FaultLiability.expected f).1 = .negated ↔
      f.fault = .negated ∨ f.infringesCivilRights = .negated ∨
        f.causesDamage = .negated := by
  simp [art1165FaultLiability, and_negated_iff] <;> grind

theorem art1165_presumed_fault_iff (f : FaultLiabilityFacts) :
    (art1165FaultLiability.expected f).2 = .established ↔
      f.faultPresumedByLaw = .established ∧
        f.cannotProveNoFault = .established ∧
        f.infringesCivilRights = .established ∧
        f.causesDamage = .established := by
  simp [art1165FaultLiability, FactStatus.and_eq_established_iff] <;> grind

theorem art1165_presumed_fault_negated_iff (f : FaultLiabilityFacts) :
    (art1165FaultLiability.expected f).2 = .negated ↔
      f.faultPresumedByLaw = .negated ∨
        f.cannotProveNoFault = .negated ∨
        f.infringesCivilRights = .negated ∨
        f.causesDamage = .negated := by
  simp [art1165FaultLiability, and_negated_iff] <;> grind

theorem art1165_edges :
    (art1165FaultLiability.expected
      ⟨.established, .negated, .negated, .established, .established⟩).1 = .established ∧
    (art1165FaultLiability.expected
      ⟨.negated, .established, .established, .established, .established⟩).2 = .established ∧
    (art1165FaultLiability.expected
      ⟨.negated, .established, .negated, .established, .established⟩).2 = .negated ∧
    (art1165FaultLiability.expected
      ⟨.established, .negated, .negated, .established, .negated⟩).1 = .negated ∧
    (art1165FaultLiability.expected
      ⟨.established, .negated, .negated, .undetermined, .established⟩).1 = .undetermined := by
  decide

/-! ## 二、第一千一百六十六条：法定无过错责任 -/

@[legal_model] structure NoFaultLiabilityFacts where
  /-- 造成他人民事权益损害。 -/
  causesDamageToCivilRights : FactStatus
  /-- 法律规定不论行为人有无过错应当承担侵权责任。 -/
  lawProvidesNoFaultLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1166NoFaultLiability :
    LegalModel (NoFaultLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1166 "1"
       "行为人造成他人民事权益损害，不论行为人有无过错，法律规定应当承担侵权责任的，依照其规定。"
     methods := [.literal]
     conclusion := "行为人造成他人民事权益损害，不论有无过错，法律规定应当承担侵权责任的，依照其规定；无过错责任须有法律明确规定。"
     scopeNote := "只核法定无过错责任的损害与法律规定两项要件；不以过错为要件，具体法律规定的无过错情形与免责事由由外部规范核定。"
     externalFacts := ["是否造成他人民事权益损害，法律是否规定不论有无过错应承担侵权责任。"] },
   fun f =>
     f.causesDamageToCivilRights.and f.lawProvidesNoFaultLiability⟩

theorem art1166_no_fault_exact (f : NoFaultLiabilityFacts) :
    art1166NoFaultLiability.expected f =
      f.causesDamageToCivilRights.and f.lawProvidesNoFaultLiability := rfl

theorem art1166_no_fault_iff (f : NoFaultLiabilityFacts) :
    art1166NoFaultLiability.expected f = .established ↔
      f.causesDamageToCivilRights = .established ∧
        f.lawProvidesNoFaultLiability = .established := by
  simp [art1166NoFaultLiability, FactStatus.and_eq_established_iff]

theorem art1166_no_fault_negated_iff (f : NoFaultLiabilityFacts) :
    art1166NoFaultLiability.expected f = .negated ↔
      f.causesDamageToCivilRights = .negated ∨
        f.lawProvidesNoFaultLiability = .negated := by
  simp [art1166NoFaultLiability, and_negated_iff]

theorem art1166_edges :
    art1166NoFaultLiability.expected ⟨.established, .established⟩ = .established ∧
    art1166NoFaultLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art1166NoFaultLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art1166NoFaultLiability.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第一千一百六十七条：危及人身、财产安全的预防性侵权责任 -/

@[legal_model] structure PreventiveClaimFacts where
  /-- 存在侵权行为。 -/
  infringingAct : FactStatus
  /-- 危及他人人身、财产安全。 -/
  endangersPersonalOrPropertySafety : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1167PreventiveClaim :
    LegalModel (PreventiveClaimFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1167 "1"
       "侵权行为危及他人人身、财产安全的，被侵权人有权请求侵权人承担停止侵害、排除妨碍、消除危险等侵权责任。"
     methods := [.literal]
     conclusion := "侵权行为危及他人人身、财产安全的，被侵权人有权请求侵权人承担停止侵害、排除妨碍、消除危险等侵权责任。"
     scopeNote := "只核预防性侵权责任请求权的两项前提：侵权行为与危及人身、财产安全；停止侵害、排除妨碍、消除危险等具体责任方式及举证由外部核定。"
     externalFacts := ["是否存在侵权行为，是否危及他人人身、财产安全。"] },
   fun f =>
     f.infringingAct.and f.endangersPersonalOrPropertySafety⟩

theorem art1167_preventive_claim_exact (f : PreventiveClaimFacts) :
    art1167PreventiveClaim.expected f =
      f.infringingAct.and f.endangersPersonalOrPropertySafety := rfl

theorem art1167_preventive_claim_iff (f : PreventiveClaimFacts) :
    art1167PreventiveClaim.expected f = .established ↔
      f.infringingAct = .established ∧
        f.endangersPersonalOrPropertySafety = .established := by
  simp [art1167PreventiveClaim, FactStatus.and_eq_established_iff]

theorem art1167_preventive_claim_negated_iff (f : PreventiveClaimFacts) :
    art1167PreventiveClaim.expected f = .negated ↔
      f.infringingAct = .negated ∨
        f.endangersPersonalOrPropertySafety = .negated := by
  simp [art1167PreventiveClaim, and_negated_iff]

theorem art1167_edges :
    art1167PreventiveClaim.expected ⟨.established, .established⟩ = .established ∧
    art1167PreventiveClaim.expected ⟨.established, .negated⟩ = .negated ∧
    art1167PreventiveClaim.expected ⟨.negated, .established⟩ = .negated ∧
    art1167PreventiveClaim.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art1165FaultLiability.reading.source.provision.article.base,
        art1165FaultLiability.reading.source.provision.paragraph),
      (art1166NoFaultLiability.reading.source.provision.article.base,
        art1166NoFaultLiability.reading.source.provision.paragraph),
      (art1167PreventiveClaim.reading.source.provision.article.base,
        art1167PreventiveClaim.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1165, "1"), (1166, "1"), (1167, "1")] := rfl

example :
    [art1165FaultLiability.reading, art1166NoFaultLiability.reading,
      art1167PreventiveClaim.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(1165, "2")], [], []] := rfl

end CnLaw.Semantics.CivilCommercial.Tort.GeneralLiabilityRules
