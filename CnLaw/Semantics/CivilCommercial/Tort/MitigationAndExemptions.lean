import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民法典》第一千一百七十三至一千一百七十五、一千一百七十八条：侵权责任的减轻与免责事由

2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》侵权责任编
（`cn_03_001`，`corpus/civil_code_tort.md`）第一千一百七十三、一千一百七十四、一千一百七十五、
一千一百七十八条：被侵权人对同一损害发生或者扩大有过错的，可以减轻侵权人责任；
损害因受害人故意造成的，行为人不承担责任；损害因第三人造成的，第三人承担侵权责任；
本法和其他法律对不承担责任或者减轻责任另有规定的，依照其规定。

本模块只核上述条文明列的减轻、免责与第三人责任要件；被侵权人过错、受害人故意、第三人原因、
其他法定免责减责规定及因果关系由外部事实或审理者核定。本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions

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

/-! ## 一、第一千一百七十三条：被侵权人过错与减轻责任 -/

@[legal_model] structure VictimFaultFacts where
  /-- 被侵权人对同一损害的发生有过错。 -/
  faultInOccurrence : FactStatus
  /-- 被侵权人对同一损害的扩大有过错。 -/
  faultInAggravation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1173Mitigation :
    LegalModel (VictimFaultFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1173 "1"
       "被侵权人对同一损害的发生或者扩大有过错的，可以减轻侵权人的责任。"
     methods := [.literal]
     conclusion := "被侵权人对同一损害的发生或者扩大有过错的，可以减轻侵权人的责任；对发生或者扩大任一有过错即产生减轻许可，二者均否定时无减轻许可，存在待查且无成立项时保持待定。"
     scopeNote := "只核第1173条减轻侵权人责任的许可前提；同一损害、被侵权人过错程度及减轻幅度由外部事实或审理者核定。"
     externalFacts := ["被侵权人对同一损害的发生是否有过错，对同一损害的扩大是否有过错。"] },
   fun f =>
     f.faultInOccurrence.or f.faultInAggravation⟩

theorem art1173_mitigation_exact (f : VictimFaultFacts) :
    art1173Mitigation.expected f =
      f.faultInOccurrence.or f.faultInAggravation := rfl

theorem art1173_mitigation_iff (f : VictimFaultFacts) :
    art1173Mitigation.expected f = .established ↔
      f.faultInOccurrence = .established ∨
        f.faultInAggravation = .established := by
  simp [art1173Mitigation, either_iff]

theorem art1173_mitigation_negated_iff (f : VictimFaultFacts) :
    art1173Mitigation.expected f = .negated ↔
      f.faultInOccurrence = .negated ∧
        f.faultInAggravation = .negated := by
  simp [art1173Mitigation, FactStatus.or_eq_negated_iff]

theorem art1173_edges :
    art1173Mitigation.expected ⟨.established, .negated⟩ = .established ∧
    art1173Mitigation.expected ⟨.negated, .established⟩ = .established ∧
    art1173Mitigation.expected ⟨.negated, .negated⟩ = .negated ∧
    art1173Mitigation.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第一千一百七十四条：受害人故意与行为人免责 -/

@[legal_model] structure VictimIntentFacts where
  /-- 受害人对损害持故意。 -/
  victimIntent : FactStatus
  /-- 损害系因受害人故意造成。 -/
  damageCausedByVictimIntent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1174VictimIntentExemption :
    LegalModel (VictimIntentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1174 "1"
       "损害是因受害人故意造成的，行为人不承担责任。"
     methods := [.literal]
     conclusion := "损害是因受害人故意造成的，行为人不承担责任；须受害人故意且损害系因该故意造成。"
     scopeNote := "只核第1174条受害人故意致害时行为人免责的成立；受害人故意与因果的具体认定、是否同时存在其他责任依据由外部事实或审理者核定。"
     externalFacts := ["受害人是否故意，损害是否因受害人故意造成。"] },
   fun f =>
     f.victimIntent.and f.damageCausedByVictimIntent⟩

theorem art1174_victim_intent_exact (f : VictimIntentFacts) :
    art1174VictimIntentExemption.expected f =
      f.victimIntent.and f.damageCausedByVictimIntent := rfl

theorem art1174_victim_intent_iff (f : VictimIntentFacts) :
    art1174VictimIntentExemption.expected f = .established ↔
      f.victimIntent = .established ∧
        f.damageCausedByVictimIntent = .established := by
  simp [art1174VictimIntentExemption, FactStatus.and_eq_established_iff]

theorem art1174_victim_intent_negated_iff (f : VictimIntentFacts) :
    art1174VictimIntentExemption.expected f = .negated ↔
      f.victimIntent = .negated ∨
        f.damageCausedByVictimIntent = .negated := by
  simp [art1174VictimIntentExemption, and_negated_iff]

theorem art1174_edges :
    art1174VictimIntentExemption.expected ⟨.established, .established⟩ = .established ∧
    art1174VictimIntentExemption.expected ⟨.established, .negated⟩ = .negated ∧
    art1174VictimIntentExemption.expected ⟨.negated, .established⟩ = .negated ∧
    art1174VictimIntentExemption.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第一千一百七十五条：第三人原因与第三人侵权责任 -/

@[legal_model] structure ThirdPartyCauseFacts where
  /-- 发生损害。 -/
  damageOccurs : FactStatus
  /-- 损害系因第三人造成。 -/
  damageCausedByThirdParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1175ThirdPartyLiability :
    LegalModel (ThirdPartyCauseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1175 "1"
       "损害是因第三人造成的，第三人应当承担侵权责任。"
     methods := [.literal]
     conclusion := "损害是因第三人造成的，第三人应当承担侵权责任；须有损害且损害系因第三人造成。"
     scopeNote := "只核第1175条第三人责任的成立；第三人与其他主体是否存在共同侵权、分别侵权或安全保障义务等另行判断，不由本条直接免除其他主体责任。"
     externalFacts := ["是否发生损害，损害是否因第三人造成。"] },
   fun f =>
     f.damageOccurs.and f.damageCausedByThirdParty⟩

theorem art1175_third_party_exact (f : ThirdPartyCauseFacts) :
    art1175ThirdPartyLiability.expected f =
      f.damageOccurs.and f.damageCausedByThirdParty := rfl

theorem art1175_third_party_iff (f : ThirdPartyCauseFacts) :
    art1175ThirdPartyLiability.expected f = .established ↔
      f.damageOccurs = .established ∧
        f.damageCausedByThirdParty = .established := by
  simp [art1175ThirdPartyLiability, FactStatus.and_eq_established_iff]

theorem art1175_third_party_negated_iff (f : ThirdPartyCauseFacts) :
    art1175ThirdPartyLiability.expected f = .negated ↔
      f.damageOccurs = .negated ∨
        f.damageCausedByThirdParty = .negated := by
  simp [art1175ThirdPartyLiability, and_negated_iff]

theorem art1175_edges :
    art1175ThirdPartyLiability.expected ⟨.established, .established⟩ = .established ∧
    art1175ThirdPartyLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art1175ThirdPartyLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art1175ThirdPartyLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第一千一百七十八条：其他法定免责或减责规定的适用 -/

@[legal_model] structure OtherStatutoryDefencesFacts where
  /-- 本法和其他法律规定不承担责任的情形。 -/
  lawProvidesExemption : FactStatus
  /-- 本法和其他法律规定减轻责任的情形。 -/
  lawProvidesMitigation : FactStatus
  deriving DecidableEq, Repr

/-- 两个分量分别记录其他法定不承担责任规定与法定减轻责任规定是否适用。 -/
@[legal_model] def art1178OtherStatutoryDefences :
    LegalModel (OtherStatutoryDefencesFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1178 "1"
       "本法和其他法律对不承担责任或者减轻责任的情形另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "本法和其他法律对不承担责任或者减轻责任的情形另有规定的，依照其规定；第一分量记录法定免责规定适用，第二分量记录法定减轻责任规定适用。"
     scopeNote := "只核其他法定免责或减责规定是否另有规定并适用；具体法律条文、构成要件及与侵权责任一般规则的关系由外部规范或审理者核定。"
     externalFacts := ["本法或其他法律是否规定不承担责任的情形，是否规定减轻责任的情形。"] },
   fun f => (f.lawProvidesExemption, f.lawProvidesMitigation)⟩

theorem art1178_statutory_defences_exact (f : OtherStatutoryDefencesFacts) :
    art1178OtherStatutoryDefences.expected f =
      (f.lawProvidesExemption, f.lawProvidesMitigation) := rfl

theorem art1178_exemption_iff (f : OtherStatutoryDefencesFacts) :
    (art1178OtherStatutoryDefences.expected f).1 = .established ↔
      f.lawProvidesExemption = .established := by
  simp [art1178OtherStatutoryDefences]

theorem art1178_exemption_negated_iff (f : OtherStatutoryDefencesFacts) :
    (art1178OtherStatutoryDefences.expected f).1 = .negated ↔
      f.lawProvidesExemption = .negated := by
  simp [art1178OtherStatutoryDefences]

theorem art1178_mitigation_iff (f : OtherStatutoryDefencesFacts) :
    (art1178OtherStatutoryDefences.expected f).2 = .established ↔
      f.lawProvidesMitigation = .established := by
  simp [art1178OtherStatutoryDefences]

theorem art1178_mitigation_negated_iff (f : OtherStatutoryDefencesFacts) :
    (art1178OtherStatutoryDefences.expected f).2 = .negated ↔
      f.lawProvidesMitigation = .negated := by
  simp [art1178OtherStatutoryDefences]

theorem art1178_edges :
    (art1178OtherStatutoryDefences.expected ⟨.established, .negated⟩).1 = .established ∧
    (art1178OtherStatutoryDefences.expected ⟨.negated, .established⟩).2 = .established ∧
    (art1178OtherStatutoryDefences.expected ⟨.negated, .negated⟩).1 = .negated ∧
    (art1178OtherStatutoryDefences.expected ⟨.undetermined, .established⟩).1 = .undetermined := by
  decide

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art1173Mitigation.reading.source.provision.article.base,
        art1173Mitigation.reading.source.provision.paragraph),
      (art1174VictimIntentExemption.reading.source.provision.article.base,
        art1174VictimIntentExemption.reading.source.provision.paragraph),
      (art1175ThirdPartyLiability.reading.source.provision.article.base,
        art1175ThirdPartyLiability.reading.source.provision.paragraph),
      (art1178OtherStatutoryDefences.reading.source.provision.article.base,
        art1178OtherStatutoryDefences.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1173, "1"), (1174, "1"), (1175, "1"), (1178, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.Tort.MitigationAndExemptions
