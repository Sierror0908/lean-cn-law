import CnLaw.Kernel.RulePair

/-!
《中华人民共和国反不正当竞争法》（2025 年修订，2025-10-15 施行）第 39 条。
全国法 Economic.S016 第 39 条（i_67、i_68）。仅分配涉嫌侵权人的证明责任。
-/
namespace CnLaw.Semantics.TradeSecretBurdens

open CnLaw.RulePair

/-- 针对同一权利主张和涉嫌侵权人。证据字段表示权利人的相应举证达到门槛。 -/
structure Evidence where
  /-- 适用本版本的侵犯商业秘密民事审判程序。 -/
  inScope : Bool
  /-- 初步证据合理表明商业秘密被侵犯。 -/
  reasonableShowing : Bool
  /-- 初步证据证明已对所主张的商业秘密采取保密措施。 -/
  measures : Bool
  channel : Bool
  opportunity : Bool
  /-- 涉嫌侵权人使用的信息与该商业秘密实质上相同。 -/
  substantiallySame : Bool
  disclosed : Bool
  used : Bool
  disclosureRisk : Bool
  useRisk : Bool
  /-- 其他证据表明商业秘密被该涉嫌侵权人侵犯。 -/
  otherInfringement : Bool

inductive Burden where
  | disproveTradeSecretStatus
  | proveNoInfringingAct

def alternatives (e : Evidence) : Bool :=
  e.disclosed || e.used || e.disclosureRisk || e.useRisk || e.otherInfringement

def conductEvidence (e : Evidence) : Bool :=
  ((e.channel || e.opportunity) && e.substantiallySame) || alternatives e

def rule (b : Burden) : Rule Evidence Burden where
  applies e := e.reasonableShowing && match b with
    | .disproveTradeSecretStatus => e.measures
    | .proveNoInfringingAct => conductEvidence e
  blocked e := !e.inScope
  effect := b

/-- 左为属性，右为行为。两项证明责任可并存，无排他或优先关系。 -/
def allocate (e : Evidence) : Result :=
  assess (rule .disproveTradeSecretStatus) (rule .proveNoInfringingAct) e
    (fun _ _ => false) .neither

theorem outside_or_missing_showing (e : Evidence)
    (h : e.inScope = false ∨ e.reasonableShowing = false) :
    allocate e = .noEffect := by
  rcases h with h | h <;> simp [allocate, assess, Rule.active, rule, h]

/-- 共同门槛满足时，逐项给出全部四种分配的充要条件。 -/
theorem allocation_iff (e : Evidence) (s : e.inScope = true) (p : e.reasonableShowing = true) :
    (allocate e = .noEffect ↔ e.measures = false ∧ conductEvidence e = false) ∧
    (allocate e = .onlyLeft ↔ e.measures = true ∧ conductEvidence e = false) ∧
    (allocate e = .onlyRight ↔ e.measures = false ∧ conductEvidence e = true) ∧
    (allocate e = .compatible ↔ e.measures = true ∧ conductEvidence e = true) := by
  cases m : e.measures <;> cases c : conductEvidence e <;>
    simp [allocate, assess, Rule.active, rule, s, p, m, c]

/-- 无第二、三项证据时，获取途径和所用信息实质相同缺一不可。 -/
theorem access_test (e : Evidence) (h : alternatives e = false) :
    conductEvidence e = true ↔
      (e.channel = true ∨ e.opportunity = true) ∧ e.substantiallySame = true := by
  simp [conductEvidence, h]

theorem alternative_suffices (e : Evidence)
    (h : e.disclosed = true ∨ e.used = true ∨ e.disclosureRisk = true ∨
      e.useRisk = true ∨ e.otherInfringement = true) : conductEvidence e = true := by
  simp [conductEvidence, alternatives, or_assoc, h]

/-- 对任意仅转移属性举证的记录，补足获取机会和实质相同即两项并存。 -/
theorem supplement_opportunity (e : Evidence) (h : allocate e = .onlyLeft) :
    allocate { e with opportunity := true, substantiallySame := true } = .compatible := by
  cases s : e.inScope <;> cases p : e.reasonableShowing <;>
    cases m : e.measures <;> cases c : conductEvidence e <;>
    simp [allocate, assess, Rule.active, rule, s, p, m, c] at h
  simp [allocate, assess, Rule.active, rule, conductEvidence]

/-- 共同门槛满足后，仅改变保密措施和使用风险证据即可分别见证两个方向的不蕴含。 -/
theorem independent :
    (∃ e, allocate e = .onlyLeft) ∧ (∃ e, allocate e = .onlyRight) := by
  let base : Evidence :=
    { inScope := true, reasonableShowing := true, measures := false,
      channel := false, opportunity := false, substantiallySame := false,
      disclosed := false, used := false, disclosureRisk := false, useRisk := false,
      otherInfringement := false }
  exact ⟨⟨{ base with measures := true }, rfl⟩, ⟨{ base with useRisk := true }, rfl⟩⟩

end CnLaw.Semantics.TradeSecretBurdens
