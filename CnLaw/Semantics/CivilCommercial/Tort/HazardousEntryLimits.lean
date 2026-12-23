import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 高度危险区域的未经许可进入与法定赔偿限额

《中华人民共和国民法典》侵权责任编第八章第1243、1244条（2020年5月28日通过，
2021年1月1日起施行）。第1243条核对管理人可否减轻或者不承担责任。
第1244条另以已认定的高度危险责任为前提，核对法定限额能否适用。
两者分别判断，不能从可予减免直接推断最终责任或赔偿数额。
-/

namespace CnLaw.Semantics.CivilCommercial.Tort.HazardousEntryLimits

open CnLaw CnLaw.Organization

/-! ## 第1243条　进入同一区域受损与管理人的两项举证 -/

/-- 固定一名进入者、一次进入、同一区域和同一管理人。两类区域可以重合。 -/
@[legal_model] structure Entry where
  activityArea : FactStatus
  storageArea : FactStatus
  /-- 进入者确实进入该区域。 -/
  entered : FactStatus
  /-- 许可覆盖该人本次进入，否定才表示未经许可。 -/
  permitted : FactStatus
  /-- 该人因本次进入该区域受到损害。 -/
  injuryOnEntry : FactStatus
  /-- 管理人能够证明已采取足够安全措施。 -/
  safetyProved : FactStatus
  /-- 同一管理人能够证明已尽到充分警示义务。 -/
  warningProved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1243Relief : LegalModel (Entry → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1243 "1"
       "未经许可进入高度危险活动区域或者高度危险物存放区域受到损害，管理人能够证明已经采取足够安全措施并尽到充分警示义务的，可以减轻或者不承担责任。"
     methods := [.literal]
     conclusion := "未经许可进入两类区域之一受到损害，管理人能够证明已采取足够安全措施并尽到充分警示义务的，可以减轻或者不承担责任。"
     scopeNote := "仅判断本条减免的裁量条件。未能证明和仍待审查分别输入否定与待核。不确定基础责任、裁量选择或减轻幅度。"
     externalFacts := ["区域性质、本次进入和许可范围、进入受损的关联", "管理人就安全措施与警示义务的两项举证结果"] },
   fun f =>
     let area : FactStatus := f.activityArea.or f.storageArea
     let unauthorized : FactStatus := f.entered.and f.permitted.not
     let safeguards : FactStatus := f.safetyProved.and f.warningProved
     area.and (unauthorized.and (f.injuryOnEntry.and safeguards))⟩

theorem relief_iff (f : Entry) :
    art1243Relief.expected f = .established ↔
      (f.activityArea = .established ∨ f.storageArea = .established) ∧
      (f.entered = .established ∧ f.permitted = .negated) ∧
      f.injuryOnEntry = .established ∧
      f.safetyProved = .established ∧ f.warningProved = .established := by
  simp only [art1243Relief, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem relief_negated_iff (f : Entry) :
    art1243Relief.expected f = .negated ↔
      (f.activityArea = .negated ∧ f.storageArea = .negated) ∨
      (f.entered = .negated ∨ f.permitted = .established) ∨
      f.injuryOnEntry = .negated ∨
      f.safetyProved = .negated ∨ f.warningProved = .negated := by
  simp only [art1243Relief, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 其余条件成立时，两项证明互不替代。任一项已被否定，即使另一项待核也不满足本条。 -/
theorem both_proofs (safety warning : FactStatus) :
    art1243Relief.expected
      ⟨.established, .undetermined, .established, .negated, .established, safety, warning⟩ =
      safety.and warning := by
  cases safety <;> cases warning <;> decide

/-- 确认系存放区域即可满足区域要件，许可待核时不能直接认定未经许可。 -/
theorem permission_boundary (activity permission : FactStatus) :
    art1243Relief.expected
      ⟨activity, .established, .established, permission, .established, .established, .established⟩ =
      permission.not := by
  cases activity <;> cases permission <;> decide

theorem area_boundary (a b : FactStatus) :
    art1243Relief.expected
      ⟨a, b, .established, .negated, .established, .established, .established⟩ = a.or b := by
  cases a <;> cases b <;> decide

/-! ## 第1244条　责任基础、法定限额和行为人过错 -/

@[legal_model] structure LimitFacts where
  /-- 就本项损害承担高度危险责任，已考虑个案中的减免结果。 -/
  bearsLiability : FactStatus
  /-- 法律为此类赔偿规定了限额，尚未考虑本条行为人过错例外。 -/
  statutoryLimit : FactStatus
  /-- 仅指行为人的故意。 -/
  actorIntent : FactStatus
  /-- 仅指行为人的重大过失。 -/
  actorGrossNegligence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1244Limit : LegalModel (LimitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1244 "1"
       "承担高度危险责任，法律规定赔偿限额的，依照其规定，但是行为人有故意或者重大过失的除外。"
     methods := [.literal]
     conclusion := "承担高度危险责任且法律规定赔偿限额的，适用该限额。行为人有故意或者重大过失的除外。"
     scopeNote := "核对该项法定限额能否适用。行为人与受害人的过错分别认定。限额路径不成立不等于免除赔偿责任。"
     externalFacts := ["本项高度危险责任是否成立", "法定限额的依据、对象与范围", "行为人的故意和重大过失"] },
   fun f =>
     let exception : FactStatus := f.actorIntent.or f.actorGrossNegligence
     f.bearsLiability.and (f.statutoryLimit.and exception.not)⟩

theorem limit_iff (f : LimitFacts) :
    art1244Limit.expected f = .established ↔
      f.bearsLiability = .established ∧ f.statutoryLimit = .established ∧
      f.actorIntent = .negated ∧ f.actorGrossNegligence = .negated := by
  simp only [art1244Limit, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem limit_negated_iff (f : LimitFacts) :
    art1244Limit.expected f = .negated ↔
      f.bearsLiability = .negated ∨ f.statutoryLimit = .negated ∨
      f.actorIntent = .established ∨ f.actorGrossNegligence = .established := by
  simp only [art1244Limit, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff]

/-- 任一例外成立就阻却适用该限额，另一项待核也不改变结论。 -/
theorem fault_exception (liable law other : FactStatus) :
    art1244Limit.expected ⟨liable, law, .established, other⟩ = .negated ∧
    art1244Limit.expected ⟨liable, law, other, .established⟩ = .negated := by
  cases liable <;> cases law <;> cases other <;> decide

/-- 同样符合第1243条的裁量条件，第1244条仍取决于是否实际承担责任。
这里另假定有限额且行为人两项过错均已排除。 -/
theorem separate_decisions (liable : FactStatus) :
    (art1243Relief.expected
      ⟨.established, .negated, .established, .negated, .established, .established, .established⟩,
     art1244Limit.expected ⟨liable, .established, .negated, .negated⟩) =
      (.established, liable) := by
  cases liable <;> decide

/-! ## 单项固定上限的试算（单位为分） -/

/-- 两个金额须同属一个赔偿项目并使用同一计量口径。没有结果时仍须查看限额适用状态。 -/
@[legal_model] def art1244CappedAmount :
    LegalModel (LimitFacts → Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2021-01-01"⟩ 1244 "1"
       "承担高度危险责任，法律规定赔偿限额的，依照其规定，但是行为人有故意或者重大过失的除外。"
     methods := [.literal]
     conclusion := "对已确认适用的单项固定赔偿上限，按核定的限额前金额与该上限中的较小值试算。"
     scopeNote := "仅输出在本项限额下算得的金额。限额不适用、适用性待核或金额缺失时均不输出，不推断其他路径下的赔偿额。"
     assumptions := ["外部法律已给出同一赔偿项目的固定上限，两数均以分计。多项分配、阶梯限额和其他计量单位另核。"]
     externalFacts := ["高度危险责任、限额依据及行为人过错", "考虑其余应适用规则后、施加本项上限前的金额", "本项法定上限数额"] },
   fun f amount cap =>
     match art1244Limit.expected f, amount, cap with
     | .established, some a, some c => some (min a c)
     | _, _, _ => none⟩

theorem amount_iff (f : LimitFacts) (amount cap : Option Nat) (result : Nat) :
    art1244CappedAmount.expected f amount cap = some result ↔
      (f.bearsLiability = .established ∧ f.statutoryLimit = .established ∧
       f.actorIntent = .negated ∧ f.actorGrossNegligence = .negated) ∧
      ∃ a c, amount = some a ∧ cap = some c ∧ min a c = result := by
  rw [← limit_iff]
  simp only [art1244CappedAmount]
  generalize art1244Limit.expected f = status
  cases status <;> cases amount <;> cases cap <;> simp

theorem amount_missing_iff (f : LimitFacts) (amount cap : Option Nat) :
    art1244CappedAmount.expected f amount cap = none ↔
      art1244Limit.expected f ≠ .established ∨ amount = none ∨ cap = none := by
  simp only [art1244CappedAmount]
  generalize art1244Limit.expected f = status
  cases status <;> cases amount <;> cases cap <;> simp

theorem amount_bounded (f : LimitFacts) (a c r : Nat)
    (h : art1244CappedAmount.expected f (some a) (some c) = some r) :
    r ≤ a ∧ r ≤ c := by
  obtain ⟨_, x, y, hx, hy, hr⟩ := (amount_iff f _ _ r).mp h
  cases hx
  cases hy
  subst r
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- 上限前一分、恰好达到、超过一分。上限为零及金额缺失另见下例。 -/
theorem one_fen_boundary (n : Nat) :
    let f : LimitFacts := ⟨.established, .established, .negated, .negated⟩
    art1244CappedAmount.expected f (some n) (some (n + 1)) = some n ∧
    art1244CappedAmount.expected f (some (n + 1)) (some (n + 1)) = some (n + 1) ∧
    art1244CappedAmount.expected f (some (n + 2)) (some (n + 1)) = some (n + 1) := by
  simp [art1244CappedAmount, art1244Limit, FactStatus.or, FactStatus.not, FactStatus.and,
    Nat.min_eq_left (Nat.le_succ n), Nat.min_eq_right (Nat.le_succ (n + 1))]

theorem zero_and_unknown :
    let f : LimitFacts := ⟨.established, .established, .negated, .negated⟩
    art1244CappedAmount.expected f (some 0) (some 100) = some 0 ∧
    art1244CappedAmount.expected f (some 100) (some 0) = some 0 ∧
    art1244CappedAmount.expected f none (some 100) = none ∧
    art1244CappedAmount.expected f (some 100) none = none ∧
    art1244CappedAmount.expected ⟨.established, .established, .negated, .undetermined⟩
      (some 100) (some 50) = none ∧
    art1244CappedAmount.expected ⟨.established, .established, .established, .negated⟩
      (some 100) (some 50) = none := by
  decide

example :
    [art1243Relief.reading, art1244Limit.reading, art1244CappedAmount.reading].map
      (fun r => (r.source.provision.article.base, r.source.provision.paragraph)) =
      [(1243, "1"), (1244, "1"), (1244, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.Tort.HazardousEntryLimits
