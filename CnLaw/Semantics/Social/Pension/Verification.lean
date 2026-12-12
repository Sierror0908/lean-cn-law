import CnLaw.Generated.Social.SocialInsuranceHandlingArticle26

/-!
# 基本养老金领取资格核验
《社会保险经办条例》（国务院令第765号，2023-12-01 起施行）第26条。
按阶段记录同一领取人的事实和各阶段触发的法律效果，非同时执行的指令。
仅核验本条依据，不判断其他规范下的暂停发放权限。
-/

namespace CnLaw.Semantics.PensionVerification

/-- 第1款。输入为本轮全部已用方式的结果，方式不限于列举的两种。 -/
inductive Check
  | comparison | selfService | other
  deriving DecidableEq, Repr

structure Attempt where
  method : Check
  confirmed : Option Bool
  deriving Repr

/-- 第2款。未得结论与经调查确认符合资格分开记录。 -/
inductive Finding
  | pending | eligible | ineligible
  deriving DecidableEq, Repr

structure Facts where
  attempts : List Attempt
  suspectedLoss : Option Bool
  continuedReceipt : Option Bool
  finding : Option Finding
  deriving Repr

/-- 各项 none 表示待核，some false 只表示本条相应触发条件未满足。 -/
structure Effects where
  mayEntrustEmployerOrThirdParty : Option Bool
  mustInvestigate : Option Bool
  mustStop : Option Bool
  deriving DecidableEq, Repr

/-- 空记录不构成无法确认。已有肯定结果时，其他方式的失败不推翻它。 -/
def delegation (xs : List Attempt) : Option Bool :=
  if xs.any (fun x => x.confirmed == some true) then some false
  else if xs.isEmpty || xs.any (fun x => x.confirmed.isNone) then none
  else some true

/-- 第2款前句要求涉嫌丧失资格后仍在领取。 -/
def investigation : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- 第2款后句单独依据调查结论，不从核验失败或涉嫌事实推定。 -/
def assess (f : Facts) : Effects :=
  { mayEntrustEmployerOrThirdParty := delegation f.attempts
    mustInvestigate := investigation f.suspectedLoss f.continuedReceipt
    mustStop := match f.finding with
      | some .ineligible => some true
      | some .eligible => some false
      | _ => none }

theorem delegation_iff (xs : List Attempt) :
    delegation xs = some true ↔ xs ≠ [] ∧ ∀ x ∈ xs, x.confirmed = some false := by
  simp [delegation, List.isEmpty_iff, List.any_eq_true]
  split
  · grind
  split
  · grind
  rename_i hTrue hMissing
  simp only [not_or, not_exists, not_and] at hTrue hMissing
  refine iff_of_true rfl ⟨hMissing.1, ?_⟩
  intro x hx
  have ht := hTrue x hx
  have hn := hMissing.2 x hx
  cases h : x.confirmed with
  | none => contradiction
  | some b => cases b <;> simp_all

theorem delegation_pending_iff (xs : List Attempt) :
    delegation xs = none ↔
      (∀ x ∈ xs, x.confirmed ≠ some true) ∧ (xs = [] ∨ ∃ x ∈ xs, x.confirmed = none) := by
  simp [delegation, List.isEmpty_iff, List.any_eq_true]
  (repeat' split) <;> grind

theorem investigation_iff (s c : Option Bool) :
    investigation s c = some true ↔ s = some true ∧ c = some true := by
  cases s <;> cases c <;> simp [investigation] <;> grind [cases Bool]

theorem investigation_pending_iff (s c : Option Bool) :
    investigation s c = none ↔
      (s = none ∨ c = none) ∧ s ≠ some false ∧ c ≠ some false := by
  cases s <;> cases c <;> simp [investigation] <;> grind [cases Bool]

theorem stop_iff (f : Facts) :
    (assess f).mustStop = some true ↔ f.finding = some .ineligible := by
  cases h : f.finding with
  | none => simp [assess, h]
  | some result => cases result <;> simp [assess, h]

theorem stop_pending_iff (f : Facts) :
    (assess f).mustStop = none ↔ f.finding = none ∨ f.finding = some .pending := by
  cases h : f.finding with
  | none => simp [assess, h]
  | some result => cases result <;> simp [assess, h]

theorem suspicion_pending (xs : List Attempt) :
    let result := assess ⟨xs, some true, some true, some .pending⟩
    result.mustInvestigate = some true ∧ result.mustStop = none := by
  exact ⟨rfl, rfl⟩

/-- 验收例：一次自助认证失败，信息比对亦无法确认，无其他事实。 -/
theorem failed_self_service :
    assess ⟨[⟨.selfService, some false⟩, ⟨.comparison, some false⟩], none, none, none⟩ =
      ⟨some true, none, none⟩ := by
  rfl

end CnLaw.Semantics.PensionVerification
