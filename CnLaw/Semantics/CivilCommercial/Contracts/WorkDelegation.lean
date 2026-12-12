import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part003

/-!
《中华人民共和国民法典》第772、773条（2021-01-01施行）。一般承揽，逐项输入
已经认定的工作性质及约定范围。只判断本款解除事由，不判断是否已行使解除权。
-/
namespace CnLaw.Semantics.WorkDelegation

open Generated.CivilCodeContracts

def ownResources : Loc := ⟨sec_772, "1", some 0⟩
def principalTransfer : Loc := ⟨sec_772, "2", some 1⟩
def auxiliaryTransfer : Loc := ⟨sec_773, "1", some 0⟩

theorem sources_in_force :
    ownResources.inForce ∧ principalTransfer.inForce ∧ auxiliaryTransfer.inForce := by
  decide

/-- 另约可仅改变设备等要求，也可能已包含对本项交第三人完成的同意。 -/
inductive Terms where
  | statutory
  | resourcesOnly
  | authorizesTransfer
  deriving DecidableEq, Repr

inductive Kind where
  | principal
  | auxiliary
  deriving DecidableEq, Repr

structure Work where
  kind : Kind
  terms : Terms
  separateConsent : Bool
  delegated : Bool
  deriving Repr

/-- 第772条第一款的默认要求是否适用。另行同意若也改变该要求，应先计入 terms。 -/
def requiresOwnResources (w : Work) : Bool :=
  w.kind == .principal && w.terms == .statutory

def hasConsent (w : Work) : Bool :=
  w.terms == .authorizesTransfer || w.separateConsent

/-- 仅检查这两条下的交由第三人完成许可。 -/
def mayDelegate (w : Work) : Bool :=
  w.kind == .auxiliary || hasConsent w

/-- 承揽人就第三人完成的成果向定作人负责的依据。 -/
def responsibility (w : Work) : Option Loc :=
  if w.delegated then
    some (match w.kind with
      | .principal => principalTransfer
      | .auxiliary => auxiliaryTransfer)
  else none

def mayRescind (works : List Work) : Bool :=
  works.any fun w => w.delegated && !mayDelegate w

theorem own_resources_iff (w : Work) :
    requiresOwnResources w = true ↔ w.kind = .principal ∧ w.terms = .statutory := by
  simp [requiresOwnResources]

theorem permission_iff (w : Work) :
    mayDelegate w = true ↔ w.kind = .auxiliary ∨
      w.terms = .authorizesTransfer ∨ w.separateConsent = true := by
  simp [mayDelegate, hasConsent]

theorem rescission_iff (works : List Work) :
    mayRescind works = true ↔ ∃ w ∈ works, w.kind = .principal ∧
      w.delegated = true ∧ w.terms ≠ .authorizesTransfer ∧ w.separateConsent = false := by
  unfold mayRescind
  rw [List.any_eq_true]
  apply exists_congr
  intro w
  cases w with
  | mk k t c d => cases k <;> simp [mayDelegate, hasConsent]

theorem no_rescission_iff (works : List Work) :
    mayRescind works = false ↔ ∀ w ∈ works, w.kind = .principal →
      w.delegated = true → hasConsent w = true := by
  rw [← Bool.not_eq_true, rescission_iff]
  simp [hasConsent]
  constructor
  · intro hn w hw hk hd
    by_cases ht : w.terms = .authorizesTransfer
    · exact .inl ht
    · exact .inr (hn w hw hk hd ht)
  · intro hn w hw hk hd ht
    exact (hn w hw hk hd).resolve_left ht

theorem empty_no_rescission : mayRescind [] = false := rfl

/-- 任意位置的单项擅转即足够，其他项目不能抵消。 -/
theorem one_suffices (before after : List Work) (w : Work)
    (hk : w.kind = .principal) (hd : w.delegated = true) (hc : hasConsent w = false) :
    mayRescind (before ++ w :: after) = true := by
  apply rescission_iff _ |>.mpr
  exact ⟨w, by simp, hk, hd, by simpa [hasConsent] using hc⟩

/-- 按输入顺序保留每一项责任依据，包括重复项目。 -/
theorem responsibility_at (works : List Work) (i : Nat) (h : i < works.length) :
    (works.map responsibility)[i]'(by simpa using h) =
      if works[i].delegated then
        some (if works[i].kind = .principal then principalTransfer else auxiliaryTransfer)
      else none := by
  rw [List.getElem_map]
  unfold responsibility
  cases works[i].kind <;> rfl

theorem liability_count (works : List Work) :
    (works.filterMap responsibility).length = (works.filter Work.delegated).length := by
  induction works with
  | nil => rfl
  | cons w ws ih =>
    cases hd : w.delegated <;> simp [responsibility, hd, ih]

theorem packaging_then_processing :
    let packing : Work := ⟨.auxiliary, .statutory, false, true⟩
    let machining : Work := ⟨.principal, .resourcesOnly, false, true⟩
    mayRescind [packing] = false ∧ mayRescind [packing, machining] = true ∧
    [packing, machining].filterMap responsibility = [auxiliaryTransfer, principalTransfer] ∧
    mayRescind [packing, { machining with terms := .authorizesTransfer }] = false := by
  decide

end CnLaw.Semantics.WorkDelegation
