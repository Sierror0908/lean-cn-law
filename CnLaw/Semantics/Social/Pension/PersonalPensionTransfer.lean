import CnLaw.Generated.Social.PersonalPensionMeasures

/-!
人社部发〔2022〕70号。金额单位为分，限定同一参加人、同一自然年度。
各环节独立核验。通过某一限制不等于已获准办理全部业务。
-/

namespace CnLaw.Semantics.PersonalPensionTransfer

/-- 第八、九条。本版上限，次年另起账。 -/
def cap : Nat := 1_200_000

/-- 第三十条前句。只查拟办理当日该账户是否发生缴存。 -/
def changeAllowed (depositedToday : Option Bool) : Option Bool :=
  depositedToday.map (!·)

inductive OriginalBusiness where
  | deposit | invest | withdraw

/-- 第三十条后句。仅适用于原账户列举业务，不包括换户所需的资产转移。 -/
def originalAllowed (changing : Option Bool) (_ : OriginalBusiness) : Option Bool :=
  changing.map (!·)

theorem change_missing_iff (today : Option Bool) :
    changeAllowed today = none ↔ today = none := by cases today <;> simp [changeAllowed]

theorem change_restricted (today : Bool) :
    changeAllowed (some today) = some (!today) := rfl

theorem original_missing (op : OriginalBusiness) : originalAllowed none op = none := rfl

theorem original_restricted (changing : Bool) (op : OriginalBusiness) :
    originalAllowed (some changing) op = some (!changing) := rfl

/-- 第十一、二十八、二十九条。完成手续由外部核定，累计额含原行在内，
不取账户余额。平台传给新行的剩余额度必须与累计额相符，否则待核。 -/
def carry (completed : Option Bool) (paid reported : Option Nat) : Option Nat :=
  match completed, paid, reported with
  | some true, some p, some r => if p + r = cap then some r else none
  | _, _, _ => none

theorem carry_iff (done p r x) :
    carry done p r = some x ↔
      done = some true ∧ r = some x ∧ ∃ n, p = some n ∧ n + x = cap := by
  cases done with
  | none => simp [carry]
  | some b =>
    cases b <;> cases p <;> cases r <;> simp [carry]
    omega

theorem carry_pending (done p r) :
    carry done p r = none ↔
      ¬ (done = some true ∧ ∃ n x, p = some n ∧ r = some x ∧ n + x = cap) := by
  cases h : carry done p r with
  | none =>
    simp only [true_iff]
    rintro ⟨hd, n, x, hp, hr, hx⟩
    simp [hd, hp, hr, carry, hx] at h
  | some x =>
    obtain ⟨hd, hr, n, hp, hx⟩ := (carry_iff ..).mp h
    simp [hd, hr, hp, hx]

theorem carry_exact (p : Nat) (h : p ≤ cap) :
    carry (some true) (some p) (some (cap - p)) = some (cap - p) :=
  (carry_iff ..).mpr ⟨rfl, rfl, p, rfl, by omega⟩

theorem no_reset (p r : Nat) (h : 0 < p) :
    carry (some true) (some p) (some r) ≠ some cap := by
  simp [carry_iff]
  omega

inductive Result where
  | accepted (remaining : Nat)
  | warnAndReject
  deriving Repr, DecidableEq

/-- 第二十六条。核验办结后的单笔新缴存。零金额视为无效请求，留待核实。 -/
def assess (done : Option Bool) (paid reported amount : Option Nat) : Option Result := do
  let r ← carry done paid reported
  let a ← amount
  if a = 0 then none
  else if a ≤ r then some (.accepted (r - a)) else some .warnAndReject

theorem assess_pending (done p r a) :
    assess done p r a = none ↔ carry done p r = none ∨ a = none ∨ a = some 0 := by
  unfold assess
  cases carry done p r <;> cases a <;> simp
  split <;> simp <;> omega

theorem accepted_iff (done p r a left) :
    assess done p r a = some (.accepted left) ↔
      done = some true ∧ ∃ n x, p = some n ∧ a = some x ∧ 0 < x ∧
        r = some (x + left) ∧ n + x + left = cap := by
  unfold assess
  cases h : carry done p r with
  | none =>
    rw [carry_pending] at h
    simp
    grind
  | some y =>
    obtain ⟨hd, hr, n, hp, hn⟩ := (carry_iff ..).mp h
    cases a <;> simp [hd, hr, hp]
    split <;> simp <;> omega

theorem reject_iff (done p r a) :
    assess done p r a = some .warnAndReject ↔
      ∃ y x, carry done p r = some y ∧ a = some x ∧ y < x := by
  unfold assess
  cases carry done p r <;> cases a <;> simp
  omega

theorem exact_limit (p r : Nat) (h : p + r = cap) (pos : 0 < r) :
    assess (some true) (some p) (some r) (some r) = some (.accepted 0) := by
  simp [assess, carry, h]
  omega

theorem one_fen_over (p r : Nat) (h : p + r = cap) :
    assess (some true) (some p) (some r) (some (r + 1)) = some .warnAndReject := by
  simp [assess, carry, h]

open CnLaw.Generated.PersonalPensionMeasures in
theorem provisions_pinned :
    statute.effectiveDate = "2022-10-26" ∧ sec_11.hasPath [2] = true ∧
    [sec_8, sec_9, sec_11, sec_26, sec_28, sec_29, sec_30].all
      (fun sec => sec.hasPath [1]) = true := by decide

theorem transfer_example :
    carry (some true) (some 900_000) (some 300_000) = some 300_000 ∧
    assess (some true) (some 900_000) (some 300_000) (some 300_000) = some (.accepted 0) ∧
    assess (some true) (some 900_000) (some 300_000) (some 300_100) = some .warnAndReject := by
  decide

end CnLaw.Semantics.PersonalPensionTransfer
