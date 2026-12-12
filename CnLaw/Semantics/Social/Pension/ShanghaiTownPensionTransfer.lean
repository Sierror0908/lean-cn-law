import CnLaw.Semantics.Social.Pension.ShanghaiResidentPensionSubsidy

/-!
沪人社规〔2024〕4号十（二）。复用同一通知的版本窗口。
只核算经核定的缴费期，月份在同一时间轴上编号。到龄事实由经办核定，
不从累计缴费期推算。未办妥或期间有重复时不输出合并结果。
-/

namespace CnLaw.Semantics.ShanghaiTownPensionTransfer

open ShanghaiResidentPensionSubsidy (withinVersion)

structure Record where
  day : Std.Time.PlainDate
  insuredInShanghai : Bool
  toResident : Bool
  reachedPensionAge : Bool
  completedOnApplication : Bool
  townMonths : List Nat
  residentMonths : List Nat

/-- 只刻画本项申请的适用前提，不据此自动转入。 -/
def mayApply (r : Record) : Prop :=
  withinVersion r.day ∧ r.insuredInShanghai = true ∧ r.toResident = true ∧
    r.reachedPensionAge = true ∧ r.townMonths ≠ []

instance (r : Record) : Decidable (mayApply r) := inferInstanceAs (Decidable (_ ∧ _))

structure Credit where
  residentMonths : Nat
  townPoolTransferFen : Nat
  deriving DecidableEq, Repr

def combine (r : Record) : Option Credit :=
  if mayApply r ∧ r.completedOnApplication = true ∧ (r.townMonths ++ r.residentMonths).Nodup then
    some ⟨r.townMonths.length + r.residentMonths.length, 0⟩
  else none

theorem none_iff (r : Record) :
    combine r = none ↔ ¬ withinVersion r.day ∨ r.insuredInShanghai = false ∨
      r.toResident = false ∨ r.reachedPensionAge = false ∨ r.townMonths = [] ∨
      r.completedOnApplication = false ∨ ¬ (r.townMonths ++ r.residentMonths).Nodup := by
  unfold combine mayApply
  split <;> grind

theorem credit_iff (r : Record) (months fen : Nat) :
    combine r = some ⟨months, fen⟩ ↔
      mayApply r ∧ r.completedOnApplication = true ∧ (r.townMonths ++ r.residentMonths).Nodup ∧
      months = r.townMonths.length + r.residentMonths.length ∧ fen = 0 := by
  simp [combine, and_assoc, eq_comm (a := months), eq_comm (a := fen)]

theorem application_alone (r : Record) (h : mayApply r) :
    mayApply { r with completedOnApplication := false } ∧
      combine { r with completedOnApplication := false } = none :=
  ⟨h, by simp [combine]⟩

theorem overlap (r : Record) (month : Nat)
    (ht : month ∈ r.townMonths) (hr : month ∈ r.residentMonths) :
    combine r = none := by
  have hn : ¬ (r.townMonths ++ r.residentMonths).Nodup :=
    fun h => (List.nodup_append.mp h).2.2 month ht month hr rfl
  simp [combine, hn]

theorem no_prior_resident_months (r : Record) (h : mayApply r)
    (hc : r.completedOnApplication = true) (ht : r.townMonths.Nodup) :
    combine { r with residentMonths := [] } = some ⟨r.townMonths.length, 0⟩ := by
  exact (credit_iff _ _ _).mpr ⟨h, hc, by simpa using ht, rfl, rfl⟩

theorem no_one_fen_transfer (r : Record) (months : Nat) :
    combine r ≠ some ⟨months, 1⟩ := by simp [credit_iff]

def exampleRecord : Record :=
  ⟨⟨2026, 12, 12, by decide⟩, true, true, true, true, List.range' 0 96, List.range' 96 84⟩

theorem eight_plus_seven : combine exampleRecord = some ⟨180, 0⟩ := by
  apply (credit_iff _ _ _).mpr
  refine ⟨by decide, rfl, ?_, by simp [exampleRecord], rfl⟩
  change (List.range' 0 96 ++ List.range' (0 + 1 * 96) 84).Nodup
  rw [List.range'_append]
  exact List.nodup_range'

theorem version_matches_corpus :
    [20240430, 20240501, 20290430, 20290501].map (fun day =>
      (CorpusPosition.pinAt "shanghai_resident_pension_implementation" day ⟨0, 0⟩ [10, 2]).isSome)
      = [false, true, true, false] := by decide

end CnLaw.Semantics.ShanghaiTownPensionTransfer
