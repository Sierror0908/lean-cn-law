import CnLaw.Generated.CivilCommercial.CompanyLaw.Part002
import Std

/-!
《中华人民共和国公司法》第227条（2023年12月29日修订，2024年7月1日起施行）。
https://jiangsu.chinatax.gov.cn/art/2023/12/29/art_23636_979.html
仅核验增资前的优先机会。股东名册完整、每人一行，身份按位置对应。
同等条件、无特别发行限制及例外文件的效力均由外部核定。
-/
namespace CnLaw.Semantics.CompanyCapitalIncrease

open CnLaw.Generated.CompanyLaw

theorem source_locations_exist : sec_227.live "1" ∧ sec_227.live "2" := by decide

/-- 认缴额为实缴与未缴之和，单位为分。 -/
structure Contribution where
  paid : Nat
  unpaid : Nat

inductive Increase where
  | limited (unanimousDeparture : Bool)
  | newShares (charterGrants meetingGrants : Bool)

inductive Outcome where
  | quotas (fen : List Rat)
  | byAgreement
  | noPriority
  | byCharter
  | byMeeting
  | byBoth
  deriving DecidableEq, Repr

/-- 两款共用的研究范围。实缴总额正值等条件不据此推为第二款法定要件。 -/
def InScope (equalTerms unrestricted : Bool) (amount : Nat) (rows : List Contribution) : Prop :=
  equalTerms ∧ unrestricted ∧ 0 < amount ∧ 0 < (rows.map Contribution.paid).sum

instance (e u : Bool) (a : Nat) (xs : List Contribution) : Decidable (InScope e u a xs) := by
  unfold InScope
  infer_instance

def quotas (amount : Nat) (paid : List Nat) : List Rat :=
  paid.map fun (p : Nat) => (amount : Rat) * p / paid.sum

/-- none 表示范围外。全体股东另约时不推断约定内容，股份公司只识别赋权来源。 -/
def assess (e u : Bool) (a : Nat) (xs : List Contribution) (kind : Increase) : Option Outcome :=
  if InScope e u a xs then
    some (match kind with
      | .limited false => .quotas (quotas a (xs.map Contribution.paid))
      | .limited true => .byAgreement
      | .newShares false false => .noPriority
      | .newShares true false => .byCharter
      | .newShares false true => .byMeeting
      | .newShares true true => .byBoth)
  else none

variable {e u : Bool} {a : Nat} {xs : List Contribution}

theorem outside_iff (kind : Increase) :
    assess e u a xs kind = none ↔
      e = false ∨ u = false ∨ a = 0 ∨ (xs.map Contribution.paid).sum = 0 := by
  cases e <;> cases u <;> simp [assess, InScope] <;> omega

theorem empty_roster (kind : Increase) : assess e u a [] kind = none := by
  simp [assess, InScope]

theorem limited_iff (departure : Bool) (q : List Rat) :
    assess e u a xs (.limited departure) = some (.quotas q) ↔
      InScope e u a xs ∧ departure = false ∧ q = quotas a (xs.map Contribution.paid) := by
  cases departure <;> by_cases h : InScope e u a xs <;> simp [assess, h, eq_comm]

theorem agreement_iff (departure : Bool) :
    assess e u a xs (.limited departure) = some .byAgreement ↔
      InScope e u a xs ∧ departure = true := by
  cases departure <;> by_cases h : InScope e u a xs <;> simp [assess, h]

theorem new_share_sources (h : InScope e u a xs) (c m : Bool) :
    (assess e u a xs (.newShares c m) = some .noPriority ↔ c = false ∧ m = false) ∧
    (assess e u a xs (.newShares c m) = some .byCharter ↔ c = true ∧ m = false) ∧
    (assess e u a xs (.newShares c m) = some .byMeeting ↔ c = false ∧ m = true) ∧
    (assess e u a xs (.newShares c m) = some .byBoth ↔ c = true ∧ m = true) := by
  cases c <;> cases m <;> simp [assess, h]

theorem unpaid_invariant (kind : Increase) (ys : List Contribution)
    (same : xs.map Contribution.paid = ys.map Contribution.paid) :
    assess e u a xs kind = assess e u a ys kind := by
  simp [assess, InScope, same]

private theorem weighted_sum (n d : Rat) (ps : List Nat) :
    (ps.map fun (p : Nat) => n * p / d).sum = n * ps.sum / d := by
  induction ps with
  | nil => simp [Rat.div_def]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, Rat.natCast_add, Rat.mul_add,
      Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem quotas_conserved {q : List Rat}
    (h : assess e u a xs (.limited false) = some (.quotas q)) :
    q.sum = (a : Rat) ∧ q.length = xs.length := by
  obtain ⟨hs, _, rfl⟩ := (limited_iff false q).mp h
  refine ⟨?_, by simp [quotas]⟩
  apply Eq.trans (weighted_sum a _ _)
  exact Rat.mul_div_cancel ((not_congr Rat.natCast_eq_zero_iff).mpr (Nat.ne_of_gt hs.2.2.2))

theorem individual_quota {q : List Rat}
    (h : assess e u a xs (.limited false) = some (.quotas q)) (i : Nat) (hi : i < xs.length) :
    ∃ r : Rat, q[i]? = some r ∧ r * (xs.map Contribution.paid).sum = (a : Rat) * xs[i].paid := by
  obtain ⟨hs, _, rfl⟩ := (limited_iff false q).mp h
  refine ⟨(a : Rat) * xs[i].paid / (xs.map Contribution.paid).sum, ?_, ?_⟩
  · simp [quotas, List.getElem?_eq_getElem hi]
  · exact Rat.div_mul_cancel ((not_congr Rat.natCast_eq_zero_iff).mpr (Nat.ne_of_gt hs.2.2.2))

theorem equal_subscriptions :
    let run := assess true true 20000000 [⟨30000000, 70000000⟩, ⟨70000000, 30000000⟩]
    run (.limited false) = some (.quotas [6000000, 14000000]) ∧
    run (.newShares false false) = some .noPriority := by decide +kernel

theorem fractional_fen :
    assess true true 1 [⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩] (.limited false) =
      some (.quotas [0, 1/3, 2/3]) := by decide +kernel

end CnLaw.Semantics.CompanyCapitalIncrease
