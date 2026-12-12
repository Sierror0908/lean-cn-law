import CnLaw.Generated.Social.LaborDisputeInterp1

/-!
# 劳动争议解释（一）第26条（法释〔2020〕26号，2021-01-01 施行）

仅列出本条指定的诉讼当事人（用人单位一方）。时际适用、单位身份和
分立后单位清单的完整性均由外部核定。清单顺序不表示责任顺位。
-/

namespace CnLaw.Semantics.LaborDisputeParties

/-- 以单位标识区分主体。分立至少产生两个不同单位。 -/
structure Division where
  units : List Nat
  many : 2 ≤ units.length
  distinct : units.Nodup

inductive Finding where
  /-- 承受关系明确，且已查明分立后的实际用人单位。 -/
  | actual (employer : Nat)
  /-- 已认定具体承受劳动权利义务的单位不明确（第2款）。 -/
  | unclear
  /-- 尚无足够事实选择上述分支。 -/
  | pending

inductive Change where
  | merger (result : Nat)
  | division (d : Division) (finding : Finding)

/-- 争议发生与变动的先后关系，按事件而非起诉日期判断。 -/
inductive Timing where
  | before
  | atOrAfter
  | unknown

/-- 第2款在此仅用于第1款的分立前争议。none 表示本模型不给出名单。 -/
def parties : Timing → Change → Option (List Nat)
  | .before, .merger u => some [u]
  | .before, .division d (.actual u) => if u ∈ d.units then some [u] else none
  | .before, .division d .unclear => some d.units
  | _, _ => none

theorem merger_before (u : Nat) : parties .before (.merger u) = some [u] := rfl

theorem actual_only (d : Division) (u : Nat) (h : u ∈ d.units) :
    parties .before (.division d (.actual u)) = some [u] := by
  simp [parties, h]

theorem unclear_all (d : Division) :
    parties .before (.division d .unclear) = some d.units := rfl

/-- 精确列出无结果的情形，尤其不能把清单外的单位自动转成全列。 -/
theorem none_iff (t : Timing) (c : Change) :
    parties t c = none ↔ t ≠ .before ∨
      match c with
      | .division d (.actual u) => u ∉ d.units
      | .division _ .pending => True
      | _ => False := by
  cases c with
  | merger u => cases t <;> simp [parties]
  | division d f => cases t <;> cases f <;> simp [parties]

/-- 对任意候选单位，恰好列入实际用人单位或不明确情形下的全部分立单位。 -/
theorem division_membership (d : Division) (f : Finding) (u : Nat) :
    (∃ us, parties .before (.division d f) = some us ∧ u ∈ us) ↔
      u ∈ d.units ∧ (f = .actual u ∨ f = .unclear) := by
  cases f with
  | actual a =>
    by_cases h : a ∈ d.units <;> simp [parties, h] <;> grind
  | unclear | pending => simp [parties]

theorem result_shape (t : Timing) (c : Change) (us : List Nat)
    (h : parties t c = some us) :
    us ≠ [] ∧ us.Nodup ∧ (2 ≤ us.length ↔ ∃ d, c = .division d .unclear) := by
  cases t <;> simp [parties] at h
  cases c with
  | merger u => simp at h; subst us; simp
  | division d f =>
    cases f with
    | pending => simp at h
    | actual a =>
      simp at h
      obtain ⟨_, rfl⟩ := h
      simp
    | unclear =>
      simp at h
      subst us
      have hm := d.many
      exact ⟨by intro e; simp [e] at hm, d.distinct, by simp [hm]⟩

private def ab : Division := ⟨[1, 2], by decide, by decide⟩

example : parties .before (.division ab (.actual 1)) = some [1] := by decide
example : parties .before (.division ab .unclear) = some [1, 2] := by decide
example : parties .before (.merger 3) = some [3] := by decide
example : parties .before (.division ab (.actual 3)) = none := by decide

end CnLaw.Semantics.LaborDisputeParties
