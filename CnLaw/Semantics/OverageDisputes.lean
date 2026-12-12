import Std

/-!
《超龄劳动者基本权益保障暂行规定》（五部门令第56号，2026-07-01施行）
第2、19至21、23、24条。https://www.cncaprc.gov.cn/xwllxw/771633.jhtml
适用事实、争议定性和违法事实由外部核实。各违法标记仅指用人单位与该项相关的违法，
第21条限于安全生产、职业病防治监管职责范围。
-/
namespace CnLaw.Semantics.OverageDisputes

inductive Matter where
  | remuneration | restAndLeave | occupationalSafetyAndHealth | workInjury | other

structure Claim where
  matter : Option Matter
  violates9para2 : Bool := false
  violates11 : Bool := false
  violates12 : Bool := false
  safetyOrOccupationalLawBreach : Bool := false

inductive Procedure where
  | laborDisputeLaw | maySue

structure Channels where
  procedure : Option Procedure
  hrComplaint : Bool
  regulatorDuty : Bool

/-- 第19条定性未决时不推断为其他事项。第20、21条独立核对已确认的违法事实。 -/
def channels (c : Claim) : Channels where
  procedure := c.matter.map fun
    | .other => .maySue
    | _ => .laborDisputeLaw
  hrComplaint := c.violates9para2 || c.violates11 || c.violates12
  regulatorDuty := c.safetyOrOccupationalLawBreach

theorem labor_iff (c : Claim) :
    (channels c).procedure = some .laborDisputeLaw ↔
      c.matter = some .remuneration ∨ c.matter = some .restAndLeave ∨
      c.matter = some .occupationalSafetyAndHealth ∨ c.matter = some .workInjury := by
  cases h : c.matter with
  | none => simp [channels, h]
  | some m => cases m <;> simp [channels, h]

theorem suit_iff (c : Claim) :
    (channels c).procedure = some .maySue ↔ c.matter = some .other := by
  cases h : c.matter with
  | none => simp [channels, h]
  | some m => cases m <;> simp [channels, h]

theorem unresolved_iff (c : Claim) :
    (channels c).procedure = none ↔ c.matter = none := by simp [channels]

theorem complaint_iff (c : Claim) :
    (channels c).hrComplaint = true ↔
      c.violates9para2 = true ∨ c.violates11 = true ∨ c.violates12 = true := by
  simp [channels, or_assoc]

theorem regulator_iff (c : Claim) :
    (channels c).regulatorDuty = true ↔ c.safetyOrOccupationalLawBreach = true := Iff.rfl

/-- 以施行日为第0日。第2条任一款已满足且不在第23条期间才输出本规定的依据。 -/
structure Context where
  daysFromJulyFirst2026 : Int
  article2Established : Bool
  flexibleDeferral : Bool

def assess (s : Context) (claims : List Claim) : Option (List Channels) :=
  if 0 ≤ s.daysFromJulyFirst2026 ∧ s.article2Established = true ∧ s.flexibleDeferral = false
  then some (claims.map channels) else none

theorem withheld_iff (s : Context) (cs : List Claim) :
    assess s cs = none ↔ s.daysFromJulyFirst2026 < 0 ∨
      s.article2Established = false ∨ s.flexibleDeferral = true := by
  cases s with
  | mk d a f => cases a <;> cases f <;> simp [assess] <;> omega

/-- 对任意位置保留该项的独立结果，包括重复请求和空列表的越界索引。 -/
theorem per_claim (s : Context) (cs : List Claim) (i : Nat)
    (hd : 0 ≤ s.daysFromJulyFirst2026) (ha : s.article2Established = true)
    (hf : s.flexibleDeferral = false) :
    (assess s cs).bind (fun rs => rs[i]?) = cs[i]?.map channels := by
  simp [assess, hd, ha, hf]

/-- 第12条违法已经确认，欠酬月数不构成另一个门槛。 -/
theorem arrears_concurrent (c : Claim) (hm : c.matter = some .remuneration)
    (hv : c.violates12 = true) :
    (channels c).procedure = some .laborDisputeLaw ∧ (channels c).hrComplaint = true :=
  ⟨(labor_iff c).mpr (.inl hm), (complaint_iff c).mpr (.inr (.inr hv))⟩

/-- 同案两个月欠酬与已认定为其他事项的协议终止。 -/
example : assess ⟨70, true, false⟩
    [{ matter := some .remuneration, violates12 := true }, { matter := some .other }] =
    some [⟨some .laborDisputeLaw, true, false⟩, ⟨some .maySue, false, false⟩] := by rfl

end CnLaw.Semantics.OverageDisputes
