import CnLaw.Generated.Social.WorkInjuryRegulationArticles39To41
import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 《工伤保险条例》第41条（国务院令第586号修订，2011-01-01起）。
事故与下落不明的关联、查询月所适用的状态、亲属资格和困难事实均由外部核定。
仅处理本版施行后发生的事故，不反推死亡日期、月内分段或第39条结算。 -/
namespace CnLaw.Semantics.WorkInjuryMissing

/-- 前两项均含已核实的下落不明事实。 -/
inductive Event where
  | accidentOnDutyTrip | emergencyRescue | outside
  deriving DecidableEq, Repr

inductive Status where
  | stillMissing | declaredDeadByCourt | foundAlive
  deriving DecidableEq, Repr

/-- 判定针对一名候选亲属。仅停薪后才需核实其抚恤金资格。 -/
structure Facts where
  event : Option Event
  accidentYmd : Option Nat
  queryYm : Option Nat
  status : Option Status
  qualifiedDependent : Option Bool
  hardship : Option Bool

inductive Phase where
  | continueWages
  /-- 工资停发。另列基金是否向该亲属按月支付抚恤金，none 表示资格待核。 -/
  | stopWages (monthlyFundPension : Option Bool)
  deriving DecidableEq, Repr

inductive Advance where
  | pending | unavailable
  /-- 可以预支一次性工亡补助金的 1/2，不表示已经支付或每月重付。 -/
  | mayAdvanceHalf
  deriving DecidableEq, Repr

inductive Result where
  | pending | outside | referArticle39
  | missing (phase : Phase) (advance : Advance)
  deriving DecidableEq, Repr

def monthIndex (ym : Nat) := ym / 100 * 12 + ym % 100

def valid (d q : Nat) : Bool :=
  OrganizationAuthority.isValidYmd d && decide (20110101 ≤ d ∧
    1 ≤ q % 100 ∧ q % 100 ≤ 12 ∧ d / 100 ≤ q)

/-- 第2句未另定预支起月。仅标示困难条件，不由工资阶段推定实际预支日期。 -/
def advanceFor : Option Bool → Advance
  | none => .pending
  | some false => .unavailable
  | some true => .mayAdvanceHalf

def assess (f : Facts) : Result :=
  match f.event, f.accidentYmd, f.queryYm, f.status with
  | some e, some d, some q, some s =>
    if valid d q then
      if e = .outside ∨ s = .foundAlive then .outside
      else if s = .declaredDeadByCourt then .referArticle39
      else
        let phase := if monthIndex q < monthIndex (d / 100) + 3 then
            Phase.continueWages
          else .stopWages f.qualifiedDependent
        .missing phase (advanceFor f.hardship)
    else .pending
  | _, _, _, _ => .pending

open Generated.WorkInjuryRegulationArticles39To41 in
theorem source_paths : sec_41.hasPath [1] = true ∧ sec_39.hasPath [1, 2] = true ∧
    sec_39.hasPath [1, 3] = true := by decide

theorem pending_iff (e s p h) (d q : Option Nat) :
    assess ⟨e, d, q, s, p, h⟩ = .pending ↔
      e = none ∨ d = none ∨ q = none ∨ s = none ∨
      ∃ day month, d = some day ∧ q = some month ∧
        (OrganizationAuthority.isValidYmd day = false ∨ day < 20110101 ∨
          month % 100 = 0 ∨ 12 < month % 100 ∨ month < day / 100) := by
  cases e <;> cases d <;> cases q <;> cases s <;> simp [assess]
  simp [valid]
  grind

theorem outside_iff (e d q s p h) (hv : valid d q = true) :
    assess ⟨some e, some d, some q, some s, p, h⟩ = .outside ↔
      e = .outside ∨ s = .foundAlive := by
  cases e <;> cases s <;> simp [assess, hv]

theorem court_referral_iff (e d q s p h) (hv : valid d q = true) :
    assess ⟨some e, some d, some q, some s, p, h⟩ = .referArticle39 ↔
      e ≠ .outside ∧ s = .declaredDeadByCourt := by
  cases e <;> cases s <;> simp [assess, hv]

theorem wage_window (e d q p h) (he : e ≠ Event.outside) (hv : valid d q = true)
    (early : monthIndex q < monthIndex (d / 100) + 3) :
    assess ⟨some e, some d, some q, some .stillMissing, p, h⟩ =
      .missing .continueWages (advanceFor h) := by
  simp [assess, hv, he, early]

theorem from_fourth_month (e d q p h) (he : e ≠ Event.outside) (hv : valid d q = true)
    (late : monthIndex (d / 100) + 3 ≤ monthIndex q) :
    assess ⟨some e, some d, some q, some .stillMissing, p, h⟩ =
      .missing (.stopWages p) (advanceFor h) := by
  simp [assess, hv, he, Nat.not_lt.mpr late]

theorem hardship_conditions (h : Option Bool) :
    (advanceFor h = .mayAdvanceHalf ↔ h = some true) ∧
    (advanceFor h = .unavailable ↔ h = some false) ∧
    (advanceFor h = .pending ↔ h = none) := by
  cases h with
  | none => decide
  | some b => cases b <;> decide

/-- 任意年度的十一月事故，跨年一月仍在工资期，二月已到第4个月。 -/
theorem november_boundary (year d : Nat) (hd : d / 100 = year * 100 + 11) :
    monthIndex ((year + 1) * 100 + 1) = monthIndex (d / 100) + 2 ∧
    monthIndex ((year + 1) * 100 + 2) = monthIndex (d / 100) + 3 := by
  unfold monthIndex
  omega

example : assess ⟨some .emergencyRescue, some 20240229, some 202405,
    some .stillMissing, none, none⟩ = .missing (.stopWages none) .pending := by decide

example : assess ⟨some .emergencyRescue, some 20240229, some 202403,
    some .declaredDeadByCourt, none, none⟩ = .referArticle39 := by decide

theorem november_example :
    [202611, 202612, 202701, 202702].map (fun q =>
      assess ⟨some .accidentOnDutyTrip, some 20261130, some q, some .stillMissing,
        some true, some true⟩) =
      [.missing .continueWages .mayAdvanceHalf, .missing .continueWages .mayAdvanceHalf,
       .missing .continueWages .mayAdvanceHalf,
       .missing (.stopWages (some true)) .mayAdvanceHalf] := by decide

end CnLaw.Semantics.WorkInjuryMissing
