import CnLaw.Generated.CivilCommercial.CompanyLaw.Part001
import Std

/-! 《中华人民共和国公司法》2023 年修订，2024-07-01 起施行。
仅处理适用该版本的非上市公司现股东。公司类型及持股均指股东直接持股的公司。 -/
namespace CnLaw.Semantics.ShareholderInspection

open CnLaw.Generated.CompanyLaw

theorem sources_live :
    ["1", "2", "3", "4", "5"].all sec_57.live = true ∧
    ["1", "2", "3", "4"].all sec_110.live = true := by decide

/-- 百分数，3 表示 3%。零仅为数学边界，不判断零门槛条款的效力。 -/
abbrev Charter := { p : Rat // 0 ≤ p ∧ p ≤ 100 }

/-- 已核实的单独或合计连续持股。取请求时回溯最近 180 日（不足则取实际连续期）
的最低比例，连续日数按核定口径输入。 -/
structure Holding where
  days : Nat
  floorPct : { p : Rat // 0 < p ∧ p ≤ 100 }

inductive Company where
  | limitedLiability
  | jointStock (holding : Holding) (charter : Option Charter)

def threshold : Option Charter → Rat
  | none => 3
  | some p => if p.val < 3 then p.val else 3

def qualified : Company → Bool
  | .limitedLiability => true
  | .jointStock h c => decide (180 ≤ h.days ∧ threshold c ≤ h.floorPct.val)

theorem stock_iff (h : Holding) (c : Option Charter) :
    qualified (.jointStock h c) = true ↔
      180 ≤ h.days ∧ threshold c ≤ h.floorPct.val := by simp [qualified]

theorem higher_charter_ignored (h : Holding) (p : Charter) (hp : 3 ≤ p.val) :
    qualified (.jointStock h (some p)) = qualified (.jointStock h none) := by
  have e : threshold (some p) = threshold none := by simp [threshold, Rat.not_lt.mpr hp]
  simp only [qualified, e]

theorem short_holding (h : Holding) (c : Option Charter) (hd : h.days < 180) :
    qualified (.jointStock h c) = false := by simp [qualified, Nat.not_le.mpr hd]

/-- 章程降档所新增的全部合格情形，含下端点，不含 3%。 -/
theorem newly_qualified_iff (h : Holding) (p : Charter) (hp : p.val < 3) :
    (qualified (.jointStock h (some p)) = true ∧ qualified (.jointStock h none) = false) ↔
    180 ≤ h.days ∧ p.val ≤ h.floorPct.val ∧ h.floorPct.val < 3 := by
  rw [Bool.eq_false_iff, ne_eq, stock_iff, stock_iff]
  simp only [threshold, ite_eq_left hp]
  exact ⟨fun ⟨⟨d, r⟩, n⟩ => ⟨d, r, Rat.not_le.mp fun t => n ⟨d, t⟩⟩,
    fun ⟨d, r, t⟩ => ⟨⟨d, r⟩, fun a => Rat.not_le.mpr t a.2⟩⟩

theorem lowering_preserves (h : Holding) (a b : Option Charter)
    (hle : threshold b ≤ threshold a) (ha : qualified (.jointStock h a) = true) :
    qualified (.jointStock h b) = true := by
  obtain ⟨d, r⟩ := (stock_iff h a).mp ha
  exact (stock_iff h b).mpr ⟨d, Rat.le_trans hle r⟩

inductive Ordinary where
  | articles | shareholderRegister | shareholderMinutes | boardResolutions
  | supervisorResolutions | financialReport

inductive Record where
  | books | vouchers

inductive Target where
  | company | whollyOwnedSubsidiary

inductive Action where
  | inspect | copy

structure Request where
  written : Bool
  purposeStated : Bool

inductive Material where
  | ordinary (m : Ordinary)
  | accounting (m : Record)

inductive Result where
  | entitled | copyNotGrantedHere | unqualified | incomplete | mayRequest
  deriving DecidableEq, Repr

/-- 第 57 条第 5 款、第 110 条第 3 款沿用母公司规则。未授予复制权不等于禁止。 -/
def access (c : Company) (_target : Target) (m : Material) (a : Action) (r : Request) :
    Result :=
  match m, a with
  | .ordinary _, _ => .entitled
  | .accounting _, .copy => .copyNotGrantedHere
  | .accounting _, .inspect =>
    if !qualified c then .unqualified
    else if r.written && r.purposeStated then .mayRequest else .incomplete

theorem subsidiary_same (c : Company) (m : Material) (a : Action) (r : Request) :
    access c .whollyOwnedSubsidiary m a r = access c .company m a r := rfl

theorem ordinary_right (c : Company) (t : Target) (m : Ordinary) (a : Action) (r : Request) :
    access c t (.ordinary m) a r = .entitled := rfl

theorem accounting_copy (c : Company) (t : Target) (m : Record) (r : Request) :
    access c t (.accounting m) .copy r = .copyNotGrantedHere := rfl

theorem request_iff (c : Company) (t : Target) (m : Record) (r : Request) :
    access c t (.accounting m) .inspect r = .mayRequest ↔
      qualified c = true ∧ r.written = true ∧ r.purposeStated = true := by
  cases h : qualified c <;> simp [access, h]

theorem unqualified_iff (c : Company) (t : Target) (m : Record) (r : Request) :
    access c t (.accounting m) .inspect r = .unqualified ↔ qualified c = false := by
  cases h : qualified c <;> simp [access, h] <;> split <;> simp

theorem incomplete_iff (c : Company) (t : Target) (m : Record) (r : Request) :
    access c t (.accounting m) .inspect r = .incomplete ↔
      qualified c = true ∧ (r.written = false ∨ r.purposeStated = false) := by
  cases h : qualified c <;> cases r with
  | mk w p => cases w <;> cases p <;> simp [access, h]

theorem llc_iff (t : Target) (m : Record) (r : Request) :
    access .limitedLiability t (.accounting m) .inspect r = .mayRequest ↔
      r.written = true ∧ r.purposeStated = true := by simp [request_iff, qualified]

/-- 公司对不正当目的及可能损害公司合法利益的判断，合理根据针对该判断整体。 -/
structure Grounds where
  reasonableBasis : Bool
  improperPurpose : Bool
  possibleHarm : Bool

/-- 对合格且手续齐备的查账请求，只核验依第 57 条第 2 款所述事由拒绝的权限。 -/
def mayRefuse (c : Company) (t : Target) (m : Material) (a : Action) (r : Request)
    (g : Grounds) : Bool :=
  decide (access c t m a r = .mayRequest) &&
    g.reasonableBasis && g.improperPurpose && g.possibleHarm

theorem refusal_iff (c : Company) (t : Target) (m : Record) (r : Request) (g : Grounds) :
    mayRefuse c t (.accounting m) .inspect r g = true ↔
      qualified c = true ∧ r.written = true ∧ r.purposeStated = true ∧
      g.reasonableBasis = true ∧ g.improperPurpose = true ∧ g.possibleHarm = true := by
  simp [mayRefuse, request_iff, and_assoc]

theorem ordinary_unaffected (c : Company) (t : Target) (m : Ordinary)
    (a : Action) (r : Request) (g : Grounds) :
    mayRefuse c t (.ordinary m) a r g = false := by simp [mayRefuse, ordinary_right]

/-- 已拒绝查阅时独立审查答复。days 是自提出书面请求起核定的期间日数。 -/
structure Reply where
  days : Nat
  written : Bool
  reasons : Bool

def replyComplies : Option Reply → Bool
  | none => false
  | some x => decide (x.days ≤ 15) && x.written && x.reasons

theorem reply_iff (r : Option Reply) :
    replyComplies r = true ↔ ∃ x, r = some x ∧ x.days ≤ 15 ∧
      x.written = true ∧ x.reasons = true := by
  cases r <;> simp [replyComplies, and_assoc]

theorem late_reply (x : Reply) (h : 15 < x.days) :
    replyComplies (some x) = false := by simp [replyComplies, Nat.not_le.mpr h]

theorem no_reply : replyComplies none = false := rfl

theorem reply_boundary (w r : Bool) :
    replyComplies (some ⟨15, w, r⟩) = (w && r) ∧
    replyComplies (some ⟨16, w, r⟩) = false := by simp [replyComplies]

private def twoPercent (days : Nat) : Company :=
  .jointStock ⟨days, ⟨2, by decide⟩⟩ (some ⟨2, by decide⟩)

theorem report_and_books (t : Target) (m : Record) :
    access (twoPercent 179) t (.ordinary .financialReport) .copy ⟨false, false⟩ = .entitled ∧
    access (twoPercent 179) t (.accounting m) .inspect ⟨true, true⟩ = .unqualified ∧
    access (twoPercent 180) t (.accounting m) .inspect ⟨true, true⟩ = .mayRequest := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.ShareholderInspection
