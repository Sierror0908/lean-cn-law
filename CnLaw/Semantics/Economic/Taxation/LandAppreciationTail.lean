import Lean

/-!
# Quarterly land appreciation tax for ordinary-standard residential tail sales (#224)

The model covers one project's audited, complete ordinary-standard residential bucket
for a quarter after liquidation. See STA Announcement No. 3 of 2026, sections 6–8
and its transitional clause, and the implementing rules, arts. 10–11.
-/

namespace CnLaw.Semantics.LandAppreciationTail

structure Amounts where
  revenueFen : Nat
  deductionFen : Nat
  deriving DecidableEq

def Amounts.combine (a b : Amounts) : Amounts :=
  ⟨a.revenueFen + b.revenueFen, a.deductionFen + b.deductionFen⟩

/-- Exact tax numerator in hundredths of a fen, before filing-specific rounding.
Amounts are from the same project, category and reporting period. -/
def quarterTax (a : Amounts) : Option Nat :=
  if a.deductionFen = 0 then none
  else
    let gain := a.revenueFen - a.deductionFen
    if 5 * gain ≤ a.deductionFen then some 0
    else if 2 * gain ≤ a.deductionFen then some (30 * gain)
    else if gain ≤ a.deductionFen then some (40 * gain - 5 * a.deductionFen)
    else if gain ≤ 2 * a.deductionFen then some (50 * gain - 15 * a.deductionFen)
    else some (60 * gain - 35 * a.deductionFen)

structure Quarter where
  /-- Date the tax authority issued the liquidation acceptance notice. -/
  noticeDay : Nat
  auditDay : Nat
  /-- First sale of the full reporting bucket, including any deferred sale that
  Section 6 would require adding to this period. -/
  firstSaleDay : Nat
  /-- Verified accounts-based assessment, complete same-project and category
  reporting bucket, VAT-exclusive revenues and audited deductions. -/
  verifiedBucket : Bool

/-- The regular post-audit branch excludes pre-2026 notices and sales at or before
the conclusion, which may belong to the first reporting period after the audit. -/
def assessQuarter (q : Quarter) (amounts : Amounts) : Option Nat :=
  if q.verifiedBucket ∧ 20260101 ≤ q.noticeDay ∧ q.noticeDay ≤ q.auditDay ∧
      q.auditDay < q.firstSaleDay then quarterTax amounts
  else none

theorem quarter_exempt_iff (a : Amounts) (positive : 0 < a.deductionFen) :
    quarterTax a = some 0 ↔ 5 * (a.revenueFen - a.deductionFen) ≤ a.deductionFen := by
  simp only [quarterTax, Nat.ne_of_gt positive, ite_false]
  generalize a.revenueFen - a.deductionFen = gain
  by_cases exempt : 5 * gain ≤ a.deductionFen
  · simp [exempt]
  · simp only [exempt, ite_false, iff_false]
    split
    · simp only [Option.some.injEq]
      omega
    · split
      · simp only [Option.some.injEq]
        omega
      · split <;> simp only [Option.some.injEq] <;> omega

theorem quarter_first_band (a : Amounts) (positive : 0 < a.deductionFen)
    (above : a.deductionFen < 5 * (a.revenueFen - a.deductionFen))
    (within : 2 * (a.revenueFen - a.deductionFen) ≤ a.deductionFen) :
    quarterTax a = some (30 * (a.revenueFen - a.deductionFen)) := by
  simp [quarterTax, Nat.ne_of_gt positive, Nat.not_le.mpr above, within]

theorem old_notice_outside (q : Quarter) (a : Amounts) (h : q.noticeDay < 20260101) :
    assessQuarter q a = none := by
  simp [assessQuarter, Nat.not_le.mpr h]

theorem pre_conclusion_sale_outside (q : Quarter) (a : Amounts)
    (h : q.firstSaleDay ≤ q.auditDay) : assessQuarter q a = none := by
  simp [assessQuarter, Nat.not_lt.mpr h]

theorem unverified_bucket_outside (q : Quarter) (a : Amounts) (h : q.verifiedBucket = false) :
    assessQuarter q a = none := by
  simp [assessQuarter, h]

private def april : Quarter := ⟨20260115, 20260331, 20260420, true⟩
private def july : Quarter := { april with firstSaleDay := 20260720 }

theorem official_exemption_example :
    assessQuarter april ⟨3_000_000_000, 2_800_000_000⟩ = some 0 := by decide

theorem split_quarter_example :
    let a : Amounts := ⟨119_000_000, 100_000_000⟩
    let b : Amounts := ⟨121_000_000, 100_000_000⟩
    assessQuarter april (a.combine b) = some 0 ∧
      assessQuarter april a = some 0 ∧ assessQuarter july b = some 630_000_000 := by
  decide

theorem equal_sales_control :
    let a : Amounts := ⟨120_000_000, 100_000_000⟩
    assessQuarter april (a.combine a) = some 0 ∧
      assessQuarter april a = some 0 ∧ assessQuarter july a = some 0 := by
  decide

end CnLaw.Semantics.LandAppreciationTail
