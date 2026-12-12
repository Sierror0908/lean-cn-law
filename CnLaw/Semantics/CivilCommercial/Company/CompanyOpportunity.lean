import CnLaw.Semantics.CivilCommercial.Company.Basic

/-!
《中华人民共和国公司法》（2023 年修订，2024 年 7 月 1 日施行）第183、184、186条。
限董事、监事、高级管理人员。两事项分别核验，收入按已认定来源逐笔计算。
法源见 corpus/company_law.md。第185条回避与移交等程序效力由输入端核实。
-/
namespace CnLaw.Semantics.CompanyLaw.Opportunity

/-- 针对本事项向董事会或股东会报告、按章程经董事会或股东会决议通过。 -/
structure Procedure where
  reported : Bool
  approved : Bool

def Procedure.complete (p : Procedure) : Bool := p.reported && p.approved

/-- 已认定公司不能利用该机会的依据。有多个依据时任选一个即可。 -/
inductive Bar where
  | law
  | administrativeRegulation
  | charter

structure Facts where
  usedPosition : Bool
  soughtForSelfOrAnother : Bool
  belongsToCompany : Bool
  bar : Option Bar
  opportunityProcedure : Procedure
  operatesForSelfOrAnother : Bool
  sameKind : Bool
  businessProcedure : Procedure

def violates183 (f : Facts) : Bool :=
  f.usedPosition && f.soughtForSelfOrAnother && f.belongsToCompany &&
    f.bar.isNone && !f.opportunityProcedure.complete

/-- 第184条按报告和依章程决议均须具备的口径建模。 -/
def violates184 (f : Facts) : Bool :=
  f.operatesForSelfOrAnother && f.sameKind && !f.businessProcedure.complete

theorem violation183_iff (f : Facts) :
    violates183 f = true ↔
      f.usedPosition = true ∧ f.soughtForSelfOrAnother = true ∧ f.belongsToCompany = true ∧
      f.bar = none ∧ (f.opportunityProcedure.reported = false ∨
        f.opportunityProcedure.approved = false) := by
  simp [violates183, Procedure.complete, and_assoc]

theorem violation184_iff (f : Facts) :
    violates184 f = true ↔
      f.operatesForSelfOrAnother = true ∧ f.sameKind = true ∧
      (f.businessProcedure.reported = false ∨ f.businessProcedure.approved = false) := by
  simp [violates184, Procedure.complete, and_assoc]

/-- 公司不能利用机会时，机会事项的程序如何变化均不影响同类业务判定。 -/
theorem bar_scope (f : Facts) (b : Bar) (p : Procedure) :
    let g := { f with bar := some b, opportunityProcedure := p }
    violates183 g = false ∧ violates184 g = violates184 f := by
  simp [violates183, violates184]

/-- 一笔收入与两项行为的因果联系分别认定。仅计算第186条中涉及这两条的部分。 -/
structure Receipt where
  fromOpportunity : Bool
  fromBusiness : Bool
  fen : Nat

def companyIncome (f : Facts) (r : Receipt) : Nat :=
  if (violates183 f && r.fromOpportunity) || (violates184 f && r.fromBusiness)
  then r.fen else 0

theorem income_positive_iff (f : Facts) (r : Receipt) :
    0 < companyIncome f r ↔ 0 < r.fen ∧
      ((violates183 f = true ∧ r.fromOpportunity = true) ∨
       (violates184 f = true ∧ r.fromBusiness = true)) := by
  simp only [companyIncome, Bool.or_eq_true, Bool.and_eq_true]
  split <;> simp_all

/-- 即使两项违反共同产生该笔收入，也只计算一次。 -/
theorem income_le_receipt (f : Facts) (r : Receipt) :
    companyIncome f r ≤ r.fen := by
  unfold companyIncome
  split <;> simp

theorem zero_income (f : Facts) (r : Receipt) :
    companyIncome f { r with fen := 0 } = 0 :=
  Nat.eq_zero_of_le_zero (income_le_receipt f { r with fen := 0 })

theorem one_fen_iff (f : Facts) (r : Receipt) :
    companyIncome f { r with fen := 1 } = 1 ↔
      ((violates183 f = true ∧ r.fromOpportunity = true) ∨
       (violates184 f = true ∧ r.fromBusiness = true)) := by
  simp only [companyIncome, Bool.or_eq_true, Bool.and_eq_true]
  split <;> simp_all

/-- 例外成立且另有程序不全的同业经营时，任意金额仅按与同业经营的联系归入。 -/
theorem barred_income (f : Facts) (b : Bar) (r : Receipt)
    (hop : f.operatesForSelfOrAnother = true) (hs : f.sameKind = true)
    (hm : f.businessProcedure.reported = false ∨ f.businessProcedure.approved = false) :
    companyIncome { f with bar := some b } r = if r.fromBusiness then r.fen else 0 := by
  have h := (violation184_iff f).mpr ⟨hop, hs, hm⟩
  simp [companyIncome, (bar_scope f b f.opportunityProcedure).1,
    (bar_scope f b f.opportunityProcedure).2, h]

/-- 董事两事均未报告、未获批，章程排除公司利用机会，另行同业经营所得八万元。 -/
theorem charter_example :
    let f : Facts := ⟨true, true, true, some .charter, ⟨false, false⟩,
      true, true, ⟨false, false⟩⟩
    violates183 f = false ∧ violates184 f = true ∧
      companyIncome f ⟨false, true, 80000 * 100⟩ = 8000000 := by
  decide

end CnLaw.Semantics.CompanyLaw.Opportunity
