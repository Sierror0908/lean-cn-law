import Std

/-! PRC VAT Law, art. 4 items (1) and (2), art. 38, effective 2026-01-01.
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
Single externally classified transaction; only the territorial connection is tested.
Unknown evidence is not evidence of a foreign location. No opinion on tax liability. -/
namespace CnLaw.Semantics.VatLocationNexus

/-- Conflicts concern evidence for the *same* place, not differences between places. -/
inductive Place where
  | domestic | foreign | unknown | conflict
  deriving Repr, DecidableEq

inductive Dispatch where
  | origin (place : Place)
  | confirmedNoTransport
  deriving Repr, DecidableEq

inductive SitusKind where
  | saleOfRealEstate | leaseOfRealEstate | transferOfNaturalResourceUseRight
  deriving Repr, DecidableEq

inductive Transaction where
  | goodsSale (dispatch : Dispatch) (location : Place)
  | situs (kind : SitusKind) (assetLocation : Place)
  | unsupported
  deriving Repr, DecidableEq

inductive Nexus where
  | met | notMet | unresolved
  deriving Repr, DecidableEq

/-- No dispatch is an unavailable alternative, not an unknown origin. -/
private def goods : Dispatch → Place → Option Nexus
  | .origin .conflict, _ | _, .conflict => none
  | .origin .domestic, _ | _, .domestic => some .met
  | .origin .foreign, .foreign | .confirmedNoTransport, .foreign => some .notMet
  | _, _ => some .unresolved

/-- The caller verifies the applicable year and version, identifies the transaction,
and supplies the legally relevant locations. Use unsupported for unsplit bundles,
multiple sites or unclassified transactions. No seller/buyer domicile test. -/
def assess (year : Option Nat) (tx : Transaction) : Option Nexus := do
  let y ← year
  guard (2026 ≤ y)
  match tx with
  | .goodsSale d l => goods d l
  | .situs _ .domestic => some .met
  | .situs _ .foreign => some .notMet
  | .situs _ .unknown => some .unresolved
  | .situs _ .conflict | .unsupported => none

theorem missing_year (t : Transaction) : assess none t = none := rfl

theorem prior_year (y : Nat) (h : y < 2026) (t : Transaction) :
    assess (some y) t = none := by
  simp [assess, guard, Nat.not_le.mpr h]

theorem unsupported_refused (y : Option Nat) : assess y .unsupported = none := by
  cases y with
  | none => rfl
  | some n => simp [assess, guard]

variable {y : Nat} (h : 2026 ≤ y)
include h

theorem goods_refused_iff (d : Dispatch) (l : Place) :
    assess (some y) (.goodsSale d l) = none ↔
      d = .origin .conflict ∨ l = .conflict := by
  cases d with
  | origin p => cases p <;> cases l <;> simp [assess, guard, h, goods]
  | confirmedNoTransport => cases l <;> simp [assess, guard, h, goods]

theorem goods_met_iff (d : Dispatch) (l : Place) :
    assess (some y) (.goodsSale d l) = some .met ↔
      d ≠ .origin .conflict ∧ l ≠ .conflict ∧ (d = .origin .domestic ∨ l = .domestic) := by
  cases d with
  | origin p => cases p <;> cases l <;> simp [assess, guard, h, goods]
  | confirmedNoTransport => cases l <;> simp [assess, guard, h, goods]

theorem goods_not_met_iff (d : Dispatch) (l : Place) :
    assess (some y) (.goodsSale d l) = some .notMet ↔
      (d = .origin .foreign ∨ d = .confirmedNoTransport) ∧ l = .foreign := by
  cases d with
  | origin p => cases p <;> cases l <;> simp [assess, guard, h, goods]
  | confirmedNoTransport => cases l <;> simp [assess, guard, h, goods]

theorem goods_unresolved_iff (d : Dispatch) (l : Place) :
    assess (some y) (.goodsSale d l) = some .unresolved ↔
      (d = .origin .unknown ∧ l = .foreign) ∨
      (l = .unknown ∧ d ≠ .origin .domestic ∧ d ≠ .origin .conflict) := by
  cases d with
  | origin p => cases p <;> cases l <;> simp [assess, guard, h, goods]
  | confirmedNoTransport => cases l <;> simp [assess, guard, h, goods]

theorem situs_only (k : SitusKind) (l : Place) :
    assess (some y) (.situs k l) =
      match l with
      | .domestic => some .met
      | .foreign => some .notMet
      | .unknown => some .unresolved
      | .conflict => none := by
  cases l <;> simp [assess, guard, h]

example : assess (some 2025) (.goodsSale (.origin .domestic) .domestic) = none := rfl
example : assess none (.situs .saleOfRealEstate .domestic) = none := rfl
example : assess (some 2026) (.goodsSale (.origin .domestic) .foreign) = some .met := rfl
example : assess (some 2026) (.goodsSale (.origin .foreign) .domestic) = some .met := rfl
example : assess (some 2026) (.goodsSale (.origin .domestic) .unknown) = some .met := rfl
example : assess (some 2026) (.goodsSale (.origin .unknown) .foreign) = some .unresolved := rfl
example : assess (some 2026) (.goodsSale .confirmedNoTransport .foreign) = some .notMet := rfl
example : assess (some 2026) (.goodsSale (.origin .foreign) .foreign) = some .notMet := rfl
example : assess (some 2026) (.goodsSale (.origin .conflict) .domestic) = none := rfl
example : assess (some 2026) (.situs .saleOfRealEstate .foreign) = some .notMet := rfl
example : assess (some 2026) (.situs .leaseOfRealEstate .domestic) = some .met := rfl
example : assess (some 2026) (.situs .transferOfNaturalResourceUseRight .unknown) =
    some .unresolved := rfl
example : assess (some 2026) (.situs .transferOfNaturalResourceUseRight .conflict) = none := rfl
example : assess (some 2026) .unsupported = none := rfl

end CnLaw.Semantics.VatLocationNexus
