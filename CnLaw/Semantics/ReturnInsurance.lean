import Std

/-!
《香港澳门台湾居民在内地（大陆）参加社会保险暂行办法》第七条第二款、第十二条
（两部门令第41号，2020-01-01 起施行）。
https://www.nhsa.gov.cn/art/2019/11/30/art_104_6466.html
-/
namespace CnLaw.Semantics.ReturnInsurance

inductive Departure where
  | retained
  | terminated

inductive Decision where
  | applyArrangement
  | unresolved
  | outsideScope
  | awaitContinuation
  | combine
  | excludePrior
  deriving DecidableEq

/-- Each fact is independently verified. Missing evidence is never a negative finding. -/
structure Facts where
  arrangement : Option Bool
  /-- Former mainland resident who has acquired the status covered by Arts. 1 and 7(2). -/
  covered : Option Bool
  departure : Option Departure
  /-- Returned for employment or residence AND continued participation. -/
  continued : Option Bool

/-- Termination excludes prior periods without waiting for a return. -/
def decidePeriod : Facts → Decision
  | ⟨some true, _, _, _⟩ => .applyArrangement
  | ⟨some false, some false, _, _⟩ => .outsideScope
  | ⟨some false, some true, some .terminated, _⟩ => .excludePrior
  | ⟨some false, some true, some .retained, some true⟩ => .combine
  | ⟨some false, some true, some .retained, some false⟩ => .awaitContinuation
  | _ => .unresolved

/-- Two independently credited, non-overlapping periods in the same scheme, in months.
The later period may be zero. No decision on eligibility or account payments. -/
def months (f : Facts) (prior later : Nat) : Option Nat :=
  match decidePeriod f with
  | .combine => some (prior + later)
  | .excludePrior => some later
  | _ => none

theorem arrangement_priority (s d c) :
    decidePeriod ⟨some true, s, d, c⟩ = .applyArrangement := by rfl

theorem unknown_arrangement (s d c) :
    decidePeriod ⟨none, s, d, c⟩ = .unresolved := by rfl

theorem unknown_status (d c) :
    decidePeriod ⟨some false, none, d, c⟩ = .unresolved := by rfl

theorem outside_scope (d c) :
    decidePeriod ⟨some false, some false, d, c⟩ = .outsideScope := by rfl

theorem status_alone_insufficient (c) :
    decidePeriod ⟨some false, some true, none, c⟩ = .unresolved := by rfl

theorem retained_pending :
    decidePeriod ⟨some false, some true, some .retained, none⟩ = .unresolved ∧
    decidePeriod ⟨some false, some true, some .retained, some false⟩ =
      .awaitContinuation := by exact ⟨rfl, rfl⟩

theorem combine_iff (f : Facts) :
    decidePeriod f = .combine ↔
      f = ⟨some false, some true, some .retained, some true⟩ := by
  rcases f with ⟨_ | (_ | _), _ | (_ | _), _ | (_ | _), _ | (_ | _)⟩ <;> simp [decidePeriod]

theorem exclude_iff (f : Facts) :
    decidePeriod f = .excludePrior ↔
      f.arrangement = some false ∧ f.covered = some true ∧ f.departure = some .terminated := by
  rcases f with ⟨_ | (_ | _), _ | (_ | _), _ | (_ | _), _ | (_ | _)⟩ <;> simp [decidePeriod]

theorem no_total_iff (f : Facts) (p l : Nat) :
    months f p l = none ↔ decidePeriod f ≠ .combine ∧ decidePeriod f ≠ .excludePrior := by
  cases h : decidePeriod f <;> simp [months, h]

theorem retained_months (p l : Nat) :
    months ⟨some false, some true, some .retained, some true⟩ p l = some (p + l) := by rfl

theorem terminated_months (c) (p l : Nat) :
    months ⟨some false, some true, some .terminated, c⟩ p l = some l := by rfl

theorem equal_totals_iff_zero_prior (p l : Nat) :
    months ⟨some false, some true, some .retained, some true⟩ p l =
    months ⟨some false, some true, some .terminated, some true⟩ p l ↔ p = 0 := by
  rw [retained_months, terminated_months, Option.some.injEq]
  omega

example : months ⟨some false, some true, some .retained, some true⟩ 84 36 = some 120 := rfl
example : months ⟨some false, some true, some .terminated, some true⟩ 84 36 = some 36 := rfl

end CnLaw.Semantics.ReturnInsurance
