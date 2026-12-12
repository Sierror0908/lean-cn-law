import Init.Omega

/-!
金规〔2023〕13号《养老保险公司监督管理暂行办法》（2023-11-25 印发施行）
第40条第2款、第47条。金额均为分。适用主体、共同投资范围、标识归一、
各口径余额及工作日序号由外部核定。第40条第1款所指监管限额另查。
https://app.www.gov.cn/govdata/gov/202312/16/510314/article.html
-/
namespace CnLaw.Semantics.PensionConcentration

inductive AssetClass where
  | fixedIncome | equity | realEstate | otherFinancial
  deriving DecidableEq

abbrev Asset := AssetClass × Nat

/-- One nonduplicated position at this quarter end. The two measures may differ. -/
structure Position where
  asset : Asset
  entity : Nat
  bookFen : Nat
  exposureFen : Nat

structure Fund where
  previousTotalFen : Nat
  positions : List Position

structure Quarter where
  insurance : Fund
  pension : Fund
  currentTotalFen : Nat

/-- Article 40(2)(i) and (ii) use independent grouping keys. -/
def book (a : Asset) (p : Position) := if p.asset = a then p.bookFen else 0
def exposure (e : Nat) (p : Position) := if p.entity = e then p.exposureFen else 0

def combined (q : Quarter) (measure : Position → Nat) : Nat :=
  ((q.insurance.positions ++ q.pension.positions).map measure).sum

theorem across_funds (q : Quarter) (m : Position → Nat) :
    combined q m = (q.insurance.positions.map m).sum + (q.pension.positions.map m).sum := by
  simp [combined]

theorem same_entity_other_asset (p : Position) (a : Asset) (e : Nat)
    (ha : p.asset ≠ a) (he : p.entity = e) :
    book a p = 0 ∧ exposure e p = p.exposureFen := by
  simp [book, exposure, ha, he]

theorem same_asset_other_entity (p : Position) (a : Asset) (e : Nat)
    (ha : p.asset = a) (he : p.entity ≠ e) :
    book a p = p.bookFen ∧ exposure e p = 0 := by
  simp [book, exposure, ha, he]

/-- Two exact percentages with a common positive denominator. -/
structure Percentages where
  assetNum : Nat
  entityNum : Nat
  den : Nat
  positive : 0 < den
  deriving DecidableEq

def previous (q : Quarter) := q.insurance.previousTotalFen + q.pension.previousTotalFen

def monitor (q : Quarter) (a : Asset) (e : Nat) : Option Percentages :=
  if h : 0 < previous q then
    some ⟨100 * combined q (book a), 100 * combined q (exposure e), previous q, h⟩
  else none

theorem unavailable_iff (q : Quarter) (a : Asset) (e : Nat) :
    monitor q a e = none ↔
      q.insurance.previousTotalFen = 0 ∧ q.pension.previousTotalFen = 0 := by
  unfold monitor previous
  split <;> simp <;> omega

theorem exact_percentages (q : Quarter) (a : Asset) (e : Nat) (h : 0 < previous q) :
    monitor q a e = some ⟨100 * ((q.insurance.positions.map (book a)).sum +
      (q.pension.positions.map (book a)).sum),
      100 * ((q.insurance.positions.map (exposure e)).sum +
      (q.pension.positions.map (exposure e)).sum), previous q, h⟩ := by
  simp [monitor, h, across_funds]

theorem current_total_irrelevant (q : Quarter) (a : Asset) (e total : Nat) :
    monitor { q with currentTotalFen := total } a e = monitor q a e := rfl

/-- Article 47. Ordinals for completed reports of the Article 40 indicators to the
    regulator and its local office. Zero is outside the post-quarter working-day scale. -/
def timely (regulator office : Nat) : Option Bool :=
  if regulator = 0 ∨ office = 0 then none
  else some (decide (max regulator office ≤ 10))

theorem invalid_day_iff (r o : Nat) :
    timely r o = none ↔ r = 0 ∨ o = 0 := by
  simp [timely] <;> omega

theorem timely_iff (r o : Nat) :
    timely r o = some true ↔ 1 ≤ r ∧ r ≤ 10 ∧ 1 ≤ o ∧ o ≤ 10 := by
  unfold timely
  split <;> simp <;> omega

theorem late_iff (r o : Nat) :
    timely r o = some false ↔ 0 < r ∧ 0 < o ∧ (11 ≤ r ∨ 11 ≤ o) := by
  unfold timely
  split <;> simp <;> omega

private def sample : Quarter :=
  ⟨⟨6000000000, [⟨(.fixedIncome, 1), 7, 200000000, 200000000⟩,
                  ⟨(.fixedIncome, 2), 7, 300000000, 300000000⟩]⟩,
   ⟨4000000000, [⟨(.fixedIncome, 1), 7, 300000000, 300000000⟩]⟩, 12000000000⟩

theorem quarter_example :
    monitor sample (.fixedIncome, 1) 7 =
      some ⟨5 * 10000000000, 8 * 10000000000, 10000000000, by decide⟩ ∧
    timely 10 10 = some true ∧ timely 10 11 = some false ∧ timely 11 11 = some false := by
  decide

end CnLaw.Semantics.PensionConcentration
