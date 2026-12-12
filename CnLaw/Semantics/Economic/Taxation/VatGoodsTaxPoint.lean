import Std

namespace CnLaw.Semantics.VatGoodsTaxPoint

/-- Days since 2026-01-01. December 31, 2026 is day 364. No pre-effective dates. -/
abbrev Day := Nat

inductive Scope where
  | ordinaryDomesticGoodsSingleFullSale | unsupported | unknown
  deriving DecidableEq

/-- Certified earliest full qualifying invoice; not a proforma, receipt, or red invoice.
    Absence means checked through determination, not an unsearched record. -/
inductive Invoice where
  | issued (day : Day) | checkedAbsent | unknown

/-- Pre-transaction receipts require independent review and are never consumed as ordinary receipts. -/
inductive Receipt where
  | fullDuringOrAfter (day : Day) | checkedAbsent | preTransaction | unknown

/-- In ordinary goods sales completion means shipment, not delivery or acceptance.
    No written contract and no date in an inspected written contract are distinct facts. -/
inductive Claim where
  | writtenDue (day : Day)
  | noWrittenContractShipped (day : Day)
  | writtenNoDueShipped (day : Day)
  | unknown

def Claim.date : Claim → Option Day
  | .writtenDue d | .noWrittenContractShipped d | .writtenNoDueShipped d => some d
  | .unknown => none

def ordinary (r : Receipt) (c : Claim) : Option Day := do
  let d ← c.date
  match r with
  | .checkedAbsent => some d
  | .fullDuringOrAfter t => some (min t d)
  | .unknown | .preTransaction => none

inductive Basis where
  | earlierInvoice | ordinaryEvent | sameDay
  deriving DecidableEq, Repr

def choose (o i : Day) : Day × Basis :=
  if i < o then (i, .earlierInvoice)
  else if o < i then (o, .ordinaryEvent)
  else (o, .sameDay)

def assess (s : Scope) (r : Receipt) (c : Claim) (i : Invoice) : Option (Day × Basis) := do
  guard (s = .ordinaryDomesticGoodsSingleFullSale)
  let o ← ordinary r c
  match i with
  | .issued t => some (choose o t)
  | .checkedAbsent => some (o, .ordinaryEvent)
  | .unknown => none

theorem receipt_and_claim (t d : Day) (c : Claim) (hc : c.date = some d) :
    ordinary (.fullDuringOrAfter t) c = some (min t d) := by simp [ordinary, hc]

theorem only_claim (c : Claim) (d : Day) (hc : c.date = some d) :
    ordinary .checkedAbsent c = some d := by simp [ordinary, hc]

theorem choose_invoice_iff (o i : Day) :
    (choose o i).2 = .earlierInvoice ↔ i < o := by
  unfold choose; split <;> simp_all <;> split <;> simp_all

theorem choose_ordinary_iff (o i : Day) :
    (choose o i).2 = .ordinaryEvent ↔ o < i := by
  unfold choose; split
  · rename_i h; simp [Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · split <;> simp_all

theorem choose_tie_iff (o i : Day) :
    (choose o i).2 = .sameDay ↔ o = i := by
  by_cases h : i < o
  · simp [choose, h, Nat.ne_of_gt h]
  · by_cases k : o < i
    · simp [choose, h, k, Nat.ne_of_lt k]
    · have eq : o = i := Nat.le_antisymm (Nat.le_of_not_gt h) (Nat.le_of_not_gt k)
      simp [choose, eq]

theorem choose_date (o i : Day) : (choose o i).1 = min o i := by
  by_cases h : i < o
  · simp [choose, h, Nat.min_eq_right (Nat.le_of_lt h)]
  · by_cases k : o < i <;> simp [choose, h, k, Nat.min_eq_left (Nat.le_of_not_gt h)]

theorem assessed_issued (r : Receipt) (c : Claim) (o i : Day)
    (h : ordinary r c = some o) :
    assess .ordinaryDomesticGoodsSingleFullSale r c (.issued i) = some (choose o i) := by
  simp [assess, h, guard]

theorem assessed_no_invoice (r : Receipt) (c : Claim) (o : Day)
    (h : ordinary r c = some o) :
    assess .ordinaryDomesticGoodsSingleFullSale r c .checkedAbsent = some (o, .ordinaryEvent) := by
  simp [assess, h, guard]

theorem unknown_invoice (s : Scope) (r : Receipt) (c : Claim) :
    assess s r c .unknown = none := by
  cases s <;> simp [assess] <;> cases ordinary r c <;> rfl

theorem unknown_claim (s : Scope) (r : Receipt) (i : Invoice) :
    assess s r .unknown i = none := by cases s <;> rfl

theorem unknown_receipt (s : Scope) (c : Claim) (i : Invoice) :
    assess s .unknown c i = none := by cases s <;> cases c <;> rfl

theorem unsupported_scope (s : Scope) (h : s ≠ .ordinaryDomesticGoodsSingleFullSale)
    (r : Receipt) (c : Claim) (i : Invoice) : assess s r c i = none := by
  cases s <;> simp_all [assess, guard]

example : assess .ordinaryDomesticGoodsSingleFullSale (.fullDuringOrAfter 367)
    (.writtenDue 365) (.issued 364) = some (364, .earlierInvoice) := rfl
example : assess .ordinaryDomesticGoodsSingleFullSale .checkedAbsent
    (.noWrittenContractShipped 365) (.issued 365) = some (365, .sameDay) := rfl
example : assess .ordinaryDomesticGoodsSingleFullSale (.fullDuringOrAfter 364)
    (.writtenNoDueShipped 365) (.issued 367) = some (364, .ordinaryEvent) := rfl
example : assess .ordinaryDomesticGoodsSingleFullSale .preTransaction
    (.writtenDue 365) (.issued 364) = none := rfl

theorem preTransaction_requires_review (s : Scope) (c : Claim) (i : Invoice) :
    assess s .preTransaction c i = none := by cases s <;> cases c <;> rfl

end CnLaw.Semantics.VatGoodsTaxPoint
