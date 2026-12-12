import CnLaw.Kernel.DatedReference

/-!
全国社会保障基金境内投资管理办法（财政部、人力资源社会保障部令第117号）
第17、22、59条，2026-11-27 签署，2027-01-01 施行。
https://tfs.mof.gov.cn/caizhengbuling/202612/t20261207_4006050.htm
Only the original ratios. Inputs are classified, disjoint costs in fen.
-/

namespace CnLaw.Semantics.NssfAllocation

structure Deposit where
  bank : Nat
  cost : Nat
  deriving Repr

/-- Per jurisdiction. Each “other” field excludes the separately recorded subcategory. -/
structure Book where
  deposits : List Deposit := []
  otherI : Nat := 0
  otherII : Nat := 0
  securitized : Nat := 0
  otherIII : Nat := 0
  listedPref : Nat := 0
  directEquity : Nat := 0
  unlistedPref : Nat := 0
  industryAndEquityFunds : Nat := 0
  residual : Nat := 0
  deriving Repr

def Book.combine (a b : Book) : Book where
  deposits := a.deposits ++ b.deposits
  otherI := a.otherI + b.otherI
  otherII := a.otherII + b.otherII
  securitized := a.securitized + b.securitized
  otherIII := a.otherIII + b.otherIII
  listedPref := a.listedPref + b.listedPref
  directEquity := a.directEquity + b.directEquity
  unlistedPref := a.unlistedPref + b.unlistedPref
  industryAndEquityFunds := a.industryAndEquityFunds + b.industryAndEquityFunds
  residual := a.residual + b.residual

def Book.savings (b : Book) := (b.deposits.map Deposit.cost).sum

def Book.atBank (b : Book) (id : Nat) :=
  ((b.deposits.filter (·.bank == id)).map Deposit.cost).sum

def Book.total (b : Book) :=
  b.savings + b.otherI + b.otherII + b.securitized + b.otherIII + b.listedPref +
  b.directEquity + b.unlistedPref + b.industryAndEquityFunds + b.residual

def Book.preferred (b : Book) := b.listedPref + b.unlistedPref

theorem combined_costs (a b : Book) (id : Nat) :
    (a.combine b).total = a.total + b.total ∧
    (a.combine b).preferred = a.preferred + b.preferred ∧
    (a.combine b).atBank id = a.atBank id + b.atBank id := by
  simp [Book.total, Book.preferred, Book.atBank, Book.savings, Book.combine,
    List.filter_append, List.sum_append]
  omega

/-- Article 17(i)–(iv), excluding the cross-category preferred share cap. -/
def Book.categories (b : Book) : Bool :=
  let t := b.total
  decide (40*t ≤ 100*(b.savings + b.otherI) ∧ 10*t ≤ 100*b.savings ∧
    100*(b.otherII + b.securitized) ≤ 20*t ∧ 100*b.securitized ≤ 10*t ∧
    100*(b.otherIII + b.listedPref) ≤ 40*t ∧
    100*(b.directEquity + b.unlistedPref) ≤ 20*t ∧
    100*b.industryAndEquityFunds ≤ 10*t) &&
  b.deposits.all fun d => decide (100*b.atBank d.bank ≤ 25*b.savings)

theorem categories_iff (b : Book) :
    b.categories = true ↔
      (40*b.total ≤ 100*(b.savings + b.otherI) ∧ 10*b.total ≤ 100*b.savings ∧
       100*(b.otherII + b.securitized) ≤ 20*b.total ∧ 100*b.securitized ≤ 10*b.total ∧
       100*(b.otherIII + b.listedPref) ≤ 40*b.total ∧
       100*(b.directEquity + b.unlistedPref) ≤ 20*b.total ∧
       100*b.industryAndEquityFunds ≤ 10*b.total) ∧
      ∀ d ∈ b.deposits, 4*b.atBank d.bank ≤ b.savings := by
  simp only [Book.categories, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply and_congr_right
  intro _
  exact forall_congr' fun d => forall_congr' fun _ => by omega

structure TradingDay where
  date : DatedReference.Day
  originalRatiosConfirmed : Bool
  domestic : Book
  overseas : Book
  repoBalance : Nat
  nav : Nat
  deriving Repr

structure Checks where
  categories : Bool
  preferred : Bool
  repo : Bool
  deriving DecidableEq, Repr

/-- One trading day. Withhold assessment for an unconfirmed version or missing positive base. -/
def assess (d : TradingDay) : Option Checks :=
  let b := d.domestic.combine d.overseas
  if d.date < 20270101 ∨ d.originalRatiosConfirmed = false ∨ b.total = 0 ∨ d.nav = 0 then
    none
  else some ⟨b.categories, decide (100*b.preferred ≤ 5*b.total),
    decide (100*d.repoBalance ≤ 40*d.nav)⟩

theorem unavailable_iff (d : TradingDay) :
    assess d = none ↔ d.date < 20270101 ∨ d.originalRatiosConfirmed = false ∨
      d.domestic.total + d.overseas.total = 0 ∨ d.nav = 0 := by
  simp only [assess, (combined_costs d.domestic d.overseas 0).1]
  split <;> simp_all

theorem separate_limits (d : TradingDay) (c : Checks) (h : assess d = some c) :
    (c.preferred = true ↔ d.domestic.preferred + d.overseas.preferred ≤
      (d.domestic.total + d.overseas.total) / 20) ∧
    (c.repo = true ↔ 5*d.repoBalance ≤ 2*d.nav) := by
  obtain ⟨ht, hp, _⟩ := combined_costs d.domestic d.overseas 0
  simp only [assess] at h
  split at h
  · contradiction
  cases h
  simp only [decide_eq_true_eq, ht, hp]
  omega

theorem passes_iff (d : TradingDay) :
    assess d = some ⟨true, true, true⟩ ↔
      20270101 ≤ d.date ∧ d.originalRatiosConfirmed = true ∧
      0 < d.domestic.total + d.overseas.total ∧ 0 < d.nav ∧
      (d.domestic.combine d.overseas).categories = true ∧
      20*(d.domestic.preferred + d.overseas.preferred) ≤ d.domestic.total + d.overseas.total ∧
      5*d.repoBalance ≤ 2*d.nav := by
  obtain ⟨ht, hp, _⟩ := combined_costs d.domestic d.overseas 0
  cases h : d.originalRatiosConfirmed <;>
    simp [assess, h, ht, hp, and_assoc, Nat.pos_iff_ne_zero] <;> grind

/-- A nonempty supplied series, with no averaging across dates. -/
def seriesPass (days : List TradingDay) : Bool :=
  !days.isEmpty && days.all fun d => decide (assess d = some ⟨true, true, true⟩)

theorem series_iff (days : List TradingDay) :
    seriesPass days = true ↔ days ≠ [] ∧ ∀ d ∈ days,
      assess d = some ⟨true, true, true⟩ := by
  simp [seriesPass, List.all_eq_true]

/-- Exchange x listed and y unlisted preferred shares for sovereign bonds at equal cost. -/
def Book.swap (b : Book) (x y : Nat) (_hx : x ≤ b.listedPref)
    (_hy : y ≤ b.unlistedPref) : Book :=
  { b with
    otherI := b.otherI + x + y
    listedPref := b.listedPref - x
    unlistedPref := b.unlistedPref - y }

theorem swap_boundary (b : Book) (x y : Nat) (hx : x ≤ b.listedPref)
    (hy : y ≤ b.unlistedPref) :
    (b.swap x y hx hy).total = b.total ∧
    (b.categories = true → (b.swap x y hx hy).categories = true) ∧
    (100*(b.swap x y hx hy).preferred ≤ 5*(b.swap x y hx hy).total ↔
      b.preferred - b.total / 20 ≤ x + y) := by
  have ht : (b.swap x y hx hy).total = b.total := by
    simp only [Book.total, Book.swap, Book.savings]
    omega
  refine ⟨ht, ?_, ?_⟩
  · rw [categories_iff, categories_iff, ht]
    rintro ⟨h, banks⟩
    refine ⟨?_, banks⟩
    change 40*b.total ≤ 100*(b.savings + (b.otherI + x + y)) ∧ _
    simp only [Book.swap, Book.savings] at h ⊢
    omega
  · rw [ht]
    simp only [Book.preferred, Book.swap]
    omega

private def unitFen := 10000000000

private def sample : TradingDay where
  date := 20270105
  originalRatiosConfirmed := true
  domestic := { deposits := [1,2,3,4].map fun id => ⟨id, 5*unitFen⟩
                otherI := 64*unitFen
                listedPref := 3*unitFen
                unlistedPref := 3*unitFen }
  overseas := { otherIII := 10*unitFen }
  repoBalance := 32*unitFen
  nav := 80*unitFen

theorem acceptance :
    assess { sample with date := 20261231 } = none ∧
    assess sample = some ⟨true, false, true⟩ ∧
    assess { sample with domestic := sample.domestic.swap unitFen 0 (by decide) (by decide) } =
      some ⟨true, true, true⟩ ∧
    assess { sample with repoBalance := sample.repoBalance + 1 } =
      some ⟨true, false, false⟩ := by decide

end CnLaw.Semantics.NssfAllocation
