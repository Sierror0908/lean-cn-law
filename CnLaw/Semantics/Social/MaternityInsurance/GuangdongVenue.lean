import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
广东省职工生育保险经办规程（粤医保规〔2024〕5号）第13–16、33条。
https://www.gdwc.gov.cn/zjwcybj/gkmlpt/content/1/1923/post_1923298.html
One insured person's covered expense. Eligibility, superseding rules and local
implementation (including applicable registration and employee prepayment
for reimbursement) are checked upstream. A route does not establish payment.
-/
namespace CnLaw.Semantics.GuangdongMaternityVenue

open CnLaw.Organization (TerritoryId)
open CnLaw.DatedReference (Day)
open OrganizationAuthority (isValidYmd)

inductive Event where
  | delivery | termination | familyPlanningSurgery
  deriving DecidableEq, Repr

/-- Art. 13. Admission for the specified event, need to treat a pregnancy
comorbidity or complication, and a compliant transfer to another designated
facility in Guangdong. Agency–facility settlement has no implied directness. -/
def transferSettlement (_event : Event) (inpatient treatmentNeeded
    otherDesignatedInProvince compliant : Bool) : Bool :=
  inpatient && treatmentNeeded && otherDesignatedInProvince && compliant

theorem transfer_iff (e : Event) (i t d c : Bool) :
    transferSettlement e i t d c = true ↔ i = true ∧ t = true ∧ d = true ∧ c = true := by
  simp [transferSettlement, and_assoc]

inductive Care where
  /-- Credential means any of the three Art. 15 alternatives. -/
  | localArea (designatedProvider credential compliant : Bool)
  | elsewhereInGuangdong (designated maternityServiceEnabled compliant : Bool)
  | crossProvince
  deriving DecidableEq, Repr

inductive Direct where
  | fundShare | permitted | nationalRules | unestablished
  deriving DecidableEq, Repr

/-- Arts. 14–15. Prospective channel, independent of actual settlement. -/
def direct : Care → Direct
  | .localArea true true true => .fundShare
  | .elsewhereInGuangdong true true true => .permitted
  | .crossProvince => .nationalRules
  | _ => .unestablished

theorem direct_iff (c : Care) :
    (direct c = .fundShare ↔ c = .localArea true true true) ∧
    (direct c = .permitted ↔ c = .elsewhereInGuangdong true true true) ∧
    (direct c = .nationalRules ↔ c = .crossProvince) := by
  cases c with
  | crossProvince => simp [direct]
  | localArea d k p | elsewhereInGuangdong d k p =>
    cases d <;> cases k <;> cases p <;> simp [direct]

inductive Settlement where
  | settled | cannotSettle | pendingOrUnknown
  deriving DecidableEq, Repr

structure Claim where
  event : Event
  occurred : Day
  filed : Day
  insuredThen : TerritoryId
  insuredNow : TerritoryId
  settlement : Settlement
  deriving Repr

/-- Nominal calendar comparison only. Adding 30000 to a YYYYMMDD key
shifts the year field by three. The bound is never emitted as a date. -/
def timely (d f : Day) : Bool :=
  isValidYmd d && isValidYmd f && decide (d < f ∧ f ≤ d + 30000)

theorem timely_iff (d f : Day) :
    timely d f = true ↔ isValidYmd d = true ∧ isValidYmd f = true ∧
      d < f ∧ f ≤ d + 30000 := by
  simp [timely, and_assoc]

theorem from_next_day (d n f : Day) (hn : OrganizationAuthority.nextYmdDay d = some n)
    (hd : isValidYmd d = true) (hf : isValidYmd f = true) :
    timely d f = true ↔ n ≤ f ∧ f ≤ d + 30000 := by
  have bound := (OrganizationAuthority.nextYmdDay_exact_bound hn).2 f hf
  rw [timely_iff]
  simp only [hd, hf, true_and]
  have h : d < f ↔ n ≤ f := by simpa using not_congr bound
  rw [h]

theorem anniversary (d : Day) (hd : isValidYmd d = true)
    (ha : isValidYmd (d + 30000) = true) :
    timely d d = false ∧ timely d (d + 30000) = true ∧
      ∀ f, d + 30000 < f → timely d f = false := by
  simp [timely, hd, ha]
  intros
  omega

/-- Art. 33. A conservative scope for this edition, not a forfeiture rule. -/
def inEdition (d : Day) : Bool :=
  isValidYmd d && decide (20240701 ≤ d ∧ d < 20270701)

theorem inEdition_iff (d : Day) :
    inEdition d = true ↔ isValidYmd d = true ∧ 20240701 ≤ d ∧ d < 20270701 := by
  simp [inEdition]

/-- Art. 16. Inputs use verified territory identities. No referral means
only that this model cannot direct the applicant under this edition. -/
def venue (c : Claim) : Option TerritoryId :=
  if inEdition c.occurred && inEdition c.filed && timely c.occurred c.filed &&
      decide (c.settlement = .cannotSettle) then some c.insuredThen else none

/-- The upper time limit is redundant inside this edition's own lifespan. -/
theorem venue_iff (c : Claim) (a : TerritoryId) :
    venue c = some a ↔ isValidYmd c.occurred = true ∧ isValidYmd c.filed = true ∧
      20240701 ≤ c.occurred ∧ c.occurred < c.filed ∧ c.filed < 20270701 ∧
      c.settlement = .cannotSettle ∧ c.insuredThen = a := by
  simp [venue, inEdition, timely_iff]
  grind

theorem no_venue_iff (c : Claim) :
    venue c = none ↔ isValidYmd c.occurred = false ∨ isValidYmd c.filed = false ∨
      c.occurred < 20240701 ∨ c.filed ≤ c.occurred ∨ 20270701 ≤ c.filed ∨
      c.settlement ≠ .cannotSettle := by
  simp [venue, inEdition, timely]
  grind

theorem transfer_invariant (c : Claim) (newArea : TerritoryId) :
    venue { c with insuredNow := newArea } = venue c := rfl

theorem cannot_redirect (c : Claim) (moved : c.insuredThen ≠ c.insuredNow) :
    venue c ≠ some c.insuredNow := by
  simp [venue_iff, moved]

theorem settled_excluded (c : Claim) :
    venue { c with settlement := .settled } = none := by
  simp [no_venue_iff]

example : venue ⟨.delivery, 20240815, 20260601, ⟨"甲"⟩, ⟨"乙"⟩, .cannotSettle⟩ =
    some ⟨"甲"⟩ := by decide

example : timely 20240815 20270815 = true ∧ inEdition 20270815 = false := by decide

end CnLaw.Semantics.GuangdongMaternityVenue
