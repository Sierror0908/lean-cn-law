import CnLaw.Semantics.Economic.Taxation.VatFilingBaseline

/-! PRC VAT Law arts. 5 and 38, effective 2026-01-01.
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
Check one verified fact pattern, not overall taxability. Reuse only the Gregorian
date guard: the applicable date is supplied, not computed from a filing period. -/
namespace CnLaw.Semantics.VatDeemedTransaction

open CnLaw.Semantics.VatFilingBaseline (Date eligible)

/-- Capacity in this event, not the person's registration history. -/
inductive Actor where
  | entity | individualBusiness | otherIndividual
  deriving DecidableEq, Repr

inductive Source where
  | selfProduced | commissionedByActor | purchased
  deriving DecidableEq, Repr

inductive Purpose where
  | collectiveWelfare | personalConsumption | otherConfirmed
  deriving DecidableEq, Repr

inductive Asset where
  | goods | intangible | immovable | financialProduct
  deriving DecidableEq, Repr

inductive Terms where
  | gratuitous | forConsideration
  deriving DecidableEq, Repr

/-- Separate inquiries. A goods-use answer does not resolve a transfer inquiry.
    Free service here excludes transfers of financial products and other listed assets. -/
inductive Event where
  | goodsUse (source : Source) (purpose : Purpose)
  | transfer (asset : Asset) (terms : Terms)
  | ordinaryFreeService
  deriving DecidableEq, Repr

inductive Result where
  | itemOne | itemTwo | itemThree | noMatch
  deriving DecidableEq, Repr

private def classify (a : Actor) : Event → Result
  | .goodsUse .purchased _ | .goodsUse _ .otherConfirmed => .noMatch
  | .goodsUse _ _ => if a == .otherIndividual then .noMatch else .itemOne
  | .transfer _ .forConsideration | .ordinaryFreeService => .noMatch
  | .transfer .goods .gratuitous => if a == .otherIndividual then .noMatch else .itemTwo
  | .transfer _ .gratuitous => .itemThree

/-- Missing or unresolved material facts, mixed or special cases: supply none.
    Only a confirmed single inquiry may yield some .noMatch. -/
def check (date : Option Date) (actor : Option Actor) (event : Option Event) : Option Result := do
  let d ← date
  if !eligible d then none else
    return classify (← actor) (← event)

theorem refused_iff (d : Option Date) (a : Option Actor) (e : Option Event) :
    check d a e = none ↔ d.map eligible ≠ some true ∨ a = none ∨ e = none := by
  cases d with
  | none => simp [check]
  | some day =>
    cases h : eligible day <;> cases a <;> cases e <;> simp [check, h]

theorem item_one_iff (d : Date) (a : Actor) (e : Event) :
    check (some d) (some a) (some e) = some .itemOne ↔
      eligible d = true ∧ (a = .entity ∨ a = .individualBusiness) ∧
      (match e with
       | .goodsUse s p => (s = .selfProduced ∨ s = .commissionedByActor) ∧
           (p = .collectiveWelfare ∨ p = .personalConsumption)
       | _ => False) := by
  cases h : eligible d <;> simp [check, h]
  cases e with
  | goodsUse s p => cases a <;> cases s <;> cases p <;> decide
  | transfer x t => cases a <;> cases x <;> cases t <;> decide
  | ordinaryFreeService => cases a <;> decide

theorem item_two_iff (d : Date) (a : Actor) (e : Event) :
    check (some d) (some a) (some e) = some .itemTwo ↔
      eligible d = true ∧ (a = .entity ∨ a = .individualBusiness) ∧
      e = .transfer .goods .gratuitous := by
  cases h : eligible d <;> simp [check, h]
  cases e with
  | goodsUse s p => cases a <;> cases s <;> cases p <;> decide
  | transfer x t => cases a <;> cases x <;> cases t <;> decide
  | ordinaryFreeService => cases a <;> decide

theorem item_three_iff (d : Date) (a : Actor) (e : Event) :
    check (some d) (some a) (some e) = some .itemThree ↔
      eligible d = true ∧ (e = .transfer .intangible .gratuitous ∨
        e = .transfer .immovable .gratuitous ∨ e = .transfer .financialProduct .gratuitous) := by
  cases h : eligible d <;> simp [check, h]
  cases e with
  | goodsUse s p => cases a <;> cases s <;> cases p <;> decide
  | transfer x t => cases a <;> cases x <;> cases t <;> decide
  | ordinaryFreeService => cases a <;> decide

theorem free_service (d : Date) (a : Actor) :
    check (some d) (some a) (some .ordinaryFreeService) = some .noMatch ↔
      eligible d = true := by
  cases h : eligible d <;> simp [check, h, classify]

theorem no_match_iff (d : Date) (a : Actor) (e : Event) :
    check (some d) (some a) (some e) = some .noMatch ↔
      eligible d = true ∧ match e with
      | .goodsUse s p => a = .otherIndividual ∨ s = .purchased ∨ p = .otherConfirmed
      | .transfer x t => t = .forConsideration ∨ (x = .goods ∧ a = .otherIndividual)
      | .ordinaryFreeService => True := by
  cases h : eligible d <;> simp [check, h]
  cases e with
  | goodsUse s p => cases a <;> cases s <;> cases p <;> decide
  | transfer x t => cases a <;> cases x <;> cases t <;> decide
  | ordinaryFreeService => simp [classify]

private def day : Option Date := some ⟨2026, 1, 1⟩

example : check day (some .entity) (some (.goodsUse .selfProduced .collectiveWelfare)) =
    some .itemOne := rfl
example : check day (some .individualBusiness)
    (some (.goodsUse .commissionedByActor .personalConsumption)) = some .itemOne := rfl
example : check day (some .otherIndividual)
    (some (.goodsUse .selfProduced .personalConsumption)) = some .noMatch := rfl
example : check day (some .entity) (some (.goodsUse .purchased .collectiveWelfare)) =
    some .noMatch := rfl
example : check day (some .entity) (some (.goodsUse .selfProduced .otherConfirmed)) =
    some .noMatch := rfl
-- No sourcing condition for a gratuitous transfer, including purchased goods.
example : check day (some .entity) (some (.transfer .goods .gratuitous)) = some .itemTwo := rfl
example : check day (some .individualBusiness) (some (.transfer .goods .gratuitous)) =
    some .itemTwo := rfl
example : check day (some .otherIndividual) (some (.transfer .goods .gratuitous)) =
    some .noMatch := rfl
example : check day (some .otherIndividual) (some (.transfer .intangible .gratuitous)) =
    some .itemThree := rfl
example : check day (some .individualBusiness) (some (.transfer .immovable .gratuitous)) =
    some .itemThree := rfl
example : check day (some .otherIndividual) (some (.transfer .financialProduct .gratuitous)) =
    some .itemThree := rfl
example : check day (some .entity) (some (.transfer .immovable .forConsideration)) =
    some .noMatch := rfl
example : check day (some .entity) (some .ordinaryFreeService) = some .noMatch := rfl
example : check day none (some (.transfer .goods .gratuitous)) = none := rfl
example : check day (some .entity) none = none := rfl
example : check none (some .entity) (some (.transfer .goods .gratuitous)) = none := rfl
example : check (some ⟨2025, 12, 31⟩) (some .entity)
    (some (.transfer .goods .gratuitous)) = none := rfl
example : check (some ⟨2026, 2, 29⟩) (some .entity)
    (some (.transfer .goods .gratuitous)) = none := rfl

end CnLaw.Semantics.VatDeemedTransaction
