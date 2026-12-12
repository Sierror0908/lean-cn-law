import Init.Omega

namespace CnLaw.Semantics.CivilProcedureAndCompensation

/-- Road Traffic II art. 1(1): model the ceiling on total actual receipts,
    given court-determined loss and a verified already-paid amount. This is
    bookkeeping only, not a mandated order for potential payers. Units: fen. -/
def remainingCappedPayment (loss alreadyPaid proposed : Nat) : Nat :=
  min (loss - alreadyPaid) proposed

theorem remainingCappedPayment_le_and_saturated (loss alreadyPaid proposed : Nat) :
    remainingCappedPayment loss alreadyPaid proposed ≤ proposed ∧
    (loss ≤ alreadyPaid → remainingCappedPayment loss alreadyPaid proposed = 0) := by
  unfold remainingCappedPayment
  constructor
  · omega
  · intro h
    have hz : loss - alreadyPaid = 0 := Nat.sub_eq_zero_of_le h
    simp [hz]

theorem trafficReceiptsRespectCap (loss alreadyPaid proposed : Nat)
    (h : alreadyPaid ≤ loss) : alreadyPaid + remainingCappedPayment loss alreadyPaid proposed ≤ loss := by
  unfold remainingCappedPayment
  omega

/-- Road Traffic II art. 1(2), excess only under its premises; independent of
    computing the fault share or determining civil liability. Units: fen. -/
def trafficRecourse (ownerAdvance ownAdjudicatedShare : Nat) : Nat :=
  ownerAdvance - ownAdjudicatedShare

theorem trafficRecourseOnlyForExcess (advance share : Nat) :
    trafficRecourse advance share > 0 ↔ share < advance := by
  unfold trafficRecourse
  omega

end CnLaw.Semantics.CivilProcedureAndCompensation
