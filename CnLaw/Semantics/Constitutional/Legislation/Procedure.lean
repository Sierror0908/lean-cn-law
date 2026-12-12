import CnLaw.Generated.Constitutional.LegislationLaw

/-! Selected bill procedures in the 2023 Legislation Law.
Counts refer to distinct qualified members. Voting queries concern the threshold
once the voting text has been duly submitted to the competent plenary. -/
namespace CnLaw.Semantics.Legislation

inductive Assembly where
  | nationalCongress | standingCommittee
  deriving DecidableEq, Repr

/-- Arts. 18 and 30, the joint-signature route only. A delegation has its own
route under Art. 18. Sufficient signatures permit submission for an agenda decision. -/
def signaturesSufficient (assembly : Assembly) (signers : Nat) : Prop :=
  (match assembly with | .nationalCongress => 30 | .standingCommittee => 10) ≤ signers

theorem signatures_differ (n : Nat) :
    signaturesSufficient .standingCommittee n ∧ ¬signaturesSufficient .nationalCongress n ↔
      10 ≤ n ∧ n < 30 := by
  simp [signaturesSufficient]

/-- Arts. 27, 44 and 52. The denominator is the whole body.
Impossible counts are distinguished from a valid vote below threshold. -/
def wholeBodyVote (members attending yes : Nat) : Option Bool :=
  if members = 0 ∨ attending > members ∨ yes > attending then none
  else some (decide (members < 2 * yes))

theorem invalid_vote_iff (members attending yes : Nat) :
    wholeBodyVote members attending yes = none ↔
      members = 0 ∨ attending > members ∨ yes > attending := by
  unfold wholeBodyVote
  split <;> simp_all

theorem passage_iff (members attending yes : Nat) :
    wholeBodyVote members attending yes = some true ↔
      0 < members ∧ attending ≤ members ∧ yes ≤ attending ∧ members < 2 * yes := by
  unfold wholeBodyVote
  split <;> simp_all <;> omega

/-- For any positive k, k+1 of 2k+1 attendees can favor the bill and still
fall short in a body with 2k+2 members. -/
theorem attending_majority_can_fall_short (k : Nat) (hk : 0 < k) :
    2*k+1 < 2*(k+1) ∧ wholeBodyVote (2*k+2) (2*k+1) (k+1) = some false := by
  constructor
  · omega
  · simp [wholeBodyVote] <;> omega

end CnLaw.Semantics.Legislation
