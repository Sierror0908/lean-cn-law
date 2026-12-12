import CnLaw.Generated.Social.SocialInsuranceAdministrationArticle46
import Std.Tactic

/-! Article 46 of the Social Insurance Administration Regulations, effective
2023-12-01. Reconcile already established basic-pension overpayment and
recovery facts. Eligibility, fraud, payment agreements, and permissible
offset amounts are determined outside the ledger. -/

namespace CnLaw.Semantics.PensionOverpaymentRecovery

theorem source_article :
    CnLaw.Generated.SocialInsuranceAdministrationArticle46.sec_46.articleNo = 46 ∧
    CnLaw.Generated.SocialInsuranceAdministrationArticle46.sec_46.subs = [("1", .inForce)] :=
  by decide

inductive Channel where
  | repayment
  | offset
  deriving DecidableEq, Repr

structure Debt where
  id : Nat
  assessedFen : Nat
  deriving DecidableEq, Repr

/-- Confirmed allocation and amount. Every payment has one canonical
transaction ID shared across channels, including when a record is resubmitted. -/
structure Recovery where
  debtId : Nat
  transactionId : Nat
  channel : Channel
  amountFen : Nat
  deriving DecidableEq, Repr

structure Ledger where
  debtId : Nat
  remainingFen : Nat
  postedIds : List Nat
  deriving DecidableEq, Repr

/-- Post only a positive, fresh transaction allocated to the same debt and
within the balance. For incremental use, supply the ledger from a successful
reconciliation or prior post. A failed post returns no ledger. -/
def post (ledger : Ledger) (entry : Recovery) : Option Ledger :=
  if entry.debtId = ledger.debtId ∧ entry.transactionId ∉ ledger.postedIds ∧
      0 < entry.amountFen ∧ entry.amountFen ≤ ledger.remainingFen then
    some ⟨ledger.debtId, ledger.remainingFen - entry.amountFen, entry.transactionId :: ledger.postedIds⟩
  else none

private def replay (ledger : Ledger) : List (Option Recovery) → Option Ledger
  | [] => some ledger
  | none :: _ => none
  | some entry :: rest => (post ledger entry).bind (fun next => replay next rest)

/-- Supply the complete ledger history in chronological order. Missing debt
facts, missing history or incomplete individual entries require review.
An explicitly empty history starts at the assessed balance. -/
def reconcile (debt : Option Debt) (history : Option (List (Option Recovery))) : Option Ledger :=
  match debt, history with
  | some debt, some entries => replay ⟨debt.id, debt.assessedFen, []⟩ entries
  | _, _ => none

theorem post_rejected_iff (ledger : Ledger) (entry : Recovery) :
    post ledger entry = none ↔
      entry.debtId ≠ ledger.debtId ∨ entry.transactionId ∈ ledger.postedIds ∨
      entry.amountFen = 0 ∨ ledger.remainingFen < entry.amountFen := by
  by_cases sameDebt : entry.debtId = ledger.debtId <;>
    by_cases duplicate : entry.transactionId ∈ ledger.postedIds <;>
    simp [post, sameDebt, duplicate] <;> omega

private theorem replay_accounting (start finish : Ledger)
    (entries : List (Option Recovery)) (validStart : start.postedIds.Nodup)
    (accepted : replay start entries = some finish) :
    none ∉ entries ∧ finish.debtId = start.debtId ∧
      finish.remainingFen + ((entries.filterMap id).map Recovery.amountFen).sum =
        start.remainingFen ∧
      finish.postedIds =
        ((entries.filterMap id).map Recovery.transactionId).reverse ++ start.postedIds ∧
      finish.postedIds.Nodup := by
  induction entries generalizing start with
  | nil =>
    simp [replay] at accepted
    subst finish
    simpa using validStart
  | cons first rest ih =>
    cases first with
    | none => simp [replay] at accepted
    | some entry =>
      simp only [replay, post] at accepted
      split at accepted
      next eligible =>
        rcases eligible with ⟨_, fresh, _, fits⟩
        simp only [Option.bind] at accepted
        have distinct : (entry.transactionId :: start.postedIds).Nodup :=
          List.nodup_cons.mpr ⟨fresh, validStart⟩
        obtain ⟨complete, debt, balance, posted, unique⟩ := ih _ distinct accepted
        simp only [List.mem_cons, reduceCtorEq, false_or, List.filterMap_cons, id,
          List.map_cons, List.sum_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        exact ⟨complete, debt, by dsimp at balance; omega, posted, unique⟩
      next => simp at accepted

theorem reconcile_accounting (debt : Debt) (entries : List (Option Recovery)) (ledger : Ledger)
    (accepted : reconcile (some debt) (some entries) = some ledger) :
    none ∉ entries ∧ ledger.debtId = debt.id ∧
      ledger.remainingFen + ((entries.filterMap id).map Recovery.amountFen).sum =
        debt.assessedFen ∧
      ledger.postedIds = ((entries.filterMap id).map Recovery.transactionId).reverse ∧
      ledger.postedIds.Nodup := by
  simpa using replay_accounting ⟨debt.id, debt.assessedFen, []⟩ ledger entries
    List.nodup_nil accepted

theorem missing_facts_pending (debt : Option Debt) (history : Option (List (Option Recovery))) :
    reconcile none history = none ∧ reconcile debt none = none := by
  cases debt <;> simp [reconcile]

theorem incomplete_entry_pending (debt : Debt) (entries : List (Option Recovery))
    (missing : none ∈ entries) :
    reconcile (some debt) (some entries) = none := by
  cases result : reconcile (some debt) (some entries) with
  | none => rfl
  | some ledger => exact False.elim ((reconcile_accounting debt entries ledger result).1 missing)

theorem post_balance_boundary (ledger : Ledger) (entry : Recovery)
    (sameDebt : entry.debtId = ledger.debtId) (fresh : entry.transactionId ∉ ledger.postedIds)
    (positive : 0 < ledger.remainingFen) :
    post ledger { entry with amountFen := ledger.remainingFen } =
      some ⟨ledger.debtId, 0, entry.transactionId :: ledger.postedIds⟩ ∧
    post ledger { entry with amountFen := ledger.remainingFen + 1 } = none := by
  simp [post, sameDebt, fresh, positive]

theorem zero_balance_blocks_post (ledger : Ledger) (entry : Recovery)
    (settled : ledger.remainingFen = 0) : post ledger entry = none := by
  apply (post_rejected_iff _ _).mpr
  omega

theorem updated_balance_examples :
    reconcile (some ⟨1, 480_000⟩) (some [some ⟨1, 1, .repayment, 180_000⟩]) =
      some ⟨1, 300_000, [1]⟩ ∧
    reconcile (some ⟨1, 480_000⟩)
      (some [some ⟨1, 1, .repayment, 180_000⟩, some ⟨1, 2, .offset, 350_000⟩]) = none ∧
    reconcile (some ⟨1, 480_000⟩)
      (some [some ⟨1, 1, .repayment, 180_000⟩, some ⟨1, 2, .offset, 300_000⟩]) =
        some ⟨1, 0, [2, 1]⟩ ∧
    reconcile (some ⟨1, 480_000⟩)
      (some [some ⟨1, 1, .repayment, 180_000⟩, some ⟨1, 1, .offset, 180_000⟩]) = none ∧
    post ⟨1, 300_000, [1]⟩ ⟨2, 2, .offset, 100_000⟩ = none := by
  decide

end CnLaw.Semantics.PensionOverpaymentRecovery
