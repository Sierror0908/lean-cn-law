import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Labor Contract Law (2012 amendment), arts. 39, 40 and 43, and SPC Labor
Dispute Interpretation (I) (effective 2021-01-01), art. 47. Only the worker's
damages claim based on omission of prior union notice is assessed. -/

namespace CnLaw.Semantics.UnionNoticeCure

private def source (s : Sec) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? s [1]

open Generated.LaborContractLaw in
theorem source_locations_exist :
    (source sec_39).isSome ∧ (source sec_40).isSome ∧ (source sec_43).isSome ∧
    (source Generated.LaborDisputeInterp1.sec_47).isSome := by decide

/-- Compliance is verified externally, including notice to the worker or
pay in lieu where required by article 40. -/
inductive Basis where
  | art39 | art40 | neither
  deriving DecidableEq, Repr

structure Facts where
  hasUnion : Option Bool
  basis : Option Basis
  priorNotice : Option Bool
  claimsDamagesForOmission : Option Bool
  deriving DecidableEq, Repr

inductive Outcome where
  | pending | outsideScope | support | preSuitException
  deriving DecidableEq, Repr

/-- Use a common chronological scale with zero as a valid origin.
Only enter the first effective completion. If the order within a day is
unknown, use unknown, never equal instants. Absent requires verified absence. -/
inductive Cure where
  | unknown
  | absent
  | completed (atTime : Nat)
  deriving DecidableEq, Repr

def timing : Option Nat → Cure → Outcome
  | none, _ | _, .unknown => .pending
  | some _, .absent => .support
  | some filed, .completed t => if t < filed then .preSuitException else .support

/-- Missing scope evidence takes priority. Timing matters only in scope. -/
def assess (f : Facts) (filed : Option Nat) (c : Cure) : Outcome :=
  match f.hasUnion, f.basis, f.priorNotice, f.claimsDamagesForOmission with
  | some true, some .art39, some false, some true
  | some true, some .art40, some false, some true => timing filed c
  | some _, some _, some _, some _ => .outsideScope
  | _, _, _, _ => .pending

def eligible (f : Facts) : Prop :=
  f.hasUnion = some true ∧ (f.basis = some .art39 ∨ f.basis = some .art40) ∧
  f.priorNotice = some false ∧ f.claimsDamagesForOmission = some true

def missing (f : Facts) : Prop :=
  f.hasUnion = none ∨ f.basis = none ∨ f.priorNotice = none ∨
  f.claimsDamagesForOmission = none

theorem timing_pending_iff (d : Option Nat) (c : Cure) :
    timing d c = .pending ↔ d = none ∨ c = .unknown := by
  cases d <;> cases c <;> simp [timing] <;> split <;> simp

theorem timing_exception_iff (d : Option Nat) (c : Cure) :
    timing d c = .preSuitException ↔
      ∃ filed t, d = some filed ∧ c = .completed t ∧ t < filed := by
  cases d <;> cases c <;> simp [timing] <;> split <;> simp_all

theorem timing_support_iff (d : Option Nat) (c : Cure) :
    timing d c = .support ↔
      ∃ filed, d = some filed ∧ (c = .absent ∨ ∃ t, c = .completed t ∧ filed ≤ t) := by
  cases d <;> cases c <;> simp [timing] <;> split <;> simp_all

theorem assessment_iff (f : Facts) (d : Option Nat) (c : Cure) (o : Outcome) :
    assess f d c = o ↔
      (missing f ∧ o = .pending) ∨
      (¬ missing f ∧ ¬ eligible f ∧ o = .outsideScope) ∨
      (eligible f ∧ timing d c = o) := by
  rcases f with ⟨(_|_|_), (_|_|_|_), (_|_|_), (_|_|_)⟩ <;>
    simp [assess, missing, eligible, eq_comm]

/-- Day offsets in June, with the same origin for both events. -/
theorem june_examples :
    let f : Facts := ⟨some true, some .art39, some false, some true⟩
    assess f (some 10) (.completed 9) = .preSuitException ∧
    assess f (some 10) (.completed 11) = .support ∧
    assess f (some 10) .absent = .support ∧
    assess f (some 10) .unknown = .pending := by decide

end CnLaw.Semantics.UnionNoticeCure
