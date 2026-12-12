import CnLawNational.S.Procedural.S004

/-!
《中华人民共和国仲裁法》（2025 年修订，2026-03-01 施行）第 27–31 条。
限适用本版的境内普通机构仲裁，单一争议。排除第 27 条第 3 款、
第 82、93、94 条特殊场景。认定事实、法源和例外见 docs/legal-mapping.md。
-/

namespace CnLaw.Semantics.ArbitrationAgreement
open CnLawNational.S.Procedural.S004

theorem statutory_paths :
    (s_27.hasPath [2,1] && s_27.hasPath [2,2] && s_27.hasPath [2,3] &&
     s_28.hasPath [1,1] && s_28.hasPath [1,2] && s_28.hasPath [1,3] &&
     s_29.live "1" && s_30.live "1" && s_30.live "2" &&
     s_31.live "1" && s_31.live "2") = true := by decide

inductive Gap where
  | omitted | unclear
  deriving DecidableEq, Repr

inductive Supplement where
  | negotiating | agreed | failed
  deriving DecidableEq, Repr

/-- 先解释原约定。名称有误但能确定机构也属于 determined。 -/
inductive Term where
  | determined
  | deficient (reason : Gap) (progress : Supplement)
  deriving DecidableEq, Repr

def Term.resolved : Term → Bool
  | .determined | .deficient _ .agreed => true
  | _ => false

def Term.failed : Term → Bool
  | .deficient _ .failed => true
  | _ => false

theorem failed_iff (t : Term) :
    t.failed = true ↔ ∃ g, t = .deficient g .failed := by
  cases t with
  | determined => simp [Term.failed]
  | deficient _ s => cases s <;> simp [Term.failed]

theorem resolved_iff (t : Term) :
    t.resolved = true ↔ t = .determined ∨ ∃ g, t = .deficient g .agreed := by
  cases t with
  | determined => simp [Term.resolved]
  | deficient _ s => cases s <;> simp [Term.resolved]

inductive Form where
  | clause | otherWriting | missing
  deriving DecidableEq, Repr

inductive Capacity where
  | full | limited | absent
  deriving DecidableEq, Repr

inductive Contract where
  | effective | notFormed | changed | ineffective | terminated | revoked | invalid
  deriving DecidableEq, Repr

structure Agreement where
  form : Form
  mutualIntent : Bool
  arbitrable : Bool
  first : Capacity
  second : Capacity
  compelledByOther : Bool
  matter : Term
  institution : Term
  deriving Repr

inductive Status where
  | expressBasisMissing | invalid28 | invalid29 | awaitingSupplement | passes
  deriving DecidableEq, Repr

/-- 仅检查本章所列要件。并存事由先报告第 28 条，不判断其他无效事由。 -/
def assess (a : Agreement) (_main : Contract) : Status :=
  if a.form = .missing ∨ a.mutualIntent = false then .expressBasisMissing
  else if a.arbitrable = false ∨ a.first ≠ .full ∨ a.second ≠ .full ∨
      a.compelledByOther = true then .invalid28
  else if a.matter.failed || a.institution.failed then .invalid29
  else if a.matter.resolved && a.institution.resolved then .passes
  else .awaitingSupplement

def Express (a : Agreement) : Prop := a.form ≠ .missing ∧ a.mutualIntent = true

def Eligible (a : Agreement) : Prop :=
  Express a ∧ a.arbitrable = true ∧ a.first = .full ∧ a.second = .full ∧
    a.compelledByOther = false

theorem missing_iff (a : Agreement) (c : Contract) :
    assess a c = .expressBasisMissing ↔ ¬ Express a := by
  simp [assess, Express]; grind

theorem invalid28_iff (a : Agreement) (c : Contract) :
    assess a c = .invalid28 ↔ Express a ∧ ¬ Eligible a := by
  simp [assess, Eligible, Express]; grind

theorem invalid29_iff (a : Agreement) (c : Contract) :
    assess a c = .invalid29 ↔ Eligible a ∧
      (a.matter.failed = true ∨ a.institution.failed = true) := by
  simp [assess, Eligible, Express]; grind

theorem pending_iff (a : Agreement) (c : Contract) :
    assess a c = .awaitingSupplement ↔ Eligible a ∧
      a.matter.failed = false ∧ a.institution.failed = false ∧
      (a.matter.resolved = false ∨ a.institution.resolved = false) := by
  simp [assess, Eligible, Express]; grind

private theorem resolved_not_failed (t : Term) (h : t.resolved = true) :
    t.failed = false := by
  cases t with
  | determined => rfl
  | deficient _ s => cases s <;> simp_all [Term.resolved, Term.failed]

theorem passes_iff (a : Agreement) (c : Contract) :
    assess a c = .passes ↔ Eligible a ∧
      a.matter.resolved = true ∧ a.institution.resolved = true := by
  have hm := resolved_not_failed a.matter
  have hi := resolved_not_failed a.institution
  simp [assess, Eligible, Express]; grind

theorem independent (a : Agreement) (c d : Contract) :
    assess a c = assess a d := rfl

theorem supplement_both (a : Agreement) (h : Eligible a) (x y : Gap) (c : Contract) :
    assess { a with matter := .deficient x .agreed,
                    institution := .deficient y .agreed } c = .passes :=
  (passes_iff _ _).mpr ⟨h, rfl, rfl⟩

inductive Forum where
  | institution | tribunal | court
  deriving DecidableEq, Repr

/-- 每方至多一次异议，请求与异议同时提出。时点按事件先后编号。 -/
structure Request where
  forum : Forum
  time : Nat
  deriving Repr

inductive Route where
  | noRequest | priorDecision | late | requested (forum : Forum)
  | courtPriority | unresolvedPair
  deriving DecidableEq, Repr

def route (hearing : Nat) (decided : Bool) (x y : Option Request) : Route :=
  if decided then .priorDecision else
  match x, y with
  | none, none => .noRequest
  | some r, none | none, some r =>
    if r.time < hearing then .requested r.forum else .late
  | some r, some s =>
    if r.time ≥ hearing ∨ s.time ≥ hearing then .late
    else if r.forum = s.forum then .requested r.forum
    else if r.forum = .court ∨ s.forum = .court then .courtPriority
    else .unresolvedPair

theorem prior_excluded (n : Nat) (x y : Option Request) :
    route n true x y = .priorDecision := rfl

theorem no_request (n : Nat) : route n false none none = .noRequest := rfl

theorem single_request (n : Nat) (r : Request) :
    route n false (some r) none = route n false none (some r) ∧
    (route n false none (some r) = .requested r.forum ↔ r.time < n) := by
  simp [route]

theorem late_pair_iff (n : Nat) (r s : Request) :
    route n false (some r) (some s) = .late ↔ n ≤ r.time ∨ n ≤ s.time := by
  simp [route]; grind

theorem court_priority_iff (n : Nat) (b : Bool) (r s : Request) :
    route n b (some r) (some s) = .courtPriority ↔
      b = false ∧ r.time < n ∧ s.time < n ∧
      ((r.forum = .court ∧ s.forum ≠ .court) ∨
       (s.forum = .court ∧ r.forum ≠ .court)) := by
  simp [route]; grind

theorem institution_tribunal (i j n : Nat) (hi : i < n) (hj : j < n) :
    route n false (some ⟨.institution, i⟩) (some ⟨.tribunal, j⟩) =
      .unresolvedPair := by simp [route, Nat.not_le.mpr hi, Nat.not_le.mpr hj]

theorem supplemented_dispute (a : Agreement) (h : Eligible a)
    (hm : a.matter.resolved = true) (i j n : Nat) (hi : i < n) (hj : j < n) :
    assess { a with institution := .deficient .unclear .agreed } .invalid = .passes ∧
    route n false (some ⟨.tribunal, i⟩) (some ⟨.court, j⟩) = .courtPriority :=
  ⟨(passes_iff _ _).mpr ⟨h, hm, rfl⟩,
   (court_priority_iff _ _ _ _).mpr ⟨rfl, hi, hj, .inr ⟨rfl, by simp⟩⟩⟩

example : assess ⟨.clause, true, true, .full, .full, false, .determined,
    .deficient .unclear .agreed⟩ .invalid = .passes ∧
    route 3 false (some ⟨.tribunal, 1⟩) (some ⟨.court, 2⟩) = .courtPriority := by decide

end CnLaw.Semantics.ArbitrationAgreement
