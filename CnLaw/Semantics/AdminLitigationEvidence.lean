import Init

/-!
行政诉讼法（2017 年修正）第 34–36 条，法释〔2018〕1 号第 34、163 条。
One item of evidence in first-instance litigation. Days are elapsed procedural
days from the indicated event (zero on that day), with calendar adjustments
already applied. Chronology and the court's factual findings are inputs.
-/
namespace CnLaw.Semantics.AdminLitigationEvidence

structure Extension where
  collectedWhenActMade : Bool
  unableForGoodCause : Bool
  /-- Written application to the court, measured from receipt of the complaint copy. -/
  writtenAfterReceipt : Option Nat
  courtGranted : Bool

def available (e : Extension) : Bool :=
  e.collectedWhenActMade && e.unableForGoodCause && e.courtGranted &&
    e.writtenAfterReceipt.any (· ≤ 15)

theorem available_iff (e : Extension) :
    available e = true ↔ e.collectedWhenActMade = true ∧ e.unableForGoodCause = true ∧
      e.courtGranted = true ∧ ∃ d ≤ 15, e.writtenAfterReceipt = some d := by
  cases e with
  | mk _ _ day _ => cases day <;> simp [available, Option.any, and_assoc]

theorem no_written_request (a b g : Bool) : available ⟨a, b, none, g⟩ = false := by
  simp [available]

theorem application_cutoff (d : Nat) :
    available ⟨true, true, some d, true⟩ = true ↔ d < 16 := by
  simp [available, Option.any]
  omega

structure ThirdParty where
  rightsAffected : Bool
  suppliedEvidence : Bool

inductive Filing where
  | omitted -- definitive non-production, not a pending deadline
  | submitted (afterCauseCeased : Nat) (furtherJustificationRaised : Bool)

inductive Result where
  | outsideExtension | timely | reviewFurtherGrounds | deemedAbsent | thirdPartyException
  deriving DecidableEq, Repr

def defaultEffect (t : ThirdParty) : Result :=
  if t.rightsAffected && t.suppliedEvidence then .thirdPartyException else .deemedAbsent

/-- Art. 34(2) applied to a completed extension. An additional asserted
ground needs review; it does not automatically renew the period. -/
def assess (e : Extension) (t : ThirdParty) (f : Filing) : Result :=
  if available e then
    match f with
    | .omitted => defaultEffect t
    | .submitted d further =>
      if d ≤ 15 then .timely else if further then .reviewFurtherGrounds else defaultEffect t
  else .outsideExtension

theorem excluded (e : Extension) (t : ThirdParty) (f : Filing) (h : available e = false) :
    assess e t f = .outsideExtension := by simp [assess, h]

theorem timely_iff (e : Extension) (t : ThirdParty) (d : Nat) (j : Bool) :
    assess e t (.submitted d j) = .timely ↔ available e = true ∧ d ≤ 15 := by
  simp [assess, defaultEffect] <;> (repeat' split) <;> simp_all

theorem further_grounds (e : Extension) (t : ThirdParty) (d : Nat)
    (h : available e = true) (hd : 15 < d) :
    assess e t (.submitted d true) = .reviewFurtherGrounds := by
  simp [assess, h, Nat.not_le.mpr hd]

theorem late_like_omitted (e : Extension) (t : ThirdParty) (d : Nat)
    (h : available e = true) (hd : 15 < d) :
    assess e t (.submitted d false) = assess e t .omitted ∧
    assess e t .omitted =
      if t.rightsAffected ∧ t.suppliedEvidence then .thirdPartyException else .deemedAbsent := by
  simp [assess, h, Nat.not_le.mpr hd, defaultEffect]

theorem absent_iff (e : Extension) (t : ThirdParty) (f : Filing) :
    assess e t f = .deemedAbsent ↔ available e = true ∧
      (f = .omitted ∨ ∃ d, f = .submitted d false ∧ 15 < d) ∧
      (t.rightsAffected = false ∨ t.suppliedEvidence = false) := by
  cases f <;> simp [assess, defaultEffect] <;> (repeat' split) <;> simp_all <;> grind
theorem day15_day16 (e : Extension) (t : ThirdParty) (h : available e = true) :
    assess e t (.submitted 15 false) = .timely ∧
    assess e t (.submitted 16 false) = defaultEffect t := by simp [assess, h]

inductive Party where
  | plaintiff | thirdParty

inductive Matter where
  | reason | evidence

/-- A matter raised in court and its history for that same party. -/
structure Response where
  raisedBy : Party
  matter : Matter
  raisedDuringAdministration : Bool
  correspondingEvidence : Bool
  supplementGranted : Bool

inductive Collector where
  | defendant | litigationAgent

inductive Source where
  | plaintiff | thirdParty | witness

structure Permissions where
  extend : Bool
  supplement : Bool
  /-- Independent collection during litigation under Art. 35. -/
  collectIndependently : Collector → Source → Bool

/-- Art. 36(2), scoped to first-instance responsive evidence (2002 evidence
provisions, Art. 2). The two court decisions concern distinct requests. -/
def permissions (e : Extension) (r : Response) : Permissions :=
  ⟨available e, !r.raisedDuringAdministration && r.correspondingEvidence && r.supplementGranted,
   fun _ _ => false⟩

theorem supplement_iff (e : Extension) (r : Response) :
    (permissions e r).supplement = true ↔ r.raisedDuringAdministration = false ∧
      r.correspondingEvidence = true ∧ r.supplementGranted = true := by
  simp [permissions, and_assoc]

theorem extension_independent (e e' : Extension) (r : Response) (c : Collector) (s : Source) :
    (permissions e r).supplement = (permissions e' r).supplement ∧
    (permissions e r).collectIndependently c s = false := by
  exact ⟨rfl, rfl⟩

theorem separate_grants (p : Party) (m : Matter) (x y : Bool) :
    let a := permissions ⟨true, true, some 15, x⟩ ⟨p, m, false, true, y⟩
    a.extend = x ∧ a.supplement = y := by simp [permissions, available, Option.any]

def demoOutput : IO Unit := do
  let e : Extension := ⟨true, true, some 15, true⟩
  for d in [15, 16] do
    let result := assess e ⟨true, false⟩ (.submitted d false)
    IO.println s!"行政诉讼延期举证（事由消除后第 {d} 日，无新事由，第三人未举证） {repr result}"

end CnLaw.Semantics.AdminLitigationEvidence
