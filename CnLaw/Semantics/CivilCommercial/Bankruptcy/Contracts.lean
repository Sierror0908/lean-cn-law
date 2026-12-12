import CnLaw.Generated.CivilCommercial.EnterpriseBankruptcyLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 《企业破产法》第十八条（2007-06-01 施行）。只处理事实已核定的普通合同。
以受理为原点，按各日适用截止时刻结束后的快照计算。 -/
namespace CnLaw.Semantics.BankruptcyContracts

def source (paragraph : Nat) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.EnterpriseBankruptcyLaw.sec_18 [paragraph]

theorem both_paragraphs : (source 1).isSome = true ∧ (source 2).isSome = true := by
  decide

structure Scope where
  accepted : Bool
  formedBefore : Bool
  debtorUnfinished : Bool
  otherUnfinished : Bool
  specialTreatment : Bool

def applies (s : Scope) : Bool :=
  s.accepted && s.formedBefore && s.debtorUnfinished && s.otherUnfinished && !s.specialTreatment

/-- Only confirmed non-provision following a request triggers paragraph 2. -/
inductive Security where
  | unrequested | requestedPending | provided | withheldAfterRequest
  deriving DecidableEq, Repr

inductive Election where
  | terminate
  | perform (security : Security)
  deriving DecidableEq, Repr

/-- Receipt after acceptance. Reply time is measured from receipt.
Extension counts any verified adjustment to the ordinary thirty-day cutoff. -/
structure Demand where
  receipt : Nat
  extension : Nat
  replyAfter : Option Nat

/-- The two-month cutoff is an externally verified positive day offset.
The notice and reply fields record the first effective acts on the timeline.
An act on the final day counts if made by close. -/
structure Record where
  twoMonths : Nat
  demand : Option Demand
  notice : Option (Nat × Election)

def missed (now due : Nat) (act : Option Nat) : Bool :=
  decide (due ≤ now) && !(act.any fun day => decide (day ≤ due))

def lapse (r : Record) (now : Nat) : Bool :=
  missed now r.twoMonths (r.notice.map Prod.fst) ||
    r.demand.any fun d =>
      missed now (d.receipt + 30 + d.extension) (d.replyAfter.map (d.receipt + ·))

inductive Result where
  | outside | invalidCutoff | awaitingNotice | expressTermination
  | continued (security : Security)
  | deemedBySilence | deemedBySecurity
  deriving DecidableEq, Repr

/-- A late communication cannot displace an earlier lapse. -/
def assess (s : Scope) (r : Record) (now : Nat) : Result :=
  if !applies s then .outside
  else if r.twoMonths = 0 then .invalidCutoff
  else if lapse r now then .deemedBySilence
  else match r.notice.filter (fun n => decide (n.1 ≤ now)) with
    | none => .awaitingNotice
    | some (_, .terminate) => .expressTermination
    | some (_, .perform sec) =>
      if sec = .withheldAfterRequest then .deemedBySecurity else .continued sec

theorem outside_iff (s : Scope) (r : Record) (now : Nat) :
    assess s r now = .outside ↔ s.accepted = false ∨ s.formedBefore = false ∨
      s.debtorUnfinished = false ∨ s.otherUnfinished = false ∨ s.specialTreatment = true := by
  have guard : assess s r now = .outside ↔ applies s = false := by
    unfold assess
    split
    · simp_all
    · simp_all
      repeat' split
      all_goals simp
  rw [guard]
  simp [applies]
  grind

theorem invalid_cutoff (s : Scope) (r : Record) (now : Nat)
    (hs : applies s = true) (h : r.twoMonths = 0) :
    assess s r now = .invalidCutoff := by simp [assess, hs, h]

theorem missed_iff (now due : Nat) (act : Option Nat) :
    missed now due act = true ↔ due ≤ now ∧ ∀ day ∈ act, due < day := by
  cases act <;> simp [missed]

theorem lapse_iff (r : Record) (now : Nat) :
    lapse r now = true ↔
      (r.twoMonths ≤ now ∧ ∀ n ∈ r.notice, r.twoMonths < n.1) ∨
      ∃ d ∈ r.demand, d.receipt + 30 + d.extension ≤ now ∧
        ∀ day ∈ d.replyAfter, 30 + d.extension < day := by
  obtain ⟨m, d, n⟩ := r
  cases d with
  | none => cases n <;> simp [lapse, missed_iff]
  | some d =>
    obtain ⟨a, e, b⟩ := d
    cases b <;> cases n <;> simp [lapse, missed_iff, Nat.add_assoc]

/-- With fixed first acts (including late ones), passage of time cannot undo lapse. -/
theorem lapse_persists (r : Record) {t u : Nat} (h : t ≤ u)
    (expired : lapse r t = true) : lapse r u = true := by
  rw [lapse_iff] at *
  rcases expired with ⟨hm, hn⟩ | ⟨d, hd, ht, hb⟩
  · exact .inl ⟨Nat.le_trans hm h, hn⟩
  · exact .inr ⟨d, hd, Nat.le_trans ht h, hb⟩

theorem no_demand (s : Scope) (m now : Nat) (hs : applies s = true) (hm : 0 < m) :
    assess s ⟨m, none, none⟩ now =
      if m ≤ now then .deemedBySilence else .awaitingNotice := by
  simp [assess, lapse, missed, hs, Nat.ne_of_gt hm]

theorem first_expiry (s : Scope) (m a e now : Nat) (hs : applies s = true) (hm : 0 < m) :
    assess s ⟨m, some ⟨a, e, none⟩, none⟩ now =
      if min m (a + 30 + e) ≤ now then .deemedBySilence else .awaitingNotice := by
  simp [assess, lapse, missed, hs, Nat.ne_of_gt hm]
  split <;> split <;> first | rfl | omega

theorem day_29_to_30 (s : Scope) (m a : Nat) (hs : applies s = true)
    (remaining : m = a + 30 + 20) :
    assess s ⟨m, some ⟨a, 0, none⟩, none⟩ (a + 29) = .awaitingNotice ∧
    assess s ⟨m, some ⟨a, 0, none⟩, none⟩ (a + 30) = .deemedBySilence := by
  rw [first_expiry _ _ _ _ _ hs (by omega), first_expiry _ _ _ _ _ hs (by omega)]
  constructor <;> split <;> first | rfl | omega

theorem express_termination_iff (s : Scope) (r : Record) (now : Nat)
    (hs : applies s = true) (hm : 0 < r.twoMonths) :
    assess s r now = .expressTermination ↔ lapse r now = false ∧
      ∃ day, r.notice = some (day, .terminate) ∧ day ≤ now := by
  cases hl : lapse r now <;> simp [assess, hs, Nat.ne_of_gt hm, hl]
  cases r.notice with
  | none => simp
  | some p =>
    obtain ⟨day, choice⟩ := p
    by_cases h : day ≤ now <;> cases choice <;> simp [Option.filter, h]
    split <;> simp

theorem security_iff (s : Scope) (r : Record) (now : Nat)
    (hs : applies s = true) (hm : 0 < r.twoMonths) :
    assess s r now = .deemedBySecurity ↔ lapse r now = false ∧
      ∃ day, r.notice = some (day, .perform .withheldAfterRequest) ∧ day ≤ now := by
  cases hl : lapse r now <;> simp [assess, hs, Nat.ne_of_gt hm, hl]
  cases r.notice with
  | none => simp
  | some p =>
    obtain ⟨day, choice⟩ := p
    by_cases h : day ≤ now <;> cases choice <;> simp [Option.filter, h, and_assoc]

/-- A timely notice does not cure a missed reply, or conversely. -/
theorem late_act (s : Scope) (r : Record) (now : Nat)
    (hs : applies s = true) (hm : 0 < r.twoMonths)
    (late : lapse r now = true) :
    assess s r now = .deemedBySilence := by
  simp [assess, hs, Nat.ne_of_gt hm, late]

/-- Both final days are inclusive. Once both acts are timely, the security
facts alone distinguish continued performance from deemed termination. -/
theorem timely_performance (s : Scope) (m a e notice reply now : Nat) (sec : Security)
    (hs : applies s = true) (hm : 0 < m) (seen : notice ≤ now)
    (hn : notice ≤ m) (hr : reply ≤ 30 + e) :
    assess s ⟨m, some ⟨a, e, some reply⟩, some (notice, .perform sec)⟩ now =
      if sec = .withheldAfterRequest then .deemedBySecurity else .continued sec := by
  have bound : a + reply ≤ a + 30 + e := by omega
  simp [assess, hs, Nat.ne_of_gt hm, lapse, missed, hn, bound, Option.filter, seen]

end CnLaw.Semantics.BankruptcyContracts
