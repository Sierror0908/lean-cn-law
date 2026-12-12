import CnLaw.Semantics.Criminal.GeneralProvisions.CriminalApplicability

/-! 《刑事诉讼法》第288–290条与法释〔2021〕1号第587、590条。
限公诉案件、本人参与、事实输入已核定的情形。 -/
namespace CnLaw.Semantics.CriminalReconciliation

open CriminalApplicability (Fault Institution)

inductive Chapter where
  | four | five | dereliction | other
  deriving DecidableEq, Repr

/-- 可能判处的刑罚。较轻刑罚单列，有期徒刑用正整数月。 -/
inductive Penalty where
  | lighter
  | fixed (months : {n : Nat // 0 < n})
  | heavier
  deriving Repr

def within (limit : Nat) : Penalty → Bool
  | .lighter => true
  | .fixed m => decide (m.val ≤ limit)
  | .heavier => false

structure Charge where
  chapter : Chapter
  privateDispute : Bool
  fault : Fault
  penalty : Penalty

/-- 第288条第一款两项可以重叠。 -/
def covered (c : Charge) : Bool :=
  (c.privateDispute && (decide (c.chapter = .four) || decide (c.chapter = .five)) &&
    within 36 c.penalty) ||
  (decide (c.fault = .negligent) && decide (c.chapter ≠ .dereliction) && within 84 c.penalty)

structure Parties where
  sincereRemorse : Bool
  forgivenessObtained : Bool
  victimWilling : Bool

/-- 至本次犯罪的间隔按日历月向上取整，恰五年为60，刚超过为61。 -/
structure Prior where
  fault : Fault
  monthsCeil : Nat

def bars (p : Prior) : Bool :=
  decide (p.fault = .intentional) && decide (p.monthsCeil ≤ 60)

def eligible (c : Charge) (a : Parties) (history : List Prior) : Bool :=
  covered c && a.sincereRemorse && a.forgivenessObtained && a.victimWilling &&
    !history.any bars

theorem eligibility_iff (c : Charge) (a : Parties) (ps : List Prior) :
    eligible c a ps = true ↔
      ((c.privateDispute ∧ (c.chapter = .four ∨ c.chapter = .five) ∧ within 36 c.penalty) ∨
       (c.fault = .negligent ∧ c.chapter ≠ .dereliction ∧ within 84 c.penalty)) ∧
      a.sincereRemorse ∧ a.forgivenessObtained ∧ a.victimWilling ∧
      ∀ p ∈ ps, p.fault = .intentional → 60 < p.monthsCeil := by
  simp [eligible, covered, bars, List.any_eq_true, Bool.eq_false_iff, and_assoc]

theorem intentional_limit (ch : Chapter) (d : Bool) (m : {n : Nat // 0 < n}) :
    covered ⟨ch, d, .intentional, .fixed m⟩ = true ↔
      d ∧ (ch = .four ∨ ch = .five) ∧ m.val ≤ 36 := by
  simp [covered, within, and_assoc]

theorem negligent_limit (ch : Chapter) (d : Bool) (m : {n : Nat // 0 < n}) :
    covered ⟨ch, d, .negligent, .fixed m⟩ = true ↔
      ch ≠ .dereliction ∧ m.val ≤ 84 := by
  cases ch <;> simp [covered, within] <;> omega

theorem dereliction_excluded (d : Bool) (f : Fault) (s : Penalty) :
    covered ⟨.dereliction, d, f, s⟩ = false := by simp [covered]

theorem recent_blocks (c : Charge) (a : Parties) (ps : List Prior) (m : Nat)
    (mem : (⟨.intentional, m⟩ : Prior) ∈ ps) (recent : m ≤ 60) :
    eligible c a ps = false := by
  simp only [Bool.eq_false_iff, ne_eq, eligibility_iff]
  exact fun h => (Nat.not_lt_of_ge recent) (h.2.2.2.2 _ mem rfl)

theorem prepend_iff (c : Charge) (a : Parties) (ps : List Prior) (p : Prior) :
    eligible c a (p :: ps) = true ↔
      eligible c a ps ∧ (p.fault = .intentional → 60 < p.monthsCeil) := by
  simp only [eligibility_iff, List.forall_mem_cons]
  exact ⟨fun ⟨r,s,t,u,v,w⟩ => ⟨⟨r,s,t,u,w⟩,v⟩,
         fun ⟨⟨r,s,t,u,w⟩,v⟩ => ⟨r,s,t,u,v,w⟩⟩

/-- 第587条。申请仅影响法院能否主持协商。 -/
def mustInform (c : Charge) (a : Parties) (ps : List Prior) (clear sufficient : Bool) :=
  eligible c a ps && clear && sufficient

def mayConvene (c : Charge) (a : Parties) (ps : List Prior) (clear sufficient request : Bool) :=
  mustInform c a ps clear sufficient && request

theorem court_duties (c : Charge) (a : Parties) (ps : List Prior) (x y r : Bool) :
    (mustInform c a ps x y = true ↔ eligible c a ps ∧ x ∧ y) ∧
    (mayConvene c a ps x y r = true ↔ eligible c a ps ∧ x ∧ y ∧ r) := by
  simp [mayConvene, mustInform, and_assoc]

/-- 第289条的和解及初审状态，与第590条的法院异议复审分开。 -/
inductive Agreement where
  | absent | awaitingReview | reviewed (voluntary lawful : Bool)

def valid : Agreement → Bool
  | .reviewed v l => v && l
  | _ => false

def mustHearAndReview (c : Charge) (a : Parties) (ps : List Prior) (settled : Bool) :=
  eligible c a ps && settled

theorem review_required (c : Charge) (a : Parties) (ps : List Prior) (settled : Bool) :
    mustHearAndReview c a ps settled = true ↔ eligible c a ps ∧ settled := by
  simp [mustHearAndReview]

/-- 第289条初次制书，参见刑诉解释第591条和检察规则第498条。
限相应阶段其他条件均已核实、尚未制书的案件。 -/
def mustDraft (c : Charge) (a : Parties) (ps : List Prior) (g : Agreement) :=
  eligible c a ps && valid g

theorem draft_iff (c : Charge) (a : Parties) (ps : List Prior) (g : Agreement) :
    mustDraft c a ps g = true ↔ eligible c a ps ∧ g = .reviewed true true := by
  cases g with
  | reviewed v l => cases v <;> cases l <;> simp [mustDraft, valid]
  | _ => simp [mustDraft, valid]

theorem review_before_drafting (c : Charge) (a : Parties) (ps : List Prior)
    (ok : eligible c a ps = true) (v l : Bool) :
    mustHearAndReview c a ps true = true ∧
    mustDraft c a ps .awaitingReview = false ∧
    (mustDraft c a ps (.reviewed v l) = false ↔ ¬v ∨ ¬l) := by
  cases v <;> cases l <;> simp [mustHearAndReview, mustDraft, valid, ok]

theorem refusal_blocks (c : Charge) (a : Parties) (ps : List Prior)
    (h : a.victimWilling = false) :
    eligible c a ps = false ∧ mustDraft c a ps (.reviewed true true) = false := by
  simp [mustDraft, eligible, h]

inductive Response where
  | outsideArt590 | reviewPending | confirm | invalidate | invalidateAndRedraft
  deriving DecidableEq, Repr

/-- 第590条。复审结论与初始意愿分开。重新和解仅指认定无效后。 -/
inductive Review where
  | pending
  | completed (voluntary lawful renewed : Bool)

def respond (o : Institution) (objection : Bool) (review : Review) : Response :=
  if (o ≠ .police ∧ o ≠ .procuratorate) ∨ objection = false then .outsideArt590
  else match review with
    | .pending => .reviewPending
    | .completed v l renewed =>
      if v && l then .confirm else if renewed then .invalidateAndRedraft else .invalidate

theorem review_trigger (o : Institution) (b : Bool) :
    respond o b .pending = .reviewPending ↔ (o = .police ∨ o = .procuratorate) ∧ b := by
  cases o <;> cases b <;> decide

theorem review_results (o : Institution) (h : o = .police ∨ o = .procuratorate) (v l r : Bool) :
    (respond o true (.completed v l r) = .confirm ↔ v ∧ l) ∧
    (respond o true (.completed v l r) = .invalidate ↔ (¬v ∨ ¬l) ∧ ¬r) ∧
    (respond o true (.completed v l r) = .invalidateAndRedraft ↔ (¬v ∨ ¬l) ∧ r) := by
  rcases h with rfl | rfl <;> cases v <;> cases l <;> cases r <;> decide

theorem no_objection (o : Institution) (review : Review) :
    respond o false review = .outsideArt590 := by simp [respond]

/-- 第290条，仅问本条能否提供不起诉选项，不预测决定。 -/
def mayDecline (c : Charge) (a : Parties) (ps : List Prior)
    (agreement : Agreement) (minor noPenaltyNeeded : Bool) :=
  eligible c a ps && valid agreement && minor && noPenaltyNeeded

theorem discretion_iff (c : Charge) (a : Parties) (ps : List Prior) (g : Agreement) (m n : Bool) :
    mayDecline c a ps g m n = true ↔ eligible c a ps ∧ g = .reviewed true true ∧ m ∧ n := by
  cases g with
  | reviewed v l => cases v <;> cases l <;> simp [mayDecline, valid, and_assoc]
  | _ => simp [mayDecline, valid]

theorem agreement_insufficient (c : Charge) (a : Parties) (ps : List Prior)
    (ok : eligible c a ps = true) :
    mustHearAndReview c a ps true = true ∧
    mayDecline c a ps (.reviewed true true) false true = false ∧
    mayDecline c a ps (.reviewed true true) true false = false ∧
    mayDecline c a ps (.reviewed true true) true true = true := by
  simp [mustHearAndReview, mayDecline, valid, ok]

theorem private_dispute_boundary (ch : Chapter) (h : ch = .four ∨ ch = .five) :
    let a : Parties := ⟨true, true, true⟩
    let c : Charge := ⟨ch, true, .intentional, .fixed ⟨36, by decide⟩⟩
    eligible c a [] = true ∧
    eligible {c with penalty := .fixed ⟨37, by decide⟩} a [] = false ∧
    eligible {c with privateDispute := false} a [] = false ∧
    eligible c a [⟨.intentional, 48⟩] = false := by
  rcases h with rfl | rfl <;> decide

theorem seven_year_case (d : Bool) :
    let c : Charge := ⟨.other, d, .negligent, .fixed ⟨84, by decide⟩⟩
    let a : Parties := ⟨true, true, true⟩
    mustInform c a [] true true = true ∧
    eligible c a [⟨.intentional, 48⟩] = false ∧
    eligible c a [⟨.intentional, 60⟩] = false ∧
    eligible c a [⟨.intentional, 61⟩, ⟨.negligent, 48⟩] = true := by
  cases d <;> decide

end CnLaw.Semantics.CriminalReconciliation
