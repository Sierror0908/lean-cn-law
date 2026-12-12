import CnLaw.Generated.Procedural.OnlineJudicialAuction
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 法释〔2016〕18号第20、21条。连续竞价的完整有效记录，时间为入系统毫秒数。
法院确认的资格、顺序及增价幅度合规性由上游核验。 -/
namespace CnLaw.Semantics.OnlineJudicialAuction

open Generated.OnlineJudicialAuction

theorem sources_exist :
    [(sec_20, 1), (sec_20, 2), (sec_21, 1), (sec_21, 2), (sec_21, 3)].all
      (fun (s, n) => (TextPosition.ofPath? Generated.corpusDigest? s [n]).isSome) = true := by
  decide

structure Bid where
  code : Nat
  entered : Nat
  fen : Nat
  /-- 0 表示普通竞买人，正值越大顺序越在先。 -/
  priority : Nat
  deriving DecidableEq, Repr

structure State where
  deadline : Nat
  lastEntry : Nat
  leader : Bid
  deriving DecidableEq, Repr

inductive Result where
  | unsold
  | sold (final : State)
  deriving DecidableEq, Repr

def extend (deadline entered : Nat) := max deadline (entered + 300000)

theorem window (d t : Nat) (before : t < d) :
    (extend d t = d ↔ t + 300000 ≤ d) ∧
    (d < extend d t ↔ d < t + 300000 ∧ t < d) ∧
    (d ≤ t + 300000 → extend d t = t + 300000) := by
  unfold extend
  omega

/-- 同价同序保留原记录。只有优先购买权人可以追平。 -/
def choose (a b : Bid) : Bid :=
  if a.fen < b.fen ∨ (a.fen = b.fen ∧ a.priority < b.priority) then b else a

def advance (s : State) (b : Bid) : State :=
  ⟨extend s.deadline b.entered, b.entered, choose s.leader b⟩

def replay (s : State) : List Bid → Option State
  | [] => some s
  | b :: bs =>
    if s.lastEntry ≤ b.entered ∧ b.entered < s.deadline ∧
        (s.leader.fen < b.fen ∨ (s.leader.fen = b.fen ∧ 0 < b.priority)) then
      replay (advance s b) bs
    else none

/-- none 表示输入不符合回放前提。空流单独表示第26条流拍。 -/
def auction (start stop reserve : Nat) (bids : List Bid) : Option Result :=
  if start + 86400000 ≤ stop ∧ 0 < reserve then
    match bids with
    | [] => some .unsold
    | b :: bs =>
      if start ≤ b.entered ∧ b.entered < stop ∧ reserve ≤ b.fen then
        (replay ⟨extend stop b.entered, b.entered, b⟩ bs).map Result.sold
      else none
  else none

theorem empty_iff (a d r : Nat) (bs : List Bid) :
    auction a d r bs = some .unsold ↔ a + 86400000 ≤ d ∧ 0 < r ∧ bs = [] := by
  cases bs <;> simp [auction] <;> omega

theorem invalid_setup (a d r : Nat) (bs : List Bid) (h : d < a + 86400000 ∨ r = 0) :
    auction a d r bs = none := by
  unfold auction
  rw [ite_eq_right (by omega)]

theorem reject_first (a d r : Nat) (b : Bid) (bs : List Bid)
    (h : b.entered < a ∨ d ≤ b.entered ∨ b.fen < r) :
    auction a d r (b :: bs) = none := by
  unfold auction
  split
  · simp only [ite_eq_right (by omega : ¬ (a ≤ b.entered ∧ b.entered < d ∧ r ≤ b.fen))]
  · rfl

theorem single_iff (a d r : Nat) (b : Bid) :
    auction a d r [b] = some (.sold ⟨extend d b.entered, b.entered, b⟩) ↔
      a + 86400000 ≤ d ∧ 0 < r ∧ a ≤ b.entered ∧ b.entered < d ∧ r ≤ b.fen := by
  simp [auction, replay, and_assoc]

theorem reject_entry (s : State) (b : Bid) (bs : List Bid)
    (h : b.entered < s.lastEntry ∨ s.deadline ≤ b.entered ∨ b.fen < s.leader.fen ∨
      (b.fen = s.leader.fen ∧ b.priority = 0)) :
    replay s (b :: bs) = none := by
  rw [replay, ite_eq_right (by omega)]

theorem choose_rules (a b : Bid) :
    (a.fen < b.fen → choose a b = b) ∧
    (a.fen = b.fen → a.priority < b.priority → choose a b = b) ∧
    (a.fen = b.fen → b.priority ≤ a.priority → choose a b = a) := by
  unfold choose
  split <;> grind

/-- 任意成功后缀，包括同价落败者的出价，都不能缩短当前竞价期。 -/
theorem deadline_mono (s out : State) (bs : List Bid) (ok : replay s bs = some out) :
    s.deadline ≤ out.deadline := by
  induction bs generalizing s with
  | nil => simp [replay] at ok; exact ok ▸ Nat.le_refl _
  | cons b bs ih =>
    rw [replay] at ok
    split at ok
    · exact Nat.le_trans (Nat.le_max_left _ _) (ih _ ok)
    · contradiction

/-- 对所有记录证明最高价和最高同价顺序，并保证胜者确实来自输入。 -/
theorem best (s out : State) (bs : List Bid) (ok : replay s bs = some out) :
    out.leader ∈ s.leader :: bs ∧
    ∀ b ∈ s.leader :: bs, b.fen ≤ out.leader.fen ∧
      (b.fen = out.leader.fen → b.priority ≤ out.leader.priority) := by
  induction bs generalizing s with
  | nil => simp [replay] at ok; subst s; simp
  | cons b bs ih =>
    rw [replay] at ok
    split at ok
    · obtain ⟨mem, bound⟩ := ih _ ok
      simp only [advance, choose, List.mem_cons] at mem bound ⊢
      split at mem <;> grind
    · contradiction

/-- 任意多个同价、同序或顺序靠后的后续报价都不替换先出价人。 -/
theorem retain (s out : State) (bs : List Bid) (ok : replay s bs = some out)
    (h : ∀ b ∈ bs, b.fen ≤ s.leader.fen ∧
      (b.fen = s.leader.fen → b.priority ≤ s.leader.priority)) :
    out.leader = s.leader := by
  induction bs generalizing s with
  | nil => simp [replay] at ok; exact ok.symm ▸ rfl
  | cons b bs ih =>
    rw [replay] at ok
    split at ok
    · have hb := h b (by simp)
      have same : (advance s b).leader = s.leader := by
        simp only [advance, choose, ite_eq_right (by omega : ¬ (s.leader.fen < b.fen ∨
          s.leader.fen = b.fen ∧ s.leader.priority < b.priority))]
      rw [← same]
      apply ih _ ok
      rw [same]
      exact fun c hc => h c (by simp [hc])
    · contradiction

theorem outcome (a d r : Nat) (bs : List Bid) (out : State)
    (ok : auction a d r bs = some (.sold out)) :
    d ≤ out.deadline ∧ out.leader ∈ bs ∧
    ∀ b ∈ bs, b.fen ≤ out.leader.fen ∧
      (b.fen = out.leader.fen → b.priority ≤ out.leader.priority) := by
  cases bs with
  | nil => simp [auction] at ok
  | cons b bs =>
    simp [auction] at ok
    obtain ⟨_, _, h⟩ := ok
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) (deadline_mono _ _ _ h), best _ _ _ h⟩

theorem priority_protected (a d r : Nat) (bs : List Bid) (out : State) (b : Bid)
    (ok : auction a d r bs = some (.sold out)) (mem : b ∈ bs)
    (highest : ∀ c ∈ bs, c.fen ≤ b.fen) :
    out.leader.fen = b.fen ∧ b.priority ≤ out.leader.priority := by
  obtain ⟨_, actual, bound⟩ := outcome a d r bs out ok
  have eq := Nat.le_antisymm (highest _ actual) (bound _ mem).1
  exact ⟨eq, (bound _ mem).2 eq.symm⟩

theorem losing_match_extends (s : State) (b : Bid)
    (ordered : s.lastEntry ≤ b.entered) (before : b.entered < s.deadline)
    (late : s.deadline < b.entered + 300000)
    (tie : s.leader.fen = b.fen) (preferred : 0 < b.priority)
    (rank : b.priority ≤ s.leader.priority) :
    replay s [b] = some ⟨b.entered + 300000, b.entered, s.leader⟩ := by
  simp [replay, ordered, before, tie, preferred, advance,
    (window _ _ before).2.2 (Nat.le_of_lt late), (choose_rules _ _).2.2 tie rank]

/-- 前日中午为时间零点。 -/
def noon := auction 0 86400000 10000 [⟨1, 86280000, 10000, 1⟩, ⟨2, 86520000, 10000, 2⟩]

theorem noon_result :
    noon = some (.sold ⟨86820000, 86520000, ⟨2, 86520000, 10000, 2⟩⟩) := by decide

end CnLaw.Semantics.OnlineJudicialAuction
