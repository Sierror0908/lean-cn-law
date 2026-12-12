import CnLaw.Semantics.CivilCommercial.Company.CompanyLaw

/-! 《公司法》（2023 年修订）第 163 条第 1、2 款。
股份有限公司为他人取得本公司或其母公司股份提供资助，排除员工持股计划。
以分计，已发行股本固定且为正，累计不冲回。其他程序及特别限制另核。 -/
namespace CnLaw.Semantics.CompanyLaw.Assistance

/-- 股东会已作有效决议，或提交董事会记录。无回避，eligible 为全体董事人数。 -/
inductive Resolution where
  | shareholders
  | board (charter mandate : Bool) (votes : MeetingVotes)
  | missing

/-- 第 120 条准用第 68 条第 1 款的三人下限。此处核赞成票，不套用回购出席门槛。 -/
def approved : Resolution → Bool
  | .shareholders => true
  | .board charter mandate v =>
    (charter || mandate) && v.consistent && decide (3 ≤ v.eligible ∧ 2 * v.eligible ≤ 3 * v.yes)
  | .missing => false

theorem board_iff (c m : Bool) (v : MeetingVotes) :
    approved (.board c m v) = true ↔ (c = true ∨ m = true) ∧
      v.yes ≤ v.present ∧ v.present ≤ v.eligible ∧ 3 ≤ v.eligible ∧
      (2 * v.eligible + 2) / 3 ≤ v.yes := by
  simp [approved, MeetingVotes.consistent, and_assoc]
  omega

structure Grant where
  fen : Nat
  companyInterest : Bool
  resolution : Resolution

def ready (g : Grant) : Bool := g.companyInterest && approved g.resolution

theorem ready_iff (g : Grant) :
    ready g = true ↔ g.companyInterest = true ∧
      match g.resolution with
      | .shareholders => True
      | .missing => False
      | .board c m v =>
        (c = true ∨ m = true) ∧ v.yes ≤ v.present ∧ v.present ≤ v.eligible ∧
        3 ≤ v.eligible ∧ (2 * v.eligible + 2) / 3 ≤ v.yes := by
  rcases g with ⟨amount, interest, r⟩
  cases r <;> simp [ready, board_iff, show approved .missing = false from rfl,
    show approved .shareholders = true from rfl]

/-- 每个前缀（含期初）都检查累计额。零额记录仍核验决议和公司利益。 -/
def check (capital prior : Nat) : List Grant → Bool
  | [] => decide (0 < capital ∧ 10 * prior ≤ capital)
  | g :: gs => decide (0 < capital ∧ 10 * prior ≤ capital) && ready g &&
    check capital (prior + g.fen) gs

theorem check_iff (capital prior : Nat) (gs : List Grant) :
    check capital prior gs = true ↔
      (∀ g ∈ gs, ready g = true) ∧ 0 < capital ∧
      10 * (prior + (gs.map Grant.fen).sum) ≤ capital := by
  induction gs generalizing prior with
  | nil => simp [check]
  | cons g gs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, ih, List.forall_mem_cons,
      List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨⟨_, hg⟩, hs, hc, h⟩
      exact ⟨⟨hg, hs⟩, hc, by omega⟩
    · rintro ⟨⟨hg, hs⟩, hc, h⟩
      exact ⟨⟨⟨hc, by omega⟩, hg⟩, hs, hc, by omega⟩

theorem installments_iff (capital prior : Nat) (gs : List Grant)
    (hc : 0 < capital) (hr : ∀ g ∈ gs, ready g = true) :
    check capital prior gs = true ↔ prior + (gs.map Grant.fen).sum ≤ capital / 10 := by
  rw [check_iff, and_iff_right hr, and_iff_right hc]
  omega

theorem invalid_opening (capital prior : Nat) (gs : List Grant)
    (h : capital = 0 ∨ capital < 10 * prior) : check capital prior gs = false := by
  cases gs <;> simp [check, show ¬ (0 < capital ∧ 10 * prior ≤ capital) by omega]

theorem zero_grant (capital prior : Nat) (b : Bool) (r : Resolution) (gs : List Grant) :
    check capital prior (⟨0, b, r⟩ :: gs) = true ↔
      b = true ∧ approved r = true ∧ check capital prior gs = true := by
  simp [check_iff, ready, and_assoc]

theorem last_fen (capital prior : Nat) (r : Resolution) (hc : 0 < capital)
    (hp : 10 * prior ≤ capital) (hr : approved r = true) :
    let room := capital / 10 - prior
    check capital prior [⟨room, true, r⟩] = true ∧
    check capital prior [⟨room + 1, true, r⟩] = false := by
  simp [check, ready, hr, hc, hp]
  omega

theorem seven_directors :
    let test := fun yes amount => check 1_000_000_000 90_000_000
      [⟨amount, true, .board true false ⟨7, 7, yes⟩⟩]
    test 5 10_000_000 = true ∧ test 5 10_000_100 = false ∧ test 4 10_000_000 = false := by
  decide

end CnLaw.Semantics.CompanyLaw.Assistance
