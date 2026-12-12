import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-!
《企业破产法》（2007-06-01 施行）第62、63条的一般召开条件与通知排期。
金额用分，日期用同一日序，限无顺延情形。结果不判定决议效力。
-/
namespace CnLaw.Semantics.Bankruptcy.Meeting

/-- 同一向主席提议群体的不重复金额。零分母及超额输入无法核定比例。 -/
def quarter (total : Nat) (parts : List Nat) : Option Bool :=
  if total = 0 ∨ total < sumFen parts then none
  else some (decide (total ≤ 4 * sumFen parts))

theorem quarter_invalid (t : Nat) (xs : List Nat) :
    quarter t xs = none ↔ t = 0 ∨ t < sumFen xs := by
  simp [quarter]
  omega

theorem quarter_iff (t : Nat) (xs : List Nat) :
    quarter t xs = some true ↔
      0 < t ∧ sumFen xs ≤ t ∧ (t + 3) / 4 ≤ sumFen xs := by
  unfold quarter
  split <;> simp <;> omega

theorem below_quarter_iff (t : Nat) (xs : List Nat) :
    quarter t xs = some false ↔ 4 * sumFen xs < t := by
  unfold quarter
  split <;> simp <;> omega

private theorem sum_append (xs ys : List Nat) :
    sumFen (xs ++ ys) = sumFen xs + sumFen ys := by
  induction xs with
  | nil => simp [sumFen]
  | cons _ _ ih => simp [sumFen, ih, Nat.add_assoc]

/-- 任意位置的一笔拆为任意多笔，保留包括异常在内的判定结果。 -/
theorem split_claim (t x : Nat) (front pieces back : List Nat) (h : sumFen pieces = x) :
    quarter t (front ++ pieces ++ back) = quarter t (front ++ x :: back) := by
  simp only [quarter, sum_append, sumFen, h, Nat.add_assoc]

/-- 后三路仅记录实际向主席提出的提议。独立事由不依赖债权人金额数据。 -/
structure Later where
  courtNecessary : Bool := false
  managerToChair : Bool := false
  committeeToChair : Bool := false
  creditorsToChair : Option (Nat × List Nat) := none

def triggered (p : Later) : Option Bool :=
  if p.courtNecessary || p.managerToChair || p.committeeToChair then some true
  else match p.creditorsToChair with
    | none => some false
    | some (t, xs) => quarter t xs

theorem independent_ground (p : Later)
    (h : p.courtNecessary ∨ p.managerToChair ∨ p.committeeToChair) :
    triggered p = some true := by
  rcases h with h | h | h <;> simp [triggered, h]

theorem creditors_only (t : Nat) (xs : List Nat) :
    triggered { creditorsToChair := some (t, xs) } = some true ↔
      0 < t ∧ sumFen xs ≤ t ∧ (t + 3) / 4 ≤ sumFen xs :=
  quarter_iff t xs

inductive Meeting where
  | first (courtConvened : Bool) (filingEnd : Nat)
  | later (grounds : Later)

def basis (day : Nat) : Meeting → Option Bool
  | .first court e => some (court && decide (e < day ∧ day ≤ e + 15))
  | .later p => triggered p

/-- 法发〔2020〕14号第16点另列。第二种构造仅在快速审理且全体已知债权人
同意具体缩短期限时使用。正天数为本模型范围，不处理当日通知。 -/
inductive NoticeRule where
  | ordinary
  | fastAgreed (days : Nat) (range : 0 < days ∧ days < 15)

def lead : NoticeRule → Nat
  | .ordinary => 15
  | .fastAgreed d _ => d

/-- 完整已知债权人名册每人一项，记录管理人有效通知日，缺通知为 none。 -/
def notified (r : NoticeRule) (day : Nat) (records : List (Option Nat)) : Bool :=
  records.all fun
    | none => false
    | some n => decide (n + lead r ≤ day)

/-- 通知已确定不满足时即可排除，否则保留比例无法核定的状态。 -/
def meets (m : Meeting) (r : NoticeRule) (day : Nat) (records : List (Option Nat)) :
    Option Bool :=
  if notified r day records then basis day m else some false

theorem first_iff (court : Bool) (e d : Nat) :
    basis d (.first court e) = some true ↔ court = true ∧ e < d ∧ d ≤ e + 15 := by
  simp [basis]

theorem unresolved_iff (m : Meeting) (r : NoticeRule) (d : Nat) (ns : List (Option Nat)) :
    meets m r d ns = none ↔ notified r d ns = true ∧ basis d m = none := by
  unfold meets
  split <;> simp_all

theorem meets_iff (m : Meeting) (r : NoticeRule) (d : Nat) (ns : List (Option Nat)) :
    meets m r d ns = some true ↔ basis d m = some true ∧
      ∀ a ∈ ns, ∃ n, a = some n ∧ n + lead r ≤ d := by
  have hn : notified r d ns = true ↔ ∀ a ∈ ns, ∃ n, a = some n ∧ n + lead r ≤ d := by
    simp only [notified, List.all_eq_true]
    apply forall_congr'
    intro a
    cases a <;> simp
  rw [← hn]
  unfold meets
  split <;> simp_all

theorem missing_notice (m : Meeting) (r : NoticeRule) (d : Nat)
    (ns : List (Option Nat)) (h : none ∈ ns) : meets m r d ns = some false := by
  have hf : ¬ notified r d ns = true := by
    simp only [notified, List.all_eq_true]
    exact fun hall => Bool.false_ne_true (hall none h)
  simp [meets, hf]

theorem short_notice (m : Meeting) (r : NoticeRule) (d n : Nat)
    (ns : List (Option Nat)) (h : some n ∈ ns) (late : d < n + lead r) :
    meets m r d ns = some false := by
  have hf : ¬ notified r d ns = true := by
    simp only [notified, List.all_eq_true]
    intro hall
    exact Nat.not_le.mpr late (of_decide_eq_true (hall (some n) h))
  simp [meets, hf]

/-- 普通程序首次会议存在可行排期，当且仅当法院召集且每人至迟于申报期满日获通知。 -/
theorem first_feasible (court : Bool) (e : Nat) (ns : List (Option Nat)) :
    (∃ d, meets (.first court e) .ordinary d ns = some true) ↔
      court = true ∧ ∀ a ∈ ns, ∃ n, a = some n ∧ n ≤ e := by
  simp only [meets_iff, basis, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, lead]
  constructor
  · rintro ⟨d, ⟨hc, _, hd⟩, hn⟩
    refine ⟨hc, fun a ha => ?_⟩
    obtain ⟨n, he, hl⟩ := hn a ha
    exact ⟨n, he, by omega⟩
  · rintro ⟨hc, hn⟩
    refine ⟨e + 15, ⟨hc, by omega, Nat.le_refl _⟩, fun a ha => ?_⟩
    obtain ⟨n, he, hl⟩ := hn a ha
    exact ⟨n, he, by omega⟩

private def atQuarter : Meeting :=
  .later { creditorsToChair := some (400000000, [100000000]) }

example : basis 30 atQuarter = some true ∧
    meets atQuarter .ordinary 30 [some 15, some 16] = some false ∧
    meets atQuarter .ordinary 30 [some 15, some 15] = some true ∧
    meets atQuarter (.fastAgreed 14 (by decide)) 30 [some 15, some 16] = some true := by
  decide

end CnLaw.Semantics.Bankruptcy.Meeting
