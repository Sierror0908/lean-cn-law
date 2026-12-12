import Init

/-!
《中华人民共和国民事诉讼法》（2023 年修正）第 85、227、228 条与
《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》（2022 年修正）
第 431、432、435–437 条。版本、官方链接及适用前提见 docs/legal-mapping.md。

同一申请、同一债权债务关系、单一债务人。只处理能按项分离的事由。
已排除整体终结、撤销等事由。各项形式审查事实及裁定由外部提供。
-/
namespace CnLaw.Semantics.PaymentOrderClaims

/-- 以收到后经过的日数记时，0 含收到当日收件后。extra 为已核实的顺延日数。
    now 表示观察日内，故最后一日尚未过完。 -/
structure Window where
  now : Nat
  extra : Nat := 0

def Window.last (w : Window) : Nat := 15 + w.extra

/-- 第 435 条四项；只录入法院就该项认定的事由。 -/
inductive Ground where
  | inadmissible | applicationRejected | terminationRequired | reasonableDoubt
  deriving DecidableEq, Repr

inductive Review where
  | pending | rejected | withdrawn | sustained (ground : Ground)
  deriving DecidableEq, Repr

/-- 后三种履行困难均指对债务本身无异议。written 为向法院提出的其他书面异议。 -/
inductive Response where
  | written (review : Review)
  | oral | suitInOtherCourt | inabilityOnly | extensionOnly | changeOfMethodOnly
  deriving DecidableEq, Repr

/-- 一份文书涉及多项时按请求编号拆分；day 取依法认定的提出日。 -/
structure Entry where
  claim : Nat
  day : Nat
  response : Response
  deriving Repr

inductive Effect where
  | neutral | awaitingReview | lapse
  deriving DecidableEq, Repr

def effect (w : Window) (i : Nat) (e : Entry) : Effect :=
  if e.claim = i ∧ e.day ≤ w.now ∧ e.day ≤ w.last then
    match e.response with
    | .written (.sustained _) => .lapse
    | .written .pending => .awaitingReview
    | _ => .neutral
  else .neutral

inductive Outcome where
  | lapsed | pending | performed | stillOpen | mayApply
  deriving DecidableEq, Repr

/-- 以观察时点的完整记录为准。pending 仅表示暂缓给出执行结论。 -/
def assess (w : Window) (entries : List Entry) (paid : Nat → Bool) (i : Nat) : Outcome :=
  if entries.any (fun e => effect w i e == .lapse) then .lapsed
  else if entries.any (fun e => effect w i e == .awaitingReview) then .pending
  else if paid i then .performed
  else if w.last < w.now then .mayApply
  else .stillOpen

/-- 按请求编号筛选，重复编号只列一次。 -/
def select (ids : List Nat) (w : Window) (es : List Entry) (paid : Nat → Bool)
    (out : Outcome) : List Nat :=
  ids.eraseDups.filter fun i => assess w es paid i == out

variable (w : Window) (es : List Entry) (paid : Nat → Bool) (i : Nat)

theorem neutral_prepend (e : Entry) (h : effect w i e = .neutral) :
    assess w (e :: es) paid i = assess w es paid i := by
  simp [assess, h]

/-- 第 432 条：任意一批仅涉及其他项的记录，不改变本项任何处理结果。 -/
theorem other_claims (more : List Entry) (h : ∀ e ∈ more, e.claim ≠ i) :
    assess w (more ++ es) paid i = assess w es paid i := by
  induction more with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.cons_append, neutral_prepend w _ paid i e (by simp [effect, h.1]), ih h.2]

theorem late (e : Entry) (h : w.last < e.day) :
    assess w (e :: es) paid i = assess w es paid i :=
  neutral_prepend w es paid i e (by simp [effect, Nat.not_le.mpr h])

theorem ineffective (d : Nat) (r : Response)
    (h : (∀ g, r ≠ .written (.sustained g)) ∧ r ≠ .written .pending) :
    assess w (⟨i, d, r⟩ :: es) paid i = assess w es paid i := by
  apply neutral_prepend
  cases r with
  | written v => cases v <;> simp_all [effect]
  | _ => simp [effect]

/-- 末日书面异议经审查成立即属期内。 -/
theorem last_day (g : Ground) (h : w.last ≤ w.now) :
    assess w (⟨i, w.last, .written (.sustained g)⟩ :: es) paid i = .lapsed := by
  simp [assess, effect, h]

def timely (e : Entry) : Prop := e.claim = i ∧ e.day ≤ w.now ∧ e.day ≤ 15 + w.extra

private theorem lapse_iff (e : Entry) :
    effect w i e = .lapse ↔ timely w i e ∧ ∃ g, e.response = .written (.sustained g) := by
  unfold effect
  split
  · rename_i h
    simp only [timely, Window.last] at *
    cases e.response with
    | written v => cases v <;> simp [h]
    | _ => simp [h]
  · rename_i h
    change ¬ timely w i e at h
    simp [h]

private theorem pending_iff (e : Entry) :
    effect w i e = .awaitingReview ↔ timely w i e ∧ e.response = .written .pending := by
  unfold effect
  split
  · rename_i h
    unfold Window.last at h
    cases e.response with
    | written v => cases v <;> simp [timely, h]
    | _ => simp [timely, h]
  · rename_i h
    change ¬ timely w i e at h
    simp [h]

private theorem branch_eq (p : Prop) [Decidable p] (x y z : Outcome) :
    (if p then x else y) = z ↔ (p ∧ x = z) ∨ (¬p ∧ y = z) := by
  by_cases h : p <;> simp [h]

theorem lapsed_iff (ids : List Nat) :
    i ∈ select ids w es paid .lapsed ↔ i ∈ ids ∧
      ∃ e ∈ es, timely w i e ∧ ∃ g, e.response = .written (.sustained g) := by
  simp [select, assess, List.any_eq_true, lapse_iff, branch_eq]

theorem may_apply_iff (ids : List Nat) :
    i ∈ select ids w es paid .mayApply ↔ i ∈ ids ∧
      (∀ e ∈ es, timely w i e → ∀ g, e.response ≠ .written (.sustained g)) ∧
      (∀ e ∈ es, timely w i e → e.response ≠ .written .pending) ∧
      paid i = false ∧ 15 + w.extra < w.now := by
  simp [select, assess, List.any_eq_true, lapse_iff, pending_iff, Window.last, branch_eq]
  intros
  by_cases h : 15 + w.extra < w.now <;> simp [h]

/-- 审查已结、期满仍未履行时，执行申请项恰为失效项在请求集中的补集。 -/
theorem complement (ids : List Nat) (member : i ∈ ids) (expired : w.last < w.now)
    (unpaid : paid i = false)
    (resolved : ∀ e ∈ es, timely w i e → e.response ≠ .written .pending) :
    i ∈ select ids w es paid .mayApply ↔ i ∉ select ids w es paid .lapsed := by
  unfold Window.last at expired
  simp [may_apply_iff, lapsed_iff, member, expired, unpaid]
  exact fun _ => resolved

theorem before_expiry (ids : List Nat) (h : w.now ≤ w.last) :
    i ∉ select ids w es paid .mayApply := by
  intro hi
  exact Nat.not_lt.mpr h ((may_apply_iff w es paid i ids).mp hi).2.2.2.2

theorem empty (out : Outcome) : select [] w es paid out = [] := rfl

def exampleClaims : Outcome → List Nat :=
  select [1, 2] { now := 16 }
    [⟨1, 15, .written (.sustained .reasonableDoubt)⟩, ⟨2, 15, .extensionOnly⟩]
    (fun _ => false)

theorem two_claims :
    exampleClaims .lapsed = [1] ∧ exampleClaims .mayApply = [2] := by decide

end CnLaw.Semantics.PaymentOrderClaims
