import CnLaw.Semantics.CivilCommercial.Succession.Basic

/-!
《企业破产法》（2006年通过，2007年6月1日起施行）第100、101、106条。
限定单笔应报未报、尚未受偿的债权。协议只按比例清偿，其他清偿条件
另行核实。金额单位为分，复用正分母分数，保留分以下尾数。
-/

namespace CnLaw.Semantics.BankruptcyComposition

open CnLaw.Semantics.Succession (Frac)

/-- 两个阶段均以法院裁定认可为前提。第103至105条的情形另行处理。 -/
inductive Stage where
  | performing
  | completed
  deriving Repr, DecidableEq

structure Facts where
  unsecuredAtAcceptance : Bool
  requiredButUnfiled : Bool
  recognizedByCourt : Bool
  invalidated : Bool
  executionTerminated : Bool
  privateSettlement : Bool
  deriving Repr

def eligible (f : Facts) : Bool :=
  f.unsecuredAtAcceptance && f.requiredButUnfiled && f.recognizedByCourt &&
    !f.invalidated && !f.executionTerminated && !f.privateSettlement

/-- 由外部查明的既有权利范围（分），零表示无相应权利。
已考虑独立抗辩和担保制度解释第24条等因素，两项不可直接累加求偿。 -/
structure Rights where
  guarantor : Nat
  otherJointDebtor : Nat
  deriving Repr, DecidableEq

inductive DebtorEffect where
  | barred
  | underTerms (claimable released : Frac)
  deriving Repr

structure Effect where
  debtor : DebtorEffect
  thirdParties : Rights
  deriving Repr

/-- n/d 为约定清偿比例。none 只表示超出本模型，和暂禁行权、全额免除分开。 -/
def assess (f : Facts) (stage : Stage) (amount n d : Nat) (rights : Rights) :
    Option Effect :=
  if h : eligible f = true ∧ 0 < amount ∧ 0 < d ∧ n ≤ d then
    some ⟨match stage with
      | .performing => .barred
      | .completed => .underTerms ⟨amount * n, d, h.2.2.1⟩
          ⟨amount * (d - n), d, h.2.2.1⟩, rights⟩
  else none

variable (f : Facts) (s : Stage) (a n d : Nat) (r : Rights)

theorem outside_iff :
    assess f s a n d r = none ↔
      f.unsecuredAtAcceptance = false ∨ f.requiredButUnfiled = false ∨
      f.recognizedByCourt = false ∨ f.invalidated = true ∨
      f.executionTerminated = true ∨ f.privateSettlement = true ∨
      a = 0 ∨ d = 0 ∨ d < n := by
  simp [assess, eligible]
  <;> grind

theorem barred_iff :
    assess f s a n d r = some ⟨.barred, r⟩ ↔
      eligible f = true ∧ 0 < a ∧ 0 < d ∧ n ≤ d ∧ s = .performing := by
  cases s <;> unfold assess <;> split <;> simp_all <;> grind

theorem rights_preserved {out : Effect} (h : assess f s a n d r = some out) :
    out.thirdParties = r := by
  unfold assess at h
  split at h <;> simp_all <;> subst out <;> rfl

theorem completed_terms (hf : eligible f = true) (ha : 0 < a)
    (hd : 0 < d) (hn : n ≤ d) :
    assess f .completed a n d r = some
      ⟨.underTerms ⟨a * n, d, hd⟩ ⟨a * (d - n), d, hd⟩, r⟩ := by
  simp [assess, hf, ha, hd, hn]

/-- 对所有实际返回的依约结果，清偿与免责恰好分尽原额。
仅无减免时等于原额，清偿比例为零时可主张额为零。 -/
theorem split_exact {due released : Frac} {other : Rights}
    (h : assess f s a n d r = some ⟨.underTerms due released, other⟩) :
    s = .completed ∧ due.den = released.den ∧
    due.num + released.num = a * due.den ∧
    (due.num < a * due.den ↔ n < d) ∧
    (due.num = a * due.den ↔ n = d) ∧
    (due.num = 0 ↔ n = 0) := by
  unfold assess at h
  split at h
  next ok =>
    obtain ⟨_, ha, _, hn⟩ := ok
    cases s <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp [← Nat.mul_add, Nat.add_sub_of_le hn, Nat.mul_lt_mul_left ha,
      Nat.mul_right_inj (Nat.ne_of_gt ha), Nat.mul_eq_zero, Nat.ne_of_gt ha]
  next => contradiction

/-- 等值清偿比例即使写成不同分母，也产生等值的可主张额。 -/
theorem equivalent_terms {m e : Nat} {x y u v : Frac}
    (h₁ : assess f .completed a n d r = some ⟨.underTerms x u, r⟩)
    (h₂ : assess f .completed a m e r = some ⟨.underTerms y v, r⟩)
    (heq : n * e = m * d) : x.eqv y := by
  unfold assess at h₁ h₂
  split at h₁ <;> try contradiction
  split at h₂ <;> try contradiction
  simp at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  simp [Frac.eqv, Nat.mul_assoc, heq]

private def sample : Facts := ⟨true, true, true, false, false, false⟩

example : assess sample .performing 10000 40 100 ⟨8000, 0⟩ =
    some ⟨.barred, ⟨8000, 0⟩⟩ := by rfl

example : assess sample .completed 10000 40 100 ⟨8000, 0⟩ =
    some ⟨.underTerms ⟨400000, 100, by decide⟩ ⟨600000, 100, by decide⟩, ⟨8000, 0⟩⟩ := by rfl

end CnLaw.Semantics.BankruptcyComposition
