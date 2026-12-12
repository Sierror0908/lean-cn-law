import CnLaw.Kernel.Organization

/-!
《中华人民共和国著作权法》第十七条（2020 年修正，2021-06-01 起施行）。
https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html
限已定类的视听作品，排除另行转让。主体编号也可代表共同享有权利的一组主体。
-/

namespace CnLaw.Semantics.AudiovisualCopyright

open CnLaw.Organization

inductive Kind where
  | film | televisionDrama | other
  deriving DecidableEq, Repr

/-- 尚未查明约定情况与已认定约定不明确分开。 -/
inductive Agreement where
  | absent | unclear | clear (holder : Nat) | unknown
  deriving DecidableEq, Repr

structure Whole where
  kind : Kind
  producer : Nat
  agreement : Agreement
  deriving Repr

/-- 第一、二款仅处理整体归属，不据此判断署名权或报酬。 -/
def owner (w : Whole) : Option Nat :=
  match w.kind, w.agreement with
  | .other, .clear h => some h
  | .other, .unknown => none
  | _, _ => some w.producer

/-- 每次核验一个内含作品及其作者的一项具体权利。剧本、音乐只是例示。 -/
structure Component where
  author : Nat
  usableSeparately : FactStatus
  holdsRight : FactStatus
  deriving Repr

/-- 对指定主体，核验第三款单独行权的依据。否定仅表示该路径不成立。 -/
def assess (w : Whole) (c : Component) (claimant : Nat) : Option Nat × FactStatus :=
  (owner w, (FactStatus.ofBool (decide (claimant = c.author))).and
    (c.usableSeparately.and c.holdsRight))

theorem producer_for_film_or_drama (w : Whole)
    (h : w.kind = .film ∨ w.kind = .televisionDrama) :
    owner w = some w.producer := by
  rcases h with h | h <;> simp [owner, h]

theorem other_fallback (p : Nat) (a : Agreement) (h : a = .absent ∨ a = .unclear) :
    owner ⟨.other, p, a⟩ = some p := by
  rcases h with rfl | rfl <;> rfl

theorem unresolved_iff (w : Whole) :
    owner w = none ↔ w.kind = .other ∧ w.agreement = .unknown := by
  rcases w with ⟨k, p, a⟩
  cases k <;> cases a <;> simp [owner]

/-- 明确约给制作者本人仍按约定处理，不能从结果归制作者反推没有约定。 -/
theorem nonproducer_iff (w : Whole) (x : Nat) :
    (owner w = some x ∧ x ≠ w.producer) ↔
      w.kind = .other ∧ w.agreement = .clear x ∧ x ≠ w.producer := by
  rcases w with ⟨k, p, a⟩
  cases k <;> cases a <;> simp [owner] <;> grind

theorem separate_iff (w : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = .established ↔
      x = c.author ∧ c.usableSeparately = .established ∧ c.holdsRight = .established := by
  by_cases h : x = c.author <;>
    simp [assess, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem negated_iff (w : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = .negated ↔
      x ≠ c.author ∨ c.usableSeparately = .negated ∨ c.holdsRight = .negated := by
  rcases c with ⟨y, u, r⟩
  by_cases h : x = y <;> cases u <;> cases r <;>
    simp [assess, h, FactStatus.ofBool, FactStatus.and]

theorem pending_iff (w : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = .undetermined ↔
      x = c.author ∧ c.usableSeparately ≠ .negated ∧ c.holdsRight ≠ .negated ∧
        (c.usableSeparately = .undetermined ∨ c.holdsRight = .undetermined) := by
  rcases c with ⟨y, u, r⟩
  by_cases h : x = y <;> cases u <;> cases r <;>
    simp [assess, h, FactStatus.ofBool, FactStatus.and]

theorem separate_invariant (w w' : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = (assess w' c x).2 := rfl

/-- 任意整体权利人都可与同一作者的单独行权并存，包括与制作者不同的主体。 -/
theorem agreement_and_separate (p h : Nat) (c : Component)
    (hu : c.usableSeparately = .established) (hr : c.holdsRight = .established) :
    assess ⟨.other, p, .clear h⟩ c c.author = (some h, .established) ∧
    assess ⟨.other, p, .unclear⟩ c c.author = (some p, .established) ∧
    assess ⟨.other, p, .absent⟩ c c.author = (some p, .established) := by
  simp [assess, owner, hu, hr, FactStatus.ofBool, FactStatus.and]

-- 已认定属于其他视听作品的短视频，制作者 0、甲 1、配乐作者乙 2。
example : assess ⟨.other, 0, .clear 1⟩ ⟨2, .established, .established⟩ 2 =
    (some 1, .established) := by decide

example : assess ⟨.other, 0, .unclear⟩ ⟨2, .established, .established⟩ 2 =
    (some 0, .established) := by decide

end CnLaw.Semantics.AudiovisualCopyright
