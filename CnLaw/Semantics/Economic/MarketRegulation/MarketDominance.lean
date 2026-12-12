import Init

/-!
《中华人民共和国反垄断法》（2022 年修正，2022-08-01 起施行）第 24 条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_f0fae9eb3a684fc39e84d89eabfc2caa.html

一次评估一个指定组合。份额用同一分母 total 下的分子表示，按输入位置区分经营者。
verified 表示已外部确认同一相关市场、份额准确且无重复计入。相同数值可以属于不同主体。
-/
namespace CnLaw.Semantics.MarketDominance

inductive Scope where
  | belowThreshold
  | excluded
  | mayPresume
  deriving DecidableEq, Repr

open Scope

/-- 第 1 款各项，按组合人数选取合计门槛。 -/
def reaches (total : Nat) (xs : List Nat) : Bool :=
  match xs.length with
  | 1 => decide (total ≤ 2 * xs.sum)
  | 2 => decide (2 * total ≤ 3 * xs.sum)
  | 3 => decide (3 * total ≤ 4 * xs.sum)
  | _ => false

def jointMember (t x : Nat) : Scope :=
  if 10 * x < t then excluded else mayPresume

/-- 第 2 款仅限制本人的推定资格。先检验原组合，再逐人输出。 -/
def assess (verified : Bool) (total : Nat) (xs : List Nat) : Option (List Scope) :=
  if verified ∧ 0 < total ∧ xs.sum ≤ total ∧ 1 ≤ xs.length ∧ xs.length ≤ 3 then
    some (xs.map fun x =>
      if reaches total xs then
        if 2 ≤ xs.length then jointMember total x else mayPresume
      else belowThreshold)
  else none

/-- 第 3 款。applied 表示实际采用了推定，proved 表示证据已证明该经营者不具有支配地位。
false 仅表示本款未触发，不能由此推出肯定认定。 -/
def mustNotFind (scope : Scope) (applied proved : Bool) : Bool :=
  scope == mayPresume && applied && proved

theorem invalid_iff (v : Bool) (t : Nat) (xs : List Nat) :
    assess v t xs = none ↔
      v = false ∨ t = 0 ∨ t < xs.sum ∨ xs.length = 0 ∨ 3 < xs.length := by
  unfold assess
  cases v <;> simp [-List.length_eq_zero_iff] <;> omega

theorem single (t x : Nat) (ht : 0 < t) (hx : x ≤ t) :
    assess true t [x] = some [if t ≤ 2 * x then mayPresume else belowThreshold] := by
  by_cases h : t ≤ 2 * x <;> simp [assess, reaches, ht, hx, h]

theorem pair (t a b : Nat) (ht : 0 < t) (hs : a + b ≤ t) :
    assess true t [a,b] = some (if 2 * t ≤ 3 * (a + b) then
      [jointMember t a, jointMember t b] else [belowThreshold, belowThreshold]) := by
  by_cases h : 2 * t ≤ 3 * (a + b) <;> simp [assess, reaches, ht, hs, h]

theorem triple (t a b c : Nat) (ht : 0 < t) (hs : a + b + c ≤ t) :
    assess true t [a,b,c] = some (if 3 * t ≤ 4 * (a + b + c) then
      [jointMember t a, jointMember t b, jointMember t c]
      else [belowThreshold, belowThreshold, belowThreshold]) := by
  by_cases h : 3 * t ≤ 4 * (a + b + c) <;>
    simp [assess, reaches, ht, hs, h, ← Nat.add_assoc]

/-- 两家达标而一家不足一成时，另一家甚至独自达到单家门槛。 -/
theorem pair_survivor (t a b : Nat) (hs : a + b ≤ t)
    (h : 2 * t ≤ 3 * (a + b)) (hb : 10 * b < t) :
    assess true t [a,b] = some [mayPresume, excluded] ∧
    assess true t [a] = some [mayPresume] := by
  rw [pair t a b (by omega) hs, single t a (by omega) (by omega)]
  simp [jointMember, h, hb, show ¬10 * a < t by omega, show t ≤ 2 * a by omega]

/-- 三家达标，即使前两家单独组对未达标，也保留三家路径下的推定资格。 -/
theorem triple_only (t a b c : Nat) (hs : a + b + c ≤ t)
    (h : 3 * t ≤ 4 * (a + b + c)) (hab : 3 * (a + b) < 2 * t)
    (ha : t ≤ 10 * a) (hb : t ≤ 10 * b) (hc : 10 * c < t) :
    assess true t [a,b,c] = some [mayPresume, mayPresume, excluded] ∧
    assess true t [a,b] = some [belowThreshold, belowThreshold] := by
  rw [triple t a b c (by omega) hs, pair t a b (by omega) (by omega)]
  simp [jointMember, h, Nat.not_le.mpr hab, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, hc]

theorem tenth_included (t x : Nat) (hx : 10 * x = t) :
    jointMember t x = mayPresume := by simp [jointMember, hx]

theorem rebuttal_iff (s : Scope) (applied proved : Bool) :
    mustNotFind s applied proved = true ↔
      s = mayPresume ∧ applied = true ∧ proved = true := by
  cases s <;> simp [mustNotFind]

theorem examples :
    assess true 100 [35,31,9] = some [mayPresume, mayPresume, excluded] ∧
    assess true 100 [35,31] = some [belowThreshold, belowThreshold] ∧
    assess true 100 [35,30,10] = some [mayPresume, mayPresume, mayPresume] := by decide

def demoOutput : IO Unit := do
  for xs in [[35,31,9], [35,31], [35,30,10]] do
    IO.println s!"反垄断法第24条 {xs} / 100 → {repr (assess true 100 xs)}"

end CnLaw.Semantics.MarketDominance
