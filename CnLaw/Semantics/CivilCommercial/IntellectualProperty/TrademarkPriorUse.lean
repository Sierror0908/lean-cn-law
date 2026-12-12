import CnLaw.Kernel.DatedReference

/-!
《中华人民共和国商标法》（2019 年修正）第五十九条第三款。
仅处理已选定此版本、双方首用日已查明且日粒度足以比较的争议。
法源、批复与事实前提见 docs/legal-mapping.md 商标法专题。
-/
namespace CnLaw.Semantics.TrademarkPriorUse

open CnLaw.DatedReference (Day)

inductive Relation where
  | identical | similar | unrelated
  deriving DecidableEq, Repr

/-- 经认定的使用单元编号，可区分商品、地域等组合，不对各维度取笛卡尔积。 -/
abbrev UnitId := Nat

structure Facts where
  userFirst : Day
  registrantFirst : Day
  filing : Day
  goods : Relation
  marks : Relation
  influenceBeforeFiling : Bool
  original : List UnitId

/-- 同一在先使用人继续使用该商标的争议部分。 -/
def covered (f : Facts) (u : UnitId) : Bool :=
  decide (f.userFirst < min f.registrantFirst f.filing ∧
    f.goods ≠ .unrelated ∧ f.marks ≠ .unrelated ∧
    f.influenceBeforeFiling = true ∧ u ∈ f.original)

inductive Effect where
  /-- 本款不提供依据，不判断其他抗辩或侵权。 -/
  | outside
  /-- 无权禁止继续使用，可要求附加适当区别标识。 -/
  | cannotProhibitMayRequest
  deriving DecidableEq, Repr

def effect (f : Facts) (u : UnitId) : Effect :=
  if covered f u then .cannotProhibitMayRequest else .outside

/-- 依国家知识产权局 2021 年批复单列履行检查。欠缺标识的后果留待判断。 -/
def labelOutstanding (f : Facts) (u : UnitId) (requested attached : Bool) : Bool :=
  covered f u && requested && !attached

/-- 批复五项均满足的部分。未通过此检查不直接判定侵权。 -/
def meetsReply (f : Facts) (u : UnitId) (requested attached : Bool) : Bool :=
  covered f u && !labelOutstanding f u requested attached

def protectedParts (f : Facts) (uses : List UnitId) : List UnitId :=
  uses.filter (covered f)

theorem effect_iff (f : Facts) (u : UnitId) :
    effect f u = .cannotProhibitMayRequest ↔
      f.userFirst < f.registrantFirst ∧ f.userFirst < f.filing ∧
      (f.goods = .identical ∨ f.goods = .similar) ∧
      (f.marks = .identical ∨ f.marks = .similar) ∧
      f.influenceBeforeFiling = true ∧ u ∈ f.original := by
  have rel (r : Relation) : r ≠ .unrelated ↔ r = .identical ∨ r = .similar := by
    cases r <;> simp
  simp [effect, covered, Nat.lt_min, rel, and_assoc]

theorem time_bar (f : Facts) (u : UnitId)
    (h : f.registrantFirst ≤ f.userFirst ∨ f.filing ≤ f.userFirst) :
    effect f u = .outside := by
  have ht : ¬ f.userFirst < min f.registrantFirst f.filing := by
    rw [Nat.lt_min]
    intro ht
    exact h.elim (Nat.not_lt_of_ge · ht.1) (Nat.not_lt_of_ge · ht.2)
  simp [effect, covered, ht]

theorem expansion_outside (f : Facts) (u : UnitId) (h : u ∉ f.original) :
    effect f u = .outside := by
  simp [effect, covered, h]

theorem outstanding_iff (f : Facts) (u : UnitId) (requested attached : Bool) :
    labelOutstanding f u requested attached = true ↔
      effect f u = .cannotProhibitMayRequest ∧ requested = true ∧ attached = false := by
  cases h : covered f u <;> simp [labelOutstanding, effect, h]

theorem reply_iff (f : Facts) (u : UnitId) (requested attached : Bool) :
    meetsReply f u requested attached = true ↔
      effect f u = .cannotProhibitMayRequest ∧ (requested = true → attached = true) := by
  cases h : covered f u <;> cases requested <;> simp [meetsReply, labelOutstanding, effect, h]

/-- 任意混合使用清单中，符合前提的部分恰为与原范围的交集。 -/
theorem protected_iff (f : Facts) (uses : List UnitId) (u : UnitId)
    (hr : f.userFirst < f.registrantFirst) (ha : f.userFirst < f.filing)
    (hg : f.goods ≠ .unrelated) (hm : f.marks ≠ .unrelated)
    (hi : f.influenceBeforeFiling = true) :
    u ∈ protectedParts f uses ↔ u ∈ uses ∧ u ∈ f.original := by
  simp [protectedParts, covered, Nat.lt_min, hr, ha, hg, hm, hi]

/-- 追加任意多个范围外单元，原部分的顺序和重数均不变。 -/
theorem append_expansion (f : Facts) (uses extra : List UnitId)
    (h : ∀ u ∈ extra, u ∉ f.original) :
    protectedParts f (uses ++ extra) = protectedParts f uses := by
  have he : extra.filter (covered f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    simp [covered, h u hu]
  simp [protectedParts, he]

def sample : Facts :=
  ⟨20180101, 20190101, 20200101, .similar, .identical, true, [1]⟩

example : protectedParts sample [1, 2] = [1] := by decide
example : effect { sample with userFirst := 20190601 } 1 = .outside := by decide
example : effect { sample with registrantFirst := 20210101, userFirst := 20200101 }
    1 = .outside := by decide

end CnLaw.Semantics.TrademarkPriorUse
