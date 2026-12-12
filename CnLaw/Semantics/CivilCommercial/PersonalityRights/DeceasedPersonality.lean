import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
《民法典》（2021-01-01 施行）第 994 条、第 1045 条第 2 款。
只判断依第 994 条请求行为人承担民事责任的资格。侵害事实和在世请求人的身份由外部核实。
-/
namespace CnLaw.Semantics.DeceasedPersonality

open CnLaw.Organization

theorem provisions_pinned :
    (CorpusPosition.pinPath "civil_code_personality" ⟨994, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "civil_code_family" ⟨1045, 0⟩ [2]).isSome := by decide

/-- 第 1045 条第 2 款扣除配偶、子女、父母后的五类。 -/
inductive OtherKin where
  | sibling | paternalGrandparent | maternalGrandparent
  | sonsChild | daughtersChild
  deriving DecidableEq, Repr

/-- 仅其他近亲属需要核查这些条件。父母分别核实死亡，不能以失联代替。 -/
structure Family where
  noSpouse : FactStatus
  noChildren : FactStatus
  fatherDead : FactStatus
  motherDead : FactStatus
  deriving Repr

/-- 前列身份本身即证实该请求人在世且存在，不另接收可能矛盾的家庭记录。
filed 表示是否有前列亲属起诉，供比较行为变化。 -/
inductive Claimant where
  | spouse | child | parent
  | other (kin : OtherKin) (family : Family) (filed : Bool)
  | outsideCloseKin
  deriving Repr

/-- infringement 指第 994 条涵盖的死者人格利益已经受到侵害。 -/
def eligible (infringement : FactStatus) : Claimant → FactStatus
  | .spouse | .child | .parent => infringement
  | .other _ f _ => FactStatus.all
      [infringement, f.noSpouse, f.noChildren, f.fatherDead, f.motherDead]
  | .outsideCloseKin => .negated

theorem direct_and_outside (i : FactStatus) :
    eligible i .spouse = i ∧ eligible i .child = i ∧ eligible i .parent = i ∧
    eligible i .outsideCloseKin = .negated := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem filing_irrelevant (i : FactStatus) (k : OtherKin) (f : Family) (a b : Bool) :
    eligible i (.other k f a) = eligible i (.other k f b) := rfl

theorem other_eligible_iff (i : FactStatus) (k : OtherKin) (f : Family) (filed : Bool) :
    eligible i (.other k f filed) = .established ↔
      i = .established ∧ f.noSpouse = .established ∧ f.noChildren = .established ∧
      f.fatherDead = .established ∧ f.motherDead = .established := by
  simp [eligible, FactStatus.all, FactStatus.and_eq_established_iff]

private theorem and_negated (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 任一前列亲属存在即阻断，即便其余条件待核、无人起诉。 -/
theorem other_excluded_iff (i : FactStatus) (k : OtherKin) (f : Family) (filed : Bool) :
    eligible i (.other k f filed) = .negated ↔
      i = .negated ∨ f.noSpouse = .negated ∨ f.noChildren = .negated ∨
      f.fatherDead = .negated ∨ f.motherDead = .negated := by
  simp [eligible, FactStatus.all, and_negated]

private theorem all_pending (xs : List FactStatus) :
    FactStatus.all xs = .undetermined ↔ .negated ∉ xs ∧ .undetermined ∈ xs := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    cases x with
    | negated => simp [FactStatus.all, FactStatus.and]
    | established =>
      have h (s : FactStatus) : FactStatus.and .established s = s := by cases s <;> rfl
      simp [FactStatus.all, h, ih]
    | undetermined =>
      have h (s : FactStatus) : FactStatus.and .undetermined s = .undetermined ↔
          s ≠ .negated := by cases s <;> decide
      have neg (ys : List FactStatus) : FactStatus.all ys = .negated ↔ .negated ∈ ys := by
        induction ys with
        | nil => simp [FactStatus.all]
        | cons y ys hy => simp [FactStatus.all, and_negated, hy, eq_comm (a := y)]
      simp [FactStatus.all, h, ne_eq, neg]

theorem other_pending_iff (i : FactStatus) (k : OtherKin) (f : Family) (filed : Bool) :
    let checks := [i, f.noSpouse, f.noChildren, f.fatherDead, f.motherDead]
    eligible i (.other k f filed) = .undetermined ↔
      .negated ∉ checks ∧ .undetermined ∈ checks := by
  exact all_pending _

theorem no_infringement (c : Claimant) : eligible .negated c = .negated := by
  cases c <;> rfl

/-- 无配偶、子女，父亲已故，母亲的生死状态决定结果。 -/
theorem last_parent (k : OtherKin) (motherDead : FactStatus) (filed : Bool) :
    eligible .established (.other k
      ⟨.established, .established, .established, motherDead⟩ filed) = motherDead := by
  cases motherDead <;> rfl

example :
    let brother := fun m => Claimant.other .sibling
      ⟨.established, .established, .established, m⟩ false
    eligible .established (brother .negated) = .negated ∧
    eligible .established (brother .established) = .established := by decide

end CnLaw.Semantics.DeceasedPersonality
