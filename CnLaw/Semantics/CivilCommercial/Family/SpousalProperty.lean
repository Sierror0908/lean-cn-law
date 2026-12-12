import CnLaw.Generated.CivilCommercial.CivilCodeFamily

/-!
# 夫妻财产约定的逐项适用

《民法典》（2021-01-01 施行）第1062条第一款第一、四项，第1063条第一至三项，
第1065条第一、二款。仅判夫妻内部权属。输入已查明来源、取得人和约定效力，
每个编号代表一个独立、无混同的财产部分。排除父母购房出资等特别情形。
-/
namespace CnLaw.Semantics.SpousalProperty

open CnLaw.Generated.CivilCodeFamily

theorem statutory_paths :
    sec_1062.hasPath [1, 1] && sec_1062.hasPath [1, 4] &&
    sec_1063.hasPath [1, 1] && sec_1063.hasPath [1, 2] && sec_1063.hasPath [1, 3] &&
    sec_1065.live "1" && sec_1065.live "2" := by decide

inductive Spouse where
  | first | second
  deriving DecidableEq, Repr

/-- 除婚前财产外均为婚内取得。独归一方须由遗嘱或赠与合同确定。 -/
inductive Source where
  | premarital
  | earnings
  | injuryCompensation
  | inheritance (exclusiveByWill : Bool)
  | gift (exclusiveByContract : Bool)
  deriving DecidableEq, Repr

structure Asset where
  id : Nat
  acquirer : Spouse
  source : Source
  fen : Nat
  deriving Repr

inductive Regime where
  | joint | separate
  deriving DecidableEq, Repr

inductive Term where
  | absent | unclear
  | effectiveWritten (regime : Regime)
  deriving Repr

abbrev Agreement := Nat → Term

def statutory : Source → Regime
  | .earnings | .inheritance false | .gift false => .joint
  | .premarital | .injuryCompensation | .inheritance true | .gift true => .separate

def classify (terms : Agreement) (a : Asset) : Regime :=
  match terms a.id with
  | .effectiveWritten r => r
  | .absent | .unclear => statutory a.source

theorem joint_iff (s : Source) :
    statutory s = .joint ↔ s = .earnings ∨ s = .inheritance false ∨ s = .gift false := by
  cases s <;> first | decide | (rename_i b; cases b <;> decide)

theorem designation_controls (exclusive : Bool) :
    statutory (.inheritance exclusive) = (if exclusive then .separate else .joint) ∧
    statutory (.gift exclusive) = (if exclusive then .separate else .joint) := by
  cases exclusive <;> decide

theorem fallback (t : Agreement) (a : Asset)
    (h : t a.id = .absent ∨ t a.id = .unclear) :
    classify t a = statutory a.source := by
  rcases h with h | h <;> simp [classify, h]

def amend (t : Agreement) (id : Nat) (term : Term) : Agreement :=
  fun i => if i = id then term else t i

theorem written_controls (t : Agreement) (a : Asset) (r : Regime) :
    classify (amend t a.id (.effectiveWritten r)) a = r := by
  simp [classify, amend]

theorem other_item (t : Agreement) (id : Nat) (term : Term) (a : Asset) (h : a.id ≠ id) :
    classify (amend t id term) a = classify t a := by
  simp [classify, amend, h]

/-- 分别汇总共同、甲个人、乙个人三类金额，单位为分。 -/
structure Totals where
  joint : Nat
  first : Nat
  second : Nat
  deriving DecidableEq, Repr

def credit (s : Totals) (r : Regime) (p : Spouse) (n : Nat) : Totals :=
  match r, p with
  | .joint, _ => { s with joint := s.joint + n }
  | .separate, .first => { s with first := s.first + n }
  | .separate, .second => { s with second := s.second + n }

def totals (t : Agreement) : List Asset → Totals
  | [] => ⟨0, 0, 0⟩
  | a :: xs => credit (totals t xs) (classify t a) a.acquirer a.fen

theorem empty (t : Agreement) : totals t [] = ⟨0, 0, 0⟩ := rfl

theorem zero_value (t : Agreement) (a : Asset) (xs : List Asset) (h : a.fen = 0) :
    totals t (a :: xs) = totals t xs := by
  simp only [totals, h]
  cases classify t a <;> cases a.acquirer <;> rfl

/-- 对任意列表逐行守恒。实际资产不重复计入由输入保证。 -/
theorem conservation (t : Agreement) (xs : List Asset) :
    (totals t xs).joint + (totals t xs).first + (totals t xs).second =
      (xs.map Asset.fen).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [totals, List.map_cons, List.sum_cons]
    cases classify t a <;> cases a.acquirer <;> simp only [credit] <;> omega

theorem unaffected_totals (t : Agreement) (id : Nat) (term : Term) (xs : List Asset)
    (h : id ∉ xs.map Asset.id) :
    totals (amend t id term) xs = totals t xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [totals, totals, other_item t id term a (Ne.symm h.1), ih h.2]

theorem separate_credit (t : Agreement) (a : Asset) (xs : List Asset)
    (h : classify t a = .separate) :
    let s := totals t xs
    totals t (a :: xs) = match a.acquirer with
      | .first => { s with first := s.first + a.fen }
      | .second => { s with second := s.second + a.fen } := by
  simp only [totals, h]
  cases a.acquirer <;> rfl

def sample : List Asset :=
  [⟨1, .first, .earnings, 8000000⟩, ⟨2, .first, .injuryCompensation, 3000000⟩,
   ⟨3, .first, .inheritance true, 5000000⟩]

def noAgreement : Agreement := fun _ => .absent
def wagesOnly : Agreement := amend noAgreement 1 (.effectiveWritten .separate)

theorem wages_example :
    totals noAgreement sample = ⟨8000000, 8000000, 0⟩ ∧
    totals wagesOnly sample = ⟨0, 16000000, 0⟩ := by decide

end CnLaw.Semantics.SpousalProperty
