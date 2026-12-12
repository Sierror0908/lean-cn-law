import CnLaw.Semantics.Social.WorkInjury.WorkInjuryRetirementSupplement

/-! 广东省工伤保险条例（2019 年修正）第 35 条第 1–3 款、第 64 条第 2 款。
https://rsj.gz.gov.cn/zcfg/flfg/content/post_9333933.html
Assess one ground at a time for the worker's close relatives. The two
period-specific grounds presuppose a disabled worker and confirmed timing. -/

namespace CnLaw.Semantics.GuangdongInjuryDeath

open WorkInjuryRetirementSupplement (InjuryGrade)

inductive Ground where
  | confirmedWorkDeath
  | during (causedByInjury : Option Bool)
  | after (grade : Option InjuryGrade)
  | unresolved
  deriving DecidableEq, Repr

/-- Both affirmative outcomes include funeral support and a pension
for eligible dependants. Only the full set includes item (3). -/
inductive Items where
  | allThree
  | firstTwo
  | pending
  | outsideGround
  deriving DecidableEq, Repr

def items : Ground → Items
  | .confirmedWorkDeath | .during (some true) => .allThree
  | .during (some false) => .outsideGround
  | .after (some g) => if g.inScope then .firstTwo else .outsideGround
  | _ => .pending

theorem allThree_iff (b : Ground) :
    items b = .allThree ↔ b = .confirmedWorkDeath ∨ b = .during (some true) := by
  rcases b with _ | (_ | (_ | _)) | (_ | (_ | _ | _ | _ | _)) | _ <;> decide

theorem firstTwo_iff (b : Ground) :
    items b = .firstTwo ↔
      b = .after (some .one) ∨ b = .after (some .two) ∨
      b = .after (some .three) ∨ b = .after (some .four) := by
  rcases b with _ | (_ | (_ | _)) | (_ | (_ | _ | _ | _ | _)) | _ <;> decide

theorem pending_iff (b : Ground) :
    items b = .pending ↔ b = .unresolved ∨ b = .during none ∨ b = .after none := by
  rcases b with _ | (_ | (_ | _)) | (_ | (_ | _ | _ | _ | _)) | _ <;> decide

theorem outside_iff (b : Ground) :
    items b = .outsideGround ↔ b = .during (some false) ∨ b = .after (some .other) := by
  rcases b with _ | (_ | (_ | _)) | (_ | (_ | _ | _ | _ | _)) | _ <;> decide

/-- Previous year's provincial and employer-city monthly employee wages,
and national urban per capita disposable income, all in fen.
Supply statistics separately for each ground. Under 粤人社规〔2025〕21号
Art. 147 the reference event is injury for §§1–2 and death for §3.
Missing and zero statistics require review. -/
structure Bases where
  province : Option Nat
  city : Option Nat
  income : Option Nat
  deriving Repr

def funeral : Option Nat → Option Nat → Option Nat
  | some (p+1), some (c+1) => some (6 * max (p+1) (c+1))
  | _, _ => none

def lumpSum : Option Nat → Option Nat
  | some (n+1) => some (20 * (n+1))
  | _ => none

/-- The outer constructor records the items independently of data quality.
An inner none means the corresponding amount remains to be assessed. -/
inductive Assessment where
  | allThree (funeralFen lumpSumFen : Option Nat)
  | firstTwo (funeralFen : Option Nat)
  | pending
  | outsideGround
  deriving DecidableEq, Repr

def assess (b : Ground) (s : Bases) : Assessment :=
  match items b with
  | .allThree => .allThree (funeral s.province s.city) (lumpSum s.income)
  | .firstTwo => .firstTwo (funeral s.province s.city)
  | .pending => .pending
  | .outsideGround => .outsideGround

theorem assessment_iff (b : Ground) (s : Bases) :
    (assess b s = .pending ↔ items b = .pending) ∧
    (assess b s = .outsideGround ↔ items b = .outsideGround) ∧
    (∀ f, assess b s = .firstTwo f ↔ items b = .firstTwo ∧ f = funeral s.province s.city) ∧
    (∀ f l, assess b s = .allThree f l ↔ items b = .allThree ∧
      f = funeral s.province s.city ∧ l = lumpSum s.income) := by
  unfold assess
  cases items b <;> simp [eq_comm]

theorem funeral_pending_iff (p c : Option Nat) :
    funeral p c = none ↔ p = none ∨ p = some 0 ∨ c = none ∨ c = some 0 := by
  rcases p with _ | (_ | p) <;> rcases c with _ | (_ | c) <;> simp [funeral]

theorem lumpSum_pending_iff (i : Option Nat) :
    lumpSum i = none ↔ i = none ∨ i = some 0 := by
  cases i with
  | none => decide
  | some n => cases n <;> simp [lumpSum]

theorem funeral_exact (p c : Nat) (hp : 0 < p) (hc : 0 < c) :
    funeral (some p) (some c) = some (6 * (if p < c then c else p)) := by
  cases p <;> cases c <;> simp_all [funeral] <;> split <;> omega

/-- The two grounds share the funeral item but may use different years.
The §3 calculation is independent of national income. -/
theorem period_switch (g : InjuryGrade) (hg : g.inScope = true)
    (p c i q d : Nat) (hp : 0 < p) (hc : 0 < c) (hi : 0 < i)
    (hq : 0 < q) (hd : 0 < d) (unusedIncome : Option Nat) :
    assess (.during (some true)) ⟨some p, some c, some i⟩ =
      .allThree (some (6 * (if p < c then c else p))) (some (20 * i)) ∧
    assess (.after (some g)) ⟨some q, some d, unusedIncome⟩ =
      .firstTwo (some (6 * (if q < d then d else q))) := by
  cases i <;> simp_all [assess, items, funeral_exact p c hp hc, funeral_exact q d hq hd, lumpSum]

theorem fourth_fifth_boundary (s : Bases) :
    assess (.after (some .four)) s = .firstTwo (funeral s.province s.city) ∧
    assess (.after (some .other)) s = .outsideGround := by
  exact ⟨rfl, rfl⟩

theorem examples :
    let s : Bases := ⟨some 900000, some 900000, some 5000000⟩
    assess (.during (some true)) s = .allThree (some 5400000) (some 100000000) ∧
    assess (.after (some .three)) s = .firstTwo (some 5400000) ∧
    assess .confirmedWorkDeath { s with city := some 900001, income := none } =
      .allThree (some 5400006) none := by
  decide

end CnLaw.Semantics.GuangdongInjuryDeath
