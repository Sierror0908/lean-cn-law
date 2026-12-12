import CnLaw.Kernel.DatedReference

/-!
行政复议法（2023 年修订）第 63 条，实施条例（国务院令第 836 号）
第 55、56 条、第 61 条第一款第三项及第二款、第 77 条。
限于已确认适用新版条例、无其他处置事由的单一罚款金额争议。
排除第 57 条所涉依据本身不合法的情形。金额由实体审查独立给出，单位为分。
-/

namespace CnLaw.Semantics.ReconsiderationFine

/-- 前两项的事实清楚且证据确凿、第三项的原事实证据缺陷、其余未归类情形。 -/
inductive RecordState where
  | established
  | deficient
  | other
  deriving DecidableEq

structure Review where
  record : RecordState
  procedureLawful : Bool
  basisCorrect : Bool
  contentImproper : Bool
  clarifiedOnReview : Bool

/-- 第三项要求复议机关已查清事实和证据，不从第一、二项移植程序要件。 -/
def ground (r : Review) : Bool :=
  match r.record with
  | .established => r.procedureLawful && (!r.basisCorrect || r.contentImproper)
  | .deficient => r.clarifiedOnReview
  | .other => false

theorem ground_iff (r : Review) :
    ground r = true ↔
      (r.record = .established ∧ r.procedureLawful = true ∧
        r.basisCorrect = true ∧ r.contentImproper = true) ∨
      (r.record = .established ∧ r.procedureLawful = true ∧ r.basisCorrect = false) ∨
      (r.record = .deficient ∧ r.clarifiedOnReview = true) := by
  cases r with
  | mk s p b i c => cases s <;> cases b <;> simp [ground]

inductive Outcome where
  | dismissRequest
  | vary (fen : Nat)
  deriving DecidableEq

/-- day 为外部核定的适用日期键。相反请求须经认定，第三人仅参加不够。
none 表示本模型无结论，包括等额（没有金额变化）与零额（超出正罚款范围）。 -/
def route (r : Review) (day : DatedReference.Day) (old target : Nat)
    (opposite : Bool) : Option Outcome :=
  if ground r && decide (20260701 ≤ day ∧ 0 < old ∧ 0 < target ∧ old ≠ target) then
    if old < target ∧ opposite = false then some .dismissRequest
    else some (.vary target)
  else none

variable (r : Review) (day : DatedReference.Day) (a b : Nat) (q : Bool)

theorem outside_iff :
    route r day a b q = none ↔
      ground r = false ∨ day < 20260701 ∨ a = 0 ∨ b = 0 ∨ a = b := by
  unfold route
  split <;> simp_all <;> grind

theorem dismiss_iff :
    route r day a b q = some .dismissRequest ↔
      ground r = true ∧ 20260701 ≤ day ∧ 0 < a ∧ a < b ∧ q = false := by
  simp [route]
  grind

theorem vary_iff (amount : Nat) :
    route r day a b q = some (.vary amount) ↔
      ground r = true ∧ 20260701 ≤ day ∧ amount = b ∧
        ((0 < b ∧ b < a) ∨ (0 < a ∧ a < b ∧ q = true)) := by
  simp [route]
  grind

/-- 相反请求恰在具备变更条件且须增额时改变分流。 -/
theorem exception_effect_iff :
    route r day a b false ≠ route r day a b true ↔
      ground r = true ∧ 20260701 ≤ day ∧ 0 < a ∧ a < b := by
  simp [route]
  grind

theorem one_fen (hg : ground r = true) (hd : 20260701 ≤ day) (ha : 0 < a) :
    route r day a (a + 1) false = some .dismissRequest ∧
    route r day a (a + 1) true = some (.vary (a + 1)) ∧
    route r day (a + 1) a q = some (.vary a) := by
  simp [dismiss_iff, vary_iff, hg, hd, ha]

-- 例中第三人相反请求明确要求增至 1200 元。目标额来自独立审查。
example :
    let r : Review := ⟨.established, true, true, true, false⟩
    route r 20260630 100000 120000 true = none ∧
    route r 20260701 100000 120000 false = some .dismissRequest ∧
    route r 20260701 100000 120000 true = some (.vary 120000) ∧
    route {r with contentImproper := false} 20260701 100000 120000 true = none ∧
    route {r with basisCorrect := false, contentImproper := false}
      20260701 100000 80000 false = some (.vary 80000) ∧
    route ⟨.deficient, true, true, false, true⟩ 20260701 100000 120000 false =
      some .dismissRequest := by decide

end CnLaw.Semantics.ReconsiderationFine
