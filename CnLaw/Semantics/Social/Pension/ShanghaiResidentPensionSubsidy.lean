import Std.Time.Date.PlainDate
import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
上海普通城乡居保参保人的缴费补贴。沪人社规〔2024〕4号第四部分（四）、（五）与
沪人社规〔2024〕5号第一部分。金额单位为整数分。缴费类型和资格须事先核定。
-/

namespace CnLaw.Semantics.ShanghaiResidentPensionSubsidy

inductive PaymentKind where
  | annual
  | missedYearArrears
  deriving DecidableEq, Repr

/-- 只收已核定的普通上海城乡居保缴费。补缴取办理日，不取中断年度的日期。 -/
structure Payment where
  handlingDay : Std.Time.PlainDate
  confirmedOrdinaryShanghaiPayment : Bool
  kind : PaymentKind
  contributionFen : Nat
  deriving Repr

private def dayKey (day : Std.Time.PlainDate) : Int :=
  day.year.toInt * 10000 + day.month.toInt * 100 + day.day.toInt

/-- 两份通知的共同版本窗口。末日 2029 年 4 月 30 日仍在有效期内。 -/
def withinVersion (day : Std.Time.PlainDate) : Prop :=
  20240501 ≤ dayKey day ∧ dayKey day < 20290501

instance (day : Std.Time.PlainDate) : Decidable (withinVersion day) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 沪人社规〔2024〕5号第一部分的（个人缴费，政府缴费补贴），均以分计。 -/
def annualTiersFen : List (Nat × Nat) :=
  [(80_000, 27_000), (130_000, 40_000), (170_000, 45_000), (230_000, 52_500),
   (330_000, 57_500), (530_000, 67_500), (730_000, 73_000)]

/-- 校验办理时的档次之后再按缴费类型计算。
`none` 表示不在模型范围内或不属所列档次，不是零补贴。 -/
def subsidyFen (p : Payment) : Option Nat :=
  if withinVersion p.handlingDay ∧ p.confirmedOrdinaryShanghaiPayment = true then
    (annualTiersFen.lookup p.contributionFen).map fun annual =>
      match p.kind with
      | .annual => annual
      | .missedYearArrears => 0
  else none

theorem subsidy_none_iff (p : Payment) :
    subsidyFen p = none ↔
      ¬ withinVersion p.handlingDay ∨ p.confirmedOrdinaryShanghaiPayment = false ∨
        annualTiersFen.lookup p.contributionFen = none := by
  by_cases hd : withinVersion p.handlingDay <;>
    cases hc : p.confirmedOrdinaryShanghaiPayment <;> simp [subsidyFen, hd, hc]

theorem annual_tier_positive (contribution subsidy : Nat)
    (h : annualTiersFen.lookup contribution = some subsidy) : 0 < subsidy := by
  obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (contribution, subsidy) ∈ annualTiersFen := by simp [heq]
  have hall : annualTiersFen.all (fun entry => decide (0 < entry.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hm)

/-- 对任一有效档次和办理日，同档按年补贴为档次表所列的正数，补缴为零。 -/
theorem same_tier_boundary (p : Payment) (scheduled : Nat)
    (hd : withinVersion p.handlingDay) (hc : p.confirmedOrdinaryShanghaiPayment = true)
    (ht : annualTiersFen.lookup p.contributionFen = some scheduled) :
    subsidyFen { p with kind := .annual } = some scheduled ∧ 0 < scheduled ∧
      subsidyFen { p with kind := .missedYearArrears } = some 0 := by
  exact ⟨by simp [subsidyFen, hd, hc, ht], annual_tier_positive _ _ ht,
    by simp [subsidyFen, hd, hc, ht]⟩

/-- 在试点范围内，任何成功核算的零补贴都来自补缴，而不是正常按年缴费。 -/
theorem zero_subsidy_iff (p : Payment) :
    subsidyFen p = some 0 ↔
      withinVersion p.handlingDay ∧ p.confirmedOrdinaryShanghaiPayment = true ∧
        p.kind = .missedYearArrears ∧ (annualTiersFen.lookup p.contributionFen).isSome = true := by
  by_cases hs : withinVersion p.handlingDay ∧ p.confirmedOrdinaryShanghaiPayment = true
  · rw [subsidyFen, ite_eq_left hs]
    simp only [hs.1, hs.2, true_and]
    cases ht : annualTiersFen.lookup p.contributionFen with
    | none => simp
    | some scheduled =>
      have hpos := Nat.ne_of_gt (annual_tier_positive _ _ ht)
      cases p.kind <;> simp [hpos]
  · rw [subsidyFen, ite_eq_right hs, ← and_assoc]
    simp [hs]

/-- 不论办理日期、参保状态和缴费种类，零元与一分钱都不是缴费档次。 -/
theorem zero_and_one_fen_rejected (p : Payment) :
    subsidyFen { p with contributionFen := 0 } = none ∧
      subsidyFen { p with contributionFen := 1 } = none := by
  have h0 : annualTiersFen.lookup 0 = none := by decide
  have h1 : annualTiersFen.lookup 1 = none := by decide
  exact ⟨(subsidy_none_iff _).2 (Or.inr (Or.inr h0)),
    (subsidy_none_iff _).2 (Or.inr (Or.inr h1))⟩

def examplePayment : Payment :=
  ⟨⟨2026, 12, 11, by decide⟩, true, .annual, 170_000⟩

theorem same_1700_yuan :
    subsidyFen examplePayment = some 45_000 ∧
      subsidyFen { examplePayment with kind := .missedYearArrears } = some 0 := by decide

theorem version_endpoints :
    ¬ withinVersion ⟨2024, 4, 30, by decide⟩ ∧ withinVersion ⟨2024, 5, 1, by decide⟩ ∧
      withinVersion ⟨2029, 4, 30, by decide⟩ ∧ ¬ withinVersion ⟨2029, 5, 1, by decide⟩ := by
  decide

/-- 与语料沿革登记交叉核验，三处规范位置在同一窗口内可定位。 -/
theorem version_endpoints_match_corpus :
    let paths : List (String × List Nat) :=
      [("shanghai_resident_pension_implementation", [4, 4]),
       ("shanghai_resident_pension_implementation", [4, 5]),
       ("shanghai_resident_pension_subsidy", [1])]
    paths.all (fun (corpus, path) =>
      [⟨2024, 4, 30, by decide⟩, ⟨2024, 5, 1, by decide⟩,
       ⟨2029, 4, 30, by decide⟩, ⟨2029, 5, 1, by decide⟩].all
        (fun day => (CorpusPosition.pinAt corpus (dayKey day).toNat ⟨0, 0⟩ path).isSome ==
          decide (withinVersion day))) = true := by
  decide

end CnLaw.Semantics.ShanghaiResidentPensionSubsidy
