import CnLaw.Semantics.Social.Pension.ShanghaiResidentPensionSubsidy

/-!
《上海市城乡居民基本养老保险办法》（沪府规〔2023〕18号）第七、九、十、二十八条。
https://www.shanghai.gov.cn/qtsj/20250610/ef1f63e47f4d4d0697632a54aacc67cc.html
复用沪人社规〔2024〕4号第三部分、第六部分第（二）项的办理与分账口径及共同有效期。
-/

namespace CnLaw.Semantics.ShanghaiCollectiveCredit

open ShanghaiResidentPensionSubsidy

/-- 同一人同一年度。普通按年缴费资格、适用档次及区政府缴费补贴由外部核定。
限内正额补助入账时另须确认定标程序和指定机构缴费手续。无代缴、无其他补助或资助。 -/
structure AnnualPayment where
  day : Std.Time.PlainDate
  ordinaryPaymentConfirmed : Bool
  noOtherAid : Bool
  highestFen : Nat
  personalFen : Nat
  districtFen : Nat

inductive Result where
  | outsideScope
  | overLimit
  | credited (increaseFen : Nat)
  deriving DecidableEq, Repr

/-- 已核定的普通缴费，不预设集体补助的金额或办理状态。 -/
def ready (p : AnnualPayment) : Prop :=
  withinVersion p.day ∧ p.ordinaryPaymentConfirmed ∧ p.noOtherAid ∧
    0 < p.personalFen ∧ p.personalFen ≤ p.highestFen ∧ 0 < p.districtFen

instance (p : AnnualPayment) : Decidable (ready p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 零补助表示没有该笔款项。普通按年缴费与对应补贴均为正。
超限只报告比较结果，不裁定退款、截断或其他款项的处理。 -/
def credit (p : AnnualPayment) (aidFen : Nat) (procedureConfirmed : Bool) : Result :=
  if ready p then
    if p.highestFen < aidFen then .overLimit
    else if aidFen = 0 ∨ procedureConfirmed then .credited (p.personalFen + p.districtFen + aidFen)
    else .outsideScope
  else .outsideScope

/-- 任一前提缺失均不作入账判断，包括最高档为零或低于所选档次。 -/
theorem outsideScope_iff (p : AnnualPayment) (a : Nat) (ok : Bool) :
    credit p a ok = .outsideScope ↔
      ¬ withinVersion p.day ∨ p.ordinaryPaymentConfirmed = false ∨ p.noOtherAid = false ∨
      p.personalFen = 0 ∨ p.highestFen < p.personalFen ∨ p.districtFen = 0 ∨
      (0 < a ∧ a ≤ p.highestFen ∧ ok = false) := by
  unfold credit
  grind [ready]

theorem overLimit_iff (p : AnnualPayment) (a : Nat) (ok : Bool) :
    credit p a ok = .overLimit ↔ ready p ∧ p.highestFen < a := by
  unfold credit
  grind [ready]

theorem credited_iff (p : AnnualPayment) (a n : Nat) (ok : Bool) :
    credit p a ok = .credited n ↔ ready p ∧ (a = 0 ∨ ok = true) ∧
      a ≤ p.highestFen ∧ n = p.personalFen + p.districtFen + a := by
  unfold credit
  grind [ready]

theorem zero_and_one_fen (p : AnnualPayment) (h : ready p) (ok : Bool) :
    credit p 0 ok = .credited (p.personalFen + p.districtFen) ∧
    credit p 1 true = .credited (p.personalFen + p.districtFen + 1) ∧
    credit p 1 false = .outsideScope := by
  have hp := h.2.2.2.1
  have hm := h.2.2.2.2.1
  exact ⟨(credited_iff ..).2 ⟨h, .inl rfl, Nat.zero_le _, rfl⟩,
    (credited_iff ..).2 ⟨h, .inr rfl, by omega, rfl⟩, (outsideScope_iff ..).2 (by simp; omega)⟩

theorem cap_boundary (p : AnnualPayment) (h : ready p) (ok : Bool) :
    credit p p.highestFen true = .credited (p.personalFen + p.districtFen + p.highestFen) ∧
    credit p (p.highestFen + 1) ok = .overLimit := by
  exact ⟨(credited_iff ..).2 ⟨h, .inr rfl, Nat.le_refl _, rfl⟩,
    (overLimit_iff ..).2 ⟨h, Nat.lt_succ_self _⟩⟩

/-- 假设参数用于复算，并非上海公布的档次与补贴表。 -/
def hypothetical : AnnualPayment :=
  ⟨⟨2026, 6, 1, by decide⟩, true, true, 500_000, 80_000, 20_000⟩

theorem hypothetical_boundary :
    credit hypothetical 500_000 true = .credited 600_000 ∧
    credit hypothetical 500_100 true = .overLimit := by decide

theorem published_schedule :
    (annualTiersFen.map Prod.fst).max? = some 730_000 ∧
    annualTiersFen.lookup 80_000 = some 27_000 ∧
    credit { hypothetical with highestFen := 730_000, districtFen := 27_000 }
      730_000 true = .credited 837_000 := by decide

/-- 办理手续和三项分账的实施依据在共同窗口首末日可查，在相邻两日不可查。 -/
theorem implementation_window :
    [[3], [6, 2]].all (fun path =>
      let available := fun day => (CorpusPosition.pinAt
        "shanghai_resident_pension_implementation" day ⟨0, 0⟩ path).isSome
      !available 20240430 && available 20240501 && available 20290430 && !available 20290501
    ) = true := by decide

end CnLaw.Semantics.ShanghaiCollectiveCredit
