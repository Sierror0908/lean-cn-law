import CnLaw.Generated.Social.SocialInsuranceLaw

/-!
《社会保险法》（2018 年修正）第 48 条。以失业人员为对象，领金状态与核定应缴费
对应同一期间。金额单位为分，不计算领金资格、缴费基数、费率或医疗费用报销额。
-/
namespace CnLaw.Semantics.UnemploymentMedicalInsurance

def sources : List Loc :=
  [⟨Generated.SocialInsuranceLaw.sec_48, "1", some 0⟩,
   ⟨Generated.SocialInsuranceLaw.sec_48, "2", some 1⟩]

theorem sources_valid : sources.all Loc.valid = true ∧ sources.all Loc.inForce = true := by
  decide

inductive Outcome where
  | receiptNeedsReview
  /-- 仅排除第 48 条的适用，不判断其他途径下的医保权益或缴费责任。 -/
  | outsideReceiptPeriod
  /-- 参加职工基本医疗保险并享受基本医疗保险待遇。基金支付额待核时仍可确定个人缴费。 -/
  | employeeCoverageWithBenefits (unemploymentFundFen : Option Nat) (personalFen : Nat)
  deriving Repr, DecidableEq

/-- 两项输入中的 none 分别表示领金事实、应缴费金额待核。 -/
def assess (receiving : Option Bool) (assessedFen : Option Nat) : Outcome :=
  match receiving with
  | none => .receiptNeedsReview
  | some false => .outsideReceiptPeriod
  | some true => .employeeCoverageWithBenefits assessedFen 0

theorem receipt_needs_review_iff (r : Option Bool) (fee : Option Nat) :
    assess r fee = .receiptNeedsReview ↔ r = none := by
  cases r with
  | none => simp [assess]
  | some b => cases b <;> simp [assess]

theorem outside_period_iff (r : Option Bool) (fee : Option Nat) :
    assess r fee = .outsideReceiptPeriod ↔ r = some false := by
  cases r with
  | none => simp [assess]
  | some b => cases b <;> simp [assess]

theorem coverage_iff (r : Option Bool) (fee fund : Option Nat) (personal : Nat) :
    assess r fee = .employeeCoverageWithBenefits fund personal ↔
      r = some true ∧ fund = fee ∧ personal = 0 := by
  cases r with
  | none => simp [assess]
  | some b => cases b <;> simp [assess, eq_comm]

theorem pending_amount_iff (r : Option Bool) (fee : Option Nat) :
    assess r fee = .employeeCoverageWithBenefits none 0 ↔
      r = some true ∧ fee = none := by
  simp [coverage_iff, eq_comm]

theorem fund_pays_full_premium (fen : Nat) :
    assess (some true) (some fen) = .employeeCoverageWithBenefits (some fen) 0 := rfl

theorem zero_or_one_fen (r : Option Bool) (fee : Option Nat) :
    (assess r fee = .employeeCoverageWithBenefits (some 0) 0 ↔
      r = some true ∧ fee = some 0) ∧
    (assess r fee = .employeeCoverageWithBenefits (some 1) 0 ↔
      r = some true ∧ fee = some 1) := by
  simp [coverage_iff, eq_comm]

theorem monthly_400_yuan :
    assess (some true) (some 40000) = .employeeCoverageWithBenefits (some 40000) 0 := rfl

end CnLaw.Semantics.UnemploymentMedicalInsurance
