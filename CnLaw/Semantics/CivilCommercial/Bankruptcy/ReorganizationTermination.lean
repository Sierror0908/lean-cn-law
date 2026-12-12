import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-! 《中华人民共和国企业破产法》第七十八条（2007年6月1日起施行）。
只处理已认定的事实。期间按第七十二条判断，请求按主体分别记录，允许同时提出。 -/
namespace CnLaw.Semantics.Bankruptcy

/-- 区分无法履职的原因，避免从履职障碍本身推定债务人致因。 -/
inductive AdministratorPerformance where
  | able
  | unableFromOtherCause
  | unableDueToDebtor
  deriving DecidableEq, Repr

structure Art78Facts where
  inReorganization : Bool
  administratorRequests : Bool
  interestedPartyRequests : Bool
  operationsKeepWorsening : Bool
  assetsKeepWorsening : Bool
  rescuePossible : Bool
  debtorFraud : Bool
  maliciousAssetReduction : Bool
  otherSignificantCreditorHarm : Bool
  performance : AdministratorPerformance
  deriving Repr

/-- 两项义务作为一个裁判结果。本条未触发时不判断其他条文。 -/
inductive Art78Duty where
  | noDutyUnder78
  | terminateAndDeclareBankrupt
  deriving DecidableEq, Repr

def art78Duty (f : Art78Facts) : Art78Duty :=
  let deterioration := f.operationsKeepWorsening && f.assetsKeepWorsening && !f.rescuePossible
  let misconduct := f.debtorFraud || f.maliciousAssetReduction || f.otherSignificantCreditorHarm
  if f.inReorganization && (f.administratorRequests || f.interestedPartyRequests) &&
      (deterioration || misconduct || f.performance == .unableDueToDebtor) then
    .terminateAndDeclareBankrupt
  else .noDutyUnder78

theorem art78_trigger_iff (f : Art78Facts) :
    art78Duty f = .terminateAndDeclareBankrupt ↔
      f.inReorganization = true ∧
      (f.administratorRequests = true ∨ f.interestedPartyRequests = true) ∧
      ((f.operationsKeepWorsening = true ∧ f.assetsKeepWorsening = true ∧ f.rescuePossible = false) ∨
       (f.debtorFraud = true ∨ f.maliciousAssetReduction = true ∨
        f.otherSignificantCreditorHarm = true) ∨ f.performance = .unableDueToDebtor) := by
  simp [art78Duty, and_assoc, or_assoc]
  grind

theorem art78_missing_prerequisite (f : Art78Facts)
    (h : f.inReorganization = false ∨
      (f.administratorRequests = false ∧ f.interestedPartyRequests = false)) :
    art78Duty f = .noDutyUnder78 := by
  rcases h with hp | ⟨ha, hi⟩
  · simp [art78Duty, hp]
  · simp [art78Duty, ha, hi]

/-- 排除第（二）（三）项后，任缺一个恶化要件均不足，包括仅经营状况继续恶化。 -/
theorem art78_deterioration_only (f : Art78Facts)
    (hf : f.debtorFraud = false) (hm : f.maliciousAssetReduction = false)
    (hh : f.otherSignificantCreditorHarm = false) (hc : f.performance ≠ .unableDueToDebtor)
    (hp : f.inReorganization = true)
    (hr : f.administratorRequests = true ∨ f.interestedPartyRequests = true) :
    art78Duty f = .noDutyUnder78 ↔
      f.operationsKeepWorsening = false ∨ f.assetsKeepWorsening = false ∨
      f.rescuePossible = true := by
  have hn : art78Duty f = .noDutyUnder78 ↔ ¬ art78Duty f = .terminateAndDeclareBankrupt := by
    cases art78Duty f <;> simp
  rw [hn, art78_trigger_iff]
  simp [hf, hm, hh, hc, hp, hr]
  grind

/-- 第（二）（三）项独立于能否挽救。即使恢复挽救可能，仍须作出两项裁判。 -/
theorem art78_rescuable (f : Art78Facts) (hp : f.inReorganization = true)
    (hr : f.administratorRequests = true ∨ f.interestedPartyRequests = true) :
    art78Duty { f with rescuePossible := true } = .terminateAndDeclareBankrupt ↔
      f.debtorFraud = true ∨ f.maliciousAssetReduction = true ∨
      f.otherSignificantCreditorHarm = true ∨ f.performance = .unableDueToDebtor := by
  simp [art78_trigger_iff, hp, hr, or_assoc]

theorem art78_debtor_prevents_performance (f : Art78Facts) (hp : f.inReorganization = true)
    (ha : f.administratorRequests = true) (hc : f.performance = .unableDueToDebtor) :
    art78Duty f = .terminateAndDeclareBankrupt := by
  exact (art78_trigger_iff f).2 ⟨hp, Or.inl ha, Or.inr (Or.inr hc)⟩

/-- 只改变挽救可能性，恰在第（一）项是唯一事由时才会解除本条义务。 -/
theorem art78_rescue_changes_duty_iff (f : Art78Facts) :
    art78Duty { f with rescuePossible := false } ≠ art78Duty { f with rescuePossible := true } ↔
      f.inReorganization = true ∧
      (f.administratorRequests = true ∨ f.interestedPartyRequests = true) ∧
      f.operationsKeepWorsening = true ∧ f.assetsKeepWorsening = true ∧
      f.debtorFraud = false ∧ f.maliciousAssetReduction = false ∧
      f.otherSignificantCreditorHarm = false ∧ f.performance ≠ .unableDueToDebtor := by
  simp [art78Duty]
  split <;> split <;> grind

end CnLaw.Semantics.Bankruptcy
