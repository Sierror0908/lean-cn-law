import Std

/-!
# 《民法典》第549条：债权转让后的抵销依据

有效债权转让、转让通知送达、两笔债权存在及一般抵销要件由外部核定。
模型只判断针对受让人的第549条依据，已核定到期时点采用同一时间轴。
-/

namespace CnLaw.Semantics.AssignedClaimSetoff

structure MaturityTimes where
  debtorClaimDue : Nat
  assignedClaimDue : Nat

/-- 每项事实独立核验，`none` 表示尚待核实。 -/
structure Facts where
  claimHeldAtNotice : Option Bool
  maturities : Option MaturityTimes
  sameContract : Option Bool

/-- 第（一）项。到期顺序不合格，或接到通知时尚无债权，任一项即可排除该依据。 -/
def noticeBasis (facts : Facts) : Option Bool :=
  match facts.maturities with
  | some times =>
      if times.debtorClaimDue ≤ times.assignedClaimDue then facts.claimHeldAtNotice
      else some false
  | none =>
      match facts.claimHeldAtNotice with
      | some false => some false
      | _ => none

/-- 第（一）项与第（二）项任一成立即有依据。两项均排除才判为依据不足。 -/
def assess (facts : Facts) : Option Bool :=
  match facts.sameContract, noticeBasis facts with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

theorem notice_basis_supported_iff (facts : Facts) :
    noticeBasis facts = some true ↔
      facts.claimHeldAtNotice = some true ∧
        ∃ times, facts.maturities = some times ∧ times.debtorClaimDue ≤ times.assignedClaimDue := by
  cases dates : facts.maturities with
  | none =>
    rcases holding : facts.claimHeldAtNotice with _ | (_ | _) <;>
      simp [noticeBasis, dates, holding]
  | some times =>
    by_cases order : times.debtorClaimDue ≤ times.assignedClaimDue <;>
      simp [noticeBasis, dates, order]

theorem notice_basis_excluded_iff (facts : Facts) :
    noticeBasis facts = some false ↔
      facts.claimHeldAtNotice = some false ∨
        ∃ times, facts.maturities = some times ∧ times.assignedClaimDue < times.debtorClaimDue := by
  cases dates : facts.maturities with
  | none =>
    rcases holding : facts.claimHeldAtNotice with _ | (_ | _) <;>
      simp [noticeBasis, dates, holding]
  | some times =>
    by_cases order : times.debtorClaimDue ≤ times.assignedClaimDue
    · simp [noticeBasis, dates, order, Nat.not_lt.mpr order]
    · simp [noticeBasis, dates, order, Nat.lt_of_not_ge order]

theorem art549_supported_iff (facts : Facts) :
    assess facts = some true ↔ facts.sameContract = some true ∨ noticeBasis facts = some true := by
  rcases same : facts.sameContract with _ | (_ | _) <;>
    rcases notice : noticeBasis facts with _ | (_ | _) <;> simp [assess, same, notice]

theorem art549_excluded_iff (facts : Facts) :
    assess facts = some false ↔ facts.sameContract = some false ∧ noticeBasis facts = some false := by
  rcases same : facts.sameContract with _ | (_ | _) <;>
    rcases notice : noticeBasis facts with _ | (_ | _) <;> simp [assess, same, notice]

theorem art549_pending_iff (facts : Facts) :
    assess facts = none ↔
      (facts.sameContract = none ∧ noticeBasis facts ≠ some true) ∨
      (noticeBasis facts = none ∧ facts.sameContract ≠ some true) := by
  rcases same : facts.sameContract with _ | (_ | _) <;>
    rcases notice : noticeBasis facts with _ | (_ | _) <;> simp [assess, same, notice]

/-- 先检查同步到期与晚一日，再只改变同一合同这一事实。 -/
theorem maturity_boundary_example :
    assess ⟨some true, some ⟨10, 10⟩, some false⟩ = some true ∧
    assess ⟨some true, some ⟨11, 10⟩, some false⟩ = some false ∧
    assess ⟨some true, some ⟨11, 10⟩, some true⟩ = some true := by
  decide

end CnLaw.Semantics.AssignedClaimSetoff
