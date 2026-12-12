import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-! 现行《企业破产法》第82–87条。核验同一份现金草案的六项条件及强制批准程序。 -/
namespace CnLaw.Semantics.Bankruptcy

/-- 第85、87条。无调整须经独立确认；有调整时采用该事项出资人组的有效表决结果。 -/
inductive InvestorTreatment where
  | noAdjustment
  | adjusted (groupPassed fairAndJust : Option Bool)
  deriving Repr, DecidableEq

def equityCondition : InvestorTreatment → Option Bool
  | .noAdjustment => some true
  | .adjusted (some true) _ | .adjusted _ (some true) => some true
  | .adjusted (some false) (some false) => some false
  | .adjusted _ _ => none

theorem investor_alternatives (v f : Option Bool) :
    equityCondition (.adjusted v f) = some true ↔ v = some true ∨ f = some true := by
  cases v with
  | none => cases f with | none => decide | some b => cases b <;> decide
  | some b => cases b <;> cases f with | none => decide | some b => cases b <;> decide

/-- 已核定的单一普通债权组、各成员同比例现金给付的草案。职工、税款及其拟付额均
从分组逐笔清册计算；第83条其他社保另记，随税款列入第113条第（二）顺位，且应全额清偿。 -/
structure CashPlan where
  /-- 已核对完整分组、本方案内各列名者的权益确实受影响，以及单一普通组的现金口径。 -/
  eligibleCashGroupingVerified : Bool
  secured : List SecuredPlanRow
  employees : List PlanCreditor
  taxes : List PlanCreditor
  ordinary : List Voter
  ordinaryOwedFen : Nat
  ordinaryPlanFen : Nat
  assetsAtSubmissionFen : Nat
  feesOwedFen : Nat
  feesPaidFen : Nat
  commonOwedFen : Nat
  commonPaidFen : Nat
  otherSocialOwedFen : Nat
  otherSocialPaidFen : Nat
  investor : InvestorTreatment
  fairWithinGroups : Option Bool
  businessFeasible : Option Bool

private def claimTotal (pick : PlanClaim → Nat) (group : List PlanCreditor) : Nat :=
  (group.map (fun c => (c.claims.map pick).sum)).sum

def CashPlan.claims (p : CashPlan) : ClaimClasses :=
  ⟨p.feesOwedFen, p.commonOwedFen, claimTotal PlanClaim.owedFen p.employees,
    claimTotal PlanClaim.owedFen p.taxes + p.otherSocialOwedFen, p.ordinaryOwedFen⟩

def CashPlan.distribution (p : CashPlan) : Distribution :=
  ⟨p.feesPaidFen, p.commonPaidFen, claimTotal PlanClaim.offeredFen p.employees,
    claimTotal PlanClaim.offeredFen p.taxes + p.otherSocialPaidFen, p.ordinaryPlanFen⟩

/-- 仅经核实无普通债权、无此组成员、无该组给付时，第（三）项无清偿对象。 -/
def CashPlan.ordinaryCondition (p : CashPlan) : Option Bool :=
  if p.ordinaryOwedFen = 0 ∧ p.ordinary.isEmpty ∧ p.ordinaryPlanFen = 0 then some true
  else art87OrdinaryCondition p.assetsAtSubmissionFen p.claims p.ordinary p.ordinaryPlanFen

def CashPlan.conditions (p : CashPlan) : List (Option Bool) :=
  [art87SecuredCondition p.secured, art87EmployeeTaxCondition p.employees p.taxes,
   p.ordinaryCondition, equityCondition p.investor,
   p.fairWithinGroups.map (art87PriorityCondition p.claims p.distribution), p.businessFeasible]

/-- 一项已被否定即可排除；全部已查明且肯定才通过，否则仍待查。 -/
def allConditions (conditions : List (Option Bool)) : Option Bool :=
  if some false ∈ conditions then some false
  else if conditions.all (· == some true) then some true else none

theorem substantive_conditions_iff (conditions : List (Option Bool)) :
    allConditions conditions = some true ↔ ∀ c ∈ conditions, c = some true := by
  by_cases neg : some false ∈ conditions
  · simp [allConditions, neg]
    exact ⟨_, neg, by decide⟩
  · simp [allConditions, neg, List.all_eq_true]

theorem failed_condition_decisive (conditions : List (Option Bool)) :
    allConditions conditions = some false ↔ some false ∈ conditions := by
  by_cases h : some false ∈ conditions <;> simp [allConditions, h] <;> split <;> simp_all

theorem six_conditions_necessary_and_sufficient (p : CashPlan) :
    allConditions p.conditions = some true ↔
      art87SecuredCondition p.secured = some true ∧
      art87EmployeeTaxCondition p.employees p.taxes = some true ∧
      p.ordinaryCondition = some true ∧ equityCondition p.investor = some true ∧
      p.fairWithinGroups.map (art87PriorityCondition p.claims p.distribution) = some true ∧
      p.businessFeasible = some true := by
  rw [substantive_conditions_iff]
  simp [CashPlan.conditions]

theorem infeasible_blocks_cramdown (p : CashPlan) (h : p.businessFeasible = some false) :
    allConditions p.conditions = some false :=
  (failed_condition_decisive _).2 (by simp [CashPlan.conditions, h])

inductive VotingClass where | secured | employee | tax | ordinary | investor
  deriving Repr, DecidableEq

inductive FollowUp where
  | firstVoteOnly | refusedSecondAfterRejection | secondVoteAfterRejection
  deriving Repr, DecidableEq

inductive VotePath where | passed | awaitingFollowUp | unresolvedDissent
  deriving Repr, DecidableEq

/-- 输入该组最新有效表决结果。拒绝再表决意味着所存首次票决未通过。 -/
def votePath (follow : FollowUp) (latestPassed : Option Bool) : Option VotePath := do
  let approved ← latestPassed
  match follow, approved with
  | .refusedSecondAfterRejection, true => none
  | _, true => return .passed
  | .firstVoteOnly, false => return .awaitingFollowUp
  | _, false => return .unresolvedDissent

/-- 同一名册既决定第（一）至（四）项的已通过例外，也决定哪些组可进入第87条程序。 -/
def CashPlan.votes (p : CashPlan) : List (VotingClass × Option Bool) :=
  (if p.secured.isEmpty then [] else [(.secured, some (art84GroupPasses (p.secured.map SecuredPlanRow.toVoter)))]) ++
  (if p.employees.isEmpty then [] else [(.employee, some (art84GroupPasses (p.employees.map PlanCreditor.toVoter)))]) ++
  (if p.taxes.isEmpty then [] else [(.tax, some (art84GroupPasses (p.taxes.map PlanCreditor.toVoter)))]) ++
  (if p.ordinary.isEmpty then [] else [(.ordinary, some (art84GroupPasses p.ordinary))]) ++
  (match p.investor with | .noAdjustment => [] | .adjusted vote _ => [(.investor, vote)])

inductive Applicant where | debtor | administrator | other deriving Repr, DecidableEq

/-- 双方协商结果是否损害他组、出资人权益公平公正以及经营可行性分别查明。 -/
def applicationConditions (p : CashPlan) (applicant : Applicant)
    (follow : VotingClass → FollowUp) (otherGroupsUnharmed : Option Bool) : List (Option Bool) :=
  let paths := p.votes.mapM (fun (group, result) => votePath (follow group) result)
  [some (decide (applicant ≠ .other)), (if p.eligibleCashGroupingVerified then some true else none),
   otherGroupsUnharmed,
   some (decide (p.otherSocialOwedFen ≤ p.otherSocialPaidFen)),
   paths.map (fun ps => decide (.unresolvedDissent ∈ ps ∧ .awaitingFollowUp ∉ ps))] ++ p.conditions

def mayApply (p : CashPlan) (applicant : Applicant) (follow : VotingClass → FollowUp)
    (otherGroupsUnharmed : Option Bool) : Option Bool :=
  allConditions (applicationConditions p applicant follow otherGroupsUnharmed)

theorem may_apply_requires_all_six (p : CashPlan) (a : Applicant) (f : VotingClass → FollowUp)
    (unharmed : Option Bool) (h : mayApply p a f unharmed = some true) :
    allConditions p.conditions = some true := by
  rw [substantive_conditions_iff]
  have hall := (substantive_conditions_iff _).1 h
  intro c hc
  apply hall c
  exact List.mem_append_right _ hc

theorem outsiders_cannot_apply (p : CashPlan) (f : VotingClass → FollowUp) (u : Option Bool) :
    mayApply p .other f u = some false := by
  apply (failed_condition_decisive _).2
  simp [applicationConditions]

/-- 经法院审查满足前款时要裁定批准、终止重整并公告，期限自收到申请起算。
日序号按已核定的程序期间记录；法定假日顺延等由程序法核定。 -/
structure ApprovalDuty where
  lastDay : Nat
  approveEndAndAnnounce : Bool
  deriving Repr, DecidableEq

def courtDuty (receiptDay : Nat) (courtReviewedApplication : Option Bool) : Option ApprovalDuty :=
  if courtReviewedApplication == some true then some ⟨receiptDay + 30, true⟩ else none

theorem court_positive_review (received : Nat) (review : Option Bool) (d : ApprovalDuty) :
    courtDuty received review = some d ↔ review = some true ∧ d = ⟨received + 30, true⟩ := by
  cases review with
  | none => simp [courtDuty]
  | some b => cases b <;> simp [courtDuty, eq_comm]

/-- 会议纪要第18点：对每名反对者比较已核实的方案受偿利益与清算利益，单位为分。 -/
structure ObjectorRecovery where
  planFen : Nat
  liquidationFen : Nat
  deriving Repr, DecidableEq

def objectorBaseline (records : Option (List ObjectorRecovery)) : Option Bool :=
  records.map (fun rows => rows.all (fun r => decide (r.liquidationFen ≤ r.planFen)))

/-- 多个债权人组时至少一组已通过。只有出资人赞成、债权人各组均反对时交回法学复核。 -/
def confirmingClass (p : CashPlan) : Option Bool :=
  let creditors := p.votes.filter (fun v => v.1 != .investor)
  if creditors.length ≤ 1 ∨ creditors.any (fun v => v.2 == some true) then some true
  else if p.votes.all (fun v => v.2 == some false) then some false else none

/-- 法院接到申请，复核同一草案的事实与评价，另依最高法2018年会议纪要第18点查验反对者利益。
完整清册包含各表决组反对者。实务中的估值、法定期间顺延、程序合法性须据案核定。 -/
def reviewedCourtDuty (received : Nat) (courtPlan : CashPlan) (a : Applicant)
    (f : VotingClass → FollowUp) (unharmed : Option Bool)
    (objectors : Option (List ObjectorRecovery)) : Option ApprovalDuty :=
  courtDuty received (allConditions [mayApply courtPlan a f unharmed, confirmingClass courtPlan,
    objectorBaseline objectors])

theorem reviewed_approval_requires_six (received : Nat) (p : CashPlan) (a : Applicant)
    (f : VotingClass → FollowUp) (u : Option Bool) (rows : Option (List ObjectorRecovery))
    (duty : ApprovalDuty) (h : reviewedCourtDuty received p a f u rows = some duty) :
    allConditions p.conditions = some true ∧ duty = ⟨received + 30, true⟩ := by
  obtain ⟨ok, deadline⟩ := (court_positive_review _ _ _).1 h
  have checks := (substantive_conditions_iff _).1 ok
  exact ⟨may_apply_requires_all_six p a f u (checks (mayApply p a f u) (by simp)), deadline⟩

theorem individual_floor_cannot_be_offset (r : ObjectorRecovery) (rs : List ObjectorRecovery)
    (h : r.planFen < r.liquidationFen) :
    objectorBaseline (some (r :: rs)) = some false := by
  simp [objectorBaseline, Nat.not_le_of_lt h]

private def smallPlan : CashPlan :=
  { eligibleCashGroupingVerified := true, secured := [],
    employees := [⟨1, some true, [⟨.employee, 1, 1⟩]⟩], taxes := [], ordinary := [⟨10, false, true, false⟩],
    ordinaryOwedFen := 10, ordinaryPlanFen := 9, assetsAtSubmissionFen := 10,
    feesOwedFen := 0, feesPaidFen := 0, commonOwedFen := 0, commonPaidFen := 0,
    otherSocialOwedFen := 0, otherSocialPaidFen := 0,
    investor := .adjusted (some false) (some true), fairWithinGroups := some true,
    businessFeasible := some true }

theorem reorganization_route_examples :
    let f := fun _ => FollowUp.secondVoteAfterRejection
    mayApply smallPlan .debtor f (some true) = some true ∧
    mayApply smallPlan .debtor (fun _ => .firstVoteOnly) (some true) = some false ∧
    mayApply {smallPlan with investor := .adjusted (some false) (some false)}
      .debtor f (some true) = some false ∧
    mayApply {smallPlan with businessFeasible := none} .administrator f (some true) = none ∧
    mayApply smallPlan .debtor f (some false) = some false ∧
    reviewedCourtDuty 100 smallPlan .debtor f (some true) (some [⟨9, 9⟩]) = some ⟨130, true⟩ ∧
    reviewedCourtDuty 100 smallPlan .debtor f (some true) (some [⟨8, 9⟩]) = none := by decide

end CnLaw.Semantics.Bankruptcy
