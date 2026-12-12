import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-!
# 单位未依法缴纳工伤保险费时的先行支付

《社会保险法》第 41 条与《社会保险基金先行支付暂行办法》第 6–8 条。
只处理已认定工伤且尚未发生同批基金项目先行支付的评估，金额为整数分。
不判断工伤认定期限或第三人致伤，
不推导送达起算、补缴情形、跨基金结算、重复受偿退款或强制追偿措施。
-/
namespace CnLaw.Semantics.WorkInjuryFundAdvance

inductive Notice where
  | notIssued
  /-- 书面催告已经有效发出。参数为依法计算、已完整届满的付款工作日数，
  不是发文以来的自然日数；缺少足以计算期限的事实时填 `none`。 -/
  | issued (completedPaymentWorkdays : Option Nat)
  deriving Repr

structure FundItems where
  /-- 核定的法定基金项目总额，不含本应由单位负担的专属项目。 -/
  approvedFen : Nat
  /-- 先行支付前，单位实付中经逐项目核实可冲抵该项目待遇的金额合计。
  同批次内一项的超付不能直接抵另一项欠付。不猜测归属，不计撤回或退款。 -/
  employerPaidFen : Nat
  deriving Repr

structure Claim where
  failedToContribute : Option Bool := none
  injuryRecognized : Option Bool := none
  /-- 经核实已收到符合第六条的书面申请。包括申请人、材料和四项事由之一；
  `some false` 表示已查明没有这样的申请，`none` 表示待核。 -/
  eligibleApplicationReceived : Option Bool := none
  notice : Option Notice := none
  /-- 核定项目、实付归属或单项超付如何处理未核实时为 `none`，不得默认实付为零。 -/
  fundItems : Option FundItems := none
  deriving Repr

/-- 只判断已认定工伤范围内的单位直接支付义务是否成立，不判断是否已履行。
已知不属于本模型范围，不代表单位在其他条款下没有义务。 -/
def employerDuty (c : Claim) : Option Bool :=
  match c.failedToContribute, c.injuryRecognized with
  | some true, some true => some true
  | some false, _ | _, some false => some false
  | _, _ => none

inductive AdvanceDecision where
  | needsReview
  | outsideScope
  | noEligibleApplication
  /-- 从收到合格申请起的法定总期限，不是从本次评估起重新计算。 -/
  | issueWrittenNotice (withinWorkdays : Nat)
  | awaitPaymentDeadline
  | noUnpaidFundItems
  /-- 经办机构应先行支付的金额，不表示已经支付。 -/
  | advanceDue (fen : Nat)
  deriving DecidableEq, Repr

private def assessIssued (days : Option Nat) (items : Option FundItems) : AdvanceDecision :=
  match items with
  | none => .needsReview
  | some f =>
    if f.approvedFen < f.employerPaidFen then .needsReview
    else if f.employerPaidFen = f.approvedFen then .noUnpaidFundItems
    else
      match days with
      | none => .needsReview
      | some d =>
        if d < 5 then .awaitPaymentDeadline
        else .advanceDue (f.approvedFen - f.employerPaidFen)

/-- 初次先行支付前，检查适用范围、书面申请、催告及核定基金项目是否仍有欠付。
缺少已到判断步骤所需的事实时待核；不推断其他支付路径的结果。 -/
def assess (c : Claim) : AdvanceDecision :=
  match employerDuty c with
  | none => .needsReview
  | some false => .outsideScope
  | some true =>
    match c.eligibleApplicationReceived with
    | none => .needsReview
    | some false => .noEligibleApplication
    | some true =>
      match c.notice with
      | none => .needsReview
      | some .notIssued => .issueWrittenNotice 3
      | some (.issued days) => assessIssued days c.fundItems

inductive RepaymentDecision where
  | needsReview
  | noAdvanceDisbursed
  /-- 经办机构应责令单位限期偿还初始本金。期限不是从评估起算，
  金额也不是实际追回额或当前未偿余额。 -/
  | orderEmployerRepayment (principalFen withinDays : Nat)
  deriving DecidableEq, Repr

/-- 以先行支付前的评估事实与随后实际支付的金额判断初始偿还本金。
本函数不把应先行支付的金额当成已支付；无法核对已付金额时待核。 -/
def assessRepayment (c : Claim) (disbursedFen : Option Nat) : RepaymentDecision :=
  match disbursedFen with
  | none => .needsReview
  | some 0 => .noAdvanceDisbursed
  | some (n + 1) =>
    match assess c with
    | .advanceDue due =>
      if n + 1 ≤ due then .orderEmployerRepayment (n + 1) 10 else .needsReview
    | _ => .needsReview

theorem employer_duty_iff (c : Claim) :
    employerDuty c = some true ↔
      c.failedToContribute = some true ∧ c.injuryRecognized = some true := by
  unfold employerDuty
  split <;> simp_all

theorem scope_boundaries (c : Claim) :
    (employerDuty c = none → assess c = .needsReview) ∧
    (employerDuty c = some false → assess c = .outsideScope) := by
  constructor <;> intro h <;> simp [assess, h]

theorem application_boundaries (c : Claim) (h : employerDuty c = some true) :
    (c.eligibleApplicationReceived = none → assess c = .needsReview) ∧
    (c.eligibleApplicationReceived = some false → assess c = .noEligibleApplication) := by
  constructor <;> intro ha <;> simp [assess, h, ha]

section QualifiedApplication

variable (c : Claim) (h : employerDuty c = some true)
  (ha : c.eligibleApplicationReceived = some true)

include h ha

theorem notice_boundaries :
    (c.notice = none → assess c = .needsReview) ∧
    (c.notice = some .notIssued → assess c = .issueWrittenNotice 3) := by
  constructor <;> intro hn <;> simp [assess, h, ha, hn]

theorem missing_fund_items (days : Option Nat) (hn : c.notice = some (.issued days))
    (hf : c.fundItems = none) : assess c = .needsReview := by
  simp [assess, h, ha, hn, hf, assessIssued]

theorem overpayment_record_needs_review (days : Option Nat) (f : FundItems)
    (hn : c.notice = some (.issued days)) (hf : c.fundItems = some f)
    (hp : f.approvedFen < f.employerPaidFen) : assess c = .needsReview := by
  simp [assess, h, ha, hn, hf, assessIssued, hp]

theorem no_duplicate_or_zero_advance (days : Option Nat) (f : FundItems)
    (hn : c.notice = some (.issued days)) (hf : c.fundItems = some f)
    (hp : f.employerPaidFen = f.approvedFen) : assess c = .noUnpaidFundItems := by
  simp [assess, h, ha, hn, hf, assessIssued, hp]

theorem missing_deadline_needs_review (f : FundItems)
    (hn : c.notice = some (.issued none)) (hf : c.fundItems = some f)
    (hp : f.employerPaidFen < f.approvedFen) : assess c = .needsReview := by
  have hnlt : ¬ f.approvedFen < f.employerPaidFen := by omega
  have hne : f.employerPaidFen ≠ f.approvedFen := by omega
  simp [assess, h, ha, hn, hf, assessIssued, hnlt, hne]

theorem payment_window_boundary (d : Nat) (f : FundItems)
    (hn : c.notice = some (.issued (some d))) (hf : c.fundItems = some f)
    (hp : f.employerPaidFen < f.approvedFen) :
    (d < 5 → assess c = .awaitPaymentDeadline) ∧
    (5 ≤ d → assess c = .advanceDue (f.approvedFen - f.employerPaidFen)) := by
  have hnlt : ¬ f.approvedFen < f.employerPaidFen := by omega
  have hne : f.employerPaidFen ≠ f.approvedFen := by omega
  constructor
  · intro hd
    simp [assess, h, ha, hn, hf, assessIssued, hnlt, hne, hd]
  · intro hd
    have nd : ¬ d < 5 := by omega
    simp [assess, h, ha, hn, hf, assessIssued, hnlt, hne, nd]

end QualifiedApplication

theorem advance_due_iff (c : Claim) (fen : Nat) :
    assess c = .advanceDue fen ↔
      employerDuty c = some true ∧ c.eligibleApplicationReceived = some true ∧
      ∃ (d : Nat) (f : FundItems),
        c.notice = some (.issued (some d)) ∧ c.fundItems = some f ∧ 5 ≤ d ∧
        0 < fen ∧ f.employerPaidFen + fen = f.approvedFen := by
  constructor
  · intro h
    unfold assess at h
    (repeat' split at h) <;> simp_all
    unfold assessIssued at h
    (repeat' split at h) <;> simp_all
    subst fen
    omega
  · rintro ⟨h, ha, d, f, hn, hf, hd, hp, he⟩
    have hlt : f.employerPaidFen < f.approvedFen := by omega
    rw [(payment_window_boundary c h ha d f hn hf hlt).2 hd]
    congr 1
    omega

theorem one_fen_shortfall (c : Claim) (paid : Nat)
    (h : employerDuty c = some true) (ha : c.eligibleApplicationReceived = some true)
    (hn : c.notice = some (.issued (some 5)))
    (hf : c.fundItems = some ⟨paid + 1, paid⟩) :
    assess c = .advanceDue 1 := by
  exact (advance_due_iff c 1).2 ⟨h, ha, 5, _, hn, hf, by decide, by decide, rfl⟩

theorem disbursement_unconfirmed_or_zero (c : Claim) :
    assessRepayment c none = .needsReview ∧
    assessRepayment c (some 0) = .noAdvanceDisbursed := by
  exact ⟨rfl, rfl⟩

theorem repayment_principal_iff (c : Claim) (paid principal days : Nat) :
    assessRepayment c (some paid) = .orderEmployerRepayment principal days ↔
      0 < paid ∧ principal = paid ∧ days = 10 ∧
      ∃ due, assess c = .advanceDue due ∧ paid ≤ due := by
  cases paid with
  | zero => simp [assessRepayment]
  | succ n =>
    unfold assessRepayment
    (repeat' split) <;> simp_all [eq_comm]

theorem unverified_disbursement_needs_review (c : Claim) (paid : Nat) (hp : 0 < paid)
    (h : ∀ due, assess c = .advanceDue due → due < paid) :
    assessRepayment c (some paid) = .needsReview := by
  cases paid with
  | zero => omega
  | succ n =>
    unfold assessRepayment
    (repeat' split) <;> simp_all <;> omega

theorem target_provisions_pinned :
    (CorpusPosition.pinPath "social_insurance_law" ⟨41, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_law" ⟨41, 0⟩ [2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨6, 0⟩ [1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨6, 0⟩ [2, 1]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨6, 0⟩ [2, 2]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨6, 0⟩ [2, 3]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨6, 0⟩ [2, 4]).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨7, 0⟩ []).isSome ∧
    (CorpusPosition.pinPath "social_insurance_fund_advance_measures" ⟨8, 0⟩ []).isSome := by
  decide

private def exampleClaim (days paid : Nat) : Claim :=
  ⟨some true, some true, some true, some (.issued (some days)), some ⟨600000, paid⟩⟩

theorem acceptance_examples :
    assess (exampleClaim 4 600000) = .noUnpaidFundItems ∧
    assess (exampleClaim 4 0) = .awaitPaymentDeadline ∧
    assess (exampleClaim 5 0) = .advanceDue 600000 ∧
    assessRepayment (exampleClaim 5 0) (some 0) = .noAdvanceDisbursed ∧
    assessRepayment (exampleClaim 5 0) (some 600000) = .orderEmployerRepayment 600000 10 := by
  decide

end CnLaw.Semantics.WorkInjuryFundAdvance
