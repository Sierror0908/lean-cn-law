import CnLaw.Semantics.CivilCommercial.Company.CompanyLaw
import CnLaw.Kernel.DatedReference

/-! 《公司法》第116、124、146、162、266条，国务院令第784号第2–3条与总局令第95号第8–10条。 -/
namespace CnLaw.Semantics.CompanyLaw

/-- 同一项减资议案。roster 是经核定的全部受影响类别，票据按类别标识取用。 -/
def capitalReductionVotes (general : Option MeetingVotes) (roster : List Nat)
    (record : Nat → Option MeetingVotes) : Option Bool := do
  let g ← general
  let classes ← roster.mapM record
  if roster.Nodup ∧ g.consistent ∧ classes.all MeetingVotes.consistent then
    return (g :: classes).all (fun v => decide (0 < v.present ∧ 2 * v.present ≤ 3 * v.yes))
  else none

theorem missing_class_ballot (g : Option MeetingVotes) (roster : List Nat)
    (record : Nat → Option MeetingVotes) (id : Nat) (hm : id ∈ roster) (h : record id = none) :
    capitalReductionVotes g roster record = none := by
  have missing : roster.mapM record = none := by
    induction roster with
    | nil => simp at hm
    | cons a as ih =>
      rcases List.mem_cons.mp hm with rfl | hr
      · simp [List.mapM_cons, h]
      · simp [List.mapM_cons, ih hr]
  cases g <;> simp [capitalReductionVotes, missing]

/-- 只要键唯一、取齐记录、票数一致，总会和每一个受影响类别均须达标。 -/
theorem capital_reduction_all_classes (g : MeetingVotes) (roster : List Nat)
    (record : Nat → Option MeetingVotes) (classes : List MeetingVotes)
    (hr : roster.Nodup) (hm : roster.mapM record = some classes)
    (hg : g.consistent = true) (hc : classes.all MeetingVotes.consistent = true) :
    capitalReductionVotes (some g) roster record = some true ↔
      ∀ v ∈ g :: classes, 0 < v.present ∧ 2 * v.present ≤ 3 * v.yes := by
  have valid := List.all_eq_true.mp hc
  simp [capitalReductionVotes, hm, hr, hg, List.all_eq_true]
  exact fun _ _ _ => valid

theorem one_class_agrees (g c : MeetingVotes) (id : Nat)
    (hg : g.consistent = true) (hc : c.consistent = true) :
    capitalReductionVotes (some g) [id] (fun _ => some c) = some true ↔
    art146CapitalReductionVote (some g) (some c) = some true := by
  rw [art146_pass_iff]
  simp [capitalReductionVotes, hg, hc, List.mapM_cons]
  simp [MeetingVotes.consistent] at hg hc
  omega

/-- 三场会议：即使合计超过门槛，一组差一票仍阻断减资。 -/
theorem two_class_one_vote_short :
    let g : MeetingVotes := ⟨9, 9, 9⟩
    let count := fun (last : Nat) (i : Nat) =>
      some (if i = 1 then (⟨3, 3, 3⟩ : MeetingVotes) else ⟨3, 3, last⟩)
    capitalReductionVotes (some g) [1, 2] (count 1) = some false ∧
    capitalReductionVotes (some g) [2, 1] (count 2) = some true ∧
    capitalReductionVotes (some g) [1, 1] (count 3) = none := by decide

inductive RepurchaseGround where
  | reduceCapital | mergeWithHolder | employeePlan | dissentOnMergerOrDivision
  | convertibleBonds | protectListedValue | other
  deriving DecidableEq, Repr

inductive DisposalPeriod where
  | cancelInTenDays | transferOrCancelInSixMonths | transferOrCancelInThreeYears
  deriving DecidableEq, Repr

/-- 各目的仅在其法定事实已经核实时输入；价值维护还须上市并确属必要。 -/
def repurchasePeriod (g : RepurchaseGround) (listed necessary : Bool) : Option DisposalPeriod :=
  match g with
  | .reduceCapital => some .cancelInTenDays
  | .mergeWithHolder | .dissentOnMergerOrDivision => some .transferOrCancelInSixMonths
  | .employeePlan | .convertibleBonds => some .transferOrCancelInThreeYears
  | .protectListedValue => if listed && necessary then some .transferOrCancelInThreeYears else none
  | .other => none

/-- 第162条第2款的两种集体决议路径及本款未特别规定决议程序的异议回购。 -/
inductive AcquisitionProcedure where
  | shareholdersRequired | authorizedBoardAvailable | dissentRequest
  deriving DecidableEq, Repr

def acquisitionProcedure (g : RepurchaseGround) (listed necessary : Bool) : Option AcquisitionProcedure :=
  (repurchasePeriod g listed necessary).map (fun p =>
    if p = .transferOrCancelInThreeYears then .authorizedBoardAvailable
    else if g = .dissentOnMergerOrDivision then .dissentRequest else .shareholdersRequired)

theorem resolution_routes (listed necessary : Bool) :
    acquisitionProcedure .reduceCapital listed necessary = some .shareholdersRequired ∧
    acquisitionProcedure .mergeWithHolder listed necessary = some .shareholdersRequired ∧
    acquisitionProcedure .dissentOnMergerOrDivision listed necessary = some .dissentRequest ∧
    acquisitionProcedure .convertibleBonds listed necessary = some .authorizedBoardAvailable ∧
    acquisitionProcedure .other listed necessary = none := by decide +revert

/-- 有效章程依据或股东会授权，且按无表决回避的普通董事会规则分别核算出席和赞成。 -/
def authorizedBoardVote (charterBasis shareholderMandate : Bool) (t : MeetingVotes) : Bool :=
  (charterBasis || shareholderMandate) && t.consistent &&
    decide (0 < t.eligible ∧ 2 * t.eligible ≤ 3 * t.present ∧ t.eligible < 2 * t.yes)

theorem board_two_thresholds (charter mandate : Bool) (v : MeetingVotes) :
    authorizedBoardVote charter mandate v = true ↔ (charter = true ∨ mandate = true) ∧
      v.yes ≤ v.present ∧ v.present ≤ v.eligible ∧ 0 < v.eligible ∧
      2 * v.eligible ≤ 3 * v.present ∧ v.eligible < 2 * v.yes := by
  simp [authorizedBoardVote, MeetingVotes.consistent, and_assoc]

theorem board_attendance_and_vote_boundaries (n : Nat) (h : 2 ≤ n) :
    authorizedBoardVote true false ⟨6*n, 4*n, 3*n+1⟩ = true ∧
    authorizedBoardVote true false ⟨6*n, 4*n-1, 3*n+1⟩ = false ∧
    authorizedBoardVote true false ⟨6*n, 4*n, 3*n⟩ = false := by
  simp [authorizedBoardVote, MeetingVotes.consistent]
  omega

theorem value_protection_ground (listed necessary : Bool) :
    (repurchasePeriod .protectListedValue listed necessary).isSome = true ↔
    listed = true ∧ necessary = true := by cases listed <;> cases necessary <;> decide

/-- issued 为已发行股份，held 为收购后合计持有的本公司股份。 -/
def aggregateHoldingWithinCap (issued held : Nat) : Bool :=
  decide (0 < issued ∧ 10 * held ≤ issued)

theorem aggregate_tenth_boundary (k : Nat) (hk : 0 < k) :
    aggregateHoldingWithinCap (10*k) k = true ∧
    aggregateHoldingWithinCap (10*k) (k+1) = false := by simp [aggregateHoldingWithinCap]; omega

/-- 各期限自收购日起，十日按日、六月/三年按历法，由调用方核准对应届满日。 -/
structure RepurchaseDates where
  acquired : CnLaw.DatedReference.Day
  tenDays : CnLaw.DatedReference.Day
  sixMonths : CnLaw.DatedReference.Day
  threeYears : CnLaw.DatedReference.Day

def RepurchaseDates.deadline (d : RepurchaseDates) : DisposalPeriod → Nat
  | .cancelInTenDays => d.tenDays
  | .transferOrCancelInSixMonths => d.sixMonths
  | .transferOrCancelInThreeYears => d.threeYears

def disposalInTime (period : DisposalPeriod) (dates : RepurchaseDates)
    (actionDate : Nat) (cancelled : Bool) : Bool :=
  decide (dates.acquired ≤ actionDate ∧ actionDate ≤ dates.deadline period ∧
    (period = .cancelInTenDays → cancelled = true))

theorem disposal_deadline_boundary (p : DisposalPeriod) (d : RepurchaseDates)
    (h : d.acquired ≤ d.deadline p) :
    disposalInTime p d (d.deadline p) true = true ∧
    disposalInTime p d (d.deadline p + 1) true = false ∧
    disposalInTime .cancelInTenDays d d.tenDays false = false := by simp [disposalInTime, h]

/-- 第3–4款。在三年期组所有公司适用合计持股上限；上市公司各类回购均须信息披露，
其中三年期组还必须以公开集中交易方式进行。 -/
def holdingAndMarketRules (period : DisposalPeriod) (listed disclosed centralized : Bool)
    (issued held : Nat) : Bool :=
  decide ((period = .transferOrCancelInThreeYears → aggregateHoldingWithinCap issued held = true) ∧
    (listed = true → disclosed = true ∧ (period = .transferOrCancelInThreeYears → centralized = true)))

theorem listed_market_requirements (d c : Bool) (issued held : Nat) :
    holdingAndMarketRules .transferOrCancelInThreeYears true d c issued held = true ↔
      (0 < issued ∧ 10 * held ≤ issued) ∧ d = true ∧ c = true := by
  simp [holdingAndMarketRules, aggregateHoldingWithinCap]

/-- 以下输入均针对同一次收购。第3、5、6项的股东会决议路径由调用者另核有权决议；
董事会路径直接核验章程或授权依据与此次会议的两项门槛。 -/
structure AcquisitionEvidence where
  listed : Bool
  necessaryForValueAndHolders : Bool
  shareholdersResolution : Bool
  charterBasis : Bool
  shareholderMandate : Bool
  board : Option MeetingVotes
  disclosed : Bool
  centralized : Bool
  issued : Nat
  aggregateHeld : Nat

def acquisitionComplies (g : RepurchaseGround) (e : AcquisitionEvidence) : Bool :=
  match repurchasePeriod g e.listed e.necessaryForValueAndHolders,
      acquisitionProcedure g e.listed e.necessaryForValueAndHolders with
  | some period, some route =>
    let approval := match route with
      | .shareholdersRequired => e.shareholdersResolution
      | .dissentRequest => true
      | .authorizedBoardAvailable =>
        e.shareholdersResolution || e.board.any (authorizedBoardVote e.charterBasis e.shareholderMandate)
    decide (0 < e.aggregateHeld ∧ e.aggregateHeld ≤ e.issued) &&
      approval && holdingAndMarketRules period e.listed e.disclosed e.centralized e.issued e.aggregateHeld
  | _, _ => false

theorem shareholder_resolution_for_reduction (e : AcquisitionEvidence)
    (h : e.shareholdersResolution = false) : acquisitionComplies .reduceCapital e = false := by
  simp [acquisitionComplies, acquisitionProcedure, repurchasePeriod, h]

theorem listed_repurchase_examples :
    let e : AcquisitionEvidence := ⟨true, true, false, true, false, some ⟨6, 4, 4⟩, true, true, 100, 10⟩
    acquisitionComplies .protectListedValue e = true ∧
    acquisitionComplies .protectListedValue {e with aggregateHeld := 11} = false ∧
    acquisitionComplies .employeePlan {e with centralized := false} = false ∧
    acquisitionComplies .other e = false := by decide

/-- 第5款的禁止对所有公司适用，持股的目的不影响质押标的限制。 -/
def collateralPermittedByArt162 (ownShares : Bool) : Bool := !ownShares

/-- 第266条第2款。下列日期均为已经验证的公历 YYYYMMDD。 -/
inductive ExistingCompany where | limitedLiability | jointStock deriving DecidableEq, Repr

structure OriginalTermPermission where
  nationalOrMajorPublicInterest : Bool
  qualifyingDepartmentOrProvinceOpinion : Bool
  samrConsent : Bool
  deriving DecidableEq, Repr

def OriginalTermPermission.effective (p : OriginalTermPermission) : Bool :=
  p.nationalOrMajorPublicInterest && p.qualifyingDepartmentOrProvinceOpinion && p.samrConsent

inductive TransitionDuty where
  | newRegistration | separateLegalProvision | originalTermPermitted | currentTermSufficient
  | adjustCharterByJune2027 | subscribersPayByJune2027
  deriving DecidableEq, Repr

def transitionDuty (kind : ExistingCompany) (registered charterDue : CnLaw.DatedReference.Day)
    (fullyPaid specialProvision : Bool) (permission : OriginalTermPermission) : TransitionDuty :=
  if 20240630 < registered then .newRegistration
  else if specialProvision then .separateLegalProvision
  else if permission.effective then .originalTermPermitted
  else match kind with
    | .jointStock => .subscribersPayByJune2027
    | .limitedLiability =>
        if !fullyPaid && 20320630 < charterDue then .adjustCharterByJune2027 else .currentTermSufficient

theorem llc_adjustment_iff (r d : Nat) (paid special : Bool) (p : OriginalTermPermission) :
    transitionDuty .limitedLiability r d paid special p = .adjustCharterByJune2027 ↔
    r ≤ 20240630 ∧ special = false ∧ p.effective = false ∧ paid = false ∧ 20320630 < d := by
  by_cases hr : 20240630 < r
  · simp [transitionDuty, hr, Nat.not_le_of_gt hr]
  · have hr' := Nat.le_of_not_gt hr
    cases special <;> cases hp : p.effective <;> cases paid <;> simp [transitionDuty, hr, hr', hp]

theorem special_consent_requires_all (p : OriginalTermPermission) :
    p.effective = true ↔ p.nationalOrMajorPublicInterest = true ∧
    p.qualifyingDepartmentOrProvinceOpinion = true ∧ p.samrConsent = true := by
  simp [OriginalTermPermission.effective, and_assoc]

theorem transition_cutoffs :
    let p : OriginalTermPermission := ⟨true, true, false⟩
    transitionDuty .limitedLiability 20240630 20320630 false false p = .currentTermSufficient ∧
    transitionDuty .limitedLiability 20240630 20320701 false false p = .adjustCharterByJune2027 ∧
    transitionDuty .limitedLiability 20240701 20320701 false false p = .newRegistration ∧
    transitionDuty .jointStock 20240630 20320630 false false p = .subscribersPayByJune2027 := by decide

/-- 在调整（或缴款）已经完成后核验期限；明显异常个案另依登记机关的具体要求核验。 -/
def adjustedTermPerformance (amendedOn revisedDue paidOn : CnLaw.DatedReference.Day)
    (enteredInCharter fullyPaid : Bool) : Bool :=
  decide (amendedOn ≤ 20270630 ∧ revisedDue ≤ 20320630 ∧ paidOn ≤ revisedDue ∧
    enteredInCharter = true ∧ fullyPaid = true)

def subscriptionPerformance (paidOn : CnLaw.DatedReference.Day) (allSubscribedSharesPaid : Bool) : Bool :=
  decide (paidOn ≤ 20270630 ∧ allSubscribedSharesPaid = true)

theorem performance_cutoffs (a d paid : Nat) (entry full : Bool) :
    adjustedTermPerformance a d paid entry full = true ↔
      a ≤ 20270630 ∧ d ≤ 20320630 ∧ paid ≤ d ∧ entry = true ∧ full = true := by
  simp [adjustedTermPerformance]

theorem subscription_cutoff (paid : Nat) (full : Bool) :
    subscriptionPerformance paid full = true ↔ paid ≤ 20270630 ∧ full = true := by
  simp [subscriptionPerformance]

/-- 总局令第95号第10条。年数为经核定的完整认缴期间，金额为人民币分。 -/
def abnormalityReviewRequired (registered termYears capitalFen : Nat) (otherObvious : Bool) : Bool :=
  decide (registered ≤ 20240630 ∧
    (30 ≤ termYears ∨ 100_000_000_000 ≤ capitalFen ∨ otherObvious = true))

/-- 就存量公司，主管机关作出明显异常、违背真实性合理性的认定后，依法要求调整并上报。
门槛仅触发研判，不自动产生认定。 -/
def adjustmentFollowingAssessment (registered : Nat) (authorityFinding : Option Bool) : Bool :=
  decide (registered ≤ 20240630 ∧ authorityFinding = some true)

theorem review_thresholds_and_finding (r : Nat) (h : r ≤ 20240630) :
    abnormalityReviewRequired r 29 99_999_999_999 false = false ∧
    abnormalityReviewRequired r 30 99_999_999_999 false = true ∧
    abnormalityReviewRequired r 29 100_000_000_000 false = true ∧
    adjustmentFollowingAssessment r none = false ∧
    adjustmentFollowingAssessment r (some true) = true := by
  simp [abnormalityReviewRequired, adjustmentFollowingAssessment, h]

end CnLaw.Semantics.CompanyLaw
