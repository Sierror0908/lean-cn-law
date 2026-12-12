import Std

/-!
《拖欠农民工工资失信联合惩戒对象名单管理暂行办法》第五至八条。
人社部令第45号原办法自2022年1月1日起施行。本模型限第59号令
2026年11月27日施行的修订本。商务部转载人社部文本：
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107184
-/

namespace CnLaw.Semantics.MigrantWageListing

/-- 第五条。各事实均已查明。事件须由本案欠薪违法行为引发，严重影响须由该事件造成。 -/
structure Facts where
  migrantWagesOwed : Bool
  withheld : Bool
  unjustifiedDelay : Bool
  /-- 已达到认定拒不支付劳动报酬罪的适用数额标准。 -/
  thresholdMet : Bool
  causedMassIncident : Bool
  causedExtremeIncident : Bool
  seriousAdverseSocialImpact : Bool
  lawfulTimedPaymentOrder : Bool
  /-- 责令文书指定期限届满后仍未支付，保留其历史状态。 -/
  overdueUnpaid : Bool

def triggered (f : Facts) : Bool :=
  f.migrantWagesOwed && f.lawfulTimedPaymentOrder && f.overdueUnpaid &&
    (((f.withheld || f.unjustifiedDelay) && f.thresholdMet) ||
     ((f.causedMassIncident || f.causedExtremeIncident) && f.seriousAdverseSocialImpact))

theorem triggered_iff (f : Facts) :
    triggered f = true ↔
      ((f.migrantWagesOwed = true ∧ f.lawfulTimedPaymentOrder = true) ∧
        f.overdueUnpaid = true) ∧
      (((f.withheld = true ∨ f.unjustifiedDelay = true) ∧ f.thresholdMet = true) ∨
       ((f.causedMassIncident = true ∨ f.causedExtremeIncident = true) ∧
        f.seriousAdverseSocialImpact = true)) := by
  simp [triggered]

/-- 第七条。均以作出列入决定前为截止点，承诺内容为不再拖欠农民工工资。 -/
structure BeforeDecision where
  corrected : Bool
  writtenCreditPledge : Bool

inductive Outcome where
  | pending
  | outsideArticle5
  | mustList
  | mayOmit
  deriving Repr, DecidableEq

/-- 缺少相应阶段所需的已核实记录时待核。 -/
def assess (facts : Option Facts) (prior : Option BeforeDecision) : Outcome :=
  match facts with
  | none => .pending
  | some f =>
    if triggered f then
      match prior with
      | none => .pending
      | some p => if p.corrected && p.writtenCreditPledge then .mayOmit else .mustList
    else .outsideArticle5

theorem pending_iff (facts : Option Facts) (prior : Option BeforeDecision) :
    assess facts prior = .pending ↔
      facts = none ∨ ∃ f, facts = some f ∧ triggered f = true ∧ prior = none := by
  cases facts with
  | none => simp [assess]
  | some f => cases prior <;> cases h : triggered f <;> simp [assess, h] <;> split <;> simp

theorem outside_iff (f : Facts) (prior : Option BeforeDecision) :
    assess (some f) prior = .outsideArticle5 ↔ triggered f = false := by
  cases prior <;> cases h : triggered f <;> simp [assess, h] <;> split <;> simp

theorem mustList_iff (f : Facts) (p : BeforeDecision) :
    assess (some f) (some p) = .mustList ↔
      triggered f = true ∧ (p.corrected = false ∨ p.writtenCreditPledge = false) := by
  cases h : triggered f <;> cases hc : p.corrected <;> simp [assess, h, hc]

theorem mayOmit_iff (f : Facts) (p : BeforeDecision) :
    assess (some f) (some p) = .mayOmit ↔
      triggered f = true ∧ p.corrected = true ∧ p.writtenCreditPledge = true := by
  cases h : triggered f <;> simp [assess, h]

/-- 仅表达第五、七条下的实体选择，程序另核。 -/
def permitted (o : Outcome) (listParty : Bool) : Prop :=
  o = .mayOmit ∨ (o = .mustList ∧ listParty = true)

theorem correction_boundary (f : Facts) (h : triggered f = true) :
    assess (some f) (some ⟨true, false⟩) = .mustList ∧
    ¬ permitted (assess (some f) (some ⟨true, false⟩)) false ∧
    ∀ choice, permitted (assess (some f) (some ⟨true, true⟩)) choice := by
  simp [assess, h, permitted]

/-- 数额路径独立于事件路径。 -/
theorem delay_at_threshold (f : Facts) (p : BeforeDecision)
    (hw : f.migrantWagesOwed = true) (hd : f.unjustifiedDelay = true)
    (ht : f.thresholdMet = true) (ho : f.lawfulTimedPaymentOrder = true)
    (hu : f.overdueUnpaid = true) :
    assess (some f) (some p) = (if p.corrected && p.writtenCreditPledge
      then .mayOmit else .mustList) := by
  simp [assess, triggered, hw, hd, ht, ho, hu]

/-- 第六条第二款。输入为从各自起点依法计得的非负工作日数。
异议期内提出才触发本款核实义务，未提出或逾期不评价核实时间。
核实后还须告知结果。 -/
def reviewRequired (filing : Option Nat) : Bool :=
  match filing with
  | none => false
  | some daysFromNoticeReceipt => decide (daysFromNoticeReceipt ≤ 5)

def verificationInTime (filing : Option Nat) (daysFromObjectionReceipt : Nat) :
    Option Bool :=
  if reviewRequired filing then some (decide (daysFromObjectionReceipt ≤ 5)) else none

theorem review_iff (filing : Option Nat) :
    reviewRequired filing = true ↔ ∃ d, filing = some d ∧ d ≤ 5 := by
  cases filing <;> simp [reviewRequired]

theorem verification_iff (file checkDays : Nat) :
    verificationInTime (some file) checkDays = some true ↔ file ≤ 5 ∧ checkDays ≤ 5 := by
  simp [verificationInTime, reviewRequired]

theorem no_review_clock (filing : Option Nat) (days : Nat) :
    verificationInTime filing days = none ↔ reviewRequired filing = false := by
  simp [verificationInTime]

/-- 第八条第一款。负责人批准和实际采用延长分别输入。 -/
structure Extension where
  complexCase : Bool
  approvedByHead : Bool
  exercised : Bool

def decisionInTime (e : Extension) (daysFromOrderExpiry : Nat) : Bool :=
  decide (daysFromOrderExpiry ≤
    if e.complexCase && e.approvedByHead && e.exercised then 40 else 20)

theorem decision_iff (e : Extension) (days : Nat) :
    decisionInTime e days = true ↔ days ≤ 20 ∨
      (e.complexCase = true ∧ e.approvedByHead = true ∧ e.exercised = true ∧ days ≤ 40) := by
  cases hc : e.complexCase <;> cases ha : e.approvedByHead <;> cases he : e.exercised <;>
    simp [decisionInTime, hc, ha, he] <;> omega

/-- 第六条第一款、第二款及第八条第二款。针对实际列入的程序核对，
告知内容和文书内容各以整组法定事项是否齐备为输入。 -/
structure Procedure where
  fullPriorNotice : Bool
  objectionFiledAfter : Option Nat
  verifiedAfter : Option Nat
  resultCommunicated : Bool
  extension : Extension
  decidedAfter : Nat
  completeWrittenDecision : Bool
  deliveredOrServed : Bool

def checksPass (p : Procedure) : Prop :=
  p.fullPriorNotice = true ∧
  (reviewRequired p.objectionFiledAfter = true →
    (∃ d, p.verifiedAfter = some d ∧ d ≤ 5) ∧ p.resultCommunicated = true) ∧
  decisionInTime p.extension p.decidedAfter = true ∧
  p.completeWrittenDecision = true ∧ p.deliveredOrServed = true

theorem timely_objection_requires_response (p : Procedure) (d : Nat)
    (hf : p.objectionFiledAfter = some d) (hd : d ≤ 5) (hp : checksPass p) :
    (∃ t, p.verifiedAfter = some t ∧
      verificationInTime p.objectionFiledAfter t = some true) ∧ p.resultCommunicated = true := by
  obtain ⟨⟨t, ht, h5⟩, hr⟩ := hp.2.1 ((review_iff _).mpr ⟨d, hf, hd⟩)
  exact ⟨⟨t, ht, by rw [hf, verification_iff]; exact ⟨hd, h5⟩⟩, hr⟩

theorem incident_witness :
    assess (some ⟨true, false, false, false, false, true, true, true, true⟩)
      (some ⟨false, true⟩) = .mustList := by decide

def demoOutput : IO Unit := do
  let facts : Facts := ⟨true, false, true, true, false, false, false, true, true⟩
  IO.println "农民工欠薪失信名单（第5、7条）：无故拖欠达标，依法责令后逾期未付，决定前已改正"
  for pledge in [false, true] do
    IO.println s!"  规定的书面信用承诺 {pledge} → {repr (assess (some facts) (some ⟨true, pledge⟩))}"

end CnLaw.Semantics.MigrantWageListing
