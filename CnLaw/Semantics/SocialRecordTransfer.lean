import Init

/-!
《社会保险个人权益记录管理办法》（人社部令第14号，2011-07-01施行）
第10至13条、第16条。官方文本 https://fgk.chinatax.gov.cn/zcfgk/c100013/c5195216/content.html
只核对同一段历史的月数和程序义务。适用版本、及时性、留存期间及复核事实外定。
-/
namespace CnLaw.Semantics.SocialRecordTransfer

/-- 流动就业办理转移中。sent 表示原地已经转出，留存义务按规定仍在期内。 -/
def transferOK (sent receivedManagedTimely keptForInspection : Bool)
    (original : Nat) (copyMonths : Option Nat) : Bool :=
  receivedManagedTimely && (!sent || (keptForInspection && copyMonths == some original))

theorem after_transfer (timely kept : Bool) (n : Nat) (copy : Option Nat) :
    transferOK true timely kept n copy = true ↔
      timely = true ∧ kept = true ∧ copy = some n := by
  simp [transferOK]

theorem deletion_fails (timely kept : Bool) (n : Nat) :
    transferOK true timely kept n none = false := by simp [transferOK]

theorem before_dispatch (timely kept : Bool) (n : Nat) (copy : Option Nat) :
    transferOK false timely kept n copy = timely := by simp [transferOK]

inductive Applicant where
  | insured | employer | other
  deriving DecidableEq

structure Request where
  who : Applicant
  disputes : Bool
  written : Bool
  evidence : Bool

/-- 第16条明示路径，未匹配不推出可以拒绝。 -/
def reviewDue (r : Request) : Bool :=
  (r.who != .other) && r.disputes && r.written && r.evidence

theorem review_iff (r : Request) :
    reviewDue r = true ↔ (r.who = .insured ∨ r.who = .employer) ∧
      r.disputes = true ∧ r.written = true ∧ r.evidence = true := by
  cases r with
  | mk who d w e => cases who <;> simp [reviewDue, and_assoc]

inductive Finding where
  | pending | noError | verified (months : Nat)
  deriving DecidableEq

/-- 只输出本路径产生的月数改正目标，复核值允许小于显示值。 -/
def correction (r : Request) (shown : Nat) (f : Finding) : Option Nat :=
  match f with
  | .verified n => if reviewDue r && shown != n then some n else none
  | _ => none

theorem correction_iff (r : Request) (shown n : Nat) (f : Finding) :
    correction r shown f = some n ↔
      reviewDue r = true ∧ f = .verified n ∧ shown ≠ n := by
  cases f <;> simp [correction]
  grind

theorem no_target_iff (r : Request) (shown : Nat) (f : Finding) :
    correction r shown f = none ↔
      reviewDue r = false ∨ f = .pending ∨ f = .noError ∨ f = .verified shown := by
  cases f <;> simp [correction] <;> grind

theorem omitted_months (r : Request) (h : reviewDue r = true)
    (shown missing : Nat) (positive : 0 < missing) :
    correction r shown (.verified (shown + missing)) = some (shown + missing) :=
  (correction_iff ..).2 ⟨h, rfl, by omega⟩

theorem zero_boundary (r : Request) (h : reviewDue r = true) (n : Nat) :
    correction r (n+1) (.verified 0) = some 0 ∧
    correction r 0 (.verified (n+1)) = some (n+1) := by
  simp [correction_iff, h]

/-- 第11条。各项分别核实，外部协助不转移责任。 -/
structure Maintenance where
  dedicatedStaff : Bool
  integrityChecked : Bool
  complianceChecked : Bool
  procedureFollowed : Bool
  delegatedSolely : Bool
  assisted : Bool
  agreement : Bool

def staffingOK (m : Maintenance) : Bool :=
  m.dedicatedStaff && m.integrityChecked && m.complianceChecked && m.procedureFollowed &&
    !m.delegatedSolely && (!m.assisted || m.agreement)

theorem staffing_iff (m : Maintenance) :
    staffingOK m = true ↔ m.dedicatedStaff = true ∧ m.integrityChecked = true ∧
    m.complianceChecked = true ∧ m.procedureFollowed = true ∧ m.delegatedSolely = false ∧
    (m.assisted = true → m.agreement = true) := by
  cases m with
  | mk _ _ _ _ _ a _ => cases a <;> simp [staffingOK, and_assoc]

/-- 第12条。内容以本次修改前后月数为核对点，其余字段由外部核实。 -/
structure Log where
  timeRecorded : Bool
  change : Option (Nat × Nat)
  reasonRecorded : Bool
  methodRecorded : Bool
  responsibleRecorded : Bool

def logOK (l : Log) (before after : Nat) : Bool :=
  l.timeRecorded && l.change == some (before, after) && l.reasonRecorded &&
    l.methodRecorded && l.responsibleRecorded

theorem log_iff (l : Log) (a b : Nat) :
    logOK l a b = true ↔ l.timeRecorded = true ∧ l.change = some (a,b) ∧
    l.reasonRecorded = true ∧ l.methodRecorded = true ∧ l.responsibleRecorded = true := by
  simp [logOK, and_assoc]

/-- 第13、31条。对每份涉及的书面材料选择其适用规则。 -/
structure Paper where
  special : Bool
  archived : Bool
  specialRuleMet : Bool

def paperOK (p : Paper) : Bool := if p.special then p.specialRuleMet else p.archived

theorem archive_iff (papers : List Paper) :
    papers.all paperOK = true ↔ ∀ p ∈ papers,
      (p.special = true → p.specialRuleMet = true) ∧
      (p.special = false → p.archived = true) := by
  rw [List.all_eq_true]
  apply forall_congr'
  intro p
  cases p with
  | mk s _ _ => cases s <;> simp [paperOK]

/-- 核对一次书面异议改数的完成情况。申请本身纳入书面材料清单。 -/
def completed (r : Request) (shown actual : Nat) (f : Finding) (m : Maintenance)
    (entry : Option Log) (application : Paper) (others : List Paper) : Bool :=
  correction r shown f == some actual && staffingOK m &&
    (entry.any fun l => logOK l shown actual) && (application :: others).all paperOK

theorem completed_iff (r : Request) (shown actual : Nat) (f : Finding) (m : Maintenance)
    (entry : Option Log) (app : Paper) (others : List Paper) :
    completed r shown actual f m entry app others = true ↔
      reviewDue r = true ∧ f = .verified actual ∧ shown ≠ actual ∧ staffingOK m = true ∧
      (∃ l, entry = some l ∧ logOK l shown actual = true) ∧
      paperOK app = true ∧ others.all paperOK = true := by
  cases entry <;> simp [completed, correction_iff, and_assoc]

theorem no_log (r : Request) (a b : Nat) (f : Finding) (m : Maintenance)
    (app : Paper) (others : List Paper) :
    completed r a b f m none app others = false := by simp [completed]

theorem transfer_example :
    let r : Request := ⟨.insured, true, true, true⟩
    let m : Maintenance := ⟨true, true, true, true, false, true, true⟩
    let p : Paper := ⟨false, true, false⟩
    transferOK true true true 60 (some 60) = true ∧
    transferOK true true false 60 none = false ∧
    reviewDue r = true ∧ correction r 59 .pending = none ∧
    completed r 59 60 (.verified 60) m (some ⟨true, some (59,60), true, true, true⟩) p [p] = true := by
  decide

def demoOutput : IO Unit := do
  let objection : Request := ⟨.insured, true, true, true⟩
  let target := correction objection 59
  IO.println "《社会保险个人权益记录管理办法》第10、16条（原地60个月，新地显示59个月）"
  IO.println s!"    - 转出即删除是否符合留存要求 {transferOK true true false 60 none}"
  IO.println s!"    - 改正目标（月） 待复核 {repr (target .pending)}，查实漏记1个月 {repr (target (.verified 60))}"

end CnLaw.Semantics.SocialRecordTransfer
