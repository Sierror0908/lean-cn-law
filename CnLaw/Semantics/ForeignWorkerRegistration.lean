import CnLaw.Kernel.Basic

/-!
《在中国境内就业的外国人参加社会保险暂行办法》（2024 年修订）
第 3 条、第 4 条第 1、2 款。仅审查第 2 条范围内的一项登记义务。
-/

namespace CnLaw.Semantics.ForeignWorkerRegistration

inductive Host where
  | branch
  | representativeOffice
  deriving Repr, DecidableEq

/-- 已核实的第 3 条用工事实。派遣须先与境外雇主订立雇用合同，
再被派到在境内注册或者登记的分支机构或代表机构工作。 -/
inductive Employment where
  | lawfulDomesticHire
  | overseasContractThenDispatch (host : Host)
  deriving Repr, DecidableEq

inductive Registrar where
  | employer
  | domesticWorkUnit (host : Host)
  deriving Repr, DecidableEq

def registrar : Employment → Registrar
  | .lawfulDomesticHire => .employer
  | .overseasContractThenDispatch host => .domesticWorkUnit host

/-- 第 9 条双边或多边协议对本项登记的核定效果。仅有缔约国国籍或
部分免缴证明不足以填入 exempt。协议另有程序而效果未核定时传 none。 -/
inductive AgreementEffect where
  | ordinaryRule
  | exempt
  deriving Repr, DecidableEq

inductive Result where
  | pending
  | exempt
  | timely (unit : Registrar)
  | late (unit : Registrar)
  deriving Repr, DecidableEq

/-- day 为自办理就业证件之日起核定的实际登记日序，0 表示同日。
证件办理事实或登记日序不明时传 none。不推算日历或认定未登记责任。 -/
def assess (employment : Option Employment) (agreement : Option AgreementEffect)
    (day : Option Nat) : Result :=
  match employment, agreement with
  | some _, some .exempt => .exempt
  | some job, some .ordinaryRule =>
    match day with
    | none => .pending
    | some d => if d ≤ 30 then .timely (registrar job) else .late (registrar job)
  | _, _ => .pending

theorem domestic_hire : registrar .lawfulDomesticHire = .employer := rfl

theorem dispatch (host : Host) :
    registrar (.overseasContractThenDispatch host) = .domesticWorkUnit host := rfl

theorem pending_iff (job : Option Employment) (effect : Option AgreementEffect) (day : Option Nat) :
    assess job effect day = .pending ↔
      job = none ∨ effect = none ∨ (effect = some .ordinaryRule ∧ day = none) := by
  cases job <;> cases effect with
  | none => simp [assess]
  | some e => cases e <;> cases day <;> simp [assess] <;> split <;> simp

theorem exemption (job : Employment) (day : Option Nat) :
    assess (some job) (some .exempt) day = .exempt := rfl

theorem timely_iff (job : Employment) (d : Nat) :
    assess (some job) (some .ordinaryRule) (some d) = .timely (registrar job) ↔ d ≤ 30 := by
  simp [assess]

theorem late_iff (job : Employment) (d : Nat) :
    assess (some job) (some .ordinaryRule) (some d) = .late (registrar job) ↔ 30 < d := by
  simp [assess]

theorem same_day (job : Employment) :
    assess (some job) (some .ordinaryRule) (some 0) = .timely (registrar job) := rfl

theorem deadline (job : Employment) :
    assess (some job) (some .ordinaryRule) (some 30) = .timely (registrar job) ∧
    assess (some job) (some .ordinaryRule) (some 31) = .late (registrar job) := ⟨rfl, rfl⟩

theorem representative_office_boundary :
    let job := Employment.overseasContractThenDispatch .representativeOffice
    assess (some job) (some .ordinaryRule) (some 30) = .timely (.domesticWorkUnit .representativeOffice) ∧
    assess (some job) (some .ordinaryRule) (some 31) = .late (.domesticWorkUnit .representativeOffice) :=
  deadline _

end CnLaw.Semantics.ForeignWorkerRegistration
