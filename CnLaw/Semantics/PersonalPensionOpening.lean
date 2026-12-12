import Std

/-!
《个人养老金实施办法》（人社部发〔2022〕70号）第3、6、7、19（一）、22–24条。
https://jdjc.mof.gov.cn/fgzd/202211/t20221109_3850485.htm
仅核验全国实施后本人向银行首次新开资金账户的已核实记录。排除指定、变更。
-/
namespace CnLaw.Semantics.PersonalPensionOpening

inductive Coverage where
  | domesticEmployee | domesticResident | neither
  deriving DecidableEq

structure Checks where
  workerCoverage : Coverage
  authorizedBank : Bool
  /-- 完成与信息平台、金融行业平台对接并验收合格。 -/
  systemsAccepted : Bool
  validIdentityMaterials : Bool
  /-- 实时参保状态、两户唯一性核验及相关信息报送均已落实。 -/
  realtimeChecksAndReporting : Bool
  otherRequirements : Bool

def ready (c : Checks) : Bool :=
  c.workerCoverage != .neither && c.authorizedBank && c.systemsAccepted &&
    c.validIdentityMaterials && c.realtimeChecksAndReporting && c.otherRequirements

/-- 业务开始时本人在信息平台的账户状态。自然数仅为不透明的账户标识。 -/
inductive Platform where
  | absent | unique (id : Nat) | multiple

/-- 同一申请的关键事件投影。最后一步只记录本次新开资金账户的绑定对象。 -/
inductive Event where
  | bankCheckedInsuranceEvidence
  | openedViaPlatform (id : Nat)
  | verifiedViaPlatform (id : Nat)
  | openedFunds
  | boundTo (id : Nat)
  deriving DecidableEq, Repr

open Event

/-- 其中 openedViaPlatform 表示报经平台实际开立，单纯报送不产生此事件。 -/
def matchesRoute : Platform → List Event → Bool
  | .absent, [bankCheckedInsuranceEvidence, openedViaPlatform a, openedFunds, boundTo b] =>
      a == b
  | .unique a, [verifiedViaPlatform b, openedFunds, boundTo d] => a == b && b == d
  | _, _ => false

def conforms (c : Checks) (initial : Platform) (priorFunds : Nat) (events : List Event) : Bool :=
  ready c && priorFunds == 0 && matchesRoute initial events

theorem ready_iff (c : Checks) :
    ready c = true ↔
      (c.workerCoverage = .domesticEmployee ∨ c.workerCoverage = .domesticResident) ∧
      c.authorizedBank = true ∧ c.systemsAccepted = true ∧ c.validIdentityMaterials = true ∧
      c.realtimeChecksAndReporting = true ∧ c.otherRequirements = true := by
  cases h : c.workerCoverage <;> simp [ready, h, and_assoc]

theorem fresh_iff (c : Checks) (n : Nat) (es : List Event) :
    conforms c .absent n es = true ↔ ready c = true ∧ n = 0 ∧
      ∃ a, es = [bankCheckedInsuranceEvidence, openedViaPlatform a, openedFunds, boundTo a] := by
  simp only [conforms, Bool.and_eq_true, beq_iff_eq, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    unfold matchesRoute at h
    split at h <;> simp_all
  · rintro ⟨a, rfl⟩
    simp [matchesRoute]

theorem existing_iff (c : Checks) (a n : Nat) (es : List Event) :
    conforms c (.unique a) n es = true ↔ ready c = true ∧ n = 0 ∧
      es = [verifiedViaPlatform a, openedFunds, boundTo a] := by
  simp only [conforms, Bool.and_eq_true, beq_iff_eq, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    unfold matchesRoute at h
    split at h <;> simp_all
  · rintro rfl
    simp [matchesRoute]

theorem parallel_excluded (c : Checks) (p : Platform) (n : Nat) (es : List Event)
    (h : 0 < n) : conforms c p n es = false := by
  simp [conforms, Nat.ne_of_gt h]

theorem multiple_excluded (c : Checks) (n : Nat) (es : List Event) :
    conforms c .multiple n es = false := by
  simp [conforms, matchesRoute]

theorem failed_checks (c : Checks) (p : Platform) (n : Nat) (es : List Event)
    (h : ready c = false) : conforms c p n es = false := by
  simp [conforms, h]

def resident : Checks := ⟨.domesticResident, true, true, true, true, true⟩

def residentEvents (a : Nat) : List Event :=
  [bankCheckedInsuranceEvidence, openedViaPlatform a, openedFunds, boundTo a]

theorem resident_boundary (a : Nat) :
    conforms resident .absent 0 (residentEvents a) = true ∧
    conforms resident (.unique a) 0 [verifiedViaPlatform a, openedFunds, boundTo a] = true ∧
    conforms resident (.unique a) 1 [verifiedViaPlatform a, openedFunds, boundTo a] = false := by
  simp [conforms, resident, ready, residentEvents, matchesRoute]

end CnLaw.Semantics.PersonalPensionOpening
