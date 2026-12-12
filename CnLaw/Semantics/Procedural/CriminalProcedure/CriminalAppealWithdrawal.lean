import CnLaw.Kernel.RulePair

/-!
最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释
法释〔2021〕1号，自 2021-03-01 施行，第 380、383、386 条。
https://www.court.gov.cn/zixun/xiangqing/286491.html

仅处理唯一有效上诉、无抗诉、上诉抗诉期限同日届满、二审宣告裁判前的申请。
Nat 为同一日历上的日序号，期限末日内的事件按期内处理，期限计算由外部核定。
-/
namespace CnLaw.Semantics.CriminalAppealWithdrawal

open CnLaw.RulePair

/-- 后两项限被判处死刑立即执行的被告人本人上诉。另需核准者不推算最终生效日。 -/
inductive CaseKind where
  | ordinary
  | suspendedDeath
  | immediateBeforeOpening
  | immediateAfterOpening
  deriving DecidableEq, Repr

/-- 二审法院的审查结论。未查明全部肯定条件不能直接推出原判确有错误。 -/
inductive Review where
  | unresolved
  | factsAndLawCorrectSentenceProper
  | definiteError
  deriving DecidableEq, Repr

structure Request where
  expiry : Nat
  filed : Nat
  kind : CaseKind
  review : Review

inductive Duty where
  | permit
  | permitByRuling
  | refuseAndContinue
  | awaitReview
  deriving DecidableEq, Repr

/-- 第 383 条第 2 款的肯定分支受第 3 款限制。 -/
def lateGrant : Rule Request Duty :=
  ⟨fun r => decide (r.expiry < r.filed ∧ r.review = .factsAndLawCorrectSentenceProper),
   fun r => r.kind == .immediateAfterOpening, .permitByRuling⟩

def duty (r : Request) : Duty :=
  if lateGrant.active r then lateGrant.effect
  else if r.kind = .immediateAfterOpening then .refuseAndContinue
  else if r.filed ≤ r.expiry then .permit
  else if r.review = .definiteError then .refuseAndContinue
  else .awaitReview

/-- 已核实的程序事实。served 为二审准许裁定书送达上诉人之日。 -/
inductive Record where
  | requestOnly
  | withdrawn (day : Nat)
  | granted (issued : Nat) (served : Option Nat)
  deriving Repr

/-- 第 386 条，仅对与法定路径一致且足以确定日期的记录返回生效日。 -/
def effectiveDay (r : Request) (record : Record) : Option Nat :=
  if r.kind ≠ .ordinary then none else
  match record with
  | .withdrawn day =>
    if duty r = .permit ∧ r.filed ≤ day ∧ day ≤ r.expiry then some r.expiry else none
  | .granted issued (some served) =>
    if duty r = .permitByRuling ∧ r.filed ≤ issued ∧ issued ≤ served then some served else none
  | _ => none

theorem timely_iff (r : Request) :
    duty r = .permit ↔ r.kind ≠ .immediateAfterOpening ∧ r.filed ≤ r.expiry := by
  simp [duty, Rule.active, lateGrant]
  grind

theorem grant_iff (r : Request) :
    duty r = .permitByRuling ↔ r.expiry < r.filed ∧
      r.review = .factsAndLawCorrectSentenceProper ∧ r.kind ≠ .immediateAfterOpening := by
  simp [duty, Rule.active, lateGrant, and_assoc]
  grind

theorem refusal_iff (r : Request) :
    duty r = .refuseAndContinue ↔ r.kind = .immediateAfterOpening ∨
      (r.expiry < r.filed ∧ r.review = .definiteError) := by
  simp [duty, Rule.active, lateGrant]
  grind

theorem pending_iff (r : Request) :
    duty r = .awaitReview ↔ r.kind ≠ .immediateAfterOpening ∧
      r.expiry < r.filed ∧ r.review = .unresolved := by
  rcases r with ⟨e, f, k, v⟩
  cases v <;> by_cases h : k = .immediateAfterOpening <;>
    simp [duty, Rule.active, lateGrant, h] <;> grind

theorem withdrawal_iff (r : Request) (w d : Nat) :
    effectiveDay r (.withdrawn w) = some d ↔
      r.kind = .ordinary ∧ r.filed ≤ w ∧ w ≤ r.expiry ∧ d = r.expiry := by
  by_cases h : r.kind = .ordinary
  · simp [effectiveDay, h, timely_iff]
    omega
  · simp [effectiveDay, h]

theorem service_iff (r : Request) (i s d : Nat) :
    effectiveDay r (.granted i (some s)) = some d ↔
      r.kind = .ordinary ∧ r.expiry < r.filed ∧ r.review = .factsAndLawCorrectSentenceProper ∧
      r.filed ≤ i ∧ i ≤ s ∧ d = s := by
  by_cases h : r.kind = .ordinary
  · simp [effectiveDay, h, grant_iff, and_assoc, eq_comm (a := s)]
  · simp [effectiveDay, h]

theorem missing_evidence (r : Request) (i : Nat) :
    effectiveDay r .requestOnly = none ∧ effectiveDay r (.granted i none) = none := by
  simp [effectiveDay]

theorem invalid_record_iff (r : Request) (a : Record) :
    effectiveDay r a = none ↔ r.kind ≠ .ordinary ∨
      match a with
      | .withdrawn w => w < r.filed ∨ r.expiry < w
      | .granted i (some s) => r.filed ≤ r.expiry ∨
          r.review ≠ .factsAndLawCorrectSentenceProper ∨ i < r.filed ∨ s < i
      | _ => True := by
  cases a with
  | requestOnly => simp [effectiveDay]
  | withdrawn w =>
    by_cases h : r.kind = .ordinary <;> simp [effectiveDay, timely_iff, h] <;> omega
  | granted i s =>
    cases s <;> by_cases h : r.kind = .ordinary <;>
      simp [effectiveDay, grant_iff, h] <;> grind

theorem last_day (e : Nat) (v : Review) :
    duty ⟨e, e, .ordinary, v⟩ = .permit ∧
    effectiveDay ⟨e, e, .ordinary, v⟩ (.withdrawn e) = some e := by
  simp [timely_iff, withdrawal_iff]

theorem refusal_blocks (r : Request) (a : Record) (h : duty r = .refuseAndContinue) :
    effectiveDay r a = none := by
  cases a with
  | granted i s => cases s <;> simp [effectiveDay, h]
  | _ => simp [effectiveDay, h]

theorem never_early (r : Request) (a : Record) (d : Nat)
    (h : effectiveDay r a = some d) : r.expiry ≤ d ∧ r.filed ≤ d := by
  cases a with
  | requestOnly => simp [effectiveDay] at h
  | withdrawn w => rw [withdrawal_iff] at h; omega
  | granted i s =>
    cases s with
    | none => simp [effectiveDay] at h
    | some s => rw [service_iff] at h; omega

theorem judgment_examples :
    effectiveDay ⟨10, 8, .ordinary, .unresolved⟩ (.withdrawn 8) = some 10 ∧
    effectiveDay ⟨10, 12, .ordinary, .factsAndLawCorrectSentenceProper⟩
      (.granted 14 (some 16)) = some 16 := by decide

end CnLaw.Semantics.CriminalAppealWithdrawal
