import Std

/-!
《医疗机构医疗保障定点管理暂行办法》（国家医疗保障局令第2号，2021-02-01施行）
第十二条第（三）至（八）项。https://www.nhsa.gov.cn/art/2021/1/8/art_37_4243.html
输入为申请时已核实的事实。年数取相应起点至申请时已经届满的周年数。
-/

namespace CnLaw.Semantics.MedicalDesignation

inductive Role where
  | legalRepresentative
  | principal
  | actualController

/-- 只收录符合法定前提的记录。两类解约的责任分别随对应事件记录。
第（七）项限现任相应人员严重违法违规导致原定点医疗机构被解除医保协议。 -/
inductive Record where
  | unfulfilledAdministrativePenalty
  | improperApplication (yearsSinceDiscovery : Nat)
  | violationTermination (yearsSinceTermination : Nat) (penaltyFullyPerformed : Bool)
  | seriousBreachTermination (yearsSinceTermination : Nat) (breachFullyPerformed : Bool)
  | causedFormerTerminationBySeriousViolation (role : Role) (yearsSinceTermination : Nat)
  | listedAsDishonest (role : Role)

/-- 逐项判定，保留原文的期满后履责分支。 -/
def blocks : Record → Bool
  | .unfulfilledAdministrativePenalty => true
  | .improperApplication y => decide (y < 3)
  | .violationTermination y done => decide (y < 3) || (decide (3 ≤ y) && !done)
  | .seriousBreachTermination y done => decide (y < 1) || (decide (1 ≤ y) && !done)
  | .causedFormerTerminationBySeriousViolation _ y => decide (y < 5)
  | .listedAsDishonest _ => true

/-- 完整记录中有一项即阻却。false 仅排除本专题六项。 -/
def barred (records : List Record) : Bool := records.any blocks

theorem barred_iff (rs : List Record) :
    barred rs = true ↔ ∃ r ∈ rs, blocks r = true := by
  simp [barred]

theorem clear_iff (rs : List Record) :
    barred rs = false ↔ ∀ r ∈ rs, blocks r = false := by
  simp [barred]

theorem empty_clear : barred [] = false := rfl

theorem penalty_independent (rs : List Record) :
    barred (.unfulfilledAdministrativePenalty :: rs) = true := rfl

theorem discovery_window (y : Nat) (rs : List Record) :
    barred (.improperApplication y :: rs) = true ↔ y < 3 ∨ barred rs = true := by
  simp [barred, blocks]

theorem violation_clear (y : Nat) (done : Bool) (rs : List Record) :
    barred (.violationTermination y done :: rs) = false ↔
      3 ≤ y ∧ done = true ∧ barred rs = false := by
  by_cases h : 3 ≤ y <;> simp [barred, blocks, h, show (y < 3) ↔ ¬ 3 ≤ y by omega]

theorem breach_clear (y : Nat) (done : Bool) (rs : List Record) :
    barred (.seriousBreachTermination y done :: rs) = false ↔
      1 ≤ y ∧ done = true ∧ barred rs = false := by
  by_cases h : 1 ≤ y <;> simp [barred, blocks, h, show (y < 1) ↔ ¬ 1 ≤ y by omega]

/-- 满一年至未满三年：严重违约已履责时保留其余记录的结果，违法违规仍阻却。 -/
theorem one_to_three (y : Nat) (lower : 1 ≤ y) (upper : y < 3) (rs : List Record) :
    barred (.seriousBreachTermination y false :: rs) = true ∧
    barred (.seriousBreachTermination y true :: rs) = barred rs ∧
    barred (.violationTermination y true :: rs) = true := by
  simp [barred, blocks, lower, upper, Nat.not_lt.mpr lower]

theorem former_institution_window (role : Role) (y : Nat) (rs : List Record) :
    barred (.causedFormerTerminationBySeriousViolation role y :: rs) = true ↔
      y < 5 ∨ barred rs = true := by
  simp [barred, blocks]

theorem listing_independent (role : Role) (rs : List Record) :
    barred (.listedAsDishonest role :: rs) = true := rfl

def demoOutput : IO Unit := do
  IO.println "医保定点申请第十二条（三）至（八）项，单项解约满一年，是否阻却"
  IO.println s!"严重违约未履行完毕：{barred [.seriousBreachTermination 1 false]}"
  IO.println s!"严重违约已履行完毕：{barred [.seriousBreachTermination 1 true]}"
  IO.println s!"违法违规已履行完毕：{barred [.violationTermination 1 true]}"

end CnLaw.Semantics.MedicalDesignation
