import Std

/-!
财社〔2026〕1号《就业补助资金管理办法》第五条第（二）项、第九、十条。
https://sbs.mof.gov.cn/zxzyzf/jybzzj/202601/t20260119_3982161.htm
限已确认适用本版的个人申请。首次、人员身份及支出性质由外部核实。
-/
namespace CnLaw.Semantics.FirstStartupSubsidy

inductive Business where
  | smallOrMicro
  | individualHousehold
  | other
  deriving DecidableEq

structure Claim where
  firstStartup : Bool
  business : Business
  /-- 离校2年内，含第五条第（一）项扩展范围，不另加未就业条件。 -/
  recentGraduate : Bool
  employmentDifficulty : Bool
  returningMigrantWorker : Bool
  alreadyReceivedOnce : Bool
  /-- 同一项目与失业保险补贴重复享受，非泛指曾领取失业保险待遇。 -/
  duplicateForSameProject : Bool
  onGovernmentOrInstitutionStaff : Bool
  /-- 第十条第一款八项中任一项，按财政列支判断，不取申请人领款后用途。 -/
  prohibitedBudgetItem : Bool

/-- 以同一次工商登记日为起点、截至同一核验日的已满月数。 -/
structure Period where
  elapsed : Nat
  normal : Nat

def passesNonTimeChecks (c : Claim) : Bool :=
  c.firstStartup && (c.business == .smallOrMicro || c.business == .individualHousehold) &&
  (c.recentGraduate || c.employmentDifficulty || c.returningMigrantWorker) &&
  !c.alreadyReceivedOnce && !c.duplicateForSameProject &&
  !c.onGovernmentOrInstitutionStaff && !c.prohibitedBudgetItem

/-- none 表示期间待核；some true 仅表示可进入一次性补贴裁量范围。 -/
def assess (c : Claim) : Option Period → Option Bool
  | none => none
  | some p =>
    if p.normal > p.elapsed then none
    else some (passesNonTimeChecks c && decide (12 ≤ p.normal))

theorem nonTime_iff (c : Claim) :
    passesNonTimeChecks c = true ↔
      c.firstStartup = true ∧
      (c.business = .smallOrMicro ∨ c.business = .individualHousehold) ∧
      (c.recentGraduate = true ∨ c.employmentDifficulty = true ∨ c.returningMigrantWorker = true) ∧
      c.alreadyReceivedOnce = false ∧ c.duplicateForSameProject = false ∧
      c.onGovernmentOrInstitutionStaff = false ∧ c.prohibitedBudgetItem = false := by
  simp [passesNonTimeChecks, and_assoc, or_assoc]

theorem review_iff (c : Claim) (p : Option Period) :
    assess c p = none ↔ p = none ∨ ∃ t, p = some t ∧ t.elapsed < t.normal := by
  cases p <;> simp [assess]

theorem mayConsider_iff (c : Claim) (p : Period) :
    assess c (some p) = some true ↔
      passesNonTimeChecks c = true ∧ 12 ≤ p.normal ∧ p.normal ≤ p.elapsed := by
  simp [assess, and_comm, and_assoc]

theorem shortOperation (c : Claim) (p : Period) (valid : p.normal ≤ p.elapsed)
    (short : p.normal < 12) : assess c (some p) = some false := by
  simp [assess, Nat.not_lt.mpr valid, Nat.not_le.mpr short]

/-- 对任意登记满一年的申请，保持登记时长不变，只改变核实的正常运营时长。 -/
theorem firstAnniversary (c : Claim) (ok : passesNonTimeChecks c = true)
    (elapsed : Nat) (year : 12 ≤ elapsed) :
    assess c (some ⟨elapsed, 11⟩) = some false ∧
    assess c (some ⟨elapsed, 12⟩) = some true := by
  exact ⟨shortOperation c _ (Nat.le_trans (by decide : 11 ≤ 12) year) (by decide : 11 < 12),
    (mayConsider_iff c _).mpr ⟨ok, Nat.le_refl _, year⟩⟩

def returningFounder : Claim where
  firstStartup := true
  business := .individualHousehold
  recentGraduate := false
  employmentDifficulty := false
  returningMigrantWorker := true
  alreadyReceivedOnce := false
  duplicateForSameProject := false
  onGovernmentOrInstitutionStaff := false
  prohibitedBudgetItem := false

theorem returningFounder_boundary :
    assess returningFounder (some ⟨12, 11⟩) = some false ∧
    assess returningFounder (some ⟨12, 12⟩) = some true :=
  firstAnniversary returningFounder (by decide) 12 (by decide)

end CnLaw.Semantics.FirstStartupSubsidy
