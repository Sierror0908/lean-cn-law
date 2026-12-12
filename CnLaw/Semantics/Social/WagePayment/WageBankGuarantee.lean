import Std

/-!
《工程建设领域农民工工资保证金规定》（人社部发〔2021〕65号，2021-11-01 施行）
第十五条第一款、第十七条。只核验单份银行保函的金额和期限长度。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202204/t20220417_2679306.html
-/
namespace CnLaw.Semantics.WageBankGuarantee

/-- 由外部核实适用范围、过渡安排及地方减免，不从金额反推免存资格。 -/
inductive Scope where
  | applicable
  | legacy
  | exempt
  | otherOrUnknown
  deriving DecidableEq, Repr

structure Gap where
  fen : Nat
  months : Nat
  deriving DecidableEq, Repr

/-- 应存额以分计。两段期限须能精确表示为整月，不对零散日数取整。
已知拟提供的金额或期限为零时显示全额缺口。未知数值不能填零。 -/
def assess (scope : Scope) (due face contract validity : Nat) : Option Gap :=
  if scope = .applicable ∧ 0 < due ∧ 0 < contract then
    some ⟨due - face, max 12 contract - validity⟩
  else none

variable (s : Scope) (d f c v : Nat)

theorem none_iff :
    assess s d f c v = none ↔ s ≠ .applicable ∨ d = 0 ∨ c = 0 := by
  simp [assess]
  grind

/-- 增加任意金额和月数后同时达标，当且仅当分别补足两个缺口。 -/
theorem repair_iff (g : Gap) (h : assess s d f c v = some g) (extraFen extraMonths : Nat) :
    (d ≤ f + extraFen ∧ 12 ≤ v + extraMonths ∧ c ≤ v + extraMonths) ↔
      g.fen ≤ extraFen ∧ g.months ≤ extraMonths := by
  unfold assess at h
  split at h
  · cases h
    simp only
    omega
  · contradiction

theorem meets_iff :
    assess s d f c v = some ⟨0, 0⟩ ↔
      s = .applicable ∧ 0 < d ∧ 0 < c ∧ d ≤ f ∧ 12 ≤ v ∧ c ≤ v := by
  simp [assess, Nat.sub_eq_zero_iff_le]
  grind

theorem exact_minimum (hd : 0 < d) (hc : 0 < c) :
    assess .applicable d d c (max 12 c) = some ⟨0, 0⟩ := by
  simp [assess, hd, hc]

theorem one_fen_short (hd : 0 < d) (hc : 0 < c) :
    assess .applicable d (d - 1) c v = some ⟨1, max 12 c - v⟩ := by
  simp [assess, hd, hc]
  omega

theorem short_contract (hd : 0 < d) (hc : 0 < c) (h : c ≤ 12) :
    assess .applicable d f c v = some ⟨d - f, 12 - v⟩ := by
  simp [assess, hd, hc, Nat.max_eq_left h]

theorem long_contract (hd : 0 < d) (h : 12 ≤ c) :
    assess .applicable d f c v = some ⟨d - f, c - v⟩ := by
  simp [assess, hd, show 0 < c by omega, Nat.max_eq_right h]

theorem one_month_short (hd : 0 < d) (hc : 0 < c) :
    assess .applicable d f c (max 12 c - 1) = some ⟨d - f, 1⟩ := by
  simp [assess, hd, hc]
  omega

theorem zero_offer (hd : 0 < d) (hc : 0 < c) :
    assess .applicable d 0 c 0 = some ⟨d, max 12 c⟩ := by
  simp [assess, hd, hc]

example : assess .applicable 20000000 20000000 18 12 = some ⟨0, 6⟩ := by decide

end CnLaw.Semantics.WageBankGuarantee
