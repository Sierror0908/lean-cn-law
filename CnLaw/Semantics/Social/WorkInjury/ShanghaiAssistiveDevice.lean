import Init

/-!
《上海市工伤保险辅助器具配置管理实施办法》沪人社规〔2024〕23号，第十一至十三条。
https://rsj.sh.gov.cn/tshbx_17729/20241220/t0035_1429542.html
2024-11-30 至 2029-11-29。限第二条范围内、本市普通合规配置，排除第十四、十五、
二十、二十二条特殊情形。第二十四条的过渡适用由调用者核实。输入为已核定的事实，
不推定损坏必然要求重新配置，也不根据维修责任推算基金结算金额。
-/

namespace CnLaw.Semantics.ShanghaiAssistiveDevice

/-- 依目录及第十一条配置起始日期核定的最低期限和已用时长，按相同单位（整月）输入。 -/
structure UsePeriod where
  minimum : Nat
  positive : 0 < minimum
  elapsed : Nat

structure Needs where
  replacement : Bool
  changedDisabilityNeedsFitting : Bool
  unusableNeedsRefitting : Bool
  temporaryNeedsRepeat : Bool

/-- 每个标志对应一整项程序。两款同时触发时不推断相互替代或先后。 -/
structure Procedures where
  agencyThenArticle11 : Bool
  confirmUnder7Or8 : Bool
  deriving DecidableEq

def procedures (p : UsePeriod) (n : Needs) : Procedures :=
  ⟨decide (p.minimum ≤ p.elapsed) && n.replacement,
   n.changedDisabilityNeedsFitting || n.unusableNeedsRefitting || n.temporaryNeedsRepeat⟩

theorem agency_iff (p : UsePeriod) (n : Needs) :
    (procedures p n).agencyThenArticle11 = true ↔
      p.minimum ≤ p.elapsed ∧ n.replacement = true := by
  simp [procedures]

theorem confirmation_iff (p : UsePeriod) (n : Needs) :
    (procedures p n).confirmUnder7Or8 = true ↔
      n.changedDisabilityNeedsFitting = true ∨ n.unusableNeedsRefitting = true ∨
      n.temporaryNeedsRepeat = true := by
  simp [procedures, or_assoc]

theorem no_replacement (p : UsePeriod) (n : Needs) (h : n.replacement = false) :
    (procedures p n).agencyThenArticle11 = false := by
  simp [procedures, h]

theorem concurrent_at_minimum (p : UsePeriod) (n : Needs) (h : p.elapsed = p.minimum)
    (r : n.replacement = true) (u : n.unusableNeedsRefitting = true) :
    procedures p n = ⟨true, true⟩ := by
  simp [procedures, h, r, u]

/-- 已核定需要维修或更换时的问题归因。未确定、混合或其他原因均留待另核。 -/
inductive Cause where
  | quality | service | misuse | unresolved
  deriving DecidableEq

/-- 仅回答第十三条第二款。本人负担费用不表示本人必须实施维修。 -/
inductive Responsibility where
  | providerPerformsAndPays (fen : Nat)
  | workerPays (fen : Nat)
  | outsidePeriod
  | causePending
  deriving DecidableEq

def responsibility (p : UsePeriod) (cause : Cause) (fen : Nat) : Responsibility :=
  if p.elapsed < p.minimum then
    match cause with
    | .quality | .service => .providerPerformsAndPays fen
    | .misuse => .workerPays fen
    | .unresolved => .causePending
  else .outsidePeriod

theorem provider_iff (p : UsePeriod) (c : Cause) (fee amount : Nat) :
    responsibility p c fee = .providerPerformsAndPays amount ↔
      p.elapsed < p.minimum ∧ (c = .quality ∨ c = .service) ∧ fee = amount := by
  cases c <;> by_cases h : p.elapsed < p.minimum <;> simp [responsibility, h]

theorem worker_iff (p : UsePeriod) (c : Cause) (fee amount : Nat) :
    responsibility p c fee = .workerPays amount ↔
      p.elapsed < p.minimum ∧ c = .misuse ∧ fee = amount := by
  cases c <;> by_cases h : p.elapsed < p.minimum <;> simp [responsibility, h]

theorem pending_iff (p : UsePeriod) (c : Cause) (fee : Nat) :
    responsibility p c fee = .causePending ↔ p.elapsed < p.minimum ∧ c = .unresolved := by
  cases c <;> by_cases h : p.elapsed < p.minimum <;> simp [responsibility, h]

theorem outside_iff (p : UsePeriod) (c : Cause) (fee : Nat) :
    responsibility p c fee = .outsidePeriod ↔ p.minimum ≤ p.elapsed := by
  cases c <;> simp [responsibility]

theorem at_minimum (p : UsePeriod) (h : p.elapsed = p.minimum) (n : Needs)
    (c : Cause) (fee : Nat) :
    (procedures p n).agencyThenArticle11 = n.replacement ∧
      responsibility p c fee = .outsidePeriod := by
  simp [procedures, responsibility, h]

theorem last_month_before_minimum (p : UsePeriod) (h : p.elapsed + 1 = p.minimum)
    (n : Needs) (fee : Nat) :
    (procedures p n).agencyThenArticle11 = false ∧
      responsibility p .quality fee = .providerPerformsAndPays fee ∧
      responsibility p .misuse fee = .workerPays fee := by
  simp [procedures, responsibility, ← h, Nat.not_succ_le_self]

theorem initial_zero_and_one_fen (p : UsePeriod) (h : p.elapsed = 0) :
    responsibility p .service 0 = .providerPerformsAndPays 0 ∧
      responsibility p .misuse 1 = .workerPays 1 := by
  simp [responsibility, h, p.positive]

example : responsibility ⟨36, by decide, 35⟩ .quality 60000 = .providerPerformsAndPays 60000 ∧
    responsibility ⟨36, by decide, 35⟩ .misuse 60000 = .workerPays 60000 := by decide

end CnLaw.Semantics.ShanghaiAssistiveDevice
