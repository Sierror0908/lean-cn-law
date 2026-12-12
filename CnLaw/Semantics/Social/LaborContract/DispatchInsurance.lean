import Lean

/-!
《劳务派遣暂行规定》（人社部令第 22 号，2014 年 3 月 1 日起施行）
第五章第 18 条、第 19 条第 1、2 款。原文见 corpus/labor_dispatch_interim_rules.md。
-/

namespace CnLaw.Semantics.LaborDispatchInsurance

/-- 外部核定本规定适用及跨地区事实。地区类型由调用方提供，不用地名差异推定跨地区。 -/
inductive Scope (Region : Type) where
  | outside
  | pending
  | crossRegional (host : Region)
  deriving DecidableEq, Repr

/-- 只查劳务派遣单位在该用工单位所在地的分支机构。 -/
inductive LocalBranch where
  | established
  | absent
  | unknown
  deriving DecidableEq, Repr

/-- 办理参保手续和缴费的主体，不判断费用最终负担。 -/
inductive Handler where
  | localBranch
  | hostForDispatchAgency
  | pending
  deriving DecidableEq, Repr

inductive Outcome (Region : Type) where
  | outsideChapter
  | scopePending
  /-- 一个地区同时指定参保地和缴费规则所属地。待遇依国家规定。 -/
  | enrollAndPayUnderLocalRules (region : Region) (handler : Handler)
  deriving DecidableEq, Repr

variable {Region : Type}

def assess (scope : Scope Region) (branch : LocalBranch) : Outcome Region :=
  match scope with
  | .outside => .outsideChapter
  | .pending => .scopePending
  | .crossRegional host =>
    .enrollAndPayUnderLocalRules host (match branch with
      | .established => .localBranch
      | .absent => .hostForDispatchAgency
      | .unknown => .pending)

theorem outside_iff (s : Scope Region) (b : LocalBranch) :
    assess s b = .outsideChapter ↔ s = .outside := by
  cases s <;> simp [assess]

theorem scope_pending_iff (s : Scope Region) (b : LocalBranch) :
    assess s b = .scopePending ↔ s = .pending := by
  cases s <;> simp [assess]

/-- 第 18 条：分支情况即使未查明，也有且仅有用工单位所在地可作参保、缴费规则地域。 -/
theorem region_iff (s : Scope Region) (b : LocalBranch) (r : Region) :
    (∃ h, assess s b = .enrollAndPayUnderLocalRules r h) ↔ s = .crossRegional r := by
  cases s <;> simp [assess]

theorem local_branch_iff (s : Scope Region) (b : LocalBranch) (r : Region) :
    assess s b = .enrollAndPayUnderLocalRules r .localBranch ↔
      s = .crossRegional r ∧ b = .established := by
  cases s <;> cases b <;> simp [assess]

theorem host_as_agent_iff (s : Scope Region) (b : LocalBranch) (r : Region) :
    assess s b = .enrollAndPayUnderLocalRules r .hostForDispatchAgency ↔
      s = .crossRegional r ∧ b = .absent := by
  cases s <;> cases b <;> simp [assess]

theorem handler_pending_iff (s : Scope Region) (b : LocalBranch) (r : Region) :
    assess s b = .enrollAndPayUnderLocalRules r .pending ↔
      s = .crossRegional r ∧ b = .unknown := by
  cases s <;> cases b <;> simp [assess]

end CnLaw.Semantics.LaborDispatchInsurance
