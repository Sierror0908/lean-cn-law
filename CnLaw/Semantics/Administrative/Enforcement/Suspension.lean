import Init

/-!
《中华人民共和国行政强制法》第39、40条（2011年6月30日通过，2012年1月1日起施行）。
全国库 CnLawNational.S.Administrative.S057.s_39 / s_40，官方原文见
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html
只处理同一行政机关执行程序。输入为已认定事实，输出为依法应转入的状态。
-/

namespace CnLaw.Semantics.EnforcementSuspension

/-- 第39条。确无能力也构成当前无能力，反向不推定。 -/
inductive Ability where
  | able | difficulty | temporarilyUnable | confirmedUnable
  deriving DecidableEq, Repr

structure Grounds where
  ability : Ability
  thirdPartyClaimsTarget : Bool
  wellFounded : Bool
  irreparableLossRisk : Bool
  publicInterestUnharmedByStay : Bool
  agencyRequiresStay : Bool
  noObviousSocialHarm : Bool
  deriving Repr

def stay (g : Grounds) : Bool :=
  g.ability != .able || (g.thirdPartyClaimsTarget && g.wellFounded) ||
  (g.irreparableLossRisk && g.publicInterestUnharmedByStay) || g.agencyRequiresStay

/-- 第40条第1、2项。财产分别指可供执行的遗产、可供执行的组织财产。 -/
inductive Party where
  | continuing
  | citizenDied (noEstate noSuccessor : Bool)
  | organizationEnded (noProperty noSuccessor : Bool)
  deriving Repr

def exhausted : Party → Bool
  | .continuing => false
  | .citizenDied a b | .organizationEnded a b => a && b

structure Review where
  grounds : Grounds
  party : Party
  targetPerished : Bool
  underlyingDecisionRevoked : Bool
  agencyRequiresEnd : Bool
  /-- 本次连续中止自上次审查以来新增的已满月数，由外部按同一起点核定。 -/
  addedMonths : Nat
  deriving Repr

def terminate (r : Review) : Bool :=
  exhausted r.party || r.targetPerished || r.underlyingDecisionRevoked || r.agencyRequiresEnd

inductive State where
  | active
  | suspended (months : Nat)
  | noFurtherExecution
  | terminated
  deriving DecidableEq, Repr

/-- 第39条第2款，按连续中止已满的日历月计。 -/
def cease (g : Grounds) (months : Nat) : Bool :=
  g.noObviousSocialHarm && g.ability == .confirmedUnable && decide (3 * 12 ≤ months)

def step (s : State) (r : Review) : State :=
  match s with
  | .terminated | .noFurtherExecution => s
  | .active =>
    if terminate r then .terminated
    else if stay r.grounds then .suspended 0 else .active
  | .suspended n =>
    let m := n + r.addedMonths
    if terminate r then .terminated
    else if cease r.grounds m then .noFurtherExecution
    else if stay r.grounds then .suspended m else .active

theorem stay_iff (g : Grounds) :
    stay g = true ↔ g.ability ≠ .able ∨
      (g.thirdPartyClaimsTarget = true ∧ g.wellFounded = true) ∨
      (g.irreparableLossRisk = true ∧ g.publicInterestUnharmedByStay = true) ∨
      g.agencyRequiresStay = true := by
  simp [stay, or_assoc]

theorem party_conditions (a b : Bool) :
    (exhausted (.citizenDied a b) = true ↔ a = true ∧ b = true) ∧
    (exhausted (.organizationEnded a b) = true ↔ a = true ∧ b = true) := by
  simp [exhausted]

theorem terminate_iff (r : Review) :
    terminate r = true ↔ exhausted r.party = true ∨ r.targetPerished = true ∨
      r.underlyingDecisionRevoked = true ∨ r.agencyRequiresEnd = true := by
  simp [terminate, or_assoc]

theorem start_iff (r : Review) (n : Nat) :
    step .active r = .suspended n ↔ terminate r = false ∧ stay r.grounds = true ∧ n = 0 := by
  cases ht : terminate r <;> cases hs : stay r.grounds <;> simp [step, ht, hs, eq_comm]

theorem cease_iff (r : Review) (n : Nat) :
    step (.suspended n) r = .noFurtherExecution ↔ terminate r = false ∧
      r.grounds.noObviousSocialHarm = true ∧ r.grounds.ability = .confirmedUnable ∧
      36 ≤ n + r.addedMonths := by
  cases ht : terminate r <;> cases hs : stay r.grounds <;>
    simp [step, ht, hs, cease, and_assoc]

theorem time_alone_insufficient (r : Review) (n : Nat)
    (h : r.grounds.noObviousSocialHarm = false ∨ r.grounds.ability ≠ .confirmedUnable) :
    step (.suspended n) r ≠ .noFurtherExecution := by
  intro he
  obtain ⟨_, hh, ha, _⟩ := (cease_iff r n).mp he
  rcases h with h | h
  · simp [hh] at h
  · exact h ha

theorem resume_iff (r : Review) (n : Nat) :
    step (.suspended n) r = .active ↔ terminate r = false ∧ stay r.grounds = false := by
  cases ht : terminate r <;> cases hs : stay r.grounds <;> simp [step, ht, hs]
  simp [stay] at hs
  simp [cease, hs.1.1.1]
  split <;> simp

theorem remain_iff (r : Review) (n m : Nat) :
    step (.suspended n) r = .suspended m ↔ terminate r = false ∧
      cease r.grounds (n + r.addedMonths) = false ∧ stay r.grounds = true ∧
      m = n + r.addedMonths := by
  cases ht : terminate r <;> cases hc : cease r.grounds (n + r.addedMonths) <;>
    cases hs : stay r.grounds <;> simp [step, ht, hc, hs, eq_comm]

theorem three_year_boundary (r : Review) (n : Nat) (ht : terminate r = false)
    (ha : r.grounds.ability = .confirmedUnable) (hh : r.grounds.noObviousSocialHarm = true) :
    step (.suspended n) r = if n + r.addedMonths < 36 then
      .suspended (n + r.addedMonths) else .noFurtherExecution := by
  split
  · apply (remain_iff ..).mpr
    simp [ht, cease, ha, hh, stay]
    omega
  · exact (cease_iff ..).mpr ⟨ht, hh, ha, by omega⟩

theorem restart_clock (n : Nat) (r next : Review) (hr : step (.suspended n) r = .active)
    (ht : terminate next = false) (hs : stay next.grounds = true) :
    step (step (.suspended n) r) next = .suspended 0 := by
  rw [hr]
  exact (start_iff ..).mpr ⟨ht, hs, rfl⟩

theorem termination_final (r : Review) (ht : terminate r = true) (n : Nat) (later : List Review) :
    later.foldl step (step .active r) = .terminated ∧
    later.foldl step (step (.suspended n) r) = .terminated := by
  have fixed : later.foldl step .terminated = .terminated := by
    induction later with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp [step, ht, fixed]

/-- 无其他障碍时，按月复查同一程序。 -/
private def review (a : Ability) (months : Nat) : Review :=
  ⟨⟨a, false, false, false, false, false, true⟩, .continuing, false, false, false, months⟩

example :
    let start := step .active (review .temporarilyUnable 0)
    let at35 := step start (review .confirmedUnable 35)
    at35 = .suspended 35 ∧
    step at35 (review .confirmedUnable 1) = .noFurtherExecution ∧
    step start (review .able 35) = .active ∧
    step start (review .temporarilyUnable 36) = .suspended 36 := by decide

end CnLaw.Semantics.EnforcementSuspension
