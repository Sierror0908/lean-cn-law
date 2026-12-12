import Std

/-!
《工伤保险条例》第 17 条第 1、2 款与法释〔2014〕9 号第 7 条。
日期已由调用方按适用规则换成同一日坐标。区间采用左闭右开，端点表示日与日的
边界，不自行决定哪一个自然日算第一日、届满日是否顺延或耽误实际从何日起算。
结果为日数比较。若适用届满日顺延规则，须按实际届满日另行核定。
-/

namespace CnLaw.Semantics.WorkInjuryFilingPeriod

inductive EmployerExtension where
  | ordinary
  | approved (extraDays : Nat)
  | unresolved
  deriving Repr, DecidableEq

/-- 第 17 条第 1 款。仅经社会保险行政部门同意、且延长日数已核定的延长进入计算。 -/
def employerLimit : EmployerExtension → Option Nat
  | .ordinary => some 30
  | .approved days => some (30 + days)
  | .unresolved => none

def elapsedDays (start filed : Int) : Nat := (filed - start).toNat

/-- 单位期限不接收第 7 条扣除，也不代替主管部门作出延长决定。 -/
def assessEmployer (start filed : Int) (extension : EmployerExtension) : Option Bool :=
  if filed < start then none else (employerLimit extension).map (fun n => decide (elapsedDays start filed ≤ n))

inductive DirectApplicant where
  | worker
  | closeRelative
  | tradeUnion
  deriving Repr, DecidableEq

/-- 已核实的单位申请情况。未按规定申请包括未申请和未及时申请。 -/
inductive EmployerFiling where
  | timely
  | notTimely
  | unresolved
  deriving Repr, DecidableEq

/-- 第 7 条第 2 款的五项情形，另保留依法核实适用第 1 款的其他情形。
标签本身不证明因果关系或起止日期。 -/
inductive DelayGround where
  | forceMajeure
  | restrictedLiberty
  | employerCause
  | registrationDeficiency
  | laborRelationshipProceedings
  | otherConfirmed
  deriving Repr, DecidableEq

structure DelayPeriod where
  first : Int
  last : Int
  ground : DelayGround
  deriving Repr, DecidableEq

/-- 认定结果按申请主体传入。若有工会申请，本模型不从第 7 条直接推出工会可扣除。
空清单表示已核定没有可扣除日，而不是事实尚未查明。 -/
inductive DelayFinding (applicant : DirectApplicant) where
  | confirmed (periods : List DelayPeriod)
  | unresolved
  deriving Repr, DecidableEq

def covers (periods : List DelayPeriod) (day : Int) : Bool :=
  periods.any (fun p => decide (p.first ≤ day ∧ day < p.last))

/-- 在已过窗口内，每个日偏移至多出现一次，不按原因或期间逐项累加。 -/
def excludedOffsets (periods : List DelayPeriod) (start filed : Int) : List Nat :=
  (List.range (elapsedDays start filed)).filter (fun offset => covers periods (start + (offset : Int)))

def excludedDays (periods : List DelayPeriod) (start filed : Int) : Nat :=
  (excludedOffsets periods start filed).length

def countedDays (periods : List DelayPeriod) (start filed : Int) : Nat :=
  elapsedDays start filed - excludedDays periods start filed

inductive DirectResult where
  | unavailable
  | assessed (excluded counted : Nat) (timely : Bool)
  deriving Repr, DecidableEq

/-- 第 17 条第 2 款。oneYearDays 是依法核定的基准届满日相对同一 start 的日偏移，
不把 1 年写死为 365 日。输出仅核验申请途径及时限，不等于应当受理或认定工伤。 -/
def assessDirect (start filed : Int) (oneYearDays : Nat) (employer : EmployerFiling)
    {applicant : DirectApplicant} (delay : DelayFinding applicant) : Option DirectResult :=
  if filed < start ∨ oneYearDays = 0 then none
  else
    match employer, delay with
    | .timely, _ => some .unavailable
    | .notTimely, .confirmed periods =>
      if periods.all (fun p => decide (p.first ≤ p.last)) then
        some (.assessed (excludedDays periods start filed) (countedDays periods start filed)
          (decide (countedDays periods start filed ≤ oneYearDays)))
      else none
    | _, _ => none

theorem employer_none_iff (start filed : Int) (extension : EmployerExtension) :
    assessEmployer start filed extension = none ↔ filed < start ∨ extension = .unresolved := by
  cases extension <;> simp [assessEmployer, employerLimit]

theorem employer_ordinary_iff (start filed : Int) (h : start ≤ filed) :
    assessEmployer start filed .ordinary = some true ↔ elapsedDays start filed ≤ 30 := by
  simp [assessEmployer, employerLimit, Int.not_lt.mpr h]

theorem employer_approved_iff (start filed : Int) (extra : Nat) (h : start ≤ filed) :
    assessEmployer start filed (.approved extra) = some true ↔ elapsedDays start filed ≤ 30 + extra := by
  simp [assessEmployer, employerLimit, Int.not_lt.mpr h]

theorem employer_boundary (start : Int) (extra : Nat) :
    assessEmployer start (start + 30) .ordinary = some true ∧
    assessEmployer start (start + 31) .ordinary = some false ∧
    assessEmployer start (start + ((30 + extra : Nat) : Int)) (.approved extra) = some true ∧
    assessEmployer start (start + ((31 + extra : Nat) : Int)) (.approved extra) = some false := by
  simp only [assessEmployer, employerLimit, Option.map_some, elapsedDays]
  repeat' apply And.intro
  all_goals split <;> simp_all <;> omega

theorem excluded_offsets_exact (periods : List DelayPeriod) (start filed : Int) (d : Nat) :
    d ∈ excludedOffsets periods start filed ↔
      d < elapsedDays start filed ∧
        ∃ p ∈ periods, p.first ≤ start + (d : Int) ∧ start + (d : Int) < p.last := by
  simp [excludedOffsets, covers, List.any_eq_true]

theorem excluded_offsets_unique (periods : List DelayPeriod) (start filed : Int) :
    (excludedOffsets periods start filed).Nodup :=
  (List.filter_sublist ..).nodup List.nodup_range

theorem excluded_bounded (periods : List DelayPeriod) (start filed : Int) :
    excludedDays periods start filed ≤ elapsedDays start filed := by
  simpa [excludedDays, excludedOffsets] using
    (List.filter_sublist (p := fun d : Nat => covers periods (start + (d : Int)))
      (l := List.range (elapsedDays start filed))).length_le

theorem counted_plus_excluded (periods : List DelayPeriod) (start filed : Int) :
    countedDays periods start filed + excludedDays periods start filed = elapsedDays start filed :=
  Nat.sub_add_cancel (excluded_bounded periods start filed)

theorem excluded_congr (as bs : List DelayPeriod) (start filed : Int)
    (h : ∀ d ∈ List.range (elapsedDays start filed),
      covers as (start + (d : Int)) = covers bs (start + (d : Int))) :
    excludedDays as start filed = excludedDays bs start filed := by
  simpa only [excludedDays, excludedOffsets, ← List.countP_eq_length_filter] using
    List.countP_congr (fun d hd => by rw [h d hd])

theorem excluded_duplicate (periods : List DelayPeriod) (p : DelayPeriod) (hp : p ∈ periods)
    (start filed : Int) : excludedDays (p :: periods) start filed = excludedDays periods start filed := by
  apply excluded_congr
  intro d _
  simp only [covers, List.any_cons]
  by_cases h : p.first ≤ start + (d : Int) ∧ start + (d : Int) < p.last
  · have covered : (periods.any fun p =>
      decide (p.first ≤ start + (d : Int) ∧ start + (d : Int) < p.last)) = true :=
      List.any_eq_true.mpr ⟨p, hp, decide_eq_true h⟩
    simp only [decide_eq_true h, covered, Bool.true_or]
  · simp [h]

theorem excluded_reorder (as bs : List DelayPeriod) (h : as.Perm bs) (start filed : Int) :
    excludedDays as start filed = excludedDays bs start filed := by
  apply excluded_congr
  intro d _
  exact h.any_eq

theorem excluded_empty (periods : List DelayPeriod) (start filed : Int)
    (h : ∀ p ∈ periods, p.last ≤ start ∨ filed ≤ p.first ∨ p.last ≤ p.first) :
    excludedDays periods start filed = 0 := by
  have he : excludedOffsets periods start filed = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨hlt, p, hp, hfirst, hlast⟩ := (excluded_offsets_exact periods start filed d).mp hd
    simp only [elapsedDays] at hlt
    rcases h p hp with h | h | h <;> omega
  simp [excludedDays, he]

theorem excluded_next_day (periods : List DelayPeriod) (start filed : Int) (h : start ≤ filed) :
    excludedDays periods start (filed + 1) =
      excludedDays periods start filed + (if covers periods filed then 1 else 0) := by
  have hstep : elapsedDays start (filed + 1) = (elapsedDays start filed).succ := by
    simp only [elapsedDays]
    omega
  have hday : start + (elapsedDays start filed : Int) = filed := by
    simp only [elapsedDays]
    omega
  simp only [excludedDays, excludedOffsets, hstep, List.range_succ, List.filter_append,
    List.length_append, List.filter_cons, List.filter_nil, hday]
  split <;> rfl

theorem counted_next_day (periods : List DelayPeriod) (start filed : Int) (h : start ≤ filed) :
    countedDays periods start (filed + 1) =
      countedDays periods start filed + (if covers periods filed then 0 else 1) := by
  have h₀ := counted_plus_excluded periods start filed
  have h₁ := counted_plus_excluded periods start (filed + 1)
  rw [excluded_next_day periods start filed h] at h₁
  simp only [elapsedDays] at h₀ h₁
  split <;> simp_all <;> omega

theorem direct_none_iff (start filed : Int) (year : Nat) (employer : EmployerFiling)
    (applicant : DirectApplicant) (delay : DelayFinding applicant) :
    assessDirect start filed year employer delay = none ↔
      filed < start ∨ year = 0 ∨ employer = .unresolved ∨
      (employer = .notTimely ∧ match delay with
        | .unresolved => True
        | .confirmed periods => ∃ p ∈ periods, p.last < p.first) := by
  by_cases h : filed < start ∨ year = 0
  · rcases h with hp | hy
    · simp [assessDirect, hp]
    · simp [assessDirect, hy]
  · have hs : ¬ filed < start := fun hp => h (.inl hp)
    have hy : year ≠ 0 := fun hy => h (.inr hy)
    cases employer <;> cases delay <;>
      simp [assessDirect, hs, hy, List.all_eq_true, Int.not_le]

theorem direct_unavailable_iff (start filed : Int) (year : Nat)
    (employer : EmployerFiling) (applicant : DirectApplicant) (delay : DelayFinding applicant) :
    assessDirect start filed year employer delay = some .unavailable ↔
      start ≤ filed ∧ 0 < year ∧ employer = .timely := by
  cases employer <;> cases delay <;>
    simp [assessDirect, apply_ite, Int.not_lt, Nat.pos_iff_ne_zero]

theorem direct_assessed (start filed : Int) (year : Nat) (applicant : DirectApplicant)
    (periods : List DelayPeriod) (h : start ≤ filed) (hy : 0 < year)
    (valid : ∀ p ∈ periods, p.first ≤ p.last) :
    assessDirect start filed year .notTimely (DelayFinding.confirmed (applicant := applicant) periods) =
      some (.assessed (excludedDays periods start filed) (countedDays periods start filed)
        (decide (countedDays periods start filed ≤ year))) := by
  simpa [assessDirect, Int.not_lt.mpr h, Nat.ne_of_gt hy, List.all_eq_true] using valid

theorem direct_same_day (start : Int) (year : Nat) (applicant : DirectApplicant)
    (periods : List DelayPeriod) (hy : 0 < year) (valid : ∀ p ∈ periods, p.first ≤ p.last) :
    assessDirect start start year .notTimely (DelayFinding.confirmed (applicant := applicant) periods) =
      some (.assessed 0 0 true) := by
  rw [direct_assessed _ _ _ _ _ (Int.le_refl _) hy valid]
  simp [elapsedDays, excludedDays, excludedOffsets, countedDays]

theorem direct_boundary (start filed : Int) (year : Nat) (applicant : DirectApplicant)
    (periods : List DelayPeriod) (h : start ≤ filed) (hy : 0 < year)
    (valid : ∀ p ∈ periods, p.first ≤ p.last)
    (atLimit : countedDays periods start filed = year) (nextOpen : covers periods filed = false) :
    let n := excludedDays periods start filed
    let delay := DelayFinding.confirmed (applicant := applicant) periods
    assessDirect start filed year .notTimely delay = some (.assessed n year true) ∧
      assessDirect start (filed + 1) year .notTimely delay = some (.assessed n (year + 1) false) := by
  have hnext : start ≤ filed + 1 := by omega
  have hex : excludedDays periods start (filed + 1) = excludedDays periods start filed := by
    simp [excluded_next_day periods start filed h, nextOpen]
  have hc : countedDays periods start (filed + 1) = year + 1 := by
    simp [counted_next_day periods start filed h, nextOpen, atLimit]
  dsimp only
  simp [direct_assessed _ _ _ _ _ h hy valid, direct_assessed _ _ _ _ _ hnext hy valid,
    atLimit, hex, hc]

/-- Regression data: 10 + 10 − 5 = 15, with a pre-confirmed 366-day year. -/
def examplePeriods : List DelayPeriod :=
  [⟨10, 20, .forceMajeure⟩, ⟨15, 25, .laborRelationshipProceedings⟩]

theorem overlap_acceptance :
    let delay := DelayFinding.confirmed (applicant := .worker) examplePeriods
    assessDirect 0 381 366 .notTimely delay = some (.assessed 15 366 true) ∧
      assessDirect 0 382 366 .notTimely delay = some (.assessed 15 367 false) := by
  decide

end CnLaw.Semantics.WorkInjuryFilingPeriod
