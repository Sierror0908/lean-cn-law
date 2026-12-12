/-!
# Standard-hours overtime under Labor Law Art. 44 and MOHRSS Notice [2025] No. 2

The inputs describe employer-arranged work already classified under the standard
hours system. The model does not find the wage basis, classify the day, determine
whether a particular arrangement qualifies as compensatory rest, or decide
whether the employer could lawfully order the overtime.
-/

namespace CnLaw.Semantics.LaborOvertime

/-- Exact nonnegative quantity. Money inputs are integer fen and results may include a fraction of a fen. -/
structure Exact where
  num : Nat
  den : Nat
  den_pos : 0 < den

def annualRestDays : Nat := 104
def annualPaidHolidays : Nat := 13
def annualWorkingDays : Nat := 365 - annualRestDays - annualPaidHolidays
def monthlyWorkingDays : Exact := ⟨annualWorkingDays, 12, by decide⟩
def monthlyPaidDays : Exact := ⟨365 - annualRestDays, 12, by decide⟩
def standardDailyHours : Nat := 8
def monthlyPaidHours : Nat := 174
def overtimeDenominator : Nat := monthlyPaidHours * 60 * 2

/-- Notice Part I uses the exact average 248/12, printed as 20.67.
Part II uses 261/12 = 87/4 = 21.75, equivalent to exactly 174 paid hours. -/
theorem notice_divisors :
    monthlyWorkingDays.num = 248 ∧
    monthlyWorkingDays.den = 12 ∧
    monthlyPaidDays.num * 4 = 87 * monthlyPaidDays.den ∧
    monthlyWorkingDays.num * monthlyPaidDays.den < monthlyPaidDays.num * monthlyWorkingDays.den ∧
    monthlyPaidDays.num * standardDailyHours = monthlyPaidHours * monthlyPaidDays.den ∧
    overtimeDenominator = 20880 := by decide

/-- Part II conversion before any rounding. A confirmed positive basis is required by the evaluator. -/
def hourlyBaseFen (monthlyBaseFen : Nat) : Exact :=
  ⟨monthlyBaseFen, monthlyPaidHours, by decide⟩

inductive DayKind where
  | extendedWorkday
  | restDay
  | statutoryHoliday
  deriving DecidableEq

/-- A mere promise or an unsettled factual assessment is not qualifying compensatory rest. -/
inductive CompRest where
  | qualifying
  | cannotArrange
  | undetermined
  deriving DecidableEq

/-- Twice the minimum overtime multiplier. Zero is specific to Art. 44(2), not ordinary wages. -/
def rateTwice : DayKind → CompRest → Option Nat
  | .extendedWorkday, _ => some 3
  | .restDay, .qualifying => some 0
  | .restDay, .cannotArrange => some 4
  | .restDay, .undetermined => none
  | .statutoryHoliday, _ => some 6

private def atRate (base minutes rate2 : Nat) : Exact :=
  ⟨(hourlyBaseFen base).num * minutes * rate2,
    overtimeDenominator, by decide⟩

/-- Art. 44 overtime component only, for one classified interval measured in whole minutes.
Zero overtime gives zero with a positive basis. A zero basis is rejected, and positive rest-day
work with an undetermined compensatory-rest status stays undetermined. -/
def minimumFen (base minutes : Nat) (kind : DayKind) (rest : CompRest) : Option Exact :=
  if base = 0 then none
  else if minutes = 0 then some (atRate base 0 0)
  else (rateTwice kind rest).map (atRate base minutes)

theorem unavailable_iff (base minutes : Nat) (kind : DayKind) (rest : CompRest) :
    minimumFen base minutes kind rest = none ↔
      base = 0 ∨ (0 < minutes ∧ kind = .restDay ∧ rest = .undetermined) := by
  by_cases hb : base = 0
  · simp [minimumFen, hb]
  by_cases hm : minutes = 0
  · simp [minimumFen, hb, hm]
  have hp : 0 < minutes := Nat.pos_of_ne_zero hm
  cases kind <;> cases rest <;> simp [minimumFen, rateTwice, hb, hm, hp]

theorem minimum_extended (base minutes : Nat) (rest : CompRest) (hb : 0 < base) :
    minimumFen base minutes .extendedWorkday rest =
      some ⟨base * minutes * 3, overtimeDenominator, by decide⟩ := by
  by_cases hm : minutes = 0 <;>
    simp [minimumFen, atRate, hourlyBaseFen, rateTwice, monthlyPaidHours, Nat.ne_of_gt hb, hm]

theorem minimum_rest_without_comp (base minutes : Nat) (hb : 0 < base) :
    minimumFen base minutes .restDay .cannotArrange =
      some ⟨base * minutes * 4, overtimeDenominator, by decide⟩ := by
  by_cases hm : minutes = 0 <;>
    simp [minimumFen, atRate, hourlyBaseFen, rateTwice, monthlyPaidHours, Nat.ne_of_gt hb, hm]

theorem minimum_holiday (base minutes : Nat) (rest : CompRest) (hb : 0 < base) :
    minimumFen base minutes .statutoryHoliday rest =
      some ⟨base * minutes * 6, overtimeDenominator, by decide⟩ := by
  by_cases hm : minutes = 0 <;>
    simp [minimumFen, atRate, hourlyBaseFen, rateTwice, monthlyPaidHours, Nat.ne_of_gt hb, hm]

/-- Under a positive basis, the only nonempty overtime interval whose minimum becomes zero
is a rest-day interval with qualifying compensatory rest. -/
theorem minimum_zero_iff (base minutes : Nat) (kind : DayKind) (rest : CompRest) (hb : 0 < base) :
    (minimumFen base minutes kind rest).map Exact.num = some 0 ↔
      minutes = 0 ∨ (kind = .restDay ∧ rest = .qualifying) := by
  by_cases hm : minutes = 0
  · simp [minimumFen, atRate, hourlyBaseFen, Nat.ne_of_gt hb, hm]
  cases kind <;> cases rest <;>
    simp [minimumFen, atRate, hourlyBaseFen, rateTwice, Nat.mul_eq_zero, Nat.ne_of_gt hb, hm]

/-- Minimums in the two unconditional payment branches do not change with rest status. -/
theorem comp_irrelevant_outside_rest_day (base minutes : Nat) (kind : DayKind)
    (a b : CompRest) (h : kind ≠ .restDay) :
    minimumFen base minutes kind a = minimumFen base minutes kind b := by
  cases kind <;> simp_all [minimumFen, rateTwice]

/-- Each positive overtime interval in either unconditional branch still has a positive minimum
even with qualifying rest, as does a rest-day interval for which rest cannot be arranged. -/
theorem payable_positive (base minutes : Nat) (kind : DayKind) (rest : CompRest)
    (hb : 0 < base) (hm : 0 < minutes)
    (h : kind ≠ .restDay ∨ rest = .cannotArrange) :
    ∃ pay, minimumFen base minutes kind rest = some pay ∧ 0 < pay.num := by
  have pos := Nat.mul_pos hb hm
  cases kind with
  | extendedWorkday =>
    exact ⟨_, minimum_extended base minutes rest hb, Nat.mul_pos pos (by decide)⟩
  | restDay =>
    have hr : rest = .cannotArrange := h.resolve_left (by simp)
    subst rest
    exact ⟨_, minimum_rest_without_comp base minutes hb, Nat.mul_pos pos (by decide)⟩
  | statutoryHoliday =>
    exact ⟨_, minimum_holiday base minutes rest hb, Nat.mul_pos pos (by decide)⟩

/-- Cross multiplication checks an exact amount in fen without truncating fractions. -/
def Exact.exactFen (amount : Exact) (fen : Nat) : Bool := amount.num == fen * amount.den

theorem acceptance :
    (hourlyBaseFen 1740000).exactFen 10000 = true ∧
    (minimumFen 1740000 120 .extendedWorkday .qualifying).map (·.exactFen 30000) = some true ∧
    (minimumFen 1740000 120 .restDay .cannotArrange).map (·.exactFen 40000) = some true ∧
    (minimumFen 1740000 120 .restDay .qualifying).map (·.exactFen 0) = some true ∧
    (minimumFen 1740000 120 .statutoryHoliday .qualifying).map (·.exactFen 60000) = some true := by
  decide

end CnLaw.Semantics.LaborOvertime
