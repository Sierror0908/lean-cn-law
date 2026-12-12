import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-! 《中华人民共和国企业破产法》（2007年6月1日起施行）第59条、第61条第1款第7项、
第97至99条。限已依法申报、已确定且按债权人合并的完整清册，一人一行。
secured 仅指对债务人特定财产全额担保且未放弃优先受偿权，其余均无财产担保。
出席含有效代理。缺席者及无票者的意向不计。 -/
namespace CnLaw.Semantics.Bankruptcy.Compromise

abbrev Claim := { v : Voter // 0 < v.claimFen }

/-- 保留缺席者以计算无财产担保债权总额。 -/
def eligible (xs : List Claim) : List Voter :=
  (xs.map Subtype.val).filter fun v => !v.secured

/-- 仅复用第84条分组表决的同一算式，资格和分母由本事项决定。 -/
def passes (xs : List Claim) : Bool := art84GroupPasses (eligible xs)

theorem total_eq_unsecured (xs : List Claim) :
    amountWhere (fun _ => true) (eligible xs) = unsecuredTotalFen (xs.map Subtype.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold eligible unsecuredTotalFen at *
    cases h : x.val.secured <;> simp [h, amountWhere] <;> exact ih

theorem passes_iff (xs : List Claim) :
    passes xs = true ↔
      countWhere Voter.attends (eligible xs) < 2 * countWhere presentYes (eligible xs) ∧
      2 * unsecuredTotalFen (xs.map Subtype.val) ≤ 3 * amountWhere presentYes (eligible xs) := by
  simp [passes, art84GroupPasses, total_eq_unsecured]

theorem half_fails (xs : List Claim)
    (h : 2 * countWhere presentYes (eligible xs) = countWhere Voter.attends (eligible xs)) :
    passes xs = false := by
  simp [← Bool.not_eq_true, passes_iff, h]

theorem two_thirds_iff_majority (xs : List Claim)
    (h : 3 * amountWhere presentYes (eligible xs) = 2 * unsecuredTotalFen (xs.map Subtype.val)) :
    passes xs = true ↔
      countWhere Voter.attends (eligible xs) < 2 * countWhere presentYes (eligible xs) := by
  simp [passes_iff, h]

/-- 即使所有出席者一致赞成，出席金额不足也无法通过。 -/
theorem insufficient_attendance (xs : List Claim)
    (h : 3 * amountWhere Voter.attends (eligible xs) <
      2 * unsecuredTotalFen (xs.map Subtype.val)) : passes xs = false := by
  apply art84_fails_when_attendance_below_two_thirds
  rwa [total_eq_unsecured]

theorem secured_insert (before after : List Claim) (x : Claim) (h : x.val.secured = true) :
    passes (before ++ x :: after) = passes (before ++ after) := by
  simp [passes, eligible, h]

inductive Review where
  | pending | recognized | refused
  deriving DecidableEq, Repr

inductive Outcome where
  | awaitingReview
  | terminateAndAnnounce
  | terminateAndDeclareBankruptcy
  deriving DecidableEq, Repr

/-- 对已经表决的草案，只有通过后才读取法院审查状态。输出法定程序后果。 -/
def outcome (xs : List Claim) (court : Review) : Outcome :=
  if passes xs then
    match court with
    | .pending => .awaitingReview
    | .recognized => .terminateAndAnnounce
    | .refused => .terminateAndDeclareBankruptcy
  else .terminateAndDeclareBankruptcy

theorem recognition_iff (xs : List Claim) (court : Review) :
    outcome xs court = .terminateAndAnnounce ↔ passes xs = true ∧ court = .recognized := by
  cases court <;> cases h : passes xs <;> simp [outcome, h]

theorem bankruptcy_iff (xs : List Claim) (court : Review) :
    outcome xs court = .terminateAndDeclareBankruptcy ↔
      passes xs = false ∨ (passes xs = true ∧ court = .refused) := by
  cases court <;> cases h : passes xs <;> simp [outcome, h]

theorem passage_alone (xs : List Claim) (h : passes xs = true) :
    outcome xs .pending = .awaitingReview ∧
    outcome xs .refused = .terminateAndDeclareBankruptcy := by
  simp [outcome, h]

/-- 三名有票者各20万元，另有一名保留优先权者出席并反对。 -/
def boundary : List Claim :=
  [⟨⟨20_000_000, false, true, true⟩, by decide⟩,
   ⟨⟨20_000_000, false, true, true⟩, by decide⟩,
   ⟨⟨20_000_000, false, true, false⟩, by decide⟩,
   ⟨⟨80_000_000, true, true, false⟩, by decide⟩]

theorem boundary_result :
    passes boundary = true ∧ outcome boundary .refused = .terminateAndDeclareBankruptcy ∧
    outcome boundary .recognized = .terminateAndAnnounce := by decide

theorem absent_fen_tips_vote :
    passes (⟨⟨1, false, false, true⟩, by decide⟩ :: boundary) = false := by decide

end CnLaw.Semantics.Bankruptcy.Compromise
