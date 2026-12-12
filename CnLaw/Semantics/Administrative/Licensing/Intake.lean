import Init

/-!
《行政许可法》（2019 年修正）第 32、82 条，全国库 Administrative.S043。
只核验申请处理。收件、首次告知、交齐补正材料与观察时点均用外部核定的
工作日序号，收件日与其后第五个工作日的序号之差为 5。同日内事件顺序已核实。
-/

namespace CnLaw.Semantics.LicenseIntake

/-- 限材料不齐全或不符合法定形式。partialNotice 表示首次未告全。
full 的 none 表示确认尚未按要求交齐，无法核实事实另用 unknown。 -/
inductive Notice where
  | unknown
  | absent
  | partialNotice (day : Nat)
  | full (day : Nat) (suppliedOn : Option Nat)
  deriving DecidableEq, Repr

inductive Step where
  | notifyOnce
  | awaitSupplement
  | mustAccept
  | acceptedSince (receipt : Nat)
  | defectiveNotice
  | checkFacts
  | invalidDates
  deriving DecidableEq, Repr

/-- 先核对事件先后。未知或确认没有告知均无告知日期可检查。 -/
def ordered (r t : Nat) : Notice → Bool
  | .absent | .unknown => decide (r ≤ t)
  | .partialNotice d | .full d none => decide (r ≤ d ∧ d ≤ t)
  | .full d (some s) => decide (r ≤ d ∧ d ≤ s ∧ s ≤ t)

/-- 已确认首次告知日，或确认一直没有告知，才可证明期限内未告知。 -/
def missed (r t : Nat) (n : Notice) : Bool :=
  ordered r t n && match n with
    | .unknown => false
    | .absent => decide (r + 5 < t)
    | .partialNotice d | .full d _ => decide (r + 5 < d)

/-- r 为收件日，t 为观察日。第 5 个工作日按仍在告知期间内的时点处理。 -/
def correction (r t : Nat) (n : Notice) : Step :=
  if !ordered r t n then .invalidDates
  else if missed r t n then .acceptedSince r
  else match n with
    | .unknown => .checkFacts
    | .absent => .notifyOnce
    | .partialNotice _ => .defectiveNotice
    | .full _ none => .awaitSupplement
    | .full _ (some _) => .mustAccept

/-- 有权机关收件，已处理可能的当场更正后，材料齐全且符合法定形式，或仍需申请人补正。 -/
inductive Papers where
  | ready
  | deficient (receipt today : Nat) (notice : Notice)

inductive Application where
  | noLicenseNeeded
  | outsideAuthority
  | withinAuthority (hasCorrectableError : Bool) (papers : Papers)

inductive Response where
  | immediatelyInformNoAcceptance
  | immediatelyRefuseAndRefer
  | process (mustAllowOnSiteCorrection : Bool) (nextStep : Step)
  deriving DecidableEq, Repr

/-- 第 32 条第 1 款第（三）项的当场更正机会与后续补正处理可以并存。 -/
def handle : Application → Response
  | .noLicenseNeeded => .immediatelyInformNoAcceptance
  | .outsideAuthority => .immediatelyRefuseAndRefer
  | .withinAuthority e .ready => .process e .mustAccept
  | .withinAuthority e (.deficient r t n) => .process e (correction r t n)

theorem initial_routes (a : Application) :
    (handle a = .immediatelyInformNoAcceptance ↔ a = .noLicenseNeeded) ∧
    (handle a = .immediatelyRefuseAndRefer ↔ a = .outsideAuthority) := by
  cases a with
  | withinAuthority e p => cases p <;> simp [handle]
  | _ => simp [handle]

theorem on_site_and_next (p : Papers) :
    ∃ s, handle (.withinAuthority true p) = .process true s ∧
         handle (.withinAuthority false p) = .process false s := by
  cases p <;> simp [handle]

theorem ready_acceptance (e : Bool) :
    handle (.withinAuthority e .ready) = .process e .mustAccept := rfl

theorem invalid_iff (r t : Nat) (n : Notice) :
    correction r t n = .invalidDates ↔ ordered r t n = false := by
  cases n <;> simp [correction] <;> grind

theorem submission_order (r t d s : Nat) :
    correction r t (.full d (some s)) = .invalidDates ↔
    d < r ∨ s < d ∨ t < s := by
  rw [invalid_iff]
  simp [ordered]
  omega

theorem acceptance_origin (r t start : Nat) (n : Notice) :
    correction r t n = .acceptedSince start ↔
      missed r t n ∧ start = r := by
  cases n <;> simp [correction, missed] <;> grind

theorem silence_iff (r t : Nat) :
    correction r t .absent = .acceptedSince r ↔ r + 5 < t := by
  simp [acceptance_origin, ordered, missed]
  omega

theorem notice_due_iff (r t : Nat) :
    correction r t .absent = .notifyOnce ↔ r ≤ t ∧ t ≤ r + 5 := by
  simp [correction, ordered, missed]
  grind

theorem uncertain (r t : Nat) (h : r ≤ t) :
    correction r t .unknown = .checkFacts := by
  simp [correction, ordered, missed, h]

theorem incomplete_effect_unresolved (r t d : Nat) :
    correction r t (.partialNotice d) = .defectiveNotice ↔
      r ≤ d ∧ d ≤ t ∧ d ≤ r + 5 := by
  simp [correction, ordered, missed]
  grind

theorem awaiting_iff (r t d : Nat) :
    correction r t (.full d none) = .awaitSupplement ↔
      r ≤ d ∧ d ≤ t ∧ d ≤ r + 5 := by
  simp [correction, ordered, missed]
  grind

theorem supplied_iff (r t d s : Nat) :
    correction r t (.full d (some s)) = .mustAccept ↔
      r ≤ d ∧ d ≤ s ∧ s ≤ t ∧ d ≤ r + 5 := by
  simp [correction, ordered, missed]
  grind

theorem late_notice_preserves_origin (r t d : Nat) (s : Option Nat)
    (ok : ordered r t (.full d s)) (late : r + 5 < d) :
    correction r t (.full d s) = .acceptedSince r := by
  simp [acceptance_origin, missed, ok, late]

theorem fifth_and_sixth (r : Nat) :
    correction r r (.full r none) = .awaitSupplement ∧
    correction r (r + 5) (.full (r + 5) none) = .awaitSupplement ∧
    correction r (r + 5) .absent = .notifyOnce ∧
    correction r (r + 6) .absent = .acceptedSince r := by
  simp only [awaiting_iff, notice_due_iff, silence_iff]
  omega

def demoOutput : IO Unit := do
  let fifth := correction 10 15 (.full 15 none)
  let sixth := correction 10 16 .absent
  IO.println s!"行政许可缺件，工作日序号 10 收件，第 5 个工作日一次告全、另案第 6 个工作日仍未告知：{repr fifth} / {repr sixth}"

end CnLaw.Semantics.LicenseIntake
