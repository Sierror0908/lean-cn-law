import CnLaw.Kernel.Organization

/-!
《中华人民共和国行政强制法》（2011-06-30 通过，2012-01-01 施行）第十九、二十条。
对应 CnLawNational.N.Administrative.S057.i_33 至 i_35。
仅核验第十九条紧急当场实施路径下的记录。时间为自实施起的整数秒。
-/
namespace CnLaw.Semantics.EmergencyCoercion

open CnLaw.Organization
open FactStatus (established negated undetermined)

/-- 同一组向负责人报告、补办批准手续的记录。none 表示确认未办，不表示材料待查。 -/
structure Filing where
  report : Option Nat
  paperwork : Option Nat

/-- 第十九条的时间项，补办手续不等于负责人作出肯定结论。 -/
def withinDay : Filing → Bool
  | ⟨some r, some p⟩ => decide (max r p ≤ 24 * 3600)
  | _ => false

theorem deadline_iff (f : Filing) :
    withinDay f = true ↔ ∃ r p, f.report = some r ∧ f.paperwork = some p ∧
      r ≤ 86400 ∧ p ≤ 86400 := by
  obtain ⟨_ | r, _ | p⟩ := f <;> simp [withinDay, Nat.max_le]

/-- 第十九条后句及第二十条第二款各自触发时，核对当时是否立即解除。 -/
def release (trigger : Bool) (immediate : FactStatus) : FactStatus :=
  if trigger then immediate else .established

structure Emergency where
  filing : Filing
  rejected : Bool
  releasedOnRejection : FactStatus

def general (e : Emergency) : FactStatus :=
  (FactStatus.ofBool (withinDay e.filing)).and (release e.rejected e.releasedOnRejection)

theorem rejection_requires_release (f : Filing) (s : FactStatus) :
    general ⟨f, true, s⟩ = established ↔ withinDay f = true ∧ s = established := by
  simp only [general, FactStatus.and_eq_established_iff, release, ite_true]
  cases withinDay f <;> simp [FactStatus.ofBool]

/-- 每条途径独立核验告知家属的内容，不能拼接两次残缺告知。 -/
structure Notice where
  agency : Bool
  place : Bool
  duration : Bool

def complete (n : Notice) : Bool := n.agency && n.place && n.duration

structure Liberty where
  onSite : Notice
  afterMeasure : Notice
  notifiedImmediately : FactStatus
  returned : Nat
  /-- 两项办理是否均无不当拖延，由个案认定。 -/
  prompt : FactStatus
  article18AsApplicable : FactStatus
  otherLegalProcedures : FactStatus
  elapsed : Nat
  statutoryLimit : Nat
  purposeMet : Bool
  conditionsGone : Bool
  releasedOnTrigger : FactStatus

def family (l : Liberty) : FactStatus :=
  if complete l.onSite then .established
  else if complete l.afterMeasure then l.notifiedImmediately else .negated

theorem family_iff (l : Liberty) :
    family l = established ↔ complete l.onSite = true ∨
      (complete l.afterMeasure = true ∧ l.notifiedImmediately = established) := by
  unfold family
  split <;> simp_all
  split <;> simp_all

/-- 第二十条第一款第二项。仅就所给的一组办理记录判断，返机关前的记录不能
充当返机关后的记录。相同秒数允许先返机关随即办理。 -/
def onReturn (f : Filing) (l : Liberty) : FactStatus :=
  match f with
  | ⟨some r, some p⟩ => if l.returned ≤ min r p then l.prompt else .negated
  | _ => .negated

theorem return_iff (f : Filing) (l : Liberty) :
    onReturn f l = established ↔ ∃ r p, f.report = some r ∧ f.paperwork = some p ∧
      l.returned ≤ r ∧ l.returned ≤ p ∧ l.prompt = established := by
  obtain ⟨_ | r, _ | p⟩ := f <;> simp [onReturn, Nat.le_min]
  split <;> simp_all <;> omega

def additional (f : Filing) (l : Liberty) : FactStatus :=
  FactStatus.all [onReturn f l, family l, l.article18AsApplicable, l.otherLegalProcedures,
    FactStatus.ofBool (decide (l.elapsed ≤ l.statutoryLimit)),
    release (l.purposeMet || l.conditionsGone) l.releasedOnTrigger]

theorem additional_iff (f : Filing) (l : Liberty) :
    additional f l = established ↔ onReturn f l = established ∧ family l = established ∧
      l.article18AsApplicable = established ∧ l.otherLegalProcedures = established ∧
      l.elapsed ≤ l.statutoryLimit ∧
      (l.purposeMet = true ∨ l.conditionsGone = true → l.releasedOnTrigger = established) := by
  simp [additional, FactStatus.all, FactStatus.and_eq_established_iff, release,
    FactStatus.ofBool]
  split <;> simp_all

/-- none 为已确认不限制人身自由。适用前提包括第三条例外排除、权限、紧急性、
当场必要性及实际当场实施。前提未成立或待核时，本路径不作合规判断。 -/
def check (applicable : FactStatus) (e : Emergency) (liberty : Option Liberty) : FactStatus :=
  match applicable, liberty with
  | .established, none => general e
  | .established, some l => (general e).and (additional e.filing l)
  | _, _ => .undetermined

theorem outside (s : FactStatus) (h : s ≠ established) (e : Emergency) (l : Option Liberty) :
    check s e l = undetermined := by
  cases s <;> simp_all [check]

theorem ordinary (e : Emergency) : check established e none = general e := rfl

theorem liberty_iff (e : Emergency) (l : Liberty) :
    check established e (some l) = established ↔
      general e = established ∧ additional e.filing l = established :=
  FactStatus.and_eq_established_iff _ _

/-- 对任意两项办理时点，若返机关后存在已认定的不当拖延，即使第十九条通过，
限制自由路径仍不通过。其余附加程序取任意值。 -/
theorem delay_separates (l : Liberty) (r p : Nat)
    (afterReport : l.returned < r) (afterPaperwork : l.returned < p)
    (hr : r ≤ 86400) (hp : p ≤ 86400) (delay : l.prompt = negated) :
    let e : Emergency := ⟨⟨some r, some p⟩, false, undetermined⟩
    check established e none = established ∧ check established e (some l) = negated := by
  simp [check, general, withinDay, Nat.max_le, hr, hp, release, additional,
    onReturn, Nat.le_min, Nat.le_of_lt afterReport, Nat.le_of_lt afterPaperwork, delay,
    FactStatus.ofBool, FactStatus.all, FactStatus.and]

/-- 反向边界。若同组手续满足两项时间要求，则返机关不可能晚于第24小时。 -/
theorem return_bound (f : Filing) (l : Liberty) (day : withinDay f = true)
    (back : onReturn f l = established) : l.returned ≤ 86400 := by
  obtain ⟨r, p, a, _, b, _⟩ := (deadline_iff f).mp day
  obtain ⟨s, t, c, _, d, _⟩ := (return_iff f l).mp back
  have : r = s := Option.some.inj (a.symm.trans c)
  omega

/-- 对任意返机关时刻，存在兼顾两项时间要求的同组记录的充要条件。 -/
theorem filing_exists_iff (l : Liberty) :
    (∃ f, withinDay f = true ∧ onReturn f l = established) ↔
      l.returned ≤ 86400 ∧ l.prompt = established := by
  constructor
  · rintro ⟨f, day, back⟩
    refine ⟨return_bound f l day back, ?_⟩
    obtain ⟨_, _, _, _, _, _, h⟩ := (return_iff f l).mp back
    exact h
  · rintro ⟨bound, prompt⟩
    exact ⟨⟨some l.returned, some l.returned⟩, by simp [withinDay, bound],
      by simp [onReturn, prompt]⟩

private def sample : Liberty :=
  ⟨⟨true, true, true⟩, ⟨false, false, false⟩, undetermined, 2 * 3600, negated,
    established, established, 8 * 3600, 12 * 3600, false, false, undetermined⟩

example : let e : Emergency := ⟨⟨some 28800, some 28800⟩, false, undetermined⟩
    general e = established ∧ check established e (some sample) = negated := by decide

example : let e : Emergency := ⟨⟨some 7200, some 7200⟩, false, undetermined⟩
    check established e (some { sample with prompt := established }) = established := by decide

end CnLaw.Semantics.EmergencyCoercion
