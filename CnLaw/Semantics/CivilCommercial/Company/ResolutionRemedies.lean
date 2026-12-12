import Init

/-!
《公司法》（2023 年修订，2024-07-01 施行）第 25–28 条。
限须召开会议并表决的股东会，股东资格及各项适用门槛在外部审查。
分列瑕疵事由、请求期限和已作裁判的效果，不推断裁判的先后顺序。
-/
namespace CnLaw.Semantics.CompanyLaw.ResolutionRemedies

/-- 第 27 条。两项达标判断各自包括本法、章程适用的人数和表决权数要求。 -/
structure Formation where
  met : Bool
  voted : Bool
  attendanceMet : Bool
  approvalMet : Bool

def unformed (f : Formation) : Bool :=
  !(f.met && f.voted && f.attendanceMet && f.approvalMet)

theorem unformed_iff (f : Formation) :
    unformed f = true ↔ f.met = false ∨ f.voted = false ∨
      f.attendanceMet = false ∨ f.approvalMet = false := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 内容违法限法律、行政法规。程序违反涵盖召集程序或表决方式违反法律、
行政法规或章程。“轻微”指全部程序瑕疵仅属轻微。 -/
structure Defects where
  unlawfulContent : Bool
  offCharterContent : Bool
  proceduralBreach : Bool
  minorOnly : Bool
  substantialEffect : Bool

def annulmentGround (d : Defects) : Bool :=
  d.offCharterContent || (d.proceduralBreach && (!d.minorOnly || d.substantialEffect))

/-- 三个独立检索项。并列命中时交由人工处理，不把撤销事由当作已撤销。 -/
structure Grounds where
  invalid : Bool
  annullable : Bool
  unformed : Bool

def screen (f : Formation) (d : Defects) : Grounds :=
  ⟨d.unlawfulContent, annulmentGround d, unformed f⟩

theorem article25_independent (f : Formation) (d : Defects) :
    (screen f d).invalid = true ↔ d.unlawfulContent = true := Iff.rfl

theorem procedural_exception (f : Formation) (d : Defects)
    (h : d.proceduralBreach = true) :
    (screen f d).annullable = false ↔ d.offCharterContent = false ∧
      d.minorOnly = true ∧ d.substantialEffect = false := by
  simp [screen, annulmentGround, h]

theorem no_procedural_breach (d : Defects) (h : d.proceduralBreach = false) :
    annulmentGround d = d.offCharterContent := by
  simp [annulmentGround, h]

/-- 未被通知时填入已核定的知道或应当知道之日，证据不足用 none。 -/
inductive Notice where
  | notified
  | omitted (knowledge : Option Nat)

inductive Timing where
  | inconsistent
  | needsEvidence
  | timely
  | expired
  deriving DecidableEq

/-- 第 26 条。使用连续日序，起算日不计入六十日。yearEnd 是外部核定的
一年届满日，extra 是外部核定的六十日期末顺延日数，通常为零。 -/
def timing (n : Notice) (resolution filed yearEnd extra : Nat) : Timing :=
  if filed < resolution then .inconsistent else
  match n with
  | .notified => if filed ≤ resolution + 60 + extra then .timely else .expired
  | .omitted k =>
      if yearEnd ≤ resolution then .inconsistent else
      match k with
      | none => if yearEnd < filed then .expired else .needsEvidence
      | some known =>
          if known < resolution ∨ filed < known then .inconsistent
          else if filed ≤ min (known + 60 + extra) yearEnd then .timely else .expired

theorem premature (n : Notice) (r f y e : Nat) (h : f < r) :
    timing n r f y e = .inconsistent := by simp [timing, h]

theorem notified_iff (r f y e : Nat) :
    timing .notified r f y e = .timely ↔ r ≤ f ∧ f ≤ r + 60 + e := by
  simp [timing]
  (repeat' split) <;> simp <;> omega

theorem notified_cutoff (r y e : Nat) :
    timing .notified r (r + 60 + e) y e = .timely ∧
    timing .notified r (r + 60 + e + 1) y e = .expired := by
  simp [timing] <;> (repeat' split) <;> simp_all <;> omega

theorem omitted_iff (r f y e k : Nat) :
    timing (.omitted (some k)) r f y e = .timely ↔
      r < y ∧ r ≤ k ∧ k ≤ f ∧ f ≤ k + 60 + e ∧ f ≤ y := by
  simp [timing]
  (repeat' split) <;> simp <;> omega

theorem invalid_dates (r f y e k : Nat) :
    timing (.omitted (some k)) r f y e = .inconsistent ↔
      y ≤ r ∨ k < r ∨ f < k := by
  simp [timing]
  (repeat' split) <;> simp <;> omega

theorem missing_knowledge (r f y e : Nat) (h : r ≤ f) (hy : r < y) :
    timing (.omitted none) r f y e =
      if y < f then .expired else .needsEvidence := by
  simp [timing, Nat.not_lt.mpr h, Nat.not_le.mpr hy]

theorem annual_cutoff (r y e k : Nat) (hr : r < y) (hk : r ≤ k)
    (hky : k ≤ y) (h : y ≤ k + 60 + e) :
    timing (.omitted (some k)) r y y e = .timely ∧
    timing (.omitted (some k)) r (y + 1) y e = .expired := by
  constructor
  · rw [omitted_iff]
    omega
  · simp [timing]
    (repeat' split) <;> simp <;> omega

/-- 第 28 条以法院实际裁判为输入。 -/
inductive Ruling where
  | noSuchDecision | declaredInvalid | annulled | confirmedUnformed
  deriving DecidableEq

structure Effects where
  mustApplyToCancel : Bool
  relationshipUnaffected : Bool

/-- 仅检查本条的申请义务与保护。两个 based 输入均要求与该项决议相联系。 -/
def effects (r : Ruling) (basedRegistration basedRelationship goodFaith : Bool) : Effects :=
  let trigger := decide (r ≠ .noSuchDecision)
  ⟨trigger && basedRegistration, trigger && basedRelationship && goodFaith⟩

theorem cancellation_iff (r : Ruling) (reg rel good : Bool) :
    (effects r reg rel good).mustApplyToCancel = true ↔
      r ≠ .noSuchDecision ∧ reg = true := by simp [effects]

theorem protection_iff (r : Ruling) (reg rel good : Bool) :
    (effects r reg rel good).relationshipUnaffected = true ↔
      r ≠ .noSuchDecision ∧ rel = true ∧ good = true := by
  simp [effects, and_assoc]

def demoOutput : IO Unit := do
  let timely := fun day => decide (timing (.omitted (some 320)) 0 day 365 0 = .timely)
  IO.println s!"股东会未通知，知悉日 320，一年届满日 365，第 365、366 日是否在期内？{timely 365} / {timely 366}"

end CnLaw.Semantics.CompanyLaw.ResolutionRemedies
