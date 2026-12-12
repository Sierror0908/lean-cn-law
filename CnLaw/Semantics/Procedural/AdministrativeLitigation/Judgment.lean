import CnLaw.Kernel.RulePair

/-!
行政诉讼法第70、74条第1款、75条及法释〔2018〕1号第94、96、99条。
仅处理已进入实体审理、原行为仍有可撤销内容且无变更判决等特别路径的案件。
输入为法院认定的事实；不计算起诉期限，不选择撤销范围或附带救济。
-/
namespace CnLaw.AdministrativeJudgment

/-- 解释第96条各项及不属于这些轻微情形的程序违法。 -/
inductive Defect where
  | slightDelay | slightNoticeOrService | otherSlight | nonMinor
  deriving DecidableEq, Repr

/-- 重要程序权受实质损害必有实际影响，反向不作推定。 -/
inductive Impact where
  | none | otherActual | substantialProcedural
  deriving DecidableEq, Repr

structure Procedure where
  defect : Defect
  impact : Impact

def minor (p : Procedure) : Bool :=
  p.defect != .nonMinor && p.impact != .substantialProcedural

/-- 第70条第3项以外，任一独立足以撤销的事由。 -/
inductive Ground where
  | insufficientEvidence | legalError | excessOfPower | abuseOfPower | manifestImpropriety
  deriving Repr

/-- 解释第99条。第二项限于减损权利或增加义务而无法律规范依据。 -/
inductive Nullity where
  | unqualifiedActor | burdenWithoutLegalBasis | impossibleContent | otherMajorAndManifest
  deriving Repr

/-- 无效请求不成立时，记录解释第94条第2款释明后的处理。 -/
inductive Response where
  | switchInTime | switchTooLate | refuse
  deriving Repr

inductive Request where
  | annul | invalidity (onFailure : Response)
  deriving Repr

structure Facts where
  procedure : Option Procedure
  independent : Option Ground
  /-- 撤销将给国家利益或社会公共利益造成重大损害。 -/
  majorHarm : Bool

inductive Result where
  | invalid | unlawfulWithoutAnnulment | annulInWholeOrPart
  | dismissAction | rejectClaim | outsideArticle70
  deriving DecidableEq, Repr

/-- 复用规则内核。仅当程序违法是唯一事由时，程序例外才足以排除撤销。 -/
def proceduralException : RulePair.Rule Procedure Result where
  applies := minor
  blocked := fun p => p.impact != .none
  effect := .unlawfulWithoutAnnulment

def ordinary (f : Facts) : Result :=
  match f.independent, f.procedure with
  | none, none => .outsideArticle70
  | some _, _ => if f.majorHarm then .unlawfulWithoutAnnulment else .annulInWholeOrPart
  | none, some p =>
    if proceduralException.active p then proceduralException.effect
    else if f.majorHarm then .unlawfulWithoutAnnulment else .annulInWholeOrPart

def judge (r : Request) (n : Option Nullity) (f : Facts) : Result :=
  match n, r with
  | some _, _ => .invalid
  | none, .annul | none, .invalidity .switchInTime => ordinary f
  | none, .invalidity .switchTooLate => .dismissAction
  | none, .invalidity .refuse => .rejectClaim

theorem invalid_iff (r : Request) (n : Option Nullity) (f : Facts) :
    judge r n f = .invalid ↔ n.isSome = true := by
  have h : ordinary f ≠ .invalid := by
    rcases f with ⟨_ | p, _ | g, b⟩ <;> cases b <;>
      simp [ordinary, proceduralException] <;> split <;> decide
  cases n <;> cases r with
  | annul => simp [judge, h]
  | invalidity a => cases a <;> simp [judge, h]

theorem failed_request (a : Response) (f : Facts) :
    judge (.invalidity a) none f =
      match a with
      | .switchInTime => judge .annul none f
      | .switchTooLate => .dismissAction
      | .refuse => .rejectClaim := by
  cases a <;> rfl

theorem outside_iff (f : Facts) :
    ordinary f = .outsideArticle70 ↔ f.independent = none ∧ f.procedure = none := by
  rcases f with ⟨_ | p, _ | g, b⟩ <;> cases b <;>
    simp [ordinary, proceduralException] <;> split <;> decide

theorem major_harm_iff (p : Option Procedure) (g : Option Ground) :
    ordinary ⟨p, g, true⟩ = .unlawfulWithoutAnnulment ↔
      p.isSome = true ∨ g.isSome = true := by
  cases g <;> cases p <;> simp [ordinary, proceduralException]

theorem independent_ground (p : Option Procedure) (g : Ground) :
    ordinary ⟨p, some g, false⟩ = .annulInWholeOrPart := by rfl

theorem procedural_iff (p : Procedure) :
    judge .annul none ⟨some p, none, false⟩ = .unlawfulWithoutAnnulment ↔
      minor p = true ∧ p.impact = .none := by
  simp [judge, ordinary, RulePair.Rule.active, proceduralException]

theorem annul_iff (p : Procedure) :
    judge .annul none ⟨some p, none, false⟩ = .annulInWholeOrPart ↔
      minor p = false ∨ p.impact ≠ .none := by
  rcases p with ⟨d, i⟩
  cases d <;> cases i <;> decide

theorem substantial_damage (d : Defect) :
    minor ⟨d, .substantialProcedural⟩ = false ∧
    ordinary ⟨some ⟨d, .substantialProcedural⟩, none, false⟩ = .annulInWholeOrPart := by
  cases d <;> decide

example : judge .annul none ⟨some ⟨.slightDelay, .none⟩, none, false⟩ =
    .unlawfulWithoutAnnulment := by decide

/-- 剥夺依法享有的听证权且造成实质损害。 -/
example : judge .annul none ⟨some ⟨.nonMinor, .substantialProcedural⟩, none, false⟩ =
    .annulInWholeOrPart := by decide

-- 各缺一个条件时，程序例外均不成立。
example : ordinary ⟨some ⟨.slightDelay, .otherActual⟩, none, false⟩ =
    .annulInWholeOrPart := by decide

example : ordinary ⟨some ⟨.nonMinor, .none⟩, none, false⟩ =
    .annulInWholeOrPart := by decide

end CnLaw.AdministrativeJudgment
