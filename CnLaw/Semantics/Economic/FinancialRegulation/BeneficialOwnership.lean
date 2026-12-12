/-!
# 《受益所有人信息管理办法》第三条：承诺免报

依据中国人民银行、国家市场监督管理总局令〔2024〕第3号，自2024年11月1日起施行。
适用主体、控制与收益事实、外币等值金额及有效承诺由调用方核实。
-/

namespace CnLaw.Semantics.BeneficialOwnership

/-- 资本使用人民币分；两种控制途径与两种获取收益途径分别核定。 -/
structure FilingFacts where
  capitalFen : Nat
  allOwnersNaturalPersons : Bool
  outsidePersonControls : Bool
  outsidePersonBenefits : Bool
  controlThroughOtherMeans : Bool
  benefitsThroughOtherMeans : Bool
  declarationMade : Bool
  deriving Repr, DecidableEq

/-- `inScope` 表示已确认本主体属于可适用第三条的备案主体。 -/
def filingExemption (inScope : Bool) (f : FilingFacts) : Option Bool :=
  if inScope then
    some (decide (f.capitalFen ≤ 1_000_000_000) && f.allOwnersNaturalPersons &&
      !f.outsidePersonControls && !f.outsidePersonBenefits &&
      !f.controlThroughOtherMeans && !f.benefitsThroughOtherMeans && f.declarationMade)
  else none

theorem exemption_iff (inScope : Bool) (f : FilingFacts) :
    filingExemption inScope f = some true ↔
      inScope = true ∧ f.capitalFen ≤ 1_000_000_000 ∧ f.allOwnersNaturalPersons = true ∧
      f.outsidePersonControls = false ∧ f.outsidePersonBenefits = false ∧
      f.controlThroughOtherMeans = false ∧ f.benefitsThroughOtherMeans = false ∧
      f.declarationMade = true := by
  cases inScope <;> simp [filingExemption, and_assoc]

theorem exemption_none_iff (inScope : Bool) (f : FilingFacts) :
    filingExemption inScope f = none ↔ inScope = false := by
  cases inScope <;> simp [filingExemption]

/-- 对任意资本额，只要其他条件满足，免报结论恰好由“不超过”界线决定。 -/
theorem capital_threshold (capitalFen : Nat) :
    filingExemption true ⟨capitalFen, true, false, false, false, false, true⟩ =
      some (decide (capitalFen ≤ 1_000_000_000)) := by
  simp [filingExemption]

theorem one_fen_boundary :
    let f : FilingFacts := ⟨1_000_000_000, true, false, false, false, false, true⟩
    filingExemption true f = some true ∧
      filingExemption true { f with capitalFen := 1_000_000_001 } = some false ∧
      filingExemption true { f with declarationMade := false } = some false ∧
      filingExemption true { f with outsidePersonBenefits := true } = some false ∧
      filingExemption true { f with controlThroughOtherMeans := true } = some false := by
  decide

end CnLaw.Semantics.BeneficialOwnership
