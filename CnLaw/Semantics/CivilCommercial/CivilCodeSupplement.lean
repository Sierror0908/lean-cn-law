import CnLaw.Kernel.DatedReference

/-! Civil Code 1259 and 1260. Numerical endpoints and the Code's commencement. -/
namespace CnLaw.Semantics.CivilCodeSupplement

inductive Wording
  | atLeast | atMost | within | expiry | shortOf | exceeds | outside
  deriving Repr, DecidableEq

/-- Article 1259 decides equality at the stated number or period end. -/
def includesEndpoint : Wording → Bool
  | .atLeast | .atMost | .within | .expiry => true
  | .shortOf | .exceeds | .outside => false

/-- In a given provision, the underlying comparison supplies the strictly interior case.
    The word in Article 1259 determines how to treat equality. -/
def satisfies (word : Wording) (strictlyInside onBoundary : Bool) : Bool :=
  strictlyInside || (onBoundary && includesEndpoint word)

theorem exact_endpoint (word : Wording) :
    satisfies word false true = includesEndpoint word := by simp [satisfies]

theorem endpoint_wording :
    [Wording.atLeast, .atMost, .within, .expiry].all includesEndpoint = true ∧
    [Wording.shortOf, .exceeds, .outside].any includesEndpoint = false := by decide

theorem within_iff (value bound : Nat) : satisfies .within (decide (value < bound)) (decide (value = bound)) = true ↔ value ≤ bound := by
  simp [satisfies, includesEndpoint]
  omega

theorem exceeds_iff (value bound : Nat) : satisfies .exceeds (decide (bound < value)) (decide (value = bound)) = true ↔ bound < value := by
  simp [satisfies, includesEndpoint]

def effectiveDate : CnLaw.DatedReference.Day := 20210101
def codeInForce (date : CnLaw.DatedReference.Day) : Bool := decide (effectiveDate ≤ date)

/-- The nine titles in promulgated order. Membership means repeal by Article 1260. -/
def repealedTitles : List String := [
  "中华人民共和国婚姻法", "中华人民共和国继承法", "中华人民共和国民法通则",
  "中华人民共和国收养法", "中华人民共和国担保法", "中华人民共和国合同法",
  "中华人民共和国物权法", "中华人民共和国侵权责任法", "中华人民共和国民法总则"]

def repealedByArt1260 (title : String) (date : CnLaw.DatedReference.Day) : Bool :=
  codeInForce date && repealedTitles.contains title

theorem repeal_iff (title : String) (date : CnLaw.DatedReference.Day) :
    repealedByArt1260 title date = true ↔ effectiveDate ≤ date ∧ title ∈ repealedTitles := by
  simp [repealedByArt1260, codeInForce]

theorem nine_distinct_repeals : repealedTitles.length = 9 ∧ repealedTitles.Nodup := by decide

theorem commencement_boundaries :
    codeInForce 20201231 = false ∧ codeInForce 20210101 = true ∧
    repealedByArt1260 "中华人民共和国继承法" 20201231 = false ∧
    repealedByArt1260 "中华人民共和国继承法" 20210101 = true ∧
    repealedByArt1260 "中华人民共和国民事诉讼法" 20210101 = false := by decide

end CnLaw.Semantics.CivilCodeSupplement
