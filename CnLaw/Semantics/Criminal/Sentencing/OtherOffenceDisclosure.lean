import CnLaw.Generated.Criminal.CriminalLawGeneral
import CnLaw.Kernel.Interpretation

/-!
# 刑法第六十七条第二、三款：犯罪嫌疑人供述本人其他罪行

限刑事强制措施期间向司法机关供述的犯罪嫌疑人。各项输入均为已作出的认定。
法发〔2010〕60号第三部分所涉掌握情况和罪行种类不从罪名字符串推断。
-/
namespace CnLaw.Semantics.OtherOffenceDisclosure

def basis : Interpretation.AuthorityBasis where
  kind := .judicialInterpretation
  sourceTitle := "最高人民法院关于处理自首和立功具体应用法律若干问题的解释"
  documentNumber := "法释〔1998〕8号"
  effectiveDate := some 19980509
  scopeNote := "第二条异种余罪；第四条同种余罪另行评价"

theorem article_live :
    Generated.CriminalLawGeneral.sec_67.live "2" = true ∧
    Generated.CriminalLawGeneral.sec_67.live "3" = true := by decide

structure Context where
  suspectUnderCriminalMeasure : Bool
  originalFactsEstablished : Bool
  independentSurrenderGround : Bool
  deriving Repr

def Context.inScope (c : Context) : Bool :=
  c.suspectUnderCriminalMeasure && c.originalFactsEstablished && !c.independentSurrenderGround

/-- 仅就本人另一罪行。因果关系以如实供述为前提，排除不实供述却取得减轻资格的输入。 -/
inductive Account where
  | notTruthful
  | truthful (therebyPreventedEspeciallySeriousConsequences : Bool)
  deriving DecidableEq, Repr

inductive Route where
  | noTruthfulDisclosure
  | deemedSurrender
  /-- 第三款均可从轻。两个标志分别表示可以减轻、还须核对解释第四条。 -/
  | confession (mayMitigate reviewArticleFour : Bool)
  deriving DecidableEq, Repr

/-- known 为司法机关供述前已掌握该余罪。none 仅表示本专题不评价。 -/
def assess (c : Context) (a : Account) (known sameKind : Bool) : Option Route :=
  if c.inScope then
    match a with
    | .notTruthful => some .noTruthfulDisclosure
    | .truthful prevented =>
      if known then some (.confession prevented false)
      else if sameKind then some (.confession prevented true)
      else some .deemedSurrender
  else none

theorem outside_iff (c : Context) (a : Account) (k s : Bool) :
    assess c a k s = none ↔ c.suspectUnderCriminalMeasure = false ∨
      c.originalFactsEstablished = false ∨ c.independentSurrenderGround = true := by
  cases a <;> cases k <;> cases s <;> simp [assess, Context.inScope] <;> grind

theorem untruthful_iff (c : Context) (a : Account) (k s : Bool) :
    assess c a k s = some .noTruthfulDisclosure ↔
      c.inScope = true ∧ a = .notTruthful := by
  cases a <;> cases k <;> cases s <;> simp [assess]

theorem surrender_iff (c : Context) (a : Account) (k s : Bool) :
    assess c a k s = some .deemedSurrender ↔
      c.inScope = true ∧ a ≠ .notTruthful ∧ k = false ∧ s = false := by
  cases a <;> cases k <;> cases s <;> simp [assess]

theorem confession_iff (c : Context) (a : Account) (k s m r : Bool) :
    assess c a k s = some (.confession m r) ↔
      c.inScope = true ∧ a = .truthful m ∧ (k = true ∨ s = true) ∧ r = (!k && s) := by
  cases h : c.inScope <;> cases a <;> cases k <;> cases s <;> simp [assess, h] <;> grind

/-- 固定其余认定，仅改变是否已掌握。异种时改变分流，同种时只改变第四条提示。 -/
theorem knowledge_switch (c : Context) (h : c.inScope = true) (p s : Bool) :
    assess c (.truthful p) false s =
      some (if s then .confession p true else .deemedSurrender) ∧
    assess c (.truthful p) true s = some (.confession p false) := by
  cases s <;> simp [assess, h]

/-- 因果认定的变化恰在坦白路径改变结果，不能取代未掌握异种余罪的自首评价。 -/
theorem prevention_changes_iff (c : Context) (k s : Bool) :
    assess c (.truthful false) k s ≠ assess c (.truthful true) k s ↔
      c.inScope = true ∧ (k = true ∨ s = true) := by
  cases h : c.inScope <;> cases k <;> cases s <;> simp [assess, h]

example : (Context.mk true true false).inScope = true := rfl

end CnLaw.Semantics.OtherOffenceDisclosure
