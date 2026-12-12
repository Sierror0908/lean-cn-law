import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp2
import CnLaw.Generated.CivilCommercial.CivilCodeFamily
import CnLaw.Generated.CivilCommercial.CivilCodeGeneral
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 婚姻家庭编解释（二）第六、七条（法释〔2025〕1号，自 2025-02-01 施行）。
限于适用该解释的一次审查、同一行为和另一方的请求。仅输入已查明事实。
false 只表示未由这些特别规定推出相应结论。 -/
namespace CnLaw.Semantics.MaritalPropertyRemedies

open Generated

theorem sources_exist :
    (TextPosition.ofPath? corpusDigest? CivilCodeFamilyInterp2.sec_6 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeFamilyInterp2.sec_7 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeFamilyInterp2.sec_7 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeFamily.sec_1066 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeFamily.sec_1092 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? CivilCodeGeneral.sec_157 [1]).isSome = true := by
  decide

inductive Stage where
  | duringMarriage
  | divorceDivision
  | afterDivorce
  deriving DecidableEq, Repr

/-- 同一行为的法律评价可以重叠。明显超出家庭一般消费水平、严重损害
夫妻共同财产利益及违反忠实义务的目的（含重婚、与他人同居等）均由外部查明。 -/
structure Facts where
  jointProperty : Bool
  livestreamTip : Bool
  withoutConsent : Bool
  clearlyExceedsFamilySpending : Bool
  seriousHarm : Bool
  disloyalPurpose : Bool
  giftToAnother : Bool
  manifestlyUnreasonablePriceDisposal : Bool

structure Claims where
  stage : Stage
  invalidForPublicOrderOrMorals : Bool
  /-- 第七条第二款以转移或变卖为由，且相应行为成立。 -/
  transferOrSaleGround : Bool
  partition : Bool
  reducedOrNoShare : Bool

def mayFindWaste (f : Facts) : Bool :=
  f.jointProperty && f.livestreamTip && f.withoutConsent &&
    f.clearlyExceedsFamilySpending && f.seriousHarm

def disloyalDisposition (f : Facts) : Bool :=
  f.jointProperty && f.disloyalPurpose &&
    (f.giftToAnother || f.manifestlyUnreasonablePriceDisposal)

/-- 支持无效主张并转第157条处理，未计算具体返还、折价或赔偿。 -/
def supportInvalidityAndRefer157 (f : Facts) (c : Claims) : Bool :=
  disloyalDisposition f && c.invalidForPublicOrderOrMorals

/-- 第六条第二句与第七条第二款。无需另行提出无效主张。 -/
def divisionGround (f : Facts) (c : Claims) : Bool :=
  mayFindWaste f || (disloyalDisposition f && c.transferOrSaleGround && f.seriousHarm)

def supportPartition (f : Facts) (c : Claims) : Bool :=
  decide (c.stage = .duringMarriage) && c.partition && divisionGround f c

def supportReducedOrNoShare (f : Facts) (c : Claims) : Bool :=
  decide (c.stage = .divorceDivision) && c.reducedOrNoShare && divisionGround f c

theorem waste_iff (f : Facts) :
    mayFindWaste f = true ↔ f.jointProperty ∧ f.livestreamTip ∧ f.withoutConsent ∧
      f.clearlyExceedsFamilySpending ∧ f.seriousHarm := by
  simp [mayFindWaste, and_assoc]

theorem invalidity_iff (f : Facts) (c : Claims) :
    supportInvalidityAndRefer157 f c = true ↔ f.jointProperty ∧ f.disloyalPurpose ∧
      (f.giftToAnother ∨ f.manifestlyUnreasonablePriceDisposal) ∧
      c.invalidForPublicOrderOrMorals := by
  simp [supportInvalidityAndRefer157, disloyalDisposition, and_assoc]

theorem invalidity_independent_of_harm (f : Facts) (c : Claims) (harm : Bool) :
    supportInvalidityAndRefer157 { f with seriousHarm := harm } c =
      supportInvalidityAndRefer157 f c := rfl

theorem division_iff (f : Facts) (c : Claims) :
    divisionGround f c = true ↔ f.seriousHarm ∧ f.jointProperty ∧
      ((f.livestreamTip ∧ f.withoutConsent ∧ f.clearlyExceedsFamilySpending) ∨
       (f.disloyalPurpose ∧ (f.giftToAnother ∨ f.manifestlyUnreasonablePriceDisposal) ∧
        c.transferOrSaleGround)) := by
  simp only [divisionGround, mayFindWaste, disloyalDisposition, Bool.or_eq_true,
    Bool.and_eq_true]
  grind

theorem stage_requests_iff (f : Facts) (c : Claims) :
    (supportPartition f c = true ↔
      c.stage = .duringMarriage ∧ c.partition ∧ divisionGround f c) ∧
    (supportReducedOrNoShare f c = true ↔
      c.stage = .divorceDivision ∧ c.reducedOrNoShare ∧ divisionGround f c) := by
  simp [supportPartition, supportReducedOrNoShare, and_assoc]

theorem exclusive (f : Facts) (c : Claims) :
    ¬ (supportPartition f c = true ∧ supportReducedOrNoShare f c = true) := by
  rw [(stage_requests_iff f c).1, (stage_requests_iff f c).2]
  grind

theorem no_special_division (f : Facts) (c : Claims)
    (h : f.seriousHarm = false ∨ c.stage = .afterDivorce) :
    supportPartition f c = false ∧ supportReducedOrNoShare f c = false := by
  rcases h with harm | later
  · simp [supportPartition, supportReducedOrNoShare, divisionGround, mayFindWaste, harm]
  · simp [supportPartition, supportReducedOrNoShare, later]

/-- 为与他人同居而赠与共同财产。即使同时提出分割请求并具备转移事由，
未达严重损害仍只由第七条第一款支持无效主张。改变损害事实即可检验分流。 -/
def cohabitationGift (harm : Bool) : Facts :=
  ⟨true, false, true, false, harm, true, true, false⟩

theorem gift_boundary (harm : Bool) (claim : Bool) :
    let f := cohabitationGift harm
    let c : Claims := ⟨.duringMarriage, claim, true, true, false⟩
    supportInvalidityAndRefer157 f c = claim ∧ supportPartition f c = harm ∧
      supportReducedOrNoShare f { c with stage := .divorceDivision, partition := false, reducedOrNoShare := true } = harm := by
  cases harm <;> cases claim <;> decide

/-- 单纯直播打赏，即使提出无效主张，也不能单凭第六条推出第七条的无效。 -/
theorem tip_boundary (unauthorized excessive harm : Bool) :
    let f : Facts := ⟨true, true, unauthorized, excessive, harm, false, false, false⟩
    let c : Claims := ⟨.divorceDivision, true, false, false, true⟩
    supportInvalidityAndRefer157 f c = false ∧
      supportReducedOrNoShare f c = (unauthorized && excessive && harm) := by
  simp [supportInvalidityAndRefer157, disloyalDisposition, supportReducedOrNoShare,
    divisionGround, mayFindWaste]

end CnLaw.Semantics.MaritalPropertyRemedies
