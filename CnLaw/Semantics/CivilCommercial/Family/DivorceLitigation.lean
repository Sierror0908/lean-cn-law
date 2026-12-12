import Init

/-!
# 《民法典》诉讼离婚的分居期间、再次起诉与离婚请求权限制核验（第 1079–1082 条）

本模块基于仓库已收录的 `corpus/civil_code_family.md`（第 1079–1082 条），对诉讼离婚中的调解前置与感情确已破裂、
因感情不和分居满二年、一方被宣告失踪、判不准离婚后又分居满一年再次起诉、婚姻关系解除时点（第 1080 条）、
现役军人配偶离婚同意要件及军人重大过错例外（第 1081 条）以及女方怀孕期间/分娩后一年内/终止妊娠后六个月内
男方离婚请求权限制与两项法定例外（第 1082 条）进行 Lean 4 正面核验。

与既有 `CnLaw/Semantics/DivorceRegistration.lean`（第 1076–1078 条登记离婚）和 `CnLaw/Semantics/DivorceCoolingOff.lean`
（第 1077 条离婚冷静期全 `Option Nat` 状态机）分工互补：上述两模块建模协议登记离婚，本模块仅建模诉讼离婚。

## 整日算术口径与未建模范围声明
- 第 1079 条“分居满二年”按 `730` 日、“又分居满一年”按 `365` 日、第 1082 条“分娩后一年内”按 `365` 日、
  “终止妊娠后六个月内”按 `180` 日建模，均属平年整日算术近似，不替代具体个案的自然月/闰年日历核算。
- “感情确已破裂”的实质判断、“重婚/同居/家庭暴力/恶习屡教不改”的证据认定、“军人一方有重大过错”及
  “人民法院认为确有必要受理男方离婚请求”均属司法自由裁量或外部事实认定，以布尔事实参数承载。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art1079_separation_2yr_and_refiling_1yr_concrete`（`decide` 具体数字锚 #1：分居起算第 100 日时第 829 日不满二年 `false` vs 第 830 日满二年 `true`；判不准离婚后又分居第 464 日不满一年 `false` vs 第 465 日满一年 `true`；`none` 返回 `false`）；
  2. `art1082_bar_and_exceptions_concrete`（`decide` 具体数字锚 #2：分娩后第 365 日受限 `true` vs 第 366 日解除 `false`；终止妊娠后第 180 日受限 `true` vs 第 181 日解除 `false`；怀孕期间全程受限；女方起诉或法院认为确有必要时突破限制）。
- **接口与边界规格定理**：
  `art1079_declared_missing_grants_divorce`、`art1079_post_denial_one_year_grants_divorce`、
  `art1079_general_breakdown_requires_failed_mediation`、`art1080_dissolution_triggers_iff`、
  `art1081_military_consent_or_major_fault`、`art1082_wife_filing_or_court_necessity_lifts_bar`、
  `art1082_pregnancy_always_bars_husband_without_exception`、`art1082_all_none_not_pregnant_not_barred`。
-/

namespace CnLaw.Semantics.DivorceLitigation

/-- 《民法典》第 1079 条第 3 款五项法定准予离婚情形。 -/
inductive Art1079StatutoryGround where
  | bigamyOrCohabitation
  | domesticViolenceAbuseAbandonment
  | gamblingOrDrugsUncorrected
  | separationByDiscord (sepStartDay : Option Nat) (evalDay : Option Nat)
  | otherBreakdown
  deriving Repr, DecidableEq

/-- 第 1079 条第 3 款第（四）项：“因感情不和分居满二年”。
按 730 日平年整日算术近似：起算日与评估日均存在且 `sepStartDay + 730 ≤ evalDay` 时为 `true`。 -/
def hasFullTwoYearSeparation (sepStartDay evalDay : Option Nat) : Bool :=
  match sepStartDay, evalDay with
  | some s, some e => decide (s + 730 ≤ e)
  | _, _ => false

/-- 第 1079 条第 5 款：“经人民法院判决不准离婚后，双方又分居满一年，一方再次提起离婚诉讼的，应当准予离婚。”
按 365 日平年整日算术近似：起算日与评估日均存在且 `postDenialSepStartDay + 365 ≤ evalDay` 时为 `true`。 -/
def hasFullOneYearPostDenialSeparation (postDenialSepStartDay evalDay : Option Nat) : Bool :=
  match postDenialSepStartDay, evalDay with
  | some s, some e => decide (s + 365 ≤ e)
  | _, _ => false

/-- 判断第 1079 条第 3 款具体情形是否成就。 -/
def isStatutoryGroundSatisfied (g : Option Art1079StatutoryGround) : Bool :=
  match g with
  | none => false
  | some (.separationByDiscord s e) => hasFullTwoYearSeparation s e
  | some _ => true

/-- 《民法典》第 1079 条诉讼离婚输入参数。 -/
structure DivorceLitigationInput where
  mediationFailed : Bool
  emotionalBreakdownFound : Bool
  statutoryGround : Option Art1079StatutoryGround
  otherSpouseDeclaredMissing : Bool
  refiledAfterDenial : Bool
  postDenialSepStartDay : Option Nat
  evalDay : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1079 条：
“人民法院审理离婚案件，应当进行调解；如果感情确已破裂，调解无效的，应当准予离婚。有下列情形之一，调解无效的，应当准予离婚：（一）重婚或者与他人同居；（二）实施家庭暴力或者虐待、遗弃家庭成员；（三）有赌博、吸毒等恶习屡教不改；（四）因感情不和分居满二年；（五）其他导致夫妻感情破裂的情形。一方被宣告失踪，另一方提起离婚诉讼的，应当准予离婚。经人民法院判决不准离婚后，双方又分居满一年，一方再次提起离婚诉讼的，应当准予离婚。” -/
def shouldGrantLitigationDivorce (inp : DivorceLitigationInput) : Bool :=
  if inp.otherSpouseDeclaredMissing then true
  else if inp.refiledAfterDenial &&
      hasFullOneYearPostDenialSeparation inp.postDenialSepStartDay inp.evalDay then true
  else inp.mediationFailed &&
      (inp.emotionalBreakdownFound || isStatutoryGroundSatisfied inp.statutoryGround)

/-- 《民法典》第 1080 条婚姻关系解除事由枚举。 -/
inductive MarriageDissolutionEvent where
  | divorceRegistrationCompleted
  | divorceJudgmentEffective
  | divorceMediationEffective
  | noneYet
  deriving Repr, DecidableEq

/-- 《民法典》第 1080 条：
“完成离婚登记，或者离婚判决书、调解书生效，即解除婚姻关系。” -/
def isMarriageDissolved (ev : MarriageDissolutionEvent) : Bool :=
  match ev with
  | .noneYet => false
  | _ => true

/-- 《民法典》第 1081 条：
“现役军人的配偶要求离婚，应当征得军人同意，但是军人一方有重大过错的除外。” -/
def militarySpouseDivorceAllowed (spouseOfActiveMilitary : Bool)
    (militaryConsents : Bool) (militaryMajorFault : Bool) : Bool :=
  !spouseOfActiveMilitary || militaryConsents || militaryMajorFault

/-- 《民法典》第 1082 条男方离婚请求权限制输入参数（可选日期采用 `Option Nat`）。 -/
structure Art1082BarInput where
  filedByWife : Bool
  courtDeemsNecessary : Bool
  wifeIsPregnant : Bool
  childbirthDay : Option Nat
  pregnancyTerminationDay : Option Nat
  filingDay : Option Nat
  deriving Repr, DecidableEq

/-- 《民法典》第 1082 条：
“女方在怀孕期间、分娩后一年内或者终止妊娠后六个月内，男方不得提出离婚；但是，女方提出离婚或者人民法院认为确有必要受理男方离婚请求的除外。”
整日算术口径：分娩后一年内按 `[b, b + 365]`（365 日平年近似），终止妊娠后六个月内按 `[t, t + 180]`（180 日平年近似）。 -/
def isHusbandDivorceFilingBarred (inp : Art1082BarInput) : Bool :=
  if inp.filedByWife || inp.courtDeemsNecessary then false
  else if inp.wifeIsPregnant then true
  else
    match inp.filingDay with
    | none => false
    | some f =>
      let withinBirthYear :=
        match inp.childbirthDay with
        | some b => decide (b ≤ f ∧ f ≤ b + 365)
        | none => false
      let withinTermSixMonths :=
        match inp.pregnancyTerminationDay with
        | some t => decide (t ≤ f ∧ f ≤ t + 180)
        | none => false
      withinBirthYear || withinTermSixMonths

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 1079 条分居满二年（第 729 日 vs 第 730 日）
与判不准离婚后又分居满一年（第 364 日 vs 第 365 日）断崖及 `none` 兜底。 -/
theorem art1079_separation_2yr_and_refiling_1yr_concrete :
    hasFullTwoYearSeparation (some 100) (some 829) = false ∧
    hasFullTwoYearSeparation (some 100) (some 830) = true ∧
    hasFullTwoYearSeparation none (some 830) = false ∧
    hasFullOneYearPostDenialSeparation (some 100) (some 464) = false ∧
    hasFullOneYearPostDenialSeparation (some 100) (some 465) = true ∧
    hasFullOneYearPostDenialSeparation (some 100) none = false ∧
    shouldGrantLitigationDivorce
      ⟨true, false, some (.separationByDiscord (some 100) (some 829)), false, false, none, none⟩ = false ∧
    shouldGrantLitigationDivorce
      ⟨true, false, some (.separationByDiscord (some 100) (some 830)), false, false, none, none⟩ = true := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 1082 条分娩后第 365/366 日、终止妊娠后第 180/181 日、
怀孕全程限制及两项法定例外。 -/
theorem art1082_bar_and_exceptions_concrete :
    isHusbandDivorceFilingBarred ⟨false, false, false, some 100, none, some 465⟩ = true ∧
    isHusbandDivorceFilingBarred ⟨false, false, false, some 100, none, some 466⟩ = false ∧
    isHusbandDivorceFilingBarred ⟨false, false, false, none, some 100, some 280⟩ = true ∧
    isHusbandDivorceFilingBarred ⟨false, false, false, none, some 100, some 281⟩ = false ∧
    isHusbandDivorceFilingBarred ⟨false, false, true, none, none, none⟩ = true ∧
    isHusbandDivorceFilingBarred ⟨true, false, true, some 100, none, some 200⟩ = false ∧
    isHusbandDivorceFilingBarred ⟨false, true, false, some 100, none, some 200⟩ = false ∧
    isHusbandDivorceFilingBarred ⟨false, false, false, none, none, none⟩ = false := by
  decide

/-- 规格定理：第 1079 条第 4 款一方被宣告失踪，另一方起诉离婚的，应当准予离婚。 -/
theorem art1079_declared_missing_grants_divorce (inp : DivorceLitigationInput)
    (h : inp.otherSpouseDeclaredMissing = true) :
    shouldGrantLitigationDivorce inp = true := by
  simp [shouldGrantLitigationDivorce, h]

/-- 规格定理：第 1079 条第 5 款判不准离婚后又分居满一年（≥ 365 日）再次起诉的，应当准予离婚。 -/
theorem art1079_post_denial_one_year_grants_divorce (inp : DivorceLitigationInput)
    (s e : Nat) (hr : inp.refiledAfterDenial = true)
    (hs : inp.postDenialSepStartDay = some s) (he : inp.evalDay = some e)
    (hspan : s + 365 ≤ e) :
    shouldGrantLitigationDivorce inp = true := by
  unfold shouldGrantLitigationDivorce
  cases hm : inp.otherSpouseDeclaredMissing
  · simp [hr, hs, he, hasFullOneYearPostDenialSeparation, hspan]
  · simp

/-- 规格定理：第 1079 条第 2、3 款在非宣告失踪且非判后满一年再诉情形下，调解未无效则不直接准予离婚。 -/
theorem art1079_general_breakdown_requires_failed_mediation
    (eb : Bool) (g : Option Art1079StatutoryGround) (ps ev : Option Nat) :
    shouldGrantLitigationDivorce ⟨false, eb, g, false, false, ps, ev⟩ = false := by
  simp [shouldGrantLitigationDivorce]

/-- 规格定理：第 1080 条婚姻关系解除的充要条件。 -/
theorem art1080_dissolution_triggers_iff (ev : MarriageDissolutionEvent) :
    isMarriageDissolved ev = true ↔ ev ≠ .noneYet := by
  cases ev <;> decide

/-- 规格定理：第 1081 条现役军人配偶离婚仅在军人同意或军人有重大过错时允许。 -/
theorem art1081_military_consent_or_major_fault (consent fault : Bool) :
    militarySpouseDivorceAllowed true consent fault = (consent || fault) := by
  cases consent <;> cases fault <;> decide

/-- 规格定理：第 1082 条女方提出离婚或法院认为确有必要时不受限制。 -/
theorem art1082_wife_filing_or_court_necessity_lifts_bar (inp : Art1082BarInput)
    (h : inp.filedByWife = true ∨ inp.courtDeemsNecessary = true) :
    isHusbandDivorceFilingBarred inp = false := by
  rcases h with h1 | h2
  · simp [isHusbandDivorceFilingBarred, h1]
  · simp [isHusbandDivorceFilingBarred, h2]

/-- 规格定理：第 1082 条女方怀孕期间且无两项法定例外时，男方恒不得提出离婚。 -/
theorem art1082_pregnancy_always_bars_husband_without_exception
    (b t f : Option Nat) :
    isHusbandDivorceFilingBarred ⟨false, false, true, b, t, f⟩ = true := by
  rfl

/-- 规格定理：第 1082 条非怀孕且日期全 `none` 时不触发限制。 -/
theorem art1082_all_none_not_pregnant_not_barred (w c : Bool) :
    isHusbandDivorceFilingBarred ⟨w, c, false, none, none, none⟩ = false := by
  cases w <;> cases c <;> decide

end CnLaw.Semantics.DivorceLitigation
