import Init

/-!
# CnLaw.Semantics.PrescriptionEnumLists — 《民法典》第 196–197 条不适用诉讼时效请求权清单与时效约定无效语义建模、清单守恒证明

版本与口径：本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）总则编
第一百九十六条、第一百九十七条（语料 `corpus/civil_code_general.md` 第 781–789 行、第 791–793 行），
对不适用诉讼时效的四类请求权清单以及诉讼时效期间约定的无效规则进行 Lean 4 正面核验。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；日期以日序号自然数表示；法定期间长度
以「日」计，取自 `CivilTimeLimits.lean` 的日历口径（第 201 条次日起算、闭区间）；当事人约定的期间
长度以 `Option Nat` 承载（`none` 表示未约定），不静默归零。

条文编号更正（三处声明之一）：任务书将约定无效表述为第 195 条第 2 款，经核语料实际位置，
“诉讼时效的期间、计算方法以及中止、中断的事由由法律规定，当事人约定无效”与“当事人对诉讼时效
利益的预先放弃无效”规定于**第一百九十七条**（第 791–793 行）；第一百九十五条（第 771–779 行）为
诉讼时效中断的规定，已由 `CivilTimeLimits.lean`（第 195 条第 1 款）建模，本模块不重复，仅引第 197 条
的约定无效衔接。本模块按语料实际条号逐字引用并声明。

## 编号发现列表

1. **不适用诉讼时效的四类请求权清单**（第 196 条）：“下列请求权不适用诉讼时效的规定：”四项——
   （一）“请求停止侵害、排除妨碍、消除危险”；（二）“不动产物权和登记的动产物权的权利人请求返还财产”；
   （三）“请求支付抚养费、赡养费或者扶养费”；（四）“依法不适用诉讼时效的其他请求权”。经证明，四项清单
   归类穷尽且互斥（`art196_category_sizes_conserved`：四项清单请求权类型数分别为 3、1、3、1，合计 8），
   就第（二）项不动产物权或者登记的动产物权要件的四种情形（`art196_property_return_cliff_concrete`：
   不动产物权、登记的动产物权均不适用时效，非不动产物权且未登记的动产物权不适用该项豁免）与
   第（四）项「依法」要件的两态判定（`art196_other_statutory_iff`）逐项核验，并以具体算例
   `art196_exemption_decision_concrete` 对四类（含停止侵害、排除妨碍、消除危险、返还财产、
   抚养费、赡养费、扶养费、其他依法请求权）逐一判定。

2. **四项清单的归类穷尽与互斥**（第 196 条）：`categoryOf` 将八类请求权（停止侵害、排除妨碍、
   消除危险、返还财产、抚养费、赡养费、扶养费、其他依法请求权）一一归入四项清单，全称证明
   四项清单的请求权类型数分别为 3、1、3、1 且合计 8（`art196_category_sizes_conserved`）——
   归类穷尽且互斥，既不遗漏也不重复计数。

3. **返还财产请求权的登记要件**（第 196 条第（二）项）：不动产物权与登记的动产物权的权利人
   请求返还财产的，不适用诉讼时效；非不动产物权且未登记的动产物权的，不属该项豁免。以
   不动产物权与登记的动产物权两维四种情形核验（`art196_property_return_iff`、
   `art196_property_return_cliff_concrete`、`art196_unregistered_movable_not_exempt`）。

4. **其他依法请求权的「依法」要件**（第 196 条第（四）项）：第（四）项为兜底条款，须另有法律
   规定方可不适用时效；无法律依据的，不适用该项豁免（`art196_other_statutory_iff`、
   `art196_other_statutory_no_basis_not_exempt`）。

5. **时效期间约定的无效**（第 197 条第 1 款）：“诉讼时效的期间、计算方法以及中止、中断的事由由
   法律规定，当事人约定无效。”约定延长（约定期限长于法定）或者约定缩短（约定期限短于法定）的，
   约定均无效——`periodAgreementValid` 判定未约定时为有效（`true`），约定延长或缩短时为无效（`false`）
   （`art197_agreement_iff`、`art197_extension_invalid`、`art197_shortening_invalid`、
   `art197_extension_shortening_cliff_concrete`）；实际适用的期间长度恒等于法定期间
   （`art197_effective_period_conserved`、`art197_effective_period_invariant`）。

6. **预先放弃时效利益的无效**（第 197 条第 2 款）：“当事人对诉讼时效利益的预先放弃无效。”
   以 `advanceWaiverValid` 作两态判定：预先放弃的无效（`false`），未预先放弃的不发生该无效问题（`true`）
   （`art197_advance_waiver_iff`、`art197_advance_waiver_concrete`）。

7. **清单与约定无效的衔接**（第 196 条、第 197 条）：第 196 条的豁免定性仅由四项清单构成要件
   决定，不因第 197 条所称期间约定而改变（`art196_exempt_independent_of_period_agreement`）；
   约定有效与否的判定两态穷尽（`art197_agreement_exhaustive`）。

## 具体算例

- **第 196 条第（二）项返还财产**：不动产物权返还与登记的动产物权返还均不适用诉讼时效，两者兼具亦不适用；
  非不动产物权且未登记的动产物权返还则不属该项豁免——是否登记直接决定该项豁免成立与否。
- **第 197 条第 1 款期间约定**：法定期间为 100 日时，未作约定（`none`）的期间依法律规定确定，约定延长至
  101 日（多 1 日）或者约定缩短至 99 日（少 1 日）的约定均无效，实际适用期间恒等于 100 日。
- **第 197 条第 2 款预先放弃**：预先放弃时效利益的归于无效，未预先放弃的不发生该无效问题。

建模边界：本模块不建模“停止侵害、排除妨碍、消除危险”各请求权的构成要件与事实认定（侵害、妨碍、
危险是否存在的个案判断）、不动产物权与登记的动产物权的登记效力与权利认定、抚养费/赡养费/扶养费
的数额与给付期间、第（四）项「依法」所指其他法律规范的具体内容、以及约定无效后的缔约过失或
返还后果——裁量事实由审理者认定。本模块不重复 `CivilTimeLimits.lean` 已建模的第 188 条（三年普通期间）、
第 192 条（届满抗辩与自愿履行）、第 195 条第 1 款（中断事由）与第 199 条（除斥期间）；其中法定期间长度以
`CivilTimeLimits.lean` 的日历口径输入，本模块仅就第 197 条约定无效作衔接核验。与同批
`prescription-suspension-window`（第 194 条中止）、`prescription-special-start`（第 190–191 条起算）
分工互补——本模块处理第 196 条清单与第 197 条约定无效，不处理中止、起算与届满规则。
-/

namespace CnLaw.Semantics.PrescriptionEnumLists

/-! ## 一、不适用诉讼时效的请求权类型（第 196 条） -/

/-- 第 196 条：“下列请求权不适用诉讼时效的规定：”八类请求权——（一）“请求停止侵害、排除妨碍、
消除危险”；（二）“不动产物权和登记的动产物权的权利人请求返还财产”；（三）“请求支付抚养费、
赡养费或者扶养费”；（四）“依法不适用诉讼时效的其他请求权”。 -/
inductive ExemptClaim where
  | stopInfringement
  | removeObstruction
  | eliminateDanger
  | returnProperty
  | childSupport
  | maintenance
  | familySupport
  | otherStatutory
  deriving Repr, DecidableEq

/-- 第 196 条四项清单：侵害防止、返还财产、身份给付、其他依法。 -/
inductive ExemptCategory where
  | injunction
  | property
  | support
  | other
  deriving Repr, DecidableEq

/-- 第 196 条：八类请求权归入四项清单之一。 -/
def categoryOf (c : ExemptClaim) : ExemptCategory :=
  match c with
  | .stopInfringement | .removeObstruction | .eliminateDanger => .injunction
  | .returnProperty => .property
  | .childSupport | .maintenance | .familySupport => .support
  | .otherStatutory => .other

/-- 第 196 条：请求权案件输入——请求权类型；第（二）项返还财产请求权的客体是否不动产物权、
是否登记的动产物权；第（四）项其他请求权是否有「依法」的法律依据。 -/
structure ExemptionCase where
  claim : ExemptClaim
  isRealPropertyRight : Bool
  isRegisteredMovableRight : Bool
  statutoryBasis : Bool
  deriving Repr, DecidableEq

/-- 演示用：请求权豁免案件输入的构造（请求权类型与三项要件事实）。 -/
def exemptionCase (k : ExemptClaim) (r m b : Bool) : ExemptionCase :=
  { claim := k, isRealPropertyRight := r, isRegisteredMovableRight := m, statutoryBasis := b }

/-- 《民法典》第 196 条：“下列请求权不适用诉讼时效的规定：”
（一）“请求停止侵害、排除妨碍、消除危险”；（二）“不动产物权和登记的动产物权的权利人请求返还财产”；
（三）“请求支付抚养费、赡养费或者扶养费”；（四）“依法不适用诉讼时效的其他请求权”。
据此，请求权不适用诉讼时效的两态判定：第（一）（三）项各类一律不适用；第（二）项以不动产物权
或者登记的动产物权为要件；第（四）项以另有法律依据为要件。 -/
def exemptFromLimitation (c : ExemptionCase) : Bool :=
  match c.claim with
  | .stopInfringement | .removeObstruction | .eliminateDanger => true
  | .returnProperty => c.isRealPropertyRight || c.isRegisteredMovableRight
  | .childSupport | .maintenance | .familySupport => true
  | .otherStatutory => c.statutoryBasis

/-! ## 二、四项清单的归类穷尽与互斥（第 196 条） -/

/-- 第 196 条：某一清单项下的请求权类型数（八项请求权按四项清单计数）。 -/
def categorySize (cat : ExemptCategory) : Nat :=
  (if categoryOf .stopInfringement = cat then 1 else 0) +
  (if categoryOf .removeObstruction = cat then 1 else 0) +
  (if categoryOf .eliminateDanger = cat then 1 else 0) +
  (if categoryOf .returnProperty = cat then 1 else 0) +
  (if categoryOf .childSupport = cat then 1 else 0) +
  (if categoryOf .maintenance = cat then 1 else 0) +
  (if categoryOf .familySupport = cat then 1 else 0) +
  (if categoryOf .otherStatutory = cat then 1 else 0)

/-- 第 196 条：四项清单的请求权类型数分别为 3、1、3、1，合计 8——归类穷尽且互斥。 -/
theorem art196_category_sizes_conserved :
    categorySize .injunction = 3 ∧ categorySize .property = 1 ∧
    categorySize .support = 3 ∧ categorySize .other = 1 ∧
    categorySize .injunction + categorySize .property + categorySize .support + categorySize .other = 8 := by
  simp [categorySize, categoryOf]

/-- 第 196 条第（一）项：停止侵害、排除妨碍、消除危险三类请求权一律不适用诉讼时效，
与客体属性及法律依据无关。 -/
theorem art196_injunction_like_always_exempt (r m b : Bool) :
    exemptFromLimitation (exemptionCase .stopInfringement r m b) = true ∧
    exemptFromLimitation (exemptionCase .removeObstruction r m b) = true ∧
    exemptFromLimitation (exemptionCase .eliminateDanger r m b) = true := by
  simp [exemptFromLimitation, exemptionCase]

/-- 第 196 条第（三）项：抚养费、赡养费、扶养费请求权一律不适用诉讼时效，
与客体属性及法律依据无关。 -/
theorem art196_support_always_exempt (r m b : Bool) :
    exemptFromLimitation (exemptionCase .childSupport r m b) = true ∧
    exemptFromLimitation (exemptionCase .maintenance r m b) = true ∧
    exemptFromLimitation (exemptionCase .familySupport r m b) = true := by
  simp [exemptFromLimitation, exemptionCase]

/-! ## 三、返还财产请求权的登记要件（第 196 条第（二）项） -/

/-- 第 196 条第（二）项：“不动产物权和登记的动产物权的权利人请求返还财产”不适用诉讼时效——
以不动产物权或者登记的动产物权为充要条件。 -/
theorem art196_property_return_iff (r m b : Bool) :
    exemptFromLimitation (exemptionCase .returnProperty r m b) = true ↔ (r || m) = true := by
  simp [exemptFromLimitation, exemptionCase]

/-- 第 196 条第（二）项四种情形具体算例：不动产物权、登记的动产物权均不适用时效；非不动产物权
且未登记的动产物权不适用该项豁免；两者兼具亦不适用时效。 -/
theorem art196_property_return_cliff_concrete :
    exemptFromLimitation (exemptionCase .returnProperty true false false) = true ∧
    exemptFromLimitation (exemptionCase .returnProperty false true false) = true ∧
    exemptFromLimitation (exemptionCase .returnProperty false false false) = false ∧
    exemptFromLimitation (exemptionCase .returnProperty true true false) = true := by
  decide

/-- 第 196 条第（二）项：非不动产物权且未登记的动产物权返还请求，不适用该项豁免。 -/
theorem art196_unregistered_movable_not_exempt (b : Bool) :
    exemptFromLimitation (exemptionCase .returnProperty false false b) = false := by
  simp [exemptFromLimitation, exemptionCase]

/-! ## 四、其他依法请求权的「依法」要件（第 196 条第（四）项） -/

/-- 第 196 条第（四）项：“依法不适用诉讼时效的其他请求权”——以另有法律依据为充要条件。 -/
theorem art196_other_statutory_iff (r m b : Bool) :
    exemptFromLimitation (exemptionCase .otherStatutory r m b) = true ↔ b = true := by
  simp [exemptFromLimitation, exemptionCase]

/-- 第 196 条第（四）项：无「依法」法律依据的其他请求权，不适用该项豁免。 -/
theorem art196_other_statutory_no_basis_not_exempt (r m : Bool) :
    exemptFromLimitation (exemptionCase .otherStatutory r m false) = false := by
  simp [exemptFromLimitation, exemptionCase]

/-! ## 五、第 196 条全称充要条件与四类逐个判定（第 196 条） -/

/-- 第 196 条全称充要条件：请求权不适用诉讼时效，当且仅当属于第（一）项三类、或属于第（二）项
且为不动产物权或者登记的动产物权、或属于第（三）项三类、或属于第（四）项且有法律依据。 -/
theorem art196_exemption_iff (c : ExemptionCase) :
    exemptFromLimitation c = true ↔
      (c.claim = .stopInfringement ∨ c.claim = .removeObstruction ∨ c.claim = .eliminateDanger) ∨
      (c.claim = .returnProperty ∧
        (c.isRealPropertyRight = true ∨ c.isRegisteredMovableRight = true)) ∨
      (c.claim = .childSupport ∨ c.claim = .maintenance ∨ c.claim = .familySupport) ∨
      (c.claim = .otherStatutory ∧ c.statutoryBasis = true) := by
  obtain ⟨claim, r, m, b⟩ := c
  cases claim <;> simp [exemptFromLimitation, Bool.or_eq_true]

/-- 第 196 条四类请求权逐个判定具体算例：停止侵害、排除妨碍、消除危险、不动产物权返还、未登记动产返还、
抚养费、赡养费、扶养费、其他依法（有依据/无依据）逐类判定，覆盖四项清单。 -/
theorem art196_exemption_decision_concrete :
    exemptFromLimitation (exemptionCase .stopInfringement false false false) = true ∧
    exemptFromLimitation (exemptionCase .removeObstruction false false false) = true ∧
    exemptFromLimitation (exemptionCase .eliminateDanger false false false) = true ∧
    exemptFromLimitation (exemptionCase .returnProperty true false false) = true ∧
    exemptFromLimitation (exemptionCase .returnProperty false false false) = false ∧
    exemptFromLimitation (exemptionCase .childSupport false false false) = true ∧
    exemptFromLimitation (exemptionCase .maintenance false false false) = true ∧
    exemptFromLimitation (exemptionCase .familySupport false false false) = true ∧
    exemptFromLimitation (exemptionCase .otherStatutory false false true) = true ∧
    exemptFromLimitation (exemptionCase .otherStatutory false false false) = false := by
  decide

/-! ## 六、时效期间约定的无效（第 197 条第 1 款） -/

/-- 第 197 条第 1 款案件输入：法定期间长度（日，取自 `CivilTimeLimits.lean` 日历口径）、
当事人约定的期间长度（`none` 表示未约定）、以及是否预先放弃诉讼时效利益。 -/
structure AgreementCase where
  statutoryPeriod : Nat
  agreedLength : Option Nat
  advanceWaiver : Bool
  deriving Repr, DecidableEq

/-- 演示用：时效期间约定案件输入的构造。 -/
def agreementCase (sp : Nat) (al : Option Nat) (aw : Bool) : AgreementCase :=
  { statutoryPeriod := sp, agreedLength := al, advanceWaiver := aw }

/-- 《民法典》第 197 条第 1 款：“诉讼时效的期间、计算方法以及中止、中断的事由由法律规定，
当事人约定无效。” 约定延长——约定期限长于法定期限。 -/
def isExtension (c : AgreementCase) : Bool :=
  match c.agreedLength with
  | none => false
  | some n => c.statutoryPeriod < n

/-- 《民法典》第 197 条第 1 款：“诉讼时效的期间、计算方法以及中止、中断的事由由法律规定，
当事人约定无效。” 约定缩短——约定期限短于法定期限。 -/
def isShortening (c : AgreementCase) : Bool :=
  match c.agreedLength with
  | none => false
  | some n => n < c.statutoryPeriod

/-- 《民法典》第 197 条第 1 款：“诉讼时效的期间、计算方法以及中止、中断的事由由法律规定，
当事人约定无效。” 约定有效当且仅当未作约定；约定延长或者缩短的，约定无效。 -/
def periodAgreementValid (c : AgreementCase) : Bool := c.agreedLength.isNone

/-- 《民法典》第 197 条第 1 款：“诉讼时效的期间、计算方法以及中止、中断的事由由法律规定，
当事人约定无效。” 实际适用的期间长度——约定无效，期间仍依法律规定确定。 -/
def effectivePeriod (c : AgreementCase) : Nat := c.statutoryPeriod

/-- 第 197 条第 1 款：约定有效当且仅当未作约定；约定延长或者缩短的，约定无效。 -/
theorem art197_agreement_iff (c : AgreementCase) :
    periodAgreementValid c = true ↔ c.agreedLength = none := by
  obtain ⟨statutoryPeriod, agreedLength, advanceWaiver⟩ := c
  cases agreedLength <;> simp [periodAgreementValid]

/-- 第 197 条第 1 款：约定延长（约定期限长于法定期限）的，约定无效。 -/
theorem art197_extension_invalid (c : AgreementCase) (h : isExtension c = true) :
    periodAgreementValid c = false := by
  obtain ⟨statutoryPeriod, agreedLength, advanceWaiver⟩ := c
  cases agreedLength with
  | none => simp [isExtension] at h
  | some n => simp [periodAgreementValid]

/-- 第 197 条第 1 款：约定缩短（约定期限短于法定期限）的，约定无效。 -/
theorem art197_shortening_invalid (c : AgreementCase) (h : isShortening c = true) :
    periodAgreementValid c = false := by
  obtain ⟨statutoryPeriod, agreedLength, advanceWaiver⟩ := c
  cases agreedLength with
  | none => simp [isShortening] at h
  | some n => simp [periodAgreementValid]

/-- 第 197 条第 1 款约定延长与缩短两态无效具体算例：法定期间 100 日，未约定（`none`）有效；
约定 101 日（延长）无效；约定 99 日（缩短）无效；并核验延长、缩短的认定与未约定时两者
均不成立。 -/
theorem art197_extension_shortening_cliff_concrete :
    periodAgreementValid (agreementCase 100 none false) = true ∧
    periodAgreementValid (agreementCase 100 (some 101) false) = false ∧
    periodAgreementValid (agreementCase 100 (some 99) false) = false ∧
    isExtension (agreementCase 100 (some 101) false) = true ∧
    isShortening (agreementCase 100 (some 99) false) = true ∧
    isExtension (agreementCase 100 none false) = false ∧
    isShortening (agreementCase 100 none false) = false := by
  decide

/-- 第 197 条第 1 款守恒：无论当事人是否约定延长或者缩短，实际适用的期间长度恒等于法定期间。 -/
theorem art197_effective_period_conserved (c : AgreementCase) :
    effectivePeriod c = c.statutoryPeriod := rfl

/-- 第 197 条第 1 款不变性：将约定长度改为任意日数，实际适用期间长度不变。 -/
theorem art197_effective_period_invariant (c : AgreementCase) (n : Nat) :
    effectivePeriod { c with agreedLength := some n } = effectivePeriod c := rfl

/-- 第 197 条第 1 款：任一约定案件必居其一且仅居其一——未约定而约定有效，或者已有约定而
约定无效（约定延长、缩短或者与法定期间相同的，均属约定，均无效）。 -/
theorem art197_agreement_exhaustive (c : AgreementCase) :
    (c.agreedLength = none ∧ periodAgreementValid c = true) ∨
    (c.agreedLength.isSome ∧ periodAgreementValid c = false) := by
  obtain ⟨statutoryPeriod, agreedLength, advanceWaiver⟩ := c
  cases agreedLength with
  | none => left; simp [periodAgreementValid]
  | some n => right; simp [periodAgreementValid]

/-! ## 七、预先放弃时效利益的无效（第 197 条第 2 款） -/

/-- 《民法典》第 197 条第 2 款：“当事人对诉讼时效利益的预先放弃无效。”
预先放弃的，无效（`false`）；未预先放弃的，不发生该无效问题（`true`）。 -/
def advanceWaiverValid (c : AgreementCase) : Bool := !c.advanceWaiver

/-- 第 197 条第 2 款：预先放弃时效利益的效力——当且仅当未预先放弃而有效。 -/
theorem art197_advance_waiver_iff (c : AgreementCase) :
    advanceWaiverValid c = true ↔ c.advanceWaiver = false := by
  obtain ⟨statutoryPeriod, agreedLength, advanceWaiver⟩ := c
  cases advanceWaiver <;> simp [advanceWaiverValid]

/-- 第 197 条第 2 款两态具体算例：预先放弃的无效，未预先放弃的有效。 -/
theorem art197_advance_waiver_concrete :
    advanceWaiverValid (agreementCase 100 none true) = false ∧
    advanceWaiverValid (agreementCase 100 none false) = true := by
  decide

/-! ## 八、第 196 条清单与第 197 条约定无效的衔接 -/

/-- 第 196、197 条联合案件：请求权豁免定性（第 196 条）与期间约定（第 197 条）并存。 -/
structure PrescriptionCase where
  exemption : ExemptionCase
  agreement : AgreementCase
  deriving Repr, DecidableEq

/-- 第 196 条与第 197 条衔接：第 196 条的豁免定性仅由四项清单构成要件决定，不因第 197 条所称
期间约定（延长或缩短）而改变。 -/
theorem art196_exempt_independent_of_period_agreement (p : PrescriptionCase) (n : Nat) :
    exemptFromLimitation p.exemption =
      exemptFromLimitation ({ p with agreement := { p.agreement with agreedLength := some n } }).exemption := by
  simp

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 196/197 条
四类请求权逐个判定与约定延长/缩短两态无效算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第196/197条不适用诉讼时效的四类请求权清单与约定无效"
  IO.println s!"    - 第196条四类逐个判定(停止侵害/排除妨碍/消除危险/不动产物权返还/未登记动产返还/抚养费/赡养费/扶养费/其他依法有据/其他依法无据): {repr (exemptFromLimitation (exemptionCase .stopInfringement false false false))} / {repr (exemptFromLimitation (exemptionCase .removeObstruction false false false))} / {repr (exemptFromLimitation (exemptionCase .eliminateDanger false false false))} / {repr (exemptFromLimitation (exemptionCase .returnProperty true false false))} / {repr (exemptFromLimitation (exemptionCase .returnProperty false false false))} / {repr (exemptFromLimitation (exemptionCase .childSupport false false false))} / {repr (exemptFromLimitation (exemptionCase .maintenance false false false))} / {repr (exemptFromLimitation (exemptionCase .familySupport false false false))} / {repr (exemptFromLimitation (exemptionCase .otherStatutory false false true))} / {repr (exemptFromLimitation (exemptionCase .otherStatutory false false false))}"
  IO.println s!"    - 第196条第(二)项四种情形(不动产/登记动产): {repr (exemptFromLimitation (exemptionCase .returnProperty true false false))} / {repr (exemptFromLimitation (exemptionCase .returnProperty false true false))} / {repr (exemptFromLimitation (exemptionCase .returnProperty false false false))} / {repr (exemptFromLimitation (exemptionCase .returnProperty true true false))}"
  IO.println s!"    - 第197条约定延长/缩短两态(法定100日; none/101日/99日): {repr (periodAgreementValid (agreementCase 100 none false))} / {repr (periodAgreementValid (agreementCase 100 (some 101) false))} / {repr (periodAgreementValid (agreementCase 100 (some 99) false))} ; 实际期间恒等于法定: {repr (effectivePeriod (agreementCase 100 (some 101) false))}"
  IO.println s!"    - 第197条预先放弃两态(预先放弃 vs 未预先放弃): {repr (advanceWaiverValid (agreementCase 100 none true))} / {repr (advanceWaiverValid (agreementCase 100 none false))}"

end CnLaw.Semantics.PrescriptionEnumLists
