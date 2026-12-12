import Init

/-!
# CnLaw.Semantics.CustodyAgePrinciples — 《民法典》离婚后子女抚养年龄分期原则语义建模与守恒证明

本模块依据《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）婚姻家庭编第 1084 条
（语料来源：`corpus/civil_code_family.md` 第 211–215 行）进行正面语义核验；条款编号以阿拉伯数字简称指代语料汉字条号。

计量口径：子女年龄以已满整周岁数 `Option Nat` 表示（`none` 表示年龄事实尚未查明，不作静默归零），
按两周岁（`2`）与八周岁（`8`）划分为三个法定年龄阶段：不满两周岁（`age < 2`）、已满两周岁且不满八周岁（`2 ≤ age < 8`）、
已满八周岁（`8 ≤ age`）。

## 核验要点

1. **父母子女关系与权利义务不因离婚消除**（第 1084 条第 1、2 款）：“父母与子女间的关系，不因父母离婚而消除。离婚后，子女无论由父或者母直接抚养，仍是父母双方的子女。”且“离婚后，父母对于子女仍有抚养、教育、保护的权利和义务。”经证明，无论父母是否离婚及由父或母直接抚养，上述身份关系与抚养、教育、保护权义均恒常存续。
2. **三段法定年龄分期守恒与互斥**（第 1084 条第 3 款）：“离婚后，不满两周岁的子女，以由母亲直接抚养为原则。已满两周岁的子女，父母双方对抚养问题协议不成的，由人民法院根据双方的具体情况，按照最有利于未成年子女的原则判决。子女已满八周岁的，应当尊重其真实意愿。”经证明，任意整周岁子女必然且唯一落入三段年龄分期之一（分期指示和恒为 1），且不满两周岁母亲直接抚养原则与已满八周岁尊重真实意愿两项要件严格互斥。
3. **年龄未查明分支**（`Option Nat`）：经证明，当 `childAgeYears = none` 时，结果归入年龄未查明状态，三项年龄相关适用规则均不触发。
4. **具体算例**：1 周岁子女适用由母亲直接抚养原则；2 周岁子女仅大 1 岁即不再适用该原则，父母协议不成时转由人民法院按最有利于未成年子女的原则判决。7 周岁子女父母协议不成时仅由法院按最有利于未成年子女的原则判决；8 周岁子女仅大 1 岁即同时触发应当尊重其真实意愿的法定要求。

## 建模边界与分工声明

建模边界：本模块不建模母亲存在不宜直接抚养的例外情形（《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》第 44 条等）、
双方的具体情况及最有利于未成年子女原则的综合裁量因素、子女真实意愿的查明方式与表达能力核验，以及第 1085 条抚养费负担数额与第 1086 条探望权——上述裁量事实由审理者认定。

分工声明：与既有 `CnLaw/Semantics/CivilCommercial/Family/DivorceRegistration.lean`（第 1076–1078 条登记离婚）、
`CnLaw/Semantics/CivilCommercial/Family/DivorceCoolingOff.lean`（第 1077 条离婚冷静期）及
`CnLaw/Semantics/CivilCommercial/Family/DivorceLitigation.lean`（第 1079–1082 条诉讼离婚）条文不重叠、功能互补：
上述模块建模离婚程序与离婚请求权，本模块专注离婚后第 1084 条的子女抚养年龄分期原则。
-/

namespace CnLaw.Semantics.CustodyAgePrinciples

/-! ## 一、核心数据结构与年龄分期规则（第 1084 条） -/

/-- 第 1084 条第 3 款第一年龄标准：两周岁。 -/
def infantAgeLimit : Nat := 2

/-- 第 1084 条第 3 款第二年龄标准：八周岁。 -/
def wishRespectAgeLimit : Nat := 8

/-- 直接抚养方（父或母）。 -/
inductive CustodyHolder where
  | mother
  | father
  deriving Repr, DecidableEq

/-- 第 1084 条第 3 款三段法定年龄分期。 -/
inductive AgeTier where
  | underTwo
  | twoToSeven
  | eightOrOlder
  deriving Repr, DecidableEq

/-- 第 1084 条第 3 款抚养适用规则分类。 -/
inductive CustodyRule where
  | ageUnknown
  | motherDirectPrinciple
  | agreementControls
  | courtBestInterestOnly
  | agreementWithChildWish
  | courtBestInterestWithChildWish
  deriving Repr, DecidableEq

/-- 第 1084 条离婚后子女抚养案情输入（子女周岁采用 `Option Nat`）。 -/
structure CustodyCase where
  childAgeYears : Option Nat
  parentsAgreed : Bool
  divorced : Bool
  directCustodian : CustodyHolder
  deriving Repr, DecidableEq

/-- 父母子女关系不因离婚而消除（第 1084 条第 1 款）：“父母与子女间的关系，不因父母离婚而消除。离婚后，子女无论由父或者母直接抚养，仍是父母双方的子女。” -/
def parentChildRelationPersists (_c : CustodyCase) : Bool := true

/-- 父母抚养教育保护权义存续（第 1084 条第 2 款）：“离婚后，父母对于子女仍有抚养、教育、保护的权利和义务。” -/
def bothParentsRetainDuties (_c : CustodyCase) : Bool := true

/-- 整周岁三段年龄分期函数（第 1084 条第 3 款）。 -/
def classifyAgeTier (age : Nat) : AgeTier :=
  if age < infantAgeLimit then
    .underTwo
  else if age < wishRespectAgeLimit then
    .twoToSeven
  else
    .eightOrOlder

/-- 三段年龄分期指示和（用于证明任意年龄归类互斥且穷尽）。 -/
def tierIndicatorSum (age : Nat) : Nat :=
  (if classifyAgeTier age == .underTwo then 1 else 0) +
  (if classifyAgeTier age == .twoToSeven then 1 else 0) +
  (if classifyAgeTier age == .eightOrOlder then 1 else 0)

/-- 不满两周岁母亲直接抚养原则判定（第 1084 条第 3 款前句）：“离婚后，不满两周岁的子女，以由母亲直接抚养为原则。” -/
def isMotherDirectPrinciple (age : Option Nat) : Bool :=
  match age with
  | none => false
  | some a => decide (a < infantAgeLimit)

/-- 协议不成由法院按最有利于未成年子女原则判决判定（第 1084 条第 3 款中句）：“已满两周岁的子女，父母双方对抚养问题协议不成的，由人民法院根据双方的具体情况，按照最有利于未成年子女的原则判决。” -/
def requiresCourtBestInterest (c : CustodyCase) : Bool :=
  match c.childAgeYears with
  | none => false
  | some a => decide (infantAgeLimit ≤ a) && !c.parentsAgreed

/-- 已满八周岁应当尊重其真实意愿判定（第 1084 条第 3 款后句）：“子女已满八周岁的，应当尊重其真实意愿。” -/
def mustRespectChildWish (age : Option Nat) : Bool :=
  match age with
  | none => false
  | some a => decide (wishRespectAgeLimit ≤ a)

/-- 第 1084 条第 3 款离婚后子女抚养适用规则综合判定。 -/
def resolveCustodyRule (c : CustodyCase) : CustodyRule :=
  match c.childAgeYears with
  | none => .ageUnknown
  | some a =>
    if a < infantAgeLimit then
      .motherDirectPrinciple
    else if a < wishRespectAgeLimit then
      if c.parentsAgreed then .agreementControls else .courtBestInterestOnly
    else
      if c.parentsAgreed then .agreementWithChildWish else .courtBestInterestWithChildWish

/-! ## 二、关系不变量与年龄分期守恒定理（第 1084 条第 1–3 款） -/

/-- 父母子女关系与权义不变量（第 1084 条第 1、2 款）：无论父母是否离婚及由父或母直接抚养，身份关系与抚养教育保护权义恒常存续。 -/
theorem art1084_relation_invariant_under_divorce_and_custodian (c : CustodyCase) :
    parentChildRelationPersists c = true ∧ bothParentsRetainDuties c = true := by
  exact ⟨rfl, rfl⟩

/-- 三段年龄分期守恒定理（第 1084 条第 3 款）：对任意整周岁数 `age`，三段年龄分期的指示和恒等于 1（穷尽且互斥）。 -/
theorem art1084_age_tier_partition_conserved (age : Nat) :
    tierIndicatorSum age = 1 := by
  unfold tierIndicatorSum classifyAgeTier
  by_cases h1 : age < infantAgeLimit
  · simp [h1]
  · by_cases h2 : age < wishRespectAgeLimit
    · simp [h1, h2]
    · simp [h1, h2]

/-- 不满两周岁分期充要条件：归入 `underTwo` 当且仅当 `a < 2`。 -/
theorem art1084_under_two_iff (a : Nat) :
    classifyAgeTier a = .underTwo ↔ a < infantAgeLimit := by
  unfold classifyAgeTier
  by_cases h1 : a < infantAgeLimit
  · simp [h1]
  · by_cases h2 : a < wishRespectAgeLimit
    · simp [h1, h2]
    · simp [h1, h2]

/-- 二至七周岁分期充要条件：归入 `twoToSeven` 当且仅当 `2 ≤ a ∧ a < 8`。 -/
theorem art1084_two_to_seven_iff (a : Nat) :
    classifyAgeTier a = .twoToSeven ↔ infantAgeLimit ≤ a ∧ a < wishRespectAgeLimit := by
  unfold classifyAgeTier
  by_cases h1 : a < infantAgeLimit
  · simp [h1]; omega
  · by_cases h2 : a < wishRespectAgeLimit
    · simp [h1, h2]; omega
    · simp [h1, h2]

/-- 已满八周岁分期充要条件：归入 `eightOrOlder` 当且仅当 `8 ≤ a`。 -/
theorem art1084_eight_or_older_iff (a : Nat) :
    classifyAgeTier a = .eightOrOlder ↔ wishRespectAgeLimit ≤ a := by
  unfold classifyAgeTier
  by_cases h1 : a < infantAgeLimit
  · simp [h1]
    simp only [infantAgeLimit, wishRespectAgeLimit] at h1 ⊢
    omega
  · by_cases h2 : a < wishRespectAgeLimit
    · simp [h1, h2]
    · simp [h1, h2]; omega

/-! ## 三、空值分支与各年龄分期适用规则定理（第 1084 条第 3 款） -/

/-- 年龄未查明分支（`childAgeYears = none`）：子女年龄缺失时返回年龄未查明，三项年龄分期要件均不触发。 -/
theorem art1084_age_none_unknown (c : CustodyCase)
    (h : c.childAgeYears = none) :
    resolveCustodyRule c = .ageUnknown ∧
    isMotherDirectPrinciple c.childAgeYears = false ∧
    mustRespectChildWish c.childAgeYears = false ∧
    requiresCourtBestInterest c = false := by
  simp [resolveCustodyRule, isMotherDirectPrinciple, mustRespectChildWish, requiresCourtBestInterest, h]

/-- 母亲直接抚养原则充要条件（第 1084 条第 3 款前句）：适用该原则当且仅当子女不满两周岁。 -/
theorem art1084_mother_principle_iff (a : Nat) :
    isMotherDirectPrinciple (some a) = true ↔ a < infantAgeLimit := by
  simp [isMotherDirectPrinciple]

/-- 法院按最有利于未成年子女原则判决充要条件（第 1084 条第 3 款中句）：须子女已满两周岁且父母双方协议不成。 -/
theorem art1084_court_best_interest_iff (c : CustodyCase) :
    requiresCourtBestInterest c = true ↔
      ∃ a, c.childAgeYears = some a ∧ infantAgeLimit ≤ a ∧ c.parentsAgreed = false := by
  cases c with
  | mk age agreed div cust =>
    cases age <;> cases agreed <;> simp [requiresCourtBestInterest]

/-- 尊重真实意愿充要条件（第 1084 条第 3 款后句）：应当尊重子女真实意愿当且仅当子女已满八周岁。 -/
theorem art1084_respect_wish_iff (a : Nat) :
    mustRespectChildWish (some a) = true ↔ wishRespectAgeLimit ≤ a := by
  simp [mustRespectChildWish]

/-- 母亲直接抚养原则与尊重真实意愿互斥定理：任一子女不可能同时满足不满两周岁与已满八周岁。 -/
theorem art1084_mother_principle_and_wish_disjoint (age : Option Nat) :
    ¬(isMotherDirectPrinciple age = true ∧ mustRespectChildWish age = true) := by
  cases age with
  | none => simp [isMotherDirectPrinciple]
  | some a =>
    intro ⟨h1, h2⟩
    have hlt : a < 2 := of_decide_eq_true h1
    have hge : 8 ≤ a := of_decide_eq_true h2
    omega

/-- 不满两周岁规则定性：子女不满两周岁时，综合判定为由母亲直接抚养为原则。 -/
theorem art1084_resolve_under_two (c : CustodyCase) (a : Nat)
    (hage : c.childAgeYears = some a) (hlt : a < infantAgeLimit) :
    resolveCustodyRule c = .motherDirectPrinciple := by
  simp [resolveCustodyRule, hage, hlt]

/-- 二至七周岁协议不成规则定性：子女已满两周岁不满八周岁且父母协议不成时，由人民法院按最有利于未成年子女的原则判决。 -/
theorem art1084_resolve_two_to_seven_no_agreement (c : CustodyCase) (a : Nat)
    (hage : c.childAgeYears = some a) (hge : infantAgeLimit ≤ a)
    (hlt : a < wishRespectAgeLimit) (hno : c.parentsAgreed = false) :
    resolveCustodyRule c = .courtBestInterestOnly := by
  have hnotlt : ¬(a < infantAgeLimit) := by omega
  simp [resolveCustodyRule, hage, hnotlt, hlt, hno]

/-- 已满八周岁协议不成规则定性：子女已满八周岁且父母协议不成时，由人民法院按最有利于未成年子女的原则判决并应当尊重其真实意愿。 -/
theorem art1084_resolve_eight_or_older_no_agreement (c : CustodyCase) (a : Nat)
    (hage : c.childAgeYears = some a) (hge : wishRespectAgeLimit ≤ a)
    (hno : c.parentsAgreed = false) :
    resolveCustodyRule c = .courtBestInterestWithChildWish := by
  have h1 : ¬(a < infantAgeLimit) := by
    simp [infantAgeLimit, wishRespectAgeLimit] at *; omega
  have h2 : ¬(a < wishRespectAgeLimit) := by omega
  simp [resolveCustodyRule, hage, h1, h2, hno]

/-! ## 四、两周岁与八周岁两侧的具体算例 -/

/-- 具体算例一（1 周岁与 2 周岁两侧）：1 周岁适用母亲直接抚养原则，2 周岁起协议不成转由法院按最有利于未成年子女原则判决。 -/
theorem art1084_age_one_vs_two_concrete :
    let cAge1 : CustodyCase := ⟨some 1, false, true, .mother⟩
    let cAge2NoAgree : CustodyCase := ⟨some 2, false, true, .father⟩
    let cAge2Agreed : CustodyCase := ⟨some 2, true, true, .father⟩
    classifyAgeTier 1 = .underTwo ∧
    isMotherDirectPrinciple cAge1.childAgeYears = true ∧
    requiresCourtBestInterest cAge1 = false ∧
    mustRespectChildWish cAge1.childAgeYears = false ∧
    resolveCustodyRule cAge1 = .motherDirectPrinciple ∧
    classifyAgeTier 2 = .twoToSeven ∧
    isMotherDirectPrinciple cAge2NoAgree.childAgeYears = false ∧
    requiresCourtBestInterest cAge2NoAgree = true ∧
    mustRespectChildWish cAge2NoAgree.childAgeYears = false ∧
    resolveCustodyRule cAge2NoAgree = .courtBestInterestOnly ∧
    requiresCourtBestInterest cAge2Agreed = false ∧
    resolveCustodyRule cAge2Agreed = .agreementControls := by
  decide

/-- 具体算例二（7 周岁与 8 周岁两侧及空值分支）：7 周岁不触发尊重真实意愿要件，8 周岁起无论协议与否均须尊重真实意愿；年龄缺失返回未查明。 -/
theorem art1084_age_seven_vs_eight_and_none_concrete :
    let cAge7NoAgree : CustodyCase := ⟨some 7, false, true, .mother⟩
    let cAge8NoAgree : CustodyCase := ⟨some 8, false, true, .father⟩
    let cAge8Agreed : CustodyCase := ⟨some 8, true, true, .father⟩
    let cAgeNone : CustodyCase := ⟨none, false, true, .mother⟩
    classifyAgeTier 7 = .twoToSeven ∧
    mustRespectChildWish cAge7NoAgree.childAgeYears = false ∧
    resolveCustodyRule cAge7NoAgree = .courtBestInterestOnly ∧
    classifyAgeTier 8 = .eightOrOlder ∧
    mustRespectChildWish cAge8NoAgree.childAgeYears = true ∧
    resolveCustodyRule cAge8NoAgree = .courtBestInterestWithChildWish ∧
    mustRespectChildWish cAge8Agreed.childAgeYears = true ∧
    resolveCustodyRule cAge8Agreed = .agreementWithChildWish ∧
    resolveCustodyRule cAgeNone = .ageUnknown ∧
    isMotherDirectPrinciple cAgeNone.childAgeYears = false ∧
    mustRespectChildWish cAgeNone.childAgeYears = false ∧
    requiresCourtBestInterest cAgeNone = false := by
  decide

/-- 演示输出。 -/
def demoOutput : IO Unit := do
  let c1 : CustodyCase := ⟨some 1, false, true, .mother⟩
  let c2 : CustodyCase := ⟨some 2, false, true, .father⟩
  let c7 : CustodyCase := ⟨some 7, false, true, .mother⟩
  let c8 : CustodyCase := ⟨some 8, false, true, .father⟩
  IO.println "=== 《民法典》第 1084 条离婚后子女抚养年龄分期原则 ==="
  IO.println s!"1 周岁（不满两周岁）: {repr (resolveCustodyRule c1)} / 尊重意愿={mustRespectChildWish c1.childAgeYears}"
  IO.println s!"2 周岁（已满两周岁、协议不成）: {repr (resolveCustodyRule c2)} / 尊重意愿={mustRespectChildWish c2.childAgeYears}"
  IO.println s!"7 周岁（不满八周岁、协议不成）: {repr (resolveCustodyRule c7)} / 尊重意愿={mustRespectChildWish c7.childAgeYears}"
  IO.println s!"8 周岁（已满八周岁、协议不成）: {repr (resolveCustodyRule c8)} / 尊重意愿={mustRespectChildWish c8.childAgeYears}"

end CnLaw.Semantics.CustodyAgePrinciples
