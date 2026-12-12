import Init

/-!
# CnLaw.Semantics.AdoptionAgeGap — 《民法典》收养人年龄要件、无配偶收养异性四十周岁年龄差与被收养人同意证明

本模块基于仓库已收录的官方固定语料：
- `corpus/civil_code_family.md`（《中华人民共和国民法典》，2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第 1098 条（第 277、287 行）、第 1102 条（第 299 行）、第 1104 条（第 303 行）。

计量口径：收养人与被收养人年龄均以周岁自然数承载，并以 `Option Nat` 表示（`none` 表示尚未查明，不静默归零）；被收养人同意以 `Option Bool` 承载（`none` 表示尚未征求或未查明）。依照《民法典》第 1259 条“以上”包括本数，年满三十周岁为 `adopterAge ≥ 30`，年龄相差四十周岁以上为 `adopteeAge + 40 ≤ adopterAge`，八周岁以上未成年人为 `adopteeAge ≥ 8`。条款编号以阿拉伯数字简称指代语料汉字条号。

## 核验要点与规范发现

1. **收养人年满三十周岁一般要件**（第 1098 条第 5 项）：“收养人应当同时具备下列条件：”与“（五）年满三十周岁。”经证明，未满 30 周岁者不满足一般收养年龄要件（`art1098_under_30_rejected`），任一方年龄为 `none` 时返回待核定而不静默归零（`art1098_adopter_age_none_undetermined`、`art1098_adoptee_age_none_undetermined`）。
2. **无配偶者收养异性子女年龄相差四十周岁以上**（第 1102 条）：“无配偶者收养异性子女的，收养人与被收养人的年龄应当相差四十周岁以上。”经证明，满足 40 周岁年龄差者必然年满 40 周岁从而自动覆盖第 1098 条第 5 项的 30 周岁一般要件，且满足被收养人年龄与年龄差之和恒等于收养人年龄的守恒关系（`art1102_gap_iff`、`art1102_gap_implies_adopter_ge_40_and_30`、`art1102_gap_conservation`）；有配偶者或收养同性子女者不受第 1102 条 40 周岁年龄差限制（`art1102_married_not_subject_to_40_gap`、`art1102_same_sex_not_subject_to_40_gap`）。
3. **双方自愿与八周岁以上被收养人同意要件**（第 1104 条）：“收养人收养与送养人送养，应当双方自愿。收养八周岁以上未成年人的，应当征得被收养人的同意。”经证明，收养人或送养人任一方不自愿即不成立（`art1104_requires_mutual_voluntariness`）；被收养人年满 8 周岁时，未征求同意（`none`）返回待核定、不同意（`some false`）不通过、同意（`some true`）方可通过，而未满 8 周岁时不以被收养人同意为要件（`art1104_age8_consent_none_undetermined`、`art1104_age8_consent_false_rejected`、`art1104_age8_consent_true_compliant`、`art1104_under_8_no_consent_needed`）。
4. **具体算例（30 周岁、40 周岁年龄差与 8 周岁同意各差 1 岁）**：
   - 有配偶收养 5 周岁异性儿童：收养人 29 周岁不通过，30 周岁即通过；无配偶收养 5 周岁异性儿童：收养人 44 周岁（相差 39 周岁）不通过，45 周岁（相差 40 周岁）即通过，而 44 周岁无配偶收养同性儿童或有配偶收养异性儿童均通过（`art1098_art1102_age_boundaries_concrete`）。
   - 被收养人 7 周岁时未征求同意仍通过，8 周岁时未征求同意返回待核定、不同意不通过、同意即通过；送养人不自愿时拦截，收养人年龄为 `none` 时返回待核定（`art1104_consent_and_none_concrete`）。

## 建模边界

建模边界：本模块严格限定于《民法典》第 1098 条第 5 项、第 1102 条及第 1104 条的年龄、年龄差与意思表示要件；不建模第 1098 条第 1 至 4 项的子女数量、抚养教育保护能力、医学疾病与违法犯罪记录审查，不建模第 1099 条收养三代以内旁系同辈血亲子女的例外、第 1103 条继父母收养继子女的例外，亦不建模第 1105 条向民政部门办理收养登记的程序要件——上述事项另行核验或由审理者认定。
-/

namespace CnLaw.Semantics.AdoptionAgeGap

/-! ## 一、核心数据结构（民法典第 1098、1102、1104 条） -/

/-- 收养年龄差与同意要件核验结论。 -/
inductive AdoptionVerdict where
  | insufficientData
  | lacksMutualVoluntariness
  | adopterUnder30
  | ageGapUnder40
  | lacksAdopteeConsent
  | compliant
  deriving DecidableEq, Repr

/-- 收养年龄、年龄差与同意核验案件要素（第 1098 条第 5 项、第 1102 条、第 1104 条）。 -/
structure AdoptionCase where
  /-- 收养人年龄（单位：周岁；none 表示尚未查明）。 -/
  adopterAgeYears : Option Nat
  /-- 被收养人年龄（单位：周岁；none 表示尚未查明）。 -/
  adopteeAgeYears : Option Nat
  /-- 收养人是否有配偶（false 表示无配偶者）。 -/
  adopterHasSpouse : Bool
  /-- 收养人与被收养人是否为异性。 -/
  isOppositeSex : Bool
  /-- 收养人是否自愿收养。 -/
  adopterWilling : Bool
  /-- 送养人是否自愿送养。 -/
  placerWilling : Bool
  /-- 被收养人是否同意被收养（none 表示尚未征求或未查明）。 -/
  adopteeConsent : Option Bool
  deriving DecidableEq, Repr

/-! ## 二、年龄差判定与综合核验函数 -/

/-- 第 1102 条年龄差核验：收养人与被收养人年龄相差四十周岁以上（含本数，采用加法避免自然数减法截断）。 -/
def meetsAgeGap40 (adopterAge adopteeAge : Nat) : Bool :=
  decide (adopteeAge + 40 ≤ adopterAge)

/-- 第 1098 条第 5 项、第 1102 条与第 1104 条综合核验：
    任一方年龄为 `none` 时返回待核定；收养人与送养人非双方自愿返回缺乏双方自愿；
    收养人未满 30 周岁返回未满三十周岁；无配偶者收养异性子女年龄差不足 40 周岁返回年龄差不足；
    收养 8 周岁以上未成年人须征得被收养人同意（`none` 返回待核定，`some false` 返回未经同意）。 -/
def evalAdoptionAgeAndConsent (c : AdoptionCase) : AdoptionVerdict :=
  match c.adopterAgeYears, c.adopteeAgeYears with
  | none, _ => .insufficientData
  | _, none => .insufficientData
  | some adopterAge, some adopteeAge =>
    if !(c.adopterWilling && c.placerWilling) then
      .lacksMutualVoluntariness
    else if adopterAge < 30 then
      .adopterUnder30
    else if !c.adopterHasSpouse && c.isOppositeSex && !meetsAgeGap40 adopterAge adopteeAge then
      .ageGapUnder40
    else if adopteeAge ≥ 8 then
      match c.adopteeConsent with
      | none => .insufficientData
      | some false => .lacksAdopteeConsent
      | some true => .compliant
    else
      .compliant

/-! ## 三、规则定理、年龄差守恒与蕴含证明（16 条公开定理） -/

/-- 收养人年龄尚未查明（`none`）时返回待核定，不静默归零。 -/
theorem art1098_adopter_age_none_undetermined (c : AdoptionCase)
    (h : c.adopterAgeYears = none) :
    evalAdoptionAgeAndConsent c = .insufficientData := by
  simp [evalAdoptionAgeAndConsent, h]

/-- 被收养人年龄尚未查明（`none`）时返回待核定，不静默归零。 -/
theorem art1098_adoptee_age_none_undetermined (c : AdoptionCase)
    (h : c.adopteeAgeYears = none) :
    evalAdoptionAgeAndConsent c = .insufficientData := by
  cases ha : c.adopterAgeYears <;> simp [evalAdoptionAgeAndConsent, ha, h]

/-- 第 1104 条前段双方自愿要件：收养人或送养人任一方不自愿时，恒返回缺乏双方自愿。 -/
theorem art1104_requires_mutual_voluntariness (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hnw : c.adopterWilling = false ∨ c.placerWilling = false) :
    evalAdoptionAgeAndConsent c = .lacksMutualVoluntariness := by
  rcases hnw with h1 | h2
  · simp [evalAdoptionAgeAndConsent, ha, he, h1]
  · simp [evalAdoptionAgeAndConsent, ha, he, h2]

/-- 第 1098 条第 5 项一般年龄要件：收养人未满 30 周岁时，不满足收养年龄条件。 -/
theorem art1098_under_30_rejected (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hlt : a < 30) :
    evalAdoptionAgeAndConsent c = .adopterUnder30 := by
  simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hlt]

/-- 第 1102 条四十周岁年龄差充要条件。 -/
theorem art1102_gap_iff (adopterAge adopteeAge : Nat) :
    meetsAgeGap40 adopterAge adopteeAge = true ↔ adopteeAge + 40 ≤ adopterAge := by
  simp [meetsAgeGap40]

/-- 四十周岁年龄差蕴含一般三十周岁要件：满足第 1102 条年龄差者，收养人必年满 40 周岁且必然满足第 1098 条第 5 项年满 30 周岁要件。 -/
theorem art1102_gap_implies_adopter_ge_40_and_30 (adopterAge adopteeAge : Nat)
    (h : meetsAgeGap40 adopterAge adopteeAge = true) :
    adopterAge ≥ 40 ∧ adopterAge ≥ 30 := by
  rw [art1102_gap_iff] at h
  omega

/-- 年龄差加法守恒定理（全称不变量）：满足 40 周岁年龄差时，被收养人年龄与年龄差之和恒等于收养人年龄且差值不低于 40。 -/
theorem art1102_gap_conservation (adopterAge adopteeAge : Nat)
    (h : meetsAgeGap40 adopterAge adopteeAge = true) :
    adopteeAge + (adopterAge - adopteeAge) = adopterAge ∧ adopterAge - adopteeAge ≥ 40 := by
  rw [art1102_gap_iff] at h
  omega

/-- 第 1102 条无配偶者收养异性子女年龄差不足拦截：年满 30 周岁但年龄差不足 40 周岁时，返回年龄差不足。 -/
theorem art1102_single_opposite_under_40_rejected (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hge30 : a ≥ 30)
    (hsingle : c.adopterHasSpouse = false)
    (hopp : c.isOppositeSex = true)
    (hshort : a < e + 40) :
    evalAdoptionAgeAndConsent c = .ageGapUnder40 := by
  have hnotlt : ¬ (a < 30) := by omega
  have hgap : meetsAgeGap40 a e = false := by
    simp [meetsAgeGap40]
    omega
  simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hsingle, hopp, hgap]

/-- 有配偶者不受第 1102 条四十周岁年龄差限制：年满 30 周岁、双方自愿且收养未满 8 周岁子女时即合规。 -/
theorem art1102_married_not_subject_to_40_gap (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hge30 : a ≥ 30)
    (hmarried : c.adopterHasSpouse = true)
    (hlt8 : e < 8) :
    evalAdoptionAgeAndConsent c = .compliant := by
  have hnotlt : ¬ (a < 30) := by omega
  have hnotge8 : ¬ (e ≥ 8) := by omega
  simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hmarried, hnotge8]

/-- 收养同性子女不受第 1102 条四十周岁年龄差限制：无配偶者年满 30 周岁、双方自愿且收养未满 8 周岁同性子女时即合规。 -/
theorem art1102_same_sex_not_subject_to_40_gap (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hge30 : a ≥ 30)
    (hsame : c.isOppositeSex = false)
    (hlt8 : e < 8) :
    evalAdoptionAgeAndConsent c = .compliant := by
  have hnotlt : ¬ (a < 30) := by omega
  have hnotge8 : ¬ (e ≥ 8) := by omega
  simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hsame, hnotge8]

/-- 第 1104 条后段八周岁以上同意未查明隔离：被收养人年满 8 周岁且同意为 `none` 时返回待核定。 -/
theorem art1104_age8_consent_none_undetermined (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hge30 : a ≥ 30)
    (hgapOk : c.adopterHasSpouse = true ∨ c.isOppositeSex = false ∨ meetsAgeGap40 a e = true)
    (hge8 : e ≥ 8)
    (hnone : c.adopteeConsent = none) :
    evalAdoptionAgeAndConsent c = .insufficientData := by
  have hnotlt : ¬ (a < 30) := by omega
  rcases hgapOk with hm | hs | hg
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hm, hge8, hnone]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hs, hge8, hnone]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hg, hge8, hnone]

/-- 第 1104 条后段八周岁以上未经同意拦截：被收养人年满 8 周岁且不同意时，返回未经被收养人同意。 -/
theorem art1104_age8_consent_false_rejected (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hge30 : a ≥ 30)
    (hgapOk : c.adopterHasSpouse = true ∨ c.isOppositeSex = false ∨ meetsAgeGap40 a e = true)
    (hge8 : e ≥ 8)
    (hno : c.adopteeConsent = some false) :
    evalAdoptionAgeAndConsent c = .lacksAdopteeConsent := by
  have hnotlt : ¬ (a < 30) := by omega
  rcases hgapOk with hm | hs | hg
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hm, hge8, hno]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hs, hge8, hno]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hg, hge8, hno]

/-- 第 1104 条后段八周岁以上征得同意通过：其余要件完备且被收养人同意时返回合规。 -/
theorem art1104_age8_consent_true_compliant (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hge30 : a ≥ 30)
    (hgapOk : c.adopterHasSpouse = true ∨ c.isOppositeSex = false ∨ meetsAgeGap40 a e = true)
    (hge8 : e ≥ 8)
    (hyes : c.adopteeConsent = some true) :
    evalAdoptionAgeAndConsent c = .compliant := by
  have hnotlt : ¬ (a < 30) := by omega
  rcases hgapOk with hm | hs | hg
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hm, hge8, hyes]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hs, hge8, hyes]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hg, hge8, hyes]

/-- 未满八周岁不以被收养人同意为要件：其余要件完备且被收养人未满 8 周岁时，无论同意字段取值如何均合规。 -/
theorem art1104_under_8_no_consent_needed (c : AdoptionCase) (a e : Nat)
    (ha : c.adopterAgeYears = some a)
    (he : c.adopteeAgeYears = some e)
    (hw1 : c.adopterWilling = true)
    (hw2 : c.placerWilling = true)
    (hge30 : a ≥ 30)
    (hgapOk : c.adopterHasSpouse = true ∨ c.isOppositeSex = false ∨ meetsAgeGap40 a e = true)
    (hlt8 : e < 8) :
    evalAdoptionAgeAndConsent c = .compliant := by
  have hnotlt : ¬ (a < 30) := by omega
  have hnotge8 : ¬ (e ≥ 8) := by omega
  rcases hgapOk with hm | hs | hg
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hm, hnotge8]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hs, hnotge8]
  · simp [evalAdoptionAgeAndConsent, ha, he, hw1, hw2, hnotlt, hg, hnotge8]

/-! ## 四、具体算例（decide 零公理核验） -/

/-- 具体算例一（30 周岁一般要件与 40 周岁年龄差各差 1 岁）：
    有配偶收养 5 周岁异性儿童时，收养人 29 周岁不通过、30 周岁即通过；
    无配偶收养 5 周岁异性儿童时，收养人 44 周岁（差 39 岁）不通过、45 周岁（差 40 岁）即通过；
    44 周岁无配偶收养 5 周岁同性儿童或有配偶收养 5 周岁异性儿童均通过。 -/
theorem art1098_art1102_age_boundaries_concrete :
    let married29 : AdoptionCase := ⟨some 29, some 5, true, true, true, true, none⟩
    let married30 : AdoptionCase := ⟨some 30, some 5, true, true, true, true, none⟩
    let singleOpp44 : AdoptionCase := ⟨some 44, some 5, false, true, true, true, none⟩
    let singleOpp45 : AdoptionCase := ⟨some 45, some 5, false, true, true, true, none⟩
    let singleSame44 : AdoptionCase := ⟨some 44, some 5, false, false, true, true, none⟩
    let marriedOpp44 : AdoptionCase := ⟨some 44, some 5, true, true, true, true, none⟩
    evalAdoptionAgeAndConsent married29 = .adopterUnder30 ∧
    evalAdoptionAgeAndConsent married30 = .compliant ∧
    evalAdoptionAgeAndConsent singleOpp44 = .ageGapUnder40 ∧
    evalAdoptionAgeAndConsent singleOpp45 = .compliant ∧
    evalAdoptionAgeAndConsent singleSame44 = .compliant ∧
    evalAdoptionAgeAndConsent marriedOpp44 = .compliant := by
  decide

/-- 具体算例二（8 周岁同意要件两侧各差 1 岁、双方自愿与 `none` 隔离）：
    收养人 50 周岁单身收养异性儿童时，被收养人 7 周岁未征求同意仍通过，
    8 周岁未征求同意返回待核定、不同意不通过、同意即通过；
    送养人不自愿时拦截；收养人年龄为 `none` 时返回待核定。 -/
theorem art1104_consent_and_none_concrete :
    let age7NoConsent : AdoptionCase := ⟨some 50, some 7, false, true, true, true, none⟩
    let age8None : AdoptionCase := ⟨some 50, some 8, false, true, true, true, none⟩
    let age8Refuse : AdoptionCase := ⟨some 50, some 8, false, true, true, true, some false⟩
    let age8Agree : AdoptionCase := ⟨some 50, some 8, false, true, true, true, some true⟩
    let placerUnwilling : AdoptionCase := ⟨some 50, some 8, false, true, true, false, some true⟩
    let missingAge : AdoptionCase := ⟨none, some 8, false, true, true, true, some true⟩
    evalAdoptionAgeAndConsent age7NoConsent = .compliant ∧
    evalAdoptionAgeAndConsent age8None = .insufficientData ∧
    evalAdoptionAgeAndConsent age8Refuse = .lacksAdopteeConsent ∧
    evalAdoptionAgeAndConsent age8Agree = .compliant ∧
    evalAdoptionAgeAndConsent placerUnwilling = .lacksMutualVoluntariness ∧
    evalAdoptionAgeAndConsent missingAge = .insufficientData := by
  decide

/-! ## 五、演示输出 -/

/-- 运行时演示输出。 -/
def demoOutput : IO Unit := do
  let s44 : AdoptionCase := ⟨some 44, some 5, false, true, true, true, none⟩
  let s45 : AdoptionCase := ⟨some 45, some 5, false, true, true, true, none⟩
  let a8no : AdoptionCase := ⟨some 50, some 8, false, true, true, true, some false⟩
  let a8ok : AdoptionCase := ⟨some 50, some 8, false, true, true, true, some true⟩
  IO.println "=== 民法典第 1098、1102、1104 条：收养年龄差与同意要件核验 ==="
  IO.println s!"无配偶 44 岁收养 5 岁异性子女 (差 39 岁): {repr (evalAdoptionAgeAndConsent s44)}"
  IO.println s!"无配偶 45 岁收养 5 岁异性子女 (差 40 岁): {repr (evalAdoptionAgeAndConsent s45)}"
  IO.println s!"无配偶 50 岁收养 8 岁异性子女 (未同意): {repr (evalAdoptionAgeAndConsent a8no)}"
  IO.println s!"无配偶 50 岁收养 8 岁异性子女 (已同意): {repr (evalAdoptionAgeAndConsent a8ok)}"

end CnLaw.Semantics.AdoptionAgeGap
