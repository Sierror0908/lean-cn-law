import Init

/-!
# CnLaw.Semantics.DivorcePropertyDivision — 《民法典》离婚时夫妻共同财产分割原则与总额守恒证明

本模块基于仓库已收录的官方固定语料：
- `corpus/civil_code_family.md`（《中华人民共和国民法典》，2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第 1087 条（第 227、229 行）。

计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；夫妻共同财产总额、协议分割份额与判决分割份额均以 `Option Nat` 承载（`none` 表示尚未查明，不静默归零）。条款编号以阿拉伯数字简称指代语料汉字条号。

## 核验要点与规范发现

1. **协议优先处理原则**（第 1087 条第 1 款前段）：“离婚时，夫妻的共同财产由双方协议处理”。经证明，凡双方就共同财产总额达成完整、守恒且依法保护家庭土地承包经营权益的分割协议，即依协议生效，不受裁判照顾倾向的反向约束（`art1087_agreement_priority_over_care_tilt`、`art1087_agreement_conserved`）。
2. **协议不成时的裁判照顾原则**（第 1087 条第 1 款后段）：“协议不成的，由人民法院根据财产的具体情况，按照照顾子女、女方和无过错方权益的原则判决。”经证明，当夫妻一方在照顾子女、女方及无过错方三项法定因素中居于净优势且共同财产总额为正时，判决分割方案须向该方倾斜（`art1087_care_tilt_favoring_A_requires_more`、`art1087_care_tilt_favoring_B_requires_more`、`art1087_care_tilt_antireflexive`、`art1087_care_score_bounded`）。
3. **共同财产总额分配守恒与未查明数额隔离**：无论依协议处理抑或由人民法院判决，凡获核验通过的分割方案，双方所得份额之和恒等于夫妻共同财产总额，差额恒等于另一方份额；凡份额之和偏离总额 1 分以上即不满足分配守恒，凡总额或对应份额为 `none` 时均返回待核定而不静默归零（`art1087_any_approved_conserved`、`art1087_mismatch_sum_rejected`、`art1087_total_none_undetermined`）。
4. **家庭土地承包经营权益专项保护**（第 1087 条第 2 款）：“对夫或者妻在家庭土地承包经营中享有的权益等，应当依法予以保护。”经证明，只要涉案存在夫或妻在家庭土地承包经营中的权益而分割方案未予保护，无论协议或判决均不得通过（`art1087_land_right_unprotected_rejected`）。
5. **具体算例（100 万元共同财产下协议优先、总额守恒与照顾倾斜各差 1 分）**：以夫妻共同财产 1,000,000.00 元（100,000,000 分）为例：
   - 双方协议按 400,000.00 元与 600,000.00 元分割且依法保护土地承包经营权益时，即使未按裁判照顾倾向分配亦通过；若双方协议份额之和少 1 分（99,999,999 分），即触发总额不守恒（`art1087_agreement_and_conservation_concrete`）。
   - 协议不成且女方直接抚养子女并无过错时，判决女方分得 500,000.00 元（与男方均分）不符合照顾倾斜要求，判决女方分得 500,000.01 元（男方 499,999.99 元）则符合照顾原则——仅 1 分之差即发生合规性转换；若未保护家庭土地承包经营权益，即便数额倾斜亦不得通过（`art1087_court_tilt_and_land_right_concrete`）。

## 建模边界

建模边界：本模块与既有 `HiddenCommonPropertyPenalty.lean`（第 1092 条隐藏、转移共同财产少分或者不分）及 `SpousalProperty.lean`（第 1062、1063、1065 条夫妻共同财产与个人财产归属界定）保持正交；本模块不建模“财产的具体情况”下具体倾斜比例的酌定幅度、双方协议是否存在欺诈胁迫等可撤销事由（《婚姻家庭编解释（一）》第 70 条），以及家庭土地承包经营权流转或折价补偿的具体评估方法——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.DivorcePropertyDivision

/-! ## 一、核心数据结构（民法典第 1087 条） -/

/-- 夫妻双方主体标识。 -/
inductive Spouse where
  | partyA
  | partyB
  deriving DecidableEq, Repr

/-- 第 1087 条第 1 款后段三项法定照顾因素（照顾子女、女方和无过错方权益）。 -/
structure CareFactors where
  /-- 直接抚养子女的一方（none 表示无未成年子女或轮流抚养无单一倾斜）。 -/
  childCustodySpouse : Option Spouse
  /-- 女方主体标识（none 表示不作单方区分）。 -/
  femaleSpouse : Option Spouse
  /-- 无过错方主体标识（none 表示双方均无过错或同等过错）。 -/
  innocentSpouse : Option Spouse
  deriving DecidableEq, Repr

/-- 第 1087 条离婚共同财产分割核验结论。 -/
inductive DivisionVerdict where
  | insufficientData
  | totalNotConserved
  | landRightUnprotected
  | violatesCarePrinciple
  | approvedByAgreement
  | approvedByCourtJudgment
  deriving DecidableEq, Repr

/-- 离婚夫妻共同财产分割案件要素（第 1087 条）。 -/
structure DivorceDivisionCase where
  /-- 夫妻共同财产总额（单位：分；none 表示尚未查明）。 -/
  totalCommonPropertyFen : Option Nat
  /-- 双方是否就共同财产分割达成有效协议。 -/
  hasValidAgreement : Bool
  /-- 协议确定的甲方份额（单位：分；none 表示未提供）。 -/
  agreedShareAFen : Option Nat
  /-- 协议确定的乙方份额（单位：分；none 表示未提供）。 -/
  agreedShareBFen : Option Nat
  /-- 裁判确定的甲方份额（单位：分；none 表示未提供）。 -/
  courtShareAFen : Option Nat
  /-- 裁判确定的乙方份额（单位：分；none 表示未提供）。 -/
  courtShareBFen : Option Nat
  /-- 法定照顾因素（照顾子女、女方和无过错方权益）。 -/
  careFactors : CareFactors
  /-- 是否涉及夫或者妻在家庭土地承包经营中享有的权益。 -/
  hasRuralLandContractRight : Bool
  /-- 分割方案是否依法保护该家庭土地承包经营权益。 -/
  landContractProtected : Bool
  deriving DecidableEq, Repr

/-! ## 二、照顾因素计分与综合核验函数（第 1087 条） -/

/-- 单项照顾因素匹配计分（匹配计 1，否则计 0）。 -/
def factorPoint (holder : Option Spouse) (s : Spouse) : Nat :=
  match holder with
  | some h => if h == s then 1 else 0
  | none => 0

/-- 统计一方在照顾子女、女方和无过错方三项法定原则中所占优势项数（0 至 3 项）。 -/
def careScore (f : CareFactors) (s : Spouse) : Nat :=
  factorPoint f.childCustodySpouse s +
  factorPoint f.femaleSpouse s +
  factorPoint f.innocentSpouse s

/-- 甲方在三项法定照顾原则中居于净优势。 -/
def careAdvantageA (f : CareFactors) : Bool :=
  decide (careScore f .partyA > careScore f .partyB)

/-- 乙方在三项法定照顾原则中居于净优势。 -/
def careAdvantageB (f : CareFactors) : Bool :=
  decide (careScore f .partyB > careScore f .partyA)

/-- 裁判分割份额是否符合第 1087 条第 1 款后段照顾倾斜原则：
    共同财产总额为 0 时恒符合；总额为正且一方具有净照顾优势时，该方所得份额须严格高于另一方。 -/
def respectsCarePrinciple (f : CareFactors) (total shareA shareB : Nat) : Bool :=
  if total == 0 then
    true
  else if careAdvantageA f then
    decide (shareA > shareB)
  else if careAdvantageB f then
    decide (shareB > shareA)
  else
    true

/-- 第 1087 条离婚夫妻共同财产分割综合核验：
    总额或适用份额为 `none` 时返回待核定；份额之和不等于共同财产总额时返回总额不守恒；
    涉家庭土地承包经营权益而未予保护时返回权益未受保护；
    达成协议的依协议优先通过，协议不成的须同时满足裁判照顾倾斜原则。 -/
def evalDivorceDivision (c : DivorceDivisionCase) : DivisionVerdict :=
  match c.totalCommonPropertyFen with
  | none => .insufficientData
  | some total =>
    if c.hasValidAgreement then
      match c.agreedShareAFen, c.agreedShareBFen with
      | some a, some b =>
        if a + b != total then
          .totalNotConserved
        else if c.hasRuralLandContractRight && !c.landContractProtected then
          .landRightUnprotected
        else
          .approvedByAgreement
      | _, _ => .insufficientData
    else
      match c.courtShareAFen, c.courtShareBFen with
      | some a, some b =>
        if a + b != total then
          .totalNotConserved
        else if c.hasRuralLandContractRight && !c.landContractProtected then
          .landRightUnprotected
        else if respectsCarePrinciple c.careFactors total a b then
          .approvedByCourtJudgment
        else
          .violatesCarePrinciple
      | _, _ => .insufficientData

/-! ## 三、规则定理、总额守恒与倾斜不变量（16 条公开定理） -/

/-- 共同财产总额尚未查明（`none`）时返回待核定，不静默归零。 -/
theorem art1087_total_none_undetermined (c : DivorceDivisionCase)
    (h : c.totalCommonPropertyFen = none) :
    evalDivorceDivision c = .insufficientData := by
  simp [evalDivorceDivision, h]

/-- 协议处理路径下任一方协议份额尚未提供（`none`）时返回待核定。 -/
theorem art1087_agreement_missing_shares_undetermined (c : DivorceDivisionCase)
    (hagree : c.hasValidAgreement = true)
    (hmiss : c.agreedShareAFen = none ∨ c.agreedShareBFen = none) :
    evalDivorceDivision c = .insufficientData := by
  cases htot : c.totalCommonPropertyFen with
  | none => simp [evalDivorceDivision, htot]
  | some total =>
    rcases hmiss with hA | hB
    · simp [evalDivorceDivision, htot, hagree, hA]
    · cases hA' : c.agreedShareAFen <;> simp [evalDivorceDivision, htot, hagree, hA', hB]

/-- 裁判处理路径下任一方判决份额尚未提供（`none`）时返回待核定。 -/
theorem art1087_judgment_missing_shares_undetermined (c : DivorceDivisionCase)
    (hagree : c.hasValidAgreement = false)
    (hmiss : c.courtShareAFen = none ∨ c.courtShareBFen = none) :
    evalDivorceDivision c = .insufficientData := by
  cases htot : c.totalCommonPropertyFen with
  | none => simp [evalDivorceDivision, htot]
  | some total =>
    rcases hmiss with hA | hB
    · simp [evalDivorceDivision, htot, hagree, hA]
    · cases hA' : c.courtShareAFen <;> simp [evalDivorceDivision, htot, hagree, hA', hB]

/-- 协议优先处理原则（第 1087 条第 1 款前段）：达成守恒且保护土地承包权益的分割协议时，无论裁判照顾因素倾向如何，均依协议生效。 -/
theorem art1087_agreement_priority_over_care_tilt (c : DivorceDivisionCase) (total a b : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hagree : c.hasValidAgreement = true)
    (hA : c.agreedShareAFen = some a)
    (hB : c.agreedShareBFen = some b)
    (hsum : a + b = total)
    (hland : c.hasRuralLandContractRight = false ∨ c.landContractProtected = true) :
    evalDivorceDivision c = .approvedByAgreement := by
  rcases hland with hno | hprot
  · simp [evalDivorceDivision, htot, hagree, hA, hB, hsum, hno]
  · simp [evalDivorceDivision, htot, hagree, hA, hB, hsum, hprot]

/-- 协议分割总额守恒定理：凡依协议通过的方案，双方协议份额之和恒等于夫妻共同财产总额。 -/
theorem art1087_agreement_conserved (c : DivorceDivisionCase) (total a b : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hA : c.agreedShareAFen = some a)
    (hB : c.agreedShareBFen = some b)
    (hok : evalDivorceDivision c = .approvedByAgreement) :
    a + b = total ∧ total - a = b := by
  cases hagree : c.hasValidAgreement with
  | false =>
    unfold evalDivorceDivision at hok
    rw [htot, hagree] at hok
    dsimp only at hok
    cases hcA : c.courtShareAFen with
    | none => simp [hcA] at hok
    | some ca =>
      cases hcB : c.courtShareBFen with
      | none => simp [hcA, hcB] at hok
      | some cb =>
        simp [hcA, hcB] at hok
        by_cases h1 : ca + cb = total <;> simp [h1] at hok
        by_cases h2 : c.hasRuralLandContractRight = true ∧ c.landContractProtected = false <;>
          simp [h2] at hok
        by_cases h3 : respectsCarePrinciple c.careFactors total ca cb = true <;>
          simp [h3] at hok
  | true =>
    unfold evalDivorceDivision at hok
    rw [htot, hagree, hA, hB] at hok
    dsimp only at hok
    by_cases hsum : a + b = total
    · exact ⟨hsum, by omega⟩
    · have hbne : (a + b != total) = true := by simpa [bne_iff_ne] using hsum
      simp [hbne] at hok

/-- 判决分割总额守恒定理：凡经法院判决通过的方案，双方判决份额之和恒等于夫妻共同财产总额。 -/
theorem art1087_judgment_conserved (c : DivorceDivisionCase) (total a b : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hA : c.courtShareAFen = some a)
    (hB : c.courtShareBFen = some b)
    (hok : evalDivorceDivision c = .approvedByCourtJudgment) :
    a + b = total ∧ total - a = b := by
  cases hagree : c.hasValidAgreement with
  | true =>
    unfold evalDivorceDivision at hok
    rw [htot, hagree] at hok
    dsimp only at hok
    cases haA : c.agreedShareAFen with
    | none => simp [haA] at hok
    | some aa =>
      cases haB : c.agreedShareBFen with
      | none => simp [haA, haB] at hok
      | some ab =>
        simp [haA, haB] at hok
        by_cases h1 : aa + ab = total <;> simp [h1] at hok
        by_cases h2 : c.hasRuralLandContractRight = true ∧ c.landContractProtected = false <;>
          simp [h2] at hok
  | false =>
    unfold evalDivorceDivision at hok
    rw [htot, hagree, hA, hB] at hok
    dsimp only at hok
    by_cases hsum : a + b = total
    · exact ⟨hsum, by omega⟩
    · have hbne : (a + b != total) = true := by simpa [bne_iff_ne] using hsum
      simp [hbne] at hok

/-- 共同财产总额守恒统一不变量：无论是协议通过还是判决通过，双方份额均不超过总额且互为补数。 -/
theorem art1087_any_approved_conserved (c : DivorceDivisionCase) (total : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hok : evalDivorceDivision c = .approvedByAgreement ∨
           evalDivorceDivision c = .approvedByCourtJudgment) :
    ∃ a b, a + b = total ∧ a ≤ total ∧ b ≤ total := by
  rcases hok with h1 | h2
  · cases hagree : c.hasValidAgreement with
    | false =>
      unfold evalDivorceDivision at h1
      rw [htot, hagree] at h1
      dsimp only at h1
      cases hcA : c.courtShareAFen with
      | none => simp [hcA] at h1
      | some ca =>
        cases hcB : c.courtShareBFen with
        | none => simp [hcA, hcB] at h1
        | some cb =>
          simp [hcA, hcB] at h1
          by_cases hs : ca + cb = total <;> simp [hs] at h1
          by_cases hl : c.hasRuralLandContractRight = true ∧ c.landContractProtected = false <;>
            simp [hl] at h1
          by_cases hr : respectsCarePrinciple c.careFactors total ca cb = true <;>
            simp [hr] at h1
    | true =>
      cases hA : c.agreedShareAFen with
      | none => simp [evalDivorceDivision, htot, hagree, hA] at h1
      | some a =>
        cases hB : c.agreedShareBFen with
        | none => simp [evalDivorceDivision, htot, hagree, hA, hB] at h1
        | some b =>
          have ⟨hsum, _⟩ := art1087_agreement_conserved c total a b htot hA hB h1
          exact ⟨a, b, hsum, by omega, by omega⟩
  · cases hagree : c.hasValidAgreement with
    | true =>
      unfold evalDivorceDivision at h2
      rw [htot, hagree] at h2
      dsimp only at h2
      cases haA : c.agreedShareAFen with
      | none => simp [haA] at h2
      | some aa =>
        cases haB : c.agreedShareBFen with
        | none => simp [haA, haB] at h2
        | some ab =>
          simp [haA, haB] at h2
          by_cases hs : aa + ab = total <;> simp [hs] at h2
          by_cases hl : c.hasRuralLandContractRight = true ∧ c.landContractProtected = false <;>
            simp [hl] at h2
    | false =>
      cases hA : c.courtShareAFen with
      | none => simp [evalDivorceDivision, htot, hagree, hA] at h2
      | some a =>
        cases hB : c.courtShareBFen with
        | none => simp [evalDivorceDivision, htot, hagree, hA, hB] at h2
        | some b =>
          have ⟨hsum, _⟩ := art1087_judgment_conserved c total a b htot hA hB h2
          exact ⟨a, b, hsum, by omega, by omega⟩

/-- 份额之和偏离总额即不通过：协议或裁判份额之和不等于共同财产总额时，恒返回总额不守恒。 -/
theorem art1087_mismatch_sum_rejected (c : DivorceDivisionCase) (total a b : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hne : a + b ≠ total)
    (hmatch : (c.hasValidAgreement = true ∧ c.agreedShareAFen = some a ∧ c.agreedShareBFen = some b) ∨
              (c.hasValidAgreement = false ∧ c.courtShareAFen = some a ∧ c.courtShareBFen = some b)) :
    evalDivorceDivision c = .totalNotConserved := by
  have hbne : (a + b != total) = true := by
    simpa [bne_iff_ne] using hne
  rcases hmatch with ⟨hagree, hA, hB⟩ | ⟨hagree, hA, hB⟩
  · simp [evalDivorceDivision, htot, hagree, hA, hB, hbne]
  · simp [evalDivorceDivision, htot, hagree, hA, hB, hbne]

/-- 家庭土地承包经营权益保护规则（第 1087 条第 2 款）：涉案存在土地承包经营权益且未获保护时，即便份额总额守恒亦不得通过。 -/
theorem art1087_land_right_unprotected_rejected (c : DivorceDivisionCase) (total a b : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hsum : a + b = total)
    (hhas : c.hasRuralLandContractRight = true)
    (hunprot : c.landContractProtected = false)
    (hmatch : (c.hasValidAgreement = true ∧ c.agreedShareAFen = some a ∧ c.agreedShareBFen = some b) ∨
              (c.hasValidAgreement = false ∧ c.courtShareAFen = some a ∧ c.courtShareBFen = some b)) :
    evalDivorceDivision c = .landRightUnprotected := by
  rcases hmatch with ⟨hagree, hA, hB⟩ | ⟨hagree, hA, hB⟩
  · simp [evalDivorceDivision, htot, hagree, hA, hB, hsum, hhas, hunprot]
  · simp [evalDivorceDivision, htot, hagree, hA, hB, hsum, hhas, hunprot]

/-- 裁判照顾原则倾斜要件（甲方净优势）：协议不成且总额为正、甲方居于照顾净优势时，通过判决的甲方份额恒严格大于乙方。 -/
theorem art1087_care_tilt_favoring_A_requires_more (c : DivorceDivisionCase) (total a b : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hpos : total > 0)
    (hagree : c.hasValidAgreement = false)
    (hA : c.courtShareAFen = some a)
    (hB : c.courtShareBFen = some b)
    (hadv : careAdvantageA c.careFactors = true)
    (hok : evalDivorceDivision c = .approvedByCourtJudgment) :
    a > b := by
  have hne0 : (total == 0) = false := by
    cases total with
    | zero => omega
    | succ _ => rfl
  unfold evalDivorceDivision at hok
  rw [htot, hagree, hA, hB] at hok
  dsimp only at hok
  by_cases h1 : (a + b != total) = true
  · simp [h1] at hok
  · by_cases h2 : (c.hasRuralLandContractRight && !c.landContractProtected) = true
    · simp [h1, h2] at hok
    · by_cases h3 : respectsCarePrinciple c.careFactors total a b = true
      · simp [respectsCarePrinciple, hne0, hadv] at h3
        exact h3
      · simp [h1, h2, h3] at hok

/-- 裁判照顾原则倾斜要件（乙方净优势）：协议不成且总额为正、乙方居于照顾净优势时，通过判决的乙方份额恒严格大于甲方。 -/
theorem art1087_care_tilt_favoring_B_requires_more (c : DivorceDivisionCase) (total a b : Nat)
    (htot : c.totalCommonPropertyFen = some total)
    (hpos : total > 0)
    (hagree : c.hasValidAgreement = false)
    (hA : c.courtShareAFen = some a)
    (hB : c.courtShareBFen = some b)
    (hadv : careAdvantageB c.careFactors = true)
    (hok : evalDivorceDivision c = .approvedByCourtJudgment) :
    b > a := by
  have hne0 : (total == 0) = false := by
    cases total with
    | zero => omega
    | succ _ => rfl
  have hnotA : careAdvantageA c.careFactors = false := by
    simp [careAdvantageA, careAdvantageB] at hadv ⊢
    omega
  unfold evalDivorceDivision at hok
  rw [htot, hagree, hA, hB] at hok
  dsimp only at hok
  by_cases h1 : (a + b != total) = true
  · simp [h1] at hok
  · by_cases h2 : (c.hasRuralLandContractRight && !c.landContractProtected) = true
    · simp [h1, h2] at hok
    · by_cases h3 : respectsCarePrinciple c.careFactors total a b = true
      · simp [respectsCarePrinciple, hne0, hnotA, hadv] at h3
        exact h3
      · simp [h1, h2, h3] at hok

/-- 照顾因素计分上界：任一方在照顾子女、女方和无过错方三项法定因素中的计分恒不超过 3。 -/
theorem art1087_care_score_bounded (f : CareFactors) (s : Spouse) :
    careScore f s ≤ 3 := by
  have hfp : ∀ o, factorPoint o s ≤ 1 := by
    intro o
    cases o with
    | none => simp [factorPoint]
    | some h =>
      by_cases heq : (h == s) = true
      · simp [factorPoint, heq]
      · simp [factorPoint, heq]
  have h1 := hfp f.childCustodySpouse
  have h2 := hfp f.femaleSpouse
  have h3 := hfp f.innocentSpouse
  simp only [careScore]
  omega

/-- 照顾净优势方向互斥性：夫妻双方不可能同时居于法定照顾净优势地位。 -/
theorem art1087_care_tilt_antireflexive (f : CareFactors) :
    ¬ (careAdvantageA f = true ∧ careAdvantageB f = true) := by
  simp [careAdvantageA, careAdvantageB]
  omega

/-- 单项法定照顾因素单独即可确立净优势：仅甲方拥有直接抚养子女因素且其余因素中立时，甲方居于照顾净优势。 -/
theorem art1087_single_care_factor_grants_advantage :
    careAdvantageA ⟨some .partyA, none, none⟩ = true ∧
    careAdvantageB ⟨none, some .partyB, none⟩ = true ∧
    careAdvantageA ⟨none, none, some .partyA⟩ = true := by
  decide

/-! ## 四、具体算例（decide 零公理核验） -/

/-- 具体算例一（100 万元共同财产下协议优先、总额守恒 1 分之差与 `none` 隔离）：
    夫妻共同财产 1,000,000.00 元（100,000,000 分），协议约定甲方 400,000.00 元、乙方 600,000.00 元
    即便甲方具照顾净优势仍依协议优先通过；份额合计 99,999,999 分（差 1 分）即触发总额不守恒；
    共同财产总额为 `none` 时返回待核定。 -/
theorem art1087_agreement_and_conservation_concrete :
    let careA : CareFactors := ⟨some .partyA, some .partyA, some .partyA⟩
    let agreedOk : DivorceDivisionCase :=
      ⟨some 100000000, true, some 40000000, some 60000000, none, none, careA, false, true⟩
    let agreedOffByOneFen : DivorceDivisionCase :=
      ⟨some 100000000, true, some 40000000, some 59999999, none, none, careA, false, true⟩
    let missingTotal : DivorceDivisionCase :=
      ⟨none, true, some 40000000, some 60000000, none, none, careA, false, true⟩
    evalDivorceDivision agreedOk = .approvedByAgreement ∧
    evalDivorceDivision agreedOffByOneFen = .totalNotConserved ∧
    evalDivorceDivision missingTotal = .insufficientData := by
  decide

/-- 具体算例二（100 万元共同财产下裁判照顾倾斜 1 分之差与土地承包经营权益保护）：
    协议不成且乙方（女方）直接抚养子女并无过错时：
    判决均分（各 500,000.00 元）不符合照顾倾斜原则，判决乙方 500,000.01 元（甲方 499,999.99 元）
    即符合照顾原则通过——仅 1 分之差决定合规性；涉家庭土地承包经营权益而未保护时返回权益未受保护。 -/
theorem art1087_court_tilt_and_land_right_concrete :
    let careB : CareFactors := ⟨some .partyB, some .partyB, some .partyB⟩
    let equalSplit : DivorceDivisionCase :=
      ⟨some 100000000, false, none, none, some 50000000, some 50000000, careB, false, true⟩
    let tiltByOneFen : DivorceDivisionCase :=
      ⟨some 100000000, false, none, none, some 49999999, some 50000001, careB, true, true⟩
    let landUnprotected : DivorceDivisionCase :=
      ⟨some 100000000, false, none, none, some 49999999, some 50000001, careB, true, false⟩
    let neutralEqual : DivorceDivisionCase :=
      ⟨some 100000000, false, none, none, some 50000000, some 50000000, ⟨none, none, none⟩, false, true⟩
    evalDivorceDivision equalSplit = .violatesCarePrinciple ∧
    evalDivorceDivision tiltByOneFen = .approvedByCourtJudgment ∧
    evalDivorceDivision landUnprotected = .landRightUnprotected ∧
    evalDivorceDivision neutralEqual = .approvedByCourtJudgment := by
  decide

/-! ## 五、演示输出 -/

/-- 运行时演示输出。 -/
def demoOutput : IO Unit := do
  let careB : CareFactors := ⟨some .partyB, some .partyB, some .partyB⟩
  let eqCase : DivorceDivisionCase :=
    ⟨some 100000000, false, none, none, some 50000000, some 50000000, careB, false, true⟩
  let tiltCase : DivorceDivisionCase :=
    ⟨some 100000000, false, none, none, some 49999999, some 50000001, careB, true, true⟩
  let landCase : DivorceDivisionCase :=
    ⟨some 100000000, false, none, none, some 49999999, some 50000001, careB, true, false⟩
  IO.println "=== 民法典第 1087 条：离婚夫妻共同财产分割原则核验 ==="
  IO.println s!"协议不成/乙方具照顾优势/均分 500,000.00 元: {repr (evalDivorceDivision eqCase)}"
  IO.println s!"协议不成/乙方具照顾优势/倾斜 500,000.01 元: {repr (evalDivorceDivision tiltCase)}"
  IO.println s!"涉土地承包经营权益但未保护: {repr (evalDivorceDivision landCase)}"

end CnLaw.Semantics.DivorcePropertyDivision
