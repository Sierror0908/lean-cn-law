import CnLaw.Semantics.CivilCommercial.Property.PurchaseMoneyPriority

/-!
# 《中华人民共和国民法典》担保物权跨类竞合与超级优先权顺位核验

本模块基于现行《中华人民共和国民法典》第四百一十四条、第四百一十五条、第四百一十六条、
第四百五十六条及《最高人民法院关于适用〈中华人民共和国民法典〉有关担保制度的解释》
第五十七条，形式化同一动产上抵押权、质权、动产价款超级优先权与留置权跨类竞合时的
清偿顺位判定及价款分配守恒性质。

- 语料来源：`corpus/civil_code_property.md`、`corpus/civil_code_security_interp.md`。
- 定位：现行规则实现核验，不新增 `SEMANTIC_FAULTS`，不修改第一期报告。
- 独立于第 414 条“两笔抵押权内部顺位”专题，聚焦跨类竞合、10 日价款超级优先权反转及留置权绝对优先。
- 未建模范围：同一动产上多个留置权竞合、同日登记与交付的微观时分秒先后（返回 `undetermined`）、
  担保合同效力审查、善意取得与非典型担保（所有权保留/融资租赁的内部结算细节）。
-/

namespace CnLaw.Semantics.SecurityPriority

/-- 同一动产上的四类担保物权建模。
- `lien`：同一动产上，已在有效抵押权或质权设立后成立的有效留置权（第 456 条）。
- `pmsi deliveryDay regDay`：动产价款抵押权/融资价款担保（《民法典》第 416 条、《担保制度解释》第 57 条），
  `deliveryDay` 为标的物交付日，`regDay : Option Nat` 为抵押登记日（`none` 表示未办理登记）。
- `mortgage regDay`：普通动产抵押权或动产浮动抵押权（《民法典》第 414、415 条），
  `regDay : Option Nat` 为登记日（`none` 表示未登记）。
- `pledge deliveryDay`：动产质权（《民法典》第 415 条），`deliveryDay` 为质物交付日。
-/
inductive SecurityRight where
  | lien : SecurityRight
  | pmsi (deliveryDay : Nat) (regDay : Option Nat) : SecurityRight
  | mortgage (regDay : Option Nat) : SecurityRight
  | pledge (deliveryDay : Nat) : SecurityRight
  deriving Repr, DecidableEq

/-- 两项担保物权之间的法定清偿顺位判定结果。
- `firstPrior`：第一项担保物权优先受偿；
- `secondPrior`：第二项担保物权优先受偿；
- `proRata`：依法按照债权比例受偿（如两项均未登记的抵押权，第 414 条第 3 项）；
- `undetermined`：输入位于法条未明示细分顺位的边界（如双留置权、登记日与交付日为同一天未记录时分秒）。
-/
inductive PriorityOutcome where
  | firstPrior : PriorityOutcome
  | secondPrior : PriorityOutcome
  | proRata : PriorityOutcome
  | undetermined : PriorityOutcome
  deriving Repr, DecidableEq

/-- 判定一项动产价款抵押权是否满足法定“交付后十日内办理登记”的超级优先权条件。

法条原文：
- 《民法典》第四百一十六条：“动产抵押担保的主债权是抵押物的价款，标的物交付后十日内办理抵押登记的，
  该抵押权人优先于抵押物买受人的其他担保物权人受偿，但是留置权人除外。”
- 《担保制度解释》第五十七条第一款、第二款分别规定与在先浮动抵押权及买受人为他人设立的担保物权竞合时的优先条件。

建模前提与边界：
- 算例假定法定期间经核定，无期末顺延；交付当日不明先后与预登记均不作顺位判断。日期以非负整数日序号建模；`regDay = none`（未登记）返回 `false`；
- 仅当 `deliveryDay < r ∧ r ≤ deliveryDay + 10` 时认定满足“交付后十日内办理登记”；
- 未建模交付前预先登记的特别情形（本函数要求 `deliveryDay < r`）。
-/
def isQualifyingPmsi : SecurityRight → Bool
  | .pmsi deliveryDay (some r) => deliveryDay < r && r ≤ deliveryDay + 10
  | _ => false

/-- 将不满足 10 日超级优先权条件的价款抵押权退化为普通动产抵押权；其余权利保持原样。 -/
def effectiveNonSuperRight : SecurityRight → SecurityRight
  | .pmsi deliveryDay (some r) =>
      if deliveryDay < r && r ≤ deliveryDay + 10 then .pmsi deliveryDay (some r)
      else .mortgage (some r)
  | .pmsi _ none => .mortgage none
  | other => other

/-- 比较两个时间戳的先后顺序，相同日序号返回 `undetermined`。 -/
def compareDay (d1 d2 : Nat) : PriorityOutcome :=
  if d1 < d2 then .firstPrior
  else if d2 < d1 then .secondPrior
  else .undetermined

/-- 同一动产上两项担保物权的法定清偿顺位判定。

法条原文：
- 《民法典》第四百一十四条：“同一财产向两个以上债权人抵押的，拍卖、变卖抵押财产所得的价款依照下列规定清偿：
  （一）抵押权已经登记的，按照登记的时间先后确定清偿顺序；
  （二）抵押权已经登记的先于未登记的受偿；
  （三）抵押权未登记的，按照债权比例清偿。”
- 《民法典》第四百一十五条：“同一财产既设立抵押权又设立质权的，拍卖、变卖该财产所得的价款按照登记、
  交付的时间先后确定清偿顺序。”
- 《民法典》第四百一十六条：“动产抵押担保的主债权是抵押物的价款，标的物交付后十日内办理抵押登记的，
  该抵押权人优先于抵押物买受人的其他担保物权人受偿，但是留置权人除外。”
- 《民法典》第四百五十六条：“同一动产上已经设立抵押权或者质权，该动产又被留置的，留置权人优先受偿。”
- 《担保制度解释》第五十七条第三款：“同一动产上存在多个价款优先权的，人民法院应当按照登记的时间先后确定清偿顺序。”

建模前提与边界：
- 留置权对所有非留置权（含满足 10 日条件的价款超级优先权）绝对优先；双留置权返回 `undetermined`；
- 多个满足 10 日条件的价款优先权之间按登记日先后排序（同日返回 `undetermined`）；
- 未在 10 日内登记或未登记的价款抵押权丧失超级优先权，按普通动产抵押权适用第 414、415 条；
- 未登记抵押权与已交付质权竞合时，质权优先受偿；两项未登记抵押权返回 `proRata`。
-/
private def compareWithinScope (a b : SecurityRight) : PriorityOutcome :=
  match a, b with
  | .lien, .lien => .undetermined
  | .lien, _ => .firstPrior
  | _, .lien => .secondPrior
  | _, _ =>
      match effectiveNonSuperRight a, effectiveNonSuperRight b with
      | .pmsi _ (some r1), .pmsi _ (some r2) => compareDay r1 r2
      | .pmsi _ (some _), _ => .firstPrior
      | _, .pmsi _ (some _) => .secondPrior
      | .mortgage (some r1), .mortgage (some r2) => compareDay r1 r2
      | .mortgage (some _), .mortgage none => .firstPrior
      | .mortgage none, .mortgage (some _) => .secondPrior
      | .mortgage none, .mortgage none => .proRata
      | .mortgage (some r), .pledge d => compareDay r d
      | .mortgage none, .pledge _ => .secondPrior
      | .pledge d, .mortgage (some r) => compareDay d r
      | .pledge _, .mortgage none => .firstPrior
      | .pledge _, .pledge _ => .undetermined
      | _, _ => .undetermined

/-- A calendar date alone cannot establish post-delivery registration on the
    delivery date. Pre-delivery registrations require a separate legal analysis. -/
def unresolvedTiming : SecurityRight → Bool
  | .pmsi delivery (some registered) => registered ≤ delivery
  | _ => false

/-- Compare valid interests in the same movable. A lien input represents a
    valid subsequent lien under Art. 456. A price mortgage input assumes the
    secured purchase-price claim and statutory eligibility have been established.
    Day offsets represent verified legal-period days in this comparison. -/
def pairwisePriority (a b : SecurityRight) : PriorityOutcome :=
  if unresolvedTiming a || unresolvedTiming b then .undetermined
  else compareWithinScope a b

/-- For a claim against an earlier floating mortgage, check the statutory
    claimant, collateral, secured price or rent, and verified post-delivery
    registration period through the existing Art. 57(1) model. Failure to
    establish the preference leaves the ordinary-priority inquiry open. -/
def compareWithPriorFloatingMortgage
    (c : CivilProcedureAndCompensation.FloatingMortgageCase)
    (p : CivilProcedureAndCompensation.PriceClaim) : PriorityOutcome :=
  if CivilProcedureAndCompensation.art57FloatingPriority c p then .firstPrior
  else .undetermined

theorem prior_floating_preference_iff
    (c : CivilProcedureAndCompensation.FloatingMortgageCase)
    (p : CivilProcedureAndCompensation.PriceClaim) :
    compareWithPriorFloatingMortgage c p = .firstPrior ↔
      CivilProcedureAndCompensation.art57FloatingPriority c p = true := by
  unfold compareWithPriorFloatingMortgage
  cases CivilProcedureAndCompensation.art57FloatingPriority c p <;> decide

theorem unresolved_registration_priority (delivery reg : Nat) (h : reg ≤ delivery)
    (other : SecurityRight) :
    pairwisePriority (.pmsi delivery (some reg)) other = .undetermined ∧
    pairwisePriority other (.pmsi delivery (some reg)) = .undetermined := by
  simp [pairwisePriority, unresolvedTiming, h]

theorem pledge_pair_requires_separate_basis (a b : Nat) :
    pairwisePriority (.pledge a) (.pledge b) = .undetermined := rfl

/-- 交换两项担保物权位置后对应的预期顺位结果。 -/
def flipOutcome : PriorityOutcome → PriorityOutcome
  | .firstPrior => .secondPrior
  | .secondPrior => .firstPrior
  | .proRata => .proRata
  | .undetermined => .undetermined

/-- 两方顺位清偿下的价款分配结果（单位：分）。 -/
structure Distribution where
  paidFirstFen : Nat
  paidSecondFen : Nat
  surplusFen : Nat
  deriving Repr, DecidableEq

/-- 按严格先后顺位对变价款进行整数分分配。
- `firstPrior`：先足额清偿第一顺位，余额清偿第二顺位，再有剩余归债务人；
- `secondPrior`：先足额清偿第二顺位，余额清偿第一顺位，再有剩余归债务人；
- `proRata` / `undetermined`：不擅自执行整数舍入或猜测先后，返回 `none`。
-/
def distributeStrictPriority (proceedsFen claimFirstFen claimSecondFen : Nat)
    (ord : PriorityOutcome) : Option Distribution :=
  match ord with
  | .firstPrior =>
      let p1 := min proceedsFen claimFirstFen
      let rem1 := proceedsFen - p1
      let p2 := min rem1 claimSecondFen
      some ⟨p1, p2, rem1 - p2⟩
  | .secondPrior =>
      let p2 := min proceedsFen claimSecondFen
      let rem1 := proceedsFen - p2
      let p1 := min rem1 claimFirstFen
      some ⟨p1, p2, rem1 - p1⟩
  | .proRata => none
  | .undetermined => none

private theorem compareDay_antisym (x y : Nat) :
    compareDay y x = flipOutcome (compareDay x y) := by
  unfold compareDay
  split
  · next hlt =>
    have h1 : ¬ x < y := by omega
    simp [h1, flipOutcome]
  · next hnot =>
    split
    · next hgt =>
      simp [flipOutcome]
    · next hnot2 =>
      have heq : x = y := by omega
      subst heq
      simp [flipOutcome]

private theorem pairwisePriority_inner_antisym (x y : SecurityRight) :
    (match y, x with
      | .pmsi _ (some r1), .pmsi _ (some r2) => compareDay r1 r2
      | .pmsi _ (some _), _ => .firstPrior
      | _, .pmsi _ (some _) => .secondPrior
      | .mortgage (some r1), .mortgage (some r2) => compareDay r1 r2
      | .mortgage (some _), .mortgage none => .firstPrior
      | .mortgage none, .mortgage (some _) => .secondPrior
      | .mortgage none, .mortgage none => .proRata
      | .mortgage (some r), .pledge d => compareDay r d
      | .mortgage none, .pledge _ => .secondPrior
      | .pledge d, .mortgage (some r) => compareDay d r
      | .pledge _, .mortgage none => .firstPrior
      | .pledge _, .pledge _ => .undetermined
      | _, _ => .undetermined) =
    flipOutcome (match x, y with
      | .pmsi _ (some r1), .pmsi _ (some r2) => compareDay r1 r2
      | .pmsi _ (some _), _ => .firstPrior
      | _, .pmsi _ (some _) => .secondPrior
      | .mortgage (some r1), .mortgage (some r2) => compareDay r1 r2
      | .mortgage (some _), .mortgage none => .firstPrior
      | .mortgage none, .mortgage (some _) => .secondPrior
      | .mortgage none, .mortgage none => .proRata
      | .mortgage (some r), .pledge d => compareDay r d
      | .mortgage none, .pledge _ => .secondPrior
      | .pledge d, .mortgage (some r) => compareDay d r
      | .pledge _, .mortgage none => .firstPrior
      | .pledge _, .pledge _ => .undetermined
      | _, _ => .undetermined) := by
  cases x with
  | lien => cases y with
    | lien => rfl
    | pmsi _ r => cases r <;> rfl
    | mortgage r => cases r <;> rfl
    | pledge _ => rfl
  | pmsi _ r1 =>
    cases r1 with
    | none => cases y with
      | lien => rfl
      | pmsi _ r2 => cases r2 <;> rfl
      | mortgage r2 => cases r2 <;> rfl
      | pledge _ => rfl
    | some r1 => cases y with
      | lien => rfl
      | pmsi _ r2 => cases r2 with
        | none => rfl
        | some r2 => exact compareDay_antisym r1 r2
      | mortgage r2 => cases r2 <;> rfl
      | pledge _ => rfl
  | mortgage r1 =>
    cases r1 with
    | none => cases y with
      | lien => rfl
      | pmsi _ r2 => cases r2 <;> rfl
      | mortgage r2 => cases r2 <;> rfl
      | pledge _ => rfl
    | some r1 => cases y with
      | lien => rfl
      | pmsi _ r2 => cases r2 <;> rfl
      | mortgage r2 => cases r2 with
        | none => rfl
        | some r2 => exact compareDay_antisym r1 r2
      | pledge d2 => exact compareDay_antisym r1 d2
  | pledge d1 =>
    cases y with
    | lien => rfl
    | pmsi _ r2 => cases r2 <;> rfl
    | mortgage r2 => cases r2 with
      | none => rfl
      | some r2 => exact compareDay_antisym d1 r2
    | pledge _ => rfl

/-! ## 一、实质性核心锚定理（模型逻辑写错则证明必然失败） -/

/-- 【锚定理 1】留置权绝对优先：无论对方是已登记抵押权、质权还是满足 10 日条件的动产价款超级优先权，
留置权恒优先受偿（《民法典》第 416 条但书、第 456 条）。 -/
theorem lien_beats_all_non_lien_including_pmsi (other : SecurityRight)
    (h : other ≠ .lien) (ht : unresolvedTiming other = false) :
    pairwisePriority .lien other = .firstPrior ∧
    pairwisePriority other .lien = .secondPrior := by
  cases other <;> simp_all [pairwisePriority, compareWithinScope, unresolvedTiming]

/-- 【锚定理 2】10 日内登记的动产价款超级优先权恒反转在先浮动抵押权：
即使在先动产浮动抵押权登记日 `rFloat` 严格早于价款抵押登记日 `rPmsi`，
只要价款抵押在标的物交付后 10 日内办理登记，其清偿顺位严格优先于在先浮动抵押权
（《民法典》第 416 条、《担保制度解释》第 57 条第 1 款）。 -/
theorem pmsi_within_10_days_reverses_prior_floating_mortgage
    (rFloat deliveryDay rPmsi : Nat)
    (hAfterDelivery : deliveryDay < rPmsi)
    (hWithin10 : rPmsi ≤ deliveryDay + 10) :
    pairwisePriority (.pmsi deliveryDay (some rPmsi)) (.mortgage (some rFloat)) = .firstPrior ∧
    pairwisePriority (.mortgage (some rFloat)) (.pmsi deliveryDay (some rPmsi)) = .secondPrior := by
  have h1 : decide (deliveryDay < rPmsi) = true := decide_eq_true hAfterDelivery
  have h2 : decide (rPmsi ≤ deliveryDay + 10) = true := decide_eq_true hWithin10
  simp [pairwisePriority, unresolvedTiming, compareWithinScope, effectiveNonSuperRight, h1, h2, Nat.not_le_of_lt hAfterDelivery]

/-- 【锚定理 3】10 日内登记的动产价款超级优先权同样优先于买受人为他人设立的在先动产质权
（《民法典》第 416 条、《担保制度解释》第 57 条第 2 款）。 -/
theorem pmsi_within_10_days_beats_pledge
    (pledgeDay deliveryDay rPmsi : Nat)
    (hAfterDelivery : deliveryDay < rPmsi)
    (hWithin10 : rPmsi ≤ deliveryDay + 10) :
    pairwisePriority (.pmsi deliveryDay (some rPmsi)) (.pledge pledgeDay) = .firstPrior := by
  have h1 : decide (deliveryDay < rPmsi) = true := decide_eq_true hAfterDelivery
  have h2 : decide (rPmsi ≤ deliveryDay + 10) = true := decide_eq_true hWithin10
  simp [pairwisePriority, unresolvedTiming, compareWithinScope, effectiveNonSuperRight, h1, h2, Nat.not_le_of_lt hAfterDelivery]

/-- 【锚定理 4】全称反对称性：对任意两项担保物权交换顺序，顺位判定严格镜像翻转，
不存在左右参数顺序依赖漏洞。 -/
private theorem compareWithinScope_antisymmetric (a b : SecurityRight) :
    compareWithinScope b a = flipOutcome (compareWithinScope a b) := by
  cases a with
  | lien => cases b <;> rfl
  | pmsi da ra => cases b with
    | lien => rfl
    | pmsi db rb =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.pmsi da ra)) (effectiveNonSuperRight (.pmsi db rb))
    | mortgage rb =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.pmsi da ra)) (effectiveNonSuperRight (.mortgage rb))
    | pledge db =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.pmsi da ra)) (effectiveNonSuperRight (.pledge db))
  | mortgage ra => cases b with
    | lien => rfl
    | pmsi db rb =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.mortgage ra)) (effectiveNonSuperRight (.pmsi db rb))
    | mortgage rb =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.mortgage ra)) (effectiveNonSuperRight (.mortgage rb))
    | pledge db =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.mortgage ra)) (effectiveNonSuperRight (.pledge db))
  | pledge da => cases b with
    | lien => rfl
    | pmsi db rb =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.pledge da)) (effectiveNonSuperRight (.pmsi db rb))
    | mortgage rb =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.pledge da)) (effectiveNonSuperRight (.mortgage rb))
    | pledge db =>
      simpa [compareWithinScope] using
        pairwisePriority_inner_antisym (effectiveNonSuperRight (.pledge da)) (effectiveNonSuperRight (.pledge db))

theorem pairwise_priority_antisymmetric (a b : SecurityRight) :
    pairwisePriority b a = flipOutcome (pairwisePriority a b) := by
  unfold pairwisePriority
  rw [Bool.or_comm (unresolvedTiming b) (unresolvedTiming a)]
  split
  · rfl
  · exact compareWithinScope_antisymmetric a b

/-- 【锚定理 5】严格顺位分配的金额守恒、不超额与先顺位优先受偿性。 -/
theorem distribute_conserved_and_senior_first
    (proceeds c1 c2 : Nat) (ord : PriorityOutcome) (d : Distribution)
    (h : distributeStrictPriority proceeds c1 c2 ord = some d) :
    d.paidFirstFen + d.paidSecondFen + d.surplusFen = proceeds ∧
    d.paidFirstFen ≤ c1 ∧
    d.paidSecondFen ≤ c2 ∧
    (ord = .firstPrior → d.paidSecondFen > 0 → d.paidFirstFen = c1) ∧
    (ord = .secondPrior → d.paidFirstFen > 0 → d.paidSecondFen = c2) := by
  cases ord <;> simp [distributeStrictPriority] at h
  · subst h
    dsimp only
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro _ hp2; omega
    · intro hne; cases hne
  · subst h
    dsimp only
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro hne; cases hne
    · intro _ hp1; omega

/-- 【锚定理 6（具体数字 `rfl` 数字锚）】动产价款超级优先权“第 10 天 vs 第 11 天”断崖算例：
标的物于第 100 日交付，在先浮动抵押权于第 50 日登记（债权 80 万元），价款抵押债权 60 万元，
标的物变价款 100 万元（100,000,000 分）：
- 第 110 日（恰满 10 日）登记：触发超级优先权，反转在先浮动抵押，价款债权人足额获赔 60 万元，
  浮动抵押权人获赔 40 万元；
- 晚 1 天至第 111 日登记：丧失超级优先权退化为普通抵押权，落于第 50 日浮动抵押之后，
  浮动抵押权人足额获赔 80 万元，价款债权人仅获赔 20 万元——**迟延 1 日清偿差额达 40 万元**。 -/
theorem pmsi_day10_vs_day11_cliff_concrete :
    let c : CivilProcedureAndCompensation.FloatingMortgageCase := ⟨1, .purchase, true⟩
    let claim := fun day => CivilProcedureAndCompensation.PriceClaim.mk 1 .sellerMortgage true
      (some ⟨day, none⟩)
    let floating := SecurityRight.mortgage (some 50)
    let pmsiDay10 := SecurityRight.pmsi 100 (some 110)
    let pmsiDay11 := SecurityRight.pmsi 100 (some 111)
    let proceeds := 100_000_000
    let pmsiClaim := 60_000_000
    let floatClaim := 80_000_000
    compareWithPriorFloatingMortgage c (claim 10) = .firstPrior ∧
    compareWithPriorFloatingMortgage c (claim 11) = .undetermined ∧
    pairwisePriority pmsiDay10 floating = .firstPrior ∧
    distributeStrictPriority proceeds pmsiClaim floatClaim (pairwisePriority pmsiDay10 floating) =
      some ⟨60_000_000, 40_000_000, 0⟩ ∧
    pairwisePriority pmsiDay11 floating = .secondPrior ∧
    distributeStrictPriority proceeds pmsiClaim floatClaim (pairwisePriority pmsiDay11 floating) =
      some ⟨20_000_000, 80_000_000, 0⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 【锚定理 7（具体数字 `rfl` 数字锚）】跨类竞合全矩阵具体核验：
1. 第 415 条：登记日 20 的抵押权优先于交付日 30 的质权；交付日 15 的质权优先于登记日 20 的抵押权；
   同日（20 vs 20）返回 `undetermined`；未登记抵押权（`none`）落于质权之后；
2. 第 456 条：留置权优先于第 110 日（10 日内）登记的价款超级优先权；
3. 《担保制度解释》第 57 条第 3 款：多个满足 10 日条件的价款优先权按登记日先后（105 先于 108）受偿。 -/
theorem cross_type_priority_matrix_concrete :
    pairwisePriority (.mortgage (some 20)) (.pledge 30) = .firstPrior ∧
    pairwisePriority (.mortgage (some 20)) (.pledge 15) = .secondPrior ∧
    pairwisePriority (.mortgage (some 20)) (.pledge 20) = .undetermined ∧
    pairwisePriority (.mortgage none) (.pledge 30) = .secondPrior ∧
    pairwisePriority .lien (.pmsi 100 (some 110)) = .firstPrior ∧
    pairwisePriority (.pmsi 100 (some 105)) (.pmsi 100 (some 108)) = .firstPrior :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 二、边界与规格刻画定理（覆盖 `Option.none` 与未定分支，不包装为独立缺陷） -/

/-- 未办理登记（`regDay = none`）的价款抵押权不具备超级优先权，且落于任何已登记抵押权或已交付质权之后。 -/
theorem pmsi_unregistered_loses_super_priority (deliveryDay rOther dPledge : Nat) :
    isQualifyingPmsi (.pmsi deliveryDay none) = false ∧
    pairwisePriority (.pmsi deliveryDay none) (.mortgage (some rOther)) = .secondPrior ∧
    pairwisePriority (.pmsi deliveryDay none) (.pledge dPledge) = .secondPrior := by
  simp [isQualifyingPmsi, pairwisePriority, unresolvedTiming, compareWithinScope, effectiveNonSuperRight]

/-- 两项均未登记的动产抵押权（或均未登记的价款抵押权）按第 414 条第 3 项返回 `proRata`，
且严格顺位分配函数不擅自按先后分配（返回 `none`）。 -/
theorem unregistered_mortgages_pro_rata (proceeds c1 c2 : Nat) :
    pairwisePriority (.mortgage none) (.mortgage none) = .proRata ∧
    distributeStrictPriority proceeds c1 c2 .proRata = none := by
  simp [pairwisePriority, unresolvedTiming, compareWithinScope, effectiveNonSuperRight, distributeStrictPriority]

/-- 超过交付后 10 日才登记的价款抵押权丧失超级优先权，按第 414 条退化为普通登记抵押权，
晚于在先登记的浮动抵押权。 -/
theorem pmsi_after_10_days_loses_to_prior_mortgage
    (rFloat deliveryDay rPmsi : Nat)
    (hLate : deliveryDay + 10 < rPmsi)
    (hPrior : rFloat < rPmsi) :
    isQualifyingPmsi (.pmsi deliveryDay (some rPmsi)) = false ∧
    pairwisePriority (.pmsi deliveryDay (some rPmsi)) (.mortgage (some rFloat)) = .secondPrior := by
  have hnot : ¬ rPmsi ≤ deliveryDay + 10 := by omega
  have hnotlt : ¬ rPmsi < rFloat := by omega
  have hTime : ¬ rPmsi ≤ deliveryDay := by omega
  simp [isQualifyingPmsi, pairwisePriority, unresolvedTiming, compareWithinScope, effectiveNonSuperRight, compareDay, hnot, hnotlt, hPrior, hTime]

/-- 同一动产上多个均满足 10 日条件的价款优先权，按登记日先后确定顺位（《担保制度解释》第 57 条第 3 款）。 -/
theorem multiple_pmsi_ordered_by_registration
    (d1 r1 d2 r2 : Nat)
    (hq1 : d1 < r1 ∧ r1 ≤ d1 + 10)
    (hq2 : d2 < r2 ∧ r2 ≤ d2 + 10)
    (hlt : r1 < r2) :
    pairwisePriority (.pmsi d1 (some r1)) (.pmsi d2 (some r2)) = .firstPrior := by
  simp [pairwisePriority, unresolvedTiming, compareWithinScope, effectiveNonSuperRight, compareDay, hq1.1, hq1.2, hq2.1, hq2.2, Nat.not_le_of_lt hq1.1, Nat.not_le_of_lt hq2.1, hlt]

/-- A valid subsequent lien, a qualifying price mortgage and a registered floating
mortgage on one movable. The lien ranks first in both examples. The two mortgages
exchange ranks when registration misses the verified period by one day. A date
with no evidence of post-delivery registration leaves that pair unresolved. -/
theorem lien_price_floating_three_claims :
    let floating := SecurityRight.mortgage (some 50)
    let price := fun day => SecurityRight.pmsi 100 (some day)
    pairwisePriority .lien (price 110) = .firstPrior ∧
    pairwisePriority (price 110) floating = .firstPrior ∧
    pairwisePriority .lien floating = .firstPrior ∧
    pairwisePriority .lien (price 111) = .firstPrior ∧
    pairwisePriority floating (price 111) = .firstPrior ∧
    pairwisePriority (price 100) floating = .undetermined := by decide

end CnLaw.Semantics.SecurityPriority
