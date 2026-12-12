import Init.Omega

/-!
# 《民法典》第414条第1款：两笔抵押权的清偿顺位与精确分配

本模块只建模同一财产向两个债权人抵押，拍卖、变卖所得价款在第414条第1款下的
顺位与金额分配。两笔抵押权及债权合法有效、担保的是同一财产、价款属于本条变价款、
登记状态与登记时间的先后已经依法确认，均由调用者通过 `article414Applicable` 确认。
登记时间采用能够保持实际先后的自然数序号，而不是仅精确到日的日期。

第（一）项：均已登记且时间不同的，先登记者先受偿；第（二）项：已登记者先于未登记者；
第（三）项：均未登记的，按债权比例分配。两个登记时间序号相同表示现有输入不能确认
先后，返回 `none` 交回查明，不用输入次序或任意编号打破同刻，也不据此认定法律缺陷。
零债权输入同样返回 `none`；变价款可以为零。

金额输入为整数分。输出以 `firstNum / denominator`、`secondNum / denominator` 分表示，
共同分母恒正，保留分以下精确比例，不擅自规定实际支付尾差。`surplusFen` 是超过两笔
债权总额的变价款，不分配给这两笔债权；其后依第413条等规则处理不在本模块范围内。

本模块不是任意数量担保物权的通用排序器，不自动扩张到第414条第2款的其他担保物权，
也不处理第415条抵押与质押竞合、第416条价款优先、留置权、建设工程价款优先权、
最高额抵押、债权转让或执行分配程序。模型只核验现行规则的实现，不登记缺陷或修法主张。
-/

namespace CnLaw.Semantics.MortgagePriority

/-- 已确认的抵押登记状态；登记时间序号必须保留实际登记先后，不能只取日期。 -/
inductive MortgageRegistration where
  | registered (time : Nat)
  | unregistered
  deriving DecidableEq, Repr

/-- 一笔依法确认属于第414条第1款场景的抵押债权，金额单位为分。 -/
structure MortgageClaim where
  claimFen : Nat
  registration : MortgageRegistration
  deriving DecidableEq, Repr

/-- 两债之间的法定清偿关系；输入位置本身不构成优先依据。 -/
inductive PaymentOrder where
  | firstSecond
  | secondFirst
  | proportional
  deriving DecidableEq, Repr

/-- 第414条第1款三项规则；两个已登记时间相同则不能仅凭本模型确定先后。 -/
def registrationOrder : MortgageRegistration → MortgageRegistration → Option PaymentOrder
  | .registered first, .registered second =>
    if first < second then some .firstSecond
    else if second < first then some .secondFirst
    else none
  | .registered _, .unregistered => some .firstSecond
  | .unregistered, .registered _ => some .secondFirst
  | .unregistered, .unregistered => some .proportional

/-- 登记信息能否在不额外假定同刻顺位的情况下确定本条清偿关系。 -/
abbrev HasDeterminateOrder : MortgageRegistration → MortgageRegistration → Prop
  | .registered first, .registered second => first ≠ second
  | _, _ => True

/-- 两笔债权均应为正；零债权不冒充本条所称两笔抵押债权。 -/
abbrev ValidClaims (first second : MortgageClaim) : Prop :=
  0 < first.claimFen ∧ 0 < second.claimFen

structure ExactDistribution where
  firstNum : Nat
  secondNum : Nat
  denominator : Nat
  surplusFen : Nat
  deriving DecidableEq, Repr

/-- 已确定顺位后的精确分配；变价款可以少于、等于或超过两笔债权总额。 -/
def allocate (order : PaymentOrder) (proceedsFen firstClaimFen secondClaimFen : Nat) :
    ExactDistribution :=
  match order with
  | .firstSecond =>
    let first := min proceedsFen firstClaimFen
    let second := min (proceedsFen - first) secondClaimFen
    ⟨first, second, 1, proceedsFen - (firstClaimFen + secondClaimFen)⟩
  | .secondFirst =>
    let second := min proceedsFen secondClaimFen
    let first := min (proceedsFen - second) firstClaimFen
    ⟨first, second, 1, proceedsFen - (firstClaimFen + secondClaimFen)⟩
  | .proportional =>
    let total := firstClaimFen + secondClaimFen
    let pool := min proceedsFen total
    ⟨pool * firstClaimFen, pool * secondClaimFen, if total = 0 then 1 else total,
      proceedsFen - total⟩

/-- 面向调用者的入口：未确认适用前提、零债权或同刻登记均不自动给出金额分配。 -/
def distribute (article414Applicable : Bool) (proceedsFen : Nat)
    (first second : MortgageClaim) : Option ExactDistribution :=
  if article414Applicable = true ∧ ValidClaims first second then
    (registrationOrder first.registration second.registration).map
      (fun order => allocate order proceedsFen first.claimFen second.claimFen)
  else none

/-- 第（一）项：第一笔登记较早时，第一笔先受偿。 -/
theorem earlier_registration_first (first second : Nat) (h : first < second) :
    registrationOrder (.registered first) (.registered second) = some .firstSecond := by
  simp [registrationOrder, h]

/-- 第（一）项：第二笔登记较早时，第二笔先受偿。 -/
theorem later_registration_second (first second : Nat) (h : second < first) :
    registrationOrder (.registered first) (.registered second) = some .secondFirst := by
  have hn : ¬ first < second := by omega
  simp [registrationOrder, h, hn]

/-- 第（二）项：无论输入位置如何，已登记抵押权均先于未登记抵押权。 -/
theorem registered_before_unregistered (time : Nat) :
    registrationOrder (.registered time) .unregistered = some .firstSecond ∧
      registrationOrder .unregistered (.registered time) = some .secondFirst := by
  exact ⟨rfl, rfl⟩

/-- 第（三）项：两笔均未登记时才进入本模块的同顺位比例分配。 -/
theorem unregistered_pair_proportional :
    registrationOrder .unregistered .unregistered = some .proportional := rfl

/-- 同刻登记既不产生任意先后，也不会通过公开入口产出分配结果。 -/
theorem same_registration_time_requires_review (applicable : Bool) (proceedsFen time : Nat)
    (firstClaim secondClaim : Nat) :
    registrationOrder (.registered time) (.registered time) = none ∧
      distribute applicable proceedsFen ⟨firstClaim, .registered time⟩
        ⟨secondClaim, .registered time⟩ = none := by
  simp [registrationOrder, distribute]

/-- 除同刻登记外，四种登记状态组合均能确定第414条第1款的本模块清偿关系。 -/
theorem registrationOrder_isSome_iff (first second : MortgageRegistration) :
    (registrationOrder first second).isSome = true ↔ HasDeterminateOrder first second := by
  cases first with
  | registered firstTime =>
    cases second with
    | registered secondTime =>
      simp only [registrationOrder, HasDeterminateOrder]
      by_cases hFirst : firstTime < secondTime
      · simp [hFirst]
        omega
      · by_cases hSecond : secondTime < firstTime
        · simp [hFirst, hSecond]
          omega
        · simp [hFirst, hSecond]
          omega
    | unregistered => simp [registrationOrder, HasDeterminateOrder]
  | unregistered => cases second <;> simp [registrationOrder, HasDeterminateOrder]

/-- 适用前提和正债权均已确认，并已得到法定顺位时，入口恰好返回该顺位的分配。 -/
theorem distribute_eq_some_of_supported (applicable : Bool) (proceedsFen : Nat)
    (first second : MortgageClaim) (order : PaymentOrder)
    (h : applicable = true ∧ ValidClaims first second)
    (ho : registrationOrder first.registration second.registration = some order) :
    distribute applicable proceedsFen first second =
      some (allocate order proceedsFen first.claimFen second.claimFen) := by
  simp [distribute, h, ho]

/-- `none` 恰好对应适用前提未确认、零债权或同刻登记，不遗漏其他拒绝分支。 -/
theorem distribute_none_iff (applicable : Bool) (proceedsFen : Nat)
    (first second : MortgageClaim) :
    distribute applicable proceedsFen first second = none ↔
      ¬ (applicable = true ∧ ValidClaims first second ∧
        HasDeterminateOrder first.registration second.registration) := by
  by_cases h : applicable = true ∧ ValidClaims first second
  · generalize ho : registrationOrder first.registration second.registration = result
    cases result with
    | none =>
      have hd : ¬ HasDeterminateOrder first.registration second.registration := by
        intro hd
        have hs := (registrationOrder_isSome_iff first.registration second.registration).mpr hd
        rw [ho] at hs
        contradiction
      simp [distribute, h, ho, hd]
    | some order =>
      have hd : HasDeterminateOrder first.registration second.registration := by
        apply (registrationOrder_isSome_iff first.registration second.registration).mp
        rw [ho]
        rfl
      simp [distribute, h, ho, hd]
  · constructor
    · intro _ hs
      exact h ⟨hs.1, hs.2.1⟩
    · intro _
      simp [distribute, h]

/-- 所有分支的共同分母均为正，包括底层零债权防御分支。 -/
theorem allocation_denominator_positive (order : PaymentOrder) (proceeds first second : Nat) :
    0 < (allocate order proceeds first second).denominator := by
  cases order <;> simp [allocate]
  split <;> omega

/-- 零变价款不向任一债权分配，也不虚构余额。 -/
theorem zero_proceeds_allocate (order : PaymentOrder) (first second : Nat) :
    (allocate order 0 first second).firstNum = 0 ∧
      (allocate order 0 first second).secondNum = 0 ∧
      (allocate order 0 first second).surplusFen = 0 := by
  cases order <;> simp [allocate]

/-- 变价款覆盖两债总额时，两债恰好足额受偿，超过部分全部记为余额。 -/
theorem full_claims_when_proceeds_cover_total (order : PaymentOrder) (proceeds first second : Nat)
    (h : first + second ≤ proceeds) :
    (allocate order proceeds first second).firstNum =
        first * (allocate order proceeds first second).denominator ∧
      (allocate order proceeds first second).secondNum =
        second * (allocate order proceeds first second).denominator ∧
      (allocate order proceeds first second).surplusFen = proceeds - (first + second) := by
  cases order with
  | firstSecond => simp [allocate] at *; omega
  | secondFirst => simp [allocate] at *; omega
  | proportional =>
    simp only [allocate]
    rw [Nat.min_eq_right h]
    split
    · rename_i ht
      have hf : first = 0 := by omega
      have hs : second = 0 := by omega
      simp [hf, hs]
    · simp [Nat.mul_comm]

/-- 两笔受偿额的精确总和等于变价款与两债总额的较小者。 -/
theorem allocation_conserved (order : PaymentOrder) (proceeds first second : Nat) :
    (allocate order proceeds first second).firstNum +
        (allocate order proceeds first second).secondNum =
      min proceeds (first + second) * (allocate order proceeds first second).denominator := by
  cases order with
  | firstSecond => simp [allocate]; omega
  | secondFirst => simp [allocate]; omega
  | proportional =>
    simp only [allocate]
    split
    · rename_i h
      simp [h]
    · exact (Nat.mul_add _ _ _).symm

/-- 把超额变价款计入后，全部分价款均有去向，且不以分以下舍入破坏守恒。 -/
theorem proceeds_accounted_for (order : PaymentOrder) (proceeds first second : Nat) :
    (allocate order proceeds first second).firstNum +
        (allocate order proceeds first second).secondNum +
        (allocate order proceeds first second).surplusFen *
          (allocate order proceeds first second).denominator =
      proceeds * (allocate order proceeds first second).denominator := by
  rw [allocation_conserved, ← Nat.add_mul]
  have h : min proceeds (first + second) +
      (allocate order proceeds first second).surplusFen = proceeds := by
    cases order <;> simp [allocate] <;> omega
  rw [h]

/-- 任一笔精确受偿额均不超过其债权额，零债权也不会获得分配。 -/
theorem allocation_no_overpayment (order : PaymentOrder) (proceeds first second : Nat) :
    (allocate order proceeds first second).firstNum ≤
        first * (allocate order proceeds first second).denominator ∧
      (allocate order proceeds first second).secondNum ≤
        second * (allocate order proceeds first second).denominator := by
  cases order with
  | firstSecond => simp [allocate]; omega
  | secondFirst => simp [allocate]; omega
  | proportional =>
    simp only [allocate]
    split
    · rename_i h
      have hf : first = 0 := by omega
      have hs : second = 0 := by omega
      simp [hf, hs]
    · constructor
      · simpa [Nat.mul_comm] using
          Nat.mul_le_mul_right first (Nat.min_le_right proceeds (first + second))
      · simpa [Nat.mul_comm] using
          Nat.mul_le_mul_right second (Nat.min_le_right proceeds (first + second))

/-- 第一笔优先时，其未足额受偿则第二笔不得获偿。 -/
theorem first_priority_not_bypassed (proceeds first second : Nat)
    (h : (allocate .firstSecond proceeds first second).firstNum < first) :
    (allocate .firstSecond proceeds first second).secondNum = 0 := by
  simp [allocate] at *
  omega

/-- 第二笔优先时，其未足额受偿则第一笔不得获偿。 -/
theorem second_priority_not_bypassed (proceeds first second : Nat)
    (h : (allocate .secondFirst proceeds first second).secondNum < second) :
    (allocate .secondFirst proceeds first second).firstNum = 0 := by
  simp [allocate] at *
  omega

/-- 固定两债及顺位时，增加变价款不会降低任一受偿额或减少超额余额。 -/
theorem allocation_monotone_proceeds (order : PaymentOrder) (before after first second : Nat)
    (h : before ≤ after) :
    (allocate order before first second).firstNum ≤
        (allocate order after first second).firstNum ∧
      (allocate order before first second).secondNum ≤
        (allocate order after first second).secondNum ∧
      (allocate order before first second).surplusFen ≤
        (allocate order after first second).surplusFen ∧
      (allocate order before first second).denominator =
        (allocate order after first second).denominator := by
  cases order with
  | firstSecond => simp [allocate]; omega
  | secondFirst => simp [allocate]; omega
  | proportional =>
    simp only [allocate]
    have hm : min before (first + second) ≤ min after (first + second) := by omega
    exact ⟨Nat.mul_le_mul_right first hm, Nat.mul_le_mul_right second hm,
      Nat.sub_le_sub_right h (first + second), True.intro⟩

/-- 两笔均未登记时，交换输入位置只交换对应受偿额，不优待先列出的一方。 -/
theorem proportional_swap (proceeds first second : Nat) :
    (allocate .proportional proceeds first second).firstNum =
        (allocate .proportional proceeds second first).secondNum ∧
      (allocate .proportional proceeds first second).secondNum =
        (allocate .proportional proceeds second first).firstNum ∧
      (allocate .proportional proceeds first second).denominator =
        (allocate .proportional proceeds second first).denominator ∧
      (allocate .proportional proceeds first second).surplusFen =
        (allocate .proportional proceeds second first).surplusFen := by
  simp [allocate, Nat.add_comm]

/-- 交叉相乘核验未登记两债始终保持债权比例；零债权项也得到零分配。 -/
theorem proportional_ratio (proceeds first second : Nat) :
    (allocate .proportional proceeds first second).firstNum * second =
      (allocate .proportional proceeds first second).secondNum * first := by
  simp [allocate, Nat.mul_comm, Nat.mul_left_comm]

/-- 第一笔6000元在第20序号登记，第二笔4000元在第10序号登记；变价5000元时第二笔先足额受偿。 -/
theorem earlier_registered_distribution_example :
    distribute true 500_000 ⟨600_000, .registered 20⟩ ⟨400_000, .registered 10⟩ =
      some ⟨100_000, 400_000, 1, 0⟩ := by
  decide

/-- 两笔均未登记，债权6000元、4000元，变价3000元：分别精确受偿1800元、1200元。 -/
theorem unregistered_distribution_example :
    distribute true 300_000 ⟨600_000, .unregistered⟩ ⟨400_000, .unregistered⟩ =
      some ⟨180_000_000_000, 120_000_000_000, 1_000_000, 0⟩ := by
  decide

/-- 变价1分、未登记债权各为1分与2分：精确输出1/3分、2/3分，不向下取整为零。 -/
theorem fractional_fen_preserved :
    distribute true 1 ⟨1, .unregistered⟩ ⟨2, .unregistered⟩ = some ⟨1, 2, 3, 0⟩ := by
  decide

end CnLaw.Semantics.MortgagePriority
