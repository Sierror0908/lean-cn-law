/-!
# 《民法典》物权编按份共有处分门槛与优先购买权分层规则

基于 `corpus/civil_code_property.md` 第三百零一、三百零五、三百零六条及
`corpus/civil_code_property_interp1.md` 第九、十一、十二、十三条，形式化以下核心规则：
1. 按份共有重大处分/修缮/变更用途须经占份额三分之二以上（精确交叉乘法 `3 * consenting ≥ 2 * total`）同意，共同共有须全体同意，另有约定除外；
2. 按份共有人对外转让份额时，优先购买权行使期间的四层法定/约定顺位（含通知期间短于 15 日自动抬升至 15 日的防缩水底线，以及未通知且不知情时的 6 个月/180 日最长期间）；
3. 继承/遗赠、共有人内部转让及附加实质性变更条件对优先购买权的排除规则；
4. 两名以上其他共有人同时主张优先购买权且协商不成时，按转让时各自共有份额比例确定购买份额的守恒性。

## 建模边界（未建模范围）
- “同等条件”（价格、履行方式及期限综合认定，解释第 10 条）由外部布尔参数 `matchesEquivalentTerms` 传入；
- 共有人“另有约定”之合同效力及“6 个月”的逐月自然日历差异（本模型以 180 日整日算术近似）属外部事实与日历边界；
- 仅请求撤销或认定对外转让合同无效的救济限制（解释第 12 条第 2 项）与第三人善意取得独立审查不在本模块内。
-/

namespace CnLaw.Semantics.CoOwnershipPreemption

/-- 共有类型。 -/
inductive CoOwnershipKind where
  | byShares
  | joint
  deriving Repr, DecidableEq

/-- 共有物处分/重大修缮/变更用途表决输入。 -/
structure DisposalVote where
  kind : CoOwnershipKind
  /-- 是否有共有人之间关于表决门槛的特别约定。 -/
  hasSpecialAgreement : Bool
  /-- 若有特别约定，该约定条件是否已满足。 -/
  specialAgreementMet : Bool
  /-- 按份共有：同意处分的份额之和。 -/
  consentingShare : Nat
  /-- 按份共有：共有物总份额（必须 > 0）。 -/
  totalShare : Nat
  /-- 共同共有：同意处分的共有人人数。 -/
  consentingCount : Nat
  /-- 共同共有：全体共有人人数（必须 > 0）。 -/
  totalCoOwners : Nat
  deriving Repr, DecidableEq

/-- 《民法典》第三百零一条：
"处分共有的不动产或者动产以及对共有的不动产或者动产作重大修缮、变更性质或者用途的，
应当经占份额三分之二以上的按份共有人或者全体共同共有人同意，但是共有人之间另有约定的除外。"

采用精确交叉乘法 `3 * consentingShare ≥ 2 * totalShare` 避免整数除法截断误差。
当 `totalShare = 0`（按份共有）或 `totalCoOwners = 0`（共同共有）时返回 `false`。 -/
def isDisposalApproved (v : DisposalVote) : Bool :=
  if v.hasSpecialAgreement then
    v.specialAgreementMet
  else
    match v.kind with
    | .byShares =>
        decide (v.totalShare > 0 ∧ v.consentingShare ≤ v.totalShare ∧
          3 * v.consentingShare ≥ 2 * v.totalShare)
    | .joint =>
        decide (v.totalCoOwners > 0 ∧ v.consentingCount = v.totalCoOwners)

/-- 按份共有人优先购买权期间与资格输入（日单位）。 -/
structure PreemptionCase where
  /-- 是否因继承、遗赠等原因发生份额主体变化（解释第 9 条）。 -/
  isInheritanceOrLegacy : Bool
  /-- 是否系按份共有人之间内部转让份额（解释第 13 条）。 -/
  isInternalTransfer : Bool
  /-- 共有人之间是否另行约定前述情形仍享有优先购买权。 -/
  hasOverrideAgreement : Bool
  /-- 共有份额权属转移日。 -/
  transferDay : Nat
  /-- 共有人之间事先约定的优先购买权行使期间（天），`none` 表示无约定或约定不明。 -/
  agreedPeriodDays : Option Nat
  /-- 通知送达日，`none` 表示转让人未发出包含同等条件的通知。 -/
  noticeDeliveredDay : Option Nat
  /-- 通知中载明的行使期间（天），`none` 表示通知未载明期间。 -/
  noticeStatedPeriodDays : Option Nat
  /-- 未通知时，其他共有人知道或应当知道最终同等条件之日，`none` 表示无法确定。 -/
  knownEquivalentTermsDay : Option Nat
  /-- 其他共有人实际主张优先购买权之日，`none` 表示未主张。 -/
  claimDay : Option Nat
  /-- 主张时是否接受同等条件且未提出减少价款、增加负担等实质性变更（解释第 12 条第 1 项）。 -/
  matchesEquivalentTerms : Bool
  deriving Repr, DecidableEq

/-- 《物权编解释（一）》第十一条优先购买权行使截止日计算（整日模型，6 个月按 180 日计）：
"优先购买权的行使期间，按份共有人之间有约定的，按照约定处理；没有约定或者约定不明的，按照下列情形确定：
（一）转让人向其他按份共有人发出的包含同等条件内容的通知中载明行使期间的，以该期间为准；
（二）通知中未载明行使期间，或者载明的期间短于通知送达之日起十五日的，为十五日；
（三）转让人未通知的，为其他按份共有人知道或者应当知道最终确定的同等条件之日起十五日；
（四）转让人未通知，且无法确定其他按份共有人知道或者应当知道最终确定的同等条件的，
为共有份额权属转移之日起六个月。" -/
def preemptionDeadlineDay (c : PreemptionCase) : Nat :=
  match c.agreedPeriodDays with
  | some p =>
      let baseDay :=
        match c.noticeDeliveredDay with
        | some d => d
        | none =>
            match c.knownEquivalentTermsDay with
            | some k => k
            | none => c.transferDay
      baseDay + p
  | none =>
      match c.noticeDeliveredDay with
      | some d =>
          match c.noticeStatedPeriodDays with
          | some p => d + Nat.max p 15
          | none => d + 15
      | none =>
          match c.knownEquivalentTermsDay with
          | some k => k + 15
          | none => c.transferDay + 180

/-- 优先购买权审查结果。 -/
inductive PreemptionOutcome where
  | supported
  | excludedByInheritanceOrLegacy
  | excludedByInternalTransfer
  | rejectedMaterialAlteration
  | noClaimFiled
  | expired
  deriving Repr, DecidableEq

/-- 《民法典》第三百零五、三百零六条及《物权编解释（一）》第九、十一、十二、十三条综合判定。 -/
def evaluatePreemption (c : PreemptionCase) : PreemptionOutcome :=
  if c.isInheritanceOrLegacy ∧ !c.hasOverrideAgreement then
    .excludedByInheritanceOrLegacy
  else if c.isInternalTransfer ∧ !c.hasOverrideAgreement then
    .excludedByInternalTransfer
  else if !c.matchesEquivalentTerms then
    .rejectedMaterialAlteration
  else
    match c.claimDay with
    | none => .noClaimFiled
    | some day =>
        if day ≤ preemptionDeadlineDay c then .supported else .expired

/-- 《民法典》第三百零六条第二款：
"两个以上其他共有人主张行使优先购买权的，协商确定各自的购买比例；
协商不成的，按照转让时各自的共有份额比例行使优先购买权。"

以整数份数计算两位主张人按原有份额比例分得的购买份数及不可整除余数：
返回 `(allocA, allocB, remainder)`，满足 `allocA + allocB + remainder = transferredShare`。 -/
def allocateCompetingPreemption (transferredShare shareA shareB : Nat) : Nat × Nat × Nat :=
  let sumAB := shareA + shareB
  if sumAB = 0 then
    (0, 0, transferredShare)
  else
    let allocA := (transferredShare * shareA) / sumAB
    let allocB := (transferredShare * shareB) / sumAB
    let rem := transferredShare - allocA - allocB
    (allocA, allocB, rem)

/-! ### 核心核验定理 -/

/-- 定理 1（第 301 条三分之二精确边界）：按份共有在 100 份中，66 份不通过而 67 份通过；
在 3 份中恰好 2 份通过；共同共有缺 1 人即不通过。 -/
theorem art301_two_thirds_and_joint_concrete :
    isDisposalApproved ⟨.byShares, false, false, 66, 100, 0, 0⟩ = false ∧
    isDisposalApproved ⟨.byShares, false, false, 67, 100, 0, 0⟩ = true ∧
    isDisposalApproved ⟨.byShares, false, false, 2, 3, 0, 0⟩ = true ∧
    isDisposalApproved ⟨.joint, false, false, 0, 0, 2, 3⟩ = false ∧
    isDisposalApproved ⟨.joint, false, false, 0, 0, 3, 3⟩ = true := by
  decide

/-- 定理 2（第 301 条总份额为零防御）：无特别约定时，总份额为 0 的按份共有投票恒不通过。 -/
theorem art301_zero_total_share_rejected (c : Nat) :
    isDisposalApproved ⟨.byShares, false, false, c, 0, 0, 0⟩ = false := by
  simp [isDisposalApproved]

/-- 定理 3（解释第 11 条第 2 项防缩水底线）：无事先约定时，即便转让人通知载明短于 15 日的期间，
法定截止日恒不早于通知送达日起满 15 日。 -/
theorem interp1_art11_notice_floor_at_least_15
    (c : PreemptionCase) (d : Nat)
    (hNoAgree : c.agreedPeriodDays = none)
    (hNotice : c.noticeDeliveredDay = some d) :
    preemptionDeadlineDay c ≥ d + 15 := by
  cases hN : c.noticeStatedPeriodDays with
  | none => simp [preemptionDeadlineDay, hNoAgree, hNotice, hN]
  | some p => simp [preemptionDeadlineDay, hNoAgree, hNotice, hN, Nat.max_def]; split <;> omega

/-- 定理 4（解释第 11 条第 4 项 `none` 兜底分支）：无约定、未通知且无法确定知情日（全为 `none`）时，
优先购买权截止日精确为权属转移日起 180 日（6 个月）。 -/
theorem interp1_art11_all_none_fallback_180
    (c : PreemptionCase)
    (h1 : c.agreedPeriodDays = none)
    (h2 : c.noticeDeliveredDay = none)
    (h3 : c.knownEquivalentTermsDay = none) :
    preemptionDeadlineDay c = c.transferDay + 180 := by
  unfold preemptionDeadlineDay
  rw [h1, h2, h3]

/-- 定理 5（解释第 11 条四层截止日断崖具体算例）：
- 通知第 100 日送达但仅给 5 天 → 法定抬升至第 115 日，第 115 日主张受支持、第 116 日过期；
- 通知第 100 日送达并给 30 天 → 以第 130 日为准；
- 未通知且不知情（权属第 200 日转移）→ 第 380 日受支持、第 381 日过期。 -/
theorem interp1_art11_deadline_cliffs_concrete :
    let base : PreemptionCase :=
      { isInheritanceOrLegacy := false, isInternalTransfer := false, hasOverrideAgreement := false,
        transferDay := 200, agreedPeriodDays := none, noticeDeliveredDay := some 100,
        noticeStatedPeriodDays := some 5, knownEquivalentTermsDay := none,
        claimDay := some 115, matchesEquivalentTerms := true }
    preemptionDeadlineDay base = 115 ∧
    evaluatePreemption base = .supported ∧
    evaluatePreemption { base with claimDay := some 116 } = .expired ∧
    preemptionDeadlineDay { base with noticeStatedPeriodDays := some 30 } = 130 ∧
    evaluatePreemption { base with noticeDeliveredDay := none, claimDay := some 380 } = .supported ∧
    evaluatePreemption { base with noticeDeliveredDay := none, claimDay := some 381 } = .expired := by
  decide

/-- 定理 6（解释第 9 条排除规则）：因继承/遗赠发生份额变动且无另行约定时，优先购买权恒不予支持。 -/
theorem interp1_art9_inheritance_excluded
    (c : PreemptionCase)
    (hInh : c.isInheritanceOrLegacy = true)
    (hNoOv : c.hasOverrideAgreement = false) :
    evaluatePreemption c = .excludedByInheritanceOrLegacy := by
  simp [evaluatePreemption, hInh, hNoOv]

/-- 定理 7（解释第 13 条内部转让排除）：按份共有人之间内部转让且无另行约定时，优先购买权恒不予支持。 -/
theorem interp1_art13_internal_transfer_excluded
    (c : PreemptionCase)
    (hNotInh : c.isInheritanceOrLegacy = false)
    (hInt : c.isInternalTransfer = true)
    (hNoOv : c.hasOverrideAgreement = false) :
    evaluatePreemption c = .excludedByInternalTransfer := by
  simp [evaluatePreemption, hNotInh, hInt, hNoOv]

/-- 定理 8（解释第 12 条第 1 项实质变更拒绝与 `claimDay = none` 分支）：
提出减价等实质性变更恒被拒绝；未主张（`claimDay = none`）恒返回 `noClaimFiled`。 -/
theorem interp1_art12_material_alteration_and_none_claim
    (c : PreemptionCase)
    (hNotInh : c.isInheritanceOrLegacy = false)
    (hNotInt : c.isInternalTransfer = false) :
    (c.matchesEquivalentTerms = false → evaluatePreemption c = .rejectedMaterialAlteration) ∧
    (c.matchesEquivalentTerms = true → c.claimDay = none → evaluatePreemption c = .noClaimFiled) := by
  constructor
  · intro hM
    simp [evaluatePreemption, hNotInh, hNotInt, hM]
  · intro hM hNone
    simp [evaluatePreemption, hNotInh, hNotInt, hM, hNone]

/-- 定理 9（第 306 条第 2 款比例分配守恒性）：两名其他共有人按原有份额比例分配待转份额时，
两人所得之和不超过待转份额且加上余数精确守恒。 -/
theorem art306_competing_allocation_conserved (t a b : Nat) :
    let (allocA, allocB, rem) := allocateCompetingPreemption t a b
    allocA + allocB ≤ t ∧ allocA + allocB + rem = t := by
  unfold allocateCompetingPreemption
  by_cases h0 : a + b = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < a + b := Nat.pos_of_ne_zero h0
    have hle : (t * a) / (a + b) + (t * b) / (a + b) ≤ t := by
      have h1 : (t * a) / (a + b) * (a + b) ≤ t * a := Nat.div_mul_le_self (t * a) (a + b)
      have h2 : (t * b) / (a + b) * (a + b) ≤ t * b := Nat.div_mul_le_self (t * b) (a + b)
      have h3 : ((t * a) / (a + b) + (t * b) / (a + b)) * (a + b) ≤ t * (a + b) :=
        calc ((t * a) / (a + b) + (t * b) / (a + b)) * (a + b)
            = (t * a) / (a + b) * (a + b) + (t * b) / (a + b) * (a + b) := Nat.add_mul _ _ _
          _ ≤ t * a + t * b := Nat.add_le_add h1 h2
          _ = t * (a + b) := (Nat.mul_add _ _ _).symm
      exact Nat.le_of_mul_le_mul_right h3 hpos
    omega

/-- 定理 10（第 306 条第 2 款比例分配具体算例）：待转 30 份，甲原有 40 份、乙原有 20 份，
按 2:1 精确分得 (20, 10, 0)；若待转 10 份，甲 2 份、乙 1 份，则分得 (6, 3, 1) 且总和守恒。 -/
theorem art306_competing_allocation_concrete :
    allocateCompetingPreemption 30 40 20 = (20, 10, 0) ∧
    allocateCompetingPreemption 10 2 1 = (6, 3, 1) := by
  decide

end CnLaw.Semantics.CoOwnershipPreemption
