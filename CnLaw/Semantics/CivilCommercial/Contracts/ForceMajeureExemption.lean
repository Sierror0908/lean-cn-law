import Init

/-!
# CnLaw.Semantics.ForceMajeureExemption — 《民法典》不可抗力免责语义建模、免责分档守恒证明与迟延后禁止援引悬崖

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 590 条，语料第 535 行），对《中华人民共和国民法典》
（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）中不可抗力免责规则进行 Lean 4 正面核验。计量口径：金额统一
以分（fen）为货币计量单位（1 元 = 100 分）；日期以“日序号”自然数表示；责任金额、免除金额与剩余责任金额均以
`Option Nat` 承载，`none` 表示尚未确定，不静默归零；期间口径与 `CivilTimeLimits.lean` 一致。

**语料位置说明**：第 590 条位于《民法典》合同编通则，原文收录于 `corpus/civil_code_contracts.md`（第 535 行），
本模块逐字引用该条全文，并已与聚法现行版《中华人民共和国民法典》（2020 年，law_uuid
`b21469a7f5cdcf82352d3b4eefc4804f`）第 590 条交叉核对一致（2026-12-12）。

规范内容：第 590 条第 1 款规定“当事人一方因不可抗力不能履行合同的，根据不可抗力的影响，部分或者全部免除责任，但是法律另有规定的除外。”据此，免责范围与不可抗力的影响程度相对应：全部不能履行的全部免除，部分不能履行的按比例部分免除；法律另有规定的，不适用本款。
同条第 1 款后段规定“因不可抗力不能履行合同的，应当及时通知对方，以减轻可能给对方造成的损失，并应当在合理期限内提供证明。”据此，受不可抗力影响一方负有及时通知与合理期限内提供证明的义务，义务是否履行以布尔门控计入免责。
第 2 款规定“当事人迟延履行后发生不可抗力的，不免除其违约责任。”据此，迟延履行后发生不可抗力的，免除比例恒为零——迟延后禁止援引悬崖。

## 编号发现列表

1. **免责比例与影响档位的对应**（第 590 条第 1 款）：以影响档位 `Impact`（`part bps` 或 `total`）与影响比例
   `impactBps` 建模根据不可抗力的影响部分或者全部免除责任。证明 `art590_exemption_bps_iff`、
   `art590_exemption_bps_le`、`art590_impact_bps_ne_zero`。
2. **迟延后禁止援引悬崖**（第 590 条第 2 款）：迟延履行后发生不可抗力的，免除比例恒为 0，且免除比例为正必以
   非迟延为前提。证明 `art590_delay_bars_exemption`、`art590_exemption_pos_no_delay`。
3. **通知与证明义务布尔门控**（第 590 条第 1 款后段）：通知日、证明日、通知截止日与证明截止日均以 `Option Nat`
   记载，未记载或者晚于截止日的义务不履行，免除比例归零。证明 `art590_timely_notice_iff`、
   `art590_timely_proof_iff`、`art590_no_notice_day_not_timely`、`art590_no_proof_deadline_not_timely`、
   `art590_notice_proof_gate`。
4. **法律另有规定的除外**（第 590 条第 1 款但书）：法律另有规定的，免除比例为 0。证明
   `art590_special_law_bars`、`art590_exemption_bps_zero_iff`。
5. **不可抗力发生日的 `Option Nat` 承载**：发生日存在与否决定能否进入免责评价。证明
   `art590_has_force_majeure_day_some_iff`、`art590_no_force_majeure_day_bars`。
6. **免责分档判定**（第 590 条第 1 款）：免除比例为 0 对应无免除；为 10000 对应全部免除；介于其间对应部分免除。
   证明 `art590_tier_full_iff_bps`、`art590_tier_none_iff_bps`、`art590_full_exemption_iff`、
   `art590_partial_tier_iff`、`art590_no_exemption_iff`。
7. **免除比例守恒**（第 590 条第 1 款）：在影响档位有效的模型域内，免除比例与剩余比例之和恒为 10000。证明
   `art590_rate_conserved`。
8. **金额守恒**（第 590 条第 1 款）：责任金额确定时，免除金额与剩余责任金额之和恒等于责任金额；责任金额未确定
   时两者均为 `none`，不静默归零。证明 `art590_amount_none_iff`、`art590_residual_none_iff`、
   `art590_liability_none_not_zero`、`art590_amount_conserved`。
9. **全部免除与剩余为零的等价**（第 590 条第 1 款）：责任金额确定且为正时，剩余责任金额为 0 当且仅当全部免除。
   证明 `art590_residual_zero_key`、`art590_residual_zero_iff_full`、`art590_full_exemption_amount_iff`。
10. **部分影响 30% / 70% 分档算例**（第 590 条第 1 款）：责任金额 1,000,000 分时，30% 影响免除 300,000 分、
    剩余 700,000 分；70% 影响免除 700,000 分、剩余 300,000 分；全部不能履行免除 1,000,000 分、剩余 0 分。
    证明 `art590_tiers_concrete`、`art590_partial_amount_concrete`。
11. **迟延前 / 迟延后两态算例**（第 590 条第 2 款）：同一全部不能履行，迟延前发生免除 1,000,000 分，迟延后发生
    免除 0 分。证明 `art590_delay_two_states_concrete`、`art590_delay_cliff_concrete`。
12. **通知证明违约算例**（第 590 条第 1 款后段）：未及时通知或者未在合理期限内提供证明的，免除比例归零。
    证明 `art590_notice_proof_cliff_concrete`。

## 具体算例（悬崖两侧）
- **全部不能履行（全部免除）**：甲应于第 100 日向乙交付货物，第 100 日地震致货物全损，甲不能履行。责任金额
  1,000,000 分，甲于第 100 日及时通知并于第 105 日提供证明，且不可抗力发生于迟延之前——全部免除 1,000,000 分，
  剩余 0 分。
- **部分不能履行（30% / 70% 分档）**：同一批货物因不可抗力部分毁损，影响比例 30% 时免除 300,000 分、剩余
  700,000 分；影响比例 70% 时免除 700,000 分、剩余 300,000 分——部分免除与影响比例同比例。
- **迟延前 / 迟延后两态**：甲本应第 50 日交付，迟延至第 100 日仍未交付，第 100 日发生不可抗力致不能履行。若
  不可抗力发生于第 50 日之前（迟延前），可免除 1,000,000 分；发生于迟延之后（第 50 日之后），免除 0 分。
- **未及时通知 / 未提供证明**：甲虽遇不可抗力，但未及时通知乙，或者未在合理期限内提供证明，免除比例归零。

建模边界：本模块不建模不可抗力的构成要件（不能预见、不能避免、不能克服）之事实认定，仅以影响档位与发生日作为
输入；不建模第 563–566 条合同解除规则（`Contracts/Termination.lean` 核验解除事由、解除权行使期限与解除后果，
本模块中不可抗力致不能履行产生的是违约责任免除，与合同解除权不同制度）；不建模第 591 条减损义务（同批
`damage-mitigation-split` 专题核验违约后扩大的损失不得请求赔偿，本模块的通知义务以减轻可能给对方造成的损失
为指向，与受害方减损义务不同主体不同制度）；不建模不可抗力的具体类型、影响比例的事实核定、通知与证明义务
违反在个案中的法律后果（本模块以布尔门控简化为免除比例归零），以及迟延履行与不可抗力之间因果关系的事实
认定。日期以日序号表示，金额以分（fen）计量；本模块不计算期间，期间口径与 `CivilTimeLimits.lean` 一致。
-/

namespace CnLaw.Semantics.ForceMajeureExemption

/-- 不可抗力影响档位：全部不能履行，或者部分不能履行且影响比例以基点计（10000 为全部）。 -/
inductive Impact where
  | part (bps : Nat)
  | total
  deriving Repr, DecidableEq

/-- 影响档位对应的责任免除比例（基点，10000 = 全部免除）。 -/
def impactBps : Impact → Nat
  | .part bps => bps
  | .total => 10000

/-- 影响档位有效：部分不能履行的比例严格介于 0 与 10000 之间；全部不能履行恒有效。 -/
def validImpact (im : Impact) : Bool :=
  match im with
  | .part bps => bps > 0 && bps < 10000
  | .total => true

/-- 第 590 条不可抗力免责输入：影响档位、迟延前/后发生、法律另有规定、责任金额（分，`none` 表示尚未确定）、
不可抗力发生日、通知日与其截止日、证明日与其截止日（日期均以 `Option Nat` 记载）。 -/
structure ForceMajeureInput where
  impact : Impact
  delayBefore : Bool
  specialLawException : Bool
  liabilityFen : Option Nat
  forceMajeureDay : Option Nat
  noticeDay : Option Nat
  noticeDeadline : Option Nat
  proofDay : Option Nat
  proofDeadline : Option Nat
  deriving Repr, DecidableEq

/-- 第 590 条不可抗力的存在以发生日为准：发生日存在即进入免责评价。 -/
def hasForceMajeure (i : ForceMajeureInput) : Bool :=
  i.forceMajeureDay.isSome

/-- 第 590 条及时通知判定：通知日与通知截止日均记载，且不晚于截止日的，为已及时通知；否则义务不履行。 -/
def timelyNotice (i : ForceMajeureInput) : Bool :=
  match i.noticeDay, i.noticeDeadline with
  | some d, some dl => decide (d ≤ dl)
  | _, _ => false

/-- 第 590 条合理期限内提供证明判定：证明日与证明截止日均记载，且不晚于截止日的，为已提供证明；否则义务不履行。 -/
def timelyProof (i : ForceMajeureInput) : Bool :=
  match i.proofDay, i.proofDeadline with
  | some d, some dl => decide (d ≤ dl)
  | _, _ => false

/-- 第 590 条免责门控：存在不可抗力、无法律另有规定、非迟延履行后发生、已及时通知且已在合理期限内提供证明。 -/
def gatesOk (i : ForceMajeureInput) : Bool :=
  hasForceMajeure i && !i.specialLawException && !i.delayBefore && timelyNotice i && timelyProof i

/-- 第 590 条第 1 款免责比例（基点）：门控齐备的，按不可抗力的影响确定（全部为 10000，部分为影响比例）；
门控不齐备的，免除比例为 0。 -/
def exemptionBps (i : ForceMajeureInput) : Nat :=
  if gatesOk i then impactBps i.impact else 0

/-- 第 590 条免责档位：无免除、部分免除、全部免除。 -/
inductive ExemptionTier where
  | noExemption
  | partialExemption
  | fullExemption
  deriving Repr, DecidableEq

/-- 第 590 条免责档位判定：免除比例为 0 对应无免除；为 10000 对应全部免除；介于其间对应部分免除。 -/
def exemptionTier (i : ForceMajeureInput) : ExemptionTier :=
  if exemptionBps i = 0 then ExemptionTier.noExemption
  else if exemptionBps i = 10000 then ExemptionTier.fullExemption
  else ExemptionTier.partialExemption

/-- 第 590 条免除金额（分）：责任金额未确定时为 `none`，不静默归零；已确定时按免责比例计算。 -/
def exemptAmountFen (i : ForceMajeureInput) : Option Nat :=
  match i.liabilityFen with
  | none => none
  | some L => some (L * exemptionBps i / 10000)

/-- 第 590 条剩余责任金额（分）：责任金额未确定时为 `none`，不静默归零；已确定时为责任金额减去免除金额。 -/
def residualLiabilityFen (i : ForceMajeureInput) : Option Nat :=
  match i.liabilityFen with
  | none => none
  | some L => some (L - L * exemptionBps i / 10000)

/-- 第 590 条剩余责任比例（基点）：与免除比例之和恒为 10000。 -/
def residualBps (i : ForceMajeureInput) : Nat := 10000 - exemptionBps i

/-- 接口与边界规格定理：第 590 条免责门控的充要刻画——存在不可抗力、无法律另有规定、非迟延履行后发生、
已及时通知且已在合理期限内提供证明。 -/
theorem art590_gates_ok_iff (i : ForceMajeureInput) :
    gatesOk i = true ↔
      hasForceMajeure i = true ∧ i.specialLawException = false ∧ i.delayBefore = false ∧
        timelyNotice i = true ∧ timelyProof i = true := by
  cases hf : i.forceMajeureDay <;>
    cases h1 : i.specialLawException <;> cases h2 : i.delayBefore <;>
    cases h3 : timelyNotice i <;> cases h4 : timelyProof i <;>
    simp [gatesOk, hasForceMajeure, hf, h1, h2, h3, h4]

/-- 接口与边界规格定理：影响档位有效时，影响比例恒为正。 -/
theorem art590_impact_bps_ne_zero (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    impactBps i.impact ≠ 0 := by
  cases hi : i.impact
  · rw [hi] at hv
    simp [validImpact] at hv
    simp [impactBps]
    omega
  · simp [impactBps]

/-- 接口与边界规格定理：影响档位有效时，免责比例等于影响比例，当且仅当免责门控齐备。 -/
theorem art590_exemption_bps_iff (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    exemptionBps i = impactBps i.impact ↔ gatesOk i = true := by
  have hpos : impactBps i.impact ≠ 0 := art590_impact_bps_ne_zero i hv
  cases hg : gatesOk i
  · simp [exemptionBps, hg]
    omega
  · simp [exemptionBps, hg]

/-- 接口与边界规格定理：影响档位有效时，免责比例不超过 10000。 -/
theorem art590_exemption_bps_le (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    exemptionBps i ≤ 10000 := by
  cases hg : gatesOk i
  · simp [exemptionBps, hg]
  · simp [exemptionBps, hg, impactBps]
    cases hi : i.impact
    · rename_i bps
      rw [hi] at hv
      simp [validImpact] at hv
      simp
      omega
    · simp

/-- 接口与边界规格定理：影响档位有效时，免责比例为 0 当且仅当免责门控不齐备。 -/
theorem art590_exemption_bps_zero_iff (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    exemptionBps i = 0 ↔ gatesOk i = false := by
  have hpos : impactBps i.impact ≠ 0 := art590_impact_bps_ne_zero i hv
  cases hg : gatesOk i
  · simp [exemptionBps, hg]
  · simp [exemptionBps, hg, hpos]

/-- 一致性定理（迟延后禁止援引悬崖）：迟延履行后发生不可抗力的，免责比例恒为 0。 -/
theorem art590_delay_bars_exemption (i : ForceMajeureInput) (h : i.delayBefore = true) :
    exemptionBps i = 0 := by
  simp [exemptionBps, gatesOk, h]

/-- 一致性定理（禁止援引悬崖的逆）：免责比例为正的，必非迟延履行后发生。 -/
theorem art590_exemption_pos_no_delay (i : ForceMajeureInput) (h : 0 < exemptionBps i) :
    i.delayBefore = false := by
  cases hd : i.delayBefore
  · rfl
  · have hz : exemptionBps i = 0 := art590_delay_bars_exemption i hd
    omega

/-- 接口与边界规格定理：未及时通知或者未在合理期限内提供证明的，免责比例为 0。 -/
theorem art590_notice_proof_gate (i : ForceMajeureInput)
    (h : (!timelyNotice i || !timelyProof i) = true) : exemptionBps i = 0 := by
  simp only [exemptionBps]
  have hg : gatesOk i = false := by
    simp only [gatesOk]
    cases hn : timelyNotice i <;> cases hp : timelyProof i <;> simp [hn, hp] at h ⊢
  simp [hg]

/-- 接口与边界规格定理：法律另有规定的，免责比例为 0。 -/
theorem art590_special_law_bars (i : ForceMajeureInput) (h : i.specialLawException = true) :
    exemptionBps i = 0 := by
  simp [exemptionBps, gatesOk, h]

/-- 接口与边界规格定理：不可抗力的存在性等价于发生日存在。 -/
theorem art590_has_force_majeure_day_some_iff (i : ForceMajeureInput) :
    hasForceMajeure i = true ↔ i.forceMajeureDay.isSome = true := by
  cases hf : i.forceMajeureDay <;> simp [hasForceMajeure, hf]

/-- 接口与边界规格定理：未记载不可抗力发生日的，免责比例为 0，不静默归零。 -/
theorem art590_no_force_majeure_day_bars (i : ForceMajeureInput) (h : i.forceMajeureDay = none) :
    exemptionBps i = 0 := by
  simp [exemptionBps, gatesOk, hasForceMajeure, h]

/-- 接口与边界规格定理：及时通知的充要刻画——通知日与通知截止日均记载且不晚于截止日。 -/
theorem art590_timely_notice_iff (i : ForceMajeureInput) :
    timelyNotice i = true ↔
      ∃ d dl, i.noticeDay = some d ∧ i.noticeDeadline = some dl ∧ d ≤ dl := by
  cases hd : i.noticeDay <;> cases hdl : i.noticeDeadline <;>
    simp [timelyNotice, hd, hdl]

/-- 接口与边界规格定理：合理期限内提供证明的充要刻画——证明日与证明截止日均记载且不晚于截止日。 -/
theorem art590_timely_proof_iff (i : ForceMajeureInput) :
    timelyProof i = true ↔
      ∃ d dl, i.proofDay = some d ∧ i.proofDeadline = some dl ∧ d ≤ dl := by
  cases hd : i.proofDay <;> cases hdl : i.proofDeadline <;>
    simp [timelyProof, hd, hdl]

/-- 接口与边界规格定理：未记载通知日的，通知义务不履行。 -/
theorem art590_no_notice_day_not_timely (i : ForceMajeureInput) (h : i.noticeDay = none) :
    timelyNotice i = false := by
  cases hdl : i.noticeDeadline <;> simp [timelyNotice, h, hdl]

/-- 接口与边界规格定理：未记载证明截止日的，证明义务不履行。 -/
theorem art590_no_proof_deadline_not_timely (i : ForceMajeureInput) (h : i.proofDeadline = none) :
    timelyProof i = false := by
  cases hd : i.proofDay <;> simp [timelyProof, h, hd]

/-- 接口与边界规格定理：全部免除当且仅当免责比例为 10000。 -/
theorem art590_tier_full_iff_bps (i : ForceMajeureInput) :
    exemptionTier i = ExemptionTier.fullExemption ↔ exemptionBps i = 10000 := by
  by_cases hz : exemptionBps i = 0 <;> by_cases hf : exemptionBps i = 10000 <;>
    simp [exemptionTier, hz, hf]

/-- 接口与边界规格定理：无免除当且仅当免责比例为 0。 -/
theorem art590_tier_none_iff_bps (i : ForceMajeureInput) :
    exemptionTier i = ExemptionTier.noExemption ↔ exemptionBps i = 0 := by
  by_cases hz : exemptionBps i = 0 <;> by_cases hf : exemptionBps i = 10000 <;>
    simp [exemptionTier, hz, hf]

/-- 接口与边界规格定理：影响档位有效时，全部免除当且仅当全部不能履行且门控齐备。 -/
theorem art590_full_exemption_iff (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    exemptionTier i = ExemptionTier.fullExemption ↔
      i.impact = Impact.total ∧ gatesOk i = true := by
  rw [art590_tier_full_iff_bps]
  cases hg : gatesOk i
  · simp [exemptionBps, hg]
  · simp only [exemptionBps, hg, impactBps]
    cases hi : i.impact
    · rename_i bps
      rw [hi] at hv
      simp [validImpact] at hv
      obtain ⟨hpos, hlt⟩ := hv
      have hne : bps ≠ 10000 := by omega
      simp [hne]
    · simp

/-- 接口与边界规格定理：影响档位有效时，部分免除当且仅当部分不能履行且门控齐备。 -/
theorem art590_partial_tier_iff (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    exemptionTier i = ExemptionTier.partialExemption ↔
      (∃ bps, i.impact = Impact.part bps) ∧ gatesOk i = true := by
  cases hg : gatesOk i
  · simp [exemptionTier, exemptionBps, hg]
  · simp only [exemptionTier, exemptionBps, hg, impactBps]
    cases hi : i.impact
    · rename_i bps
      rw [hi] at hv
      simp [validImpact] at hv
      obtain ⟨hpos, hlt⟩ := hv
      have hne0 : bps ≠ 0 := by omega
      have hne10000 : bps ≠ 10000 := by omega
      simp [hne0, hne10000]
    · simp

/-- 接口与边界规格定理：影响档位有效时，无免除当且仅当门控不齐备。 -/
theorem art590_no_exemption_iff (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    exemptionTier i = ExemptionTier.noExemption ↔ gatesOk i = false := by
  cases hg : gatesOk i
  · simp [exemptionTier, exemptionBps, hg]
  · simp only [exemptionTier, exemptionBps, hg, impactBps]
    cases hi : i.impact
    · rename_i bps
      rw [hi] at hv
      simp [validImpact] at hv
      obtain ⟨hpos, hlt⟩ := hv
      have hne0 : bps ≠ 0 := by omega
      have hne10000 : bps ≠ 10000 := by omega
      simp [hne0, hne10000]
    · simp

/-- 守恒定理（免除比例守恒）：影响档位有效时，免除比例与剩余比例之和恒为 10000。 -/
theorem art590_rate_conserved (i : ForceMajeureInput) (hv : validImpact i.impact = true) :
    exemptionBps i + residualBps i = 10000 := by
  have hb : exemptionBps i ≤ 10000 := art590_exemption_bps_le i hv
  simp only [residualBps]
  omega

/-- 接口与边界规格定理：责任金额未确定当且仅当免除金额为 `none`。 -/
theorem art590_amount_none_iff (i : ForceMajeureInput) :
    exemptAmountFen i = none ↔ i.liabilityFen = none := by
  cases hl : i.liabilityFen <;> simp [exemptAmountFen, hl]

/-- 接口与边界规格定理：责任金额未确定当且仅当剩余责任金额为 `none`。 -/
theorem art590_residual_none_iff (i : ForceMajeureInput) :
    residualLiabilityFen i = none ↔ i.liabilityFen = none := by
  cases hl : i.liabilityFen <;> simp [residualLiabilityFen, hl]

/-- 接口与边界规格定理（`none` 不静默归零）：责任金额未确定时，免除金额恒非 `some 0`。 -/
theorem art590_liability_none_not_zero (i : ForceMajeureInput) (h : i.liabilityFen = none) :
    exemptAmountFen i ≠ some 0 := by
  cases hl : i.liabilityFen <;> simp [exemptAmountFen, hl] at h ⊢

/-- 接口与边界规格定理：责任金额确定且为正时，剩余金额为零当且仅当免责比例为 10000。 -/
theorem art590_residual_zero_key (L bps : Nat) (hL : 0 < L) (hb : bps ≤ 10000) :
    L - L * bps / 10000 = 0 ↔ bps = 10000 := by
  constructor
  · intro h
    have hle : L * bps / 10000 ≤ L := by
      have h1 : L * bps ≤ L * 10000 := Nat.mul_le_mul_left L hb
      have h2 : L * bps / 10000 ≤ L * 10000 / 10000 := Nat.div_le_div_right h1
      have h3 : L * 10000 / 10000 = L := Nat.mul_div_cancel L (by decide)
      rw [h3] at h2
      exact h2
    have hEq : L * bps / 10000 = L := by omega
    have h4 : 10000 * (L * bps / 10000) ≤ L * bps := Nat.mul_div_le (L * bps) 10000
    rw [hEq] at h4
    have h5 : L * 10000 ≤ L * bps := by rwa [Nat.mul_comm 10000 L] at h4
    have h6 : 10000 ≤ bps := Nat.le_of_mul_le_mul_left h5 hL
    omega
  · intro h
    subst h
    rw [Nat.mul_div_cancel L (by decide)]
    omega

/-- 守恒定理（金额守恒）：责任金额确定时，免除金额与剩余责任金额之和恒等于责任金额。 -/
theorem art590_amount_conserved (i : ForceMajeureInput) (L E R : Nat)
    (hv : validImpact i.impact = true)
    (hL : i.liabilityFen = some L) (hE : exemptAmountFen i = some E)
    (hR : residualLiabilityFen i = some R) : E + R = L := by
  have hb : exemptionBps i ≤ 10000 := art590_exemption_bps_le i hv
  have hE' : E = L * exemptionBps i / 10000 := by
    rw [exemptAmountFen, hL] at hE
    simp at hE
    exact hE.symm
  have hR' : R = L - L * exemptionBps i / 10000 := by
    rw [residualLiabilityFen, hL] at hR
    simp at hR
    exact hR.symm
  have hle : L * exemptionBps i / 10000 ≤ L := by
    have h1 : L * exemptionBps i ≤ L * 10000 := Nat.mul_le_mul_left L hb
    have h2 : L * exemptionBps i / 10000 ≤ L * 10000 / 10000 := Nat.div_le_div_right h1
    have h3 : L * 10000 / 10000 = L := Nat.mul_div_cancel L (by decide)
    rw [h3] at h2
    exact h2
  rw [hE', hR']
  omega

/-- 一致性定理（剩余为零与全部免除等价）：责任金额确定且为正时，剩余责任金额为 0 当且仅当全部免除。 -/
theorem art590_residual_zero_iff_full (i : ForceMajeureInput) (L : Nat)
    (hv : validImpact i.impact = true) (hL : i.liabilityFen = some L) (hLpos : 0 < L) :
    residualLiabilityFen i = some 0 ↔ exemptionTier i = ExemptionTier.fullExemption := by
  have hb : exemptionBps i ≤ 10000 := art590_exemption_bps_le i hv
  have hkey : L - L * exemptionBps i / 10000 = 0 ↔ exemptionBps i = 10000 :=
    art590_residual_zero_key L (exemptionBps i) hLpos hb
  simp [residualLiabilityFen, hL, hkey, art590_tier_full_iff_bps]

/-- 接口与边界规格定理：全部免除的，免除金额恒等于责任金额。 -/
theorem art590_full_exemption_amount_iff (i : ForceMajeureInput) (L : Nat)
    (hL : i.liabilityFen = some L) :
    exemptionTier i = ExemptionTier.fullExemption → exemptAmountFen i = some L := by
  intro ht
  have h10000 : exemptionBps i = 10000 := (art590_tier_full_iff_bps i).mp ht
  simp only [exemptAmountFen, hL, h10000]
  rw [Nat.mul_div_cancel L (by decide)]

/-- 反空洞锚定理（`decide` 枚举锚 #1）：第 590 条免责分档算例——责任金额 1,000,000 分时，全部不能履行
全部免除，30% 影响部分免除 300,000 分，70% 影响部分免除 700,000 分。 -/
theorem art590_tiers_concrete :
    let base : ForceMajeureInput := {
      impact := Impact.total, delayBefore := false, specialLawException := false,
      liabilityFen := some 1000000, forceMajeureDay := some 100,
      noticeDay := some 100, noticeDeadline := some 101,
      proofDay := some 105, proofDeadline := some 110 }
    exemptionTier base = ExemptionTier.fullExemption ∧
    exemptAmountFen base = some 1000000 ∧
    residualLiabilityFen base = some 0 ∧
    exemptionTier { base with impact := Impact.part 3000 } = ExemptionTier.partialExemption ∧
    exemptAmountFen { base with impact := Impact.part 3000 } = some 300000 ∧
    residualLiabilityFen { base with impact := Impact.part 3000 } = some 700000 ∧
    exemptionTier { base with impact := Impact.part 7000 } = ExemptionTier.partialExemption ∧
    exemptAmountFen { base with impact := Impact.part 7000 } = some 700000 ∧
    residualLiabilityFen { base with impact := Impact.part 7000 } = some 300000 := by
  decide

/-- 反空洞锚定理（`decide` 枚举锚 #2）：第 590 条部分影响 30% / 70% 的免除金额与剩余金额算例。 -/
theorem art590_partial_amount_concrete :
    let base : ForceMajeureInput := {
      impact := Impact.part 3000, delayBefore := false, specialLawException := false,
      liabilityFen := some 1000000, forceMajeureDay := some 100,
      noticeDay := some 100, noticeDeadline := some 101,
      proofDay := some 105, proofDeadline := some 110 }
    exemptAmountFen base = some 300000 ∧ residualLiabilityFen base = some 700000 ∧
    exemptAmountFen { base with impact := Impact.part 7000 } = some 700000 ∧
    residualLiabilityFen { base with impact := Impact.part 7000 } = some 300000 ∧
    residualBps base = 7000 ∧ residualBps { base with impact := Impact.part 7000 } = 3000 := by
  decide

/-- 反空洞锚定理（`decide` 枚举锚 #3）：第 590 条第 2 款迟延前 / 迟延后两态——同一全部不能履行，迟延前发生
全部免除，迟延后发生免除比例为 0。 -/
theorem art590_delay_two_states_concrete :
    let base : ForceMajeureInput := {
      impact := Impact.total, delayBefore := false, specialLawException := false,
      liabilityFen := some 1000000, forceMajeureDay := some 100,
      noticeDay := some 100, noticeDeadline := some 101,
      proofDay := some 105, proofDeadline := some 110 }
    exemptionTier base = ExemptionTier.fullExemption ∧
    exemptAmountFen base = some 1000000 ∧ residualLiabilityFen base = some 0 ∧
    exemptionTier { base with delayBefore := true } = ExemptionTier.noExemption ∧
    exemptAmountFen { base with delayBefore := true } = some 0 ∧
    residualLiabilityFen { base with delayBefore := true } = some 1000000 := by
  decide

/-- 反空洞锚定理（`decide` 枚举锚 #4）：第 590 条第 2 款禁止援引悬崖在部分影响下的两侧——70% 影响迟延前发生
免除 700,000 分，迟延后发生免除 0 分。 -/
theorem art590_delay_cliff_concrete :
    let base : ForceMajeureInput := {
      impact := Impact.part 7000, delayBefore := false, specialLawException := false,
      liabilityFen := some 1000000, forceMajeureDay := some 100,
      noticeDay := some 100, noticeDeadline := some 101,
      proofDay := some 105, proofDeadline := some 110 }
    exemptAmountFen base = some 700000 ∧ residualLiabilityFen base = some 300000 ∧
    exemptionBps { base with delayBefore := true } = 0 ∧
    exemptAmountFen { base with delayBefore := true } = some 0 ∧
    residualLiabilityFen { base with delayBefore := true } = some 1000000 := by
  decide

/-- 反空洞锚定理（`decide` 枚举锚 #5）：第 590 条第 1 款后段通知与证明义务违约——未及时通知或者未在合理期限
内提供证明的，免除比例为 0、免除金额为 0。 -/
theorem art590_notice_proof_cliff_concrete :
    let base : ForceMajeureInput := {
      impact := Impact.total, delayBefore := false, specialLawException := false,
      liabilityFen := some 1000000, forceMajeureDay := some 100,
      noticeDay := some 100, noticeDeadline := some 101,
      proofDay := some 105, proofDeadline := some 110 }
    exemptionBps { base with noticeDay := some 200 } = 0 ∧
    exemptAmountFen { base with noticeDay := some 200 } = some 0 ∧
    exemptionBps { base with proofDay := none } = 0 ∧
    exemptAmountFen { base with proofDay := none } = some 0 ∧
    exemptionBps { base with proofDeadline := some 104 } = 0 ∧
    exemptAmountFen { base with proofDeadline := some 104 } = some 0 := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第 590 条免责分档、
迟延前/后两态与通知证明门控算例演示文案。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第590条不可抗力免责：免责分档、迟延后禁止援引与通知证明门控"
  IO.println s!"    - 全部免除(全部不能履行): 档位={repr (CnLaw.Semantics.ForceMajeureExemption.exemptionTier ⟨.total, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)} 免除={repr (CnLaw.Semantics.ForceMajeureExemption.exemptAmountFen ⟨.total, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)} 剩余={repr (CnLaw.Semantics.ForceMajeureExemption.residualLiabilityFen ⟨.total, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)}"
  IO.println s!"    - 部分免除(30%/70%): 免除={repr (CnLaw.Semantics.ForceMajeureExemption.exemptAmountFen ⟨.part 3000, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)}/{repr (CnLaw.Semantics.ForceMajeureExemption.exemptAmountFen ⟨.part 7000, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)} 剩余={repr (CnLaw.Semantics.ForceMajeureExemption.residualLiabilityFen ⟨.part 3000, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)}/{repr (CnLaw.Semantics.ForceMajeureExemption.residualLiabilityFen ⟨.part 7000, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)}"
  IO.println s!"    - 迟延前/后两态(全部不能履行): 免除={repr (CnLaw.Semantics.ForceMajeureExemption.exemptAmountFen ⟨.total, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)}/{repr (CnLaw.Semantics.ForceMajeureExemption.exemptAmountFen ⟨.total, true, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)} 剩余={repr (CnLaw.Semantics.ForceMajeureExemption.residualLiabilityFen ⟨.total, false, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)}/{repr (CnLaw.Semantics.ForceMajeureExemption.residualLiabilityFen ⟨.total, true, false, some 1000000, some 100, some 100, some 101, some 105, some 110⟩)}"
  IO.println s!"    - 通知/证明违约: 通知迟延={CnLaw.Semantics.ForceMajeureExemption.exemptionBps ⟨.total, false, false, some 1000000, some 100, some 200, some 101, some 105, some 110⟩} 未证明={CnLaw.Semantics.ForceMajeureExemption.exemptionBps ⟨.total, false, false, some 1000000, some 100, some 100, some 101, none, some 110⟩}"

end CnLaw.Semantics.ForceMajeureExemption
