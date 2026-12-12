import Init

/-!
# 《民法典》买卖合同检验期间、质量保证期与二年通知期限核验（第 620–623 条）

本模块基于仓库已收录的 `corpus/civil_code_contracts.md`（第 620–623 条），对约定检验期限与怠于通知视为符合约定（第 620、621 条第 1 款）、
无约定时的合理期限与自收到标的物之日起二年通知上限、质量保证期优先适用并排除二年规定、出卖人恶意（知道或应当知道不符合约定）不受通知时间限制（第 621 条第 2–3 款）、
约定检验期限过短仅视为外观瑕疵异议期限与法定最低期限底线（第 622 条）以及送货单/确认单签收推定及相反证据推翻（第 623 条）
进行 Lean 4 正面核验。

## 整日算术口径与未建模范围声明
- 第 621 条第 2 款中的“二年”按 `730` 日（平年整日算术近似，`2 × 365`）建模：设收到标的物之日为 `deliveryDay`，
  则 `[deliveryDay, deliveryDay + 730]` 属于二年通知期内，第 `deliveryDay + 731` 日起逾期视为符合约定；不替代具体个案的闰年或自然年日历核算。
- 仓库虽已收录 `corpus/sale_contract_interp.md`（买卖合同司法解释），本专题严格限定于《民法典》第 620–623 条，未引用该解释。
- “合理期限”长短、“约定检验期限过短”与交易习惯审查、出卖人“知道或者应当知道”的举证以及“相反证据足以推翻”的证明标准均属外部事实认定范围，不在本模块建模。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art621_two_year_and_warranty_switch_concrete`（`decide` 具体数字锚 #1：第 100 日收货无约定时第 829、830 日通知有效 vs 第 831 日视为符合约定；存在 3 年（1095 日）质量保证期时第 831、1195 日仍有效而第 1196 日逾期；存在 1 年（365 日）质量保证期时适用质保期不适用二年，第 466 日即逾期）；
  2. `art622_art623_short_period_and_receipt_concrete`（`decide` 具体数字锚 #2：10 日过短约定对外观瑕疵第 111 日逾期，但对隐蔽瑕疵回落二年规则第 111 日仍有效；30 日法定底线覆盖 10 日约定；签收单推定与相反证据推翻）。
- **接口与边界规格定理**：
  `art621_seller_bad_faith_always_unrestricted`、`art621_missing_delivery_day_undetermined`、
  `art621_agreed_period_no_notice_deemed_conforming`、`art621_warranty_overrides_two_year_cap`、
  `art622_statutory_floor_never_shortened`、`art622_too_short_agreed_period_only_binds_apparent`、
  `art623_contrary_evidence_rebuts_presumption`、`art623_presumption_requires_no_agreed_period_and_listed_specs`。
-/

namespace CnLaw.Semantics.SaleInspectionPeriod

/-- 标的物瑕疵类型：外观瑕疵 vs 隐蔽瑕疵（对应第 622 条第 1 款）。 -/
inductive DefectType where
  | apparent
  | latent
  deriving Repr, DecidableEq

/-- 《民法典》第 622 条第 2 款：
“约定的检验期限或者质量保证期短于法律、行政法规规定期限的，应当以法律、行政法规规定的期限为准。” -/
def effectivePeriodWithStatutoryFloor (agreedOrWarrantyDays statutoryFloorDays : Option Nat) :
    Option Nat :=
  match agreedOrWarrantyDays, statutoryFloorDays with
  | some a, some s => some (max a s)
  | some a, none => some a
  | none, some s => some s
  | none, none => none

/-- 《民法典》第 620–622 条买卖合同检验通知输入参数（所有可选日期与期限均采用 `Option Nat`）。 -/
structure InspectionInput where
  deliveryDay : Option Nat
  discoveryDay : Option Nat
  noticeDay : Option Nat
  agreedInspectionDays : Option Nat
  agreedTooShortForFullInspection : Bool
  qualityWarrantyDays : Option Nat
  statutoryMinDays : Option Nat
  reasonableNoticeDays : Option Nat
  sellerKnewOrOughtNonconforming : Bool
  defectType : DefectType
  deriving Repr, DecidableEq

/-- 检验通知期限评估结果。 -/
inductive InspectionNoticeResult where
  | unrestrictedSellerBadFaith
  | timelyNotice
  | deemedConforming
  | undetermined
  deriving Repr, DecidableEq

/-- 《民法典》第 620、621、622 条：
- 第 620 条：“买受人收到标的物时应当在约定的检验期限内检验。没有约定检验期限的，应当及时检验。”
- 第 621 条：“当事人约定检验期限的，买受人应当在检验期限内将标的物的数量或者质量不符合约定的情形通知出卖人。买受人怠于通知的，视为标的物的数量或者质量符合约定。当事人没有约定检验期限的，买受人应当在发现或者应当发现标的物的数量或者质量不符合约定的合理期限内通知出卖人。买受人在合理期限内未通知或者自收到标的物之日起二年内未通知出卖人的，视为标的物的数量或者质量符合约定；但是，对标的物有质量保证期的，适用质量保证期，不适用该二年的规定。出卖人知道或者应当知道提供的标的物不符合约定的，买受人不受前两款规定的通知时间的限制。”
- 第 622 条：“当事人约定的检验期限过短，根据标的物的性质和交易习惯，买受人在检验期限内难以完成全面检验的，该期限仅视为买受人对标的物的外观瑕疵提出异议的期限。约定的检验期限或者质量保证期短于法律、行政法规规定期限的，应当以法律、行政法规规定的期限为准。” -/
def evaluateInspectionNotice (inp : InspectionInput) : InspectionNoticeResult :=
  if inp.sellerKnewOrOughtNonconforming then .unrestrictedSellerBadFaith
  else
    match inp.deliveryDay with
    | none => .undetermined
    | some deliv =>
      let agreedApplies : Bool :=
        match inp.agreedInspectionDays with
        | some _ => !(inp.agreedTooShortForFullInspection && decide (inp.defectType = .latent))
        | none => false
      if agreedApplies then
        match inp.agreedInspectionDays with
        | none => .undetermined
        | some a =>
          let eff := match inp.statutoryMinDays with
            | some s => max a s
            | none => a
          match inp.noticeDay with
          | none => .deemedConforming
          | some n =>
            if n < deliv then .undetermined
            else if n ≤ deliv + eff then .timelyNotice
            else .deemedConforming
      else
        let cap :=
          match inp.qualityWarrantyDays with
          | some q =>
            match inp.statutoryMinDays with
            | some s => max q s
            | none => q
          | none => 730
        match inp.noticeDay with
        | none => .deemedConforming
        | some n =>
          if n < deliv then .undetermined
          else if deliv + cap < n then .deemedConforming
          else
            match inp.discoveryDay, inp.reasonableNoticeDays with
            | some disc, some r =>
              if n < disc then .undetermined
              else if n ≤ disc + r then .timelyNotice
              else .deemedConforming
            | _, _ => .timelyNotice

/-- 《民法典》第 623 条：
“当事人对检验期限未作约定，买受人签收的送货单、确认单等载明标的物数量、型号、规格的，推定买受人已经对数量和外观瑕疵进行检验，但是有相关证据足以推翻的除外。” -/
def receiptPresumesApparentInspection (noAgreedPeriod : Bool)
    (receiptListsQtyModelSpec : Bool) (contraryEvidenceRebuts : Bool) : Bool :=
  noAgreedPeriod && receiptListsQtyModelSpec && !contraryEvidenceRebuts

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 621 条二年通知期限（第 729/730 日有效 vs 第 731 日视为符合约定）
及质量保证期（3 年延长 / 1 年替代二年）的精确切换。 -/
theorem art621_two_year_and_warranty_switch_concrete :
    evaluateInspectionNotice ⟨some 100, none, some 829, none, false, none, none, none, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 830, none, false, none, none, none, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 831, none, false, none, none, none, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, none, some 831, none, false, some 1095, none, none, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 1195, none, false, some 1095, none, none, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 1196, none, false, some 1095, none, none, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, none, some 465, none, false, some 365, none, none, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 466, none, false, some 365, none, none, false, .latent⟩ = .deemedConforming := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 622 条过短约定仅限外观瑕疵、法定底线覆盖及第 623 条签收单推定与推翻。 -/
theorem art622_art623_short_period_and_receipt_concrete :
    evaluateInspectionNotice ⟨some 100, none, some 111, some 10, true, none, none, none, false, .apparent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, none, some 111, some 10, true, none, none, none, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 125, some 10, false, none, some 30, none, false, .apparent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 131, some 10, false, none, some 30, none, false, .apparent⟩ = .deemedConforming ∧
    receiptPresumesApparentInspection true true false = true ∧
    receiptPresumesApparentInspection true true true = false ∧
    receiptPresumesApparentInspection false true false = false := by
  decide

/-- 规格定理：第 621 条第 3 款出卖人知道或应当知道不符合约定时，买受人恒不受通知时间限制。 -/
theorem art621_seller_bad_faith_always_unrestricted (inp : InspectionInput)
    (h : inp.sellerKnewOrOughtNonconforming = true) :
    evaluateInspectionNotice inp = .unrestrictedSellerBadFaith := by
  simp [evaluateInspectionNotice, h]

/-- 规格定理：收货日缺失（`deliveryDay = none`）且出卖人无恶意时返回 `.undetermined`。 -/
theorem art621_missing_delivery_day_undetermined
    (disc n a q s r : Option Nat) (short : Bool) (dt : DefectType) :
    evaluateInspectionNotice ⟨none, disc, n, a, short, q, s, r, false, dt⟩ = .undetermined := by
  rfl

/-- 规格定理：第 621 条约定检验期限内怠于通知（`noticeDay = none`）恒视为符合约定。 -/
theorem art621_agreed_period_no_notice_deemed_conforming
    (deliv a : Nat) (disc q s r : Option Nat) (dt : DefectType) :
    evaluateInspectionNotice ⟨some deliv, disc, none, some a, false, q, s, r, false, dt⟩ =
      .deemedConforming := by
  simp [evaluateInspectionNotice]

/-- 规格定理：第 621 条第 2 款存在质量保证期时，适用质量保证期而不适用二年上限（即便超过 730 日仍有效）。 -/
theorem art621_warranty_overrides_two_year_cap
    (deliv q n : Nat) (h1 : deliv ≤ n) (h2 : n ≤ deliv + q) :
    evaluateInspectionNotice ⟨some deliv, none, some n, none, false, some q, none, none, false, .latent⟩ =
      .timelyNotice := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  have hnot2 : ¬ deliv + q < n := Nat.not_lt.mpr h2
  simp [evaluateInspectionNotice, hnot1, hnot2]

/-- 规格定理：第 622 条第 2 款约定或质保期限短于法定最低期限时，结果不低于法定最低期限。 -/
theorem art622_statutory_floor_never_shortened (a s : Nat) :
    effectivePeriodWithStatutoryFloor (some a) (some s) = some (max a s) ∧ s ≤ max a s := by
  exact ⟨rfl, Nat.le_max_right a s⟩

/-- 规格定理：第 622 条第 1 款约定检验期限过短时，对隐蔽瑕疵不受该过短期限截断而回落第 621 条第 2 款。 -/
theorem art622_too_short_agreed_period_only_binds_apparent
    (deliv a n : Nat) (h1 : deliv ≤ n) (h2 : n ≤ deliv + 730) :
    evaluateInspectionNotice ⟨some deliv, none, some n, some a, true, none, none, none, false, .latent⟩ =
      .timelyNotice := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  have hnot2 : ¬ deliv + 730 < n := Nat.not_lt.mpr h2
  simp [evaluateInspectionNotice, hnot1, hnot2]

/-- 规格定理：第 623 条存在相反证据足以推翻时，签收单推定恒不成立。 -/
theorem art623_contrary_evidence_rebuts_presumption (noAgr listed : Bool) :
    receiptPresumesApparentInspection noAgr listed true = false := by
  cases noAgr <;> cases listed <;> decide

/-- 规格定理：第 623 条签收单推定仅在未约定检验期限且单据载明数量型号规格且无相反证据时成立。 -/
theorem art623_presumption_requires_no_agreed_period_and_listed_specs
    (noAgr listed rebut : Bool) :
    receiptPresumesApparentInspection noAgr listed rebut = true ↔
      noAgr = true ∧ listed = true ∧ rebut = false := by
  cases noAgr <;> cases listed <;> cases rebut <;> decide

end CnLaw.Semantics.SaleInspectionPeriod
