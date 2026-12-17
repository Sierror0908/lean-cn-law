import Init
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《民法典》买卖合同检验期间、质量保证期与二年通知期限核验（第 620–623 条）

**法源与版别**：《中华人民共和国民法典》，全国库版别键 2020-05-28（通过日），2021-01-01 施行，
语料为 `corpus/civil_code_contracts.md`（第 620–623 条）。《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》
（2020-12-23 法释〔2020〕17号修正，2021-01-01 施行，语料 `corpus/sale_contract_interp.md`）第 12 条只作支持依据，
用于说明“合理期限”由人民法院个案认定、“二年”是最长的合理期限；该解释尚无全国库登记编号，以语料键 `sale_contract_interp` 待登记。

**已建模条款**：约定检验期限与怠于通知视为符合约定（第 620 条、第 621 条第 1 款）、
无约定时的合理期限与自收到标的物之日起二年通知上限、质量保证期适用并排除二年规定（第 621 条第 2 款）、
出卖人知道或者应当知道不符合约定时不受通知时间限制（第 621 条第 3 款）、
约定检验期限过短仅视为外观瑕疵异议期限与法定最低期限底线（第 622 条）以及送货单/确认单签收推定及相反证据推翻（第 623 条）。

**阅读导航**：
1. 类型与法源：瑕疵类型、输入、评估结果、期限类别及第 620–623 条原文；
2. 规则：法定最低期限底线、外部通知上限、通知期限评估、签收单推定；
3. 法源—解释—模型绑定；
4. 性质定理与回归。

## 整日算术口径与未建模范围声明
- 第 621 条第 2 款中的“二年”按 `730` 日（平年整日算术近似，`2 × 365`）建模：设收到标的物之日为 `deliveryDay`，
  则 `[deliveryDay, deliveryDay + 730]` 属于二年通知期内，第 `deliveryDay + 731` 日起逾期视为符合约定；不替代具体个案的闰年或自然年日历核算。
- 第 621 条第 2 款同时设有两道相互独立的限制：自发现或者应当发现之日起的“合理期限”，以及自收到标的物之日起的二年（或质量保证期）外部上限。
  外部上限未届满并不意味着通知已在合理期限内。无适用的约定检验期限时：
  超过外部上限可独立判定为视为符合约定；未超过外部上限的，只有“发现或者应当发现之日”（`discoveryDay`）与
  “合理期限”（`reasonableNoticeDays`）均已由外部认定并传入，才比较 `noticeDay ≤ discoveryDay + reasonableNoticeDays`；
  缺少任一输入时返回 `.undetermined`，不得静默判为 `.timelyNotice`。
- “合理期限”长短（买卖合同解释第 12 条所列综合因素）、“约定检验期限过短”与交易习惯审查、出卖人“知道或者应当知道”的举证
  以及“相反证据足以推翻”的证明标准均属外部事实认定范围，不在本模块建模；本模块只接收其认定结果。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）
- **反空洞锚定理（模型定义若出错则必然编译失败）**：
  1. `art621_two_year_and_warranty_switch_concrete`（`decide` 具体数字锚 #1：在发现日与合理期限已知且不构成限制时，
     第 100 日收货无约定时第 829、830 日通知有效 vs 第 831 日视为符合约定；存在 3 年（1095 日）质量保证期时第 831、1195 日仍有效而第 1196 日逾期；
     存在 1 年（365 日）质量保证期时适用质保期不适用二年，第 466 日即逾期）；
  2. `art621_reasonable_period_missing_input_concrete`（`decide` 具体数字锚 #2：第 0 日收货、第 10 日发现、第 100 日通知时，
     合理期限 30 日为视为符合约定、90 日为及时、未提供为未定；发现日未提供亦为未定；合理期限第 40/41 日边界；超过外部上限仍独立判定）；
  3. `art622_art623_short_period_and_receipt_concrete`（`decide` 具体数字锚 #3：10 日过短约定对外观瑕疵第 111 日逾期，
     但对隐蔽瑕疵回落第 621 条第 2 款，发现日与合理期限已知时第 111 日仍有效、缺失时未定；30 日法定底线覆盖 10 日约定；签收单推定与相反证据推翻）。
- **接口与边界规格定理**：
  `art621_seller_bad_faith_always_unrestricted`、`art621_missing_delivery_day_undetermined`、
  `art621_agreed_period_no_notice_deemed_conforming`、`art621_agreed_period_boundary`、
  `art621_warranty_overrides_two_year_cap`、
  `art621_outer_limit_kind_matches_cap`、`art621_missing_discovery_day_within_cap_undetermined`、`art621_missing_reasonable_period_within_cap_undetermined`、
  `art621_beyond_outer_cap_deemed_conforming`、`art621_reasonable_period_boundary`、
  `art621_timely_without_agreed_period_requires_reasonable_period`、
  `art622_statutory_floor_never_shortened`、`art622_statutory_floor_single_sided`、
  `art622_too_short_agreed_period_only_binds_apparent`、
  `art623_contrary_evidence_rebuts_presumption`、`art623_presumption_requires_no_agreed_period_and_listed_specs`。
-/

namespace CnLaw.Semantics.SaleInspectionPeriod

open CnLaw.LawSource CnLaw.Interpretation

/-! ## 一、类型与法源（第 620–623 条） -/

/-- 民法典第 620 条（全国库版别键 2020-05-28，2021-01-01 施行）：检验义务。 -/
@[legal_source] def art620Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 620, "1"⟩
    quotation := "买受人收到标的物时应当在约定的检验期限内检验。没有约定检验期限的，应当及时检验。" }

/-- 民法典第 621 条第 1 款：约定检验期限内的通知义务与怠于通知的后果。 -/
@[legal_source] def art621AgreedSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "1"⟩
    quotation := "当事人约定检验期限的，买受人应当在检验期限内将标的物的数量或者质量不符合约定的情形通知出卖人。买受人怠于通知的，视为标的物的数量或者质量符合约定。" }

/-- 民法典第 621 条第 2 款：无约定检验期限时的合理期限、二年上限与质量保证期。 -/
@[legal_source] def art621ReasonableSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "2"⟩
    quotation := "当事人没有约定检验期限的，买受人应当在发现或者应当发现标的物的数量或者质量不符合约定的合理期限内通知出卖人。买受人在合理期限内未通知或者自收到标的物之日起二年内未通知出卖人的，视为标的物的数量或者质量符合约定；但是，对标的物有质量保证期的，适用质量保证期，不适用该二年的规定。" }

/-- 民法典第 621 条第 3 款：出卖人知道或者应当知道不符合约定时的例外。 -/
@[legal_source] def art621SellerKnowledgeSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 621, "3"⟩
    quotation := "出卖人知道或者应当知道提供的标的物不符合约定的，买受人不受前两款规定的通知时间的限制。" }

/-- 民法典第 622 条第 1 款：约定检验期限过短时仅视为外观瑕疵异议期限。 -/
@[legal_source] def art622ShortPeriodSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 622, "1"⟩
    quotation := "当事人约定的检验期限过短，根据标的物的性质和交易习惯，买受人在检验期限内难以完成全面检验的，该期限仅视为买受人对标的物的外观瑕疵提出异议的期限。" }

/-- 民法典第 622 条第 2 款：约定期限短于法律、行政法规规定期限时以法定期限为准。 -/
@[legal_source] def art622FloorSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 622, "2"⟩
    quotation := "约定的检验期限或者质量保证期短于法律、行政法规规定期限的，应当以法律、行政法规规定的期限为准。" }

/-- 民法典第 623 条：未约定检验期限时签收单据的检验推定。 -/
@[legal_source] def art623Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 623, "1"⟩
    quotation := "当事人对检验期限未作约定，买受人签收的送货单、确认单等载明标的物数量、型号、规格的，推定买受人已经对数量和外观瑕疵进行检验，但是有相关证据足以推翻的除外。" }

/-- 买卖合同解释第 12 条第 1 款（语料键 sale_contract_interp，未声称全国库编号；
2020-12-23 法释〔2020〕17号修正，2021-01-01 施行）：“合理期限”由人民法院综合个案因素认定。 -/
@[legal_source] def interp12ReasonableSource : SourceText :=
  { provision := ⟨.pending "sale_contract_interp" "最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释",
      "2020-12-23", .ordinary 12, "1"⟩
    quotation := "人民法院具体认定民法典第六百二十一条第二款规定的“合理期限”时，应当综合当事人之间的交易性质、交易目的、交易方式、交易习惯、标的物的种类、数量、性质、安装和使用情况、瑕疵的性质、买受人应尽的合理注意义务、检验方法和难易程度、买受人或者检验人所处的具体环境、自身技能以及其他合理因素，依据诚实信用原则进行判断。" }

/-- 买卖合同解释第 12 条第 2 款：“二年”是最长的合理期限，为不变期间。 -/
@[legal_source] def interp12TwoYearSource : SourceText :=
  { provision := ⟨.pending "sale_contract_interp" "最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释",
      "2020-12-23", .ordinary 12, "2"⟩
    quotation := "民法典第六百二十一条第二款规定的“二年”是最长的合理期限。该期限为不变期间，不适用诉讼时效中止、中断或者延长的规定。" }

/-- 标的物瑕疵类型：外观瑕疵 vs 隐蔽瑕疵（对应第 622 条第 1 款）。
`latent` 表示外观瑕疵以外、需全面检验才能发现的不符合约定情形。 -/
@[legal_model, legal_non_action] inductive DefectType where
  | apparent
  | latent
  deriving Repr, DecidableEq

-- 第 622 条第 1 款只明列“外观瑕疵”；隐蔽瑕疵是其对照状态，不是原文明列词项。
attribute [legal_auxiliary "Counterpart of the listed apparent defect (non-apparent nonconformity); not a term listed in Art. 622(1)."] DefectType.latent

/-- 《民法典》第 620–622 条买卖合同检验通知输入参数（所有可选日期与期限均采用 `Option Nat`，单位为整日）。
- `deliveryDay`：收到标的物之日；`noticeDay`：通知出卖人之日，`none` 表示未通知；
- `discoveryDay`：发现或者应当发现不符合约定之日，是第 621 条第 2 款合理期限的起算日，`none` 表示尚未查明；
- `reasonableNoticeDays`：外部（人民法院个案）认定的合理期限日数，`none` 表示尚未认定，区别于认定为 `0` 日；
- `agreedInspectionDays` / `qualityWarrantyDays` / `statutoryMinDays`：约定检验期限、质量保证期及法律、行政法规规定的最低期限，`none` 表示不存在；
- `agreedTooShortForFullInspection`、`sellerKnewOrOughtNonconforming`：外部认定的第 622 条第 1 款过短结论与第 621 条第 3 款出卖人主观状态。 -/
@[legal_model] structure InspectionInput where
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

/-- 检验通知期限评估结果。
`unrestrictedSellerBadFaith`：不受通知时间限制（第 621 条第 3 款）；`deemedConforming`：视为符合约定；
`timelyNotice`：通知在适用期限内；`undetermined`：必要输入缺失或先后顺序异常，无法判定。 -/
@[legal_model, legal_non_action] inductive InspectionNoticeResult where
  | unrestrictedSellerBadFaith
  | timelyNotice
  | deemedConforming
  | undetermined
  deriving Repr, DecidableEq

-- 第 621 条明列的法律效果只有“视为符合约定”与“不受通知时间的限制”；其余两项是对照与技术状态。
attribute [legal_auxiliary "Contrast state in which the deemed-conformity effect is not triggered; not a separately listed statutory effect."] InspectionNoticeResult.timelyNotice
attribute [legal_auxiliary "Fail-closed technical state for missing or inconsistent inputs; not a statutory effect."] InspectionNoticeResult.undetermined

/-- 第 621 条第 2 款的三类通知期限：自发现或者应当发现之日起的合理期限、自收到标的物之日起的二年，
以及有质量保证期时取代二年的质量保证期。前者与后两者并列适用，后两者择一作为外部上限。 -/
@[legal_model, legal_non_action] inductive NoticeLimitKind where
  | reasonablePeriod
  | twoYears
  | warrantyPeriod
  deriving Repr, DecidableEq

/-! ## 二、规则 -/

/-- 《民法典》第 622 条第 2 款：
“约定的检验期限或者质量保证期短于法律、行政法规规定期限的，应当以法律、行政法规规定的期限为准。” -/
@[legal_model] def effectivePeriodWithStatutoryFloor (agreedOrWarrantyDays statutoryFloorDays : Option Nat) :
    Option Nat :=
  match agreedOrWarrantyDays, statutoryFloorDays with
  | some a, some s => some (max a s)
  | some a, none => some a
  | none, some s => some s
  | none, none => none

/-- 《民法典》第 621 条第 2 款的外部通知上限日数：有质量保证期的适用质量保证期（并受第 622 条第 2 款法定最低期限底线保护），
否则为自收到标的物之日起二年（`730` 日平年整日算术近似）。该上限与“合理期限”相互独立。 -/
@[legal_model] def outerNoticeCapDays (qualityWarrantyDays statutoryMinDays : Option Nat) : Nat :=
  match qualityWarrantyDays with
  | some q =>
    match statutoryMinDays with
    | some s => max q s
    | none => q
  | none => 730

/-- 《民法典》第 621 条第 2 款但书：对标的物有质量保证期的，外部上限的类别是质量保证期，否则是二年。 -/
@[legal_model] def outerLimitKind (qualityWarrantyDays : Option Nat) : NoticeLimitKind :=
  match qualityWarrantyDays with
  | some _ => .warrantyPeriod
  | none => .twoYears

/-- 《民法典》第 620、621、622 条：
- 第 620 条：“买受人收到标的物时应当在约定的检验期限内检验。没有约定检验期限的，应当及时检验。”
- 第 621 条：“当事人约定检验期限的，买受人应当在检验期限内将标的物的数量或者质量不符合约定的情形通知出卖人。买受人怠于通知的，视为标的物的数量或者质量符合约定。当事人没有约定检验期限的，买受人应当在发现或者应当发现标的物的数量或者质量不符合约定的合理期限内通知出卖人。买受人在合理期限内未通知或者自收到标的物之日起二年内未通知出卖人的，视为标的物的数量或者质量符合约定；但是，对标的物有质量保证期的，适用质量保证期，不适用该二年的规定。出卖人知道或者应当知道提供的标的物不符合约定的，买受人不受前两款规定的通知时间的限制。”
- 第 622 条：“当事人约定的检验期限过短，根据标的物的性质和交易习惯，买受人在检验期限内难以完成全面检验的，该期限仅视为买受人对标的物的外观瑕疵提出异议的期限。约定的检验期限或者质量保证期短于法律、行政法规规定期限的，应当以法律、行政法规规定的期限为准。”

防御性口径（无适用的约定检验期限时）：通知超过外部上限的独立判定为 `.deemedConforming`；未超过外部上限时，
合理期限是另一道独立限制，`discoveryDay` 或 `reasonableNoticeDays` 缺失即无法核验，必须 fail-closed 返回 `.undetermined`，
不得因外部上限未届满而静默判为 `.timelyNotice`。 -/
@[legal_model] def evaluateInspectionNotice (inp : InspectionInput) : InspectionNoticeResult :=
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
        let cap := outerNoticeCapDays inp.qualityWarrantyDays inp.statutoryMinDays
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
            | _, _ => .undetermined

/-- 《民法典》第 623 条：
“当事人对检验期限未作约定，买受人签收的送货单、确认单等载明标的物数量、型号、规格的，推定买受人已经对数量和外观瑕疵进行检验，但是有相关证据足以推翻的除外。” -/
@[legal_model] def receiptPresumesApparentInspection (noAgreedPeriod : Bool)
    (receiptListsQtyModelSpec : Bool) (contraryEvidenceRebuts : Bool) : Bool :=
  noAgreedPeriod && receiptListsQtyModelSpec && !contraryEvidenceRebuts

/-! ## 三、法源—解释—模型绑定 -/

/-- 第 622 条第 1 款明列的瑕疵类别只有外观瑕疵。 -/
@[legal_model] def apparentDefectModel : LegalModel (List DefectType) :=
  { reading :=
      { source := art622ShortPeriodSource
        methods := [.literal]
        conclusion := "过短的约定检验期限只约束外观瑕疵的异议；外观瑕疵以外的不符合约定情形不受该期限截断。"
        scopeNote := "仅为瑕疵类别的分类；隐蔽瑕疵是外观瑕疵的对照状态，不是原文明列词项。"
        externalFacts := ["个案瑕疵属于外观瑕疵还是需全面检验才能发现的瑕疵。"] }
    expected := [.apparent] }

/-- 原文“外观瑕疵”对应模型构造子 `apparent`。 -/
@[legal_model] def apparentDefectMapping : LegalModel.EnumerationMapping apparentDefectModel :=
  { entries := [("外观瑕疵", [.apparent])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 621 条第 2、3 款：通知期限评估采用的读法；合理期限与外部上限并列，各自独立。 -/
def noticeReading : Reading SourceText :=
  { source := art621ReasonableSource
    methods := [.literal, .systematic]
    conclusion := "无适用的约定检验期限时，买受人须同时满足自发现或者应当发现之日起的合理期限与自收到标的物之日起二年（有质量保证期的适用质量保证期）的外部上限；超过外部上限的视为符合约定，未超过外部上限但发现日或合理期限未认定的保持未定。有适用的约定检验期限时按该期限判断；出卖人知道或者应当知道不符合约定的，不受通知时间限制。"
    scopeNote := "只比较已由外部认定的日期与期限；不认定合理期限长短、发现或者应当发现之日、检验期限是否过短及出卖人主观状态，也不处理二年的日历核算。"
    supporting :=
      [{ source := art620Source, role := .relatedProvision
         scopeNote := "检验义务的一般规定；本模型只评估通知期限。" },
       { source := art621AgreedSource, role := .relatedProvision
         scopeNote := "有约定检验期限时在该期限内通知，怠于通知的视为符合约定。" },
       { source := art621SellerKnowledgeSource, role := .relatedProvision
         scopeNote := "出卖人知道或者应当知道不符合约定时不受前两款通知时间的限制。" },
       { source := art622ShortPeriodSource, role := .relatedProvision
         scopeNote := "约定期限过短时仅约束外观瑕疵，其余瑕疵回到第 621 条第 2 款。" },
       { source := art622FloorSource, role := .relatedProvision
         scopeNote := "约定检验期限或者质量保证期短于法定期限的以法定期限为准。" },
       { source := interp12ReasonableSource, role := .authoritativeInterpretation
         scopeNote := "合理期限由人民法院综合个案因素认定，故作为外部输入而不由模型推定。" },
       { source := interp12TwoYearSource, role := .authoritativeInterpretation
         scopeNote := "二年是最长的合理期限；二年未届满不等于通知已在合理期限内。" }]
    assumptions := ["日期以整日序号表示，二年按 730 日平年整日算术近似。",
      "noticeDay = none 表示未通知；discoveryDay 或 reasonableNoticeDays 为 none 表示尚未查明或认定，不等同于期限已满足。",
      "通知日早于收货日或早于发现日属先后顺序异常，保持未定。"]
    externalFacts := ["收到标的物之日、发现或者应当发现不符合约定之日与通知之日。",
      "个案合理期限的长短。",
      "是否约定检验期限、该期限是否过短、是否有质量保证期及法律、行政法规规定的最低期限。",
      "出卖人是否知道或者应当知道标的物不符合约定。"] }

/-- 第 621 条第 2 款明列的三类通知期限。 -/
@[legal_model] def noticeLimitKindModel : LegalModel (List NoticeLimitKind) :=
  { reading :=
      { source := art621ReasonableSource
        methods := [.literal]
        conclusion := "无约定检验期限时并列适用合理期限与自收到标的物之日起的二年；有质量保证期的，以质量保证期取代二年。"
        scopeNote := "仅为期限类别的分类；各期限的长短与起算事实由外部认定，合理期限不因外部上限未届满而视为已满足。"
        externalFacts := ["是否有质量保证期及其长短、合理期限的长短与起算日。"] }
    expected := [.reasonablePeriod, .twoYears, .warrantyPeriod] }

/-- 原文三类期限的词项逐一对应构造子。 -/
@[legal_model] def noticeLimitKindMapping : LegalModel.EnumerationMapping noticeLimitKindModel :=
  { entries := [("合理期限内通知出卖人", [.reasonablePeriod]),
                ("自收到标的物之日起二年内", [.twoYears]),
                ("适用质量保证期", [.warrantyPeriod])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def outerLimitKindModel : LegalModel (Option Nat → NoticeLimitKind) :=
  { reading := noticeReading, expected := outerLimitKind }

@[legal_model] def outerNoticeCapModel : LegalModel (Option Nat → Option Nat → Nat) :=
  { reading := noticeReading, expected := outerNoticeCapDays }

@[legal_model] def inspectionNoticeModel : LegalModel (InspectionInput → InspectionNoticeResult) :=
  { reading := noticeReading, expected := evaluateInspectionNotice }

/-- 第 621 条明列的两种法律效果。 -/
@[legal_model] def noticeEffectModel : LegalModel (List InspectionNoticeResult) :=
  { reading :=
      { source := art621ReasonableSource
        methods := [.literal]
        conclusion := "未在适用期限内通知的法律效果是视为标的物的数量或者质量符合约定；出卖人知道或者应当知道不符合约定的，买受人不受通知时间的限制。"
        scopeNote := "仅列明第 621 条的两种法律效果；通知及时与无法判定是对照及技术状态。"
        supporting :=
          [{ source := art621SellerKnowledgeSource, role := .relatedProvision
             scopeNote := "提供“不受前两款规定的通知时间的限制”这一效果的原文。" }]
        externalFacts := ["通知是否在适用期限内以及出卖人的主观状态。"] }
    expected := [.deemedConforming, .unrestrictedSellerBadFaith] }

/-- 第 621 条两种法律效果的原文词项逐一对应结果构造子。 -/
@[legal_model] def noticeEffectMapping : LegalModel.EnumerationMapping noticeEffectModel :=
  { entries := [("视为标的物的数量或者质量符合约定", [.deemedConforming]),
                ("不受前两款规定的通知时间的限制", [.unrestrictedSellerBadFaith])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def statutoryFloorModel : LegalModel (Option Nat → Option Nat → Option Nat) :=
  { reading :=
      { source := art622FloorSource
        methods := [.literal]
        conclusion := "约定的检验期限或者质量保证期与法律、行政法规规定期限并存时取较长者；仅有一方时以该方为准。"
        scopeNote := "限第 622 条第 2 款期限比较；不认定具体法律、行政法规规定的期限是否存在及其长短。"
        assumptions := ["期限以整日数表示；none 表示不存在该期限。"]
        externalFacts := ["约定的检验期限或者质量保证期，以及法律、行政法规规定的期限。"] }
    expected := effectivePeriodWithStatutoryFloor }

@[legal_model] def receiptPresumptionModel : LegalModel (Bool → Bool → Bool → Bool) :=
  { reading :=
      { source := art623Source
        methods := [.literal]
        conclusion := "未约定检验期限且签收单据载明数量、型号、规格的，推定已对数量和外观瑕疵进行检验；有相关证据足以推翻的除外。"
        scopeNote := "限第 623 条推定的成立条件；不建模相反证据的证明标准。"
        externalFacts := ["是否约定检验期限、签收单据载明的内容以及相反证据是否足以推翻。"] }
    expected := receiptPresumesApparentInspection }

/-! ## 四、性质定理与回归 -/

/-- 反空洞锚定理（`decide` 数字锚 #1）：第 621 条二年通知期限（第 729/730 日有效 vs 第 731 日视为符合约定）
及质量保证期（3 年延长 / 1 年替代二年）的精确切换。各例均已提供发现日与足够长的合理期限，使合理期限不构成限制，
从而单独检验外部上限；末两例为缺失发现日与合理期限的对照：超过上限仍独立判定，上限内保持未定。 -/
theorem art621_two_year_and_warranty_switch_concrete :
    evaluateInspectionNotice ⟨some 100, some 800, some 829, none, false, none, none, some 60, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 800, some 830, none, false, none, none, some 60, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 800, some 831, none, false, none, none, some 60, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, some 800, some 831, none, false, some 1095, none, some 400, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 800, some 1195, none, false, some 1095, none, some 400, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 800, some 1196, none, false, some 1095, none, some 400, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, some 400, some 465, none, false, some 365, none, some 100, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, some 400, some 466, none, false, some 365, none, some 100, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, none, some 831, none, false, none, none, none, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, none, some 830, none, false, none, none, none, false, .latent⟩ = .undetermined := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #2）：第 621 条第 2 款合理期限与缺失输入。
无约定检验期限、无质量保证期，第 0 日收货、第 10 日发现、第 100 日通知：合理期限 30 日时视为符合约定，
90 日时及时，未认定时未定（不得判为及时）；发现日未查明时同样未定。合理期限 30 日的边界为第 40 日及时、第 41 日逾期。
超过二年外部上限（第 731 日）无需合理期限即视为符合约定，上限当日（第 730 日）缺失输入仍未定。 -/
theorem art621_reasonable_period_missing_input_concrete :
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, none, none, some 30, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, none, none, none, false, .latent⟩ = .undetermined ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 100, none, false, none, none, some 90, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 0, none, some 100, none, false, none, none, some 30, false, .latent⟩ = .undetermined ∧
    evaluateInspectionNotice ⟨some 0, none, some 100, none, false, none, none, none, false, .latent⟩ = .undetermined ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 40, none, false, none, none, some 30, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 41, none, false, none, none, some 30, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 730, none, false, none, none, none, false, .latent⟩ = .undetermined ∧
    evaluateInspectionNotice ⟨some 0, some 10, some 731, none, false, none, none, none, false, .latent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 0, none, some 731, none, false, none, none, some 30, false, .latent⟩ = .deemedConforming := by
  decide

/-- 反空洞锚定理（`decide` 数字锚 #3）：第 622 条过短约定仅限外观瑕疵、法定底线覆盖及第 623 条签收单推定与推翻。
隐蔽瑕疵回落第 621 条第 2 款后，发现日与合理期限已知时第 111 日通知及时，缺失时保持未定。 -/
theorem art622_art623_short_period_and_receipt_concrete :
    evaluateInspectionNotice ⟨some 100, none, some 111, some 10, true, none, none, none, false, .apparent⟩ = .deemedConforming ∧
    evaluateInspectionNotice ⟨some 100, some 105, some 111, some 10, true, none, none, some 30, false, .latent⟩ = .timelyNotice ∧
    evaluateInspectionNotice ⟨some 100, none, some 111, some 10, true, none, none, none, false, .latent⟩ = .undetermined ∧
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

/-- 规格定理：第 621 条第 1 款约定检验期限（未认定过短、无法定最低期限）的边界：
自收货当日起至第 `deliv + a` 日（含）通知及时，与发现日、合理期限及质量保证期无关。 -/
theorem art621_agreed_period_boundary
    (deliv a n : Nat) (disc q r : Option Nat) (dt : DefectType) (h1 : deliv ≤ n) :
    evaluateInspectionNotice ⟨some deliv, disc, some n, some a, false, q, none, r, false, dt⟩ =
      .timelyNotice ↔ n ≤ deliv + a := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  by_cases h2 : n ≤ deliv + a <;> simp [evaluateInspectionNotice, hnot1, h2]

/-- 规格定理：第 621 条第 2 款存在质量保证期时，适用质量保证期而不适用二年上限（即便超过 730 日仍有效）。
合理期限作为独立限制，须另由 `disc ≤ n ≤ disc + r` 满足。 -/
theorem art621_warranty_overrides_two_year_cap
    (deliv q n disc r : Nat) (h1 : deliv ≤ n) (h2 : n ≤ deliv + q)
    (h3 : disc ≤ n) (h4 : n ≤ disc + r) :
    evaluateInspectionNotice ⟨some deliv, some disc, some n, none, false, some q, none, some r, false, .latent⟩ =
      .timelyNotice := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  have hnot2 : ¬ deliv + q < n := Nat.not_lt.mpr h2
  have hnot3 : ¬ n < disc := Nat.not_lt.mpr h3
  simp [evaluateInspectionNotice, outerNoticeCapDays, hnot1, hnot2, hnot3, h4]

/-- 规格定理：第 621 条第 2 款但书的外部上限择一：无质量保证期时类别为二年、日数为 730；
有质量保证期（无法定最低期限）时类别为质量保证期、日数即该质量保证期，二年不再适用。 -/
theorem art621_outer_limit_kind_matches_cap (q : Nat) (s : Option Nat) :
    outerLimitKind none = .twoYears ∧ outerNoticeCapDays none s = 730 ∧
    outerLimitKind (some q) = .warrantyPeriod ∧ outerNoticeCapDays (some q) none = q := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 规格定理：无约定检验期限且通知未超过外部上限时，发现或者应当发现之日缺失（`discoveryDay = none`）
恒返回 `.undetermined`，无论是否已认定合理期限、是否有质量保证期。 -/
theorem art621_missing_discovery_day_within_cap_undetermined
    (deliv n : Nat) (q s r : Option Nat) (short : Bool) (dt : DefectType)
    (h1 : deliv ≤ n) (h2 : n ≤ deliv + outerNoticeCapDays q s) :
    evaluateInspectionNotice ⟨some deliv, none, some n, none, short, q, s, r, false, dt⟩ =
      .undetermined := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  have hnot2 : ¬ deliv + outerNoticeCapDays q s < n := Nat.not_lt.mpr h2
  simp [evaluateInspectionNotice, hnot1, hnot2]

/-- 规格定理：无约定检验期限且通知未超过外部上限时，合理期限未认定（`reasonableNoticeDays = none`）
恒返回 `.undetermined`，无论发现日是否已知、是否有质量保证期。 -/
theorem art621_missing_reasonable_period_within_cap_undetermined
    (deliv n : Nat) (disc q s : Option Nat) (short : Bool) (dt : DefectType)
    (h1 : deliv ≤ n) (h2 : n ≤ deliv + outerNoticeCapDays q s) :
    evaluateInspectionNotice ⟨some deliv, disc, some n, none, short, q, s, none, false, dt⟩ =
      .undetermined := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  have hnot2 : ¬ deliv + outerNoticeCapDays q s < n := Nat.not_lt.mpr h2
  cases disc <;> simp [evaluateInspectionNotice, hnot1, hnot2]

/-- 规格定理：无约定检验期限时，通知超过外部上限（二年或质量保证期）即视为符合约定，
该判定独立于发现日与合理期限是否已知。 -/
theorem art621_beyond_outer_cap_deemed_conforming
    (deliv n : Nat) (disc q s r : Option Nat) (short : Bool) (dt : DefectType)
    (h : deliv + outerNoticeCapDays q s < n) :
    evaluateInspectionNotice ⟨some deliv, disc, some n, none, short, q, s, r, false, dt⟩ =
      .deemedConforming := by
  have hnot1 : ¬ n < deliv := by omega
  simp [evaluateInspectionNotice, hnot1, h]

/-- 规格定理：无约定检验期限、通知未超过外部上限且发现日与合理期限均已知时，
结果恰由 `n ≤ disc + r` 决定：期限末日（含）及时，次日起视为符合约定。 -/
theorem art621_reasonable_period_boundary
    (deliv disc n r : Nat) (q s : Option Nat) (short : Bool) (dt : DefectType)
    (h1 : deliv ≤ n) (h2 : n ≤ deliv + outerNoticeCapDays q s) (h3 : disc ≤ n) :
    (evaluateInspectionNotice ⟨some deliv, some disc, some n, none, short, q, s, some r, false, dt⟩ =
        .timelyNotice ↔ n ≤ disc + r) ∧
    (evaluateInspectionNotice ⟨some deliv, some disc, some n, none, short, q, s, some r, false, dt⟩ =
        .deemedConforming ↔ disc + r < n) := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  have hnot2 : ¬ deliv + outerNoticeCapDays q s < n := Nat.not_lt.mpr h2
  have hnot3 : ¬ n < disc := Nat.not_lt.mpr h3
  by_cases h4 : n ≤ disc + r
  · have hnot4 : ¬ disc + r < n := Nat.not_lt.mpr h4
    simp [evaluateInspectionNotice, hnot1, hnot2, hnot3, h4, hnot4]
  · have h5 : disc + r < n := Nat.lt_of_not_le h4
    simp [evaluateInspectionNotice, hnot1, hnot2, hnot3, h4, h5]

/-- 规格定理（反隐藏）：无约定检验期限时，模型判为 `.timelyNotice` 必以发现日与合理期限均已提供、
且通知落在 `[disc, disc + r]` 内为前提；外部上限未届满本身从不足以得出“及时”。 -/
theorem art621_timely_without_agreed_period_requires_reasonable_period
    (deliv n : Nat) (disc q s r : Option Nat) (short : Bool) (dt : DefectType)
    (h : evaluateInspectionNotice ⟨some deliv, disc, some n, none, short, q, s, r, false, dt⟩ =
      .timelyNotice) :
    ∃ d p, disc = some d ∧ r = some p ∧ d ≤ n ∧ n ≤ d + p := by
  by_cases c1 : n < deliv
  · simp [evaluateInspectionNotice, c1] at h
  · by_cases c2 : deliv + outerNoticeCapDays q s < n
    · simp [evaluateInspectionNotice, c1, c2] at h
    · cases disc with
      | none => simp [evaluateInspectionNotice, c1, c2] at h
      | some d =>
        cases r with
        | none => simp [evaluateInspectionNotice, c1, c2] at h
        | some p =>
          by_cases c3 : n < d
          · simp [evaluateInspectionNotice, c1, c2, c3] at h
          · by_cases c4 : n ≤ d + p
            · exact ⟨d, p, rfl, rfl, Nat.not_lt.mp c3, c4⟩
            · simp [evaluateInspectionNotice, c1, c2, c3, c4] at h

/-- 规格定理：第 622 条第 2 款约定或质保期限短于法定最低期限时，结果不低于法定最低期限。 -/
theorem art622_statutory_floor_never_shortened (a s : Nat) :
    effectivePeriodWithStatutoryFloor (some a) (some s) = some (max a s) ∧ s ≤ max a s := by
  exact ⟨rfl, Nat.le_max_right a s⟩

/-- 规格定理：第 622 条第 2 款只有一方期限存在时以该方为准，双方均不存在时无期限。 -/
theorem art622_statutory_floor_single_sided (a s : Nat) :
    effectivePeriodWithStatutoryFloor (some a) none = some a ∧
    effectivePeriodWithStatutoryFloor none (some s) = some s ∧
    effectivePeriodWithStatutoryFloor none none = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- 规格定理：第 622 条第 1 款约定检验期限过短时，对隐蔽瑕疵不受该过短期限截断而回落第 621 条第 2 款：
在二年上限内且满足合理期限（`disc ≤ n ≤ disc + r`）的通知及时，与过短约定期限 `a` 的长短无关。 -/
theorem art622_too_short_agreed_period_only_binds_apparent
    (deliv a n disc r : Nat) (h1 : deliv ≤ n) (h2 : n ≤ deliv + 730)
    (h3 : disc ≤ n) (h4 : n ≤ disc + r) :
    evaluateInspectionNotice ⟨some deliv, some disc, some n, some a, true, none, none, some r, false, .latent⟩ =
      .timelyNotice := by
  have hnot1 : ¬ n < deliv := Nat.not_lt.mpr h1
  have hnot2 : ¬ deliv + 730 < n := Nat.not_lt.mpr h2
  have hnot3 : ¬ n < disc := Nat.not_lt.mpr h3
  simp [evaluateInspectionNotice, outerNoticeCapDays, hnot1, hnot2, hnot3, h4]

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
