import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Insurance.Common

/-!
# 《中华人民共和国保险法》第七章法律责任（上）：非法经营与机构行政罚则（第158至170条）

- **正式法名**：《中华人民共和国保险法》（全国目录 `cn_03_010`）
- **版本与施行**：2015 年 4 月 24 日第三次修正并施行（逐字核对固定镜像
  `lexifina/china-law@8cfb75cfc5/法律/保险法`，共 13 条，全部属于未覆盖目标条款）。
- **已建模条款**（13 条）：第 158 条擅自设立保险/资管公司或非法经营商业保险（20 万元分界 1–5 倍与 20 万–100 万连续阶梯）、
  **第 159 条擅自设立或无证从事保险代理/经纪（5 万元分界 1–5 倍与 5 万–30 万阶梯，显性证出 `[5万元, 6万元)` 区间罚款法定上限由 30 万元反常骤降至 25 万–30 万元以下之非单调算术断崖定理与精确分见证）**、
  第 160 条超范围经营（10 万元分界 1–5 倍与 10 万–50 万及逾期/严重后果吊证）、
  第 161 条第 116 条违法行为 5 万–30 万与情节严重升级、第 162 条第 84 条违规变更 1 万–10 万、
  第 163 条超额承保情节严重与为无民事行为能力人承保死亡险 5 万–30 万、第 164 条七项违规（含明列词表映射）5 万–30 万与情节严重升级、
  第 165 条代理机构/经纪人违反第 131 条 5 万–30 万与吊证、第 166 条保证金/职责险或专门账簿违规 2 万–10 万与情节严重升级、
  第 167 条聘任无任职资格人员 2 万–10 万、第 168 条转让出租出借许可证 1 万–10 万与情节严重升级、
  第 169 条三类报送/备案/披露违规“先责令限期改正、逾期不改正始罚 1 万–10 万”二阶门槛、
  第 170 条虚假报告/拒绝检查/未用审批备案条款费率 10 万–50 万与情节严重升级。
- **金额口径**：全部法定金额均以精确整数“分”（`1 万元 = 1_000_000 分`）建模，杜绝浮点近似。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.LegalLiabilityPart1

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint

/-- 第158条：擅自设立保险公司/保险资产管理公司或非法经营商业保险之取缔、没收与罚款阶梯（精确分）。 -/
@[legal_model] structure Art158Facts where
  unauthorizedCompanyOrAssetMgrOrIllegalBusiness : FactStatus
  hasIllegalGain : FactStatus
  illegalGainFen : Option Nat
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art158Outcome where
  banAndConfiscationTriggered : FactStatus
  fineWithinStatutoryRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art158IllegalInsuranceOperationPenalty : LegalModel (Art158Facts → Art158Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 158) "1"
      "违反本法规定，擅自设立保险公司、保险资产管理公司或者非法经营商业保险业务的，由保险监督管理机构予以取缔，没收违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得或者违法所得不足二十万元的，处二十万元以上一百万元以下的罚款。")
    "违法所得达20万元（20_000_000分）及以上时法定罚款区间为 `[gain, 5*gain]`；无违法所得或不足20万元时为 `[20_000_000, 100_000_000]`；20万元端点处两档上限均为100万元连续衔接。"
    "违法所得或拟处罚款数额未核定时保持未定。"
    (fun f =>
      let fineOk : FactStatus :=
        match f.hasIllegalGain, f.illegalGainFen, f.imposedFineFen with
        | .negated, _, some fine =>
          FactStatus.ofBool (decide (20000000 ≤ fine ∧ fine ≤ 100000000))
        | .established, some g, some fine =>
          if g < 20000000 then
            FactStatus.ofBool (decide (20000000 ≤ fine ∧ fine ≤ 100000000))
          else
            FactStatus.ofBool (decide (g ≤ fine ∧ fine ≤ 5 * g))
        | _, _, _ => .undetermined
      ⟨f.unauthorizedCompanyOrAssetMgrOrIllegalBusiness,
       f.unauthorizedCompanyOrAssetMgrOrIllegalBusiness.and fineOk⟩)
    (externalFacts := ["是否构成擅自设立/非法经营、有无违法所得、违法所得（分）与拟处罚款（分）"])

theorem art158_illegal_operation_penalty_full_spec (f : Art158Facts) :
    ((art158IllegalInsuranceOperationPenalty.expected f).banAndConfiscationTriggered = .established ↔
      f.unauthorizedCompanyOrAssetMgrOrIllegalBusiness = .established) ∧
    ((art158IllegalInsuranceOperationPenalty.expected f).banAndConfiscationTriggered = .negated ↔
      f.unauthorizedCompanyOrAssetMgrOrIllegalBusiness = .negated) ∧
    ((art158IllegalInsuranceOperationPenalty.expected f).fineWithinStatutoryRange = .established ↔
      f.unauthorizedCompanyOrAssetMgrOrIllegalBusiness = .established ∧
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ 20000000 ≤ fine ∧ fine ≤ 100000000) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 20000000 ∧ 20000000 ≤ fine ∧ fine ≤ 100000000) ∨
           (20000000 ≤ g ∧ g ≤ fine ∧ fine ≤ 5 * g))))) ∧
    ((art158IllegalInsuranceOperationPenalty.expected f).fineWithinStatutoryRange = .negated ↔
      f.unauthorizedCompanyOrAssetMgrOrIllegalBusiness = .negated ∨
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ ¬ (20000000 ≤ fine ∧ fine ≤ 100000000)) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 20000000 ∧ ¬ (20000000 ≤ fine ∧ fine ≤ 100000000)) ∨
           (20000000 ≤ g ∧ ¬ (g ≤ fine ∧ fine ≤ 5 * g)))))) := by
  cases hg : f.hasIllegalGain <;> cases hgv : f.illegalGainFen <;> cases hf : f.imposedFineFen <;>
    simp [art158IllegalInsuranceOperationPenalty, LegalModel.literal, hg, hgv, hf,
      fs_and_eq_established_iff, fs_and_eq_negated_iff]
  · case established.some.some g fine =>
    by_cases hlt : g < 20000000
    · have hge : ¬ 20000000 ≤ g := by omega
      by_cases h1 : 20000000 ≤ fine <;> by_cases h2 : fine ≤ 100000000 <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
    · have hge : 20000000 ≤ g := by omega
      by_cases h1 : g ≤ fine <;> by_cases h2 : fine ≤ 5 * g <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
  · case negated.none.some fine =>
    by_cases h1 : 20000000 ≤ fine <;> by_cases h2 : fine ≤ 100000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega
  · case negated.some.some g fine =>
    by_cases h1 : 20000000 ≤ fine <;> by_cases h2 : fine ≤ 100000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega

/-! ### 第159条：非法代理/经纪罚则与 `[5万元, 6万元)` 法定最高罚款非单调断崖证明 -/

/-- 第159条法定罚款下限与上限计算函数（以精确“分”为单位）：
有违法所得且达 5 万元（`5_000_000` 分）以上为 `[gain, 5 * gain]`；
无违法所得或不足 5 万元为 `[5_000_000, 30_000_000]`。 -/
@[legal_model] def art159FineBounds : LegalModel (Bool → Nat → Nat × Nat) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 159) "1"
      "违反本法规定，擅自设立保险专业代理机构、保险经纪人，或者未取得经营保险代理业务许可证、保险经纪业务许可证从事保险代理业务、保险经纪业务的，由保险监督管理机构予以取缔，没收违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得或者违法所得不足五万元的，处五万元以上三十万元以下的罚款。")
    "如实按原文计算第159条法定罚款闭区间（分）：无违法所得或不足5万元（5_000_000分）为 [5万, 30万]，达5万元以上为 [gain, 5*gain]。"
    "在违法所得处于 [5万元, 6万元) 区间时，按原文上限 5*gain 严格低于不足5万元档的 30 万元上限；本函数忠实反映原文，不隐藏该算术断崖。"
    (fun hasGain gainFen =>
      if !hasGain || gainFen < 5000000 then (5000000, 30000000)
      else (gainFen, 5 * gainFen))

@[legal_model] structure Art159Facts where
  unauthorizedIntermediaryOrUnlicensedOps : FactStatus
  hasIllegalGain : FactStatus
  illegalGainFen : Option Nat
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art159Outcome where
  banAndConfiscationTriggered : FactStatus
  fineWithinStatutoryRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art159IllegalIntermediaryPenalty : LegalModel (Art159Facts → Art159Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 159) "1"
      "违反本法规定，擅自设立保险专业代理机构、保险经纪人，或者未取得经营保险代理业务许可证、保险经纪业务许可证从事保险代理业务、保险经纪业务的，由保险监督管理机构予以取缔，没收违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得或者违法所得不足五万元的，处五万元以上三十万元以下的罚款。")
    "擅自设立专业代理机构/经纪人或无证从业的，予以取缔、没收违法所得并按第159条精确阶梯处以罚款。"
    "对 `[5万元, 6万元)` 区间罚款上限倒挂现象另以全称定理显性证出并交法学复核。"
    (fun f =>
      let fineOk : FactStatus :=
        match f.hasIllegalGain, f.illegalGainFen, f.imposedFineFen with
        | .negated, _, some fine =>
          let (lo, hi) := art159FineBounds.expected false 0
          FactStatus.ofBool (decide (lo ≤ fine ∧ fine ≤ hi))
        | .established, some g, some fine =>
          let (lo, hi) := art159FineBounds.expected true g
          FactStatus.ofBool (decide (lo ≤ fine ∧ fine ≤ hi))
        | _, _, _ => .undetermined
      ⟨f.unauthorizedIntermediaryOrUnlicensedOps,
       f.unauthorizedIntermediaryOrUnlicensedOps.and fineOk⟩)
    (externalFacts := ["是否非法设立/无证代理经纪、有无违法所得、违法所得（分）与拟处罚款（分）"])

theorem art159_illegal_intermediary_penalty_full_spec (f : Art159Facts) :
    ((art159IllegalIntermediaryPenalty.expected f).banAndConfiscationTriggered = .established ↔
      f.unauthorizedIntermediaryOrUnlicensedOps = .established) ∧
    ((art159IllegalIntermediaryPenalty.expected f).banAndConfiscationTriggered = .negated ↔
      f.unauthorizedIntermediaryOrUnlicensedOps = .negated) ∧
    ((art159IllegalIntermediaryPenalty.expected f).fineWithinStatutoryRange = .established ↔
      f.unauthorizedIntermediaryOrUnlicensedOps = .established ∧
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ 5000000 ≤ fine ∧ fine ≤ 30000000) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 5000000 ∧ 5000000 ≤ fine ∧ fine ≤ 30000000) ∨
           (5000000 ≤ g ∧ g ≤ fine ∧ fine ≤ 5 * g))))) ∧
    ((art159IllegalIntermediaryPenalty.expected f).fineWithinStatutoryRange = .negated ↔
      f.unauthorizedIntermediaryOrUnlicensedOps = .negated ∨
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ ¬ (5000000 ≤ fine ∧ fine ≤ 30000000)) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 5000000 ∧ ¬ (5000000 ≤ fine ∧ fine ≤ 30000000)) ∨
           (5000000 ≤ g ∧ ¬ (g ≤ fine ∧ fine ≤ 5 * g)))))) := by
  cases hg : f.hasIllegalGain <;> cases hgv : f.illegalGainFen <;> cases hf : f.imposedFineFen <;>
    simp [art159IllegalIntermediaryPenalty, art159FineBounds, LegalModel.literal, hg, hgv, hf,
      fs_and_eq_established_iff, fs_and_eq_negated_iff]
  · case established.some.some g fine =>
    by_cases hlt : g < 5000000
    · have hge : ¬ 5000000 ≤ g := by omega
      by_cases h1 : 5000000 ≤ fine <;> by_cases h2 : fine ≤ 30000000 <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
    · have hge : 5000000 ≤ g := by omega
      by_cases h1 : g ≤ fine <;> by_cases h2 : fine ≤ 5 * g <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
  · case negated.none.some fine =>
    by_cases h1 : 5000000 ≤ fine <;> by_cases h2 : fine ≤ 30000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega
  · case negated.some.some g fine =>
    by_cases h1 : 5000000 ≤ fine <;> by_cases h2 : fine ≤ 30000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega

/-- 第159条法定最高罚款非单调算术断崖定理（交法学复核定性，不越权断言系立法瑕疵抑或有意留白）：
对任意低于5万元的违法所得 `gLow < 5_000_000`（分）与任意落入 `[5万元, 6万元)` 的更高违法所得
`5_000_000 ≤ gHigh < 6_000_000`（分），第159条对更高违法所得规定的法定最高罚款（`5 * gHigh`）
严格低于对更低违法所得规定的法定最高罚款（`30_000_000` 分，即30万元）；且在5万元临界点处
存在 49,999.99 元（最高罚30万元）与 50,000.00 元（最高罚25万元）之精确5万元倒挂见证。 -/
theorem art159_non_monotonic_fine_ceiling_cliff (gLow gHigh : Nat)
    (hlow : gLow < 5000000) (hhigh1 : 5000000 ≤ gHigh) (hhigh2 : gHigh < 6000000) :
    (art159FineBounds.expected true gHigh).2 < (art159FineBounds.expected true gLow).2 ∧
    (art159FineBounds.expected true 4999999).2 = 30000000 ∧
    (art159FineBounds.expected true 5000000).2 = 25000000 := by
  have hng : ¬ gHigh < 5000000 := by omega
  simp [art159FineBounds, LegalModel.literal, hlow, hng]
  omega

/-- 第160条：超批准业务范围经营之限期改正、没收违法所得、10万元分界1–5倍与10万–50万罚款及逾期/严重后果停业吊证。 -/
@[legal_model] structure Art160Facts where
  exceededApprovedBusinessScope : FactStatus
  hasIllegalGain : FactStatus
  illegalGainFen : Option Nat
  imposedFineFen : Option Nat
  overdueNonCorrection : FactStatus
  causedSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art160Outcome where
  orderCorrectionAndConfiscation : FactStatus
  fineWithinStatutoryRange : FactStatus
  suspensionOrRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art160ExceedScopePenalty : LegalModel (Art160Facts → Art160Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 160) "1"
      "保险公司违反本法规定，超出批准的业务范围经营的，由保险监督管理机构责令限期改正，没收违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得或者违法所得不足十万元的，处十万元以上五十万元以下的罚款。逾期不改正或者造成严重后果的，责令停业整顿或者吊销业务许可证。")
    "超范围经营责令限改、没收违法所得并按10万元分界处1–5倍或10万–50万元罚款（10万元端点连续衔接）；逾期不改正或造成严重后果的责令停业整顿或吊销业务许可证。"
    "违法所得或拟处罚款未核定时保持未定。"
    (fun f =>
      let fineOk : FactStatus :=
        match f.hasIllegalGain, f.illegalGainFen, f.imposedFineFen with
        | .negated, _, some fine =>
          FactStatus.ofBool (decide (10000000 ≤ fine ∧ fine ≤ 50000000))
        | .established, some g, some fine =>
          if g < 10000000 then
            FactStatus.ofBool (decide (10000000 ≤ fine ∧ fine ≤ 50000000))
          else
            FactStatus.ofBool (decide (g ≤ fine ∧ fine ≤ 5 * g))
        | _, _, _ => .undetermined
      ⟨f.exceededApprovedBusinessScope,
       f.exceededApprovedBusinessScope.and fineOk,
       f.exceededApprovedBusinessScope.and
         (f.overdueNonCorrection.or f.causedSeriousConsequences)⟩)
    (externalFacts := ["是否超范围经营、违法所得与罚款（分）、是否逾期不改正或造成严重后果"])

theorem art160_exceed_scope_penalty_full_spec (f : Art160Facts) :
    ((art160ExceedScopePenalty.expected f).orderCorrectionAndConfiscation = .established ↔
      f.exceededApprovedBusinessScope = .established) ∧
    ((art160ExceedScopePenalty.expected f).orderCorrectionAndConfiscation = .negated ↔
      f.exceededApprovedBusinessScope = .negated) ∧
    ((art160ExceedScopePenalty.expected f).fineWithinStatutoryRange = .established ↔
      f.exceededApprovedBusinessScope = .established ∧
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ 10000000 ≤ fine ∧ fine ≤ 50000000) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 10000000 ∧ 10000000 ≤ fine ∧ fine ≤ 50000000) ∨
           (10000000 ≤ g ∧ g ≤ fine ∧ fine ≤ 5 * g))))) ∧
    ((art160ExceedScopePenalty.expected f).fineWithinStatutoryRange = .negated ↔
      f.exceededApprovedBusinessScope = .negated ∨
      ((f.hasIllegalGain = .negated ∧
        ∃ fine, f.imposedFineFen = some fine ∧ ¬ (10000000 ≤ fine ∧ fine ≤ 50000000)) ∨
       (f.hasIllegalGain = .established ∧
        ∃ g fine, f.illegalGainFen = some g ∧ f.imposedFineFen = some fine ∧
          ((g < 10000000 ∧ ¬ (10000000 ≤ fine ∧ fine ≤ 50000000)) ∨
           (10000000 ≤ g ∧ ¬ (g ≤ fine ∧ fine ≤ 5 * g)))))) ∧
    ((art160ExceedScopePenalty.expected f).suspensionOrRevocationTriggered = .established ↔
      f.exceededApprovedBusinessScope = .established ∧
      (f.overdueNonCorrection = .established ∨ f.causedSeriousConsequences = .established)) ∧
    ((art160ExceedScopePenalty.expected f).suspensionOrRevocationTriggered = .negated ↔
      f.exceededApprovedBusinessScope = .negated ∨
      (f.overdueNonCorrection = .negated ∧ f.causedSeriousConsequences = .negated)) := by
  cases hg : f.hasIllegalGain <;> cases hgv : f.illegalGainFen <;> cases hf : f.imposedFineFen <;>
    simp [art160ExceedScopePenalty, LegalModel.literal, hg, hgv, hf,
      fs_and_eq_established_iff, fs_and_eq_negated_iff, fs_or_eq_established_iff,
      fs_or_eq_negated_iff]
  · case established.some.some g fine =>
    by_cases hlt : g < 10000000
    · have hge : ¬ 10000000 ≤ g := by omega
      by_cases h1 : 10000000 ≤ fine <;> by_cases h2 : fine ≤ 50000000 <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
    · have hge : 10000000 ≤ g := by omega
      by_cases h1 : g ≤ fine <;> by_cases h2 : fine ≤ 5 * g <;>
        simp [hlt, hge, FactStatus.ofBool, h1, h2]
      · omega
      · omega
  · case negated.none.some fine =>
    by_cases h1 : 10000000 ≤ fine <;> by_cases h2 : fine ≤ 50000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega
  · case negated.some.some g fine =>
    by_cases h1 : 10000000 ≤ fine <;> by_cases h2 : fine ≤ 50000000 <;>
      simp [FactStatus.ofBool, h1, h2]
    · omega
    · omega

/-- 第161条：保险公司实施第116条行为之责令改正、5万–30万元罚款及情节严重限制/停新/吊证。 -/
@[legal_model] structure Art161Facts where
  companyCommittedArt116Violation : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art161Outcome where
  fineWithin50kTo300k : FactStatus
  severeSanctionTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art161Art116ViolationPenalty : LegalModel (Art161Facts → Art161Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 161) "1"
      "保险公司有本法第一百一十六条规定行为之一的，由保险监督管理机构责令改正，处五万元以上三十万元以下的罚款；情节严重的，限制其业务范围、责令停止接受新业务或者吊销业务许可证。")
    "保险公司实施第116条任一行为的，责令改正并处5万至30万元（5_000_000至30_000_000分）罚款；情节严重的，限制业务范围、责令停止接受新业务或吊销许可证。"
    "对直接负责主管人员及其他直接责任人员的双罚见第171条。"
    (fun f =>
      ⟨f.companyCommittedArt116Violation.and
         (optNatInRangeStatus f.imposedFineFen 5000000 30000000),
       f.companyCommittedArt116Violation.and f.seriousCircumstances⟩)
    (externalFacts := ["是否实施第116条行为、是否情节严重及拟处罚款（分）"])

theorem art161_art116_penalty_full_spec (f : Art161Facts) :
    ((art161Art116ViolationPenalty.expected f).fineWithin50kTo300k = .established ↔
      f.companyCommittedArt116Violation = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 5000000 ≤ fine ∧ fine ≤ 30000000) ∧
    ((art161Art116ViolationPenalty.expected f).fineWithin50kTo300k = .negated ↔
      f.companyCommittedArt116Violation = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (5000000 ≤ fine ∧ fine ≤ 30000000)) ∧
    ((art161Art116ViolationPenalty.expected f).severeSanctionTriggered = .established ↔
      f.companyCommittedArt116Violation = .established ∧ f.seriousCircumstances = .established) ∧
    ((art161Art116ViolationPenalty.expected f).severeSanctionTriggered = .negated ↔
      f.companyCommittedArt116Violation = .negated ∨ f.seriousCircumstances = .negated) := by
  simp [art161Art116ViolationPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第162条：保险公司违反第84条（重大变更未经批准）责令改正并处1万–10万元罚款。 -/
@[legal_model] structure Art162Facts where
  companyViolatedArt84 : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art162Art84ViolationPenalty : LegalModel (Art162Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 162) "1"
      "保险公司违反本法第八十四条规定的，由保险监督管理机构责令改正，处一万元以上十万元以下的罚款。")
    "保险公司未经批准实施第84条重大变更的，责令改正并处1万至10万元（1_000_000至10_000_000分）罚款。"
    "相关责任人员双罚见第171条。"
    (fun f =>
      f.companyViolatedArt84.and (optNatInRangeStatus f.imposedFineFen 1000000 10000000))
    (externalFacts := ["是否违反第84条及拟处罚款（分）"])

theorem art162_art84_penalty_full_spec (f : Art162Facts) :
    (art162Art84ViolationPenalty.expected f = .established ↔
      f.companyViolatedArt84 = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 1000000 ≤ fine ∧ fine ≤ 10000000) ∧
    (art162Art84ViolationPenalty.expected f = .negated ↔
      f.companyViolatedArt84 = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (1000000 ≤ fine ∧ fine ≤ 10000000)) := by
  simp [art162Art84ViolationPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第163条：超额承保情节严重，或为无民事行为能力人承保死亡险（排除第33条第2款父母合法投保）处5万–30万元罚款。 -/
@[legal_model] structure Art163Facts where
  overUnderwroteWithSeriousCircumstances : FactStatus
  underwroteDeathForIncapablePerson : FactStatus
  withinArt33p2ParentMinorException : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art163OverOrIncapacityUnderwritingPenalty : LegalModel (Art163Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 163) "1"
      "保险公司违反本法规定，有下列行为之一的，由保险监督管理机构责令改正，处五万元以上三十万元以下的罚款：\n（一）超额承保，情节严重的；\n（二）为无民事行为能力人承保以死亡为给付保险金条件的保险的。")
    "超额承保且情节严重，或者违反本法为无民事行为能力人承保死亡险（不含第33条第2款父母在限额内为未成年子女投保之合法例外）的，责令改正并处5万至30万元罚款。"
    "一般超额承保未达“情节严重”门槛者不触发第（一）项行政罚款，仅依第55条第3款部分无效退费。"
    (fun f =>
      let violated :=
        f.overUnderwroteWithSeriousCircumstances.or
          (f.underwroteDeathForIncapablePerson.and f.withinArt33p2ParentMinorException.not)
      violated.and (optNatInRangeStatus f.imposedFineFen 5000000 30000000))
    (externalFacts := ["超额承保是否情节严重、是否违规承保无民事行为能力人死亡险及拟处罚款（分）"])

theorem art163_underwriting_penalty_full_spec (f : Art163Facts) :
    (art163OverOrIncapacityUnderwritingPenalty.expected f = .established ↔
      (f.overUnderwroteWithSeriousCircumstances = .established ∨
       (f.underwroteDeathForIncapablePerson = .established ∧
        f.withinArt33p2ParentMinorException = .negated)) ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 5000000 ≤ fine ∧ fine ≤ 30000000) ∧
    (art163OverOrIncapacityUnderwritingPenalty.expected f = .negated ↔
      (f.overUnderwroteWithSeriousCircumstances = .negated ∧
       (f.underwroteDeathForIncapablePerson = .negated ∨
        f.withinArt33p2ParentMinorException = .established)) ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (5000000 ≤ fine ∧ fine ≤ 30000000)) := by
  simp [art163OverOrIncapacityUnderwritingPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff, optNatInRangeStatus_est,
    optNatInRangeStatus_neg]

/-- 第164条明列的七项审慎监管违规行为。 -/
@[legal_model, legal_non_action] inductive Art164PrudentialViolation where
  | guaranteeDepositViolation
  | liabilityReserveViolation
  | protectionOrReserveFundViolation
  | reinsuranceViolation
  | fundUtilizationViolation
  | unapprovedBranchEstablishment
  | unapprovedClausesOrRates
  deriving DecidableEq, Repr

@[legal_model] def art164Violations : LegalModel (List Art164PrudentialViolation) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 164) "1"
      "违反本法规定，有下列行为之一的，由保险监督管理机构责令改正，处五万元以上三十万元以下的罚款；情节严重的，可以限制其业务范围、责令停止接受新业务或者吊销业务许可证：\n（一）未按照规定提存保证金或者违反规定动用保证金的；\n（二）未按照规定提取或者结转各项责任准备金的；\n（三）未按照规定缴纳保险保障基金或者提取公积金的；\n（四）未按照规定办理再保险的；\n（五）未按照规定运用保险公司资金的；\n（六）未经批准设立分支机构的；\n（七）未按照规定申请批准保险条款、保险费率的。")
    "第164条完整明列七项审慎与准入违规行为，分别衔接第97、98、99/100、103/105、106、74、135条实体规范。"
    "情节严重时监管机构裁量升级为限制业务范围、责令停新或吊销业务许可证。"
    [.guaranteeDepositViolation, .liabilityReserveViolation, .protectionOrReserveFundViolation,
     .reinsuranceViolation, .fundUtilizationViolation, .unapprovedBranchEstablishment,
     .unapprovedClausesOrRates]

@[legal_model] def art164ViolationsMap : EnumerationMapping art164Violations :=
  art164Violations.mapAtoms
    [("未按照规定提存保证金或者违反规定动用保证金的", .guaranteeDepositViolation),
     ("未按照规定提取或者结转各项责任准备金的", .liabilityReserveViolation),
     ("未按照规定缴纳保险保障基金或者提取公积金的", .protectionOrReserveFundViolation),
     ("未按照规定办理再保险的", .reinsuranceViolation),
     ("未按照规定运用保险公司资金的", .fundUtilizationViolation),
     ("未经批准设立分支机构的", .unapprovedBranchEstablishment),
     ("未按照规定申请批准保险条款、保险费率的", .unapprovedClausesOrRates)]

@[legal_model] structure Art164Facts where
  depositOrReserveOrFundViolation : FactStatus
  reinsuranceOrFundUseViolation : FactStatus
  unapprovedBranchOrClausesViolation : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art164Outcome where
  fineWithin50kTo300k : FactStatus
  mayImposeSevereSanction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art164PrudentialViolationPenalty : LegalModel (Art164Facts → Art164Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 164) "1"
      "违反本法规定，有下列行为之一的，由保险监督管理机构责令改正，处五万元以上三十万元以下的罚款；情节严重的，可以限制其业务范围、责令停止接受新业务或者吊销业务许可证：\n（一）未按照规定提存保证金或者违反规定动用保证金的；\n（二）未按照规定提取或者结转各项责任准备金的；\n（三）未按照规定缴纳保险保障基金或者提取公积金的；\n（四）未按照规定办理再保险的；\n（五）未按照规定运用保险公司资金的；\n（六）未经批准设立分支机构的；\n（七）未按照规定申请批准保险条款、保险费率的。")
    "具备七项审慎监管违规之一的，责令改正并处5万至30万元罚款；情节严重的，可以限制业务范围、责令停止接受新业务或吊销许可证。"
    "注意本条情节严重措辞为裁量性“可以”，与第161条羁束性升级存在语词差异。"
    (fun f =>
      let violated :=
        fsOr3 f.depositOrReserveOrFundViolation f.reinsuranceOrFundUseViolation
          f.unapprovedBranchOrClausesViolation
      ⟨violated.and (optNatInRangeStatus f.imposedFineFen 5000000 30000000),
       violated.and f.seriousCircumstances⟩)
    (externalFacts := ["七项审慎违规事实、是否情节严重及拟处罚款（分）"])

theorem art164_prudential_penalty_full_spec (f : Art164Facts) :
    ((art164PrudentialViolationPenalty.expected f).fineWithin50kTo300k = .established ↔
      (f.depositOrReserveOrFundViolation = .established ∨
       f.reinsuranceOrFundUseViolation = .established ∨
       f.unapprovedBranchOrClausesViolation = .established) ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 5000000 ≤ fine ∧ fine ≤ 30000000) ∧
    ((art164PrudentialViolationPenalty.expected f).fineWithin50kTo300k = .negated ↔
      (f.depositOrReserveOrFundViolation = .negated ∧
       f.reinsuranceOrFundUseViolation = .negated ∧
       f.unapprovedBranchOrClausesViolation = .negated) ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (5000000 ≤ fine ∧ fine ≤ 30000000)) ∧
    ((art164PrudentialViolationPenalty.expected f).mayImposeSevereSanction = .established ↔
      (f.depositOrReserveOrFundViolation = .established ∨
       f.reinsuranceOrFundUseViolation = .established ∨
       f.unapprovedBranchOrClausesViolation = .established) ∧
      f.seriousCircumstances = .established) ∧
    ((art164PrudentialViolationPenalty.expected f).mayImposeSevereSanction = .negated ↔
      (f.depositOrReserveOrFundViolation = .negated ∧
       f.reinsuranceOrFundUseViolation = .negated ∧
       f.unapprovedBranchOrClausesViolation = .negated) ∨
      f.seriousCircumstances = .negated) := by
  simp [art164PrudentialViolationPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg, optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第165条：保险代理机构/保险经纪人有第131条行为之一处5万–30万元罚款，情节严重吊销业务许可证。 -/
@[legal_model] structure Art165Facts where
  intermediaryCommittedArt131Violation : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art165Outcome where
  fineWithin50kTo300k : FactStatus
  licenseRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art165IntermediaryArt131Penalty : LegalModel (Art165Facts → Art165Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 165) "1"
      "保险代理机构、保险经纪人有本法第一百三十一条规定行为之一的，由保险监督管理机构责令改正，处五万元以上三十万元以下的罚款；情节严重的，吊销业务许可证。")
    "代理机构或经纪人实施第131条十项禁止行为之一的，责令改正并处5万至30万元罚款；情节严重的，吊销业务许可证。"
    "个人保险代理人违反本法不适用本条，另依第172条处罚。"
    (fun f =>
      ⟨f.intermediaryCommittedArt131Violation.and
         (optNatInRangeStatus f.imposedFineFen 5000000 30000000),
       f.intermediaryCommittedArt131Violation.and f.seriousCircumstances⟩)
    (externalFacts := ["代理机构/经纪人是否实施第131条行为、是否情节严重及拟处罚款（分）"])

theorem art165_intermediary_art131_penalty_full_spec (f : Art165Facts) :
    ((art165IntermediaryArt131Penalty.expected f).fineWithin50kTo300k = .established ↔
      f.intermediaryCommittedArt131Violation = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 5000000 ≤ fine ∧ fine ≤ 30000000) ∧
    ((art165IntermediaryArt131Penalty.expected f).fineWithin50kTo300k = .negated ↔
      f.intermediaryCommittedArt131Violation = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (5000000 ≤ fine ∧ fine ≤ 30000000)) ∧
    ((art165IntermediaryArt131Penalty.expected f).licenseRevocationTriggered = .established ↔
      f.intermediaryCommittedArt131Violation = .established ∧ f.seriousCircumstances = .established) ∧
    ((art165IntermediaryArt131Penalty.expected f).licenseRevocationTriggered = .negated ↔
      f.intermediaryCommittedArt131Violation = .negated ∨ f.seriousCircumstances = .negated) := by
  simp [art165IntermediaryArt131Penalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第166条：代理机构/经纪人未缴保证金/投保职责险或未设专门账簿处2万–10万元罚款，情节严重停业整顿或吊证。 -/
@[legal_model] structure Art166Facts where
  failedDepositOrLiabilityInsurance : FactStatus
  failedDedicatedAccountingBooks : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art166Outcome where
  fineWithin20kTo100k : FactStatus
  suspensionOrRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art166IntermediaryOperationsPenalty : LegalModel (Art166Facts → Art166Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 166) "1"
      "保险代理机构、保险经纪人违反本法规定，有下列行为之一的，由保险监督管理机构责令改正，处二万元以上十万元以下的罚款；情节严重的，责令停业整顿或者吊销业务许可证：\n（一）未按照规定缴存保证金或者投保职业责任保险的；\n（二）未按照规定设立专门账簿记载业务收支情况的。")
    "代理机构或经纪人未按规缴存保证金/投保职业责任险或未设专门账簿的，责令改正并处2万至10万元罚款；情节严重的，责令停业整顿或吊销业务许可证。"
    "对应实体义务见第123、124条。"
    (fun f =>
      let violated := f.failedDepositOrLiabilityInsurance.or f.failedDedicatedAccountingBooks
      ⟨violated.and (optNatInRangeStatus f.imposedFineFen 2000000 10000000),
       violated.and f.seriousCircumstances⟩)
    (externalFacts := ["是否违反保证金/职责险或专门账簿规定、是否情节严重及拟处罚款（分）"])

theorem art166_intermediary_ops_penalty_full_spec (f : Art166Facts) :
    ((art166IntermediaryOperationsPenalty.expected f).fineWithin20kTo100k = .established ↔
      (f.failedDepositOrLiabilityInsurance = .established ∨
       f.failedDedicatedAccountingBooks = .established) ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 2000000 ≤ fine ∧ fine ≤ 10000000) ∧
    ((art166IntermediaryOperationsPenalty.expected f).fineWithin20kTo100k = .negated ↔
      (f.failedDepositOrLiabilityInsurance = .negated ∧
       f.failedDedicatedAccountingBooks = .negated) ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (2000000 ≤ fine ∧ fine ≤ 10000000)) ∧
    ((art166IntermediaryOperationsPenalty.expected f).suspensionOrRevocationTriggered = .established ↔
      (f.failedDepositOrLiabilityInsurance = .established ∨
       f.failedDedicatedAccountingBooks = .established) ∧
      f.seriousCircumstances = .established) ∧
    ((art166IntermediaryOperationsPenalty.expected f).suspensionOrRevocationTriggered = .negated ↔
      (f.failedDepositOrLiabilityInsurance = .negated ∧
       f.failedDedicatedAccountingBooks = .negated) ∨
      f.seriousCircumstances = .negated) := by
  simp [art166IntermediaryOperationsPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_established_iff, fs_or_eq_negated_iff,
    optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第167条：违反本法聘任不具有任职资格的人员责令改正并处2万–10万元罚款。 -/
@[legal_model] structure Art167Facts where
  appointedUnqualifiedPerson : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] def art167UnqualifiedAppointmentPenalty : LegalModel (Art167Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 167) "1"
      "违反本法规定，聘任不具有任职资格的人员的，由保险监督管理机构责令改正，处二万元以上十万元以下的罚款。")
    "违规聘任未取得核准任职资格或属第82条禁止任职人员的，责令改正并处2万至10万元罚款。"
    "对应任职资格实体条款见第81、82、121条。"
    (fun f =>
      f.appointedUnqualifiedPerson.and (optNatInRangeStatus f.imposedFineFen 2000000 10000000))
    (externalFacts := ["是否违规聘任无任职资格人员及拟处罚款（分）"])

theorem art167_unqualified_appointment_penalty_full_spec (f : Art167Facts) :
    (art167UnqualifiedAppointmentPenalty.expected f = .established ↔
      f.appointedUnqualifiedPerson = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 2000000 ≤ fine ∧ fine ≤ 10000000) ∧
    (art167UnqualifiedAppointmentPenalty.expected f = .negated ↔
      f.appointedUnqualifiedPerson = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (2000000 ≤ fine ∧ fine ≤ 10000000)) := by
  simp [art167UnqualifiedAppointmentPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第168条：转让、出租、出借业务许可证处1万–10万元罚款，情节严重停业整顿或吊证。 -/
@[legal_model] structure Art168Facts where
  transferredLeasedOrLentLicense : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art168Outcome where
  fineWithin10kTo100k : FactStatus
  suspensionOrRevocationTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art168LicenseTraffickingPenalty : LegalModel (Art168Facts → Art168Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 168) "1"
      "违反本法规定，转让、出租、出借业务许可证的，由保险监督管理机构处一万元以上十万元以下的罚款；情节严重的，责令停业整顿或者吊销业务许可证。")
    "转让、出租或出借业务许可证的，直接处1万至10万元罚款（无“先限期改正”前置门槛）；情节严重的，责令停业整顿或吊销业务许可证。"
    "对应实体禁令见第113条与第132条。"
    (fun f =>
      ⟨f.transferredLeasedOrLentLicense.and
         (optNatInRangeStatus f.imposedFineFen 1000000 10000000),
       f.transferredLeasedOrLentLicense.and f.seriousCircumstances⟩)
    (externalFacts := ["是否转让出租出借许可证、是否情节严重及拟处罚款（分）"])

theorem art168_license_trafficking_penalty_full_spec (f : Art168Facts) :
    ((art168LicenseTraffickingPenalty.expected f).fineWithin10kTo100k = .established ↔
      f.transferredLeasedOrLentLicense = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 1000000 ≤ fine ∧ fine ≤ 10000000) ∧
    ((art168LicenseTraffickingPenalty.expected f).fineWithin10kTo100k = .negated ↔
      f.transferredLeasedOrLentLicense = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (1000000 ≤ fine ∧ fine ≤ 10000000)) ∧
    ((art168LicenseTraffickingPenalty.expected f).suspensionOrRevocationTriggered = .established ↔
      f.transferredLeasedOrLentLicense = .established ∧ f.seriousCircumstances = .established) ∧
    ((art168LicenseTraffickingPenalty.expected f).suspensionOrRevocationTriggered = .negated ↔
      f.transferredLeasedOrLentLicense = .negated ∨ f.seriousCircumstances = .negated) := by
  simp [art168LicenseTraffickingPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第169条：未按规定报送保管提供资料、未报备条款费率或未披露信息——先责令限期改正，逾期不改正始罚1万–10万元。 -/
@[legal_model] structure Art169Facts where
  failedReportingStorageOrInfoProvision : FactStatus
  failedClauseOrRateFiling : FactStatus
  failedInformationDisclosure : FactStatus
  overdueNonCorrectionAfterOrder : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art169Outcome where
  orderDeadlineCorrectionTriggered : FactStatus
  fineAuthorizedAndWithin10kTo100k : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art169TwoStageFilingDisclosurePenalty : LegalModel (Art169Facts → Art169Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 169) "1"
      "违反本法规定，有下列行为之一的，由保险监督管理机构责令限期改正；逾期不改正的，处一万元以上十万元以下的罚款：\n（一）未按照规定报送或者保管报告、报表、文件、资料的，或者未按照规定提供有关信息、资料的；\n（二）未按照规定报送保险条款、保险费率备案的；\n（三）未按照规定披露信息的。")
    "存在三类报送保管、备案或披露违规之一的，须先行责令限期改正；仅在逾期不改正时始触发1万至10万元罚款。"
    "在限期内已完成改正的，不得直接依据本条处以罚款。"
    (fun f =>
      let violated :=
        fsOr3 f.failedReportingStorageOrInfoProvision f.failedClauseOrRateFiling
          f.failedInformationDisclosure
      ⟨violated,
       fsAnd3 violated f.overdueNonCorrectionAfterOrder
         (optNatInRangeStatus f.imposedFineFen 1000000 10000000)⟩)
    (externalFacts := ["三类程序违规事实、是否逾期不改正及拟处罚款（分）"])

theorem art169_two_stage_penalty_full_spec (f : Art169Facts) :
    ((art169TwoStageFilingDisclosurePenalty.expected f).orderDeadlineCorrectionTriggered = .established ↔
      f.failedReportingStorageOrInfoProvision = .established ∨
      f.failedClauseOrRateFiling = .established ∨
      f.failedInformationDisclosure = .established) ∧
    ((art169TwoStageFilingDisclosurePenalty.expected f).orderDeadlineCorrectionTriggered = .negated ↔
      f.failedReportingStorageOrInfoProvision = .negated ∧
      f.failedClauseOrRateFiling = .negated ∧
      f.failedInformationDisclosure = .negated) ∧
    ((art169TwoStageFilingDisclosurePenalty.expected f).fineAuthorizedAndWithin10kTo100k = .established ↔
      (f.failedReportingStorageOrInfoProvision = .established ∨
       f.failedClauseOrRateFiling = .established ∨
       f.failedInformationDisclosure = .established) ∧
      f.overdueNonCorrectionAfterOrder = .established ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 1000000 ≤ fine ∧ fine ≤ 10000000) ∧
    ((art169TwoStageFilingDisclosurePenalty.expected f).fineAuthorizedAndWithin10kTo100k = .negated ↔
      (f.failedReportingStorageOrInfoProvision = .negated ∧
       f.failedClauseOrRateFiling = .negated ∧
       f.failedInformationDisclosure = .negated) ∨
      f.overdueNonCorrectionAfterOrder = .negated ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (1000000 ≤ fine ∧ fine ≤ 10000000)) := by
  simp [art169TwoStageFilingDisclosurePenalty, LegalModel.literal, fsAnd3_est, fsAnd3_neg,
    fsOr3_est, fsOr3_neg, optNatInRangeStatus_est, optNatInRangeStatus_neg]

/-- 第170条：编制提供虚假资料、拒绝妨碍检查或未按批准/备案条款费率使用处10万–50万元罚款，情节严重升级。 -/
@[legal_model] structure Art170Facts where
  compiledOrProvidedFalseDocs : FactStatus
  refusedOrObstructedLawfulInspection : FactStatus
  failedToUseApprovedOrFiledClausesRates : FactStatus
  seriousCircumstances : FactStatus
  imposedFineFen : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure Art170Outcome where
  fineWithin100kTo500k : FactStatus
  mayImposeSevereSanction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art170MajorViolationPenalty : LegalModel (Art170Facts → Art170Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 170) "1"
      "违反本法规定，有下列行为之一的，由保险监督管理机构责令改正，处十万元以上五十万元以下的罚款；情节严重的，可以限制其业务范围、责令停止接受新业务或者吊销业务许可证：\n（一）编制或者提供虚假的报告、报表、文件、资料的；\n（二）拒绝或者妨碍依法监督检查的；\n（三）未按照规定使用经批准或者备案的保险条款、保险费率的。")
    "存在虚假报告资料、拒绝妨碍依法检查或未按批准/备案条款费率使用之一的，责令改正并处10万至50万元罚款；情节严重的，可以限制业务范围、责令停止接受新业务或吊销业务许可证。"
    "注意第（二）项以“依法监督检查”为前提，若检查不符合第154条第3款二人亮证要求而依法拒绝则不构成违法拒绝。"
    (fun f =>
      let violated :=
        fsOr3 f.compiledOrProvidedFalseDocs f.refusedOrObstructedLawfulInspection
          f.failedToUseApprovedOrFiledClausesRates
      ⟨violated.and (optNatInRangeStatus f.imposedFineFen 10000000 50000000),
       violated.and f.seriousCircumstances⟩)
    (externalFacts := ["三项重大违规事实、是否情节严重及拟处罚款（分）"])

theorem art170_major_violation_penalty_full_spec (f : Art170Facts) :
    ((art170MajorViolationPenalty.expected f).fineWithin100kTo500k = .established ↔
      (f.compiledOrProvidedFalseDocs = .established ∨
       f.refusedOrObstructedLawfulInspection = .established ∨
       f.failedToUseApprovedOrFiledClausesRates = .established) ∧
      ∃ fine, f.imposedFineFen = some fine ∧ 10000000 ≤ fine ∧ fine ≤ 50000000) ∧
    ((art170MajorViolationPenalty.expected f).fineWithin100kTo500k = .negated ↔
      (f.compiledOrProvidedFalseDocs = .negated ∧
       f.refusedOrObstructedLawfulInspection = .negated ∧
       f.failedToUseApprovedOrFiledClausesRates = .negated) ∨
      ∃ fine, f.imposedFineFen = some fine ∧ ¬ (10000000 ≤ fine ∧ fine ≤ 50000000)) ∧
    ((art170MajorViolationPenalty.expected f).mayImposeSevereSanction = .established ↔
      (f.compiledOrProvidedFalseDocs = .established ∨
       f.refusedOrObstructedLawfulInspection = .established ∨
       f.failedToUseApprovedOrFiledClausesRates = .established) ∧
      f.seriousCircumstances = .established) ∧
    ((art170MajorViolationPenalty.expected f).mayImposeSevereSanction = .negated ↔
      (f.compiledOrProvidedFalseDocs = .negated ∧
       f.refusedOrObstructedLawfulInspection = .negated ∧
       f.failedToUseApprovedOrFiledClausesRates = .negated) ∨
      f.seriousCircumstances = .negated) := by
  simp [art170MajorViolationPenalty, LegalModel.literal, fs_and_eq_established_iff,
    fs_and_eq_negated_iff, fsOr3_est, fsOr3_neg, optNatInRangeStatus_est, optNatInRangeStatus_neg]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.LegalLiabilityPart1
