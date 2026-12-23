import CnLaw.Semantics.Economic.PostalLaw.GeneralAndFacilities
import CnLaw.Semantics.Economic.PostalLaw.UniversalServiceAndOperation
import CnLaw.Semantics.Economic.PostalLaw.TransportDeliveryAndPeriods
import CnLaw.Semantics.Economic.PostalLaw.ExpressAndSupervision
import CnLaw.Semantics.Economic.PostalLaw.LegalLiability
import CnLaw.Semantics.Economic.PostalLaw.DefinitionsAndSupplementary

/-!
# 《中华人民共和国邮政法》跨条文逻辑边界、罚则倒挂与规范衔接定理汇总

本模块严格遵循反隐藏冲突铁律（No-Hiding Rule），在不改写任何法定原文的前提下，
基于已绑定法源与解释的专题模型，以纯 Lean 4 内核证成七项可独立复验的跨条文结构发现：

1. **罚则倒挂候选（第 75 条第 1 款 vs. 第 73 条第 1 项 / 第 69 条第 1 款）**：
   在《邮政法》本法内部，不执行收寄验视制度或违规收寄禁限寄物品（第 75 条第 1 款）法定罚款上限为 0 元，
   低于未就设立分支机构备案（第 73 条第 1 项，情节严重最高 5 万元）；同时如实注明外部《反恐怖主义法》第 85 条之补充衔接。
2. **邮政企业与快递企业责任不对称（第 75–78 条）**：
   同等违法情形下快递企业面临停业整顿乃至吊销许可证（第 78 条必吊），邮政企业无停业/吊证罚种；
   该现象涉及普遍服务兜底政策考量，标注为待法学复核区分“立法有意留白”与“责任失衡”。
3. **禁令—罚则对应缺口（第 38 条第 2 项、第 41 条第 3 款后段 vs. 第 79、80 条）**：
   第 38 条第 2 项（阻碍邮政企业从业人员投递邮件）与第 41 条第 3 款后段（擅自仿印邮票和邮资图案）
   在第八章第 79、80 条中无专门对应罚则项（待法学复核确认解释空白与一般治安法/部门规章衔接）。
4. **包裹 10 千克普遍服务断崖与 50 千克法定包裹上限分层（第 15 条第 1 款 vs. 第 84 条第 8 款）**：
   单件重量 10001 克至 50000 克且尺寸合规的包裹仍属第 84 条法定包裹，但精确滑出第 15 条第 1 款普遍服务范围。
5. **平常邮件 / 给据邮件分类四象限空白（第 84 条第 9–10 款）**：
   收寄出具收据但投递不要求签收（或相反）的混合邮件既不属平常邮件亦不属给据邮件，构成第 46/47 条适用前置缺口。
6. **第 22 条废止《合同法》引文经第 59 条波及全快递行业（第 22 条 + 第 59 条）**：
   2021-01-01 起《合同法》废止后，字面静态链接与《民法典》第 496–498 条体系替代在邮政企业与快递企业双侧同时分歧。
7. **监管开拆权与通信秘密闭环边界（第 3 条 + 第 25 条 + 第 61 条第 4 项）**：
   即使经邮政管理部门负责人批准且涉嫌夹带违禁品，监管部门仍严禁依第 61 条第 4 项开拆信件；邮政/快递企业验视信件亦严禁检查信件内容。
-/

namespace CnLaw.Semantics.Economic.PostalLaw.CrossArticleAnalysis
open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Economic.PostalLaw.GeneralAndFacilities
open CnLaw.Semantics.Economic.PostalLaw.UniversalServiceAndOperation
open CnLaw.Semantics.Economic.PostalLaw.TransportDeliveryAndPeriods
open CnLaw.Semantics.Economic.PostalLaw.ExpressAndSupervision
open CnLaw.Semantics.Economic.PostalLaw.LegalLiability
open CnLaw.Semantics.Economic.PostalLaw.DefinitionsAndSupplementary

/-! ## 发现一：第 75 条第 1 款零罚款 vs. 第 73 条 / 第 67 条 / 第 69 条罚款倒挂 -/

/-- 在《邮政法》文本内部，不执行收寄验视或违规收寄禁限寄物品（第 75 条第 1 款）无论针对邮政企业还是快递企业，
其法定罚款上限均为 0 分，严格低于第 73 条第 1 项未备案分支机构（一般最高 100 万分、情节严重最高 500 万分）、
第 67 条普遍服务不达标（最高 500 万分）及第 69 条第 1 款挪用专车（最高 1000 万分）。 -/
theorem art75_zero_fine_inverted_against_art73_and_art69 (isExpress : Bool) :
    (art75InspectionContrabandEnterprisePenalty.expected isExpress).maxFineFen = 0 ∧
    (art75InspectionContrabandEnterprisePenalty.expected isExpress).maxFineFen <
      (art73ExpressCompliancePenalty.expected .unfiledBranchMergerDivision false).maxFineFen ∧
    (art75InspectionContrabandEnterprisePenalty.expected isExpress).maxFineFen <
      (art73ExpressCompliancePenalty.expected .unfiledBranchMergerDivision true).maxFineFen ∧
    (art75InspectionContrabandEnterprisePenalty.expected isExpress).maxFineFen <
      (art69MarkedVehiclePenalty.expected true true).maxFineFen := by
  cases isExpress <;> decide

/-! ## 发现二：第 75–78 条邮政企业与快递企业牌照/停业罚则不对称 -/

/-- 在第 75(1)、76(1)、77、78 四条共同规制的违法行为上，快递企业均面临可吊销许可证（第 78 条为强制吊销），
而邮政企业均无吊销许可证或责令停业整顿罚种（涉普遍服务连续性政策考量，待法学复核定性）。 -/
theorem postal_vs_express_revocation_asymmetry_across_art75_to_78 :
    ((art75InspectionContrabandEnterprisePenalty.expected false).mayRevokeLicense = false ∧
     (art75InspectionContrabandEnterprisePenalty.expected true).mayRevokeLicense = true) ∧
    ((art76UserInfoLeakPenalty.expected 0).mayRevokeLicense = false ∧
     (art76UserInfoLeakPenalty.expected 1).mayRevokeLicense = true) ∧
    ((art77ObstructionPenalty.expected false).mayRevokeLicense = false ∧
     (art77ObstructionPenalty.expected true).mayRevokeLicense = true) ∧
    ((art78NationalSecurityPenalty.expected false).mandatoryRevokeLicense = false ∧
     (art78NationalSecurityPenalty.expected true).mandatoryRevokeLicense = true) := by
  decide

/-! ## 发现三：第 38 条第 2 项与第 41 条第 3 款后段在第八章第 79–80 条无专门对应项 -/

/-- 第 38 条明列 5 项禁止行为（含第 2 项阻碍投递），第 79 条对应其中第 4–5 项，第 80 条共 4 项（对应第 13 条、第 41 条前段、第 38 条第 1 与第 3 项）。
由 `prohibitedInterferenceActs` 与 `art80PublicSecurityOffenses` 对照可见：
`ProhibitedInterferenceAct.obstructEmployeeDelivery` 在第 38 条明文受禁，而第 80 条四项列举中未包含投递阻碍情形；
同理第 41 条第 3 款第二分量（擅自仿印邮票和邮资图案）独立于第 80 条第 2 项的伪造/倒卖伪造邮资凭证。 -/
@[legal_model] def art38ToChapter8PenaltyMap :
    LegalModel (ProhibitedInterferenceAct → Option Nat) :=
  ⟨{ source := prohibitedInterferenceActs.reading.source
     methods := [.systematic]
     supporting := [
       ⟨art79ImpersonationOrForgeryPenalty.reading.source, .relatedProvision, "第79条对应第38条第4、5项。"⟩,
       ⟨art80PublicSecurityOffenses.reading.source, .relatedProvision, "第80条第3、4项对应第38条第1、3项，未列第38条第2项。"⟩]
     conclusion := "第38条五项禁令中，第1、3项对应第80条，第4、5项对应第79条，唯独第2项（阻碍邮政企业从业人员投递邮件）在第八章无对应专门罚则条文。"
     scopeNote := "返回本法第八章对应罚则条号（`none` 表示本法第八章无专门对应条文，不排除一般治安管理处罚法或民事侵权救济）。" },
   fun act => match act with
     | .disruptOutletOrder => some 80
     | .obstructEmployeeDelivery => none
     | .interceptOrBoardMarkedVehicle => some 80
     | .impersonatePostalNameOrMark => some 79
     | .forgeOrResellExclusiveSupplies => some 79⟩

theorem art38_item2_unmapped_in_chapter8 :
    ProhibitedInterferenceAct.obstructEmployeeDelivery ∈ prohibitedInterferenceActs.expected ∧
    art38ToChapter8PenaltyMap.expected .obstructEmployeeDelivery = none ∧
    (art38ToChapter8PenaltyMap.expected .disruptOutletOrder = some 80) ∧
    (art38ToChapter8PenaltyMap.expected .impersonatePostalNameOrMark = some 79) := by
  decide

/-- 穷尽核验第 38 条全部五项禁止行为在第八章中的专门罚则映射（仅第 2 项阻碍投递为 `none`）。 -/
theorem art38_chapter8_penalty_map_exhaustive (act : ProhibitedInterferenceAct) :
    art38ToChapter8PenaltyMap.expected act = none ↔ act = .obstructEmployeeDelivery := by
  cases act <;> decide

/-- 第 41 条第 3 款两项独立禁令：仅实施擅自仿印邮票/邮资图案而未伪造或倒卖伪造邮资凭证时，
触犯第 41 条第 3 款第二分量，却不触发第 41 条第 3 款第一分量（即第 80 条第 2 项治安处罚前提）。 -/
theorem art41_imitation_outside_art80_item2_trigger :
    postageVoucherProhibition.expected .negated .negated .established = (.negated, .established) := by
  decide

/-! ## 发现四：第 15 条第 1 款 10 千克普遍服务断崖 vs. 第 84 条第 8 款 50 千克包裹定义 -/

/-- 对任意满足 `10000 < g ≤ 50000` 克且尺寸合规的包裹（例如 `10001` 克，仅超 1 克），
其完全符合第 84 条第 8 款“包裹”法定定义，却精确跌出第 15 条第 1 款邮政普遍服务范围。 -/
theorem parcel_10kg_universal_vs_50kg_statutory_cliff (g : Nat)
    (hgt : 10000 < g) (hle : g ≤ 50000) :
    statutoryParcelCheck.expected ⟨true, g, 100, 100, 100⟩ = true ∧
    universalServiceWeightCovered.expected .parcel (some g) = .negated := by
  simp only [statutoryParcelCheck, universalServiceWeightCovered, FactStatus.ofBool]
  have hnot : ¬ (g ≤ 10000) := by omega
  simp [hle, hnot]

/-- 对任意满足独立封装名址及尺寸条件的包裹，全称刻画 ≤ 10000 克同时落入第 84 条包裹与第 15 条普遍服务，
而 `10000 < weightGrams ≤ 50000` 仍属第 84 条法定包裹但滑出第 15 条普遍服务。 -/
theorem parcel_10kg_cliff_and_sub10kg_universal (p : ParcelSpec)
    (hpkg : p.independentlyPackagedAddressed = true)
    (hl : p.lengthCm ≤ 150) (hw : p.widthCm ≤ 150) (hh : p.heightCm ≤ 150)
    (hsum : p.lengthCm + p.widthCm + p.heightCm ≤ 300) :
    (p.weightGrams ≤ 10000 →
      statutoryParcelCheck.expected p = true ∧
      universalServiceWeightCovered.expected .parcel (some p.weightGrams) = .established) ∧
    (10000 < p.weightGrams ∧ p.weightGrams ≤ 50000 →
      statutoryParcelCheck.expected p = true ∧
      universalServiceWeightCovered.expected .parcel (some p.weightGrams) = .negated) := by
  constructor
  · intro h10
    have h50 : p.weightGrams ≤ 50000 := by omega
    refine ⟨(statutoryParcelCheck_iff p).2 ⟨hpkg, h50, hl, hw, hh, hsum⟩, ?_⟩
    simp [universalServiceWeightCovered, FactStatus.ofBool, h10]
  · rintro ⟨hgt, h50⟩
    have hnot : ¬ (p.weightGrams ≤ 10000) := by omega
    refine ⟨(statutoryParcelCheck_iff p).2 ⟨hpkg, h50, hl, hw, hh, hsum⟩, ?_⟩
    simp [universalServiceWeightCovered, FactStatus.ofBool, hnot]

/-! ## 发现五：第 84 条平常邮件与给据邮件分类四象限空白 -/

/-- 只要收寄出具收据与投递要求签收状态一真一假，该邮件既不满足第 84 条第 9 款平常邮件定义，
也不满足第 84 条第 10 款给据邮件定义，直接悬空第 46/47 条赔偿规则的适用前提。 -/
theorem mail_hybrid_receipt_signature_unclassified :
    ∃ r s : FactStatus,
      (r = .established ∨ r = .negated) ∧
      (s = .established ∨ s = .negated) ∧
      mailReceiptClassification.expected r s = (.negated, .negated) := by
  exact ⟨.established, .negated, Or.inl rfl, Or.inr rfl, rfl⟩

/-! ## 发现六：第 22 条废止《合同法》引文经第 59 条波及快递企业 -/

/-- 第 59 条明确将第 22 条准用于快递企业，使得 2021-01-01《合同法》废止引发的字面链接失效与体系承接分歧
同时覆盖邮政企业与全部快递企业，而第 59 条同时将快件赔偿锚定于第 45 条第 2 款民事法律（排除第 47 条三倍限赔）。 -/
theorem art22_repealed_contract_law_cascades_via_art59 :
    (expressMutatisMutandisScope.expected 22).appliesEnterpriseRule = true ∧
    (expressMutatisMutandisScope.expected 45).appliesCivilCompensationRule = true ∧
    (expressMutatisMutandisScope.expected 47).appliesCivilCompensationRule = false ∧
    CnLaw.Interpretation.DisagreeOn
      (fun c : StandardClauseCase => c.usesStandardClause = true ∧ 20210101 ≤ c.day)
      art22LiteralCandidate.expected.holds
      art22CivilCodeCandidate.expected.holds := by
  exact ⟨rfl, rfl, rfl, art22_post_2021_disagreement⟩

/-! ## 发现七：信件内容秘密的跨条文刚性防护（第 3 条 + 第 25 条 + 第 61 条第 4 项） -/

/-- 跨第 3 条、第 25 条第 2 款与第 61 条第 4 项的统一不变式：
1. 非公安/国安/检察三类机关不得以任何理由依第 3 条检查通信；
2. 邮政或快递企业即使在“必要时”经用户同意开拆信件验视，检查信件内容亦绝对违法；
3. 邮政管理部门即使获负责人批准且涉嫌夹带违禁品，亦绝对不得依第 61 条第 4 项开拆信件。 -/
theorem letter_secrecy_cross_article_invariants :
    (correspondenceProtection.expected
      ⟨.established, .established, .negated, .negated, .negated, .established, .negated⟩).1 = .negated ∧
    (acceptanceInspectionRule.expected
      ⟨.established, .established, .established, .established, .established, .established, .established⟩).2 = .established ∧
    supervisionMeasureAuthorized.expected
      ⟨.openInspectNonLetterItem, .established, .established, .established, .established⟩ = .negated := by
  decide

end CnLaw.Semantics.Economic.PostalLaw.CrossArticleAnalysis
