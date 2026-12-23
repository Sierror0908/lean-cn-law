import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Company.CorporateBondsAndFinance

/-!
# 《中华人民共和国公司法》第218至223条、第225至228条：公司合并、分立、增资与简易减资

本模块对《中华人民共和国公司法》（2023年12月29日第二次修订，2024年7月1日起施行，`cn_03_007`）
第十一章除第224条（已由既有模块 `ReductionRepurchase` 覆盖）外的全部 10 条条款（第218至223条、第225至228条）
建立纯内核三态语义模型与三项显性跨条结构对照证明：

## 阅读导航与核心发现
1. **公司合并与简易合并（第218至221条）**：吸收合并与新设合并解散后果、第219条简易合并（持股90%以上母子公司合并与
   支付价款不超过净资产10%小额合并，均强制经董事会决议）、第220条合并协议/10日通知/30日公告/30日或45日债权人请求清偿
   或担保窗口、第221条债权债务概括承继。
   - **条内不对称发现（第219条第1款 vs 第2款）**：显性证出第219条第2款（10%小额合并）设有“但是，公司章程另有规定的除外”，
     而第219条第1款（90%母子公司合并）无章程排除但书，但赋予其他股东通知权与合理价格回购请求权。
2. **公司分立与债务连带（第222至223条）**：财产分割、资产负债表与财产清单、10日通知与30日公告，以及分立前债务由分立后
   公司承担连带责任（分立前与债权人书面协议另有约定除外）。
3. **简易减资、违法减资与增资优先权（第225至228条）**：第225条弥补亏损简易减资（须先穷尽第214条第2款公积金补亏、
   不得向股东分配、不得免除出资义务、豁免第224条第2款个别通知与提前清偿担保但仍须30日内公告、且法定+任意公积金达注册资本
   50%前禁止分红）、第226条违法减资退还/恢复原状/董监高赔偿、第227条有限公司法定优先认缴权与股份公司默认无优先认购权的
   精确制度反转、第228条增资出资缴纳准用设立规则。
   - **跨条公积金口径对照（第225条第3款 vs 第210条第1款）**：显性证出第225条第3款简易减资后分红解锁计入“法定公积金和任意
     公积金累计额”达注册资本50%，而第210条第1款停止提取10%法定公积金仅计“法定公积金累计额”达注册资本50%。
-/

namespace CnLaw.Semantics.CivilCommercial.CompanyLawPart2.MergerDivisionCapitalChanges

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.CompanyLawPart2.CorporateBondsAndFinance

/-! ## 三值逻辑通用充要引理 -/

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取成立充要条件，不涉及具体法律判断"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_not_iff (a : FactStatus) :
    (a.not = .established ↔ a = .negated) ∧ (a.not = .negated ↔ a = .established) := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

@[legal_auxiliary "三值逻辑条件蕴含组合子，不涉及具体法律判断"]
private def fsImplies (cond req : FactStatus) : FactStatus :=
  cond.not.or req

@[legal_auxiliary "三值逻辑条件蕴含成立与否定充要条件，不涉及具体法律判断"]
private theorem fsImplies_iff (cond req : FactStatus) :
    (fsImplies cond req = .established ↔ cond = .negated ∨ req = .established) ∧
    (fsImplies cond req = .negated ↔ cond = .established ∧ req = .negated) := by
  cases cond <;> cases req <;> decide

@[legal_auxiliary "布尔转三值逻辑的成立与否定充要条件，不涉及具体法律判断"]
private theorem fs_ofBool_iff (b : Bool) :
    (FactStatus.ofBool b = .established ↔ b = true) ∧
    (FactStatus.ofBool b = .negated ↔ b = false) := by
  cases b <;> decide

/-! ## 第218条：吸收合并与新设合并及其解散后果 -/

/-- 第218条明列的两种公司合并形式。 -/
@[legal_model, legal_non_action] inductive Art218MergerForm where
  | absorption
  | consolidation
  deriving DecidableEq, Repr

@[legal_model] def art218MergerForms : LegalModel (List Art218MergerForm) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 218, "1"⟩,
       "公司合并可以采取吸收合并或者新设合并。"⟩
      "第218条明列吸收合并与新设合并两种公司合并形式。"
      "吸收合并下仅被吸收公司解散，新设合并下合并各方均解散并设立新公司。")
    [("吸收合并", .absorption), ("新设合并", .consolidation)]

@[legal_model] def art218MergerFormsMapping : LegalModel.EnumerationMapping art218MergerForms :=
  art218MergerForms.mapAtoms [("吸收合并", .absorption), ("新设合并", .consolidation)]

/-- 第218条合并形态对应的解散与新设后果。 -/
@[legal_model] structure Art218Outcome where
  absorbingCompanySurvives : Bool
  absorbedOrMergingPartiesDissolve : Bool
  newCompanyFormed : Bool
  deriving DecidableEq, Repr

/-- 第218条合并法律后果判定。 -/
@[legal_model] def art218MergerEffect (form : Art218MergerForm) : Art218Outcome :=
  match form with
  | .absorption => ⟨true, true, false⟩
  | .consolidation => ⟨false, true, true⟩

@[legal_model] def art218Model : LegalModel (Art218MergerForm → Art218Outcome) :=
  art218MergerForms.withExpected art218MergerEffect
    "吸收合并中被吸收公司解散、吸收方存续且不设新公司；新设合并中合并各方解散并设立新公司。"
    "依据第232条，因合并或分立解散无须走普通清算程序，债权债务依第221条概括承继。"

theorem art218_merger_effect_full (form : Art218MergerForm) :
    (form = .absorption → art218MergerEffect form = ⟨true, true, false⟩) ∧
    (form = .consolidation → art218MergerEffect form = ⟨false, true, true⟩) := by
  cases form <;> decide

/-! ## 第219条：简易合并（90%母子公司合并与10%小额合并，含章程但书不对称证明） -/

/-- 第219条简易合并事实输入（金额单位：分）。 -/
@[legal_model] structure Art219ShortFormMergerFacts where
  parentHeldShares : Nat
  targetTotalShares : Nat
  notifiedOtherShareholders : FactStatus
  mergerConsiderationFen : Nat
  companyNetAssetsFen : Nat
  charterExcludesSmallMergerBypass : FactStatus
  boardResolutionAdopted : FactStatus
  deriving DecidableEq, Repr

/-- 第219条简易合并免股东会条件、其他股东回购权与合规结果。 -/
@[legal_model] structure Art219Outcome where
  para1SubBypassEligible : Bool
  para1MinorityAppraisalRight : Bool
  para2SmallMergerBypassEligible : FactStatus
  shortFormCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第219条全分支评估：
- 第1款：持股90%以上（`0 < total ∧ 9 * total ≤ 10 * parent`）时被合并公司不需股东会决议（无章程排除但书），须通知其他股东且其他股东享有合理价格回购请求权；
- 第2款：合并支付价款不超过净资产10%（`0 < netAssets ∧ 10 * price ≤ netAssets`）且章程未另有规定时可不经股东会决议；
- 第3款：依前两款不经股东会决议的，应当经董事会决议。 -/
@[legal_model] def art219Evaluate (f : Art219ShortFormMergerFacts) : Art219Outcome :=
  let p1 := decide (0 < f.targetTotalShares ∧ 9 * f.targetTotalShares ≤ 10 * f.parentHeldShares)
  let p2Price := decide (0 < f.companyNetAssetsFen ∧ 10 * f.mergerConsiderationFen ≤ f.companyNetAssetsFen)
  let p2 := (FactStatus.ofBool p2Price).and f.charterExcludesSmallMergerBypass.not
  let p1Compliant := (FactStatus.ofBool p1).and (f.notifiedOtherShareholders.and f.boardResolutionAdopted)
  let p2Compliant := p2.and f.boardResolutionAdopted
  { para1SubBypassEligible := p1
    para1MinorityAppraisalRight := p1
    para2SmallMergerBypassEligible := p2
    shortFormCompliant := p1Compliant.or p2Compliant }

@[legal_model] def art219Model : LegalModel (Art219ShortFormMergerFacts → Art219Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 219, "1"⟩,
     "公司与其持股百分之九十以上的公司合并，被合并的公司不需经股东会决议，但应当通知其他股东，其他股东有权请求公司按照合理的价格收购其股权或者股份。"⟩
    "2023年修订首次确立简易合并：90%以上母子公司合并被合并公司免股东会但须通知其他股东并赋予回购权；支付价款不超过净资产10%且章程无相反规定时可免股东会；两类情形均强制经董事会决议。"
    "注意第1款未设“公司章程另有规定的除外”，与第2款明文章程但书形成结构不对称。"
    art219Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 219, "2"⟩,
        "公司合并支付的价款不超过本公司净资产百分之十的，可以不经股东会决议；但是，公司章程另有规定的除外。"⟩ "第219条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 219, "3"⟩,
        "公司依照前两款规定合并不经股东会决议的，应当经董事会决议。"⟩ "第219条第3款。"])
    (externalFacts := ["持股比例、其他股东通知、合并价款与净资产、章程规定及董事会决议。"])

theorem art219_short_form_merger_full_iff (f : Art219ShortFormMergerFacts) :
    ((art219Evaluate f).para1SubBypassEligible = true ↔
      0 < f.targetTotalShares ∧ 9 * f.targetTotalShares ≤ 10 * f.parentHeldShares) ∧
    (art219Evaluate f).para1MinorityAppraisalRight = (art219Evaluate f).para1SubBypassEligible ∧
    ((art219Evaluate f).para2SmallMergerBypassEligible = .established ↔
      0 < f.companyNetAssetsFen ∧ 10 * f.mergerConsiderationFen ≤ f.companyNetAssetsFen ∧
      f.charterExcludesSmallMergerBypass = .negated) ∧
    ((art219Evaluate f).para2SmallMergerBypassEligible = .negated ↔
      ¬ (0 < f.companyNetAssetsFen ∧ 10 * f.mergerConsiderationFen ≤ f.companyNetAssetsFen) ∨
      f.charterExcludesSmallMergerBypass = .established) ∧
    ((art219Evaluate f).shortFormCompliant = .established ↔
      ((0 < f.targetTotalShares ∧ 9 * f.targetTotalShares ≤ 10 * f.parentHeldShares ∧
        f.notifiedOtherShareholders = .established ∧ f.boardResolutionAdopted = .established) ∨
       (0 < f.companyNetAssetsFen ∧ 10 * f.mergerConsiderationFen ≤ f.companyNetAssetsFen ∧
        f.charterExcludesSmallMergerBypass = .negated ∧ f.boardResolutionAdopted = .established))) ∧
    ((art219Evaluate f).shortFormCompliant = .negated ↔
      (¬ (0 < f.targetTotalShares ∧ 9 * f.targetTotalShares ≤ 10 * f.parentHeldShares) ∨
       f.notifiedOtherShareholders = .negated ∨ f.boardResolutionAdopted = .negated) ∧
      ((¬ (0 < f.companyNetAssetsFen ∧ 10 * f.mergerConsiderationFen ≤ f.companyNetAssetsFen) ∨
        f.charterExcludesSmallMergerBypass = .established) ∨
       f.boardResolutionAdopted = .negated)) := by
  unfold art219Evaluate
  refine ⟨by simp, rfl, ?_, ?_, ?_, ?_⟩
  · rw [FactStatus.and_eq_established_iff, (fs_ofBool_iff _).1, decide_eq_true_eq,
      (fs_not_iff _).1, and_assoc]
  · rw [fs_and_eq_negated_iff, (fs_ofBool_iff _).2, decide_eq_false_iff_not, (fs_not_iff _).2]
  · simp only [fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq, (fs_not_iff _).1, and_assoc]
  · simp only [FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not, (fs_not_iff _).2, or_assoc]

/-- 第219条章程排除但书不对称见证：公司章程排除小额简易合并时，第2款10%路径受阻，但第1款90%母子公司路径字面不受章程排除限制。 -/
theorem art219_para1_vs_para2_charter_override_asymmetry :
    let f : Art219ShortFormMergerFacts :=
      ⟨90, 100, .established, 100, 1000, .established, .established⟩
    (art219Evaluate f).para2SmallMergerBypassEligible = .negated ∧
    (art219Evaluate f).para1SubBypassEligible = true ∧
    (art219Evaluate f).shortFormCompliant = .established := by
  decide

/-! ## 第220条：合并协议、资产清单、10日通知/30日公告与30日/45日债权人请求权 -/

/-- 第220条合并债权人保护事实输入。 -/
@[legal_model] structure Art220MergerProcedureFacts where
  mergerAgreementSigned : FactStatus
  balanceSheetAndInventoryPrepared : FactStatus
  daysToNotifyCreditors : Nat
  daysToPublishAnnouncement : Nat
  creditorReceivedNotice : FactStatus
  daysSinceNoticeReceipt : Nat
  daysSinceAnnouncement : Nat
  deriving DecidableEq, Repr

/-- 第220条公司程序合规与债权人清偿/担保请求窗口结果。 -/
@[legal_model] structure Art220Outcome where
  companyProcedureCompliant : FactStatus
  creditorDemandTimely : FactStatus
  deriving DecidableEq, Repr

/-- 第220条全分支三态评估。 -/
@[legal_model] def art220Evaluate (f : Art220MergerProcedureFacts) : Art220Outcome :=
  let procOk :=
    FactStatus.all
      [f.mergerAgreementSigned,
       f.balanceSheetAndInventoryPrepared,
       FactStatus.ofBool (decide (f.daysToNotifyCreditors ≤ 10)),
       FactStatus.ofBool (decide (f.daysToPublishAnnouncement ≤ 30))]
  let demandOk :=
    (f.creditorReceivedNotice.and (FactStatus.ofBool (decide (f.daysSinceNoticeReceipt ≤ 30)))).or
    (f.creditorReceivedNotice.not.and (FactStatus.ofBool (decide (f.daysSinceAnnouncement ≤ 45))))
  { companyProcedureCompliant := procOk
    creditorDemandTimely := demandOk }

@[legal_model] def art220Model : LegalModel (Art220MergerProcedureFacts → Art220Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 220, "1"⟩,
     "公司合并，应当由合并各方签订合并协议，并编制资产负债表及财产清单。公司应当自作出合并决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。债权人自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，可以要求公司清偿债务或者提供相应的担保。"⟩
    "公司合并须签订合并协议并编制资产负债表及财产清单，自决议起10日内通知债权人并于30日内公告（报纸或国家企业信用信息公示系统）；债权人接到通知起30日内、未接到通知自公告起45日内可要求清偿债务或提供相应担保。"
    "2023年修订新增“国家企业信用信息公示系统”作为法定公告载体，全部期限按原文精确自然日建模。"
    art220Evaluate
    (externalFacts := ["合并协议、资产负债表与财产清单、通知与公告天数、债权人是否接到通知及行权天数。"])

theorem art220_merger_procedure_full_iff (f : Art220MergerProcedureFacts) :
    ((art220Evaluate f).companyProcedureCompliant = .established ↔
      f.mergerAgreementSigned = .established ∧
      f.balanceSheetAndInventoryPrepared = .established ∧
      f.daysToNotifyCreditors ≤ 10 ∧
      f.daysToPublishAnnouncement ≤ 30) ∧
    ((art220Evaluate f).companyProcedureCompliant = .negated ↔
      f.mergerAgreementSigned = .negated ∨
      f.balanceSheetAndInventoryPrepared = .negated ∨
      10 < f.daysToNotifyCreditors ∨
      30 < f.daysToPublishAnnouncement) ∧
    ((art220Evaluate f).creditorDemandTimely = .established ↔
      (f.creditorReceivedNotice = .established ∧ f.daysSinceNoticeReceipt ≤ 30) ∨
      (f.creditorReceivedNotice = .negated ∧ f.daysSinceAnnouncement ≤ 45)) ∧
    ((art220Evaluate f).creditorDemandTimely = .negated ↔
      (f.creditorReceivedNotice = .negated ∨ 30 < f.daysSinceNoticeReceipt) ∧
      (f.creditorReceivedNotice = .established ∨ 45 < f.daysSinceAnnouncement)) := by
  unfold art220Evaluate
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]
  · simp only [fs_or_eq_established_iff, FactStatus.and_eq_established_iff,
      (fs_ofBool_iff _).1, decide_eq_true_eq, (fs_not_iff _).1]
  · simp only [FactStatus.or_eq_negated_iff, fs_and_eq_negated_iff,
      (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le, (fs_not_iff _).2]

/-! ## 第221条：公司合并债权债务概括承继 -/

/-- 第221条合并债权债务承继事实输入。 -/
@[legal_model] structure Art221MergerSuccessionFacts where
  mergerCompleted : FactStatus
  isPreMergerClaimOrDebt : FactStatus
  deriving DecidableEq, Repr

/-- 第221条由存续或新设公司概括承继三态判定。 -/
@[legal_model] def art221SucceededBySurvivingOrNew (f : Art221MergerSuccessionFacts) : FactStatus :=
  f.mergerCompleted.and f.isPreMergerClaimOrDebt

@[legal_model] def art221Model : LegalModel (Art221MergerSuccessionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 221, "1"⟩,
     "公司合并时，合并各方的债权、债务，应当由合并后存续的公司或者新设的公司承继。"⟩
    "公司合并时，合并各方既有全部债权债务依法由合并后存续公司或新设公司概括承继。"
    "属强制法定概括继受规则，无当事人协议排除但书。"
    art221SucceededBySurvivingOrNew
    (externalFacts := ["合并完成事实及债权债务归属合并各方事实。"])

theorem art221_merger_succession_iff (f : Art221MergerSuccessionFacts) :
    (art221SucceededBySurvivingOrNew f = .established ↔
      f.mergerCompleted = .established ∧ f.isPreMergerClaimOrDebt = .established) ∧
    (art221SucceededBySurvivingOrNew f = .negated ↔
      f.mergerCompleted = .negated ∨ f.isPreMergerClaimOrDebt = .negated) := by
  unfold art221SucceededBySurvivingOrNew
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第222条与第223条：公司分立财产分割、通知公告与分立前债务连带责任 -/

/-- 第222条公司分立程序事实输入。 -/
@[legal_model] structure Art222DivisionProcedureFacts where
  propertyCorrespondinglySplit : FactStatus
  balanceSheetAndInventoryPrepared : FactStatus
  daysToNotifyCreditors : Nat
  daysToPublishAnnouncement : Nat
  deriving DecidableEq, Repr

/-- 第222条合规三态判定（注：与第220条合并及第224条减资不同，第222条不设债权人提前要求清偿或担保条款，而由第223条分立后公司连带责任替代保护）。 -/
@[legal_model] def art222ProcedureCompliant (f : Art222DivisionProcedureFacts) : FactStatus :=
  FactStatus.all
    [f.propertyCorrespondinglySplit,
     f.balanceSheetAndInventoryPrepared,
     FactStatus.ofBool (decide (f.daysToNotifyCreditors ≤ 10)),
     FactStatus.ofBool (decide (f.daysToPublishAnnouncement ≤ 30))]

@[legal_model] def art222Model : LegalModel (Art222DivisionProcedureFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 222, "1"⟩,
     "公司分立，其财产作相应的分割。"⟩
    "公司分立须相应分割财产、编制资产负债表及财产清单，并自决议起10日内通知债权人、30日内在报纸或国家企业信用信息公示系统公告。"
    "本条有意不赋予债权人像第220条/第224条那样的提前清偿或担保请求权，债权人保护由第223条连带责任承担。"
    art222ProcedureCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 222, "2"⟩,
        "公司分立，应当编制资产负债表及财产清单。公司应当自作出分立决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。"⟩
        "第222条第2款规定分立资产清单及10日通知/30日公告义务。"])
    (externalFacts := ["财产分割、资产清单与10日通知/30日公告履行天数。"])

theorem art222_division_procedure_iff (f : Art222DivisionProcedureFacts) :
    (art222ProcedureCompliant f = .established ↔
      f.propertyCorrespondinglySplit = .established ∧
      f.balanceSheetAndInventoryPrepared = .established ∧
      f.daysToNotifyCreditors ≤ 10 ∧
      f.daysToPublishAnnouncement ≤ 30) ∧
    (art222ProcedureCompliant f = .negated ↔
      f.propertyCorrespondinglySplit = .negated ∨
      f.balanceSheetAndInventoryPrepared = .negated ∨
      10 < f.daysToNotifyCreditors ∨
      30 < f.daysToPublishAnnouncement) := by
  unfold art222ProcedureCompliant
  constructor
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]

/-- 第223条分立前债务连带责任事实输入。 -/
@[legal_model] structure Art223DivisionDebtFacts where
  isPreDivisionDebt : FactStatus
  preDivisionWrittenAgreementWithCreditorOtherwise : FactStatus
  deriving DecidableEq, Repr

/-- 第223条分立后公司承担连带责任三态判定。 -/
@[legal_model] def art223JointAndSeveralLiability (f : Art223DivisionDebtFacts) : FactStatus :=
  f.isPreDivisionDebt.and f.preDivisionWrittenAgreementWithCreditorOtherwise.not

@[legal_model] def art223Model : LegalModel (Art223DivisionDebtFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 223, "1"⟩,
     "公司分立前的债务由分立后的公司承担连带责任。但是，公司在分立前与债权人就债务清偿达成的书面协议另有约定的除外。"⟩
    "分立前债务原则上由分立后各公司承担连带责任，仅在分立前与债权人达成书面协议另有约定时除外。"
    "分立各公司内部债务分担协议不得对抗未书面同意的债权人。"
    art223JointAndSeveralLiability
    (externalFacts := ["债务形成于分立前事实及是否存在分立前与债权人的相反书面协议。"])

theorem art223_division_debt_iff (f : Art223DivisionDebtFacts) :
    (art223JointAndSeveralLiability f = .established ↔
      f.isPreDivisionDebt = .established ∧
      f.preDivisionWrittenAgreementWithCreditorOtherwise = .negated) ∧
    (art223JointAndSeveralLiability f = .negated ↔
      f.isPreDivisionDebt = .negated ∨
      f.preDivisionWrittenAgreementWithCreditorOtherwise = .established) := by
  unfold art223JointAndSeveralLiability
  constructor
  · rw [FactStatus.and_eq_established_iff, (fs_not_iff _).1]
  · rw [fs_and_eq_negated_iff, (fs_not_iff _).2]

/-! ## 第225条：简易减资弥补亏损与50%分红解锁（含与第210条第1款公积金口径对照证明） -/

/-- 第225条弥补亏损简易减资事实输入（金额单位：分）。 -/
@[legal_model] structure Art225SimpleReductionFacts where
  stillHasLossAfterArt214Para2 : FactStatus
  noDistributionToShareholders : FactStatus
  noWaiverOfContributionObligation : FactStatus
  daysToPublishAnnouncement : Nat
  postReductionRegisteredCapitalFen : Nat
  statutoryReserveFen : Nat
  discretionaryReserveFen : Nat
  deriving DecidableEq, Repr

/-- 第225条简易减资合规性与减资后利润分配解锁综合结果。 -/
@[legal_model] structure Art225Outcome where
  simpleReductionLawful : FactStatus
  exemptFromArt224Para2CreditorDemand : FactStatus
  postReductionDividendUnlocked : Bool
  deriving DecidableEq, Repr

/-- 第225条全分支评估：
- 依第214条第2款补亏后仍有亏损、不向股东分配、不免除出资或股款缴纳义务、且30日内公告的，简易减资合法并豁免第224条第2款个别通知与提前清偿担保程序；
- 减资后在“法定公积金 + 任意公积金”累计额达到注册资本50%前不得分配利润（`0 < cap ∧ cap ≤ 2 * (stat + disc)`）。 -/
@[legal_model] def art225Evaluate (f : Art225SimpleReductionFacts) : Art225Outcome :=
  let lawful :=
    FactStatus.all
      [f.stillHasLossAfterArt214Para2,
       f.noDistributionToShareholders,
       f.noWaiverOfContributionObligation,
       FactStatus.ofBool (decide (f.daysToPublishAnnouncement ≤ 30))]
  let unlocked :=
    decide (0 < f.postReductionRegisteredCapitalFen ∧
            f.postReductionRegisteredCapitalFen ≤
              2 * (f.statutoryReserveFen + f.discretionaryReserveFen))
  { simpleReductionLawful := lawful
    exemptFromArt224Para2CreditorDemand := lawful
    postReductionDividendUnlocked := unlocked }

@[legal_model] def art225Model : LegalModel (Art225SimpleReductionFacts → Art225Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 225, "1"⟩,
     "公司依照本法第二百一十四条第二款的规定弥补亏损后，仍有亏损的，可以减少注册资本弥补亏损。减少注册资本弥补亏损的，公司不得向股东分配，也不得免除股东缴纳出资或者股款的义务。"⟩
    "2023年修订创设弥补亏损简易减资：须在穷尽第214条第2款补亏后仍有亏损、禁止向股东分配且禁止免除出资义务、30日内公告即豁免第224条第2款个别通知及提前清偿担保；但减资后在法定公积金与任意公积金累计额达注册资本50%前不得分配利润。"
    "与第210条第1款对照：第225条第3款分红解锁累计计算“法定公积金+任意公积金”，而第210条第1款停止提取10%仅计“法定公积金”。"
    art225Evaluate
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 225, "2"⟩,
        "依照前款规定减少注册资本的，不适用前条第二款的规定，但应当自股东会作出减少注册资本决议之日起三十日内在报纸上或者国家企业信用信息公示系统公告。"⟩ "第225条第2款。",
       .related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 225, "3"⟩,
        "公司依照前两款的规定减少注册资本后，在法定公积金和任意公积金累计额达到公司注册资本百分之五十前，不得分配利润。"⟩ "第225条第3款。"])
    (externalFacts := ["补亏后剩余亏损、是否分配或免除出资、公告天数、减资后注册资本及两项公积金余额。"])

theorem art225_simple_reduction_full_iff (f : Art225SimpleReductionFacts) :
    ((art225Evaluate f).simpleReductionLawful = .established ↔
      f.stillHasLossAfterArt214Para2 = .established ∧
      f.noDistributionToShareholders = .established ∧
      f.noWaiverOfContributionObligation = .established ∧
      f.daysToPublishAnnouncement ≤ 30) ∧
    ((art225Evaluate f).simpleReductionLawful = .negated ↔
      f.stillHasLossAfterArt214Para2 = .negated ∨
      f.noDistributionToShareholders = .negated ∨
      f.noWaiverOfContributionObligation = .negated ∨
      30 < f.daysToPublishAnnouncement) ∧
    (art225Evaluate f).exemptFromArt224Para2CreditorDemand = (art225Evaluate f).simpleReductionLawful ∧
    ((art225Evaluate f).postReductionDividendUnlocked = true ↔
      0 < f.postReductionRegisteredCapitalFen ∧
      f.postReductionRegisteredCapitalFen ≤
        2 * (f.statutoryReserveFen + f.discretionaryReserveFen)) := by
  unfold art225Evaluate
  refine ⟨?_, ?_, rfl, by simp⟩
  · simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_ofBool_iff _).1, decide_eq_true_eq]
  · simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, (fs_ofBool_iff _).2, decide_eq_false_iff_not, Nat.not_le]

/-- 跨条公积金口径对照定理（第225条第3款 vs 第210条第1款）：
当法定公积金为注册资本30%、任意公积金为注册资本20%时，两项合计已达50%从而解锁第225条第3款简易减资后的分红禁令，
但尚未触及第210条第1款“法定公积金单独达50%”的停止提取封顶，仍须提取10%法定公积金。 -/
theorem cross_art225_vs_art210_reserve_base_distinction :
    let cap : Nat := 100_000_000
    let stat : Nat := 30_000_000
    let disc : Nat := 20_000_000
    let f225 : Art225SimpleReductionFacts :=
      ⟨.established, .established, .established, 15, cap, stat, disc⟩
    (art225Evaluate f225).postReductionDividendUnlocked = true ∧
    art210StatutoryCapReached cap stat = false := by
  decide

/-! ## 第226条：违法减资的退还、恢复原状与赔偿责任（2023年新增） -/

/-- 第226条违法减资责任事实输入。 -/
@[legal_model] structure Art226IllegalReductionFacts where
  reducedCapitalInViolationOfLaw : FactStatus
  shareholderReceivedFunds : FactStatus
  shareholderContributionWasWaivedOrReduced : FactStatus
  causedLossToCompany : FactStatus
  deriving DecidableEq, Repr

/-- 第226条三项法律后果结果。 -/
@[legal_model] structure Art226Outcome where
  mustReturnReceivedFunds : FactStatus
  mustRestoreContributionObligation : FactStatus
  shareholderAndResponsibleDoLiableForLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第226条三态评估。 -/
@[legal_model] def art226Evaluate (f : Art226IllegalReductionFacts) : Art226Outcome :=
  { mustReturnReceivedFunds := f.reducedCapitalInViolationOfLaw.and f.shareholderReceivedFunds
    mustRestoreContributionObligation :=
      f.reducedCapitalInViolationOfLaw.and f.shareholderContributionWasWaivedOrReduced
    shareholderAndResponsibleDoLiableForLoss :=
      f.reducedCapitalInViolationOfLaw.and f.causedLossToCompany }

@[legal_model] def art226Model : LegalModel (Art226IllegalReductionFacts → Art226Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 226, "1"⟩,
     "违反本法规定减少注册资本的，股东应当退还其收到的资金，减免股东出资的应当恢复原状；给公司造成损失的，股东及负有责任的董事、监事、高级管理人员应当承担赔偿责任。"⟩
    "违法减资触发三项救济：收款股东退还资金、被减免出资恢复原状，给公司造成损失的股东及负有责任的董监高承担赔偿责任。"
    "与第211条违法分红责任及第224条普通减资程序配套。"
    art226Evaluate
    (externalFacts := ["减资是否违法、股东是否收款或获减免出资、是否给公司造成损失。"])

theorem art226_illegal_reduction_full_iff (f : Art226IllegalReductionFacts) :
    ((art226Evaluate f).mustReturnReceivedFunds = .established ↔
      f.reducedCapitalInViolationOfLaw = .established ∧ f.shareholderReceivedFunds = .established) ∧
    ((art226Evaluate f).mustReturnReceivedFunds = .negated ↔
      f.reducedCapitalInViolationOfLaw = .negated ∨ f.shareholderReceivedFunds = .negated) ∧
    ((art226Evaluate f).mustRestoreContributionObligation = .established ↔
      f.reducedCapitalInViolationOfLaw = .established ∧
      f.shareholderContributionWasWaivedOrReduced = .established) ∧
    ((art226Evaluate f).mustRestoreContributionObligation = .negated ↔
      f.reducedCapitalInViolationOfLaw = .negated ∨
      f.shareholderContributionWasWaivedOrReduced = .negated) ∧
    ((art226Evaluate f).shareholderAndResponsibleDoLiableForLoss = .established ↔
      f.reducedCapitalInViolationOfLaw = .established ∧ f.causedLossToCompany = .established) ∧
    ((art226Evaluate f).shareholderAndResponsibleDoLiableForLoss = .negated ↔
      f.reducedCapitalInViolationOfLaw = .negated ∨ f.causedLossToCompany = .negated) := by
  unfold art226Evaluate
  exact ⟨FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _,
         FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _,
         FactStatus.and_eq_established_iff _ _, fs_and_eq_negated_iff _ _⟩

/-! ## 第227条：增资优先认缴/认购权（有限公司默认有、股份公司默认无的制度反转） -/

/-- 第227条优先认缴/认购权事实输入（`isLlc = .established` 对应有限公司，`isLlc = .negated` 对应股份有限公司）。 -/
@[legal_model] structure Art227PreemptiveIncreaseFacts where
  isLlc : FactStatus
  equalConditionsMet : FactStatus
  allLlcShareholdersAgreedNoProportionalPreemption : FactStatus
  jscCharterOrResolutionGrantsPreemption : FactStatus
  deriving DecidableEq, Repr

/-- 第227条股东享有优先认缴/认购权三态判定。 -/
@[legal_model] def art227HasPreemptiveRight (f : Art227PreemptiveIncreaseFacts) : FactStatus :=
  (FactStatus.all
    [f.isLlc, f.equalConditionsMet, f.allLlcShareholdersAgreedNoProportionalPreemption.not]).or
  (f.isLlc.not.and f.jscCharterOrResolutionGrantsPreemption)

@[legal_model] def art227Model : LegalModel (Art227PreemptiveIncreaseFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 227, "1"⟩,
     "有限责任公司增加注册资本时，股东在同等条件下有权优先按照实缴的出资比例认缴出资。但是，全体股东约定不按照出资比例优先认缴出资的除外。"⟩
    "有限责任公司增资时股东在同等条件下默认按实缴出资比例享有优先认缴权（全体股东另约除外）；股份有限公司增资发新股时股东默认不享有优先认购权（章程或股东会决议授予除外）。"
    "两类公司默认规则完全反转，直接反映人合性与资合性区分；公司形态未查明时保持三态未决。"
    art227HasPreemptiveRight
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 227, "2"⟩,
        "股份有限公司为增加注册资本发行新股时，股东不享有优先认购权，公司章程另有规定或者股东会决议决定股东享有优先认购权的除外。"⟩
        "第227条第2款确立股份有限公司默认无优先认购权。"])
    (externalFacts := ["公司组织形态、同等条件、有限公司全体股东特别约定及股份公司章程/股东会授权。"])

theorem art227_preemptive_increase_iff (f : Art227PreemptiveIncreaseFacts) :
    (art227HasPreemptiveRight f = .established ↔
      (f.isLlc = .established ∧ f.equalConditionsMet = .established ∧
       f.allLlcShareholdersAgreedNoProportionalPreemption = .negated) ∨
      (f.isLlc = .negated ∧ f.jscCharterOrResolutionGrantsPreemption = .established)) ∧
    (art227HasPreemptiveRight f = .negated ↔
      (f.isLlc = .negated ∨ f.equalConditionsMet = .negated ∨
       f.allLlcShareholdersAgreedNoProportionalPreemption = .established) ∧
      (f.isLlc = .established ∨ f.jscCharterOrResolutionGrantsPreemption = .negated)) := by
  unfold art227HasPreemptiveRight
  constructor
  · simp only [fs_or_eq_established_iff, FactStatus.all_eq_established_iff,
      FactStatus.and_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, (fs_not_iff _).1]
  · simp only [FactStatus.or_eq_negated_iff, fs_all_eq_negated_iff, fs_and_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      (fs_not_iff _).2]

/-- 第227条默认规则精确反转定理：在无任何特别约定/章程授权且满足同等条件时，有限公司股东享有优先权而股份公司股东不享有。 -/
theorem art227_llc_vs_jsc_default_inversion :
    art227HasPreemptiveRight ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art227HasPreemptiveRight ⟨.negated, .established, .negated, .negated⟩ = .negated := by
  decide

/-! ## 第228条：增资新增资本缴纳准用设立出资/股款规定 -/

/-- 第228条增资出资缴纳事实输入（`isLlc = .established` 对应有限公司，`isLlc = .negated` 对应股份有限公司）。 -/
@[legal_model] structure Art228CapitalIncreasePaymentFacts where
  isLlc : FactStatus
  followsLlcFormationPaymentRules : FactStatus
  followsJscFormationSharePaymentRules : FactStatus
  deriving DecidableEq, Repr

/-- 第228条增资缴纳合规三态判定。 -/
@[legal_model] def art228PaymentCompliant (f : Art228CapitalIncreasePaymentFacts) : FactStatus :=
  (fsImplies f.isLlc f.followsLlcFormationPaymentRules).and
  (fsImplies f.isLlc.not f.followsJscFormationSharePaymentRules)

@[legal_model] def art228Model : LegalModel (Art228CapitalIncreasePaymentFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 228, "1"⟩,
     "有限责任公司增加注册资本时，股东认缴新增资本的出资，依照本法设立有限责任公司缴纳出资的有关规定执行。"⟩
    "有限公司增资出资准用有限公司设立缴纳出资规定（含5年实缴上限等），股份公司增资发新股准用股份公司设立缴纳股款规定。"
    "具体设立出资期限及实缴规则见第三章、第五章。"
    art228PaymentCompliant
    (supporting :=
      [.related ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary 228, "2"⟩,
        "股份有限公司为增加注册资本发行新股时，股东认购新股，依照本法设立股份有限公司缴纳股款的有关规定执行。"⟩
        "第228条第2款规定股份公司增资准用设立缴纳股款规则。"])
    (externalFacts := ["公司类型以及新增出资/认购新股是否遵循相应设立缴纳规定。"])

theorem art228_capital_increase_payment_iff (f : Art228CapitalIncreasePaymentFacts) :
    (art228PaymentCompliant f = .established ↔
      (f.isLlc = .negated ∨ f.followsLlcFormationPaymentRules = .established) ∧
      (f.isLlc = .established ∨ f.followsJscFormationSharePaymentRules = .established)) ∧
    (art228PaymentCompliant f = .negated ↔
      (f.isLlc = .established ∧ f.followsLlcFormationPaymentRules = .negated) ∨
      (f.isLlc = .negated ∧ f.followsJscFormationSharePaymentRules = .negated)) := by
  unfold art228PaymentCompliant
  constructor
  · simp only [FactStatus.and_eq_established_iff, (fsImplies_iff _ _).1, (fs_not_iff _).2]
  · simp only [fs_and_eq_negated_iff, (fsImplies_iff _ _).2, (fs_not_iff _).1]

end CnLaw.Semantics.CivilCommercial.CompanyLawPart2.MergerDivisionCapitalChanges
