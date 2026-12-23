import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Bankruptcy.GeneralAndAcceptance

/-!
# 《中华人民共和国企业破产法》第十章破产清算（第107—124条，全部18条）

- 官方法源：《中华人民共和国企业破产法》（2006年8月27日通过，2007年6月1日起施行，`cn_03_020`）。
- 覆盖范围：
  - 第一节 破产宣告（第107—108条）；
  - 第二节 变价和分配（第109—119条）；
  - 第三节 破产程序的终结（第120—124条）。
- 共计 18 条；第107条（5日送达、10日通知）、第118条（满2个月提存视同放弃）、第119条（满2年提存重分配）、
  第120条（15日裁定终结）、第121条（10日注销登记）、第123条（2年内追加分配）全部委托 `CnLaw.Kernel.TimePeriod.computePeriodEnd` 精确公历运算；
  第110条、第113条与第123条采用精确整数分计算。
- **待法学复核的非重言解释分歧线索（`.unverified`）**：第123条第2款“财产数量不足以支付分配费用的，不再进行追加分配，由人民法院将其上交国库”在发现财产数额与分配费用恰相等（净可分配余额为零分）时，并列字面严格小于（`recoveredFen < costFen`）与目的无正余额（`recoveredFen ≤ costFen`）两项 `.unverified` 候选读法，全称证出精确分歧域 `recoveredFen = costFen` 与三点一分钱见证。
-/

namespace CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.LiquidationAndTermination

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.Interpretation
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

/-! ## 第一节 破产宣告（第107—108条） -/

/-- 第107条宣告破产五日送达、十日通知公告及法律称谓转换事实输入。 -/
@[legal_model] structure Art107Facts where
  declarationRulingDate : Ymd
  serviceToDebtorAndAdminDate : Ymd
  noticeAndAnnouncementDate : Ymd
  schedule : DaySchedule
  servedDebtorAndAdmin : FactStatus
  notifiedKnownCreditorsAndAnnounced : FactStatus
  debtorDeclaredBankrupt : FactStatus

/-- 第107条四轨输出：5日送达合规、10日通知公告合规、整体宣告送达公告合规、称谓转为破产人/破产财产/破产债权。 -/
@[legal_model] structure Art107Result where
  serviceWithinFiveDays : FactStatus
  noticeWithinTenDays : FactStatus
  declarationProcedureCompliant : FactStatus
  bankruptStatusConverted : FactStatus
  deriving DecidableEq, Repr

/-- 第107条：宣告破产自裁定作出起五日内送达债务人和管理人、十日内通知已知债权人并公告；宣告后转为破产人、破产财产、破产债权。 -/
@[legal_model] def art107Model : LegalModel (Art107Facts → Art107Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 107, "1"⟩,
      "人民法院依照本法规定宣告债务人破产的，应当自裁定作出之日起五日内送达债务人和管理人，自裁定作出之日起十日内通知已知债权人，并予以公告。"⟩)
    "宣告破产裁定须自作出起精确五日内送达债务人和管理人，自作出起精确十日内通知已知债权人并公告；宣告后债务人、债务人财产及受理时债权法定转为破产人、破产财产与破产债权。"
    "五日与十日分别委托 `TimePeriod.computePeriodEnd` 精确计算。"
    (fun f =>
      let s5 := withinPeriodExcludeStart f.declarationRulingDate
        f.serviceToDebtorAndAdminDate (.days 5) f.schedule
      let n10 := withinPeriodExcludeStart f.declarationRulingDate
        f.noticeAndAnnouncementDate (.days 10) f.schedule
      { serviceWithinFiveDays := s5
        noticeWithinTenDays := n10
        declarationProcedureCompliant := FactStatus.all [
          f.debtorDeclaredBankrupt, s5, f.servedDebtorAndAdmin,
          n10, f.notifiedKnownCreditorsAndAnnounced
        ]
        bankruptStatusConverted := f.debtorDeclaredBankrupt })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 107, "2"⟩,
        "债务人被宣告破产后，债务人称为破产人，债务人财产称为破产财产，人民法院受理破产申请时对债务人享有的债权称为破产债权。"⟩)
        "第107条第2款破产人/破产财产/破产债权法定转化"
    ])
    (externalFacts := ["破产宣告裁定日、送达日、通知公告日及送达通知完成情况。"])

/-- 第107条全称四轨成立与否定充要定理。 -/
theorem art107_bankruptcy_declaration_and_service_iff (f : Art107Facts) :
    (art107Model.expected f).serviceWithinFiveDays =
      withinPeriodExcludeStart f.declarationRulingDate f.serviceToDebtorAndAdminDate (.days 5) f.schedule ∧
    (art107Model.expected f).noticeWithinTenDays =
      withinPeriodExcludeStart f.declarationRulingDate f.noticeAndAnnouncementDate (.days 10) f.schedule ∧
    ((art107Model.expected f).declarationProcedureCompliant = .established ↔
      f.debtorDeclaredBankrupt = .established ∧
      (art107Model.expected f).serviceWithinFiveDays = .established ∧
      f.servedDebtorAndAdmin = .established ∧
      (art107Model.expected f).noticeWithinTenDays = .established ∧
      f.notifiedKnownCreditorsAndAnnounced = .established) ∧
    ((art107Model.expected f).declarationProcedureCompliant = .negated ↔
      f.debtorDeclaredBankrupt = .negated ∨
      (art107Model.expected f).serviceWithinFiveDays = .negated ∨
      f.servedDebtorAndAdmin = .negated ∨
      (art107Model.expected f).noticeWithinTenDays = .negated ∨
      f.notifiedKnownCreditorsAndAnnounced = .negated) ∧
    (art107Model.expected f).bankruptStatusConverted = f.debtorDeclaredBankrupt := by
  simp only [art107Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第107条五日送达与十日通知精确边界见证。 -/
theorem art107_five_and_ten_day_boundaries :
    let base : Art107Facts :=
      { declarationRulingDate := ⟨2024, 8, 1⟩
        serviceToDebtorAndAdminDate := ⟨2024, 8, 6⟩
        noticeAndAnnouncementDate := ⟨2024, 8, 11⟩
        schedule := calendarOnlySchedule
        servedDebtorAndAdmin := .established
        notifiedKnownCreditorsAndAnnounced := .established
        debtorDeclaredBankrupt := .established }
    (art107Model.expected base).declarationProcedureCompliant = .established ∧
    (art107Model.expected { base with serviceToDebtorAndAdminDate := ⟨2024, 8, 7⟩ }).serviceWithinFiveDays = .negated ∧
    (art107Model.expected { base with noticeAndAnnouncementDate := ⟨2024, 8, 12⟩ }).noticeWithinTenDays = .negated := by
  decide

/-- 第108条破产宣告前终结破产程序事实输入。 -/
@[legal_model] structure Art108Facts where
  beforeBankruptcyDeclaration : FactStatus
  thirdPartyProvidedFullSecurity : FactStatus
  thirdPartyPaidAllDueDebts : FactStatus
  debtorPaidAllDueDebts : FactStatus

/-- 第108条：破产宣告前第三人提供足额担保或清偿全部到期债务，或者债务人已清偿全部到期债务的，法院应裁定终结并公告。 -/
@[legal_model] def art108Model : LegalModel (Art108Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 108, "1"⟩,
      "破产宣告前，有下列情形之一的，人民法院应当裁定终结破产程序，并予以公告：\n\n（一）第三人为债务人提供足额担保或者为债务人清偿全部到期债务的；\n\n（二）债务人已清偿全部到期债务的。"⟩)
    "仅在破产宣告前，具备第三人足额担保、第三人清偿全部到期债务或债务人自行清偿全部到期债务任一情形时，法院应裁定终结破产程序并公告。"
    "破产宣告后不再适用本条免于破产终结。"
    (fun f =>
      f.beforeBankruptcyDeclaration.and (factAny [
        f.thirdPartyProvidedFullSecurity,
        f.thirdPartyPaidAllDueDebts,
        f.debtorPaidAllDueDebts
      ]))
    (externalFacts := ["是否在破产宣告前、第三人担保或清偿全部到期债务及债务人清偿全部到期债务情况。"])

/-- 第108条全称成立与否定充要定理。 -/
theorem art108_pre_declaration_termination_iff (f : Art108Facts) :
    (art108Model.expected f = .established ↔
      f.beforeBankruptcyDeclaration = .established ∧
      (f.thirdPartyProvidedFullSecurity = .established ∨
       f.thirdPartyPaidAllDueDebts = .established ∨
       f.debtorPaidAllDueDebts = .established)) ∧
    (art108Model.expected f = .negated ↔
      f.beforeBankruptcyDeclaration = .negated ∨
      (f.thirdPartyProvidedFullSecurity = .negated ∧
       f.thirdPartyPaidAllDueDebts = .negated ∧
       f.debtorPaidAllDueDebts = .negated)) := by
  simp only [art108Model, LegalModel.literal, factAny, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNeg_eq_est, or_false, and_true, and_self]

/-! ## 第二节 变价和分配（第109—119条） -/

/-- 第109条别除权（特定财产担保优先受偿权）事实输入。 -/
@[legal_model] structure Art109Facts where
  holdsSecurityRightOnBankruptSpecificProperty : FactStatus
  enforcementTargetsThatSpecificProperty : FactStatus

/-- 第109条：对破产人的特定财产享有担保权的权利人，对该特定财产享有优先受偿的权利。 -/
@[legal_model] def art109Model : LegalModel (Art109Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 109, "1"⟩, "对破产人的特定财产享有担保权的权利人，对该特定财产享有优先受偿的权利。"⟩)
    "对破产人特定财产享有担保权的权利人，就该特定财产变价款享有优先受偿权。"
    "不延伸至破产人其他非担保财产；第132条历史欠薪特别优先顺位另行核验。"
    (fun f => f.holdsSecurityRightOnBankruptSpecificProperty.and f.enforcementTargetsThatSpecificProperty)
    (externalFacts := ["是否对破产人特定财产享有担保权、是否针对该特定财产主张优先受偿。"])

/-- 第109条全称成立与否定充要定理。 -/
theorem art109_secured_priority_right_iff (f : Art109Facts) :
    (art109Model.expected f = .established ↔
      f.holdsSecurityRightOnBankruptSpecificProperty = .established ∧
      f.enforcementTargetsThatSpecificProperty = .established) ∧
    (art109Model.expected f = .negated ↔
      f.holdsSecurityRightOnBankruptSpecificProperty = .negated ∨
      f.enforcementTargetsThatSpecificProperty = .negated) := by
  simp only [art109Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第110条别除权未完全受偿余额与放弃优先权转普通债权事实输入（精确整数分）。 -/
@[legal_model] structure Art110Facts where
  hasArt109PriorityRight : FactStatus
  waivedPriorityRight : FactStatus
  totalSecuredClaimFen : Nat
  recoveredFromCollateralFen : Nat

/-- 第110条双轨输出：转为普通破产债权的精确金额（分）、是否存在普通债权转换。 -/
@[legal_model] structure Art110Result where
  ordinaryClaimConvertedFen : Nat
  convertsToOrdinaryClaim : FactStatus
  deriving DecidableEq, Repr

/-- 第110条：行使优先受偿权未能完全受偿的未受偿部分作普通债权；放弃优先受偿权的全部债权作普通债权。 -/
@[legal_model] def art110Model : LegalModel (Art110Facts → Art110Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 110, "1"⟩,
      "享有本法第一百零九条规定权利的债权人行使优先受偿权利未能完全受偿的，其未受偿的债权作为普通债权；放弃优先受偿权利的，其债权作为普通债权。"⟩)
    "享有第109条别除权的债权人放弃优先受偿权时全额转为普通债权；未放弃但行使优先受偿权未能全额受偿时，精确差额 `totalSecuredClaimFen - recoveredFromCollateralFen` 转为普通债权。"
    "精确整数分减法，足额受偿时差额为零不转普通债权。"
    (fun f =>
      let ordinaryFen :=
        if f.waivedPriorityRight = .established then f.totalSecuredClaimFen
        else f.totalSecuredClaimFen - f.recoveredFromCollateralFen
      let shortfall := FactStatus.ofBool (decide (f.recoveredFromCollateralFen < f.totalSecuredClaimFen))
      let hasPositiveClaim := FactStatus.ofBool (decide (0 < f.totalSecuredClaimFen))
      { ordinaryClaimConvertedFen := ordinaryFen
        convertsToOrdinaryClaim :=
          f.hasArt109PriorityRight.and
            ((f.waivedPriorityRight.and hasPositiveClaim).or
              (f.waivedPriorityRight.not.and shortfall)) })
    (externalFacts := ["是否享有第109条优先受偿权、是否放弃优先受偿权、被担保总债权额（分）及特定财产实际受偿额（分）。"])

/-- 第110条全称三态与精确余额充要定理。 -/
theorem art110_deficiency_and_waiver_to_ordinary_iff (f : Art110Facts) :
    (f.waivedPriorityRight = .established →
      (art110Model.expected f).ordinaryClaimConvertedFen = f.totalSecuredClaimFen ∧
      ((art110Model.expected f).convertsToOrdinaryClaim = .established ↔
        f.hasArt109PriorityRight = .established ∧ 0 < f.totalSecuredClaimFen) ∧
      ((art110Model.expected f).convertsToOrdinaryClaim = .negated ↔
        f.hasArt109PriorityRight = .negated ∨ f.totalSecuredClaimFen = 0)) ∧
    (f.waivedPriorityRight = .negated →
      (art110Model.expected f).ordinaryClaimConvertedFen =
        f.totalSecuredClaimFen - f.recoveredFromCollateralFen ∧
      ((art110Model.expected f).convertsToOrdinaryClaim = .established ↔
        f.hasArt109PriorityRight = .established ∧
        f.recoveredFromCollateralFen < f.totalSecuredClaimFen) ∧
      ((art110Model.expected f).convertsToOrdinaryClaim = .negated ↔
        f.hasArt109PriorityRight = .negated ∨
        f.totalSecuredClaimFen ≤ f.recoveredFromCollateralFen)) ∧
    (f.waivedPriorityRight = .undetermined →
      (art110Model.expected f).ordinaryClaimConvertedFen =
        f.totalSecuredClaimFen - f.recoveredFromCollateralFen ∧
      (art110Model.expected f).convertsToOrdinaryClaim =
        f.hasArt109PriorityRight.and
          ((FactStatus.undetermined.and (FactStatus.ofBool (decide (0 < f.totalSecuredClaimFen)))).or
            (FactStatus.undetermined.and
              (FactStatus.ofBool (decide (f.recoveredFromCollateralFen < f.totalSecuredClaimFen)))))) := by
  have hposE : FactStatus.ofBool (decide (0 < f.totalSecuredClaimFen)) = .established ↔
      0 < f.totalSecuredClaimFen := by
    by_cases h : 0 < f.totalSecuredClaimFen <;> simp [FactStatus.ofBool, h]
  have hposN : FactStatus.ofBool (decide (0 < f.totalSecuredClaimFen)) = .negated ↔
      f.totalSecuredClaimFen = 0 := by
    by_cases h : 0 < f.totalSecuredClaimFen <;> simp [FactStatus.ofBool, h] <;> omega
  have hltE : FactStatus.ofBool (decide (f.recoveredFromCollateralFen < f.totalSecuredClaimFen)) = .established ↔
      f.recoveredFromCollateralFen < f.totalSecuredClaimFen := by
    by_cases h : f.recoveredFromCollateralFen < f.totalSecuredClaimFen <;> simp [FactStatus.ofBool, h]
  have hltN : FactStatus.ofBool (decide (f.recoveredFromCollateralFen < f.totalSecuredClaimFen)) = .negated ↔
      f.totalSecuredClaimFen ≤ f.recoveredFromCollateralFen := by
    by_cases h : f.recoveredFromCollateralFen < f.totalSecuredClaimFen <;>
      simp [FactStatus.ofBool, h] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro hw
    simp only [art110Model, LegalModel.literal, hw, ite_true,
      FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
      factOr_eq_established_iff, factOr_eq_negated_iff,
      factNot_eq_established_iff, factNot_eq_negated_iff,
      factEst_eq_neg, false_and, or_false, false_or, true_and, true_or, and_true,
      hposE, hposN, and_self]
  · intro hw
    simp only [art110Model, LegalModel.literal, hw, ite_false,
      FactStatus.and_eq_established_iff, factAnd_eq_negated_iff,
      factOr_eq_established_iff, factOr_eq_negated_iff,
      factNot_eq_established_iff, factNot_eq_negated_iff,
      factNeg_eq_est, false_and, false_or, true_and, true_or, hltE, hltN, and_self]
  · intro hw
    simp only [art110Model, LegalModel.literal, hw, reduceCtorEq, ite_false, FactStatus.not, and_self]

/-- 第111条破产财产变价方案拟订与执行依据事实输入。 -/
@[legal_model] structure Art111Facts where
  adminDraftedAndSubmittedPlan : FactStatus
  adoptedByCreditorsMeeting : FactStatus
  ruledByCourtUnderArt65Para1 : FactStatus
  adminExecutesAccordingToPlan : FactStatus

/-- 第111条双轨输出：具备有效变价方案依据（会议通过或法院依第65条第1款裁定）、变价出售程序合规。 -/
@[legal_model] structure Art111Result where
  validRealizationBasis : FactStatus
  realizationSaleCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第111条：管理人拟订变价方案提交会议讨论，并按会议通过或法院依第65条第1款裁定的方案适时变价出售。 -/
@[legal_model] def art111Model : LegalModel (Art111Facts → Art111Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 111, "2"⟩,
      "管理人应当按照债权人会议通过的或者人民法院依照本法第六十五条第一款规定裁定的破产财产变价方案，适时变价出售破产财产。"⟩)
    "变价出售破产财产须经管理人拟订并提交债权人会议讨论，取得债权人会议通过或法院依第65条第1款裁定两种法定依据之一，并按方案执行。"
    "两类有效依据择一成立。"
    (fun f =>
      let basis := f.adminDraftedAndSubmittedPlan.and
        (f.adoptedByCreditorsMeeting.or f.ruledByCourtUnderArt65Para1)
      { validRealizationBasis := basis
        realizationSaleCompliant := basis.and f.adminExecutesAccordingToPlan })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 111, "1"⟩, "管理人应当及时拟订破产财产变价方案，提交债权人会议讨论。"⟩)
        "第111条第1款拟订并提交讨论义务"
    ])
    (externalFacts := ["管理人是否拟订提交变价方案、会议是否通过或法院是否依第65条第1款裁定、是否按方案执行。"])

/-- 第111条全称双轨成立与否定充要定理。 -/
theorem art111_realization_plan_iff (f : Art111Facts) :
    ((art111Model.expected f).validRealizationBasis = .established ↔
      f.adminDraftedAndSubmittedPlan = .established ∧
      (f.adoptedByCreditorsMeeting = .established ∨ f.ruledByCourtUnderArt65Para1 = .established)) ∧
    ((art111Model.expected f).validRealizationBasis = .negated ↔
      f.adminDraftedAndSubmittedPlan = .negated ∨
      (f.adoptedByCreditorsMeeting = .negated ∧ f.ruledByCourtUnderArt65Para1 = .negated)) ∧
    ((art111Model.expected f).realizationSaleCompliant = .established ↔
      (art111Model.expected f).validRealizationBasis = .established ∧
      f.adminExecutesAccordingToPlan = .established) ∧
    ((art111Model.expected f).realizationSaleCompliant = .negated ↔
      (art111Model.expected f).validRealizationBasis = .negated ∨
      f.adminExecutesAccordingToPlan = .negated) := by
  simp only [art111Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff, and_self]

/-- 第112条拍卖原则、会议另有决议例外及国家禁止拍卖/限制转让财产特殊处理事实输入。 -/
@[legal_model] structure Art112Facts where
  stateProhibitsAuctionOrRestrictsTransfer : FactStatus
  handledByStatePrescribedMethod : FactStatus
  soldByAuction : FactStatus
  meetingAdoptedAlternativeMethod : FactStatus

/-- 第112条：变价出售原则上拍卖（会议另有决议除外）；国家规定不能拍卖或限制转让的须按国家规定处理。 -/
@[legal_model] def art112Model : LegalModel (Art112Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 112, "1"⟩, "变价出售破产财产应当通过拍卖进行。但是，债权人会议另有决议的除外。"⟩)
    "属国家规定不能拍卖或限制转让的财产必须按国家规定方式处理；一般破产财产应通过拍卖变价，除非债权人会议另有决议（允许整体、部分或单独变价无形资产）。"
    "国家限制类财产优先排除自由拍卖与会议另决。"
    (fun f =>
      (f.stateProhibitsAuctionOrRestrictsTransfer.and f.handledByStatePrescribedMethod).or
        (f.stateProhibitsAuctionOrRestrictsTransfer.not.and
          (f.soldByAuction.or f.meetingAdoptedAlternativeMethod)))
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 112, "2"⟩, "破产企业可以全部或者部分变价出售。企业变价出售时，可以将其中的无形资产和其他财产单独变价出售。"⟩)
        "第112条第2款整体/部分及无形资产单独变价",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 112, "3"⟩, "按照国家规定不能拍卖或者限制转让的财产，应当按照国家规定的方式处理。"⟩)
        "第112条第3款禁止拍卖或限制转让财产的国家规定方式"
    ])
    (externalFacts := ["是否属国家禁止拍卖或限制转让财产、是否按国家规定处理、是否拍卖或债权人会议另有决议。"])

/-- 第112条全称成立与否定充要定理。 -/
theorem art112_auction_and_state_restriction_iff (f : Art112Facts) :
    (art112Model.expected f = .established ↔
      (f.stateProhibitsAuctionOrRestrictsTransfer = .established ∧
        f.handledByStatePrescribedMethod = .established) ∨
      (f.stateProhibitsAuctionOrRestrictsTransfer = .negated ∧
        (f.soldByAuction = .established ∨ f.meetingAdoptedAlternativeMethod = .established))) ∧
    (art112Model.expected f = .negated ↔
      (f.stateProhibitsAuctionOrRestrictsTransfer = .negated ∨
        f.handledByStatePrescribedMethod = .negated) ∧
      (f.stateProhibitsAuctionOrRestrictsTransfer = .established ∨
        (f.soldByAuction = .negated ∧ f.meetingAdoptedAlternativeMethod = .negated))) := by
  simp only [art112Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第113条第1款明列的破产财产清偿三顺位。 -/
@[legal_model, legal_non_action] inductive Art113PriorityTier where
  | firstTierEmployeeWagesAndPersonalSocialInsurance
  | secondTierOtherSocialInsuranceAndTaxes
  | thirdTierOrdinaryBankruptcyClaims
  deriving DecidableEq, Repr

/-- 第113条第1款三顺位清偿顺序清单。 -/
@[legal_model] def art113PriorityTiers : LegalModel (List Art113PriorityTier) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 113, "1"⟩,
      "破产财产在优先清偿破产费用和共益债务后，依照下列顺序清偿：\n\n（一）破产人所欠职工的工资和医疗、伤残补助、抚恤费用，所欠的应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金；\n\n（二）破产人欠缴的除前项规定以外的社会保险费用和破产人所欠税款；\n\n（三）普通破产债权。"⟩)
    "破产财产在优先清偿破产费用和共益债务后，严格依次按第一顺位职工债权、第二顺位其他社保及税款、第三顺位普通破产债权清偿；同顺位不足按比例分配；董监高工资按该企业职工平均工资计算。"
    "前一顺位未获全额清偿前，后一顺位分配额必为零。"
    [.firstTierEmployeeWagesAndPersonalSocialInsurance,
     .secondTierOtherSocialInsuranceAndTaxes,
     .thirdTierOrdinaryBankruptcyClaims]

/-- 第113条三顺位原文词项映射。 -/
@[legal_model] def art113PriorityTiersMapping : LegalModel.EnumerationMapping art113PriorityTiers :=
  art113PriorityTiers.mapAtoms [
    ("破产人所欠职工的工资和医疗、伤残补助、抚恤费用，所欠的应当划入职工个人账户的基本养老保险、基本医疗保险费用，以及法律、行政法规规定应当支付给职工的补偿金", .firstTierEmployeeWagesAndPersonalSocialInsurance),
    ("破产人欠缴的除前项规定以外的社会保险费用和破产人所欠税款", .secondTierOtherSocialInsuranceAndTaxes),
    ("普通破产债权", .thirdTierOrdinaryBankruptcyClaims)
  ]

/-- 第113条破产财产瀑布式三顺位分配与董监高工资计算事实输入（精确整数分）。 -/
@[legal_model] structure Art113Facts where
  netDistributableEstateFen : Nat
  tier1EmployeeClaimsFen : Nat
  tier2SocialInsAndTaxFen : Nat
  tier3OrdinaryClaimsFen : Nat
  enterpriseEmployeeAvgSalaryFen : Nat

/-- 第113条四轨输出：各顺位分配总额（分）、是否触及同顺位按比例分配、董监高法定计发工资额（按职工平均工资计算）。 -/
@[legal_model] structure Art113Result where
  tier1PaidFen : Nat
  tier2PaidFen : Nat
  tier3PaidFen : Nat
  executiveStatutoryWageFen : Nat
  tier1ProRata : Bool
  tier2ProRata : Bool
  tier3ProRata : Bool
  deriving DecidableEq, Repr

/-- 第113条：破产费用共益债务之后三顺位严格瀑布分配、同顺位不足按比例分配、董监高工资按企业职工平均工资计算。 -/
@[legal_model] def art113Model : LegalModel (Art113Facts → Art113Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 113, "2"⟩, "破产财产不足以清偿同一顺序的清偿要求的，按照比例分配。"⟩)
    "扣除破产费用与共益债务后的可供分配破产财产按三顺位严格瀑布分配：第一顺位全额清偿后余款才进入第二顺位，第二顺位全额清偿后余款才进入第三顺位；任一顺位可供清偿额不足该顺位总额时按比例分配；破产企业董监高工资法定按该企业职工平均工资计算。"
    "全整数分守恒：`tier1PaidFen + tier2PaidFen + tier3PaidFen ≤ netDistributableEstateFen`。"
    (fun f =>
      let p1 := min f.netDistributableEstateFen f.tier1EmployeeClaimsFen
      let rem1 := f.netDistributableEstateFen - p1
      let p2 := min rem1 f.tier2SocialInsAndTaxFen
      let rem2 := rem1 - p2
      let p3 := min rem2 f.tier3OrdinaryClaimsFen
      { tier1PaidFen := p1
        tier2PaidFen := p2
        tier3PaidFen := p3
        executiveStatutoryWageFen := f.enterpriseEmployeeAvgSalaryFen
        tier1ProRata := decide (0 < f.netDistributableEstateFen ∧ f.netDistributableEstateFen < f.tier1EmployeeClaimsFen)
        tier2ProRata := decide (0 < rem1 ∧ rem1 < f.tier2SocialInsAndTaxFen)
        tier3ProRata := decide (0 < rem2 ∧ rem2 < f.tier3OrdinaryClaimsFen) })
    (supporting := [
      .related art113PriorityTiers.reading.source "第113条第1款三顺位清偿顺序",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 113, "3"⟩, "破产企业的董事、监事和高级管理人员的工资按照该企业职工的平均工资计算。"⟩)
        "第113条第3款董监高工资按企业职工平均工资计算"
    ])
    (externalFacts := ["扣除破产费用与共益债务后净可分配财产（分）、三顺位债权总额（分）及企业职工平均工资（分）。"])

/-- 第113条全称绝对优先、金额守恒及全部七个输出分量精确刻画定理。 -/
theorem art113_waterfall_priority_and_conservation (f : Art113Facts) :
    let r := art113Model.expected f
    let p1 := min f.netDistributableEstateFen f.tier1EmployeeClaimsFen
    let rem1 := f.netDistributableEstateFen - p1
    let p2 := min rem1 f.tier2SocialInsAndTaxFen
    let rem2 := rem1 - p2
    r.tier1PaidFen = p1 ∧
    r.tier2PaidFen = p2 ∧
    r.tier3PaidFen = min rem2 f.tier3OrdinaryClaimsFen ∧
    r.tier1PaidFen + r.tier2PaidFen + r.tier3PaidFen ≤ f.netDistributableEstateFen ∧
    (f.netDistributableEstateFen ≤ f.tier1EmployeeClaimsFen →
      r.tier2PaidFen = 0 ∧ r.tier3PaidFen = 0) ∧
    (f.netDistributableEstateFen ≤ f.tier1EmployeeClaimsFen + f.tier2SocialInsAndTaxFen →
      r.tier3PaidFen = 0) ∧
    r.executiveStatutoryWageFen = f.enterpriseEmployeeAvgSalaryFen ∧
    (r.tier1ProRata = true ↔ 0 < f.netDistributableEstateFen ∧ f.netDistributableEstateFen < f.tier1EmployeeClaimsFen) ∧
    (r.tier2ProRata = true ↔ 0 < rem1 ∧ rem1 < f.tier2SocialInsAndTaxFen) ∧
    (r.tier3ProRata = true ↔ 0 < rem2 ∧ rem2 < f.tier3OrdinaryClaimsFen) := by
  simp only [art113Model, LegalModel.literal, decide_eq_true_eq]
  refine ⟨trivial, trivial, trivial, by omega, fun h => by omega, fun h => by omega,
    trivial, trivial, trivial, trivial⟩

/-- 第114条货币分配原则及会议另有决议例外事实输入。 -/
@[legal_model] structure Art114Facts where
  distributedInCurrency : FactStatus
  meetingAdoptedNonCurrencyResolution : FactStatus

/-- 第114条：破产财产的分配应当以货币分配方式进行，但是债权人会议另有决议的除外。 -/
@[legal_model] def art114Model : LegalModel (Art114Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 114, "1"⟩, "破产财产的分配应当以货币分配方式进行。但是，债权人会议另有决议的除外。"⟩)
    "破产财产分配须采取货币分配方式，除非债权人会议另行作出非货币分配决议。"
    "二者择一满足即构成合法分配方式。"
    (fun f => f.distributedInCurrency.or f.meetingAdoptedNonCurrencyResolution)
    (externalFacts := ["是否采取货币分配方式、债权人会议是否另作非货币分配决议。"])

/-- 第114条全称成立与否定充要定理。 -/
theorem art114_currency_distribution_iff (f : Art114Facts) :
    (art114Model.expected f = .established ↔
      f.distributedInCurrency = .established ∨ f.meetingAdoptedNonCurrencyResolution = .established) ∧
    (art114Model.expected f = .negated ↔
      f.distributedInCurrency = .negated ∧ f.meetingAdoptedNonCurrencyResolution = .negated) := by
  simp only [art114Model, LegalModel.literal, factOr_eq_established_iff,
    factOr_eq_negated_iff, and_self]

/-- 第115条第2款明列的破产财产分配方案五项必备载明事项。 -/
@[legal_model, legal_non_action] inductive Art115DistributionPlanItem where
  | participatingCreditorNamesAndAddresses
  | participatingClaimAmounts
  | distributableEstateAmount
  | orderRatioAndAmountsOfDistribution
  | methodOfImplementingDistribution
  deriving DecidableEq, Repr

/-- 第115条第2款分配方案五项必备事项清单。 -/
@[legal_model] def art115PlanItems : LegalModel (List Art115DistributionPlanItem) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 115, "2"⟩,
      "破产财产分配方案应当载明下列事项：\n\n（一）参加破产财产分配的债权人名称或者姓名、住所；\n\n（二）参加破产财产分配的债权额；\n\n（三）可供分配的破产财产数额；\n\n（四）破产财产分配的顺序、比例及数额；\n\n（五）实施破产财产分配的方法。"⟩)
    "破产财产分配方案须完整载明参加分配债权人信息、债权额、可供分配财产数额、分配顺序比例数额及实施方法五项事项。"
    "五项要素缺一即不完备。"
    [.participatingCreditorNamesAndAddresses, .participatingClaimAmounts,
     .distributableEstateAmount, .orderRatioAndAmountsOfDistribution,
     .methodOfImplementingDistribution]

/-- 第115条五项事项原文词项映射。 -/
@[legal_model] def art115PlanItemsMapping : LegalModel.EnumerationMapping art115PlanItems :=
  art115PlanItems.mapAtoms [
    ("参加破产财产分配的债权人名称或者姓名、住所", .participatingCreditorNamesAndAddresses),
    ("参加破产财产分配的债权额", .participatingClaimAmounts),
    ("可供分配的破产财产数额", .distributableEstateAmount),
    ("破产财产分配的顺序、比例及数额", .orderRatioAndAmountsOfDistribution),
    ("实施破产财产分配的方法", .methodOfImplementingDistribution)
  ]

/-- 第115条分配方案拟订、载明五项事项及提请法院裁定认可事实输入。 -/
@[legal_model] structure Art115Facts where
  adminDraftedAndSubmittedToMeeting : FactStatus
  hasCreditorNamesAddresses : FactStatus
  hasClaimAmounts : FactStatus
  hasDistributableEstateAmount : FactStatus
  hasOrderRatioAndAmounts : FactStatus
  hasImplementationMethod : FactStatus
  adoptedByCreditorsMeeting : FactStatus
  adminSubmittedForCourtRecognition : FactStatus

/-- 第115条双轨输出：五项载明事项完备、满足提请人民法院裁定认可全部前置条件。 -/
@[legal_model] structure Art115Result where
  planContentsComplete : FactStatus
  readyForCourtRecognition : FactStatus
  deriving DecidableEq, Repr

/-- 第115条：管理人拟订分配方案提交会议讨论，载明五项内容，会议通过后由管理人提请法院裁定认可。 -/
@[legal_model] def art115Model : LegalModel (Art115Facts → Art115Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 115, "3"⟩, "债权人会议通过破产财产分配方案后，由管理人将该方案提请人民法院裁定认可。"⟩)
    "破产财产分配方案须载明五项法定内容、经管理人提交债权人会议讨论通过并由管理人提请法院裁定认可。"
    "二次表决未通过时法院依第65条第2款裁定路径另见该条。"
    (fun f =>
      let contents := FactStatus.all [
        f.hasCreditorNamesAddresses, f.hasClaimAmounts, f.hasDistributableEstateAmount,
        f.hasOrderRatioAndAmounts, f.hasImplementationMethod
      ]
      { planContentsComplete := contents
        readyForCourtRecognition := FactStatus.all [
          f.adminDraftedAndSubmittedToMeeting, contents,
          f.adoptedByCreditorsMeeting, f.adminSubmittedForCourtRecognition
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 115, "1"⟩, "管理人应当及时拟订破产财产分配方案，提交债权人会议讨论。"⟩)
        "第115条第1款拟订并提交讨论",
      .related art115PlanItems.reading.source "第115条第2款五项必备载明事项"
    ])
    (externalFacts := ["拟订提交、五项载明事项、会议通过及提请法院认可情况。"])

/-- 第115条全称双轨成立与否定充要定理。 -/
theorem art115_distribution_plan_iff (f : Art115Facts) :
    ((art115Model.expected f).planContentsComplete = .established ↔
      f.hasCreditorNamesAddresses = .established ∧
      f.hasClaimAmounts = .established ∧
      f.hasDistributableEstateAmount = .established ∧
      f.hasOrderRatioAndAmounts = .established ∧
      f.hasImplementationMethod = .established) ∧
    ((art115Model.expected f).planContentsComplete = .negated ↔
      f.hasCreditorNamesAddresses = .negated ∨
      f.hasClaimAmounts = .negated ∨
      f.hasDistributableEstateAmount = .negated ∨
      f.hasOrderRatioAndAmounts = .negated ∨
      f.hasImplementationMethod = .negated) ∧
    ((art115Model.expected f).readyForCourtRecognition = .established ↔
      f.adminDraftedAndSubmittedToMeeting = .established ∧
      (art115Model.expected f).planContentsComplete = .established ∧
      f.adoptedByCreditorsMeeting = .established ∧
      f.adminSubmittedForCourtRecognition = .established) ∧
    ((art115Model.expected f).readyForCourtRecognition = .negated ↔
      f.adminDraftedAndSubmittedToMeeting = .negated ∨
      (art115Model.expected f).planContentsComplete = .negated ∨
      f.adoptedByCreditorsMeeting = .negated ∨
      f.adminSubmittedForCourtRecognition = .negated) := by
  simp only [art115Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第116条分配方案执行、多次分配公告与最后分配特别公告事项事实输入。 -/
@[legal_model] structure Art116Facts where
  planRecognizedByCourt : FactStatus
  isMultipleDistribution : FactStatus
  announcedBatchPropertyAndClaimAmounts : FactStatus
  isFinalDistribution : FactStatus
  indicatedFinalAndArt117Para2Matters : FactStatus

/-- 第116条双轨输出：管理人取得执行权、分配公告要求合规。 -/
@[legal_model] structure Art116Result where
  adminAuthorizedToExecute : FactStatus
  announcementCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第116条：分配方案经法院裁定认可后由管理人执行；多次分配须公告本次财产额与债权额；最后分配须在公告中指明并载明第117条第2款事项。 -/
@[legal_model] def art116Model : LegalModel (Art116Facts → Art116Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 116, "2"⟩,
      "管理人按照破产财产分配方案实施多次分配的，应当公告本次分配的财产额和债权额。管理人实施最后分配的，应当在公告中指明，并载明本法第一百一十七条第二款规定的事项。"⟩)
    "分配方案经法院裁定认可后由管理人执行；实施多次分配须公告本次分配额和债权额，实施最后分配须指明最后分配并载明第117条第2款条件成就处理事项。"
    "非多次或非最后分配时对应专项公告义务不触发。"
    (fun f =>
      let multiOk := f.isMultipleDistribution.not.or f.announcedBatchPropertyAndClaimAmounts
      let finalOk := f.isFinalDistribution.not.or f.indicatedFinalAndArt117Para2Matters
      { adminAuthorizedToExecute := f.planRecognizedByCourt
        announcementCompliant := FactStatus.all [f.planRecognizedByCourt, multiOk, finalOk] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 116, "1"⟩, "破产财产分配方案经人民法院裁定认可后，由管理人执行。"⟩)
        "第116条第1款裁定认可后由管理人执行"
    ])
    (externalFacts := ["法院是否裁定认可、是否多次分配与公告数额、是否最后分配及公告特别载明情况。"])

/-- 第116条全称双轨成立与否定充要定理。 -/
theorem art116_distribution_execution_and_announcement_iff (f : Art116Facts) :
    (art116Model.expected f).adminAuthorizedToExecute = f.planRecognizedByCourt ∧
    ((art116Model.expected f).announcementCompliant = .established ↔
      f.planRecognizedByCourt = .established ∧
      (f.isMultipleDistribution = .negated ∨ f.announcedBatchPropertyAndClaimAmounts = .established) ∧
      (f.isFinalDistribution = .negated ∨ f.indicatedFinalAndArt117Para2Matters = .established)) ∧
    ((art116Model.expected f).announcementCompliant = .negated ↔
      f.planRecognizedByCourt = .negated ∨
      (f.isMultipleDistribution = .established ∧ f.announcedBatchPropertyAndClaimAmounts = .negated) ∨
      (f.isFinalDistribution = .established ∧ f.indicatedFinalAndArt117Para2Matters = .negated)) := by
  simp only [art116Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

/-- 第117条附条件债权类别。 -/
@[legal_model, legal_non_action] inductive Art117ConditionKind where
  | conditionPrecedent
  | conditionSubsequent
  deriving DecidableEq, Repr

/-- 第117条第1款两类附条件债权清单。 -/
@[legal_model] def art117ConditionKinds : LegalModel (List Art117ConditionKind) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 117, "1"⟩, "对于附生效条件或者解除条件的债权，管理人应当将其分配额提存。"⟩)
    "第117条附条件债权包括附生效条件债权与附解除条件债权两类。"
    "两类条件在最后分配公告日具有精确对偶的交付与转分配归属。"
    [.conditionPrecedent, .conditionSubsequent]

/-- 第117条附条件债权类别原文词项映射。 -/
@[legal_model] def art117ConditionKindsMapping :
    LegalModel.EnumerationMapping art117ConditionKinds :=
  art117ConditionKinds.mapAtoms [
    ("生效条件", .conditionPrecedent),
    ("解除条件", .conditionSubsequent)
  ]

/-- 第117条附生效条件或解除条件债权提存与最后分配公告日归属事实输入。 -/
@[legal_model] structure Art117Facts where
  conditionKind : Art117ConditionKind
  atFinalDistributionAnnouncementDay : FactStatus
  conditionFulfilledOnFinalDay : FactStatus

/-- 第117条三轨输出：管理人应当提存、最后分配公告日交付该债权人、最后分配公告日转分配给其他债权人。 -/
@[legal_model] structure Art117Result where
  adminMustDepositShare : FactStatus
  deliverToCreditor : FactStatus
  redistributeToOtherCreditors : FactStatus
  deriving DecidableEq, Repr

/-- 第117条：附生效或解除条件债权应当提存；最后分配公告日，生效条件未成就或解除条件成就的分配给其他债权人，生效条件成就或解除条件未成就的交付给该债权人。 -/
@[legal_model] def art117Model : LegalModel (Art117Facts → Art117Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 117, "2"⟩,
      "管理人依照前款规定提存的分配额，在最后分配公告日，生效条件未成就或者解除条件成就的，应当分配给其他债权人；在最后分配公告日，生效条件成就或者解除条件未成就的，应当交付给债权人。"⟩)
    "附生效条件或解除条件债权一律先予提存；至最后分配公告日，生效条件成就或解除条件未成就的交付原债权人，生效条件未成就或解除条件成就的转分配给其他债权人。"
    "两类条件呈现精确对偶归属，且未查明条件成就与否时归属保留未决。"
    (fun f =>
      let deliverCond :=
        match f.conditionKind with
        | .conditionPrecedent => f.conditionFulfilledOnFinalDay
        | .conditionSubsequent => f.conditionFulfilledOnFinalDay.not
      let redistribCond :=
        match f.conditionKind with
        | .conditionPrecedent => f.conditionFulfilledOnFinalDay.not
        | .conditionSubsequent => f.conditionFulfilledOnFinalDay
      { adminMustDepositShare := .established
        deliverToCreditor := f.atFinalDistributionAnnouncementDay.and deliverCond
        redistributeToOtherCreditors := f.atFinalDistributionAnnouncementDay.and redistribCond })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 117, "1"⟩, "对于附生效条件或者解除条件的债权，管理人应当将其分配额提存。"⟩)
        "第117条第1款附条件债权提存义务"
    ])
    (externalFacts := ["条件类型（生效条件或解除条件）、是否至最后分配公告日及该日条件是否成就。"])

/-- 第117条全称对偶归属及否定域完整充要定理。 -/
theorem art117_conditional_claim_deposit_iff (f : Art117Facts) :
    (art117Model.expected f).adminMustDepositShare = .established ∧
    (f.conditionKind = .conditionPrecedent →
      ((art117Model.expected f).deliverToCreditor = .established ↔
        f.atFinalDistributionAnnouncementDay = .established ∧ f.conditionFulfilledOnFinalDay = .established) ∧
      ((art117Model.expected f).deliverToCreditor = .negated ↔
        f.atFinalDistributionAnnouncementDay = .negated ∨ f.conditionFulfilledOnFinalDay = .negated) ∧
      ((art117Model.expected f).redistributeToOtherCreditors = .established ↔
        f.atFinalDistributionAnnouncementDay = .established ∧ f.conditionFulfilledOnFinalDay = .negated) ∧
      ((art117Model.expected f).redistributeToOtherCreditors = .negated ↔
        f.atFinalDistributionAnnouncementDay = .negated ∨ f.conditionFulfilledOnFinalDay = .established)) ∧
    (f.conditionKind = .conditionSubsequent →
      ((art117Model.expected f).deliverToCreditor = .established ↔
        f.atFinalDistributionAnnouncementDay = .established ∧ f.conditionFulfilledOnFinalDay = .negated) ∧
      ((art117Model.expected f).deliverToCreditor = .negated ↔
        f.atFinalDistributionAnnouncementDay = .negated ∨ f.conditionFulfilledOnFinalDay = .established) ∧
      ((art117Model.expected f).redistributeToOtherCreditors = .established ↔
        f.atFinalDistributionAnnouncementDay = .established ∧ f.conditionFulfilledOnFinalDay = .established) ∧
      ((art117Model.expected f).redistributeToOtherCreditors = .negated ↔
        f.atFinalDistributionAnnouncementDay = .negated ∨ f.conditionFulfilledOnFinalDay = .negated)) := by
  rcases f with ⟨ck, fin, ful⟩
  cases ck <;>
    simp [art117Model, LegalModel.literal, FactStatus.and_eq_established_iff,
      factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff]

/-- 第118条未受领分配额提存与最后分配公告日起满二个月视为放弃事实输入。 -/
@[legal_model] structure Art118Facts where
  creditorUnclaimedDistribution : FactStatus
  finalDistributionAnnouncementDate : Ymd
  checkDate : Ymd
  schedule : DaySchedule
  creditorCollectedShare : FactStatus

/-- 第118条三轨输出：管理人应当提存、满精确二个月仍不领取视为放弃受领权并转分配给其他债权人、二个月届满日。 -/
@[legal_model] structure Art118Result where
  adminMustDeposit : FactStatus
  twoMonthDeadline : TimeOutcome Ymd
  deemedWaivedAndRedistribute : FactStatus
  deriving DecidableEq, Repr

/-- 第118条：债权人未受领分配额应提存；自最后分配公告日起满二个月仍不领取的，视为放弃并分配给其他债权人。 -/
@[legal_model] def art118Model : LegalModel (Art118Facts → Art118Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 118, "1"⟩,
      "债权人未受领的破产财产分配额，管理人应当提存。债权人自最后分配公告之日起满二个月仍不领取的，视为放弃受领分配的权利，管理人或者人民法院应当将提存的分配额分配给其他债权人。"⟩)
    "未受领分配额由管理人提存；自最后分配公告之日起经过精确公历二个月仍未领取的，视为放弃受领权并由管理人或法院分配给其他债权人。"
    "二个月委托 `TimePeriod.computePeriodEnd (.months 2)` 精确计算（含月末截断）。"
    (fun f =>
      let due := computePeriodEnd f.finalDistributionAnnouncementDate (.months 2)
        .excludeStartDay .rolloverToNextWorkday f.schedule
      let expired := afterPeriodExcludeStart f.finalDistributionAnnouncementDate
        f.checkDate (.months 2) f.schedule
      { adminMustDeposit := f.creditorUnclaimedDistribution
        twoMonthDeadline := due
        deemedWaivedAndRedistribute := FactStatus.all [
          f.creditorUnclaimedDistribution, expired, f.creditorCollectedShare.not
        ] })
    (externalFacts := ["是否未受领、最后分配公告日、核验日及是否已领取。"])

/-- 第118条全称三轨成立与否定充要定理。 -/
theorem art118_unclaimed_deposit_two_months_iff (f : Art118Facts) :
    (art118Model.expected f).adminMustDeposit = f.creditorUnclaimedDistribution ∧
    (art118Model.expected f).twoMonthDeadline =
      computePeriodEnd f.finalDistributionAnnouncementDate (.months 2)
        .excludeStartDay .rolloverToNextWorkday f.schedule ∧
    ((art118Model.expected f).deemedWaivedAndRedistribute = .established ↔
      f.creditorUnclaimedDistribution = .established ∧
      afterPeriodExcludeStart f.finalDistributionAnnouncementDate f.checkDate (.months 2) f.schedule = .established ∧
      f.creditorCollectedShare = .negated) ∧
    ((art118Model.expected f).deemedWaivedAndRedistribute = .negated ↔
      f.creditorUnclaimedDistribution = .negated ∨
      afterPeriodExcludeStart f.finalDistributionAnnouncementDate f.checkDate (.months 2) f.schedule = .negated ∨
      f.creditorCollectedShare = .established) := by
  simp only [art118Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第118条二个月月末截断精确边界见证：2023-12-31 公告，2024-02-29 满期当日未超，2024-03-01 视为放弃。 -/
theorem art118_two_month_boundaries :
    let base : Art118Facts :=
      { creditorUnclaimedDistribution := .established
        finalDistributionAnnouncementDate := ⟨2023, 12, 31⟩
        checkDate := ⟨2024, 2, 29⟩
        schedule := calendarOnlySchedule
        creditorCollectedShare := .negated }
    (art118Model.expected base).deemedWaivedAndRedistribute = .negated ∧
    (art118Model.expected { base with checkDate := ⟨2024, 3, 1⟩ }).deemedWaivedAndRedistribute = .established := by
  decide

/-- 第119条诉讼仲裁未决债权提存与程序终结日起满二年转分配事实输入。 -/
@[legal_model] structure Art119Facts where
  claimPendingLitigationOrArbitration : FactStatus
  procedureTerminationDate : Ymd
  checkDate : Ymd
  schedule : DaySchedule
  creditorAbleToReceiveDistribution : FactStatus

/-- 第119条三轨输出：管理人应当提存、满精确二年届满日、法院应当将提存分配额转分配给其他债权人。 -/
@[legal_model] structure Art119Result where
  adminMustDeposit : FactStatus
  twoYearDeadline : TimeOutcome Ymd
  courtMustRedistribute : FactStatus
  deriving DecidableEq, Repr

/-- 第119条：诉讼或仲裁未决债权分配额应当提存；自破产程序终结之日起满二年仍不能受领分配的，法院应当分配给其他债权人。 -/
@[legal_model] def art119Model : LegalModel (Art119Facts → Art119Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 119, "1"⟩,
      "破产财产分配时，对于诉讼或者仲裁未决的债权，管理人应当将其分配额提存。自破产程序终结之日起满二年仍不能受领分配的，人民法院应当将提存的分配额分配给其他债权人。"⟩)
    "诉讼或仲裁未决债权于分配时由管理人提存；自破产程序终结之日起经过精确公历二年仍不能受领分配的，法院须将提存额转分配给其他债权人。"
    "二年委托 `TimePeriod.computePeriodEnd (.years 2)` 精确公历计算（杜绝730日近似）。"
    (fun f =>
      let due := computePeriodEnd f.procedureTerminationDate (.years 2)
        .excludeStartDay .rolloverToNextWorkday f.schedule
      let expired := afterPeriodExcludeStart f.procedureTerminationDate
        f.checkDate (.years 2) f.schedule
      { adminMustDeposit := f.claimPendingLitigationOrArbitration
        twoYearDeadline := due
        courtMustRedistribute := FactStatus.all [
          f.claimPendingLitigationOrArbitration, expired, f.creditorAbleToReceiveDistribution.not
        ] })
    (externalFacts := ["是否诉讼仲裁未决债权、破产程序终结日、核验日及是否仍不能受领分配。"])

/-- 第119条全称三轨成立与否定充要定理。 -/
theorem art119_pending_litigation_deposit_two_years_iff (f : Art119Facts) :
    (art119Model.expected f).adminMustDeposit = f.claimPendingLitigationOrArbitration ∧
    (art119Model.expected f).twoYearDeadline =
      computePeriodEnd f.procedureTerminationDate (.years 2)
        .excludeStartDay .rolloverToNextWorkday f.schedule ∧
    ((art119Model.expected f).courtMustRedistribute = .established ↔
      f.claimPendingLitigationOrArbitration = .established ∧
      afterPeriodExcludeStart f.procedureTerminationDate f.checkDate (.years 2) f.schedule = .established ∧
      f.creditorAbleToReceiveDistribution = .negated) ∧
    ((art119Model.expected f).courtMustRedistribute = .negated ↔
      f.claimPendingLitigationOrArbitration = .negated ∨
      afterPeriodExcludeStart f.procedureTerminationDate f.checkDate (.years 2) f.schedule = .negated ∨
      f.creditorAbleToReceiveDistribution = .established) := by
  simp only [art119Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第119条二年闰年精确边界见证：2024-02-29 终结，2026-02-28 满二年未超，2026-03-01 转分配。 -/
theorem art119_two_year_leap_boundaries :
    let base : Art119Facts :=
      { claimPendingLitigationOrArbitration := .established
        procedureTerminationDate := ⟨2024, 2, 29⟩
        checkDate := ⟨2026, 2, 28⟩
        schedule := calendarOnlySchedule
        creditorAbleToReceiveDistribution := .negated }
    (art119Model.expected base).courtMustRedistribute = .negated ∧
    (art119Model.expected { base with checkDate := ⟨2026, 3, 1⟩ }).courtMustRedistribute = .established := by
  decide

/-! ## 第三节 破产程序的终结（第120—124条） -/

/-- 第120条无产可分或最后分配完结提请终结与十五日裁定终结公告事实输入。 -/
@[legal_model] structure Art120Facts where
  noPropertyToDistribute : FactStatus
  finalDistributionCompleted : FactStatus
  adminSubmittedDistributionReport : FactStatus
  terminationRequestDate : Ymd
  courtRulingDate : Ymd
  schedule : DaySchedule
  courtRuledTermination : FactStatus
  courtAnnouncedTermination : FactStatus

/-- 第120条三轨输出：具备管理人提请终结条件、法院15日内裁定合规、终结裁定与公告全流程合规。 -/
@[legal_model] structure Art120Result where
  adminTerminationRequestTriggered : FactStatus
  rulingWithinFifteenDays : FactStatus
  terminationAndAnnouncementComplete : FactStatus
  deriving DecidableEq, Repr

/-- 第120条：无财产可供分配或最后分配完结并提交分配报告后，管理人提请终结；法院自收到请求起15日内裁定是否终结，裁定终结须公告。 -/
@[legal_model] def art120Model : LegalModel (Art120Facts → Art120Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 120, "3"⟩,
      "人民法院应当自收到管理人终结破产程序的请求之日起十五日内作出是否终结破产程序的裁定。裁定终结的，应当予以公告。"⟩)
    "破产人无财产可供分配，或最后分配完结且管理人提交分配报告的，管理人应提请终结破产程序；法院须自收到请求起精确十五日内作出裁定，裁定终结的必须公告。"
    "最后分配路径须附加提交破产财产分配报告要件；15日委托 `TimePeriod.computePeriodEnd` 精确计算。"
    (fun f =>
      let reqTrigger :=
        f.noPropertyToDistribute.or
          (f.finalDistributionCompleted.and f.adminSubmittedDistributionReport)
      let timely := withinPeriodExcludeStart f.terminationRequestDate
        f.courtRulingDate (.days 15) f.schedule
      { adminTerminationRequestTriggered := reqTrigger
        rulingWithinFifteenDays := timely
        terminationAndAnnouncementComplete := FactStatus.all [
          reqTrigger, timely, f.courtRuledTermination, f.courtAnnouncedTermination
        ] })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 120, "1"⟩, "破产人无财产可供分配的，管理人应当请求人民法院裁定终结破产程序。"⟩)
        "第120条第1款无产可分提请终结",
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 120, "2"⟩, "管理人在最后分配完结后，应当及时向人民法院提交破产财产分配报告，并提请人民法院裁定终结破产程序。"⟩)
        "第120条第2款最后分配完结提交报告提请终结"
    ])
    (externalFacts := ["是否无产可分、最后分配完结及报告提交、提请终结日、裁定日及公告情况。"])

/-- 第120条全称三轨成立与否定充要定理。 -/
theorem art120_termination_request_and_fifteen_days_iff (f : Art120Facts) :
    ((art120Model.expected f).adminTerminationRequestTriggered = .established ↔
      f.noPropertyToDistribute = .established ∨
      (f.finalDistributionCompleted = .established ∧
        f.adminSubmittedDistributionReport = .established)) ∧
    ((art120Model.expected f).adminTerminationRequestTriggered = .negated ↔
      f.noPropertyToDistribute = .negated ∧
      (f.finalDistributionCompleted = .negated ∨
        f.adminSubmittedDistributionReport = .negated)) ∧
    (art120Model.expected f).rulingWithinFifteenDays =
      withinPeriodExcludeStart f.terminationRequestDate f.courtRulingDate (.days 15) f.schedule ∧
    ((art120Model.expected f).terminationAndAnnouncementComplete = .established ↔
      (art120Model.expected f).adminTerminationRequestTriggered = .established ∧
      (art120Model.expected f).rulingWithinFifteenDays = .established ∧
      f.courtRuledTermination = .established ∧
      f.courtAnnouncedTermination = .established) ∧
    ((art120Model.expected f).terminationAndAnnouncementComplete = .negated ↔
      (art120Model.expected f).adminTerminationRequestTriggered = .negated ∨
      (art120Model.expected f).rulingWithinFifteenDays = .negated ∨
      f.courtRuledTermination = .negated ∨
      f.courtAnnouncedTermination = .negated) := by
  simp only [art120Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factEst_eq_neg, and_true, or_false, and_self]

/-- 第121条破产程序终结日起十日内办理注销登记事实输入。 -/
@[legal_model] structure Art121Facts where
  terminationDate : Ymd
  deregistrationDate : Ymd
  schedule : DaySchedule
  heldTerminationRulingAtOriginalRegistry : FactStatus

/-- 第121条双轨输出：十日内按期办理、注销登记程序合规。 -/
@[legal_model] structure Art121Result where
  withinTenDays : FactStatus
  deregistrationCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第121条：管理人应当自破产程序终结之日起十日内，持终结裁定向原登记机关办理注销登记。 -/
@[legal_model] def art121Model : LegalModel (Art121Facts → Art121Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 121, "1"⟩, "管理人应当自破产程序终结之日起十日内，持人民法院终结破产程序的裁定，向破产人的原登记机关办理注销登记。"⟩)
    "管理人须自破产程序终结之日起精确十日内，持终结裁定向破产人原登记机关办理注销登记。"
    "十日委托 `TimePeriod.computePeriodEnd (.days 10)` 精确计算。"
    (fun f =>
      let timely := withinPeriodExcludeStart f.terminationDate f.deregistrationDate (.days 10) f.schedule
      { withinTenDays := timely
        deregistrationCompliant := timely.and f.heldTerminationRulingAtOriginalRegistry })
    (externalFacts := ["破产程序终结日、注销登记日及是否持裁定向原登记机关办理。"])

/-- 第121条全称双轨成立与否定充要定理。 -/
theorem art121_deregistration_ten_days_iff (f : Art121Facts) :
    (art121Model.expected f).withinTenDays =
      withinPeriodExcludeStart f.terminationDate f.deregistrationDate (.days 10) f.schedule ∧
    ((art121Model.expected f).deregistrationCompliant = .established ↔
      (art121Model.expected f).withinTenDays = .established ∧
      f.heldTerminationRulingAtOriginalRegistry = .established) ∧
    ((art121Model.expected f).deregistrationCompliant = .negated ↔
      (art121Model.expected f).withinTenDays = .negated ∨
      f.heldTerminationRulingAtOriginalRegistry = .negated) := by
  simp only [art121Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, and_self]

/-- 第121条十日注销登记精确边界见证。 -/
theorem art121_ten_day_deregistration_boundaries :
    let mk := fun d => art121Model.expected
      { terminationDate := ⟨2024, 9, 1⟩
        deregistrationDate := d
        schedule := calendarOnlySchedule
        heldTerminationRulingAtOriginalRegistry := .established }
    (mk ⟨2024, 9, 11⟩).deregistrationCompliant = .established ∧
    (mk ⟨2024, 9, 12⟩).deregistrationCompliant = .negated := by
  decide

/-- 第122条管理人终止执行职务（注销完毕次日）与未决诉讼仲裁例外事实输入。 -/
@[legal_model] structure Art122Facts where
  deregistrationCompletedDate : Ymd
  checkDate : Ymd
  hasPendingLitigationOrArbitration : FactStatus

/-- 第122条双轨输出：是否已至注销登记完毕次日或之后、管理人执行职务是否终止。 -/
@[legal_model] structure Art122Result where
  onOrAfterNextDay : FactStatus
  adminDutyTerminated : FactStatus
  deriving DecidableEq, Repr

/-- 第122条：管理人于办理注销登记完毕的次日终止执行职务；但是，存在诉讼或者仲裁未决情况的除外。 -/
@[legal_model] def art122Model : LegalModel (Art122Facts → Art122Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 122, "1"⟩, "管理人于办理注销登记完毕的次日终止执行职务。但是，存在诉讼或者仲裁未决情况的除外。"⟩)
    "管理人执行职务于注销登记完毕之严格次日（`deregistrationCompletedDate.toOrdinal < checkDate.toOrdinal`）终止，但存在未决诉讼或仲裁时阻断终止。"
    "精确比较公历序数：注销当日尚未终止，次日起终止（无未决诉讼仲裁时）。"
    (fun f =>
      let nextDay := optBoolToFact (ymdLt? f.deregistrationCompletedDate f.checkDate)
      { onOrAfterNextDay := nextDay
        adminDutyTerminated := nextDay.and f.hasPendingLitigationOrArbitration.not })
    (externalFacts := ["注销登记完毕日、核验日及是否存在诉讼或仲裁未决情况。"])

/-- 第122条全称双轨成立与否定充要定理。 -/
theorem art122_admin_duty_termination_next_day_iff (f : Art122Facts) :
    (art122Model.expected f).onOrAfterNextDay =
      optBoolToFact (ymdLt? f.deregistrationCompletedDate f.checkDate) ∧
    ((art122Model.expected f).adminDutyTerminated = .established ↔
      (art122Model.expected f).onOrAfterNextDay = .established ∧
      f.hasPendingLitigationOrArbitration = .negated) ∧
    ((art122Model.expected f).adminDutyTerminated = .negated ↔
      (art122Model.expected f).onOrAfterNextDay = .negated ∨
      f.hasPendingLitigationOrArbitration = .established) := by
  simp only [art122Model, LegalModel.literal, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factNot_eq_established_iff, factNot_eq_negated_iff, and_self]

/-- 第122条注销当日未终止、次日终止及未决诉讼阻断边界见证。 -/
theorem art122_next_day_and_pending_litigation_boundaries :
    let base : Art122Facts :=
      { deregistrationCompletedDate := ⟨2024, 9, 30⟩
        checkDate := ⟨2024, 9, 30⟩
        hasPendingLitigationOrArbitration := .negated }
    (art122Model.expected base).adminDutyTerminated = .negated ∧
    (art122Model.expected { base with checkDate := ⟨2024, 10, 1⟩ }).adminDutyTerminated = .established ∧
    (art122Model.expected { base with
        checkDate := ⟨2024, 10, 1⟩
        hasPendingLitigationOrArbitration := .established }).adminDutyTerminated = .negated := by
  decide

/-- 第123条终结后二年内追加分配与不足支付分配费用上交国库事实输入（精确公历二年 + 整数分）。 -/
@[legal_model] structure Art123Facts where
  terminatedUnderArt43Para4OrArt120 : FactStatus
  terminationDate : Ymd
  requestDate : Ymd
  schedule : DaySchedule
  discoveredRecoverableUnderArts31To33Or36 : FactStatus
  discoveredOtherDistributableProperty : FactStatus
  recoveredPropertyFen : Nat
  distributionCostFen : Nat

/-- 第123条三轨输出：落入终结日起二年窗口、依字面口径不追加转上交国库、债权人可请求追加分配。 -/
@[legal_model] structure Art123Result where
  withinTwoYears : FactStatus
  handOverToTreasuryLiteral : FactStatus
  additionalDistributionEligibleLiteral : FactStatus
  deriving DecidableEq, Repr

/-- 第123条：依第43条第4款或第120条终结起二年内发现应追回或其他应供分配财产可请求追加分配；不足以支付分配费用的不再追加，由法院上交国库。 -/
@[legal_model] def art123Model : LegalModel (Art123Facts → Art123Result) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 123, "1"⟩,
      "自破产程序依照本法第四十三条第四款或者第一百二十条的规定终结之日起二年内，有下列情形之一的，债权人可以请求人民法院按照破产财产分配方案进行追加分配：\n\n（一）发现有依照本法第三十一条、第三十二条、第三十三条、第三十六条规定应当追回的财产的；\n\n（二）发现破产人有应当供分配的其他财产的。"⟩)
    "依第43条第4款或第120条终结破产程序起精确二年内，发现应追回财产或破产人其他应供分配财产的，财产额足以支付分配费用时可请求追加分配，不足以支付分配费用时不再追加而上交国库。"
    "主模型按字面严格小于（`recoveredPropertyFen < distributionCostFen`）区分不足与足够；对于恰好相等（零净余额）边界，于下方并列 `.unverified` 双候选读法供法学复核。"
    (fun f =>
      let in2y := withinPeriodExcludeStart f.terminationDate f.requestDate (.years 2) f.schedule
      let discovered :=
        f.discoveredRecoverableUnderArts31To33Or36.or f.discoveredOtherDistributableProperty
      let trigger := FactStatus.all [f.terminatedUnderArt43Para4OrArt120, in2y, discovered]
      let insufficient := FactStatus.ofBool (decide (f.recoveredPropertyFen < f.distributionCostFen))
      { withinTwoYears := in2y
        handOverToTreasuryLiteral := trigger.and insufficient
        additionalDistributionEligibleLiteral := trigger.and insufficient.not })
    (supporting := [
      .related (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 123, "2"⟩,
        "有前款规定情形，但财产数量不足以支付分配费用的，不再进行追加分配，由人民法院将其上交国库。"⟩)
        "第123条第2款不足支付分配费用上交国库"
    ])
    (externalFacts := ["终结依据、终结日与请求日、发现两类财产事实、发现财产额（分）及分配费用（分）。"])

/-- 第123条全称三轨成立与否定充要定理。 -/
theorem art123_additional_distribution_iff (f : Art123Facts) :
    (art123Model.expected f).withinTwoYears =
      withinPeriodExcludeStart f.terminationDate f.requestDate (.years 2) f.schedule ∧
    ((art123Model.expected f).handOverToTreasuryLiteral = .established ↔
      f.terminatedUnderArt43Para4OrArt120 = .established ∧
      (art123Model.expected f).withinTwoYears = .established ∧
      (f.discoveredRecoverableUnderArts31To33Or36 = .established ∨
        f.discoveredOtherDistributableProperty = .established) ∧
      f.recoveredPropertyFen < f.distributionCostFen) ∧
    ((art123Model.expected f).handOverToTreasuryLiteral = .negated ↔
      f.terminatedUnderArt43Para4OrArt120 = .negated ∨
      (art123Model.expected f).withinTwoYears = .negated ∨
      (f.discoveredRecoverableUnderArts31To33Or36 = .negated ∧
        f.discoveredOtherDistributableProperty = .negated) ∨
      f.distributionCostFen ≤ f.recoveredPropertyFen) ∧
    ((art123Model.expected f).additionalDistributionEligibleLiteral = .established ↔
      f.terminatedUnderArt43Para4OrArt120 = .established ∧
      (art123Model.expected f).withinTwoYears = .established ∧
      (f.discoveredRecoverableUnderArts31To33Or36 = .established ∨
        f.discoveredOtherDistributableProperty = .established) ∧
      f.distributionCostFen ≤ f.recoveredPropertyFen) ∧
    ((art123Model.expected f).additionalDistributionEligibleLiteral = .negated ↔
      f.terminatedUnderArt43Para4OrArt120 = .negated ∨
      (art123Model.expected f).withinTwoYears = .negated ∨
      (f.discoveredRecoverableUnderArts31To33Or36 = .negated ∧
        f.discoveredOtherDistributableProperty = .negated) ∨
      f.recoveredPropertyFen < f.distributionCostFen) := by
  have hltE : FactStatus.ofBool (decide (f.recoveredPropertyFen < f.distributionCostFen)) = .established ↔
      f.recoveredPropertyFen < f.distributionCostFen := by
    by_cases h : f.recoveredPropertyFen < f.distributionCostFen <;> simp [FactStatus.ofBool, h]
  have hltN : FactStatus.ofBool (decide (f.recoveredPropertyFen < f.distributionCostFen)) = .negated ↔
      f.distributionCostFen ≤ f.recoveredPropertyFen := by
    by_cases h : f.recoveredPropertyFen < f.distributionCostFen <;>
      simp [FactStatus.ofBool, h] <;> omega
  simp only [art123Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factOr_eq_established_iff, factOr_eq_negated_iff,
    factNot_eq_established_iff, factNot_eq_negated_iff, factEst_eq_neg,
    and_true, or_false, and_assoc, or_assoc, hltE, hltN, and_self]

/-! ### 第123条第2款“不足以支付分配费用”恰好相等零净余额边界非重言分歧（`.unverified` 双候选读法） -/

/-- 第123条第2款财产数额与分配费用核验情形（精确整数分）。 -/
@[legal_model] structure Art123CostThresholdCase where
  recoveredPropertyFen : Nat
  distributionCostFen : Nat
  deriving DecidableEq, Repr

/-- 第123条第2款有效适用域：分配费用为正数（`0 < distributionCostFen`）。 -/
@[legal_auxiliary "第123条第2款候选读法的正分配费用适用域"]
def art123PositiveCostDomain (c : Art123CostThresholdCase) : Prop :=
  0 < c.distributionCostFen

/-- 第123条第2款候选读法 A 绑定规则（字面严格小于）：仅 `recoveredPropertyFen < distributionCostFen` 触发上交国库。 -/
@[legal_model] def art123StrictLessRule : LegalModel (Art123CostThresholdCase → Prop) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 123, "2"⟩,
      "有前款规定情形，但财产数量不足以支付分配费用的，不再进行追加分配，由人民法院将其上交国库。"⟩)
    "字面读法（待复核）：仅当发现财产数额严格小于分配费用时不再追加分配并上交国库，恰相等不属不足。"
    "待法学复核的字面候选读法。"
    (fun c => c.recoveredPropertyFen < c.distributionCostFen)

/-- 第123条第2款候选读法 B 绑定规则（目的无正余额）：`recoveredPropertyFen ≤ distributionCostFen` 即无可供债权人受偿的正余额，上交国库。 -/
@[legal_model] def art123NoPositiveSurplusRule : LegalModel (Art123CostThresholdCase → Prop) :=
  LegalModel.literal
    art123StrictLessRule.reading.source
    "目的读法（待复核）：发现财产数额不超过分配费用（净可分配余额为零分）时不再启动无益追加分配并上交国库。"
    "待法学复核的目的候选读法，与字面读法并列对照。"
    (fun c => c.recoveredPropertyFen ≤ c.distributionCostFen)
    (methods := [.purposive])

/-- 第123条第2款候选读法 A（字面严格小于，`.unverified`）：绑定 `art123StrictLessRule`。 -/
@[legal_model] def art123CandidateStrictLess : Candidate Art123CostThresholdCase :=
  { id := "ebl_art123_para2_strict_less_literal"
    provisionId := "cn_03_020:art123_para2"
    methods := [.literal]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国企业破产法第123条第2款“财产数量不足以支付分配费用的”"
        effectiveDate := some 20070601
        scopeNote := "字面口径：财产额严格小于分配费用时触发上交国库，恰相等不属不足（待法学复核）" }
    status := .unverified
    applies := art123PositiveCostDomain
    holds := art123StrictLessRule.expected }

/-- 第123条第2款候选读法 A 的法源模型绑定。 -/
@[legal_model] def art123CandidateStrictLessBinding :
    LegalModel (Candidate Art123CostThresholdCase) :=
  ⟨art123StrictLessRule.reading, art123CandidateStrictLess⟩

/-- 第123条第2款候选读法 B（目的无正余额，`.unverified`）：绑定 `art123NoPositiveSurplusRule`。 -/
@[legal_model] def art123CandidateNoPositiveSurplus : Candidate Art123CostThresholdCase :=
  { id := "ebl_art123_para2_no_positive_surplus_purposive"
    provisionId := "cn_03_020:art123_para2"
    methods := [.purposive]
    basis :=
      { kind := .statutoryText
        sourceTitle := "中华人民共和国企业破产法第123条第2款与追加分配债权人受偿目的"
        effectiveDate := some 20070601
        scopeNote := "目的口径：财产额等于分配费用时债权人净得为零，亦不再启动无益追加分配（待法学复核）" }
    status := .unverified
    applies := art123PositiveCostDomain
    holds := art123NoPositiveSurplusRule.expected }

/-- 第123条第2款候选读法 B 的法源模型绑定。 -/
@[legal_model] def art123CandidateNoPositiveSurplusBinding :
    LegalModel (Candidate Art123CostThresholdCase) :=
  ⟨art123NoPositiveSurplusRule.reading, art123CandidateNoPositiveSurplus⟩

/-- 第123条第2款两项 `.unverified` 候选读法的全称精确分歧域定理：当且仅当发现财产额与分配费用恰相等（净余额为零分）时二者分歧。 -/
theorem art123_cost_threshold_disagreement_domain_iff (c : Art123CostThresholdCase) :
    ((art123CandidateNoPositiveSurplus.holds c ∧ ¬ art123CandidateStrictLess.holds c) ∨
     (art123CandidateStrictLess.holds c ∧ ¬ art123CandidateNoPositiveSurplus.holds c)) ↔
      c.recoveredPropertyFen = c.distributionCostFen := by
  simp only [art123CandidateStrictLess, art123CandidateNoPositiveSurplus,
    art123StrictLessRule, art123NoPositiveSurplusRule, LegalModel.literal]
  omega

/-- 第123条第2款一分钱三点非重言见证（分配费用5000元 = 500000分）：499999分双上交、500000分分歧、500001分双追加，且构成 `DisagreeOn`。 -/
theorem art123_cost_threshold_non_tautological_witness :
    let cLess : Art123CostThresholdCase := ⟨499999, 500000⟩
    let cEq : Art123CostThresholdCase := ⟨500000, 500000⟩
    let cMore : Art123CostThresholdCase := ⟨500001, 500000⟩
    (art123CandidateStrictLess.holds cLess ∧ art123CandidateNoPositiveSurplus.holds cLess) ∧
    (art123CandidateNoPositiveSurplus.holds cEq ∧ ¬ art123CandidateStrictLess.holds cEq) ∧
    (¬ art123CandidateStrictLess.holds cMore ∧ ¬ art123CandidateNoPositiveSurplus.holds cMore) ∧
    DisagreeOn art123PositiveCostDomain art123CandidateStrictLess.holds art123CandidateNoPositiveSurplus.holds := by
  refine ⟨?_, ?_, ?_, ⟨⟨500000, 500000⟩, ?_, Or.inr ?_⟩⟩
  · simp only [art123CandidateStrictLess, art123CandidateNoPositiveSurplus,
      art123StrictLessRule, art123NoPositiveSurplusRule, LegalModel.literal]; decide
  · simp only [art123CandidateStrictLess, art123CandidateNoPositiveSurplus,
      art123StrictLessRule, art123NoPositiveSurplusRule, LegalModel.literal]; decide
  · simp only [art123CandidateStrictLess, art123CandidateNoPositiveSurplus,
      art123StrictLessRule, art123NoPositiveSurplusRule, LegalModel.literal]; decide
  · simp only [art123PositiveCostDomain]; decide
  · simp only [art123CandidateStrictLess, art123CandidateNoPositiveSurplus,
      art123StrictLessRule, art123NoPositiveSurplusRule, LegalModel.literal]; decide

/-- 第124条破产程序终结后保证人及连带债务人对未受清偿债权继续担责事实输入。 -/
@[legal_model] structure Art124Facts where
  bankruptcyProcedureTerminated : FactStatus
  isGuarantorOrJointDebtor : FactStatus
  unpaidClaimRemainsAfterLiquidation : FactStatus

/-- 第124条：破产程序终结后，保证人和其他连带债务人对债权人依破产清算程序未受清偿的债权继续承担清偿责任。 -/
@[legal_model] def art124Model : LegalModel (Art124Facts → FactStatus) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_020", "2007-06-01", .ordinary 124, "1"⟩,
      "破产人的保证人和其他连带债务人，在破产程序终结后，对债权人依照破产清算程序未受清偿的债权，依法继续承担清偿责任。"⟩)
    "破产清算程序终结后，保证人和其他连带债务人对债权人未受清偿之余债依法继续承担清偿责任，不随破产人注销而免责。"
    "清偿范围以破产清算程序未受清偿部分为限。"
    (fun f => FactStatus.all [
      f.bankruptcyProcedureTerminated,
      f.isGuarantorOrJointDebtor,
      f.unpaidClaimRemainsAfterLiquidation
    ])
    (externalFacts := ["破产程序是否终结、主体是否保证人或连带债务人、是否存在破产清算未受清偿余债。"])

/-- 第124条全称成立与否定充要定理。 -/
theorem art124_guarantor_continued_liability_iff (f : Art124Facts) :
    (art124Model.expected f = .established ↔
      f.bankruptcyProcedureTerminated = .established ∧
      f.isGuarantorOrJointDebtor = .established ∧
      f.unpaidClaimRemainsAfterLiquidation = .established) ∧
    (art124Model.expected f = .negated ↔
      f.bankruptcyProcedureTerminated = .negated ∨
      f.isGuarantorOrJointDebtor = .negated ∨
      f.unpaidClaimRemainsAfterLiquidation = .negated) := by
  simp only [art124Model, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    factAnd_eq_negated_iff, factEst_eq_neg, and_true, or_false, and_self]

end CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.LiquidationAndTermination
