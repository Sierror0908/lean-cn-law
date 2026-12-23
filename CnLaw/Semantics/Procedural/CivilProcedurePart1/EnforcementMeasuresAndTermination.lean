import CnLaw.Semantics.Procedural.CivilProcedurePart1.Common

/-!
# 《中华人民共和国民事诉讼法》（2023 年修正）第二十一章与第二十二章（执行措施、执行中止和终结）语义模型

本模块覆盖《中华人民共和国民事诉讼法》（`cn_09_003`，2023-09-01 修正，2024-01-01 施行）第三编第二十一章与
第二十二章中目标未认领的全部 15 条条款（第 254–263、265–269 条；严格排除开放社区 PR 所涉第 253 条与第 264 条）：
- **第二十一章（执行措施，第 254–263、265–266 条）**：扣留提取收入及精确整数“分”生活必需费用保留底线、
  查封扣押冻结拍卖变卖与生活必需品保留、查封扣押到场通知/清单与拒不到场不影响执行、指定保管与过错担责、
  逾期拍卖/变卖与国家禁贸物品按国家规定价格收购、院长签发搜查令、指定财物票证交付与案外公民拒交强执、
  院长签发强制迁出公告与拒收搬出财物担责、证照转移协助、指定行为代履行与费用承担、继续履行与随时恢复执行、
  以及限制出境/征信记录/媒体公布失信措施；
- **第二十二章（执行中止和终结，第 267–269 条）**：五项应当裁定中止执行及情形消失恢复执行、六项裁定终结执行、
  以及中止与终结执行裁定送达即刻生效。
-/

namespace CnLaw.Semantics.Procedural.CivilProcedurePart2.EnforcementMeasuresAndTermination

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart2

/-! ## 第 254 条：扣留、提取收入与精确整数“分”生活必需费用保留底线 -/

/-- 第 254 条：扣留提取收入输入（金额统一采用精确整数“分”）。 -/
@[legal_model] structure Art254Facts where
  failedToPerformPerNotice : FactStatus
  debtorIncomeFen : Option Nat
  necessaryLivingExpensesFen : Nat
  requestedWithholdFen : Option Nat
  rulingIssued : FactStatus
  assistanceNoticeIssued : FactStatus
  deriving DecidableEq, Repr

/-- 第 254 条输出：生活必需费用保留合规、扣留提取程序合规及协助单位必须办理。 -/
@[legal_model] structure Art254Outcome where
  livingExpenseRetentionCompliant : FactStatus
  withholdingLawful : FactStatus
  assistingUnitMustComply : FactStatus
  deriving DecidableEq, Repr

/-- 检验拟扣留金额与生活必需费用之和是否不超过被执行人总收入（精确整数分，缺值保持未决）。 -/
@[legal_auxiliary "第254条精确整数分生活必需费用保留判定，任一金额未知保持 undetermined"]
def art254RetentionCheck (incomeFen reqFen : Option Nat) (livingFen : Nat) : FactStatus :=
  match incomeFen, reqFen with
  | some inc, some req => FactStatus.ofBool (decide (req + livingFen ≤ inc))
  | _, _ => .undetermined

@[legal_model] def art254IncomeWithholding : LegalModel (Art254Facts → Art254Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 254) "1-2"
      "被执行人未按执行通知履行法律文书确定的义务，人民法院有权扣留、提取被执行人应当履行义务部分的收入。但应当保留被执行人及其所扶养家属的生活必需费用。\n人民法院扣留、提取收入时，应当作出裁定，并发出协助执行通知书，被执行人所在单位、银行、信用合作社和其他有储蓄业务的单位必须办理。")
    "扣留提取被执行人收入须以未按执行通知履行为前提，精确保留被执行人及其所扶养家属生活必需费用（拟扣金额+生活必需费≤总收入），并作出裁定和发出协助执行通知书，协助单位必须办理。"
    "金额统一采用整数“分”精确计算，超扣1分即违反生活必需费用保留红线。"
    (fun f =>
      let retOk := art254RetentionCheck f.debtorIncomeFen f.requestedWithholdFen f.necessaryLivingExpensesFen
      let lawful := FactStatus.all [f.failedToPerformPerNotice, retOk, f.rulingIssued, f.assistanceNoticeIssued]
      let unitDuty := f.rulingIssued.and f.assistanceNoticeIssued
      ⟨retOk, lawful, unitDuty⟩)
    (externalFacts := ["被执行人是否未按执行通知履行", "被执行人收入、生活必需费与拟扣金额（整数分）", "法院是否作出裁定并发出协助执行通知书"])

theorem art254_full_tristate_spec (f : Art254Facts) :
    ((art254IncomeWithholding.expected f).livingExpenseRetentionCompliant = .established ↔
      ∃ inc req, f.debtorIncomeFen = some inc ∧ f.requestedWithholdFen = some req ∧
        req + f.necessaryLivingExpensesFen ≤ inc) ∧
    ((art254IncomeWithholding.expected f).livingExpenseRetentionCompliant = .negated ↔
      ∃ inc req, f.debtorIncomeFen = some inc ∧ f.requestedWithholdFen = some req ∧
        inc < req + f.necessaryLivingExpensesFen) ∧
    ((art254IncomeWithholding.expected f).withholdingLawful = .established ↔
      f.failedToPerformPerNotice = .established ∧
      (art254IncomeWithholding.expected f).livingExpenseRetentionCompliant = .established ∧
      f.rulingIssued = .established ∧ f.assistanceNoticeIssued = .established) ∧
    ((art254IncomeWithholding.expected f).withholdingLawful = .negated ↔
      f.failedToPerformPerNotice = .negated ∨
      (art254IncomeWithholding.expected f).livingExpenseRetentionCompliant = .negated ∨
      f.rulingIssued = .negated ∨ f.assistanceNoticeIssued = .negated) ∧
    ((art254IncomeWithholding.expected f).assistingUnitMustComply = .established ↔
      f.rulingIssued = .established ∧ f.assistanceNoticeIssued = .established) ∧
    ((art254IncomeWithholding.expected f).assistingUnitMustComply = .negated ↔
      f.rulingIssued = .negated ∨ f.assistanceNoticeIssued = .negated) := by
  cases hi : f.debtorIncomeFen <;> cases hr : f.requestedWithholdFen <;>
    simp [art254IncomeWithholding, LegalModel.literal, art254RetentionCheck, hi, hr,
      fs_ofBool_eq_established_iff, fs_ofBool_eq_negated_iff,
      FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
      FactStatus.and_eq_established_iff, fs_and_eq_negated_iff, Nat.not_le]

/-- 第 254 条整数分精确边界见证：收入 500000 分、生活必需费 200000 分，扣留 300000 分合法，超扣 1 分即 300001 分违法。 -/
theorem art254_one_fen_living_expense_boundary :
    (art254IncomeWithholding.expected
      ⟨.established, some 500000, 200000, some 300000, .established, .established⟩).withholdingLawful = .established ∧
    (art254IncomeWithholding.expected
      ⟨.established, some 500000, 200000, some 300001, .established, .established⟩).withholdingLawful = .negated := by
  decide

/-! ## 第 255 条：查封、扣押、冻结、拍卖、变卖财产与生活必需品保留 -/

/-- 第 255 条：财产查扣冻拍变输入。 -/
@[legal_model] structure Art255Facts where
  failedToPerformPerNotice : FactStatus
  limitedToObligationPortion : FactStatus
  necessaryLivingItemsRetained : FactStatus
  rulingIssued : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art255PropertyMeasures : LegalModel (Art255Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 255) "1-2"
      "被执行人未按执行通知履行法律文书确定的义务，人民法院有权查封、扣押、冻结、拍卖、变卖被执行人应当履行义务部分的财产。但应当保留被执行人及其所扶养家属的生活必需品。\n采取前款措施，人民法院应当作出裁定。")
    "采取查封、扣押、冻结、拍卖、变卖措施须满足未按执行通知履行、限于应当履行义务部分、保留生活必需品且作出裁定四项要件。"
    "严禁超标的查封及剥夺被执行人及其所扶养家属生活必需品。"
    (fun f => FactStatus.all [f.failedToPerformPerNotice, f.limitedToObligationPortion,
      f.necessaryLivingItemsRetained, f.rulingIssued])
    (externalFacts := ["是否未按通知履行", "是否限于应履行义务部分", "是否保留生活必需品", "法院是否作出裁定"])

theorem art255_full_tristate_spec (f : Art255Facts) :
    (art255PropertyMeasures.expected f = .established ↔
      f.failedToPerformPerNotice = .established ∧ f.limitedToObligationPortion = .established ∧
      f.necessaryLivingItemsRetained = .established ∧ f.rulingIssued = .established) ∧
    (art255PropertyMeasures.expected f = .negated ↔
      f.failedToPerformPerNotice = .negated ∨ f.limitedToObligationPortion = .negated ∨
      f.necessaryLivingItemsRetained = .negated ∨ f.rulingIssued = .negated) := by
  simp [art255PropertyMeasures, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 256 条：查封、扣押到场通知、见证参与及造具清单 -/

/-- 第 256 条：查封扣押现场程序输入。 -/
@[legal_model] structure Art256Facts where
  debtorIsCitizen : FactStatus
  citizenOrAdultFamilyNotified : FactStatus
  employerOrGrassrootsOrgParticipated : FactStatus
  legalRepOrPrincipalNotified : FactStatus
  inventoryPreparedSignedAndDelivered : FactStatus
  deriving DecidableEq, Repr

/-- 第 256 条输出：通知与参与程序合规、拒不到场不影响执行、清单合规及总合规。 -/
@[legal_model] structure Art256Outcome where
  attendanceNoticeCompliant : FactStatus
  enforcementUnaffectedByRefusalToAttend : FactStatus
  inventoryCompliant : FactStatus
  procedureFullyCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art256SealingSeizureProcedure : LegalModel (Art256Facts → Art256Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 256) "1-2"
      "人民法院查封、扣押财产时，被执行人是公民的，应当通知被执行人或者他的成年家属到场；被执行人是法人或者其他组织的，应当通知其法定代表人或者主要负责人到场。拒不到场的，不影响执行。被执行人是公民的，其工作单位或者财产所在地的基层组织应当派人参加。\n对被查封、扣押的财产，执行员必须造具清单，由在场人签名或者盖章后，交被执行人一份。被执行人是公民的，也可以交他的成年家属一份。")
    "查封扣押公民财产须通知本人或成年家属到场并由工作单位或基层组织派员参加，查封扣押法人/组织财产须通知法定代表人或主要负责人到场；拒不到场不影响执行；必须造具清单由在场人签章并交被执行人（或成年家属）一份。"
    "区隔自然人与法人/其他组织两类不同通知与见证义务。"
    (fun f =>
      let noticeOk :=
        (f.debtorIsCitizen.and (f.citizenOrAdultFamilyNotified.and f.employerOrGrassrootsOrgParticipated)).or
          (f.debtorIsCitizen.not.and f.legalRepOrPrincipalNotified)
      ⟨noticeOk, .established, f.inventoryPreparedSignedAndDelivered,
       noticeOk.and f.inventoryPreparedSignedAndDelivered⟩)
    (externalFacts := ["被执行人是公民还是法人/其他组织", "相应通知与单位/基层组织派人参与是否履行", "是否造具清单由在场人签章并交付一份"])

theorem art256_full_tristate_spec (f : Art256Facts) :
    ((art256SealingSeizureProcedure.expected f).attendanceNoticeCompliant = .established ↔
      (f.debtorIsCitizen = .established ∧ f.citizenOrAdultFamilyNotified = .established ∧
        f.employerOrGrassrootsOrgParticipated = .established) ∨
      (f.debtorIsCitizen = .negated ∧ f.legalRepOrPrincipalNotified = .established)) ∧
    ((art256SealingSeizureProcedure.expected f).attendanceNoticeCompliant = .negated ↔
      (f.debtorIsCitizen = .negated ∨ f.citizenOrAdultFamilyNotified = .negated ∨
        f.employerOrGrassrootsOrgParticipated = .negated) ∧
      (f.debtorIsCitizen = .established ∨ f.legalRepOrPrincipalNotified = .negated)) ∧
    ((art256SealingSeizureProcedure.expected f).enforcementUnaffectedByRefusalToAttend = .established) ∧
    ((art256SealingSeizureProcedure.expected f).inventoryCompliant = .established ↔
      f.inventoryPreparedSignedAndDelivered = .established) ∧
    ((art256SealingSeizureProcedure.expected f).inventoryCompliant = .negated ↔
      f.inventoryPreparedSignedAndDelivered = .negated) ∧
    ((art256SealingSeizureProcedure.expected f).procedureFullyCompliant =
      (art256SealingSeizureProcedure.expected f).attendanceNoticeCompliant.and
        f.inventoryPreparedSignedAndDelivered) := by
  simp [art256SealingSeizureProcedure, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 257 条：查封财产指定被执行人保管及过错损失承担 -/

/-- 第 257 条：查封财产保管与过错担责输入。 -/
@[legal_model] structure Art257Facts where
  propertySealed : FactStatus
  debtorDesignatedAsCustodian : FactStatus
  lossCausedByDebtorFault : FactStatus
  deriving DecidableEq, Repr

/-- 第 257 条输出：可指定被执行人保管与由被执行人承担过错损失。 -/
@[legal_model] structure Art257Outcome where
  designateDebtorCustodianPermitted : FactStatus
  debtorBearsLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art257SealedPropertyCustody : LegalModel (Art257Facts → Art257Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 257) "1"
      "被查封的财产，执行员可以指定被执行人负责保管。因被执行人的过错造成的损失，由被执行人承担。")
    "执行员可指定被执行人保管被查封财产；因被执行人过错造成保管财产损失的，由被执行人承担责任。"
    "不可抗力等非归责于被执行人过错造成的损失，不依本条由被执行人承担。"
    (fun f =>
      ⟨f.propertySealed, FactStatus.all [f.propertySealed, f.debtorDesignatedAsCustodian, f.lossCausedByDebtorFault]⟩)
    (externalFacts := ["财产是否已被查封", "执行员是否指定被执行人负责保管", "损失是否因被执行人过错造成"])

theorem art257_full_tristate_spec (f : Art257Facts) :
    ((art257SealedPropertyCustody.expected f).designateDebtorCustodianPermitted = .established ↔
      f.propertySealed = .established) ∧
    ((art257SealedPropertyCustody.expected f).designateDebtorCustodianPermitted = .negated ↔
      f.propertySealed = .negated) ∧
    ((art257SealedPropertyCustody.expected f).debtorBearsLoss = .established ↔
      f.propertySealed = .established ∧ f.debtorDesignatedAsCustodian = .established ∧
      f.lossCausedByDebtorFault = .established) ∧
    ((art257SealedPropertyCustody.expected f).debtorBearsLoss = .negated ↔
      f.propertySealed = .negated ∨ f.debtorDesignatedAsCustodian = .negated ∨
      f.lossCausedByDebtorFault = .negated) := by
  simp [art257SealedPropertyCustody, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 258 条：逾期不履行拍卖、变卖与国家禁止自由买卖物品收购 -/

/-- 第 258 条：查封扣押财产变价处置输入。 -/
@[legal_model] structure Art258Facts where
  overdueAfterDesignatedPeriod : FactStatus
  stateProhibitedFreeTradeItem : FactStatus
  unsuitableForAuction : FactStatus
  bothPartiesAgreedNoAuction : FactStatus
  deriving DecidableEq, Repr

/-- 第 258 条输出：国家规定价格收购、应当拍卖、可以变卖三种互斥/分流变价路径。 -/
@[legal_model] structure Art258Outcome where
  stateAcquisitionAtRegulatedPrice : FactStatus
  saleWithoutAuctionPermitted : FactStatus
  mandatoryAuctionRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art258AuctionSaleAndStateAcquisition : LegalModel (Art258Facts → Art258Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 258) "1"
      "财产被查封、扣押后，执行员应当责令被执行人在指定期间履行法律文书确定的义务。被执行人逾期不履行的，人民法院应当拍卖被查封、扣押的财产；不适于拍卖或者当事人双方同意不进行拍卖的，人民法院可以委托有关单位变卖或者自行变卖。国家禁止自由买卖的物品，交有关单位按照国家规定的价格收购。")
    "被执行人逾期不履行的变价分流：国家禁止自由买卖物品交有关单位按国家规定价格收购；其他物品不适于拍卖或双方同意不拍卖的可变卖；其余一律应当拍卖。"
    "确保国家禁贸物品绝不进入普通拍卖或市场变卖路径。"
    (fun f =>
      let stateAcq := f.overdueAfterDesignatedPeriod.and f.stateProhibitedFreeTradeItem
      let nonProhib := f.overdueAfterDesignatedPeriod.and f.stateProhibitedFreeTradeItem.not
      let canSell := nonProhib.and (f.unsuitableForAuction.or f.bothPartiesAgreedNoAuction)
      let mustAuc := nonProhib.and (f.unsuitableForAuction.or f.bothPartiesAgreedNoAuction).not
      ⟨stateAcq, canSell, mustAuc⟩)
    (externalFacts := ["被执行人是否逾期未履行", "标的是否属国家禁止自由买卖物品", "是否不适于拍卖或双方同意不拍卖"])

theorem art258_full_tristate_spec (f : Art258Facts) :
    ((art258AuctionSaleAndStateAcquisition.expected f).stateAcquisitionAtRegulatedPrice = .established ↔
      f.overdueAfterDesignatedPeriod = .established ∧ f.stateProhibitedFreeTradeItem = .established) ∧
    ((art258AuctionSaleAndStateAcquisition.expected f).stateAcquisitionAtRegulatedPrice = .negated ↔
      f.overdueAfterDesignatedPeriod = .negated ∨ f.stateProhibitedFreeTradeItem = .negated) ∧
    ((art258AuctionSaleAndStateAcquisition.expected f).saleWithoutAuctionPermitted = .established ↔
      (f.overdueAfterDesignatedPeriod = .established ∧ f.stateProhibitedFreeTradeItem = .negated) ∧
      (f.unsuitableForAuction = .established ∨ f.bothPartiesAgreedNoAuction = .established)) ∧
    ((art258AuctionSaleAndStateAcquisition.expected f).saleWithoutAuctionPermitted = .negated ↔
      (f.overdueAfterDesignatedPeriod = .negated ∨ f.stateProhibitedFreeTradeItem = .established) ∨
      (f.unsuitableForAuction = .negated ∧ f.bothPartiesAgreedNoAuction = .negated)) ∧
    ((art258AuctionSaleAndStateAcquisition.expected f).mandatoryAuctionRequired = .established ↔
      (f.overdueAfterDesignatedPeriod = .established ∧ f.stateProhibitedFreeTradeItem = .negated) ∧
      (f.unsuitableForAuction = .negated ∧ f.bothPartiesAgreedNoAuction = .negated)) ∧
    ((art258AuctionSaleAndStateAcquisition.expected f).mandatoryAuctionRequired = .negated ↔
      (f.overdueAfterDesignatedPeriod = .negated ∨ f.stateProhibitedFreeTradeItem = .established) ∨
      (f.unsuitableForAuction = .established ∨ f.bothPartiesAgreedNoAuction = .established)) := by
  simp [art258AuctionSaleAndStateAcquisition, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff,
    fs_or_eq_established_iff, FactStatus.or_eq_negated_iff,
    fs_not_eq_established_iff, fs_not_eq_negated_iff]

/-! ## 第 259 条：隐匿财产搜查与院长签发搜查令 -/

/-- 第 259 条：搜查令签发与执行输入。 -/
@[legal_model] structure Art259Facts where
  failedToPerform : FactStatus
  concealsProperty : FactStatus
  presidentSignedSearchWarrant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art259SearchWarrant : LegalModel (Art259Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 259) "1-2"
      "被执行人不履行法律文书确定的义务，并隐匿财产的，人民法院有权发出搜查令，对被执行人及其住所或者财产隐匿地进行搜查。\n采取前款措施，由院长签发搜查令。")
    "搜查被执行人及其住所或财产隐匿地须同时满足不履行义务、隐匿财产且由院长签发搜查令三项要件。"
    "未经本院院长签发搜查令不得擅自搜查。"
    (fun f => FactStatus.all [f.failedToPerform, f.concealsProperty, f.presidentSignedSearchWarrant])
    (externalFacts := ["被执行人是否不履行义务并隐匿财产", "搜查令是否由本院院长签发"])

theorem art259_full_tristate_spec (f : Art259Facts) :
    (art259SearchWarrant.expected f = .established ↔
      f.failedToPerform = .established ∧ f.concealsProperty = .established ∧
      f.presidentSignedSearchWarrant = .established) ∧
    (art259SearchWarrant.expected f = .negated ↔
      f.failedToPerform = .negated ∨ f.concealsProperty = .negated ∨
      f.presidentSignedSearchWarrant = .negated) := by
  simp [art259SearchWarrant, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff]

/-! ## 第 260 条：指定交付财物或者票证及案外公民拒交强执 -/

/-- 第 260 条：指定财物或票证交付输入。 -/
@[legal_model] structure Art260Facts where
  recipientSignedReceipt : FactStatus
  heldByUnitWithAssistanceNotice : FactStatus
  heldByCitizenNotified : FactStatus
  citizenRefusesToSurrender : FactStatus
  deriving DecidableEq, Repr

/-- 第 260 条输出：交付签收完备、有关单位必须转交、对拒不交出的有关公民强制执行。 -/
@[legal_model] structure Art260Outcome where
  deliveryReceiptCompliant : FactStatus
  unitTransferMandatory : FactStatus
  citizenCompulsoryEnforcementTriggered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art260DeliveryOfSpecifiedProperty : LegalModel (Art260Facts → Art260Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 260) "1-3"
      "法律文书指定交付的财物或者票证，由执行员传唤双方当事人当面交付，或者由执行员转交，并由被交付人签收。\n有关单位持有该项财物或者票证的，应当根据人民法院的协助执行通知书转交，并由被交付人签收。\n有关公民持有该项财物或者票证的，人民法院通知其交出。拒不交出的，强制执行。")
    "指定交付财物或票证须由被交付人签收；有关单位持有的依协助执行通知书必须转交并签收；有关公民持有经通知拒不交出的强制执行。"
    "对案外公民须先经法院通知交出且其拒不交出，方可对其采取强制执行。"
    (fun f =>
      ⟨f.recipientSignedReceipt,
       f.heldByUnitWithAssistanceNotice,
       f.heldByCitizenNotified.and f.citizenRefusesToSurrender⟩)
    (externalFacts := ["被交付人是否已签收", "是否由有关单位持有并已发协助执行通知书", "是否由有关公民持有、已通知交出且其拒不交出"])

theorem art260_full_tristate_spec (f : Art260Facts) :
    ((art260DeliveryOfSpecifiedProperty.expected f).deliveryReceiptCompliant = .established ↔
      f.recipientSignedReceipt = .established) ∧
    ((art260DeliveryOfSpecifiedProperty.expected f).deliveryReceiptCompliant = .negated ↔
      f.recipientSignedReceipt = .negated) ∧
    ((art260DeliveryOfSpecifiedProperty.expected f).unitTransferMandatory = .established ↔
      f.heldByUnitWithAssistanceNotice = .established) ∧
    ((art260DeliveryOfSpecifiedProperty.expected f).unitTransferMandatory = .negated ↔
      f.heldByUnitWithAssistanceNotice = .negated) ∧
    ((art260DeliveryOfSpecifiedProperty.expected f).citizenCompulsoryEnforcementTriggered = .established ↔
      f.heldByCitizenNotified = .established ∧ f.citizenRefusesToSurrender = .established) ∧
    ((art260DeliveryOfSpecifiedProperty.expected f).citizenCompulsoryEnforcementTriggered = .negated ↔
      f.heldByCitizenNotified = .negated ∨ f.citizenRefusesToSurrender = .negated) := by
  simp [art260DeliveryOfSpecifiedProperty, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 261 条：强制迁出房屋或退出土地（院长签发公告及拒收搬出财物担责） -/

/-- 第 261 条：强制迁出房屋或退出土地输入。 -/
@[legal_model] structure Art261Facts where
  presidentSignedEvictionNotice : FactStatus
  overdueAfterNoticePeriod : FactStatus
  attendanceAndRecordCompliant : FactStatus
  removedGoodsTransportedAndTendered : FactStatus
  debtorRefusedToAcceptRemovedGoods : FactStatus
  deriving DecidableEq, Repr

/-- 第 261 条输出：强制执行合法前提、程序合规及因拒绝接收搬出财物损失由被执行人承担。 -/
@[legal_model] structure Art261Outcome where
  compulsoryEvictionLawful : FactStatus
  debtorBearsRefusalLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art261CompulsoryEviction : LegalModel (Art261Facts → Art261Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 261) "1-3"
      "强制迁出房屋或者强制退出土地，由院长签发公告，责令被执行人在指定期间履行。被执行人逾期不履行的，由执行员强制执行。\n强制执行时，被执行人是公民的，应当通知被执行人或者他的成年家属到场；被执行人是法人或者其他组织的，应当通知其法定代表人或者主要负责人到场。拒不到场的，不影响执行。被执行人是公民的，其工作单位或者房屋、土地所在地的基层组织应当派人参加。执行员应当将强制执行情况记入笔录，由在场人签名或者盖章。\n强制迁出房屋被搬出的财物，由人民法院派人运至指定处所，交给被执行人。被执行人是公民的，也可以交给他的成年家属。因拒绝接收而造成的损失，由被执行人承担。")
    "强制迁出房屋或退出土地须经院长签发公告、被执行人逾期不履行且到场通知/见证与笔录程序合规；搬出财物已运至指定处所并交付而被执行人拒绝接收致损的，损失由被执行人承担。"
    "未经院长签发公告或指定期间未届满不得强制迁出。"
    (fun f =>
      ⟨FactStatus.all [f.presidentSignedEvictionNotice, f.overdueAfterNoticePeriod, f.attendanceAndRecordCompliant],
       f.removedGoodsTransportedAndTendered.and f.debtorRefusedToAcceptRemovedGoods⟩)
    (externalFacts := ["院长是否签发公告且被执行人逾期未履行", "到场通知、见证参与及笔录签章是否合规", "搬出财物是否运至指定处所交付及被执行人是否拒绝接收"])

theorem art261_full_tristate_spec (f : Art261Facts) :
    ((art261CompulsoryEviction.expected f).compulsoryEvictionLawful = .established ↔
      f.presidentSignedEvictionNotice = .established ∧ f.overdueAfterNoticePeriod = .established ∧
      f.attendanceAndRecordCompliant = .established) ∧
    ((art261CompulsoryEviction.expected f).compulsoryEvictionLawful = .negated ↔
      f.presidentSignedEvictionNotice = .negated ∨ f.overdueAfterNoticePeriod = .negated ∨
      f.attendanceAndRecordCompliant = .negated) ∧
    ((art261CompulsoryEviction.expected f).debtorBearsRefusalLoss = .established ↔
      f.removedGoodsTransportedAndTendered = .established ∧ f.debtorRefusedToAcceptRemovedGoods = .established) ∧
    ((art261CompulsoryEviction.expected f).debtorBearsRefusalLoss = .negated ↔
      f.removedGoodsTransportedAndTendered = .negated ∨ f.debtorRefusedToAcceptRemovedGoods = .negated) := by
  simp [art261CompulsoryEviction, LegalModel.literal,
    FactStatus.all_eq_established_iff, fs_all_cons_eq_negated_iff, fs_all_nil_eq_negated_iff,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 262 条：财产权证照转移手续协助执行 -/

/-- 第 262 条：财产权证照转移协助执行输入。 -/
@[legal_model] structure Art262Facts where
  transferOfPropertyLicenseNeeded : FactStatus
  courtIssuedAssistanceNotice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art262PropertyLicenseTransfer : LegalModel (Art262Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 262) "1"
      "在执行中，需要办理有关财产权证照转移手续的，人民法院可以向有关单位发出协助执行通知书，有关单位必须办理。")
    "执行中需办理财产权证照转移手续且法院已向有关单位发出协助执行通知书的，有关单位必须办理。"
    "有关单位不得以未获被执行人配合或内部手续为由拒绝办理。"
    (fun f => f.transferOfPropertyLicenseNeeded.and f.courtIssuedAssistanceNotice)
    (externalFacts := ["执行中是否需要办理财产权证照转移手续", "人民法院是否已向有关单位发出协助执行通知书"])

theorem art262_full_tristate_spec (f : Art262Facts) :
    (art262PropertyLicenseTransfer.expected f = .established ↔
      f.transferOfPropertyLicenseNeeded = .established ∧ f.courtIssuedAssistanceNotice = .established) ∧
    (art262PropertyLicenseTransfer.expected f = .negated ↔
      f.transferOfPropertyLicenseNeeded = .negated ∨ f.courtIssuedAssistanceNotice = .negated) := by
  simp [art262PropertyLicenseTransfer, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 263 条：指定行为强制执行或委托代履行及费用承担 -/

/-- 第 263 条：指定行为强制执行与代履行费用输入。 -/
@[legal_model] structure Art263Facts where
  instrumentSpecifiesAct : FactStatus
  debtorFailedToPerformPerNotice : FactStatus
  deriving DecidableEq, Repr

/-- 第 263 条输出：可强制执行或委托完成与费用由被执行人承担。 -/
@[legal_model] structure Art263Outcome where
  compulsoryOrEntrustedCompletionPermitted : FactStatus
  debtorBearsCompletionCost : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art263SpecifiedActEnforcement : LegalModel (Art263Facts → Art263Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 263) "1"
      "对判决、裁定和其他法律文书指定的行为，被执行人未按执行通知履行的，人民法院可以强制执行或者委托有关单位或者其他人完成，费用由被执行人承担。")
    "法律文书指定行为被执行人未按通知履行的，法院可强制执行或委托他人代为完成，相关费用由被执行人承担。"
    "不可替代的人身专属性行为无法委托第三方代履行时，适用强制措施与拒执追责。"
    (fun f =>
      let act := f.instrumentSpecifiesAct.and f.debtorFailedToPerformPerNotice
      ⟨act, act⟩)
    (externalFacts := ["生效法律文书是否指定特定行为", "被执行人是否未按执行通知履行"])

theorem art263_full_tristate_spec (f : Art263Facts) :
    ((art263SpecifiedActEnforcement.expected f).compulsoryOrEntrustedCompletionPermitted = .established ↔
      f.instrumentSpecifiesAct = .established ∧ f.debtorFailedToPerformPerNotice = .established) ∧
    ((art263SpecifiedActEnforcement.expected f).compulsoryOrEntrustedCompletionPermitted = .negated ↔
      f.instrumentSpecifiesAct = .negated ∨ f.debtorFailedToPerformPerNotice = .negated) ∧
    ((art263SpecifiedActEnforcement.expected f).debtorBearsCompletionCost =
      (art263SpecifiedActEnforcement.expected f).compulsoryOrEntrustedCompletionPermitted) := by
  simp [art263SpecifiedActEnforcement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 265 条：未完全清偿继续履行义务及发现其他财产随时请求执行 -/

/-- 第 265 条：继续履行与随时恢复执行输入。 -/
@[legal_model] structure Art265Facts where
  priorMeasuresInsufficientToRepayDebt : FactStatus
  creditorDiscoveredOtherProperty : FactStatus
  deriving DecidableEq, Repr

/-- 第 265 条输出：被执行人继续履行义务不消灭、债权人可随时请求执行。 -/
@[legal_model] structure Art265Outcome where
  continuingObligationPersists : FactStatus
  anytimeEnforcementRequestPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art265ContinuingObligationAndReenforcement : LegalModel (Art265Facts → Art265Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 265) "1"
      "人民法院采取本法第二百五十三条、第二百五十四条、第二百五十五条规定的执行措施后，被执行人仍不能偿还债务的，应当继续履行义务。债权人发现被执行人有其他财产的，可以随时请求人民法院执行。")
    "采取法定财产执行措施后仍不能清偿债务的，被执行人继续履行义务并不因终本或无财产而消灭；债权人一旦发现被执行人有其他财产即可随时请求执行（不受二年时效重新起算限制）。"
    "本条仅建模第265条继续履行与随时请求恢复执行规则，不触及开放PR所涉第253、264条。"
    (fun f =>
      ⟨f.priorMeasuresInsufficientToRepayDebt,
       f.priorMeasuresInsufficientToRepayDebt.and f.creditorDiscoveredOtherProperty⟩)
    (externalFacts := ["采取前述执行措施后被执行人是否仍不能偿还债务", "债权人是否发现被执行人有其他财产"])

theorem art265_full_tristate_spec (f : Art265Facts) :
    ((art265ContinuingObligationAndReenforcement.expected f).continuingObligationPersists = .established ↔
      f.priorMeasuresInsufficientToRepayDebt = .established) ∧
    ((art265ContinuingObligationAndReenforcement.expected f).continuingObligationPersists = .negated ↔
      f.priorMeasuresInsufficientToRepayDebt = .negated) ∧
    ((art265ContinuingObligationAndReenforcement.expected f).anytimeEnforcementRequestPermitted = .established ↔
      f.priorMeasuresInsufficientToRepayDebt = .established ∧ f.creditorDiscoveredOtherProperty = .established) ∧
    ((art265ContinuingObligationAndReenforcement.expected f).anytimeEnforcementRequestPermitted = .negated ↔
      f.priorMeasuresInsufficientToRepayDebt = .negated ∨ f.creditorDiscoveredOtherProperty = .negated) := by
  simp [art265ContinuingObligationAndReenforcement, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 266 条：限制出境、征信记录与媒体公布失信执行惩戒措施 -/

/-- 第 266 条明列的四类间接执行威慑措施。 -/
@[legal_model, legal_non_action] inductive Art266CreditMeasure where
  | exitRestriction
  | creditSystemRecording
  | mediaPublicationOfDefault
  | otherStatutoryMeasures
  deriving DecidableEq, Repr

@[legal_model] def art266CreditMeasures : LegalModel (List Art266CreditMeasure) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 266) "1"
      "被执行人不履行法律文书确定的义务的，人民法院可以对其采取或者通知有关单位协助采取限制出境，在征信系统记录、通过媒体公布不履行义务信息以及法律规定的其他措施。")
    "第266条明列对不履行生效法律文书义务被执行人可采取的四类惩戒措施：限制出境、征信系统记录、媒体公布不履行义务信息及法律规定的其他措施。"
    "具体失信被执行人名单纳入条件与限高规则另见最高法司法解释。"
    [.exitRestriction, .creditSystemRecording, .mediaPublicationOfDefault, .otherStatutoryMeasures]

@[legal_model] def art266CreditMeasureTerms : LegalModel.EnumerationMapping art266CreditMeasures :=
  art266CreditMeasures.mapAtoms [
    ("限制出境", .exitRestriction),
    ("在征信系统记录", .creditSystemRecording),
    ("通过媒体公布不履行义务信息", .mediaPublicationOfDefault),
    ("法律规定的其他措施", .otherStatutoryMeasures)
  ]

/-- 第 266 条：信用与出境惩戒措施适用输入。 -/
@[legal_model] structure Art266Facts where
  measure : Art266CreditMeasure
  debtorFailedToPerformObligation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art266CreditAndExitSanctions : LegalModel (Art266Facts → FactStatus) :=
  art266CreditMeasures.withExpected
    (fun f =>
      let inList := FactStatus.ofBool (art266CreditMeasures.expected.contains f.measure)
      inList.and f.debtorFailedToPerformObligation)
    "被执行人不履行法律文书确定的义务时，法院可对其采取或通知有关单位协助采取第266条所列信用与出境惩戒措施。"
    "被执行人已全面履行义务的不得适用本条惩戒措施。"

theorem art266_full_tristate_spec (f : Art266Facts) :
    (art266CreditAndExitSanctions.expected f = .established ↔
      f.debtorFailedToPerformObligation = .established) ∧
    (art266CreditAndExitSanctions.expected f = .negated ↔
      f.debtorFailedToPerformObligation = .negated) := by
  have hm : f.measure ∈ art266CreditMeasures.expected := by
    cases f.measure <;> decide
  simp [art266CreditAndExitSanctions, LegalModel.withExpected, hm, FactStatus.ofBool,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 第 267 条：五项应当裁定中止执行情形及情形消失恢复执行 -/

/-- 第 267 条第 1 款明列的五项应当裁定中止执行情形。 -/
@[legal_model, legal_non_action] inductive Art267SuspensionGround where
  | applicantConsentsToExtension
  | nonPartyMeritoriousObjection
  | citizenPartyDiedAwaitingHeir
  | orgPartyTerminatedAwaitingSuccessor
  | otherCourtDeemedSuspension
  deriving DecidableEq, Repr

@[legal_model] def art267SuspensionGrounds : LegalModel (List Art267SuspensionGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 267) "1"
      "有下列情形之一的，人民法院应当裁定中止执行：\n（一）申请人表示可以延期执行的；\n（二）案外人对执行标的提出确有理由的异议的；\n（三）作为一方当事人的公民死亡，需要等待继承人继承权利或者承担义务的；\n（四）作为一方当事人的法人或者其他组织终止，尚未确定权利义务承受人的；\n（五）人民法院认为应当中止执行的其他情形。")
    "第267条第1款明列五项应当裁定中止执行的法定情形，满足其一即应当裁定中止执行。"
    "中止执行裁定按第269条送达当事人后立即生效。"
    [.applicantConsentsToExtension, .nonPartyMeritoriousObjection, .citizenPartyDiedAwaitingHeir,
     .orgPartyTerminatedAwaitingSuccessor, .otherCourtDeemedSuspension]

@[legal_model] def art267SuspensionGroundTerms : LegalModel.EnumerationMapping art267SuspensionGrounds :=
  art267SuspensionGrounds.mapAtoms [
    ("申请人表示可以延期执行的", .applicantConsentsToExtension),
    ("案外人对执行标的提出确有理由的异议的", .nonPartyMeritoriousObjection),
    ("作为一方当事人的公民死亡，需要等待继承人继承权利或者承担义务的", .citizenPartyDiedAwaitingHeir),
    ("作为一方当事人的法人或者其他组织终止，尚未确定权利义务承受人的", .orgPartyTerminatedAwaitingSuccessor),
    ("人民法院认为应当中止执行的其他情形", .otherCourtDeemedSuspension)
  ]

/-- 第 267 条：执行中止与情形消失恢复执行输入。 -/
@[legal_model] structure Art267Facts where
  groundPresent : Art267SuspensionGround → FactStatus
  previouslySuspended : FactStatus
  suspensionGroundDisappeared : FactStatus

/-- 第 267 条输出：应当裁定中止执行与中止情形消失后恢复执行。 -/
@[legal_model] structure Art267Outcome where
  mandatorySuspension : FactStatus
  resumeEnforcement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art267EnforcementSuspensionAndResume : LegalModel (Art267Facts → Art267Outcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 267) "2"
      "中止的情形消失后，恢复执行。")
    "具备第267条第1款五项情形之一的应当裁定中止执行；已中止执行且中止情形消失后应当恢复执行。"
    "中止不消灭执行依据效力，障碍消除后自动衔接恢复执行。"
    (fun f =>
      ⟨fsAny (art267SuspensionGrounds.expected.map f.groundPresent),
       f.previouslySuspended.and f.suspensionGroundDisappeared⟩)
    (supporting := [art267SuspensionGrounds.asRelatedSupport "第267条第1款五项应当中止执行情形。"])
    (externalFacts := ["是否具备五项中止执行情形之一", "此前是否已中止执行及中止情形是否已消失"])

theorem art267_full_tristate_spec (f : Art267Facts) :
    ((art267EnforcementSuspensionAndResume.expected f).mandatorySuspension = .established ↔
      ∃ g : Art267SuspensionGround, f.groundPresent g = .established) ∧
    ((art267EnforcementSuspensionAndResume.expected f).mandatorySuspension = .negated ↔
      ∀ g : Art267SuspensionGround, f.groundPresent g = .negated) ∧
    ((art267EnforcementSuspensionAndResume.expected f).resumeEnforcement = .established ↔
      f.previouslySuspended = .established ∧ f.suspensionGroundDisappeared = .established) ∧
    ((art267EnforcementSuspensionAndResume.expected f).resumeEnforcement = .negated ↔
      f.previouslySuspended = .negated ∨ f.suspensionGroundDisappeared = .negated) := by
  have hmem : ∀ g : Art267SuspensionGround, g ∈ art267SuspensionGrounds.expected := by
    intro g; cases g <;> decide
  have hex : fsAny (art267SuspensionGrounds.expected.map f.groundPresent) = .established ↔
      ∃ g : Art267SuspensionGround, f.groundPresent g = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨g, _, rfl⟩, hg⟩ => ⟨g, hg⟩,
      fun ⟨g, hg⟩ => ⟨f.groundPresent g, ⟨g, hmem g, rfl⟩, hg⟩⟩
  have hneg : fsAny (art267SuspensionGrounds.expected.map f.groundPresent) = .negated ↔
      ∀ g : Art267SuspensionGround, f.groundPresent g = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h g => h (f.groundPresent g) ⟨g, hmem g, rfl⟩,
      fun h _ ⟨g, _, heq⟩ => heq ▸ h g⟩
  simp [art267EnforcementSuspensionAndResume, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff, hex, hneg]

/-! ## 第 268 条：六项裁定终结执行情形 -/

/-- 第 268 条明列的六项裁定终结执行情形。 -/
@[legal_model, legal_non_action] inductive Art268TerminationGround where
  | applicantWithdraws
  | underlyingInstrumentRevoked
  | citizenDebtorDiedNoEstateNoSuccessor
  | supportClaimantDied
  | borrowerImpoverishedNoIncomeLostLaborCapacity
  | otherCourtDeemedTermination
  deriving DecidableEq, Repr

@[legal_model] def art268TerminationGrounds : LegalModel (List Art268TerminationGround) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 268) "1"
      "有下列情形之一的，人民法院裁定终结执行：\n（一）申请人撤销申请的；\n（二）据以执行的法律文书被撤销的；\n（三）作为被执行人的公民死亡，无遗产可供执行，又无义务承担人的；\n（四）追索赡养费、扶养费、抚养费案件的权利人死亡的；\n（五）作为被执行人的公民因生活困难无力偿还借款，无收入来源，又丧失劳动能力的；\n（六）人民法院认为应当终结执行的其他情形。")
    "第268条明列六项裁定终结执行的法定情形，满足其一即裁定终结执行。"
    "终结执行裁定送达当事人后立即生效（第269条），区别于终结本次执行程序（仍按第265条继续履行）。"
    [.applicantWithdraws, .underlyingInstrumentRevoked, .citizenDebtorDiedNoEstateNoSuccessor,
     .supportClaimantDied, .borrowerImpoverishedNoIncomeLostLaborCapacity, .otherCourtDeemedTermination]

@[legal_model] def art268TerminationGroundTerms : LegalModel.EnumerationMapping art268TerminationGrounds :=
  art268TerminationGrounds.mapAtoms [
    ("申请人撤销申请的", .applicantWithdraws),
    ("据以执行的法律文书被撤销的", .underlyingInstrumentRevoked),
    ("作为被执行人的公民死亡，无遗产可供执行，又无义务承担人的", .citizenDebtorDiedNoEstateNoSuccessor),
    ("追索赡养费、扶养费、抚养费案件的权利人死亡的", .supportClaimantDied),
    ("作为被执行人的公民因生活困难无力偿还借款，无收入来源，又丧失劳动能力的", .borrowerImpoverishedNoIncomeLostLaborCapacity),
    ("人民法院认为应当终结执行的其他情形", .otherCourtDeemedTermination)
  ]

/-- 第 268 条：裁定终结执行输入。 -/
@[legal_model] structure Art268Facts where
  groundPresent : Art268TerminationGround → FactStatus

@[legal_model] def art268EnforcementTermination : LegalModel (Art268Facts → FactStatus) :=
  art268TerminationGrounds.withExpected
    (fun f => fsAny (art268TerminationGrounds.expected.map f.groundPresent))
    "只要具备第268条六项法定情形之一，人民法院即裁定终结执行。"
    "全部六项均否定时否定，任一项未查明且无成立项时保持未决。"

theorem art268_full_tristate_spec (f : Art268Facts) :
    (art268EnforcementTermination.expected f = .established ↔
      ∃ g : Art268TerminationGround, f.groundPresent g = .established) ∧
    (art268EnforcementTermination.expected f = .negated ↔
      ∀ g : Art268TerminationGround, f.groundPresent g = .negated) := by
  have hmem : ∀ g : Art268TerminationGround, g ∈ art268TerminationGrounds.expected := by
    intro g; cases g <;> decide
  have hex : fsAny (art268TerminationGrounds.expected.map f.groundPresent) = .established ↔
      ∃ g : Art268TerminationGround, f.groundPresent g = .established := by
    simp only [fs_any_eq_established_iff, List.mem_map]
    exact ⟨fun ⟨_, ⟨g, _, rfl⟩, hg⟩ => ⟨g, hg⟩,
      fun ⟨g, hg⟩ => ⟨f.groundPresent g, ⟨g, hmem g, rfl⟩, hg⟩⟩
  have hneg : fsAny (art268TerminationGrounds.expected.map f.groundPresent) = .negated ↔
      ∀ g : Art268TerminationGround, f.groundPresent g = .negated := by
    simp only [fs_any_eq_negated_iff, List.mem_map]
    exact ⟨fun h g => h (f.groundPresent g) ⟨g, hmem g, rfl⟩,
      fun h _ ⟨g, _, heq⟩ => heq ▸ h g⟩
  simp [art268EnforcementTermination, LegalModel.withExpected, hex, hneg]

/-! ## 第 269 条：中止和终结执行裁定送达后立即生效 -/

/-- 第 269 条：中止与终结执行裁定生效时点输入。 -/
@[legal_model] structure Art269Facts where
  isSuspensionOrTerminationRuling : FactStatus
  servedOnParties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art269ImmediateEffectUponService : LegalModel (Art269Facts → FactStatus) :=
  LegalModel.literal
    (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 269) "1"
      "中止和终结执行的裁定，送达当事人后立即生效。")
    "中止和终结执行的裁定一经送达当事人即立即发生法律效力，不设上诉期。"
    "对中止或终结执行裁定不服的救济途径见第236条执行行为异议与复议。"
    (fun f => f.isSuspensionOrTerminationRuling.and f.servedOnParties)
    (externalFacts := ["是否为中止或终结执行裁定", "裁定是否已送达当事人"])

theorem art269_full_tristate_spec (f : Art269Facts) :
    (art269ImmediateEffectUponService.expected f = .established ↔
      f.isSuspensionOrTerminationRuling = .established ∧ f.servedOnParties = .established) ∧
    (art269ImmediateEffectUponService.expected f = .negated ↔
      f.isSuspensionOrTerminationRuling = .negated ∨ f.servedOnParties = .negated) := by
  simp [art269ImmediateEffectUponService, LegalModel.literal,
    FactStatus.and_eq_established_iff, fs_and_eq_negated_iff]

/-! ## 匿名临界回归样例 -/

example : (art258AuctionSaleAndStateAcquisition.expected ⟨.established, .established, .established, .established⟩).stateAcquisitionAtRegulatedPrice = .established := by decide
example : (art258AuctionSaleAndStateAcquisition.expected ⟨.established, .established, .established, .established⟩).mandatoryAuctionRequired = .negated := by decide
example : (art259SearchWarrant.expected ⟨.established, .established, .negated⟩) = .negated := by decide
example : (art269ImmediateEffectUponService.expected ⟨.established, .established⟩) = .established := by decide

end CnLaw.Semantics.Procedural.CivilProcedurePart2.EnforcementMeasuresAndTermination
