import CnLaw.Semantics.Economic.PostalLaw.Editions
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国邮政法》第九章 附则（第 84–87 条）

版本：2015-04-24 第二次修正，同日施行（`cn_05_006`）。
涵盖条文：第 84、85、86、87 条（共 4 条，全章覆盖）。

## 阅读导航
- 第 84 条：13 项法定用语定义，重点精确形式化：
  - **包裹三维尺寸与重量上限**（`≤ 50000g`、`单边 ≤ 150cm`、`长+宽+高 ≤ 300cm`，证明单边限制与三边和限制严格独立）；
  - **平常邮件与给据邮件的二元划分真空**（`收据 × 签收` 对角线外两种混合情形既非平常邮件亦非给据邮件，严守反隐藏冲突铁律）；
  - **六类邮政专用品枚举**（`EnumerationMapping`）以及邮政企业、寄递、快递、邮件、快件、信件、邮政设施、邮件处理场所、国际邮递物品范围界定；
- 第 85 条：本法公布前既有国际货代与一般快递企业过渡衔接规则（同步标注“工商行政管理部门”历史机构称谓）；
- 第 86 条：省级地方制定支持邮政普遍服务具体办法的立法义务；
- 第 87 条：文本留存的原修订施行日期（`2009-10-01`）与 2015 年第二次修正版别效力区分。
-/

namespace CnLaw.Semantics.Economic.PostalLaw.DefinitionsAndSupplementary
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.Economic.PostalLaw

/-! ## 第 84 条：法定用语定义 -/

/-- 第 84 条第 8 款“包裹”法定重量与尺寸精确检验输入（精确整数克与厘米，零浮点）。 -/
@[legal_model] structure ParcelSpec where
  /-- 独立封装且按封装名址递送给特定个人或单位。 -/
  independentlyPackagedAddressed : Bool
  /-- 重量（整数克；法定上限 50 千克 = 50000 克）。 -/
  weightGrams : Nat
  /-- 长、宽、高（整数厘米；每边 ≤ 150，且三边合计 ≤ 300）。 -/
  lengthCm : Nat
  widthCm : Nat
  heightCm : Nat
  deriving DecidableEq, Repr

/-- 第 84 条第 8 款：法定“包裹”判定（重量 ≤ 50000 克，任一边 ≤ 150 厘米，长+宽+高 ≤ 300 厘米）。 -/
@[legal_model] def statutoryParcelCheck : LegalModel (ParcelSpec → Bool) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 84) "8"
        "包裹，是指按照封装上的名址递送给特定个人或者单位的独立封装的物品，其重量不超过五十千克，任何一边的尺寸不超过一百五十厘米，长、宽、高合计不超过三百厘米。"
     methods := [.literal]
     conclusion := "“不超过”含本数：须同时满足独立封装名址递送、重量 ≤ 50000 克、三边各自 ≤ 150 厘米且长宽高之和 ≤ 300 厘米。"
     scopeNote := "采用精确整数克和厘米表达；满足本款仅说明属法定包裹，单件超过 10000 克时仍不属第15条第1款普遍服务包裹。" },
   fun p =>
     p.independentlyPackagedAddressed &&
     decide (p.weightGrams ≤ 50000 ∧
       p.lengthCm ≤ 150 ∧ p.widthCm ≤ 150 ∧ p.heightCm ≤ 150 ∧
       p.lengthCm + p.widthCm + p.heightCm ≤ 300)⟩

/-- 单边上限 150 cm 与三边合计上限 300 cm 严格相互独立，且三边与重量均以精确整数闭区间界定。 -/
theorem parcel_single_edge_and_sum_independent :
    -- (110, 110, 110): 每边 ≤ 150，但合计 330 > 300 -> 失败
    statutoryParcelCheck.expected ⟨true, 10000, 110, 110, 110⟩ = false ∧
    -- (151, 50, 50) / (50, 151, 50) / (50, 50, 151): 合计 251 ≤ 300，但单边 151 > 150 -> 失败
    statutoryParcelCheck.expected ⟨true, 10000, 151, 50, 50⟩ = false ∧
    statutoryParcelCheck.expected ⟨true, 10000, 50, 151, 50⟩ = false ∧
    statutoryParcelCheck.expected ⟨true, 10000, 50, 50, 151⟩ = false ∧
    -- 三边恰好 150 且合计 300 -> 通过；合计 301 -> 失败
    statutoryParcelCheck.expected ⟨true, 50000, 150, 75, 75⟩ = true ∧
    statutoryParcelCheck.expected ⟨true, 50000, 75, 150, 75⟩ = true ∧
    statutoryParcelCheck.expected ⟨true, 50000, 75, 75, 150⟩ = true ∧
    statutoryParcelCheck.expected ⟨true, 50000, 150, 75, 76⟩ = false ∧
    statutoryParcelCheck.expected ⟨true, 50001, 150, 75, 75⟩ = false := by
  decide

/-- 对任意包裹输入，第 84 条第 8 款判定为真当且仅当独立封装名址条件、重量上限（≤ 50000 克）、
三边各自上限（≤ 150 厘米）及三边合计上限（≤ 300 厘米）全部满足。 -/
theorem statutoryParcelCheck_iff (p : ParcelSpec) :
    statutoryParcelCheck.expected p = true ↔
      p.independentlyPackagedAddressed = true ∧
      p.weightGrams ≤ 50000 ∧
      p.lengthCm ≤ 150 ∧ p.widthCm ≤ 150 ∧ p.heightCm ≤ 150 ∧
      p.lengthCm + p.widthCm + p.heightCm ≤ 300 := by
  simp [statutoryParcelCheck]

/-- 核验独立封装名址条件单因素翻转与 10000 克以下正常包裹（如 9999 克）的法定包裹归属。 -/
theorem statutoryParcelCheck_packaging_and_sub10kg_witnesses :
    statutoryParcelCheck.expected ⟨true, 10000, 100, 100, 100⟩ = true ∧
    statutoryParcelCheck.expected ⟨false, 10000, 100, 100, 100⟩ = false ∧
    statutoryParcelCheck.expected ⟨true, 9999, 100, 100, 100⟩ = true := by
  decide

/-- 第 84 条第 9–10 款：平常邮件与给据邮件的严格原文划分。
输出 `(是否属平常邮件, 是否属给据邮件)`。
忠实呈现原文双条件合取，对“出具收据但无签收”或“无收据但有签收”两种非对角线混合情形
返回 `(.negated, .negated)`（法定分类真空，严禁擅自归入任一类）。 -/
@[legal_model] def mailReceiptClassification :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 84) "9"
        "平常邮件，是指邮政企业在收寄时不出具收据，投递时不要求收件人签收的邮件。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "10"
         "给据邮件，是指邮政企业在收寄时向寄件人出具收据，投递时由收件人签收的邮件。", .relatedProvision, "给据邮件须同时满足收寄出具收据与投递收件人签收。"⟩]
     conclusion := "平常邮件要求（无收据 ∧ 无签收），给据邮件要求（有收据 ∧ 有签收）；二者互斥但并未穷尽全部四象限组合，中间混合形态落入法定分类空白。"
     scopeNote := "第46条平常邮件免责与第47条给据邮件赔付标准直接依赖本区分，混合情形适用口径须交由法学复核。"
     externalFacts := ["收寄时是否向寄件人出具收据、投递时是否要求收件人签收。"] },
   fun receiptIssued recipientSigned =>
     (receiptIssued.not.and recipientSigned.not,
      receiptIssued.and recipientSigned)⟩

theorem art84_mail_classification_off_diagonal_gap :
    mailReceiptClassification.expected .established .negated = (.negated, .negated) ∧
    mailReceiptClassification.expected .negated .established = (.negated, .negated) ∧
    mailReceiptClassification.expected .negated .negated = (.established, .negated) ∧
    mailReceiptClassification.expected .established .established = (.negated, .established) := by
  decide

/-- 对任意收据与签收三态，全称刻画平常邮件与给据邮件两个分量的肯定、否定与未定充要条件。 -/
theorem art84_mail_classification_tri_state_iff (r s : FactStatus) :
    ((mailReceiptClassification.expected r s).1 = .established ↔ r = .negated ∧ s = .negated) ∧
    ((mailReceiptClassification.expected r s).1 = .negated ↔ r = .established ∨ s = .established) ∧
    ((mailReceiptClassification.expected r s).2 = .established ↔ r = .established ∧ s = .established) ∧
    ((mailReceiptClassification.expected r s).2 = .negated ↔ r = .negated ∨ s = .negated) := by
  cases r <;> cases s <;> decide

/-- 第 84 条第 14 款明列的六类“邮政专用品”。 -/
@[legal_model, legal_non_action] inductive PostalExclusiveSupply where
  | postalDateStamp
  | frankingMachine
  | postalBusinessForm
  | postalPliers
  | mailBag
  | otherDedicatedMailContainer
  deriving DecidableEq, Repr

@[legal_model] def postalExclusiveSupplies : LegalModel (List PostalExclusiveSupply) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 84) "14"
        "邮政专用品，是指邮政日戳、邮资机、邮政业务单据、邮政夹钳、邮袋和其他邮件专用容器。"
     methods := [.literal]
     conclusion := "第84条第14款界定六类邮政专用品，作为第38条第5项与第79条伪造/倒卖处罚的对象范围。"
     scopeNote := "第6项“其他邮件专用容器”须满足邮件专用属性，不含普通民用包装箱。" },
   [.postalDateStamp, .frankingMachine, .postalBusinessForm,
    .postalPliers, .mailBag, .otherDedicatedMailContainer]⟩

@[legal_model] def postalExclusiveSupplyTerms :
    LegalModel.EnumerationMapping postalExclusiveSupplies :=
  { entries := [
      ("邮政日戳", [.postalDateStamp]),
      ("邮资机", [.frankingMachine]),
      ("邮政业务单据", [.postalBusinessForm]),
      ("邮政夹钳", [.postalPliers]),
      ("邮袋", [.mailBag]),
      ("其他邮件专用容器", [.otherDedicatedMailContainer])] }

/-- 第 84 条其余法定核心界定（邮政企业、信件排除书报刊、邮件与快件按主体区分、国际邮递物品）。 -/
@[legal_model] structure CoreDefinitionsInput where
  /-- 是否属中国邮政集团公司及其提供邮政服务的全资或控股企业（2019年改制为集团有限公司）。 -/
  isChinaPostGroupOrControlledPostal : FactStatus
  /-- 套封缄封按名址递送给特定个人或单位的信息载体。 -/
  sealedAddressedInfoCarrier : FactStatus
  /-- 是否属于书籍、报纸、期刊等（信函明文排除）。 -/
  isBookNewspaperPeriodical : FactStatus
  /-- 是否为明信片。 -/
  isPostcard : FactStatus
  /-- 是否在承诺时限内快速完成寄递。 -/
  rapidWithinPromisedTime : FactStatus

/-- 第 84 条第 2–7、11–13 款综合核心界定核验：输出 `(属法定邮政企业, 属法定信件, 属法定快递活动)`。 -/
@[legal_model] def art84CoreDefinitions :
    LegalModel (CoreDefinitionsInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 84) "7"
        "信件，是指信函、明信片。信函是指以套封形式按照名址递送给特定个人或者单位的缄封的信息载体，不包括书籍、报纸、期刊等。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "1" "本法下列用语的含义：", .relatedProvision, "用语界定总起。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "2"
         "邮政企业，是指中国邮政集团公司及其提供邮政服务的全资企业、控股企业。", .relatedProvision, "邮政企业主体界定（2019年底改制更名为中国邮政集团有限公司）。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "3"
         "寄递，是指将信件、包裹、印刷品等物品按照封装上的名址递送给特定个人或者单位的活动，包括收寄、分拣、运输、投递等环节。", .relatedProvision, "寄递四环节界定。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "4"
         "快递，是指在承诺的时限内快速完成的寄递活动。", .relatedProvision, "快递时限特征界定。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "5"
         "邮件，是指邮政企业寄递的信件、包裹、汇款通知、报刊和其他印刷品等。", .relatedProvision, "邮件主体限于邮政企业。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "6"
         "快件，是指快递企业递送的信件、包裹、印刷品等。", .relatedProvision, "快件主体限于快递企业。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "11"
         "邮政设施，是指用于提供邮政服务的邮政营业场所、邮件处理场所、邮筒（箱）、邮政报刊亭、信报箱等。", .relatedProvision, "邮政设施范围。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "12"
         "邮件处理场所，是指邮政企业专门用于邮件分拣、封发、储存、交换、转运、投递等活动的场所。", .relatedProvision, "邮件处理场所定义。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 84) "13"
         "国际邮递物品，是指中华人民共和国境内的用户与其他国家或者地区的用户相互寄递的包裹和印刷品等。", .relatedProvision, "国际邮递物品界定。"⟩]
     conclusion := "明信片或非书报刊之套封缄封名址信息载体均属法定信件；书籍、报纸、期刊即使套封缄封亦明文排除出信函范围。"
     scopeNote := "第2款仍沿用2019年公司制改制前名称“中国邮政集团公司”；第7款“等”字排除范围须结合行业规则另核。"
     externalFacts := ["邮政企业隶属关系、套封缄封属性、书报刊属性、明信片属性及承诺时限快速寄递属性。"] },
   fun x =>
     let isLetter := x.isPostcard.or (x.sealedAddressedInfoCarrier.and x.isBookNewspaperPeriodical.not)
     (x.isChinaPostGroupOrControlledPostal, isLetter, x.rapidWithinPromisedTime)⟩

theorem art84_books_excluded_from_letter_correspondence (p r : FactStatus) :
    (art84CoreDefinitions.expected ⟨p, .established, .established, .negated, r⟩).2.1 = .negated ∧
    (art84CoreDefinitions.expected ⟨p, .established, .negated, .negated, r⟩).2.1 = .established := by
  cases p <;> cases r <;> decide

/-- 全称锁定第 84 条三项核心定义分量（邮政企业主体、法定信件与快递时限特征）。 -/
theorem art84_core_definitions_iff (x : CoreDefinitionsInput) :
    (art84CoreDefinitions.expected x).1 = x.isChinaPostGroupOrControlledPostal ∧
    ((art84CoreDefinitions.expected x).2.1 = .established ↔
      x.isPostcard = .established ∨
      (x.sealedAddressedInfoCarrier = .established ∧ x.isBookNewspaperPeriodical = .negated)) ∧
    (art84CoreDefinitions.expected x).2.2 = x.rapidWithinPromisedTime := by
  cases x with
  | mk p s b c r =>
    cases p <;> cases s <;> cases b <;> cases c <;> cases r <;> decide

/-! ## 第 85–87 条：过渡安排、地方配套与原施行日 -/

/-- 第 85 条：本法公布前既有快递企业的两类过渡衔接规则输入。 -/
@[legal_model] structure TransitionalExpressInput where
  /-- 是否于本法公布前已依法向工商行政管理部门办理登记并经营快递业务。 -/
  prePromulgationRegistered : FactStatus
  /-- 第 1 款国际货代通道：是否经国务院对外贸易主管部门批准或备案经营国际快递。 -/
  isIntlFreightForwarder : FactStatus
  /-- 第 2 款一般通道：是否已具备本法第 52 条等规定条件。 -/
  meetsStatutoryConditions : FactStatus
  /-- 第 2 款期限：国务院邮政管理部门规定达标期限是否已届满。 -/
  cureDeadlineExpired : FactStatus

/-- 输出 `(适用第1款直接凭批文与执照领证, 第2款逾期未达标触发禁止继续经营)`。 -/
@[legal_model] def art85TransitionalLicensing :
    LegalModel (TransitionalExpressInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 85) "1"
        "本法公布前按照国家有关规定，经国务院对外贸易主管部门批准或者备案，并向工商行政管理部门依法办理登记后经营国际快递业务的国际货物运输代理企业，凭批准或者备案文件以及营业执照，到国务院邮政管理部门领取快递业务经营许可证。国务院邮政管理部门应当将企业领取快递业务经营许可证的情况向其原办理登记的工商行政管理部门通报。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 85) "2"
         "除前款规定的企业外，本法公布前依法向工商行政管理部门办理登记后经营快递业务的企业，不具备本法规定的经营快递业务的条件的，应当在国务院邮政管理部门规定的期限内达到本法规定的条件，逾期达不到本法规定的条件的，不得继续经营快递业务。", .relatedProvision, "第2款其他既存企业限期达标，逾期未达标不得继续经营。"⟩]
     conclusion := "公布前合法国外贸批文/备案国际货代可直接换领国际快递许可证并通报原登记机关；其他公布前登记企业若逾期仍不具备法定条件，不得继续经营。"
     scopeNote := "条文沿用“工商行政管理部门”历史称谓（2018年改革并入市场监督管理部门）；实践复核第689、690号提示过渡条文仅涉公布前既有历史事实，不构成现行职能无人承接。"
     externalFacts := ["公布前登记事实、国际货代批准或备案文件、法定条件达标情况及规定期限届满情况。"] },
   fun x =>
     let directIssue := x.prePromulgationRegistered.and x.isIntlFreightForwarder
     let barredAfterDeadline :=
       FactStatus.all [x.prePromulgationRegistered, x.isIntlFreightForwarder.not,
         x.meetsStatutoryConditions.not, x.cureDeadlineExpired]
     (directIssue, barredAfterDeadline)⟩

theorem art85_two_tracks_disjoint (x : TransitionalExpressInput)
    (h : (art85TransitionalLicensing.expected x).1 = .established) :
    (art85TransitionalLicensing.expected x).2 = .negated := by
  simp only [art85TransitionalLicensing, fs_and_established] at h
  simp [art85TransitionalLicensing, h.2, FactStatus.all, fs_and_negated, fs_not_negated]

/-- 全称锁定第 85 条国际货代直接换证与一般企业逾期禁营两个分量。 -/
theorem art85_transitional_licensing_iff (x : TransitionalExpressInput) :
    ((art85TransitionalLicensing.expected x).1 = .established ↔
      x.prePromulgationRegistered = .established ∧ x.isIntlFreightForwarder = .established) ∧
    ((art85TransitionalLicensing.expected x).2 = .established ↔
      x.prePromulgationRegistered = .established ∧ x.isIntlFreightForwarder = .negated ∧
      x.meetsStatutoryConditions = .negated ∧ x.cureDeadlineExpired = .established) := by
  simp [art85TransitionalLicensing, FactStatus.all, fs_and_established, fs_not_established]

/-- 第 86 条：省、自治区、直辖市根据本地区实际情况制定支持邮政普遍服务具体办法的职责。 -/
@[legal_model] def art86ProvincialSupportDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 86) "1"
        "省、自治区、直辖市应当根据本地区的实际情况，制定支持邮政企业提供邮政普遍服务的具体办法。"
     methods := [.literal]
     conclusion := "省、自治区、直辖市须结合本地实际制定支持邮政企业提供普遍服务的具体办法。"
     scopeNote := "仅核验省级立法配套义务触发与落实，不限定具体扶持资金或土地政策细节。"
     externalFacts := ["主体是否属省/自治区/直辖市及是否已结合实际制定具体支持办法。"] },
   fun isProvincialUnit localMeasuresEnacted =>
     if isProvincialUnit = .established then localMeasuresEnacted else .undetermined⟩

theorem art86_duty_iff (p e : FactStatus) :
    art86ProvincialSupportDuty.expected p e = .established ↔
      p = .established ∧ e = .established := by
  simp [art86ProvincialSupportDuty, fs_guarded_established]

/-- 第 87 条：文本载明的 2009 年修订施行日期（`2009-10-01`）与 2015 年第二次修正版别效力区分。 -/
@[legal_model] def art87OriginalCommencementCheck :
    LegalModel (Ymd → TimeOutcome (Bool × Bool)) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 87) "1"
        "本法自2009年10月1日起施行。"
     methods := [.literal, .historical]
     conclusion := "输出 `(是否不早于原2009-10-01施行日, 是否不早于2015-04-24第二次修正施行日)`；2015年修正合编文本第87条沿用2009年修订施行日，修正条款实际自2015-04-24起施行。"
     scopeNote := "忠实呈现合编文本留存原施行日之立法体例；个案溯及力与2012-10-26第一次修正条文须按对应修正决定另核。"
     externalFacts := ["争议行为发生之公历日期。"] },
   fun d =>
     if !d.valid then .unknown .invalidDate
     else
       .determined ((⟨2009, 10, 1⟩ : Ymd).le d, (⟨2015, 4, 24⟩ : Ymd).le d)⟩

theorem art87_commencement_milestones :
    art87OriginalCommencementCheck.expected ⟨2009, 9, 30⟩ = .determined (false, false) ∧
    art87OriginalCommencementCheck.expected ⟨2009, 10, 1⟩ = .determined (true, false) ∧
    art87OriginalCommencementCheck.expected ⟨2015, 4, 23⟩ = .determined (true, false) ∧
    art87OriginalCommencementCheck.expected ⟨2015, 4, 24⟩ = .determined (true, true) := by
  decide

/-! ## 三态否定与完整刻画补充定理 -/

theorem art84_core_definitions_letter_negated_iff (x : CoreDefinitionsInput) :
    (art84CoreDefinitions.expected x).2.1 = .negated ↔
      x.isPostcard = .negated ∧
      (x.sealedAddressedInfoCarrier = .negated ∨ x.isBookNewspaperPeriodical = .established) := by
  simp [art84CoreDefinitions, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art85_transitional_licensing_negated_iff (x : TransitionalExpressInput) :
    ((art85TransitionalLicensing.expected x).1 = .negated ↔
      x.prePromulgationRegistered = .negated ∨ x.isIntlFreightForwarder = .negated) ∧
    ((art85TransitionalLicensing.expected x).2 = .negated ↔
      x.prePromulgationRegistered = .negated ∨
      x.isIntlFreightForwarder = .established ∨
      x.meetsStatutoryConditions = .established ∨
      x.cureDeadlineExpired = .negated) := by
  simp [art85TransitionalLicensing, FactStatus.all, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art86_duty_negated_iff (p e : FactStatus) :
    art86ProvincialSupportDuty.expected p e = .negated ↔
      p = .established ∧ e = .negated := by
  cases p <;> cases e <;> decide

end CnLaw.Semantics.Economic.PostalLaw.DefinitionsAndSupplementary
