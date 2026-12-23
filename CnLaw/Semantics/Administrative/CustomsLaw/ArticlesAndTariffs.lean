import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国海关法》第四、五、六章 进出境物品、关税征管期限与担保规制

版本：`cn_04_010`（2021-04-29 第六次修正并施行，全国人大常委会公报 2021 年第 4 号；
仓库镜像 `法律/海关法`）。

## 模块范围与阅读导航
本模块对《海关法》第四章（第 46–52 条）、第五章（第 53–65 条）及第六章未覆盖的第 70 条
（共 21 条）建立深度多要件与精确算术/公历形式化模型（第 66–69 条保留在既有
`CnLaw.Semantics.Administrative.Customs.Guarantee` 模块，不重复修改）：
1. **进出境物品监管（第 46–52 条）**：个人行李与邮寄物品“自用、合理数量”双要件；所有人
   如实申报与封志禁启损；国际邮袋监管路单与开拆封发事先通知；邮运物品查验放行后方可投递
   交付；暂时免税物品本人复带与过境物品禁留；放弃/超期/无人认领及“无法投递又无法退回”
   邮递物品准用第 30 条；外交特权豁免转致。
2. **关税征收、纳税人、完税价格与减免税体系（第 53–59 条）**：法定三类纳税义务人；进口
   到岸价（CIF）与出口离岸扣除出口关税的精确整数分（`Int`）完税价格模型与单调/差额定理；
   第 56 条六类法定减免税清单；第 57 条特定减免税“核准并补缴关税”方可移作他用的双要件禁令；
   第 58 条临时减免税国务院专属决定权；第 59 条暂进出及特准保税保证金/担保暂免纳税。
3. **税款缴纳、强制执行、税收保全、补追退税与纳税争议（第 60–65 条）及担保授权（第 70 条）**：
   - **第 60 条**：15 日缴税期、滞纳金与超过 3 个公历月强制执行三项措施及滞纳金同时强制执行；
     运用 `CnLaw.Kernel.Interpretation.DisagreeOn` 严格证明“超过三个月”自填发税款缴款书日起算
     抑或自 15 日缴税期届满日起算的 15 日起算锚点分歧（`art60_threeMonth_anchor_divergence`）。
   - **第 61 条**：15 日内转移藏匿迹象下的担保责令、银行暂停支付/财产扣留保全措施、期满第 16 日
     即时转强制执行（与第 60 条 3 个月等待期的制度分化）、未明文写明滞纳金同时强制执行的条文
     差异，以及不当保全或未立即解除时的国家赔偿责任。
   - **第 62 条**：放行后 1 个公历年补征期与违反规定 3 个公历年追征期；严格证明“自缴纳税款
     或者货物、物品放行之日”双起算点在先放行后缴税（如担保放行）情形下的两读分歧
     （`art62_dual_anchor_divergence`）。
   - **第 63 条**：海关自行发现多征税款无期限立即退还与纳税义务人 1 个公历年申请退还的不对称，
     以及超 1 年后经纳税人举证致海关核实多征时的双解释分歧（`art63_post_year_discovery_divergence`）。
   - **第 64–65、70 条**：纳税争议“先缴纳税款 + 复议前置”双门控（注：2024-12-01 施行的
     《中华人民共和国关税法》第 66 条已取消纳税前置，第 51 条将申请退税期延至三年，本模块
     忠实刻画 2021-04-29《海关法》现行原文并在映射文档对照新法演进）、进口环节海关代征税
     适用关税征管规则及第 70 条国务院制定担保管理办法专属授权。

## 共同计算口径与边界
- 所有自然月/年期限（三个月、一年、三年）全部采用 `CnLaw.Kernel.TimePeriod.Ymd` 公历算术，
  严禁硬编码 90/365/1095 天近似值；15 日纳税期按原文采用 `Ymd.addDays? 15`。
- 完税价格与保证金比较均采用精确整数人民币分（`Int` / `Nat`），零浮点误差。
-/

namespace CnLaw.Semantics.Administrative.CustomsLaw.ArticlesAndTariffs

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation

@[legal_auxiliary "三值逻辑中否定成立的等价条件，不承载具体法条判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑中析取成立的等价条件，不承载具体法条判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "公历闭区间比较辅助：起止与核查日期无效或时序倒置时保持未决"]
private def withinCalendarWindow (start check : Ymd) (stop? : Option Ymd) : FactStatus :=
  match stop? with
  | none => .undetermined
  | some stop =>
    if start.valid && check.valid && stop.valid && start.le check then
      .ofBool (check.le stop)
    else .undetermined

/-! ## 第四十六条至第五十二条：进出境物品、邮袋监管与放弃无主物品 -/

/-- 第 46 条个人行李与邮寄物品“自用、合理数量”与接受监管规则。 -/
@[legal_model] structure PersonalArticleInput where
  isSelfUse : FactStatus
  isReasonableQuantity : FactStatus
  acceptsSupervision : FactStatus

@[legal_model] def personalArticleLimitRule : LegalModel (PersonalArticleInput → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_010", "2021-04-29"⟩ 46 "1"
       "个人携带进出境的行李物品、邮寄进出境的物品，应当以自用、合理数量为限，并接受海关监管。"
     methods := [.literal]
     conclusion := "个人携带或邮寄进出境物品须同时满足自用、合理数量及接受海关监管三项要件。"
     scopeNote := "超出自用合理数量且未申报的补税罚款见第85条；商业货物性质物品按货物监管。"
     externalFacts := ["物品是否属自用、是否未超出合理数量标准、是否接受海关监管。"] },
   fun i => i.isSelfUse.and (i.isReasonableQuantity.and i.acceptsSupervision)⟩

theorem art46_personalArticleLimit_iff (i : PersonalArticleInput) :
    personalArticleLimitRule.expected i = .established ↔
      i.isSelfUse = .established ∧
      i.isReasonableQuantity = .established ∧
      i.acceptsSupervision = .established := by
  simp [personalArticleLimitRule, FactStatus.and_eq_established_iff]

/-- 第 47 条进出境物品所有人如实申报受检与海关封志保护：
输出 `(ownerDeclarationCompliance, sealTamperingProhibited)`。 -/
@[legal_model] def articleDeclarationAndSealRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 47 "1"
       "进出境物品的所有人应当向海关如实申报，并接受海关查验。"
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 47 "2"
          "海关加施的封志，任何人不得擅自开启或者损毁。",
          .relatedProvision, "第47条第2款禁止任何人擅自开启或损毁物品海关封志。"⟩]
     methods := [.literal]
     conclusion := "进出境物品所有人须同时如实申报并接受海关查验；海关对物品加施的封志对任何人绝对禁启损。"
     scopeNote := "仅限进出境物品场景，货物封志禁令见第37条第2款。"
     externalFacts := ["所有人是否如实申报、是否接受查验、封志是否由海关加施、是否存在擅自开启或损毁。"] },
   fun declaredTruthfully acceptedInspection isCustomsSeal unauthorizedTampering =>
     (declaredTruthfully.and acceptedInspection, isCustomsSeal.and unauthorizedTampering)⟩

theorem art47_articleDeclaration_iff (d a s u : FactStatus) :
    (articleDeclarationAndSealRule.expected d a s u).1 = .established ↔
      d = .established ∧ a = .established := by
  simp [articleDeclarationAndSealRule, FactStatus.and_eq_established_iff]

/-- 第 48 条进出境邮袋监管与邮政企业路单/事先通知义务输入。 -/
@[legal_model] structure MailbagSupervisionInput where
  acceptedSupervision : FactStatus
  submittedMailWaybill : FactStatus
  priorNotifiedOpenSealTime : FactStatus
  customsDispatchedOnTime : FactStatus

/-- 第 48 条两款依次输出：（1）邮政企业受监管并递交邮件路单合规、（2）国际邮袋开拆封发
事先通知与海关按时派员到场监管查验双边义务合规。 -/
@[legal_model] def mailbagSupervisionRule :
    LegalModel (MailbagSupervisionInput → FactStatus × FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 48 "1"
       "进出境邮袋的装卸、转运和过境，应当接受海关监管。邮政企业应当向海关递交邮件路单。"
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 48 "2"
          "邮政企业应当将开拆及封发国际邮袋的时间事先通知海关，海关应当按时派员到场监管查验。",
          .relatedProvision, "第48条第2款规定邮政企业事先通知与海关按时派员查验的双边程序。"⟩]
     methods := [.literal]
     conclusion := "进出境邮袋装卸转运过境须接受监管并递交邮件路单；开拆封发须由邮政企业事先通知并由海关按时派员到场监管查验。"
     scopeNote := "仅规制国际邮袋监管衔接程序，不替代单个邮件放行要求（第49条）。"
     externalFacts := ["邮袋装卸转运过境是否接受监管、是否递交邮件路单、是否事先通知开拆封发时间、海关是否按时派员到场。"] },
   fun i =>
     (i.acceptedSupervision.and i.submittedMailWaybill,
      i.priorNotifiedOpenSealTime.and i.customsDispatchedOnTime)⟩

theorem art48_mailbag_iff (i : MailbagSupervisionInput) :
    (mailbagSupervisionRule.expected i).1 = .established ↔
      i.acceptedSupervision = .established ∧ i.submittedMailWaybill = .established := by
  simp [mailbagSupervisionRule, FactStatus.and_eq_established_iff]

/-- 第 49 条：邮运进出境物品须经海关查验且放行后，有关经营单位方可投递或者交付。 -/
@[legal_model] def postalDeliveryReleaseRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 49 "1"
       "邮运进出境的物品，经海关查验放行后，有关经营单位方可投递或者交付。"
     methods := [.literal]
     conclusion := "海关查验并放行是有关经营单位投递或交付邮运进出境物品的前置条件。"
     scopeNote := "未经查验放行即先行投递或交付的，违反本条规定。"
     externalFacts := ["邮运物品是否经海关查验、是否已由海关放行。"] },
   fun inspectedByCustoms releasedByCustoms =>
     inspectedByCustoms.and releasedByCustoms⟩

theorem art49_postalDelivery_iff (i r : FactStatus) :
    postalDeliveryReleaseRule.expected i r = .established ↔
      i = .established ∧ r = .established := by
  simp [postalDeliveryReleaseRule, FactStatus.and_eq_established_iff]

/-- 第 50 条暂时免税物品本人复带与过境人员禁留境内输入。 -/
@[legal_model] structure TemporaryArticleInput where
  registeredTempDutyFree : FactStatus
  reCarriedBySelf : FactStatus
  isTransitPassenger : FactStatus
  customsApprovedLeavingInTerritory : FactStatus

/-- 第 50 条两款依次输出：（1）经登记准予暂时免税进出境物品由本人复带合规、（2）过境人员
未经海关批准禁止将其所带物品留在境内（成立表示禁止留境）。 -/
@[legal_model] def temporaryAndTransitArticleRule :
    LegalModel (TemporaryArticleInput → FactStatus × FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 50 "1"
       "经海关登记准予暂时免税进境或者暂时免税出境的物品，应当由本人复带出境或者复带进境。"
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 50 "2"
          "过境人员未经海关批准，不得将其所带物品留在境内。",
          .relatedProvision, "第50条第2款禁止过境人员未经海关批准留存所带物品于境内。"⟩]
     methods := [.literal]
     conclusion := "暂时免税进出境物品强调整体由本人复带出境或进境；过境人员未经海关批准禁止将所带物品留在境内。"
     scopeNote := "不替代第31条暂时进出口货物的六个月复运规则。"
     externalFacts := ["是否经海关登记暂时免税、是否由本人复带、是否为过境人员、是否经海关批准留境。"] },
   fun i =>
     (i.registeredTempDutyFree.not.or i.reCarriedBySelf,
      i.isTransitPassenger.and i.customsApprovedLeavingInTerritory.not)⟩

theorem art50_tempArticle_and_transitBar_iff (i : TemporaryArticleInput) :
    (i.registeredTempDutyFree = .established →
      ((temporaryAndTransitArticleRule.expected i).1 = .established ↔
        i.reCarriedBySelf = .established)) ∧
    ((temporaryAndTransitArticleRule.expected i).2 = .established ↔
      i.isTransitPassenger = .established ∧ i.customsApprovedLeavingInTerritory = .negated) := by
  constructor
  · intro h
    simp [temporaryAndTransitArticleRule, h, FactStatus.not, or_eq_established_iff]
  · simp [temporaryAndTransitArticleRule, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第 51 条准用第 30 条处理的四类进出境物品情形输入。 -/
@[legal_model] structure UnclaimedArticleDisposalInput where
  declaredAbandonedByOwner : FactStatus
  overdueFormalities : FactStatus
  unclaimed : FactStatus
  inboundPostalUndeliverable : FactStatus
  inboundPostalUnreturnable : FactStatus

/-- 第 51 条：声明放弃、逾期未办手续、无人认领，或“无法投递且无法退回”的进境邮递物品，
任一情形满足即由海关依照第 30 条规定处理。 -/
@[legal_model] def articleArt30CrossRefRule :
    LegalModel (UnclaimedArticleDisposalInput → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 51 "1"
       "进出境物品所有人声明放弃的物品、在海关规定期限内未办理海关手续或者无人认领的物品，以及无法投递又无法退回的进境邮递物品，由海关依照本法第三十条的规定处理。"
     methods := [.literal]
     conclusion := "声明放弃、逾期未办手续、无人认领三类独立触发准用第30条处理；进境邮递物品则须同时满足无法投递与无法退回两项条件。"
     scopeNote := "具体变卖、扣费、发还或上缴国库效果按第30条对应款项执行。"
     externalFacts := ["所有人是否声明放弃、是否逾期未办手续、是否无人认领、进境邮递物品是否同时无法投递且无法退回。"] },
   fun i =>
     i.declaredAbandonedByOwner.or
       (i.overdueFormalities.or
         (i.unclaimed.or (i.inboundPostalUndeliverable.and i.inboundPostalUnreturnable)))⟩

/-- 第 51 条邮递物品双要件不可缺一定理：进境邮递物品虽无法投递但仍可退回原寄地时，
不得依据第 51 条准用第 30 条予以变卖处理。 -/
theorem art51_postal_returnable_not_disposed :
    articleArt30CrossRefRule.expected ⟨.negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    articleArt30CrossRefRule.expected ⟨.negated, .negated, .negated, .established, .established⟩ = .established := by
  exact ⟨rfl, rfl⟩

/-- 第 52 条：享有外交特权和豁免的外国机构或人员的公务/自用物品进出境适用专门法律法规。 -/
@[legal_model] def diplomaticArticlePrivilegeRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 52 "1"
       "享有外交特权和豁免的外国机构或者人员的公务用品或者自用物品进出境，依照有关法律、行政法规的规定办理。"
     methods := [.literal]
     conclusion := "享有外交特权豁免的外国机构或人员进出境公务用品或自用物品，转依有关外交特权与豁免法律、行政法规办理。"
     scopeNote := "非公务且非自用的商业货物不适用本条外交物品通道。"
     externalFacts := ["主体是否享有外交特权和豁免、是否属公务用品、是否属自用物品。"] },
   fun enjoysDiplomaticImmunity isOfficialSupply isPersonalUse =>
     enjoysDiplomaticImmunity.and (isOfficialSupply.or isPersonalUse)⟩

theorem art52_diplomaticPrivilege_iff (d o p : FactStatus) :
    diplomaticArticlePrivilegeRule.expected d o p = .established ↔
      d = .established ∧ (o = .established ∨ p = .established) := by
  simp [diplomaticArticlePrivilegeRule, FactStatus.and_eq_established_iff, or_eq_established_iff]

/-! ## 第五十三条至第五十九条：关税征收、纳税人、完税价格算术与减免税体系 -/

/-- 第 53 条：准许进出口的货物或进出境物品，由海关依法征收关税。 -/
@[legal_model] def tariffLevyScopeRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 53 "1"
       "准许进出口的货物、进出境物品，由海关依法征收关税。"
     methods := [.literal]
     conclusion := "国家准许进出口的货物与进出境物品落入海关依法征收关税范围；禁止进出口货品不属合法准许征税对象。"
     scopeNote := "具体是否减免税另依第56至59条判断。"
     externalFacts := ["货物或物品是否获准许进出境、是否具备依法征税前提。"] },
   fun permittedImportExport lawfulTariffBasis =>
     permittedImportExport.and lawfulTariffBasis⟩

theorem art53_tariffLevy_iff (p l : FactStatus) :
    tariffLevyScopeRule.expected p l = .established ↔ p = .established ∧ l = .established := by
  simp [tariffLevyScopeRule, FactStatus.and_eq_established_iff]

/-- 第 54 条法定关税纳税义务人三类主体枚举。 -/
@[legal_model, legal_non_action] inductive TariffTaxpayerRole where
  | importConsignee
  | exportConsignor
  | articleOwner
  | unrelatedThirdParty
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非第54条法定三类关税纳税义务人的外部第三人标记"] TariffTaxpayerRole.unrelatedThirdParty

@[legal_model] def tariffTaxpayerRoles : LegalModel (List TariffTaxpayerRole) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 54 "1"
       "进口货物的收货人、出口货物的发货人、进出境物品的所有人，是关税的纳税义务人。"
     methods := [.literal]
     conclusion := "第54条将关税纳税义务人明确限定为进口货物收货人、出口货物发货人与进出境物品所有人三类。"
     scopeNote := "报关企业以自己名义报关时的等同责任另由第10条第2款衔接。" },
   [.importConsignee, .exportConsignor, .articleOwner]⟩

@[legal_model] def tariffTaxpayerRoleTerms :
    LegalModel.EnumerationMapping tariffTaxpayerRoles where
  entries :=
    [("进口货物的收货人", [.importConsignee]),
     ("出口货物的发货人", [.exportConsignor]),
     ("进出境物品的所有人", [.articleOwner])]

@[legal_model] def isTariffTaxpayerRule : LegalModel (TariffTaxpayerRole → FactStatus) :=
  ⟨{ tariffTaxpayerRoles.reading with
     conclusion := "仅法定三类主体直接构成本条关税纳税义务人。"
     scopeNote := "不替代担保人依第69条承担的担保责任或保管人依第38条第3款承担的纳税义务。"
     externalFacts := ["当事人在本次进出口或进出境关系中的法律角色。"] },
   fun
     | .unrelatedThirdParty => .negated
     | _ => .established⟩

theorem art54_taxpayer_iff (r : TariffTaxpayerRole) :
    isTariffTaxpayerRule.expected r = .established ↔
      r = .importConsignee ∨ r = .exportConsignor ∨ r = .articleOwner := by
  cases r <;> simp [isTariffTaxpayerRule]

/-- 第 55 条进出口货物完税价格精确算术输入（所有金额均以整数人民币“分”计，零浮点误差）。 -/
@[legal_model] structure DutiableValueInput where
  isExport : Bool
  transactionValueDeterminable : FactStatus
  goodsPriceFen : Nat
  transportAndRelatedFen : Nat
  insuranceFen : Nat
  includedExportDutyFen : Nat

/-- 第 55 条完税价格构成规则（精确整数分，返回 `Option Nat`）：
- 成交价格不可确定或未明时返回 `none`（转由海关依法估定）；
- 进口货物：`货价 + 起卸前运输及相关费用 + 保险费`（CIF）；
- 出口货物：`货价 + 装载前运输及相关费用 + 保险费 - 其中包含的出口关税税额`（若待扣出口关税超过
  含税总额则数据无效返回 `none`）。 -/
@[legal_model] def dutiableValueRule : LegalModel (DutiableValueInput → Option Nat) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 55 "2"
       "进口货物的完税价格包括货物的货价、货物运抵中华人民共和国境内输入地点起卸前的运输及其相关费用、保险费；出口货物的完税价格包括货物的货价、货物运至中华人民共和国境内输出地点装载前的运输及其相关费用、保险费，但是其中包含的出口关税税额，应当予以扣除。"
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 55 "1"
          "进出口货物的完税价格，由海关以该货物的成交价格为基础审查确定。成交价格不能确定时，完税价格由海关依法估定。",
          .relatedProvision, "第55条第1款规定以成交价格为基础确定完税价格，不能确定时依法估定。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 55 "3"
          "进出境物品的完税价格，由海关依法确定。",
          .relatedProvision, "第55条第3款规定进出境物品完税价格由海关依法确定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "成交价格可确定时，进口完税价格为货价加起卸前运保费，出口完税价格为货价加装载前运保费并扣除内含出口关税；成交价格无法确定时转入海关依法估定，且不受第28条第2款通关免验阻断。"
     scopeNote := "以人民币整数分精确计算；海关依法估定时的具体估价方法见配套估价规定。"
     externalFacts := ["进出方向、成交价格是否可确定、货价、法定节点前运保费及出口价中内含的出口关税额。"] },
   fun i =>
     if i.transactionValueDeterminable = .established then
       let gross := i.goodsPriceFen + i.transportAndRelatedFen + i.insuranceFen
       if i.isExport then
         if i.includedExportDutyFen ≤ gross then some (gross - i.includedExportDutyFen)
         else none
       else some gross
     else none⟩

/-- 第 55 条进出口完税价格精确算术与出口关税扣除定理：
同等货价与运保费下，若含税出口总价包含正数出口关税 `d > 0`（且不超总额），则出口完税价格
严格低于对应进口完税价格，差额精确等于所含出口关税 `d`。 -/
theorem art55_import_vs_export_dutiable_value (p t ins d : Nat) (hpos : 0 < d)
    (hle : d ≤ p + t + ins) :
    dutiableValueRule.expected ⟨false, .established, p, t, ins, d⟩ = some (p + t + ins) ∧
    dutiableValueRule.expected ⟨true, .established, p, t, ins, d⟩ = some (p + t + ins - d) ∧
    p + t + ins - d < p + t + ins := by
  refine ⟨rfl, ?_, by omega⟩
  simp [dutiableValueRule, hle]

/-- 第 56 条六类法定减征或免征关税情形枚举。 -/
@[legal_model, legal_non_action] inductive StatutoryTariffExemption where
  | valuelessAdsAndSamples
  | foreignGovOrIntlOrgFreeGift
  | damagedOrLostBeforeRelease
  | articlesWithinPrescribedLimit
  | otherLawExemptGoodsOrArticles
  | intlTreatyExemptGoodsOrArticles
  | noneOfListed
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不属于第56条六类法定减免税情形的普通应税项标记"] StatutoryTariffExemption.noneOfListed

@[legal_model] def statutoryTariffExemptions : LegalModel (List StatutoryTariffExemption) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 56 "1"
       "下列进出口货物、进出境物品，减征或者免征关税："
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 56 "1.1"
          "（一）无商业价值的广告品和货样；", .relatedProvision, "第56条第1款第1项。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 56 "1.2"
          "（二）外国政府、国际组织无偿赠送的物资；", .relatedProvision, "第56条第1款第2项。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 56 "1.3"
          "（三）在海关放行前遭受损坏或者损失的货物；", .relatedProvision, "第56条第1款第3项。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 56 "1.4"
          "（四）规定数额以内的物品；", .relatedProvision, "第56条第1款第4项。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 56 "1.5"
          "（五）法律规定减征、免征关税的其他货物、物品；", .relatedProvision, "第56条第1款第5项。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 56 "1.6"
          "（六）中华人民共和国缔结或者参加的国际条约规定减征、免征关税的货物、物品。", .relatedProvision, "第56条第1款第6项。"⟩]
     methods := [.literal]
     conclusion := "第56条封闭列举六类法定减征或免征关税的货物与物品，其中第3项严格以海关放行前受损或灭失为时间界线。"
     scopeNote := "特定减免税与临时减免税另见第57、58条。" },
   [.valuelessAdsAndSamples, .foreignGovOrIntlOrgFreeGift, .damagedOrLostBeforeRelease,
    .articlesWithinPrescribedLimit, .otherLawExemptGoodsOrArticles,
    .intlTreatyExemptGoodsOrArticles]⟩

@[legal_model] def statutoryTariffExemptionTerms :
    LegalModel.EnumerationMapping statutoryTariffExemptions where
  entries :=
    [("无商业价值的广告品和货样", [.valuelessAdsAndSamples]),
     ("外国政府、国际组织无偿赠送的物资", [.foreignGovOrIntlOrgFreeGift]),
     ("在海关放行前遭受损坏或者损失的货物", [.damagedOrLostBeforeRelease]),
     ("规定数额以内的物品", [.articlesWithinPrescribedLimit]),
     ("法律规定减征、免征关税的其他货物、物品", [.otherLawExemptGoodsOrArticles]),
     ("中华人民共和国缔结或者参加的国际条约规定减征、免征关税的货物、物品", [.intlTreatyExemptGoodsOrArticles])]

/-- 第 56 条：判定货物或物品是否享有法定减免税资格（对于第 3 项须确认损害发生于海关放行前）。 -/
@[legal_model] def statutoryExemptionRule :
    LegalModel (StatutoryTariffExemption → FactStatus → FactStatus) :=
  ⟨{ statutoryTariffExemptions.reading with
     conclusion := "六类法定情形均触发减征或免征关税；其中损坏损失货物仅限于海关放行前发生，放行后受损不适用第56条第3项。"
     scopeNote := "具体是全免还是按损毁比例减征，由配套规则核定。"
     externalFacts := ["减免税事由类别、若属损坏或损失则是否发生在海关放行前。"] },
   fun cat damagedBeforeRelease =>
     match cat with
     | .noneOfListed => .negated
     | .damagedOrLostBeforeRelease => damagedBeforeRelease
     | _ => .established⟩

theorem art56_postReleaseDamage_excluded :
    statutoryExemptionRule.expected .damagedOrLostBeforeRelease .negated = .negated ∧
    statutoryExemptionRule.expected .damagedOrLostBeforeRelease .established = .established := by
  exact ⟨rfl, rfl⟩

/-- 第 57 条特定减免税及移作他用双要件限制输入。 -/
@[legal_model] structure SpecificExemptionInput where
  specificRegion : FactStatus
  specificEnterprise : FactStatus
  specificPurpose : FactStatus
  compliesWithStateCouncilScope : FactStatus
  divertedToOtherUse : FactStatus
  customsApprovedDiversion : FactStatus
  backTariffPaid : FactStatus

/-- 第 57 条两款依次输出：（1）符合国务院规定范围的特定减免税资格、（2）特定减免税进口货物
移作他用时是否被禁止（成立表示构成非法移作他用：移作他用且未同时获海关核准并补缴关税）。 -/
@[legal_model] def specificExemptionRule :
    LegalModel (SpecificExemptionInput → FactStatus × FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 57 "2"
       "依照前款规定减征或者免征关税进口的货物，只能用于特定地区、特定企业或者特定用途，未经海关核准并补缴关税，不得移作他用。"
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 57 "1"
          "特定地区、特定企业或者有特定用途的进出口货物，可以减征或者免征关税。特定减税或者免税的范围和办法由国务院规定。",
          .relatedProvision, "第57条第1款规定特定地区、企业、用途减免税及其国务院范围授权。"⟩]
     methods := [.literal]
     conclusion := "特定减免税限于国务院规定范围内的特定地区、特定企业或特定用途；减免税进口货物移作他用须同时经海关核准并补缴关税，缺一不可。"
     scopeNote := "擅自销售特定减免税货物逃避监管的走私责任见第82条第1款第2项。"
     externalFacts := ["是否属特定地区企业或用途、是否符合国务院范围办法、是否移作他用、是否经海关核准、是否补缴关税。"] },
   fun i =>
     let eligible :=
       (i.specificRegion.or (i.specificEnterprise.or i.specificPurpose)).and
         i.compliesWithStateCouncilScope
     let diversionBarred :=
       i.divertedToOtherUse.and (i.customsApprovedDiversion.and i.backTariffPaid).not
     (eligible, diversionBarred)⟩

theorem art57_diversion_requires_approval_and_backPayment (i : SpecificExemptionInput)
    (hDiv : i.divertedToOtherUse = .established) :
    (specificExemptionRule.expected i).2 = .negated ↔
      i.customsApprovedDiversion = .established ∧ i.backTariffPaid = .established := by
  simp only [specificExemptionRule, hDiv, FactStatus.established_and]
  cases i.customsApprovedDiversion <;> cases i.backTariffPaid <;> decide

/-- 第 58 条临时减免税专属国务院决定权。 -/
@[legal_model] def adHocExemptionAuthorityRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 58 "1"
       "本法第五十六条、第五十七条第一款规定范围以外的临时减征或者免征关税，由国务院决定。"
     methods := [.literal]
     conclusion := "超出第56条和第57条第1款范围的临时减征或免征关税，唯由国务院享有决定权。"
     scopeNote := "地方政府或海关无权在法定与特定减免税范围外自行设立临时减免税。"
     externalFacts := ["是否超出第56条及第57条第1款范围、是否由国务院作出决定。"] },
   fun outsideArts56And57 decidedByStateCouncil =>
     outsideArts56And57.and decidedByStateCouncil⟩

theorem art58_adHocExemption_requires_stateCouncil (o d : FactStatus) :
    adHocExemptionAuthorityRule.expected o d = .established ↔
      o = .established ∧ d = .established := by
  simp [adHocExemptionAuthorityRule, FactStatus.and_eq_established_iff]

/-- 第 59 条暂时进出境货物与特准进口保税货物暂免纳税输入（保证金与税额以整数分计）。 -/
@[legal_model] structure TempDutyDeferralInput where
  isTempImportExportOrSpecialBonded : FactStatus
  taxDueFen : Nat
  depositPaidFen : Nat
  guaranteeProvided : FactStatus

/-- 第 59 条：暂进出货物或特准进口保税货物，向海关缴纳相当于税款的保证金（`depositPaidFen ≥ taxDueFen`）
或者提供担保后，准予暂时免纳关税。 -/
@[legal_model] def tempDutyDeferralRule : LegalModel (TempDutyDeferralInput → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 59 "1"
       "暂时进口或者暂时出口的货物，以及特准进口的保税货物，在货物收发货人向海关缴纳相当于税款的保证金或者提供担保后，准予暂时免纳关税。"
     methods := [.literal]
     conclusion := "暂时进出境货物及特准进口保税货物，以缴纳不低于应纳税款的保证金或提供有效担保为条件，准予暂时免纳关税。"
     scopeNote := "保证金不足额且未提供担保时不满足本条暂免纳税条件。"
     externalFacts := ["是否属暂进出货物或特准进口保税货物、应纳税款数额、已缴保证金数额、是否提供担保。"] },
   fun i =>
     i.isTempImportExportOrSpecialBonded.and
       ((FactStatus.ofBool (decide (i.depositPaidFen ≥ i.taxDueFen))).or i.guaranteeProvided)⟩

theorem art59_tempDeferral_iff (i : TempDutyDeferralInput) :
    tempDutyDeferralRule.expected i = .established ↔
      i.isTempImportExportOrSpecialBonded = .established ∧
      (i.depositPaidFen ≥ i.taxDueFen ∨ i.guaranteeProvided = .established) := by
  by_cases h : i.depositPaidFen ≥ i.taxDueFen <;>
    simp [tempDutyDeferralRule, h, FactStatus.ofBool, FactStatus.and_eq_established_iff,
      or_eq_established_iff]

/-! ## 第六十条至第六十五条、第七十条：缴税强制执行、税收保全、补追退税与争议门控 -/

/-- 第 60 条第 1 款“超过三个月仍未缴纳”起算锚点两读：
- `fromNoticeDate`：自填发税款缴款书之日起算三个公历月；
- `fromPaymentDeadline`：自 15 日缴税期届满之日起算三个公历月。 -/
@[legal_model, legal_non_action] inductive Art60ForceStartAnchor where
  | fromNoticeDate
  | fromPaymentDeadline
  deriving DecidableEq, Repr

@[legal_model] def art60ForceStartAnchors : LegalModel (List Art60ForceStartAnchor) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 60 "1"
       "进出口货物的纳税义务人，应当自海关填发税款缴款书之日起十五日内缴纳税款；逾期缴纳的，由海关征收滞纳金。纳税义务人、担保人超过三个月仍未缴纳的，经直属海关关长或者其授权的隶属海关关长批准，海关可以采取下列强制措施："
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 60 "1.1"
          "（一）书面通知其开户银行或者其他金融机构从其存款中扣缴税款；", .relatedProvision, "第60条第1款第1项存款扣缴。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 60 "1.2"
          "（二）将应税货物依法变卖，以变卖所得抵缴税款；", .relatedProvision, "第60条第1款第2项变卖应税货物抵缴。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 60 "1.3"
          "（三）扣留并依法变卖其价值相当于应纳税款的货物或者其他财产，以变卖所得抵缴税款。", .relatedProvision, "第60条第1款第3项扣留并变卖等值财产抵缴。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第60条第1款未明示“超过三个月”究竟自填发税款缴款书日起算还是自15日缴税期届满日起算，两种解释均在文义射程内且存在15日分歧窗口。"
     scopeNote := "同时并列保留两种起算口径供法学复核，不隐藏起算点歧义。" },
   [.fromNoticeDate, .fromPaymentDeadline]⟩

@[legal_model] def art60ForceStartAnchorTerms :
    LegalModel.EnumerationMapping art60ForceStartAnchors where
  entries :=
    [("自海关填发税款缴款书之日起", [.fromNoticeDate]),
     ("超过三个月仍未缴纳", [.fromPaymentDeadline])]

/-- 第 60 条关税缴纳、滞纳金、强制执行及物品放行前缴税输入。 -/
@[legal_model] structure TariffPaymentEnforcementInput where
  anchorMode : Art60ForceStartAnchor
  noticeDate : Ymd
  checkDate : Ymd
  taxPaid : FactStatus
  directorApproved : FactStatus
  unpaidLateSurcharge : FactStatus
  isArticleTaxpayer : FactStatus
  articlePaidBeforeRelease : FactStatus

/-- 第 60 条三款依次输出：
1. 货物 15 日逾期触发滞纳金（`checkDate` 超过 `noticeDate + 15日` 且仍未缴税）；
2. 超过 3 个公历月仍未缴且经关长批准触发三项强制执行权；
3. 采取强制措施时对未缴纳滞纳金同时强制执行（第 2 款）；
4. 进出境物品放行前缴税合规（第 3 款）。 -/
@[legal_model] def tariffPaymentEnforcementRule :
    LegalModel (TariffPaymentEnforcementInput → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ art60ForceStartAnchors.reading with
     supporting := art60ForceStartAnchors.reading.supporting ++
       [⟨personalArticleLimitRule.reading.source.atPosition 60 "2"
          "海关采取强制措施时，对前款所列纳税义务人、担保人未缴纳的滞纳金同时强制执行。",
          .relatedProvision, "第60条第2款明文授权对未缴滞纳金同时强制执行。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 60 "3"
          "进出境物品的纳税义务人，应当在物品放行前缴纳税款。",
          .relatedProvision, "第60条第3款规定进出境物品纳税义务人须在放行前缴税。"⟩]
     methods := [.literal, .systematic]
     conclusion := "进出口货物须自填发税款缴款书起15日内缴税，逾期征滞纳金；超过3个公历月未缴并经关长批准可强制扣缴或变卖抵缴，并同时强制执行滞纳金；进出境物品须在放行前缴税。"
     scopeNote := "15日按精确日历加15日计算，3个月按精确公历月计算；不含节假日顺延。"
     externalFacts := ["三个月起算口径、税款缴款书填发日、核查日、是否已缴税、关长批准、是否存在未缴滞纳金及物品放行前缴税情况。"] },
   fun i =>
     let due15? := i.noticeDate.addDays? 15
     let within15 := withinCalendarWindow i.noticeDate i.checkDate due15?
     let lateFeeDue := within15.not.and i.taxPaid.not
     let forceAnchor? : Option Ymd :=
       match i.anchorMode with
       | .fromNoticeDate => some i.noticeDate
       | .fromPaymentDeadline => due15?
     let forceDeadline? : Option Ymd := forceAnchor?.bind (fun a => a.addMonthsClamped? 3)
     let withinForceWait : FactStatus :=
       match forceAnchor? with
       | none => .undetermined
       | some _ =>
         if i.noticeDate.valid && i.checkDate.valid && i.noticeDate.le i.checkDate then
           match forceDeadline? with
           | none => .undetermined
           | some stop => if stop.valid then .ofBool (i.checkDate.le stop) else .undetermined
         else .undetermined
     let canForce := withinForceWait.not.and (i.taxPaid.not.and i.directorApproved)
     let coExecuteSurcharge := canForce.and i.unpaidLateSurcharge
     let articleOk := i.isArticleTaxpayer.not.or i.articlePaidBeforeRelease
     (lateFeeDue, canForce, coExecuteSurcharge, articleOk)⟩

/-- 第 60 条第 1 款“超过三个月”起算锚点 15 日分歧定理：
以 2024-03-01 填发税款缴款书（15 日届满日为 2024-03-16）为例，于 2024-06-05 核查且税款未缴、
关长已批准时：
- 按填发日起算（截止 2024-06-01）：2024-06-05 已超过三个月，允许强制执行；
- 按 15 日期满日起算（截止 2024-06-16）：2024-06-05 尚未超过三个月，不得强制执行。 -/
theorem art60_threeMonth_anchor_divergence :
    let dNotice : Ymd := ⟨2024, 3, 1⟩
    let dCheck : Ymd := ⟨2024, 6, 5⟩
    let fromNotice (p : Ymd × Ymd) : Prop :=
      (tariffPaymentEnforcementRule.expected
        ⟨.fromNoticeDate, p.1, p.2, .negated, .established, .established, .negated, .negated⟩).2.1 =
        .established
    let fromDeadline (p : Ymd × Ymd) : Prop :=
      (tariffPaymentEnforcementRule.expected
        ⟨.fromPaymentDeadline, p.1, p.2, .negated, .established, .established, .negated, .negated⟩).2.1 =
        .established
    DisagreeOn (fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.le p.2 = true) fromNotice fromDeadline ∧
    (tariffPaymentEnforcementRule.expected
      ⟨.fromNoticeDate, dNotice, dCheck, .negated, .established, .established, .negated, .negated⟩).2.1 =
      .established ∧
    (tariffPaymentEnforcementRule.expected
      ⟨.fromPaymentDeadline, dNotice, dCheck, .negated, .established, .established, .negated, .negated⟩).2.1 =
      .negated := by
  refine ⟨⟨(⟨2024, 3, 1⟩, ⟨2024, 6, 5⟩), ?_, Or.inl ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> decide

/-- 第 61 条税收保全、期满即转强制抵缴及国家赔偿输入。 -/
@[legal_model] structure TaxPreservationInput where
  noticeDate : Ymd
  checkDate : Ymd
  obviousAssetFlightSigns : FactStatus
  taxpayerCanProvideGuarantee : FactStatus
  directorApprovedPreservation : FactStatus
  preservationInPlace : FactStatus
  taxPaidWithinPeriod : FactStatus
  directorApprovedConversion : FactStatus
  preservationImproper : FactStatus
  customsFailedImmediateLift : FactStatus
  taxpayerSufferedLoss : FactStatus

/-- 第 61 条三款依次输出：
1. 15 日缴税期内启动税收保全（暂停支付存款或扣留等值货物财产）权（第 1 款）；
2. 期满仍未缴税时经关长批准即转扣缴或变卖抵缴税款权（第 2 款后段，无需等待 3 个月，且原文仅
   列明抵缴税款而未如第 60 条第 2 款明列滞纳金同时强制执行）；
3. 纳税人期内缴税触发的立即解除保全义务（第 2 款前段）；
4. 不当保全或期内缴税未立即解除致损时的国家赔偿责任（第 3 款）。 -/
@[legal_model] def taxPreservationRule :
    LegalModel (TaxPreservationInput → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 61 "1"
       "进出口货物的纳税义务人在规定的纳税期限内有明显的转移、藏匿其应税货物以及其他财产迹象的，海关可以责令纳税义务人提供担保；纳税义务人不能提供纳税担保的，经直属海关关长或者其授权的隶属海关关长批准，海关可以采取下列税收保全措施："
     supporting :=
       [⟨personalArticleLimitRule.reading.source.atPosition 61 "1.1"
          "（一）书面通知纳税义务人开户银行或者其他金融机构暂停支付纳税义务人相当于应纳税款的存款；",
          .relatedProvision, "第61条第1款第1项暂停支付等额存款。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 61 "1.2"
          "（二）扣留纳税义务人价值相当于应纳税款的货物或者其他财产。",
          .relatedProvision, "第61条第1款第2项扣留等值货物或其他财产。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 61 "2"
          "纳税义务人在规定的纳税期限内缴纳税款的，海关必须立即解除税收保全措施；期限届满仍未缴纳税款的，经直属海关关长或者其授权的隶属海关关长批准，海关可以书面通知纳税义务人开户银行或者其他金融机构从其暂停支付的存款中扣缴税款，或者依法变卖所扣留的货物或者其他财产，以变卖所得抵缴税款。",
          .relatedProvision, "第61条第2款规定期内缴税立即解除及期满未缴即转扣缴变卖。"⟩,
        ⟨personalArticleLimitRule.reading.source.atPosition 61 "3"
          "采取税收保全措施不当，或者纳税义务人在规定期限内已缴纳税款，海关未立即解除税收保全措施，致使纳税义务人的合法权益受到损失的，海关应当依法承担赔偿责任。",
          .relatedProvision, "第61条第3款规定不当保全及未立即解除致损的赔偿责任。"⟩]
     methods := [.literal, .systematic]
     conclusion := "税收保全须处于15日纳税期内、有明显转移藏匿迹象、不能提供担保并经关长批准；期满第16日仍未缴税的，经关长批准可即时扣缴或变卖抵缴税款而无须等待第60条的3个月期间；期内缴税须立即解除，不当保全或未立即解除致损须依法赔偿。"
     scopeNote := "第61条第2款与第92条第1款扣留物禁处规则的条文张力对照见法律责任模块。"
     externalFacts := ["缴款书填发日、核查日、转移藏匿迹象、提供担保能力、两阶段关长批准、是否在保全状态、期内是否缴税、是否不当保全或未立即解除致损。"] },
   fun i =>
     let within15 := withinCalendarWindow i.noticeDate i.checkDate (i.noticeDate.addDays? 15)
     let canPreserve :=
       within15.and
         (i.obviousAssetFlightSigns.and
           (i.taxpayerCanProvideGuarantee.not.and i.directorApprovedPreservation))
     let canImmediateConvert :=
       within15.not.and
         (i.preservationInPlace.and
           (i.taxPaidWithinPeriod.not.and i.directorApprovedConversion))
     let mustLiftImmediately := i.preservationInPlace.and i.taxPaidWithinPeriod
     let compensationDue :=
       (i.preservationImproper.or (i.taxPaidWithinPeriod.and i.customsFailedImmediateLift)).and
         i.taxpayerSufferedLoss
     (canPreserve, canImmediateConvert, mustLiftImmediately, compensationDue)⟩

/-- 第 61 条第 2 款 vs 第 60 条第 1 款期满即时转强制执行对比定理（有意阶梯设计）：
2024-03-01 填发税款缴款书，15 日届满次日即 2024-03-17 仍未缴税时：
- 未被采取税收保全的一般逾期纳税人（第 60 条），两种锚点均不得实施强制变卖；
- 已被依法采取税收保全的纳税人（第 61 条第 2 款），经关长批准可于 2024-03-17 即时扣缴或变卖抵缴。 -/
theorem art61_vs_art60_immediate_conversion_asymmetry :
    let dNotice : Ymd := ⟨2024, 3, 1⟩
    let day16 : Ymd := ⟨2024, 3, 17⟩
    (tariffPaymentEnforcementRule.expected
      ⟨.fromNoticeDate, dNotice, day16, .negated, .established, .established, .negated, .negated⟩).2.1 =
      .negated ∧
    (tariffPaymentEnforcementRule.expected
      ⟨.fromPaymentDeadline, dNotice, day16, .negated, .established, .established, .negated, .negated⟩).2.1 =
      .negated ∧
    (taxPreservationRule.expected
      ⟨dNotice, day16, .established, .negated, .established, .established, .negated, .established,
       .negated, .negated, .negated⟩).2.1 = .established := by
  exact ⟨by decide, by decide, by decide⟩

/-- 第 62 条补征（1 年）与追征（3 年）双起算锚点口径：
当“缴纳税款之日”与“货物、物品放行之日”不一致（如担保先放行后缴税）时，区分以放行日起算还是以缴税日起算。 -/
@[legal_model, legal_non_action] inductive BackCollectionAnchor where
  | fromReleaseDate
  | fromPaymentDate
  deriving DecidableEq, Repr

@[legal_model] def backCollectionAnchors : LegalModel (List BackCollectionAnchor) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 62 "1"
       "进出口货物、进出境物品放行后，海关发现少征或者漏征税款，应当自缴纳税款或者货物、物品放行之日起一年内，向纳税义务人补征。因纳税义务人违反规定而造成的少征或者漏征，海关在三年以内可以追征。"
     methods := [.literal]
     conclusion := "第62条并列写出“自缴纳税款或者货物、物品放行之日起”，在放行日与缴税日分离的实务场景中产生两个可选起算锚点。"
     scopeNote := "第2句“三年以内可以追征”未重述起算日，模型采用同一锚点并显性提示法学复核。" },
   [.fromReleaseDate, .fromPaymentDate]⟩

@[legal_model] def backCollectionAnchorTerms :
    LegalModel.EnumerationMapping backCollectionAnchors where
  entries :=
    [("货物、物品放行之日", [.fromReleaseDate]),
     ("缴纳税款", [.fromPaymentDate])]

/-- 第 62 条补征/追征输入。 -/
@[legal_model] structure BackCollectionInput where
  anchorMode : BackCollectionAnchor
  releaseDate : Ymd
  paymentDate : Ymd
  discoveryDate : Ymd
  causedByTaxpayerViolation : FactStatus

/-- 第 62 条：输出 `(ordinaryOneYearBackCollect, violationThreeYearRecover)`。 -/
@[legal_model] def backCollectionRule :
    LegalModel (BackCollectionInput → FactStatus × FactStatus) :=
  ⟨{ backCollectionAnchors.reading with
     conclusion := "一般少征漏征须在放行或缴税起1个公历年内补征；因纳税义务人违反规定造成的少征漏征可在3个公历年内追征。"
     scopeNote := "不替代《关税法》第47条走私无限期追征的新法规则，忠实建模2021版《海关法》第62条。"
     externalFacts := ["起算锚点口径、放行日、缴税日、海关发现补追日、是否因纳税义务人违反规定造成。"] },
   fun i =>
     let anchor :=
       match i.anchorMode with
       | .fromReleaseDate => i.releaseDate
       | .fromPaymentDate => i.paymentDate
     let within1 := withinCalendarWindow anchor i.discoveryDate (anchor.addYearsClamped? 1)
     let within3 := withinCalendarWindow anchor i.discoveryDate (anchor.addYearsClamped? 3)
     (i.causedByTaxpayerViolation.not.and within1,
      i.causedByTaxpayerViolation.and within3)⟩

/-- 第 62 条双起算锚点分歧定理：担保放行于 2024-01-10、税款于 2024-03-20 缴纳的货物，
海关在 2025-02-15 发现非违章少征时：以放行日起算已超 1 年不得补征，以缴税日起算仍在 1 年内可以补征。
同时证出违章情形下 2026-06-01 仍在 3 年追征期内而一般 1 年补征已过期。 -/
theorem art62_dual_anchor_divergence :
    let dRel : Ymd := ⟨2024, 1, 10⟩
    let dPay : Ymd := ⟨2024, 3, 20⟩
    let dCheck : Ymd := ⟨2025, 2, 15⟩
    let byRelease (p : Ymd × Ymd × Ymd) : Prop :=
      (backCollectionRule.expected ⟨.fromReleaseDate, p.1, p.2.1, p.2.2, .negated⟩).1 = .established
    let byPayment (p : Ymd × Ymd × Ymd) : Prop :=
      (backCollectionRule.expected ⟨.fromPaymentDate, p.1, p.2.1, p.2.2, .negated⟩).1 = .established
    DisagreeOn (fun p => p.1.valid = true ∧ p.2.1.valid = true ∧ p.2.2.valid = true ∧
      p.1.le p.2.2 = true ∧ p.2.1.le p.2.2 = true) byRelease byPayment ∧
    (backCollectionRule.expected ⟨.fromReleaseDate, dRel, dPay, dCheck, .negated⟩).1 = .negated ∧
    (backCollectionRule.expected ⟨.fromPaymentDate, dRel, dPay, dCheck, .negated⟩).1 = .established ∧
    (backCollectionRule.expected ⟨.fromReleaseDate, dRel, dPay, ⟨2026, 6, 1⟩, .established⟩).2 =
      .established := by
  refine ⟨⟨(⟨2024, 1, 10⟩, ⟨2024, 3, 20⟩, ⟨2025, 2, 15⟩), ?_, Or.inr ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩ <;> decide

/-- 第 63 条超 1 年后经纳税人举证触发海关核实多征时的双解释模式。 -/
@[legal_model, legal_non_action] inductive OverpaymentRefundReading where
  | strictClaimCapBarsLatePrompt
  | customsDiscoveryDutyStillActivates
  deriving DecidableEq, Repr

@[legal_model] def overpaymentRefundReadings : LegalModel (List OverpaymentRefundReading) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 63 "1"
       "海关多征的税款，海关发现后应当立即退还；纳税义务人自缴纳税款之日起一年内，可以要求海关退还。"
     methods := [.literal, .systematic]
     conclusion := "第63条对海关自行发现多征未设时间上限，但将纳税义务人要求退还限定于缴税起一年内；超一年后纳税人向海关报告并致海关核实多征的，存在受一年期限阻断与仍触发海关立即退还义务两种读法。"
     scopeNote := "2024-12-01施行的《关税法》第51条已将纳税人申请退还期延至三年，本模型忠实反映2021版《海关法》第63条原文。" },
   [.strictClaimCapBarsLatePrompt, .customsDiscoveryDutyStillActivates]⟩

@[legal_model] def overpaymentRefundReadingTerms :
    LegalModel.EnumerationMapping overpaymentRefundReadings where
  entries :=
    [("自缴纳税款之日起一年内，可以要求海关退还", [.strictClaimCapBarsLatePrompt]),
     ("海关发现后应当立即退还", [.customsDiscoveryDutyStillActivates])]

/-- 第 63 条多征税款退还输入。 -/
@[legal_model] structure OverpaymentRefundInput where
  readingMode : OverpaymentRefundReading
  taxOvercollected : FactStatus
  paymentDate : Ymd
  actionDate : Ymd
  customsDiscoveredIndependently : FactStatus
  taxpayerClaimedRefund : FactStatus
  customsVerifiedAfterTaxpayerPrompt : FactStatus

/-- 第 63 条：输出 `(customsRefundDuty, taxpayerTimelyClaimRight)`。 -/
@[legal_model] def overpaymentRefundRule :
    LegalModel (OverpaymentRefundInput → FactStatus × FactStatus) :=
  ⟨{ overpaymentRefundReadings.reading with
     conclusion := "海关独立发现多征时无论是否超过一年均负立即退还义务；纳税义务人请求权限于缴税日起一年内；超一年后经纳税人提示使海关核实多征的，依两种读法给出相反退还义务结论。"
     scopeNote := "公历周年日计入一年内，闰年2月29日缴税次年2月28日届满。"
     externalFacts := ["解释读法、是否确属多征税款、缴税日、发现或请求日、海关是否独立发现、纳税人是否提出要求、海关是否在提示后核实多征。"] },
   fun i =>
     let within1 := withinCalendarWindow i.paymentDate i.actionDate (i.paymentDate.addYearsClamped? 1)
     let timelyClaim := i.taxOvercollected.and (i.taxpayerClaimedRefund.and within1)
     let refundDuty :=
       match i.readingMode with
       | .strictClaimCapBarsLatePrompt =>
         (i.taxOvercollected.and i.customsDiscoveredIndependently).or timelyClaim
       | .customsDiscoveryDutyStillActivates =>
         (i.taxOvercollected.and
           (i.customsDiscoveredIndependently.or i.customsVerifiedAfterTaxpayerPrompt)).or
           timelyClaim
     (refundDuty, timelyClaim)⟩

/-- 第 63 条海关无期限发现退还与纳税人一年请求权不对称及双读分歧定理：
2024-01-15 缴税且多征，2025-06-01（超过 1 年）时：
1. 若海关独立发现，两种读法均确认应当立即退还，而纳税人一年请求权已消灭；
2. 若由纳税人提示使海关核实多征，严格期限阻断读法不触发退还，而发现即退读法仍触发退还。 -/
theorem art63_post_year_discovery_divergence :
    let dPay : Ymd := ⟨2024, 1, 15⟩
    let dLate : Ymd := ⟨2025, 6, 1⟩
    let strictDuty (p : Ymd × Ymd) : Prop :=
      (overpaymentRefundRule.expected
        ⟨.strictClaimCapBarsLatePrompt, .established, p.1, p.2, .negated, .established, .established⟩).1 =
        .established
    let openDuty (p : Ymd × Ymd) : Prop :=
      (overpaymentRefundRule.expected
        ⟨.customsDiscoveryDutyStillActivates, .established, p.1, p.2, .negated, .established, .established⟩).1 =
        .established
    DisagreeOn (fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.le p.2 = true) strictDuty openDuty ∧
    overpaymentRefundRule.expected
      ⟨.strictClaimCapBarsLatePrompt, .established, dPay, dLate, .established, .negated, .negated⟩ =
      (.established, .negated) := by
  refine ⟨⟨(⟨2024, 1, 15⟩, ⟨2025, 6, 1⟩), ?_, Or.inr ⟨?_, ?_⟩⟩, ?_⟩ <;> decide

/-- 第 64 条纳税争议“先缴税 + 复议前置”双门控输入。 -/
@[legal_model] structure TaxDisputeGateInput where
  hasTaxDispute : FactStatus
  taxPaid : FactStatus
  reconsiderationDecided : FactStatus
  stillDissatisfiedWithDecision : FactStatus

/-- 第 64 条：依次输出（1）是否满足依法申请行政复议的本条纳税前置条件、（2）是否满足向
人民法院提起行政诉讼的复议前置条件。 -/
@[legal_model] def taxDisputeProceduralGateRule :
    LegalModel (TaxDisputeGateInput → FactStatus × FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 64 "1"
       "纳税义务人同海关发生纳税争议时，应当缴纳税款，并可以依法申请行政复议；对复议决定仍不服的，可以依法向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "按2021版《海关法》第64条原文，纳税争议实行缴纳税款前置与行政复议前置双门控，且条文未像《税收征收管理法》第88条那样并列写入“或者提供相应的担保”；须对复议决定仍不服方可起诉。"
     scopeNote := "2024-12-01施行的《关税法》第66条已删去纳税前置而仅保留向上一级海关复议前置，跨法演进在映射文档注明。"
     externalFacts := ["是否存在纳税争议、是否已缴纳税款、复议决定是否已作出、是否对复议决定仍不服。"] },
   fun i =>
     let canReconsider := i.hasTaxDispute.and i.taxPaid
     let canLitigate :=
       canReconsider.and (i.reconsiderationDecided.and i.stillDissatisfiedWithDecision)
     (canReconsider, canLitigate)⟩

/-- 第 64 条双门控定理：未缴纳税款不得进入本条复议通道；未经复议决定不得直接向人民法院提起诉讼。 -/
theorem art64_double_gate_bars_direct_suit (i : TaxDisputeGateInput) :
    (i.taxPaid = .negated →
      taxDisputeProceduralGateRule.expected i = (.negated, .negated)) ∧
    (i.reconsiderationDecided = .negated →
      (taxDisputeProceduralGateRule.expected i).2 = .negated) := by
  constructor
  · intro h
    simp only [taxDisputeProceduralGateRule, h]
    cases i.hasTaxDispute <;> rfl
  · intro h
    simp only [taxDisputeProceduralGateRule, h]
    cases i.hasTaxDispute.and i.taxPaid <;> rfl

/-- 第 64 条纳税争议双门控对任意原始事实的全称三态充要刻画：
分别锁定复议通道（`.1`：存在纳税争议且已缴税款）与诉讼通道（`.2`：四项事实同时成立）
的肯定、否定与未定边界，排除恒返双否等错接实现。 -/
theorem art64_double_gate_tri_state_iff (i : TaxDisputeGateInput) :
    ((taxDisputeProceduralGateRule.expected i).1 = .established ↔
      i.hasTaxDispute = .established ∧ i.taxPaid = .established) ∧
    ((taxDisputeProceduralGateRule.expected i).1 = .negated ↔
      i.hasTaxDispute = .negated ∨ i.taxPaid = .negated) ∧
    ((taxDisputeProceduralGateRule.expected i).1 = .undetermined ↔
      (i.hasTaxDispute ≠ .negated ∧ i.taxPaid ≠ .negated) ∧
      (i.hasTaxDispute = .undetermined ∨ i.taxPaid = .undetermined)) ∧
    ((taxDisputeProceduralGateRule.expected i).2 = .established ↔
      i.hasTaxDispute = .established ∧ i.taxPaid = .established ∧
      i.reconsiderationDecided = .established ∧ i.stillDissatisfiedWithDecision = .established) ∧
    ((taxDisputeProceduralGateRule.expected i).2 = .negated ↔
      i.hasTaxDispute = .negated ∨ i.taxPaid = .negated ∨
      i.reconsiderationDecided = .negated ∨ i.stillDissatisfiedWithDecision = .negated) ∧
    ((taxDisputeProceduralGateRule.expected i).2 = .undetermined ↔
      (i.hasTaxDispute ≠ .negated ∧ i.taxPaid ≠ .negated ∧
        i.reconsiderationDecided ≠ .negated ∧ i.stillDissatisfiedWithDecision ≠ .negated) ∧
      (i.hasTaxDispute = .undetermined ∨ i.taxPaid = .undetermined ∨
        i.reconsiderationDecided = .undetermined ∨ i.stillDissatisfiedWithDecision = .undetermined)) := by
  cases i with
  | mk d p r s =>
    cases d <;> cases p <;> cases r <;> cases s <;> decide

/-- 第 64 条文本双门控显式复验见证：已缴且复议决定后仍不服双通、已缴但尚无决定仅通第一门、未缴双阻断及待查保持未定。 -/
theorem art64_double_gate_witnesses :
    taxDisputeProceduralGateRule.expected ⟨.established, .established, .established, .established⟩ =
      (.established, .established) ∧
    taxDisputeProceduralGateRule.expected ⟨.established, .established, .negated, .established⟩ =
      (.established, .negated) ∧
    taxDisputeProceduralGateRule.expected ⟨.established, .negated, .established, .established⟩ =
      (.negated, .negated) ∧
    taxDisputeProceduralGateRule.expected ⟨.established, .established, .undetermined, .undetermined⟩ =
      (.established, .undetermined) := by
  decide

/-- 第 65 条：进口环节海关代征税的征收管理准用关税征收管理规定。 -/
@[legal_model] def importProxyTaxGovernanceRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 65 "1"
       "进口环节海关代征税的征收管理，适用关税征收管理的规定。"
     methods := [.literal]
     conclusion := "凡属进口环节由海关代征的税种（如进口环节增值税、消费税），其征收管理规则全面准用关税征管规定。"
     scopeNote := "仅确立征管程序适用规则，不改变各代征税种的实体税率与计税依据。"
     externalFacts := ["是否属进口环节海关代征税、所涉事项是否属征收管理事项。"] },
   fun isImportStageCustomsProxyTax isCollectionAdminMatter =>
     isImportStageCustomsProxyTax.and isCollectionAdminMatter⟩

theorem art65_proxyTax_iff (p c : FactStatus) :
    importProxyTaxGovernanceRule.expected p c = .established ↔
      p = .established ∧ c = .established := by
  simp [importProxyTaxGovernanceRule, FactStatus.and_eq_established_iff]

/-- 第 70 条：海关事务担保管理办法由国务院规定（补全第六章未覆盖的最后一条）。 -/
@[legal_model] def guaranteeRegulationAuthorityRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := personalArticleLimitRule.reading.source.atPosition 70 "1"
       "海关事务担保管理办法，由国务院规定。"
     methods := [.literal]
     conclusion := "海关事务担保管理办法的制定权专属国务院。"
     scopeNote := "第66至69条担保实体规则位于既有 Guarantee 模块。"
     externalFacts := ["规范对象是否为海关事务担保管理办法、制定主体是否为国务院。"] },
   fun isCustomsGuaranteeRules issuedByStateCouncil =>
     isCustomsGuaranteeRules.and issuedByStateCouncil⟩

theorem art70_guaranteeRules_iff (g s : FactStatus) :
    guaranteeRegulationAuthorityRule.expected g s = .established ↔
      g = .established ∧ s = .established := by
  simp [guaranteeRegulationAuthorityRule, FactStatus.and_eq_established_iff]

-- 条款定位回归检验
example :
    [personalArticleLimitRule.reading.source, articleDeclarationAndSealRule.reading.source,
     mailbagSupervisionRule.reading.source, postalDeliveryReleaseRule.reading.source,
     temporaryAndTransitArticleRule.reading.source, articleArt30CrossRefRule.reading.source,
     diplomaticArticlePrivilegeRule.reading.source, tariffLevyScopeRule.reading.source,
     tariffTaxpayerRoles.reading.source, dutiableValueRule.reading.source,
     statutoryTariffExemptions.reading.source, specificExemptionRule.reading.source,
     adHocExemptionAuthorityRule.reading.source, tempDutyDeferralRule.reading.source,
     art60ForceStartAnchors.reading.source, taxPreservationRule.reading.source,
     backCollectionAnchors.reading.source, overpaymentRefundReadings.reading.source,
     taxDisputeProceduralGateRule.reading.source, importProxyTaxGovernanceRule.reading.source,
     guaranteeRegulationAuthorityRule.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(46, "1"), (47, "1"), (48, "1"), (49, "1"), (50, "1"), (51, "1"), (52, "1"), (53, "1"),
     (54, "1"), (55, "2"), (56, "1"), (57, "2"), (58, "1"), (59, "1"), (60, "1"), (61, "1"),
     (62, "1"), (63, "1"), (64, "1"), (65, "1"), (70, "1")] := by rfl

/-! ## 三态否定与完整刻画补充定理 -/

theorem art46_personalArticleLimit_negated_iff (i : PersonalArticleInput) :
    personalArticleLimitRule.expected i = .negated ↔
      i.isSelfUse = .negated ∨
      i.isReasonableQuantity = .negated ∨
      i.acceptsSupervision = .negated := by
  simp [personalArticleLimitRule, FactStatus.and_eq_negated_iff]

theorem art47_articleDeclaration_tristate_iff (d a s u : FactStatus) :
    ((articleDeclarationAndSealRule.expected d a s u).1 = .negated ↔
      d = .negated ∨ a = .negated) ∧
    ((articleDeclarationAndSealRule.expected d a s u).2 = .established ↔
      s = .established ∧ u = .established) ∧
    ((articleDeclarationAndSealRule.expected d a s u).2 = .negated ↔
      s = .negated ∨ u = .negated) := by
  simp [articleDeclarationAndSealRule, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art48_mailbag_tristate_iff (i : MailbagSupervisionInput) :
    ((mailbagSupervisionRule.expected i).1 = .negated ↔
      i.acceptedSupervision = .negated ∨ i.submittedMailWaybill = .negated) ∧
    ((mailbagSupervisionRule.expected i).2 = .established ↔
      i.priorNotifiedOpenSealTime = .established ∧ i.customsDispatchedOnTime = .established) ∧
    ((mailbagSupervisionRule.expected i).2 = .negated ↔
      i.priorNotifiedOpenSealTime = .negated ∨ i.customsDispatchedOnTime = .negated) := by
  simp [mailbagSupervisionRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art49_postalDelivery_negated_iff (i r : FactStatus) :
    postalDeliveryReleaseRule.expected i r = .negated ↔
      i = .negated ∨ r = .negated := by
  simp [postalDeliveryReleaseRule, FactStatus.and_eq_negated_iff]

theorem art50_tempArticle_and_transitBar_tristate_iff (i : TemporaryArticleInput) :
    ((temporaryAndTransitArticleRule.expected i).1 = .established ↔
      i.registeredTempDutyFree = .negated ∨ i.reCarriedBySelf = .established) ∧
    ((temporaryAndTransitArticleRule.expected i).1 = .negated ↔
      i.registeredTempDutyFree = .established ∧ i.reCarriedBySelf = .negated) ∧
    ((temporaryAndTransitArticleRule.expected i).2 = .negated ↔
      i.isTransitPassenger = .negated ∨ i.customsApprovedLeavingInTerritory = .established) := by
  simp [temporaryAndTransitArticleRule, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art51_articleArt30CrossRef_tristate_iff (i : UnclaimedArticleDisposalInput) :
    (articleArt30CrossRefRule.expected i = .established ↔
      i.declaredAbandonedByOwner = .established ∨
      i.overdueFormalities = .established ∨
      i.unclaimed = .established ∨
      (i.inboundPostalUndeliverable = .established ∧ i.inboundPostalUnreturnable = .established)) ∧
    (articleArt30CrossRefRule.expected i = .negated ↔
      i.declaredAbandonedByOwner = .negated ∧
      i.overdueFormalities = .negated ∧
      i.unclaimed = .negated ∧
      (i.inboundPostalUndeliverable = .negated ∨ i.inboundPostalUnreturnable = .negated)) := by
  simp [articleArt30CrossRefRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art52_diplomaticPrivilege_negated_iff (d o p : FactStatus) :
    diplomaticArticlePrivilegeRule.expected d o p = .negated ↔
      d = .negated ∨ (o = .negated ∧ p = .negated) := by
  simp [diplomaticArticlePrivilegeRule, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art53_tariffLevy_negated_iff (p l : FactStatus) :
    tariffLevyScopeRule.expected p l = .negated ↔
      p = .negated ∨ l = .negated := by
  simp [tariffLevyScopeRule, FactStatus.and_eq_negated_iff]

theorem art54_taxpayer_negated_iff (r : TariffTaxpayerRole) :
    isTariffTaxpayerRule.expected r = .negated ↔ r = .unrelatedThirdParty := by
  cases r <;> decide

theorem art56_statutoryExemption_tristate_iff (cat : StatutoryTariffExemption) (d : FactStatus) :
    (statutoryExemptionRule.expected cat d = .established ↔
      (cat = .damagedOrLostBeforeRelease ∧ d = .established) ∨
      (cat ≠ .noneOfListed ∧ cat ≠ .damagedOrLostBeforeRelease)) ∧
    (statutoryExemptionRule.expected cat d = .negated ↔
      cat = .noneOfListed ∨ (cat = .damagedOrLostBeforeRelease ∧ d = .negated)) := by
  cases cat <;> cases d <;> decide

theorem art57_specificExemption_tristate_iff (i : SpecificExemptionInput) :
    ((specificExemptionRule.expected i).1 = .established ↔
      (i.specificRegion = .established ∨ i.specificEnterprise = .established ∨
       i.specificPurpose = .established) ∧
      i.compliesWithStateCouncilScope = .established) ∧
    ((specificExemptionRule.expected i).1 = .negated ↔
      (i.specificRegion = .negated ∧ i.specificEnterprise = .negated ∧
       i.specificPurpose = .negated) ∨
      i.compliesWithStateCouncilScope = .negated) ∧
    ((specificExemptionRule.expected i).2 = .established ↔
      i.divertedToOtherUse = .established ∧
      (i.customsApprovedDiversion = .negated ∨ i.backTariffPaid = .negated)) ∧
    ((specificExemptionRule.expected i).2 = .negated ↔
      i.divertedToOtherUse = .negated ∨
      (i.customsApprovedDiversion = .established ∧ i.backTariffPaid = .established)) := by
  simp [specificExemptionRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art58_adHocExemption_negated_iff (o d : FactStatus) :
    adHocExemptionAuthorityRule.expected o d = .negated ↔
      o = .negated ∨ d = .negated := by
  simp [adHocExemptionAuthorityRule, FactStatus.and_eq_negated_iff]

theorem art59_tempDeferral_negated_iff (i : TempDutyDeferralInput) :
    tempDutyDeferralRule.expected i = .negated ↔
      i.isTempImportExportOrSpecialBonded = .negated ∨
      (i.depositPaidFen < i.taxDueFen ∧ i.guaranteeProvided = .negated) := by
  simp [tempDutyDeferralRule, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff, Nat.not_le]

theorem art59_tempDeferral_tristate_iff (i : TempDutyDeferralInput) :
    (tempDutyDeferralRule.expected i = .established ↔
      i.isTempImportExportOrSpecialBonded = .established ∧
      (i.depositPaidFen ≥ i.taxDueFen ∨ i.guaranteeProvided = .established)) ∧
    (tempDutyDeferralRule.expected i = .negated ↔
      i.isTempImportExportOrSpecialBonded = .negated ∨
      (i.depositPaidFen < i.taxDueFen ∧ i.guaranteeProvided = .negated)) ∧
    (tempDutyDeferralRule.expected i = .undetermined ↔
      (i.isTempImportExportOrSpecialBonded = .undetermined ∧
        ¬ (i.depositPaidFen < i.taxDueFen ∧ i.guaranteeProvided = .negated)) ∨
      (i.isTempImportExportOrSpecialBonded = .established ∧
        i.depositPaidFen < i.taxDueFen ∧ i.guaranteeProvided = .undetermined)) := by
  refine ⟨art59_tempDeferral_iff i, art59_tempDeferral_negated_iff i, ?_⟩
  by_cases hge : i.taxDueFen ≤ i.depositPaidFen
  · have hlt : ¬ i.depositPaidFen < i.taxDueFen := by omega
    cases hb : i.isTempImportExportOrSpecialBonded <;> cases hg : i.guaranteeProvided <;>
      simp [tempDutyDeferralRule, hb, hg, hge, hlt, FactStatus.ofBool, FactStatus.and, FactStatus.or]
  · have hlt : i.depositPaidFen < i.taxDueFen := by omega
    cases hb : i.isTempImportExportOrSpecialBonded <;> cases hg : i.guaranteeProvided <;>
      simp [tempDutyDeferralRule, hb, hg, hge, hlt, FactStatus.ofBool, FactStatus.and, FactStatus.or]

theorem art65_proxyTax_negated_iff (p c : FactStatus) :
    importProxyTaxGovernanceRule.expected p c = .negated ↔
      p = .negated ∨ c = .negated := by
  simp [importProxyTaxGovernanceRule, FactStatus.and_eq_negated_iff]

theorem art70_guaranteeRules_negated_iff (g s : FactStatus) :
    guaranteeRegulationAuthorityRule.expected g s = .negated ↔
      g = .negated ∨ s = .negated := by
  simp [guaranteeRegulationAuthorityRule, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Administrative.CustomsLaw.ArticlesAndTariffs
