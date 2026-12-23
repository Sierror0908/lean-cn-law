import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国海关法》第三章 进出境货物监管、保税加工与稽查期限

版本：`cn_04_010`（2021-04-29 第六次修正并施行，全国人大常委会公报 2021 年第 4 号；
仓库镜像 `法律/海关法`）。

## 模块范围与阅读导航
本模块对《海关法》第三章全部未覆盖条文（第 23、25、26、29、32–36、38–45 条）及既有
`CnLaw.Semantics.Administrative.Customs.Clearance` 中未覆盖的条款段落（第 24 条第 1 款、
第 28 条第 2 款、第 30 条第 2–4 款、第 37 条第 2–3 款）建立深度多要件模型与纯内核证明：
1. **监管起止区间、申报单证、免验与放行（第 23、24(1)、25、26、28(2)、29 条）**：三类货物
   监管区间；限制进出口无许可证件不予放行；纸质与电子报关单形式；接受申报后禁改撤及例外；
   特殊免验及其与归类化验、事后稽查的正交边界；缴税或担保放行。
2. **误卸溢卸 3+3 个月延期日历分歧、易损提前处理与放弃货物（第 30 条第 2–4 款）**：使用
   `CnLaw.Kernel.TimePeriod` 公历月算术建模，并运用 `CnLaw.Kernel.Interpretation` 严格证明
   “连续两次加 3 个月取月末”与“合并加 6 个月取月末”在 2024-11-30 等月末卸货日上的两日
   公历端点分歧（`art30p2_extension_clamping_divergence`）。
3. **保税业务、加工贸易、特殊监管区域、报关地与转关、过转通货物（第 32–36 条）**：保税经营
   与免税店三要件、加工贸易备案/核销/退税/内销征税及许可证件、转关申请同意与电缆管道定期申报。
4. **封志保护、司法行政处理责令办结、监管仓储不可抗力免责与规章授权（第 37(2)–(3)、38–40 条）**：
   海关封志绝对禁启损；法院或行政机关处分监管货物必责令办结海关手续；仓储灭失损毁双责及
   不可抗力除外；禁限监管四级规范依据门槛。
5. **原产地、商品归类、预裁定一致与公布、知识产权边境保护与三年公历稽查期（第 41–45 条）**：
   证明第 28 条第 2 款通关免验不排除第 42 条第 2 款归类化验与第 45 条事后稽查，并以
   `CnLaw.Kernel.TimePeriod` 精确刻画一般货物放行后三年与保税/减免税货物监管期内及其后三年
   双轨公历稽查窗口（含闰年 2 月 29 日边界）。

## 共同计算口径与边界
- 本模块不修改也不重复 `CnLaw.Semantics.Administrative.Customs.Clearance` 已涵盖的第 24(2)-(3)、
  27、28(1)、30(1)、31、37(1) 条。
- 涉及三个月、三年等自然月/年期间，全部使用 `CnLaw.Kernel.TimePeriod.Ymd` 公历函数，严禁硬编码
  90 天或 1095 天近似值。
-/

namespace CnLaw.Semantics.Administrative.CustomsLaw.GoodsSupervision

open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Interpretation

@[legal_auxiliary "三值逻辑中否定成立的等价条件，不承载具体法条判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑中析取成立的等价条件，不承载具体法条判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑中右操作数为否定时的吸收律，不承载具体法条判断"]
private theorem and_negated (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "公历闭区间比较辅助：起止与核查日期无效或时序倒置时保持未决"]
private def withinCalendarWindow (start check : Ymd) (stop? : Option Ymd) : FactStatus :=
  match stop? with
  | none => .undetermined
  | some stop =>
    if start.valid && check.valid && stop.valid && start.le check then
      .ofBool (check.le stop)
    else .undetermined

/-! ## 第二十三条至第二十九条：监管起止、申报单证、免验正交与签印放行 -/

/-- 第 23 条货物类别枚举。 -/
@[legal_model, legal_non_action] inductive SupervisedGoodsFlow where
  | importGoods
  | exportGoods
  | transitGoods
  | transshipmentGoods
  | throughGoods
  deriving DecidableEq, Repr

@[legal_model] def supervisedGoodsFlows : LegalModel (List SupervisedGoodsFlow) :=
  ⟨{ source := .inEdition ⟨"cn_04_010", "2021-04-29"⟩ 23 "1"
       "进口货物自进境起到办结海关手续止，出口货物自向海关申报起到出境止，过境、转运和通运货物自进境起到出境止，应当接受海关监管。"
     methods := [.literal]
     conclusion := "第23条按进口、出口以及过境、转运、通运五类货物流向分别界定海关监管的起止节点。"
     scopeNote := "仅确定应当接受海关监管的法定阶段区间，具体监管措施另见各专条。" },
   [.importGoods, .exportGoods, .transitGoods, .transshipmentGoods, .throughGoods]⟩

@[legal_model] def supervisedGoodsFlowTerms :
    LegalModel.EnumerationMapping supervisedGoodsFlows where
  entries :=
    [("进口货物", [.importGoods]),
     ("出口货物", [.exportGoods]),
     ("过境", [.transitGoods]),
     ("转运", [.transshipmentGoods]),
     ("通运货物", [.throughGoods])]

/-- 第 23 条货物所处环节状态输入。 -/
@[legal_model] structure GoodsStageInput where
  flow : SupervisedGoodsFlow
  hasEnteredTerritory : FactStatus
  customsFormalitiesCompleted : FactStatus
  declaredToCustoms : FactStatus
  hasExitedTerritory : FactStatus

/-- 第 23 条：判断货物当前是否处于法定海关监管区间内。
- 进口货物：已进境且尚未办结海关手续；
- 出口货物：已向海关申报且尚未出境；
- 过境、转运、通运货物：已进境且尚未出境。 -/
@[legal_model] def goodsSupervisionSpanRule : LegalModel (GoodsStageInput → FactStatus) :=
  ⟨{ supervisedGoodsFlows.reading with
     conclusion := "进口货物以进境至办结海关手续为监管期，出口货物以申报至出境为监管期，过境、转运、通运货物以进境至出境为监管期。"
     scopeNote := "不替代特定减免税货物、保税货物的专门监管年限规定。"
     externalFacts := ["货物流向类别、是否已进境、是否已申报、是否已办结海关手续、是否已出境。"] },
   fun i =>
     match i.flow with
     | .importGoods => i.hasEnteredTerritory.and i.customsFormalitiesCompleted.not
     | .exportGoods => i.declaredToCustoms.and i.hasExitedTerritory.not
     | .transitGoods | .transshipmentGoods | .throughGoods =>
       i.hasEnteredTerritory.and i.hasExitedTerritory.not⟩

theorem art23_goodsSupervisionSpan_iff (i : GoodsStageInput) :
    (i.flow = .importGoods →
      (goodsSupervisionSpanRule.expected i = .established ↔
        i.hasEnteredTerritory = .established ∧ i.customsFormalitiesCompleted = .negated)) ∧
    (i.flow = .exportGoods →
      (goodsSupervisionSpanRule.expected i = .established ↔
        i.declaredToCustoms = .established ∧ i.hasExitedTerritory = .negated)) ∧
    ((i.flow = .transitGoods ∨ i.flow = .transshipmentGoods ∨ i.flow = .throughGoods) →
      (goodsSupervisionSpanRule.expected i = .established ↔
        i.hasEnteredTerritory = .established ∧ i.hasExitedTerritory = .negated)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [goodsSupervisionSpanRule, h, FactStatus.and_eq_established_iff, not_eq_established_iff]
  · intro h; simp [goodsSupervisionSpanRule, h, FactStatus.and_eq_established_iff, not_eq_established_iff]
  · intro h
    rcases h with h | h | h <;>
      simp [goodsSupervisionSpanRule, h, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第 24 条第 1 款申报合规与限制进出口无证不予放行输入。 -/
@[legal_model] structure DeclarationAndLicenseInput where
  truthfullyDeclared : FactStatus
  presentedRequiredDocuments : FactStatus
  subjectToImportExportRestriction : FactStatus
  holdsImportExportLicense : FactStatus

/-- 第 24 条第 1 款：依次输出（1）收发货人如实申报并交验单证合规状态、（2）因属国家限制进出口
货物且无进出口许可证件触发的强制“不予放行”阻断状态。 -/
@[legal_model] def art24p1DeclarationAndLicenseRule :
    LegalModel (DeclarationAndLicenseInput → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 24 "1"
       "进口货物的收货人、出口货物的发货人应当向海关如实申报，交验进出口许可证件和有关单证。国家限制进出口的货物，没有进出口许可证件的，不予放行，具体处理办法由国务院规定。"
     methods := [.literal]
     conclusion := "进出口货物收发货人须同时履行如实申报与交验许可证件及有关单证义务；凡属国家限制进出口货物而无进出口许可证件的，海关必须不予放行。"
     scopeNote := "仅限第24条第1款申报义务与无证禁放规则；进口14日滞报金与出口24小时窗口见既有 Clearance 模块。"
     externalFacts := ["是否如实申报、是否交验有关单证、货物是否属国家限制进出口、是否具备进出口许可证件。"] },
   fun i =>
     (i.truthfullyDeclared.and i.presentedRequiredDocuments,
      i.subjectToImportExportRestriction.and i.holdsImportExportLicense.not)⟩

theorem art24p1_restricted_without_license_barred (i : DeclarationAndLicenseInput) :
    (art24p1DeclarationAndLicenseRule.expected i).2 = .established ↔
      i.subjectToImportExportRestriction = .established ∧ i.holdsImportExportLicense = .negated := by
  simp [art24p1DeclarationAndLicenseRule, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第 25 条报关单法定形式枚举。 -/
@[legal_model, legal_non_action] inductive DeclarationForm where
  | paperDeclaration
  | electronicDataDeclaration
  deriving DecidableEq, Repr

@[legal_model] def declarationForms : LegalModel (List DeclarationForm) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 25 "1"
       "办理进出口货物的海关申报手续，应当采用纸质报关单和电子数据报关单的形式。"
     methods := [.literal]
     conclusion := "第25条明文规定纸质报关单和电子数据报关单两种报关单形式。"
     scopeNote := "仅反映本条文义所列两种形式；无纸化通关改革下仅提交电子数据报关单的实务适用另由配套规章规定。" },
   [.paperDeclaration, .electronicDataDeclaration]⟩

@[legal_model] def declarationFormTerms : LegalModel.EnumerationMapping declarationForms where
  entries :=
    [("纸质报关单", [.paperDeclaration]),
     ("电子数据报关单", [.electronicDataDeclaration])]

/-- 第 25 条文义核验：输出纸质与电子双形式同时具备状态。 -/
@[legal_model] def declarationFormComplianceRule :
    LegalModel ((DeclarationForm → FactStatus) → FactStatus) :=
  ⟨{ declarationForms.reading with
     conclusion := "按第25条“和”字文义，纸质报关单与电子数据报关单二者均具备时满足法条字面形式要求。"
     scopeNote := "实务中海关总署推行通关作业无纸化改革的特别安排不在本条字面内。"
     externalFacts := ["是否提交纸质报关单、是否传输电子数据报关单。"] },
   fun f => (f .paperDeclaration).and (f .electronicDataDeclaration)⟩

theorem art25_declarationForm_iff (f : DeclarationForm → FactStatus) :
    declarationFormComplianceRule.expected f = .established ↔
      f .paperDeclaration = .established ∧ f .electronicDataDeclaration = .established := by
  simp [declarationFormComplianceRule, FactStatus.and_eq_established_iff]

/-- 第 26 条接受申报后修改或撤销禁令与例外。输出 `(prohibitedToModifyOrRevoke, permittedByException)`。 -/
@[legal_model] def postAcceptanceImmutabilityRule :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 26 "1"
       "海关接受申报后，报关单证及其内容不得修改或者撤销，但符合海关规定情形的除外。"
     methods := [.literal]
     conclusion := "海关接受申报后原则上禁止修改或撤销报关单证及内容，仅当符合海关规定情形时解除禁令并允许修撤。"
     scopeNote := "不推断具体哪些客观失误属于海关规定情形。"
     externalFacts := ["海关是否已接受申报、是否符合海关规定的修撤情形。"] },
   fun accepted fitsCustomsException =>
     (accepted.and fitsCustomsException.not, accepted.and fitsCustomsException)⟩

theorem art26_immutability_boundary (e : FactStatus) :
    (postAcceptanceImmutabilityRule.expected .established e).1 = .established ↔ e = .negated := by
  simp [postAcceptanceImmutabilityRule, FactStatus.established_and, not_eq_established_iff]

/-- 第 28 条第 2 款特殊情况免验规则。 -/
@[legal_model] def inspectionExemptionRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 28 "2"
       "海关在特殊情况下对进出口货物予以免验，具体办法由海关总署制定。"
     methods := [.literal]
     conclusion := "在特殊情况且符合海关总署制定的免验具体办法时，海关可对进出口货物予以免验。"
     scopeNote := "免验仅免除第28条第1款通关环节物理查验，不免除第42条商品归类核查或第45条放行后稽查。"
     externalFacts := ["是否属于特殊情况、是否符合海关总署制定的免验办法。"] },
   fun specialSituation compliesWithGaccRules =>
     specialSituation.and compliesWithGaccRules⟩

theorem art28p2_exemption_iff (s g : FactStatus) :
    inspectionExemptionRule.expected s g = .established ↔
      s = .established ∧ g = .established := by
  simp [inspectionExemptionRule, FactStatus.and_eq_established_iff]

/-- 第 29 条进出口货物签印放行条件输入。 -/
@[legal_model] structure ReleasePrerequisiteInput where
  customsSpecialPermission : FactStatus
  taxFullyPaid : FactStatus
  guaranteeProvided : FactStatus

/-- 第 29 条：除海关特准外，收发货人缴清税款或者提供担保后，满足海关签印放行的税担前提。 -/
@[legal_model] def releasePrerequisiteRule : LegalModel (ReleasePrerequisiteInput → FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 29 "1"
       "除海关特准的外，进出口货物在收发货人缴清税款或者提供担保后，由海关签印放行。"
     methods := [.literal]
     conclusion := "海关特准、缴清税款或提供担保三者具备其一即满足第29条放行税担前提；无特准且既未缴清税款也未提供担保时不得放行。"
     scopeNote := "仅核第29条税款或担保前提，不替代第24条第1款许可证件门槛及第66条第3款禁保限制。"
     externalFacts := ["是否获海关特准、是否已缴清税款、是否已提供担保。"] },
   fun i => i.customsSpecialPermission.or (i.taxFullyPaid.or i.guaranteeProvided)⟩

theorem art29_release_requires_tax_guarantee_or_special (i : ReleasePrerequisiteInput) :
    releasePrerequisiteRule.expected i = .established ↔
      i.customsSpecialPermission = .established ∨
      i.taxFullyPaid = .established ∨
      i.guaranteeProvided = .established := by
  simp [releasePrerequisiteRule, or_eq_established_iff]

/-! ## 第三十条第 2–4 款：误卸溢卸 3+3 个月延期公历分歧、易损提前处理与放弃货物 -/

/-- 第 30 条第 2 款误卸/溢卸货物延期口径：区分“连续两次加三个月取月末”与“合并加六个月取月末”。 -/
@[legal_model, legal_non_action] inductive MisdeliveryExtensionReading where
  | sequentialThreePlusThree
  | combinedSixMonths
  deriving DecidableEq, Repr

@[legal_model] def misdeliveryExtensionReadings : LegalModel (List MisdeliveryExtensionReading) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 30 "2"
       "确属误卸或者溢卸的进境货物，经海关审定，由原运输工具负责人或者货物的收发货人自该运输工具卸货之日起三个月内，办理退运或者进口手续；必要时，经海关批准，可以延期三个月。逾期未办手续的，由海关按前款规定处理。"
     methods := [.literal]
     conclusion := "原期限三个月加经批准延期三个月在月末卸货日下可有两种公历取整口径：先加三个月取月末再加三个月，或合并自卸货日加六个月。"
     scopeNote := "两种口径均不硬编码天数，用于显性揭示日历月末截断可能造成的端点分歧。" },
   [.sequentialThreePlusThree, .combinedSixMonths]⟩

@[legal_model] def misdeliveryExtensionReadingTerms :
    LegalModel.EnumerationMapping misdeliveryExtensionReadings where
  entries :=
    [("三个月内", [.sequentialThreePlusThree]),
     ("可以延期三个月", [.combinedSixMonths])]

/-- 第 30 条第 2 款误卸/溢卸货物处理输入。 -/
@[legal_model] structure MisdeliveryInput where
  readingMode : MisdeliveryExtensionReading
  verifiedMisdeliveredOrExcess : FactStatus
  unloadingDate : Ymd
  checkDate : Ymd
  extensionApproved : FactStatus
  formalitiesHandled : FactStatus

/-- 第 30 条第 2 款：输出 `(withinDeadline, triggersArt30p1Sale)`。
- 未获延期批准：截止日为 `unloadingDate.addMonthsClamped? 3`；
- 已获延期批准：按 `readingMode` 分别采用连续两次 `addMonthsClamped? 3` 或合并 `addMonthsClamped? 6`；
- 经审定属误卸溢卸且逾期未办手续的，触发按第 30 条第 1 款变卖处理。 -/
@[legal_model] def misdeliveryRule : LegalModel (MisdeliveryInput → FactStatus × FactStatus) :=
  ⟨{ misdeliveryExtensionReadings.reading with
     conclusion := "误卸或溢卸货物须经海关审定，在卸货日起三个月（获批可延期三个月）内办理退运或进口手续；逾期未办手续的转按第30条第1款提取变卖处理。"
     scopeNote := "仅处理第30条第2款非易损普通路径，不含第3款提前处理。"
     assumptions := ["公历对应日计入期限，无对应日取当月最后一日，不含法定节假日顺延。"]
     externalFacts := ["是否经海关审定确属误卸或溢卸、卸货日、核查日、是否获海关批准延期三个月、截至核查日是否已办妥退运或进口手续。"] },
   fun i =>
     let stop? : Option Ymd :=
       match i.extensionApproved with
       | .negated => i.unloadingDate.addMonthsClamped? 3
       | .established =>
         match i.readingMode with
         | .sequentialThreePlusThree =>
           (i.unloadingDate.addMonthsClamped? 3).bind (fun mid => mid.addMonthsClamped? 3)
         | .combinedSixMonths => i.unloadingDate.addMonthsClamped? 6
       | .undetermined => none
     let within := withinCalendarWindow i.unloadingDate i.checkDate stop?
     let triggerSale := i.verifiedMisdeliveredOrExcess.and (within.not.and i.formalitiesHandled.not)
     (within, triggerSale)⟩

/-- 第 30 条第 2 款“三个月 + 延期三个月”公历月末截断分歧定理：
当运输工具于 2024-11-30 卸货且获准延期三个月、截至 2025-05-29 尚未办妥手续时：
- 连续加两次三个月口径：2024-11-30 → 2025-02-28 → 2025-05-28，2025-05-29 已逾期并触发变卖；
- 合并加六个月口径：2024-11-30 → 2025-05-30，2025-05-29 仍在期内且不触发变卖。
运用 `CnLaw.Kernel.Interpretation.DisagreeOn` 严格证出两口径在 2025-05-29 与 2025-05-30 存在两日分歧。 -/
theorem art30p2_extension_clamping_divergence :
    let base : Ymd × Ymd := (⟨2024, 11, 30⟩, ⟨2025, 5, 29⟩)
    let seqTrigger (p : Ymd × Ymd) : Prop :=
      (misdeliveryRule.expected ⟨.sequentialThreePlusThree, .established, p.1, p.2, .established, .negated⟩).2 =
        .established
    let combTrigger (p : Ymd × Ymd) : Prop :=
      (misdeliveryRule.expected ⟨.combinedSixMonths, .established, p.1, p.2, .established, .negated⟩).2 =
        .established
    DisagreeOn (fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.1.le p.2 = true) seqTrigger combTrigger ∧
    (misdeliveryRule.expected ⟨.sequentialThreePlusThree, .established, base.1, base.2, .established, .negated⟩) =
      (.negated, .established) ∧
    (misdeliveryRule.expected ⟨.combinedSixMonths, .established, base.1, base.2, .established, .negated⟩) =
      (.established, .negated) := by
  refine ⟨⟨(⟨2024, 11, 30⟩, ⟨2025, 5, 29⟩), ?_, Or.inl ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> decide

/-- 第 30 条第 3 款与第 4 款：不宜长期保存货物提前处理与声明放弃进口货物直缴国库。
依次输出：（1）可依实际情况提前处理、（2）放弃货物提取变卖并扣费后直接上缴国库（无 1 年发还请求权）。 -/
@[legal_model] def perishableAndAbandonedGoodsRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 30 "3"
       "前两款所列货物不宜长期保存的，海关可以根据实际情况提前处理。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 30 "4"
          "收货人或者货物所有人声明放弃的进口货物，由海关提取依法变卖处理；所得价款在扣除运输、装卸、储存等费用后，上缴国库。",
          .relatedProvision, "第30条第4款规定放弃进口货物变卖扣费后直接上缴国库。"⟩]
     methods := [.literal]
     conclusion := "第30条第1、2款所列货物不宜长期保存时海关可提前处理；收货人或所有人声明放弃的进口货物，变卖价款仅扣除运输装卸储存等费用后直接上缴国库，不设第1款的一年申请发还期。"
     scopeNote := "第4款原文未列“扣除税款”及收货人余款发还程序，与第1款形成制度区分。"
     externalFacts := ["货物是否属第30条前两款所列货物、是否不宜长期保存、收货人或所有人是否声明放弃该进口货物。"] },
   fun withinFirstTwoParas unsuitableForLongStorage abandonedImport =>
     (withinFirstTwoParas.and unsuitableForLongStorage, abandonedImport)⟩

theorem art30p3p4_perishable_and_abandoned_iff (w u a : FactStatus) :
    ((perishableAndAbandonedGoodsRule.expected w u a).1 = .established ↔
      w = .established ∧ u = .established) ∧
    ((perishableAndAbandonedGoodsRule.expected w u a).2 = .established ↔ a = .established) := by
  simp [perishableAndAbandonedGoodsRule, FactStatus.and_eq_established_iff]

/-! ## 第三十二条至第三十六条：保税业务、加工贸易、特殊监管区域与转关过转通 -/

/-- 第 32 条保税经营与免税店三要件 + 保税货物移转进出合规输入。 -/
@[legal_model] structure BondedOperationsInput where
  meetsSupervisionRequirements : FactStatus
  approvedByCustoms : FactStatus
  registeredWithCustoms : FactStatus
  transferringOrMovingBondedGoods : FactStatus
  handledTransferFormalities : FactStatus
  acceptedSupervisionAndInspection : FactStatus

/-- 第 32 条两款依次输出：（1）保税储存/加工/装配/展示/运输/寄售业务及免税商店经营准入合规、
（2）保税货物转让、转移或进出保税场所程序合规。 -/
@[legal_model] def bondedOperationsRule :
    LegalModel (BondedOperationsInput → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 32 "1"
       "经营保税货物的储存、加工、装配、展示、运输、寄售业务和经营免税商店，应当符合海关监管要求，经海关批准，并办理注册手续。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 32 "2"
          "保税货物的转让、转移以及进出保税场所，应当向海关办理有关手续，接受海关监管和查验。",
          .relatedProvision, "第32条第2款规定保税货物转让转移及进出保税场所的手续与受检义务。"⟩]
     methods := [.literal]
     conclusion := "经营保税六类业务及免税商店须同时符合监管要求、经海关批准并办理注册手续；保税货物转让、转移或进出保税场所须办理海关手续并接受监管查验。"
     scopeNote := "仅核第32条法定准入与流转要件，不涉及具体保税仓库面积标准。"
     externalFacts := ["是否符合监管要求、是否获批、是否注册、是否发生保税货物移转进出及相应手续受检情况。"] },
   fun i =>
     (i.meetsSupervisionRequirements.and (i.approvedByCustoms.and i.registeredWithCustoms),
      i.transferringOrMovingBondedGoods.not.or
        (i.handledTransferFormalities.and i.acceptedSupervisionAndInspection))⟩

theorem art32_bondedOperations_iff (i : BondedOperationsInput) :
    (bondedOperationsRule.expected i).1 = .established ↔
      i.meetsSupervisionRequirements = .established ∧
      i.approvedByCustoms = .established ∧
      i.registeredWithCustoms = .established := by
  simp [bondedOperationsRule, FactStatus.and_eq_established_iff]

/-- 第 33 条加工贸易料件税制模式。 -/
@[legal_model, legal_non_action] inductive ProcessingTradeTaxMode where
  | bondedInputs
  | upfrontTaxedInputs
  deriving DecidableEq, Repr

@[legal_model] def processingTradeTaxModes : LegalModel (List ProcessingTradeTaxMode) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 33 "2"
       "加工贸易制成品应当在规定的期限内复出口。其中使用的进口料件，属于国家规定准予保税的，应当向海关办理核销手续；属于先征收税款的，依法向海关办理退税手续。"
     methods := [.literal]
     conclusion := "第33条第2款将加工贸易进口料件区分为准予保税（核销路径）与先征收税款（退税路径）两类。"
     scopeNote := "仅反映本款两类料件的结案路径区分。" },
   [.bondedInputs, .upfrontTaxedInputs]⟩

@[legal_model] def processingTradeTaxModeTerms :
    LegalModel.EnumerationMapping processingTradeTaxModes where
  entries :=
    [("准予保税", [.bondedInputs]),
     ("先征收税款", [.upfrontTaxedInputs])]

/-- 第 33 条加工贸易备案、复出口核销退税及内销征税许可输入。 -/
@[legal_model] structure ProcessingTradeInput where
  taxMode : ProcessingTradeTaxMode
  filedWithCustoms : FactStatus
  reExportedWithinPeriod : FactStatus
  soldDomestically : FactStatus
  subjectToImportRestriction : FactStatus
  importLicenseSubmitted : FactStatus

/-- 第 33 条三款依次输出：
1. 加工贸易备案合规（第 1 款）；
2. 复出口结案义务/权利：`bondedInputs` 须办理核销、`upfrontTaxedInputs` 依法办理退税（成立表示符合期限复出口下的该路径触发）；
3. 内销合规：保税进口料件或制成品内销时，若属限制进口商品，除依法对保税进口料件征税外，还须提交进口许可证件（成立表示内销许可要件齐备）。 -/
@[legal_model] def processingTradeRule :
    LegalModel (ProcessingTradeInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 33 "1"
       "企业从事加工贸易，应当按照海关总署的规定向海关备案。加工贸易制成品单位耗料量由海关按照有关规定核定。"
     supporting :=
       [⟨processingTradeTaxModes.reading.source, .relatedProvision, "第33条第2款规定复出口及核销/退税路径。"⟩,
        ⟨supervisedGoodsFlows.reading.source.atPosition 33 "3"
          "加工贸易保税进口料件或者制成品内销的，海关对保税的进口料件依法征税；属于国家对进口有限制性规定的，还应当向海关提交进口许可证件。",
          .relatedProvision, "第33条第3款规定保税料件或制成品内销的补税及进口许可证件义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "从事加工贸易须依海关总署规定备案；制成品须限期复出口并按保税或先征税分别办理核销或退税；保税料件或制成品内销的，海关对保税进口料件征税，属限制进口的还须提交进口许可证件。"
     scopeNote := "单位耗料量由海关核定，本模型不替代海关单耗标准计算。"
     externalFacts := ["料件税制模式、是否已备案、是否限期复出口、是否内销、是否属国家进口限制性规定及是否提交进口许可证件。"] },
   fun i =>
     let domesticSaleLicenseOk :=
       match i.taxMode with
       | .bondedInputs =>
         i.soldDomestically.not.or
           (i.subjectToImportRestriction.not.or i.importLicenseSubmitted)
       | .upfrontTaxedInputs => .established
     (i.filedWithCustoms, i.filedWithCustoms.and i.reExportedWithinPeriod, domesticSaleLicenseOk)⟩

theorem art33_domesticSale_restricted_requires_license (f r : FactStatus) :
    (processingTradeRule.expected ⟨.bondedInputs, f, r, .established, .established, .negated⟩).2.2 = .negated ∧
    (processingTradeRule.expected ⟨.bondedInputs, f, r, .established, .established, .established⟩).2.2 = .established := by
  exact ⟨rfl, rfl⟩

/-- 第 34 条海关特殊监管区域设立批准与海关监管条件。 -/
@[legal_model] def specialSupervisionZoneRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 34 "1"
       "经国务院批准在中华人民共和国境内设立的保税区等海关特殊监管区域，由海关按照国家有关规定实施监管。"
     methods := [.literal]
     conclusion := "保税区等海关特殊监管区域须经国务院批准在境内设立，并由海关依国家有关规定实施监管。"
     scopeNote := "未经国务院批准的地方自设区域不构成第34条法定海关特殊监管区域。"
     externalFacts := ["是否经国务院批准设立、是否位于中华人民共和国境内。"] },
   fun approvedByStateCouncil insidePrcTerritory =>
     approvedByStateCouncil.and insidePrcTerritory⟩

theorem art34_specialZone_iff (a t : FactStatus) :
    specialSupervisionZoneRule.expected a t = .established ↔
      a = .established ∧ t = .established := by
  simp [specialSupervisionZoneRule, FactStatus.and_eq_established_iff]

/-- 第 35 条报关地点、转关运输与特殊输送方式输入。 -/
@[legal_model] structure ClearanceLocationInput where
  atEntryOrExitPortCustoms : FactStatus
  partyAppliedForTransit : FactStatus
  customsConsentedTransit : FactStatus
  destinationOrOriginHasCustoms : FactStatus
  transitMeetsSupervision : FactStatus
  viaCablePipelineOrSpecialMode : FactStatus
  periodicDeclaredToDesignatedCustoms : FactStatus

/-- 第 35 条三款依次输出：（1）一般口岸或合法转关报关地点合规、（2）电缆管道等特殊方式定期
向指定海关申报合规。 -/
@[legal_model] def clearanceLocationRule :
    LegalModel (ClearanceLocationInput → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 35 "1"
       "进口货物应当由收货人在货物的进境地海关办理海关手续，出口货物应当由发货人在货物的出境地海关办理海关手续。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 35 "2"
          "经收发货人申请，海关同意，进口货物的收货人可以在设有海关的指运地、出口货物的发货人可以在设有海关的启运地办理海关手续。上述货物的转关运输，应当符合海关监管要求；必要时，海关可以派员押运。",
          .relatedProvision, "第35条第2款规定转关运输在指运地或启运地海关办理手续的条件。"⟩,
        ⟨supervisedGoodsFlows.reading.source.atPosition 35 "3"
          "经电缆、管道或者其他特殊方式输送进出境的货物，经营单位应当定期向指定的海关申报和办理海关手续。",
          .relatedProvision, "第35条第3款规定电缆管道等特殊输送货物的定期指定海关申报。"⟩]
     methods := [.literal, .systematic]
     conclusion := "进出口货物原则上在进境地或出境地海关办理；经申请且海关同意并在设有海关的指运地/启运地办理且符合转关监管要求的，允许转关办理；电缆管道等特殊方式输送的货物须定期向指定海关申报。"
     scopeNote := "必要时海关派员押运属裁量保障措施，不另作合法转关的绝对否定要件。"
     externalFacts := ["是否在进/出境地海关办理、是否申请并获海关同意转关、指运/启运地是否设关、转关是否符合监管要求、是否属特殊方式输送并定期申报。"] },
   fun i =>
     let transitValid :=
       i.partyAppliedForTransit.and
         (i.customsConsentedTransit.and
           (i.destinationOrOriginHasCustoms.and i.transitMeetsSupervision))
     (i.atEntryOrExitPortCustoms.or transitValid,
      i.viaCablePipelineOrSpecialMode.not.or i.periodicDeclaredToDesignatedCustoms)⟩

theorem art35_transit_clearance_iff (i : ClearanceLocationInput) :
    (clearanceLocationRule.expected i).1 = .established ↔
      i.atEntryOrExitPortCustoms = .established ∨
      (i.partyAppliedForTransit = .established ∧
       i.customsConsentedTransit = .established ∧
       i.destinationOrOriginHasCustoms = .established ∧
       i.transitMeetsSupervision = .established) := by
  simp [clearanceLocationRule, or_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第 36 条过境、转运和通运货物申报、限期出境与必要查验：
输出 `(carrierCompliance, customsMayInspect)`。 -/
@[legal_model] def transitGoodsRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 36 "1"
       "过境、转运和通运货物，运输工具负责人应当向进境地海关如实申报，并应当在规定期限内运输出境。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 36 "2"
          "海关认为必要时，可以查验过境、转运和通运货物。",
          .relatedProvision, "第36条第2款赋予海关必要时查验权。"⟩]
     methods := [.literal]
     conclusion := "过境、转运、通运货物的运输工具负责人须向进境地海关如实申报并在规定期限内运输出境；海关认为必要时有权查验。"
     scopeNote := "仅规制过境、转运和通运三类货物，其界定见第100条第4款。"
     externalFacts := ["运输工具负责人是否向进境地海关如实申报、是否在规定期限内运输出境、海关是否认为必要查验。"] },
   fun truthfullyDeclaredToEntryPort shippedOutWithinPeriod customsDeemsInspectionNecessary =>
     (truthfullyDeclaredToEntryPort.and shippedOutWithinPeriod,
      customsDeemsInspectionNecessary)⟩

theorem art36_transitGoods_iff (d s n : FactStatus) :
    (transitGoodsRule.expected d s n).1 = .established ↔
      d = .established ∧ s = .established := by
  simp [transitGoodsRule, FactStatus.and_eq_established_iff]

/-! ## 第三十七条第 2–3 款至第四十条：封志、司法处分衔接、监管仓储与禁限依据层级 -/

/-- 第 37 条第 2 款与第 3 款：输出 `(sealTamperingProhibited, authorityMustOrderCompletion)`。 -/
@[legal_model] def sealAndJudicialDisposalRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 37 "2"
       "海关加施的封志，任何人不得擅自开启或者损毁。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 37 "3"
          "人民法院判决、裁定或者有关行政执法部门决定处理海关监管货物的，应当责令当事人办结海关手续。",
          .relatedProvision, "第37条第3款规定司法或行政决定处理监管货物时必须责令办结海关手续。"⟩]
     methods := [.literal]
     conclusion := "海关加施的封志对任何人绝对禁止擅自开启或损毁；法院判决裁定或有关行政执法部门决定处理海关监管货物时，必须责令当事人办结海关手续。"
     scopeNote := "第37条第1款十二类未经许可处置禁令见既有 Clearance 模块。"
     externalFacts := ["封志是否由海关加施、是否未经许可开启或损毁、法院或行政执法部门是否决定处理海关监管货物。"] },
   fun isCustomsSeal unauthorizedOpenOrDamage judicialOrAdminDisposesSupervised =>
     (isCustomsSeal.and unauthorizedOpenOrDamage, judicialOrAdminDisposesSupervised)⟩

theorem art37p2p3_seal_and_disposal_iff (s u j : FactStatus) :
    ((sealAndJudicialDisposalRule.expected s u j).1 = .established ↔
      s = .established ∧ u = .established) ∧
    ((sealAndJudicialDisposalRule.expected s u j).2 = .established ↔ j = .established) := by
  simp [sealAndJudicialDisposalRule, FactStatus.and_eq_established_iff]

/-- 第 38 条海关监管货物仓储业务与灭失损毁双责输入。 -/
@[legal_model] structure SupervisedWarehousingInput where
  operatesWarehousingBusiness : FactStatus
  registeredAndCompliant : FactStatus
  storedOutsideSurveillanceZone : FactStatus
  customsConsentedAndSupervised : FactStatus
  damagedOrLostInCustody : FactStatus
  causedByForceMajeure : FactStatus

/-- 第 38 条三款依次输出：（1）监管仓储业务及区外存放合规、（2）保管义务人触发相应纳税义务与
法律责任（违反前两款或保管期间造成损毁灭失，除不可抗力外成立）。 -/
@[legal_model] def supervisedWarehousingRule :
    LegalModel (SupervisedWarehousingInput → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 38 "3"
       "违反前两款规定或者在保管海关监管货物期间造成海关监管货物损毁或者灭失的，除不可抗力外，对海关监管货物负有保管义务的人应当承担相应的纳税义务和法律责任。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 38 "1"
          "经营海关监管货物仓储业务的企业，应当经海关注册，并按照海关规定，办理收存、交付手续。",
          .relatedProvision, "第38条第1款规定监管货物仓储企业注册及收存交付义务。"⟩,
        ⟨supervisedGoodsFlows.reading.source.atPosition 38 "2"
          "在海关监管区外存放海关监管货物，应当经海关同意，并接受海关监管。",
          .relatedProvision, "第38条第2款规定区外存放须经海关同意并接受监管。"⟩]
     methods := [.literal, .systematic]
     conclusion := "监管货物仓储须注册并依规收付，区外存放须经同意并受监管；违反前两款或保管期间造成损毁灭失的，除不可抗力外，保管义务人须承担相应纳税义务和法律责任。"
     scopeNote := "不可抗力构成第38条第3款的法定免责事由；具体补税额与罚款幅度另依配套法规核定。"
     externalFacts := ["是否经营监管仓储并合规、是否区外存放并获同意、保管期间是否损毁灭失、是否因不可抗力所致。"] },
   fun i =>
     let p1Ok := i.operatesWarehousingBusiness.not.or i.registeredAndCompliant
     let p2Ok := i.storedOutsideSurveillanceZone.not.or i.customsConsentedAndSupervised
     let breachOrLoss := (p1Ok.and p2Ok).not.or i.damagedOrLostInCustody
     let liable := breachOrLoss.and i.causedByForceMajeure.not
     (p1Ok.and p2Ok, liable)⟩

/-- 第 38 条第 3 款不可抗力绝对免责定理：即使监管货物在保管期间发生灭失或损毁，
只要确因不可抗力所致，保管义务人不触发本款纳税义务与法律责任。 -/
theorem art38p3_forceMajeure_exempts_liability (i : SupervisedWarehousingInput)
    (hFm : i.causedByForceMajeure = .established) :
    (supervisedWarehousingRule.expected i).2 = .negated := by
  dsimp only [supervisedWarehousingRule]
  rw [hFm]
  exact and_negated _

/-- 第 39 条特殊进出境货物监管办法委托制定类别。 -/
@[legal_model, legal_non_action] inductive SpecialGoodsRegime where
  | containers
  | salvagedGoodsAndWrecks
  | smallScaleBorderTrade
  | otherUnlistedGoods
  deriving DecidableEq, Repr

@[legal_model] def specialGoodsRegimes : LegalModel (List SpecialGoodsRegime) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 39 "1"
       "进出境集装箱的监管办法、打捞进出境货物和沉船的监管办法、边境小额贸易进出口货物的监管办法，以及本法未具体列明的其他进出境货物的监管办法，由海关总署或者由海关总署会同国务院有关部门另行制定。"
     methods := [.literal]
     conclusion := "第39条将集装箱、打捞货品与沉船、边境小额贸易及其他未列明进出境货物的监管办法授权海关总署或会同国务院有关部门另行制定。"
     scopeNote := "仅确认制定权限归属，不判断具体规章内容。" },
   [.containers, .salvagedGoodsAndWrecks, .smallScaleBorderTrade, .otherUnlistedGoods]⟩

@[legal_model] def specialGoodsRegimeTerms :
    LegalModel.EnumerationMapping specialGoodsRegimes where
  entries :=
    [("进出境集装箱", [.containers]),
     ("打捞进出境货物和沉船", [.salvagedGoodsAndWrecks]),
     ("边境小额贸易进出口货物", [.smallScaleBorderTrade]),
     ("本法未具体列明的其他进出境货物", [.otherUnlistedGoods])]

/-- 第 39 条：确认上述特殊货物监管办法由海关总署单独制定或会同国务院有关部门制定。 -/
@[legal_model] def specialGoodsRulemakingRule :
    LegalModel (SpecialGoodsRegime → FactStatus → FactStatus → FactStatus) :=
  ⟨{ specialGoodsRegimes.reading with
     conclusion := "四类特殊进出境货物监管办法由海关总署单独或会同国务院有关部门制定即符合第39条授权主体。"
     scopeNote := "地方政府自行出台的办法不属第39条授权主体。"
     externalFacts := ["特殊货物类别、是否由海关总署制定、是否由海关总署会同国务院有关部门制定。"] },
   fun _regime byGacc byGaccJointlyWithStateCouncilDepts =>
     byGacc.or byGaccJointlyWithStateCouncilDepts⟩

theorem art39_rulemaking_iff (r : SpecialGoodsRegime) (g j : FactStatus) :
    specialGoodsRulemakingRule.expected r g j = .established ↔
      g = .established ∨ j = .established := by
  simp [specialGoodsRulemakingRule, or_eq_established_iff]

/-- 第 40 条国家禁止性或限制性进出境监管的法定依据层级。 -/
@[legal_model, legal_non_action] inductive ProhibitionAuthorityTier where
  | nationalLaw
  | adminRegulation
  | stateCouncilProvision
  | authorizedDepartmentProvision
  | unauthorizedLocalOrDeptRule
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非第40条列明合法依据层级的无授权规范标记"] ProhibitionAuthorityTier.unauthorizedLocalOrDeptRule

@[legal_model] def prohibitionAuthorityTiers : LegalModel (List ProhibitionAuthorityTier) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 40 "1"
       "国家对进出境货物、物品有禁止性或者限制性规定的，海关依据法律、行政法规、国务院的规定或者国务院有关部门依据法律、行政法规的授权作出的规定实施监管。具体监管办法由海关总署制定。"
     methods := [.literal]
     conclusion := "第40条严格限定禁限进出境监管依据为法律、行政法规、国务院规定及获法律行政法规授权的国务院有关部门规定四类。"
     scopeNote := "国务院有关部门未获法律或行政法规授权单方增设禁限的，不构成本条法定依据。" },
   [.nationalLaw, .adminRegulation, .stateCouncilProvision, .authorizedDepartmentProvision]⟩

@[legal_model] def prohibitionAuthorityTierTerms :
    LegalModel.EnumerationMapping prohibitionAuthorityTiers where
  entries :=
    [("法律", [.nationalLaw]),
     ("行政法规", [.adminRegulation]),
     ("国务院的规定", [.stateCouncilProvision]),
     ("国务院有关部门依据法律、行政法规的授权作出的规定", [.authorizedDepartmentProvision])]

/-- 第 40 条：核验拟据以实施禁限监管的规范是否属于法定四类依据层级。 -/
@[legal_model] def prohibitionSupervisionBasisRule :
    LegalModel (ProhibitionAuthorityTier → FactStatus) :=
  ⟨{ prohibitionAuthorityTiers.reading with
     conclusion := "仅四类法定高位阶或经法律行政法规授权的规范可作为海关禁限监管依据。"
     scopeNote := "具体监管操作办法由海关总署制定，但不得突破四类实体禁限来源。"
     externalFacts := ["所依据禁限规定的制定层级与授权来源。"] },
   fun
     | .unauthorizedLocalOrDeptRule => .negated
     | _ => .established⟩

theorem art40_unauthorized_rule_rejected :
    prohibitionSupervisionBasisRule.expected .unauthorizedLocalOrDeptRule = .negated ∧
    prohibitionSupervisionBasisRule.expected .authorizedDepartmentProvision = .established := by
  exact ⟨rfl, rfl⟩

/-! ## 第四十一条至第四十五条：原产地、商品归类、预裁定、知识产权保护与三年稽查 -/

/-- 第 41 条：进出口货物原产地须按国家有关原产地规则确定。 -/
@[legal_model] def originDeterminationRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 41 "1"
       "进出口货物的原产地按照国家有关原产地规则的规定确定。"
     methods := [.literal]
     conclusion := "进出口货物原产地的确定须遵循国家有关原产地规则。"
     scopeNote := "具体非优惠与优惠原产地判定标准见《进出口货物原产地条例》及自由贸易协定。"
     externalFacts := ["对象是否为进出口货物、是否按照国家有关原产地规则确定。"] },
   fun isImportExportGoods followsNationalOriginRules =>
     isImportExportGoods.and followsNationalOriginRules⟩

theorem art41_origin_iff (g r : FactStatus) :
    originDeterminationRule.expected g r = .established ↔
      g = .established ∧ r = .established := by
  simp [originDeterminationRule, FactStatus.and_eq_established_iff]

/-- 第 42 条商品归类与化验检验权输入。 -/
@[legal_model] structure ClassificationInput where
  isImportExportGoods : FactStatus
  followsNationalClassificationRules : FactStatus
  customsDeemsLabTestingNecessary : FactStatus
  labResultCertifiedByCustoms : FactStatus

/-- 第 42 条两款依次输出：（1）按国家商品归类规定确定归类合规、（2）海关有权要求提供资料并
在必要时组织化验检验且以海关认定结果作为归类依据。 -/
@[legal_model] def commodityClassificationRule :
    LegalModel (ClassificationInput → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 42 "2"
       "海关可以要求进出口货物的收发货人提供确定商品归类所需的有关资料；必要时，海关可以组织化验、检验，并将海关认定的化验、检验结果作为商品归类的依据。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 42 "1"
          "进出口货物的商品归类按照国家有关商品归类的规定确定。",
          .relatedProvision, "第42条第1款确立国家商品归类规则基准。"⟩]
     methods := [.literal]
     conclusion := "商品归类依国家有关规定确定；必要时海关可组织化验检验，并以海关认定的化验检验结果作为归类依据，不因通关免验而消灭。"
     scopeNote := "未经海关认定的第三方化验单不自动构成本条归类依据。"
     externalFacts := ["是否属进出口货物、是否按国家归类规定确定、海关是否认为必要组织化验检验、化验结果是否经海关认定。"] },
   fun i =>
     (i.isImportExportGoods.and i.followsNationalClassificationRules,
      i.isImportExportGoods.and
        (i.customsDeemsLabTestingNecessary.and i.labResultCertifiedByCustoms))⟩

theorem art42_labResult_requires_customs_certification (i : ClassificationInput) :
    (commodityClassificationRule.expected i).2 = .established ↔
      i.isImportExportGoods = .established ∧
      i.customsDeemsLabTestingNecessary = .established ∧
      i.labResultCertifiedByCustoms = .established := by
  simp [commodityClassificationRule, FactStatus.and_eq_established_iff]

/-- 第 43 条预先行政裁定输入。 -/
@[legal_model] structure AdvanceRulingInput where
  applicantIsForeignTradeOperator : FactStatus
  writtenApplicationSubmitted : FactStatus
  goodsIntendedForImportOrExport : FactStatus
  identicalGoods : FactStatus
  rulingIssued : FactStatus
  appliedSameRuling : FactStatus
  rulingPublished : FactStatus

/-- 第 43 条三款依次输出：（1）受理并作出预裁定的法定前提、（2）相同货物适用相同归类预裁定的
平等适用合规、（3）海关公布已作出预裁定的义务履行。 -/
@[legal_model] def advanceRulingRule :
    LegalModel (AdvanceRulingInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 43 "1"
       "海关可以根据对外贸易经营者提出的书面申请，对拟作进口或者出口的货物预先作出商品归类等行政裁定。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 43 "2"
          "进口或者出口相同货物，应当适用相同的商品归类行政裁定。",
          .relatedProvision, "第43条第2款确立相同货物适用相同商品归类行政裁定的平等原则。"⟩,
        ⟨supervisedGoodsFlows.reading.source.atPosition 43 "3"
          "海关对所作出的商品归类等行政裁定，应当予以公布。",
          .relatedProvision, "第43条第3款确立行政裁定公开义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "预裁定须由对外贸易经营者对拟进出口货物提出书面申请；相同货物须适用相同归类裁定；已作出的预裁定须对外公布。"
     scopeNote := "口头咨询或非对外贸易经营者不满足第1款法定申请形式。"
     externalFacts := ["申请人资格、是否书面申请、货物是否拟进出口、是否属相同货物并适用相同裁定、裁定是否已公布。"] },
   fun i =>
     (i.applicantIsForeignTradeOperator.and
        (i.writtenApplicationSubmitted.and i.goodsIntendedForImportOrExport),
      (i.rulingIssued.and i.identicalGoods).not.or i.appliedSameRuling,
      i.rulingIssued.not.or i.rulingPublished)⟩

theorem art43_advanceRuling_iff (i : AdvanceRulingInput) :
    (advanceRulingRule.expected i).1 = .established ↔
      i.applicantIsForeignTradeOperator = .established ∧
      i.writtenApplicationSubmitted = .established ∧
      i.goodsIntendedForImportOrExport = .established := by
  simp [advanceRulingRule, FactStatus.and_eq_established_iff]

/-- 第 44 条知识产权海关保护与如实申报举证输入。 -/
@[legal_model] structure IpBorderProtectionInput where
  protectedByPrcLawOrAdminReg : FactStatus
  ipDeclarationRequired : FactStatus
  truthfullyDeclaredIpStatus : FactStatus
  submittedLawfulUseProof : FactStatus

/-- 第 44 条两款依次输出：（1）海关依法实施知识产权保护的前提、（2）需要申报知识产权状况时
收发货人及其代理人如实申报并提交合法使用证明的合规状态。 -/
@[legal_model] def ipBorderProtectionRule :
    LegalModel (IpBorderProtectionInput → FactStatus × FactStatus) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 44 "2"
       "需要向海关申报知识产权状况的，进出口货物收发货人及其代理人应当按照国家规定向海关如实申报有关知识产权状况，并提交合法使用有关知识产权的证明文件。"
     supporting :=
       [⟨supervisedGoodsFlows.reading.source.atPosition 44 "1"
          "海关依照法律、行政法规的规定，对与进出境货物有关的知识产权实施保护。",
          .relatedProvision, "第44条第1款确立知识产权海关保护的法律法规依据。"⟩]
     methods := [.literal]
     conclusion := "海关依法对与进出境货物有关的受法律行政法规保护的知识产权实施保护；需要申报知识产权状况的，须同时如实申报并提交合法使用证明文件。"
     scopeNote := "侵权进出境货物的没收与罚款责任见第91条。"
     externalFacts := ["涉案知识产权是否受中国法律行政法规保护、是否需要向海关申报、是否如实申报、是否提交合法使用证明文件。"] },
   fun i =>
     (i.protectedByPrcLawOrAdminReg,
      i.ipDeclarationRequired.not.or
        (i.truthfullyDeclaredIpStatus.and i.submittedLawfulUseProof))⟩

theorem art44_ipDeclaration_requires_both (p t u : FactStatus) :
    (ipBorderProtectionRule.expected ⟨p, .established, t, u⟩).2 = .established ↔
      t = .established ∧ u = .established := by
  simp [ipBorderProtectionRule, FactStatus.not, or_eq_established_iff,
    FactStatus.and_eq_established_iff]

/-- 第 45 条海关稽查货物类型：一般进出口货物 vs 保税货物/减免税进口货物。 -/
@[legal_model, legal_non_action] inductive AuditGoodsTrack where
  | ordinaryImportExport
  | bondedOrDutyReducedExempt
  deriving DecidableEq, Repr

@[legal_model] def auditGoodsTracks : LegalModel (List AuditGoodsTrack) :=
  ⟨{ source := supervisedGoodsFlows.reading.source.atPosition 45 "1"
       "自进出口货物放行之日起三年内或者在保税货物、减免税进口货物的海关监管期限内及其后的三年内，海关可以对与进出口货物直接有关的企业、单位的会计帐簿、会计凭证、报关单证以及其他有关资料和有关进出口货物实施稽查。具体办法由国务院规定。"
     methods := [.literal]
     conclusion := "第45条按一般进出口货物（放行日起三年内）与保税或减免税进口货物（监管期限内及其后三年内）分设两条公历稽查期。"
     scopeNote := "仅判断法定稽查期限与直接关联企业单位主体要件。" },
   [.ordinaryImportExport, .bondedOrDutyReducedExempt]⟩

@[legal_model] def auditGoodsTrackTerms : LegalModel.EnumerationMapping auditGoodsTracks where
  entries :=
    [("进出口货物", [.ordinaryImportExport]),
     ("保税货物、减免税进口货物", [.bondedOrDutyReducedExempt])]

/-- 第 45 条海关稽查输入。
- `ordinaryImportExport`：`anchorDate` 为放行日，截止日为 `anchorDate.addYearsClamped? 3`；
- `bondedOrDutyReducedExempt`：`anchorDate` 为监管起算日，`supervisionEndDate` 为监管届满日，
  允许期间覆盖自 `anchorDate` 至 `supervisionEndDate.addYearsClamped? 3`。 -/
@[legal_model] structure CustomsAuditInput where
  track : AuditGoodsTrack
  directlyRelatedEnterpriseOrUnit : FactStatus
  anchorDate : Ymd
  supervisionEndDate : Ymd
  auditDate : Ymd

/-- 第 45 条：采用精确公历年算术判断海关是否处于法定三年稽查窗口内。 -/
@[legal_model] def customsAuditWindowRule : LegalModel (CustomsAuditInput → FactStatus) :=
  ⟨{ auditGoodsTracks.reading with
     conclusion := "一般进出口货物自放行日起三年内可稽查；保税及减免税进口货物在监管期限内及监管届满后三年内均可稽查，且被稽查对象须为与进出口货物直接有关的企业或单位。"
     scopeNote := "公历对应周年日计入期内，无对应日（如闰年2月29日后三年）取当月末日2月28日。"
     assumptions := ["保税及减免税货物须满足监管起算日不晚于监管届满日，否则返回未决。"]
     externalFacts := ["货物所属稽查轨道、企业单位是否与进出口货物直接有关、放行日或监管起止日及拟实施稽查日。"] },
   fun i =>
     let windowStatus : FactStatus :=
       match i.track with
       | .ordinaryImportExport =>
         withinCalendarWindow i.anchorDate i.auditDate (i.anchorDate.addYearsClamped? 3)
       | .bondedOrDutyReducedExempt =>
         if i.anchorDate.valid && i.supervisionEndDate.valid && i.anchorDate.le i.supervisionEndDate then
           withinCalendarWindow i.anchorDate i.auditDate (i.supervisionEndDate.addYearsClamped? 3)
         else .undetermined
     i.directlyRelatedEnterpriseOrUnit.and windowStatus⟩

/-- 第 45 条一般货物闰年三年公历端点定理：2024-02-29 放行的货物，三年稽查期截止于 2027-02-28，
2027-03-01 起超出一般三年稽查期。 -/
theorem art45_ordinary_leapYear_boundary :
    customsAuditWindowRule.expected
      ⟨.ordinaryImportExport, .established, ⟨2024, 2, 29⟩, ⟨2024, 2, 29⟩, ⟨2027, 2, 28⟩⟩ =
      .established ∧
    customsAuditWindowRule.expected
      ⟨.ordinaryImportExport, .established, ⟨2024, 2, 29⟩, ⟨2024, 2, 29⟩, ⟨2027, 3, 1⟩⟩ =
      .negated := by
  exact ⟨by decide, by decide⟩

/-- 第 28 条第 2 款通关免验与第 42 条第 2 款归类化验、第 45 条事后稽查的正交定理
（回应第 28(2) 与第 42(2)/45(1) 规范张力候选）：
即使货物在通关环节依法获批免验，海关在必要时仍可行使第 42 条第 2 款商品归类化验认定权，
且在法定三年（或保税监管期加三年）窗口内仍可行使第 45 条稽查权。 -/
theorem art28p2_exemption_orthogonal_to_classification_and_audit :
    inspectionExemptionRule.expected .established .established = .established ∧
    (commodityClassificationRule.expected
      ⟨.established, .established, .established, .established⟩).2 = .established ∧
    customsAuditWindowRule.expected
      ⟨.bondedOrDutyReducedExempt, .established, ⟨2024, 1, 10⟩, ⟨2026, 1, 10⟩, ⟨2029, 1, 10⟩⟩ =
      .established := by
  exact ⟨rfl, rfl, by decide⟩

-- 条款定位回归检验
example :
    [supervisedGoodsFlows.reading.source, art24p1DeclarationAndLicenseRule.reading.source,
     declarationForms.reading.source, postAcceptanceImmutabilityRule.reading.source,
     inspectionExemptionRule.reading.source, releasePrerequisiteRule.reading.source,
     misdeliveryExtensionReadings.reading.source, perishableAndAbandonedGoodsRule.reading.source,
     bondedOperationsRule.reading.source, processingTradeRule.reading.source,
     specialSupervisionZoneRule.reading.source, clearanceLocationRule.reading.source,
     transitGoodsRule.reading.source, sealAndJudicialDisposalRule.reading.source,
     supervisedWarehousingRule.reading.source, specialGoodsRegimes.reading.source,
     prohibitionAuthorityTiers.reading.source, originDeterminationRule.reading.source,
     commodityClassificationRule.reading.source, advanceRulingRule.reading.source,
     ipBorderProtectionRule.reading.source, auditGoodsTracks.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(23, "1"), (24, "1"), (25, "1"), (26, "1"), (28, "2"), (29, "1"), (30, "2"), (30, "3"),
     (32, "1"), (33, "1"), (34, "1"), (35, "1"), (36, "1"), (37, "2"), (38, "3"), (39, "1"),
     (40, "1"), (41, "1"), (42, "2"), (43, "1"), (44, "2"), (45, "1")] := by rfl

/-! ## 三态否定与完整刻画补充定理 -/

theorem art23_goodsSupervisionSpan_negated_iff (i : GoodsStageInput) :
    goodsSupervisionSpanRule.expected i = .negated ↔
      match i.flow with
      | .importGoods => i.hasEnteredTerritory = .negated ∨ i.customsFormalitiesCompleted = .established
      | .exportGoods => i.declaredToCustoms = .negated ∨ i.hasExitedTerritory = .established
      | .transitGoods | .transshipmentGoods | .throughGoods =>
        i.hasEnteredTerritory = .negated ∨ i.hasExitedTerritory = .established := by
  cases h : i.flow <;>
    simp [goodsSupervisionSpanRule, h, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art24p1_declarationAndLicense_tristate_iff (i : DeclarationAndLicenseInput) :
    ((art24p1DeclarationAndLicenseRule.expected i).1 = .established ↔
      i.truthfullyDeclared = .established ∧ i.presentedRequiredDocuments = .established) ∧
    ((art24p1DeclarationAndLicenseRule.expected i).1 = .negated ↔
      i.truthfullyDeclared = .negated ∨ i.presentedRequiredDocuments = .negated) ∧
    ((art24p1DeclarationAndLicenseRule.expected i).2 = .negated ↔
      i.subjectToImportExportRestriction = .negated ∨ i.holdsImportExportLicense = .established) := by
  simp [art24p1DeclarationAndLicenseRule, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art25_declarationForm_negated_iff (f : DeclarationForm → FactStatus) :
    declarationFormComplianceRule.expected f = .negated ↔
      f .paperDeclaration = .negated ∨ f .electronicDataDeclaration = .negated := by
  simp [declarationFormComplianceRule, FactStatus.and_eq_negated_iff]

theorem art26_immutability_tristate_iff (a e : FactStatus) :
    ((postAcceptanceImmutabilityRule.expected a e).1 = .established ↔
      a = .established ∧ e = .negated) ∧
    ((postAcceptanceImmutabilityRule.expected a e).1 = .negated ↔
      a = .negated ∨ e = .established) ∧
    ((postAcceptanceImmutabilityRule.expected a e).2 = .established ↔
      a = .established ∧ e = .established) ∧
    ((postAcceptanceImmutabilityRule.expected a e).2 = .negated ↔
      a = .negated ∨ e = .negated) := by
  simp [postAcceptanceImmutabilityRule, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art28p2_exemption_negated_iff (s g : FactStatus) :
    inspectionExemptionRule.expected s g = .negated ↔
      s = .negated ∨ g = .negated := by
  simp [inspectionExemptionRule, FactStatus.and_eq_negated_iff]

theorem art29_release_negated_iff (i : ReleasePrerequisiteInput) :
    releasePrerequisiteRule.expected i = .negated ↔
      i.customsSpecialPermission = .negated ∧
      i.taxFullyPaid = .negated ∧
      i.guaranteeProvided = .negated := by
  simp [releasePrerequisiteRule, FactStatus.or_eq_negated_iff]

theorem art30p3p4_perishable_and_abandoned_negated_iff (w u a : FactStatus) :
    ((perishableAndAbandonedGoodsRule.expected w u a).1 = .negated ↔
      w = .negated ∨ u = .negated) ∧
    ((perishableAndAbandonedGoodsRule.expected w u a).2 = .negated ↔
      a = .negated) := by
  simp [perishableAndAbandonedGoodsRule, FactStatus.and_eq_negated_iff]

theorem art32_bondedOperations_tristate_iff (i : BondedOperationsInput) :
    ((bondedOperationsRule.expected i).1 = .negated ↔
      i.meetsSupervisionRequirements = .negated ∨
      i.approvedByCustoms = .negated ∨
      i.registeredWithCustoms = .negated) ∧
    ((bondedOperationsRule.expected i).2 = .established ↔
      i.transferringOrMovingBondedGoods = .negated ∨
      (i.handledTransferFormalities = .established ∧
       i.acceptedSupervisionAndInspection = .established)) ∧
    ((bondedOperationsRule.expected i).2 = .negated ↔
      i.transferringOrMovingBondedGoods = .established ∧
      (i.handledTransferFormalities = .negated ∨
       i.acceptedSupervisionAndInspection = .negated)) := by
  simp [bondedOperationsRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art33_processingTrade_tristate_iff (i : ProcessingTradeInput) :
    (processingTradeRule.expected i).1 = i.filedWithCustoms ∧
    ((processingTradeRule.expected i).2.1 = .established ↔
      i.filedWithCustoms = .established ∧ i.reExportedWithinPeriod = .established) ∧
    ((processingTradeRule.expected i).2.1 = .negated ↔
      i.filedWithCustoms = .negated ∨ i.reExportedWithinPeriod = .negated) ∧
    ((processingTradeRule.expected i).2.2 = .established ↔
      i.taxMode = .upfrontTaxedInputs ∨
      (i.taxMode = .bondedInputs ∧
       (i.soldDomestically = .negated ∨
        i.subjectToImportRestriction = .negated ∨
        i.importLicenseSubmitted = .established))) ∧
    ((processingTradeRule.expected i).2.2 = .negated ↔
      i.taxMode = .bondedInputs ∧
      i.soldDomestically = .established ∧
      i.subjectToImportRestriction = .established ∧
      i.importLicenseSubmitted = .negated) := by
  cases h : i.taxMode <;>
    simp [processingTradeRule, h, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
      FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art34_specialZone_negated_iff (a t : FactStatus) :
    specialSupervisionZoneRule.expected a t = .negated ↔
      a = .negated ∨ t = .negated := by
  simp [specialSupervisionZoneRule, FactStatus.and_eq_negated_iff]

theorem art35_clearanceLocation_tristate_iff (i : ClearanceLocationInput) :
    ((clearanceLocationRule.expected i).1 = .negated ↔
      i.atEntryOrExitPortCustoms = .negated ∧
      (i.partyAppliedForTransit = .negated ∨
       i.customsConsentedTransit = .negated ∨
       i.destinationOrOriginHasCustoms = .negated ∨
       i.transitMeetsSupervision = .negated)) ∧
    ((clearanceLocationRule.expected i).2 = .established ↔
      i.viaCablePipelineOrSpecialMode = .negated ∨
      i.periodicDeclaredToDesignatedCustoms = .established) ∧
    ((clearanceLocationRule.expected i).2 = .negated ↔
      i.viaCablePipelineOrSpecialMode = .established ∧
      i.periodicDeclaredToDesignatedCustoms = .negated) := by
  simp [clearanceLocationRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem art36_transitGoods_tristate_iff (d s n : FactStatus) :
    ((transitGoodsRule.expected d s n).1 = .negated ↔ d = .negated ∨ s = .negated) ∧
    (transitGoodsRule.expected d s n).2 = n := by
  simp [transitGoodsRule, FactStatus.and_eq_negated_iff]

theorem art37p2p3_seal_and_disposal_negated_iff (s u j : FactStatus) :
    ((sealAndJudicialDisposalRule.expected s u j).1 = .negated ↔ s = .negated ∨ u = .negated) ∧
    ((sealAndJudicialDisposalRule.expected s u j).2 = .negated ↔ j = .negated) := by
  simp [sealAndJudicialDisposalRule, FactStatus.and_eq_negated_iff]

theorem art38_supervisedWarehousing_tristate_iff (i : SupervisedWarehousingInput) :
    ((supervisedWarehousingRule.expected i).1 = .established ↔
      (i.operatesWarehousingBusiness = .negated ∨ i.registeredAndCompliant = .established) ∧
      (i.storedOutsideSurveillanceZone = .negated ∨ i.customsConsentedAndSupervised = .established)) ∧
    ((supervisedWarehousingRule.expected i).1 = .negated ↔
      (i.operatesWarehousingBusiness = .established ∧ i.registeredAndCompliant = .negated) ∨
      (i.storedOutsideSurveillanceZone = .established ∧ i.customsConsentedAndSupervised = .negated)) ∧
    ((supervisedWarehousingRule.expected i).2 = .established ↔
      (((i.operatesWarehousingBusiness = .established ∧ i.registeredAndCompliant = .negated) ∨
        (i.storedOutsideSurveillanceZone = .established ∧ i.customsConsentedAndSupervised = .negated)) ∨
       i.damagedOrLostInCustody = .established) ∧
      i.causedByForceMajeure = .negated) ∧
    ((supervisedWarehousingRule.expected i).2 = .negated ↔
      (((i.operatesWarehousingBusiness = .negated ∨ i.registeredAndCompliant = .established) ∧
        (i.storedOutsideSurveillanceZone = .negated ∨ i.customsConsentedAndSupervised = .established)) ∧
       i.damagedOrLostInCustody = .negated) ∨
      i.causedByForceMajeure = .established) := by
  simp [supervisedWarehousingRule, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art39_rulemaking_negated_iff (r : SpecialGoodsRegime) (g j : FactStatus) :
    specialGoodsRulemakingRule.expected r g j = .negated ↔
      g = .negated ∧ j = .negated := by
  simp [specialGoodsRulemakingRule, FactStatus.or_eq_negated_iff]

theorem art40_prohibitionSupervisionBasis_tristate_iff (t : ProhibitionAuthorityTier) :
    (prohibitionSupervisionBasisRule.expected t = .established ↔
      t ≠ .unauthorizedLocalOrDeptRule) ∧
    (prohibitionSupervisionBasisRule.expected t = .negated ↔
      t = .unauthorizedLocalOrDeptRule) := by
  cases t <;> decide

theorem art41_origin_negated_iff (g r : FactStatus) :
    originDeterminationRule.expected g r = .negated ↔
      g = .negated ∨ r = .negated := by
  simp [originDeterminationRule, FactStatus.and_eq_negated_iff]

theorem art42_commodityClassification_tristate_iff (i : ClassificationInput) :
    ((commodityClassificationRule.expected i).1 = .established ↔
      i.isImportExportGoods = .established ∧ i.followsNationalClassificationRules = .established) ∧
    ((commodityClassificationRule.expected i).1 = .negated ↔
      i.isImportExportGoods = .negated ∨ i.followsNationalClassificationRules = .negated) ∧
    ((commodityClassificationRule.expected i).2 = .negated ↔
      i.isImportExportGoods = .negated ∨
      i.customsDeemsLabTestingNecessary = .negated ∨
      i.labResultCertifiedByCustoms = .negated) := by
  simp [commodityClassificationRule, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art43_advanceRuling_tristate_iff (i : AdvanceRulingInput) :
    ((advanceRulingRule.expected i).1 = .negated ↔
      i.applicantIsForeignTradeOperator = .negated ∨
      i.writtenApplicationSubmitted = .negated ∨
      i.goodsIntendedForImportOrExport = .negated) ∧
    ((advanceRulingRule.expected i).2.1 = .established ↔
      (i.rulingIssued = .negated ∨ i.identicalGoods = .negated) ∨
      i.appliedSameRuling = .established) ∧
    ((advanceRulingRule.expected i).2.1 = .negated ↔
      i.rulingIssued = .established ∧ i.identicalGoods = .established ∧
      i.appliedSameRuling = .negated) ∧
    ((advanceRulingRule.expected i).2.2 = .established ↔
      i.rulingIssued = .negated ∨ i.rulingPublished = .established) ∧
    ((advanceRulingRule.expected i).2.2 = .negated ↔
      i.rulingIssued = .established ∧ i.rulingPublished = .negated) := by
  simp [advanceRulingRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, and_assoc]

theorem art44_ipBorderProtection_tristate_iff (i : IpBorderProtectionInput) :
    (ipBorderProtectionRule.expected i).1 = i.protectedByPrcLawOrAdminReg ∧
    ((ipBorderProtectionRule.expected i).2 = .established ↔
      i.ipDeclarationRequired = .negated ∨
      (i.truthfullyDeclaredIpStatus = .established ∧ i.submittedLawfulUseProof = .established)) ∧
    ((ipBorderProtectionRule.expected i).2 = .negated ↔
      i.ipDeclarationRequired = .established ∧
      (i.truthfullyDeclaredIpStatus = .negated ∨ i.submittedLawfulUseProof = .negated)) := by
  simp [ipBorderProtectionRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

end CnLaw.Semantics.Administrative.CustomsLaw.GoodsSupervision
