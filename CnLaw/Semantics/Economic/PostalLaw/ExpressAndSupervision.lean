import CnLaw.Semantics.Economic.PostalLaw.Editions

/-!
# 《中华人民共和国邮政法》第六章（续：第 53 条第 4 款、54、57–60 条）与第七章 监督检查（第 61–66 条）

版本：2015-04-24 第二次修正，同日施行（`cn_05_006`）。
涵盖条文：第 53（第 4 款）、54、57、58、59、60、61、62、63、64、65、66 条（11 条未覆盖条文 + 第 53 条第 4 款）。
说明：第 51、52、53（第 1–3 款）、55、56 条已由既有模块 `PostalServices.Access` 独立建模，本文件不改动既有模块。

## 阅读导航
- 第 53 条第 4 款：凭快递业务经营许可证办理市场主体登记的前置顺序（同步记录“工商行政管理部门”机构改革沿革与“先照后证”衔接争点）；
- 第 54、57、58、60 条：快递企业设分支/合并/分立备案、国际快递监管与报关数据提供、停止经营三项累计义务、行业协会自律与从业人员三项培训；
- 第 59 条：快递企业与快件准用条款的精确范围矩阵（明确证明快件赔偿转致第 45 条第 2 款民事法律而非第 47 条三倍资费限额，同时将第 22 条《合同法》废止引文波及快递行业）；
- 第 61–66 条：四类监督检查措施及第 4 项负责人批准与**禁止开拆信件**硬边界、经营报告义务、**不少于二人执法且出示证件**人数门禁、商业秘密保密、30 日申诉答复期限与违法举报处理。
-/

namespace CnLaw.Semantics.Economic.PostalLaw.ExpressAndSupervision
open CnLaw CnLaw.Organization CnLaw.Semantics.Economic.PostalLaw

/-! ## 第六章 快递业务（未覆盖条文及第 53 条第 4 款） -/

/-- 第 53 条第 4 款：凭快递业务经营许可证向登记机关依法办理登记后方可经营快递业务。 -/
@[legal_model] def postLicenseCommercialRegistration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 53) "4"
        "申请人凭快递业务经营许可证向工商行政管理部门依法办理登记后，方可经营快递业务。"
     methods := [.literal]
     conclusion := "依2015年条文字面顺序，须先取得快递业务经营许可证并凭该证向登记机关依法办理登记，方可经营快递业务。"
     scopeNote := "条文沿用2018年机构改革前名称“工商行政管理部门”（现由市场监督管理部门依《市场主体登记管理条例》第2、5条承接登记职能）；实务中“先照后证”改革对登记顺序之调整须结合最新商事登记规范另核。"
     externalFacts := ["是否已取得快递业务经营许可证、是否已依法办理市场主体登记、登记是否以许可为凭或符合商事登记改革安排。"] },
   fun hasExpressLicense businessRegistered licensePrecededRegistration =>
     FactStatus.all [hasExpressLicense, businessRegistered, licensePrecededRegistration]⟩

theorem art53_4_requires_both_license_and_registration (l r s : FactStatus) :
    postLicenseCommercialRegistration.expected l r s = .established ↔
      l = .established ∧ r = .established ∧ s = .established := by
  simp [postLicenseCommercialRegistration, FactStatus.all, fs_and_established]

/-- 第 54 条：快递企业设立分支机构或者合并、分立向邮政管理部门备案义务。 -/
@[legal_model] def expressStructureChangeFiling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 54) "1"
        "邮政企业以外的经营快递业务的企业（以下称快递企业）设立分支机构或者合并、分立的，应当向邮政管理部门备案。"
     methods := [.literal]
     conclusion := "属于快递企业且发生设立分支机构、合并或分立任一变更时，须向邮政管理部门备案；未备案衔接第73条第1项罚款。"
     scopeNote := "邮政企业本身不落入本条所称“快递企业”定义；不替代市场主体变更登记。"
     externalFacts := ["是否属邮政企业以外的快递企业、设立分支机构/合并/分立事实及向邮政管理部门备案事实。"] },
   fun isExpressEnterprise branchCreated merged divided filedWithRegulator =>
     if isExpressEnterprise = .established then
       let triggered := branchCreated.or (merged.or divided)
       triggered.not.or filedWithRegulator
     else .undetermined⟩

theorem art54_filing_required_on_any_change (b m d f : FactStatus) :
    expressStructureChangeFiling.expected .established b m d f = .established ↔
      (b = .negated ∧ m = .negated ∧ d = .negated) ∨ f = .established := by
  cases b <;> cases m <;> cases d <;> cases f <;> decide

/-- 第 57 条：经营国际快递业务接受监管与依要求提供报关数据义务。 -/
@[legal_model] def internationalExpressSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 57) "1"
        "经营国际快递业务应当接受邮政管理部门和有关部门依法实施的监管。邮政管理部门和有关部门可以要求经营国际快递业务的企业提供报关数据。"
     methods := [.literal]
     conclusion := "经营国际快递业务的企业须接受邮政管理部门和有关部门依法监管，且在相关部门依法要求时提供报关数据。"
     scopeNote := "未提出报关数据要求时，仅核验一般依法接受监管义务；非国际快递业务不适用本条。"
     externalFacts := ["是否经营国际快递业务、接受依法监管事实、是否被要求提供报关数据及实际提供情况。"] },
   fun isIntlExpress acceptedSupervision dataRequested dataProvided =>
     if isIntlExpress = .established then
       acceptedSupervision.and (dataRequested.not.or dataProvided)
     else .undetermined⟩

theorem art57_data_required_when_requested (a p : FactStatus) :
    internationalExpressSupervision.expected .established a .established p = .established ↔
      a = .established ∧ p = .established := by
  cases a <;> cases p <;> decide

/-- 第 58 条：快递企业停止经营快递业务的三项累计退出义务（缺一即触犯第 73 条第 4 项）。 -/
@[legal_model] def expressCessationDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 58) "1"
        "快递企业停止经营快递业务的，应当书面告知邮政管理部门，交回快递业务经营许可证，并对尚未投递的快件按照国务院邮政管理部门的规定妥善处理。"
     methods := [.literal]
     conclusion := "快递企业停止经营须同时履行书面告知邮政管理部门、交回快递业务经营许可证、按国务院邮政管理部门规定妥善处理尚未投递快件三项义务。"
     scopeNote := "三项义务缺任一项即不合规，对应第73条第4项法律责任。"
     externalFacts := ["快递企业身份、停止经营事实、书面告知、交回许可证及妥善处理未投递快件事实。"] },
   fun isExpress stoppingBusiness writtenNotice licenseReturned undeliveredHandled =>
     if isExpress.and stoppingBusiness = .established then
       FactStatus.all [writtenNotice, licenseReturned, undeliveredHandled]
     else .undetermined⟩

theorem art58_cessation_requires_all_three (n l u : FactStatus) :
    expressCessationDuties.expected .established .established n l u = .established ↔
      n = .established ∧ l = .established ∧ u = .established := by
  simp [expressCessationDuties, FactStatus.all, fs_and_established]

/-- 第 59 条准用条款精确索引：将本法四类条文分别准用于快递企业、快件处理场所、快件及快件损失赔偿。 -/
@[legal_model] structure ExpressCrossReferenceResult where
  /-- 适用邮政企业及其从业人员规定（第 6、21、22、24、25、26.1、35.2、36 条）。 -/
  appliesEnterpriseRule : Bool
  /-- 适用邮件处理场所规定（第 11 条）。 -/
  appliesProcessingFacilityRule : Bool
  /-- 适用邮件规定（第 3.2、26.2、35.1、36、37 条）。 -/
  appliesItemRule : Bool
  /-- 适用第 45 条第 2 款民事法律赔偿规则（而非第 47 条三倍资费限额）。 -/
  appliesCivilCompensationRule : Bool

/-- 第 59 条：按目标条号判定该条是否经第 59 条准用于快递企业或快件。 -/
@[legal_model] def expressMutatisMutandisScope :
    LegalModel (Nat → ExpressCrossReferenceResult) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 59) "1"
        "本法第六条、第二十一条、第二十二条、第二十四条、第二十五条、第二十六条第一款、第三十五条第二款、第三十六条关于邮政企业及其从业人员的规定，适用于快递企业及其从业人员；第十一条关于邮件处理场所的规定，适用于快件处理场所；第三条第二款、第二十六条第二款、第三十五条第一款、第三十六条、第三十七条关于邮件的规定，适用于快件；第四十五条第二款关于邮件的损失赔偿的规定，适用于快件的损失赔偿。"
     methods := [.literal]
     conclusion := "第59条以封闭清单将指定条文分别准用于快递企业及从业人员、快件处理场所、快件及快件损失赔偿；明确将快件损失赔偿转致第45条第2款（适用有关民事法律），排除了第47条三倍资费限赔以及第28、29、33条邮政专属特权。"
     scopeNote := "条号仅用于精确核验第59条文本列举范围；第26条第1/2款、第35条第1/2款在结构上分属企业与快件两类准用路径。注意：准用第22条使已废止《合同法》引文同时波及全部快递企业。" },
   fun art =>
     ⟨[6, 21, 22, 24, 25, 26, 35, 36].contains art,
      art == 11,
      [3, 26, 35, 36, 37].contains art,
      art == 45⟩⟩

theorem art59_express_compensation_civil_not_art47 :
    (expressMutatisMutandisScope.expected 45).appliesCivilCompensationRule = true ∧
    (expressMutatisMutandisScope.expected 47).appliesEnterpriseRule = false ∧
    (expressMutatisMutandisScope.expected 47).appliesItemRule = false ∧
    (expressMutatisMutandisScope.expected 47).appliesCivilCompensationRule = false := by
  decide

theorem art59_propagates_art22_and_excludes_postal_privileges :
    (expressMutatisMutandisScope.expected 22).appliesEnterpriseRule = true ∧
    (expressMutatisMutandisScope.expected 28).appliesEnterpriseRule = false ∧
    (expressMutatisMutandisScope.expected 29).appliesItemRule = false ∧
    (expressMutatisMutandisScope.expected 33).appliesItemRule = false := by
  decide

/-- 对任意条号全称刻画第 59 条四类准用清单。 -/
theorem art59_mutatis_mutandis_iff (art : Nat) :
    ((expressMutatisMutandisScope.expected art).appliesEnterpriseRule = true ↔
      art ∈ [6, 21, 22, 24, 25, 26, 35, 36]) ∧
    ((expressMutatisMutandisScope.expected art).appliesProcessingFacilityRule = true ↔ art = 11) ∧
    ((expressMutatisMutandisScope.expected art).appliesItemRule = true ↔
      art ∈ [3, 26, 35, 36, 37]) ∧
    ((expressMutatisMutandisScope.expected art).appliesCivilCompensationRule = true ↔ art = 45) := by
  simp [expressMutatisMutandisScope]

/-- 第 60 条：快递行业协会自律服务职能与快递企业三项员工教育培训义务。 -/
@[legal_model] def expressAssociationAndTraining :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 60) "2"
        "经营快递业务的企业应当对其从业人员加强法制教育、职业道德教育和业务技能培训。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 60) "1"
         "经营快递业务的企业依法成立的行业协会，依照法律、行政法规及其章程规定，制定快递行业规范，加强行业自律，为企业提供信息、培训等方面的服务，促进快递行业的健康发展。", .relatedProvision, "行业协会自律与服务定位。"⟩]
     conclusion := "第一分量核验行业协会是否依法定及章程履职自律；第二分量核验经营快递业务的企业是否对从业人员同时加强法制教育、职业道德教育和业务技能培训。"
     scopeNote := "第2款三项教育培训须同时具备；本法第八章未对第60条设独立行政罚款。"
     externalFacts := ["行业协会依法及章程履职事实、企业主体属性及三项培训开展事实。"] },
   fun assocCompliant isExpressOperator legalEdu ethicsEdu skillTraining =>
     (assocCompliant,
      if isExpressOperator = .established then FactStatus.all [legalEdu, ethicsEdu, skillTraining]
      else .undetermined)⟩

theorem art60_training_requires_all_three (a l e s : FactStatus) :
    (expressAssociationAndTraining.expected a .established l e s).2 = .established ↔
      l = .established ∧ e = .established ∧ s = .established := by
  simp [expressAssociationAndTraining, FactStatus.all, fs_and_established]

theorem art60_association_and_training_iff (a op l e s : FactStatus) :
    (expressAssociationAndTraining.expected a op l e s).1 = a ∧
    ((expressAssociationAndTraining.expected a op l e s).2 = .established ↔
      op = .established ∧ l = .established ∧ e = .established ∧ s = .established) := by
  simp [expressAssociationAndTraining, fs_guarded_established, FactStatus.all, fs_and_established]

/-! ## 第七章 监督检查（第 61–66 条） -/

/-- 第 61 条明列的六项具体监督检查措施（第 1–3 项一般措施，第 4 项三类须负责人批准之强制/开拆措施）。 -/
@[legal_model, legal_non_action] inductive SupervisionMeasure where
  | onsiteInspection
  | inquireRelevantParties
  | inspectAndCopyDocuments
  | sealPremises
  | seizeTransportOrItems
  | openInspectNonLetterItem
  deriving DecidableEq, Repr

@[legal_model] def supervisionMeasures : LegalModel (List SupervisionMeasure) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 61) "1"
        "邮政管理部门依法履行监督管理职责，可以采取下列监督检查措施："
     methods := [.literal]
     supporting := [
       ⟨postalLawFamily.source .amended2015 (.ordinary 61) "1.1" "（一）进入邮政企业、快递企业或者涉嫌发生违反本法活动的其他场所实施现场检查；", .relatedProvision, "第1项现场检查。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 61) "1.2" "（二）向有关单位和个人了解情况；", .relatedProvision, "第2项了解情况。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 61) "1.3" "（三）查阅、复制有关文件、资料、凭证；", .relatedProvision, "第3项查阅复制。"⟩,
       ⟨postalLawFamily.source .amended2015 (.ordinary 61) "1.4" "（四）经邮政管理部门负责人批准，查封与违反本法活动有关的场所，扣押用于违反本法活动的运输工具以及相关物品，对信件以外的涉嫌夹带禁止寄递或者限制寄递物品的邮件、快件开拆检查。", .relatedProvision, "第4项须经负责人批准，且开拆检查严格排除信件。"⟩]
     conclusion := "第61条将一般检查措施（第1–3项）与须经邮政管理部门负责人批准之查封、扣押及非信件开拆检查（第4项）严格区分。"
     scopeNote := "第4项对信件开拆检查系绝对禁止，呼应第3条第1款通信秘密保护。" },
   [.onsiteInspection, .inquireRelevantParties, .inspectAndCopyDocuments,
    .sealPremises, .seizeTransportOrItems, .openInspectNonLetterItem]⟩

@[legal_model] def supervisionMeasureTerms : LegalModel.EnumerationMapping supervisionMeasures :=
  { entries := [
      ("实施现场检查", [.onsiteInspection]),
      ("向有关单位和个人了解情况", [.inquireRelevantParties]),
      ("查阅、复制有关文件、资料、凭证", [.inspectAndCopyDocuments]),
      ("查封与违反本法活动有关的场所", [.sealPremises]),
      ("扣押用于违反本法活动的运输工具以及相关物品", [.seizeTransportOrItems]),
      ("对信件以外的涉嫌夹带禁止寄递或者限制寄递物品的邮件、快件开拆检查", [.openInspectNonLetterItem])] }

/-- 第 61 条第 4 项硬性授权门禁：查封/扣押须经负责人批准，开拆检查还须满足“非信件”且“涉嫌夹带禁限寄物品”。 -/
@[legal_model] structure CoerciveMeasureInput where
  measure : SupervisionMeasure
  headApproved : FactStatus
  suspectedViolationLink : FactStatus
  /-- 仅对开拆检查有意义：对象是否为信件（`.established` 为信件，严禁开拆）。 -/
  isLetter : FactStatus
  suspectedContraband : FactStatus

@[legal_model] def supervisionMeasureAuthorized : LegalModel (CoerciveMeasureInput → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 61) "1.4"
        "（四）经邮政管理部门负责人批准，查封与违反本法活动有关的场所，扣押用于违反本法活动的运输工具以及相关物品，对信件以外的涉嫌夹带禁止寄递或者限制寄递物品的邮件、快件开拆检查。"
     methods := [.literal, .systematic]
     supporting := [⟨supervisionMeasures.reading.source, .relatedProvision, "一般监督检查权基准。"⟩]
     conclusion := "一般措施（第1–3项）依法履职即可采取；查封、扣押须经负责人批准且与违法活动有关；开拆检查除须负责人批准及涉嫌夹带禁限寄物品外，绝对排除信件。"
     scopeNote := "不替代第63条不少于二人并出示执法证件的程序要件。"
     externalFacts := ["措施种类、负责人批准、违法关联性、是否信件及涉嫌夹带禁限寄物品事实。"] },
   fun x =>
     match x.measure with
     | .onsiteInspection | .inquireRelevantParties | .inspectAndCopyDocuments => .established
     | .sealPremises | .seizeTransportOrItems =>
       x.headApproved.and x.suspectedViolationLink
     | .openInspectNonLetterItem =>
       FactStatus.all [x.headApproved, x.isLetter.not, x.suspectedContraband]⟩

theorem art61_regulator_cannot_open_letter (h v c : FactStatus) :
    supervisionMeasureAuthorized.expected ⟨.openInspectNonLetterItem, h, v, .established, c⟩ = .negated := by
  cases h <;> cases c <;> rfl

theorem art61_seal_seize_require_head_approval (v l c : FactStatus) :
    supervisionMeasureAuthorized.expected ⟨.sealPremises, .negated, v, l, c⟩ = .negated ∧
    supervisionMeasureAuthorized.expected ⟨.seizeTransportOrItems, .negated, v, l, c⟩ = .negated := by
  cases v <;> exact ⟨rfl, rfl⟩

/-- 第 61 条第（四）项非信件开拆检查三态充要刻画：对任意负责人批准、对象是否信件、涉嫌夹带三态
分别锁定肯定、否定与未定边界，严禁将未定并入否定。 -/
theorem art61_openInspect_tri_state_iff (h v l c : FactStatus) :
    (supervisionMeasureAuthorized.expected ⟨.openInspectNonLetterItem, h, v, l, c⟩ = .established ↔
      h = .established ∧ l = .negated ∧ c = .established) ∧
    (supervisionMeasureAuthorized.expected ⟨.openInspectNonLetterItem, h, v, l, c⟩ = .negated ↔
      h = .negated ∨ l = .established ∨ c = .negated) ∧
    (supervisionMeasureAuthorized.expected ⟨.openInspectNonLetterItem, h, v, l, c⟩ = .undetermined ↔
      (h ≠ .negated ∧ l ≠ .established ∧ c ≠ .negated) ∧
      (h = .undetermined ∨ l = .undetermined ∨ c = .undetermined)) := by
  dsimp only [supervisionMeasureAuthorized]
  cases h <;> cases l <;> cases c <;> decide

/-- 第 61 条第（四）项开拆检查正例、信件排除与批准未知保持未定的显式复验见证。 -/
theorem art61_openInspect_witnesses :
    supervisionMeasureAuthorized.expected
      ⟨.openInspectNonLetterItem, .established, .established, .negated, .established⟩ = .established ∧
    supervisionMeasureAuthorized.expected
      ⟨.openInspectNonLetterItem, .established, .established, .established, .established⟩ = .negated ∧
    supervisionMeasureAuthorized.expected
      ⟨.openInspectNonLetterItem, .undetermined, .established, .negated, .established⟩ = .undetermined ∧
    supervisionMeasureAuthorized.expected
      ⟨.openInspectNonLetterItem, .established, .established, .undetermined, .established⟩ = .undetermined ∧
    supervisionMeasureAuthorized.expected
      ⟨.openInspectNonLetterItem, .established, .established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-- 第 61 条第（四）项查封场所与扣押运输工具/物品之三态充要刻画。 -/
theorem art61_seal_seize_tri_state_iff (h v l c : FactStatus) :
    (supervisionMeasureAuthorized.expected ⟨.sealPremises, h, v, l, c⟩ = .established ↔
      h = .established ∧ v = .established) ∧
    (supervisionMeasureAuthorized.expected ⟨.sealPremises, h, v, l, c⟩ = .negated ↔
      h = .negated ∨ v = .negated) ∧
    (supervisionMeasureAuthorized.expected ⟨.seizeTransportOrItems, h, v, l, c⟩ = .established ↔
      h = .established ∧ v = .established) ∧
    (supervisionMeasureAuthorized.expected ⟨.seizeTransportOrItems, h, v, l, c⟩ = .negated ↔
      h = .negated ∨ v = .negated) := by
  dsimp only [supervisionMeasureAuthorized]
  cases h <;> cases v <;> decide

/-- 第 62 条：邮政管理部门依履职需要要求邮政企业和快递企业报告有关经营情况。 -/
@[legal_model] def operationalReportingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 62) "1"
        "邮政管理部门根据履行监督管理职责的需要，可以要求邮政企业和快递企业报告有关经营情况。"
     methods := [.literal]
     conclusion := "邮政管理部门因履行监管职责需要提出报告要求时，邮政企业和快递企业须如实报告有关经营情况。"
     scopeNote := "仅核验本条报告触发与履行状态，商业秘密保护另见第64条。"
     externalFacts := ["主体是否属邮政/快递企业、是否出于监管职责需要、是否已提出要求及企业报告情况。"] },
   fun isCoveredEnterprise supervisoryNeed requested reported =>
     if FactStatus.all [isCoveredEnterprise, supervisoryNeed, requested] = .established then reported
     else .undetermined⟩

theorem art62_reporting_iff (e n r p : FactStatus) :
    operationalReportingDuty.expected e n r p = .established ↔
      e = .established ∧ n = .established ∧ r = .established ∧ p = .established := by
  simp [operationalReportingDuty, fs_guarded_established, FactStatus.all, fs_and_established, and_assoc]

/-- 第 63 条：不少于二人且出示执法证件之程序门禁及被检查人配合义务。 -/
@[legal_model] def inspectionProcedureCheck :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 63) "1"
        "邮政管理部门进行监督检查时，监督检查人员不得少于二人，并应当出示执法证件。对邮政管理部门依法进行的监督检查，有关单位和个人应当配合，不得拒绝、阻碍。"
     methods := [.literal]
     conclusion := "第一分量核验监督检查程序合法性（检查人员不少于 2 人且出示执法证件）；第二分量核验在依法检查前提下，有关单位和个人是否拒绝或阻碍（衔接第77条）。"
     scopeNote := "“不得少于二人”含 2 人本身；仅 1 名检查人员或未出示执法证件均不满足依法检查前提。"
     externalFacts := ["实际到场监督检查人数、是否出示执法证件及当事人是否拒绝/阻碍。"] },
   fun officerCount credentialsShown refusedOrObstructed =>
     let countOk : FactStatus := match officerCount with
       | none => .undetermined
       | some n => .ofBool (decide (2 ≤ n))
     let lawfulCheck := countOk.and credentialsShown
     (lawfulCheck, lawfulCheck.and refusedOrObstructed)⟩

theorem art63_two_officer_edges :
    (inspectionProcedureCheck.expected (some 0) .established .negated).1 = .negated ∧
    (inspectionProcedureCheck.expected (some 1) .established .negated).1 = .negated ∧
    (inspectionProcedureCheck.expected (some 2) .established .negated).1 = .established ∧
    (inspectionProcedureCheck.expected none .established .negated).1 = .undetermined := by
  decide

theorem art63_obstruction_requires_lawful_inspection (r : FactStatus) :
    (inspectionProcedureCheck.expected (some 1) .established r).2 = .negated ∧
    (inspectionProcedureCheck.expected (some 2) .negated r).2 = .negated := by
  cases r <;> decide

/-- 对任意执法人数、出示证件与拒绝阻碍三态，全称锁定第 63 条依法检查与阻碍认定两项输出。 -/
theorem art63_inspection_procedure_iff (n : Nat) (cred obs : FactStatus) :
    ((inspectionProcedureCheck.expected (some n) cred obs).1 = .established ↔
      2 ≤ n ∧ cred = .established) ∧
    ((inspectionProcedureCheck.expected (some n) cred obs).1 = .negated ↔
      n < 2 ∨ cred = .negated) ∧
    ((inspectionProcedureCheck.expected (some n) cred obs).2 = .established ↔
      2 ≤ n ∧ cred = .established ∧ obs = .established) ∧
    ((inspectionProcedureCheck.expected none cred obs).1 = .negated ↔ cred = .negated) ∧
    ((inspectionProcedureCheck.expected none cred obs).1 = .undetermined ↔ cred ≠ .negated) := by
  dsimp only [inspectionProcedureCheck, FactStatus.ofBool]
  by_cases hn : 2 ≤ n
  · have hlt : ¬ (n < 2) := by omega
    cases cred <;> cases obs <;> simp [hn, hlt, FactStatus.and]
  · have hlt : n < 2 := by omega
    cases cred <;> cases obs <;> simp [hn, hlt, FactStatus.and]

/-- 第 64 条：邮政管理部门工作人员对监督检查中知悉的商业秘密负保密义务。 -/
@[legal_model] def regulatorTradeSecretConfidentiality :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 64) "1"
        "邮政管理部门工作人员对监督检查中知悉的商业秘密，负有保密义务。"
     methods := [.literal]
     conclusion := "邮政管理部门工作人员在监督检查中知悉商业秘密且予以泄露的，构成违反保密义务。"
     scopeNote := "返回是否违反保密义务（established 表示违规泄露）；具体行政处分或刑事责任另见第83条。"
     externalFacts := ["工作人员身份、系监督检查中知悉之商业秘密及是否违规泄露。"] },
   fun isRegulatorStaff learnedTradeSecretInInspection disclosed =>
     FactStatus.all [isRegulatorStaff, learnedTradeSecretInInspection, disclosed]⟩

theorem art64_confidentiality_breach_iff (s l d : FactStatus) :
    regulatorTradeSecretConfidentiality.expected s l d = .established ↔
      s = .established ∧ l = .established ∧ d = .established := by
  simp [regulatorTradeSecretConfidentiality, FactStatus.all, fs_and_established]

/-- 第 65 条：服务质量异议企业先行处理与邮政管理部门 30 日申诉答复期限。 -/
@[legal_model] structure AppealReplyInput where
  enterpriseHandled : FactStatus
  userDissatisfied : FactStatus
  userAppealed : FactStatus
  /-- 邮政管理部门自接到申诉之日起至作出答复的依法计入日数。 -/
  replyElapsedDays : Option Nat
  handledLawfully : FactStatus

/-- 输出 `(用户申诉条件是否触发, 邮政管理部门 30 日内依法答复是否合规)`。 -/
@[legal_model] def serviceAppealRule :
    LegalModel (AppealReplyInput → FactStatus × FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 65) "1"
        "邮政企业和快递企业应当及时、妥善处理用户对服务质量提出的异议。用户对处理结果不满意的，可以向邮政管理部门申诉，邮政管理部门应当及时依法处理，并自接到申诉之日起三十日内作出答复。"
     methods := [.literal]
     conclusion := "企业处理后用户不满意即有权向邮政管理部门申诉；邮政管理部门须及时依法处理并自接到申诉之日起 30 日内答复（含第 30 日，第 31 日逾期）。"
     scopeNote := "适用主体同时涵盖邮政企业与快递企业；计入日数未核定时答复合规项保持未定。"
     externalFacts := ["企业处理情况、用户满意度、申诉提起、依法处理及答复计入日数。"] },
   fun x =>
     let appealAvailable := x.enterpriseHandled.and x.userDissatisfied
     let timely := match x.replyElapsedDays with
       | none => .undetermined
       | some d => .ofBool (decide (d ≤ 30))
     let replyCompliant :=
       if x.userAppealed = .established then x.handledLawfully.and timely else .undetermined
     (appealAvailable, replyCompliant)⟩

theorem art65_thirty_day_reply_edges :
    let mkCase (d : Option Nat) : AppealReplyInput :=
      ⟨.established, .established, .established, d, .established⟩
    (serviceAppealRule.expected (mkCase (some 29))).2 = .established ∧
    (serviceAppealRule.expected (mkCase (some 30))).2 = .established ∧
    (serviceAppealRule.expected (mkCase (some 31))).2 = .negated ∧
    (serviceAppealRule.expected (mkCase none)).2 = .undetermined := by
  decide

/-- 第 65 条第一分量（用户申诉条件触发）对任意输入的全称三态充要刻画：
企业已处理与用户不满意的合取。 -/
theorem art65_appeal_available_tri_state_iff (x : AppealReplyInput) :
    ((serviceAppealRule.expected x).1 = .established ↔
      x.enterpriseHandled = .established ∧ x.userDissatisfied = .established) ∧
    ((serviceAppealRule.expected x).1 = .negated ↔
      x.enterpriseHandled = .negated ∨ x.userDissatisfied = .negated) ∧
    ((serviceAppealRule.expected x).1 = .undetermined ↔
      (x.enterpriseHandled ≠ .negated ∧ x.userDissatisfied ≠ .negated) ∧
      (x.enterpriseHandled = .undetermined ∨ x.userDissatisfied = .undetermined)) := by
  cases x with
  | mk eh ud ua rd hl =>
    dsimp only [serviceAppealRule]
    cases eh <;> cases ud <;> decide

/-- 第 65 条第二分量（答复合规）：未提起申诉或申诉事实未查明时保持未定。 -/
theorem art65_reply_compliant_not_appealed (x : AppealReplyInput)
    (hna : x.userAppealed ≠ .established) :
    (serviceAppealRule.expected x).2 = .undetermined := by
  simp [serviceAppealRule, hna]

/-- 第 65 条第二分量（答复合规）：已申诉但答复计入日数缺失时的三态边界。 -/
theorem art65_reply_compliant_none_days (eh ud hl : FactStatus) :
    ((serviceAppealRule.expected ⟨eh, ud, .established, none, hl⟩).2 = .negated ↔
      hl = .negated) ∧
    ((serviceAppealRule.expected ⟨eh, ud, .established, none, hl⟩).2 = .undetermined ↔
      hl ≠ .negated) := by
  cases hl <;> simp [serviceAppealRule, FactStatus.and]

/-- 第 65 条第二分量（答复合规）：已申诉且计入日数已知为任意自然数 `d` 时的完整三态充要刻画
（依法处理且 `d ≤ 30` 肯定；未依法处理或 `d > 30` 否定；依法处理未查明且 `d ≤ 30` 保持未定）。 -/
theorem art65_reply_compliant_some_days_iff (eh ud hl : FactStatus) (d : Nat) :
    let out := (serviceAppealRule.expected ⟨eh, ud, .established, some d, hl⟩).2
    (out = .established ↔ hl = .established ∧ d ≤ 30) ∧
    (out = .negated ↔ hl = .negated ∨ 30 < d) ∧
    (out = .undetermined ↔ hl = .undetermined ∧ d ≤ 30) := by
  dsimp only [serviceAppealRule, FactStatus.ofBool]
  by_cases hd : d ≤ 30
  · have hnot : ¬ (30 < d) := by omega
    cases hl <;> simp [hd, hnot, FactStatus.and]
  · have hgt : 30 < d := by omega
    cases hl <;> simp [hd, hgt, FactStatus.and]

/-- 第 65 条双分量显式复验见证：28 日合规、31 日逾期、缺日数与未申诉/未查明边界。 -/
theorem art65_service_appeal_witnesses :
    serviceAppealRule.expected ⟨.established, .established, .established, some 28, .established⟩ =
      (.established, .established) ∧
    serviceAppealRule.expected ⟨.established, .established, .established, some 31, .established⟩ =
      (.established, .negated) ∧
    serviceAppealRule.expected ⟨.established, .established, .established, none, .established⟩ =
      (.established, .undetermined) ∧
    serviceAppealRule.expected ⟨.established, .established, .negated, some 28, .established⟩ =
      (.established, .undetermined) ∧
    serviceAppealRule.expected ⟨.established, .established, .undetermined, some 28, .established⟩ =
      (.established, .undetermined) ∧
    serviceAppealRule.expected ⟨.established, .established, .established, some 28, .undetermined⟩ =
      (.established, .undetermined) := by
  decide

/-- 第 66 条：任何单位和个人举报权与邮政管理部门及时依法处理义务。 -/
@[legal_model] def violationReportHandling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := postalLawFamily.source .amended2015 (.ordinary 66) "1"
        "任何单位和个人对违反本法规定的行为，有权向邮政管理部门举报。邮政管理部门接到举报后，应当及时依法处理。"
     methods := [.literal]
     conclusion := "任何单位和个人均有权举报违法行为（无特殊利害关系人限制）；邮政管理部门接到举报后须及时依法处理。"
     scopeNote := "不要求举报人必须是寄件人或收件人；未接到举报时处理义务不触发。"
     externalFacts := ["邮政管理部门接到举报事实、及时性及依法处理事实。"] },
   fun reportReceived timelyHandled lawfullyHandled =>
     if reportReceived = .established then timelyHandled.and lawfullyHandled
     else .undetermined⟩

theorem art66_report_handling_iff (r t l : FactStatus) :
    violationReportHandling.expected r t l = .established ↔
      r = .established ∧ t = .established ∧ l = .established := by
  simp [violationReportHandling, fs_guarded_established, fs_and_established]

/-! ## 三态否定与完整刻画补充定理 -/

theorem art53_4_negated_iff (l r s : FactStatus) :
    postLicenseCommercialRegistration.expected l r s = .negated ↔
      l = .negated ∨ r = .negated ∨ s = .negated := by
  simp [postLicenseCommercialRegistration, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art54_filing_required_negated_iff (b m d f : FactStatus) :
    expressStructureChangeFiling.expected .established b m d f = .negated ↔
      (b = .established ∨ m = .established ∨ d = .established) ∧ f = .negated := by
  simp [expressStructureChangeFiling, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff]

theorem art54_filing_required_tristate_iff (e b m d f : FactStatus) :
    (expressStructureChangeFiling.expected e b m d f = .established ↔
      e = .established ∧ ((b = .negated ∧ m = .negated ∧ d = .negated) ∨ f = .established)) ∧
    (expressStructureChangeFiling.expected e b m d f = .negated ↔
      e = .established ∧ (b = .established ∨ m = .established ∨ d = .established) ∧
      f = .negated) := by
  cases e <;>
    simp [expressStructureChangeFiling, FactStatus.or_eq_established_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
      FactStatus.not_eq_negated_iff]

theorem art57_supervision_tristate_iff (e a r p : FactStatus) :
    (internationalExpressSupervision.expected e a r p = .established ↔
      e = .established ∧ a = .established ∧ (r = .negated ∨ p = .established)) ∧
    (internationalExpressSupervision.expected e a r p = .negated ↔
      e = .established ∧ (a = .negated ∨ (r = .established ∧ p = .negated))) := by
  cases e <;>
    simp [internationalExpressSupervision, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
      FactStatus.not_eq_negated_iff]

theorem art58_cessation_tristate_iff (e s n l u : FactStatus) :
    (expressCessationDuties.expected e s n l u = .established ↔
      e = .established ∧ s = .established ∧
      n = .established ∧ l = .established ∧ u = .established) ∧
    (expressCessationDuties.expected e s n l u = .negated ↔
      e = .established ∧ s = .established ∧
      (n = .negated ∨ l = .negated ∨ u = .negated)) := by
  cases e <;> cases s <;>
    simp [expressCessationDuties, FactStatus.all,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art60_association_and_training_negated_iff (a op l e s : FactStatus) :
    (expressAssociationAndTraining.expected a op l e s).2 = .negated ↔
      op = .established ∧ (l = .negated ∨ e = .negated ∨ s = .negated) := by
  cases op <;>
    simp [expressAssociationAndTraining, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art61_routine_measures_eq (h v l c : FactStatus) :
    supervisionMeasureAuthorized.expected ⟨.onsiteInspection, h, v, l, c⟩ = .established ∧
    supervisionMeasureAuthorized.expected ⟨.inquireRelevantParties, h, v, l, c⟩ = .established ∧
    supervisionMeasureAuthorized.expected ⟨.inspectAndCopyDocuments, h, v, l, c⟩ = .established :=
  ⟨rfl, rfl, rfl⟩

theorem art62_reporting_negated_iff (e n r p : FactStatus) :
    operationalReportingDuty.expected e n r p = .negated ↔
      e = .established ∧ n = .established ∧ r = .established ∧ p = .negated := by
  cases e <;> cases n <;> cases r <;>
    simp [operationalReportingDuty, FactStatus.all, FactStatus.and]

theorem art63_inspection_procedure_snd_tristate_iff (cnt : Option Nat) (cred obs : FactStatus) :
    ((inspectionProcedureCheck.expected cnt cred obs).2 = .established ↔
      (∃ n, cnt = some n ∧ 2 ≤ n) ∧ cred = .established ∧ obs = .established) ∧
    ((inspectionProcedureCheck.expected cnt cred obs).2 = .negated ↔
      (∃ n, cnt = some n ∧ n < 2) ∨ cred = .negated ∨ obs = .negated) := by
  cases cnt with
  | none =>
    simp [inspectionProcedureCheck, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]
  | some n =>
    simp [inspectionProcedureCheck, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff, Nat.not_le, and_assoc, or_assoc]

theorem art64_confidentiality_breach_negated_iff (s l d : FactStatus) :
    regulatorTradeSecretConfidentiality.expected s l d = .negated ↔
      s = .negated ∨ l = .negated ∨ d = .negated := by
  simp [regulatorTradeSecretConfidentiality, FactStatus.all, FactStatus.and_eq_negated_iff]

theorem art66_report_handling_negated_iff (r t l : FactStatus) :
    violationReportHandling.expected r t l = .negated ↔
      r = .established ∧ (t = .negated ∨ l = .negated) := by
  cases r <;>
    simp [violationReportHandling, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.Economic.PostalLaw.ExpressAndSupervision
